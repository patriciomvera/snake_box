import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1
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
private def s27186 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3285391) (lf 57349) (lf 57349)) (node (lf 10847144907794593103878) (lf 900805692481929244) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 100344827885064449117683724) (lf 1071941933532561430) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 132507057823917) (lf 96766553096206) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 13745036271623) (lf 94568939257900) (lf 13745036271623) (lf 13745036271623)) (node (lf 61026049777679) (lf 954858784151748654) (lf 61026049777679) (lf 61026049777679)) (node (lf 121510330671253) (lf 1130534359494672422) (lf 121510330671253) (lf 121510330671253)) (node (lf 7986913395) (lf 114360215797796) (lf 7986913395) (lf 7986913395))) (node (node (lf 6420178585566483398790) (lf 900799095143333904) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 2056381) (lf 13422395464) (lf 2056381) (lf 2056381)) (node (lf 15101305045) (lf 1130537660848177232) (lf 15101305045) (lf 15101305045)) (node (lf 3547567) (lf 9445525690541763067942) (lf 3547567) (lf 3547567))) (node (node (lf 118208171532435) (lf 131951059927056) (lf 118208171532435) (lf 118208171532435)) (node (lf 1026937276495052932) (lf 1130517865075179532) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 16443613413) (lf 7305703361494888349704) (lf 16443613413) (lf 16443613413)) (lf 3506487))) (node (node (node (lf 1597579) (lf 3383707) (lf 1597579) (lf 1597579)) (node (lf 1351817) (lf 8855220868584682405918) (lf 1351817) (lf 1351817)) (node (lf 999913480043151502) (lf 1269848) (lf 999913480043151502) (lf 999913480043151502)) (node (lf 132507192058031) (lf 6493929535256949604372) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 80396297311661228071944203) (lf 95668450983982) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (node (lf 35737416622125) (lf 116559910174766) (lf 35737416622125) (lf 35737416622125)) (node (lf 135804116164807) (lf 1130533260654116912) (lf 135804116164807) (lf 135804116164807)) (node (lf 16443662549) (lf 127555160834096) (lf 16443662549) (lf 16443662549))) (node (node (lf 10035389090457605734408) (lf 711647909585862672) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 4094074925) (lf 131955757547606) (lf 4094074925) (lf 4094074925)) (node (lf 1843297) (lf 1130534364192292972) (lf 1843297) (lf 1843297)) (node (lf 3490065) (lf 9076689893756261417008) (lf 3490065) (lf 3490065))) (node (node (lf 237595) (lf 11543085080) (lf 237595) (lf 237595)) (node (lf 57729259987013) (lf 698140415144149006) (lf 57729259987013) (lf 57729259987013)) (node (lf 7986798631) (lf 8707754990291166740488) (lf 7986798631) (lf 7986798631)) (lf 3227973))) (node (node (node (lf 11074084997) (lf 1080953530431176720) (lf 11074084997) (lf 11074084997)) (node (lf 8633859947400709554314) (lf 117658348077086) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 15101206729) (lf 1130500274499485732) (lf 15101206729) (lf 15101206729)) (node (lf 70926084186161) (lf 7305703368091958116372) (lf 70926084186161) (lf 70926084186161))) (node (node (lf 86321394720907) (lf 109955995164736) (lf 86321394720907) (lf 86321394720907)) (node (lf 132503030849681) (lf 116553870311476) (lf 132503030849681) (lf 132503030849681)) (node (lf 53332287234073) (lf 1130533261996294212) (lf 53332287234073) (lf 53332287234073)) (node (lf 2023657) (lf 127556637229126) (lf 2023657) (lf 2023657))) (node (node (lf 1543675923) (lf 7379481334988652527632) (lf 1543675923) (lf 1543675923)) (node (lf 516127) (lf 1130500272620437512) (lf 516127) (lf 516127)) (node (lf 843877) (lf 8559919828922833928200) (lf 843877) (lf 843877)) (node (lf 3408159) (lf 1044942872669519940) (lf 3408159) (lf 3408159))) (node (node (lf 990895282651873428) (lf 109956263641112) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 57729796874249) (lf 1062934733740933134) (lf 57729796874249) (lf 57729796874249)) (node (lf 1621357445551800392) (lf 78074720927756) (lf 1621357445551800392) (lf 1621357445551800392)) (lf 3424599))) (node (node (node (lf 4764852231) (lf 783715955829489692) (lf 4764852231) (lf 4764852231)) (node (lf 130304812916909) (lf 1080958476085624876) (lf 130304812916909) (lf 130304812916909)) (node (lf 16309215443) (lf 1130538757407031332) (lf 16309215443) (lf 16309215443)) (node (lf 141303419363505) (lf 108861718052886) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 81604190059559036492267526) (lf 14228414548) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 11363716799950764785700) (lf 15033172022) (lf 11363716799950764785700) (lf 11363716799950764785700)) (node (lf 1827019) (lf 1130534361642156102) (lf 1827019) (lf 1827019)) (node (lf 8657838145) (lf 129757942218856) (lf 8657838145) (lf 8657838145))) (node (node (lf 117108525670547) (lf 79169937997840) (lf 117108525670547) (lf 117108525670547)) (node (lf 1728707) (lf 1130538755527983112) (lf 1728707) (lf 1728707)) (node (lf 1925283) (lf 91268592222216) (lf 1925283) (lf 1925283)) (node (lf 3391789) (lf 1107999865461997648) (lf 3391789) (lf 3391789))) (node (node (lf 352291) (lf 774704902915325980) (lf 352291) (lf 352291)) (node (lf 8560226109437932765320) (lf 936833944576983060) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 15906726091) (lf 130851279847436) (lf 15906726091) (lf 15906726091)) (lf 3260771)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3457393) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 15503515783) (lf 954848888547278876) (lf 15503515783) (lf 15503515783)) (node (lf 16040730827) (lf 11007123492) (lf 16040730827) (lf 16040730827)) (node (lf 131957302050988) (lf 135249460641806) (lf 131957302050988) (lf 131957302050988))) (node (node (lf 9740205138888510980100) (lf 107213927055404) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 97318524477583) (lf 95662612414510) (lf 97318524477583) (lf 97318524477583)) (node (lf 1098999269653364884) (lf 1153012774474874918) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 16443662547) (lf 140748495257636) (lf 16443662547) (lf 16443662547))) (node (node (lf 44531361898509) (lf 9663873040) (lf 44531361898509) (lf 44531361898509)) (node (lf 2056383) (lf 123158724870216) (lf 2056383) (lf 2056383)) (node (lf 6510338135) (lf 138004547862616) (lf 6510338135) (lf 6510338135)) (node (lf 3326217) (lf 7305793455477668479024) (lf 3326217) (lf 3326217))) (node (node (lf 117658348609682) (lf 1008892084880637976) (lf 117658348609682) (lf 117658348609682)) (node (lf 12027736542807803314182) (lf 1130531059214909452) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 16443547813) (lf 8781442887394336833544) (lf 16443547813) (lf 16443547813)) (lf 3473723))) (node (node (node (lf 872488965) (lf 3539327) (lf 872488965) (lf 872488965)) (node (lf 1908913) (lf 1080950779504148510) (lf 1908913) (lf 1908913)) (node (lf 1071978770662473870) (lf 15838961772) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 1974385) (lf 91269397528596) (lf 1974385) (lf 1974385))) (node (node (lf 13624270987) (lf 1080971124630487086) (lf 13624270987) (lf 13624270987)) (node (lf 62126769446959) (lf 123156980039726) (lf 62126769446959) (lf 62126769446959)) (node (lf 1108007568553951430) (lf 1130537658700693552) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 7986896983) (lf 135251742343216) (lf 7986896983) (lf 7986896983))) (node (node (lf 97316511015049) (lf 7822131135164449013776) (lf 97316511015049) (lf 97316511015049)) (node (lf 12684992669) (lf 138005219033115) (lf 12684992669) (lf 12684992669)) (node (lf 12986944728738600517712) (lf 1130537662861443182) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3277077) (lf 1044931877553242160) (lf 3277077) (lf 3277077))) (node (node (lf 1286299) (lf 4295393304) (lf 1286299) (lf 1286299)) (node (lf 44535120453641) (lf 747682759824424974) (lf 44535120453641) (lf 44535120453641)) (node (lf 15638257831) (lf 8707800026287440527368) (lf 15638257831) (lf 15638257831)) (lf 3211591))) (node (node (node (lf 13221601413) (lf 89620666875928) (lf 13221601413) (lf 13221601413)) (node (lf 26941055082509) (lf 783720898263105580) (lf 26941055082509) (lf 26941055082509)) (node (lf 15101206673) (lf 1130512369127571492) (lf 15101206673) (lf 15101206673)) (node (lf 70926083956785) (lf 7674728321559367811092) (lf 70926083956785) (lf 70926083956785))) (node (node (lf 95118293082253) (lf 1335360) (lf 95118293082253) (lf 95118293082253)) (node (lf 16174686353) (lf 14227767348) (lf 16174686353) (lf 16174686353)) (node (lf 761883) (lf 1130537660042870852) (lf 761883) (lf 761883)) (node (lf 2105577) (lf 13959364688) (lf 2105577) (lf 2105577))) (node (node (lf 14161191059) (lf 8264925050528321617936) (lf 14161191059) (lf 14161191059)) (node (lf 11806492703664705601584) (lf 1130512367248523272) (lf 11806492703664705601584) (lf 11806492703664705601584)) (node (lf 106994141370981130044981282) (lf 81372987424776) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3522847) (lf 9445804930211334963268) (lf 3522847) (lf 3522847))) (node (node (lf 10551960982613777399830) (lf 116553870311448) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 114912455614661) (lf 1098963530759962638) (lf 114912455614661) (lf 114912455614661)) (node (lf 1908967) (lf 81373255860236) (lf 1908967) (lf 1908967)) (lf 3391835))) (node (node (node (lf 9597689991) (lf 954852741669879836) (lf 9597689991) (lf 9597689991)) (node (lf 8707709976289488486564) (lf 109962706092076) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 1744981) (lf 1130511269750145062) (lf 1744981) (lf 1744981)) (node (lf 141303419347121) (lf 7231916392896497319958) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 87420906365067) (lf 14362894422) (lf 87420906365067) (lf 87420906365067)) (node (lf 11437260579116744491030) (lf 1080973869248479296) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 2056403) (lf 1130538759688732742) (lf 2056403) (lf 2056403)) (node (lf 3162371) (lf 140753058660456) (lf 3162371) (lf 3162371))) (node (node (lf 116558702747794) (lf 9664200720) (lf 116558702747794) (lf 116558702747794)) (node (lf 97926090784102505085681668) (lf 10403020812) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 7315726437) (lf 114358336749576) (lf 7315726437) (lf 7315726437)) (node (lf 3457327) (lf 1062977062656868440) (lf 3457327) (lf 3457327))) (node (node (lf 1400995) (lf 7379481341585722294300) (lf 1400995) (lf 1400995)) (node (lf 1663051) (lf 1130534358286712852) (lf 1663051) (lf 1663051)) (node (lf 9224444023324234301610) (lf 7305649320498383061004) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3228009)))) (node (node (node (node (lf 1335429) (lf 3277173) (lf 1335429) (lf 1335429)) (node (lf 15637733541) (lf 8855392004271011168284) (lf 15637733541) (lf 15637733541)) (node (lf 14027382927) (lf 11811553307) (lf 14027382927) (lf 14027382927)) (node (lf 7584211051) (lf 9445480641351349747726) (lf 7584211051) (lf 7584211051))) (node (node (lf 9731907719) (lf 11543273516) (lf 9731907719) (lf 9731907719)) (node (lf 105015105872015) (lf 11677466670) (lf 105015105872015) (lf 105015105872015)) (node (lf 1761367) (lf 1130512369932877872) (lf 1761367) (lf 1761367)) (node (lf 2007157) (lf 11140792358) (lf 2007157) (lf 2007157))) (node (node (lf 26939175837705) (lf 702640710196887568) (lf 26939175837705) (lf 26939175837705)) (node (lf 1400987) (lf 14227767372) (lf 1400987) (lf 1400987)) (node (lf 6376054815) (lf 140747891277912) (lf 6376054815) (lf 6376054815)) (node (lf 3244301) (lf 8781532981377116962864) (lf 3244301) (lf 3244301))) (node (node (lf 48929945346069) (lf 954849988058529816) (lf 48929945346069) (lf 48929945346069)) (node (lf 13490512007) (lf 1130534357749841932) (lf 13490512007) (lf 13490512007)) (node (lf 7449944167) (lf 7674728314962298044424) (lf 7449944167) (lf 7449944167)) (lf 3375425))) (node (node (node (lf 1409392645) (lf 878287698908119056) (lf 1409392645) (lf 1409392645)) (node (lf 1400875) (lf 900806791993557022) (lf 1400875) (lf 1400875)) (node (lf 44535388905489) (lf 16509747227) (lf 44535388905489) (lf 44535388905489)) (node (lf 70926084202601) (lf 114359142055956) (lf 70926084202601) (lf 70926084202601))) (node (node (lf 42333143932939) (lf 116559171977268) (lf 42333143932939) (lf 42333143932939)) (node (lf 62125695672337) (lf 109955995140148) (lf 62125695672337) (lf 62125695672337)) (node (lf 1108007568553853078) (lf 1130512371275055172) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 16577880279) (lf 13154058308) (lf 16577880279) (lf 16577880279))) (node (node (lf 114910844559501) (lf 774698305040252944) (lf 114910844559501) (lf 114910844559501)) (node (lf 4362592303) (lf 698139315229851656) (lf 4362592303) (lf 4362592303)) (node (lf 12987084341976316444752) (lf 1153059509289091182) (lf 12987084341976316444752) (lf 12987084341976316444752)) (node (lf 3490073) (lf 8781695110963702595632) (lf 3490073) (lf 3490073))) (node (node (lf 1286173) (lf 426008) (lf 1286173) (lf 1286173)) (node (lf 48933703852101) (lf 891797947900542990) (lf 48933703852101) (lf 48933703852101)) (node (lf 16577781959) (lf 1062924286098604040) (lf 16577781959) (lf 16577781959)) (lf 3342663))) (node (node (node (lf 7231862348606289805445) (lf 4496818200) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 59926403915789) (lf 95669054717996) (lf 59926403915789) (lf 59926403915789)) (node (lf 132505178546321) (lf 1130531060825522212) (lf 132505178546321) (lf 132505178546321)) (node (lf 111225898279994892218925104) (lf 8560181044298291658772) (lf 111225898279994892218925104) (lf 111225898279994892218925104))) (node (node (lf 774698310208405636) (lf 109964249628744) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 7717969971) (lf 5100798006) (lf 7717969971) (lf 7717969971)) (node (lf 679963) (lf 1130517868967493702) (lf 679963) (lf 679963)) (node (lf 8658018415) (lf 135253889826896) (lf 8658018415) (lf 8658018415))) (node (node (lf 7748434236364146507923) (lf 79169132593168) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1441222253865304112) (lf 137997836812296) (lf 1441222253865304112) (lf 1441222253865304112)) (node (lf 1876163) (lf 8707529810309797806088) (lf 1876163) (lf 1876163)) (node (lf 3260709) (lf 1044943972181147718) (lf 3260709) (lf 3260709))) (node (node (lf 855771350710796430) (lf 14227767320) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 114912455614601) (lf 10403086356) (lf 114912455614601) (lf 114912455614601)) (node (lf 16175145161) (lf 675616915825278988) (lf 16175145161) (lf 16175145161)) (lf 3408225))) (node (node (node (lf 10134610055) (lf 89620801306654) (lf 10134610055) (lf 10134610055)) (node (lf 8707709976289488437388) (lf 8855392013067104190508) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 64327403610133) (lf 1130517866820010022) (lf 64327403610133) (lf 64327403610133)) (node (lf 132506789224625) (lf 9445624760937472376854) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 11745239183) (lf 16107462768) (lf 11745239183) (lf 11745239183)) (node (lf 499755) (lf 622656) (lf 499755) (lf 499755)) (node (lf 9224371956932425629850) (lf 138002668650576) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3227907) (lf 140753461313646) (lf 3227907) (lf 3227907))) (node (node (lf 1237015) (lf 109960827043856) (lf 1237015) (lf 1237015)) (node (lf 125908377215173) (lf 747682759690207244) (lf 125908377215173) (lf 125908377215173)) (node (lf 7852630117) (lf 130851011411976) (lf 7852630117) (lf 7852630117)) (node (lf 3309873) (lf 1153052355081388120) (lf 3309873) (lf 3309873))) (node (node (lf 10773348923200854310916) (lf 900805692213329948) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 1663115) (lf 792718756635082774) (lf 1663115) (lf 1663115)) (node (lf 59930564993069) (lf 8707754992490189996044) (lf 59930564993069) (lf 59930564993069)) (lf 3359083)))) (node (node (node (node (lf 1335431) (lf 3187075) (lf 1335431) (lf 1335431)) (node (lf 1908903) (lf 131951865233436) (lf 1908903) (lf 1908903)) (node (lf 16040845511) (lf 16845930564) (lf 16040845511) (lf 16040845511)) (node (lf 7449960495) (lf 1071934784022446094) (lf 7449960495) (lf 7449960495))) (node (node (lf 13490069641) (lf 900815587817930787) (lf 13490069641) (lf 13490069641)) (node (lf 8781442908838841073806) (lf 954858784151928878) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 65426780905495) (lf 138000521166896) (lf 65426780905495) (lf 65426780905495)) (node (lf 1675403390463148084) (lf 107763951239216) (lf 1675403390463148084) (lf 1675403390463148084))) (node (node (lf 10035244958226898321416) (lf 85771570872336) (lf 10035244958226898321416) (lf 10035244958226898321416)) (node (lf 1548349) (lf 117661971955796) (lf 1548349) (lf 1548349)) (node (lf 15101321375) (lf 1130534363923857512) (lf 15101321375) (lf 15101321375)) (node (lf 3326223) (lf 891809489148756016) (lf 3326223) (lf 3326223))) (node (node (lf 1261056275853262868) (lf 900814488306286616) (lf 1261056275853262868) (lf 1261056275853262868)) (node (lf 8486466154191170060422) (lf 1130538755796418572) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7986864231) (lf 9445615746041636225032) (lf 7986864231) (lf 7986864231)) (lf 3506497))) (node (node (node (lf 4630683653) (lf 783715955024183312) (lf 4630683653) (lf 4630683653)) (node (lf 11611234443) (lf 1080950779504328734) (lf 11611234443) (lf 11611234443)) (node (lf 62128917192777) (lf 17181925504) (lf 62128917192777) (lf 62128917192777)) (node (lf 62129856716849) (lf 130851816718356) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 42334217674757) (lf 4496818230) (lf 42334217674757) (lf 42334217674757)) (node (lf 97318524526737) (lf 524340) (lf 97318524526737) (lf 97318524526737)) (node (lf 48934106505241) (lf 138001863344196) (lf 48934106505241) (lf 48934106505241)) (node (lf 16577896681) (lf 135253084520516) (lf 16577896681) (lf 16577896681))) (node (node (lf 7674638247921714299016) (lf 8264916043329066860560) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 4228309023) (lf 738675560167014408) (lf 4228309023) (lf 4228309023)) (node (lf 140752589668572) (lf 76974940848136) (lf 140752589668572) (lf 140752589668572)) (node (lf 3473693) (lf 9445804919216218685488) (lf 3473693) (lf 3473693))) (node (node (lf 10478164998020038606860) (lf 5100797976) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 48933166948361) (lf 85221681332238) (lf 48933166948361) (lf 48933166948361)) (node (lf 13282160193960349040712) (lf 1152996279988191240) (lf 13282160193960349040712) (lf 13282160193960349040712)) (lf 3457357))) (node (node (node (lf 2617319431) (lf 548888) (lf 2617319431) (lf 2617319431)) (node (lf 90673421238059478307651596) (lf 11543150636) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 7718215763) (lf 1130534359360454692) (lf 7718215763) (lf 7718215763)) (node (lf 132507192107185) (lf 1153002877057957908) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 1171471) (lf 131954482479180) (lf 1171471) (lf 1171471)) (node (lf 64324987412517) (lf 131948912148534) (lf 64324987412517) (lf 64324987412517)) (node (lf 1810635) (lf 1130531063107223622) (lf 1810635) (lf 1810635)) (node (lf 1720439936224313406) (lf 15972810840) (lf 1720439936224313406) (lf 1720439936224313406))) (node (node (lf 46731190542357) (lf 79169937915920) (lf 46731190542357) (lf 46731190542357)) (node (lf 680003) (lf 1130533257969762312) (lf 680003) (lf 680003)) (node (lf 1892547) (lf 7674521149379438624776) (lf 1892547) (lf 1892547)) (node (lf 3227943) (lf 1044949469739286608) (lf 3227943) (lf 3227943))) (node (node (lf 8191210140077751713934) (lf 16107044888) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 128106595131529) (lf 1130500273425743892) (lf 128106595131529) (lf 128106595131529)) (node (lf 1925227) (lf 114358605185036) (lf 1925227) (lf 1925227)) (lf 3514795))) (node (node (node (lf 13355901063) (lf 783720904101576748) (lf 13355901063) (lf 13355901063)) (node (lf 61026184060967) (lf 131952938975276) (lf 61026184060967) (lf 61026184060967)) (node (lf 102762974726248130400632852) (lf 1130531060959739942) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 8892402629997261095088) (lf 8707908120375079010326) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 96217938911367) (lf 711647907975200784) (lf 96217938911367) (lf 96217938911367)) (node (lf 1564861) (lf 15033172032) (lf 1564861) (lf 1564861)) (node (lf 6510321693) (lf 1130533262801600592) (lf 6510321693) (lf 6510321693)) (node (lf 3318163) (lf 7305703376888051138596) (lf 3318163) (lf 3318163))) (node (node (lf 47832447000599) (lf 8855391997673941401616) (lf 47832447000599) (lf 47832447000599)) (node (lf 1026937276696404162) (lf 1130511268005314572) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 7852564517) (lf 738665111585325064) (lf 7852564517) (lf 7852564517)) (node (lf 3424565) (lf 9445804950002544263272) (lf 3424565) (lf 3424565))) (node (node (lf 15369281669) (lf 10469425180) (lf 15369281669) (lf 15369281669)) (node (lf 59928820162573) (lf 1130512368188047382) (lf 59928820162573) (lf 59928820162573)) (node (lf 13429734148749317144620) (lf 1062926485121859596) (lf 13429734148749317144620) (lf 13429734148749317144620)) (lf 3244397))))) (node (node (node (node (node (lf 90117) (lf 3342703) (lf 90117) (lf 90117)) (node (lf 10847144912192639614982) (lf 7822320292945868685340) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 100344827939109294114947084) (lf 1130534358420930582) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 131957302051044) (lf 114358739402766) (lf 131957302051044) (lf 131957302051044))) (node (node (lf 40133852274697) (lf 900814494413422636) (lf 40133852274697) (lf 40133852274697)) (node (lf 91277957943850287122169894) (lf 1008901980485500974) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 134704470204565) (lf 1098969578946330662) (lf 134704470204565) (lf 134704470204565)) (node (lf 7986896947) (lf 11006574628) (lf 7986896947) (lf 7986896947))) (node (node (lf 1187857) (lf 79169937670160) (lf 1187857) (lf 1187857)) (node (lf 1564851) (lf 8855392028460266979400) (lf 1564851) (lf 1564851)) (node (lf 15101304989) (lf 1130538760359821392) (lf 15101304989) (lf 15101304989)) (node (lf 3178761) (lf 1071947978161979430) (lf 3178761) (lf 3178761))) (node (node (lf 118208171532423) (lf 774704900767711256) (lf 118208171532423) (lf 118208171532423)) (node (lf 1630279) (lf 85221547114508) (lf 1630279) (lf 1630279)) (node (lf 15906676933) (lf 7674638242969750470664) (lf 15906676933) (lf 15906676933)) (lf 3359035))) (node (node (node (lf 1335443) (lf 3408255) (lf 1335443) (lf 1335443)) (node (lf 1908901) (lf 95668115193886) (lf 1908901) (lf 1908901)) (node (lf 1071971074081079438) (lf 2056280) (lf 1071971074081079438) (lf 1071971074081079438)) (node (lf 16175194287) (lf 7674521155976508391444) (lf 16175194287) (lf 16175194287))) (node (node (lf 9597722763) (lf 107214061273134) (lf 9597722763) (lf 9597722763)) (node (lf 26941189365777) (lf 8265105211006091182126) (lf 26941189365777) (lf 26941189365777)) (node (lf 118211661586583) (lf 1071953478740197424) (lf 118211661586583) (lf 118211661586583)) (node (lf 16443547861) (lf 129754184122416) (lf 16443547861) (lf 16443547861))) (node (node (lf 79724190736521) (lf 711647910256951312) (lf 79724190736521) (lf 79724190736521)) (node (lf 4094074909) (lf 131956428636256) (lf 4094074909) (lf 4094074909)) (node (lf 53332690018385) (lf 1130537662727225452) (lf 53332690018385) (lf 53332690018385)) (node (lf 3522833) (lf 8707800048277673082928) (lf 3522833) (lf 3522833))) (node (node (lf 253979) (lf 95661806960664) (lf 253979) (lf 253979)) (node (lf 40136939708425) (lf 10403037198) (lf 40136939708425) (lf 40136939708425)) (node (lf 6912794663) (lf 9445624753240890982408) (lf 6912794663) (lf 6912794663)) (lf 3293509))) (node (node (node (lf 13221568645) (lf 10939924496) (lf 13221568645) (lf 13221568645)) (node (lf 1417261) (lf 123155906297886) (lf 1417261) (lf 1417261)) (node (lf 16174948553) (lf 882795697320525860) (lf 16174948553) (lf 16174948553)) (node (lf 62129722499121) (lf 792714904183635988) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 95118293049483) (lf 10939367488) (lf 95118293049483) (lf 95118293049483)) (node (lf 11879686289) (lf 123151745384500) (lf 11879686289) (lf 11879686289)) (node (lf 12691760790363645214744) (lf 1071964473856475204) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 17248985321) (lf 129755660517446) (lf 17248985321) (lf 17248985321))) (node (node (lf 3422724115) (lf 783705505100316688) (lf 3422724115) (lf 3422724115)) (node (lf 12819226783) (lf 882790748243132424) (lf 12819226783) (lf 12819226783)) (node (lf 942181) (lf 78074452492296) (lf 942181) (lf 942181)) (node (lf 3440927) (lf 1062957271447437380) (lf 3440927) (lf 3440927))) (node (node (lf 990895282651873420) (lf 954873077803057176) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 57730333745161) (lf 1130533258372415502) (lf 57730333745161) (lf 57730333745161)) (node (lf 1621357445551784008) (lf 6493893502061884063756) (lf 1621357445551784008) (lf 1621357445551784008)) (lf 3490135))) (node (node (node (lf 2617434119) (lf 878297595318222876) (lf 2617434119) (lf 2617434119)) (node (lf 130304007577741) (lf 11543248940) (lf 130304007577741) (lf 130304007577741)) (node (lf 14430134419) (lf 792724804284579878) (lf 14430134419) (lf 14430134419)) (node (lf 132507191877809) (lf 10067050518) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 9961376916589078724614) (lf 14227767363) (lf 9961376916589078724614) (lf 9961376916589078724614)) (node (lf 11363716799950764785684) (lf 16107044918) (lf 11363716799950764785684) (lf 11363716799950764785684)) (node (lf 2056415) (lf 1098987171132375110) (lf 2056415) (lf 2056415)) (node (lf 70926084087873) (lf 130857453863016) (lf 70926084087873) (lf 70926084087873))) (node (node (lf 117108525670533) (lf 954842291477413904) (lf 117108525670533) (lf 117108525670533)) (node (lf 1613893) (lf 698136016963354636) (lf 1613893) (lf 1613893)) (node (lf 1990819) (lf 96766150443016) (lf 1990819) (lf 1990819)) (node (lf 3457325) (lf 1153035862406791248) (lf 3457325) (lf 3457325))) (node (node (lf 417827) (lf 8855211860285916020764) (lf 417827) (lf 417827)) (node (lf 1044945627757707400) (lf 85222083985428) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 15906726059) (lf 134149814779916) (lf 15906726059) (lf 15906726059)) (lf 3309923)))) (node (node (node (node (lf 1106053) (lf 3482023) (lf 1106053) (lf 1106053)) (node (lf 1035923583015338118) (lf 1080949679992700956) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 14027415695) (lf 16845668388) (lf 14027415695) (lf 14027415695)) (node (lf 130307833233580) (lf 140747018862606) (lf 130307833233580) (lf 130307833233580))) (node (node (lf 9740205143286557491204) (lf 1080958479508570156) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 131403519221927) (lf 954858784151830574) (lf 131403519221927) (lf 131403519221927)) (node (lf 1098995421161226388) (lf 882802294390292528) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 16577880275) (lf 96768163708966) (lf 16577880275) (lf 16577880275))) (node (node (lf 26939175854089) (lf 5829873768000938803216) (lf 26939175854089) (lf 26939175854089)) (node (lf 1466539) (lf 131954818023496) (lf 1466539) (lf 1466539)) (node (lf 794719) (lf 130852286480472) (lf 794719) (lf 794719)) (node (lf 3358987) (lf 7674728336952530599984) (lf 3358987) (lf 3358987))) (node (node (lf 117657878806662) (lf 1080949679992307736) (lf 117657878806662) (lf 117657878806662)) (node (lf 98531217821732469624815622) (lf 1062934733606715404) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 15369543845) (lf 9002803816279254106120) (lf 15369543845) (lf 15369543845)) (lf 3506491))) (node (node (node (lf 1409359877) (lf 1335363) (lf 1409359877) (lf 1409359877)) (node (lf 15637815433) (lf 86866519392286) (lf 15637815433) (lf 15637815433)) (node (lf 1712209) (lf 15973179502) (lf 1712209) (lf 1712209)) (node (lf 62129856946281) (lf 96766955749396) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 7453250302387237781643) (lf 11678277678) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 62125695688721) (lf 131953073193006) (lf 62125695688721) (lf 62125695688721)) (node (lf 999917328870719638) (lf 1107982275759226928) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 7986896951) (lf 140749300564016) (lf 7986896951) (lf 7986896951))) (node (node (lf 114908697059465) (lf 8855148803294062952464) (lf 114908697059465) (lf 114908697059465)) (node (lf 12684984476) (lf 698134917183275016) (lf 12684984476) (lf 12684984476)) (node (lf 12987084341976450695256) (lf 1108016360619688046) (lf 12987084341976450695256) (lf 12987084341976450695256)) (node (lf 3277079) (lf 1062946276331159600) (lf 3277079) (lf 3277079))) (node (node (lf 1302683) (lf 109955995041816) (lf 1302683) (lf 1302683)) (node (lf 57730333745223) (lf 792718756098211854) (lf 57730333745223) (lf 57730333745223)) (node (lf 16577847527) (lf 9002947931467330224136) (lf 16577847527) (lf 16577847527)) (lf 3227975))) (node (node (node (lf 11074183301) (lf 94568939094040) (lf 11074183301) (lf 11074183301)) (node (lf 59926672416805) (lf 7822203208151649861676) (lf 59926672416805) (lf 59926672416805)) (node (lf 16174948497) (lf 90170356072484) (lf 16174948497) (lf 16174948497)) (node (lf 111225898279995991999184944) (lf 882786896731209748) (lf 111225898279995991999184944) (lf 111225898279995991999184944))) (node (node (lf 95118293049477) (lf 548928) (lf 95118293049477) (lf 95118293049477)) (node (lf 1080961229026328720) (lf 14362001460) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 778315) (lf 1107993270875504708) (lf 778315) (lf 778315)) (node (lf 140753999134952) (lf 127557308317776) (lf 140753999134952) (lf 140753999134952))) (node (node (lf 12013723795) (lf 8855220860888101011472) (lf 12013723795) (lf 12013723795)) (node (lf 1441222253865320508) (lf 936833943771676680) (lf 1441222253865320508) (lf 1441222253865320508)) (node (lf 1892581) (lf 6493920521460625080328) (lf 1892581) (lf 1892581)) (node (lf 3178789) (lf 936857580050448454) (lf 3178789) (lf 3178789))) (node (node (lf 10551960982613777399822) (lf 622616) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 128106595147973) (lf 1130537656418992142) (lf 128106595147973) (lf 128106595147973)) (node (lf 16175145189) (lf 6493920523659648335884) (lf 16175145189) (lf 16175145189)) (lf 3490139))) (node (node (node (lf 10134560903) (lf 10940022812) (lf 10134560903) (lf 10134560903)) (node (lf 8707655931444491223180) (lf 954857684640301100) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 64327135158341) (lf 891803996086911014) (lf 64327135158341) (lf 64327135158341)) (node (lf 132507057660081) (lf 7674638250666331865110) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 87420906365063) (lf 15033720928) (lf 87420906365063) (lf 87420906365063)) (node (lf 11437512784544503578646) (lf 13422362688) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 1728667) (lf 1153030366660919366) (lf 1728667) (lf 1728667)) (node (lf 3187075) (lf 135255768875116) (lf 3187075) (lf 3187075))) (node (node (lf 116558232961156) (lf 900799095412162576) (lf 116558232961156) (lf 116558232961156)) (node (lf 97926681079912863791333380) (lf 16845471756) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7852597349) (lf 9127526408) (lf 7852597349) (lf 7852597349)) (node (lf 3178801) (lf 1071984262045827160) (lf 3178801) (lf 3178801))) (node (node (lf 1466531) (lf 7822203199355556839452) (lf 1466531) (lf 1466531)) (node (lf 7181279307) (lf 1153059503249293332) (lf 7181279307) (lf 7181279307)) (node (lf 1941613) (lf 7305703363693911605260) (lf 1941613) (lf 1941613)) (lf 3260777)))) (node (node (node (node (lf 1597573) (lf 3309941) (lf 1597573) (lf 1597573)) (node (lf 1450151) (lf 116558702215196) (lf 1450151) (lf 1450151)) (node (lf 16040730767) (lf 11812429872) (lf 16040730767) (lf 16040730767)) (node (lf 62129856929839) (lf 7674638246268285353998) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 13490004103) (lf 13087637548) (lf 13490004103) (lf 13490004103)) (node (lf 131403384938639) (lf 900815588086579246) (lf 131403384938639) (lf 131403384938639)) (node (lf 65426915254343) (lf 936845489918836784) (lf 65426915254343) (lf 65426915254343)) (node (lf 64329148440629) (lf 130853024677926) (lf 64329148440629) (lf 64329148440629))) (node (node (lf 44531361882121) (lf 702640710331105296) (lf 44531361882121) (lf 44531361882121)) (node (lf 2056363) (lf 14362001484) (lf 2056363) (lf 2056363)) (node (lf 778271) (lf 1062977065811017832) (lf 778271) (lf 778271)) (node (lf 3162383) (lf 9076680886557006659632) (lf 3162383) (lf 3162383))) (node (node (lf 48929945346057) (lf 1080950779503951896) (lf 48929945346057) (lf 48929945346057)) (node (lf 118210990497927) (lf 1098963530625744908) (lf 118210990497927) (lf 118210990497927)) (node (lf 7986815079) (lf 882780299661443080) (lf 7986815079) (lf 7986815079)) (lf 3408193))) (node (node (node (lf 2483134469) (lf 774708755769425936) (lf 2483134469) (lf 2483134469)) (node (lf 3154485291) (lf 7822320294045380313118) (lf 3154485291) (lf 3154485291)) (node (lf 62128917192781) (lf 16510050422) (lf 62128917192781) (lf 62128917192781)) (node (lf 62129856913489) (lf 9932832788) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 24740957921293) (lf 1335348) (lf 24740957921293) (lf 24740957921293)) (node (lf 62126769446929) (lf 5100798004) (lf 62126769446929) (lf 62126769446929)) (node (lf 9076798001593970114710) (lf 936856485035114564) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16577781975) (lf 127556503011396) (lf 16577781975) (lf 16577781975))) (node (node (lf 114910844559497) (lf 7379472327789397770256) (lf 114910844559497) (lf 114910844559497)) (node (lf 4362592287) (lf 1130484879457419272) (lf 4362592287) (lf 4362592287)) (node (lf 141302345474257) (lf 5239505895649074839560) (lf 141302345474257) (lf 141302345474257)) (node (lf 3375389) (lf 9445777897618454413360) (lf 3375389) (lf 3375389))) (node (node (lf 10478020865789331144716) (lf 4295409688) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 57729796874309) (lf 1130512367651176462) (lf 57729796874309) (lf 57729796874309)) (node (lf 15503777959) (lf 1071931485487562760) (lf 15503777959) (lf 15503777959)) (lf 3457353))) (node (node (node (lf 1105927) (lf 10939367448) (lf 1105927) (lf 1105927)) (node (lf 90671650296583557193433100) (lf 94563100688428) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 132506252353681) (lf 1062939682415673380) (lf 132506252353681) (lf 132506252353681)) (node (lf 132507192107241) (lf 936830092259754004) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 774704907479523466) (lf 13422362659) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 92487031301390908245950482) (lf 524342) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 12765570287955020955674) (lf 108862053744710) (lf 12765570287955020955674) (lf 12765570287955020955674)) (node (lf 1720445434319454270) (lf 140751448047696) (lf 1720445434319454270) (lf 1720445434319454270))) (node (node (lf 1220629) (lf 1008885487811067920) (lf 1220629) (lf 1220629)) (node (lf 565315) (lf 1044920334828765192) (lf 565315) (lf 565315)) (node (lf 1876131) (lf 9445399573259522048008) (lf 1876131) (lf 1876131)) (node (lf 3309861) (lf 1062958370959065158) (lf 3309861) (lf 3309861))) (node (node (lf 999886538786652302) (lf 14362001432) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 128106595147913) (lf 738675560972320788) (lf 128106595147913) (lf 128106595147913)) (node (lf 1974505) (lf 90169349013516) (lf 1974505) (lf 1974505)) (lf 3440993))) (node (node (node (lf 11208351879) (lf 10940039198) (lf 11208351879) (lf 11208351879)) (node (lf 1433647) (lf 116559775957036) (lf 1433647) (lf 1433647)) (node (lf 64327672045637) (lf 91269867700262) (lf 64327672045637) (lf 64327672045637)) (node (lf 141303419117745) (lf 936831191771381782) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 96217938911371) (lf 16107044931) (lf 96217938911371) (lf 96217938911371)) (node (lf 516123) (lf 1080980466318344256) (lf 516123) (lf 516123)) (node (lf 1810525) (lf 1044949473161969744) (lf 1810525) (lf 1810525)) (node (lf 3260675) (lf 135256305746036) (lf 3260675) (lf 3260675))) (node (node (lf 30238247673875) (lf 954842291477512208) (lf 30238247673875) (lf 30238247673875)) (node (lf 117111478853765) (lf 1130494775330652172) (lf 117111478853765) (lf 117111478853765)) (node (lf 7315693637) (lf 134149546344456) (lf 7315693637) (lf 7315693637)) (node (lf 3195187) (lf 8781713156148537688168) (lf 3195187) (lf 3195187))) (node (node (lf 10773348927598900822020) (lf 85767007666204) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 42336231399437) (lf 1130500273559961622) (lf 42336231399437) (lf 42336231399437)) (node (lf 62129722662989) (lf 936825694213242892) (lf 62129722662989) (lf 62129722662989)) (lf 3391851)))) (node (node (node (node (lf 1597575) (lf 3219847) (lf 1597575) (lf 1597575)) (node (lf 15637733513) (lf 7379472335485979164702) (lf 15637733513) (lf 15637733513)) (node (lf 14966907023) (lf 13288824902) (lf 14966907023) (lf 14966907023)) (node (lf 13503521126143666995246) (lf 8707908115977032499214) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 900799099506311300) (lf 900815593925050414) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 8781505959783715651726) (lf 1080959575597350958) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 103366625961301253300994070) (lf 1044931880975925296) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 13724904574675183108148) (lf 108863462883376) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 10035389073414974177288) (lf 6346391609265000529936) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 4362575925) (lf 123159530176596) (lf 4362575925) (lf 4362575925)) (node (lf 1827031) (lf 1099005862830047336) (lf 1827031) (lf 1827031)) (node (lf 3375377) (lf 8560181059691454447664) (lf 3375377) (lf 3375377))) (node (node (lf 1261056275853262856) (lf 94563100622872) (lf 1261056275853262856) (lf 1261056275853262856)) (node (lf 1646665) (lf 1153006726154289164) (lf 1646665) (lf 1646665)) (node (lf 7449927751) (lf 7674737322161552801800) (lf 7449927751) (lf 7449927751)) (lf 3522881))) (node (node (node (lf 4630814725) (lf 89619861766160) (lf 4630814725) (lf 4630814725)) (node (lf 15772000427) (lf 10603823134) (lf 15772000427) (lf 15772000427)) (node (lf 53331750363153) (lf 747687708499165220) (lf 53331750363153) (lf 53331750363153)) (node (lf 70926084186217) (lf 134150351650836) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 42334217805837) (lf 1335350) (lf 42334217805837) (lf 42334217805837)) (node (lf 132503030849709) (lf 109956263641140) (lf 132503030849709) (lf 132503030849709)) (node (lf 53332287332425) (lf 1044942876092203076) (lf 53332287332425) (lf 53332287332425)) (node (lf 2023669) (lf 140750642741316) (lf 2023669) (lf 2023669))) (node (node (lf 936845489248256140) (lf 8855211853688846254096) (lf 936845489248256140) (lf 936845489248256140)) (node (lf 516151) (lf 1130493675550572552) (lf 516151) (lf 516151)) (node (lf 1153045214564942032) (lf 6493884492663606050824) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3490077) (lf 936856480538820676) (lf 3490077) (lf 3490077))) (node (node (lf 103914386137229) (lf 116553870213144) (lf 103914386137229) (lf 103914386137229)) (node (lf 57729259970569) (lf 137998239465486) (lf 57729259970569) (lf 57729259970569)) (node (lf 1621357445551800420) (lf 8707908112678497615880) (lf 1621357445551800420) (lf 1621357445551800420)) (lf 3539277))) (node (node (node (lf 4764803079) (lf 1597464) (lf 4764803079) (lf 4764803079)) (node (lf 90673421238059478307602444) (lf 11543167020) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 14430150867) (lf 1098968479434702884) (lf 14430150867) (lf 14430150867)) (node (lf 141303419363561) (lf 8707908119275567382548) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 17043571204107) (lf 1335372) (lf 17043571204107) (lf 17043571204107)) (node (lf 64325524299813) (lf 622646) (lf 64325524299813) (lf 64325524299813)) (node (lf 2056413) (lf 1062958374113345606) (lf 2056413) (lf 2056413)) (node (lf 2105473) (lf 16375513176) (lf 2105473) (lf 2105473))) (node (node (lf 46732801155093) (lf 1008885487811084304) (lf 46732801155093) (lf 46732801155093)) (node (lf 1614019) (lf 1071941932593037320) (lf 1614019) (lf 1614019)) (node (lf 1892515) (lf 8707538817509052563464) (lf 1892515) (lf 1892515)) (node (lf 3309863) (lf 1062963868517204048) (lf 3309863) (lf 3309863))) (node (node (lf 1335331) (lf 711654507326717980) (lf 1335331) (lf 1335331)) (node (lf 128107132035209) (lf 882790749048438804) (lf 128107132035209) (lf 128107132035209)) (node (lf 7449976939) (lf 9395961868) (lf 7449976939) (lf 7449976939)) (lf 3539297))) (node (node (node (lf 13356032135) (lf 783720897659125804) (lf 13356032135) (lf 13356032135)) (node (lf 61026184060943) (lf 900815587817979950) (lf 61026184060943) (lf 61026184060943)) (node (lf 134704470319301) (lf 1062940781927301158) (lf 134704470319301) (lf 134704470319301)) (node (lf 9445818464107209818288) (lf 9445777883324803252246) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 10671480967) (lf 783705503086870544) (lf 10671480967) (lf 10671480967)) (node (lf 1548467) (lf 16107044928) (lf 1548467) (lf 1548467)) (node (lf 6241820749) (lf 1071971070926241872) (lf 6241820749) (lf 6241820749)) (node (lf 3449251) (lf 8707755005684329529380) (lf 3449251) (lf 3449251))) (node (node (lf 30238650327059) (lf 116557896908816) (lf 30238650327059) (lf 30238650327059)) (node (lf 954873085387358340) (lf 891797947766325260) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 6778560549) (lf 8707601867903835865096) (lf 6778560549) (lf 6778560549)) (node (lf 3359031) (lf 9445804952201567518828) (lf 3359031) (lf 3359031))) (node (node (lf 1026915284114751620) (lf 85767007764508) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 59928551661581) (lf 936833944711200790) (lf 59928551661581) (lf 59928551661581)) (node (lf 110016382146554406048989228) (lf 8707908114877520871436) (lf 110016382146554406048989228) (lf 110016382146554406048989228)) (lf 3309933))))) (node (node (node (node (node (lf 90119) (lf 3375473) (lf 90119) (lf 90119)) (node (lf 11745419399) (lf 8855337961075482624028) (lf 11745419399) (lf 11745419399)) (node (lf 100344827939109294114897932) (lf 1153006726825377814) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 1080994218402152620) (lf 9530179598) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 9739988966106397196292) (lf 900827139401121836) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 91277957943850287122169870) (lf 1080959575597170734) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 1098999269653364932) (lf 1107976778201088038) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 13651122103080490516530) (lf 127554355527716) (lf 13651122103080490516530) (lf 13651122103080490516530))) (node (node (lf 9346855575561) (lf 954842291477086224) (lf 9346855575561) (lf 9346855575561)) (node (lf 1564843) (lf 116561655005256) (lf 1564843) (lf 1564843)) (node (lf 14832803997) (lf 127553751547992) (lf 14832803997) (lf 14832803997)) (node (lf 3211529) (lf 8707908129171172032550) (lf 3211529) (lf 3211529))) (node (node (lf 86871553228934) (lf 85766202163224) (lf 86871553228934) (lf 86871553228934)) (node (lf 12027736550504451858498) (lf 137998105247756) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 15906676901) (lf 792708307113869320) (lf 15906676901) (lf 15906676901)) (lf 3391803))) (node (node (node (lf 7158066364012550996100) (lf 3441023) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 15637717129) (lf 86866519293982) (lf 15637717129) (lf 15637717129)) (node (lf 1071978771065159822) (lf 15570526312) (lf 1071978771065159822) (lf 1071978771065159822)) (node (lf 16040943791) (lf 9445408587055846572052) (lf 16040943791) (lf 16040943791))) (node (node (lf 13624254603) (lf 1008901984982138926) (lf 13624254603) (lf 13624254603)) (node (lf 62125695688749) (lf 117659421818926) (lf 62125695688749) (lf 62125695688749)) (node (lf 135804116164759) (lf 1130534360165761072) (lf 135804116164759) (lf 135804116164759)) (node (lf 134706416615636) (lf 130853695766576) (lf 134706416615636) (lf 134706416615636))) (node (node (lf 97316511015053) (lf 7379409277394614468624) (lf 97316511015053) (lf 97316511015053)) (node (lf 4094009373) (lf 137999849668635) (lf 4094009373) (lf 4094009373)) (node (lf 70925010280529) (lf 1153051255569743899) (lf 70925010280529) (lf 70925010280529)) (node (lf 3358995) (lf 9076734929752535203888) (lf 3358995) (lf 3358995))) (node (node (lf 221203) (lf 900815587817930776) (lf 221203) (lf 221203)) (node (lf 48933703852103) (lf 738675560569667598) (lf 48933703852103) (lf 48933703852103)) (node (lf 16040927463) (lf 936823495189987336) (lf 16040927463) (lf 16040927463)) (lf 3342661))) (node (node (node (lf 10000375941) (lf 9664225296) (lf 10000375941) (lf 10000375941)) (node (lf 26941055131685) (lf 131951999451166) (lf 26941055131685) (lf 26941055131685)) (node (lf 14027399313) (lf 1130511269615927332) (lf 14027399313) (lf 14027399313)) (node (lf 70926084153393) (lf 9445525680646158417940) (lf 70926084153393) (lf 70926084153393))) (node (node (lf 86321394720901) (lf 117653516083264) (lf 86321394720901) (lf 86321394720901)) (node (lf 16174686381) (lf 622644) (lf 16174686381) (lf 16174686381)) (node (lf 778333) (lf 1130534361507938372) (lf 778333) (lf 778333)) (node (lf 2105589) (lf 135253218738246) (lf 2105589) (lf 2105589))) (node (node (lf 82814444134824463330082835) (lf 7822203192758487072784) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 12819218590) (lf 1130511267736879112) (lf 12819218590) (lf 12819218590)) (node (lf 843843) (lf 6493893499862860808200) (lf 843843) (lf 843843)) (node (lf 3473695) (lf 1153029265337024580) (lf 3473695) (lf 3473695))) (node (node (lf 8117414155484147122316) (lf 1080973869248479256) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 99135754527527676485877828) (lf 1071941932995690510) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 16175145191) (lf 7674485122781442850828) (lf 16175145191) (lf 16175145191)) (lf 3277145))) (node (node (node (lf 4764917767) (lf 89620667072540) (lf 4764917767) (lf 4764917767)) (node (lf 130303739076749) (lf 900814488574951468) (lf 130303739076749) (lf 130303739076749)) (node (lf 16309182611) (lf 1130500274633703462) (lf 16309182611) (lf 16309182611)) (node (lf 132507057856721) (lf 135249997512726) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 9961448974183116652550) (lf 14362632278) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 65424633258023) (lf 109956263641152) (lf 65424633258023) (lf 65424633258023)) (node (lf 1826971) (lf 1130537660177088582) (lf 1826971) (lf 1826971)) (node (lf 17248952545) (lf 134155988795496) (lf 17248952545) (lf 17248952545))) (node (node (lf 85771907383428) (lf 1008885487811166224) (lf 85771907383428) (lf 85771907383428)) (node (lf 46734412161093) (lf 698139315498287116) (lf 46734412161093) (lf 46734412161093)) (node (lf 8929278100447367282850) (lf 107761266884616) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3522861) (lf 8707908152260916215888) (lf 3522861) (lf 3522861))) (node (node (lf 1351843) (lf 94568469331996) (lf 1351843) (lf 1351843)) (node (lf 1044949476249747592) (lf 1044920335634071572) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 16040943819) (lf 135249326424076) (lf 16040943819) (lf 16040943819)) (lf 3178857)))) (node (node (node (node (lf 1138821) (lf 3539315) (lf 1138821) (lf 1138821)) (node (lf 1368229) (lf 10469605404) (lf 1368229) (lf 1368229)) (node (lf 14966988999) (lf 11141341222) (lf 14966988999) (lf 14966988999)) (node (lf 131957302001836) (lf 7674593210272011567118) (lf 131957302001836) (lf 131957302001836))) (node (node (lf 9740205143287027277830) (lf 1080971124496269356) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 131403519221903) (lf 1008901980485582894) (lf 131403519221903) (lf 131403519221903)) (node (lf 9003002017000365523092) (lf 1130511270421233712) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 16309182643) (lf 108862791794726) (lf 16309182643) (lf 16309182643))) (node (node (lf 44531361898505) (lf 6346382602065745772560) (lf 44531361898505) (lf 44531361898505)) (node (lf 1466523) (lf 1008922871206674508) (lf 1466523) (lf 1466523)) (node (lf 6510338079) (lf 138004682096728) (lf 6510338079) (lf 6510338079)) (node (lf 3490059) (lf 882802289893998640) (lf 3490059) (lf 3490059))) (node (node (lf 117658348609670) (lf 10469212184) (lf 117658348609670) (lf 117658348609670)) (node (lf 14430052551) (lf 1130533258238197772) (lf 14430052551) (lf 14430052551)) (node (lf 9003074085041038983332) (lf 9076590792574226530312) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 3277117))) (node (node (node (lf 2483101701) (lf 89619861536784) (lf 2483101701) (lf 2483101701)) (node (lf 1908873) (lf 1080950779504230430) (lf 1908873) (lf 1908873)) (node (lf 53331750395977) (lf 16846274670) (lf 53331750395977) (lf 53331750395977)) (node (lf 70926084202605) (lf 107762072190996) (lf 70926084202605) (lf 70926084202605))) (node (node (lf 1155085) (lf 11677491246) (lf 1155085) (lf 1155085)) (node (lf 35737416605713) (lf 4295409716) (lf 35737416605713) (lf 35737416605713)) (node (lf 1108007568553951382) (lf 1130538758212337712) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 7986798647) (lf 108864805060676) (lf 7986798647) (lf 7986798647))) (node (node (lf 114910844559503) (lf 86871082516496) (lf 114910844559503) (lf 114910844559503)) (node (lf 1564735) (lf 1130480481410842632) (lf 1564735) (lf 1564735)) (node (lf 12987084341976450695248) (lf 1130538762373087342) (lf 12987084341976450695248) (lf 12987084341976450695248)) (node (lf 3375385) (lf 1071953475720118320) (lf 3375385) (lf 3375385))) (node (node (lf 1269907) (lf 116553870114840) (lf 1269907) (lf 1269907)) (node (lf 48933166964745) (lf 882790748645785614) (lf 48933166964745) (lf 48933166964745)) (node (lf 16040911047) (lf 9445669789237164769288) (lf 16040911047) (lf 16040911047)) (lf 3260743))) (node (node (node (lf 13221666949) (lf 10939170840) (lf 13221666949) (lf 13221666949)) (node (lf 59926672416781) (lf 8264925065921484406828) (lf 59926672416781) (lf 59926672416781)) (node (lf 132506252353737) (lf 137999715860516) (lf 132506252353737) (lf 132506252353737)) (node (lf 111225898279995991998988336) (lf 8560172037099036901396) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 6346382602072256233604) (lf 1597504) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 3691421747) (lf 15033172020) (lf 3691421747) (lf 3691421747)) (node (lf 778267) (lf 1153059506470518852) (lf 778267) (lf 778267)) (node (lf 2056435) (lf 129756331606096) (lf 2056435) (lf 2056435))) (node (node (lf 14161207443) (lf 95667175669776) (lf 14161207443) (lf 14161207443)) (node (lf 11806492703664705601584) (lf 1130517864806744072) (lf 11806492703664705601584) (lf 11806492703664705601584)) (node (lf 1925349) (lf 7674512142180183867400) (lf 1925349) (lf 1925349)) (node (lf 3195173) (lf 8560226107782356140102) (lf 3195173) (lf 3195173))) (node (node (lf 86441664369572064459407374) (lf 1008922871206674456) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 110514274869385) (lf 1107970730014720014) (lf 110514274869385) (lf 110514274869385)) (node (lf 15638241481) (lf 666609716570521612) (lf 15638241481) (lf 15638241481)) (lf 3318163))) (node (node (node (lf 11208302727) (lf 10469531676) (lf 11208302727) (lf 11208302727)) (node (lf 8707709976289488486540) (lf 1080958476085723180) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 64327403610181) (lf 1130512369261789222) (lf 64327403610181) (lf 64327403610181)) (node (lf 141303419314385) (lf 792716003695263766) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 96217938927759) (lf 15033172035) (lf 96217938927759) (lf 96217938927759)) (node (lf 516157) (lf 116553870311488) (lf 516157) (lf 516157)) (node (lf 2056395) (lf 1153059506604736582) (lf 2056395) (lf 2056395)) (node (lf 3195139) (lf 140753327095916) (lf 3195139) (lf 3195139))) (node (node (lf 954848892909928580) (lf 7896107262643771342864) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 97926681115941660810297348) (lf 738675560435449868) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7047258181) (lf 127552476479496) (lf 7047258181) (lf 7047258181)) (node (lf 3211569) (lf 1153049056546455640) (lf 3211569) (lf 3211569))) (node (node (lf 1351717) (lf 8855220867485170778140) (lf 1351717) (lf 1351717)) (node (lf 5167996939) (lf 738675561106538518) (lf 5167996939) (lf 5167996939)) (node (lf 62129722712141) (lf 7674638245168773726220) (lf 62129722712141) (lf 62129722712141)) (lf 3309929)))) (node (node (node (node (lf 1138823) (lf 3252619) (lf 1138823) (lf 1138823)) (node (lf 11879637129) (lf 117658213859356) (lf 11879637129) (lf 11879637129)) (node (lf 16040681671) (lf 16845766704) (lf 16040681671) (lf 16040681671)) (node (lf 7584211047) (lf 792711605648752654) (lf 7584211047) (lf 7584211047))) (node (node (lf 9731907717) (lf 95668450803758) (lf 9731907717) (lf 9731907717)) (node (lf 7010555477762724118670) (lf 8855337970971087274030) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 48934106488855) (lf 1130517867491098672) (lf 48934106488855) (lf 48934106488855)) (node (lf 1675403390463279188) (lf 135251071254566) (lf 1675403390463279188) (lf 1675403390463279188))) (node (node (lf 44533509398541) (lf 702640711002193936) (lf 44533509398541) (lf 44533509398541)) (node (lf 2056347) (lf 15033172044) (lf 2056347) (lf 2056347)) (node (lf 15101321431) (lf 1130533264412213352) (lf 15101321431) (lf 15101321431)) (node (lf 3244303) (lf 9445615768031868780592) (lf 3244303) (lf 3244303))) (node (node (lf 48929945329673) (lf 10603446296) (lf 48929945329673) (lf 48929945329673)) (node (lf 15503909063) (lf 1130537656284774412) (lf 15503909063) (lf 15503909063)) (node (lf 7047274567) (lf 8560172030501967134728) (lf 7047274567) (lf 7047274567)) (lf 3440961))) (node (node (node (lf 4630618117) (lf 774698305241579536) (lf 4630618117) (lf 4630618117)) (node (lf 7181033515) (lf 8855337962174994251806) (lf 7181033515) (lf 7181033515)) (node (lf 53331750395921) (lf 16846340214) (lf 53331750395921) (lf 53331750395921)) (node (lf 62129856913457) (lf 127553281785876) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 42333143965709) (lf 548916) (lf 42333143965709) (lf 42333143965709)) (node (lf 11216124826914795126800) (lf 116553870213172) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 48934106603545) (lf 1130517868833275972) (lf 48934106603545) (lf 48934106603545)) (node (lf 135805928259798) (lf 129755526299716) (lf 135805928259798) (lf 135805928259798))) (node (node (lf 792713258540826760) (lf 774698305845559312) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 532543) (lf 10402988040) (lf 532543) (lf 532543)) (node (lf 1153045214564942032) (lf 5460866824533992112136) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3391773) (lf 8781713125362212110384) (lf 3391773) (lf 3391773))) (node (node (lf 10478164980977407000588) (lf 442392) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 44535120437257) (lf 936833944174329870) (lf 44535120437257) (lf 44535120437257)) (node (lf 9076870068535266164902) (lf 1098953083654438920) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3375437))) (node (node (node (lf 1006706695) (lf 116559171977240) (lf 1006706695) (lf 1006706695)) (node (lf 90673421238059478307651620) (lf 954857684640104492) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 1080987069898621072) (lf 1130533259848810532) (lf 1080987069898621072) (lf 1080987069898621072)) (node (lf 141303419363565) (lf 8560226080294565445652) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 774704907278172292) (lf 13422362691) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 16308920467) (lf 1080973869248479286) (lf 16308920467) (lf 16308920467)) (node (lf 1827037) (lf 138001997561926) (lf 1827037) (lf 1827037)) (node (lf 1720445434319323198) (lf 15570108504) (lf 1720445434319323198) (lf 1720445434319323198))) (node (node (lf 15944596496403) (lf 9664102416) (lf 15944596496403) (lf 15944596496403)) (node (lf 581699) (lf 1130531058946473992) (lf 581699) (lf 581699)) (node (lf 1925351) (lf 82472499068936) (lf 1925351) (lf 1925351)) (node (lf 3162407) (lf 1153030364848652358) (lf 3162407) (lf 3162407))) (node (node (lf 999903581552459926) (lf 1080987063388209176) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 128107132035269) (lf 747682760227078164) (lf 128107132035269) (lf 128107132035269)) (node (lf 16175145161) (lf 96766418878476) (lf 16175145161) (lf 16175145161)) (lf 3473761))) (node (node (node (lf 13355835527) (lf 10603749406) (lf 13355835527) (lf 13355835527)) (node (lf 26941189349415) (lf 117659287601196) (lf 26941189349415) (lf 26941189349415)) (node (lf 64327135043605) (lf 137999850078246) (lf 64327135043605) (lf 64327135043605)) (node (lf 9445818464107210014928) (lf 9445669796933746163734) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 10671480971) (lf 16107724912) (lf 10671480971) (lf 10671480971)) (node (lf 417835) (lf 14227767360) (lf 417835) (lf 417835)) (node (lf 6510321749) (lf 1130531063778312272) (lf 6510321749) (lf 6510321749)) (node (lf 3285391) (lf 140753863966836) (lf 3285391) (lf 3285391))) (node (node (lf 30238650343447) (lf 1080943082922934288) (lf 30238650343447) (lf 30238650343447)) (node (lf 125907571875973) (lf 792718755963994124) (lf 125907571875973) (lf 125907571875973)) (node (lf 7315693605) (lf 135249057988616) (lf 7315693605) (lf 7315693605)) (node (lf 3277107) (lf 9003074085033454960744) (lf 3277107) (lf 3277107))) (node (node (lf 11611185285) (lf 1008892084880834588) (lf 11611185285) (lf 11611185285)) (node (lf 59928820162629) (lf 882790749182656534) (lf 59928820162629) (lf 59928820162629)) (node (lf 62129722466349) (lf 8560226075896518934540) (lf 62129722466349) (lf 62129722466349)) (lf 3178861)))) (node (node (node (node (lf 1204363) (lf 3416479) (lf 1204363) (lf 1204363)) (node (lf 1450149) (lf 94568603549726) (lf 1450149) (lf 1450149)) (node (lf 16040648847) (lf 16845946950) (lf 16040648847) (lf 16040648847)) (node (lf 16175194347) (lf 9445804900524521013262) (lf 16175194347) (lf 16175194347))) (node (node (lf 1138699) (lf 900815587818102830) (lf 1138699) (lf 1138699)) (node (lf 8781505959783715618958) (lf 11677564974) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 103367511432038939215151126) (lf 1130531061630828592) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 13724904574675183108148) (lf 114361021104176) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 10035389090457605750796) (lf 6420178585559972954128) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 4362575917) (lf 131955623329876) (lf 4362575917) (lf 4362575917)) (node (lf 14967038111) (lf 1108013062084804712) (lf 14967038111) (lf 14967038111)) (node (lf 3408145) (lf 8707755012281399296048) (lf 3408145) (lf 3408145))) (node (node (lf 1261056275853246472) (lf 954857684640038936) (lf 1261056275853246472) (lf 1261056275853246472)) (node (lf 44535120453701) (lf 698139315632504846) (lf 44535120453701) (lf 44535120453701)) (node (lf 7449927719) (lf 891787498916200456) (lf 7449927719) (lf 7449927719)) (lf 3547567))) (node (node (node (lf 9463472261) (lf 89619861864464) (lf 9463472261) (lf 9463472261)) (node (lf 11745452171) (lf 8855392005370522796062) (lf 11745452171) (lf 11745452171)) (node (lf 62127843385361) (lf 1130494776941264932) (lf 62127843385361) (lf 62127843385361)) (node (lf 62129722695761) (lf 135249863294996) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 80999653353768227677749252) (lf 548918) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 11879702673) (lf 954873077803057204) (lf 11879702673) (lf 11879702673)) (node (lf 53332287332377) (lf 1130531062973005892) (lf 53332287332377) (lf 53332287332377)) (node (lf 17249001705) (lf 114362497499206) (lf 17249001705) (lf 17249001705))) (node (node (lf 936845489248256136) (lf 94567664025616) (lf 936845489248256136) (lf 936845489248256136)) (node (lf 4228243487) (lf 747682759421771784) (lf 4228243487) (lf 4228243487)) (node (lf 140752589668560) (lf 7674476113383164837896) (lf 140752589668560) (lf 140752589668560)) (node (lf 3522845) (lf 8560226106682844512324) (lf 3522845) (lf 3522845))) (node (node (lf 846763051944411276) (lf 131948912050200) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 57730333810761) (lf 1044920335231418382) (lf 57730333810761) (lf 57730333810761)) (node (lf 13282160193960349040712) (lf 9445777875628221857800) (lf 13282160193960349040712) (lf 13282160193960349040712)) (lf 3391829))) (node (node (node (lf 1543626759) (lf 774708756574732316) (lf 1543626759) (lf 1543626759)) (node (lf 130304007577771) (lf 94563100786732) (lf 130304007577771) (lf 130304007577771)) (node (lf 16309199059) (lf 1130537657895387172) (lf 16309199059) (lf 16309199059)) (node (lf 132507192074449) (lf 8781695095570539806740) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 17043571204103) (lf 622659) (lf 17043571204103) (lf 17043571204103)) (node (lf 64324987297813) (lf 14227767350) (lf 64324987297813) (lf 64324987297813)) (node (lf 1810587) (lf 1130533262130511942) (lf 1810587) (lf 1810587)) (node (lf 8657969249) (lf 16509747288) (lf 8657969249) (lf 8657969249))) (node (node (lf 46732801187861) (lf 9664118800) (lf 46732801187861) (lf 46732801187861)) (node (lf 1630403) (lf 1130534357481406472) (lf 1630403) (lf 1630403)) (node (lf 1990891) (lf 9445408580458776805384) (lf 1990891) (lf 1990891)) (node (lf 3326247) (lf 1071971067906162768) (lf 3326247) (lf 3326247))) (node (node (lf 303139) (lf 86871887822876) (lf 303139) (lf 303139)) (node (lf 1044949476249747652) (lf 891797948303196180) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 13355938164705535279146) (lf 127552744914956) (lf 13355938164705535279146) (lf 13355938164705535279146)) (lf 3162467))) (node (node (node (lf 7305658333200028598407) (lf 878297596391964716) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 25841409253391) (lf 11677368366) (lf 25841409253391) (lf 25841409253391)) (node (lf 117112149942421) (lf 1130533259983028262) (lf 117112149942421) (lf 117112149942421)) (node (lf 9445818464106941382832) (lf 96768029491236) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 11745222791) (lf 79168327057424) (lf 11745222791) (lf 11745222791)) (node (lf 1548459) (lf 954873077803089992) (lf 1548459) (lf 1548459)) (node (lf 6241820701) (lf 1130534362313244752) (lf 6241820701) (lf 6241820701)) (node (lf 3482023) (lf 8707908128071660404772) (lf 3482023) (lf 3482023))) (node (node (lf 47832447049751) (lf 117657408552976) (lf 47832447049751) (lf 47832447049751)) (node (lf 1026930679425286276) (lf 1130512367516958732) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 15906709733) (lf 6494001586253917896712) (lf 15906709733) (lf 15906709733)) (lf 3408183)) (node (node (lf 1368103) (lf 954848888547180572) (lf 1368103) (lf 1368103)) (node (lf 100344827939109294114947140) (lf 85222218203158) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 13429734148748914294828) (lf 81373390077966) (lf 13429734148748914294828) (lf 13429734148748914294828)) (lf 3162479))))) (node (node (node (node (node (lf 155659) (lf 3408241) (lf 155659) (lf 155659)) (node (lf 15503581351) (lf 109961632350236) (lf 15503581351) (lf 15503581351)) (node (lf 14027415751) (lf 1153059503383511062) (lf 14027415751) (lf 14027415751)) (node (lf 1080994218402152620) (lf 130851414065166) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 79791760533807327459983364) (lf 94568939356204) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 97318524510351) (lf 11677384750) (lf 97318524510351) (lf 97318524510351)) (node (lf 990909030104334484) (lf 1130538757541249062) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 16577896691) (lf 135250937036836) (lf 16577896691) (lf 16577896691))) (node (node (lf 26939175854093) (lf 1080943082922508304) (lf 26939175854093) (lf 26939175854093)) (node (lf 1564827) (lf 117661166649416) (lf 1564827) (lf 1564827)) (node (lf 123160135106716) (lf 138004279394392) (lf 123160135106716) (lf 123160135106716)) (node (lf 3293449) (lf 9445804913718660546598) (lf 3293449) (lf 3293449))) (node (node (lf 963857191810515078) (lf 900805692213133336) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 12027664485213765386246) (lf 1044920335097200652) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 16443547845) (lf 8707655911099364409352) (lf 16443547845) (lf 16443547845)) (lf 3440955))) (node (node (node (lf 1089541) (lf 3506559) (lf 1089541) (lf 1089541)) (node (lf 1450121) (lf 10603626526) (lf 1450121) (lf 1450121)) (node (lf 1071978771065127054) (lf 16846225512) (lf 1071978771065127054) (lf 1071978771065127054)) (node (lf 1080995317913796782) (lf 90169885884436) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 11476787339) (lf 1080959579020197934) (lf 11476787339) (lf 11476787339)) (node (lf 35737416622097) (lf 8855446057362144362542) (lf 35737416622097) (lf 35737416622097)) (node (lf 135804116066455) (lf 1098975076504469552) (lf 135804116066455) (lf 135804116066455)) (node (lf 2023543) (lf 134152230699056) (lf 2023543) (lf 2023543))) (node (node (lf 114908697059469) (lf 711647911062257680) (lf 114908697059469) (lf 114908697059469)) (node (lf 11658630518499183001628) (lf 138004682096667) (lf 11658630518499183001628) (lf 11658630518499183001628)) (node (lf 106390194929471084095537232) (lf 1099009161364930670) (lf 106390194929471084095537232) (lf 106390194929471084095537232)) (node (lf 3391763) (lf 9445669811227397324848) (lf 3391763) (lf 3391763))) (node (node (lf 221195) (lf 11677319192) (lf 221195) (lf 221195)) (node (lf 57729796874311) (lf 1130493675953225742) (lf 57729796874311) (lf 57729796874311)) (node (lf 15638257863) (lf 8560226073697495678984) (lf 15638257863) (lf 15638257863)) (lf 3162439))) (node (node (node (lf 11074117765) (lf 13087408144) (lf 11074117765) (lf 11074117765)) (node (lf 59926403964965) (lf 783720897457799212) (lf 59926403964965) (lf 59926403964965)) (node (lf 16175079633) (lf 891802896575283236) (lf 16175079633) (lf 16175079633)) (node (lf 62129454063665) (lf 7305793440084505690132) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 95117487743109) (lf 131952334995520) (lf 95117487743109) (lf 95117487743109)) (node (lf 132503030833297) (lf 1008922871206674484) (lf 132503030833297) (lf 132503030833297)) (node (lf 761931) (lf 1098986071620747332) (lf 761931) (lf 761931)) (node (lf 2007273) (lf 140750776959046) (lf 2007273) (lf 2007273))) (node (node (lf 10134659219) (lf 7895990169053459496976) (lf 10134659219) (lf 10134659219)) (node (lf 1441187619047702576) (lf 891797947497889800) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 942187) (lf 7674485120582419595272) (lf 942187) (lf 942187)) (node (lf 3490079) (lf 9445777908613570691140) (lf 3490079) (lf 3490079))) (node (node (lf 1302559) (lf 13422362648) (lf 1302559) (lf 1302559)) (node (lf 99135164195684672269221896) (lf 1130534357884059662) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 15638257865) (lf 5534689831825006821388) (lf 15638257865) (lf 15638257865)) (lf 3359067))) (node (node (node (lf 4765048839) (lf 107212853313564) (lf 4765048839) (lf 4765048839)) (node (lf 6936768500368374268044) (lf 8855337969871575646252) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 8929188018558074372242) (lf 882796796832153638) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 141303419347153) (lf 140747555733526) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 9961448981879698046982) (lf 14362001475) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 65424633159703) (lf 954873077803057216) (lf 65424633159703) (lf 65424633159703)) (node (lf 1728715) (lf 1107994370387132486) (lf 1728715) (lf 1728715)) (node (lf 17248944352) (lf 135255500439656) (lf 17248944352) (lf 17248944352))) (node (node (lf 954848892909928580) (lf 1080943082922835984) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 97926681115943860034904130) (lf 698140415009931276) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 1876069) (lf 108860778528776) (lf 1876069) (lf 1876069)) (node (lf 3359023) (lf 9445777915210640457808) (lf 3359023) (lf 3359023))) (node (node (lf 1368227) (lf 783712101364776988) (lf 1368227) (lf 1368227)) (node (lf 1044949476249731208) (lf 1071941933398343700) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 16040943787) (lf 140746884644876) (lf 16040943787) (lf 16040943787)) (lf 3211625)))) (node (node (node (node (lf 1204357) (lf 3195253) (lf 1204357) (lf 1204357)) (node (lf 11208532105) (lf 8265096193911231774748) (lf 11208532105) (lf 11208532105)) (node (lf 16040730823) (lf 16845684774) (lf 16040730823) (lf 16040730823)) (node (lf 1957999) (lf 747675609374965774) (lf 1957999) (lf 1957999))) (node (node (lf 9740205143287027277828) (lf 11544059948) (lf 9740205143287027277828) (lf 9740205143287027277828)) (node (lf 131403384971407) (lf 1080959575597252654) (lf 131403384971407) (lf 131403384971407)) (node (lf 1098999269653250196) (lf 891809493645049904) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 9224480056519836713138) (lf 114360350015526) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 44533509398543) (lf 6420169578360718196752) (lf 44533509398543) (lf 44533509398543)) (node (lf 2056371) (lf 1080980466318344268) (lf 2056371) (lf 2056371)) (node (lf 778327) (lf 138005219033176) (lf 778327) (lf 778327)) (node (lf 3195149) (lf 8560172052492199690288) (lf 3195149) (lf 3195149))) (node (node (lf 13745439023113) (lf 900806791724777496) (lf 13745439023113) (lf 13745439023113)) (node (lf 15503794375) (lf 1071941932861472780) (lf 15503794375) (lf 15503794375)) (node (lf 1892455) (lf 9445525674049088651272) (lf 1892455) (lf 1892455)) (lf 3350935))) (node (node (node (lf 4630585349) (lf 734172510832263184) (lf 4630585349) (lf 4630585349)) (node (lf 1044931881714614408) (lf 10603724830) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 62127843418185) (lf 16846323828) (lf 62127843418185) (lf 62127843418185)) (node (lf 62129856946225) (lf 108861583835156) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 24740957888523) (lf 10939367476) (lf 24740957888523) (lf 24740957888523)) (node (lf 62126769446957) (lf 442420) (lf 62126769446957) (lf 62126769446957)) (node (lf 1108003719927611542) (lf 891820488761327684) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 7986667575) (lf 114362363281476) (lf 7986667575) (lf 7986667575))) (node (node (lf 114908697043081) (lf 6420241635954756255760) (lf 114908697043081) (lf 114908697043081)) (node (lf 4362592311) (lf 698136016694919176) (lf 4362592311) (lf 4362592311)) (node (lf 12987084341976450662480) (lf 1153052356893474926) (lf 12987084341976450662480) (lf 12987084341976450662480)) (node (lf 3424537) (lf 8707908134668730171440) (lf 3424537) (lf 3424537))) (node (node (lf 1269899) (lf 123151745187864) (lf 1269899) (lf 1269899)) (node (lf 57729259986953) (lf 1130511268139532302) (lf 57729259986953) (lf 57729259986953)) (node (lf 16040911015) (lf 1044909887320686600) (lf 16040911015) (lf 16040911015)) (lf 3293511))) (node (node (node (lf 13221798021) (lf 4295254040) (lf 13221798021) (lf 13221798021)) (node (lf 59927477723173) (lf 8855220876281263800364) (lf 59927477723173) (lf 59927477723173)) (node (lf 123709085524113) (lf 1044925283906158628) (lf 123709085524113) (lf 123709085524113)) (node (lf 111225898279995991730552880) (lf 891794095985967124) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 702640716170477700) (lf 109962102145096) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 7717953587) (lf 16107044916) (lf 7717953587) (lf 7717953587)) (node (lf 680011) (lf 936857584546742342) (lf 680011) (lf 680011)) (node (lf 2056427) (lf 130855843250256) (lf 2056427) (lf 2056427))) (node (node (lf 14161436819) (lf 79168461504528) (lf 14161436819) (lf 14161436819)) (node (lf 1441222253865320496) (lf 85221278679048) (lf 1441222253865320496) (lf 1441222253865320496)) (node (lf 1990885) (lf 666607517547266056) (lf 1990885) (lf 1990885)) (node (lf 3227941) (lf 9445669823322025230406) (lf 3227941) (lf 3227941))) (node (node (lf 105014031999119) (lf 1080980466318344216) (lf 105014031999119) (lf 105014031999119)) (node (lf 128107132035271) (lf 698140415546802196) (lf 128107132035271) (lf 128107132035271)) (node (lf 1908965) (lf 82472767504396) (lf 1908965) (lf 1908965)) (lf 3375457))) (node (node (node (lf 13355786375) (lf 13087506460) (lf 13355786375) (lf 13355786375)) (node (lf 8707709974640019669132) (lf 11543347244) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 48933972254741) (lf 936839992360697894) (lf 48933972254741) (lf 48933972254741)) (node (lf 141303419314353) (lf 9445615753738217619478) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 10671497359) (lf 15033983072) (lf 10671497359) (lf 10671497359)) (node (lf 499763) (lf 131948912148544) (lf 499763) (lf 499763)) (node (lf 1663131) (lf 114359611883600) (lf 1663131) (lf 1663131)) (node (lf 3219847) (lf 135255903092846) (lf 3219847) (lf 3219847))) (node (node (lf 116558702747780) (lf 8855337954478412857360) (lf 116558702747780) (lf 116558702747780)) (node (lf 97926681115943859833552900) (lf 1130493675819008012) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 7047258149) (lf 129751499767816) (lf 7047258149) (lf 7047258149)) (node (lf 3244337) (lf 1071986461069115480) (lf 3244337) (lf 3244337))) (node (node (lf 55528894341157) (lf 95667980976156) (lf 55528894341157) (lf 55528894341157)) (node (lf 1925323) (lf 747682760361295894) (lf 1925323) (lf 1925323)) (node (lf 62129722712109) (lf 882782498684698636) (lf 62129722712109) (lf 62129722712109)) (lf 3342697)))) (node (node (node (node (lf 1204359) (lf 3449251) (lf 1204359) (lf 1204359)) (node (lf 1368201) (lf 123155772080156) (lf 1368201) (lf 1368201)) (node (lf 13624729743) (lf 13154607172) (lf 13624729743) (lf 13624729743)) (node (lf 7584210991) (lf 9445525677347623534606) (lf 7584210991) (lf 7584210991))) (node (node (lf 13490004101) (lf 95668450885678) (lf 13490004101) (lf 13490004101)) (node (lf 8781505959783715651750) (lf 109962840309806) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 65426915254295) (lf 96767425839152) (lf 65426915254295) (lf 65426915254295)) (node (lf 1675403390463279156) (lf 140748629475366) (lf 1675403390463279156) (lf 1675403390463279156))) (node (node (lf 44533509398537) (lf 7379400270195359711248) (lf 44533509398537) (lf 44533509398537)) (node (lf 9224227824150015983770) (lf 16107044940) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 1843423) (lf 1071984265065775208) (lf 1843423) (lf 1843423)) (node (lf 3293455) (lf 7674737344151785357360) (lf 3293455) (lf 3293455))) (node (node (lf 10330573011789929414664) (lf 94562295316504) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 14430036103) (lf 1107970729880502284) (lf 14430036103) (lf 14430036103)) (node (lf 7047274535) (lf 8707745983091911983112) (lf 7047274535) (lf 7047274535)) (lf 3473729))) (node (node (node (lf 2483200005) (lf 878296495001272336) (lf 2483200005) (lf 2483200005)) (node (lf 11745468587) (lf 109961766567966) (lf 11745468587) (lf 11745468587)) (node (lf 62127843418129) (lf 17181139072) (lf 62127843418129) (lf 62127843418129)) (node (lf 70926084202545) (lf 129752305074196) (lf 70926084202545) (lf 70926084202545))) (node (node (lf 42334217707533) (lf 1597492) (lf 42334217707533) (lf 42334217707533)) (node (lf 11879702701) (lf 131948912050228) (lf 11879702701) (lf 11879702701)) (node (lf 53332287348761) (lf 107762542116932) (lf 53332287348761) (lf 53332287348761)) (node (lf 17249001717) (lf 134153572876356) (lf 17249001717) (lf 17249001717))) (node (node (lf 936828446616682632) (lf 7822194185559232315408) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 4228309039) (lf 16845438984) (lf 4228309039) (lf 4228309039)) (node (lf 123709958095056) (lf 5534653800828964536328) (lf 123709958095056) (lf 123709958095056)) (node (lf 3440925) (lf 9445795912016963928112) (lf 3440925) (lf 3440925))) (node (node (lf 10478164998020038606868) (lf 109955995140120) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 57730333745221) (lf 1130517865209397262) (lf 57730333745221) (lf 57730333745221)) (node (lf 1908841) (lf 1107960283043397640) (lf 1908841) (lf 1908841)) (lf 3391821))) (node (node (node (lf 1543577607) (lf 1335320) (lf 1543577607) (lf 1543577607)) (node (lf 90673421184014633310388236) (lf 1008900880973856812) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 5839167571) (lf 1071946881670430756) (lf 5839167571) (lf 5839167571)) (node (lf 132507192107217) (lf 1044916484390453268) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 774704907479523460) (lf 13423370312) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 133052920774802) (lf 13422362678) (lf 133052920774802) (lf 133052920774802)) (node (lf 1810643) (lf 1044943975603830854) (lf 1810643) (lf 1810643)) (node (lf 1720445433782452286) (lf 15838576728) (lf 1720445433782452286) (lf 1720445433782452286))) (node (node (lf 29139004497941) (lf 900799095143579664) (lf 29139004497941) (lf 29139004497941)) (node (lf 614467) (lf 1062934733338279944) (lf 614467) (lf 614467)) (node (lf 1990887) (lf 6493929528659879837704) (lf 1990887) (lf 1990887)) (node (lf 3211559) (lf 8707908146763358076998) (lf 3211559) (lf 3211559))) (node (node (lf 999903581552459918) (lf 15033171992) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 114912455598217) (lf 792718756500865044) (lf 114912455598217) (lf 114912455598217)) (node (lf 1908937) (lf 107761535320076) (lf 1908937) (lf 1908937)) (lf 3490145))) (node (node (node (lf 11208417415) (lf 13087522846) (lf 11208417415) (lf 11208417415)) (node (lf 26941189316623) (lf 123156845821996) (lf 26941189316623) (lf 26941189316623)) (node (lf 102762089264516544363790356) (lf 1044926383417786406) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 9445818464107210014896) (lf 1153003976569585686) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 11745222795) (lf 702640708586242064) (lf 11745222795) (lf 11745222795)) (node (lf 11584834534455200006170) (lf 14362001472) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 6510321741) (lf 1062963871671484496) (lf 6510321741) (lf 6510321741)) (node (lf 3293443) (lf 140753998184566) (lf 3293443) (lf 3293443))) (node (node (lf 47830836387863) (lf 9664299024) (lf 47830836387863) (lf 47830836387863)) (node (lf 125908377182341) (lf 882790748511567884) (lf 125908377182341) (lf 125908377182341)) (node (lf 7852564549) (lf 140746616209416) (lf 7852564549) (lf 7852564549)) (node (lf 3391797) (lf 9445795942803289505896) (lf 3391797) (lf 3391797))) (node (node (lf 15369347237) (lf 10469408796) (lf 15369347237) (lf 15369347237)) (node (lf 44535388872717) (lf 891797948437413910) (lf 44535388872717) (lf 44535388872717)) (node (lf 59930162339885) (lf 8707800028486463782924) (lf 59930162339885) (lf 59930162339885)) (lf 3195245)))) (node (node (node (node (lf 1335435) (lf 3359103) (lf 1335435) (lf 1335435)) (node (lf 15637815461) (lf 783713201681711134) (lf 15637815461) (lf 15637815461)) (node (lf 1071978771065159878) (lf 13959913552) (lf 1071978771065159878) (lf 1071978771065159878)) (node (lf 16175194343) (lf 82473304375316) (lf 16175194343) (lf 16175194343))) (node (node (lf 1006739467) (lf 900827139535339566) (lf 1006739467) (lf 1006739467)) (node (lf 1450033) (lf 7896161322331974303790) (lf 1450033) (lf 1450033)) (node (lf 103367511432038389123694614) (lf 1062946279485440048) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 1675403389523623988) (lf 11811881008) (lf 1675403389523623988) (lf 1675403389523623988))) (node (node (lf 10035389090457605750792) (lf 711647909451644944) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 4362575901) (lf 123159664394326) (lf 4362575901) (lf 4362575901)) (node (lf 1826975) (lf 1071986464089030764) (lf 1826975) (lf 1826975)) (node (lf 3457297) (lf 9002902917461288992816) (lf 3457297) (lf 3457297))) (node (node (lf 1269787) (lf 1080958476085461016) (lf 1269787) (lf 1269787)) (node (lf 48933166964805) (lf 1130484879860072462) (lf 48933166964805) (lf 48933166964805)) (node (lf 7986798663) (lf 8560181037701221892104) (lf 7986798663) (lf 7986798663)) (lf 3195205))) (node (node (node (lf 10000343173) (lf 107212048007184) (lf 10000343173) (lf 10000343173)) (node (lf 15772016811) (lf 116558836432926) (lf 15772016811) (lf 15772016811)) (node (lf 62128917192721) (lf 792723704772952100) (lf 62128917192721) (lf 62128917192721)) (node (lf 62129722695729) (lf 140747421515796) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 81000834017446539126980612) (lf 1597494) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 16174686383) (lf 13422362676) (lf 16174686383) (lf 16174686383)) (node (lf 48933972287513) (lf 1062957274601717828) (lf 48933972287513) (lf 48933972287513)) (node (lf 2105591) (lf 13288276038) (lf 2105591) (lf 2105591))) (node (node (lf 936845489248239752) (lf 783705504295010320) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 516143) (lf 792718755695558664) (lf 516143) (lf 516143)) (node (lf 140752589652176) (lf 630578720528236552) (lf 140752589652176) (lf 140752589652176)) (node (lf 3359007) (lf 8707800059272789360708) (lf 3359007) (lf 3359007))) (node (node (lf 990878240020267148) (lf 524312) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 48933703852041) (lf 1130531059349127182) (lf 48933703852041) (lf 48933703852041)) (node (lf 1621353597059760200) (lf 9003074032256896827400) (lf 1621353597059760200) (lf 1621353597059760200)) (lf 3424597))) (node (node (node (lf 2617368583) (lf 878296495806578716) (lf 2617368583) (lf 2617368583)) (node (lf 97318390243469) (lf 1008900880973955116) (lf 97318390243469) (lf 97318390243469)) (node (lf 14295916691) (lf 1107975678689460260) (lf 14295916691) (lf 14295916691)) (node (lf 141303419363537) (lf 9445777882225291624468) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 25840603766799) (lf 1597516) (lf 25840603766799) (lf 25840603766799)) (node (lf 11363464594523139899412) (lf 14362001462) (lf 11363464594523139899412) (lf 11363464594523139899412)) (node (lf 1827027) (lf 1071965573368102982) (lf 1827027) (lf 1827027)) (node (lf 8657969217) (lf 17180917848) (lf 8657969217) (lf 8657969217))) (node (node (lf 83418980840614172431630340) (lf 900799095143661584) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 1663171) (lf 1130537656016338952) (lf 1663171) (lf 1663171)) (node (lf 1925315) (lf 90169080578056) (lf 1925315) (lf 1925315)) (node (lf 3375405) (lf 1098992666073038928) (lf 3375405) (lf 3375405))) (node (node (lf 319523) (lf 774704901304713244) (lf 319523) (lf 319523)) (node (lf 936859236700815496) (lf 1130512368053829652) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 16040960235) (lf 129751768203276) (lf 16040960235) (lf 16040960235)) (lf 3195235))) (node (node (node (lf 1122313) (lf 94568939159596) (lf 1122313) (lf 1122313)) (node (lf 34637770711055) (lf 95661807026222) (lf 34637770711055) (lf 34637770711055)) (node (lf 134705007206597) (lf 1071947981182058534) (lf 134705007206597) (lf 134705007206597)) (node (lf 9445818463007429755056) (lf 107763145932836) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 11745353871) (lf 79169132363792) (lf 11745353871) (lf 11745353871)) (node (lf 1548443) (lf 1080973869248512072) (lf 1548443) (lf 1548443)) (node (lf 6241755165) (lf 1098992668690514000) (lf 6241755165) (lf 6241755165)) (node (lf 3514795) (lf 792724799788285990) (lf 3514795) (lf 3514795))) (node (node (lf 84023517438318590189256710) (lf 123154966773776) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 8412670170696942895236) (lf 936833944040112140) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 15638241477) (lf 7231916385199915925512) (lf 15638241477) (lf 15638241477)) (lf 3424567)) (node (node (lf 10846928735012479320070) (lf 10469507100) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 100344237589254090412032012) (lf 1044920335768289302) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 132507057873069) (lf 91268994875406) (lf 132507057873069) (lf 132507057873069)) (lf 3244399))))))
set_option maxRecDepth 524288 in
private def p27186 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x206c3fb442388461384213471390321c4a3ffc8150ffd4256126857307f6425285ac7550569200e30d875d0f1e200a3c1c8210f060bda84dc1df213542ce2ed85f8a16315f42ef90af8ca6181a1c3c355070d123e01f809a8917122c26b848e86ff0d6c1bf47ab81ca1c543d550ad8a0a06fa80cc4e709c212a23aad0190ea942761ad804906f9426684c808aa12b176c2fd42e786aa0b9c83e909d212a1eba855c35d0afa01241e5837ca153166c30d42878b360e2212ec28704ba029c12050a780b6167a3efc541202d1e8e40d87df0a911be637c87a2811f000c072408d811a000404750a586a600bc1b650a38b46405a850c7350e81408620e813c8f3f40843cf509f805e421a84ec1df0b46080a84dc27704014266384878f0f6240c22cfc3550b3e124c1c550978fca16fa83fd07f0eb912c6258875ca12b1f343ad508d8f5e42342dc509384c60342848c5690b7d423e84585bea11b1f343f6508ba0161f92844c2790401421e1a9857708da0db2258c78f0f620e22257c4af09be12c2842c45b0959420e34385870ac94206237836c9f370d6c7cd506f85ce41ba83fc78f0fde16ea83ec59f09320e2a83dd05d00b61fb404587078f9a1c1a83cc5b100de0e6283bc03d02464112837c1df20dd41d63ac8715902a1c52839c00f00160612838c00b030d41be2cb806304051cae400872aa0db11247ff506b8346142c1a086d51f160722834c51b071a12a2833c50120cb145429b5063888e145c29d418d86360c7452c4189831a005c0c450619a9235cc16e8d5e898f0ccc28684c6a0bf051c0b2444d889a1b9429e460d8a0214da304c60d0a9a18223b1c80b0ec51d963ce8764a0bb16542df505b8b1607ea23ec47d09e141662ef8626a0af03d4012420b8686082a82ac54b0a9a189a7aecf5d1eb218ac7ad50538f1e1fba828c59700ce413e2df904d8dd61f920f8c1dd006609440f8504b82920702824c0a30201411e28d84f0a08b028c068503d82c240f229fc4d50a7d410e28b85370a7f136420f438186b614041c0453d8a7e135429e50418a3a12a281fc2eb104b20943bfc8170efd40f628281c0a0771b9431381d78686075a0e1c1a9038540e628c8536a06f028c0675035835e06a4067445d88ba1a3a407c81b101d08e60f482390049405e02d9016a0671c0c375c6eb0f4e0e22818c5a307130d541c4502f89ca1082816c35500ce0e2a34ec69d20571d44408c801102140a617f831104cd409e0f385af0ac940967cb8702a04702243a6c74d2043206c38247e98fd21dbe40a876ea03f16f480ec20120373e5c3f2501990321daa80bc355071202243d388190e0540561e083a71691404e03484208f7f205c3df468b8aca1b3434584f0a0230cc41a4436b86a60daa807c355070940363a5900b90321e9a804c1dd03e1401e035809aa00b01a403784208d131b34344500386a615b41d9836aa0031c443a74fff8a2e14da344c68909e1035e2b683b70b7d034e069800d01ad3ff621a811c898f131c2954ffb83460ce40ba81c89ff314b4263c34d080b1f5c3ec879883ab06ac0ea44018802131c202452789ea12ec2934ff7893a1bec3a1416f95f21b7c591416982d2003c0b746ef809a0dea376c0090dde1bb27fac0a501a13fce2968fe98dae3f0e7c487ce8e5f205c3974e9b8afe0de2746c6350b221702144c05900b604441448e9b04263a3223fc56f03e10a26088811300b20154029847f1d3a380c1448e8e88ff3f0c02c805504263fa223dc47b08fe13c27f8c35d079e169c1cc4fef809a05aa3e2c8190fc91bd637a87c509853fb612182ca9f8f06a47e34feb828e062a144c2891f813fa62088dfe9f870444089805b00aa3f0a7f3c35b07013f961ad81e5009e00927f1c5590a960e02409c46909851ff640c87fc8df31be44094fe1880e103425184f09fbf2f1c5e284f09fbb3f5c3f34fdb8b16013c1be4fd98f9a1e8a7ebc81b0e993f5623789c29fa7012c0b540ab835e02aa7e8c8010f893f1e278830103891d26208840f05351c063a4852d0e021f6a39fcfc70e7d3f3e0f3820a8297052c0c24fcd828e061239dc5030e753f2e11b82b705353f2607f829a9f8f20843e74fc582c605840124fc39d3a38042088e9a83af147c0d580ff03ad3f060f385b304151e863d08711902a1c42394c8010e511fe640a87f89f7f140c5064fbd90361e7a3e1c7350fa11d8640e87608f831f643e146fb8df61f027ddc7a30f9a1d4a7dcc5d707cd3ede3bc88170e6d3ed63cf881b0fcd3ece15982a912813ec62ef86049f5f2024326481f846e0a5a404c81f1042201237ec6fd10113eb60f481eb062d3eae1978f9c9f531bf438f811c9f4f1e4c39ac81d0e691c863cc811d0dff1bfc3904fa5863a29a23bbc81d0eed3e8e22b849c9f430c7c5034f9f82d606fa7cec2cd05d53e6e2c3837e9f331d2c7cbc8190ea91e6e380879a8fbb1bac3ee85488ed3202c3b4476790421d9a7cac14700493e4e0d581d69f23116c2444f8f8f223e36410873e9f17209c3a3c7d90e8d3e26410881e9f0f15243f288190fb93e161a68f83903e20843c8473b8652070a38ec6ff0e750d460d080b3037204741a7c735103a1c720e0c1a903810bb61a882ed069d3e060d084f9063e06da298c1a30a1a0ccc0e4452f8a6213142974f7f865e0d3a7bec3ef083d) (ReplayFast.packedGroup 6 0x45f609e80d2a2f701241bd51798216405a8bbc56f228d45d62c5804f1fcd45ce04491438e0e450a8b8c595075e00b48b7c56f22c545b601490168bcf179c120516b805e022a8b4c56f0b2218d48909146a19f00a402a90cea2cf013c1bf516580521644089863322c7414c04447298e5207ca8b0c2812129457e1e4909ca2bb15ec8a0515b8afe0f5484e4f9b809a3e6a8a6c579228d106e2bf914c882f105c20d50898b3a42228acc59d0f8d45462ce8029020a45428abc59b0052044c80b47298e52057a8aac59d0401454e2ce8059021a4546140914f81124094100514d87960df28a5c647074e16f28a4d11906d5451602f9144a28f00cc1249008a28b027c08388188fd30ad43f485c0a2433f5c89051438fda1702823c45b208d435e22d90d6a28311bc1b64925876e249289fc04104d524962bd90091f760db2480c96d120205dc49246f58dea1eb289ecfd703e51ca63948750a27700ec2b785bd0fce3f5c8049139848641da886c597221944de01d836d08d205aa862c597218944d639291338efa0baa898c059219544be2d1806704f21d723f7c595074e0e2480587e50fdd44b6149912b8b5e3f3a863d0c720f512060328480a25314ac3ba87d08f570184143827b0f55449e2ec861aa24b08fc2b2512389be139c21251218fce16e288fc4e509de108288ec4831fcd446e2aa8602a2333ed42dc5117a222420a3d0c573013e00d412680bf0f420daa801c3f5200544562808486a18b42b432390c48b8742b43238f970b85444e29086e6a2231f94887d00b206144362b685bea21715a431e85bca213177c3dc51078ad616fa83dc03520f5441632385c0a1f715dc1b647efa1f616f238cc7190fdd440e2b687e08de31bc40725101808643fe2bf837ca1fb188c211481984ee206287dc56706f943e605280cea1ef079c01246f18e2a1bc287ac4e10a6d170e3f285c18b8615042e050f38a32074a7cdc4831f3543a66238c4909e1436e28f81d2a18f3ed484150c5a036420a85ed0830ada00e43f38fbd06d942b602f90c4a12b165c10050838ada16f283ec5ad073141ee1fb90028ebb1d7481850758b060df280fc6470c863bf27cfc4df09ce1082410c0c10049207628c8f929037140c0df481981ca41d4100481789be12223d8d0310b4609dc3aec7b10eba0802406cfff0a2e43c2004c7290011202e28f8f92900316cc1cc47f78b4e0e623e2cfff0a2e1f123f9c35b0fed1fc61d7907a8fc706a47cf4351864a0d423f0c597203d1f662cb901c8faf165c86347cd875642f23e5c05521891f2631790948f8f016484d47b986b6420a173c06705cd1ede1aa907c88ff077423f41b7834206da0e5c1a3039507ce0ee81f2837306840dc41b3834206ca0dac1a103690d9e1a9836686d30d4c1b4436f86a60dba0e6c1a3039907260d181c883ff077c0ff438b86aa0e2a100c1df04011e761db90e88e7b1e7439e47238f3a1c8a3c2c7d90f091bce3ec86f28f1f1f643eb47318fb21cc238cc78f0e311c263c787088def1f3437b47af8f9a1eba38bc7cd0e2d1ece40587b88f1b202c3d9471f90161c7a3bcc8170ef11e2640e87888eeb20743ba4725903a1c92385c81d0e151e2e40e87b68bbb20842ee44d39042134a0a2c8210289028641080a08ef720843bd432790020c9a386c8010e190b4e40d82d28e1f206c38746e990321ba2342c80d0d0917763f885dc8f131fcc2ee45498fc615223c3c7e10a91134e3e384d28f0b1f2c26947758f92134a193c78d064d0bde3c582f68ee71e1c17b47278f120bda392c78505ed0b4e3b982d28e1b1dd416941458e4a0512385c7270289028638580a08de71c3405040098de60022378c6f100111ba637480088def1bdc00450a7835242b2143c061050d40e62819038a0f30d7483c508f875a429a105c1e70415416e0f2905a88bb1b3422e41f18aea07c2818c06720611bbe1ad86ee9d370d6c74d473b83521cea0a8c1ad02a11a3e366868e848307a412041bd835206f20dfc1a9037d07160d481c483f707940fd437b86b60dea2f4c6cf0bd10e661ae839885af07ac16b446786c2119a0e9c1ab03a507660d581d883a306ac0e8437d86b60df21bcc35b06f120562d8881484bb07a412e4fc180f63f027edc35b1fb50e162ca8355211e0e1286cc45b095109c61db90da8407165c0ef90d9040509ae13582fd04e143c626c8424a1df188c33c5081876e4202876c6350b7543ae04f80e4a1d300e484050e780860f72872c4d50f8b136421047a78b2a1e9c3e2905ca1c7160c84e475d8f1e1d72870c4d709511e9e1aa87a7071612440c5501d83be3a3413c901ca03f077c13c8635203d437e80d85bc8963165425850dd8b2a413286dc03901ae3ed48404ff38a163fca86cd01b0b7d413e2b68595209d435e28d84ac8f7b20743de508186a615b484050d580b216fc85c90caa1933e9c1a3448186aa432223ec48108f9434e0ef828104010db61a9836c8bc7077c101425d8bc60972868c5952065433e0828088a19b16541c450cb8056065404550c9892a0e2a863c6450b8142260ef9088a18b165c84d50c3814a13c2860c56d0b2218d42de50bf8222022285ec56b20b917862f084f0a177177c30150538e12414c2de50b9a0a61c2285bd0250109106e20d84f0902b0d7403c84a707311fde026837c884f)) (q (ReplayFast.packedGroup 6 0x9e41ae90f718dd236627781ad09ca06bc42f81e7004a0d74214488d835a06bc0d581010896111444680250aa6222c1be88d8911b0d6c44688d98c5e330a444c87d035a06bc0d58b8b171e18bc13c827b16e22d8c0f38101004a0d6c446844b2429219e43392091715219e124824d18a5217e42f827b04ee31fa42fc4ef09ca13742758ba904f23f7a3d8c2ff062209b464f87b116e91bae17f831104da1bac64f8b7501661ec661f8251035a06bc90d83f907f6324c645835b004a079c2a9837d07ae0f5411740b396ea327c17f831104da06b40d481af03ca3f940128c8b06ba0fec2b98035191e222443380b3107e1ec4468836b01321e9459f870924311ec61d083a31936089459f46eb85fe0c4413681ad060e06bc42f8cf70dd60a5446c81e51fca00941ae909b16e22d8c5bb8b7b00be1ec41d083a3170e0894595509b849a488443e48d9860e0bfc188826d10be1bac14a8cf7035a06bc84d824d11b221f4012835b2443486c1fd920198ce09dc5d6509b96e22d8c5b68277049621f246cc30705fe0c44136885f0dd60a5467b824d11b2426c0d4824d10ba154c90d83fb016a20cc222844b06fa222c31f8cbaa13715842ad865d0c4d236617f831104da33dc375885f0aa613bc27284212436426c90a46eb99ee0bfc188826d10be107420981ad035e2364126921b242a0fe41ad8fe518de333c0128e810b46019c2a981f106fa1d2c1cd86ea91b3104c0d681af03562dfc32188d916da092c90d921506b600942b185530ab61584445837d0c46480404c810091b310745bd841316fe06b40d781ab03ca3f940128b77242a0e7446c88d10c461754080809907c1487e8128088a43b0ccc1a5521b835a06bc44388890049485690a83f907ea2dda90acb7f07f632ca67bc2ff062209b442f81ad035e31ec90a802503ca154c67b8cbf2136336c2d18b8b03ca314c12481a910ba00cc2a9888706fa02d41cd8833202e02645ab509b86fa0f341e5822e99ef0bfc188826d18f607946298b8b049246643a588871f2e0fdc67b909b081e336a84dc5a300ce426a90ac2ff062209b442f8c7b17160d6c1ae8cbf19b600d42d18067242a314c124857b111240241fb874b19ee3e5c84dd09b08262f0290ac55103f504ae095810090bf06b40d781e7004a0d6c1ae9215171632fc66d803510be314c107821116ae344c08883bb2427165480b485f86b632fc01a81a90492222442f80b5110b2214689835b197e15ec01a835d19b6086c5ab83a32425221641b835d19b60d6c65f83a108fe22143a980990e0e2d5c90cc05b0111485690a920ca42f448423f52158496224a909c05b231d484623f920f9fae1f9c2dd520d86ba0d6c0d4920d049a222442f83fb07f202d46598c43195e20dc1078211168632ec1d7863f110a1144446520d841a2db2905cb8f171615a417f831104da2dd40d68307035e2dc414b827910fa092c5b681e51fca00945bb835d16f6019c1d087e090fb06b40d7887d10f20092904c24b16d9481e045919700b62d8c902c41116f51bd624986f50b3d480e05d81b8a403175411781e5004a07e42b251ff8b06160424250fd88860e3407f90fca3fb0cbc174834b23f71dfc3ca45e58d9e179427851f983d2079c14a40a98a0a02a405184f10602070a8fbc4f923693e1e0c08183004917de28581a109f21dd211ec23d053517c62fb85f11f0d0bc627384e10959096e0e5873f0a55095e12d82f104ad47d67c48f8d068247a40e5860f01b210a28f9c45b0a360e3483484ab20d71a9c0b8906aa3e30c9405981b89f63195c7d84f879f0e16f223cc457096a11e20e6c3410399096618e82a104b147be164813ea3db1574352429d8a360e5c2144299853a0c1414c4259846609628f5c46302a147a61a085130dad479e281906ca3cb01dc7e641cd9f160732831c50320c5478e28091aca3c308cc152825885eb140c8e542e185ea091417051df8896188c07884248a931bdc2a451dd8c0217fc2b251db866a1b528ecc6e5088e14f28ddcfaf0c9a132c8dd8806a3af1b6c8e051d581e220328e9c6170dad209617588250da9471e37291c6a3a31dfc3a151cf8b0e0df28e6c5030381472e28b84470a6d471619491c4a393188c14b51c788a614f28e2c5032341470e22d84aaa383112429e51bf8a0241b28dec5170a713ebe7d786d6a3771e2c20151ab868646aa8dcc3410daa46de7c581caa36b055c0db51b388b612128d8d1a30db146be35786d4a35b145429c51a5a34a0ffa8d5c0ed103946a62808538a34f03b414d51a58f661ce28d1c7c1104d468606481c2a33f013483a519d8a06070a7fec0b701be0a8c0e58ffd23371c7c3a251998af6451a8cbc055021602128cac57f0fe53e560388f94a327051c7f251918b4608028c7d1470222408a896c073225946362b7802d0e0a1c0c7eb8f9708fe07cc84a832104661c9a8c5c02d0222408c8bb47698a3a0752144c08b05120232393c59700b242542f182cd066e0a143b48726a313165c2b786470b79420601590cb0f3e420287dc47521f5461e2cb85bea30b165c06b475f813e07fc070817b0dd909fe2b7802d0b2e015438287031fae3e5c23f81f30f9642542f182cd064209f413f87830ebe09628c1c02b077245028b3c58b22cd46062bc82dd010a1d340f951378af644da8bfc51d1f25) (ReplayFast.packedGroup 6 0x2cc0f6800501622d3c1b785fb081e2d1c24683fb11b22d0c2ba804d03e23f5c3f3865d16a618fc2ca83ab0b79197626e84eb1d361b1c24445fd873e29922fdc0b303da001417f831104da02c41b785fb07f612322fdc39b11b22d0c2ba83d507922d4c5a3863f0b2a44840f8448d816607b400282ff062209b4058836f049a104c5978107026a24d21b7c24d05fe0c441368b4b07f204542fe40bd98360e8461240b1804e2cac0218041007e2ddc4338b6d01622e1c05e836f242a2d945bb84dd09d62e0c243846f14d50dbe5b28b7709ba13ac1ed865d081e2dec3618b9b1706121c320839f08de2c0a05ecb6516da2ddc26e84eb172612341b740b18ae618fc23f87531fae3f643f3900316fe103c5bd83a10b2a16f2002cb6903da02cc0138111000a02c43e480bd02aa104c5de415580b618fc2b483af0b2a458a05ec05b06aa04441268027013e1fe42fd8cbb009e01346278be503ba07c43a5874f0ea61ba43888707017a055404245fb82220e8c2fd47f98c7e15a41d7859520a6433a3e4c027081e04441268cd70c7e1f243ab876d056a09cc2098bb1215a44ac63547c98ad213bc0d684e509ba13ac0d78fbd1fae07c48748fe5195e0fec1dd836a81630014088824d00fe07b4059802705fe0c4413680b10ff20fe490a8cf3199e013c74081dd22ee1d2c3a98707083a04e45da80550f92465a3fcc111049a01fc17f831104da17f23d0c3c1083a335a387c7530e0e0a22058c0050222093403f80b305fe0c4413680b10bfb04fc49a40b180b604441fc921519e6013c31f91711d010016088824d03da02cc01382ff062209b40d4870f03ba15d48a3874b0ea61c1c36387a1000a0d5402d918f010a0e8c1d48cb319fe01345f082dd13be294c05881550dd100162ba91470ea61c1c3a787110ff21d2c0ee8111049a01fc01382ff062209b400280850f9204e420e8ccf0c860fe42fe47c9804e06a449a890d106a0fe490a80b1009a1ba40aa8be0800b001402a80bf07f21f223d0c70f0aea451c3a9870703da02cc013840f0f42463c867805b08262ec23d0c65d05fe1b1c126831104da22a41d687a10d923442454c2ff049a0c441368ce309ba13ac66983b9195e01345ee848905ba11c452a47f58fea333c1df8cd28feb0ea41d68cee8f932ed420e8cce8f43190453c470f8166088c12682ff062209b426e84eb0d8e29bc1fd8c430bae01342448e9a8dd70dac3cf80888bf70fec3d0436f88ea0b7452a41ed862207b413980b3004e0bfc136870f11520dbc46c824b0aea40243a5874f0ffa1fe42fd8b5b0086330a2fdc8d90aea092c1398311060e176c317861b0bf6166c3758043242a1d2465746eb86220c1c5958b47022a1d245a5436f85fe0c44136827311520c1c14d836f0dd6176c317899b165604543e48b4b0fea1d243fe90a9168d266e0208c088dd72d6c0208c5686df15cc01381a9049640243a5874f0ea61ff43fc8fd913362e3c5ad83fb007e2784375836e933715cc1b185db0c5e186c3e485fb0b36481490a48a9804e22a4317899b1656010c0208b7710ce2db42b982b5201229267eb876c933718bc12682b50eda109c7eb87c903e2236646c804f00862ce246ccb430082310a454cb8f16b609340218cc307f6025449a470f86220c1c0f6829b04e602cc01388a910ce1c3c2ba90090e961d3c3fe876f11b20ad43178643171e33ec2088cdf00b6463c1d68d0a91b30c441838273022e04445bf8b8f0e92176c317861b0b362dea454c311060e07b41068296913f41cc5fa4771882233ea387c02709de139426e84eb10ce2db462b81110c5e0ad43b68771084e1c3c38387c9188601345e9888d010a001402d80bf21d20fe42088e80911b06b40d5818f0eab06145f641ed83da1d5460448898a1a096a401d0b901111d563aa81ed1856176c433862f0aea07c43a787f90bf11d563aa80b303da30ac433802716da2cac2ba90090e963e5c4018b71110b016484448038c5e2db42ba802720123f5c3f3880304322e1a401c5910b7a0f0c5c147558eaa2da2095c1af035604aa3aac0b300860bfc188826d03da30ac31785db10ce06bc0d587550aea07c43a787f90ede1f242fd92150ff604ac5d647fb84f6041c15a4755808606bc0d58c4307f6292413d809502022e92375cbe702b2266a0f6cc2b01660bfc188826d0c5e012c02081af035a3f9401381ed049a1bac5a18111041a319c13c859d00b20ad43aa82008f630f0c65b46eb849a06a41fd85730f9229244f08a530ff609e47ec836b06de05745ea8b3104220eec5f241ed8c5e176c0208b2b03da08345b841ed84f2167402c8803040102ce17f831104da06b418381af0dd61ec40f281ed1fca02cc012835d110a2224126920d171e2ddc5bd8b7124160a5c3178279170e22a411285d516560e8c44f488986ba0c440d483071716347c65f8cdb11120a5c63d8279114602ec43148898b3600d4107821116ae344c08883a300b6022431a90b92105221661482ff062209b40d781ad0f62486c0f28025016607b43758307241a0a5c44688888f631bac17f831104da06b418381af0f62219c442829703ce224c012488590ce486c0d681af035621f4444888d1a3e314c13c827b006631ec5e081e7020200940818884911b21f490d84ef035a13940d783f907f623644468cfb083e))) (q (q (ReplayFast.packedGroup 6 0x23661248c0891a30e9c1d28d048fd300142ef82ff06221f7c133857d215d021e1c184ef09ca2dc45b687e9010e2e1a3f4c3a7222246223cfc2ff06221f7c1338c1f182600141ad85510abe181c314879f16ee2dc41ce85a3225e2e3c8589117170d1e7e3f4855f05fe0c443ef8267000a15443038c1f00960c1c8e4879e907f0924621479f86b606bc0d58101182e0fdc1ce879e8fd313bc1c1902e8fbf307c0d781ad03ca012c020802507c2304c5b481af035a079402080251fca305c08a83f7073a20fc3cfc09911a10f861ae8c1a86d30c4418381af0356040420e829680a30e0c388404b800a304c0288a6b11b2012c2be81ed0e21021e858841e80972e1c5a98cf319ae1fa45ad805b075200a40d681a9035e1f7c62781e51fca0f8465d8a0111a200940258be51576055c0ae80870f3e0da23efc05b075200a43ef4b5b80b60ea401481ad035e0fdc65d8fe5189e1f7e3ef918e91b30144612821911b12d5e5ab8cb7076a33ba5abc3b9077e32ca59cc2670c110c362be830d09d6177c2b286c70d821a3a4cdc089204a422246cc35d11b229ac277831109ca0c1c0d781ab16720a5c4cd8424968731bc1da8c66967b016485b9088967300142be8311035a0bfc0d785df0ca6181c13381f503ca0092598c19518e523665358051182606b40d78b8716a633cc63b8b311672345c02c811100520fdc1da80890e0a1c0c7de8f9706d615043e388d8967301640888029035a06bc31c827921121d643ad876f0e0e0ad40448249076a313c7f28cba94d701445358c24966332ec7f2822e965f2dc463f8c6b07162ea2535c1af035a0bfc1888a6b04ce079400286650afa07d4012855f0c0524fe014802f16ed24c649f8b2b12620a944b34b2b85420aa449d493f925e252c157893e94d70214002481980be206205fd001017d294e7cc820093db00b40148b6c91b310745de416d892205b23fdc7fb07460ee466947fb995e0eb465b4051800a0c440d682ff035e01443fd88d913da3f94133883493db103c4f683bb075e0a224f6cb4707422d0a46cc0050ff6177c0288311035a0bfc0d789df0b063f94133860a8ff701440d681af11b21fec7f289df93be0eec1e08cb293bf2d2c1d98b428ff723640288c13035e06ac4878b2b16b62ce45a58635049245dc08a874f0ede1fec15a8b2f04e6266e09f8100921f0f0c1e08cee91b3014460988d9121e0f0c1d78b83121a30ac208863518962ee4124917714921fea486c4ef09ca137427590e9121a337a487c8d918262cac5ad8b39121b18d42c8856f241e45da46cc05118260c440d68307035e3f9446c8b2b16b62d0c31a83a1168e1044597829b020e09ec0d781ad03ca0d7401281a9121a27b40fa8a4f01762a6a486c1af035a07941ae80250352112c487894303ea02ec49748d9835e06b47f287b187761ec2454cd0b218232da433c055177120d62c18fb0900732bc3e48c428ff3200c84147e9822e04445bf47c980b645c23aac08900b6306a028c05118411c4627784e5083d1c3e03387e08717027c08387aa84e3107409c4051982606b40d7805104e22cac5a18fe5167245dc8b48fd716b61f9c0d781ad1fca2ce42b785c120ba1c3a138c271182d0a262078cae84e3304c0028311035a0bfc0d481af1fca099c1388b6d005a0a243f687070716064c0ca8b6716ca1976026905e851306bc0d68fe516da15bc2e08e8d20ba191c5c78b7b081e2dfa138c58304e206bc0d68fe50b060a2438387ed0b823a343238c571f623a02144c029035a06ac14481930ea917f67ee848c8717481c1c54271a2ee462c8b487531fae016c38387e70b8218a4323860704e2177c66f438b811a0a2408b8b7e80a3304c028800482db016c1c5405180a21c143838fbd0fda17042fe80d680a305b42b680511f7a1f9c2e090c101ae4174323859704e22dec66f8c6b219e44b45d8427184e22dfc67d90cf083a2ed2138c40f08222e3c8678bc480a300bc2b683630f3a0db42348271022202240288059035205a45ea405184e20444044805b035a06bc0f3820d0e222f74028865c8e2306a40b44271835205a45b2416d965605b42c785910b2e2d6c59e8fcf225a08341398b2f1672041c12491770fd21d4c7ec85fc82db00d42b681ad035216fc13887e716623ef47eb836d233211a459c804b02d91c3e5a386470e1d19761ae80248bfb165c2ca85930b2218a432386450cba17f45ad8b470e1f103c5a545fda13e17f43878d27081e33fa387c5810e1e42ec695470f8b021a1c35b8d2f1912177c81345fd99ce17f4675465d86ba2d1c6738ceb213e17f635b8ce28bf715b42b78c8b009e30fa246c5930b7d07b632990ba8167155430540858cca1822002c0b3000a327c5ba81ed010a322a1b7c62b0b7502160268bd700862cfc0278c3f004e325c0ca836f075a0efc6478c9308222eac02a810503e21d34042436f80862cfc0268bd7192e06540278c3f004e1c3c0f841ed800a2dd464f80b3004e15cc0f68251187e01040258b3f17ae325c1dc819523061e94384828883db00145ba8c9f07f60bfc188826d14dd00160028c288163015c0c78084800b02cc17f831104da07b4002836f012e13ac26e8043007e121c058824d091a0fec5328a6b0bf62f8c2fe83b117ba103c5f045fb88de3082246c043182d0dbe17f831104da) (ReplayFast.packedGroup 6 0x2ffc03b8c770b461f1a03ecc2919362ef45c3800517ea0e2c68b804b01c201fc27784e502e201f42d787b704e621e682c865708411ede5fa805300520224381871321d50826070800500a6012c61489ed106a02243828fd704121eda431c20505291ede66b8c8f10f211fc6234209809627b461480e1106a484c002807f045e082403b804b00a627b461480e1106a0224381900b0e0a3f5c00c8c9b189e2e1c5de8bff2332463c1c587b7197615e468b8d1d2212346a41ad02910c62fd466b8b7b07820eec6678caf106a24325fac3af075a34125f6cba5050e315a5e6c863191e326c6518591202d0386002807f00f603841174bc9879241d2487c59d211208041408baa81c3001403a807b00a603842078b77121e328c6458c631756326c5ba83bb22a1243e4878bc9178a2ef45d4910317592f265f287030e0e3e5c3f68b7f0f96456468b4b7f98ee31fc8608c6696ef0f247ed490f87363f6c3d887b999760ee468240e1800a012c3dc80e1121e33cc1df8d0481c301d403c807b00a603845c38bff177a31dc38b8b7681c3014c03d807900ea038427784e517921092070cbb517f62dfc6378be50052027c13b80e09793006461485df0b0a006c2d6856500ea01e403d80530c8e2fb45d48ba116c6165c01480890e061c1c7cb87ed20de16f45e6856b0d0e2f225f6c07b17ca1c0c7cb90ad18192f968678b688f730c1c0028075062201ec14a8079003230a46318bab19362dd45f88c930b2e00a41e09153219e328c38287030e0e177c2d68fbd1f2e1fb483d906f191632ac3dc8ca70ad616f4314862697c731bc13b8bb4965f2cbc63148138b060d6c62583c303ce13bc0d684e509ba13ac0d7804d14d6009487480770b2a2fb40c9849509021eb47e888131fcd2f06091812900092e6e0d681af0abe15840124b8b832a1fc2394c57905ba1ca25bbc029219e027c070c0e10e052db6024903496cb0c4417f81a9035e033c069804704d12d6e1d1838894d706b40d781e700f60092524c57b0076277e81190088dd3016404445458b3a18cc0ffc3b3218d03860ef87131f2e08040ff80e10a8a05ec37448d98782165c8b748d18a26072a3d0c3a90f41228e2b485bc8ff3277c3fc8cb29143324c67d908918dd21f67c7834a90c7326c1d78c8e90c31e4c1a34837878215bc8b247638ec61e5a418c4b902ee2ff23cfc4ef09ca10920afd1770257292415a40958752455a043c279216a4222004c00902bd012e0028c1316d2041c0888ba300d22cd2002c0051826012c043892f012a0e6c1ed83d102561e7c1078b69182e309460d8c0d020e15b43878ba3082630aa3cfc12b0096021c04a83db0736304c5b48863020e104c5d1412b8096025404c809718260c440d682ff035e04ac01281e504ce2344419412b810e012c04a8005125e02641cd8c1306220bfc0d4883116d20884133812b017620da095cc09182e02be01d857b11b2466204ac087000a0bfc188804b015e0104133879f1f6224bc609830716d230ac04a829b052e104410d80bd10c502560208c09049204ac5d1810704f602523cfc0050096021c0578041182615f443086570f3e218e6128b69181245a4615479f810e0014430865705fe012c05780410afa0c44133892f18260c1c05e84110e922da46048c2b17460924083827b0f3d218600282ff0622012c0578041167102be0d681af015e15442a98024815f2da40d781ad015e0094002804b010e304c4308fb1042e0c440d48307052e04ac42f886310fa02ec451486180960c4417f822104cd02be002804b010e24bc609831105fe06a418381e503ce158413386071f62199414b812b10be21f444d8861114202bc05d8b87076e2e0a497c58300860f5c1be40bd817a305a46ccfbb06d520fe8bb856f224120e6012835d0841021e0258217010d1f7e1ae841e815f20fc5bb40878096304c18882ff060e06bc0d587df04ce02bc41c8087052e0404081879f11a323645b4479f812a21f2043c0af010e1e7a43cc4ef09ca13742758b7b049243a241cc0af010e304c3cf8c0d04f230aa3cfc41d183502be17f83110fbe099c60f804b182600143cf80af10be42c41f082490e2e45dc3a98fd9107241ec9004839911e234238bcbbd04ee31da1f0cc3b04ee2e92057cc1f18261e7c08a830706220a5417f87df04ce001427781a909ca0f842a9856110f2218412480af18762e9402f842501ca1c5c3ad90af0fd330ec8568c4e87c3307c609879f022a0c1c1888295010e0bfc3ef8267009600140d681af11a220e41f080250fd202541248c430766313a04ac095125d1fa627784e50fd123460d681af06b6010c0124839983e304c3cf81150622021c17f87df04ce012c0d681a9035e0f845ad80248fd342c4212479f8622021c17f87df04ce307c0258c13000a13bc0d684e5035e2dec5b88b6306ba10943f4802500862ddc3cf90b1218a2e1a3f4cc1f060e0c4414a8c1316e22d8c0878277027620e23cfcb7721620ecc5c3408789de13941c184210f3e0e0c17f83110fbe099c60f804b1826001404387110fd2234453583a7073a32ea535c115035229ac5adc097012a245e4b58917017624ca535c115035a06bc535802491a304540d681af008600944688a6b94d62d6c124809910652d6e08a81af0356313c32380990202188c4204a6b9106)) (q (ReplayFast.packedGroup 6 0x1fc06c836905ce040c09385910c6a31bc02c87f887130824001835d00fa29ac02285c31826042c1c48be108222e721c4c79d02060d74535804700f615b40d4810b05ce0e242c886350fce1fb485e8fd70e0e11bc3aa808b01a6219c121841108fe3a023cec41d081e324c384c10b1769170e03e800306ba29ac02380450ada08243d085c317ae2f84860840f17cd170e001835d14d601f402280470ada1e84104807f0352170c3828fbd1fae1e74384841d081e3a0423f824322f91dc62078c928e13325c1b188a88b870d745358045008e15b43d08089011a01540ca8867083a0e2617390c118250b9e27784e509ba13ac3b88fde8413000c03e82090712012402280470b860b9c60986470e121074058856d0b821e8600581ab0fce1fb47de8fd70e0e0db4044808d00ae1d548398bce8eab1ea444640b18356310c5ed856f198616442de87ed0e0e02c444f47098c8e01241738047008a0d74614870918862f6c5d6856f00aa022438287071fae1fb40f985bd05ba164c2c88cc719961d5466147098c8e01241738047008a10ac1ae807f185206a4384813d01a6090c3d287050e0e3f5c3f6847f2182420c5e9859321f61e823d2c08900aa2e8a384c1ab0f4a1c24044805500ae41cc5d047a982b607ca3d0cc5718be316c3aac5df0d0e160481342e78352040c08b810d19162eac20e8ca30b2218cc84187e71fae0b9c06945c38712002c00185c30206045c08683691755170e03e8389008a08242e18089011a01645988bd48b8701f41c48047008a01240088209000602b438387ed0b861e8402c87548f431c1c3f687051f7a0d746148c6318ce2dfc5ea86470bbe16b487d90831906164c2c08c850d0e15923aac56f0e0a3f5c0f9847f06421c1c3f687031f2e067c8c488d9212a18cc119827f0e4d170e6218c3f187615b432385970b790e26001835d14d601f403f8c29035206bc06a8265045d0826001835d00fa30a40d481af0002009c016820914d6045c32380d50486099461d80870f6e170c20e87a081c3310c2c280c784ca07ea001c07d00fe30a400180e1018e009c017802d005620d43aa842b035206bc06a82650712310a3aacc29035206bc48680d504ca310c5e985831fce120c625881318b61fa480d87cc818f06a40d780c70eaa040c06747558eaa031c9098c29035206bc6679035024e03545d8824304ca015462380890e9a11fa3aac0c7022e1ea438287548f53045c61484ef0352139426e84eb035e3f5c06a824304ca11fc90990e887130f9487140c79852177c06383888bf7191c3e440c7808e002c12180c70bf63f5c23f8c088bf717ec3d490cd183517ee0d781ab00b6016402a8c6b17620a4c0804389808e011402481a90356034c08183890e0a022402d805720e62fda1c4cc291fae0e245ed8803188618a42b781f30c0e0b742c08cc687133ef49098bdd0f3a334a070cc29035206bc647805b01c2082404487050e0e3f5c3f682e701aa17ec82e42e79852090c132847f187d08260d481af0411038602d81a9035e040c0708027019d038608181a9035e033c08182e6800701f4001810301c2323c02d9035004e0b9e2ca81a9008e30fc06982430711038608181a901c2016c2ca82e7206a034c01380470486315c1c4c47f201a0e22173c595035218d4173903501a6009c02480470486310c2b7921685cf165402d904d218103860d48cdf206a2db40698027008e32bc1218c4721823f7423f400380fa06b40d580e103ce0b9c001921319be164431a8b6321821fb4383808900a6015c0c28bf696c730a40d681af195e0d6c0248025106a014c8b7499b84860352486c1a9035e1e8406780d5024e1eae1328e808007079c61481ad035206bc0138003005e00b43db8635106a1eac3d08073004a0d6c3878802906b13bc0d484e509ba13ac0d7870f21d11ede0d481af0e1e315a3d0c1a9035e1c3c5d242e780fa30a40d481af179a082601387a081c301f461481a9035e03842cb8209191e0b9c80b87a1805a30fc387c26501a9082610480e085cf009c80b42099856165c02c901c81c301f461481a9035e318c6358c7f0c6a1f2461d8265008e035203ecc29000a012c02980e100fa01cc03882090f421edc1738b7118d62fbc014859501121c0c805848118e50b9e002807d00e6082461480e10f421edc038883500522dd45bd82e7171e1c3c2b586bb172520d62cb800500a6012c04487031f2e425441a8279202e323a41ac5970096405c66f47b7800a014c0258c9b170e31dc68b802913351e8641a87a117ea335a3d0c3af1219082603e8413000a01f403980e100961e841048cd7170e31dc01490a28413038403e87b70f4230a42ef804b0412165480b893f10f3160c301420981c20014029804b191e333c32382088f431e8467983af199d0b9e5c38b6716e22e5c1d782e68f6f1edc0148b688f6f012c002805301c201f403986291852195c10487b717ea428c63b420999ae2dec6678029078245ca03ec0e1000a014c0258c2909de1394104807d19ae323c5d88b7b013e243486787031f2e1c4c8568c6b01ca09cc13d8cdf0b5e21e2486c39b07763f6c657407d800a014c025807d075e16548b68595075e2d8c8198be48f6f16541d7804b202d0e2e2b6836a80fb0014029804b19362e1c5de802917ea02243818f9700fa) (ReplayFast.packedGroup 6 0xdb2036c2dd03e5014686f8200809715b41db87e08007000c59a804b00a201a45e040519852012c028809107360b9c27781ad09ca13740d7800500fa438c29b806d06ba29ac0128425183e305c1838311052a0ecc1d88d05192e2ee4639865304ee229421c88a680db01b46698ccf076232ba036c06d196e0e94659406d873e0e74677405180960b9c27781ad09ca06bc048800500fa026441c8c1317460c1c0f391f9113609dc606404b85ce012c81a80048097024c614831109ca0c1c275830d000a012c037806d00d201ac14a84ab00a20da40708c9b191e2fc464b80bd092a25b2070c30d000a012c183806d062201a414a836900a201bc27284eb00d612ac61481ab0e2e02f44808bef04ee2e8205ec0bd125e03841d383bd19a50da603784e509d601ac25581ab1282251c48e883111f50146186800500de30a41c4806f00a107b62bd81ec861b40d4173c00b007a0012143c06705cd07b601d83e081c32f8c649407d825e40d2039c03b0af64022028c4ef09ca01a421440039852000c03e805100e61fec10487f480e701f40018c2909de0c44272830706ba29ac039800500ea0a541438425000601cc6148665044640a4304407386ba01f45358051073630a487180e100e6016402a8b4308222ea2070c103206901ce028839b1852438c039840f16ad01ce028839b1852438c1ae807d14d6000c60981a9035e035412186c9182e0ee46398d0b010e342c31b8d1080a3304c03e8c2900060c440d681a9060e06bc039866504120384028835d14d60f3c2088295081e217c44d8a95004a014c03c81ed206a0354081824304ca1a1a0f6c30706220a5442f8899113a012c04487050e063e5c38981ed121e18dc3648c8883db13bc27284dd09d62e3c63f8fdf0ebe3002039c07300a3014460d407380e6304c03e800318520d7453590ab0e1207b41b481030e1e305c1ae8a6b035e06b401281e5061a00bc04487031f2e422420e85c2861b0c34633470f80b230320f6c35d00fa29ac0f6805900aa2ea20f6c35d00fa29ac60981af035a1c2401281e5173601cc0018c29215607b43298003185215f4301430d835206bc1868c3a8e1301cc0018c2921560d7403e8a6b18260c440d48307035e014c03a8295050e1c3c0f642878b4e0a1a0f6c7090b8607b465988a1005e487a2e1c1a9035e315c661830d933629220f6c1a9035e18e44cd8087187629246334073861a304c02880050096014c61480030afa2dec01480890e063e5c88f807318d642240f68cde861b001400185a700ea001400c801b18520c343cf42878bbe194c313405180060a1c028822313d90a1e028802d181230a403e81a9035e1c3a070c02d005e06a40d78209127e1c3c621405180b601f40018c29035206bc2e180e100a2082481a812701aa040c121826501121c0c8058bed14922eb41438cc280a303840284709822e1c22343cc17149230222e1cc2900060e0c002838900b6012c04487031f2e304c2e1821907062cbc42f91908b87016c02580890e063e5c002807318564224606438986220c1c2ef86530b4a189c1c4841310c50e2627784e50712189a1f0c36b1f7640221c4c0fd084108261ea907480fb304c001821900f903866148289000501f6104807d1852000c144800b000a01246338c6b0746009c63f80e10b3645e45d4420980160014024807d0ff630a4001828904110b9e2d1875c841307f4013800b01c208245d8912f1789082602c810b01121c0c7cb900b211240c466f40e186220c1c14b8005035e06ac3888127020101f600580050006082407080590b4e011c0228049004e00440098c290afa2d5c03e82e717a62f8408b808914921c0c1218f97211242c45f342e780922d5c02c8047004e30a417387050e063ef47cb90890712045c1f091831896342c524824321610f860238c290af60a2462b43899d02457467742e78112432c08b8cee851315f40f6407d96ae01646148bdb188632cc65b807d022e432c59e91810e06330c6638f970bbe15943438ccb0b421f1c20e8bac84ff06547ea420980060864606419f833e23f40ac8910833f05740ad88f681c3002c0d684e509d606ac7f886c1030a12b2058c7491f8101f60ca8cb6800730a403e80030736438c3d8800300fa30a41cd90e30f71000e612807d185206a40d78003041202c4013802f005a038406a83890f5502c6104800300fa0b9c058877106ba0e0c5358049051232ca058c07d00060824173835d033e29ac0248045008e32cc6458cc30c6a02c408584111759067e03e800304120b9c0cf8c29035a06bc13f8fe507123a0467d8c9318de15bc3aa427f9916319c2e1805919162eb4085827f01110e262c1915e84ff322c42f879c833f30a4056819f035206bc005805300f601d406a90350f4a09940818bc918860224633827f17590b9e104800300fa30a40d481af06c60e24173800b00a601d43d2840f206a0354081824304ca02245248c3f07c21e723d2cc930f4a31ba173c3890412000c1738771881e31bc02c8771081e10743d2cbb50216487c3e542e7871215b41b1820900060d7403e807f05ce318c02c87a5008e08ba3d2c1ad035206bc81a802501aa040c0f28243149230fa173c5c310be0b9c02a879d0f43042c044479d8e061c1c7cb87ed212a2dfa173cba905ce1d5602c87e08b87)))) (q (q (q (ReplayFast.packedGroup 6 0x266c6068b2315522b3457c816f13360bb430b87970dfa0a3c2f5864d086e2c52147caf9063605bc19a899b05da1e447c486170da620c42628797051e040c1658329043a2b8417286ad0d560784118823504de02b458a8bf70dfa1c7c4768b1513ae10dc2f981210c9e1f740419096998f1ac423084a899871a443654c638d621acc8ee468b8a0a411a187cc63176105462318151061e13c22d8c5b10d1532fe218812099771d0c3bf8b86996f08cc1908724970f0b345c34cb3801a00740b54caf81960712655c6890d49329e58a8a770bea2c8a651c1f704d52db63188ea08d3f0c8c34f8510851f0a3c5b64c5786820c6c62b4c9f8682315a5b6cacd142e275c5708b6d0e663e345c28a4289ab13548784c47866a311a64dc3d101351196232868e992f0cec36c86af02f240fa649c2cd23f9323e2c880e0851f075c1474c8b8d9a0b5418b4c89803a033a5b6c32316d91b6628786d896af0c7c5ab4c85871a0f925b8c67f082619da147c28f1551283e0ad8a0e851f2be450b82a7063e0a3c5b8834699070d947854c7f97fe1fea34fc15d0d3d31ee2a5862698ef05e463945d58baa19fa541c5a70ac90a3e19f833b1505029e14780a698e70cec357903f0eb9091612282f698df1a8422e4c6b9f5647ec1a34511864613f40ae81b682fb05f428882eb23a20722633c7790e851a7e7db82e28d331a8c2b245438d3e150c34c4255863a09520b3c00b02cd318e00a800b01a1317e2898341039123461a088d098b73f340e04c5786963e3c5c24c53871a2e0e28d8b82989f16043054be381fe2f8a625c60f01b20a62623c8a50dad310e0f481e7052d30fe1f79046979b47a41a08513236d1b6635786d88bcf183c8f440a7814e179a5e0cbc1179a04140868dec96b72d6c6124c3b88c613c2615cf83184b0c741a64c1f8e861cbc0cc4a5f8d4e12ca49fc93f14be2a32343c511096a1a1a52fc2a70546297a60dc33506990b9619f876705c9304e0388184981b1b9c0b78eaa850b0cfc30b8284981310f40904c018ba619fa5b3c44316cd2ffe7d3834a97fb11547694bfb846e0adc1344bf7886e0aac19f861723750d3e1a7812097df13f45f74bf5a092002c81b4bf189fa0c7c5f7c159036d2fb62d7862697cf02d40da4be5818602aa5f1c62305312f8655390da871f0e3c2114bdda3ba17a42b2468788ae1a1a598c3410a262cc48f44bdb86ca35925ebc1911aa52f56067826697a73a2c70082811d492f3e55381d0979b35146e181131c252f1626a84d908512f066a28d3b0212360a5dec06b03092ee61c68bb58a36107a5d8c03d0135251e28d8946801311c40044bad8a220d043ae817d16612e7619e8b9c97573b5c76c862b1da92ea6035818a974b1a9c36c4ba39e5a3ca43158f2a97430e6c2df4b9d8c2e24347c591e89737143c4184b97897e06725bdc2bb046e0d0c5bd4b938196099a5c7c4b51f452e1e0ba82ea970b144c7fd4b839f3e12aa5bfc32f06952dee3118fc8836743240d94b75858a09aa5b8c7930e6a2db61868b1496d317d47664b678ba20f925b1c23f0bd1251e4a384aa96b71d8c12c4b5794d60c325a1c30504dd294e18f830c80c7018c52948a5914a20a259ec38d08452cc67c581c8965f1e4c1a64b2b8d9e08ec18b490d8a262432172c2e505051bfe37f811e8e8b3ea43a246758ba619d2553c0fb20ad03e619e81ca81e703e40794a6b9f4e0d32526cf8f069927b67c781ca93370a9c1598aa686170c2c17e8311128103ce079802492db1cc43cc45e987de17a237fc6ff0f31251e273841e924b070449281c292833eb48928316927f0a9c1568a4c921f0cc44874925808a034248ec1c303820114822490f865e2a0a486c0df03951f7e1af87de920321f47fd48fb9f1e0d1a46cc0491fcd22a600e818a914f0b2c7554241814e09023cec5050f3922963cd834a91470dc42c648a18666072a44fc61d0c3e159244ec51b0849226e19e8ffc87131b7c1c440e18786038213fc3b904fd22662cb88a2815306a405442e186420b82446c3b72101219e01d892490c716548a5485f8766431241cc3a1209d20d62c3837890630cfc8e9471185761c4240fc56b091901b62bc806c90270a9c595480380b62d6a400c51323711fee19191b48ff30f0c89847f580b2458201cc03922811fc60249092828b06940a2470b834a1c2a379c1a70de502860d380a08e1b078c38642d383c60b4a3d4c3250f511d7e289875e8ebb0cec3ae47e98772427a3e5c03921f51f1e19491a0818f161406340938b0e024a1ecc3d922011ee603d88008f6f013c82d47b186823e347c485130ebe0724353817109591eae27b84330a591ea627f92028f4b13fc86492028f3f3f6c87182668f3b07040e180a31f891dc60b181c48ebf0d0436a475d8a1e46ba3aac31d055a0d1a2f8c5f50be11d263f3848c861b13fc18647178dc2142c2954711840e188440f470f82ea14c2284c50909f214aa384cb85170613c2343cff703910b967c486d70da6133417287828013027c01880088b8714440bb81c886a30ac41a844ef8a3e13ae0778f9287c314ac1e7cfc30da90e2619a861705523eba1b4c4050a590c3605a81b8860f174c33b40c7808e031a173c02d0ade1fc20d7c059212903862b69119213d02f67de91368127013488e409187a6440203ec03b0af6) (ReplayFast.packedGroup 6 0xfac37987810d2e0b34398906f03321cb405081450dd91cc637b81af043a30542cb80590bc60cdc3f68707220200bc37482cd054e0c245c382eb02e205e4517876915ed1bce39886f3033205cc3764bcb9992461a5cfc56d0d9a1624352846906da3ed48c345b1843a16c460a46f58b161b34352848317b21fe464c45b180b21bdc11190890dea2e7c67e8647022e16c25e3c5bd21721ba22d8c059211242b45e3858b06b6165c2f186cf09da0c5427184db03ca2f7c69685b119c2450c014808d1722031c69088990fca402c4ea8179180601c45e54bdf80b242248568bc70ae21a9c83785b5180601d45e58b91228600a25e5c059018e028c6908fe51132051c3f68be90e0e00ac0444b9f8dea1bdc02c8b9f21a200a45e58b2517be031c8828b8097bf441467c4bcb8dee016437a90dd173f15c42d585ad215a2ecc6748cd120de191c08b8bf9228601c402c802901122df401580a323262f7a37ac05921121bdc85685710dea1f943f6870700522e7c2d68bcb08262eca5e5c6f700b2437437a4b9f8b162e448af910f19c11bd602c90890ae2162c1ad86f70446087436784ed062a138c26d81e50dea16ac2d88ce11a1a1f3435d8d288deb2c9485685710b161b3c5cf85ad0dea3bac32b8602973f15c45bb85b4964b18fc44c46f5903e15c402780590b6a3f8c20984691796120c5cf90b71766065437a4a838b5a336237bc223184d07363af85130399097e36786cd06ba2a0a023c04704be069e0929044834b06940d38b2503be1bda87bc5ad0ae243da884ccd5197234342d68570a2070eac5a85101877645aa1b7c56906dd43ee87d8cb9076633c287dc3b7077a32d287bc40f196943c635984a8a1d743ac1d083ab197143ae66a83b7196134c632286351a61437e8188ce8a1970f341be50c78c6632442d68ca48ae31b3c36681e506b6162c2b243678ae211b41fa8366a18b16542cb8c6ca17f34244978cf0a16f31d464c90ad177533262b6856b1991019e0338050a16b092c80450af80be09dc02850ab8b0e415a854c6e123b542864c085f512ed16962d285af045d01462cb8050a13f101c823509b8dc21c5c2028b7ea12f185c7f95095866614347fc4c1f82ea307c7fd474d84961d32849c01106f940b6034809a805300a485f502b805a02224eac5a3205925d64ea896f085a25d24eac43b086a2bfa4e7c9cf13aa12ec4e243cf8a160f3a4b5c439087e25aa0b3c01702cd150e8158542a10706d43e18528a103140c0e250578a023e422f0d1ff0c061b3c2f050538ff642842e14fe9859a31da77fc4411ffd2f9e1578c2497bb2f742114b6389fe2f9a312c31f20ad01b601b806c88cb0c8c8fb431185aa119217fc62516c509b618880030bd60bfc13647a780ce1e9a3d2c51323e90c9619287a49c33386457384bd136d386626084bb137529fe19d8a7e9c2b0c7c8294c8b835a322a707c50b1fd214aa6e1cd93076636ba6a9cd531c1e386413c8e149aa7370c6a98efea0b70c940dc5057864a298a829cbff0371358e6b183bb1d31413e19985c281f3037c07c504d9782042c083810f1a79412627184ed084934ce28d84aa9a37045c08a8d3289bf137c68d4fa380f20e626e0c5b30ac9350e28687330e6a3e343e881cb021e14b2671cce31f46350c0888dc097bb22741cc423b8aca08ec5ee503f87560e1281bc54b073140d627384d9091140ce19281b6a05340a42858dd5104d0f3e1e7852ca05f142c7fc50298a16476a811c3f10841407600e800f01a137661fd8dd89ffb07947fe501b866a3fca806c4e309da107a0cdc083033540061dd8f3a9ffb07a41344fb792e2241626084bb120937de25e8afc9073016c41c49439f863eda494c24b049237da493c94312c1246e27a8af491f323e425e892887c3142c1f0490b9236242c3d489269fef0df400885648167152c0594ff186660d327efc04306f93f7627c84f714193f5627b89769f9347fc305400d801a002c0804fc3885a10ec4bb4fbb886a2b927dbc971086a2c027d8c4f909ea284a7a5cf4b1eb20ebc6d24fad885a28da7d5ced50b2a3afa7d4c58306f123662c188d89f47042c0838d38800b2d940024f8b863e0c744f2473f8e7e0722796c3990aae119a795c4a1082d3c0e2c1860a9287250c15089349e0313dc51d4e93863a223a736c45b208e101c2554e4389ee2bc2709c43b1601380613d82771d2537563c7852c9b8709ec13b8f029aa70a047964d2f8a1a0ccc695c52d0e7e072a693c7470395347e21d84351525347627b84f51621096e286833304b5346e27384289a2f39b46c2818f1c85344e18e893c8dff1bfc17648a9802a22a2350c5050f8d1a6635086989a171ea47d38c2499ff16048f6860299f70b3465b4cbb867232ea3a6c08b0e9a402267bc5050385061e038818699d701dc7e74c1399be304a5c9c1f51725339e31d8da898d70cbc6354ce39baa358c0828e0099bf007400b810099b7107420983dc82fb0ce40be40fd81fa0a62667c1d70595332e2c086a48ee3141419480cb0ee11b6619d86d8921b0cfc4864a0f82ae283a606c51d21091a7e166869e97ef0a047804a5786360b8a147caf9051e2c8c1598c0c9337146c3d8428f82de0a3c1098273044e08741148d771d123ba474b85970ade06bc7cb87e50b7e0f0c76f45f386360c7452b428f95f2)) (q (ReplayFast.packedGroup 6 0x31a48578bae86cf0a7c6f78c390142348c2b98e010b1a163c1ce863f06ce3a0465c803b24210d9e1ce80a1076637e462e836718990e7600980a106260a7c18082690d9e1b346288cf504960fd43218a6514da221c1ce8679150615922c7c01301420c4c14f830104d21b3c366858f0aca233c6288cf504960fd444348cf83ce165c87d8c7107ea233a700c6c5187137e631f85730076092c90b4d2399f234541d986c50026345405086cf0d9a16346918df90b1e165c2b281e718f937e60508c550076035c6844def8d9230e26efc24d16dd37560508c59049634826a1d08b0f9932c613c8a4e965f04bc5d84975820e057a477c663084123a601f9006919b1f9c8c348bf85f2070245bc333063e13e40dc87351a862cba0dac159036921de159843f1ff1057e124815e9043004c062882090b7003c838455f8abe216c6f983f51bdd216e1fc83fb1e75157e7ad8df907ee3d0a24cc4991d7d15260ee857b007615221e2c63507890d861568c2486bb10ac6ea401386ba004c4ba88ee86bb32c442d88cd0abe0d741b084b7116e23a418d850b066a0d2c3c88f89020242a443b86a72081157e466855f10b6142c3e78f8921521a9c7c688bf06ba0d843ae8ffb11d2410443b455f8abe1c5a6ecc4f90e2e10162028b869b830c6c1a541019f1a3e2429881012151131e1a191a684b7096c263827b1c1d2e8628e8ba0970f0c7c5c34d2981b234a2698c6dd067e425a5fbce1717ee3ce2696ce951dde0a047044d299c022f4a676c0c904cd33862288ce08043142c0104ce98a1614b2672c3410b8533862e8867c999b174c33e4cc984a209247914cb981423a041258c9491af0c4c46b4cb1802623ba5e5c6e1203523ee47d904e86a30d44232401b897a006a0f6c24b03d92e860768ba092eb1b84466496b87ee0fd46ef48f58c062fea46fceaf1bb23b3246bc0a104d1224e8278f8f243921be27c831f2129211e4ba843312d51f7e3d987d48f8710141a5455f89ee237a2acc5290f8611922a8c0c9027514be1b28e2c87bf11bc719435f874635b21adcfa7036d0d463e1852e851b0cfc707410182e21a9c2574021886a14b200dc1592105004e8ec8cb11796145c46b855f0aa20d7400d801306be0d6c01084411dfe0f7c21087df09e6140c06c8603019e1564080828d06a2089413545598abe110429e87df0ab240ea1a8c8f5108e237c4378893086e0d425e5c5170abe15641ae835f089210843ef80f10c4d1396272853891af2f2c46b835d06b611041ee4cb19796235a601c4951cc52f7e78e8ef904a237aa5e5cbdf17960d741168cb1073e300a658c35d06b63acc1d58eac98f71464617c5030a71300e1db8ec097bf2f2c1168bde97f32fe476a4bdf9daa0d6c5ef8bf987423ac25f5c59106dd2f7e1ae8ebe97970d6c5e58bdf075a2fa61cf8d6497bf0d746b38bcb06b60d741dc8eac97970d741ad8bc79d623afc1d18d6a97430d0c7c947df8a2e1f7a5cfc0b523492e1e19a834a96ef0fe475a474d8aea1d324efc055021a0f04044480380b600b44ef47f98ade16f23ebce9f1ad6042c70240af87ee02ba3e5c67904d6299a396c72d1daa3b241d38ebe892b125473084971d89125624a84931cc911be2378e2d08da38ea237c47108de3ada39ec487239e1222398c57521691cb63968ecb07563af2396c3bd074a3b02385c56f10c51bde2ef8c7b0c051bd629b86e68de7165c08b8647178d1bb627684e320250d9e1b38fbd0fce442a374c05900a117e613c81ae8b63044402c914e81af421c7da80d68ae3018486645478b2a200a145c6cf05162fb2258d015169a0ebc6684473a0fe42b2235d14301190c9e36786cd06ba370217bc3f5162d069632386331949028610680a0833343743e640a1981e02841108b3682e72d340a2c3bd16a1028637b80a1028a0ebc02c84b0828b02847cb87e50eb61c1c3ab8fbd0dee165c10e86cd033205141b1858b02e61a9437a84830d8a0694678910907823a320d2c3c30ff21f5c5f541738ae206942b5817319520f04882414583320bdc66481448333066417b8327191a32643f48ca8864f33242cb91870b760f0c1dd863522110bde36685890d4a11a4362832705ee3232193c56d0776429217bccb9199a0f0c3eb419988560d8c17b81730dea1b140cc85c107363f6a17bc59717423f6a0d2c1a5078216f432390c6834b325466885ad21da33f20a2c14507820eec65a41458b2e16f40a28c8d0c8e32d20a2c5970b7a0164017838b011210dc64a8cd10fc2042c0d28cfc8143016437b821d01420f0c1dd83af02890b4664a90ad211233f466881a5883a2eda0ccc6451a6243dc67641738ad634045bb8ce4828b3264844910881431bdc10e85b1182a02843628173028a1f5c6664173805e2e7a050c6f70b622f2c0a280a1185d051602c821d0dee16c460a87e5211242b46628baf083a443c65840a180b2087437b85b1182a2f2c3f6870700521f9c7de84270fd633240d78275215a165c2f1833703be0d4c017838b214a1f2c239846b2202421c37481a5022e0aac15382a301421e8c16886810d2617e40a283ed0dda05cc3859132828b1bcc20182f70f760c9c39e81b48143087437b85b1182a2f2c3f68707005e1f9c7de908700b2440466490a508d61f2c1c583530052203c0d78275215a165c2f181df0a8e) (ReplayFast.packedGroup 6 0x3182145c05b181d09c62c880a100b2178c7cb87e5103e06943628c5c834b15bc1014173966e009c0b940518502017c0284173844e30520aacdef184d023e6f78027011e327467a8d07077e089c5aa408f804e0554113808e82ab05cc64a40e181c2327464a815502e70ef464c415581c232740508c410ade31942cb84e306121b1435f85bf195232b43f387e51fae3e5c036906f17b22fcc0a3857300d61e9c0c28c91083a3e4a070c4e309b6198437a40b3814215bc2b58c5c812b461c2df8593190d023e0b983c1078633c202dc0271872016c60a86610515016e047862900b630e2047cdef004e084c8068ca5193a164464a808f03ce0c9c10b8b41012a32342c18679161502560508c410ade00ec8a483f51942160465480e11931023e1098c9d192a0f0410b8b4080b7138c26d86f4804f37bc61c86cf053e02cc06b802700b6160c87186050c521954047821709da138c26d84e9012a2e245c083bd0e11025614f831306120a5c0508155034a3a0404a8c50834b303c124827914a105560508d1918b232042b78145a2ee165c907408f9bde02cc02d90e318721b3c14f80d70b06181432a80678142302c6168c2722d22daa02dc0b3004e0554033821700b5019e02184e3061213ac04d405b828a37bc059802700b60a7c06b83130612023c1398297052a183c06c841d034a0a7c138824b1a2a337463e856f0c8e019a047cdef0166009c02d8155028a010c14f80d70d9e0b441b39049011e183c2d6856f0c4e18a4258824b178642bc63e44b18ade286c8f488270e8e23448578c0e86cf220c2d28a6885a305140aa80b3004e010c14f80d709da138c20f84210c1e036444185a5034b2f3450d41558dda009a0a2c02709da138c8028def0166009c396805b053e035c1898309042e051467a8d1518f2092c321808f083a19e468c82971961023e67a8d150c8615d41258c79177e09dc02f810f056a1db43b58fd70e26023c8044145842e051463883bd18e9051602d856f042e010c14f80d70d9e0c4c1848145052a41242d686270c5205545db83bd177505562cb8472828b0a7c1898309083a19e414b8883028a069431f8cf8828b16945368a4f04f2348467e83f91721016e14f80d701423a04628805b012b0ef4626405b89d213b405084e309b6314404a90e918aa15a4740901f053e0c4c1848217187a42bc5d3841d00b619e46ea829704f22a5204ac0a11d020e9c62a856910c61f9410b910f1879016e03480a118aa3a044438b6f07f22992013c0b31bde30e40508145012a0b441b38e81203e314462a8b3b1892045c02d8155004e1fba1b3c367096217ec3f387e51fae402c23f8001005a43345a445fba20a33e4668863f073b16543fc436799ea34545aa8cd9022e15d41d4880285a30a7c06b86cf0b06181432a900c812b0a7c06b80a10d9e0b442c190e30c0a18a432a83671d022cec6248b6f012a31621b3c24917122e045968b7d022e1f22168c29f014209c41ce811705a2315468a85fb19b90b461ce85a500920284125864318a2312402d87ee828b02cc6f78c3901420d9c0a2839d05a231441258d14873b028459d824b16b10b4661c8def01660d9c0a2829f04e20f0432380a1045e01ec2d98b0b21de3f3a138ccb919f105161b380a1028a09c47408cf9169a15bc016863f08fe3f5c3f385bb0b261bda138c14506ce0a7c06b8b370c8e0a7c1e0811714ce24cc8108678828b05141b380a118a233d468a8b550c8615d408b802d20121d3c3b782b50026012414f80d706020df41bd85530a9609c45df807501461e7406a427184e609dc63c807b1f9d05161b3829f01ae16940a28cf51a2a2d545c4864307f2045c536893504e219e20a2c3670b4a0a7c06b80a105a20e740a28b2c873b191c14f83c1022e0e720a2c6470b4a0a7c0508115073a0f040a245a5814216946ef8c548b4b092c1248b8c873b1f2c138893285a30e0c14f80a11d0233e45a68b810c7e04448bb815f0e9609cc7cb82d11f8231c2168c05905a10d9e14f80d70d9e3c0a06bc0a106260c0413390e311ad02ce6f78c2706ce0a7c61c80a10d9e02cc7408cb500760e7467e85910b4a43ec30585811a02035c67845a581423a0465a803b048611fc7eb87e721f643021ceccb50caa0e745a685a50486182237bc6bf1a05169632a80a11d0200ec367847f0ea6180c7ec85811a021fa4678439d873a02841898301167102ce1b3829f187202841898301183202cc2d2865516720e76376831306121bdc1ce8887807a220e091809a8ddb01bc37645a5985a0a4c2c883b30c8e1b3c05787f90fce3f5c03982430c1616042d2913b2091169601d84ed09c6136c2748b9501ae1c22059cc3906ce30641d98647016616945ae8655161516960508b3b00761b3c2c890c10fce3f5c03982430c1616045af80d716a102ce1b38c1901660a4e0508c0a8167045c61c8def0b1e0ecc323829f0d9e02cc4b785a517da0a4c09e45a589da138c20f842500f616cc0788fce8167045c01783b30caa30b486087e70fda3f5c38380730112090c02980b309da138c4b891df1f9d163e14f8573814208ba1cec21705290d9e6f78c3901420d9c1ce86c50b190e7665e90fb002632f40508c451982092c2ba8cb50c8e0c4c14f830104d21b3c3668a6514ce220c1fc86790aca16945bc902720ee))) (q (q (ReplayFast.packedGroup 6 0x44011801f02d6286c3f181c1065203422b9d1b30d6e15ca425c5530022212c1c08eff1096154c849484b919224cc36d88571096040c42980110046007c06780d10a060ca40e0816b0d8a46ca429c8e51165212e49986db0206004400c80230a2e29640d485030fc61cec8ce8eff1ffe0c0404d8019004606147368853109602dc69c8ddb1b9e064c42b484b909621fc472888090a7230c42988e5115d29664998011004605944ea8a4d8d8a122a4eac023002205942a985630d4a215c4ea88e09267040c49985170a0646b40d480110046158c8d4816b0fc6119c0e0830106523fd427849339266286e011801102ca154c2b186a510ae23847f389d590ca0f7a4a0c6df11e124d62b085530652180c7fe488b855a0acc44549338a2e46a20bec6af02f92396472831b11263fa443848d78d5e3e72467c09b045d2336280853490cb05640ad8864913f020c5cb48878a2e110429a488384922172430c72510c121f61918c7e904b12a425586a702e2209243dc0d1037d217643f884b02ae217243cc1051aed207e5e0904d1a36351c0888dc4902f428449e47bf8536310c0794015802a002c06747b390fa07222acc4c10ab11ce627f80b51c29133e27f8159036a0d9439c87370f661efc1ff84cf08ed200e19882a11a1503e619982a7149a03e23fac34310391fbe27b843521291fa607790da8f971b9c75547c986ca12fc75847a18686004a3cec365078d1db63d887908ed72e0c21181710c1e2cc239fc2a120211cb623181810959142625b85088e4f13e438b46eb8a1a03e22e1c6e11b8111e623c86eb0b850f8637083e08e130e34699435b863e0d6c5c3465d89121974242419d833a25b41a546f786ca0ff237ac0ad0e75004e28c881d00260752376c4410a790f8619a83e08d0f05dc34346eb8f7e1d0a34ccf9f20d11a4e01783b500b21baa30cc0a3008a004a302cf9305f2070a2fdc5df0c1516b601b85bd217a1f9c0ad913c8b4b01543d0459f8bbe16b40b9458f8d1211ec352449f866a143c8d8849e821b3b44704810d1ae913d627a852a8b031b9466645738a2a43622b2c817235113ae286873f0a5112c62bb835300e607cc34985f0824f049c822401380263e52246c0131fed08ee009823a88d7004c34c436f8026318a1b3c01317c10c9e009889e8617004c5e742d180262a9a079c01301e50a4e00989408517004c185427180261e72131c01323b908e60098f86834f004c7e241a5802608e20b9c0130ac90096009802482ab098c0d3414580b2463402940e58086432a06bc10d202d02f6323811708d502ce0598be91acd02ce1dc83ad1d5902c6021837a812b159c1c2408f828e00fc05e4067821e039202dcac514b217d4567402782aa023c02d829f014237bc013807f045d014e02c902a804f023c02d80271bde30e4029858f012a03842078066812b103c05086c50d7e02cc2c780e101ae02545cc8c87028a318204ac40f01ae02cc14f831306120a5c05085930b761f9c04a8fd7016230f206bc6350c7e343469083b7125e331204ac59306260a7c18080a104ce01bc059840f0fce1f947eb8f97215a035c2d2809502e645dc8048b91000242220b9c1df0142316462e82790bb61a0443d87a281af028449780d7228e10445d340e180de2cba06bc4ed09c6136c2748709076e2de204ac0a118aa45dc5978b8c80a7016c047829f004e30e402980d70d8a02cc07090eb218a10ac0508043125e02546248c6d19ba18fc2dd87e70fca3f5c7cb9177215a2df45d9812f208902568758043218a0a7c05084ed09c6136c27483ab189a025431f85bb0fce1f947eb8f9722ee42dc38480691105035e06b90ea812b42fc875405380b6023c0138def18721b1435f80b3012a1f94805805321be321a029c58f014202543f387e51fae3e5c0298c4918da45dc8568b7d176604bc01e902c80a7402c029910f18e9014e05084930b3e27540298c3d165e02c68bb8b72811f016c14f80271872028435f82170162023c59d8b61169215bc2c980e120ba2d443f284932016403a047c02700b60a7c058808f02e502c61898309016105ce61c86bf0142302c61a8c1d184615bc847908b091903868818b48811f0f0c1d78cd480b7305461c80270526016c33986c50d7e023c07081a5044e05ca0d2c59707860ebc0168cd5081e34340d287f508222eea0d2c7571f2e3f5c3f2900906de090c3048d0882e7165c61c86730d9e2d7c5b08b510d020eac1db8b49168a103c5ae81731fae1f9c1b7887916b105ce2cb81dd00da2ccc0268bc916b218ac2ed836f0fce23cc3d140e18b2e16fc3f387e50fda3f5c7cb870701c2089c59b40e180b200b40d7902b08fe09cc0818fec811f084c607402798720554013805b8d8a02ca013c1731872016c0478155034a303c02c80a1004e461c3f387e50fda3f5c7cb8707035e0cdc35f8c61165200b40f9847f01160b3465b877d05d6064c687402782aa016c0478c0f119a09c4070815500b6303c2cb81df1fae009c3d14271811e2352070c6ab0349009e61c802700b637bc070808f02aa05cc6078597014216fc3f287ed1f2e1c1c0d78619046a33f462c8b27005a07cc23f89df06421c9a0d2c17302aa023c61c8def004e016c07080a1034a3164640856f00b2080a0d2c17302aa023c61c80a10516016413881a50d7e) (ReplayFast.packedGroup 6 0x1dbc03382b5013a190c3248eeb1dee007c2be86c30b3e0c4401243cb8486092c4634087810a3b140d78d7507a601bc2d38ed100be03647778bdd0c720fbc043824304963bac2be860a825f06bc6ba80331bca00f402f80851d8a103c0978eef0b3a42243ab8fd700e6090c068809d103100ce02f857b010a3b141249199020e027c3a580331f2e0fdc8448884835f0f2c75c89d511863b9c1e58eb90af600b402c80851d8a06bc70484111da2045c449869314923bbc1fa8243118f42c477541af821606ba461c3cb1d7215ec0168059010a3b141dd87e10de622164998eee879701640428ec507963b9c2cb8885211242b4777841d1c11221601687571f2e3f5c46391770e620e6c2a0cde521c63baa1e5c02d00b2021476283cb110a230c70482770b4a1c143818fd71f2e1cc41008eeb0a82438c8a38de4918702147628411083a3b444498eee910b3b741df88c31da106be13b80851d8a250439880731dd6090c0d788851dcd06be02c8597077606bc7cb88c6910b42c4777888513ab0ee476e494180b21d2c3a98f970e0e42242d28eef076a24ce2078ed09187021476284111c12456c6f288c311cb103c77748c38b3a4512042c085118635d41d68edc918702144618eb9073e3b72461c3d9118504462098eee810b230c042822d1ae9021601688e51da202146f281112145239601688e1822e428a042c02d1186456c75c857b221e1d2c39890091dd6090c04248c39dce230c77383ab1db9231e016856f0e061d2c3f2808920120ac42de48c38ade414241fc647107d22c6037809a915f104414c489b80de22561e6809a9127045c442c053204a2212046c6350b22079c08b83c122c616f402b87ed1cca1c1c30c808d1c7a222e0ca8edc910706540c98e3d0c323992440c00f0016062a438c6e1137d14c618f87910f263e3439a8531032206da416ccc91bd90a5e150829689c3138441648558636224a070c3d101c106d627e81b48053016401448538a1a226a3e1c50110a91cb628e872c8ae314048d94563874e15c213fc30504fd0a5e1988b5a84770c9c11d4293863631aa145c31b192509fe189828a83d7116c38441b186660d82076c7c30a5502fe14f88531c3a09dc783401f803e02fc464829f03d20794076886f11b621ac27f88ab03d20a7c0f2886f10d60c7c19888b318fe215a076c8ab054e210a00fc8c9017e07ac0d880ed002207a40f2801f053e09fc17c8bd484ff03b40f381e9053e0a5c311887083d715842ad855303ce07a42b181eb053e21ac0d483291ffa180c13f82970526195461c427f853e0d0c439827f063622ca076c1e903ca0a7c437886b053e0c7c076921d0f221e4c3cc8f8d0e6a1e3c42b84e509f214342988f81032214aa076c0ed10e521c642182b311e109fe0f3827e90df0ca4676427f84fe487205fc29f017d2196468827b23d121761d58ee890970e0437348419282232205fc0cd110100ce01980bf201120ee6948bd31c0e09e46ff469f8d221a7a417c2cd14ad042618f83330a1a21bc1a6810913d920b627384150951203e19a880e861b0c8c186480f8dc240ba34cc38d0d31096605b82588e93376c6eb83b71bb91c3e18f84ff036d13961c088ea89bb137427245fd866a033436a829f185515ce07785438892203213fc7911f1a3e2443840cd83ce004400c802303ca007c13f8573019a059438786c50d7e1b242a1822f01360e6c3a48e3b1c6a389c71e8dc90af217f48a6474990ba0ab4416883b02ae20ba387c023002205940f28e891d5638fc4418de68a873a9c13f802300220594715884108d2079473e82dd0a8601b213fc57304fe11a4445870f10860ab4447470f83ce004400c81e51d563a9c73e86bf0d9215e4754822f1d421a0404d86950736203c3a4457387023a4c4478857116623ac45d8573059a2dfc3c88f8d0e1e21cc07688ab054208cc60887828ae70cbc198886501da225213fc88b0702079c0f2827f045e008c008816b0aa615cc421809906fe215c470884b07bd15ce44788eb10ae238415684bd1d3d09fe364822d0bae154c008837f004605ac2b98ebb1c7e09fc76f488b8aa6158c35284690022079400f86c50d8e22bc068888a915f079c0f2822f0aa6004404c88af025e048c1be8e971dd23aac75d8ed310be382a457c5530ac61a9423481e51117429c24188679d12379c7748eab1dbe3aec124886690ff0c7c5ff8bf090e3234462591e890d336e473b818f1cb12196199832f10e1215628a8534909722cc0ad88e081db079c0f4834301d92126119861705c913d625e84f49083210442488549083219442588b0906721a44458833055e2102434c83d118e0ac444048538c1e2fdc13d82791c21213644788f10bea236a14ac15710ad03b60768294909321340ae88489097055c43443818702210c8f391bf14350e068ec83808ae707946b28d4920c235cc23a88b0816702cc5e3448d8a063bfa1c0c84b0a3206ac4998103070214dc43f88af0db6009c1c085610ab6154c2b1848d10a6427c2b948af8206004400c887f1096146449983810a6e10ac36d85610ab6154c0118563003e1234429818b21e6075406c82f9065a230c49288ae918715842a9860303d207947fe826f053e02b408e871f0f2e22cc6e088c8915f0594526487f9dfe0e062a980110702140428189d490a7)) (q (ReplayFast.packedGroup 6 0x165476e80771cca350c2404077805235d403b820f1d2901de0148d75009600ac0a380771de615ac035839b005a1e9c762407789063f4a016c0291aea02441e6804b1dcd00a60148ee7005a014e1118e86805b00b401580291dce15fc026841b06fa3b141ea8ed100a63a542d180d7010a3822029c02904323b9a014c02b00960e6c0148e9500f63b142ca80931de63b740298e8705ce1f340c987e51cca402c03b816d1fd5014e014820d1d2900a6045805900960e6c03f802b00523a1c02980a307923b74762809303323bca051ced100ce0432014c04b0736087475480291bca079401580c71dd615a4025839b043a3aa431f90af1c1218647328b250fca402c2cb8edd11061204091408b8b2e012c1cd80a3005501ee03d808a81471c1c04987ed220e3bca045c10f00960f24768808b1dba16cc1cd829f017a079c015804d032639940a391e5004a082c7e780f30479022e02583c91da23b742d9839b0056084c75480bd032639948f28419041644b47c9405781263bca027c20f1d0d012e0158f9b1de615ac0258e8703ca459c234821d0442083476e8ea91aea3a541e18059230e1f843f287eb0fda3bbc7cb8fd10e0e42b40148e091bca107430c8883092a130a025c04f1d2a085c6ba802d04263aa4025802b186630d476e808b1cca015c0c9918b0e9a1502045c1e7009a051c8f280770316009428e86ef07e211f2027c04b00563e6c779856b1862165c0198ea9044e35d401680591dba461c10187e70fca1fb47eb8f970e0e11fc0f9820101160b6416d83370466064c89a404b809e3a540198ea9044e012a027c2170097044c6ba402b80563aa402780a31dce00ac75480e51dba012c6ba83c31c7a15bc08890d51d290446015810f84263aa2072c5970113084c74a404f843a3a1a025c04b005700ac072803184423a1a015c0311c12028c7738e3d1aea00ac087804f1d8a044c2088d751d2a01647738ed1022e02243818f970bf20272027cd75021e3a540518ee71c7a00ac1d7804f11c23b42027c0a31dce0ebc0278e3d0056028c7738b8b1db9013e0518ee7006238240728e871c7a00ac0878e95009e3bbc2c585691dd6195c85d404f8b2e016402782790fc216c42b48de51dd60994093410f81ca083474340e5806238240518ee71c7a00dc019856f1d2a03946ba812b1dd6160c08787e71fae45dc23f8de50486012409385fb1da20234777410f9aea3b9c0928ec50e16043c7688635022104966ba8ee7024a10740a2412b9aea00cc74a8ee7006e18fc3988fd70fce043c76281250ff216448968eee824b0f042088ed0821f0ebc1ce40e59dce043c7eb87e701ca3bac31f812502563b12092ceeb1dce107409740e58ade160c4978ed110c60394762410fa2ee11fc89c8de48063028c77380311d0e15bc08781251aea0f341eb8ec51da2158c8458862824b043c1cd80311d0e028c7738e3d006e169409287050e0e3bac7eb87ed0b0611fc12185fb028b3bbc2c886350ff1043e0188e8700663a540878eeb042e04946ba412b8ade16542dd412581463b9c0188e871c7a00dc39887530e0e1694089c3c31db9043e0188e8700663a540518ee71c7a00dc087827b1dde16bc139858306fa002c7e7410f821e35d402a810b02263bac8718de512ea462c3238635075e3b44777840f1d89044e31f8731049604aa087c043024a379487181131dd63b1431f873104961d3c7eb876f0fce0ad40878ed1081e04be5f58eee824b25d431f90751dd5044e2ca856f21c63bac31f920f0e6100c60518ee71c7a162c0898031005637946ba820f1d2a42b43ad87af024a3b142b18ed107ae4272089c1131aea083c0898d7501463b9c74a90ad0eb61ebc0928ec50ac63b441eb8fda824b162c072411381463b9c71e888b1fb60e6c08981239d8a0f2405e8ed082273f6c1cd91970e06402c02a90cc81af0ea406b40a39dba01a4743811301463b12089c04f0835028e0348e87044a35d41088e951c7a06540158059075a4262034c06904323a52043c1410e5102160338ee700d300cc1148ea880cf00cc75480671bca028c09287f11dd618f40428d75010e01a40198ea9024a01242cb856f0b7a1f9488788951d8902160338de500663aa409280a30fe23bac31e85970ade30c402c802d0782226437487e70fca1fb47eb8f970e0e11fc0f985e30116093c12382cd066e1dcc3bf8f9d03263b72033c0d9006630c40338d7500b20f0408988370289019e019804b844e3aa2019c0851d8a06bc6ba80331d720244773804b1da2191c0338e09083a3bbc13c812f0206048c0af8de4825f00cc75c81af1aea021476280af8086226a043c3bd1db9019e0d78d75010a3b140198eb901223b9c0258ed10c8e0f3413b90ad12ea043c3ac8de50ede438c15a824b1dd5012e0d78d75010a3b140198eb901223b9c2cb856f081e3bbc31a804b08e63822019c03300ce3b42019c0331c120214762809d006638240d78d750b3a18e404380af1bca44ec1168ee6813b1074777408787623b72033c0331c12012e04284111d8900ce01d80851d8a09dc02f8033021e3b442078eef0b3a42243ab87591fae1ffc39880731dd6090c15880671dce012c76e40678afa19948938606806706bc6ba80331bca00f402f8277010a3b14037812f1da2217c7738087079601cc3a5874f0e26) (ReplayFast.packedGroup 6 0x17401e82951c55019e01e805d803e090c0664059870200ea02bcffb1f1e3dfa025c233050900f601e82c90095014e4b58dd68097012c02986db0a7a011a029c04b007a1124023c04711d5012e029804b007a15842a986031dda0b0c42640538096212a027c8df12d62dda025c2c90079011e46486e311e100ee01d88ea807b011c01e8843119223ac02586db009d012e464804711d620ac01e862903ce076c0f2804b00763a5c7448ed30a1619c433586631dd23bb477885970ade16ec2ed82c50fce1e8c44785fd0d5622ea025c04b1085013e33986690cc20a7c0f381e5066a012c7478ecd1d023b3c15f82c51156223c14082510e423092025c43511b5011e8ec803d91e215842ad8841007a21cc0eb88ab0c4e185c4258ef0807b00f44208843173a0adc455404582e2297a01ec84111920b2c74981d710e622ec64f885680771b84464403188d600c201cce0b10f2379a019c45b0a360e54878402d8a02472a00ec6230ba60afc00e86bf0cfa110c225802f005a079400881e7119d00be10280fc805b0afc2e98623003a1afc33e86bb03ae00b4018803301ee0c2411e402d857e174c311801d0d7e19dc35886b304c619f422381d708961aec22185eb000618a422d851b04e6034c01c803b02e609fc36783ef09e200bc25584110532085c016403b81a6116c28d82730b0616142458fcd0956104414c821719c600ec01e8ddd1bb6375c69c8de3191e378201ec917007a3acc76a83b91ad900f60af8d628077034c7418e7f1d0a374c1db89168073379c7558ef51de23ba42b585910b761f9c3f28fd70ffa45dc30d8e890bb216140b940338a3606a42828f911f9a39b2018c505034e3e4200ec2bf0ba6075c22d851b210a12a48348397003a1b3c2a682ff0bfe0fbc11f85eb23be000c278802f8a0a034c28085eb000611a419590731f9a052c18b9075013607ec245822f0d8a0a44433802d99c625a4370897e803b075c28d908508b612a41cb802d072a11ac00e814b08b900b60118184803b116c28d84a9072a0e5c842817120d20afc2e981d708d605cc36586db0dca41cc7e681851f22122c81a801d09e614142c1858b23be033c877826b013610ac208822f19c607f4016850b0a5a1f3c3e887350f62242a016c96512b60a2c4a9402b8cfa177c33f402980ba027c378400180963b9c0148eb900020edc76e4001809600ac014800107ce00046ba80291d72012c773856d005a1c0c383900b0fda151c02b402d800235d4015804b1dce00a475c802d08220e341c88edd1c12015444691011c7a064c7f58e64805b00a475c80011aea012c03d8ee68003012c77380291d7200b474a8edd230a00ac0008ed107a23b1401691111d2900060008eeb044e3aa40168e9500663a1c0258ee70b2e00a475c864703fe217c6f28e0904ca41da000c04b1dce00b474a8597044e3aa401580291d7215b431f85bd215e1f9c3f28e091f7a443c76283d11da2400c00087e1013900b61138ea90056012c77380291d7200b42ca8ec507a23b440178eeb07ea07b4027402f80963b9c1138ea9005600b42ca8ec507a23b443238edd0b223bbc0148eb90bbe17043f38fbd1fae083c743803b00e6421c1218c4f1de500b61138ea900523ae40258ee70ada00bc01686350c8e3bbc768840f006201da016c0291d72012c773802f0ada16f40188ed103fe37943f38fbd1fae00ac76e80391c7a00b47438073048600f489b8099203900c60148eb900963b9c2b687e71f7a0db423487e5201600ac1e88edd1d8a00e42408e3d1cca023c0a38fd31d0d00be0148eb90076013a015c0291d72012c773856d005616fc2e0806901ca3b443238ea8805701f476280291d7200c46ba802f00963b9c2b687e70fda3ef438380591bca00ac768900313be3bac704841d1dde164431980451d521bcc0468e94808b00a475c804b1dce15b4029804702aa440474380450b5a38f2015c0311aea1f947cb807d1d8a019c75480530822103c109802a80cf1fb4383807d1d8a00a40338eb880b3012c77380291d7200c46ba87e71f7a1fb4383807d1d8a41ec86780591da101f60148eb9006235d402588391dcd01ee41c8ec480d300a475c804b1dce15b482e80578b7e015c7624067806235d401785a500b31044704405780963b9c2c888e480a7016404440318062085c74a40318062012c77380570fce014a02bc0291d7200ec0258ee71fae11fc121805700ce1824775406780ae012c77380291d7215b401d8fd703e611fc7de807d071600cc754859703be01fc1a990030be20fec2fa84b11da21164167868502661c8c090896e80af012c77380291d7200ec7eb847f0ada07cc7de807d071600cc754859703be01fc1a980571dd6400c2f883fb09623b4422c82cf0d0a04cc391812112e1015e31480331d52012c773859700523ae42b686590cd63bbc768854500a2379489d8e0880a700a48868eb8809701a4029402d80523ae41b583f507ee3bac0638de480573a547778d2d22a900a60148d7500563b9c016821b1d2900b60158ee7005235d411582251d5200cc743402b80ae3a1c0148d7500960f5c7688edd073600b47628595005601ec3f2900b0902158c7328e0900ce3a540f382150c323aa441f8de480f7015c743856f00960e6c0168077a0ba3b1202bc02b00ae012c1cd802d1d8a))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2b7c7bf87970e3e089477f8b0683331a6c408823c810f140c043406983320dfa014c0690051091e0348548801301a4004423f80d21e8a11ec0690f0d08ee03487dc809f013c46f4239816a10c425f84ce8457020c65f42258106302210ec1931ccd046e468919b0235084e3a288d08077108c212838f07220fbc03b803b206907f61b28eb103f745ec377881a822b045458f419b8982066a08ac1fb12fa2bdc08a81fd1641082e1f88be4840717d405b829683fb1b8c21f8203154a0d0c07f820b14ea07f4109421b8c1e311a109d01b0c1e3f2a105c2b3087e07f404842039a6207f627b8b12822b2bdc08a8aa503fa2dec5898a7509ee08061568090822b1b8415383350a162c4c21a84f7022a3fe20ffc1d7154907f621a8b1283f72c7c5208af70dc2274c0ddc115193e2b7a08ac31b1595042645b8109020e0454697419d99763fea0ccc00f08cd05ce19a82a91f0a20c2034c1730a16066403484f906b20d5c2fb87d10a5a10ac0d091291046067442885090982231446088b90676044a0cec173033201a41ac83570bee1e4c5c3410f8d661ac401240f388b6266a044c331021d01a6034819d11d901d619480c9038901460dd8163035e0224028807501e507b628e803d03b107a6216852c833b21b40ce81e903d907ce178889c83db238c25e885883d306740f4887510b2130425b88d511ce0d548f9838d0dba149475e844311e507a60f488e7096e21620f4c0a511aa130442c41e7819e03348358d3283cb161c35241138daa1b5c353860f022502a61668824814b147422d8505035202a47c881c1090e06fc35182f906020dcc2c781d5014a00f2054c51d08b605840b181af015200f4011839301e506be28e845b0a0a06a40e98f930c0a00f418490c281d3147407481d3035e18120cec1730a16232c370819c83b71a9c06741af818200f20d3c0ef058e1542075c2bb21dd03a607580e90045067645a819d09ee23720cec31b06b20d5c07682f3225106660b986e11195062e373828e82e701a4476416d8dc20d2a0b2c397013501a603488ca82bf020c0ce41558db604be01384f080d301a446e41238dde45ec840408786521cec06181c10196021a034d1d900d223ca086ceb1016235aa07ec37b06f2002c81b406980d204342818517116a0c6c29b806906661b7c07e85030352145c013851303460d641ab8449108a0acc1a687911f1a134c62f84fb02e2238c73688e7175a22f203cc043116101a6091886d10ea055409784fb11c6131407e88d5085e140c1aa815f11220ca439d91c501861dc40e0903d108a00ec42c806900d6020c03c8d6682bf075c45685f50711055643a812310da140c28c87b50f763e243b28155112217d418e815f0c0a075c07788ad04b221120afc891015a47840eb88ac82ab140c194873b018607040658087002622b419686df0c2e2e6c36988e70d4e00f43968068825f03f446a842f06a60d5c1fe83ff0bea02b439d8890824703f4091842f11a9048e43a812f0dbe0c7c1aa8123108a0cb41a188bd115a0aa430b834d0f22112407782e51d7a380c7e0827d1d1d048e097887509de2112086c10d11ba1b6c07e886d11aa10bc09191c11089052e18f90c90ff5043646e8513021a21b208cc2b316ad043627f831f0666068c1ac83570f0a134c41387990f6a0d3408c91e881fb043443a814b01fa232c3f481710ae6183c1ac8355093e1abc45e414b81fa239c22780ef071a1f1207ec44101f905160bc82928267140c194873b0112070207ec10d01fa21d481c886c81fb211429e88cb11ba048c21b80fc825f10dc091412b871a34cc4a38b8308c2118c32d8cdb00ce0dd402c41278a32140c29d412587e20f741f280430079048e1a9835714a613fc5cf411986a60d5c317863907f9043637688590db6043447388cb10aa22d2086c4410219045e07b80d9039620043a386a7104e179c2208113871a40645dc41118a0614da087c2a716ad043636d8eff09ae0e3483487c50d4e036440040fd8dca23ca07bc38d0ed503ce28e91c281cb0cd4119831d10c1035e7098b1481a73e347c48864819b00cc28281a9071a0332067c0330a3614140d4845b095241a4066c397004e411c1f783f10021031e3cd8f7e817b193c40491e8814701d43fb4053925220b2027c04f00a5027653581b8812713dc0104091863a203a047c02302ca05ac0618cf6811b0ca40e1408b811602344c3815d138502360ab815b1405022e4f889ab02b22af2018c2dd0d3a07ca008c011006102260088618810f00443d040138022004a042c011104101f6008825e80f7004411d4077802211aa039c01106dd01a6008836680cf0044193405d80220c2a02cc01105a101460088270808f0044131403d802208e201dc011034d0096008817280470044012401f832206546ab401988e200dc0434011807a07a401181e5002221bc2728521007a00ec02e40119192008c02c84e5003e148401d803d03ce00440f4801903ca011c06685d30c520ca4133822f1ffa02b473e8e8b1d563a84176807f013619542b7879707363a9438f80510232210a00fc521007600f40f3801f048620cc033883d05462f8c44b40678a4200ec0334047807a24d402380cc80bb03344644059870200ec46488bb10e622cc62b8856804721ac02c88c9007a004401181651166) (ReplayFast.packedGroup 6 0x1fec53d4109946e0424503427f8a1625c47d889050a561f4439a835e81af148406b424382d23ec40cf8e3106ba10b44b040d7886a035a086c10d1f863af4765812b07420dec757412b9d7a3b2c1d083af1d5e010c6b4410d82d225c4045828505ca38c2032c0390a36023c032838d088617445b383dd0086040416291751fce1804877826b17ea0dfa080c443071a146c095803d01ea408a075ca33097a263a032c08f00720dd41c08fb101f2386403286a700e61af4075850b064e476a07cc1691c660e1c04586730cda3a7c76a80f91d7e0e5c2088e050fae041c5978dda81f30e841d7810c80cb023c000803906ea0e040b48fb10c52146c1218e190202022c19a806505e612b4230804700f638dc2b385cb1c6a164c2dc87e7084e03ac21590b31fe503ae07580f880cb0dd4080808b02d2146c032827f095205340c2427f82d2022c5e885210a0e009c7f084a304fd040625d84c10202264213fc16901160ad47188435146103e670c81691f6209fc0458fa10a1638c421a8d1f01f228c213fc4bb098226b413f89c887031afc5bd8380870f05a47198ec90876022a1c0c1ab004e05a428d85210a0e0e04719808b08763b24336865f1daa0e1c2088fe103a50e1e396851b09523afc26f83a1075e016475880431ad50e061428e1885ff010c83a40398072116c248911305fe0e6c1c690691dbe3b1c030c381070e40c480780611d2e166c705912d1de10e2622d90690e120e341cd803303063b7c0eb8ec71f9e3a5c81883818f5e1fb436086bb1dd21f3477a42ff8a420bfa1afc91912f614444aa42ff908e2ff2147c28f05fe0e841af42ff9d820eec6b3428f9d5a3acc1d78d6484ef07dc2c6417f835a30ea01cc08f0a4205a401c8388820b264c25e8a3c80cb0054038806b020900e6047852107020e343738ec702d238fc76f839b092200e47338141032201941c387ad0e5605fc08082768073023c290850707020e343738ec7186e30e476f851b198e0e6c2488039051e061423184a909e20fbc08782ff0ace0e147744039802a01c40358038851f075c14280a9051e0e2e57984bd137d0e260cf86e71c7d0e0604781690a421b9c1b6cedf06da38fa1bac16906e90db61b6808a86ff43e421043759f6e38cc0cfc19f12f504166fe8d49020a37221b7ce3101163b241b6c4bb098227421abc2e7037909c619481c084171434695410b84160172054c43f086a2bba047c08f021602a41ab827103b624b2138c3350a1609c21b3c3350fb61e6c0b6435d866a3edc1ae871686af09941ab427192f625dc4b8827106bb1f6c3cd83548153042c4b4408f86ae1dc4282810b06520d7481e81c1011e0e4c285845b0a36076c4918921123e0cd4054435d814a0d5e085835706b3242425e897a86af042c7ea850b0a561f6c3cd8969066a0d566e0895486a70cd42e143379656180a193c35d104d0c4619f8a7e85cf030c173430b80b2118c20b8d3285ff171c2e6802485e70e5435984ae85e3180403984ad08c2011c35285c50d95076618281d885b7060c0c081a505b50b9e065803c85cb10ec7dd42db83020ca401e816b0186071416cc4d901550a2e11b82b705a10a16142828a83eb032c0fa826a85a30ca45c942cf871a2d9a101c31b16fd079e22d80cd1a65079606182028217079408581db88b6079a085c1e503b6042c15ac51b0682143408087b10f221f3c2e1809309ea2b02085c32909ae118c04681c1019605aa080c101086a272a080cd1d0a1a34bc29687cf0faa26c44e589d102021e3418d87ef07060e3408589c709761e720edc1e5056a390c1678747104e076c3af42cf91a20364167842b087610d407b8ae4859f143429680f30f9d0ad60f28277923609dc3e78f8d18be26fc14bc17515a509f60378c9a83cb09f40f28a3b066a13dc01082958fb61e6c149cdc1144d09f651781e58a42124428e826504fa18a421f86e71da611541cd838d198e3b1c2eb8ee9070a15b42b58ebb03ca3bd2147c6290a4234743738d3103ae268c54584bd1dbd09f613e8265050a075c1454267846e0adc133428b93622b2428584f50fb61e6c53e82a71efe2aba142cd1d050a09fc588428586360cd4285827f139612f4076427f866a00843ed879b1b8109f613e850b04ca0ca468e82770f9e3e2413f80cb037a2adc5598ab513522ab401f804d0676098c558808317b509fe13e8ab704ca347413b87cf1f122ad42858ab313522ab425e833b04c60dec55883651d6109f628582651a3a09dc3e787d31f121cbc57d89bf15ea2b4c0ad833b113e098c57542778a16024c2958aed097a26e2138c42d0a4d09961948505011a01440e042638886044a105c059030600f40d2820a84bf1b844b4412b888604aa12cc50d0e021baa00bc017001605aa0d9c1570365093e4b6889e847708ec3f2422589ee12ec1b285290fbe100204ec31f0139080e065802281cf039c30a87190b7d06ee3728c00822b04544be8af703760a7c15982a716422a940ffc623088e16020ddc97d15ee2c4c0dd8a15063e294c39a8793066a0d1a0ddcaf703761b6c08a86df20c62c820ddc9d315ee07fc0dd8a4083ff25f457b8b13022a07fc15682a714ea2a940438a15066a1ce20ffc97d022a274c5898af703fe022450a85030406472c590420381122854112820314e90896281873b015a)) (q (ReplayFast.packedGroup 6 0xaac1518a60811f3e4c18282d90c0901c61598813055a293a032cfc11f9e187c211402180420194889844301ae01c428d80f880cb0084080806500e3304c066406580420334080808f081606ac36d802700ca1a2c0cd4065820203d401e851b0042331c03881012226023c33686670cbe10ac07d86db0036124435f86c50952135c032891d05fa17a405382171f9e152c1bc80b3012e3afc76b83851da9029e1c480a70049019600d827f012e0192053c1f90b1a010c117408f8042029c04780cc814f008428d8079083d023e080801b014e01c401091130c3a44b40c081cf01f603d40d586db004e146c66382d7062e0cac008808e8203008428d85210dce040432f80790851040628d802101f301e421040d78ba204045b340cd8d7e12ba03cc6bf2031008600d8071071a01e420891131f821b6c35f8021011f34740668fb7011e253474f82791d21033606b80cc80f303e4290838d08aa19b4207839700e21b6c00d86bf004210ac7e0883b129a025c74f8e051db23a4476a87d7020e017c3ec8b2f00f21d2207cc5210dce0e3436d86bf0042250c07c4021819e008207cc01b019b3b2404bcd1d1c320cd40c6834b0f321e3c674408f9f6e0a344a6407180360b2c047866f0ce6198428d86db00e2033420f84e707e212ac609803d012e066c08640cd80e2006c1658673053e1b6c1c680f90043066c010407180360b2c047866f0ce61984334851b092203347be853f083e247427383f1063212ac6098071007a004404b8d1d02123f0c06b8fb705ca426c4af4097812e2d9a008c033002104267658ecd1d7a04ac1c240cd80360b2c339829f0db60e3406680f99a3a1b6c00d810901ae03e470c8ec882133edc4a6833f021103e668e826c811f03e400d82cb068a0be428d86610ce610941f884d5167a1b6c492819b06ea0bcc04741098a1614ac3ed879b06aa25a207cc01b0596146c3308673084a0fc4211839709aa448c59e86db01f20cac7c981090d7e12b2084d0731f9a21ea07cc01b059645fc492802101f2090c4b840f9821203e2136c18d101d000e001838104d90e7625e89788727183c59e439180863f9a1c7c6cf187d07661c6911f03b10dfe237837e87131acc2da430d871a0c321c3cfdb0f3e09a20ecc38d0a362cf41ae8f9f03b102fe05f8bf6870b15a41c24063a2ee164413c8062870317ac5b2418588b60614834437f9d3e3a4475f912f1db10dce81e81e486d3116c1b9836901350dce021803f090d0da6035806f23850d761c690e4861b146c211842120320fbc2d58626830b1adc2444015a0e600540c241f783ee08ba178c51b03aa060402c42e3931612f450842db8cfe00ac03980770d950616644818485ab152c88d42bb897a2c0a15ac3df1db611d4758429b97f23afa108c51b0ba2110c1c6867d0cfe331c30f804683eb394c6d2818f1ce507662f286268157008c0f280aa82cb13dc54e411b8e12059469940df9f821af42d48ceb095d006e00d825f0071006e28d835d003600e457883690db62ae406f8a2f13fe0c343998f8d11a2317c37580d902e22a4411b82bb0c46007414d829905e20be413482110ced037e1ae8ab900360d7401c8a2f0652142c578843506d221c40ec8af50a0a007481e81c3152202b40f280df02360e5c03f808316ce2baa0ecc15b097a307c569410b859a055c171401b86ba2bc421a803906d20d74085801b0a163f744ff8ab915e20c3439a87d10a52116c438815709822bac221838d0ba21c241f28e31007e417a00dc1f51fba142c57a8af113fe02d400d89be82170d741b48039021607640fac43515e1042e3b881f5056a1ac463782d50606042a0fac50508b618043518489090a01441b88fdb16e9076668e81d90a1621c457a8ab902b612f429487d30e5e174c0fa8aeb08860e341f283dd1ca600fc7f341f582b6227a0ecc5cb0c020ca428e86db058a07d40fb8b7105b60764134436f87860edc6c8436d898213aa1afc6e106bd0da61ae803906bf1b7457d435d8dc200e21a8c18105ad0c9e1ee804307c90c4633e867b0b8a011a080c44321ce0402172c957085a256215ac03300f50a1615981e9854e2aaa07cc16906dd02568b3826a811f38641c3406581f23b7a01cc09500720074032808f00420e240cd41099f6210ec0848aea812b019401c849103d20e6c1c684430ba20f941ee8ec71dd2010c04a8fe683d3023c032816906d9019601c808f00ca0c9c010cfdd050a142c010892312c247cc079895f0f9e07a2010c50b1fba116c28d80210f9e1ec451740218a5a008417291f314550a16142831123e624b2142c01d08b6146c19a82b5086a10ec14291f314750ad619a850b1fba14b43e787d10fb61ec439a879b132a0ad443e8a5314490c9e01c8065064e0074047819b83360c444a8895f11fe258448a84c1085a0d42188cfdd066a142c4b8835d063e0c4443e8903085a0da40b6431191fa0c444a7435d922223dc489831b0623130484d419b9fba0bcc172850b15d60c4429687cf0fa63e2439786d50d4e30340b8819b137e156455c419b83362612193c38d08861744080837307b90bce19a8fdd0a160a1421d852d0fa21f6c39a879b056a294c18f880f054e2a7215ac5c313ed0a167ee8fa1050a10d468f8a0113822aec153814a850b142c296880f0fa20a9c39a89a513d2) (ReplayFast.packedGroup 6 0xe6010806508560244053852101520314373803902ca229a074c31d14dd01862608df68043024437080210122029c0748fdd00ca069419a806106961e443cc8f890f1e04d4285871709ea130457e80f3146104d6314842b09220e6c1c681350ba20f741938fe70ace0664291811280c301942158021015202440538335034a03a47ee834b0f321e3c0308a0109821c5a030c091014e0694032842b004202a412184c11601008604880a700421b8c58b4021834a024405380650042066c03081af03b1018629086e70122029c0d280e90a360194248839b071a3b1c76f8523097a06f422d8061095106f65878173153100860d28fdd0122029c032802103b2142c0e481bc80430194010842b0619069605389ca8157069405541ad8dc240a20a8c1ad02a105b619a816c82e71b7c0b9409789f214c2038c097020601c212dc32906e509660d4868a82170c8c08541ff857e07fa025c2a5009507e619d81f884871b846ec416f86be05ba108c33b1049082e28d8e6c84030ccc3d941f982f2235a0f9c3430f7d07ae280856483b32a4c21c8a9a835f142c0de8439098228e40d78a0a839310e42608ad914160c7c84d41bd95fe280418f81728043029c04880ef00360b2c0b280211d5506be27c831f04b5066e1988333143d05960388926814f0244370806501220594053819b085a3eb40ed80f31f421e4490e419b80ca02440b281c9066a10b427b81eb0e2e1f6c3cd81d8814f05940328435085a02440d781c912e20cd4216842b01de06f40cd81f3014e2a5c4018a0683e710b4534419b81de142c16386a103363e8410d41bd8a1613dc0de8fa509ee03b40f5c4bd160906f6077850b03b21e443cc8f890f1e1b5c27a860f037a13543e341d99b822afa0e4c42d138d06f655e887d140506be0b28065086610b4585416580ca10d4048842b02ca0cd40d781bd071a2d9c09a833509ee142c13188270f1e1c5c04c88f8837b143413180f7104e036469341af866a10cc215830d01b2291428681cb0e8e209c0894165885602a4219843508560c34077801b129624ec19a80b30a161e447c4811281d30c7c506409195e20194048842d15d5031628e80ef0fd20d743028181018a03a2048c38d073601942158491137e02440b286290ba22d9c09a83dd0722159c0cc84bd15e9066675f8fab1daa423480741658a421b9c1af8edf097a035c2198a2b23e62bb206bca2d23e60e2a048c06508560244054c38d0ba22d9c09a80a901ae0f7411383910b062dc2092c341071a146c7c68f890396072406c8171167a3e7c3078ba5096504264448e0f01b20e4a054c51d071a1744210812518a5024628e80a90856042457789610872024457241098a3a10ac216843315d2259c048c0ef071a076459e84210b561382032c0910dc22a4404886e1012201944df8e4306be28bc08484c1097a2bd4575813588b6146c1c684430ba241a466383dd06e2043c0338f7c82130cf4069c29709d50246032809101a60594511850d06660422069ca91012301940488f011fba076c68e409181220cc4032850b0a5a1f3c3ed879b026a034c17641358a160a54296410d863e4872048c065012213e427b891b1456076c4fd40918a1614b43e78f8d067e3fcc1e7860f0d4e0244105825918be03640b8819912d2112c0f9410793723fec56840f99c86143429687cf1f1a26fc064cffb15a502460328a2e811f111459e406580ca1b84548806515e2023c12f835f003626fc531850b054603e2047c0650dc22a44048806506be03bc5318ad3067e08cc06487e9011e02160c08183010903265318af113fe068431287a90e661e0c1668ab88123390c032835f01de1b6c1638211157226fc575850b098214a43e8873508ca27fc064808e80cb0194086801b012205944a6820114a10246032810d003602447ea8d13020e24f2086c065021a059419a850b021314b43ed879b02110436086806501de06bc22581bd031a029c68e8134837b3f747c58134835f043403280ef0a421b9c0d7818d014e382c68e8bcb04f6203a0d7cfdd1f1634c40838a78821b01940d7844b021a03bc5e581350c1e0c6c18f84d50f8e27da0d7c10d00ca0cc4698850b0a5a1f6c3cd85c3159d066e019845b113a13541f78077090a40d48ca919f0cf104ae10189b080cb2a4472180650036142c19f8d310a5a2bec3e787d51f121c7c13189bf15e225a4531812b15d5019672180ef0336112c27787e91c060cb40c180651fe60a04747419b9c8606666988afa826b2f2c407860f04f209ec2118fc11c1904ae15180b7045504367ee86a11a3904266e08a7c820f0a844074101863e2dfa07dc6810331039622885d4818f00f40ea40b3863a1cfa053c5050a3a06bc0628604811f14747c981d3011e0be401e81bd007e0b2409a40918122029c059801b0122298a053c091014e031c28589bf01ca03e605b84f70a362a444298a2f01f21c7c3ea8529098212f45758af5071a110c2e881eb198e0f74193818106e201640338b3c81f30484115807f059e2baa072c09115e1031e00d8a6281670a8c54840918dc2006c04882ad054e2942048c01b016613dc04980910fb6031c52d40b3803629bc56d8a9d0122132407282cd1589029e00d8021014e025c165835f1d55029e1af801b004201c44534097812e2a3c1588a46812f))) (q (q (ReplayFast.packedGroup 6 0x10ac0d3409793fe2ae4232873301271dec0fc8ad280e3004400d86db09ee2bdc25b811302ee0d04672816509d61d1c5758435104e097c1638ce10c1e1b64569406185520a9c4c0403b80e224c2019d0910ad208ea014c70d0479006e00d802901261f6c3cd835309ee10d40088103022a00cc0d64029803613dc0088029096e1c5c3ed879b06a60f84019c6af155d00a64be8acb005210b42158033066a142c27b831b06a6311c07687910c1e12f47c68b19160e141456f8ffb148203bc28f8605018200ea019c4f715960cd443e8a148053142c27b852d0fb61e6c1a98aca80430fcc23b401d8022045200dc4f70022142c57b84b70a561f3c7c4875d15a5004601489cb01a600a404b833501ca006c074801d0022347428580ed097a25cc43b8b0e802300a405c809701ca006c00e80c90c1206a428280cf00660e3c00886c1021e01dc05088a3004d007601480e50036025c07483350042035c00e8d1d21fa018428580ec803b007401040c981d20322072c0211742035e04b802901920c6c56240c995b6327c51d40b981921b8405c40c98192006c014802113f6258452e84f923e21ccc7c680d703ae28aa06bc0290a1a041a064c0c901a71b8404b40c98052283404b80210052142c18f84050e4e1304580821b034902e60148fdd15e2283419a887d1589025e0148af0811f0c7418f89e080cb129c365402b857e0c1a014c02103ae00a40158994807300cc03b4029805200ac4384029805613dc03280290072006c05c402980ca00ac010808f0f9e3e248f4860f005210b421981a5138900a60158065011e1f3c7c491e90c1e3e344688c5f0fb61e6c3ea878d0682040c286802104e6025c06480d301ae17d45f3884f136605ec0ed81a5137626dc014822481af3e248f4860f132e01140ed81a5070626744cc82ed06ca12ec1e240d38fb61e6c3e887350682034c4cb8b871305034e3d48be7130903264cf80d31379025e0158065011e1f3c7c688d101b200847c491e90c1e0ae414c8097041a0322047c50d09ee008429687ab085610b44e280f101ed01960158065003613dc04780b98a1a14b44df87db0f3624240d889a080cb00ac01080b9085a0192069c31d06cd02e627b850d0a5a1f6c3cd89bf025626d204bc9bf131a0c7c1b3408f886a2422032c19b138d00ae015811300c900ae032852102de00ac0328021086a13dc3708341011e2bd425e80d2811f11a40d740818dc2298a015c0650056097a032c0650056023c0408433086a24aa040c08f00ca0084015892d09ee142c29687d50dfa1c7c3e8878b0ec209cc5228097016e17d41588257024208ac201811d0c9a19442b7808107da039a04bc02b00362872047c065005613dc047842b086610d4423834123e60e74084408f8a1a13dc047852c80cb00ac27b809700ca025c015801b0fb61e6c4968a1d145e0cd41b04097805613dc286808f0a5614b421a8021003a0d62047c50d0056006c3e787db1f1a1e6c7fd808f086a03e419a836114b5023e4b48d1302d901966748435125900ae032852102de023c032809702261b84010850d05821b6c27b802b0a5210ac3118ccc80571b6c26084bd15ea1414575845b058211442e88ce10056188416d402b88a21744072802b1f91023e03281130dc20432032c0970042019404780d709ee03ac078851b01720414215842d086628d457181a5071a142c3078f9f04220bbc62341058d4e06b2075c4f719d210b438b8623003a069407540d7811e01943ed879b066a0a4a064c23710dd02e6067850b0209023e5178065812e13dc010850d011e02e4295852d0f5610ac5718ffb02ea0ce43a1877f01ae240417782eb0d4e019205cc7db0f3604341998dc10a1a1f3c7c68ffb155d019607880cf0d320192014c0b90051023e010808f09ee143406487cf1f1a14347fd87d10f1600747c491e90c1e14341998f8d0396036416084f70896049444e85d307d243bc2f58ad715ba10b437b40c98a5613d429684c10856007407880f71609023e28684f7021a023c2954097812e0324089c6e1145d032637089ff1572143423280c90e65035e26080d6811f03c4311801d011e3862086c50d0f9e03267c680c8812f06f404b810d0a161eac522410d812e043420289dc821b28bc04bc1bd0a1a13dc08687ab0a5614b4260842b01ae0ccc04b811281af035c57441bd804206f40e4850b09ee14ac27a84c101e2188c00e808f146507263ed8a2f0f360cd41a5831f13b906f628684f7021a14ac27a84c1035e0cd40de80f10c4600740478a02837b143418f8901003a2b720d7c01d15e9043628687cf0fb63e343cd8ffb15a604344fc4097863e025c90e41a581e2023a082c4f70f560414295419b81e2188c04741998bea28620b2c42d06d904d619f8cfa8153110c0544113940a04248f982e2818b183c66640a78bea2682048c5f51439019629089cf09820aea022cf891f1a146c3d28c5f0ebe139c0224039886610d4483402181221b840108091014e00e403281a5018a34740ed8f00818b0cd406284c1097a28c40ed8afc80cb00e404880a7066a0084032842b034a142c089882710521e3c3cd84f51b822c440ed8a248073008405381a50072009c0088d1d00c204d2008c1a90a0a079c12c838f03060fc40084135814e024419a80c58e2e1f6c3cd8dc11589) (ReplayFast.packedGroup 6 0x1104575401580222be428a8a2f012625a41cd802703e603044ff89bf010603cc2998af1016a08e457a8369166a34e400a820a81e700440498969137e27fc57c91e3039a2bd2060c011012625a457c89bf01060694194850315f60e6c28a8b9d152208dc57881cb01e62bd406087c881e706a401384910856116c0b680f306d21784204871b1ae235bc31781208397004437a8af8834b004457c84470022024c4b48af903962bd44df80830a2a14041cd83690c1206946b741f38022111c57c41cb937e024c4b481cb13fe073611c8af08397004425f846907362be40fe8af08127004457c91c7039a024c5758af103962bd457d842f1d9212fc4df41cd8022112457c41cb802246fc57c409380222be4049844f039a4192049caf70022080c57d8af9089e024c51781f3104e14f436d8b9b23d2072c5484093802226fc1018afb15f2113c28c91ab0c1a2a4457a861701262b4a0e6c01109ae2be4227835d0e1241a406c80ef0a7a05c43538a2f0db60732101c011089a2be20f9c74719ca26fa0f6c37b22f6010c69e41e788821ee2012c6cd0d9e00920f1c31f21922fc20f0c06f0731076e0088aa883b3004459140db80222b3406d8ae08397183c22491d48393125424c800080730e3c01c41bd8022290a0b2ceb71dca0edc76d4125802229da046c12502ca06f404683b51e8106f61e09000835f06bc008893e836300442f941af8022259449c82a11291069e0088b0880c301844a641a595f6298c2fa8af082f300445664143802225fa00ec01115f1006e22d865d21ad004600d89b1137e00440818143136a06bc00e4011802224220b6c259022902e605c8979055a29c205cc2b3055e24da008c1430036004405c81a48023069c0b6801b00221fa40b889b50362274a059c2a1016503068bd80c0821f0cc4087414f86660d1a07cc6df01f100de0a78178806300dc018405380a63a020ddc2a5109106c61668c72835f1d747c18202835b2eb456941a7803626520d2c01b0022274a0cdc3a91ea105f65d1817d0c5e18d47b4417d9ede18fc7b5417b8a9e152c35a41798d1a0b5a0a1c01b10e100a60a1802882db006c4d84123866623ea07bcacd057a0b240b786e70586048c6538d2502de2c8c57c8aa9066a03da092c12502cb05941b7808c82cb0ec41de83bf1b2904d676b8d6f032a38da095ce331c3e064c6a441279b4e3d2c1d58d9a824b370c6d2412385860b2430440938126468c36c401f9a2e007c71081931a9504760ca8d6081833ea4060411389fe21f2087c2a90505024e2878092821b2e14633882e821303bc0e8410583420c740ab8104816708cc059876304a9041e1f881ec818f0c74063409d89fe0272082c4ff0176416c39b87790e3a0b3416f8245064903e630b82a91e7103de18d82a920221e4c53b8cfb15c103b61f586130bda08d42ee40eb83c2078c3c140e988820e34073c53f20c903967a48f71076e3de2063d1e10ec602ca039c51d018d004e4eb801303fe01cc4e540d78b96180433f4073937e275c00980d700e6269c0728909054e265422383350dca049c4c6831f2192294a072c9a7058a2424153890d0e821cd4529898d0652111c016844d13a2048c07289c680e7275c009807301ad034e033831080e74714163845300e60b1c22986e5238a26344ca8519089a46a44d889c701ba27440b480d280e706ec2e986e5131a26d44d880db13a601cc3e186cb0d3e274206bc9d7002607fc06b40e58862320a06ecfa91d3619fa06dc2cd02f9035e4eb80131396269c4df89a105ea0cc415083251319034e0ae852e819722948ed40c9819218dc5b640c99d4a191477140c1a2ea09ba053cc8b03e5028674f8ea1076e3a62046cf3d1eb20ee46d340459cd2125c7894013818202844ec89d70026140c4e591c50c12029c77f8449138e10bc7664013937e272c48482b3008a26540098609014e333c75140139212140c0d48329010e02340e089a70196030c009830901923e245cd811505ce0c2c879404592120acc4e58437136a0cd42898bad022a01144d080a7016e06c47d782130f221e4c30a861101ba036c7c68f890ec21e2c62f875f04ae10040bd86ab048d011628b804501930acc3c882ec808b01141cb87b108c6079439d40a1814203064ec86df137d02864e580a113b226fc484898d066a0462050c0a113b226fc4c689d7066a0c7c27f91ab134e05cc154850f069a274c3c984490e6a419c0db89d102ba26c2050c9cb132a02841a089d9137e242408c898c81432654050899513a602e65d689b48143028437389b50892146c28989d9137e26344d8831f040605cc6238791134e183c3d880f1224502864df898d13ae26c427f84490f860d6c0ae89d0812f2fc458840318af200c2040c08113e6056c504408182ae0564560401b80362bc456286e10022006c5898fe915b501c618d83468037006c370801b06be0044285801b00e2020408a409382f21abc5c74081896e13dc55c809304bd01c6038809700360044285808115ee2ae419084b715a605e40fc82cd06761abc3be87810efe325c3e0860f093a134409a8773152208c405040978022142c00d8af702262ae404b8ad281430b0426340978d5e0672038c011003601c457b850b012e2ae4050825f096e13dc049c4350a52024c3e740a1896e13dc04987cf0a52)) (q (ReplayFast.packedGroup 6 0x21458581690d82032412e8135011618b471c401f91d2010c00f808501162c2c71c81a50c620f7c35c8e34803f08b4021801f044e028203dc16d10ba3b1a01ec1ab002e0c4c20580d3089203d4038818100b203fc22384410306147424886db0a6613c4252803d1f9e037c2a5855505aa0de41208085051e085403d408592e22c040618aeb1f660cd45ab8a06807b111c2208449007a110422488e90086021402080430213004c000822d0d8a0a6c0b284bf0d0209cc1d583b71d59021658282270d8a0dfa01ec109002605a4045803d1c5e38e489782870c2e0212084c01302d21b2406bc0d701cb020c0cf8e2f075a0ebc72b40d78d920a3c7ed86c500a1034e280904681a3039c00b40c3940a2ba40448a94810b2b545028ae916060cbc0f1401f8026007c072816d097e021405480b783d22bca054c2ab05662a2a042c981033e18d472f401f8026007c4c0819f0c6e191472e401f850a007c4ff82ab162e08e4579407b976244fa039c0b71b95017602e900d002e110401384db04a901c628181331249019e1d08e4a80bb06ac18b851d03aa331c1a840519abe35ac6b98d671ada15e481f403d9d2204747144023a1c214e200fc9e7151608e4544401783ae042c05480d3010a1474009801f004614140d3803d00a210740e9810b0152008c04280d3002614140d3803d0652005c1ab405181a60ca426b801706ae34ca011c10b003e187c00980a9002e034c042851d035600e40d3803d065201ec0e2837b05ce0144011805d09e2118403380470b9609da011c0d3002e0ca40e282e70046017627384151a65008e02880d3002e0ca40e280c300f606ac01c810b0a3a05fc02e8cab00b2008c18286010b120e5c477826880a3034c00b8329038a0c24276805c803f004c08580a9002e034c042851d0356014400f84e9061213b40d38fc700ba00e401e405d802e034c28e807b05ce054402e405182f2034c28280850216004c05481a7003a01440ed821d054e056c127807080a30cd419f81ac807b007419a8072803f005c069801f00a200f40df407382f2040c0d7817102b6087201ec1ab0a3a13c41f8803d0092042c054808502060c3c0698017117e3e4c20b84a9034e1b04147403d802e034c042810301a200f40e282fb05f247ac02e4051802e09c4069401f802e034c273846300a2007c194807b038a016414e81e4803f10ac0428013021602a40d38083020606bc00e8073023e036426f84a3003d01ce38f8797066a01c40bc401f80260214069810b0152069c08181af0856020c00b83970822074417c81c5015a2cbc090801f0e3e1e5c06b4051810a034c08580a908b6069c231846109ce005c0d59123176a0164795805100f601cc33a407b865232ba039c6db01b2004c0418103035e007437f8243086205c4109815b045501460098ccb003a174c36586db0486069c0bc821d0636056c25f815e802f02140c5813b00e60d0c196805102a602140818013034e005c0d78170802f01cc06981090686058c7e08395010a040c02880170276123c18282c500f60b44358872d02d505c600e81b1068e1e54397889f04390426084808482c702140c585d3010a014409d8103002e123c377828f034d04ee09d808480e70214039813b8152062a039c1a700e6042e0c5808480e701cc026803f0216174c147410b80e600fc026810b0ba60232085c51d08223e4a06bc2c5057e00740d880d68213174c0c5407380a232cc039405181a614740b1816100b21414028860481a7034c11e410582b2080a05bc0b5016e2792069c179003a004c04281d7048608ec05a81b3054e076a042c14304b203dc11a813b03b208c40f9817908960b3418d8085047606840ab823d048a13fc08281130e661cdc0eb814b024a1b6c3bd87830ef2076c06982750216118435882e90d221a3c0b88303021104ee19a8234810b03bc3f48085027501ee03d82c503ed035e121834681a7035c0694235812608d212cc1d7003a18a407b82590dbe1f2a13dc279074e36ba13cc12703360ef41d28d9e83370f041df819a824f049c7a583c3075a3d32139ce85006238d2137c2f9168504ae095826f031e0654731426f9ad606446aa426184c20cda136c4d921e906ce18f81b284c72b3c0ad8a1081970cd4065425f88b6118c0b54259803a0aa40ed42578026095c57586df034e091c19882a91f4a0d243c88ad7109229a212bc1a7238a281c57586df034e091c198887f034e146412b860d1609095e22481a6812b3ea404a4247a356091c12b825f15162a7c54086df066a1d74414879b02022f9c12c89ea84bf1464224860c84b347145254257848e46ac22490671541091e00980932356479c8e089ef17e21cd43c982470db6040212ac6db2359091e8d58a86822f110408b4091812228ea0ccc9e30332282a05fc0bf03b50916387823c8023004450740f7802203da009c0110025062e008818a84870044487423d80222c5211dc011142d08d6008896484630044570422b80222c32112c011139908760088b1a8437004458f421380222b0a108c011135d080e0088ac683fb00444c441f38022275a0e6c01113e9072e0088aa2835b0044546403980723e4208bc513022d069636f8ae682db3db47a283a11ea903ce3008ca2818335dc10e8ede802b28bc00a81ad15ed00560088af9002a) (ReplayFast.packedGroup 6 0x3ae075814f01ea35fa075cd8302d63c2a051c0c90392169c36086c902e603ac6c18d8d01ea35fc0e690e3014604e40b78653034903ae0b985a7029e05ac7928f0b21c6074405180eb02731f0c7d440a38146207c09c897c83a3124424b8fa31cd5072636086c90d8e07240b581d3039e07420e9c16b0cca004c0ca8e991f52465482b816f1c89074633287f7022a002c224907502de3c520e7c14d002507266c681c91b1d073624884971f46355a0e4c40f034b1b446c440c9819207240a2810d1afe0694104804d1f52199436486c71b1e07ac0b741c9819205140d2810d1afe456c69d8e7d1b0e09ac12886c10d8e36340e48d8a819306946c086c102d63c240648209009a39040ca801281933c840b58f0922b637ac73e826b1e3a03243638f1f03931a042ba81f10ea2204434a80ed134106960d28d83028a3c5a0d2c121029e36020b9cd8f029e3c9a098c81f0272050a096c5d707b90346021837d0162152c06841118d7a0212075c5d302dd02ce75981a51da900a60e48029011f03dc28c811101ee140c28c8131025a1812014c0930586023c14f8a0d0026185c19f81a102e60d3426584c50f221e4c3cb887d14de3e243b381bb01d61cd437e823301661b4c14190330c961e243c1856f0d06168401441c9838a28ec16180930a26023c0b941c5a3ce03da0e0c5150a0214e43629056837f2bdc36f8b208367369c1fc8d40836311041c683dc835f291450c83331a1501c60388016835b35dc75d81531da5069e23782b4833b06747608ed5021a3aca0a8c1a702a2058c76441a79d62041c75741a581ea3b2a0d1cedf1d76058c774419d833a04ec0b18eac833b3afc08e8eb083373bfc220835c8323140439e41839e1e3c6c0868f2883033c3409d8f0882e303a408a416d87360daa015c3c7005505ae1dc802a82cb0eec0154163876e00aa0afc4310055057621e802a82a70ed40154151876600aa0a7c3bf0055053625c802a82930ebc0154145875a00aa09dc3ab0055049e1d4802a824b0e9c0154121874a00aa08fc3a3005504761d0802a821b0e7c015410b878600aa084c3c10055041e1de802a812b45ec04a404180be0102079c2c501e50416049896881ff091c12c403f8a06206c01f87e281eb0ec401540ed897e00aa074c1c91805020e041802a81cf05240a6805681cb11ec41a40df83ea037c0c881951ab1037e7298e2303263532046c08d07ce00aa06dc42f0055035e0278b1701ae3a8c76686471dc1035e06b863d0c7e3a7206bceb31d423b2c32182f681a301bc20380d3073101ee03d802a819b18a40b740cb82ae056452a40c997be03246f4824b1be10326124824d1df502161f2808500550316340803081870a3c01540a786ca00aa050c629002d022e22d85e080572bac0d3802b23b22c2a019c6db119900ae0458b01056600ac21b8a3715ae234c36f83351efe1e443cb8f890dfa075c54b861701da1b4c327864d0d5a1aac019408b92e2029c050831f01161b7c56b8c9f0025029e0458257146d02860d391e7140d022e58591c7034d01d60288dcc80af04ac0094011802207f4108815d044900460088105039900ae00982b30dbe00ac56b404786fa42ac1bd402189fe1ef40ac84b508ae00843ba402b8a26015a00bc1f300ea08c400e81bd002e050c0bc808b059a07643578fe903f2325c0a286db0efa183c14f82a7055a1cd40ed8125068600ac3888237008e08f4529823a802f07640508017059208c40bc844b04360b340628c96802f01d400b81bc814301d40de86db0462007400b821b0a1e1abc63b82ef0195022e00b821a80eb029c04581d9012605e418d8231059a0cbc0d18b8501b61d047c6821b0eee1c943c8814f00ea174c050407582a6055c0ad823b043a14147c880750d220b8409240a7811607641188339003a050c0bc8b850e823e3439a87910eaa04942e9823d14a608ec19480a102a6056c0e0850504390286289819d0d4e330c086408b84621b6c00e8c9f063605e2042c12704f2066c13d8d9c80f346a40b4407184b206f2023c34306520a2c053804680a301440ca81911a6d01466e381931a6901062ce90d2807b260436f8968803f005c00f8bc50a3a10a403c91ac803f005c00f81cf004734cc26b80cd2379007e00f82f1003e14740838428803f005c07381d7002e14740ea881d088e03a427780710046007c281813304aa1824050401f8356005c00f844701d213bc0eb82fb010a2c2c01e8169011638e4318862d0c6e38d471b8e2b0b9e098201ec03b05961824751862d1d49008e00b801f060214740ea881d09de01c4011801701d206ac20588e90086010428e803d0a6613c42528108807b005c074844711d2002c5d8881b0086004c116803d044e0174064807a8047005c28e80e909de01c424880c3004631ec35d86c100260a3c7ed804d00a1030e00b80e909de01c424880130d920a3c0fd804d01ad0286042813300760b2c7518b0b160217d45344071803e0c0400b81ab01a62074205906680cf15c40269056803f005c00f881c80bb2b3c0ab8262807b00f47238e51076e393a01ec03d1cae0e7c726403d8756019a00fc01701a2111c22084490ed2060402e83130a3a06ac24880f501fe0164205807101a600f4011801f014205a400986bb0d820a3c7ed805181ca0142050c0ff0026)))) (q (q (q (ReplayFast.packedGroup 6 0x3fe0a78f6881ef471c00b4093802e13a426d84e3062a13b404940cd888e005a055c449002d02862039018812714e477f804a806f00dc0ff8016806f005c39d802f040e024c01b86b50aba05ec19480a1041e23d2050c017040a079410383290a06083410c86bb0d7e2fec05088d902c204c2049c037002e14542818092810f06c400b4037806e033400b8515005e081419480870a0607942318c5b095900de00b8037005e081419485030352085c106821904ce2fec055808d0a2e178407b40ab802e096c46c81e7018500de00b802f040a0a2c19482370a0606a427384e9006e0c5c148904b0155039e43480e717ae3572073c19503263892071c40f115d00be00b85031ffe005c22080d5002e0adc19482370a06070c1c391bd01c61b2407380c303ca103c01740efa3b2005a071c0170a0606a48de85170d92012c20380c281ab005c8e28329010e140c14580ef01aa2ef40358147013642044438441071a038c09680f791b245d45fd40d5802e03bc14591c50236097c06a40ef802e0a2c8e2850301de09f47ff40ef802e021c8e28189022a0adc14583290a0608840ff8bfb01de42ec0bd80e881df005c14c8eff2059035600b83292399024604880d512ed030e1f180c2819b1cec00b40a181420e6406140a1910e005a049c6bf0a71021677f80168067005c2718033004d01c61178fc1010900763fb800b21fd005e03880a10286024c0de8179003a005c11880cd193e07ca04fc0070086027a038c0a100e2050a050c0a10315038e282818480c30a1403040db8dbe2bc206ac0db01222602064c10b02d63d1a063c0c91b71027604e80c719e6042c5a540c7829e041c5a9409d813a2d3a05dc4130822007a04fc049027d00d60c78dd0804312d427e815908ae143c0d0817706823394829868708f21d043a186a90e6a1ef439786fb036a11dc0cb849b004215dc01a811f02da1be434b4045808a361200ec31b003901c60e38070812305740af8b16811f3f847d1404b8db614cc097400781ee145c224860d012603dc8e3804b000e2c64003804b066a0b0c0e28013053e3e2c0df834d0f261cd45f78a1480b704240148e9b1ed1001e07b91c701ee41b4161860901ee1124047805b0026135c280800701223b3406d8ed701da2c42048c0f70892066c834838d02520442003c4d701ee479c04f805b0a2a001c161829f0122054404983330c4a1db41a6408f813e016c07b8515011e30bc06384f30026001c161829f0c12024c7768f8b012205447f887930e6a2fc40dc8a7301762c42063d1ad01ed027e8eb80f680b7024c07b91e71432001c02d8a450db6023c0098333053e078c58e405b8586001c14f805b162d027667781091a09023e8f180f680970a7c009804b02060b0c082818d0245012e02581c5000e2772025c007009628fc0038093144e004c27e829f066a052a025c04b01ed013e0619075009d017e6108c1702d6028a02dc1af14f1013e027805b027605246d8405b9b42042c7a9404f9b763da40a28f568097140483680f68053054c0a78f42800f03dc8e38007162e00a414f804b01260cd4192404b800e0b0c53c4029800e0b240478a18800f055c07b8007091a0352003c15701ee14643068629002603bc07f80930662075c0e382c3053e040c304853d0a6e40e42a186db09e641541bc8007005228340a5805a800f0cc4025800713c9012e04e80ad009d001e18e82330c2e0cc45f387910f263e243b381bb0ec21b4c418804b021e1684266805f03be178c39287570eb21a0c38a80e3000e027c16980c704a607bc2f7823e81ab03dc07787e90132066c09b82c3110222a406a4157889203da0a8c19913ca17d450640dd9426055c029cac902b227da008c08106f2162c7d4917b016206040088083033e05cc06e80cb00a60b245b4805c81bb020c0cf80db23de0172008c0dd010200440a880db0dca0172065c0cb13c905ce161809482a302c40c08d6881bb06041bc85870162162c04080dd033e020c0af8dab03da3a0405a82dd13ed03760b480811f5202c40c0817302a2037402e415181b605446738dac82a305447ad863b1ec505ce0c080b122f63ea474d808102e6020c0cf80dd00ba036c76540dd859203720c0c01108920de42c38181016245ec2c5808102d2067c69c9061016a27da0c1cd6b0276359a0c0c011010611240cf4173836636ea0b7cf6d02123d8a0a8c19502d6042c0a78e491d363952051cd6d014635aa09cd17b016204fa059c1a30a660544059411d8306060408e81631e3104c622f848881eb020c05fc0ed017d03ae6f98d3d021637d2064cdbd02c6366205fc0a71b25028e0b18d64808b03242d380a3082203ac3dc8fa3081e0a640228d451b1235f46ab828101ea02fc0e540f58892045405fc4970d823632022c6c902d6103c3fb800b0b4e3e8c3dc84110d8201142e980be808b112420d8045022903ae06480a30822101c20780eb02d603d410c86c90d8e174c05f857100ce43fa05fc29902de02fa07ac6c9081e1b0474d8f111e2a1b4478940eb81ea03ac74d8d7e81eb36246a28b41167e034c10c82991afa0a040ed40eb8d8e362c23682191b12351414c8d7d05022a82051c0eb0afe032405187f700160df2051c0a3019203d436480eb02e604c43e18e9a826305bc098841d0cf503d6075857f2139) (ReplayFast.packedGroup 6 0x25ea022c22904460112038c341022d001e07b81270156001c7dc8099024d001e0558127027e052c04f8fe7000e0f340ab818f01e24152003c0ab013e04fc0a58fe70afe45d4003813d01e201c2031c0d30252034405e80b1044e088410b807b081e01bc5978ee91d2e3aac7448ef100c6379a069c22d0179034605e804303420dea00ec121035a007406880d31ece053c6de40d38216041c6d640d1824206b400e816f1b71007600e81811d3500c601886ca8183050c01440bd8182004a058c0bd1cea04b473b80b11cf602f473a8c05180e058c09d810b1cde39c40688d5c816302f473a80d307b60f647378e77021a02c473840d3817a39d40968d5d180a301c73b816b028a39bc7388e9b003a04dc10540bd885604a2058c0ab1cee02c40578e6f02c608b473d40b19cee35740b5810b1cde39ec8ca80e7002502b609380911d9101a6344858709e211ec03440a39a0e2d440a48cd48143028c050813b02922d3a051cd0516a6051466b40a199a6042c5a3407d833a0684009837b0086013442d812a80eb01744ec406d82ce123a01ac06d019a00d2036c6db0251018623e86ee80b703bc50c4055886e02d41a78b62805f060c6b68ed5028a3b02012c07f019a02ac4bb89810b9e009402790bb0c1208a4082803d066a03e410c894d005e00de4aa81131231009606680ab0012205c012821f00da02b402a40258b9e172401280cd0156002440b8037015a088c1354037815625544bb80cd020a00f419a8113123200dc4a6806100b501b606680ab0012205c2e785c9004a0a7c15b894d00b7041419880cd015625dc2db8981085600f430b80bd0c9e24b4402880703563e243c5883117361b4c26584c512fa1a9c1ff80a1014e034c4bd40558b6e03340558981085609ac137829f056e253401e8617017a193c49688051f122e6c4be80bb1015014e0888fc680a30694058403581b62c5a005c05100ea00d469f4005800a040c0924005821e3afa001c0cd080e02ac007800b1e5a0e64051854b0aaa001400186068083014c0ad80dc80731abc56e400980123b5a014c16106f100260048d6f028a3b0a004c0091ade05ac76b40098032002468a8cc10afe01f2004c109003230a401484071d6a00c401c839501a6002474d8153011e046c3654039985200c47ed8411081e1ee407e801d02720102004cc2900623f6c208840701a645ec3778e9b1ed237ec72d8efd1c363dd473c8141032a077402a82dd001100a601c810900523cfa01cc109003230a401c806d01a63a6c7b2814f00b500e60848019007201b600e80fe80833bf470d8f731e0a3dd472d80411f3201b201cc4d902120064614803901ff03fc7b240399d36465401c4109803230a46cb8dbb16b215fc1bc837d026e002c3fb9047080e054200ccc290212365c5ac8db1020e36a400c8dbf006320d409f840708f500666d881071b52049c5ac8c2900623bac20688151ab63f6c6bd840702a603f423e81151aa2053400c4153880e205406981358dde015a018c6811b62041c6d48b5918523f6c6bd813508d200c46a88139827e101c23e41359fb635ec6d886ef1aa211c401841099d6a004c084810b185234247ad8139080e034c377813482733424614813f080e03f423e8134824b3b540928ec8824f04fc0a980ab000e052c09c4121824e05b46d181211b5905b60a781451e9d049e7b18db9024e3d520a9c0ab02a604a20b2c17102ca05b20b8c17102ca3cba0b8c1651eee18dc7b9416d82da3dec31a8f3682db19143188f3482cb05940b6862b0c7e3ce20b6c1651ef218bc79941658c5a190431d8f3081930de43f9837d00ae066c44040c7818e03247b681651e89028e00b8122807f09f4597800f007d013e09881af009e0bfc05181a3033a1af40b681708347028c0d7804f05aa01ac04d800f11022ef40eb9059003d028e05181af009e0bfc16a841103c20694059c06f091e103c3628227042e069c071883b1541028e027815105fe1b6c059404f8d92013c05140fb9b6636d46db8d791a9e16640ee856f05ba03ea051c08d03463ea2027c6bf00021b1436481af05aa1b6c013811b009e06c48cf80678146019c08581651d61019e76a816b1d65013e2f580c3009e3ea4033811503063b542498ec08307060c08581491d7d06c602b808f1f46017c0cd8fa8835f02ac0d781538db6054c059c6c9016506be04f9074834b050c09b8368834704dc0a841a1827e05820b6c4af1a661af426b816c833f02447ae8b168333066408681631ca10666726813b1c8d012e0a1804a8117116c0cc404b826e022a00bc04b002d02ce05980168337070400b40238046005a068c0d1002d06460c880168333445400b41978dda005a01fc03f002d064e26e8016831f410c00b406780ce005a023c047002d01e603c801681a7034c00b418d919a005a08bc117002d062e1368016831307ec00b4185985e005a099c133002d00b6016801683031f0c00b41798b02005a0bbc7f5002d05ce2b8801682db46b400b4161a352005a0aec80d002d055e3e2801682a741b400b41519ffe005a0a5c60d002d051e7df80168287145400b413f8a2e005a09bc501002d04c63728016825f146400b412d8882005a094c53d002d048e29c8016823f14d400b411b8a66005a088c503002d043e75e81071d81040e090813b1d95)) (q (ReplayFast.packedGroup 5 0x4600c80030002089c10b8d53019a004200cc0130002002c00c801d000e010c36d805106fa161c0bd86ca803b000c000819c80330004001800b044e00640ce8007019a010c497809b02fa01ac5478acf150a436c18d8c9f1441006606680030002004682a8fdf0339002e0018001005d000e000801900ce000c36d800b000204fc0f090790aae152c36581610d49000e003800b0002004400c806704fa003c0018ba900c5000e003806f091e004413e82270016006409f86c50236122c0014019800e002c08a8011019a0004009840f029a007400c80831302009c0278baa804f009c0318d11102a00c200ec13f01fa006e36d81608033001c00580fd026e11a408a8013029a00442078407027e3f6c01380af06c6000459a8db91b5e36cc03481390d7e013c00c85db01f50046003800100220274046800b01fa004c7ed813f08d206340168033022a053435f86c5009e02447b08f5f1d02369406280831ca6260423e84151eb90046003800b000202bc03781e1176241f41138179022a004c16a814d0abe067a005c0070002006c0058227015e01bc0948007176204c402780d6801700ec00d81430002023404e800b009a097c0088111026e05a2008c155023d002e005801b000200ec003809d011a050c0098047007e01241bc809501e60adc048905501be1094056813301da004401480248017001c00d8001013a023401d8013007e20d48bd86ef1f52002401c809102620074032800b006900e604687b702863a0407580df04a2128c0298038807f04dc01990468077006c0c54039800e24f4065802981063532012c00712f5006e00d8193000e009402880290126054a012c007003600a440a806309421aec0098407072e03340a1817300760384247805300820f7c01240298036050c0c280290002006c3658395007200fc2c380c8807f004c06680c7011600ee003803d006a03d401240399f3605a402f8137071e01da014c00100361b2c2078397044e0884070821701c6001c24781a5019a00fc67f826b02ca00ec58b898100ea01ca00dc0070822000436d86bf0d8a046c013801b005202bc059401b819e006a014c143080e05fc009839500ce06240148fef00222f440474029a1ae04d2005c3f90015009658e86df15e9000600080250025000600385cf045a1b243608029022a04fc0098001010605346dc8161006a020c1bc80bf007100a60a185cf045a1b243638013010603040b98123022201e40208d48804b001c2e986c9130200a401281288053001c11686c9008a00a408a814d1b72190431b8009051236ca014c1430b9e1b240148007045a1b1c0b98977017e) (ReplayFast.packedGroup 4 0x214000400b86c6021c0534009820a004c003895d000e003c4bb832f006e001c007800b12f600244968175002100260778007035225547f4811504ca012c0528817034a0022008c007001e144c100831b12a9003e09f80070016006c4bd400b81de001c01e800700162fc439a879302022572005c00700162462006c0710229002e003811108d225dc04280a701da0624758400588d2020c053815f03da3aba001c12d190900060008003000a001c0018001019a00340058227042e004c0a680ed022a069400b811d0022003a00bc00700160034009814d00a20452008c007029a04540d280ed019a04740088af5000e069415980248023001c0a68115034a03b457980b901aa01b402e8198801f003c05b8980801f001c05489450552258a006c003000200bc003800100060034007801d0086026c0358023022a03a435f807c801f05dc003800e801b001c001800100220034007d02d00860672006c00100060044006812f01460284061840b00c2000c00080c30142028c008800d025e102c0728017001e0dec22f8190802f00040018011019a003405d840b025e0284061801f06f2153c233801700321b2a00fc0c300b20ddc064400d800e028c05080c3001a337c09f840b06f604dc823847d030e015a008c0110015006682a801f02f5))) (q (q (ReplayFast.packedGroup 3 0x32001c00b001e04444ff8009000e004421b800b001e04dc5488af50556056400b805501da12d403f85d700060452008caf10017002400782b3066a002c18f811918361e4c0098735026e025a005c00f028e0024008800f026e135c08884371426005c0098007001612d408a40179dbe046c764400b827e00240eb833513de185c21b82b313f23dfc3c887971f121e3437e86d30c9e1a9c2db84a920d2002c1c1808301da00aa008c00f0222004c00b801113ba05d44fc40178012004c19a82b3026e13cc088831f0232306c3c98735010206da008c9dd00220c6c4fb401181de002462f8f8d0f223fc41598a18801f) (ReplayFast.packedGroup 2 0x1c07781110016024400b805b001a073c08a400d801204fc0778b1709ae294c39987b11489002e0778afa800b03bc57d80ef03ae044450c800901de2c5c0448aaa8007004c0048007002210dc005800f026e000c0eb8019016a28bc00a8af5004200340024019800e003c09b811113fa276c00b80ed096a)) (q (ReplayFast.packedGroup 1 0x65c0004003801e000c002800b002203bc09681111432001c0778009066a2c5c52987331f1a3e2400681150a1e1d7436b860f02ba03644508a288023) (ReplayFast.packedGroup 0 0x30db6))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27186 : (runProg 6 (evenMask 217) (s27186,get4 s27186 0) p27186).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1.H2 := by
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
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
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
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
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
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
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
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
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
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
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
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
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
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
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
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
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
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
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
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
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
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
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2753 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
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
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2842 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2849 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2851 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2855 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2858 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2860 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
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
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3361 := (m.bitC 4 0 (by decide))
  have Z3368 := (m.bitC 4 4 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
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
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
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
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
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
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3967 := (m.poolC true [61] [16, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4077 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4315 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4381 := (m.poolC true [22, 35] [16] 0 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4383 := (m.poolC true [22, 35] [32] 0 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4581 := (m.poolC true [35, 61] [16] 0 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5902 := (m.poolC false [18] [12, 60] 0 1 (by decide))
  have Z5938 := (m.poolC false [54] [12, 60] 0 1 (by decide))
  have Z5946 := (m.poolC false [58] [12, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 63] [12] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6301 := (m.poolC false [15, 23] [12] 0 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 57] [60] 0 1 (by decide))
  have Z6341 := (m.poolC false [15, 58] [12] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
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
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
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
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [43, 63] [12] 1 0 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6685 := (m.poolC false [53, 63] [12] 0 0 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 63] [12] 1 0 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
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
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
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
  have Z7431 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 58] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h16 h62 h63 h80 h84 h92 h102 h103 h108 h124 h126 h127
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u20 := (R u84 Z989 84)
  have u28 := (R u92 Z1413 92)
  have u91 := (R u124 (R u92 (R u84 Z1448 84) 92) 124)
  have u90 := (R u124 (R u92 (R u84 Z1454 84) 92) 124)
  have u96 := (R u124 (R u92 (R u84 Z1457 84) 92) 124)
  have u76 := (R u124 (R u92 (R u84 Z1459 84) 92) 124)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u61 := (R u63 (R u45 (R u29 Z3121 29) 45) 63)
  have good : Claims4 f s27186 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3823,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z959 u20 20),(R Z5148 u102 102),(R Z959 u20 20),(R Z959 u20 20)⟩,⟨Z1947,Z6278,Z1947,Z1947⟩,⟨Z2773,(R (R Z7070 u16 16) u80 80),Z2773,Z2773⟩⟩,⟨⟨Z146,(R Z4326 u96 96),Z146,Z146⟩,⟨Z1167,(R Z5525 u91 91),Z1167,Z1167⟩,⟨Z2180,Z6436,Z2180,Z2180⟩,⟨(R u49 Z2895 49),(R (R Z7403 u16 16) u80 80),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z347,(R Z4741 u76 76),Z347,Z347⟩,⟨(R u93 Z1488 93),(R (R (R Z5759 u62 62) u102 102) u126 126),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2356 109),Z6620,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3339,Z7577,Z3339,Z3339⟩⟩,⟨⟨Z551,(R (R Z4899 u62 62) u126 126),Z551,Z551⟩,⟨(R Z1763 u102 102),Z6072,(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u113 Z2553 113),Z6820,(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3578⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3881,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u92 (R u84 Z1029 84) 92),Z5231,(R u92 (R u84 Z1029 84) 92),(R u92 (R u84 Z1029 84) 92)⟩,⟨(R u103 Z2025 103),(R (R (R Z6322 u16 16) u80 80) u108 108),(R u103 Z2025 103),(R u103 Z2025 103)⟩,⟨Z2820,Z7176,Z2820,Z2820⟩⟩,⟨⟨Z218,(R Z4386 u102 102),Z218,Z218⟩,⟨Z1203,(R (R Z5570 u62 62) u126 126),Z1203,Z1203⟩,⟨Z2229,Z6476,Z2229,Z2229⟩,⟨(R u124 Z2975 124),(R (R Z7428 u16 16) u80 80),(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩,⟨⟨(R Z379 u16 16),(R Z4772 u91 91),(R Z379 u16 16),(R Z379 u16 16)⟩,⟨(R u29 Z1505 29),(R (R Z5858 u62 62) u126 126),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨Z2435,Z6676,Z2435,Z2435⟩,⟨Z3397,Z7658,Z3397,Z3397⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R (R (R Z4964 u62 62) u76 76) u126 126),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨Z1821,Z6106,Z1821,Z1821⟩,⟨(R u49 Z2590 49),Z6851,(R u49 Z2590 49),(R u49 Z2590 49)⟩,Z3635⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4034,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1091,(R (R Z5301 u62 62) u126 126),Z1091,Z1091⟩,⟨(R u103 Z2061 103),Z6356,(R u103 Z2061 103),(R u103 Z2061 103)⟩,⟨Z2855,Z7229,Z2855,Z2855⟩⟩,⟨⟨Z275,(R Z4515 u96 96),Z275,Z275⟩,⟨Z1237,(R (R Z5618 u90 90) u102 102),Z1237,Z1237⟩,⟨Z2260,Z6552,Z2260,Z2260⟩,⟨(R u124 (R u92 Z3087 92) 124),(R (R Z7455 u16 16) u80 80),(R u124 (R u92 Z3087 92) 124),(R u124 (R u92 Z3087 92) 124)⟩⟩,⟨⟨(R u1 Z408 1),Z4816,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u63 (R u29 Z1569 29) 63),Z5984,(R u63 (R u29 Z1569 29) 63),(R u63 (R u29 Z1569 29) 63)⟩,⟨(R u49 Z2490 49),Z6725,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3462,(R Z7748 u108 108),Z3462,Z3462⟩⟩,⟨⟨(R Z720 u80 80),(R (R Z5012 u76 76) u102 102),(R Z720 u80 80),(R Z720 u80 80)⟩,⟨Z1837,Z6150,Z1837,Z1837⟩,⟨(R (R Z2653 u20 20) u60 60),(R (R Z6886 u16 16) u80 80),(R (R Z2653 u20 20) u60 60),(R (R Z2653 u20 20) u60 60)⟩,Z3719⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4134,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1136,(R Z5460 u96 96),Z1136,Z1136⟩,⟨(R u109 Z2121 109),Z6396,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2875,(R (R Z7298 u16 16) u80 80),Z2875,Z2875⟩⟩,⟨⟨Z321,(R (R Z4666 u62 62) u126 126),Z321,Z321⟩,⟨(R Z1329 u28 28),(R (R (R Z5700 u62 62) u91 91) u126 126),(R Z1329 u28 28),(R Z1329 u28 28)⟩,⟨(R u109 Z2319 109),Z6588,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R u63 Z3274 63),(R (R Z7474 u16 16) u80 80),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨Z492,(R (R Z4850 u96 96) u102 102),Z492,Z492⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6024,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2517 113),(R (R Z6780 u16 16) u80 80),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3528,(R Z7801 u108 108),Z3528,Z3528⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z5093 u102 102),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1867,Z6202,Z1867,Z1867⟩,⟨(R u113 Z2713 113),(R (R Z6942 u16 16) u80 80),(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z3771⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3829,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u84 Z972 84),(R Z5158 u102 102),(R u84 Z972 84),(R u84 Z972 84)⟩,⟨(R u103 Z2006 103),(R (R Z6294 u16 16) u80 80),(R u103 Z2006 103),(R u103 Z2006 103)⟩,⟨(R (R Z2784 u102 102) u126 126),(R (R Z7080 u16 16) u80 80),(R (R Z2784 u102 102) u126 126),(R (R Z2784 u102 102) u126 126)⟩⟩,⟨⟨(R Z164 u20 20),(R Z4336 u102 102),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z1180,(R (R Z5533 u96 96) u102 102),Z1180,Z1180⟩,⟨(R Z2185 u108 108),Z6446,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨(R u113 Z2927 113),(R (R Z7410 u16 16) u80 80),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z357,(R (R (R Z4749 u62 62) u76 76) u126 126),Z357,Z357⟩,⟨(R u93 Z1492 93),(R (R Z5781 u62 62) u126 126),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u45 Z2383 45),(R Z6636 u108 108),(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3359,Z7643,Z3359,Z3359⟩⟩,⟨⟨(R (R Z561 u76 76) u91 91),(R Z4916 u76 76),(R (R Z561 u76 76) u91 91),(R (R Z561 u76 76) u91 91)⟩,⟨(R Z1788 u39 39),Z6080,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u113 Z2557 113),Z6825,(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3594⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3886,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u92 (R u84 Z1033 84) 92),(R Z5254 u91 91),(R u92 (R u84 Z1033 84) 92),(R u92 (R u84 Z1033 84) 92)⟩,⟨(R u103 Z2029 103),(R (R Z6330 u16 16) u80 80),(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨Z2840,(R (R Z7189 u16 16) u80 80),Z2840,Z2840⟩⟩,⟨⟨(R u65 Z233 65),Z4408,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1210,(R (R Z5579 u62 62) u126 126),Z1210,Z1210⟩,⟨(R Z2236 u108 108),Z6484,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u63 Z3011 63),(R (R Z7432 u16 16) u80 80),(R u63 Z3011 63),(R u63 Z3011 63)⟩⟩,⟨⟨Z385,Z4777,Z385,Z385⟩,⟨(R u93 Z1534 93),Z5946,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R Z2457 u16 16),Z6692,(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨Z3417,(R Z7667 u108 108),Z3417,Z3417⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R (R (R Z4980 u76 76) u90 90) u96 96),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨Z1825,Z6118,Z1825,Z1825⟩,⟨(R u113 Z2605 113),Z6858,(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3644⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4050 u76 76),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1107,(R Z5422 u102 102),Z1107,Z1107⟩,⟨(R u103 Z2065 103),Z6368,(R u103 Z2065 103),(R u103 Z2065 103)⟩,⟨Z2860,Z7249,Z2860,Z2860⟩⟩,⟨⟨Z287,(R (R (R Z4546 u62 62) u96 96) u126 126),Z287,Z287⟩,⟨(R u84 Z1246 84),(R (R (R Z5636 u62 62) u90 90) u126 126),(R u84 Z1246 84),(R u84 Z1246 84)⟩,⟨(R u45 Z2301 45),Z6560,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R u124 (R u92 Z3096 92) 124),(R (R (R Z7461 u16 16) u80 80) u108 108),(R u124 (R u92 Z3096 92) 124),(R u124 (R u92 Z3096 92) 124)⟩⟩,⟨⟨(R u65 Z441 65),Z4821,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R Z1628 u28 28),Z5996,(R Z1628 u28 28),(R Z1628 u28 28)⟩,⟨(R u49 Z2505 49),(R (R Z6749 u16 16) u80 80),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3467,Z7765,Z3467,Z3467⟩⟩,⟨⟨(R Z747 u16 16),(R (R Z5022 u76 76) u102 102),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1845,Z6158,Z1845,Z1845⟩,⟨(R u124 (R u84 Z2663 84) 124),(R (R Z6902 u16 16) u80 80),(R u124 (R u84 Z2663 84) 124),(R u124 (R u84 Z2663 84) 124)⟩,Z3735⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4162,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1143,(R (R Z5471 u62 62) u126 126),Z1143,Z1143⟩,⟨Z2136,Z6412,Z2136,Z2136⟩,⟨Z2881,Z7333,Z2881,Z2881⟩⟩,⟨⟨Z328,(R (R Z4688 u62 62) u126 126),Z328,Z328⟩,⟨(R Z1381 u28 28),(R Z5713 u96 96),(R Z1381 u28 28),(R Z1381 u28 28)⟩,⟨(R u109 Z2323 109),Z6596,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3317,(R (R Z7478 u16 16) u80 80),Z3317,Z3317⟩⟩,⟨⟨(R (R Z508 u76 76) u90 90),(R (R (R Z4857 u62 62) u96 96) u126 126),(R (R Z508 u76 76) u90 90),(R (R Z508 u76 76) u90 90)⟩,⟨Z1734,(R (R Z6042 u16 16) u80 80),Z1734,Z1734⟩,⟨(R u49 Z2523 49),(R (R Z6785 u16 16) u80 80),(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3540,(R Z7818 u108 108),Z3540,Z3540⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z5105,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1871,Z6220,Z1871,Z1871⟩,⟨Z2731,Z6950,Z2731,Z2731⟩,Z3795⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3847,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u84 Z1019 84),Z5174,(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨(R u103 Z2010 103),(R (R Z6301 u16 16) u80 80),(R u103 Z2010 103),(R u103 Z2010 103)⟩,⟨(R u63 Z2789 63),Z7106,(R u63 Z2789 63),(R u63 Z2789 63)⟩⟩,⟨⟨(R u84 Z173 84),(R (R Z4363 u62 62) u126 126),(R u84 Z173 84),(R u84 Z173 84)⟩,⟨Z1191,(R (R (R Z5540 u62 62) u96 96) u126 126),Z1191,Z1191⟩,⟨Z2189,Z6460,Z2189,Z2189⟩,⟨Z2946,(R (R (R Z7416 u16 16) u80 80) u108 108),Z2946,Z2946⟩⟩,⟨⟨Z365,(R Z4755 u90 90),Z365,Z365⟩,⟨(R u93 Z1496 93),(R (R (R Z5800 u62 62) u102 102) u126 126),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u45 Z2395 45),(R Z6650 u108 108),(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3375,Z7648,Z3375,Z3375⟩⟩,⟨⟨Z569,(R Z4930 u76 76),Z569,Z569⟩,⟨(R u103 Z1798 103),Z6088,(R u103 Z1798 103),(R u103 Z1798 103)⟩,⟨(R u49 Z2576 49),Z6840,(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3614⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3980,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1042,(R Z5268 u102 102),Z1042,Z1042⟩,⟨Z2043,(R (R Z6341 u16 16) u80 80),Z2043,Z2043⟩,⟨Z2845,(R (R Z7194 u16 16) u80 80),Z2845,Z2845⟩⟩,⟨⟨Z256,(R Z4442 u90 90),Z256,Z256⟩,⟨Z1217,(R (R Z5598 u90 90) u96 96),Z1217,Z1217⟩,⟨(R Z2240 u108 108),Z6536,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u124 Z3028 124),(R (R (R Z7446 u16 16) u80 80) u108 108),(R u124 Z3028 124),(R u124 Z3028 124)⟩⟩,⟨⟨Z395,(R Z4802 u96 96),Z395,Z395⟩,⟨(R u29 Z1555 29),Z5962,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R Z2461 u16 16),Z6700,(R Z2461 u16 16),(R Z2461 u16 16)⟩,⟨Z3437,Z7674,Z3437,Z3437⟩⟩,⟨⟨Z671,(R (R (R (R Z4989 u62 62) u76 76) u90 90) u126 126),Z671,Z671⟩,⟨Z1829,Z6134,Z1829,Z1829⟩,⟨(R u113 Z2615 113),(R Z6864 u108 108),(R u113 Z2615 113),(R u113 Z2615 113)⟩,Z3651⟩⟩,⟨⟨⟨Z87,(R (R Z4079 u76 76) u96 96),Z87,Z87⟩,⟨Z1114,(R (R Z5429 u62 62) u126 126),Z1114,Z1114⟩,⟨Z2075,Z6380,Z2075,Z2075⟩,⟨Z2866,Z7259,Z2866,Z2866⟩⟩,⟨⟨(R Z296 u102 102),(R Z4556 u102 102),(R Z296 u102 102),(R Z296 u102 102)⟩,⟨(R u29 Z1267 29),(R (R (R Z5654 u91 91) u96 96) u102 102),(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨(R u45 Z2308 45),Z6572,(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨(R u63 Z3216 63),(R (R Z7466 u16 16) u80 80),(R u63 Z3216 63),(R u63 Z3216 63)⟩⟩,⟨⟨Z455,(R (R Z4827 u90 90) u96 96),Z455,Z455⟩,⟨(R (R Z1632 u16 16) u28 28),(R Z6004 u108 108),(R (R Z1632 u16 16) u28 28),(R (R Z1632 u16 16) u28 28)⟩,⟨(R u113 Z2509 113),Z6759,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3493,(R Z7776 u108 108),Z3493,Z3493⟩⟩,⟨⟨(R Z771 u80 80),(R (R (R Z5040 u62 62) u76 76) u126 126),(R Z771 u80 80),(R Z771 u80 80)⟩,⟨Z1851,(R (R Z6174 u16 16) u80 80),Z1851,Z1851⟩,⟨(R u124 Z2671 124),(R Z6925 u108 108),(R u124 Z2671 124),(R u124 Z2671 124)⟩,Z3759⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z4206 u91 91),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1147,Z5490,Z1147,Z1147⟩,⟨Z2152,Z6420,Z2152,Z2152⟩,⟨Z2885,Z7369,Z2885,Z2885⟩⟩,⟨⟨(R u103 Z336 103),(R (R Z4714 u62 62) u126 126),(R u103 Z336 103),(R u103 Z336 103)⟩,⟨(R u29 Z1470 29),(R (R (R (R Z5723 u62 62) u96 96) u102 102) u126 126),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u109 Z2328 109),(R Z6604 u108 108),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3321,(R (R Z7485 u16 16) u80 80),Z3321,Z3321⟩⟩,⟨⟨Z512,(R (R Z4866 u62 62) u126 126),Z512,Z512⟩,⟨Z1752,Z6050,Z1752,Z1752⟩,⟨(R u49 Z2527 49),(R (R Z6789 u16 16) u80 80),(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3550,(R Z7829 u108 108),Z3550,Z3550⟩⟩,⟨⟨(R Z906 u20 20),(R Z5117 u90 90),(R Z906 u20 20),(R Z906 u20 20)⟩,⟨(R u109 (R u103 Z1912 103) 109),Z6246,(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨Z2744,Z7004,Z2744,Z2744⟩,Z3801⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3866,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u92 (R u84 Z1024 84) 92),(R (R Z5188 u62 62) u126 126),(R u92 (R u84 Z1024 84) 92),(R u92 (R u84 Z1024 84) 92)⟩,⟨(R u103 Z2020 103),(R (R Z6312 u16 16) u80 80),(R u103 Z2020 103),(R u103 Z2020 103)⟩,⟨(R u63 Z2802 63),(R Z7154 u108 108),(R u63 Z2802 63),(R u63 Z2802 63)⟩⟩,⟨⟨(R u84 Z186 84),Z4381,(R u84 Z186 84),(R u84 Z186 84)⟩,⟨Z1197,(R Z5552 u102 102),Z1197,Z1197⟩,⟨Z2209,(R Z6468 u108 108),Z2209,Z2209⟩,⟨(R (R Z2969 u60 60) u62 62),(R (R Z7424 u16 16) u80 80),(R (R Z2969 u60 60) u62 62),(R (R Z2969 u60 60) u62 62)⟩⟩,⟨⟨(R Z374 u16 16),(R (R Z4766 u62 62) u126 126),(R Z374 u16 16),(R Z374 u16 16)⟩,⟨Z1500,(R (R Z5841 u62 62) u126 126),Z1500,Z1500⟩,⟨(R u109 Z2412 109),Z6660,(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3390,(R Z7653 u108 108),Z3390,Z3390⟩⟩,⟨⟨(R (R Z588 u16 16) u28 28),(R Z4956 u76 76),(R (R Z588 u16 16) u28 28),(R (R Z588 u16 16) u28 28)⟩,⟨Z1815,Z6096,Z1815,Z1815⟩,⟨(R u49 Z2586 49),Z6847,(R u49 Z2586 49),(R u49 Z2586 49)⟩,Z3618⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3994,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u93 Z1076 93),(R Z5281 u102 102),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z2047,(R (R Z6348 u16 16) u80 80),Z2047,Z2047⟩,⟨Z2850,(R (R Z7198 u16 16) u80 80),Z2850,Z2850⟩⟩,⟨⟨Z266,(R (R Z4471 u91 91) u96 96),Z266,Z266⟩,⟨Z1230,(R (R (R (R Z5606 u62 62) u90 90) u96 96) u126 126),Z1230,Z1230⟩,⟨Z2251,(R Z6544 u108 108),Z2251,Z2251⟩,⟨(R u124 Z3080 124),(R (R Z7451 u16 16) u80 80),(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩,⟨⟨Z402,Z4808,Z402,Z402⟩,⟨(R u29 Z1565 29),Z5974,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R (R Z2484 u80 80) u108 108),(R (R Z6716 u16 16) u80 80),(R (R Z2484 u80 80) u108 108),(R (R Z2484 u80 80) u108 108)⟩,⟨Z3455,Z7684,Z3455,Z3455⟩⟩,⟨⟨(R Z695 u16 16),(R (R (R Z5003 u76 76) u96 96) u102 102),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨Z1833,(R Z6142 u108 108),Z1833,Z1833⟩,⟨(R Z2649 u60 60),(R Z6868 u108 108),(R Z2649 u60 60),(R Z2649 u60 60)⟩,Z3675⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R (R Z4115 u62 62) u76 76) u126 126),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1119,(R (R (R Z5441 u62 62) u90 90) u126 126),Z1119,Z1119⟩,⟨(R u45 Z2089 45),Z6388,(R u45 Z2089 45),(R u45 Z2089 45)⟩,⟨Z2870,(R Z7277 u108 108),Z2870,Z2870⟩⟩,⟨⟨Z300,(R Z4608 u102 102),Z300,Z300⟩,⟨Z1316,(R (R Z5676 u91 91) u102 102),Z1316,Z1316⟩,⟨(R u109 Z2315 109),Z6580,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R u63 (R Z3237 u61 61) 63),(R (R (R Z7470 u16 16) u80 80) u108 108),(R u63 (R Z3237 u61 61) 63),(R u63 (R Z3237 u61 61) 63)⟩⟩,⟨⟨Z472,(R (R Z4840 u91 91) u102 102),Z472,Z472⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6012,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2513 113),Z6771,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3501,(R Z7797 u108 108),Z3501,Z3501⟩⟩,⟨⟨Z776,(R (R (R Z5052 u62 62) u76 76) u126 126),Z776,Z776⟩,⟨Z1860,Z6188,Z1860,Z1860⟩,⟨Z2681,(R (R Z6938 u16 16) u80 80),Z2681,Z2681⟩,Z3763⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4314,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1155,(R (R Z5504 u62 62) u126 126),Z1155,Z1155⟩,⟨Z2159,Z6428,Z2159,Z2159⟩,⟨Z2889,Z7383,Z2889,Z2889⟩⟩,⟨⟨Z343,(R Z4734 u76 76),Z343,Z343⟩,⟨(R u93 Z1484 93),(R (R (R Z5745 u62 62) u96 96) u126 126),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u45 Z2333 45),Z6612,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3326,Z7503,Z3326,Z3326⟩⟩,⟨⟨Z522,Z4885,Z522,Z522⟩,⟨(R Z1759 u102 102),Z6064,(R Z1759 u102 102),(R Z1759 u102 102)⟩,⟨(R u49 Z2531 49),(R Z6799 u108 108),(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3566,Z7839,Z3566,Z3566⟩⟩,⟨⟨(R u84 Z925 84),(R (R (R Z5136 u62 62) u91 91) u126 126),(R u84 Z925 84),(R u84 Z925 84)⟩,⟨Z1940,Z6260,Z1940,Z1940⟩,⟨(R Z2756 u62 62),(R Z7017 u108 108),(R Z2756 u62 62),(R Z2756 u62 62)⟩,Z3813⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3825,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z960 u20 20),Z5150,(R Z960 u20 20),(R Z960 u20 20)⟩,⟨Z1948,Z6280,Z1948,Z1948⟩,⟨(R (R Z2781 u102 102) u126 126),(R (R Z7074 u16 16) u80 80),(R (R Z2781 u102 102) u126 126),(R (R Z2781 u102 102) u126 126)⟩⟩,⟨⟨Z159,Z4330,Z159,Z159⟩,⟨Z1170,(R Z5527 u91 91),Z1170,Z1170⟩,⟨Z2182,Z6438,Z2182,Z2182⟩,⟨(R u49 Z2908 49),(R (R (R Z7404 u16 16) u80 80) u108 108),(R u49 Z2908 49),(R u49 Z2908 49)⟩⟩,⟨⟨Z353,(R (R Z4742 u76 76) u102 102),Z353,Z353⟩,⟨(R u93 Z1489 93),Z5770,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2359 109),Z6624,(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3351,(R Z7614 u108 108),Z3351,Z3351⟩⟩,⟨⟨Z556,(R Z4906 u76 76),Z556,Z556⟩,⟨Z1765,(R Z6074 u108 108),Z1765,Z1765⟩,⟨(R u113 Z2554 113),Z6821,(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3589⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3882,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u92 (R u84 Z1030 84) 92),(R (R Z5233 u62 62) u126 126),(R u92 (R u84 Z1030 84) 92),(R u92 (R u84 Z1030 84) 92)⟩,⟨(R u103 Z2026 103),(R (R (R Z6324 u16 16) u80 80) u108 108),(R u103 Z2026 103),(R u103 Z2026 103)⟩,⟨(R u103 Z2823 103),Z7180,(R u103 Z2823 103),(R u103 Z2823 103)⟩⟩,⟨⟨(R u65 Z221 65),(R Z4388 u102 102),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1204,Z5572,Z1204,Z1204⟩,⟨Z2230,Z6478,Z2230,Z2230⟩,⟨(R u124 Z2986 124),(R (R Z7429 u16 16) u80 80),(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩,⟨⟨Z380,(R Z4773 u96 96),Z380,Z380⟩,⟨(R u29 Z1506 29),(R (R Z5864 u62 62) u126 126),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨Z2440,Z6680,Z2440,Z2440⟩,⟨Z3399,Z7662,Z3399,Z3399⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R (R Z4968 u76 76) u96 96),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨Z1822,(R (R Z6110 u16 16) u80 80),Z1822,Z1822⟩,⟨(R u49 Z2591 49),Z6855,(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3639⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4042 u62 62) u126 126),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1095,(R (R Z5305 u62 62) u126 126),Z1095,Z1095⟩,⟨(R u103 Z2062 103),Z6362,(R u103 Z2062 103),(R u103 Z2062 103)⟩,⟨Z2856,(R Z7231 u108 108),Z2856,Z2856⟩⟩,⟨⟨Z281,(R (R Z4518 u96 96) u102 102),Z281,Z281⟩,⟨(R u84 Z1239 84),(R (R Z5620 u90 90) u102 102),(R u84 Z1239 84),(R u84 Z1239 84)⟩,⟨(R Z2266 u60 60),Z6554,(R Z2266 u60 60),(R Z2266 u60 60)⟩,⟨(R u124 Z3089 124),(R (R Z7456 u16 16) u80 80),(R u124 Z3089 124),(R u124 Z3089 124)⟩⟩,⟨⟨(R u1 Z414 1),(R Z4817 u102 102),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u93 Z1593 93),Z5990,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u49 Z2492 49),(R (R Z6733 u16 16) u80 80),(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3463,(R Z7749 u108 108),Z3463,Z3463⟩⟩,⟨⟨(R Z721 u80 80),(R Z5014 u76 76),(R Z721 u80 80),(R Z721 u80 80)⟩,⟨Z1838,Z6152,Z1838,Z1838⟩,⟨(R (R Z2654 u20 20) u60 60),Z6889,(R (R Z2654 u20 20) u60 60),(R (R Z2654 u20 20) u60 60)⟩,Z3722⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4136,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1137,(R (R (R Z5462 u62 62) u96 96) u126 126),Z1137,Z1137⟩,⟨(R u109 Z2122 109),Z6402,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2876,(R (R (R Z7300 u16 16) u80 80) u108 108),Z2876,Z2876⟩⟩,⟨⟨(R Z322 u39 39),(R (R Z4667 u62 62) u126 126),(R Z322 u39 39),(R Z322 u39 39)⟩,⟨(R Z1330 u28 28),(R (R (R Z5703 u62 62) u91 91) u126 126),(R Z1330 u28 28),(R Z1330 u28 28)⟩,⟨(R u109 Z2320 109),Z6590,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3284,(R (R Z7475 u16 16) u80 80),Z3284,Z3284⟩⟩,⟨⟨Z503,(R Z4852 u96 96),Z503,Z503⟩,⟨Z1712,Z6030,Z1712,Z1712⟩,⟨(R u113 Z2519 113),(R (R Z6781 u16 16) u80 80),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3531,(R Z7802 u108 108),Z3531,Z3531⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z5098,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R Z1868 u108 108),(R Z6206 u108 108),(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R u113 Z2714 113),(R (R Z6943 u16 16) u80 80),(R u113 Z2714 113),(R u113 Z2714 113)⟩,Z3773⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3830,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z988 u91 91),(R Z5161 u102 102),(R Z988 u91 91),(R Z988 u91 91)⟩,⟨(R u103 Z2007 103),(R (R Z6296 u16 16) u80 80),(R u103 Z2007 103),(R u103 Z2007 103)⟩,⟨(R (R Z2785 u102 102) u126 126),(R (R Z7081 u16 16) u80 80),(R (R Z2785 u102 102) u126 126),(R (R Z2785 u102 102) u126 126)⟩⟩,⟨⟨(R Z165 u20 20),Z4354,(R Z165 u20 20),(R Z165 u20 20)⟩,⟨Z1181,(R Z5535 u96 96),Z1181,Z1181⟩,⟨(R Z2186 u108 108),Z6454,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨(R u113 Z2933 113),(R (R Z7411 u16 16) u80 80),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z359,Z4751,Z359,Z359⟩,⟨(R u93 Z1493 93),(R (R Z5784 u62 62) u126 126),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u63 (R u45 Z2385 45) 63),(R Z6638 u108 108),(R u63 (R u45 Z2385 45) 63),(R u63 (R u45 Z2385 45) 63)⟩,⟨Z3361,Z7644,Z3361,Z3361⟩⟩,⟨⟨(R (R Z562 u76 76) u91 91),(R Z4917 u76 76),(R (R Z562 u76 76) u91 91),(R (R Z562 u76 76) u91 91)⟩,⟨Z1789,Z6082,Z1789,Z1789⟩,⟨(R u113 Z2558 113),Z6826,(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3595⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z3967 u62 62) u126 126),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u84 Z1034 84),(R (R Z5259 u96 96) u102 102),(R u84 Z1034 84),(R u84 Z1034 84)⟩,⟨Z2030,(R (R Z6334 u16 16) u80 80),Z2030,Z2030⟩,⟨Z2841,(R (R Z7190 u16 16) u80 80),Z2841,Z2841⟩⟩,⟨⟨Z244,(R (R Z4414 u62 62) u126 126),Z244,Z244⟩,⟨Z1211,(R (R Z5582 u62 62) u126 126),Z1211,Z1211⟩,⟨(R Z2237 u108 108),Z6486,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u63 Z3012 63),(R (R Z7433 u16 16) u80 80),(R u63 Z3012 63),(R u63 Z3012 63)⟩⟩,⟨⟨Z386,Z4780,Z386,Z386⟩,⟨(R (R (R Z1552 u90 90) u96 96) u126 126),Z5954,(R (R (R Z1552 u90 90) u96 96) u126 126),(R (R (R Z1552 u90 90) u96 96) u126 126)⟩,⟨(R Z2458 u16 16),Z6694,(R Z2458 u16 16),(R Z2458 u16 16)⟩,⟨Z3427,(R Z7668 u108 108),Z3427,Z3427⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R (R Z4981 u76 76) u90 90),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨Z1826,Z6122,Z1826,Z1826⟩,⟨(R u113 Z2612 113),Z6860,(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3645⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4062 u76 76),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1108,Z5424,Z1108,Z1108⟩,⟨(R u103 Z2066 103),(R Z6374 u108 108),(R u103 Z2066 103),(R u103 Z2066 103)⟩,⟨Z2862,(R Z7250 u108 108),Z2862,Z2862⟩⟩,⟨⟨Z290,(R (R (R Z4547 u62 62) u96 96) u126 126),Z290,Z290⟩,⟨(R Z1251 u96 96),(R (R (R Z5641 u62 62) u90 90) u126 126),(R Z1251 u96 96),(R Z1251 u96 96)⟩,⟨(R u45 Z2303 45),Z6562,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨(R u124 (R Z3099 u108 108) 124),(R (R Z7462 u16 16) u80 80),(R u124 (R Z3099 u108 108) 124),(R u124 (R Z3099 u108 108) 124)⟩⟩,⟨⟨(R u65 Z446 65),Z4822,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R (R Z1629 u16 16) u28 28),Z5998,(R (R Z1629 u16 16) u28 28),(R (R Z1629 u16 16) u28 28)⟩,⟨(R u113 Z2506 113),Z6752,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3488,(R Z7769 u108 108),Z3488,Z3488⟩⟩,⟨⟨(R Z748 u16 16),(R (R (R (R Z5027 u62 62) u76 76) u102 102) u126 126),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1847,Z6160,Z1847,Z1847⟩,⟨(R u124 Z2665 124),Z6905,(R u124 Z2665 124),(R u124 Z2665 124)⟩,Z3739⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z4182 u62 62) u126 126),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1144,(R Z5474 u102 102),Z1144,Z1144⟩,⟨Z2144,Z6414,Z2144,Z2144⟩,⟨Z2882,Z7335,Z2882,Z2882⟩⟩,⟨⟨Z331,(R (R Z4702 u62 62) u126 126),Z331,Z331⟩,⟨(R Z1383 u28 28),(R (R (R Z5715 u62 62) u96 96) u126 126),(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨(R u109 Z2324 109),Z6598,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3318,(R (R Z7481 u16 16) u80 80),Z3318,Z3318⟩⟩,⟨⟨(R (R Z509 u76 76) u90 90),(R Z4859 u102 102),(R (R Z509 u76 76) u90 90),(R (R Z509 u76 76) u90 90)⟩,⟨Z1735,(R (R Z6044 u16 16) u80 80),Z1735,Z1735⟩,⟨(R u49 Z2524 49),(R (R (R Z6786 u16 16) u80 80) u108 108),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3545,(R Z7819 u108 108),Z3545,Z3545⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z5108,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u45 Z1879 45),Z6232,(R u45 Z1879 45),(R u45 Z1879 45)⟩,⟨Z2734,Z6973,Z2734,Z2734⟩,Z3797⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3848,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u92 (R u84 Z1020 84) 92),(R (R Z5176 u62 62) u126 126),(R u92 (R u84 Z1020 84) 92),(R u92 (R u84 Z1020 84) 92)⟩,⟨(R u103 Z2013 103),(R (R Z6302 u16 16) u80 80),(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨Z2791,Z7110,Z2791,Z2791⟩⟩,⟨⟨(R u84 Z177 84),(R (R Z4364 u62 62) u126 126),(R u84 Z177 84),(R u84 Z177 84)⟩,⟨Z1193,(R Z5542 u102 102),Z1193,Z1193⟩,⟨Z2197,Z6462,Z2197,Z2197⟩,⟨Z2956,(R (R Z7419 u16 16) u80 80),Z2956,Z2956⟩⟩,⟨⟨Z366,(R Z4756 u91 91),Z366,Z366⟩,⟨(R u93 Z1497 93),(R (R (R Z5805 u62 62) u102 102) u126 126),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u63 (R u45 Z2398 45) 63),Z6654,(R u63 (R u45 Z2398 45) 63),(R u63 (R u45 Z2398 45) 63)⟩,⟨Z3382,Z7650,Z3382,Z3382⟩⟩,⟨⟨Z574,(R Z4933 u76 76),Z574,Z574⟩,⟨Z1800,Z6090,Z1800,Z1800⟩,⟨(R u49 Z2577 49),(R Z6841 u108 108),(R u49 Z2577 49),(R u49 Z2577 49)⟩,Z3615⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3990,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u29 Z1044 29),Z5270,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z2044,(R (R Z6342 u16 16) u80 80),Z2044,Z2044⟩,⟨Z2846,(R (R (R Z7195 u16 16) u80 80) u108 108),Z2846,Z2846⟩⟩,⟨⟨Z261,(R (R (R Z4462 u62 62) u90 90) u126 126),Z261,Z261⟩,⟨Z1221,(R (R (R Z5599 u90 90) u96 96) u102 102),Z1221,Z1221⟩,⟨Z2241,Z6538,Z2241,Z2241⟩,⟨(R u124 Z3033 124),(R (R Z7447 u16 16) u80 80),(R u124 Z3033 124),(R u124 Z3033 124)⟩⟩,⟨⟨Z398,Z4803,Z398,Z398⟩,⟨(R u29 Z1556 29),Z5964,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨Z2475,Z6713,Z2475,Z2475⟩,⟨Z3451,Z7677,Z3451,Z3451⟩⟩,⟨⟨(R Z692 u16 16),(R (R (R Z4991 u76 76) u91 91) u96 96),(R Z692 u16 16),(R Z692 u16 16)⟩,⟨Z1830,Z6136,Z1830,Z1830⟩,⟨(R u113 Z2617 113),(R Z6865 u108 108),(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3656⟩⟩,⟨⟨⟨Z88,(R (R Z4086 u76 76) u102 102),Z88,Z88⟩,⟨Z1116,(R (R Z5434 u90 90) u102 102),Z1116,Z1116⟩,⟨Z2076,Z6382,Z2076,Z2076⟩,⟨Z2867,(R Z7265 u108 108),Z2867,Z2867⟩⟩,⟨⟨(R Z297 u102 102),(R (R Z4581 u62 62) u126 126),(R Z297 u102 102),(R Z297 u102 102)⟩,⟨Z1278,(R (R (R (R Z5661 u62 62) u91 91) u96 96) u126 126),Z1278,Z1278⟩,⟨(R (R u45 Z2312 45) u61 61),(R Z6574 u108 108),(R (R u45 Z2312 45) u61 61),(R (R u45 Z2312 45) u61 61)⟩,⟨(R u63 (R Z3233 u61 61) 63),(R (R Z7467 u16 16) u80 80),(R u63 (R Z3233 u61 61) 63),(R u63 (R Z3233 u61 61) 63)⟩⟩,⟨⟨Z459,(R Z4833 u90 90),Z459,Z459⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6006,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2510 113),Z6763,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3495,(R Z7777 u108 108),Z3495,Z3495⟩⟩,⟨⟨(R Z772 u80 80),(R (R (R Z5045 u62 62) u76 76) u126 126),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨Z1854,Z6178,Z1854,Z1854⟩,⟨(R u124 (R u84 Z2672 84) 124),(R (R Z6932 u16 16) u80 80),(R u124 (R u84 Z2672 84) 124),(R u124 (R u84 Z2672 84) 124)⟩,Z3760⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z4246 u62 62) u126 126),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1148,(R (R Z5492 u62 62) u126 126),Z1148,Z1148⟩,⟨Z2153,(R Z6422 u108 108),Z2153,Z2153⟩,⟨Z2886,(R Z7370 u108 108),Z2886,Z2886⟩⟩,⟨⟨Z340,(R (R Z4715 u62 62) u126 126),Z340,Z340⟩,⟨(R u29 Z1475 29),(R Z5734 u96 96),(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨Z2329,Z6606,Z2329,Z2329⟩,⟨Z3323,(R (R Z7486 u16 16) u80 80),Z3323,Z3323⟩⟩,⟨⟨Z515,(R Z4869 u102 102),Z515,Z515⟩,⟨Z1753,Z6052,Z1753,Z1753⟩,⟨(R u49 Z2528 49),(R (R Z6790 u16 16) u80 80),(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3555,Z7833,Z3555,Z3555⟩⟩,⟨⟨(R Z907 u20 20),(R (R Z5118 u90 90) u102 102),(R Z907 u20 20),(R Z907 u20 20)⟩,⟨Z1931,Z6248,Z1931,Z1931⟩,⟨Z2746,(R Z7009 u108 108),Z2746,Z2746⟩,Z3803⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3868,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u84 Z1025 84),Z5212,(R u84 Z1025 84),(R u84 Z1025 84)⟩,⟨(R u103 Z2021 103),(R (R Z6314 u16 16) u80 80),(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨(R Z2810 u39 39),Z7158,(R Z2810 u39 39),(R Z2810 u39 39)⟩⟩,⟨⟨(R Z189 u76 76),Z4382,(R Z189 u76 76),(R Z189 u76 76)⟩,⟨Z1198,(R Z5555 u102 102),Z1198,Z1198⟩,⟨Z2211,Z6470,Z2211,Z2211⟩,⟨(R Z2970 u60 60),(R (R Z7425 u16 16) u80 80),(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨(R Z375 u16 16),Z4769,(R Z375 u16 16),(R Z375 u16 16)⟩,⟨(R u29 Z1501 29),(R (R Z5845 u62 62) u126 126),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 (R u103 Z2419 103) 109),Z6662,(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,⟨Z3392,Z7654,Z3392,Z3392⟩⟩,⟨⟨(R (R Z590 u16 16) u28 28),(R (R Z4957 u76 76) u102 102),(R (R Z590 u16 16) u28 28),(R (R Z590 u16 16) u28 28)⟩,⟨Z1818,Z6098,Z1818,Z1818⟩,⟨(R u49 Z2587 49),Z6848,(R u49 Z2587 49),(R u49 Z2587 49)⟩,Z3619⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z3998 u90 90),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u93 Z1077 93),(R (R (R Z5283 u62 62) u102 102) u126 126),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z2048,Z6350,Z2048,Z2048⟩,⟨Z2851,(R (R Z7199 u16 16) u80 80),Z2851,Z2851⟩⟩,⟨⟨Z267,(R (R (R Z4506 u62 62) u91 91) u126 126),Z267,Z267⟩,⟨Z1231,(R (R Z5608 u90 90) u102 102),Z1231,Z1231⟩,⟨Z2253,Z6546,Z2253,Z2253⟩,⟨(R u124 (R u92 Z3082 92) 124),(R (R Z7452 u16 16) u80 80),(R u124 (R u92 Z3082 92) 124),(R u124 (R u92 Z3082 92) 124)⟩⟩,⟨⟨(R Z403 u80 80),Z4809,(R Z403 u80 80),(R Z403 u80 80)⟩,⟨(R u63 (R u29 Z1566 29) 63),Z5976,(R u63 (R u29 Z1566 29) 63),(R u63 (R u29 Z1566 29) 63)⟩,⟨(R Z2485 u80 80),Z6719,(R Z2485 u80 80),(R Z2485 u80 80)⟩,⟨Z3456,(R Z7741 u108 108),Z3456,Z3456⟩⟩,⟨⟨Z714,(R (R Z5005 u76 76) u96 96),Z714,Z714⟩,⟨Z1834,(R Z6144 u108 108),Z1834,Z1834⟩,⟨(R (R Z2650 u20 20) u60 60),Z6869,(R (R Z2650 u20 20) u60 60),(R (R Z2650 u20 20) u60 60)⟩,Z3679⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R (R Z4116 u62 62) u76 76) u126 126),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1121,(R (R (R Z5452 u62 62) u91 91) u126 126),Z1121,Z1121⟩,⟨(R u109 Z2110 109),Z6390,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2871,Z7278,Z2871,Z2871⟩⟩,⟨⟨Z302,(R (R (R Z4614 u62 62) u102 102) u126 126),Z302,Z302⟩,⟨Z1325,(R (R (R (R Z5678 u62 62) u91 91) u102 102) u126 126),Z1325,Z1325⟩,⟨(R u109 Z2316 109),Z6582,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3264,(R (R (R Z7471 u16 16) u80 80) u108 108),Z3264,Z3264⟩⟩,⟨⟨Z475,(R Z4844 u91 91),Z475,Z475⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6014,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2514 113),Z6774,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3505,(R Z7798 u108 108),Z3505,Z3505⟩⟩,⟨⟨Z830,(R Z5062 u96 96),Z830,Z830⟩,⟨Z1863,Z6194,Z1863,Z1863⟩,⟨(R u49 Z2682 49),(R (R (R Z6939 u16 16) u80 80) u108 108),(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z3764⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4315,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1158,(R Z5511 u90 90),Z1158,Z1158⟩,⟨Z2170,Z6430,Z2170,Z2170⟩,⟨Z2890,Z7387,Z2890,Z2890⟩⟩,⟨⟨(R u103 Z344 103),(R Z4737 u76 76),(R u103 Z344 103),(R u103 Z344 103)⟩,⟨(R u93 Z1485 93),(R (R (R Z5748 u62 62) u96 96) u126 126),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u45 Z2334 45),Z6614,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3333,Z7534,Z3333,Z3333⟩⟩,⟨⟨Z524,(R (R Z4887 u62 62) u126 126),Z524,Z524⟩,⟨(R Z1760 u102 102),Z6066,(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨(R u49 Z2532 49),Z6801,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3572,Z7845,Z3572,Z3572⟩⟩,⟨⟨(R Z934 u90 90),(R (R Z5139 u96 96) u102 102),(R Z934 u90 90),(R Z934 u90 90)⟩,⟨Z1943,Z6262,Z1943,Z1943⟩,⟨Z2757,Z7022,Z2757,Z2757⟩,Z3816⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3826,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u84 Z968 84),Z5153,(R u84 Z968 84),(R u84 Z968 84)⟩,⟨Z1950,Z6290,Z1950,Z1950⟩,⟨(R Z2782 u126 126),(R (R (R Z7075 u16 16) u80 80) u108 108),(R Z2782 u126 126),(R Z2782 u126 126)⟩⟩,⟨⟨(R Z162 u20 20),Z4332,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z1172,(R Z5528 u91 91),Z1172,Z1172⟩,⟨(R Z2183 u108 108),Z6442,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R Z2916 u61 61),(R (R Z7405 u16 16) u80 80),(R Z2916 u61 61),(R Z2916 u61 61)⟩⟩,⟨⟨Z354,(R Z4744 u76 76),Z354,Z354⟩,⟨(R u93 Z1490 93),(R (R Z5772 u62 62) u126 126),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2362 109),(R Z6630 u108 108),(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨Z3352,Z7618,Z3352,Z3352⟩⟩,⟨⟨(R (R Z559 u76 76) u91 91),(R (R Z4910 u76 76) u96 96),(R (R Z559 u76 76) u91 91),(R (R Z559 u76 76) u91 91)⟩,⟨(R Z1786 u39 39),(R Z6076 u108 108),(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨(R u113 Z2555 113),(R Z6822 u108 108),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3591⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3883,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u84 Z1031 84),(R (R Z5238 u90 90) u102 102),(R u84 Z1031 84),(R u84 Z1031 84)⟩,⟨(R u103 Z2027 103),(R (R Z6326 u16 16) u80 80),(R u103 Z2027 103),(R u103 Z2027 103)⟩,⟨(R u103 Z2829 103),Z7187,(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨(R u65 Z227 65),Z4402,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1205,(R (R Z5575 u62 62) u126 126),Z1205,Z1205⟩,⟨Z2231,Z6480,Z2231,Z2231⟩,⟨(R (R Z2997 u90 90) u126 126),(R (R Z7430 u16 16) u80 80),(R (R Z2997 u90 90) u126 126),(R (R Z2997 u90 90) u126 126)⟩⟩,⟨⟨Z382,Z4774,Z382,Z382⟩,⟨(R u29 Z1508 29),Z5902,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨Z2452,Z6685,Z2452,Z2452⟩,⟨Z3401,Z7665,Z3401,Z3401⟩⟩,⟨⟨(R u45 (R u29 Z637 29) 45),(R Z4969 u76 76),(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨Z1823,Z6114,Z1823,Z1823⟩,⟨(R u113 Z2602 113),(R Z6856 u108 108),(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3641⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4043 u62 62) u126 126),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1096,(R (R Z5308 u62 62) u126 126),Z1096,Z1096⟩,⟨(R u103 Z2063 103),Z6364,(R u103 Z2063 103),(R u103 Z2063 103)⟩,⟨Z2858,Z7237,Z2858,Z2858⟩⟩,⟨⟨Z284,(R Z4531 u96 96),Z284,Z284⟩,⟨(R u84 Z1240 84),(R (R (R (R Z5623 u62 62) u90 90) u102 102) u126 126),(R u84 Z1240 84),(R u84 Z1240 84)⟩,⟨(R u45 Z2297 45),Z6556,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R u124 (R u92 Z3091 92) 124),(R (R Z7459 u16 16) u80 80),(R u124 (R u92 Z3091 92) 124),(R u124 (R u92 Z3091 92) 124)⟩⟩,⟨⟨Z429,Z4819,Z429,Z429⟩,⟨(R (R (R Z1604 u91 91) u96 96) u127 127),Z5992,(R (R (R Z1604 u91 91) u96 96) u127 127),(R (R (R Z1604 u91 91) u96 96) u127 127)⟩,⟨(R u49 Z2497 49),Z6736,(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨Z3464,(R Z7753 u108 108),Z3464,Z3464⟩⟩,⟨⟨Z722,(R Z5017 u76 76),Z722,Z722⟩,⟨Z1839,Z6154,Z1839,Z1839⟩,⟨(R u124 Z2659 124),Z6893,(R u124 Z2659 124),(R u124 Z2659 124)⟩,Z3729⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z4138 u90 90),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1140,(R Z5464 u102 102),Z1140,Z1140⟩,⟨(R u109 Z2128 109),Z6404,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z2878,(R (R Z7305 u16 16) u80 80),Z2878,Z2878⟩⟩,⟨⟨(R Z323 u39 39),(R (R Z4686 u62 62) u126 126),(R Z323 u39 39),(R Z323 u39 39)⟩,⟨Z1375,(R (R Z5708 u96 96) u102 102),Z1375,Z1375⟩,⟨(R u109 Z2321 109),Z6592,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R u124 Z3307 124),(R (R Z7476 u16 16) u80 80),(R u124 Z3307 124),(R u124 Z3307 124)⟩⟩,⟨⟨(R (R Z506 u76 76) u90 90),(R Z4854 u96 96),(R (R Z506 u76 76) u90 90),(R (R Z506 u76 76) u90 90)⟩,⟨Z1723,Z6034,Z1723,Z1723⟩,⟨(R u113 Z2521 113),(R (R Z6783 u16 16) u80 80),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3534,Z7803,Z3534,Z3534⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z5100 u62 62) u126 126),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R Z1869 u108 108),Z6210,(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨(R u113 Z2719 113),(R (R Z6944 u16 16) u80 80),(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z3793⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3841,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u92 (R u84 Z1017 84) 92),(R (R (R Z5163 u62 62) u102 102) u126 126),(R u92 (R u84 Z1017 84) 92),(R u92 (R u84 Z1017 84) 92)⟩,⟨(R u103 Z2008 103),(R (R Z6298 u16 16) u80 80),(R u103 Z2008 103),(R u103 Z2008 103)⟩,⟨(R (R Z2786 u102 102) u126 126),Z7099,(R (R Z2786 u102 102) u126 126),(R (R Z2786 u102 102) u126 126)⟩⟩,⟨⟨(R Z166 u20 20),Z4356,(R Z166 u20 20),(R Z166 u20 20)⟩,⟨Z1184,(R Z5537 u96 96),Z1184,Z1184⟩,⟨Z2187,Z6456,Z2187,Z2187⟩,⟨(R u113 Z2939 113),(R (R Z7414 u16 16) u80 80),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z360,Z4753,Z360,Z360⟩,⟨(R u93 Z1494 93),(R Z5797 u102 102),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u45 Z2386 45),(R Z6640 u108 108),(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3368,(R Z7645 u108 108),Z3368,Z3368⟩⟩,⟨⟨(R (R Z563 u76 76) u91 91),(R (R (R Z4919 u62 62) u76 76) u126 126),(R (R Z563 u76 76) u91 91),(R (R Z563 u76 76) u91 91)⟩,⟨(R u103 Z1796 103),Z6084,(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨Z2574,Z6827,Z2574,Z2574⟩,Z3602⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z3974 u76 76),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u92 (R u84 Z1035 84) 92),(R Z5264 u96 96),(R u92 (R u84 Z1035 84) 92),(R u92 (R u84 Z1035 84) 92)⟩,⟨Z2041,(R (R Z6336 u16 16) u80 80),Z2041,Z2041⟩,⟨Z2842,(R (R Z7192 u16 16) u80 80),Z2842,Z2842⟩⟩,⟨⟨Z247,(R (R Z4415 u62 62) u126 126),Z247,Z247⟩,⟨Z1215,(R (R (R Z5587 u90 90) u91 91) u96 96),Z1215,Z1215⟩,⟨(R Z2238 u108 108),Z6488,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u63 Z3017 63),(R (R Z7444 u16 16) u80 80),(R u63 Z3017 63),(R u63 Z3017 63)⟩⟩,⟨⟨Z389,(R (R Z4782 u62 62) u126 126),Z389,Z389⟩,⟨Z1553,Z5956,Z1553,Z1553⟩,⟨(R Z2459 u16 16),Z6696,(R Z2459 u16 16),(R Z2459 u16 16)⟩,⟨Z3432,(R Z7669 u108 108),Z3432,Z3432⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R Z4984 u76 76) u90 90),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨Z1827,Z6130,Z1827,Z1827⟩,⟨(R u113 Z2613 113),Z6862,(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3647⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4070 u76 76) u90 90),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1111,Z5426,Z1111,Z1111⟩,⟨Z2073,(R Z6376 u108 108),Z2073,Z2073⟩,⟨Z2864,Z7251,Z2864,Z2864⟩⟩,⟨⟨Z294,(R (R (R Z4548 u62 62) u96 96) u126 126),Z294,Z294⟩,⟨(R u29 Z1255 29),(R (R (R Z5645 u62 62) u90 90) u126 126),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u45 Z2305 45),Z6568,(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R (R Z7463 u16 16) u80 80),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z4824 u62 62) u126 126),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R Z1630 u16 16),Z6000,(R Z1630 u16 16),(R Z1630 u16 16)⟩,⟨(R u113 Z2507 113),Z6756,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3489,Z7770,Z3489,Z3489⟩⟩,⟨⟨Z750,(R Z5037 u76 76),Z750,Z750⟩,⟨Z1848,Z6162,Z1848,Z1848⟩,⟨(R u124 Z2668 124),(R Z6910 u108 108),(R u124 Z2668 124),(R u124 Z2668 124)⟩,Z3756⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z4183 u62 62) u126 126),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1145,(R Z5477 u102 102),Z1145,Z1145⟩,⟨Z2150,Z6416,Z2150,Z2150⟩,⟨Z2883,(R Z7336 u108 108),Z2883,Z2883⟩⟩,⟨⟨Z334,(R (R Z4703 u62 62) u126 126),Z334,Z334⟩,⟨(R u29 Z1468 29),(R (R Z5718 u96 96) u102 102),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u109 Z2325 109),Z6600,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3319,(R (R Z7482 u16 16) u80 80),Z3319,Z3319⟩⟩,⟨⟨(R Z510 u90 90),Z4862,(R Z510 u90 90),(R Z510 u90 90)⟩,⟨Z1736,Z6046,Z1736,Z1736⟩,⟨(R u49 Z2525 49),(R (R Z6787 u16 16) u80 80),(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3546,(R Z7822 u108 108),Z3546,Z3546⟩⟩,⟨⟨Z883,Z5111,Z883,Z883⟩,⟨(R u45 Z1880 45),Z6238,(R u45 Z1880 45),(R u45 Z1880 45)⟩,⟨Z2737,Z6974,Z2737,Z2737⟩,Z3799⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3854,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u84 Z1021 84),(R (R Z5181 u62 62) u126 126),(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨(R u103 Z2015 103),(R (R Z6304 u16 16) u80 80),(R u103 Z2015 103),(R u103 Z2015 103)⟩,⟨(R u63 Z2792 63),(R Z7111 u108 108),(R u63 Z2792 63),(R u63 Z2792 63)⟩⟩,⟨⟨(R u84 Z179 84),(R Z4374 u91 91),(R u84 Z179 84),(R u84 Z179 84)⟩,⟨Z1195,Z5547,Z1195,Z1195⟩,⟨Z2198,Z6464,Z2198,Z2198⟩,⟨(R (R Z2967 u60 60) u62 62),(R (R Z7421 u16 16) u80 80),(R (R Z2967 u60 60) u62 62),(R (R Z2967 u60 60) u62 62)⟩⟩,⟨⟨Z369,(R Z4757 u96 96),Z369,Z369⟩,⟨(R u93 Z1498 93),(R (R (R Z5809 u62 62) u102 102) u126 126),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u109 Z2409 109),Z6656,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3385,Z7651,Z3385,Z3385⟩⟩,⟨⟨Z580,(R (R (R Z4935 u62 62) u76 76) u126 126),Z580,Z580⟩,⟨(R u103 Z1808 103),Z6092,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u49 Z2578 49),Z6842,(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3616⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3991,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u29 Z1057 29),Z5273,(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨Z2045,(R (R Z6344 u16 16) u80 80),Z2045,Z2045⟩,⟨Z2847,(R (R Z7196 u16 16) u80 80),Z2847,Z2847⟩⟩,⟨⟨Z262,(R (R (R Z4463 u62 62) u90 90) u126 126),Z262,Z262⟩,⟨(R Z1224 u20 20),(R (R Z5601 u90 90) u96 96),(R Z1224 u20 20),(R Z1224 u20 20)⟩,⟨Z2246,Z6540,Z2246,Z2246⟩,⟨(R (R Z3051 u91 91) u127 127),(R (R Z7448 u16 16) u80 80),(R (R Z3051 u91 91) u127 127),(R (R Z3051 u91 91) u127 127)⟩⟩,⟨⟨(R Z400 u80 80),(R Z4804 u102 102),(R Z400 u80 80),(R Z400 u80 80)⟩,⟨(R u63 (R u29 Z1557 29) 63),(R (R Z5970 u16 16) u80 80),(R u63 (R u29 Z1557 29) 63),(R u63 (R u29 Z1557 29) 63)⟩,⟨(R Z2482 u108 108),Z6714,(R Z2482 u108 108),(R Z2482 u108 108)⟩,⟨Z3452,Z7678,Z3452,Z3452⟩⟩,⟨⟨(R Z693 u16 16),(R (R (R (R Z5000 u62 62) u76 76) u91 91) u126 126),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨Z1831,Z6138,Z1831,Z1831⟩,⟨Z2626,(R Z6866 u108 108),Z2626,Z2626⟩,Z3671⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z4094 u76 76),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1117,(R Z5436 u90 90),Z1117,Z1117⟩,⟨(R Z2082 u102 102),Z6384,(R Z2082 u102 102),(R Z2082 u102 102)⟩,⟨Z2868,Z7266,Z2868,Z2868⟩⟩,⟨⟨(R Z298 u102 102),(R (R Z4583 u62 62) u126 126),(R Z298 u102 102),(R Z298 u102 102)⟩,⟨(R u93 Z1299 93),(R Z5668 u91 91),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u109 Z2313 109),(R Z6576 u108 108),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R u63 (R Z3234 u61 61) 63),(R (R (R Z7468 u16 16) u80 80) u108 108),(R u63 (R Z3234 u61 61) 63),(R u63 (R Z3234 u61 61) 63)⟩⟩,⟨⟨Z460,(R (R (R Z4836 u62 62) u90 90) u126 126),Z460,Z460⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6008,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2511 113),(R (R Z6764 u16 16) u80 80),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3498,(R Z7781 u108 108),Z3498,Z3498⟩⟩,⟨⟨(R Z773 u80 80),(R Z5047 u76 76),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z1856,Z6182,Z1856,Z1856⟩,⟨(R u84 Z2673 84),(R (R Z6934 u16 16) u80 80),(R u84 Z2673 84),(R u84 Z2673 84)⟩,Z3761⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z4247 u62 62) u126 126),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1149,(R (R Z5497 u62 62) u126 126),Z1149,Z1149⟩,⟨Z2156,(R Z6424 u108 108),Z2156,Z2156⟩,⟨Z2887,Z7376,Z2887,Z2887⟩⟩,⟨⟨(R u103 Z341 103),(R (R Z4716 u62 62) u126 126),(R u103 Z341 103),(R u103 Z341 103)⟩,⟨(R u29 Z1477 29),(R (R (R Z5736 u62 62) u96 96) u126 126),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u45 Z2330 45),Z6608,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3324,(R (R Z7487 u16 16) u80 80),Z3324,Z3324⟩⟩,⟨⟨Z518,(R Z4872 u102 102),Z518,Z518⟩,⟨Z1754,Z6054,Z1754,Z1754⟩,⟨(R u49 Z2529 49),(R (R Z6791 u16 16) u80 80),(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3559,Z7834,Z3559,Z3559⟩⟩,⟨⟨(R u84 Z921 84),(R Z5122 u90 90),(R u84 Z921 84),(R u84 Z921 84)⟩,⟨Z1936,Z6254,Z1936,Z1936⟩,⟨Z2750,Z7010,Z2750,Z2750⟩,Z3810⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3875,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u92 (R u84 Z1026 84) 92),(R (R Z5220 u62 62) u126 126),(R u92 (R u84 Z1026 84) 92),(R u92 (R u84 Z1026 84) 92)⟩,⟨(R u103 Z2022 103),(R (R Z6316 u16 16) u80 80),(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨(R u103 Z2816 103),Z7169,(R u103 Z2816 103),(R u103 Z2816 103)⟩⟩,⟨⟨Z194,Z4383,Z194,Z194⟩,⟨Z1199,(R (R (R Z5557 u62 62) u102 102) u126 126),Z1199,Z1199⟩,⟨Z2212,Z6472,Z2212,Z2212⟩,⟨(R Z2971 u62 62),(R (R Z7426 u16 16) u80 80),(R Z2971 u62 62),(R Z2971 u62 62)⟩⟩,⟨⟨(R Z377 u16 16),Z4770,(R Z377 u16 16),(R Z377 u16 16)⟩,⟨(R u29 Z1502 29),(R (R Z5848 u62 62) u126 126),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 Z2421 109),Z6666,(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3393,Z7655,Z3393,Z3393⟩⟩,⟨⟨(R (R Z591 u16 16) u28 28),(R Z4959 u76 76),(R (R Z591 u16 16) u28 28),(R (R Z591 u16 16) u28 28)⟩,⟨Z1819,Z6102,Z1819,Z1819⟩,⟨(R u49 Z2588 49),(R Z6849 u108 108),(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3620⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4006 u96 96),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u93 Z1082 93),Z5294,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z2049,Z6352,Z2049,Z2049⟩,⟨Z2852,(R (R Z7200 u16 16) u80 80),Z2852,Z2852⟩⟩,⟨⟨Z268,(R (R (R Z4507 u62 62) u91 91) u126 126),Z268,Z268⟩,⟨(R u84 Z1233 84),(R Z5610 u90 90),(R u84 Z1233 84),(R u84 Z1233 84)⟩,⟨Z2255,Z6548,Z2255,Z2255⟩,⟨(R u124 Z3083 124),(R (R Z7453 u16 16) u80 80),(R u124 Z3083 124),(R u124 Z3083 124)⟩⟩,⟨⟨(R Z404 u80 80),(R (R Z4811 u62 62) u126 126),(R Z404 u80 80),(R Z404 u80 80)⟩,⟨(R u29 Z1567 29),Z5978,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R (R Z2486 u80 80) u108 108),Z6723,(R (R Z2486 u80 80) u108 108),(R (R Z2486 u80 80) u108 108)⟩,⟨Z3458,Z7742,Z3458,Z3458⟩⟩,⟨⟨(R Z718 u80 80),(R (R Z5008 u76 76) u96 96),(R Z718 u80 80),(R Z718 u80 80)⟩,⟨Z1835,Z6146,Z1835,Z1835⟩,⟨(R Z2651 u20 20),Z6873,(R Z2651 u20 20),(R Z2651 u20 20)⟩,Z3708⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4130,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1125,(R (R Z5455 u96 96) u102 102),Z1125,Z1125⟩,⟨(R u109 Z2115 109),Z6392,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2872,Z7279,Z2872,Z2872⟩⟩,⟨⟨Z305,(R (R (R Z4615 u62 62) u102 102) u126 126),Z305,Z305⟩,⟨Z1327,(R (R (R Z5691 u62 62) u91 91) u126 126),Z1327,Z1327⟩,⟨(R u109 Z2317 109),Z6584,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R u63 Z3272 63),(R (R (R Z7472 u16 16) u80 80) u108 108),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨Z478,(R (R (R Z4847 u62 62) u91 91) u126 126),Z478,Z478⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6016,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2515 113),Z6778,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3506,(R Z7799 u108 108),Z3506,Z3506⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z5071 u62 62) u126 126),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R Z1865 u108 108),Z6198,(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨(R Z2705 u61 61),(R (R Z6940 u16 16) u80 80),(R Z2705 u61 61),(R Z2705 u61 61)⟩,Z3765⟩⟩,⟨⟨⟨Z139,Z4316,Z139,Z139⟩,⟨Z1160,(R (R (R Z5519 u62 62) u90 90) u126 126),Z1160,Z1160⟩,⟨Z2171,Z6432,Z2171,Z2171⟩,⟨Z2891,(R (R Z7399 u16 16) u80 80),Z2891,Z2891⟩⟩,⟨⟨(R u103 Z345 103),(R (R Z4738 u76 76) u90 90),(R u103 Z345 103),(R u103 Z345 103)⟩,⟨(R u93 Z1486 93),(R Z5754 u102 102),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u45 Z2336 45),Z6616,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3335,Z7552,Z3335,Z3335⟩⟩,⟨⟨Z531,(R (R Z4892 u62 62) u126 126),Z531,Z531⟩,⟨(R Z1761 u102 102),Z6068,(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R u113 Z2549 113),Z6806,(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3574⟩,⟨⟨Z936,(R Z5141 u96 96),Z936,Z936⟩,⟨Z1945,(R Z6266 u108 108),Z1945,Z1945⟩,⟨(R Z2760 u62 62),(R (R Z7038 u16 16) u80 80),(R Z2760 u62 62),(R Z2760 u62 62)⟩,Z3818⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3827,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u84 Z969 84),(R (R Z5155 u62 62) u126 126),(R u84 Z969 84),(R u84 Z969 84)⟩,⟨(R u103 Z2004 103),Z6292,(R u103 Z2004 103),(R u103 Z2004 103)⟩,⟨(R Z2783 u102 102),(R (R Z7078 u16 16) u80 80),(R Z2783 u102 102),(R Z2783 u102 102)⟩⟩,⟨⟨Z163,(R Z4334 u102 102),Z163,Z163⟩,⟨Z1177,(R (R (R Z5530 u62 62) u91 91) u126 126),Z1177,Z1177⟩,⟨(R Z2184 u108 108),Z6444,(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨(R u113 Z2921 113),(R (R Z7409 u16 16) u80 80),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z356,(R Z4747 u76 76),Z356,Z356⟩,⟨(R u93 Z1491 93),(R (R Z5777 u62 62) u126 126),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R (R Z2381 u102 102) u126 126),(R Z6632 u108 108),(R (R Z2381 u102 102) u126 126),(R (R Z2381 u102 102) u126 126)⟩,⟨Z3357,Z7629,Z3357,Z3357⟩⟩,⟨⟨(R Z560 u76 76),(R Z4911 u76 76),(R Z560 u76 76),(R Z560 u76 76)⟩,⟨(R Z1787 u39 39),Z6078,(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u113 Z2556 113),Z6824,(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3593⟩⟩,⟨⟨⟨Z35,Z3885,Z35,Z35⟩,⟨(R u92 (R u84 Z1032 84) 92),(R (R (R Z5245 u62 62) u90 90) u126 126),(R u92 (R u84 Z1032 84) 92),(R u92 (R u84 Z1032 84) 92)⟩,⟨(R u103 Z2028 103),(R (R Z6328 u16 16) u80 80),(R u103 Z2028 103),(R u103 Z2028 103)⟩,⟨(R Z2835 u127 127),(R (R Z7188 u16 16) u80 80),(R Z2835 u127 127),(R Z2835 u127 127)⟩⟩,⟨⟨(R u65 Z232 65),Z4406,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1209,Z5577,Z1209,Z1209⟩,⟨Z2235,Z6482,Z2235,Z2235⟩,⟨Z2999,(R (R Z7431 u16 16) u80 80),Z2999,Z2999⟩⟩,⟨⟨Z383,(R Z4775 u102 102),Z383,Z383⟩,⟨(R Z1526 u62 62),Z5938,(R Z1526 u62 62),(R Z1526 u62 62)⟩,⟨Z2456,Z6690,Z2456,Z2456⟩,⟨Z3403,Z7666,Z3403,Z3403⟩⟩,⟨⟨(R u45 (R u29 Z638 29) 45),(R (R (R Z4977 u62 62) u76 76) u126 126),(R u45 (R u29 Z638 29) 45),(R u45 (R u29 Z638 29) 45)⟩,⟨Z1824,Z6116,Z1824,Z1824⟩,⟨(R u113 Z2604 113),Z6857,(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3642⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4044 u62 62) u126 126),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1102,(R Z5420 u96 96),Z1102,Z1102⟩,⟨(R u103 Z2064 103),Z6366,(R u103 Z2064 103),(R u103 Z2064 103)⟩,⟨Z2859,Z7248,Z2859,Z2859⟩⟩,⟨⟨Z285,(R Z4538 u96 96),Z285,Z285⟩,⟨Z1243,(R Z5633 u90 90),Z1243,Z1243⟩,⟨(R u45 Z2299 45),Z6558,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u124 (R u92 Z3093 92) 124),(R (R Z7460 u16 16) u80 80),(R u124 (R u92 Z3093 92) 124),(R u124 (R u92 Z3093 92) 124)⟩⟩,⟨⟨(R u65 Z434 65),Z4820,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R (R Z1627 u16 16) u28 28),Z5994,(R (R Z1627 u16 16) u28 28),(R (R Z1627 u16 16) u28 28)⟩,⟨(R u49 Z2499 49),Z6740,(R u49 Z2499 49),(R u49 Z2499 49)⟩,⟨Z3465,Z7758,Z3465,Z3465⟩⟩,⟨⟨Z724,(R (R (R Z5019 u62 62) u76 76) u126 126),Z724,Z724⟩,⟨Z1840,Z6156,Z1840,Z1840⟩,⟨(R u124 Z2662 124),Z6901,(R u124 Z2662 124),(R u124 Z2662 124)⟩,Z3733⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4156 u102 102),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1142,Z5469,Z1142,Z1142⟩,⟨Z2133,Z6410,Z2133,Z2133⟩,⟨Z2880,(R (R Z7306 u16 16) u80 80),Z2880,Z2880⟩⟩,⟨⟨(R Z326 u39 39),(R (R Z4687 u62 62) u126 126),(R Z326 u39 39),(R Z326 u39 39)⟩,⟨Z1380,(R Z5710 u96 96),Z1380,Z1380⟩,⟨(R u109 Z2322 109),Z6594,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R (R (R Z3314 u96 96) u126 126) u127 127),(R (R Z7477 u16 16) u80 80),(R (R (R Z3314 u96 96) u126 126) u127 127),(R (R (R Z3314 u96 96) u126 126) u127 127)⟩⟩,⟨⟨(R Z507 u76 76),(R Z4855 u96 96),(R Z507 u76 76),(R Z507 u76 76)⟩,⟨Z1733,Z6038,Z1733,Z1733⟩,⟨Z2522,(R (R Z6784 u16 16) u80 80),Z2522,Z2522⟩,⟨Z3536,Z7807,Z3536,Z3536⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z5104 u96 96),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R Z1870 u108 108),Z6218,(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨(R u113 Z2720 113),(R (R Z6945 u16 16) u80 80),(R u113 Z2720 113),(R u113 Z2720 113)⟩,Z3794⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3843,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u84 Z1018 84),Z5173,(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨(R u103 Z2009 103),(R (R Z6300 u16 16) u80 80),(R u103 Z2009 103),(R u103 Z2009 103)⟩,⟨Z2787,(R Z7100 u108 108),Z2787,Z2787⟩⟩,⟨⟨(R Z167 u20 20),(R (R Z4362 u62 62) u126 126),(R Z167 u20 20),(R Z167 u20 20)⟩,⟨Z1190,(R Z5538 u96 96),Z1190,Z1190⟩,⟨(R Z2188 u108 108),Z6458,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨Z2942,(R (R Z7415 u16 16) u80 80),Z2942,Z2942⟩⟩,⟨⟨Z363,Z4754,Z363,Z363⟩,⟨(R u93 Z1495 93),(R Z5798 u102 102),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u63 (R u45 Z2394 45) 63),(R Z6648 u108 108),(R u63 (R u45 Z2394 45) 63),(R u63 (R u45 Z2394 45) 63)⟩,⟨Z3373,Z7646,Z3373,Z3373⟩⟩,⟨⟨Z567,(R Z4927 u76 76),Z567,Z567⟩,⟨(R u103 Z1797 103),Z6086,(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨Z2575,Z6828,Z2575,Z2575⟩,Z3613⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3978,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u84 Z1038 84),(R (R (R Z5266 u62 62) u96 96) u126 126),(R u84 Z1038 84),(R u84 Z1038 84)⟩,⟨Z2042,(R (R Z6340 u16 16) u80 80),Z2042,Z2042⟩,⟨Z2844,(R (R Z7193 u16 16) u80 80),Z2844,Z2844⟩⟩,⟨⟨Z255,(R (R Z4434 u90 90) u102 102),Z255,Z255⟩,⟨Z1216,(R (R (R (R Z5596 u62 62) u90 90) u91 91) u126 126),Z1216,Z1216⟩,⟨(R Z2239 u108 108),Z6534,(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨(R u63 Z3018 63),(R (R Z7445 u16 16) u80 80),(R u63 Z3018 63),(R u63 Z3018 63)⟩⟩,⟨⟨Z392,Z4799,Z392,Z392⟩,⟨(R u29 Z1554 29),Z5958,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R Z2460 u16 16),Z6698,(R Z2460 u16 16),(R Z2460 u16 16)⟩,⟨Z3434,Z7673,Z3434,Z3434⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R Z4986 u76 76) u90 90),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨Z1828,Z6132,Z1828,Z1828⟩,⟨(R u113 Z2614 113),(R Z6863 u108 108),(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3649⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4077 u76 76) u96 96),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1113,Z5427,Z1113,Z1113⟩,⟨Z2074,Z6378,Z2074,Z2074⟩,⟨Z2865,(R Z7258 u108 108),Z2865,Z2865⟩⟩,⟨⟨(R Z295 u102 102),(R Z4554 u102 102),(R Z295 u102 102),(R Z295 u102 102)⟩,⟨(R u29 Z1261 29),(R (R (R Z5648 u62 62) u90 90) u126 126),(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨(R u45 Z2306 45),Z6570,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R (R Z7464 u16 16) u80 80),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R u65 Z452 65),(R (R Z4826 u90 90) u91 91),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R (R Z1631 u16 16) u28 28),(R Z6002 u108 108),(R (R Z1631 u16 16) u28 28),(R (R Z1631 u16 16) u28 28)⟩,⟨(R u113 Z2508 113),(R Z6757 u108 108),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3491,Z7775,Z3491,Z3491⟩⟩,⟨⟨Z767,(R Z5038 u76 76),Z767,Z767⟩,⟨Z1850,Z6170,Z1850,Z1850⟩,⟨(R u124 (R u84 Z2669 84) 124),(R (R Z6917 u16 16) u80 80),(R u124 (R u84 Z2669 84) 124),(R u124 (R u84 Z2669 84) 124)⟩,Z3758⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z4184 u62 62) u126 126),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1146,(R (R (R Z5479 u62 62) u102 102) u126 126),Z1146,Z1146⟩,⟨Z2151,Z6418,Z2151,Z2151⟩,⟨Z2884,Z7361,Z2884,Z2884⟩⟩,⟨⟨(R u103 Z335 103),(R (R Z4704 u62 62) u126 126),(R u103 Z335 103),(R u103 Z335 103)⟩,⟨(R u29 Z1469 29),(R (R Z5721 u96 96) u102 102),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u109 Z2326 109),(R Z6602 u108 108),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3320,(R (R Z7484 u16 16) u80 80),Z3320,Z3320⟩⟩,⟨⟨(R (R Z511 u76 76) u90 90),Z4864,(R (R Z511 u76 76) u90 90),(R (R Z511 u76 76) u90 90)⟩,⟨Z1737,Z6048,Z1737,Z1737⟩,⟨(R u49 Z2526 49),(R (R Z6788 u16 16) u80 80),(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3547,(R Z7823 u108 108),Z3547,Z3547⟩⟩,⟨⟨Z901,(R (R Z5113 u62 62) u126 126),Z901,Z901⟩,⟨(R u109 (R u103 Z1911 103) 109),Z6242,(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨Z2738,(R Z6994 u108 108),Z2738,Z2738⟩,Z3800⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3861,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u92 (R u84 Z1023 84) 92),(R (R Z5185 u62 62) u126 126),(R u92 (R u84 Z1023 84) 92),(R u92 (R u84 Z1023 84) 92)⟩,⟨(R u103 Z2016 103),(R (R Z6310 u16 16) u80 80),(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨(R u63 Z2796 63),Z7117,(R u63 Z2796 63),(R u63 Z2796 63)⟩⟩,⟨⟨(R u84 Z183 84),(R Z4378 u96 96),(R u84 Z183 84),(R u84 Z183 84)⟩,⟨Z1196,(R (R Z5549 u62 62) u126 126),Z1196,Z1196⟩,⟨Z2199,(R Z6466 u108 108),Z2199,Z2199⟩,⟨(R (R Z2968 u60 60) u62 62),(R (R Z7422 u16 16) u80 80),(R (R Z2968 u60 60) u62 62),(R (R Z2968 u60 60) u62 62)⟩⟩,⟨⟨Z372,Z4758,Z372,Z372⟩,⟨(R u93 Z1499 93),(R (R (R Z5812 u62 62) u102 102) u126 126),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u109 (R u103 Z2410 103) 109),Z6658,(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,⟨Z3388,Z7652,Z3388,Z3388⟩⟩,⟨⟨(R Z587 u16 16),(R (R Z4955 u76 76) u96 96),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R u103 Z1809 103),Z6094,(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R u49 Z2579 49),Z6843,(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3617⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3992,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u93 Z1070 93),(R (R Z5275 u62 62) u126 126),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z2046,(R (R Z6346 u16 16) u80 80),Z2046,Z2046⟩,⟨Z2849,(R (R Z7197 u16 16) u80 80),Z2849,Z2849⟩⟩,⟨⟨Z263,(R (R (R Z4464 u62 62) u90 90) u126 126),Z263,Z263⟩,⟨(R u84 Z1228 84),(R (R Z5604 u90 90) u96 96),(R u84 Z1228 84),(R u84 Z1228 84)⟩,⟨Z2249,(R Z6542 u108 108),Z2249,Z2249⟩,⟨(R u124 Z3079 124),(R (R Z7450 u16 16) u80 80),(R u124 Z3079 124),(R u124 Z3079 124)⟩⟩,⟨⟨(R Z401 u80 80),Z4806,(R Z401 u80 80),(R Z401 u80 80)⟩,⟨(R u29 Z1564 29),(R (R Z5972 u16 16) u80 80),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R (R Z2483 u80 80) u108 108),Z6715,(R (R Z2483 u80 80) u108 108),(R (R Z2483 u80 80) u108 108)⟩,⟨Z3454,Z7681,Z3454,Z3454⟩⟩,⟨⟨(R Z694 u16 16),(R (R Z5002 u76 76) u96 96),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨Z1832,Z6140,Z1832,Z1832⟩,⟨Z2628,(R Z6867 u108 108),Z2628,Z2628⟩,Z3672⟩⟩,⟨⟨⟨(R u1 Z90 1),(R (R (R Z4114 u62 62) u76 76) u126 126),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1118,(R Z5438 u90 90),Z1118,Z1118⟩,⟨(R u45 Z2084 45),Z6386,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2869,(R Z7272 u108 108),Z2869,Z2869⟩⟩,⟨⟨(R Z299 u102 102),(R (R Z4584 u62 62) u126 126),(R Z299 u102 102),(R Z299 u102 102)⟩,⟨(R (R Z1304 u90 90) u91 91),(R (R (R Z5670 u62 62) u91 91) u126 126),(R (R Z1304 u90 90) u91 91),(R (R Z1304 u90 90) u91 91)⟩,⟨(R u109 Z2314 109),Z6578,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R u63 (R Z3235 u61 61) 63),(R (R (R Z7469 u16 16) u80 80) u108 108),(R u63 (R Z3235 u61 61) 63),(R u63 (R Z3235 u61 61) 63)⟩⟩,⟨⟨Z471,(R Z4839 u91 91),Z471,Z471⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6010,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2512 113),Z6767,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3500,Z7782,Z3500,Z3500⟩⟩,⟨⟨(R Z774 u80 80),(R (R (R Z5049 u62 62) u76 76) u126 126),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨Z1857,Z6186,Z1857,Z1857⟩,⟨(R u124 (R u84 Z2674 84) 124),(R (R Z6936 u16 16) u80 80),(R u124 (R u84 Z2674 84) 124),(R u124 (R u84 Z2674 84) 124)⟩,Z3762⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z4248 u62 62) u126 126),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1154,(R (R Z5501 u62 62) u126 126),Z1154,Z1154⟩,⟨Z2158,Z6426,Z2158,Z2158⟩,⟨Z2888,(R Z7382 u108 108),Z2888,Z2888⟩⟩,⟨⟨(R u103 Z342 103),(R Z4733 u76 76),(R u103 Z342 103),(R u103 Z342 103)⟩,⟨(R (R u29 Z1483 29) u61 61),(R (R (R Z5741 u62 62) u96 96) u126 126),(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨(R u45 Z2331 45),Z6610,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3325,(R (R Z7488 u16 16) u80 80),Z3325,Z3325⟩⟩,⟨⟨Z519,(R (R (R Z4874 u62 62) u102 102) u126 126),Z519,Z519⟩,⟨Z1758,Z6062,Z1758,Z1758⟩,⟨(R u49 Z2530 49),(R (R Z6792 u16 16) u80 80),(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3564,Z7836,Z3564,Z3564⟩⟩,⟨⟨(R u84 Z922 84),(R (R (R Z5125 u62 62) u90 90) u126 126),(R u84 Z922 84),(R u84 Z922 84)⟩,⟨Z1937,Z6258,Z1937,Z1937⟩,⟨Z2753,Z7011,Z2753,Z2753⟩,Z3811⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3880,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u84 Z1028 84),(R Z5226 u102 102),(R u84 Z1028 84),(R u84 Z1028 84)⟩,⟨(R u103 Z2024 103),(R (R Z6318 u16 16) u80 80),(R u103 Z2024 103),(R u103 Z2024 103)⟩,⟨(R u103 Z2819 103),(R (R Z7173 u16 16) u80 80),(R u103 Z2819 103),(R u103 Z2819 103)⟩⟩,⟨⟨(R u1 Z195 1),Z4384,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1201,Z5566,Z1201,Z1201⟩,⟨Z2215,Z6474,Z2215,Z2215⟩,⟨(R (R Z2972 u60 60) u62 62),(R (R (R Z7427 u16 16) u80 80) u108 108),(R (R Z2972 u60 60) u62 62),(R (R Z2972 u60 60) u62 62)⟩⟩,⟨⟨(R Z378 u16 16),(R Z4771 u90 90),(R Z378 u16 16),(R Z378 u16 16)⟩,⟨(R u29 Z1503 29),(R (R Z5855 u62 62) u126 126),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u109 (R u103 Z2423 103) 109),Z6674,(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩,⟨Z3395,Z7657,Z3395,Z3395⟩⟩,⟨⟨Z618,(R Z4962 u76 76),Z618,Z618⟩,⟨Z1820,Z6104,Z1820,Z1820⟩,⟨(R u49 Z2589 49),Z6850,(R u49 Z2589 49),(R u49 Z2589 49)⟩,Z3633⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4016 u102 102),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u93 Z1083 93),(R (R Z5296 u62 62) u126 126),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z2050,Z6354,Z2050,Z2050⟩,⟨Z2853,(R (R Z7201 u16 16) u80 80),Z2853,Z2853⟩⟩,⟨⟨Z270,(R (R (R Z4508 u62 62) u91 91) u126 126),Z270,Z270⟩,⟨(R u84 Z1234 84),(R (R (R Z5615 u62 62) u90 90) u126 126),(R u84 Z1234 84),(R u84 Z1234 84)⟩,⟨Z2257,Z6550,Z2257,Z2257⟩,⟨(R u124 (R u92 Z3085 92) 124),(R (R (R Z7454 u16 16) u80 80) u108 108),(R u124 (R u92 Z3085 92) 124),(R u124 (R u92 Z3085 92) 124)⟩⟩,⟨⟨(R Z405 u80 80),(R Z4815 u96 96),(R Z405 u80 80),(R Z405 u80 80)⟩,⟨(R u63 (R u29 Z1568 29) 63),Z5982,(R u63 (R u29 Z1568 29) 63),(R u63 (R u29 Z1568 29) 63)⟩,⟨(R (R Z2487 u80 80) u108 108),(R Z6724 u108 108),(R (R Z2487 u80 80) u108 108),(R (R Z2487 u80 80) u108 108)⟩,⟨Z3460,Z7743,Z3460,Z3460⟩⟩,⟨⟨(R Z719 u80 80),(R (R (R (R Z5010 u62 62) u76 76) u96 96) u126 126),(R Z719 u80 80),(R Z719 u80 80)⟩,⟨Z1836,Z6148,Z1836,Z1836⟩,⟨(R (R Z2652 u20 20) u60 60),Z6875,(R (R Z2652 u20 20) u60 60),(R (R Z2652 u20 20) u60 60)⟩,Z3710⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4132,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1133,(R Z5459 u96 96),Z1133,Z1133⟩,⟨(R u109 Z2116 109),Z6394,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2874,Z7282,Z2874,Z2874⟩⟩,⟨⟨Z308,(R (R (R Z4616 u62 62) u102 102) u126 126),Z308,Z308⟩,⟨(R Z1328 u28 28),(R (R (R Z5696 u62 62) u91 91) u126 126),(R Z1328 u28 28),(R Z1328 u28 28)⟩,⟨(R u109 Z2318 109),Z6586,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨(R u63 Z3273 63),(R (R (R Z7473 u16 16) u80 80) u108 108),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨Z483,(R Z4849 u96 96),Z483,Z483⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6020,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2516 113),(R (R Z6779 u16 16) u80 80),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3527,(R Z7800 u108 108),Z3527,Z3527⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z5089 u90 90),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R Z1866 u108 108),Z6200,(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨(R u113 Z2708 113),(R (R Z6941 u16 16) u80 80),(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3767⟩⟩,⟨⟨⟨Z141,(R Z4318 u90 90),Z141,Z141⟩,⟨Z1165,(R (R Z5521 u91 91) u96 96),Z1165,Z1165⟩,⟨Z2179,Z6434,Z2179,Z2179⟩,⟨Z2892,(R (R Z7401 u16 16) u80 80),Z2892,Z2892⟩⟩,⟨⟨(R u103 Z346 103),(R (R Z4740 u76 76) u96 96),(R u103 Z346 103),(R u103 Z346 103)⟩,⟨(R u93 Z1487 93),(R Z5757 u102 102),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u45 Z2338 45),Z6618,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3337,(R Z7571 u108 108),Z3337,Z3337⟩⟩,⟨⟨Z534,(R (R Z4896 u62 62) u126 126),Z534,Z534⟩,⟨Z1762,Z6070,Z1762,Z1762⟩,⟨(R u113 Z2551 113),Z6819,(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3575⟩,⟨⟨(R Z957 u20 20),(R (R (R Z5146 u62 62) u96 96) u126 126),(R Z957 u20 20),(R Z957 u20 20)⟩,⟨Z1946,Z6270,Z1946,Z1946⟩,⟨Z2764,(R (R Z7069 u16 16) u80 80),Z2764,Z2764⟩,Z3821⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27186 ok27186)
