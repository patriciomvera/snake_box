import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1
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
private def s16194 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 105565330604086) (lf 57349) (lf 57349)) (node (lf 1433647) (lf 1130534361507938372) (lf 1433647) (lf 1433647)) (lf 9076798002144061472918) (lf 3506477)) (node (node (lf 9740205143287027277828) (lf 963869282746941492) (lf 9740205143287027277828) (lf 9740205143287027277828)) (node (lf 65424633159703) (lf 82473304375316) (lf 65424633159703) (lf 65424633159703)) (lf 1876131) (lf 3309935)) (node (node (lf 6641530511650192507012) (lf 972862741059141644) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 12953559221) (lf 69826438291503) (lf 1144001175226662928)) (node (node (lf 10551816850382935736334) (lf 16845930564) (lf 10551816850382935736334) (lf 10551816850382935736334)) (lf 40136939708425) (lf 2089211) (lf 10469769244))) (node (node (node (lf 1335443) (lf 14362083414) (lf 1335443) (lf 1335443)) (node (lf 8781505959783715618958) (lf 1130538760896692312) (lf 8781505959783715618958) (lf 8781505959783715618958)) (lf 14564368537) (lf 3359035)) (node (node (lf 81000834017446539126980612) (lf 954868680561950784) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 35737953558581) (lf 134152230699056) (lf 35737953558581) (lf 35737953558581)) (lf 6778560549) (lf 3506559)) (node (node (lf 100615985488019) (lf 1130494775464869902) (lf 100615985488019) (lf 100615985488019)) (lf 8523341855) (lf 1958065) (lf 100062001020944)) (node (node (lf 1466531) (lf 1130512369127571492) (lf 1466531) (lf 1466531)) (lf 1663175) (lf 794689) (lf 1144000075715575836))) (node (node (node (lf 11074117765) (lf 954857685445673004) (lf 11074117765) (lf 11074117765)) (node (lf 12282405043) (lf 9076464691784659927048) (lf 12282405043) (lf 12282405043)) (lf 2056403) (lf 3391821)) (node (node (lf 11745353871) (lf 1144031961552781398) (lf 11745353871) (lf 11745353871)) (lf 499763) (lf 7986798631) (lf 1597512)) (node (node (lf 48932092846089) (lf 828747553519894548) (lf 48932092846089) (lf 48932092846089)) (lf 869299194305118384) (lf 16443416757) (lf 10201137176)) (node (node (lf 1035927981531652258) (lf 1130537658029604902) (lf 1035927981531652258) (lf 1035927981531652258)) (lf 48933972254741) (lf 3375377) (lf 819742000042917918))) (node (node (node (lf 11208302727) (lf 9371810776238875213870) (lf 11208302727) (lf 11208302727)) (node (lf 101716973625493) (lf 101164465455116) (lf 101716973625493) (lf 101716973625493)) (lf 6510338135) (lf 3473761)) (node (node (lf 15944596496403) (lf 1130533257969762312) (lf 15944596496403) (lf 15944596496403)) (lf 2056371) (lf 197919140249672) (lf 95662612267043)) (node (node (lf 1286299) (lf 1130500273559961622) (lf 1286299) (lf 1286299)) (lf 97926681115941660810297348) (lf 9372058511608756486326) (lf 864774697781821464)) (node (node (lf 59926672416781) (lf 882806692436803640) (lf 59926672416781) (lf 59926672416781)) (lf 9003002018649834291348) (lf 3408159) (lf 11543347244)))) (node (node (node (node (lf 77978150488493595035746308) (lf 12885491776) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 61026184060967) (lf 1044943975603830854) (lf 61026184060967) (lf 61026184060967)) (lf 48934106603593) (lf 3244337)) (node (node (lf 83572078723204) (lf 100062001168438) (lf 83572078723204) (lf 83572078723204)) (node (lf 93696104730988573316399126) (lf 101165136543766) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (lf 1925283) (lf 3277175)) (node (node (lf 7822230220957885309060) (lf 1062934733606715404) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 12685058205) (lf 1958123) (lf 12885426192)) (node (node (lf 86441664369572064459407374) (lf 15570526312) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (lf 57730333745221) (lf 1711431637323710524) (lf 783712103512260636))) (node (node (node (lf 1409359877) (lf 783720899605282860) (lf 1409359877) (lf 1409359877)) (node (lf 35737416622097) (lf 1130537662458789992) (lf 35737416622097) (lf 35737416622097)) (lf 761931) (lf 3375425)) (node (node (lf 85771370446980) (lf 1144019866924875840) (lf 85771370446980) (lf 85771370446980)) (node (lf 1405154423445291032) (lf 127556503011396) (lf 1405154423445291032) (lf 1405154423445291032)) (lf 15906676901) (lf 10940022812)) (node (node (lf 118209782210711) (lf 891797947900542990) (lf 118209782210711) (lf 118209782210711)) (lf 17114341567) (lf 1908913) (lf 6443040784)) (node (node (lf 99517413499013) (lf 1071946881670430756) (lf 99517413499013) (lf 99517413499013)) (lf 1630351) (lf 3219847) (lf 10603823134))) (node (node (node (lf 13221798021) (lf 1144008871808598060) (lf 13221798021) (lf 13221798021)) (node (lf 8929043885775664726162) (lf 107761266884616) (lf 8929043885775664726162) (lf 8929043885775664726162)) (lf 9224371956932425629850) (lf 3391829)) (node (node (lf 26939175854089) (lf 1130484879457419272) (lf 26939175854089) (lf 26939175854089)) (lf 11584834534455200006170) (lf 15638257863) (lf 1597536)) (node (node (lf 10330573028832560988168) (lf 891797948303196180) (lf 10330573028832560988168) (lf 10330573028832560988168)) (lf 106115624272048) (lf 69826975031351) (lf 7084324427007554584600)) (node (node (lf 1400875) (lf 1130511270421233712) (lf 1400875) (lf 1400875)) (lf 102762974726248130400632852) (lf 3522833) (lf 1144001175227007006))) (node (node (node (lf 13355835527) (lf 95663954690094) (lf 13355835527) (lf 13355835527)) (node (lf 6936804533563976614036) (lf 135249326424076) (lf 6936804533563976614036) (lf 6936804533563976614036)) (lf 8523603999) (lf 3195235)) (node (node (lf 46732801155093) (lf 698139315498287116) (lf 46732801155093) (lf 46732801155093)) (lf 9224227824150015983770) (lf 9224444023324234301610) (lf 105564055797824)) (node (node (lf 1286173) (lf 1130512368188047382) (lf 1286173) (lf 1286173)) (lf 1026937276495052932) (lf 16577798329) (lf 1143997876692156440)) (node (node (lf 90673421184014633310388236) (lf 1130522266074546232) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (lf 65426780905495) (lf 3178789) (lf 100067235512366)))) (node (node (node (node (lf 1335429) (lf 14227767368) (lf 1335429) (lf 1335429)) (node (lf 91276186993368266130636814) (lf 1071965573368102982) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (lf 48934106505241) (lf 3506485)) (node (node (lf 9597722763) (lf 963870382258569270) (lf 9597722763) (lf 9597722763)) (node (lf 105015642742935) (lf 134150485868566) (lf 105015642742935) (lf 105015642742935)) (lf 7315726437) (lf 3375485)) (node (node (lf 47832447000599) (lf 1130537656284774412) (lf 47832447000599) (lf 47832447000599)) (lf 4362592303) (lf 17114718383) (lf 17046683664)) (node (node (lf 999903581552459918) (lf 15973179502) (lf 999903581552459918) (lf 999903581552459918)) (lf 12101460469257547055112) (lf 1148555360443678942) (lf 864776896805077020))) (node (node (node (lf 4630618117) (lf 9371765739143089799212) (lf 4630618117) (lf 4630618117)) (node (lf 106114751783085) (lf 76974940848136) (lf 106114751783085) (lf 106114751783085)) (lf 1827037) (lf 3522881)) (node (node (lf 1171471) (lf 139646433230920) (lf 1171471) (lf 1171471)) (node (lf 106115288719513) (lf 135253218738246) (lf 106115288719513) (lf 106115288719513)) (lf 1892455) (lf 11544059948)) (node (node (lf 7896026202252887867526) (lf 1062934733740933134) (lf 7896026202252887867526) (lf 7896026202252887867526)) (lf 12819226783) (lf 16309182643) (lf 1144030862041055248)) (node (node (lf 1026915284114751620) (lf 891803996086911014) (lf 1026915284114751620) (lf 1026915284114751620)) (lf 1071978770662473870) (lf 3547567) (lf 774706003769131038))) (node (node (node (lf 2617319431) (lf 9371756733043346669614) (lf 2617319431) (lf 2617319431)) (node (lf 64324987412517) (lf 134149546344456) (lf 64324987412517) (lf 64324987412517)) (lf 761941) (lf 3539285)) (node (node (lf 1225005488064806924) (lf 1130494775062216712) (lf 1225005488064806924) (lf 1225005488064806924)) (lf 1548443) (lf 16577781959) (lf 783720904101576748)) (node (node (lf 119309428007063) (lf 1044920335634071572) (lf 119309428007063) (lf 119309428007063)) (lf 1614019) (lf 16577880247) (lf 783709904489005080)) (node (node (lf 15772000427) (lf 1044931880975925296) (lf 15772000427) (lf 15772000427)) (lf 134704738771141) (lf 3522841) (lf 954849988864278558))) (node (node (node (lf 1122313) (lf 963865984212058158) (lf 1122313) (lf 1122313)) (node (lf 9002857884217955877012) (lf 82472901722126) (lf 9002857884217955877012) (lf 9002857884217955877012)) (lf 2089183) (lf 3260777)) (node (node (lf 99516339658901) (lf 738675560435449868) (lf 99516339658901) (lf 99516339658901)) (lf 4362575901) (lf 7315693613) (lf 117660831187030)) (node (node (lf 10478164998020038606860) (lf 11007123492) (lf 10478164998020038606860) (lf 10478164998020038606860)) (lf 12027736542807803314182) (lf 16443449529) (lf 1143997876692320280)) (node (node (lf 97318390292621) (lf 1130512371275055172) (lf 97318390292621) (lf 97318390292621)) (lf 122610110881991) (lf 3326245) (lf 116559910174766)))) (node (node (node (node (lf 1597575) (lf 786508) (lf 1597575) (lf 1597575)) (node (lf 7010555477762724118670) (lf 1130531064315183192) (lf 7010555477762724118670) (lf 7010555477762724118670)) (lf 53332287234073) (lf 3424567)) (node (node (lf 42333143965709) (lf 963875879145537600) (lf 42333143965709) (lf 42333143965709)) (node (lf 9076653869361651925142) (lf 118758396592166) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 7315693637) (lf 3473789)) (node (node (lf 87421443301511) (lf 10403037198) (lf 87421443301511) (lf 87421443301511)) (lf 4228309023) (lf 17114718383) (lf 1144009971319816208)) (node (node (lf 417827) (lf 792723704772952100) (lf 417827) (lf 417827)) (lf 12249052438445024641036) (lf 9408965512754617893054) (lf 1144000075715411996))) (node (node (node (lf 9463472261) (lf 1144008871808401452) (lf 9463472261) (lf 9463472261)) (node (lf 105564995961004) (lf 6124985639985762959368) (lf 105564995961004) (lf 105564995961004)) (lf 1827027) (lf 3162439)) (node (node (lf 11745222795) (lf 1144031961552699468) (lf 11745222795) (lf 11745222795)) (lf 12953526453) (lf 7047274535) (lf 12215148598)) (node (node (lf 13745439023113) (lf 698140415546802196) (lf 13745439023113) (lf 13745439023113)) (lf 4362543153) (lf 16443662549) (lf 7084261376612771282968)) (node (node (lf 10847144912192639614982) (lf 1130531060959739942) (lf 10847144912192639614982) (lf 10847144912192639614982)) (lf 16309215443) (lf 3293449) (lf 9371729702649489375262))) (node (node (node (lf 4764917767) (lf 864786791067549742) (lf 4764917767) (lf 4764917767)) (node (lf 64324987297813) (lf 7969633027961332547596) (lf 64324987297813) (lf 64324987297813)) (lf 761885) (lf 3318163)) (node (node (lf 12013707411) (lf 891797947497889800) (lf 12013707411) (lf 12013707411)) (lf 1564827) (lf 197919140266084) (lf 94568939356204)) (node (node (lf 972878684850667668) (lf 1130537656821645332) (lf 972878684850667668) (lf 972878684850667668)) (lf 1613893) (lf 16577781975) (lf 819738701508034584)) (node (node (lf 1417261) (lf 1071953478740197424) (lf 1417261) (lf 1417261)) (lf 8117540287063797563540) (lf 3473693) (lf 95669054717996))) (node (node (node (lf 9739988966106397196292) (lf 864790090944610356) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 31339772796951) (lf 108861181181966) (lf 31339772796951) (lf 31339772796951)) (lf 106994141370981130044981282) (lf 3195245)) (node (node (lf 117110136316053) (lf 828747552983023628) (lf 117110136316053) (lf 117110136316053)) (lf 499765) (lf 15906676909) (lf 1143997876691730448)) (node (node (lf 990895282651873428) (lf 11812429872) (lf 990895282651873428) (lf 990895282651873428)) (lf 14430036103) (lf 135256306548920) (lf 94568469331996)) (node (node (lf 130303739076749) (lf 1130531062973005892) (lf 130303739076749) (lf 130303739076749)) (lf 9076798002144061571270) (lf 3326247) (lf 12080185396))))) (node (node (node (node (node (lf 286725) (lf 12214403126) (lf 286725) (lf 286725)) (node (lf 26941189349415) (lf 1130537660042870852) (lf 26941189349415) (lf 26941189349415)) (lf 9076798001593970114710) (lf 3359023)) (node (node (lf 83572078723204) (lf 1144013269855109172) (lf 83572078723204) (lf 83572078723204)) (node (lf 93694038668630720082395158) (lf 90169885884436) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (lf 1990887) (lf 3342703)) (node (node (lf 7822122132367603810436) (lf 1130522263121756172) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 12953559213) (lf 1648386740300103782) (lf 11543085072)) (node (node (lf 10551960965571011592206) (lf 13288824902) (lf 10551960965571011592206) (lf 10551960965571011592206)) (lf 57730333745223) (lf 2056435) (lf 139648446742556))) (node (node (node (lf 7158066364012550996100) (lf 139652339056726) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1450033) (lf 1130533264412213352) (lf 1450033) (lf 1450033)) (lf 119311374647448) (lf 3391803)) (node (node (lf 95118293049483) (lf 9371900858127027437632) (lf 95118293049483) (lf 95118293049483)) (node (lf 31339772813337) (lf 130854232637496) (lf 31339772813337) (lf 31339772813337)) (lf 15638241477) (lf 1335312)) (node (node (lf 118208171532435) (lf 792718756098211854) (lf 118208171532435) (lf 118208171532435)) (lf 12953575607) (lf 1941737) (lf 1144014369366392848)) (node (node (lf 1351717) (lf 972867689868099620) (lf 1351717) (lf 1351717)) (lf 1958091) (lf 3162371) (lf 98966650126366))) (node (node (node (lf 13221601413) (lf 9371900847131911159852) (lf 13221601413) (lf 13221601413)) (node (lf 12148170899) (lf 90169080578056) (lf 12148170899) (lf 12148170899)) (lf 1728667) (lf 3457357)) (node (node (lf 783713206178758790) (lf 698134917183275016) (lf 783713206178758790) (lf 783713206178758790)) (lf 499755) (lf 6912794663) (lf 1335372)) (node (node (lf 10330428896601853558792) (lf 1130504671472320532) (lf 10330428896601853558792) (lf 10330428896601853558792)) (lf 869299194305118384) (lf 1103514964915290292) (lf 116558433779736)) (node (node (lf 1035923583015338118) (lf 1130538757541249062) (lf 1035923583015338118) (lf 1035923583015338118)) (lf 64327403610133) (lf 3408145) (lf 864777994974527518))) (node (node (node (lf 13355786375) (lf 95663954657326) (lf 13355786375) (lf 13355786375)) (node (lf 134702591025317) (lf 129751768203276) (lf 134702591025317) (lf 134702591025317)) (lf 8523620447) (lf 3514795)) (node (node (lf 29139004465171) (lf 1071941932593037320) (lf 29139004465171) (lf 29139004465171)) (lf 1400987) (lf 1908967) (lf 95662612439086)) (node (node (lf 1302683) (lf 882790749182656534) (lf 1302683) (lf 1302683)) (lf 125358554259650) (lf 16577896681) (lf 9371810764144247308312)) (node (node (lf 59926403915789) (lf 1130511270958104632) (lf 59926403915789) (lf 59926403915789)) (lf 1761367) (lf 3440927) (lf 117659287601196)))) (node (node (node (node (lf 1106053) (lf 117660629778496) (lf 1106053) (lf 1106053)) (node (lf 61026184060943) (lf 1130531063107223622) (lf 61026184060943) (lf 61026184060943)) (lf 48934106603545) (lf 3309873)) (node (node (lf 10201669766) (lf 100062001201206) (lf 10201669766) (lf 10201669766)) (node (lf 101717107859607) (lf 108861718052886) (lf 101717107859607) (lf 101717107859607)) (lf 1990819) (lf 3449251)) (node (node (lf 1237015) (lf 1130533258238197772) (lf 1237015) (lf 1237015)) (lf 12684992669) (lf 17114718439) (lf 589840)) (node (node (lf 855771350710796430) (lf 16846225512) (lf 855771350710796430) (lf 855771350710796430)) (lf 48933166948361) (lf 2089087) (lf 9371729701549977747484))) (node (node (node (lf 2483101701) (lf 9371729710346070769708) (lf 2483101701) (lf 2483101701)) (node (lf 35737416605713) (lf 1130534364192292972) (lf 35737416605713) (lf 35737416605713)) (lf 778315) (lf 3408193)) (node (node (lf 94567463469188) (lf 6443073608) (lf 94567463469188) (lf 94567463469188)) (node (lf 106115288719541) (lf 118760544075846) (lf 106115288719541) (lf 106115288719541)) (lf 16443547845) (lf 10940039198)) (node (node (lf 6715326495144419672198) (lf 1130512367651176462) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 12819292335) (lf 130857723297968) (lf 139646433034256)) (node (node (lf 125906229502117) (lf 792724804284579878) (lf 125906229502117) (lf 125906229502117)) (lf 1826959) (lf 3350935) (lf 116558836432926))) (node (node (node (lf 1105927) (lf 7084360467899201519662) (lf 1105927) (lf 1105927)) (node (lf 1482805) (lf 108860778528776) (lf 1482805) (lf 1482805)) (lf 6510321741) (lf 3424597)) (node (node (lf 26939175837705) (lf 10402988040) (lf 26939175837705) (lf 26939175837705)) (lf 1564861) (lf 15638257831) (lf 17046986878)) (node (node (lf 10330573028832560971784) (lf 1130512368053829652) (lf 10330573028832560971784) (lf 10330573028832560971784)) (lf 106115490054320) (lf 13798700558169410289718) (lf 774702705234247704)) (node (node (lf 3154485291) (lf 891809493645049904) (lf 3154485291) (lf 3154485291)) (lf 102762974708232082422267924) (lf 3162391) (lf 963857187447865374))) (node (node (node (lf 11208417415) (lf 1144009971320061998) (lf 11208417415) (lf 11208417415)) (node (lf 9002857885867424759972) (lf 6789149493632830849036) (lf 9002857885867424759972) (lf 9002857885867424759972)) (lf 1827031) (lf 3178857)) (node (node (lf 46732801187861) (lf 698140415009931276) (lf 46732801187861) (lf 46732801187861)) (lf 1548349) (lf 1941613) (lf 105559559266368)) (node (node (lf 10478020865789331144716) (lf 1130522263792844822) (lf 10478020865789331144716) (lf 10478020865789331144716)) (lf 1026937276495052932) (lf 16577667257) (lf 954846690329395224)) (node (node (lf 90673421238059478307651596) (lf 1130533261190987832) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (lf 103366625961301253300994070) (lf 3195173) (lf 105564793733166)))) (node (node (node (node (lf 1138823) (lf 14362001480) (lf 1138823) (lf 1138823)) (node (lf 91277957943850287122169870) (lf 1130534361642156102) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (lf 53332287332425) (lf 3522869)) (node (node (lf 11476770955) (lf 1144014369366736950) (lf 11476770955) (lf 11476770955)) (node (lf 135801968320663) (lf 96768029491236) (lf 135801968320663) (lf 135801968320663)) (lf 7852597349) (lf 3391869)) (node (node (lf 47832447049751) (lf 1107970729880502284) (lf 47832447049751) (lf 47832447049751)) (lf 4362592287) (lf 1958063) (lf 94563100622864)) (node (node (lf 8191210140077751713934) (lf 16846274670) (lf 8191210140077751713934) (lf 8191210140077751713934)) (lf 12101532535098123517960) (lf 1148555360443678910) (lf 85768350007324))) (node (node (node (lf 2483200005) (lf 864785692898099244) (lf 2483200005) (lf 2483200005)) (node (lf 11879702701) (lf 7969624018563054534664) (lf 11879702701) (lf 11879702701)) (lf 1810643) (lf 3547567)) (node (node (lf 25840603766799) (lf 116554675683404) (lf 25840603766799) (lf 25840603766799)) (lf 12953526455) (lf 7449944167) (lf 13087637548)) (node (node (lf 7896026205551489900678) (lf 1071941932995690510) (lf 7896026205551489900678) (lf 7896026205551489900678)) (lf 17114325167) (lf 9224480056519836713138) (lf 139646433230864)) (node (node (lf 1026919682161262724) (lf 1130512369261789222) (lf 1026919682161262724) (lf 1026919682161262724)) (lf 5839167571) (lf 3178761) (lf 9371720695450234617886))) (node (node (node (lf 4764803079) (lf 7084369475098456277038) (lf 4764803079) (lf 4764803079)) (node (lf 31339638464533) (lf 7969741112153366380552) (lf 31339638464533) (lf 31339638464533)) (lf 6241820701) (lf 3359063)) (node (node (lf 1225005488064806920) (lf 1130500272620437512) (lf 1225005488064806920) (lf 1225005488064806920)) (lf 2056381) (lf 16577781927) (lf 783720897659125804)) (node (node (lf 119307280490633) (lf 1130531059751780372) (lf 119307280490633) (lf 119307280490633)) (lf 1630403) (lf 17114783975) (lf 9371729699350954491928)) (node (node (lf 11745452171) (lf 1130531061630828592) (lf 11745452171) (lf 11745452171)) (lf 119311307415701) (lf 3375389) (lf 963857188119035934))) (node (node (node (lf 13745036271623) (lf 9371909855430677545006) (lf 13745036271623) (lf 13745036271623)) (node (lf 9002857885867424645268) (lf 91268994875406) (lf 9002857885867424645268) (lf 9002857885867424645268)) (lf 1826975) (lf 3309929)) (node (node (lf 117108525703317) (lf 747682759690207244) (lf 117108525703317) (lf 117108525703317)) (lf 532541) (lf 7315497005) (lf 139648916504672)) (node (node (lf 85837127663780156267462668) (lf 11141341222) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (lf 98531217821732469624815622) (lf 15638143161) (lf 7084261378811794538524)) (node (node (lf 95119232770189) (lf 972885282054144068) (lf 95119232770189) (lf 95119232770189)) (lf 135804250415303) (lf 3162407) (lf 117659421818926)))) (node (node (node (node (lf 1204363) (lf 17046683724) (lf 1204363) (lf 1204363)) (node (lf 8781505959783715651750) (lf 1130533263338471512) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 14564384981) (lf 3506487)) (node (node (lf 42334217707533) (lf 105559559340096) (lf 42334217707533) (lf 42334217707533)) (node (lf 9076626847213796245654) (lf 101166881374256) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 7315693605) (lf 3506557)) (node (node (lf 100615985504407) (lf 16845488142) (lf 100615985504407) (lf 100615985504407)) (lf 8523341879) (lf 1958125) (lf 98962489376784)) (node (node (lf 1351843) (lf 828752501791981604) (lf 1351843) (lf 1351843)) (lf 12249124496039062568972) (lf 1040481) (lf 954848889352650780))) (node (node (node (lf 11074084997) (lf 963864884029259820) (lf 11074084997) (lf 11074084997)) (node (lf 1466419) (lf 7305577260705321746440) (lf 1466419) (lf 1466419)) (lf 2056415) (lf 3211591)) (node (node (lf 96217938911367) (lf 139646433230924) (lf 96217938911367) (lf 96217938911367)) (lf 12416622745) (lf 7449927751) (lf 12886237248)) (node (node (lf 31337759301641) (lf 1130485979774369812) (lf 31337759301641) (lf 31337759301641)) (lf 11806208975238779568176) (lf 16443662517) (lf 711652310450946072)) (node (node (lf 100617059360903) (lf 1062940781927301158) (lf 100617059360903) (lf 100617059360903)) (lf 14430134419) (lf 3326217) (lf 7084360459103108497438))) (node (node (node (lf 4765048839) (lf 7822284274044454305838) (lf 4765048839) (lf 4765048839)) (node (lf 93089501971846011145191444) (lf 90169349013516) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (lf 14832803997) (lf 3375457)) (node (node (lf 12013723795) (lf 1130512367248523272) (lf 12013723795) (lf 12013723795)) (lf 2056383) (lf 1621353597059760200) (lf 107213927055404)) (node (node (lf 972878684850651272) (lf 1130538756333289492) (lf 972878684850651272) (lf 972878684850651272)) (lf 46734412161093) (lf 16577781943) (lf 864774696439644184)) (node (node (lf 24741897609229) (lf 1130534360165761072) (lf 24741897609229) (lf 24741897609229)) (lf 9003002018649834406036) (lf 3490077) (lf 98967589650476))) (node (node (node (lf 9740205138888510980100) (lf 98962489573428) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 31339772698647) (lf 118756785979406) (lf 31339772698647) (lf 31339772698647)) (lf 1892581) (lf 3244397)) (node (node (lf 99516339626117) (lf 882790748511567884) (lf 99516339626117) (lf 99516339626117)) (lf 4094009373) (lf 130307833233580) (lf 783712100156669968)) (node (node (lf 990895282651873420) (lf 16845766704) (lf 990895282651873420) (lf 990895282651873420)) (lf 1035945575395639430) (lf 1108019664322756792) (lf 98966515908636)) (node (node (lf 6936768500368374268044) (lf 1062957274601717828) (lf 6936768500368374268044) (lf 6936768500368374268044)) (lf 8191327264458147414166) (lf 3375405) (lf 116560312827956))))) (node (node (node (node (node (lf 90119) (lf 12214599734) (lf 90119) (lf 90119)) (node (lf 26941189349391) (lf 1130538759554515012) (lf 26941189349391) (lf 26941189349391)) (lf 1777753) (lf 3457327)) (node (node (lf 83572078723204) (lf 864791189114060854) (lf 83572078723204) (lf 83572078723204)) (node (lf 93696104730989123407855654) (lf 96766955749396) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (lf 1892515) (lf 3482023)) (node (node (lf 7822230220957885309074) (lf 1044920335097200652) (lf 7822230220957885309074) (lf 7822230220957885309074)) (lf 12953559197) (lf 1648378493627318318) (lf 11677319184)) (node (node (lf 10551960982613777399830) (lf 16845946950) (lf 10551960982613777399830) (lf 10551960982613777399830)) (lf 48933166964745) (lf 2056427) (lf 774704904257503260))) (node (node (node (lf 1089541) (lf 17046683744) (lf 1089541) (lf 1089541)) (node (lf 35737416622125) (lf 1071984265065775208) (lf 35737416622125) (lf 35737416622125)) (lf 778333) (lf 3506491)) (node (node (lf 95118293049477) (lf 963875879816708160) (lf 95118293049477) (lf 95118293049477)) (node (lf 35737953558553) (lf 108864805060676) (lf 35737953558553) (lf 35737953558553)) (lf 15638241445) (lf 10939334672)) (node (node (lf 100615985488007) (lf 882790748645785614) (lf 100615985488007) (lf 100615985488007)) (lf 12953575599) (lf 15906709681) (lf 105559559241744)) (node (node (lf 10773348923200854310916) (lf 1044925283906158628) (lf 10773348923200854310916) (lf 10773348923200854310916)) (lf 1663119) (lf 3187075) (lf 100066161770526))) (node (node (node (lf 11074183301) (lf 963864884700430380) (lf 11074183301) (lf 11074183301)) (node (lf 16308936883) (lf 96766150443016) (lf 16308936883) (lf 16308936883)) (lf 2056395) (lf 3490125)) (node (node (lf 9346855575561) (lf 1130480481410842632) (lf 9346855575561) (lf 9346855575561)) (lf 516147) (lf 16040927463) (lf 14362632278)) (node (node (lf 10330573011789929414664) (lf 882790749048438804) (lf 10330573011789929414664) (lf 10330573011789929414664)) (lf 106115624304824) (lf 2023543) (lf 10201333784)) (node (node (lf 1035927981061849222) (lf 1130504673351368752) (lf 1035927981061849222) (lf 1035927981061849222)) (lf 64327135043605) (lf 3457297) (lf 864777996316704798))) (node (node (node (lf 10134610055) (lf 1144009971320029230) (lf 10134610055) (lf 10134610055)) (node (lf 103915996881045) (lf 130851279847436) (lf 103915996881045) (lf 103915996881045)) (lf 6510338079) (lf 3539297)) (node (node (lf 29139004497941) (lf 1130537656016338952) (lf 29139004497941) (lf 29139004497941)) (lf 2056363) (lf 1908965) (lf 864791194952532022)) (node (node (lf 1269907) (lf 1130511268676403222) (lf 1269907) (lf 1269907)) (lf 116561454579844) (lf 16577896665) (lf 1143997876692123672)) (node (node (lf 90671650296583557193433100) (lf 891813891691561016) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (lf 65426915254343) (lf 3473695) (lf 11543511084)))) (node (node (node (node (lf 1138821) (lf 12885688384) (lf 1138821) (lf 1138821)) (node (lf 61026049810471) (lf 1062958374113345606) (lf 61026049810471) (lf 61026049810471)) (lf 53332287348809) (lf 3375413)) (node (node (lf 10201669764) (lf 1144014369366573110) (lf 10201669764) (lf 10201669764)) (node (lf 135802102669479) (lf 118757322850326) (lf 135802102669479) (lf 135802102669479)) (lf 8929278100447367282850) (lf 3187075)) (node (node (lf 30238650343447) (lf 1071941932861472780) (lf 30238650343447) (lf 30238650343447)) (lf 1564735) (lf 1958119) (lf 14362001424)) (node (node (lf 999886538786652302) (lf 15838961772) (lf 999886538786652302) (lf 999886538786652302)) (lf 57729259970569) (lf 8523800687) (lf 810733701276532764))) (node (node (node (lf 4630585349) (lf 9371756731943835041836) (lf 4630585349) (lf 4630585349)) (node (lf 1369129474381430828) (lf 1130537662727225452) (lf 1369129474381430828) (lf 1369129474381430828)) (lf 680011) (lf 3440961)) (node (node (lf 94568470126730) (lf 139646433067080) (lf 94568470126730) (lf 94568470126730)) (node (lf 101717107974297) (lf 127556637229126) (lf 101717107974297) (lf 101717107974297)) (lf 16443547813) (lf 864780749256523806)) (node (node (lf 7895918115861830975622) (lf 972862741193359374) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 12819292319) (lf 7986913395) (lf 139646433067024)) (node (node (lf 810742502000967812) (lf 882796796832153638) (lf 810742502000967812) (lf 810742502000967812)) (lf 1958031) (lf 3449251) (lf 10603986974))) (node (node (node (lf 1006706695) (lf 810743595539005486) (lf 1006706695) (lf 1006706695)) (node (lf 31339638579237) (lf 118756383326216) (lf 31339638579237) (lf 31339638579237)) (lf 794717) (lf 3473749)) (node (node (lf 10035244958226898321416) (lf 16845438984) (lf 10035244958226898321416) (lf 10035244958226898321416)) (lf 1548467) (lf 16040911047) (lf 17047249022)) (node (node (lf 84122774184073) (lf 972862741596012564) (lf 84122774184073) (lf 84122774184073)) (lf 565315) (lf 17114783987) (lf 9371720692151699734552)) (node (node (lf 11745468587) (lf 1130512369932877872) (lf 11745468587) (lf 11745468587)) (lf 102762974726248130400518164) (lf 3408153) (lf 86867861667870))) (node (node (node (lf 13355901063) (lf 954858784957300782) (lf 13355901063) (lf 13355901063)) (node (lf 9002857885867424759956) (lf 7969786150348663422988) (lf 9002857885867424759956) (lf 9002857885867424759956)) (lf 17114587351) (lf 3211625)) (node (node (lf 117108257235091) (lf 10403020812) (lf 117108257235091) (lf 117108257235091)) (lf 4362575925) (lf 7315742797) (lf 107215269396544)) (node (node (lf 10478164980977407000588) (lf 1130533258909286422) (lf 10478164980977407000588) (lf 10478164980977407000588)) (lf 1630279) (lf 16443580633) (lf 9371900836136794882072)) (node (node (lf 90673421238057828838834188) (lf 1130537659237564472) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (lf 103367511432038939215151126) (lf 3227941) (lf 11677532206)))) (node (node (node (node (lf 1204359) (lf 786504) (lf 1204359) (lf 1204359)) (node (lf 97318524477583) (lf 1130537660177088582) (lf 97318524477583) (lf 97318524477583)) (lf 53332287332377) (lf 3359031)) (node (node (lf 11476787339) (lf 105559559307328) (lf 11476787339) (lf 11476787339)) (node (lf 7010591510958326464662) (lf 101166210285606) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 7047258181) (lf 3416479)) (node (node (lf 84023517546404981246148614) (lf 698139315632504846) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (lf 8523358271) (lf 17114718443) (lf 1144008871808172048)) (node (node (lf 303139) (lf 16846340214) (lf 303139) (lf 303139)) (lf 1925323) (lf 1148555360443547838) (lf 963856087936237596))) (node (node (node (lf 4630683653) (lf 9371810775139363586092) (lf 4630683653) (lf 4630683653)) (node (lf 12953460911) (lf 7969633025762309292040) (lf 12953460911) (lf 12953460911)) (lf 2056413) (lf 3195205)) (node (node (lf 96217938911371) (lf 1144030862041055308) (lf 96217938911371) (lf 96217938911371)) (lf 12416639129) (lf 7986815079) (lf 11678277678)) (node (node (lf 7896026205551422750854) (lf 1130534357884059662) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 17114325151) (lf 2007157) (lf 7084252369413516525592)) (node (node (lf 1368103) (lf 1130522264866586662) (lf 1368103) (lf 1368103)) (lf 14430150867) (lf 3211529) (lf 7084333437505344225310))) (node (node (node (lf 2617368583) (lf 819750796135940142) (lf 2617368583) (lf 2617368583)) (node (lf 64325255864357) (lf 7969786148149640167432) (lf 64325255864357) (lf 64325255864357)) (lf 761933) (lf 3424599)) (node (node (lf 1225005488064790536) (lf 882790748243132424) (lf 1225005488064790536) (lf 1225005488064790536)) (lf 1564851) (lf 15503777959) (lf 878297596391964716)) (node (node (lf 119309428007049) (lf 1130533258775068692) (lf 119309428007049) (lf 119309428007049)) (lf 1663171) (lf 17114783959) (lf 810731502253277208)) (node (node (lf 15772016811) (lf 1062946279485440048) (lf 15772016811) (lf 15772016811)) (lf 121510330671253) (lf 3391773) (lf 9371909846634584522782))) (node (node (node (lf 40133315338247) (lf 1144009971320225838) (lf 40133315338247) (lf 40133315338247)) (node (lf 1499191) (lf 96766553096206) (lf 1499191) (lf 1499191)) (lf 17114587295) (lf 3342697)) (node (node (lf 99516071190661) (lf 1130494775330652172) (lf 99516071190661) (lf 99516071190661)) (lf 4094074925) (lf 13429720636300764741676) (lf 139651063988320)) (node (node (lf 103914386137229) (lf 16845684774) (lf 103914386137229) (lf 103914386137229)) (lf 12027736550504384708614) (lf 135256306680024) (lf 711654509474201628)) (node (node (lf 97318390243469) (lf 1130522266879852612) (lf 97318390243469) (lf 97318390243469)) (lf 119311441649815) (lf 3211559) (lf 11677728814)))) (node (node (node (node (lf 1335435) (lf 14227865684) (lf 1335435) (lf 1335435)) (node (lf 8781442908838841073806) (lf 1071975468972752984) (lf 8781442908838841073806) (lf 8781442908838841073806)) (lf 119311441764505) (lf 3178809)) (node (node (lf 42334217805837) (lf 1144019866924712000) (lf 42334217805837) (lf 42334217805837)) (node (lf 9076653869361651826838) (lf 108863462883376) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 7852564549) (lf 3539325)) (node (node (lf 118208171548823) (lf 738675560569667598) (lf 118208171548823) (lf 118208171548823)) (lf 4228243487) (lf 1958121) (lf 1144013269854748688)) (node (node (lf 1368227) (lf 882795697320525860) (lf 1368227) (lf 1368227)) (lf 12249124504285601153036) (lf 1040449) (lf 963856088607408156))) (node (node (node (lf 13221568645) (lf 94564443062316) (lf 13221568645) (lf 13221568645)) (node (lf 3691421747) (lf 8559955857719852957704) (lf 3691421747) (lf 3691421747)) (lf 1826971) (lf 3293511)) (node (node (lf 10671480967) (lf 963886874932985940) (lf 10671480967) (lf 10671480967)) (lf 12953526425) (lf 7449927719) (lf 589859)) (node (node (lf 48932092846103) (lf 738675560972320788) (lf 48932092846103) (lf 48932092846103)) (lf 106115691389105) (lf 16443547861) (lf 9371657641756916432920)) (node (node (lf 127005875364007) (lf 1071947981182058534) (lf 127005875364007) (lf 127005875364007)) (lf 1744981) (lf 3195149) (lf 810734800788160542))) (node (node (node (lf 9597689991) (lf 7896071250339426730030) (lf 9597689991) (lf 9597689991)) (node (lf 93091568025198314593337364) (lf 91268860657676) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (lf 14832795804) (lf 3408225)) (node (node (lf 7748434236364146507923) (lf 1130522262853320712) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 1466539) (lf 1621353597059760200) (lf 1144021519279570988)) (node (node (lf 237595) (lf 16845553686) (lf 237595) (lf 237595)) (lf 97926681115943860034904130) (lf 16577650871) (lf 7822284261949826400280)) (node (node (lf 26941055082509) (lf 1130537658700693552) (lf 26941055082509) (lf 26941055082509)) (lf 9002984002601856041108) (lf 3522845) (lf 105564659515436))) (node (node (node (lf 9740205143286557491204) (lf 1144013269854945332) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 65424767508519) (lf 134149948997646) (lf 65424767508519) (lf 65424767508519)) (lf 1990885) (lf 3162479)) (node (node (lf 117108525670533) (lf 891797947766325260) (lf 117108525670533) (lf 117108525670533)) (lf 499757) (lf 1957999) (lf 1144000075715018768)) (node (node (lf 8117414155484147122316) (lf 16845832248) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 48933166964805) (lf 135255501242552) (lf 10469572636)) (node (node (lf 8707709976289488486564) (lf 1130533261996294212) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 9076798002144061571222) (lf 3391789) (lf 12080382004))))) (node (node (node (node (node (lf 548871) (lf 139650191573046) (lf 548871) (lf 548871)) (node (lf 26941189316623) (lf 1130522267014070342) (lf 26941189316623) (lf 26941189316623)) (lf 53332287348821) (lf 3211569)) (node (node (lf 9195012228) (lf 864791190456238134) (lf 9195012228) (lf 9195012228)) (node (lf 93696104730989123407855638) (lf 96767089967126) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (lf 1990891) (lf 3252619)) (node (node (lf 7822230218758660702340) (lf 1130531059214909452) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 12685058221) (lf 17114718443) (lf 12214255632)) (node (node (lf 10551960982613777399822) (lf 16846094424) (lf 10551960982613777399822) (lf 10551960982613777399822)) (lf 57729259986953) (lf 958573) (lf 9371720694350722990108))) (node (node (node (lf 872488965) (lf 6641611587432091074604) (lf 872488965) (lf 872488965)) (node (lf 26941189365777) (lf 1130534363923857512) (lf 26941189365777) (lf 26941189365777)) (lf 761939) (lf 3350935)) (node (node (lf 774704907278172292) (lf 9371909865326282195008) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 35737953542169) (lf 118760409858116) (lf 35737953542169) (lf 35737953542169)) (lf 15906676933) (lf 10939990040)) (node (node (lf 118208171532423) (lf 1130511268139532302) (lf 118208171532423) (lf 118208171532423)) (lf 12953575583) (lf 1941681) (lf 1144019866924613648)) (node (node (lf 10773348927598900822020) (lf 1062939682415673380) (lf 10773348927598900822020) (lf 10773348927598900822020)) (lf 1958087) (lf 3195139) (lf 105563719991326))) (node (node (node (lf 13221666949) (lf 9371909854331165917228) (lf 13221666949) (lf 13221666949)) (node (lf 16308953267) (lf 101164197019656) (lf 16308953267) (lf 16308953267)) (lf 1663131) (lf 3539277)) (node (node (lf 26939175854093) (lf 698136016694919176) (lf 26939175854093) (lf 26939175854093)) (lf 417835) (lf 16577798375) (lf 1335392)) (node (node (lf 10330573028832560988180) (lf 1130511268542185492) (lf 10330573028832560988180) (lf 10330573028832560988180)) (lf 106115624304816) (lf 69826975260759) (lf 139648178307096)) (node (node (lf 8486322024707295297670) (lf 882802294390292528) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 102762089264516544363790356) (lf 3490065) (lf 9371810767442782191646))) (node (node (node (lf 11208351879) (lf 963865983540887598) (lf 11208351879) (lf 11208351879)) (node (lf 134702322458773) (lf 134149814779916) (lf 134702322458773) (lf 134702322458773)) (lf 6376054815) (lf 3162467)) (node (node (lf 46731190542357) (lf 698136016963354636) (lf 46731190542357) (lf 46731190542357)) (lf 2056347) (lf 7449976939) (lf 963875884313002048)) (node (node (lf 1269899) (lf 891797948437413910) (lf 1269899) (lf 1269899)) (lf 125357547602052) (lf 16577896633) (lf 83569326784536)) (node (node (lf 90673421238059478307651620) (lf 1130512370469748792) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 48934106488855) (lf 3490079) (lf 139649520484396)))) (node (node (node (node (lf 1204357) (lf 139650862661696) (lf 1204357) (lf 1204357)) (node (lf 61026049777679) (lf 1130533262130511942) (lf 61026049777679) (lf 61026049777679)) (lf 53332287348761) (lf 3424565)) (node (node (lf 1006739467) (lf 954863183003811894) (lf 1006739467) (lf 1006739467)) (node (lf 100617327796375) (lf 129752439291926) (lf 100617327796375) (lf 100617327796375)) (lf 1876069) (lf 3219847)) (node (node (lf 47830836387863) (lf 1098963530625744908) (lf 47830836387863) (lf 47830836387863)) (lf 4362592311) (lf 2089199) (lf 786448)) (node (node (lf 999903581552459926) (lf 16846258284) (lf 999903581552459926) (lf 999903581552459926)) (lf 57730333745161) (lf 14093884494345342271550) (lf 819740900531290140))) (node (node (node (lf 2483134469) (lf 819749696624312364) (lf 2483134469) (lf 2483134469)) (node (lf 1369121227842879504) (lf 1099009161364930670) (lf 1369121227842879504) (lf 1369121227842879504)) (lf 679963) (lf 3473729)) (node (node (lf 94568470126724) (lf 1144030862041055304) (lf 94568470126724) (lf 94568470126724)) (node (lf 12416639157) (lf 130855172161606) (lf 12416639157) (lf 12416639157)) (lf 15369543845) (lf 107212987695134)) (node (node (lf 7896026205551489900690) (lf 1044920335231418382) (lf 7896026205551489900690) (lf 7896026205551489900690)) (lf 17114325175) (lf 16577880275) (lf 116554675683344)) (node (node (lf 1026919682631049378) (lf 1130511269750145062) (lf 1026919682631049378) (lf 1026919682631049378)) (lf 16040648847) (lf 3514795) (lf 139648580960286))) (node (node (node (lf 1543577607) (lf 810743596881182766) (lf 1543577607) (lf 1543577607)) (node (lf 29140480991253) (lf 127552476479496) (lf 29140480991253) (lf 29140480991253)) (lf 6510321693) (lf 3490133)) (node (node (lf 1224988445433233416) (lf 738675560167014408) (lf 1224988445433233416) (lf 1224988445433233416)) (lf 1548459) (lf 16040911015) (lf 783720896249823267)) (node (node (lf 119307280507017) (lf 1130522263658627092) (lf 119307280507017) (lf 119307280507017)) (lf 581699) (lf 16577880279) (lf 7084333434206809341976)) (node (node (lf 11611234443) (lf 1130522265537675312) (lf 11611234443) (lf 11611234443)) (lf 117112149942421) (lf 3424537) (lf 1144001175227039774))) (node (node (node (lf 13356032135) (lf 9371900848231422787630) (lf 13356032135) (lf 13356032135)) (node (lf 9002839869819446395028) (lf 8707908114877520871436) (lf 9002839869819446395028) (lf 9002839869819446395028)) (lf 14967038111) (lf 3228009)) (node (node (lf 117108525670547) (lf 16845471756) (lf 117108525670547) (lf 117108525670547)) (lf 4362575917) (lf 7315693645) (lf 10939531336)) (node (node (lf 10478164998020038606868) (lf 1130537656955863062) (lf 10478164998020038606868) (lf 10478164998020038606868)) (lf 12027736550504451858498) (lf 16443580601) (lf 963853889584152600)) (node (node (lf 90673421238059478307602444) (lf 891820488761327684) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (lf 119311441748167) (lf 3309861) (lf 11677564974)))) (node (node (node (node (lf 1335431) (lf 17046683720) (lf 1335431) (lf 1335431)) (node (lf 131403384938639) (lf 1130538759688732742) (lf 131403384938639) (lf 131403384938639)) (lf 48933972287513) (lf 3408183)) (node (node (lf 24740957921293) (lf 1144019866924679232) (lf 24740957921293) (lf 24740957921293)) (node (lf 9076653869361651925158) (lf 108862791794726) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 7047258149) (lf 3441021)) (node (node (lf 87421443301523) (lf 698140415144149006) (lf 87421443301523) (lf 87421443301523)) (lf 4228309039) (lf 17114718439) (lf 95663954444304)) (node (node (lf 319523) (lf 747687708499165220) (lf 319523) (lf 319523)) (lf 59928551661581) (lf 1148555359906676926) (lf 85768350040092))) (node (node (node (lf 4630814725) (lf 94564443029548) (lf 4630814725) (lf 4630814725)) (node (lf 12953460909) (lf 81372987424776) (lf 12953460909) (lf 12953460909)) (lf 1810587) (lf 3227973)) (node (node (lf 10671480971) (lf 117654187327564) (lf 10671480971) (lf 10671480971)) (lf 106115288703129) (lf 7047274567) (lf 12080930868)) (node (node (lf 1253401) (lf 1130537656418992142) (lf 1253401) (lf 1253401)) (lf 1581121) (lf 7852433461) (lf 702645111196188696)) (node (node (lf 10847144907794593103878) (lf 1044926383417786406) (lf 10847144907794593103878) (lf 10847144907794593103878)) (lf 16309199059) (lf 3227913) (lf 783713203023888414))) (node (node (node (lf 2617434119) (lf 9371765740242601426990) (lf 2617434119) (lf 2617434119)) (node (lf 64325255864341) (lf 7969876220142187741192) (lf 64325255864341) (lf 64325255864341)) (lf 6241755165) (lf 3490135)) (node (node (lf 10134659219) (lf 1130511267736879112) (lf 10134659219) (lf 10134659219)) (lf 1564843) (lf 1621353597059760200) (lf 107213927022636)) (node (node (lf 828746454143238280) (lf 1071941933398343700) (lf 828746454143238280) (lf 828746454143238280)) (lf 1728707) (lf 17114783927) (lf 7084369463003828371480)) (node (node (lf 8633859947400709554314) (lf 1130533260654116912) (lf 8633859947400709554314) (lf 8633859947400709554314)) (lf 9003002018649834406084) (lf 3440925) (lf 1144001175227203614))) (node (node (node (lf 40133852274697) (lf 819754094670823476) (lf 40133852274697) (lf 40133852274697)) (node (lf 31339772796967) (lf 101164599672846) (lf 31339772796967) (lf 31339772796967)) (lf 1585320401457348696) (lf 3178861)) (node (node (lf 117108257235077) (lf 792718755963994124) (lf 117108257235077) (lf 117108257235077)) (lf 4094074909) (lf 15906726061) (lf 864774695634010128)) (node (node (lf 846763051944411276) (lf 11811553307) (lf 846763051944411276) (lf 846763051944411276)) (lf 15503909063) (lf 135256306679992) (lf 9371657643955939688476)) (node (node (lf 103915728511117) (lf 1044942876092203076) (lf 103915728511117) (lf 103915728511117)) (lf 135804116066455) (lf 3309863) (lf 139649654702126)))) (node (node (node (node (lf 1597579) (lf 139652204838996) (lf 1597579) (lf 1597579)) (node (lf 8781505959783715651726) (lf 1130537661385048152) (lf 8781505959783715651726) (lf 8781505959783715651726)) (lf 14564384921) (lf 3277113)) (node (node (lf 80999653353768227677749252) (lf 7896161332227578953792) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 1515577) (lf 118759067680816) (lf 1515577) (lf 1515577)) (lf 7852564517) (lf 3383707)) (node (node (lf 118209782161559) (lf 747682759824424974) (lf 118209782161559) (lf 118209782161559)) (lf 8523341871) (lf 16040927409) (lf 864791188308672528)) (node (node (lf 1400995) (lf 891802896575283236) (lf 1400995) (lf 1400995)) (lf 12249124504285601103884) (lf 8523620417) (lf 9371909845535072895004))) (node (node (node (lf 10000375941) (lf 1144008871808434220) (lf 10000375941) (lf 10000375941)) (node (lf 7717969971) (lf 9002677715489687502856) (lf 7717969971) (lf 7717969971)) (lf 1728715) (lf 3457353)) (node (node (lf 11745222791) (lf 1144030862041153620) (lf 11745222791) (lf 11745222791)) (lf 864792845495992472) (lf 7986798663) (lf 1335368)) (node (node (lf 31337759285257) (lf 1130494775867523092) (lf 31337759285257) (lf 31337759285257)) (lf 106115557171377) (lf 16443547829) (lf 98966247473176)) (node (node (lf 819750800901554310) (lf 1130534359494672422) (lf 819750800901554310) (lf 819750800901554310)) (lf 64327403610181) (lf 3244301) (lf 7084369466302363254814))) (node (node (node (lf 10134560903) (lf 864786792409727022) (lf 10134560903) (lf 10134560903)) (node (lf 99517816152213) (lf 96766418878476) (lf 99517816152213) (lf 99517816152213)) (lf 1826911) (lf 3440993)) (node (node (lf 1220629) (lf 1130531058946473992) (lf 1220629) (lf 1220629)) (lf 1466523) (lf 197919140266056) (lf 864786796906020910)) (node (node (lf 253979) (lf 738675561106538518) (lf 253979) (lf 253979)) (lf 97926681079912863791333380) (lf 140204310192311) (lf 7896071238244798824472)) (node (node (lf 59926672416805) (lf 1130538758212337712) (lf 59926672416805) (lf 59926672416805)) (lf 9003002017000365523092) (lf 3359007) (lf 11543314476))) (node (node (node (lf 9740205143287027277830) (lf 954862083492184116) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 30239992635415) (lf 7969786151448175050766) (lf 30239992635415) (lf 30239992635415)) (lf 1876163) (lf 3285391)) (node (node (lf 117110136348821) (lf 1130512367516958732) (lf 117110136348821) (lf 117110136348821)) (lf 499741) (lf 69826438324271) (lf 864777994168942608)) (node (node (lf 1302559) (lf 13154607172) (lf 1302559) (lf 1302559)) (lf 57729259987013) (lf 134155989614776) (lf 116558702215196)) (node (node (lf 8707709976289488486540) (lf 1071964473856475204) (lf 8707709976289488486540) (lf 8707709976289488486540)) (lf 9076770979996205891734) (lf 3457325) (lf 139650057355316))))))
set_option maxRecDepth 524288 in
private def p16194 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x5f60b0817c8367066c0d941af833606ba0d8c19b03610d961a8836489d31614274437b86a60dea124c1a1049106b60cd81ac831b058c0c6419382c6064a0c5c16303150d9e1a8836686c70d441b1429380d60a4a0dfc471037d0fde26883f689bf0cbc26f40af8b0202ba33dc06f0cf52bb61a88aec9683045c0114ae787122b9a33ac0350ce92cfe080801b014d2c8e2538b228bb7176c16486630c492a5e0cb8209152d2b9e01a85a715b219d2149c19d05262b9a59ec43f08050a360ce828d09a60702586c19d1619192634a86488ceb0d3424a867487cf175419d43d5869e0f9a1e7c3d5079d0d861a683608373065c0dc4b3b818a01ea0e3c06b033a0a4c0e34b39896e0dc205cc0b900450f9e1f38372963b065c58e4b3789722b7a59ac4950966136a586c4d3166916ee2dd8b0d09b5146658685ba837f14640df4679953a01e21fbc35300da0fdc1bd4627808e0d9a2fcc68f0cf113d60f08499072e13d21e9c5050bf2189c341436989460f4c1b446218d3e18841644b2986520d1a56fc19716510f860ce8ade87bb0f7421983e0964f15741ff45cb8d1a172a591c35100860d9a334c2010a0913d627384f485030d3c14083e916562c8c31e463989761412260c54d091911e60298b26838b1a3c3348478810306740e2407f832e01442608638800301fc0008080966b0a340e24b33869a00b41b0436986a20da2598c5c70bc12cbe0ea82e8965b00b42004369808e0da2595c197098606e2557c197027609ec557807e9653081c0db4b27869e12fc1f28372964b055404545b98b7217e2591c6590bed2c8624884dc963f1374588c5f30cd507de0fb817516212c7610481b688030d3424e83bf06c10ffe1ff84390801107620e8a79876a0ff233ac3c106c112ae25583d114f116e6313867509b10fa625f83e906e50a7658980530ce601f40a7c6590b7102160a7808485370a6c16a829c806706540194b1b801e002c09542738aaa155c097426f84e60b341374adf80de2b7a58cc4710a1e1642570c33315c129462d0859d104904ce00980aa825f04cc00a812e8b27155c2c94a43946e294412c8a42962f066c02081ac962b1a642ffc6850bfd2c4e25b84dc879f0f3c2244b118122029a05bc0b700452c3e19582948c8f17241cd86330c8d2c3631386748b4b169433541a5832a00bc0f181a4961702440614b0988d61122583c09101552c160ce81c789a6071a1cfc325073d1866345861881830cc4060417b82c205ea581c09101512bf60b3816101510ede1db85329517014c545463984fa06e22d2c5a50c720dc257bc01709192b262618371869e0dc2558c2d105c607ea557c1b9153b2b1c2d9468780f617ae2f5868f0b6918263438608952f136c0db8ac70cd52a2e1a7837100f618e434685b28c971a2c3254a7986a200f41b4452f891a160c297844886bf0d341af436f869e0dba30ec5e90be71a3431c45cf84fa200a2d4c1950349021602f80848067094c24b8033034d169e24a838909b9015e0cb805704f606dc2ccc2a90be61a3430e4475839a0254061410381ae040a057c475066a165a056c0ad001a02ba2afc32d1591137e2c0846d0abe1652214c15f063204340c2418f82c6063a1cfc1cd0462087a1cdc39b08520e7a1a5c3ed0b5a178a084c3950b0a11c428a859705ae13a2082c105001e04221a4c19b007612b413181b2811b0d2c165834881170234005808a875700242d485a6852316042a68595087214ca10ac68b0b9d06fe1998af680eb12cc26f4073809e0144029804d00ea032c0398a7915162a7454b804b042a06744c28afd09a6133c5588aaf037e0a441d585991603163440b4aff892e069257ec04b038706740e14073809e013403983a914e12be60ce8afc8be30d4c2f84a73833a13540e1407380e601d4028804d15f229ca57ec28b03892be626a819d06a6012c1bd8af903892bee15a857c8b270cbc2c94657833a132c0e14007800e000432b4af9823e1d0257bc5810b31187e33f861e95eb06740df4a73875229ca1b5c35106d52bce1a8819b0092008a578caef09b919f6346867c926724d4499844895df2bac3364aed895e01241b34aeb8d1e17aa2f8c3f506f5036606c82e88b5716ac2f84657892a137456c83608bbf195c2ef4ae987520e9c10f41918322177a573c4d303892b960ce81c695c7036c09541918d3e196a077c0fd01de008a079c45b01e50306239816301820642570c58108e214642cb467b833a13540e341e789d6079a31bc6370b7f1a1c2df46138d0e19ea2d8c5b10c2518d6347863495bf13540e246538d3e194a56ec5c70cb917f634a85fc8caf1a7c34846558cc6195a2d6c5ad0ca92b6e307868b0bad164e2c0859295b318d4347866c95af073410d469b95721a6a55dc2b715752b560cf81a105d12b4e167821a95970c3c56545d58c56171e34a85d48b5f16bc2e3435786aa0d5c2244ad187660fb2567c15d08b205ba566c30901e22aca565c23d050d2b260b1811b031d2b1e34685f294eb02cc53a46318b6218c2333c5a50cce11e2302c6850c09180e34f8602958b035c0114ac382c60642560c3b507b51a4e34a8692957f18a455ec69f0bbd1a8635085e78cc6179a55dc30106812ae62d785da956f057404b8171156b03440bcc5d50d2a170a079c16101e605e2559c16102f1) (q (ReplayFast.packedGroup 6 0x242401b89a68da31b5c36886db088e059421e816709420674011835307611b6e0b3816301851b6610580c311cd1b5e36b8bc912111b5e0ee81e1134d1286250820b040e26f2250c447087a10dc221891f041224ca0f1c2d105c607fc4ea81e311ed00be16882e303fe00bc4ea88f70942078e4cc81e302ca059c26183970dae271a250c2d105c607fc23f402f85a20b8c0ff847f05b20b4417181ff005e0eb410c84a102ca059c36d81e10db21b44011835109860e5c4d6820712491b6e47988e711e2081c0ef86d08db312840f082d105c607fc358447f82ca059c23f46d786a21ac4011447f8362066c23f8022898705940b386d90db6008a250c2d105c607fc0b2816712121284011819b134e077435844a185a20b8c0ff802f137624241a8835313f6283401884c300b62f144d381dd094216a42f48ac715be0eb4498402f82ca059c0ce802308fe00bc48480370362269a359c4b7151500de0ee86b2805f0d441a986d703be126c36d802f11f623f401b851d120a12dc1bf8af195e2193a017c351005e0e5c5e6851d13ed2f360ef835306a227bc24d84b70c9e2f2e575866d09b11b5e23f83511796078436d83970362267236ac2d105c607fc48488f7121a1b5c36a4bcb836223c236ac90d1212124416882e303fe23dc0b282d902ce23cc10d82090da2077c478819b15e6008c47d835311fa016c1bf86588da305940b386d50da2008a36bc49102ca059c0ce802306a223ec5e386d71793077c4784bc782ce0594259819d035e008c5e2c47f036106be0b3816515e623ec012803b008a230c474838d0d2a136c1e28673121e053c2568bc5027e06bc47c4bc580fa2d6402988e717870ea447e46d786a623f41bf86d68307043c0c141af84c606ba5e0c09d02e104a6237855d02520ff2093c44f1701048e09181270045074e0e9821e8ccb0cb42378129031d1726196811b03150476237811d031d0b0e2278bbe83df172433241e983de0b0c0f44b3d88d62cf41d84bbf85f6025c0b84bb98766102c1e4459585de08945dc42218aaa11b42ca421d84420b5c10e46a186121a825dec55516312eee2aa81be9773072c0f54bb78a220ccc2cb4bb586522eaa0e0c4d303812ece194834097630c945d7c2bd17452eb61118b88831311a4190854903112eae18082b706892ea60338af48d4303c40bb458f86020d120c4c1130b1e1a840c44ba785720d1230bc5a30c2e0a0a5d2c30517051a6e2cd87c882e72e8434d817297470c141a2460d864a08d41a3442f84ba183430886210c8a10bc1e44ba189e611542c44b9f8a22164a5cec2c504b92e6e27c84f709192e66120826c972f18642f14b95899e07025c9c5dd0ca12e460ff81fb095206ca5c7c0f104d9173618182310b992e361da83fa971708dc5c4c2bd01192e1e07c826c970b0ae40464b8386460acc1a24b8181ca05ba5bfc0ff15651736192834684a308f431041ed84a207b20a1c5cd0285022601d80888b9b171c2e64b7d808e1a2a158c32305620d125bdc09b0166089c0c38b7981a22dde2e285e496eb00ec0d84b59809a032403c4ac580ca2b12343c02b01961a1c5af407380fa01cc000449d878a1272014c02907162d622f5c04103610dae257836a893f127c12c80790bd6069a5b9c46f1585099e02284ad04ce06ca1b2c04306c92d7e24b8b5e96e312dc1c3802b092e0fc25b7c02d00f92db624b84b315e22d7a59dc027009a2cea083c0d704c2041a5b5c3f506f50dae024836a87e316ec03d43ef87420fc41f7844896d3083c3474b1d897a2c725b3c26103652d8e25e8027018a2d8a34ec69d0b112d96120829896c7083c5b0c07b153a065a5afc02f03ba16a2042c03b01092d7625681b296b7081c3f64b09876a2c225acc3c106c12d5e02f808696ab12bc0d94b53895e06c25a8c1f503612d3e239818e969b0cb414c43d580b20f52311c24104d1152e2a586230ce12d2e0ea848c969319b426b4b4795b2135a31bc327068d028624c808f00620784050863706bd2d1619782e896870c941a24b37896e0dc424a8b1e95ff124c26e449d893a0d82565c4710aae0cbc2ca4ab7860a2aca54bc3270315268601c80868d3f267c4d08448831b11cc0c646958d1a125401a866d0c6a0d8202ac055166d1a3e25c81968d1b125426d44e189261382345c4a706cd1a2613a85608d0b11cc19a8ac28cff0cb433ac47315850dee26a837a8c4f0d44313429d870e0a72331c2fb156d196625c8a968503016c14043e9869e0fa2327c19515fd05be0ae816e8303057c0c0418782be061a0d3c195034d05c60ae817082e705740b9416b82ba05aa0b6c15d02d90d761a6835c86e70a84565418982be06220c2c15f0309060e0af8182836f0d3c1b94197832e06da1bac34f06e918ce1c486748bbb18cc2ee45d18c6617422e4c6330b911916331864e8c87198c322463d8cb218f2320c6850c8518fe342863e8b8b1a142e2460f8d16183a2d1c6950b45189634a86408c2b1a7c30a46238cfe1a222dec68f0b79002634680088593189416445a38c460b22004c5a300112cae02d8b2a88f30e1423c43b78b060eda0d2c49b03492c662c08b189593016c5644af980d62be22f8c06d0be103760b280dc8a67160c29941d7833e075a2c8c5810b2116562c085948b2f16042cb41c1833a07020bbc16102ed) (ReplayFast.packedGroup 6 0x12a40fc81b08a3b15cc13645198a3e0ec227ac04315f9133e1c08370898705940b3819d00de008a25dc26107b5129e289821e893f11a40c3447f813602643bc43d394a22032168c7110e12167c38741dd93a20e1c4e541b7871a0e3c4f941a580de29ca050c2070e09011e004897911da031c065891900ba232a004c009008e028401ec4a7007a0d9a050c2d105c6011c1e9803b03f606dc0d289790ada23b44bf81dd16be17b430487df01420e9c1d4899103c624621f8c0a112fd0f4e043804687a324140ee89a4875f23ec0ee899c87570b8c16c816702c6030c1d7821a85bf157414c4271929a05044a0425980f62a7458e422f80a219e458e4047808e06de4c481a58a4600220cac447087a0ec2096c02b004e23c2023c0090a36011a047c3a7011e0e341c3812c811f23641bf88d4808f06944bc800905c60b441f881fb09760e3c1c68387008e240447888fb11fa00ac2538b7d06c60ea447483d1032a239c487804d093e04dc09c81b6808f0b4416f8499008e26a450e89ff03ba129c5be836312ae0f44517827104b21f6a023c3a9011e011c4d1822f1259023e4ce822f1249011e1d482d105be129c345804706c60f44138808f127a2454117c1dd16be11fc0f1408f85c60b641d4821f0196009c0b0822f03ba2474047804d04161bec04e884d075603941e943ab813a038c37086e3075508be0658027045e16f45758b5f123a023c026820b013e1b3c369882701c60eaa117c0cb004e16d4303802903c608bc48b8b6b09411266223843d086e110c34f8499142112ee1f889791186238c46784998966125c5e58b5e87e306944bc82e302ca0b640b38af30932230c47188d506fe23641d488c7043e031c1f8449982ce0594579897905c60b641c6838711f627fc4f780cb0752087c49283f184161c121e9c5b500f10d46026804f125a17c448b41e1806e258a0dbc03711d506964658979034a06dc06588ec836f002428d8979088e10f421b8443036e07841a8869f16da28421a8c0270d65078647888fd00a62dc20dbc0090a3605940b38af3036e23ec48688fd005a2cd402984c2836f059c0b28af303c227fc50884b7036d0786013816702ca2bcc25981b7151627ba0dbc0270d1a19cc0a7807b00a6260a0d2c8cb075225e438581958192032c473413f80b61962096c3a713dd038602981b6806f05940b183f5025900be0a0807c801325e4004898c8053013c09c807880130b4417181ff005e00a400488cb006e00f428c897e8143260c1bf8988806f0094461803d007623ec36b88f1006e147448240378932193c575866d074e23f41bf8b12801323b4014802f004a0b4417181ff0196028409f8009006e0eb4497403780a612441c384b707e10026029834f01960784012808f06a200dc4fb8049008e26944a88195034a17a42f685ef001216fc0a7809f01c201e201bc0cb070200da1a8c491070e12dc2dd8b3a827f00941d380cb03c228241a885b50bea181c117820107a6011c4a483ad125201545ac89b1027204fc2678ae512ce0a2c4f243d393de0e5c38943518922111c0b2843d086e110c0b3863515d6069434f8af313de0e5c1c6835e814314740144037872e0282014c037005e0094014835107a6077c24d85a90bd219f425d88e3007a27fa25dc20105c60b642738505097613d401e8ae913dd13d617182d915d223621a8c2d105c607fc10082d9043e0d442b184e70ada230c27a867715d219f431c88d88adb00ec4b8456391c600ec4d44351893200940ef85a90bd217b433e86130ac60d44486456389ce141427a84bb178511fe575860687a70f4c024803d119d0f4e46a803b133900a617182d9006e086c10f8201005e009401486d707a6126c2d485e90bda19f4304822f05c60b6410080cb121a2ba42738505097623f2014c2e305b200dc10d821f040200bc16881ff02ca059c5798029019624342b68ae909ce23f425d80530a0a0dc431e8680805301140b3816515e60804012816308fe158c014856d03c208bc303860b0bf2053c27a8079128a04dc09c813f12c627842dbc28b163515b647d8381178500a60b3816515e601ec2da85b70c6a182411781e111f623a424c8029093a24044878bc70ada24122b1c90d13fe14660f0835088ff059c0b28af300a62f0c23f83a9142111fe0f0822f0c0e17e427a83a913dd0f4e0128447087a10dc22186d711e226a4065822f0c0e182c2fc814f09ea2674023893d035e01e402983a90d3d06be0b28163026e04fc09c899b12be0a2c0954037806e06bc23f83d3119e032c16882e303fe1b5c38144c38a3201ea23fc3d3006e264436b81a50bda18240f1816702c6030c48c43d3806e264436b82d105c607fc0b381630db21f620d7c8ed005e00f416882e303fe00dc4c886d702ce058c0d781a50bda184c30484f503c6030c49241e38416031c11741af807a0d444ce40379322059c0b28af3005e00ec16882e303fe139c0f188fb1186126401b88f3038612c426581af1209078e0f081e306a30e5c3f041e383c223540f189ad0386135426589ef13ee0e1c3ef41e384121f6201bc209097a01441e98196805f0b4417181ff08fe00bc16882e303fe059421e82d902ce078c36b84c30da2086c0ce8023006e0d4448686d5120a165c36e858d0b0e244c2b1890e86a30d441cb897e806f))) (q (q (ReplayFast.packedGroup 6 0x125c410460b88e2165a2b2c775092e1e720d4c30704d209b40d4856502b62d5c0ac4285858e08341424289863a061a05cc0bf017102ee10882c7051102d605d80b4892f02cc18e84968b2b025c1f485950c0f17fc2ec45f987d21e3a2ddc767111622dc15285ba8bef0c4418987b68beb06ac13445ef80d6070a2f6cae1104904f62ab827315362a7c543813d0eb2172e3b781130e7502d605a80228b7f1d64448810f0f8116ee0888a888b6f091429945b584d609b402281b08523091429d82908b67115422c879689d30e5427445a98486008a2d2c53f0aed1646108827f030115b611587e48ac7086c040821e8ab72b545a582e88aa30c4c18787c08a3f08a411588288a130c44284408180ce0202286c17b156600fc5834509861e215227ac24505d1133e05981868987044c0c044c189321fd43a288050f5a0c4422184a1957e0cea24ec01b0261126611487f483af02c4085818a812b02540eb409188b602421d7c4f3075d125e2338186888f171c0344443816604340c0443d8216052221bc04116a109de184827687e3044c233818487bb03e41ee43e988b22efa0dec48d07a206f414b43d18aa2156c24643af813607aa1d5c5090a1a12321bdc24116990dc618e8b7a80670dfc0194009871e00221acc4b9164100be028802e86a30dfc59b405380a6133a0c1c46703050d2e1848b8e80e70bdc5c04027804e01ca164c05116d1082e17d820a822b0bfc08a40e388e2038a14ec063134100d601a849c85030bf45d0427788b62dfa0fbc03f03ed09c602c83e884b30c14079422f80922d4a037c06f06f5085e193811c8417115c5e040ef88ae0f9c5e04091956605ec04880ee81fb03f40be41e185de08ac19d406988ae01a20dbc557053106be28880ae832f240c4808448832b0d2c0c24167830e2ddc069413f88ce043c0c2413982360cb414a412d8a1e02ba08ac45902e1038e28b85530b21023e2aa857880fb15542c8407980ce2c12034c09902e1012e1948808808f154c2604043858e0c3c01b833a807b0c3c11281cb06760b2401bc277042100ce0168495053a12dc24a8b13005a19b433586350be60d8420580e0804b01443474009892a2d1c596400180660004031803715fa0022000c001119600dc012898d05c60b6401e8afd0012018402e8219008e010c4bc404780ba2462021c06107e22d6c4b94037801600e400440338002232a014c01915ed000600080258a462632000c071131a0b8c0b082d9008e000459185bb13120e1c1c681b713de2bf40058025007e01040478945133a27fc1d4821f092e249402680c904161bec0148079045e16d42d989ad15d6172c26a837b0cf6069c2f883e304ea038c08a8962805304dc09c81e080032624023898d000200b40158b2300d1000602583a7008e012c00083530066130c021803f0082271c01480c907522492019c04700960004019898d164626b41d58051138e2494064807b138e128401b4001808e0004019c00b15f9000602583a7000212541ac804b05c60b6410d8033135627641d485a90fd900ce1d584a10066013401b80c900f500de2d9814f158e19cc347856c8067247c01b80510cb100060258353008e130c01f800112f2032401983a9122900ce1d383530986010426a806f092a032401b812d096619b4339869515d6053c1e0803300fa0ea41a8400180960d4c2618047007e010424a8001074e0b8c16c813f043e069209fc0b1025b2cd401bc447087a10dc22183a91265000600581630cda19cc31a8aeb029e0d8403d8001009e04dc01989390b6e00dc1384033825a06ba014c163133a251424b89ff0966136c336867315d6053c01980010052278409b85b712c504b607481a680d307e44ce404b808e012c034802515f901a657e80690082002c0ec812d15d6193c4b8412d825a18ec59c8982825b059c0b1805300a201344d88929042e030a034c1610159012e02381610096014c25b806915fa02b4012804103b226a4327861d06e101a625b816100d22bf40568025008601040ec899d092e2bc2034c4b700a6169459a404b82c2284457e84f5015a009402089ef03b2267c59a8aef0c9d011e4c68009008e002c0258069025a019c1e88195027e23cc013807b029e19cc345856c827f0024096806707a226340348195032e019402580470972096401388f711fa23ac140890d027e2abc24988f90ace243a12cc4b90012012c023807b0b662b1c347825904122a2c4e542598972011c5458a10832f0024025804713a224144db8a25004e09620cac0090016065c1d7819514110ebe1c383ae87a30eb40964281920a23ac4798913070e0a021d7c38d15da27ba0eec49506bd065e004800b03ba065450488fd0a3612620cac38707021a2c4fb412d80d2065428d898c80d30024037851f05b201a417182190096002c4c683a70d1604b44db8997135623cc0cb89ac825b0024025812d13b228944d4890d13fe065e1c68686825b04b455880090096011c0cb85f7029e01ec2b1820f0fb216ec1d7838d07a116ee4e8838d138d065e25e8b1d032e16a610789228adb26dc4de8b351359158e497838d1249147e28f89d111ee0024034892300de26ac025856316c60e9c4ec4563871a2bb44e3451f801201a4037851f074e128228fc2d9001201a4171806f0432011c38241f98082) (ReplayFast.packedGroup 6 0x5aa0e3c3010fea045c1938343044600ac0ae82ff0372025c0e583e90ba617642ff81e5034609ac11d86210bce165a0dcc2910fc9063606f8510822f0c0414883450652182a07ac15d00560a440c6885f10660bf41f48097044e072c2e985d90bfe07940d1826f01ea069c13582cb0396089c1f485d30dd21bb40dc81170f8906e655e80b3063a079c22f88a8834f08ec1208621062e221a0c6cbb5060200ac14882b1068a0b5413585b508fa11ec25285a50c261582015c02b0aa60a443c8851f0f1214d43c281cb05021e5a01ec7910b3a1e82015c5530da600f40c6829100f206641488079049600aa0bcc63b0ec100ae0e58227012e0bec2c583e902f2174c2ec85e70c0617fc1868213042207ac0f284e7097a13c401585ab0a05066614888330e96147c41b807702f2026441e4079816202cc34280790f8906363698535052217d422c85d70c9615045de868e807b154c14886d70db20634412809705f6057412583e9063e072c11385d30bb2171c55c86030c4217142ff862b042608440cc80cd03d6079428084ff00a2126c01581a70bd22b1c0dc823f007a1bac333418d8aa60a4436c818d050a22a20c6c0b10aa61b4c36c80b30db611cc56182cb05aa06342a081c7033600440818268838f02c414886d70db202cc36d847315860b6c0c68163012e1504056845d06ae163c532820f0b1a29740e38a688db71f142ce87d68db3164442f46d790661b562ce88488da70a4402185351066217c11381cb0502226a359c3271585163e29f853b07550a0617e8281162a0eba2a9c553064e163a2a9c3010bda154c148860a8aa70c0414883450652154c3594597862e0c7c449455f88e6157a22fc31d157a180c0c3821308be165a368c3290bcd1a7630381e4806f17842f285a30c0a00da2eec5dd0d391ace43a87b706421aca305c6cf0fca1e0441287ad0c160fa2367c31d063e1f5a359c8750f6e17d4598849e87b3110421a83d88d5f174c18f8abd03cd1a7e0ad8157083e04d234cc7f5044e1f9234ac4d30aed1a4e1d9846703291a46585800b1605046608c818c89331264406468f8ea221b43c4887101ce2ee2343c32706891a0e17f80688d030bfc56742918522203415c86768b6f0ee42a7853b0b6d19e65cd84e9091919de11b808c8cc711cc32cc18f00ca2b0a23ac30701f602940bb425f88ea2c2c0ff41c38476168a0bcc11502f203320a1c2ff02862b3a09cc25f05d1019e08d80670271045e239818f022e2b0a033c29909a6070c033818a8b2f13f42cb463b80ee22522f6c329068913060078130818b29b452a80c514fd0a462ce85ed0982167436386c9048218ec0b08307104a160419782e903a20abc2c984cf0a160a4424644c18b3a1302327c46908510a361468b950cf62bd45d4806b80d62cf2260c04305e618e4412812d098118f603b88148c7716744128ae1008604b4565863909820bc43c046398e8a0a94402461d8e6e0a943c746158bfe1792309c41f0afd090e16a8243016e2b0a305cb3103cd03e62a080f904dd045e08b80b68b57069c2d586828bf3151458c45e78a1e182a2efc0b3084916be19d81e105e21e122d6c2f100d1010e15d80428a23068c1374333846607341994043808616742f64333866614440df856309a62b5a2c8c59d10e90a6e14d81a5164d15962c281d105d1133e18381ab0a7e09aa212c15f157a180c2c88620850b21243d0859509e622ea0f3c469099d010e0218a50835304645a0410980ba021a021c50f0b260bcc28481a90a3e02bc02184710212079c41488550f6e21a422a84f31632165c2aa82d510e20d2c08984670a6a06142ef858883cf0bcc05987b10f9a072c1d785ff0b2e1a6416a82810a6a0d2a084c51f015a01e4414878910d2025c2798a5f0a4e298a03cc0b30f621dd43e684f30b29010e0d480af0a3e0bcc03c804310aa20bc3e081cb0212178424b8bbd112104262fe83af1115034606885af0c01010e58c80af0a1215942aa804310521edc43881130302178434984710b2e0b541a58535050221a2021c5550a3e0bcc2a280f1061211c42cb82d5069609a429a85410a7e066c0d1810902be010c34881e70bca178c2f386050b5a00f441b88451082044c233840915a1079e2aa84248087057c1798abd0c06010c24b82850c41042635787d103ce011c22885ff02121a6427585888acb02bc2848629157a15542b287b7098621c22b2c5550c561a4c2fe8629157a03c418480af0a3e142417984710b2e0b541a582690a6a14fc0cd81a303ce10960c38497084a1bc42c4804709d604220f3c6af0f62011c0e581e7021101e60d4851f00f220bc2b2878e80f306a40578b190a3e01e441487890acb116433140798a3e142417980790aaa184c2e985f902be15942f285e70c0a00f43f245658bf2159424b83e91089184e1798abd0c061594021815d0c42072c3d88497108901e628f850905e618a43158abd0c06171c2fc815f0302125c03c827b04221554142c1cb108901e630a854514ee2a8c03c8285152a09fc31045f98f620fa43ba45f590520fa43c440bd8bf220ba05bc0bd016d06a60d48b188aa71fd405987ac835315342a981a901e21b2418386c7173611c40848597091a0b542fa41a98fea02bc2aa82f30f02184c23884590bc2165c2e382d502de037c0d446138f5a)) (q (ReplayFast.packedGroup 6 0x10e621c843e89ab135424640c78e9a106441c40c5818a031c51a80cb14b1140e14983f88a032c441ba41d1891a074433c40c7818e032451944ff844e20d200dc01b001e02aa27dc4a909f506660cc8b0689eb13d43ae840f113d13d620a84070ebd045e08b865a89e312a45ba400d801a002c061406380c6021e01d8086899306440c244c180760422243c58104822d121d0c3b516120e841fd41a7834e121a24ec30902c22b542d482e8890f1fac26487dc834f12742604095861205842438095034d13261138708887f10fc1d844c189821c1224ec22b04521f621c8c41900ee0e42009c013093913061128702897b096c5988242837b14e40de449f862a0c4c3eb449b863a04fa23ec2b301190bd611e82f488bf0c1459441e983d216fa032c45b02f500a610880290919005600a806483d307a42e54443900a1ff4150880c802b006c00a80c2805300a400f80c283d708f418c81ea883b15045c34079856e03c43508bab05aa01e207ec45b0616029407e43f1864e2d3a0b3c0b302cd079e18f81e686430c8c19042838a9e0ee41fc42038a9e15645cd411984060a0a05bc0b70232008a1e9c4d10a5d0eee0748bb885eb072c17a85a2876f0c1431b43ad80ee033a1cac2f90b110b1e151825c84770a8425041c785ee071c12d4211803a005c0614147858e08ec0a3821084a30c5c128403f807e0402124c53107760922054c01b001e02a21abc3ad0a550c861598342838f03ac0e342df864e0c0c1a342b1861e0c5444942918596179a147c4c909190a1e1508892850b00fc59f424d861e07820f2c2c7049a0792139c28f043106ce25281b284df091c134c539076d050e0728142823f047c235841c84b70bdc22980eb02dd090e18c83f0847f1674441404980922d52109c5d70c1e096a0f5c11308ce0a1c5cb8184838f2b6c12e41bd8a7a12320cac45905fe177408a418d803a00440544103808a040a0b5c041007e09a20abc0ef098202aa09ec26d008a09aa077c013001602aa021c321093d00ae01580c100860abc0158043173e055c077802b00860cac1208291104a0634109802b04820cac1848161024a09dc4128291064211a4195824102d606f40e3859d0372228413585b5094a16942bf85450aba101409e88a4831b084c36b816b0b3a11a4190879107d2174c55e813f030a229408582de82af0634077c02b00860cac18082ab068902f607880790d41010e1218157053e00ac14880bd105e1f0444380430aa207843ac8629157a04fc4488bbb0b3a224a05ec02b15c2055c12180bd01de07ac36d8277053e0c6440681e10c5218b455e821502d604343278195117e052420b88b083d700ac1488ae10dad03be15d8156817b090c0ab829f052203bc4178887017a15442ea81e081df055c12182bb053e00ac14881eb15c20a4436b86db02d60bf418c823f0c9e1e8445480ef1175090e15c8156847f178455e85c70c520fa439b8791054a07820abc15715c200aa109c59d0f89055e0ab83d2841f18e4406415780560c045a14133864a2eaa01cc157007204cc04341f791ca161c47041eb8ada20320f4c111021a1f4a0e9c4e30d29071e376859d0de906f6374859d0de506d60cf819d043502e605c81b483770e5458441b9848214fc29d81bc824b16145974121824a048401141b5843a074c0dd8022834f160c27a4199807e0104137402b80560a4411c802b031a0a4434c8195011629120cac63d0e890636021880c80570ae40154147836a0a5209ec3b3021e065207fc5e3042a051a07ac54108b603fa03cc0790bd609a2015c199025a00aa03cc269095a09b2015c02b01ea06640c681a7052201e42fb81b9008609dc0e580790bce2c645de832f04e6108c2dd813d050214a429a857e8373010c14887b10e9602cc41b807702ce119c58c85551089069e0218277052201e4414886d0ea2218c03b8869013613cc1ad864701a90666412859d031b03d4406417988e6090a07dc30901f609bc020817680f3147c03c885e82d71d842ce8770822f2af40c140ff81fe071a07ac02b061217b407a802b06121a1c3d640f580560c241a287f500560c2434386cf037203d40b582910d3205e416a832304d6045c0d185e10bfa206404d84f303d105e63a887710e760bf40e586cf03ce17842fe83af0ecd05ae1a582d51755045e0f38443112503d604682230fea14d414887e503960a0440c40cd83960a0203cc229044e20ca01ec60703d500ae2a9802b0f22010c148803d025a1e243c8878505fa1dd456583110f0a072c113878f0c3a177c31485ae807b154c01e802b81ea033418883370522147c178815d0056045c04b81cb07d216540b586210bb216742c3823b0bfe2a84533820f03ca0b2c0d1826f03ee29f405980790cea1f5a08bc0f5019a0cdc02182910b3a212403c8198819b010c148851f105217d404b85d30bb22af42e2859d10ea1d4408b868510c602c403b80cc822f1d442fb87b7027e16744388bbd10e903d60ae802b052203d408b885f10660bfc04b822703960fa40b581a7041e0b2c0bc80b1016619d43e24179844e17642e2817901990196032812a82d70bec2e985fb02d606340f2420f85f609ac13681a301be083a0e3c41b1581045e3fa83010056045c19383430446071c120826b04da068c06f81b905f6025c0e5820f8d3a) (ReplayFast.packedGroup 6 0xb6c0cd89fd1402272425483e5135e086c10487ec80a701240cd80530b5612a41f2807480a70d4c0248585088a0b9c21d84350b02066c02989db13ae12a41e98b0113bd014e3358ac70336014c51584a907ca26fc02a83a91269014e3368635092a0d4c024858505ca11142c182e705a610ec21a819b010a13441e98b9b095a06ac0ff8a2d053a23840298b32810b19bc30481d905ca0b6c2c080e1043602144e182090fee167411640e185ca0b6c044cae90349021617282db043625d42c082090b1a1fda02fc571011101762c284fa80671b04246400780620d7a001c0490006054c25b800704ce26042d38ae70cd617cc1ea893b0066256c1498ac9127d00ce25b836e800f054c25b8003080a01242c184350b0211040cd83d70b32001c50184dd0cd619c42f9861f07aa259401983c3128e017c46b808508f203841258261140a0f8c20589e300ba0aa423d868880671014220843507ae0124408400782a6000c01984b70092001c1df83c111ca256402f85a712de19ac2f983d4800f054c02484b7000e0d42044c26307b2150a02fc05f029a02220a8ca51032d000e16d82d300060d140248581102e041e2ce880880bb17cc2c285830d8212342698ac9135d015e222843b086a1104293805c8007000c4ca856b0006015c50c8a21096e159c50f89f5143212540248107129e2d1c01a410782aa12a42c38a1a810b2044029c5370ff1000e0d381b3130215c425f805700920864042815104ae125400183bd020e09c447282750cd617cc02942758092135a029c4bf00a509c624a84bf078a135c33585f300a62322001c25700ae08640428571097e0d3c02484350882000c0aa83df1021000e24a804908f612a457c800311ca28b44e08b3315b20d62001c4950a5a135c33686350bba0d841ae800311c1095e02b821902a215c40248435088228a412b881107be055425485871445095e1de83c5020e254a10cc98b009212fc24a84d70cd617cc138895c836712fc02b8049143227d424a81b312d62c7c13841b393ea015c50c81a7009210ec1b6854508820fe425f85810d1a205c409866b0a922b1c5958803051626d202eca1b086e01720cbc197101d069e0248581102e012416982db0b3a0d1440441978b3620320c9c2970b9d05560228b6682a7015c4c540878a4e263a02ec397032d015e25280490b0a160c0cd86c109c61232024c05d02a601241b5805704ea021c1b48985119a0e144c3415380ae09d44c288cd07022602043c2d3086a0b8422085410a3a0f6a02ec05d131501862d988db06fe235a02ec27500ae26141c388cc80af09d401d8087032606cc0248b5d034e282c50a84e1011601842d4805f12d226cc02e892b08760b6c170813702aa054c4f380571295069e13a8193009200ec0d98b5d010e017402f8061034e0dfc4c541a7811604dc21d82db05c227e44d7892712ca280c2d484e1164a054c4f1894700af095c02b41938116021c02e843b003209d42c284450b06066c0d381931416129410c848c8327021c02f827512d201844d9805d125604dc125843b05b60b842d4805713ce055413e405783260a7c13d82950e0e1e940598056834f021c09b824b00be01840d3838306fe0d0c14f838f06920b4c170896b067225921c7c2d305c226d44d7833982a60ce21a4c27b0b110d0e16982e104fa05540a989e3067312ac136427d84ea10d422084e10b5e0dac1a484ba834f069c4c5808700ba09d4222843b0a31069e043805d087609d422281a71316086626283b0834f0b6c172808700ba018410c80190b0a160c0cd848d094a06ac4e98abb034d09d613a80630bbd09d613a828f09aa2bb44fc427589aa0e3c13e806f95da27d419c8a03068626bc1f0806f04ea0e9c1f183f31402281425984d90a5a152a1a1c4b9074e280426c866b158e0b241d4892686730d4c1b685850b06066c256857107ca12342e589e3135e12c42dc427d89aa0d4c1b68585088a0b9c169843b05b610d4170819b091e12441f283d30b7e2bb44fa85990b9627f42b88527052e278c1a189c904fa0ce440045df89aa2bb446b44d589aa0e34276c063119913564c5828f83361294147413b809e04ec2dd43e58b0a160c1a984d486df0f941b7400389da000c0e24107808a041a2eec495071a2cca147c5850b060d4c14745d5808207d458345cb8b0a1114173843b086a28144f8835307a516e62dc807e86bf0e5c1af45bf95da26ba2ddc38d16dd16ce1c3838d13e116be4f4838313cd124e24984d88ab315641fc44e189c20dfc1c189f489c3281c1c489f080eb0d4c2c285830336138424684b1099a1a3403a8a008b5728ac59a89fc89c312a425685ab097213844e045ab96422bfc51645a9896e12e44d945a5941627e41c088de8b3312542498a028b2f0ae45a14595860a05da2c7c261162d09ce16e82728b170c0c11b834681ff043421482a301fd16262cc8b2a8adb1ae435d82a10d6d0dd62f9837480cb0c14032455382120ec22a8cadd08ed153e3408b31030914f612082ad170d14ee17b816e89870c642614539860a1a1a298c44d0b65049e17b81268a5f14bc20c8415102114be3a184130e8105c617d817088c7118c23287ae81f30aec07c451f88c6119423087d48a231be42148722887f118c2328700827f0c4c09f428981660a221fdc46b07f5)))) (q (q (ReplayFast.packedGroup 6 0x88409886c502222a02019c0ff0065009e35881b7033e06840cd808300ea23bc52d88ed14c205b435d832302ea0ba435483010d6e116412a8253004e1b0a0b6c1b7010601d40ce81a1066e08ac0dc8a5e80eb020c0ce801103420074053816d12fa01d40ba81b90d7505d60b081b280eb2a6c11586bb064601d20b6c011003a029c0b08083090a12040cf8017091606840cd81b10d7608ac0de897b152607440ec81c5065604ec0b681750d6e094c54241d98022067c00b801d065a046c0b686a7054e1ada0e8c19d03420a54587832d038b1ad41088a750d5506f6008801d014e06c435d819d034206e611c832b052e155c0dc41b186462e8a041c1b70362004400b82b501061a9c0e28a30836306c4008801d014e0acc0de817506121ad415a86b70d76004400b819b010607445218567037e06e20e8c6a7038b01dc35f41bd8022007405382b302c206c424284810916068435d86b5065604ec2c081b98b3a1b2a0d8c2b3002200740db8201044e06c4053816103960a7c0cf81a1047225dc4bd86bb05de0c440f08629157a18840dc82e9065e0cb436581e70d5506e60cd8a9302ea0c24542824f0d6d06c647788ed14be06c411c41b78d62026c36141b386460c1456a41b186460cfc56a41ad8d62025c35441ab854207aa0d4c09b01321e1a0d3c05315da03e2073c241055a09b2070c45701ce03841ad85d90bae19043258399085a0f1a0d2c47301232b0c32c80908327025c01e82c280a3114c07580508323145c28a810682fb155c57d417988ca132423b401980322b120b9c01903a105b600c849c82cf00640de41218032048205bc019016d055600c81a882a7006410140b9803202e20a7c0190371053600c83aa828300640bc40b5803202d209dc0190ab5024600c8090808f0064023412780322e6a091c01907a1047600c8122820f006424640238032008a03ec46d00f9040e25a849281ff03fc525837d149103fe1c58385154901ee00182e505a607ec591807a81c3039c0b6402785fe02740b94009804e002206fc4f511422294205876080ff210c20a874c80331b2400c807e813f0c8c04f40cb864a08c456b40c9864e162a061c1ef08ed027e1558b64811301dc06a407b85ca01ea043c2d3068d0216250813e80ff166c366407b800607f2030c0610b4901d6182834080bb113c02e406f86522eba00cc4710031007e320866080332edc1a9801906aa007c28783b1025a030a031c3350441017e07480fe80bb11dc56e812680af064423b4055863a059a029c54108420f72028c25b17260f22027cb9f0665013619a811c8093090419781b6808b0e045274041864e2e9a01dc301057217b201ac32716e500ce5538aab07022932018c3010b2d00be06f8680805b0c041a3402781d203943bf40098ff61dec073873e800f0c143064005953e29340648a7a80072bb4003800500060024505802700a200ea013c003094a01242c28583033600cc4f382db05c2131c2658a17032626ca004c28f1316001e003800300122612012c59b103d00261d38992800f0014248804909ce12cc0128031004e00d400389c911a627141a6802d009e136c31a8673029e04ec4b08045139e0024319802f00822772022c58107ea205c35e83f7102607142a389de800f009401a8027006212cc002849100921604022804f0c6a014c0038405102e01bc01681dd09e61f7c11b8106800f001424880030092066c02a84db0cd619cc563814f000e280c25683e50b9601fc4d7400789220124016800703ba013450f84ad00ad0136024802d028218cc01785bb009a010448885d5126d01060cd84ad04ce010202ac9e313d227b431982671285014e2c38004809f12cc248804916910116002849100922d2446b8005092213ac0248635000e231421b84ad03ed00d6013803109660014273849100920114336866b0c6a2b1c33e897b00a2015402788d711ca001c01a88c500a6232202ac6690349013e0288635000a1244024804f059226bc4e08007006a23d449f805383ea163a027c00500a2161c02740518b0612b4133805e809f0ea449b4045800a124413a403180c600c201dc587142900c601d84fd088a10ec2a94025804e018c013822309660014248804905ca0b6c01888d709b619ac5638025011226ba012c209004900c60248b350cd619f401384b3000a139c0188505040208240d288d0806301240028b35004e1c2c064866b0cfa12cc273803080830f9449f403184460b9416d850507522ba410481a51241009e0018984800b000c02089f1141e07e447f85231416149c4e6851b1426001446d84f103b2012459a866f0c12078c260892a800b07e447f85231416149c4e680490196001459a851b1425001624a81f911fe00c4024866d0ce618d42de814f00ba0d84013807b03b20ef409b8005009e027c4b4816901ce040c4a54041809216142c1819b06a60a3c02089f9144607e42548527120e0f9424689d3006226e425884cd144e0824022806311bd0116065805116c101061d3808700aa014c020805d145501060248b350cda19cc31a814f00ba0104016803111c20a74485404180ba12540248361008206c40d6847b095a28b401a840112aa286c13085f113d613b409d896c8083012416984350076011402088e112aa05f4485802701ce1df202ac04905ca) (q (ReplayFast.packedGroup 6 0x11dc46e865f0742085421e4061836208dc5c4808b08d6054c0a6816102e20c0c06281cd064a144c0f1839f0196158c05f8b0d07c2132c23d840306c62b8c174806103c903160d882371712054c0628171029a0a7c2268405029604e20f5c59b10dd052e23181e508ee01dc32d865f157a08540a4814b03d6020c08687e883d71eac07487a2838b166c3a940c58362054c14682371712022c0a68171060600540e2852f018a0d940f2807714aa28d45298a57040e1fc41ad87ee83cb166c40b401588d600520e2c1710273166c3a34015802a071412f835706f204e20f1c44104920ba20f0c23d01ca0b1a0d8cbbd02a105162cd889c80b31054074853706b6016409084ef0c961a5c1ca4059882a03a41ad807702421934328863f0ba206c41c98145096e016428084d883bf10640bc41dd8b36225a0edc53f09ca15fa036c3b507f201b453c41d58172041a094c3b5083604a2022c1d503b60dfc02241db955a0e3452541d5954a2aa41c38a4883a71be420a8730827315a41ff4003800604e20e7c419082a22ba0e2c4f901020ff41dc80290a86138c2ba41bd87720ff20dbc3b90a6506d621c83fa803b028c00e41b186b60e420cdc59b0f8d06462cd873c82db16842cd8726803f112c209835b08ee007c1cd401d814a007205ec087017a2eb405e870d032205b44054191904216840cd80bd0e1a06444054155864e2eba07bc0f702b102f605e882081e70a4407940bd8b42021c05e8155035b08d45c44155914a02f457081548337066c45241ab890611ec2a181d2831b0a2459882c2817b021c05e880a82eb10c428640bd8e1a0af40d580bd035a063443888b70f3a21140ba860703390636368818d10ce1e543e58083166205d20d6c70d060608dc5d981ad10e222dc3ce87d311821abc34141ad831a166c45c418d8b361f543cf8873013202cc0c640bd857a0964182806f175e2e2416a8237017a06b443888b71102211445e8537019906b62cd87d510e622e40dc884683570af404688210b36208c29080ae834b02640c6419f839e02da0a9c30302a5067611381cb0361038604c841701c1063655a811482cf11640394087831a021c0b388a50b3a04b44604001861600020cdc04f02a90636043818d02cd064611487f2831b04b40aa417587d21a0c41d4173846e00b20b3c70d010e059c452817302ea2b8443841758ede00ac44082a705e61f4c18980b304520cec3148abd03022b2c0f44173914a16744604167810e059a0b6c22b0fc5059e2d0880a82ab166c2d088a6810f20842cd808681bb166c41140b58a6e0a02043c6d11045004623a8acd0d4203c421980a3010e004416a80dd016904662f085e30b46186408c4153846e0c820a7c1010aee13941378020813f157404f414d846e0eda09dc50b00f900de1988037031504ae115801681230c141938090824f0c9c0088ab682470bc415383e700e504861e58427079902ae0f980aa81a3026c0e5822701a206c2000c0010349047600081c4821300040c840918002024200cc0010031041e0008172820300040b340b78002048205ac001016d021e0008154810300040a940758002053a023c001029900de00080b48067000402340298002049a013c0010245008e000811c80430004083401d8002008a008c431031d0006008819f03361b1c2d086bb00ea0c0c0fe84eb000206ac043401785da0402008c017046a1a8c24484850902122c00e8029046e08d435a86ab02be1ac40e582fd0166088c013891912361ae40db85d307d21aa4182801115aa1b2c19e81e7006e29da00ec6c7025a05b200bc6c70d4612242428481002e0084245803302ea04b43568ae1177a2b2c36f80290dce04d400e86e480671684363401d8166044c538401182c20c140d5400f801e08d400e400f8a2602e4235801100660ed420d821d01020f840078b8c8103087420d855d065629e410f8af9037a0b3c17182e5010102e61da841b08d60ddc2ac408183aa09a409d816709ca15ea019c46b083600cc2ae83b507520fe2019c51308d600cc00e832515a61832019c3b508360f842ac8080803b2eec0a840118182144c0108011033a06d405c821d05960b6416d8325090200440cf80170042066c1da841b08d60ea41d2810906ce2e34224812b08b6069c0c6803303f61a9437781ad003907662ce8732801f0f84281400b801e002c09841d18a16164a08fc55d023d07162108593056a155c283850b02ce15e205cc32b0171053e157814e80830c0402041bd85aa09ca0dcc46506e101261578048806f0c5c01b41b7862e10920a3c2c5028d02ee18b80ba817306d405c41578026055a0a7c32b029d05ce0a6817283670b040f241b185fa0eba0d0c2bb083905060d0814082e30ca411040f9844e05c2029c0f9045e014a0d5c19f0342160419482e882030c4c11d8242814f15140d5401d8336004400e80a714b6009c35d86a90d621ae435b856d05e2113c187823d020209320bac6bb0b3e1b2a0b8c08301662de20b6c59b0d9504060ae86290c5618842e381db02e103fe08583ea80eb01d419480878d96166c363408388ca0a2203ac08700ea0d1c182830117121ac401080110202066c35486b70d4e039454281df150501d60008ad5060a0c04008801700421aa435b808d057a0acc36381010d4e1ae42cd80e50d96) (ReplayFast.packedGroup 6 0x103c230844b08ee1974324881f00ba1ffa032c305064e116c032850d02ae062a03fc02700d601fc2cd880e80ff00d406e851f0b3601fc207844b011101fe18282b31686103c22584770cb62af403f80870136032c07c87f6810f1c0424d871880ff1ecc38a882b0166060a035c027006a02f4230840f0b3603f403581150f0501ae225855080bb14dc1dd4027806a01fc02e815080070c1c0b1832d055e09045cc813d04d615942678003004e01aa02ec14d064e02f40b9859b0f06103c230844b08ee017432e82ff088e1c7203fc0350a3e112c2cd8087081e023403080a1061a0c7443081cd0466144c03f821e8143043c207844b02f1023620780350a3e112c0a9808988ee032c32d8abd0852201a03fc0b1022e11da03dc30d0bcd01ae0cf837a80030cb400040458afa0a6414b84e30bdd00d601a801f0b362eec40d401f806a030401a8ae1003e04e2016c5a10ec5007e01a8ae1019600d4570802d008a00d403d859b0b42026c232806b09e6007c44b407b800a016e2cd85a1106900b601a8235000e11f4192802d08ca166c403878300b61ffa022c16d006a0c9411a802d08fa00d4007804480db166c391406b9776003c45140618b42066a02dc10d063201aa02cc59b0df900d602c8171006a016c2cd886a80b700d40e28059000a166c38c882b013613cc036878b00c2020c1db822300b62192030c0590b3600d40e2806d0f160c1438c80051056026c225846500f6215c18c806080f7112c190822301120312036c035000a20ac27987190136112c34185d90b8e190432e839d10ca10ac20c847680c304340ef80c4806b113402c8171000a166c02c80350ed220fc17e81cb00da1f3c237807b0f321994048888d0082059445a831700c221f203dc59b006a1cb4002883f044e1da45df80970bb2171406a8077115901b6396816500ad00f60e584f3011900d6002859b00b201b401a81910e9a1be4237810101a100d62cd806d00fe00f403d80a10136089c2cd805909e6034402d80b1006a1f22050c1cb00b21bf438087230a720bf423783170572024438e810300c21cc203dc0050fcd00f602c859b00da01fc002816901fa04542ec85ff00f6067417d81cb02ba1c0439184f3064e0c5c01e8195044600b438e407b8b36001438a807b1086038441c407b80b201b4002859b0f660c9c03f883102d203f408a85c70cba175c30785d90c820284063807a814310ac1ce858703520284416407f8cca1eba036c0050b3601b43a681b90df101b62cd800500b211940368193063a052c0d58429021a17840bc8415036a03d439881b900fd06d600280c7063a057c0dc82f50e3906ae39181b91061052e159855d0646001418e814b02060c74232815f00ae05e423b8715021619740e582fd03860a620a5c41b0296042c0ef881683271e1c0dc86fc80db05a407e81150ba62af4144846b0a2201b40c9403d8416027401e419585fa13cc105809d0ba617640ca86210bfe07b2061c15d0bb62efa044c419018602220d4c0b9083616dc18082b90a8200b40ed85b50afe011c01082dd0a4a13a20c9c3230aba0acc5c182cd06020a5c14c81ab0bdd01b620d83230aba0acc5c1857d00da0b3432b829682cb1064456414b8aba0acc14d41058cf606d2081c1cf0eca104c3b6410181621aca07ec1a90dfa027438a40a185ee0782001c2650005023617d819280f7113c23b406b81ca153a02cc5a100b2166c5de886080b3168402c806b089a2ef40cd807b0832077203dc05702d9018e3ad842911090166031805902d9008e011818e80d7166c5de876280c314dc151823d01d210ba02dc4190112112c2e185c50c4a19841ce842b08ed01662d08005177a016c2cd805880b7168402d859b177a218444e8763013601842e185fd033901865de8089112d016e5de80050b3620d202cc4ff10c100362db853f004100160d885cd03622e2c0d88237170a0012004c59b0e2100160b28059036208dc1818009068e0b5c00681b1046e0164181832100d6106c0b8800500b629ec54f80a11531016e2cd805a801302e4235841b076a058422d80fd001204041eb83db00f61a2c31384a3079e0e8c295405b8df21064395405980b22e2c0d84059836208dc5c281b10b160c8c1938bbd000a011621f80450b361be438087310e3a017c39140458b36074a00ac247004100262c281ba800b06c42e681b1000a00242b986768013001420f81b100c208dc046856b0ae20ae40a9841b02e20a3409c845d011604141f181e500b2002403b8163119228f45208a3f14720fbc25a8103147619ac02d8374800b06c40a5808d03620c0c0a5800509ca138c2b4856f020e06dc16a8346800b11ac0d882bd01160c0c0a58171000a02e400a852b074e0d1c14182d703aa07f40f284af0089005627b8081020215d2002c1b1057a022c181814b06420ae416f80150a5e0012006c691001a2e420b2c1b1060618dc0a5c237036103660b280d88197166c3d740bf8b361fda030c1b1046e2e140d8823700c20232035c67b17522e5457a81c100d5020e2cd87b880b31134231852f08ee020c32d8abd00b2015c21487e880b311343d587a300b21ea2041c69b018a015e2328057010501860d88237171205340b08171053e018420d845b017d03162cd8864817f022c2358463089a04e40f2841900ee))) (q (q (ReplayFast.packedGroup 6 0x245cf8150801300140258009006e1c5c006c00500550026025800d0012004600287fc801b003401882bb002200e4168806301f60182031c0051136040c4194039857600443428335012a02bc07a4031800a00340258879025a08fa006c00500c6012c033806b0096018c03382bb01e20f8c00686a1006200e2033c0050e361ef443c82f3088600d2031cba5000a012c031806700d700ac1684067861203c415a82410c46058424380930d41018e00288790b3a2b2c44140618452167400288bb019a212202ec12d03b1012e025815500b704b40a8404b8096015e00287ac8097001402d805700961c5c2c88005066e047442a8499002d016e0258057066e0be402d803514a20014125811d0885016e00280f303b1015e002804b00ae16440258057000a2b2c58c80a710a9015e0258a510096015c17c8035066e092c00280c680af001402b81d90095015e002804b0e5e00141d9846715962c64390854502260dcc30d865507da1024394404b800a01141828b8900de2e0c11180250f5a009c01980050166012c4024053800a2012025c31d02be0be4089823d0a92130c0c485e10bca178c2d186050c32083405d4045800a203201ac2290622128424b4033800a1fd2013c0050e1d00960028824803f108415a811b01ee00ca006c5e705aa2c6415d80e30a9a133c0834005808a05443688035020200140654009971601e2002c04b0012007c1808035056e2d0c00286d101f2009c0068053080e0092004c6d10011012e36880350211011e15386310b622e740324035808a05440238045006a015a023c1ad008e012a02cc0d10b91012e0228150808f011405f8045006a04e402381550095011e0258045006a011c02b404b808a00d40258237171204e2025c04500b2012c02280cb008a06e403540598b361f9a02bc0450271011e0258045057a032434382cd05d6019c0238057008a166c3f3815d0586072c2e98251100d015e02280be8097011400440498396030a022c6d1177a2b2c02440158b26141c0e882b50aae0cbc5cf817d008a139400a4049817a012420685e70b42012a024cae1017a04b42308049089a016423b865b157a090c030404980ae0c5c024405780b60174029c44d00ad0126226804900a501862d0885280bb168438f405b8b421efa02cc5a10f69014e2d087a680a3084c29d404f82ba0222023c59b0f0500f61d98050807710c40bd400587c6001201bc027109d0036125800c806b04dc03f4033806e03b40ac402181e20c240b082410656008407340318d42006c0778134805b013c0a8401f8496007c57080630496007c018859b005900860928074803f018c09c803b0b42008400683e3004e040439c831d0b361d8c02e8035025e1d5c00f85410226178401e8a910b0e2a3c27c84f7006500f62e3874904ee1cd41f486f6806b1d741f180df0e72017408887568043003401381010b421e9c18e840f021e11340bc401f8e72090c3ab400d817a001600680210202009c01e80050da200d400f80470b361c52023c00508ca0a242f085c70b3603f408a8192803f00f43688005003e0adc20f81db0b6e02b418e846502be072c0dc8059013a082c17d85d3157a061c0c280b10216027c036862104f209fc023810514d500f600f82b70cee1b4403c859b0eee1c043d98227007900d60028079003d008601a8021001a009c00286d100f2166c3cc84650e5a063441f4021801a04042cd81710f5d003605e80270202008401a841f001a0184002816d0372016a010c5a1006a107c0a2800d8b6e155409d807d0a0e003401084e50ae9009e01385a1021901260898178804f009c080804900f62e2c041805303d5020e041859b1055020e2cd8083011e1194226871907d2171c32e80c5082611da047c0790b361e2a03cc30100f101ee01d8049804e04042d0859b0f6a21840d3808f10b6217402487b500f6101c05540498216044c0248852811f0aec09d808f00fa141c006408f883e023a088c113015717e4349409382d6024c0554027804e166c36887f6804f1684013405d89be0172086c84b0b361b4442840278e9e009c42c4101825a0404084c59b0ffd02be29f8109015d040609681008207072c113828101f714d407d41018b42166c020880e8007150400140fb869603ec0a040f9857610842a081a10a7a15e42bf824509c6158207ac1990d4103760af810d0232060410382050c2d0216189808481ab116409140d18162051a063cacb088500ce0198b18814309741ad84170c2219140904067865a019a04dc0c10fad02361438882804711bc011408983960652028c53700a1021e0f386150339018e03f812d010e00d40138089011a103c230809b00c62af432d844d08ed018e09f8062813716843e1408d8b422262044c6d100fd021e565807f804e01ae2cd881a804f16840134065854e0bb419d4027804e04b401a806b017a103c013808700fe09dc565812f00ca108c546407f817a103c565812f00ca2a3403f87bb0f7e0a8c544856b163101fe207807e810f01ac01a80bd081e1184013844b1596021c3b986ff0aa21a0a043c06b006a02f4032840f004e01fe22585e7061a05e2035c6d1004d0196088810f0f7d0176120832f0aae164c15781bf0a0e142c0a784230089009e013806b00fe054401a830500822e0c05e80650b36) (ReplayFast.packedGroup 6 0x31422a80010cfe01f40588073013217642e2805a8033006400a8a510035006600f801500a204a400c804100fa009c15a802b012e00c2015c01d0086046c1968459022a174c301802b0b3a01d404f8059009100ae08a85c70c5617642ff8459003a02ac037806b00ce0cec0d98048803f007c00ac027002a003c23e4015808a2944004c063004e2ef400480430136108c030808b149900265de8009084601ec5de800908460064032807d025a014403180bd1596011c00a803d005602ba00ac0e70176005c0764009825a01440318bbd017a002401d8019002a01f403280470056005c01e80ec805704b40288bbd017a009c01585e10b8e0132023c7ab007a033201dc12d00a22ef405e8027013600843d580cd08a214dc1dd80e9008e1942004cacb00c62ef405e812d0da202bc07380cb01e6119c01d800900be031a031cbbd017a009c096840500c601fc3d580ef0032010c00a807d01da014412180bb0bc2005c2e380e707d22e2c04e406380c602040804005825e001415f8a888027004c22f4087810e01f2044c0611489021e072802c810b0204030814880f7004c5c44079802611f2025c0430136018403c807b00a2012a03dc043011501e6021810e80e301c40194043975a043402180448057033412180f88033002405e4013804e003e11b8019015a01ec23f808500260254193845509e606742fd86010ca6190c1ce839b085610b4293852914de11cc007802b00f2063c07f80bc810b1b4400c807b046e004c03e809500ae009422b86af177d0066009807b046e006404a86d1010e0092041cbbd017900ae1c4802a81031044015407f881200aa03cc37f0055011e176804680ef0cdc01c406d862e0372032c45108b2020a031c4170055018603b802a80b70eb4015403f815200fa025c2bf148d0086010804395c22942010c337021a012c15382ed062601940428629017a2af45de805b00d60084021405b8626019431785c50c522af405981e700c601dc069404b866e003403f803700960bcc059800d062600d419d80bd0c522ef455e80430155012e00682a501f22b2c0254051801a009a020c041015e0bc4044404185da0bdc049403b819602bc04984bd01cd00be0728097150a0a1452f402d801a0042007c00f0053002c02d401d803a01d418f806e803b0c54188806a801f1994016817f003a010417c815d00a608f4017809b004e059c2e98081005a05c4036831b0c42072401d80f1083602e4151853101ca01440d1846f001e018403c80770396050c053810b060608dc01481fc81030104017809b00a6009c151802d064e00ac04c81670bb2171403b80cf03ae050a01dc02f0136009c01d80fb01ee038407a403b805e010404d8537047a0a8c0e3808d0076023a020c041002100b60138041005e0304332802d011202fc01b80f9015e01fc17f8311054a0cec31585c70b5a030a016c02f013601f4013812d05f21994060804102ce171c31580450b3a00b4114806a80ff00dc11480ae80e3089c04a405d8b3a01aa020c041001a0174081404d85e216b40b780c301d603c2018c031013d00b6084802d067500be026821714a200ba034c07d013201ea01dc2f90a6e03a4050402f825a065a011c467092e01542f080710b8e00bc0ad401d80fa00660058056802708d4019400b804e002c182860d0065002e0a680950082089c0e5800b08de024403d807f016a0042005c0bd00122e941f88013001601a4182847302ae00640bb400b974a02f40048327060a007400580a50076063a00ec0bd00122e941f88013060a008c06b8019003a00ea011c0230b2901a65d280bd00120c9c182800b152e05d40c74019864e1acc00c818e8047028c19380a5004602f40048ab7024e10c405b8659026201a40f883b680d30c9c182816100d21acc0c780db00320ba421a8ab680d30c9c18284310876036455b401d864e198c00e401b82a604740378103023e038c00d80810abe024c17f80cb008617842e380690189020605885c9019602cc03a81cd065608cc2534029810206f40144005800a07a208bc0050885044e002849e82230014158410f800a083a086c005093104260028508820f00143db4105800a1d42081c0050e49040600288bc81fb001442a40fb800a1e3a07cc00510ed03de002888a81eb001444440f3800a221a078c005116503be002876a81db001444740e7800a2282071c0051149037e00287cc81a300143e040cd800a1ef2065c0050f89031e0028760818b001444d40c3800a21ea05fc0050ea902ee002887e815f001443c40ab800a220a053c0051079027e0028832813b0014420409b800a1d1204ac0050fc9024e0028790811f00143c9408d800a1e5a044c0050f19020e002879a80ff001440e407d800a1e0203dc005103101e6002886880eb001442f406f800a22a2036c005117501ae002887480cf00144244063800a22c2030c00511550176002805c8097001411f4039801206c405e4031800a1b52016c0050b3a0232015c0051029008600280b30b210026004802b0266006e00480c1005a00ac350801b01de0aec004802101e2268434f402b800a00240158bb110f22b8411f402b80122ec40028009008a00ac2ce8031005a00e4570809a80732b84002889302562122016c02d001100c600280450b3a002457087328057)) (q (ReplayFast.packedGroup 4 0x60228151159604b40068117177a000403e8077000900065de80bd00960bcc000800d022e0cec3148abd0006090c31585c70b5a037a001c00901a10006000831306220c3c00181af173e0342000c11300020442003c057000e004c5c48027001e004a003c027000e004400a800f047100560138007002201c404580148023001c01980090022009200ac089013500460038027013601442348019021a004417c801502a6014a00ac23d054601b2003c0270136001c043805100c2022c51b803f00d228c2003c00700270544004cae1003e009c006800900260cdc189801b00fa2b2c02080150136009c5de8421017a005c011829f0069005e01b801701f9006e0098337004e00e400d80b30039006e00983370072009c00d809a8027009c010801300ea00e405980c70037018406985c1157a006a010c6d100fa009c03a80b3034a031200ec01d0209007e01386d10219007601080748037060c041401980c20152001c10701fa000656580790002000c06080190062089402e4019804e000c00c809b01820074014801580fa035401640038052000c02880ae800701f4000809f018a030400e804f00e900060138003002a04a405e8019013600541968473000201f4043802d031e1a04153810b0bae08540424003802a000c00c80c7015e) (ReplayFast.packedGroup 1 0x4e000400380c90006001c0608070800700040078b890006026c006802d00fa0004007802f0129000e000800b000d)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok16194 : (runProg 6 (evenMask 217) (s16194,get4 s16194 0) p16194).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1.H2 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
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
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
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
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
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
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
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
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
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
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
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
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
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
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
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
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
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
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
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
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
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
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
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
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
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
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4273 := (m.poolC true [19, 35] [16] 0 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4313 := (m.poolC true [21, 22] [16] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4315 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4385 := (m.poolC true [22, 37] [16] 0 0 (by decide))
  have Z4387 := (m.poolC true [22, 37] [32] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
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
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6301 := (m.poolC false [15, 23] [12] 0 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 53] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 15, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 15, 57] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  intro h16 h20 h62 h64 h80 h84 h103 h104 h120 h124 h126
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u40 := (R u104 Z2030 104)
  have u102 := (R u120 (R u104 (R u103 Z2059 103) 104) 120)
  have u100 := (R u120 (R u104 (R u103 Z2062 103) 104) 120)
  have u112 := (R u120 (R u104 (R u103 Z2064 103) 104) 120)
  have u72 := (R u120 (R u104 (R u103 Z2066 103) 104) 120)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have u60 := (R u124 Z3052 124)
  have u61 := (R u62 (R u45 (R u29 Z3115 29) 45) 62)
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s16194 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z5352 u20 20) u84 84),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1148,Z6556,Z1148,Z1148⟩,Z2240,Z3533⟩,⟨⟨(R Z167 u20 20),(R Z5638 u112 112),(R Z167 u20 20),(R Z167 u20 20)⟩,⟨Z1380,(R (R Z7173 u16 16) u80 80),Z1380,Z1380⟩,(R u113 Z2510 113),Z3824⟩,⟨⟨Z506,Z6074,Z506,Z506⟩,(R u93 Z1527 93),Z2805,(R Z4783 u72 72)⟩,⟨⟨(R Z745 u16 16),(R (R Z6312 u16 16) u80 80),(R Z745 u16 16),(R Z745 u16 16)⟩,Z1822,(R u109 (R u93 Z3147 93) 109),(R (R (R Z5083 u20 20) u84 84) u112 112)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R (R Z5403 u20 20) u84 84) u112 112),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1199,Z6648,Z1199,Z1199⟩,(R u124 Z2284 124),Z3589⟩,⟨⟨Z270,(R Z5733 u112 112),Z270,Z270⟩,⟨Z1414,(R (R Z7431 u16 16) u80 80),Z1414,Z1414⟩,(R u49 Z2532 49),Z3885⟩,⟨⟨Z550,Z6120,Z550,Z550⟩,(R u29 Z1569 29),(R u120 (R u104 Z2876 104) 120),(R (R Z4844 u72 72) u112 112)⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z6368,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,(R u104 (R u103 Z2004 103) 104),(R u64 (R u62 Z3280 62) 64),(R Z5186 u112 112)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z5489 u112 112),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u93 Z1281 93),Z6762,(R u93 Z1281 93),(R u93 Z1281 93)⟩,(R u109 Z2323 109),Z3672⟩,⟨⟨(R u103 Z346 103),(R Z5856 u112 112),(R u103 Z346 103),(R u103 Z346 103)⟩,(R u29 Z1469 29),(R u49 Z2590 49),(R (R (R Z4276 u20 20) u84 84) u100 100)⟩,⟨⟨Z585,Z6190,Z585,Z585⟩,(R Z1653 u80 80),(R u124 Z2988 124),(R (R (R Z4942 u20 20) u84 84) u100 100)⟩,⟨⟨(R Z984 u84 84),Z6440,(R Z984 u84 84),(R Z984 u84 84)⟩,Z2151,Z3392,(R Z5253 u112 112)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z5541,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1347,(R (R Z6935 u16 16) u80 80),Z1347,Z1347⟩,(R u45 Z2383 45),Z3761⟩,⟨⟨Z460,Z6012,Z460,Z460⟩,(R u93 Z1495 93),(R (R (R Z2654 u20 20) u56 56) u60 60),(R Z4385 u102 102)⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z6248,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,Z1736,Z3051,(R Z5007 u112 112)⟩,⟨⟨Z1111,Z6494,Z1111,Z1111⟩,Z2188,Z3462,(R (R (R Z5318 u20 20) u84 84) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R (R Z5363 u20 20) u84 84) u100 100),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1155,Z6578,Z1155,Z1155⟩,Z2244,Z3547⟩,⟨⟨(R (R Z191 u84 84) u100 100),(R (R Z5667 u100 100) u112 112),(R (R Z191 u84 84) u100 100),(R (R Z191 u84 84) u100 100)⟩,⟨Z1386,(R (R Z7296 u16 16) u80 80),Z1386,Z1386⟩,(R u113 Z2517 113),Z3855⟩,⟨⟨Z511,Z6082,Z511,Z511⟩,(R u93 Z1532 93),(R u120 (R u103 Z2816 103) 120),(R (R (R Z4788 u20 20) u72 72) u84 84)⟩,⟨⟨Z750,(R (R Z6326 u16 16) u80 80),Z750,Z750⟩,Z1832,(R u62 (R Z3183 u61 61) 62),(R Z5110 u112 112)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z5426 u112 112),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1209,Z6664,Z1209,Z1209⟩,(R u45 Z2299 45),Z3614⟩,⟨⟨(R (R Z295 u72 72) u102 102),(R Z5746 u112 112),(R (R Z295 u72 72) u102 102),(R (R Z295 u72 72) u102 102)⟩,⟨(R (R Z1437 u20 20) u60 60),(R (R Z7447 u16 16) u80 80),(R (R Z1437 u20 20) u60 60),(R (R Z1437 u20 20) u60 60)⟩,(R u113 Z2555 113),(R (R Z4126 u20 20) u84 84)⟩,⟨⟨Z557,Z6134,Z557,Z557⟩,(R u93 Z1583 93),(R u120 (R u104 Z2885 104) 120),(R (R (R Z4863 u72 72) u100 100) u112 112)⟩,⟨⟨Z926,Z6386,Z926,Z926⟩,(R u104 (R u103 Z2010 103) 104),Z3320,(R (R (R Z5199 u20 20) u84 84) u102 102)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z5502 u112 112),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1304,(R (R Z6783 u16 16) u80 80),Z1304,Z1304⟩,(R u109 Z2328 109),Z3708⟩,⟨⟨Z359,Z5964,Z359,Z359⟩,(R (R u29 Z1483 29) u61 61),(R u113 Z2604 113),(R (R (R Z4296 u20 20) u84 84) u112 112)⟩,⟨⟨(R Z590 u16 16),Z6198,(R Z590 u16 16),(R Z590 u16 16)⟩,(R (R Z1657 u80 80) u128 128),Z3018,Z4955⟩,⟨⟨Z1042,Z6456,Z1042,Z1042⟩,Z2159,Z3399,(R Z5276 u100 100)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z5554 u102 102) u112 112),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1354,(R (R Z6944 u16 16) u80 80),Z1354,Z1354⟩,(R u45 Z2398 45),Z3767⟩,⟨⟨Z475,Z6034,Z475,Z475⟩,(R u93 Z1499 93),Z2731,(R Z4534 u112 112)⟩,⟨⟨Z671,Z6260,Z671,Z671⟩,(R Z1762 u100 100),(R u124 Z3087 124),(R Z5028 u102 102)⟩,⟨⟨Z1118,Z6508,Z1118,Z1118⟩,Z2209,Z3488,(R (R Z5328 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R (R Z5375 u20 20) u84 84) u100 100),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1169,Z6586,Z1169,Z1169⟩,Z2251,Z3569⟩,⟨⟨(R u65 Z221 65),(R Z5693 u112 112),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1403,(R (R Z7304 u16 16) u80 80),Z1403,Z1403⟩,(R u49 Z2523 49),Z3873⟩,⟨⟨Z522,Z6092,Z522,Z522⟩,(R u29 Z1555 29),(R u120 Z2822 120),(R (R (R Z4798 u20 20) u72 72) u84 84)⟩,⟨⟨(R Z774 u80 80),(R (R Z6334 u16 16) u80 80),(R Z774 u80 80),(R Z774 u80 80)⟩,(R Z1840 u40 40),(R Z3258 u128 128),(R Z5143 u112 112)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z5453,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1229,(R (R Z6716 u16 16) u80 80),Z1229,Z1229⟩,(R u109 Z2313 109),Z3619⟩,⟨⟨Z300,(R (R Z5782 u100 100) u112 112),Z300,Z300⟩,⟨Z1445,(R (R Z7459 u16 16) u80 80),Z1445,Z1445⟩,Z2575,(R (R Z4254 u20 20) u84 84)⟩,⟨⟨Z562,Z6150,Z562,Z562⟩,(R u93 Z1593 93),(R u113 Z2939 113),(R Z4888 u72 72)⟩,⟨⟨(R Z932 u84 84),Z6414,(R Z932 u84 84),(R Z932 u84 84)⟩,(R u103 Z2029 103),Z3339,(R Z5217 u112 112)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z5520,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1316,(R (R Z6790 u16 16) u80 80),Z1316,Z1316⟩,(R u62 (R u45 Z2335 45) 62),Z3715⟩,⟨⟨(R (R Z377 u16 16) u40 40),Z5980,(R (R Z377 u16 16) u40 40),(R (R Z377 u16 16) u40 40)⟩,(R u93 Z1487 93),(R u113 Z2615 113),Z4314⟩,⟨⟨Z601,Z6210,Z601,Z601⟩,(R u113 (R u65 Z1695 65) 113),(R u124 Z3029 124),(R Z4974 u112 112)⟩,⟨⟨(R u93 Z1077 93),Z6470,(R u93 Z1077 93),(R u93 Z1077 93)⟩,Z2176,Z3439,(R Z5293 u112 112)⟩⟩,⟨⟨⟨Z141,(R Z5572 u112 112),Z141,Z141⟩,⟨Z1358,(R (R Z7053 u16 16) u80 80),Z1358,Z1358⟩,(R u109 (R u103 Z2422 103) 109),Z3797⟩,⟨⟨Z497,Z6046,Z497,Z497⟩,(R u29 Z1503 29),(R u62 Z2752 62),(R Z4676 u112 112)⟩,⟨⟨(R Z695 u16 16),(R (R Z6294 u16 16) u80 80),(R Z695 u16 16),(R Z695 u16 16)⟩,(R Z1788 u39 39),(R u124 Z3094 124),(R Z5050 u112 112)⟩,⟨⟨Z1124,Z6536,Z1124,Z1124⟩,Z2220,Z3496,(R (R Z5333 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R (R (R Z5385 u20 20) u84 84) u102 102) u112 112),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1195,Z6632,Z1195,Z1195⟩,Z2260,Z3575⟩,⟨⟨Z262,(R Z5719 u102 102),Z262,Z262⟩,⟨Z1409,(R (R Z7416 u16 16) u80 80),Z1409,Z1409⟩,(R u49 Z2528 49),Z3877⟩,⟨⟨Z543,(R (R Z6110 u16 16) u80 80),Z543,Z543⟩,(R u29 Z1565 29),(R u103 Z2833 103),(R Z4825 u72 72)⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z6354,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,(R Z1946 u40 40),Z3263,(R Z5164 u102 102)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z5472 u100 100),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R (R Z1248 u72 72) u84 84),Z6751,(R (R Z1248 u72 72) u84 84),(R (R Z1248 u72 72) u84 84)⟩,(R u109 Z2318 109),Z3642⟩,⟨⟨(R u103 Z342 103),(R Z5806 u102 102),(R u103 Z342 103),(R u103 Z342 103)⟩,(R u124 Z1452 124),(R u49 Z2579 49),(R (R Z4266 u20 20) u84 84)⟩,⟨⟨Z567,Z6170,Z567,Z567⟩,(R u64 Z1624 64),(R u124 Z2975 124),Z4926⟩,⟨⟨(R Z960 u20 20),Z6428,(R Z960 u20 20),(R Z960 u20 20)⟩,(R u109 Z2121 109),Z3357,Z5234⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z5533 u102 102),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1327,Z6894,Z1327,Z1327⟩,(R u62 (R u45 Z2339 45) 62),Z3756⟩,⟨⟨(R u65 Z440 65),Z5994,(R u65 Z440 65),(R u65 Z440 65)⟩,(R u93 Z1491 93),(R (R (R Z2650 u20 20) u56 56) u60 60),(R Z4334 u102 102)⟩,⟨⟨(R Z614 u80 80),Z6224,(R Z614 u80 80),(R Z614 u80 80)⟩,Z1712,(R u124 Z3033 124),(R Z4997 u112 112)⟩,⟨⟨Z1095,Z6478,Z1095,Z1095⟩,Z2184,Z3455,(R (R Z5313 u20 20) u84 84)⟩⟩,⟨⟨⟨(R Z162 u20 20),(R Z5603 u112 112),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z1363,(R (R Z7073 u16 16) u80 80),Z1363,Z1363⟩,(R u49 Z2505 49),Z3811⟩,⟨⟨Z501,Z6058,Z501,Z501⟩,(R u62 (R u29 Z1507 29) 62),(R u120 Z2773 120),(R Z4750 u72 72)⟩,⟨⟨(R Z720 u80 80),(R (R Z6302 u16 16) u80 80),(R Z720 u80 80),(R Z720 u80 80)⟩,(R u103 Z1809 103),(R (R u124 Z3101 124) u128 128),(R (R Z5073 u20 20) u84 84)⟩,⟨⟨Z1140,Z6548,Z1140,Z1140⟩,Z2236,Z3506,(R (R (R Z5342 u20 20) u84 84) u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R (R Z5353 u20 20) u84 84) u100 100),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1149,Z6560,Z1149,Z1149⟩,Z2241,Z3536⟩,⟨⟨(R (R Z188 u72 72) u84 84),(R Z5646 u112 112),(R (R Z188 u72 72) u84 84),(R (R Z188 u72 72) u84 84)⟩,⟨Z1381,(R (R Z7188 u16 16) u80 80),Z1381,Z1381⟩,(R u113 Z2512 113),Z3825⟩,⟨⟨Z507,Z6076,Z507,Z507⟩,(R u93 Z1528 93),(R (R Z2808 u39 39) u56 56),(R (R (R Z4784 u20 20) u72 72) u84 84)⟩,⟨⟨(R Z746 u16 16),(R (R Z6314 u16 16) u80 80),(R Z746 u16 16),(R Z746 u16 16)⟩,Z1826,(R u109 (R u93 Z3150 93) 109),(R (R Z5087 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z5407 u20 20) u84 84),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1201,Z6656,Z1201,Z1201⟩,(R (R Z2290 u100 100) u112 112),Z3591⟩,⟨⟨Z281,Z5737,Z281,Z281⟩,⟨Z1416,(R (R Z7440 u16 16) u80 80),Z1416,Z1416⟩,(R u113 Z2551 113),(R (R (R Z3986 u20 20) u72 72) u84 84)⟩,⟨⟨Z551,Z6122,Z551,Z551⟩,(R u93 Z1580 93),(R u120 (R u104 Z2878 104) 120),(R Z4848 u72 72)⟩,⟨⟨Z883,Z6374,Z883,Z883⟩,(R u104 (R u103 Z2006 103) 104),Z3317,(R (R Z5195 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z5493,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u93 Z1286 93),(R (R Z6779 u16 16) u80 80),(R u93 Z1286 93),(R u93 Z1286 93)⟩,(R u109 Z2324 109),Z3675⟩,⟨⟨(R Z347 u72 72),Z5954,(R Z347 u72 72),(R Z347 u72 72)⟩,(R u29 Z1470 29),(R u49 Z2591 49),(R (R (R Z4278 u20 20) u84 84) u102 102)⟩,⟨⟨(R Z586 u16 16),Z6192,(R Z586 u16 16),(R Z586 u16 16)⟩,(R Z1654 u128 128),(R Z2997 u126 126),(R (R Z4945 u20 20) u84 84)⟩,⟨⟨(R Z985 u84 84),Z6444,(R Z985 u84 84),(R Z985 u84 84)⟩,Z2152,Z3393,(R Z5259 u102 102)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z5546 u100 100) u112 112),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1348,(R (R Z6941 u16 16) u80 80),Z1348,Z1348⟩,(R u45 Z2385 45),Z3763⟩,⟨⟨Z465,Z6014,Z465,Z465⟩,(R u93 Z1496 93),(R u124 (R u120 Z2659 120) 124),(R Z4387 u102 102)⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z6254,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,(R (R Z1759 u100 100) u102 102),(R u124 Z3080 124),Z5011⟩,⟨⟨Z1114,Z6496,Z1114,Z1114⟩,Z2189,Z3463,(R (R Z5321 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z5367 u20 20) u84 84),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1158,Z6580,Z1158,Z1158⟩,Z2246,Z3550⟩,⟨⟨(R (R (R Z192 u72 72) u84 84) u100 100),(R (R Z5675 u102 102) u112 112),(R (R (R Z192 u72 72) u84 84) u100 100),(R (R (R Z192 u72 72) u84 84) u100 100)⟩,⟨Z1394,(R (R Z7298 u16 16) u80 80),Z1394,Z1394⟩,(R u113 Z2519 113),Z3861⟩,⟨⟨Z512,Z6084,Z512,Z512⟩,(R u93 Z1534 93),(R u120 Z2818 120),(R (R (R (R Z4789 u20 20) u72 72) u84 84) u100 100)⟩,⟨⟨(R Z771 u80 80),(R (R Z6328 u16 16) u80 80),(R Z771 u80 80),(R Z771 u80 80)⟩,Z1833,Z3211,Z5114⟩⟩,⟨⟨⟨(R u1 Z38 1),Z5430,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1215,Z6676,Z1215,Z1215⟩,(R u45 Z2303 45),Z3615⟩,⟨⟨(R (R Z296 u72 72) u102 102),(R (R (R Z5756 u100 100) u102 102) u112 112),(R (R Z296 u72 72) u102 102),(R (R Z296 u72 72) u102 102)⟩,⟨Z1440,(R (R Z7454 u16 16) u80 80),Z1440,Z1440⟩,(R u113 Z2556 113),(R (R Z4190 u20 20) u84 84)⟩,⟨⟨Z559,Z6136,Z559,Z559⟩,(R u93 Z1590 93),(R (R u120 Z2888 120) u128 128),(R (R Z4867 u72 72) u100 100)⟩,⟨⟨Z927,Z6402,Z927,Z927⟩,(R u104 (R u103 Z2012 103) 104),Z3328,(R (R Z5201 u20 20) u84 84)⟩⟩,⟨⟨⟨Z88,Z5510,Z88,Z88⟩,⟨Z1307,(R (R Z6784 u16 16) u80 80),Z1307,Z1307⟩,(R u45 Z2331 45),Z3710⟩,⟨⟨Z365,(R (R Z5970 u16 16) u80 80),Z365,Z365⟩,(R u93 Z1484 93),(R u113 Z2605 113),(R (R Z4310 u20 20) u84 84)⟩,⟨⟨(R Z591 u16 16),Z6200,(R Z591 u16 16),(R Z591 u16 16)⟩,(R (R Z1658 u80 80) u128 128),(R Z3023 u60 60),(R Z4961 u112 112)⟩,⟨⟨(R u29 Z1044 29),Z6458,(R u29 Z1044 29),(R u29 Z1044 29)⟩,Z2160,Z3422,(R Z5279 u102 102)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z5558 u102 102),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1355,Z6960,Z1355,Z1355⟩,(R u109 (R u103 Z2419 103) 109),Z3793⟩,⟨⟨Z478,Z6038,Z478,Z478⟩,Z1500,Z2734,(R Z4535 u112 112)⟩,⟨⟨(R Z692 u16 16),Z6268,(R Z692 u16 16),(R Z692 u16 16)⟩,(R Z1763 u102 102),(R u124 Z3088 124),(R Z5037 u112 112)⟩,⟨⟨Z1119,Z6516,Z1119,Z1119⟩,Z2211,Z3489,(R (R Z5329 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R (R Z5376 u20 20) u84 84) u100 100),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1172,Z6588,Z1172,Z1172⟩,Z2253,Z3570⟩,⟨⟨(R u65 Z226 65),(R Z5701 u112 112),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1406,(R (R Z7399 u16 16) u80 80),Z1406,Z1406⟩,(R u49 Z2524 49),Z3874⟩,⟨⟨Z531,Z6094,Z531,Z531⟩,(R u29 Z1556 29),(R u120 (R u103 Z2823 103) 120),(R (R Z4804 u72 72) u102 102)⟩,⟨⟨Z776,(R (R Z6336 u16 16) u80 80),Z776,Z776⟩,(R Z1844 u40 40),(R Z3259 u128 128),(R (R Z5152 u100 100) u112 112)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z5459 u112 112),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u120 Z1231 120),Z6724,(R u120 Z1231 120),(R u120 Z1231 120)⟩,(R u109 Z2314 109),Z3620⟩,⟨⟨Z308,(R (R Z5797 u102 102) u112 112),Z308,Z308⟩,(R u124 Z1446 124),(R u49 Z2576 49),(R (R Z4256 u20 20) u84 84)⟩,⟨⟨Z563,Z6154,Z563,Z563⟩,(R u93 Z1594 93),Z2942,(R (R Z4897 u72 72) u112 112)⟩,⟨⟨(R Z933 u84 84),Z6416,(R Z933 u84 84),(R Z933 u84 84)⟩,(R u45 Z2084 45),Z3351,Z5221⟩⟩,⟨⟨⟨(R u1 Z92 1),Z5521,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1321,Z6811,Z1321,Z1321⟩,(R u45 Z2336 45),Z3716⟩,⟨⟨(R (R Z378 u16 16) u40 40),Z5984,(R (R Z378 u16 16) u40 40),(R (R Z378 u16 16) u40 40)⟩,(R u93 Z1488 93),(R u113 Z2616 113),Z4315⟩,⟨⟨Z606,Z6212,Z606,Z606⟩,(R u113 (R u65 Z1701 65) 113),(R u124 Z3030 124),Z4978⟩,⟨⟨(R u93 Z1082 93),Z6472,(R u93 Z1082 93),(R u93 Z1082 93)⟩,Z2177,Z3451,(R Z5298 u112 112)⟩⟩,⟨⟨⟨Z146,Z5576,Z146,Z146⟩,⟨Z1359,(R (R Z7069 u16 16) u80 80),Z1359,Z1359⟩,(R u109 (R u103 Z2423 103) 109),Z3799⟩,⟨⟨Z498,Z6050,Z498,Z498⟩,(R u62 (R u29 Z1504 29) 62),(R u62 Z2754 62),(R Z4706 u112 112)⟩,⟨⟨Z696,(R (R Z6298 u16 16) u80 80),Z696,Z696⟩,Z1789,(R u124 Z3098 124),Z5062⟩,⟨⟨Z1127,Z6542,Z1127,Z1127⟩,Z2223,Z3498,(R (R Z5334 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R (R Z5389 u20 20) u84 84) u102 102),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1196,Z6636,Z1196,Z1196⟩,(R u124 Z2271 124),Z3578⟩,⟨⟨Z263,(R (R Z5720 u102 102) u112 112),Z263,Z263⟩,⟨Z1410,(R (R Z7423 u16 16) u80 80),Z1410,Z1410⟩,(R u49 Z2529 49),Z3878⟩,⟨⟨Z544,(R (R Z6112 u16 16) u80 80),Z544,Z544⟩,(R u29 Z1566 29),(R u120 (R u104 Z2869 104) 120),(R (R Z4833 u72 72) u112 112)⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z6358,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,(R Z1947 u40 40),(R u64 (R u62 Z3267 62) 64),(R Z5173 u112 112)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z5475 u102 102),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1254,Z6755,Z1254,Z1254⟩,(R u109 Z2320 109),Z3644⟩,⟨⟨Z343,(R (R Z5810 u102 102) u112 112),Z343,Z343⟩,(R u124 Z1455 124),(R u49 Z2587 49),(R (R Z4270 u20 20) u84 84)⟩,⟨⟨Z573,Z6172,Z573,Z573⟩,(R Z1627 u16 16),(R u124 Z2976 124),(R Z4932 u112 112)⟩,⟨⟨Z979,Z6430,Z979,Z979⟩,(R u109 Z2122 109),Z3359,Z5236⟩⟩,⟨⟨⟨(R u1 Z104 1),Z5535,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1328,(R (R Z6932 u16 16) u80 80),Z1328,Z1328⟩,(R u109 Z2362 109),Z3758⟩,⟨⟨(R u65 Z446 65),Z5996,(R u65 Z446 65),(R u65 Z446 65)⟩,(R u93 Z1492 93),(R (R Z2651 u20 20) u56 56),(R Z4336 u102 102)⟩,⟨⟨(R Z617 u80 80),Z6228,(R Z617 u80 80),(R Z617 u80 80)⟩,Z1723,(R u124 Z3034 124),(R Z5003 u102 102)⟩,⟨⟨Z1101,Z6480,Z1101,Z1101⟩,Z2185,Z3456,(R (R Z5314 u20 20) u84 84)⟩⟩,⟨⟨⟨(R Z164 u20 20),(R (R Z5620 u102 102) u112 112),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z1368,(R (R Z7075 u16 16) u80 80),Z1368,Z1368⟩,(R u113 Z2506 113),Z3813⟩,⟨⟨Z502,Z6062,Z502,Z502⟩,(R u29 Z1508 29),(R (R Z2785 u102 102) u126 126),(R Z4754 u72 72)⟩,⟨⟨(R Z721 u80 80),(R (R Z6304 u16 16) u80 80),(R Z721 u80 80),(R Z721 u80 80)⟩,(R Z1815 u100 100),(R u124 Z3102 124),(R (R Z5075 u20 20) u84 84)⟩,⟨⟨Z1142,Z6550,Z1142,Z1142⟩,Z2237,Z3527,(R (R Z5345 u20 20) u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R (R (R Z5358 u20 20) u84 84) u112 112),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1151,Z6564,Z1151,Z1151⟩,Z2242,Z3540⟩,⟨⟨(R (R Z189 u72 72) u100 100),(R Z5654 u102 102),(R (R Z189 u72 72) u100 100),(R (R Z189 u72 72) u100 100)⟩,⟨Z1382,(R (R Z7190 u16 16) u80 80),Z1382,Z1382⟩,(R u113 Z2514 113),Z3830⟩,⟨⟨Z508,Z6078,Z508,Z508⟩,(R u93 Z1529 93),(R (R Z2810 u39 39) u56 56),(R (R (R Z4785 u20 20) u72 72) u84 84)⟩,⟨⟨(R Z747 u16 16),(R (R Z6316 u16 16) u80 80),(R Z747 u16 16),(R Z747 u16 16)⟩,Z1827,(R u109 (R u93 Z3151 93) 109),(R Z5097 u112 112)⟩⟩,⟨⟨⟨Z35,(R (R (R Z5411 u20 20) u84 84) u112 112),Z35,Z35⟩,⟨Z1203,Z6658,Z1203,Z1203⟩,(R u45 Z2297 45),Z3595⟩,⟨⟨Z290,(R Z5738 u112 112),Z290,Z290⟩,⟨Z1419,(R (R Z7444 u16 16) u80 80),Z1419,Z1419⟩,(R u113 Z2552 113),(R (R Z4010 u72 72) u100 100)⟩,⟨⟨Z555,Z6130,Z555,Z555⟩,(R u93 Z1581 93),(R u120 Z2879 120),(R (R Z4854 u72 72) u112 112)⟩,⟨⟨(R Z906 u20 20),Z6378,(R Z906 u20 20),(R Z906 u20 20)⟩,(R u104 (R u103 Z2007 103) 104),Z3318,(R (R Z5196 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z5494 u112 112),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u93 Z1287 93),(R (R Z6781 u16 16) u80 80),(R u93 Z1287 93),(R u93 Z1287 93)⟩,(R u109 Z2325 109),Z3677⟩,⟨⟨Z354,Z5956,Z354,Z354⟩,(R u29 Z1473 29),(R u113 Z2602 113),(R (R Z4290 u20 20) u84 84)⟩,⟨⟨(R Z587 u16 16),Z6194,(R Z587 u16 16),(R Z587 u16 16)⟩,(R (R Z1655 u80 80) u128 128),Z2999,(R (R (R Z4947 u20 20) u84 84) u112 112)⟩,⟨⟨(R Z986 u84 84),Z6452,(R Z986 u84 84),(R Z986 u84 84)⟩,Z2156,Z3395,(R Z5263 u112 112)⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z5550 u100 100),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1350,(R (R Z6942 u16 16) u80 80),Z1350,Z1350⟩,(R u45 Z2386 45),Z3764⟩,⟨⟨Z471,Z6020,Z471,Z471⟩,(R u93 Z1497 93),(R u124 (R u120 Z2665 120) 124),Z4470⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z6256,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,(R (R Z1760 u100 100) u102 102),(R u124 Z3081 124),(R Z5020 u100 100)⟩,⟨⟨Z1116,Z6498,Z1116,Z1116⟩,Z2197,Z3464,(R (R (R Z5322 u20 20) u84 84) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R (R Z5368 u20 20) u84 84) u112 112),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1161,Z6582,Z1161,Z1161⟩,Z2247,Z3563⟩,⟨⟨(R (R (R Z193 u72 72) u84 84) u100 100),(R Z5679 u102 102),(R (R (R Z193 u72 72) u84 84) u100 100),(R (R (R Z193 u72 72) u84 84) u100 100)⟩,⟨Z1395,(R (R Z7300 u16 16) u80 80),Z1395,Z1395⟩,(R u113 Z2521 113),Z3866⟩,⟨⟨Z518,Z6086,Z518,Z518⟩,Z1553,(R u120 (R u103 Z2819 103) 120),(R (R (R Z4793 u20 20) u72 72) u84 84)⟩,⟨⟨(R Z772 u80 80),(R (R Z6330 u16 16) u80 80),(R Z772 u80 80),(R Z772 u80 80)⟩,Z1834,(R u64 Z3216 64),(R Z5122 u112 112)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z5442,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R (R Z1223 u20 20) u56 56),Z6680,(R (R Z1223 u20 20) u56 56),(R (R Z1223 u20 20) u56 56)⟩,(R u45 Z2306 45),Z3616⟩,⟨⟨(R (R Z297 u72 72) u102 102),(R (R Z5760 u100 100) u102 102),(R (R Z297 u72 72) u102 102),(R (R Z297 u72 72) u102 102)⟩,⟨Z1442,(R (R Z7455 u16 16) u80 80),Z1442,Z1442⟩,(R u113 Z2557 113),Z4210⟩,⟨⟨Z560,Z6142,Z560,Z560⟩,(R u93 Z1591 93),(R u49 Z2895 49),(R (R Z4875 u72 72) u102 102)⟩,⟨⟨(R Z930 u84 84),Z6410,(R Z930 u84 84),(R Z930 u84 84)⟩,(R u104 (R u103 Z2013 103) 104),Z3333,(R (R (R Z5203 u20 20) u84 84) u112 112)⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z5512 u102 102),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1309,(R (R Z6786 u16 16) u80 80),Z1309,Z1309⟩,(R u62 (R u45 Z2332 45) 62),Z3712⟩,⟨⟨(R Z374 u16 16),(R (R Z5972 u16 16) u80 80),(R Z374 u16 16),(R Z374 u16 16)⟩,(R u93 Z1485 93),(R u113 Z2613 113),(R (R Z4312 u20 20) u84 84)⟩,⟨⟨Z593,Z6206,Z593,Z593⟩,(R u49 (R u1 Z1669 1) 49),(R u124 Z3026 124),Z4965⟩,⟨⟨(R u93 Z1070 93),Z6460,(R u93 Z1070 93),(R u93 Z1070 93)⟩,Z2162,Z3433,(R (R Z5280 u102 102) u112 112)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z5567 u112 112),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1356,Z6975,Z1356,Z1356⟩,(R u109 Z2420 109),Z3794⟩,⟨⟨Z489,(R (R Z6042 u16 16) u80 80),Z489,Z489⟩,(R u29 Z1501 29),(R u62 Z2742 62),(R Z4536 u112 112)⟩,⟨⟨(R Z693 u16 16),Z6276,(R Z693 u16 16),(R Z693 u16 16)⟩,Z1765,(R u124 Z3092 124),Z5041⟩,⟨⟨Z1120,Z6524,Z1120,Z1120⟩,Z2212,Z3491,(R (R (R Z5330 u20 20) u84 84) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R (R (R Z5377 u20 20) u84 84) u100 100) u112 112),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1180,Z6592,Z1180,Z1180⟩,Z2255,Z3572⟩,⟨⟨(R u65 Z232 65),(R (R Z5712 u100 100) u112 112),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1407,(R (R Z7412 u16 16) u80 80),Z1407,Z1407⟩,(R u49 Z2525 49),Z3875⟩,⟨⟨Z536,Z6102,Z536,Z536⟩,(R u29 Z1557 29),(R u103 Z2827 103),(R Z4812 u72 72)⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z6344 u16 16) u80 80),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,(R u109 (R u103 Z1911 103) 109),(R Z3260 u128 128),(R Z5159 u102 102)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z5463,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u120 Z1236 120),Z6741,(R u120 Z1236 120),(R u120 Z1236 120)⟩,(R u109 Z2316 109),Z3633⟩,⟨⟨Z340,(R Z5801 u102 102),Z340,Z340⟩,(R u124 Z1449 124),(R u49 Z2577 49),(R (R Z4258 u20 20) u84 84)⟩,⟨⟨Z564,Z6156,Z564,Z564⟩,(R u93 Z1595 93),Z2946,Z4910⟩,⟨⟨Z936,Z6424,Z936,Z936⟩,(R u109 Z2110 109),Z3352,Z5224⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z5527 u112 112),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1322,Z6822,Z1322,Z1322⟩,(R u62 (R u45 Z2337 45) 62),Z3719⟩,⟨⟨(R (R Z379 u16 16) u40 40),Z5990,(R (R Z379 u16 16) u40 40),(R (R Z379 u16 16) u40 40)⟩,(R u93 Z1489 93),(R u113 Z2617 113),Z4316⟩,⟨⟨Z611,Z6216,Z611,Z611⟩,(R u113 (R u65 Z1704 65) 113),(R u124 Z3031 124),(R Z4986 u112 112)⟩,⟨⟨(R u93 Z1083 93),Z6474,(R u93 Z1083 93),(R u93 Z1083 93)⟩,Z2180,Z3452,Z5302⟩⟩,⟨⟨⟨Z148,(R Z5580 u112 112),Z148,Z148⟩,⟨Z1360,(R (R Z7070 u16 16) u80 80),Z1360,Z1360⟩,(R u109 Z2424 109),Z3800⟩,⟨⟨Z499,Z6052,Z499,Z499⟩,(R u29 Z1505 29),(R Z2757 u56 56),(R Z4708 u112 112)⟩,⟨⟨Z714,(R (R Z6300 u16 16) u80 80),Z714,Z714⟩,(R Z1791 u39 39),(R (R u124 Z3099 124) u128 128),(R Z5068 u112 112)⟩,⟨⟨Z1133,Z6544,Z1133,Z1133⟩,Z2224,Z3500,(R (R (R Z5335 u20 20) u84 84) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R (R Z5398 u20 20) u84 84) u112 112),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1197,Z6638,Z1197,Z1197⟩,Z2272,Z3581⟩,⟨⟨Z267,(R Z5724 u102 102),Z267,Z267⟩,⟨Z1411,(R (R Z7425 u16 16) u80 80),Z1411,Z1411⟩,(R u49 Z2530 49),Z3879⟩,⟨⟨Z545,Z6114,Z545,Z545⟩,(R u29 Z1567 29),(R u120 (R u104 Z2872 104) 120),(R Z4837 u72 72)⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z6362,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,(R Z1948 u40 40),(R u64 (R u62 Z3268 62) 64),(R Z5178 u112 112)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z5476 u102 102) u112 112),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u29 Z1255 29),Z6758,(R u29 Z1255 29),(R u29 Z1255 29)⟩,(R u109 Z2321 109),Z3649⟩,⟨⟨(R u103 Z344 103),(R Z5838 u112 112),(R u103 Z344 103),(R u103 Z344 103)⟩,(R u124 Z1458 124),(R u49 Z2588 49),(R (R (R Z4273 u20 20) u84 84) u100 100)⟩,⟨⟨Z575,Z6178,Z575,Z575⟩,Z1637,(R u124 Z2986 124),Z4936⟩,⟨⟨Z980,Z6434,Z980,Z980⟩,Z2136,Z3373,(R Z5242 u112 112)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z5536,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1330,(R (R Z6933 u16 16) u80 80),Z1330,Z1330⟩,(R (R (R Z2381 u102 102) u112 112) u126 126),Z3759⟩,⟨⟨Z455,Z6004,Z455,Z455⟩,(R u93 Z1493 93),(R (R Z2652 u20 20) u60 60),Z4368⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R (R Z6236 u16 16) u80 80),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,Z1733,(R u124 Z3035 124),Z5005⟩,⟨⟨Z1107,Z6484,Z1107,Z1107⟩,Z2186,Z3458,(R (R Z5316 u20 20) u84 84)⟩⟩,⟨⟨⟨(R Z165 u20 20),(R Z5624 u102 102),(R Z165 u20 20),(R Z165 u20 20)⟩,⟨Z1369,(R (R Z7079 u16 16) u80 80),Z1369,Z1369⟩,(R u113 Z2508 113),Z3818⟩,⟨⟨Z503,Z6066,Z503,Z503⟩,(R u62 (R u29 Z1509 29) 62),Z2787,(R Z4767 u72 72)⟩,⟨⟨Z722,(R (R Z6308 u16 16) u80 80),Z722,Z722⟩,Z1820,(R (R u124 Z3103 124) u128 128),(R (R (R Z5078 u20 20) u84 84) u100 100)⟩,⟨⟨Z1143,Z6552,Z1143,Z1143⟩,Z2238,Z3528,(R (R (R Z5347 u20 20) u84 84) u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),(R (R Z5362 u20 20) u84 84),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z1154,Z6576,Z1154,Z1154⟩,Z2243,Z3546⟩,⟨⟨(R (R (R Z190 u72 72) u84 84) u100 100),(R Z5658 u112 112),(R (R (R Z190 u72 72) u84 84) u100 100),(R (R (R Z190 u72 72) u84 84) u100 100)⟩,⟨Z1383,(R (R Z7295 u16 16) u80 80),Z1383,Z1383⟩,(R u113 Z2515 113),Z3854⟩,⟨⟨Z509,Z6080,Z509,Z509⟩,(R u93 Z1531 93),(R u120 Z2815 120),(R (R (R Z4787 u20 20) u72 72) u84 84)⟩,⟨⟨(R Z748 u16 16),(R (R Z6324 u16 16) u80 80),(R Z748 u16 16),(R Z748 u16 16)⟩,Z1828,(R u64 (R u62 Z3169 62) 64),Z5101⟩⟩,⟨⟨⟨(R u1 Z36 1),Z5418,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1204,Z6660,Z1204,Z1204⟩,(R u45 Z2298 45),Z3613⟩,⟨⟨(R Z294 u72 72),Z5742,(R Z294 u72 72),(R Z294 u72 72)⟩,⟨Z1425,(R (R Z7446 u16 16) u80 80),Z1425,Z1425⟩,(R u113 Z2554 113),(R (R Z4058 u20 20) u84 84)⟩,⟨⟨Z556,Z6132,Z556,Z556⟩,(R u93 Z1582 93),(R u120 (R u104 Z2882 104) 120),(R Z4858 u72 72)⟩,⟨⟨(R Z907 u20 20),Z6382,(R Z907 u20 20),(R Z907 u20 20)⟩,(R u104 (R u103 Z2009 103) 104),Z3319,(R (R Z5197 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z5498,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u93 Z1293 93),(R (R Z6782 u16 16) u80 80),(R u93 Z1293 93),(R u93 Z1293 93)⟩,(R u109 Z2326 109),Z3679⟩,⟨⟨Z356,Z5958,Z356,Z356⟩,(R u29 Z1477 29),(R u113 Z2603 113),(R (R (R Z4294 u20 20) u84 84) u112 112)⟩,⟨⟨(R Z588 u16 16),Z6196,(R Z588 u16 16),(R Z588 u16 16)⟩,(R (R Z1656 u80 80) u128 128),Z3011,(R (R Z4951 u20 20) u84 84)⟩,⟨⟨Z988,Z6454,Z988,Z988⟩,Z2158,Z3397,Z5267⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z5553 u102 102),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1353,(R (R Z6943 u16 16) u80 80),Z1353,Z1353⟩,(R u45 Z2395 45),Z3765⟩,⟨⟨Z472,Z6030,Z472,Z472⟩,(R u93 Z1498 93),(R u49 Z2682 49),Z4530⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z6258,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,(R (R Z1761 u100 100) u102 102),(R u124 Z3082 124),(R (R Z5024 u102 102) u112 112)⟩,⟨⟨Z1117,Z6500,Z1117,Z1117⟩,Z2198,Z3465,(R (R Z5326 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z5372 u20 20) u84 84),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1167,Z6584,Z1167,Z1167⟩,Z2249,Z3566⟩,⟨⟨(R u1 Z195 1),(R Z5688 u112 112),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1400,(R (R Z7302 u16 16) u80 80),Z1400,Z1400⟩,Z2522,Z3868⟩,⟨⟨Z519,Z6090,Z519,Z519⟩,(R u29 Z1554 29),(R u120 (R u103 Z2821 103) 120),(R (R (R (R Z4794 u20 20) u72 72) u84 84) u112 112)⟩,⟨⟨(R Z773 u80 80),(R (R Z6332 u16 16) u80 80),(R Z773 u80 80),(R Z773 u80 80)⟩,Z1838,(R Z3237 u61 61),(R Z5133 u112 112)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z5449 u112 112),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R (R Z1224 u20 20) u56 56),Z6690,(R (R Z1224 u20 20) u56 56),(R (R Z1224 u20 20) u56 56)⟩,(R u45 Z2308 45),Z3617⟩,⟨⟨(R (R Z299 u72 72) u102 102),(R Z5773 u100 100),(R (R Z299 u72 72) u102 102),(R (R Z299 u72 72) u102 102)⟩,⟨(R u124 Z1443 124),(R (R Z7457 u16 16) u80 80),(R u124 Z1443 124),(R u124 Z1443 124)⟩,(R u113 Z2558 113),(R Z4236 u112 112)⟩,⟨⟨Z561,Z6146,Z561,Z561⟩,(R u93 Z1592 93),(R u113 Z2933 113),(R (R Z4884 u72 72) u112 112)⟩,⟨⟨(R Z931 u84 84),Z6412,(R Z931 u84 84),(R Z931 u84 84)⟩,(R u103 Z2022 103),Z3337,(R (R Z5207 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z5516 u112 112),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1315,(R (R Z6787 u16 16) u80 80),Z1315,Z1315⟩,(R u45 Z2333 45),Z3713⟩,⟨⟨(R (R Z375 u16 16) u40 40),Z5974,(R (R Z375 u16 16) u40 40),(R (R Z375 u16 16) u40 40)⟩,(R u93 Z1486 93),(R u113 Z2614 113),Z4313⟩,⟨⟨Z600,Z6208,Z600,Z600⟩,(R u49 (R u1 Z1675 1) 49),(R u124 Z3028 124),Z4968⟩,⟨⟨(R u93 Z1076 93),Z6468,(R u93 Z1076 93),(R u93 Z1076 93)⟩,Z2171,Z3434,(R Z5284 u102 102)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z5571,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1357,Z7022,Z1357,Z1357⟩,(R u109 Z2421 109),Z3795⟩,⟨⟨Z492,(R (R Z6044 u16 16) u80 80),Z492,Z492⟩,(R u29 Z1502 29),(R u62 Z2751 62),(R (R Z4570 u100 100) u112 112)⟩,⟨⟨(R Z694 u16 16),Z6284,(R Z694 u16 16),(R Z694 u16 16)⟩,(R Z1786 u39 39),(R u124 Z3093 124),(R Z5042 u112 112)⟩,⟨⟨Z1121,Z6534,Z1121,Z1121⟩,Z2217,Z3495,(R (R (R Z5331 u20 20) u84 84) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R (R Z5381 u20 20) u84 84) u100 100),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1193,Z6596,Z1193,Z1193⟩,Z2257,Z3574⟩,⟨⟨Z261,(R Z5716 u100 100),Z261,Z261⟩,⟨Z1408,(R (R Z7414 u16 16) u80 80),Z1408,Z1408⟩,(R u49 Z2526 49),Z3876⟩,⟨⟨Z539,Z6106,Z539,Z539⟩,(R u29 Z1564 29),(R u103 Z2830 103),(R (R Z4821 u72 72) u112 112)⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z6350,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,Z1943,(R Z3261 u128 128),(R (R Z5160 u102 102) u112 112)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z5468 u100 100) u112 112),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u120 Z1242 120),(R (R Z6749 u16 16) u80 80),(R u120 Z1242 120),(R u120 Z1242 120)⟩,(R u109 Z2317 109),Z3635⟩,⟨⟨(R u103 Z341 103),(R (R Z5802 u102 102) u112 112),(R u103 Z341 103),(R u103 Z341 103)⟩,Z1451,(R u49 Z2578 49),(R (R Z4262 u20 20) u84 84)⟩,⟨⟨Z565,Z6160,Z565,Z565⟩,Z1606,(R u62 Z2965 62),(R Z4916 u112 112)⟩,⟨⟨(R Z959 u20 20),Z6426,(R Z959 u20 20),(R Z959 u20 20)⟩,(R u109 Z2115 109),Z3353,(R Z5230 u112 112)⟩⟩,⟨⟨⟨(R u1 Z102 1),Z5531,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1323,Z6841,Z1323,Z1323⟩,(R u45 Z2338 45),Z3722⟩,⟨⟨(R u65 Z434 65),Z5992,(R u65 Z434 65),(R u65 Z434 65)⟩,(R u93 Z1490 93),(R (R Z2649 u56 56) u60 60),(R Z4332 u100 100)⟩,⟨⟨(R Z612 u80 80),Z6218,(R Z612 u80 80),(R Z612 u80 80)⟩,(R u113 (R u65 Z1705 65) 113),(R u124 Z3032 124),Z4991⟩,⟨⟨Z1091,Z6476,Z1091,Z1091⟩,Z2183,Z3454,(R Z5306 u112 112)⟩⟩,⟨⟨⟨Z159,(R Z5593 u112 112),Z159,Z159⟩,⟨Z1362,(R (R Z7071 u16 16) u80 80),Z1362,Z1362⟩,(R (R Z2457 u16 16) u40 40),Z3810⟩,⟨⟨Z500,Z6054,Z500,Z500⟩,(R u29 Z1506 29),(R u120 Z2764 120),(R Z4740 u72 72)⟩,⟨⟨(R Z718 u80 80),(R (R Z6301 u16 16) u80 80),(R Z718 u80 80),(R Z718 u80 80)⟩,(R u103 Z1808 103),(R (R u124 Z3100 124) u128 128),Z5072⟩,⟨⟨Z1135,Z6546,Z1135,Z1135⟩,Z2235,Z3505,(R (R Z5339 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R Z5402 u20 20) u84 84),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1198,Z6644,Z1198,Z1198⟩,(R u124 Z2278 124),Z3585⟩,⟨⟨Z268,Z5732,Z268,Z268⟩,⟨Z1413,(R (R Z7427 u16 16) u80 80),Z1413,Z1413⟩,(R u49 Z2531 49),Z3881⟩,⟨⟨Z548,Z6118,Z548,Z548⟩,(R u29 Z1568 29),(R u120 Z2873 120),(R Z4838 u72 72)⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z6366,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,(R Z1950 u40 40),(R u64 Z3274 64),Z5182⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z5480 u102 102),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u29 Z1267 29),Z6761,(R u29 Z1267 29),(R u29 Z1267 29)⟩,(R u109 Z2322 109),Z3656⟩,⟨⟨(R u103 Z345 103),(R Z5846 u112 112),(R u103 Z345 103),(R u103 Z345 103)⟩,(R Z1460 u84 84),(R u49 Z2589 49),(R (R (R Z4274 u20 20) u84 84) u100 100)⟩,⟨⟨Z579,Z6184,Z579,Z579⟩,Z1643,(R u124 Z2987 124),(R (R Z4939 u20 20) u84 84)⟩,⟨⟨(R Z983 u84 84),Z6436,(R Z983 u84 84),(R Z983 u84 84)⟩,Z2150,Z3375,Z5247⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z5537 u112 112),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1341,(R (R Z6934 u16 16) u80 80),Z1341,Z1341⟩,Z2382,Z3760⟩,⟨⟨Z459,Z6008,Z459,Z459⟩,(R u93 Z1494 93),(R (R (R Z2653 u20 20) u56 56) u60 60),Z4378⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z6238,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,Z1735,Z3044,Z5006⟩,⟨⟨Z1108,Z6488,Z1108,Z1108⟩,Z2187,Z3460,(R (R (R Z5317 u20 20) u84 84) u100 100)⟩⟩,⟨⟨⟨(R Z166 u20 20),(R Z5633 u112 112),(R Z166 u20 20),(R Z166 u20 20)⟩,⟨Z1374,Z7111,Z1374,Z1374⟩,(R u113 Z2509 113),Z3823⟩,⟨⟨Z504,Z6068,Z504,Z504⟩,(R u62 (R u29 Z1510 29) 62),Z2802,(R Z4773 u72 72)⟩,⟨⟨Z724,(R (R Z6310 u16 16) u80 80),Z724,Z724⟩,Z1821,(R (R u124 Z3104 124) u128 128),(R (R Z5081 u20 20) u84 84)⟩,⟨⟨Z1145,Z6554,Z1145,Z1145⟩,Z2239,Z3531,(R (R Z5351 u20 20) u84 84)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p16194 ok16194)
