import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1_H2_R1_H3_R1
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
private def s41305 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 14093884496544365527102) (lf 8707745985290935238668) (lf 57349)) (node (lf 51129505521677) (lf 878294296783290396) (lf 1044936275599753272) (lf 51129505521677)) (node (lf 8389107757) (lf 819750799894036526) (lf 8389107757) (lf 8389107757)) (node (lf 2056403) (lf 1130511267736879112) (lf 2056403) (lf 2056403))) (node (node (lf 13356032135) (lf 3244321) (lf 9076626827968315326484) (lf 13356032135)) (node (lf 57727112241189) (lf 954858784151855150) (lf 1153051260938453072) (lf 57727112241189)) (node (lf 57729796874311) (lf 9371729701549977747484) (lf 57729796874311) (lf 57729796874311)) (node (lf 1925351) (lf 114357464334368) (lf 1925351) (lf 1925351))) (node (node (lf 112711552835717) (lf 3178841) (lf 1071964470836232224) (lf 112711552835717)) (node (lf 3154468903) (lf 1135024762163740739) (lf 3154468903) (lf 3154468903)) (node (lf 8707800064226900869260) (lf 7822203208151649861676) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 15906726059) (lf 1130531063778312272) (lf 15906726059) (lf 15906726059))) (node (node (lf 29139004465157) (lf 734172510832263184) (lf 1153035864822644772) (lf 29139004465157)) (node (lf 31339772796967) (lf 6715425569931664982032) (lf 31339772796967) (lf 31339772796967)) (node (lf 102762089264516544363790356) (lf 9298113871936450363438) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 16443662549) (lf 8781397851398063046664) (lf 16443662549) (lf 16443662549)))) (node (node (node (lf 1204363) (lf 2105569) (lf 1153052355886694412) (lf 1204363)) (node (lf 1818774) (lf 1008913529384468508) (lf 8781541999571487998020) (lf 1818774)) (node (lf 1540280) (lf 900819991233364022) (lf 1540280) (lf 1540280)) (node (lf 16980386013) (lf 1130534357749841932) (lf 16980386013) (lf 16980386013))) (node (node (lf 110510650499205) (lf 3244337) (lf 8781388851895389683734) (lf 110510650499205)) (node (lf 57728185999369) (lf 1135014320561684532) (lf 9076897092324469669996) (lf 57728185999369)) (node (lf 128106595147973) (lf 7896125283639350624284) (lf 128106595147973) (lf 128106595147973)) (node (lf 7315693637) (lf 1130534359360454692) (lf 7315693637) (lf 7315693637))) (node (node (lf 96216999387271) (lf 3473761) (lf 140751447654432) (lf 96216999387271)) (node (lf 130853629116558) (lf 810731505474502672) (lf 130853629116558) (lf 130853629116558)) (node (lf 12322920481182422974478) (lf 7896026213243641315372) (lf 12322920481182422974478) (lf 12322920481182422974478)) (node (lf 1067481769849749676) (lf 1130537662458789992) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 99516339626117) (lf 918841536031588368) (lf 828753596807315494) (lf 99516339626117)) (node (lf 100617327796375) (lf 9298059812248247402512) (lf 100617327796375) (lf 100617327796375)) (node (lf 1761367) (lf 9371900851529957670964) (lf 1761367) (lf 1761367)) (node (lf 13798732086116386390070) (lf 8781532959386884407304) (lf 13798732086116386390070) (lf 13798732086116386390070)))) (node (node (node (lf 4630814725) (lf 3178761) (lf 9002839848374808018958) (lf 4630814725)) (node (lf 55528894308389) (lf 900827139132686376) (lf 140750642413636) (lf 55528894308389)) (node (lf 55531042086981) (lf 1008922874964869204) (lf 55531042086981) (lf 55531042086981)) (node (lf 15101321431) (lf 1130485979774369812) (lf 15101321431) (lf 15101321431))) (node (node (lf 9597722763) (lf 3178821) (lf 747687700647411744) (lf 9597722763)) (node (lf 1044936279962452104) (lf 918844288233209928) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 630859) (lf 9297933724652820332584) (lf 630859) (lf 630859)) (node (lf 7449944167) (lf 1130512370469748792) (lf 7449944167) (lf 7449944167))) (node (node (lf 44531361882121) (lf 3195253) (lf 7305658340891777351716) (lf 44531361882121)) (node (lf 12148170899) (lf 7895909104260166680592) (lf 12148170899) (lf 12148170899)) (node (lf 53331750395921) (lf 8265096202707324796972) (lf 53331750395921) (lf 53331750395921)) (node (lf 131407344877742) (lf 7674476113383164837896) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 1252047979033059334) (lf 107212853936156) (lf 9076689888258703278118) (lf 1252047979033059334)) (node (lf 12416639145) (lf 783712107270357020) (lf 12416639145) (lf 12416639145)) (node (lf 135804653068487) (lf 9372080996614564446262) (lf 135804653068487) (lf 135804653068487)) (node (lf 16577896633) (lf 140746615881736) (lf 16577896633) (lf 16577896633)))) (node (node (node (lf 4764803079) (lf 3490067) (lf 6125057704176870785044) (lf 4764803079)) (node (lf 88858040197222780681601030) (lf 918841537910636588) (lf 1107994367903858758) (lf 88858040197222780681601030)) (node (lf 5839069255) (lf 6715389547731715719196) (lf 5839069255) (lf 5839069255)) (node (lf 123709958095056) (lf 1130504671606538262) (lf 123709958095056) (lf 123709958095056))) (node (node (lf 81000834017453136398098442) (lf 3457357) (lf 1107976775717404704) (lf 81000834017453136398098442)) (node (lf 59926403915789) (lf 1008918473160097859) (lf 59926403915789) (lf 59926403915789)) (node (lf 100344237589254090412032012) (lf 9298059825442386935848) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 16577781959) (lf 1130534361507938372) (lf 16577781959) (lf 16577781959))) (node (node (lf 114358941237384) (lf 3441021) (lf 9076626836764408348708) (lf 114358941237384)) (node (lf 103916265447589) (lf 7379472327789397770256) (lf 103916265447589) (lf 103916265447589)) (node (lf 5704933395) (lf 7822239238048180518958) (lf 5704933395) (lf 5704933395)) (node (lf 16577896691) (lf 1071931485487104008) (lf 16577896691) (lf 16577896691))) (node (node (lf 84122774184073) (lf 112160387203139) (lf 9076897053841562697766) (lf 84122774184073)) (node (lf 499739) (lf 954855490180513832) (lf 499739) (lf 499739)) (node (lf 1549291054346960968) (lf 9371954907919625748556) (lf 1549291054346960968) (lf 1549291054346960968)) (node (lf 2089211) (lf 140746883858444) (lf 2089211) (lf 2089211))))) (node (node (node (node (lf 548871) (lf 140204310388959) (lf 8707800028486463782924) (lf 548871)) (node (lf 85837127663781805736280076) (lf 878300893853155356) (lf 1107986671322464312) (lf 85837127663781805736280076)) (node (lf 1548445) (lf 963865987970154542) (lf 1548445) (lf 1548445)) (node (lf 6510321749) (lf 1130531058946473992) (lf 6510321749) (lf 6510321749))) (node (node (lf 9740205138888510980100) (lf 3227941) (lf 8707754996888236507156) (lf 9740205138888510980100)) (node (lf 31338833174537) (lf 1135002774548742190) (lf 1071984262045827160) (lf 31338833174537)) (node (lf 57729259986953) (lf 7896017197248293535772) (lf 57729259986953) (lf 57729259986953)) (node (lf 1990891) (lf 138004682096672) (lf 1990891) (lf 1990891))) (node (node (lf 7527046280383705464964) (lf 3293529) (lf 936857579513495584) (lf 7527046280383705464964)) (node (lf 7449468967) (lf 1135030262339436640) (lf 7449468967) (lf 7449468967)) (node (lf 5436432455) (lf 9371729710346070769708) (lf 5436432455) (lf 5436432455)) (node (lf 8389501035) (lf 1130537660848177232) (lf 8389501035) (lf 8389501035))) (node (node (lf 10182981059645083369476) (lf 774708755769425936) (lf 1098968476817227812) (lf 10182981059645083369476)) (node (lf 65424767508503) (lf 9297969740255699828752) (lf 65424767508503) (lf 65424767508503)) (node (lf 102762974726248130400518164) (lf 9298167915131978907694) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 16980549845) (lf 7305739390291907379208) (lf 16980549845) (lf 16980549845)))) (node (node (node (lf 1597587) (lf 3219847) (lf 1107963581577822222) (lf 1597587)) (node (lf 158331889221648) (lf 1144000075715338268) (lf 936856480538820676) (lf 158331889221648)) (node (lf 2097336) (lf 1008906382290452534) (lf 2097336) (lf 2097336)) (node (lf 14832803997) (lf 140754333827084) (lf 14832803997) (lf 14832803997))) (node (node (lf 110511187435657) (lf 3178809) (lf 9076545764274534137878) (lf 110511187435657)) (node (lf 101716168335497) (lf 900827140072210486) (lf 1153056760509939822) (lf 101716168335497)) (node (lf 128106595147913) (lf 7896161312436369653788) (lf 128106595147913) (lf 128106595147913)) (node (lf 6778560549) (lf 1130504672680280102) (lf 6778560549) (lf 6778560549))) (node (node (lf 783705509597364358) (lf 3195235) (lf 135247849783328) (lf 783705509597364358)) (node (lf 385069) (lf 954846693550620688) (lf 385069) (lf 385069)) (node (lf 1712209) (lf 7527172396562072010796) (lf 1712209) (lf 1712209)) (node (lf 1957999) (lf 1130537662727225452) (lf 1957999) (lf 1957999))) (node (node (lf 7822122132367603810436) (lf 963877532305375248) (lf 9002839861568947552294) (lf 7822122132367603810436)) (node (lf 1107986675685277846) (lf 9298077826646756917264) (lf 1107986675685277846) (lf 1107986675685277846)) (node (lf 65426915254343) (lf 9371954894725486215220) (lf 65426915254343) (lf 65426915254343)) (node (lf 17114783987) (lf 891787498916200456) (lf 17114783987) (lf 17114783987)))) (node (node (node (lf 13221568645) (lf 3293449) (lf 8560181040999756775438) (lf 13221568645)) (node (lf 88255274414891845003001860) (lf 954870334661230632) (lf 9076897070334237114436) (lf 88255274414891845003001860)) (node (lf 97926681079912863791333380) (lf 1135024764043100246) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1827031) (lf 1130511268542185492) (lf 1827031) (lf 1827031))) (node (node (lf 13624270987) (lf 3293509) (lf 936838887815544864) (lf 13624270987)) (node (lf 11611234443) (lf 963880277192015939) (lf 11611234443) (lf 11611234443)) (node (lf 15772262603) (lf 8264925063722461151272) (lf 15772262603) (lf 15772262603)) (node (lf 7449927751) (lf 1130533261190987832) (lf 7449927751) (lf 7449927751))) (node (node (lf 2214731785) (lf 3162487) (lf 8707610890496253411364) (lf 2214731785)) (node (lf 1482805) (lf 6346436645261274316816) (lf 1482805) (lf 1482805)) (node (lf 5436416017) (lf 9371909854331165917228) (lf 5436416017) (lf 5436416017)) (node (lf 7449976937) (lf 6124985639985762959368) (lf 7449976937) (lf 7449976937))) (node (node (lf 118207768879251) (lf 94568201084972) (lf 1044926379995103270) (lf 118207768879251)) (node (lf 12416639145) (lf 918820096091717660) (lf 12416639145) (lf 12416639145)) (node (lf 999917328870719638) (lf 9371900862525073948744) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 17248985321) (lf 9076861008551869251592) (lf 17248985321) (lf 17248985321)))) (node (node (node (lf 2617434119) (lf 3277077) (lf 8707601874500905631764) (lf 2617434119)) (node (lf 88859811120685952352403462) (lf 963864884029186092) (lf 1153052359779008582) (lf 88859811120685952352403462)) (node (lf 127008023060679) (lf 7895981168451274506268) (lf 127008023060679) (lf 127008023060679)) (node (lf 140752589652176) (lf 1130531059885998102) (lf 140752589652176) (lf 140752589652176))) (node (node (lf 112709673787531) (lf 3440975) (lf 936849882931986464) (lf 112709673787531)) (node (lf 130303739125901) (lf 1144026463994478659) (lf 130303739125901) (lf 130303739125901)) (node (lf 100344827939109294114897932) (lf 8265060171711282511912) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 1908841) (lf 1130517868967493702) (lf 1908841) (lf 1908841))) (node (node (lf 3422740499) (lf 3359103) (lf 8781532974780047196196) (lf 3422740499)) (node (lf 134702591025301) (lf 8264916043329066860560) (lf 134702591025301) (lf 134702591025301)) (node (lf 14430134419) (lf 9371765740242601426990) (lf 14430134419) (lf 14430134419)) (node (lf 16309182643) (lf 6789140484234552836104) (lf 16309182643) (lf 16309182643))) (node (node (lf 828746454143238280) (lf 116561320018004) (lf 7674737348549831868472) (lf 828746454143238280)) (node (lf 1548467) (lf 1144006674530418728) (lf 1548467) (lf 1548467)) (node (lf 761883) (lf 9372081013107238862932) (lf 761883) (lf 761883)) (node (lf 14020088513050675347548) (lf 738667310608580620) (lf 14020088513050675347548) (lf 14020088513050675347548))))) (node (node (node (node (lf 1138821) (lf 1148555360443678942) (lf 1044912086343942156) (lf 1138821)) (node (lf 103364630315148) (lf 900827138327379996) (lf 9003083065844430651448) (lf 103364630315148)) (node (lf 16980091061) (lf 819754098428919860) (lf 16980091061) (lf 16980091061)) (node (lf 6241820749) (lf 1130538755527983112) (lf 6241820749) (lf 6241820749))) (node (node (lf 9740205152083120300036) (lf 3162407) (lf 140747421188116) (lf 9740205152083120300036)) (node (lf 2751766537) (lf 918833285130903604) (lf 1099008059235991640) (lf 2751766537)) (node (lf 57730333745221) (lf 7822239228152575868956) (lf 57730333745221) (lf 57730333745221)) (node (lf 1990819) (lf 1130494776941264932) (lf 1990819) (lf 1990819))) (node (node (lf 1171471) (lf 3440987) (lf 1107994367903711264) (lf 1171471)) (node (lf 34637770711055) (lf 1144037463741677664) (lf 34637770711055) (lf 34637770711055)) (node (lf 7449747471) (lf 7822230229749414133804) (lf 7449747471) (lf 7449747471)) (node (lf 8389500973) (lf 138004547862616) (lf 8389500973) (lf 8389500973))) (node (node (lf 117108257235091) (lf 810737552788455440) (lf 1153049058962374692) (lf 117108257235091)) (node (lf 93696104730989123407855654) (lf 7822239221555506102288) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 121510330671253) (lf 7822239241346715402292) (lf 121510330671253) (lf 121510330671253)) (node (lf 139104664461525) (lf 8781478916191355863048) (lf 139104664461525) (lf 139104664461525)))) (node (node (node (lf 1409359877) (lf 3318163) (lf 7674584203072756809742) (lf 1409359877)) (node (lf 303139) (lf 783718705078321192) (lf 9002947964452679057476) (lf 303139)) (node (lf 614467) (lf 1008916277895102536) (lf 614467) (lf 614467)) (node (lf 9298167940976408625308) (lf 1130504671069667342) (lf 9298167940976408625308) (lf 9298167940976408625308))) (node (node (lf 7379382255801213173892) (lf 3359035) (lf 9076626829067826954262) (lf 7379382255801213173892)) (node (lf 128105521160357) (lf 963877534855512118) (lf 128105521160357) (lf 128105521160357)) (node (lf 128107132035209) (lf 9298122869240100470812) (lf 128107132035209) (lf 128107132035209)) (node (lf 16443613413) (lf 137999850078246) (lf 16443613413) (lf 16443613413))) (node (node (lf 18143082831881) (lf 3211625) (lf 1099008059235991584) (lf 18143082831881)) (node (lf 368681) (lf 1143997877900525584) (lf 368681) (lf 368681)) (node (lf 6510223433) (lf 9298059827641410191404) (lf 6510223433) (lf 6510223433)) (node (lf 8523735087) (lf 140754334613612) (lf 8523735087) (lf 8523735087))) (node (node (lf 7822230220957885309060) (lf 1134996725959720976) (lf 882796792335859750) (lf 7822230220957885309060)) (node (lf 31339772813353) (lf 8265105194513416765456) (lf 31339772813353) (lf 31339772813353)) (node (lf 47834326425623) (lf 7822338321638029361206) (lf 47834326425623) (lf 47834326425623)) (node (lf 17114783927) (lf 1153030365385375752) (lf 17114783927) (lf 17114783927)))) (node (node (node (lf 11074183301) (lf 3178765) (lf 1071934784022446094) (lf 11074183301)) (node (lf 125905692565637) (lf 1134999476013858856) (lf 8781587036667273412678) (lf 125905692565637)) (node (lf 112713432342661) (lf 1144052854018785404) (lf 112713432342661) (lf 112713432342661)) (node (lf 53332287299617) (lf 1130531059751780372) (lf 53332287299617) (lf 53332287299617))) (node (node (lf 24740957921293) (lf 3227975) (lf 1071946878649925664) (lf 24740957921293)) (node (lf 8633859947400709554314) (lf 1135017070347386952) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1679437) (lf 7379517376979811090472) (lf 1679437) (lf 1679437)) (node (lf 6912794663) (lf 140754334187576) (lf 6912794663) (lf 6912794663))) (node (node (lf 79724190736521) (lf 3309943) (lf 1153012775078117412) (lf 79724190736521)) (node (lf 64325255864341) (lf 7822176171160722800656) (lf 64325255864341) (lf 64325255864341)) (node (lf 123709085556881) (lf 6715425586424339398702) (lf 123709085556881) (lf 123709085556881)) (node (lf 909417) (lf 747672307484590088) (lf 909417) (lf 909417))) (node (node (lf 100615582834823) (lf 107214061895726) (lf 1107976775717814310) (lf 100615582834823)) (node (lf 1515701) (lf 1134992878205894684) (lf 1515701) (lf 1515701)) (node (lf 9076798001593970114710) (lf 9298167929425630068808) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 140753999134952) (lf 639588118806249484) (lf 140753999134952) (lf 140753999134952)))) (node (node (node (lf 10134560903) (lf 3326231) (lf 6789149498030877360148) (lf 10134560903)) (node (lf 8486322024707362447522) (lf 1008913530458210348) (lf 1098992666073038928) (lf 8486322024707362447522)) (node (lf 8486466154191170060422) (lf 6641611578635998052380) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 827427) (lf 140754333909014) (lf 827427) (lf 827427))) (node (node (lf 86321394720901) (lf 3391829) (lf 1071957873766367264) (lf 86321394720901)) (node (lf 130304812884109) (lf 1008922871206674499) (lf 130304812884109) (lf 130304812884109)) (node (lf 130306155323589) (lf 9298113868637915480104) (lf 130306155323589) (lf 130306155323589)) (node (lf 15638257865) (lf 1130534361642156102) (lf 15638257865) (lf 15638257865))) (node (node (lf 12013707411) (lf 3473791) (lf 8707755005684329529380) (lf 12013707411)) (node (lf 134702322458773) (lf 6715398548333900709904) (lf 134702322458773) (lf 134702322458773)) (node (lf 64327403610195) (lf 8265042160611307880494) (lf 64327403610195) (lf 64327403610195)) (node (lf 64329148440629) (lf 1153011673687425032) (lf 64329148440629) (lf 64329148440629))) (node (node (lf 101165338640520) (lf 123155503644739) (lf 8781541992974418231352) (lf 101165338640520)) (node (lf 2056371) (lf 900814493675225132) (lf 2056371) (lf 2056371)) (node (lf 1827037) (lf 16845045787) (lf 1827037) (lf 1827037)) (node (lf 141304224719085) (lf 8707610877302113878028) (lf 141304224719085) (lf 141304224719085))))) (node (node (node (node (lf 1138823) (lf 2105599) (lf 8707908114877520871436) (lf 1138823)) (node (lf 990895282651824268) (lf 954870333855924252) (lf 7674737355146901635140) (lf 990895282651824268)) (node (lf 4228309039) (lf 963869286505037876) (lf 4228309039) (lf 4228309039)) (node (lf 6241755165) (lf 1130511268005314572) (lf 6241755165) (lf 6241755165))) (node (node (lf 110511187370119) (lf 3309863) (lf 891795194289324054) (lf 110511187370119)) (node (lf 57727112224777) (lf 963877534721294388) (lf 140753461166168) (lf 57727112224777)) (node (lf 48933703852041) (lf 9371765730346996776988) (lf 48933703852041) (lf 48933703852041)) (node (lf 7315726437) (lf 1130517866685792292) (lf 7315726437) (lf 7315726437))) (node (node (lf 9961448974183116652550) (lf 3318163) (lf 1062963868517138464) (lf 9961448974183116652550)) (node (lf 131403384938639) (lf 702645114417414160) (lf 131403384938639) (lf 131403384938639)) (node (lf 6375923727) (lf 9371756731943835041836) (lf 6375923727) (lf 6375923727)) (node (lf 139104127590605) (lf 17180876888) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 99516339658901) (lf 878301992559493136) (lf 9076870031144286797860) (lf 99516339658901)) (node (lf 101717107957911) (lf 9371765723749927010320) (lf 101717107957911) (lf 101717107957911)) (node (lf 1098999269653364884) (lf 9298077846437966217268) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 65428660084791) (lf 7674728314962298044424) (lf 65428660084791) (lf 65428660084791)))) (node (node (node (lf 2483134469) (lf 3449251) (lf 9076536752677232869390) (lf 2483134469)) (node (lf 1400995) (lf 878301994170105896) (lf 1062957271447437380) (lf 1400995)) (node (lf 1663171) (lf 963882480644571212) (lf 1663171) (lf 1663171)) (node (lf 8523620447) (lf 1130531059349127182) (lf 8523620447) (lf 8523620447))) (node (node (lf 7379454317793767399556) (lf 3506491) (lf 936831191771381782) (lf 7379454317793767399556)) (node (lf 1044936279962468516) (lf 1135007169977540662) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 1044945627757707400) (lf 9372080982320913285148) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 16443547813) (lf 1130537658029604902) (lf 16443547813) (lf 16443547813))) (node (node (lf 44532435656719) (lf 3285391) (lf 140753461166112) (lf 44532435656719)) (node (lf 1466419) (lf 6715317483540607893520) (lf 1466419) (lf 1466419)) (node (lf 6510223377) (lf 8265060173910305767468) (lf 6510223377) (lf 6510223377)) (node (lf 140203773485231) (lf 1130538762775740532) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 1252030384766599174) (lf 1143993478645571600) (lf 8560181054193896308774) (lf 1252030384766599174)) (node (lf 171527639564328) (lf 9371954874934276915216) (lf 171527639564328) (lf 171527639564328)) (node (lf 103366625961301253300994070) (lf 9298113876334496874550) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 140204310192311) (lf 1044909887320686600) (lf 140204310192311) (lf 140204310192311)))) (node (node (node (lf 1105927) (lf 3293453) (lf 81369766297620) (lf 1105927)) (node (lf 8412526037914533249156) (lf 783720897659125804) (lf 1044943972181147718) (lf 8412526037914533249156)) (node (lf 8412634141899923931268) (lf 8264898035527627112476) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 12986944728738332016672) (lf 1130538756333289492) (lf 12986944728738332016672) (lf 12986944728738332016672))) (node (node (lf 42334217805837) (lf 3457353) (lf 828753594659684384) (lf 42334217805837)) (node (lf 4094009381) (lf 954875284275494988) (lf 4094009381) (lf 4094009381)) (node (lf 59928820162573) (lf 7527172394363048755240) (lf 59928820162573) (lf 59928820162573)) (node (lf 15638257831) (lf 107758045659163) (lf 15638257831) (lf 15638257831))) (node (node (lf 79724123619464) (lf 3219847) (lf 828752497295687716) (lf 79724123619464)) (node (lf 101716973740197) (lf 9371702673355143708688) (lf 101716973740197) (lf 101716973740197)) (node (lf 123159329734800) (lf 9297969756748374245422) (lf 123159329734800) (lf 123159329734800)) (node (lf 893009) (lf 936823494652723208) (lf 893009) (lf 893009))) (node (node (lf 12282159239) (lf 100065759223862) (lf 9076861025044543668262) (lf 12282159239)) (node (lf 1515689) (lf 810740302104395816) (lf 1515689) (lf 1515689)) (node (lf 53332287332425) (lf 9371900864724097204300) (lf 53332287332425) (lf 53332287332425)) (node (lf 2056315) (lf 882782497342226444) (lf 2056315) (lf 2056315)))) (node (node (node (lf 11208351879) (lf 3490077) (lf 7231952420594004721684) (lf 11208351879)) (node (lf 1384489) (lf 1144008874291871788) (lf 8781695128555888640080) (lf 1384489)) (node (lf 48933166964805) (lf 7822203199355556839452) (lf 48933166964805) (lf 48933166964805)) (node (lf 1925349) (lf 138001863180320) (lf 1925349) (lf 1925349))) (node (node (lf 112710479126669) (lf 3408215) (lf 936856480001851424) (lf 112710479126669)) (node (lf 1062952877763674252) (lf 1144030862041055299) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 130306960629957) (lf 6641611587432091074604) (lf 130306960629957) (lf 130306960629957)) (node (lf 15638012073) (lf 140750776918086) (lf 15638012073) (lf 15638012073))) (node (node (lf 945853788350218387) (lf 116561319460899) (lf 8707800041680603316260) (lf 945853788350218387)) (node (lf 9002839869819446395028) (lf 7895990169053459496976) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 48933972254741) (lf 7896125293534955274286) (lf 48933972254741) (lf 48933972254741)) (node (lf 13724936101522781798452) (lf 7674593206973476683784) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 221195) (lf 138551552573564) (lf 8707800052675719594040) (lf 221195)) (node (lf 4094074925) (lf 1008900884732313644) (lf 4094074925) (lf 4094074925)) (node (lf 1827027) (lf 137997836353544) (lf 1827027) (lf 1827027)) (node (lf 9335178535360133824700) (lf 828739303156154380) (lf 9335178535360133824700) (lf 9335178535360133824700)))))) (node (node (node (node (node (lf 90117) (lf 115457101795695841518534718) (lf 891789697939456012) (lf 90117)) (node (lf 33537050976269) (lf 774708756574732316) (lf 1062950674377670712) (lf 33537050976269)) (node (lf 8389107741) (lf 900815593186852910) (lf 8389107741) (lf 8389107741)) (node (lf 2056395) (lf 1130512367248523272) (lf 2056395) (lf 2056395))) (node (node (lf 1122313) (lf 3277089) (lf 882786896731209748) (lf 1122313)) (node (lf 3825541159) (lf 963865983540813870) (lf 9076870055333542608976) (lf 3825541159)) (node (lf 44535120453641) (lf 6715425576528734748700) (lf 44535120453641) (lf 44535120453641)) (node (lf 1990887) (lf 16845045792) (lf 1990887) (lf 1990887))) (node (node (lf 112711552966797) (lf 3211609) (lf 1098986069003108384) (lf 112711552966797)) (node (lf 3154468879) (lf 1135024766928781398) (lf 3154468879) (lf 3154468879)) (node (lf 8707854109071898132620) (lf 7895990184446622285868) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 16040943819) (lf 1062963868517138459) (lf 16040943819) (lf 16040943819))) (node (node (lf 46732801187861) (lf 702640711203520528) (lf 1044925280483475492) (lf 46732801187861)) (node (lf 34638441930791) (lf 7379508356586416799760) (lf 34638441930791) (lf 34638441930791)) (node (lf 102762974726248130400632852) (lf 9371900848231422787630) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 16443662517) (lf 9002758780282980319240) (lf 16443662517) (lf 16443662517)))) (node (node (node (lf 1335435) (lf 3162371) (lf 6051198666989325418510) (lf 1335435)) (node (lf 1818766) (lf 1134996726765027356) (lf 9002902928456405270596) (lf 1818766)) (node (lf 17181409464) (lf 918834389742878774) (lf 17181409464) (lf 17181409464)) (node (lf 15101304989) (lf 1130537656284774412) (lf 15101304989) (lf 15101304989))) (node (node (lf 110511187370117) (lf 3424565) (lf 7674593214670058078230) (lf 110511187370117)) (node (lf 101716168335525) (lf 1144013269854871604) (lf 1153055660864077932) (lf 101716168335525)) (node (lf 110514274869385) (lf 8265060165114212745244) (lf 110514274869385) (lf 110514274869385)) (node (lf 7315693605) (lf 1130537657895387172) (lf 7315693605) (lf 7315693605))) (node (node (lf 11745239183) (lf 3490145) (lf 127550328864800) (lf 11745239183)) (node (lf 1071952929991475342) (lf 819738704729260048) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 12322920488879407054862) (lf 8264961094718503436332) (lf 12322920488879407054862) (lf 12322920488879407054862)) (node (lf 1135037413930401964) (lf 1130538761970434152) (lf 1135037413930401964) (lf 1135037413930401964))) (node (node (lf 117108525670533) (lf 954842291477438480) (lf 8560118003799113007142) (lf 117108525670533)) (node (lf 135801968320663) (lf 9371846788543219826704) (lf 135801968320663) (lf 135801968320663)) (node (lf 48934106587207) (lf 9298122882434240004148) (lf 48934106587207) (lf 48934106587207)) (node (lf 13798732086116386258998) (lf 9076680864566774104072) (lf 13798732086116386258998) (lf 13798732086116386258998)))) (node (node (node (lf 9463472261) (lf 3211529) (lf 7305793436785970806798) (lf 9463472261)) (node (lf 88253503491431971867082756) (lf 918826688060915747) (lf 8707908145663846449220) (lf 88253503491431971867082756)) (node (lf 46734412128261) (lf 1135023664531472468) (lf 46734412128261) (lf 46734412128261)) (node (lf 17114603743) (lf 1130493676355878932) (lf 17114603743) (lf 17114603743))) (node (node (lf 11476770955) (lf 3195205) (lf 828752495148040224) (lf 11476770955)) (node (lf 1400875) (lf 954873077803057219) (lf 1400875) (lf 1400875)) (node (lf 5167996939) (lf 9371720700947792756776) (lf 5167996939) (lf 5167996939)) (node (lf 7986815079) (lf 1130517868027969592) (lf 7986815079) (lf 7986815079))) (node (node (lf 2214731789) (lf 3277173) (lf 7674593222366639472676) (lf 2214731789)) (node (lf 12282388627) (lf 8264843985735028801552) (lf 12282388627) (lf 12282388627)) (node (lf 5436448785) (lf 9371900847131911159852) (lf 5436448785) (lf 5436448785)) (node (lf 139654017663150) (lf 8707493781512778776584) (lf 139654017663150) (lf 139654017663150))) (node (node (lf 10256777044238822162438) (lf 92369916723240) (lf 936839987864404006) (lf 10256777044238822162438)) (node (lf 12416639129) (lf 810733705034629148) (lf 12416639129) (lf 12416639129)) (node (lf 122609976533143) (lf 7822338331533634011208) (lf 122609976533143) (lf 122609976533143)) (node (lf 17249001705) (lf 1153049057083326472) (lf 17249001705) (lf 17249001705)))) (node (node (node (lf 1543626759) (lf 3522835) (lf 7231862348601457147924) (lf 1543626759)) (node (lf 88859811120685952419553314) (lf 954857684640227372) (lf 140750776631366) (lf 88859811120685952419553314)) (node (lf 5839052807) (lf 7379472334386467536924) (lf 5839052807) (lf 5839052807)) (node (lf 140752589668572) (lf 1130511268676403222) (lf 140752589668572) (lf 140752589668572))) (node (node (lf 81000834017453136398098436) (lf 3490125) (lf 140748628738080) (lf 81000834017453136398098436)) (node (lf 90673421238057828838834188) (lf 1008918479804039244) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 100344827885064449117683724) (lf 9371846801737359360040) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 16577781927) (lf 1130537660042870852) (lf 16577781927) (lf 16577781927))) (node (node (lf 114358941221000) (lf 3473789) (lf 7305793448880598712356) (lf 114358941221000)) (node (lf 103916265447573) (lf 7527046280379342618640) (lf 103916265447573) (lf 103916265447573)) (node (lf 14430150867) (lf 7896026214343152943150) (lf 14430150867) (lf 14430150867)) (node (lf 16443662515) (lf 1107960283042938888) (lf 16443662515) (lf 16443662515))) (node (node (lf 101715094462613) (lf 112163273506892) (lf 7305793459875714990136) (lf 101715094462613)) (node (lf 1007677) (lf 963862689435271208) (lf 1007677) (lf 1007677)) (node (lf 778333) (lf 9372081008709192351820) (lf 778333) (lf 778333)) (node (lf 2056435) (lf 6789140486433576091660) (lf 2056435) (lf 2056435))))) (node (node (node (node (lf 155659) (lf 9445881521099734106334) (lf 8781587004781436207116) (lf 155659)) (node (lf 85837127663780156267462668) (lf 819740898585133084) (lf 8781713129760258621496) (lf 85837127663780156267462668)) (node (lf 2072765) (lf 1008901984243941422) (lf 2072765) (lf 2072765)) (node (lf 6510321741) (lf 1130533257969762312) (lf 6510321741) (lf 6510321741))) (node (node (lf 79791760605864921497911300) (lf 3260709) (lf 8707800032884510294036) (lf 79791760605864921497911300)) (node (lf 57728185999399) (lf 1135014320159031342) (lf 1099005860212703320) (lf 57728185999399)) (node (lf 48933703852101) (lf 9297969746852769595420) (lf 48933703852101) (lf 48933703852101)) (node (lf 1925315) (lf 135247849324571) (lf 1925315) (lf 1925315))) (node (node (lf 7527046286980976582794) (lf 3342681) (lf 108857557303328) (lf 7527046286980976582794)) (node (lf 4228243471) (lf 1135030259721961539) (lf 4228243471) (lf 4228243471)) (node (lf 6376005703) (lf 6715425585324827770924) (lf 6376005703) (lf 6376005703)) (node (lf 68726792478797) (lf 1130538760359821392) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 10182981059645553156100) (lf 878296495001272336) (lf 1107975676206186532) (lf 10182981059645553156100)) (node (lf 30239992635415) (lf 9371756716550672252944) (lf 30239992635415) (lf 30239992635415)) (node (lf 134704470319301) (lf 9371954891426951331886) (lf 134704470319301) (lf 134704470319301)) (node (lf 16443547861) (lf 7674674271766769500168) (lf 16443547861) (lf 16443547861)))) (node (node (node (lf 7158066364012550996100) (lf 3260675) (lf 6125057700878335901710) (lf 7158066364012550996100)) (node (lf 1297089471455658000) (lf 1144021518205829148) (lf 8560226106682844512324) (lf 1297089471455658000)) (node (lf 1597507) (lf 1135007171857055798) (lf 1597507) (lf 1597507)) (node (lf 16980353229) (lf 1130485979371716622) (lf 16980353229) (lf 16980353229))) (node (node (lf 110512261177481) (lf 3211577) (lf 7674674279463350894614) (lf 110512261177481)) (node (lf 128105521160359) (lf 918834384642531382) (lf 128105521160359) (lf 128105521160359)) (node (lf 128107132035269) (lf 9298113862040845713436) (lf 128107132035269) (lf 128107132035269)) (node (lf 15906709733) (lf 1130511269750145062) (lf 15906709733) (lf 15906709733))) (node (node (lf 1187857) (lf 3309923) (lf 17180590112) (lf 1187857)) (node (lf 385065) (lf 963853892805378064) (lf 385065) (lf 385065)) (node (lf 6510223437) (lf 7822320301741961707564) (lf 6510223437) (lf 6510223437)) (node (lf 909419) (lf 1108015258624950299) (lf 909419) (lf 909419))) (node (node (lf 7822230220957885309074) (lf 1008885487811190800) (lf 9076626837863919976486) (lf 7822230220957885309074)) (node (lf 1107986675685179542) (lf 9371864802941729341456) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 48934106488855) (lf 9372080995515052818484) (lf 48934106488855) (lf 48934106488855)) (node (lf 16577880279) (lf 8560181037701221892104) (lf 16577880279) (lf 16577880279)))) (node (node (node (lf 10000375941) (lf 3326217) (lf 8707800029585975410702) (lf 10000375941)) (node (lf 88255274414894044026257412) (lf 963877533915988008) (lf 936857580050448454) (lf 88255274414894044026257412)) (node (lf 97926681115941660810297348) (lf 1144031963297857622) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 2089183) (lf 1130512368053829652) (lf 2089183) (lf 2089183))) (node (node (lf 909820592747806859) (lf 3342661) (lf 90165859352608) (lf 909820592747806859)) (node (lf 15772000427) (lf 963880284506996808) (lf 15772000427) (lf 15772000427)) (node (lf 13758980235) (lf 7379508369780556333096) (lf 13758980235) (lf 13758980235)) (node (lf 7449927719) (lf 1130534360702631992) (lf 7449927719) (lf 7449927719))) (node (node (lf 44532435656713) (lf 3211639) (lf 8781397866791225835556) (lf 44532435656713)) (node (lf 29140480991253) (lf 6641584550441164013584) (lf 29140480991253) (lf 29140480991253)) (node (lf 6510223377) (lf 9298167914032467279916) (lf 6510223377) (lf 6510223377)) (node (lf 7449976913) (lf 6789068426640514777096) (lf 7449976913) (lf 7449976913))) (node (node (lf 10268893319) (lf 107213927677996) (lf 1062940778773020710) (lf 10268893319)) (node (lf 12416639129) (lf 954848893110747164) (lf 12416639129) (lf 12416639129)) (node (lf 1108007568553951382) (lf 8265105225299742343240) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 17248985273) (lf 1153051256106614792) (lf 17248985273) (lf 17248985273)))) (node (node (node (lf 4764917767) (lf 3326229) (lf 8781388850795878055956) (lf 4764917767)) (node (lf 100617059377319) (lf 963877534184423468) (lf 1044949469739286608) (lf 100617059377319)) (node (lf 1035945575462789314) (lf 8264916049926136627228) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 843877) (lf 1130534358420930582) (lf 843877) (lf 843877))) (node (node (lf 95118293049483) (lf 3457359) (lf 101160975794208) (lf 95118293049483)) (node (lf 103915460010125) (lf 1144026468625399884) (lf 103915460010125) (lf 103915460010125)) (node (lf 114912724082885) (lf 9298077839840896450600) (lf 114912724082885) (lf 114912724082885)) (node (lf 7047258153) (lf 138001997561926) (lf 7047258153) (lf 7047258153))) (node (node (lf 5570224147) (lf 3383707) (lf 7674737337554715590692) (lf 5570224147)) (node (lf 103915996881045) (lf 9297933711458680799248) (lf 103915996881045) (lf 103915996881045)) (node (lf 8929188018558074372242) (lf 7527172397661583638574) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 9224480056519836713138) (lf 7674584199774221926408) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 84122707067016) (lf 117657945423939) (lf 891813887195267128) (lf 84122707067016)) (node (lf 1548459) (lf 783720903363379244) (lf 1548459) (lf 1548459)) (node (lf 778315) (lf 9372081014206750490710) (lf 778315) (lf 778315)) (node (lf 14020088513050675216444) (lf 8707601870102859120652) (lf 14020088513050675216444) (lf 14020088513050675216444))))) (node (node (node (node (lf 1204357) (lf 17249067261) (lf 1062926485121859596) (lf 1204357)) (node (lf 120956816359564) (lf 918820090991370268) (lf 9076870042139403075640) (lf 120956816359564)) (node (lf 12684992669) (lf 900818891721736244) (lf 12684992669) (lf 12684992669)) (node (lf 8389369941) (lf 140754333794312) (lf 8389369941) (lf 8389369941))) (node (node (lf 84122371432583) (lf 3211559) (lf 9003074038853966594068) (lf 84122371432583)) (node (lf 7046766629) (lf 954862087988478004) (lf 1108015258624950360) (lf 7046766629)) (node (lf 48933166948361) (lf 7896026204447548293148) (lf 48933166948361) (lf 48933166948361)) (node (lf 1597603) (lf 1130504672546062372) (lf 1597603) (lf 1597603))) (node (node (lf 1140973575) (lf 3473755) (lf 140750776483872) (lf 1140973575)) (node (lf 96218744414351) (lf 1144052854756982908) (lf 96218744414351) (lf 96218744414351)) (node (lf 7449698375) (lf 7896017206044386557996) (lf 7449698375) (lf 7449698375)) (node (lf 7315497005) (lf 138004682096728) (lf 7315497005) (lf 7315497005))) (node (node (lf 99516339626131) (lf 810727102260609040) (lf 9003074047650059616292) (lf 99516339626131)) (node (lf 93696104730989123407855638) (lf 7896026197850478526480) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 134704470204565) (lf 8264961099116549947444) (lf 134704470204565) (lf 134704470204565)) (node (lf 9298262528114529304756) (lf 9002839845076273135624) (lf 9298262528114529304756) (lf 9298262528114529304756)))) (node (node (node (lf 2483101701) (lf 3326211) (lf 738668410120208398) (lf 2483101701)) (node (lf 319523) (lf 783718698635870248) (lf 9076734940747651481668) (lf 319523)) (node (lf 680003) (lf 1135017067461705800) (lf 680003) (lf 680003)) (node (lf 1826911) (lf 1130511268139532302) (lf 1826911) (lf 1826911))) (node (node (lf 7379454313395251101828) (lf 3391803) (lf 882787996242837526) (lf 7379454313395251101828)) (node (lf 128104447385737) (lf 1008906378532118582) (lf 128104447385737) (lf 128104447385737)) (node (lf 1044949476249747652) (lf 9371909845535072895004) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 15906676933) (lf 1130531060959739942) (lf 15906676933) (lf 15906676933))) (node (node (lf 1140973577) (lf 3260777) (lf 1108015258624950304) (lf 1140973577)) (node (lf 368657) (lf 6346382602065745772560) (lf 368657) (lf 368657)) (node (lf 663625) (lf 9371846803936382615596) (lf 663625) (lf 663625)) (node (lf 909359) (lf 1130537662861443182) (lf 909359) (lf 909359))) (node (node (lf 1237015) (lf 1134986279256612880) (lf 8781532975879558823974) (lf 1237015)) (node (lf 1405154423445291048) (lf 9298122862643030704144) (lf 1405154423445291048) (lf 1405154423445291048)) (node (lf 52232641372183) (lf 7896125297933001785398) (lf 52232641372183) (lf 52232641372183)) (node (lf 16577781975) (lf 936823495189987336) (lf 16577781975) (lf 16577781975)))) (node (node (node (lf 13221666949) (lf 3195149) (lf 140747018534926) (lf 13221666949)) (node (lf 6641602578041397330052) (lf 1135014319756378152) (lf 9002947965552190685254) (lf 6641602578041397330052)) (node (lf 125908377247941) (lf 7379454319987958022172) (lf 125908377247941) (lf 125908377247941)) (node (lf 12986944728738600517712) (lf 1130533258775068692) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 42333143965709) (lf 3260743) (lf 1098968476816801824) (lf 42333143965709)) (node (lf 1417261) (lf 1144024264971190339) (lf 1417261) (lf 1417261)) (node (lf 42336231399437) (lf 7527091329569755938856) (lf 42336231399437) (lf 42336231399437)) (node (lf 16040927463) (lf 891820483057057819) (lf 16040927463) (lf 16040927463))) (node (node (lf 114908697059469) (lf 3342711) (lf 7231952429390097743908) (lf 114908697059469)) (node (lf 64324987297813) (lf 7895963147455695224848) (lf 64324987297813) (lf 64324987297813)) (node (lf 123709085524113) (lf 7379508373079091216430) (lf 123709085524113) (lf 123709085524113)) (node (lf 909393) (lf 828737101985218568) (lf 909393) (lf 909393))) (node (node (lf 118209782161559) (lf 98966986489908) (lf 140748629147686) (lf 118209782161559)) (node (lf 12416622761) (lf 1144000077460652060) (lf 12416622761) (lf 12416622761)) (node (lf 53332287348821) (lf 9371954905720602493000) (lf 53332287348821) (lf 53332287348821)) (node (lf 140753999134904) (lf 1153002877862707212) (lf 140753999134904) (lf 140753999134904)))) (node (node (node (lf 11208302727) (lf 3375389) (lf 747678907909849108) (lf 11208302727)) (node (lf 8486285992611741450374) (lf 1135001675037114412) (lf 1107999865461997648) (lf 8486285992611741450374)) (node (lf 1035945575395639430) (lf 6715398554930970476572) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 942183) (lf 137999715434528) (lf 942183) (lf 942183))) (node (node (lf 95117487743109) (lf 3424597) (lf 1098979471933243424) (lf 95117487743109)) (node (lf 846771849111306380) (lf 1008922877850550356) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 114912724033677) (lf 9371900844932887904296) (lf 114912724033677) (lf 114912724033677)) (node (lf 15638257833) (lf 1130537660177088582) (lf 15638257833) (lf 15638257833))) (node (node (lf 14161191059) (lf 3506559) (lf 8781541981979301953572) (lf 14161191059)) (node (lf 6936804533563976614036) (lf 7379481334988652527632) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 64327135158293) (lf 9298059828740921819182) (lf 64327135158293) (lf 64327135158293)) (node (lf 68727329300533) (lf 6789149491433807593480) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 101165338624136) (lf 123158389784672) (lf 9002902921859335503928) (lf 101165338624136)) (node (lf 2056363) (lf 918828892184739884) (lf 2056363) (lf 2056363)) (node (lf 1810643) (lf 1130480481410842632) (lf 1810643) (lf 1810643)) (node (lf 9445872513900345131228) (lf 1153012773467504652) (lf 9445872513900345131228) (lf 9445872513900345131228))))) (node (node (node (node (lf 1204359) (lf 17249067233) (lf 9076861010750892507148) (lf 1204359)) (node (lf 14966513807) (lf 963856087936163868) (lf 891820484265033796) (lf 14966513807)) (node (lf 8523341879) (lf 1008905282778824756) (lf 8523341879) (lf 8523341879)) (node (lf 8389369885) (lf 1130512367516958732) (lf 8389369885) (lf 8389369885))) (node (node (lf 110512261111943) (lf 3326247) (lf 1107967979624333334) (lf 110512261111943)) (node (lf 3825541129) (lf 1008905279020490804) (lf 9076861061328427384936) (lf 3825541129)) (node (lf 57730333745161) (lf 7822320292945868685340) (lf 57730333745161) (lf 57730333745161)) (node (lf 7852597349) (lf 137999715860516) (lf 7852597349) (lf 7852597349))) (node (node (lf 9731956875) (lf 3375457) (lf 1071971067906097184) (lf 9731956875)) (node (lf 96218677297294) (lf 756688309945958416) (lf 96218677297294) (lf 96218677297294)) (node (lf 7449665551) (lf 7379517379178834346028) (lf 7449665551) (lf 7449665551)) (node (lf 139104127393965) (lf 17181925464) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 117108525703317) (lf 900799095143686160) (lf 7231952430489609371686) (lf 117108525703317)) (node (lf 101717107859607) (lf 7527172381168909221904) (lf 101717107859607) (lf 101717107859607)) (node (lf 1098995421161226388) (lf 9371864822732938641460) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 69826975162455) (lf 882780299661443080) (lf 69826975162455) (lf 69826975162455)))) (node (node (node (lf 4630618117) (lf 3482023) (lf 1153011674090078222) (lf 4630618117)) (node (lf 1466531) (lf 900812289282998307) (lf 1071964470836396100) (lf 1466531)) (node (lf 1728707) (lf 1008918476918358092) (lf 1728707) (lf 1728707)) (node (lf 778327) (lf 1130534357884059662) (lf 778327) (lf 778327))) (node (node (lf 1138699) (lf 3522875) (lf 1044917583902081046) (lf 1138699)) (node (lf 1044928033423917192) (lf 1135014320695902262) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 1044949476249747592) (lf 7379472340983537303592) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 15369543845) (lf 1130538757541249062) (lf 15369543845) (lf 15369543845))) (node (node (lf 5435957263) (lf 3408241) (lf 1108019656671526944) (lf 5435957263)) (node (lf 3691421747) (lf 7379400270195359711248) (lf 3691421747) (lf 3691421747)) (node (lf 663569) (lf 9298077842039919706156) (lf 663569) (lf 663569)) (node (lf 140203773452463) (lf 140754334679156) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 1252047976952643590) (lf 1144021517400522768) (lf 8707755006783841157158) (lf 1252047976952643590)) (node (lf 12416639157) (lf 9372080975723843518480) (lf 12416639157) (lf 12416639157)) (node (lf 103367511432038939215151126) (lf 9298122883533751631926) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 9372058511608756486326) (lf 1071931485487562760) (lf 9372058511608756486326) (lf 9372058511608756486326)))) (node (node (node (lf 1006706695) (lf 3162383) (lf 1098959680723746836) (lf 1006706695)) (node (lf 8412526040113556504708) (lf 810742501865848876) (lf 1062958370959065158) (lf 8412526040113556504708)) (node (lf 8412670170696942895236) (lf 9297915703657241051164) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 12986944727638820388896) (lf 140747421474836) (lf 12986944727638820388896) (lf 12986944727638820388896))) (node (node (lf 80999653353768227677749252) (lf 3375437) (lf 882796790993436704) (lf 80999653353768227677749252)) (node (lf 3020201997) (lf 963882476215304259) (lf 3020201997) (lf 3020201997)) (node (lf 51132458639373) (lf 7822320299542938452008) (lf 51132458639373) (lf 51132458639373)) (node (lf 16577847527) (lf 138001863344196) (lf 16577847527) (lf 16577847527))) (node (node (lf 936828446616682632) (lf 3375485) (lf 8560118002699601379364) (lf 936828446616682632)) (node (lf 101716973740181) (lf 6420241635954756255760) (lf 101716973740181) (lf 101716973740181)) (node (lf 123159329702032) (lf 9371756733043346669614) (lf 123159329702032) (lf 123159329702032)) (node (lf 860241) (lf 74772696530952) (lf 860241) (lf 860241))) (node (node (lf 14429642887) (lf 109961363914819) (lf 9003083055948826001446) (lf 14429642887)) (node (lf 1515673) (lf 819747501359153192) (lf 1515673) (lf 1515673)) (node (lf 12691792317210438565960) (lf 9298122895628379537484) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 1024123) (lf 936825693675978764) (lf 1024123) (lf 1024123)))) (node (node (node (lf 13355835527) (lf 3522845) (lf 7674674278363839266836) (lf 13355835527)) (node (lf 2751782949) (lf 1144008871808360492) (lf 8781713142954398154832) (lf 2751782949)) (node (lf 57729259987013) (lf 7895990175650529263644) (lf 57729259987013) (lf 57729259987013)) (node (lf 1990885) (lf 108856349032475) (lf 1990885) (lf 1990885))) (node (node (lf 112711552868493) (lf 3424599) (lf 107758045659168) (lf 112711552868493)) (node (lf 8707709974640019669132) (lf 1144030866671910996) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 130305886822541) (lf 6715398563727063498796) (lf 130305886822541) (lf 130305886822541)) (node (lf 1049465172316979368) (lf 140754334302278) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 1220629) (lf 139651063988259) (lf 8781587017975575740452) (lf 1220629)) (node (lf 9002857884217955877012) (lf 8264925050528321617936) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 64327403610133) (lf 9298077843139431333934) (lf 64327403610133) (lf 64327403610133)) (node (lf 13724936101522781667380) (lf 747672310840082440) (lf 13724936101522781667380) (lf 13724936101522781667380))) (node (node (lf 1286173) (lf 139648178307139) (lf 8781587028970692018232) (lf 1286173)) (node (lf 4094074909) (lf 1135001674298916908) (lf 4094074909) (lf 4094074909)) (node (lf 1827019) (lf 1130493675550572552) (lf 1827019) (lf 1827019)) (node (lf 2089087) (lf 8707691942095406694412) (lf 2089087) (lf 2089087)))))) (node (node (node (node (node (lf 155653) (lf 141304358953199) (lf 8560181039900245147660) (lf 155653)) (node (lf 51129237020685) (lf 878296495806578716) (lf 1071957873766629432) (lf 51129237020685)) (node (lf 1548469) (lf 918829991696367662) (lf 1548469) (lf 1548469)) (node (lf 1126021967398977738) (lf 1130517864806744072) (lf 1126021967398977738) (lf 1126021967398977738))) (node (node (lf 40134926016521) (lf 3178789) (lf 891794095985967124) (lf 40134926016521)) (node (lf 2751782921) (lf 1008901980485607470) (lf 1153052360450097232) (lf 2751782921)) (node (lf 57730333745223) (lf 7527082315773431414812) (lf 57730333745223) (lf 57730333745223)) (node (lf 1892547) (lf 138004279394336) (lf 1892547) (lf 1892547))) (node (node (lf 6346382602072256233604) (lf 3227993) (lf 1107993268392067104) (lf 6346382602072256233604)) (node (lf 4228243495) (lf 1144031961552699459) (lf 4228243495) (lf 4228243495)) (node (lf 8707854107422429315212) (lf 8264925065921484406828) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 16040943787) (lf 1130533262801600592) (lf 16040943787) (lf 16040943787))) (node (node (lf 10182836931262867980292) (lf 878287698908119056) (lf 1062939679261392932) (lf 10182836931262867980292)) (node (lf 31339772698647) (lf 7527082309176361648144) (lf 31339772698647) (lf 31339772698647)) (node (lf 102762974708232082422267924) (lf 9298122879135705120814) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 139104664576213) (lf 9076545756577952743432) (lf 139104664576213) (lf 139104664576213)))) (node (node (node (lf 1597579) (lf 3187075) (lf 6051207674188580175886) (lf 1597579)) (node (lf 14899396750) (lf 1134992876326379548) (lf 9076689904751377694788) (lf 14899396750)) (node (lf 17181409464) (lf 954863186761908278) (lf 17181409464) (lf 17181409464)) (node (lf 14832804045) (lf 1130538755796418572) (lf 14832804045) (lf 14832804045))) (node (node (lf 110512261111941) (lf 3408183) (lf 747680007421476886) (lf 110512261111941)) (node (lf 92919941079177) (lf 1144021519816441908) (lf 1153056760375722092) (lf 92919941079177)) (node (lf 128107132035271) (lf 9298077833243826683932) (lf 128107132035271) (lf 128107132035271)) (node (lf 7852564549) (lf 1130538757407031332) (lf 7852564549) (lf 7852564549))) (node (node (lf 11745222795) (lf 3514795) (lf 129749620555808) (lf 11745222795)) (node (lf 3154485289) (lf 900803498022076432) (lf 3154485289) (lf 3154485289)) (node (lf 12322920488879407022094) (lf 9297978762848117375020) (lf 12322920488879407022094) (lf 12322920488879407022094)) (node (lf 9298226494919463764140) (lf 140754334580840) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 117110136348821) (lf 954870333050617872) (lf 8707691956389057855526) (lf 117110136348821)) (node (lf 828762948696850582) (lf 7822338300747308433424) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 65426915254355) (lf 9371909858729212428340) (lf 65426915254355) (lf 65426915254355)) (node (lf 13798700558169410289718) (lf 1153029265873731592) (lf 13798700558169410289718) (lf 13798700558169410289718)))) (node (node (node (lf 10000343173) (lf 3227913) (lf 882783598196326414) (lf 10000343173)) (node (lf 88255274414894044227608610) (lf 918841537642201128) (lf 9076861041537218084932) (lf 88255274414894044227608610)) (node (lf 97926681115943860034904130) (lf 1144030863786229844) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 1843423) (lf 1130494775867523092) (lf 1843423) (lf 1843423))) (node (node (lf 13624254603) (lf 3227973) (lf 882795691481792544) (lf 13624254603)) (node (lf 3154485291) (lf 954873085252239432) (lf 3154485291) (lf 3154485291)) (node (lf 876619) (lf 7379481348182792060968) (lf 876619) (lf 876619)) (node (lf 7047274567) (lf 138001058037816) (lf 7047274567) (lf 7047274567))) (node (node (lf 44532435656717) (lf 3309941) (lf 747687704002871332) (lf 44532435656717)) (node (lf 16308953267) (lf 9297861653864642740240) (lf 16308953267) (lf 16308953267)) (node (lf 6510223433) (lf 8265105209906579554348) (lf 6510223433) (lf 6510223433)) (node (lf 139654017630382) (lf 9076428662987640897544) (lf 139654017630382) (lf 139654017630382))) (node (node (lf 10268893331) (lf 107213659242536) (lf 8707800042780114944038) (lf 10268893331)) (node (lf 1515703) (lf 819740904289386524) (lf 1515703) (lf 1515703)) (node (lf 135804116066455) (lf 7896125307828606435400) (lf 135804116066455) (lf 135804116066455)) (node (lf 17249001657) (lf 8781713103371979554824) (lf 17249001657) (lf 17249001657)))) (node (node (node (lf 2617368583) (lf 3178773) (lf 7305649324896429572116) (lf 2617368583)) (node (lf 88859811084653856798556166) (lf 954870334929666092) (lf 8707908146763358076998) (lf 88859811084653856798556166)) (node (lf 6912794631) (lf 7527046286976412385308) (lf 6912794631) (lf 6912794631)) (node (lf 1153045214564942032) (lf 1130512368188047382) (lf 1153045214564942032) (lf 1153045214564942032))) (node (node (lf 86321394720907) (lf 3359055) (lf 882806686598234144) (lf 86321394720907)) (node (lf 95119232770189) (lf 1135019264605519939) (lf 95119232770189) (lf 95119232770189)) (node (lf 100344827939109294114947084) (lf 7822338313941447966760) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 15503777959) (lf 1130538759554515012) (lf 15503777959) (lf 15503777959))) (node (node (lf 1204243) (lf 3506557) (lf 7674728330355460833316) (lf 1204243)) (node (lf 101716973625493) (lf 7822194185559232315408) (lf 101716973625493) (lf 101716973625493)) (node (lf 14295916691) (lf 8264961095818015064110) (lf 14295916691) (lf 14295916691)) (node (lf 16577880275) (lf 140746615422984) (lf 16577880275) (lf 16577880275))) (node (node (lf 101715094462601) (lf 116559172534356) (lf 7674728341350577111096) (lf 101715094462601)) (node (lf 516123) (lf 1008898685709058088) (lf 516123) (lf 516123)) (node (lf 761939) (lf 9298122900026426048596) (lf 761939) (lf 761939)) (node (lf 2056427) (lf 7305649320498383061004) (lf 2056427) (lf 2056427))))) (node (node (node (node (lf 77978150488493595035746308) (lf 1153061709118619870) (lf 9002947933666353479692) (lf 77978150488493595035746308)) (node (lf 103914386137229) (lf 878301993364799516) (lf 9003074058645175894072) (lf 103914386137229)) (node (lf 12685058221) (lf 1135002773810544686) (lf 12685058221) (lf 12685058221)) (node (lf 8389402717) (lf 1130534357481406472) (lf 8389402717) (lf 8389402717))) (node (node (lf 9740205152082650513412) (lf 3309861) (lf 9002947938064399990804) (lf 9740205152082650513412)) (node (lf 57727112241161) (lf 1144021519413788718) (lf 140753058463832) (lf 57727112241161)) (node (lf 57729796874309) (lf 9371756723147742019612) (lf 57729796874309) (lf 57729796874309)) (node (lf 1925283) (lf 135248185573408) (lf 1925283) (lf 1925283))) (node (node (lf 7527046286980775231620) (lf 3359067) (lf 1044943972181000224) (lf 7527046286980775231620)) (node (lf 7449468943) (lf 1135030264486920288) (lf 7449468943) (lf 7449468943)) (node (lf 7449747527) (lf 7379508371979579588652) (lf 7449747527) (lf 7449747527)) (node (lf 8389501029) (lf 140754334384208) (lf 8389501029) (lf 8389501029))) (node (node (lf 86321931657363) (lf 783715955024183312) (lf 140748494929956) (lf 86321931657363)) (node (lf 34638307581975) (lf 7379517363785671557136) (lf 34638307581975) (lf 34638307581975)) (node (lf 117112149942421) (lf 9372080992216517935150) (lf 117112149942421) (lf 117112149942421)) (node (lf 16443547829) (lf 828737104132898824) (lf 16443547829) (lf 16443547829)))) (node (node (node (lf 1089541) (lf 3285391) (lf 6789140487533087719438) (lf 1089541)) (node (lf 158336117121040) (lf 774711505823563816) (lf 8707800059272789360708) (lf 158336117121040)) (node (lf 565315) (lf 954873082366558280) (lf 565315) (lf 565315)) (node (lf 14832738461) (lf 1130493675953225742) (lf 14832738461) (lf 14832738461))) (node (node (lf 110512261243017) (lf 3277113) (lf 828744800714293270) (lf 110512261243017)) (node (lf 128104447402121) (lf 954863182198366262) (lf 128104447402121) (lf 128104447402121)) (node (lf 114912455598217) (lf 9371900838335818137628) (lf 114912455598217) (lf 114912455598217)) (node (lf 15638241477) (lf 1130512369261789222) (lf 15638241477) (lf 15638241477))) (node (node (lf 9346855575561) (lf 3342691) (lf 1108013059601661984) (lf 9346855575561)) (node (lf 385041) (lf 1008889889079164944) (lf 385041) (lf 385041)) (node (lf 663629) (lf 7896107278036934131756) (lf 663629) (lf 663629)) (node (lf 909415) (lf 1108015258960576620) (lf 909415) (lf 909415))) (node (node (lf 7822230218758660702340) (lf 1008913528579162128) (lf 7305793449980110340134) (lf 7822230218758660702340)) (node (lf 1107986125593821334) (lf 9298113855443775946768) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 65426915254295) (lf 7896107283534492270646) (lf 65426915254295) (lf 65426915254295)) (node (lf 17114783975) (lf 8707754990291166740488) (lf 17114783975) (lf 17114783975)))) (node (node (node (lf 11074117765) (lf 3457291) (lf 9002947934765865107470) (lf 11074117765)) (node (lf 99517413531813) (lf 1008898686447255592) (lf 8560226107782356140102) (lf 99517413531813)) (node (lf 97926681115943859833552900) (lf 1135030261601239136) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1843297) (lf 1130517865612050452) (lf 1843297) (lf 1843297))) (node (node (lf 1155085) (lf 3162439) (lf 1044925280483049504) (lf 1155085)) (node (lf 11745452171) (lf 1008916280780783688) (lf 11745452171) (lf 11745452171)) (node (lf 15772246155) (lf 7527082322370501181480) (lf 15772246155) (lf 15772246155)) (node (lf 7986798663) (lf 1130537659237564472) (lf 7986798663) (lf 7986798663))) (node (node (lf 5435957257) (lf 3252619) (lf 9002758795676143108132) (lf 5435957257)) (node (lf 31339638464533) (lf 6715371526736136437776) (lf 31339638464533) (lf 31339638464533)) (node (lf 123709085556937) (lf 9371954890327439704108) (lf 123709085556937) (lf 123709085556937)) (node (lf 909421) (lf 9002677715489687502856) (lf 909421) (lf 909421))) (node (node (lf 12282175639) (lf 95668451606574) (lf 1071947978161979430) (lf 12282175639)) (node (lf 12416622761) (lf 963856092365504540) (lf 12416622761) (lf 12416622761)) (node (lf 1108003719927611542) (lf 9298122893429356281928) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 16443580601) (lf 1153052355618258952) (lf 16443580601) (lf 16443580601)))) (node (node (node (lf 4765048839) (lf 3162391) (lf 9002749779680795328532) (lf 4765048839)) (node (lf 100617059360903) (lf 1008900885470511148) (lf 1062963868517204048) (lf 100617059360903)) (node (lf 963880284776317062) (lf 9297933718055750565916) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 942181) (lf 1130537656955863062) (lf 942181) (lf 942181))) (node (node (lf 112710479093899) (lf 3490127) (lf 1044936275599491104) (lf 112710479093899)) (node (lf 130304812884133) (lf 963886874261880899) (lf 130304812884133) (lf 130304812884133)) (node (lf 112713566560397) (lf 9371864816135868874792) (lf 112713566560397) (lf 112713566560397)) (node (lf 7047028777) (lf 1130531063107223622) (lf 7047028777) (lf 7047028777))) (node (node (lf 82814444134824463330082835) (lf 3408255) (lf 891802892078989348) (lf 82814444134824463330082835)) (node (lf 134702859460773) (lf 9371720687753653223440) (lf 134702859460773) (lf 134702859460773)) (node (lf 1744981) (lf 7822320302841473335342) (lf 1744981) (lf 1744981)) (node (lf 2007157) (lf 8707601867903835865096) (lf 2007157) (lf 2007157))) (node (node (lf 101165338640532) (lf 117660831645782) (lf 8560181064089500958776) (lf 101165338640532)) (node (lf 2056381) (lf 810742501127651372) (lf 2056381) (lf 2056381)) (node (lf 680011) (lf 9372081019704308629600) (lf 680011) (lf 680011)) (node (lf 14020088513050138345532) (lf 7305658327697637818380) (lf 14020088513050138345532) (lf 14020088513050138345532))))) (node (node (node (node (lf 1335429) (lf 17249067261) (lf 1071933684510818316) (lf 1335429)) (node (lf 120958896808084) (lf 918841536836894748) (lf 1153052358839484472) (lf 120958896808084)) (node (lf 16980091053) (lf 918833290231250996) (lf 16980091053) (lf 16980091053)) (node (lf 6241820701) (lf 1130484879725854732) (lf 6241820701) (lf 6241820701))) (node (node (lf 92918464454791) (lf 3227943) (lf 9076861015148939018260) (lf 92918464454791)) (node (lf 31338833158153) (lf 954870335466537012) (lf 140753326932056) (lf 31338833158153)) (node (lf 57729259970569) (lf 8264961085922410414108) (lf 57729259970569) (lf 57729259970569)) (node (lf 8929278100447367282850) (lf 1130511269615927332) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 3154255887) (lf 3490139) (lf 114355115524128) (lf 3154255887)) (node (lf 131403384971431) (lf 1144052852273938499) (lf 131403384971431) (lf 131403384971431)) (node (lf 5033746447) (lf 8264952087519248678956) (lf 5033746447) (lf 5033746447)) (node (lf 68726792233005) (lf 138005084799064) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 117108525670547) (lf 819744752043212816) (lf 9076861023945032040484) (lf 117108525670547)) (node (lf 93696104730988573316399126) (lf 8264961079325340647440) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 1098999269653364932) (lf 7896107282434980642868) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 2023543) (lf 9076626821371245559816) (lf 2023543) (lf 2023543)))) (node (node (node (lf 4630585349) (lf 3350935) (lf 8560027918612425900046) (lf 4630585349)) (node (lf 1351843) (lf 878297596123529256) (lf 1153035866970128452) (lf 1351843)) (node (lf 1614019) (lf 1144024266716463176) (lf 1614019) (lf 1614019)) (node (lf 6510338135) (lf 1130512367651176462) (lf 6510338135) (lf 6510338135))) (node (node (lf 7379454317793297612932) (lf 3440955) (lf 891795195497594902) (lf 7379454317793297612932)) (node (lf 128105521160329) (lf 1008913531129298998) (lf 128105521160329) (lf 128105521160329)) (node (lf 936859236700815496) (lf 9298167905236374257692) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 15906676901) (lf 1130533259983028262) (lf 15906676901) (lf 15906676901))) (node (node (lf 44531361898505) (lf 3309929) (lf 140753326932000) (lf 44531361898505)) (node (lf 335889) (lf 6420169578360718196752) (lf 335889) (lf 335889)) (node (lf 5436416017) (lf 7822338316140471222316) (lf 5436416017) (lf 5436416017)) (node (lf 8523735147) (lf 1130538762373087342) (lf 8523735147) (lf 8523735147))) (node (node (lf 47832446984211) (lf 1135014318145765392) (lf 7674737338654227218470) (lf 47832446984211)) (node (lf 1405154423445291048) (lf 9371909838938003128336) (lf 1405154423445291048) (lf 1405154423445291048)) (node (lf 65426780905495) (lf 8265060179407863906358) (lf 65426780905495) (lf 65426780905495)) (node (lf 16577650871) (lf 8707800026287440527368) (lf 16577650871) (lf 16577650871)))) (node (node (node (lf 13221798021) (lf 3244301) (lf 9076861011850404134926) (lf 13221798021)) (node (lf 8412526040113757855906) (lf 1144006675268616232) (lf 9076734941847163109446) (lf 8412526040113757855906)) (node (lf 117111747289221) (lf 7527028272577902870556) (lf 117111747289221) (lf 117111747289221)) (node (lf 12986944728738600517664) (lf 1130534358286712852) (lf 12986944728738600517664) (lf 12986944728738600517664))) (node (node (lf 42334217707533) (lf 3293511) (lf 1107975676205760544) (lf 42334217707533)) (node (lf 3020251173) (lf 1144024269602144328) (lf 3020251173) (lf 3020251173)) (node (lf 59928820162629) (lf 7896026211044618059816) (lf 59928820162629) (lf 59928820162629)) (node (lf 16577798375) (lf 1130512371275055172) (lf 16577798375) (lf 16577798375))) (node (node (lf 114908697059465) (lf 3449251) (lf 7305739405685070168100) (lf 114908697059465)) (node (lf 93089501971846011145191444) (lf 8264898028930557345808) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 123159329734856) (lf 7822230230848925761582) (lf 123159329734856) (lf 123159329734856)) (node (lf 7315726417) (lf 882780298318970888) (lf 7315726417) (lf 7315726417))) (node (node (lf 12282159251) (lf 98966247596084) (lf 1153049059096592422) (lf 12282159251)) (node (lf 12416622745) (lf 774711505085366312) (lf 12416622745) (lf 12416622745)) (node (lf 48934106603593) (lf 8265096220299510841420) (lf 48934106603593) (lf 48934106603593)) (node (lf 135256306679992) (lf 675616915825278988) (lf 135256306679992) (lf 135256306679992)))) (node (node (node (lf 13355786375) (lf 3391773) (lf 9002758786880050085908) (lf 13355786375)) (node (lf 8486322021408760414342) (lf 1135001672419401772) (lf 140751447720016) (lf 8486322021408760414342)) (node (lf 1646665) (lf 7379481341585722294300) (lf 1646665) (lf 1646665)) (node (lf 106994141370981130044981282) (lf 137999849668640) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 112709673787525) (lf 3473749) (lf 1107986671322202144) (lf 112709673787525)) (node (lf 1062952877763674276) (lf 1135023662652096579) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 130306960662733) (lf 9298167911833444024360) (lf 130306960662733) (lf 130306960662733)) (node (lf 128108608430249) (lf 1130538759688732742) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 12013723795) (lf 3539327) (lf 936838888352776228) (lf 12013723795)) (node (lf 9002857885867424759972) (lf 7527055287578597376016) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 51133264076869) (lf 9371846805035894243374) (lf 51133264076869) (lf 51133264076869)) (node (lf 68727329169461) (lf 7231871349203642138632) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 237595) (lf 138549405089916) (lf 9076689898154307928120) (lf 237595)) (node (lf 137451571396778) (lf 954857689203769388) (lf 137451571396778) (lf 137451571396778)) (node (lf 1810635) (lf 1130481580922486792) (lf 1810635) (lf 1810635)) (node (lf 9445872513900345000124) (lf 7231952416195958210572) (lf 9445872513900345000124) (lf 9445872513900345000124))))) (node (node (node (node (lf 1335431) (lf 2105597) (lf 1153051256375050252) (lf 1335431)) (node (lf 1228942) (lf 963877533110681628) (lf 8560181070686570725444) (lf 1228942)) (node (lf 8523341871) (lf 1135006072345428020) (lf 8523341871) (lf 8523341871)) (node (lf 15101305045) (lf 137998105247756) (lf 15101305045) (lf 15101305045))) (node (node (lf 84122371432581) (lf 3457325) (lf 7305649325995941199894) (lf 84122371432581)) (node (lf 7046897705) (lf 1008913530995081268) (lf 9076870070726705397868) (lf 7046897705)) (node (lf 99135754527527676485861384) (lf 8265042150715703230492) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 7047258181) (lf 1130531060825522212) (lf 7047258181) (lf 7047258181))) (node (node (lf 96216999387275) (lf 3408225) (lf 1098992666072973344) (lf 96216999387275)) (node (lf 130853629149350) (lf 774702708455473168) (lf 130853629149350) (lf 130853629149350)) (node (lf 12322920488879407054918) (lf 7527091331768779194412) (lf 12322920488879407054918) (lf 12322920488879407054918)) (node (lf 1135037413930598604) (lf 1130533264412213352) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 117108257235077) (lf 900827137522073616) (lf 7305739406784581795878) (lf 117108257235077)) (node (lf 135802102669479) (lf 7896107262643771342864) (lf 135802102669479) (lf 135802102669479)) (node (lf 9003002017000365523092) (lf 7896161325630509187124) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 69826975031351) (lf 8560172030501967134728) (lf 69826975031351) (lf 69826975031351)))) (node (node (node (lf 2483200005) (lf 3514795) (lf 747675609374965774) (lf 2483200005)) (node (lf 1351717) (lf 900812295390167080) (lf 1098986069003272260) (lf 1351717)) (node (lf 1613893) (lf 1135019266484961356) (lf 1613893) (lf 1613893)) (node (lf 8523604055) (lf 1130538755930636302) (lf 8523604055) (lf 8523604055))) (node (node (lf 1006739467) (lf 3350935) (lf 1071939182068957206) (lf 1006739467)) (node (lf 8560118005452542083208) (lf 1144021519950659638) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 1044949476249731208) (lf 7895981175048344272936) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 9003074085041038983332) (lf 140754334040102) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 18143082815497) (lf 3457393) (lf 140753998102560) (lf 18143082815497)) (node (lf 3691405331) (lf 7526974222785304559632) (lf 3691405331) (lf 3691405331)) (node (lf 5436448841) (lf 9371864818334892130348) (lf 5436448841) (lf 5436448841)) (node (lf 139654017663206) (lf 140754334695542) (lf 139654017663206) (lf 139654017663206))) (node (node (lf 1252047979033059346) (lf 89620667891740) (lf 8781541983078813581350) (lf 1252047979033059346)) (node (lf 101717107974313) (lf 756690509506084892) (lf 101717107974313) (lf 101717107974313)) (node (lf 103367511432038389123694614) (lf 9298167919530025418806) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 17249001717) (lf 1098953083654438920) (lf 17249001717) (lf 17249001717)))) (node (node (node (lf 1543577607) (lf 3244303) (lf 1107966880112705556) (lf 1543577607)) (node (lf 1368103) (lf 819749701120606252) (lf 1071965570348023878) (lf 1368103)) (node (lf 8412670172895966150788) (lf 6420241642551826022428) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 141302345490641) (lf 140754333892628) (lf 141302345490641) (lf 141302345490641))) (node (node (lf 81000833945388945089052676) (lf 3391821) (lf 91265370996768) (lf 81000833945388945089052676)) (node (lf 7315234853) (lf 963882483530252364) (lf 7315234853) (lf 7315234853)) (node (lf 59928551661581) (lf 7896107275837910876200) (lf 59928551661581) (lf 59928551661581)) (node (lf 16040911047) (lf 1130531062973005892) (lf 16040911047) (lf 16040911047))) (node (node (lf 936828446616682632) (lf 3391869) (lf 8707691955289546227748) (lf 936828446616682632)) (node (lf 99517816152213) (lf 6641602564839673528336) (lf 99517816152213) (lf 99517816152213)) (node (lf 1008921229187940496) (lf 7379517380278345973806) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 1657385143260479568) (lf 1044909887320227848) (lf 1657385143260479568) (lf 1657385143260479568))) (node (node (lf 14429905047) (lf 109964250251336) (lf 9076870032243798425638) (lf 14429905047)) (node (lf 12416524441) (lf 900812294651969576) (lf 12416524441) (lf 12416524441)) (node (lf 1549287205854937160) (lf 9371909871923351961676) (lf 1549287205854937160) (lf 1549287205854937160)) (node (lf 1040507) (lf 1062926485121400844) (lf 1040507) (lf 1040507)))) (node (node (node (lf 11208417415) (lf 3178785) (lf 828743701202665492) (lf 11208417415)) (node (lf 31338833174565) (lf 1144021519279570988) (lf 9003074071839315427408) (lf 31338833174565)) (node (lf 40136939708425) (lf 8264925057125391384604) (lf 40136939708425) (lf 40136939708425)) (node (lf 1876163) (lf 138001997414432) (lf 1876163) (lf 1876163))) (node (node (lf 95118293049477) (lf 3473751) (lf 1044942872669356064) (lf 95118293049477)) (node (lf 1062952877763625100) (lf 1008923970718318659) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 8707854109071898132676) (lf 7379481350381815316524) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 7449976939) (lf 114355115524123) (lf 7449976939) (lf 7449976939))) (node (node (lf 29139004465171) (lf 83572547936272) (lf 9002947946860493013028) (lf 29139004465171)) (node (lf 9002857885867424645268) (lf 9297942718657935556624) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 64327135043605) (lf 9371864819434403758126) (lf 64327135043605) (lf 64327135043605)) (node (lf 13724904574675183108148) (lf 8560036922513145774088) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 18143888187405) (lf 139651064201342) (lf 9002947957855609290808) (lf 18143888187405)) (node (lf 8389107765) (lf 1144008873553674284) (lf 8389107765) (lf 8389107765)) (node (lf 2056415) (lf 1130494775062216712) (lf 2056415) (lf 2056415)) (node (lf 14093884496544902529118) (lf 7305793435686459179020) (lf 14093884496544902529118) (lf 14093884496544902529118)))))) (node (node (node (node (node (lf 155655) (lf 141304358887647) (lf 8707754992490189996044) (lf 155655)) (node (lf 85837127663781805736280084) (lf 878297595318222876) (lf 1098979471933505592) (lf 85837127663781805736280084)) (node (lf 1548461) (lf 954858788715397166) (lf 1548461) (lf 1548461)) (node (lf 1810525) (lf 137997836812296) (lf 1810525) (lf 1810525))) (node (node (lf 9740061023700435124228) (lf 3195173) (lf 8560181044298291658772) (lf 9740061023700435124228)) (node (lf 7046766631) (lf 1008913530592428078) (lf 1062977062656868440) (lf 7046766631)) (node (lf 48933166964745) (lf 7822230220953321111580) (lf 48933166964745) (lf 48933166964745)) (node (lf 1892515) (lf 138004547862560) (lf 1892515) (lf 1892515))) (node (node (lf 7526974222789667537028) (lf 3277145) (lf 140750642249760) (lf 7526974222789667537028)) (node (lf 3154436111) (lf 1144031966183538774) (lf 3154436111) (lf 3154436111)) (node (lf 8707854109071898083468) (lf 9297942734051098345516) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 1941613) (lf 1130534362313244752) (lf 1941613) (lf 1941613))) (node (node (lf 10182981046450943836164) (lf 756694357259911184) (lf 1071946878650351652) (lf 10182981046450943836164)) (node (lf 65424767508519) (lf 7822230214356251344912) (lf 65424767508519) (lf 65424767508519)) (node (lf 102762974726246480931749908) (lf 9371909855430677545006) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 16980549861) (lf 7231952413996934955016) (lf 16980549861) (lf 16980549861)))) (node (node (node (lf 1335443) (lf 3195139) (lf 738668406630514702) (lf 1335443)) (node (lf 53328528777233) (lf 1135014318951071772) (lf 1153030369411907652) (lf 53328528777233)) (node (lf 2097340) (lf 963870386016665654) (lf 2097340) (lf 2097340)) (node (lf 16980353237) (lf 140746884603916) (lf 16980353237) (lf 16980353237))) (node (node (lf 92919001391241) (lf 3424567) (lf 8781397859094644441110) (lf 92919001391241)) (node (lf 128104447402149) (lf 900819985864613942) (lf 1153055660998295662) (lf 128104447402149)) (node (lf 114912455614601) (lf 9371864809538799108124) (lf 114912455614601) (lf 114912455614601)) (node (lf 7852564517) (lf 140754334023716) (lf 7852564517) (lf 7852564517))) (node (node (lf 11745222791) (lf 3162467) (lf 134148203937824) (lf 11745222791)) (node (lf 3154485265) (lf 918817896531591184) (lf 3154485265) (lf 3154485265)) (node (lf 12322920488879004368910) (lf 9371765739143089799212) (lf 12322920488879004368910) (lf 12322920488879004368910)) (node (lf 1135037413527748780) (lf 1130534364192292972) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 6641530511650192507012) (lf 963849490866397200) (lf 8781478932684030279718) (lf 6641530511650192507012)) (node (lf 1107986675685277862) (lf 7896125277042280857616) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 52232775721031) (lf 9298167918430513791028) (lf 52232775721031) (lf 52232775721031)) (node (lf 13798732086115580952630) (lf 7674737322161552801800) (lf 13798732086115580952630) (lf 13798732086115580952630)))) (node (node (node (lf 11074084997) (lf 3260681) (lf 891790797451083790) (lf 11074084997)) (node (lf 88255274378863047984037892) (lf 954855485616750627) (lf 1153051260133146692) (lf 88255274378863047984037892)) (node (lf 97926090784102505085681668) (lf 1008923974476496982) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 17114587351) (lf 1130504671472320532) (lf 17114587351) (lf 17114587351))) (node (node (lf 11476787339) (lf 3260741) (lf 891802890870751264) (lf 11476787339)) (node (lf 11745468587) (lf 963880282359513160) (lf 11745468587) (lf 11745468587)) (node (lf 614411) (lf 7822203205952626606120) (lf 614411) (lf 614411)) (node (lf 7047274535) (lf 1130531062167699512) (lf 7047274535) (lf 7047274535))) (node (node (lf 5435957261) (lf 3342709) (lf 8560036937906308562980) (lf 5435957261)) (node (lf 8929043885775664726162) (lf 9371648630159615164432) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 53331750363153) (lf 9298122878036193493036) (lf 53331750363153) (lf 53331750363153)) (node (lf 1144045712696983726) (lf 1152998479547695112) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 100615582834835) (lf 94568939978796) (lf 9076734924254977064998) (lf 100615582834835)) (node (lf 101717107875993) (lf 900805697582202908) (lf 101717107875993) (lf 101717107875993)) (node (lf 1108007568553951430) (lf 7896161336625625464904) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 16577798329) (lf 9003074032256896827400) (lf 16577798329) (lf 16577798329)))) (node (node (node (lf 4764852231) (lf 3195157) (lf 7674584206371291693076) (lf 4764852231)) (node (lf 88859811120682653817520134) (lf 963864889196724268) (lf 9076861042636729712710) (lf 88859811120682653817520134)) (node (lf 98531217821732469624815622) (lf 7822194192156302082076) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 140752589668560) (lf 137998776336406) (lf 140752589668560) (lf 140752589668560))) (node (node (lf 95117487743115) (lf 3408207) (lf 891813885987192864) (lf 95117487743115)) (node (lf 130303739125925) (lf 1135019269370642508) (lf 130303739125925) (lf 130303739125925)) (node (lf 100344827939107644646129676) (lf 7896125290236420390952) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 9076870068535266164902) (lf 140754334285892) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 1543675923) (lf 3539325) (lf 882795692824231972) (lf 1543675923)) (node (lf 134702591025317) (lf 7895981161854204739600) (lf 134702591025317) (lf 134702591025317)) (node (lf 16309215443) (lf 9297978763947629002798) (lf 16309215443) (lf 16309215443)) (node (lf 16577880243) (lf 6125057697579801018376) (lf 16577880243) (lf 16577880243))) (node (node (lf 101715094446217) (lf 116558433779779) (lf 882806687940509752) (lf 101715094446217)) (node (lf 94905178124558540946620442) (lf 1134999475275661352) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 761931) (lf 9371909876321398472788) (lf 761931) (lf 761931)) (node (lf 2072701) (lf 7674584201973245181964) (lf 2072701) (lf 2072701))))) (node (node (node (node (lf 1106053) (lf 1153061709118554334) (lf 1153035863212032012) (lf 1106053)) (node (lf 121506572181645) (lf 900805692213452828) (lf 9076861034940148318264) (lf 121506572181645)) (node (lf 12685058205) (lf 1144009973065302062) (lf 12685058205) (lf 12685058205)) (node (lf 6510321693) (lf 1130537656016338952) (lf 6510321693) (lf 6510321693))) (node (node (lf 9740205152083120300038) (lf 3326245) (lf 1044916484390453268) (lf 9740205152083120300038)) (node (lf 3825541157) (lf 878301994975412276) (lf 1071986461069115480) (lf 3825541157)) (node (lf 44535120437257) (lf 7527091322972686172188) (lf 44535120437257) (lf 44535120437257)) (node (lf 1990851) (lf 138005219033120) (lf 1990851) (lf 1990851))) (node (node (lf 7527046286980976582788) (lf 3391835) (lf 1098987168514752544) (lf 7527046286980976582788)) (node (lf 25841409253391) (lf 1144037459110920259) (lf 25841409253391) (lf 25841409253391)) (node (lf 5436399631) (lf 7527082324569524437036) (lf 5436399631) (lf 5436399631)) (node (lf 8389501005) (lf 138004279394392) (lf 8389501005) (lf 8389501005))) (node (node (lf 99516071190675) (lf 878297594512916496) (lf 8781695104366632828964) (lf 99516071190675)) (node (lf 65424633159703) (lf 7527091316375616405520) (lf 65424633159703) (lf 65424633159703)) (node (lf 134705007206597) (lf 7527091336166825705524) (lf 134705007206597) (lf 134705007206597)) (node (lf 16443416757) (lf 8707691939896383438856) (lf 16443416757) (lf 16443416757)))) (node (node (node (lf 872488965) (lf 3293443) (lf 7305649321597894688782) (lf 872488965)) (node (lf 1297089471455658000) (lf 878296496611885096) (lf 8781587035567761784900) (lf 1297089471455658000)) (node (lf 581699) (lf 963880281621315656) (lf 581699) (lf 581699)) (node (lf 16980353181) (lf 1130494775464869902) (lf 16980353181) (lf 16980353181))) (node (node (lf 6198790635083801870468) (lf 3309881) (lf 8781478923887937257494) (lf 6198790635083801870468)) (node (lf 101716168319113) (lf 954870335600754742) (lf 101716168319113) (lf 101716168319113)) (node (lf 128106595131529) (lf 8265105201110486532124) (lf 128106595131529) (lf 128106595131529)) (node (lf 15638241445) (lf 1130517866820010022) (lf 15638241445) (lf 15638241445))) (node (node (lf 1140973581) (lf 3178857) (lf 1071986461069115424) (lf 1140973581)) (node (lf 3020234769) (lf 1134990678645768208) (lf 3020234769) (lf 3020234769)) (node (lf 5436448785) (lf 8265042159511796252716) (lf 5436448785) (lf 5436448785)) (node (lf 1040495) (lf 1130538762238869612) (lf 1040495) (lf 1040495))) (node (node (lf 7822230220957683957892) (lf 1134986279256350736) (lf 7674728331454972461094) (lf 7822230220957683957892)) (node (lf 1515577) (lf 9371900831738748370960) (lf 1515577) (lf 1515577)) (node (lf 65426781003847) (lf 8265042165009354391606) (lf 65426781003847) (lf 65426781003847)) (node (lf 17114783959) (lf 9002902895471056437256) (lf 17114783959) (lf 17114783959)))) (node (node (node (lf 13221601413) (lf 3522827) (lf 1044913185855569934) (lf 13221601413)) (node (lf 125905424130181) (lf 1008913530189774888) (lf 8707800060372300988486) (lf 125905424130181)) (node (lf 117111747322053) (lf 1144037460855996512) (lf 117111747322053) (lf 117111747322053)) (node (lf 53332690018337) (lf 137998642118676) (lf 53332690018337) (lf 53332690018337))) (node (node (lf 15944059559947) (lf 3211591) (lf 1062939679260966944) (lf 15944059559947)) (node (lf 15772016811) (lf 1135017065582231619) (lf 15772016811) (lf 15772016811)) (node (lf 1053954476615417994) (lf 7822230227550390878248) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 7986798631) (lf 1130538758749208632) (lf 7986798631) (lf 7986798631))) (node (node (lf 5436088337) (lf 3277175) (lf 9076545771971115532324) (lf 5436088337)) (node (lf 64325255864357) (lf 7379454313390888255504) (lf 64325255864357) (lf 64325255864357)) (node (lf 114912724066449) (lf 9372080991117006307372) (lf 114912724066449) (lf 114912724066449)) (node (lf 7449944145) (lf 738665108095631368) (lf 7449944145) (lf 7449944145))) (node (node (lf 14429659287) (lf 95667712712750) (lf 1098969576328855590) (lf 14429659287)) (node (lf 12416622745) (lf 1008892088639291420) (lf 12416622745) (lf 12416622745)) (node (lf 1108007568553853078) (lf 9371909869724328706120) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 17248886969) (lf 6051171644292049518604) (lf 17248886969) (lf 17248886969)))) (node (node (node (lf 9597689991) (lf 3277079) (lf 1153011674492731412) (lf 9597689991)) (node (lf 6715398561535624495238) (lf 1008900880973979692) (lf 1071971067906162768) (lf 6715398561535624495238)) (node (lf 1035937878814244998) (lf 9371720694350722990108) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 827459) (lf 1130538756467507222) (lf 827459) (lf 827459))) (node (node (lf 112711552835723) (lf 3375445) (lf 1062950674377408544) (lf 112711552835723)) (node (lf 130303739076749) (lf 963886881576763476) (lf 130303739076749) (lf 130303739076749)) (node (lf 121510062301381) (lf 7896161319033439420456) (lf 121510062301381) (lf 121510062301381)) (node (lf 13282128667113555558440) (lf 1130533262130511942) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 10134659219) (lf 3441023) (lf 8560181053094384680996) (lf 10134659219)) (node (lf 134702859460757) (lf 6641611572038928285712) (lf 134702859460757) (lf 134702859460757)) (node (lf 48933972369477) (lf 7896107279136445759534) (lf 48933972369477) (lf 48933972369477)) (node (lf 68727329415221) (lf 9002749773083725561864) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 828746454143238280) (lf 123156242301024) (lf 8707755016679445807160) (lf 828746454143238280)) (node (lf 1466539) (lf 819749700382408748) (lf 1466539) (lf 1466539)) (node (lf 104576584825608356753915930) (lf 137998775836694) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 114852565098911132447113276) (lf 747674509863337996) (lf 114852565098911132447113276) (lf 114852565098911132447113276))))) (node (node (node (node (lf 1597573) (lf 17249067233) (lf 1107962482066653196) (lf 1597573)) (node (lf 120958896808076) (lf 954848888547205148) (lf 9076897063737167347768) (lf 120958896808076)) (node (lf 16980091037) (lf 954862087250280500) (lf 16980091037) (lf 16980091037)) (node (lf 8389369933) (lf 1130494775330652172) (lf 8389369933) (lf 8389369933))) (node (node (lf 110510650499207) (lf 3260711) (lf 738672804677025814) (lf 110510650499207)) (node (lf 57728185999397) (lf 963869282075697204) (lf 1108016358136594520) (lf 57728185999397)) (node (lf 57730333810761) (lf 9297978754052024352796) (lf 57730333810761) (lf 57730333810761)) (node (lf 1876069) (lf 1130512369127571492) (lf 1876069) (lf 1876069))) (node (node (lf 3154239499) (lf 3539291) (lf 1044949469739221024) (lf 3154239499)) (node (lf 131403384971407) (lf 1144052856904466556) (lf 131403384971407) (lf 131403384971407)) (node (lf 7449862215) (lf 9297969755648862617644) (lf 7449862215) (lf 7449862215)) (node (lf 139104127639757) (lf 138005219033176) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 86321931657349) (lf 819734301515366416) (lf 1153051257985663012) (lf 86321931657349)) (node (lf 101717107957927) (lf 9297978747454954586128) (lf 101717107957927) (lf 101717107957927)) (node (lf 990909030104334484) (lf 7822338320538517733428) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 69826975260727) (lf 7305793433487435923464) (lf 69826975260727) (lf 69826975260727)))) (node (node (node (lf 1409392645) (lf 3416479) (lf 8781388847497343172622) (lf 1409392645)) (node (lf 1368227) (lf 810740295393411107) (lf 1044942872669519940) (lf 1368227)) (node (lf 1630403) (lf 954875281389813836) (lf 1630403) (lf 1630403)) (node (lf 794719) (lf 137998239465486) (lf 794719) (lf 794719))) (node (node (lf 7379454317793767399558) (lf 3473723) (lf 8560181045397803286550) (lf 7379454317793767399558)) (node (lf 828755251310133384) (lf 1135007172595253302) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 8560226109437932765320) (lf 9371954881531346681884) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 16443547845) (lf 1130534359494672422) (lf 16443547845) (lf 16443547845))) (node (node (lf 2214731791) (lf 3342697) (lf 1108016358136594464) (lf 2214731791)) (node (lf 1369119578441187344) (lf 6641530507245635469328) (lf 1369119578441187344) (lf 1369119578441187344)) (node (lf 794705) (lf 7896125292435443646508) (lf 794705) (lf 794705)) (node (lf 8523735087) (lf 140754334629998) (lf 8523735087) (lf 8523735087))) (node (node (lf 47832446984199) (lf 1144003925214478352) (lf 891803991590617126) (lf 47832446984199)) (node (lf 171527639580712) (lf 9298167898639304491024) (lf 171527639580712) (lf 171527639580712)) (node (lf 103367511432038939215151174) (lf 7896161326730020814902) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 140204310421687) (lf 9002947931467330224136) (lf 140204310421687) (lf 140204310421687)))) (node (node (node (lf 7231862348606289805445) (lf 3260685) (lf 882786895388737556) (lf 7231862348606289805445)) (node (lf 8412490009117514285188) (lf 1144021519011135528) (lf 1153035867104346182) (lf 8412490009117514285188)) (node (lf 7822338331541218279556) (lf 7822176177757792567324) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 12986944728738600452128) (lf 1130537656821645332) (lf 12986944728738600452128) (lf 12986944728738600452128))) (node (node (lf 24740957888517) (lf 3342663) (lf 140748494503968) (lf 24740957888517)) (node (lf 3020251149) (lf 954875276826345539) (lf 3020251149) (lf 3020251149)) (node (lf 44535388872717) (lf 8264961092519480180776) (lf 44535388872717) (lf 44535388872717)) (node (lf 15638257863) (lf 1130517868833275972) (lf 15638257863) (lf 15638257863))) (node (node (lf 114908697043081) (lf 3187075) (lf 7674674287159932289060) (lf 114908697043081)) (node (lf 93091568025198314593337364) (lf 9297915697060171284496) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 114912656949392) (lf 7896017207143898185774) (lf 114912656949392) (lf 114912656949392)) (node (lf 893033) (lf 891787497707929608) (lf 893033) (lf 893033))) (node (node (lf 14429642899) (lf 107214464548916) (lf 9003074048749571244070) (lf 14429642899)) (node (lf 12416524441) (lf 783718704340123688) (lf 12416524441) (lf 12416524441)) (node (lf 53332287348809) (lf 9298113888429124780108) (lf 53332287348809) (lf 53332287348809)) (node (lf 140753864818872) (lf 738667307118886924) (lf 140753864818872) (lf 140753864818872)))) (node (node (node (lf 10134610055) (lf 3473693) (lf 9076545763175022510100) (lf 10134610055)) (node (lf 8486322024707295297670) (lf 1135014320024813612) (lf 8707908152260916215888) (lf 8486322024707295297670)) (node (lf 44535120453701) (lf 7527055294175667142684) (lf 44535120453701) (lf 44535120453701)) (node (lf 1892581) (lf 107756703186971) (lf 1892581) (lf 1892581))) (node (node (lf 95118293082253) (lf 3359063) (lf 891820483057057824) (lf 95118293082253)) (node (lf 1062944631225090188) (lf 1135023667417153620) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 130306155323533) (lf 9371954888128416448552) (lf 130306155323533) (lf 130306155323533)) (node (lf 15638241449) (lf 140750776483867) (lf 15638241449) (lf 15638241449))) (node (node (lf 14161207443) (lf 107212852977692) (lf 8560226089090658467876) (lf 14161207443)) (node (lf 9002857885867424759956) (lf 7822203192758487072784) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 64327403610181) (lf 7822338317239982850094) (lf 64327403610181) (lf 64327403610181)) (node (lf 64328208916533) (lf 7305658325498614562824) (lf 64328208916533) (lf 64328208916533))) (node (node (lf 221203) (lf 138548666662979) (lf 936849883469054008) (lf 221203)) (node (lf 1548349) (lf 963864888458526764) (lf 1548349) (lf 1548349)) (node (lf 2056413) (lf 1130484879457419272) (lf 2056413) (lf 2056413)) (node (lf 9445872513899808129212) (lf 7305739392490930634764) (lf 9445872513899808129212) (lf 9445872513899808129212))))) (node (node (node (node (lf 1597575) (lf 17249050849) (lf 9076870017950147264524) (lf 1597575)) (node (lf 14899396750) (lf 1008892084880957468) (lf 8707755023276515573828) (lf 14899396750)) (node (lf 17248526521) (lf 1144013271600185396) (lf 17248526521) (lf 17248526521)) (node (lf 15101305037) (lf 1130531059214909452) (lf 15101305037) (lf 15101305037))) (node (node (lf 92918464454789) (lf 3211569) (lf 7674584207470803320854) (lf 92918464454789)) (node (lf 7046766601) (lf 1135006073083625524) (lf 1153052362329145452) (lf 7046766601)) (node (lf 114912455614661) (lf 7822338307344378200092) (lf 114912455614661) (lf 114912455614661)) (node (lf 7047258149) (lf 1130533259848810532) (lf 7047258149) (lf 7047258149))) (node (node (lf 9731956871) (lf 3440993) (lf 1107999865461932064) (lf 9731956871)) (node (lf 130853629149326) (lf 783709907710230544) (lf 130853629149326) (lf 130853629149326)) (node (lf 12322848423588385046542) (lf 7822239236948668891180) (lf 12322848423588385046542) (lf 12322848423588385046542)) (node (lf 1135037413930598572) (lf 1130534363923857512) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 117110136316053) (lf 918813493921603600) (lf 7674674288259443916838) (lf 117110136316053)) (node (lf 135802102669463) (lf 8265042144118633463824) (lf 135802102669463) (lf 135802102669463)) (node (lf 1098999269653250196) (lf 9298113875234985246772) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 13798732086116386390102) (lf 8707745983091911983112) (lf 13798732086116386390102) (lf 13798732086116386390102)))) (node (node (node (lf 4630683653) (lf 3383707) (lf 7674674275065304383502) (lf 4630683653)) (node (lf 29140078370853) (lf 900812289283219496) (lf 1107993268392230980) (lf 29140078370853)) (node (lf 46734412161093) (lf 1144026465739718732) (lf 46734412161093) (lf 46734412161093)) (node (lf 1040479) (lf 140754333843470) (lf 1040479) (lf 1040479))) (node (node (lf 80396297311661228071944203) (lf 3547567) (lf 9076861016248450646038) (lf 80396297311661228071944203)) (node (lf 1044936279962468488) (lf 918844280247222339) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 1663051) (lf 8264916056523206393896) (lf 1663051) (lf 1663051)) (node (lf 1892455) (lf 1130511270958104632) (lf 1892455) (lf 1892455))) (node (node (lf 1140957193) (lf 3482023) (lf 6789149506826970382372) (lf 1140957193)) (node (lf 12282405043) (lf 7822122127965194256400) (lf 12282405043) (lf 12282405043)) (node (lf 6510223437) (lf 7896161321232462676012) (lf 6510223437) (lf 6510223437)) (node (lf 1144045712696983726) (lf 630578716770140168) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 10256777044238822162438) (lf 85772108062748) (lf 9002902911963730853926) (lf 10256777044238822162438)) (node (lf 101717107974297) (lf 774704908015599644) (lf 101717107974297) (lf 101717107974297)) (node (lf 135804116164807) (lf 9371954895824997842998) (lf 135804116164807) (lf 135804116164807)) (node (lf 16577896681) (lf 1107960283043397640) (lf 16577896681) (lf 16577896681)))) (node (node (node (lf 2617319431) (lf 3424531) (lf 140747420729364) (lf 2617319431)) (node (lf 30239724216359) (lf 900827139401121836) (lf 1098987168514900038) (lf 30239724216359)) (node (lf 1630279) (lf 6641602571436743295004) (lf 1630279) (lf 1630279)) (node (lf 141302345474257) (lf 1130494776001740822) (lf 141302345474257) (lf 141302345474257))) (node (node (lf 81000834017446539126980612) (lf 3440973) (lf 1044926379994693664) (lf 81000834017446539126980612)) (node (lf 7315234829) (lf 1008918477656555596) (lf 7315234829) (lf 7315234829)) (node (lf 100344827939109294114947140) (lf 8265042157312772997160) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 16040911015) (lf 1130533261996294212) (lf 16040911015) (lf 16040911015))) (node (node (lf 114358941237388) (lf 3416479) (lf 9002839860469435924516) (lf 114358941237388)) (node (lf 134702322573477) (lf 6715389541134645952528) (lf 134702322573477) (lf 134702322573477)) (node (lf 5839167571) (lf 7527091332868290822190) (lf 5839167571) (lf 5839167571)) (node (lf 7986913395) (lf 1062924286098145288) (lf 7986913395) (lf 7986913395))) (node (node (lf 7896026202252887867526) (lf 112161126023244) (lf 1153052357631524902) (lf 7896026202252887867526)) (node (lf 516157) (lf 918826693161484328) (lf 516157) (lf 516157)) (node (lf 1549291054346977352) (lf 9298167931624653324364) (lf 1549291054346977352) (lf 1549291054346977352)) (node (lf 2072827) (lf 1107962482066194444) (lf 2072827) (lf 2072827)))) (node (node (node (lf 13355901063) (lf 3211553) (lf 8707691946493453205524) (lf 13355901063)) (node (lf 22542605918217) (lf 900827139535339566) (lf 9076861048134287851600) (lf 22542605918217)) (node (lf 48933703852103) (lf 9297942725255005323292) (lf 48933703852103) (lf 48933703852103)) (node (lf 1876131) (lf 114354578259995) (lf 1876131) (lf 1876131))) (node (node (lf 112710479093893) (lf 3490135) (lf 1062957271447273504) (lf 112710479093893)) (node (lf 1433647) (lf 1008923977362178134) (lf 1433647) (lf 1433647)) (node (lf 8117504253868195217548) (lf 7527055302971760164908) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 16040960235) (lf 138002668650576) (lf 16040960235) (lf 16040960235))) (node (node (lf 46731190509587) (lf 107212585435152) (lf 9076734923155465437220) (lf 46731190509587)) (node (lf 1499191) (lf 9371729694952907980816) (lf 1499191) (lf 1499191)) (node (lf 102762974726248130400632900) (lf 7896161322331974303790) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 13724936101521842143284) (lf 8707610875103090622472) (lf 13724936101521842143284) (lf 13724936101521842143284))) (node (node (lf 33537319477261) (lf 756694358065217564) (lf 9076734934150581715000) (lf 33537319477261)) (node (lf 4094009373) (lf 810743600639279150) (lf 4094009373) (lf 4094009373)) (node (lf 1728715) (lf 1130504670667014152) (lf 1728715) (lf 1728715)) (node (lf 14093884496544902398014) (lf 882782498684698636) (lf 14093884496544902398014) (lf 14093884496544902398014)))))))
set_option maxRecDepth 524288 in
private def p41305 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x69a393c02101da4b3a391c7270cf21c8a44ec963127e2272a1bc21302de4b3aa1ac0cb286717ec11154318d8a1bbaa17d1810f7a45f2a04c7bd2301043ea039415015a043ca04542d8d76096aa15c179005550a62c68604a8131024a048227284f0ccc5fc540986662efa805c0c10209043ea0a84ad014a02ac08749758c8a088a087c667086a5014311861d0c3e25d427c810f0cee19e4a04900aa84b0304084861f2809402e29d81432015508e46e895f11cd50863f08742848f08c401c82e1048d507e0b781aca83b0304094541b81820422a0cc16f282f03040154767a5d60fd43b38346a82b101ca03495d87ce25744ad52e1a5c21812a05c195281509de3718276a82720843334975886a187430f845c8cd30f6421446678cd217c433348bb92ea0f9c45f88baa8230e4ca07c96f114f2554453540d886a1adc22e86290b260852a05c6290429502640b873ca80f0f6421054058c8a1982a01c0c1020d5006467894192b225029ffc35b034d2016402873ca7fb08e4164802aa7f70e1c13353f985fe1d029fbc01d0d294f9e01993e6a7eb10bc0368466a7e7222c4a1c93912854fc619f83f4a7df08dc36f8694a7db099c9f5c74510814fa615486df00e609ca7a2c147029a3d129f3c231090609fc02f824727cb022c443c88727c7256442148a1929a22829f0c745125d4f7e04593dd919a4f6e4ab8840a7b30b1c18d53d79d9a0d3472b53d58afe4f4e4b088f392aa23ca9e8c04908b51d9634a87e30eca18129e7c05308b525764b588b0906f257441b891d0ca94f362168448a79722149e4c95711994f1e9e390df04f643329e3c293050e43029e2c38719a14f0e11882468fd31f6c3f453c1885a1a742468448a77f215444453bd83fa2f2a9ddc34d0d3e00f412453b98d3a124437753b7876a22444ab88a8a76b05bc0d453b38982182c27053b1839e192411253af8c96203a085c10b0022043a9d6c625089e13fa3dcc7e10c8e1ee440653ab8fc21ea440c880c8f231e443c28694a753100438a87ec89d3190c9d444e389c6179c27453a98fc2206c40747f78c561fda3b0c5370e5e4a120d8c7df0fea1fdc3b086b10d2906ae0d5801303614e9e11a80470d720d9c1578258817302e400780b6a74b014c22b48299086209e0068829104d4e8e38184cea73f01fc9cf53a18cae20049adc96912350026004800126b54e7e21b85c50dc211ca9cec6af054e1bea9cdc23707360aac13a539981224e5e2ee9359108d4e5634f8246a7272f5c39b8be8a7230c6499a86e5271f10dc0ee84728b1f162c2c78604905b1b6413a4825915222b4412882d129224cc9c6c7a50cda1bba9aec00900024d729c5c78f0fa94e2621b84a50dae11c29c3c33f074d4e1602981aca707014c2c981aca7034da4455537f92ae24ba9bec82d120e17729bdc16f03bd20463f08810a6f324e44565377886a08d402a802aa6eb158c302537386be0db41fa53718ada1772987c4a126c513e635984f908b925160038001261d219e4ac8866906320c44a2536f9c7618129b6c6bb00aa11629b5c91911914c3e0c4930f0bb94da64ac8886a6cf16842ee5365894a4d8e36b9356a6c315e4616535f82e20fd2447c05106e206b241ac835111d21ae4858187106a21aa9aec69d0dde4c34225535b8bba4c4422553599272241a236c43708d94d5e21b846ea69f10dc9a753558c36183c6a552c38c721f743978525100223ae96188eaa6a74cac4ad53518fc209dc36f86e310214d3e372846ea69b1b8c13a534b846e09da9a4c41325592396472896b12354d1e0d1819500554d160c8819d00554d0e163831ea55b18a495653418c4a165a99fd31b17794cf621b8472a6774c7c32b5339886e4cde3728472a66b08dc3728276a66710242135331918a21564a68854a65f102c213532d87b20f6c5f4532b92d62392434c93910d14c3e9878866a6531f7c3fb532792b2230a992c6e504e94c8e48d88f792d623da990c875123920ee41d88eaa63f4aec48e48ff924a23fa41cc83911f54c76453895511d14c6e31693198812085a98bc8c91232223298ac40725d14c4e2ee931191864c3e4ac8902820718b4081530b8c5e4c2a986c8c312b224c2985c417042d4c2697e93078dfe1c7a982c8a312aa2582981c6db0e794c06163831ca5ff1a0c344873ca5fb19dc33c873ca5f720f44b252f9819a1c1c974493d907624f296bc3ff25ad4bde4b4895aa5eb1f7431f872f0ff94bce2038420a5e30f5c21052ef879e4aca976c0ff042d4bae11c823b07e94ba616382f8a5cf044411152e58fbe105438d87f8a5971f6c965487592be21d2971c12704454b860bb8220a5bf10e421d8604a5bb157c2dd52db82f61db42cc52d980fe11ba96bc61b0e221fb296ac33f058e10341fa52d383ea186c10352d1881e066410a52cf842e084c20781aca59b0f1c0f852cb8c361faa964c1cd04414b1e35b845aa58b22143a2c95711211d0e3a186810e89249e41289270ce94b0e49f8970a58307440f852bf82de00aa95ec5630b314aee4af895c92d325ac4b452b988420fa41d3483f92d225c441f883b12b623ac3f692b78bce148a95ac3cd256710142104103820621e62098216907b20f443c500ba0121d3480552b18a6e4abe31b8656a55b066c10a52ab815a07ca32dc4c909f9196632d85e30cb1) (ReplayFast.packedGroup 6 0x45d413c94f3a922532e03694caa9e345d48b58237055a1b6413a80b507460124022917f22ca419c2d48579185a30bc2b185970be2171a5ced15722ea2e74a77d14329d75244a74c6d100da16a41c394e1291d2e768ba842f046e0ab436c827504e60dfc1d181c703a645fc36685a929c2119c0339031173a02a4a744b9d973a2b2c04e811d0055538646a891912a252e63d2875f297151868ab916b085e427c03591750b5651848a186d1070a5382a30d4eb22d6427ca3091750b561bc437c823704ea51e4a76cbe306624bcc5fb54eba2d6427ca3091750b5612bc8b2806b085e53ac8a186d108ce23344ab89010bba15dca5c54eba8c202a48b5909f22ea16ac37886f9046e09d4a3c94e996a60cc49798b66a9cf059c2bc81bf0bba21c445e890aa8c3427c8b594612286455c1c286d100d610bca72d1750b56538623388d3127221bc0e05461a13e45ac11b82ad0db209d4a70917528f25182a71d06722ae45f41bc83511825538636c82ad046e09d484f916b22ea16aca3c8b9d213e45d42d58acb0db20ab411b827504e602740f6821d023a00ac0b883a929bf1f0c21454798f6a1732468c5a10b5251e40ef41878076059c2bc81fd030d2176033842f0b56119c0dd88d10016253442e8118a9bb10d422d54dba906119aa6cc6290425535e59d94d588120842a69d0c908424ad42048bc7287207f483354d1874a0fa421054cf807e15e40b3844b037e2304436c95710d911269cd84488ce319c433594cd870a099aa5fc4fb08b94fb621a804f27d919be337866d0cd616d4a2f838911aa52fc3d2435b86c60d6c1fa54cba91e520c048c233012152b61c38385295a45faa64c3690355531e060812b025153160b381bea9570bfc09454a9885e0e3ca2f949f2907520c46a5493826243229f6c4fb08b14e6e0a490c8889345dc22494a90ce219aca46917f2736450ca55805f070e4fb29e7c89112ae2104000539ba91a4f3c8ab82ab27354f3ea49916b22ea00044258849117a246448588af0db208dc34b83b706fe09d437c93cf297152de3d48694a94f0184a474449a2ee52a4224539b8f9a45f48ba917f046e1b6413a939b06fe427ca4a916b086e529c02e94b6a92b1b34a4a54c38b4211caa60c8bd12a524a64ac89290ce952fe48c8950a97b08dc13a4831906223224a4c957129152ee3da8472a96f00d4a3993e3011152a614d94aaa92b018421785ab08ce233446989571272210443794948187030c0155495811200140df547180420432224d17708925254a5591750d560004421884b1092256445e89191186242c44c94a9228608cc02f947122fa1efc048917ea8e31b5c9e784a122ca10b401a9470a79f10dc23893cf26cd52a68ba8001109622f448586d7086e1aac11b94b704ea1be423885a129521772a5cd17d0f9246029e7c56d279d52de0008849123222bca5ac37f076d4fee119805f01231b3c9fd408f8dfe1c82000c08f00020242a59c39d04e952c62168035089552be37f8740a94716842d5909f26f7078c9bd549380c2524c8ba4449a2ee525422491432956017c8ba86d7086e023c421884912b224644618899295e0e141c3909f22fe1714a5154af8466099c3679490a95b171484f4449889252ae8ab93998f9e4602224c23722f245d436b843708924c9437b86f908e216849cc8001005a00d404791651096116c45e856d121617729ccd399295315b48c087c922fa4f3e2bb857b22ca4f3c83347a7859e0fd2224d175046e1b5c21b837f0f4e427c1d08449294f4594250846e889300d4224809127c74f8c46144499d3210b401a844b089215e4048856d09ba419c4248fe702de246402588af00560ed4061834907ea529610681ae8f4f0dfc8ba805d011e210c420895912ae230c43694a522fe16b40e047a38f4e19cc3d154a58dae10dc3da94a38f7e11c48be84a122ca528601a9472a92b52548bb549f84661b44133549d8db24e6aa4dc233070a4fb69f6808ea9330c1c132549787962f8aa4ad17522d60184a49c08f109622f446b948f292352348bf548f885e1b342d48466a91b1f0c8c0548b8c960882a44c38f0f8a45faa43c9350ddd52161b481aca907246444c54818d321bbaa3fc2330da2121c21790312192088c098864b011e212c42488bd1232235c44c846704ca146c2d482ff22f645fca3ec6db0f761a243a3547ba79224baa3cc39f22fd51de1848264a8eb08cc3638674a8e710b435294718aee112a9e8c57722f9173e21b84a327a117362e685f90b9d51be040934ea8db158c2e5546b8af2112aa31d45f28c606faa33d467093645d2963c435258d519e4a4886d0d86519c3d2866d0dde24d448c884928d301740df80050119519e2d69174a8cb0e3ca2841bb885e119c0dd9463a882234aa30c5ab185d517e36685b508cd5176a188061126a516e046945992322122a2bc6e100ea11c2a2ac04302a2506aa29c06303754eee11893baa8a308cca2346eb92a22264119866d0dd61e7c13287fb289f0bfc3a1544d84660c1c1328119289722544a6885ca89308cc144826527d60232a23c6c700d2099aa22c43708d5510e1198167070a099c0df8897288324e4437437d80f611ba1bcc37d07d20de2992c081264950fe0e786490b9550f60cd86290b31252e33a879f125225644a5543b846a0134129543982de)) (q (ReplayFast.packedGroup 6 0x519c83381e302de4ee437791650d3645f41b49382a8ff08dca8347abaa1202dc24d829f28fe450ca4b87ab1121525e05b86c7086e0a7ca89951508e551fe11b9325073a45fc2d69496a66f505c21b80b70dd20aec0409336a8cf00c404653dba2fa1f2c8c05399a82e02dc7b591750dd2455c160939928fe427a9ccc0b709360a7ca4d9143046e4c94a86837f22fe4e649ed9466a937017405b849b053e4e6e363939b2935543637084372a194e669cc80b6a9470c64a87547f80fe10dc05b875122f61b742395417816e3dac8ba849b053e1ba48b584bb0d8a0184a0b951b22860aec1198cdd0b5245fca3f906700620234424891911320994184917b0db62012a3fc0b7053e126c66e85a922fe16ac84f839f2a36450c03094a300ee51faa8dc061016e126c8bb948f29fb53f48bf55198b56119aa0bcf6b22d602dc8ba86e90976126c14f82c119ba16ac2d4909f22fe505c833803128ba545e34d942ea82f3dac05b829f22ea126c51e8a4102de43240a48b4f02c2058c03b804b282d545637286dd228645eca3bc23328ed5446a8880b6aa2702dc040807b2286541481855118dba543e3a8917aaa13017ca848237228554360408472aa1717bc47dc8fb12aa2442a84c05f00ba450c84f950787364c92a82c6c72929540e03d933caa0304fc04554ff8d3650c2a59c6e3296553f63718804a7330a7ca484805816e1d5c3a89179230245ec37f8804a5b31fc438e5177816e122414f88cd0f57255c420949088d74f8c04640b7a73202dc23a91770dae10dc96c846b22ee1f348be87c722fe1d7c3d586cf22ea08cc9cc80b708ea01a42d6838f0f4a253c4a98939117a225c438826704f2531483394fd1ed601d4a4954fd88d645dc3e3917f0f560e3c367823300d21f348be875f22ea16b43d2894f1272225c133827927321b5c05b84750926459435686faa927079ca4954fba7d6021aa7bc89b0cea22f4496544388ea4d5a96cd2d9213d3a6621b807f0b8a11c23d5d17727321b5c21b80b708ea53dc8a145c18c4a16622dfc6d7086e16fa235d39922ee1b5c05b8475086e11ac2dfc07508dd11aea7d914322ae4e6421b80b708ea45dc7b5805f051253f4007807f213e0e14235917f0d9e45d42d684932982510c8b2917d20ce1ab42c9845a88d753f400e800f1ed645dc9cc86d7086e02dc23a8e9922ea124c8b286ad08b61164312846b0b7e17043d5860509921a52235d399086e45dc05b847508d55306144805f0d9e5302a7ed399016e11d49b19176a9f745dc9cc86d7086e02dc23a94f6a9f310dca7bc08108dd52e636986faa91b0d44a775399a2ee4e648b5917722ae523436c86d5228645fc0368283070e5394048548d816e45d423c916522ee11d42438f6b22ae53dc8a1806d0da20a0ca46917f0b520e1c048889b117a254ca5c548da91a45daa7bc6ad055a1beaa79c6a50afa1df2a77c28929d30e1c9db809090b7255c42d54e59122255c45483b6a927011405a48b1801606e2416c96b11620f9a05bd177016e0164416808100fe450c84f94930f8e1f348ba917f22fa0e3c36785ad0ebe1e944a988bd10e20702a49c081228608cc03d903100ea3dac03f909f00b2455c144838529ca098444889571082524c00054e580fe01d404091431ed6455c02c807b2062427ca7286cf22fe1b2c8bd82ff0e862024112446b8dae11aaa72c2892926526aa70c1670af200fc0c4482da2ee02dc9cc882ca9331c143a0549584660a14a4c5491a7360002416d16b085e01648ab882d00e201cc84f9143070a1b44a72482da2ae45ac02c8f6b22ea20b48a182890b3e427c03b9031292601dc8b586d122ea3dac21780590002212c42488bd1232235c44c8467293e16841bf947e8b3f16ac2cf482da2ae3dac03e8079213e40c4a49916b22ea3dac4169490a8c71aac04753d18d121d022cfc42f0b3d2e762da838928c5167e144859e905b0e24a4a459f8da2536c224c385293d02de8bb84491ed653ac2248f6b22ee2e749cc916b0256455c9e8882d213e53a405b80af095e01148ba916520ce53842cf9142a9d304aca7486f9016153a60218fe702864322416c12b00d653dc05b80af105a12bc022917522ca419c2d594e6a7a3455c8b594f3095e02b48ba916527a2078483394ef29c310bc11b86d904ea0dfc1d1917f0d9a16a4a7453d1a2d653cc257916522ea02b48ab909f00d616ac41693d10d9a52429e8c42f08ce2334a70895722fe24043df93d10bb920b61bf8385105953ce09590c929e602cc02181431fcd53ce8ba915704f20ab4a799142a9ef01ac2178279055a450c11986d1070a099c44d88bd11ae119c2d59174a9eb059c0dc4b9d88923dac8bb8b9d29d710dc36b84a908dd538e11b9324a98302443af87a52982226aa30c1e101692e762248f6b22ee4e645ce482da28608dc4164b9da2d65184a7186f90de212bc8ba9165173a450c8ba94eb22ad167e8b2917522ae419c2bc94f522fe1efc8be837906a2305c2cdc59b0be6167aa7ac6d1085e16a41c394e8973b08dc13a83a322fe16a4366837f04e62e7421794e920ce05bc02280af29c2119c0339031023a00ac4e2833129e34bcc4e554e98af200fc2ee89031212256448c88c312a2112c33687a4a9c745aca308b9d22ae45d4a78914329ea02d402294e30f7e53a48bf54f5a2ae) (q (ReplayFast.packedGroup 6 0x8dc22d932506fe02dc36181c110e222f44a987828f47128c9ab4269a71a427c8a1917500d202dc3638233121245fc2d681c110de21c449c88bd112e254c13487ab0f454e3684f9143071e45fc484d3db12114d3ea3993110bc14cdea42917c92a301d499e49378bde0f9c99b891492171244a354909a13e450c034845b016e455c44d828b070a11d4a288897127221bc8ba81c1086e25442e2489ba2ea427c22d84370b8a02dc8ab8909228608cc363828b070a511c44d88bd121624dc9dc86ef22ca1a5c25185cf0ada17744a8c5a10b5a515c8bf4909921217149a7845a85e30bc41fa4909921202dc8ab829d08b61b9411b9175213e1714056932506fe25448bf86c30b5a4e0a4a8c5c500ea10dca5d4909816e455c14e9175213e17149cd86c30b5a0e2441286eb076a22f41a48871298a06fc8338165008a06b42b685dd120e242449c8919126625449c6539ba2fe4e6c22d5437a9861772a04c03f28d54fb603a937f8dba4d5a9a7c075269d2246362889126fe50c29f4c6b327d94e162429174a66f249445c47838b8a23348bf82a900e608dc05b91810f9645f43af87a50ea20dfc3c1917a872f0aa4039823727d21b7c18a839692031b7c39e48d1869206b2466c0730552525a424c8bd11351eae17f87fb0e6e1d0c8bd466f8516212222dc5c508b619bc8ba916b03c2427c2d580b7090a1b1421784672302235448c893503ce455c05b8485053a53fca59917d0f7a45fa337c66f016e45ac8ba84850d8a10bc3d588cd213e16ac23388d3127221bc0e09489230123363d5866f016e45ac8ba84850b8a116c02286c5085e01c40b788d108ce2354466891912ae24d448085dd0ada06b41b4917d050e53fa3d5c66f016e45ac8ba84850d8a10bc8ab828b0f56427c2d594db10912246119842f112223349c282668f57116c0b785c500e2455c8b59175016e1214337828b299645fc362842f0f564cda9c2c46722f30dfc2d081de8cdf450c33785c5055201cc11b80b70ea245ec1e287838dbe09d2337d16b22ea116c8ab8783213e02dc362842f090a16ac23388d5123224d414e94310cde4cdc8bf4783a2ae45d48b5816f2812235448c8935016e1214362829d277250c4a7f94810ea2459434b917d22f245ec21a85930dfe4e143c193eea813171403980b7090a1b142178467291e16848bf83a303bd0e5e13a839707e91eae497893312ae24e446688ad08ce1684a5a81de88b745ac8ba845b20ce1eac8bf93db8f8a46023d5c7ab016d2e7601081288f5712142d4948f119a255c48085dd0af64f6a22dd16b08b6450c05b9157051645d424294cb22fe419ca04917d29fe0d4427cc933127222b41dc445ba2d613e405b915722ea121483386c5085e171411b80730f56427c0b385ab173a119c8bf88cd11a61b8c4ab8939120221bc2ee94c50ada15ec2bc837f22fa459413a86b7086a0124056845a8f5745ac05b9157053a17140398237016e45d424286c50f564d348bf85a9291e235448c893512a21bbca7f94810cda1a5c8be917923021e943f8837f04ea1a04979871e8f57171405b86c520ce45d4242933f22ca13e405392ab293653f405b84850b52523c46a88cd1232255c49a890126e21eaa27cc0b722ea12148ab84f922860a2ca65917f286e50248ab906722fa0de41a88bd8a86f02dc27c86e9057113e6833915709f253f299fc03f27724c34a3544f9816e12142e285a9291e2354466891912ae24d445789010bba15b42bd857922fa459435b84350092116c22e84f9213e059c5ce44f98ada13e42b680b7053a1eac1dc8183267d13e686485c5009210d405b86c504f202ac08787ab29023f9c8bc81fd09f250dc58c53a18c724e8247dc5ef11f616eaa6bc28b01224f869f086eea99b02bca5fc01102514d3611b83a326992e762178b9ca9671b141c485b5270552b6135941ca93743248338fe703fa050ca6b47278c5a1c9aa4bc237296523c64af88f0a9230d240c4546b885a1a74a355429885e5462a0bc08126714e662c89428a66f02dca8b86ee8dd71b0c37552d98d624b628bbc57d089710b42254f6b8466099a424c2330d8e53323d5c04f0f552016096808a84ef01f411b83a304ed1eae21a80b70d8a50c4a408697297e45e2375c93712a64e322e2cf6b22ea1eac99b9417100a427c05b829f093616848bb916b2a124e648a185c522fe524405b86c7053e212c42488bd123224dc37787510dd645ea402c0b7053e16848bb916b2732450ca84849b292202dc363829f1092246444c951528ca20148bf5399816e126c11b932528fe0dfc9cc909f117a212c4389468a82f4cdc7b591750f5602dc37482bb016e126c14f9491016e126c14f884b117a24dca0b917f0d861bbc34d93daa82f16848bb916b27371b94402539992a624dc05b837f073a45fc361938ca66f3dac8ba87ab0b4245dc8b580b709360a7c374915705824cdc84f85c522fe4e6ca719143295a4e629cdc0b70b4245dc8b59157266e427c2e2917f0d86126c14f837f27054e663619383904a0eda99bc0b709360a7c02e93372736450a99bc5a122ee45ac05b849b053e08dc992949106fe02dc14f8849123222bc1db5177816e126c21786c500c245dc23347ab816e3dac8ba849b053e505c9cc93372a121eac84f947f22861b1ca4b889b112222f44ab89371082) (ReplayFast.packedGroup 6 0x16ca824917870e530248ac05f2919244e02f94948ce301a4338491180da52a2487c42f28bd11260368448921b05c49ff490984624e52483c7db275123b629593b2840f07d410348e38c5a4bb23f7c7db0fdd09161188244849708c412542438462090a124c231049108260fa8208841707d41054445885a1112223c42d088d1136216844c84c308cc1304467885e119a132c23304c9098e119826290071f7440147ff8fba1ffa3fec7dd0ff923863ed92d68fd71f6c3f547ed8fb61fb2400c7dd100122fe248940882db22fc0b640bf917e02fa43dc8bf10f521c64928870909f249442748dd924a248a46cc92511d922f649288e2906722f4419484b917a212a417c919105d235648c88d490b3246442c482b927e20aa464c93f11c1230e49f88d8909b255442648a392aa228a437c95f10dd217e4af885e9173257c46e489b92d6226a45bc939129d220e49c888291032534440485392b2214a411c957104519d64968674916b24ac33a45ef922e17ba459c9110bdd22b648985ee913724342f74871922a17ba437c90f0bdd0f9e45c83e690c722d41f34861916e0f9a42fc8b307cd05b6431816c909f21840b6484d90be05b205fc84f017d20ae42680be801b20ac006482390460032417c82f001920ce419800c904b01b4a4f480f890e529a1bec43706f9203611a942c848f1a8c123480b88724e8a3fbc7df0fed1fe614b93ba8feb10d49d247f38db24e723b5c7e30ed50b4611c82d08f571f8440547998fc220323c1c7e1101d09ce11b827284e308dc13844cf8872133a12dc23504b5096611a825884ab08d412a4257846a095a137c23704dd115e21a845688bb10d422e46eb8fbe1fd22e2c7df0fe511c621b8470868f08ec1a3456b887615aa129c23504a5170e3ef87f888e7100c9654459886a1162237c07d2699118e3708e9888b701f4a4e43bd8fc24eba13ac081266909a621a936c821f18ac97240b789e61162052c3ef074d001e052916b08b61714003806d228602dc087829d22ae0e6c0388279046e09d436f950e821f02948b5845b00da450c11b8067206217140038071021e11bc1349157073611ca134c46f021e02948b5845b00da450c11b806720621714003807104d20dfc2394269800e1714052916b08b601b48a182690b420ef423a8071021e4d348bf80b70d8a4e0a134c0a522d6116c087826908c511ce091826e88c7118c5f1446f877a02942e2800700e2043c13480b70dd202bc02484b2877b043c13480a522d617140038071016e02d4024916508f62f72087c3bd2192171405580a522d6116c0369143055202dc37484b3021e02948b5845b00da450c1348067206210a440c8b310e5e45ec18c8742877b1714052916b08b6019c81883bd013e05442378fe70b8a02948b5845b00da450c154826929a6001a237c0a522d64e1405b43bd8b8a02948b58269000e01c405b80b100920114021916508f6526a134c5c5000e02dc0f29157053a02948b5845b00da450c00385c5016e019c818807104d202b4a518237039a09ba134c5c5016e02948b5845b00da450c00381e120ce45d43628485267e45940248435046e019c8188071077a029c13481c903a600ac08e826e877b17140038071014a45ac22d8067206201b48a180b703c2419c8ba86c5090a4cfc8b28049086a08dca4d80c105fb0714015426988c63372052c0a5086e171400380712a2211ba0dec11b005506de248933e814b17140039175036e450c1339157037a07840b780450dca029405b84a322ca1a7423a843700e24e7c239917f0b421b0c13486ef104a24cc1da89390692241c9b881ac84d317140db9143000e099c8ab829d016d099e154947e837b17148ba81b722861b9405b84a322ca11d421b800700e2419c2bc9409118625644819436836f02dc36380a50b8a128c8b2869d22ea11d400381b7273e45fc0de804502de099c032903104d21684004856d0aee06b48be834906d2455c1458825076909a6003816f0b8a011405280b70946459434e8475086e01c423981df0d0e00ac08d80af04f21bbc9ae89330ada24e40d688ad06920ef41da915684cf02dc34e8287038106f605b86c70b8a128c8b2917508ea06f483341c18d8e08cc9f08266814b02dc2e284a322ca45d423a8437000e01c41bf81c1228608dc37294e3266a09e4052939f08e645fc2e186c3267e419c0b7802b024a088a0e0c4750b8a45d42519165016e001c9cf917f036e0e1c8ab86c706fe1a7403881c120ce01140b7937b0b4209a437789331272241c2ee856d0aee4cda134c287016d0706003939f22fe11d42e291750946459405b869d085a10dc038857928122324461891912b224ac48185dd0b421e6423994750dba1cac8bd41bd850e4cfa0dbc0b70d8e001c2e281e103ca419c8ab828b267d001e2e2826900e6427c17e806b22d61b949ab80b70382455c2e28269213e0bf4035916b0dca0a7421b800700e611d4251917522ca1a740db918108e61684004857722fa1ef48bf86eb117a21c40de41b7816e427c17e806b22d6171425191650d3a07048ab917508ea0e240db917f001215dca1742fd83821714134807308b6226c372944285ef0bdc1f582fc838345d405b909f0382018c81882690b8a0aa411b807300d645ac37294a304e5070684f85c504d223348bf85ad0552)))) (q (q (ReplayFast.packedGroup 6 0x208a812c03f27fd408e368806d1c5b1d144b5d4ab04c90d8e18c86df269506f60b781bc845f0c644b5413992624c9c29793c08137026c11793b3000d030e0359428813708bc061813908ea001c815902f2076026c812806b270640cc2d5909d119a40e448788d3288240c471680730dbe0e5ca5e837f298a408c0228363015e057c10681bf02ca069a84ec22f205640bc04d9025206616ac00380c320764e0ca7650278ebe51cc3d288b7118d026e81d822f205640bc0618007013640cc2379039204e19442d48975188d40ee1179033045e40ec8128139015a02a4815902f018601cc00385ab16a640c436f94bd06622d9c833c40720cb0f0c210503b845e409c09c80ad015240ac81780c3000e11bc81990390ca216a4a098bb0a06b1954437891ca05b4c9c9e64fe5859e1a52117d36d045d24162c9845c85e319442ef422f827208bc9d7903485d3116c10e422f843a4ebc0038139205a40ac11780c322de1b6403982ad297a09cc25791631d2e11d41d09173062a419c1fa9065008a10242029438845f030c9d78007027240b4815916f0db201cc15694bd095e458c09d80a9218e11d4003821d1d2e07841d090650af200fc2f09311120a134426b84d511023f948b8822f03f6042c17482f0a06b45b42549182a05b4b0c32884a9219940ae0618073267127be14184488187030c8198007027211d4061902b13de40bc3ad903520761f3c3e1902d207241ae14194ca93df12a48ab40c3a6da030a4acc6d3295d21ae35080bd00760b7c06f93312799030e00380c3228201d49ce40c3843a21ac4ac830700e204e425484af22c645b400392c3013611d48339065008a25d40b780af13e6302c4f7815f01860c6a833c579007e14b49884959800e50dc435809b000e256403a906720d61d6c9dd506780e2419a835c287231d419e003875b231d21ae003850f0272001c4358099273a4502435c139014602a404d8475000e08cc032906703ca079c83584a9095e4b0c8b6909d20ca458c96381670af200fc216886b262217840fd84d11206041c05d8826a0d7001ca1b895920d645a2833c007027602a4a1784a92586419ca16542f800e3a64a1794378eb6460aa17c007027602a43ad90cd0ca250b6a098b54a81315e42ee53118bc24c4422353ff8af2111a9f0d2ff0f7546661f5821687330e640ef50a180d219ba835c13900ea11d400381e503ce0194288933d0dc21b7483590a123320e3c2d694e690d721ac2f051698272128c03a9169000d4f6e44d8872a77743343289336813704e437c809aa767053c813409b8272001c04d93af8eb6001a04dd0350a1e45bc81a809b231d4ea63258222a74b1a7437753a3a62211129cec511267a1b748a5539ba7924e564979430a31f144499e86dd231d4e36993893127714e161bf81dea2d3144499e86dd22d14e0e1569156a6e31a6c377517b807645ea9b6c50f000d4d46352844a843f087c618534d860e099299fc0490d5a116299bc21f17c94cd62048214827304e410e5325a6b2177a84bd097218d4bb61a08178a5cb0ab403980b2a2b71f342cc4e999d32456c143913ea5af1894965c5970bfe13fa963c06322c63f948639065228210b401d80bd02ce061c119800c843f191410f5097a19616ac84b52c3a2da194486351738a22143c8b951818b264b1a8bec07508d9255603a8954a2cb0ab436c86fa905f192c11244ed8996032a0a2c82f113104e60a28043027213b40af80b89f9f135c9e6480b8d561bea276c071028a004c09c81df06fe459427689550086001c13c809f055a202c2878fcf028e2c92405d02f1fca450409d880a8273459403884ed12aa051402280430272001a8b2c07109da25540a2804912bf257c0035067a2820a0c8aa480b817a0194183917c8273027409c9066828b01c4003814508da13b440582b52301202e96180b489db01c42369164818b0314276880aa58707948c0d02d0a1e45528bfc065060e1b1c132509fa90620920a2c007028a427a8bec119289609828bdc4d72781427e038846d20cf409c28790c686df0dbc2ca4dcb8d6611620a2c071000e11b484f906722ca372c333814522eb1b4c37d881725f9372e23691750a1e40cc3288cdf1b960a0c2d4902b08de40e28bac3af205e14448b984290da61bec40c92fca2cb4594003516b8ca2337a833c0b3000e257c0af93e920ce11fc3ac9184a13f01c4003909f055a11b48b2c9590a1e455e3ad9034a2870394015509f80e2450c8ab80a722ca0ebc15c8007213e19446188c2f0cce143c2d487c320714596236800722da1944a098c30a2af450c003814f00e211b48ab909f0ca2504c5cf5157875e45b43289147a1922e7a8a1c533000d43264108428a13f143c81950678eb245c281bc8170ccd3f9e1bf87ba827304e481b850f2066408c7f38fcea06f45b47f290651fcf19440fe8b9f1676188c1094145a0623f9a09cc139028a3f3a818c50f0a1a40da7f3d02f0a2245ca74cc29d0506451a4b5c6df04e5257e4af916d08ee459a4afc48b08fe458a4acc75b22dd0036434800c92af1f2421444718dca11c24aac6d708e120fe3ed883e92a701bc9ab41bb80d606ea4a7c0652899253602f9448927f1224a2e49398d8e535a496c05f29dd167e036859e925714dc9614925846e4d4205bc435016d248e24294fe9233) (q (ReplayFast.packedGroup 6 0x112c9e690950ada135c0f093b524fe07ec0aa80db017a41520dcd2c32525027e11e818b0086027c04e901b05ee0b6c5ea418ba52606e44b5926728a22d448ca818b005a01240228043248a425480d84790af20b6ca3f418ba52606e44b5926716a2451c94d919500e2062c23a847f08f202c493f924503c21ab4a6e9095226602dc80d82f729b20b6c0a181fd1665062e94981b912d6499c5a8914725364654a28807122f219ac34b86a90d4e491495084af26da460497294dd212a47642b6803d226601b45cf8243110a222c3a28869269a062c82a81fd2046030480d4b9fa2664a4c16982db203602dc93f850f029e194482a9425173d45e68a3929b232a5144038942d275e45e4922816f00824254a3a88cb106a09248ab834d288e02baa16d14725364654a288349285a07840f29095241e00f44f78248a8eb15e4225542da8a201c405780b1055a12c425791d924fe491403686d10a1e010482a8249290622128bcd45100e251d444988cf275e4914020942d119620d41249157015e0ab48ec806d0da220948bc8466a2af07840f29156a75f12bc356936d170644cc0a78143275e49faa3ad45100e24c9c9b4942d248a12bc9b680b10492078401e9094a85b0104225856d0af242540f081aca6db01c4257918f01620ad40f09157a41e0d3484a5147a32a514403886e90d8a121434f9157228e483ca3a86ef057224c411b932726d21fe484a81e102de02c44689245086a12b4015927f26da0d241a781ad0b264a829b6c24505b6406c060936ca2af00b402480450086491484a901b0af20b6ca16514783ca1a7c03893ff01620aa48ec806d090a1b14a28807128d62244922816f22ad2d464b5926703724a4c0238b512536451c90782af27fd451e362804728ea451c15291d8a28f011c242945100e201b48a3909503c205bc058889128d61a749225147808e1b141d7848528a205ec0db92450d7651aca6e9133228e49fc05b901b29b207f40a18b3aa9074f2481785a108cd51d6a288071016602bc0f09095036e4914a35c4ad20752d4602381b928a201c494982b3231e1abc05980af248a096425881e1226649fc84a814f0af22d443c7859aa8a301c4797827928ba465402393ff241e0a741419450a8bb0a4c13d828f2536476422d920ea85b0a4c248947ea28f125c328814f228d25ae0dc945f12d54e6e2b681ac92d701c44b5909da0564a6a4f7d381077125ae03893628cdf4bdc40042eb85d6094a0dcc1b904390de693f92450d5a02da0dcc3792036010c85f929300de06e405980af08ea19bc8ec806928be499c2d586d108ce235c42489ef241e079c84a8167037519be03783792036010c0dc80b3045e4a74337926709521d4494d466f80de06e4117929d06f2406c02180b308ea030485f92931e5e01ac2d586c908ce233c993945d253612bca2686d9248a465413986a900824f3418984d10212500c20982f483730de480d90bf252609e40dc91950cde11d44b591d9055a4a6c34f909d24ce01ac2d586c52736119a4b5c47528d601a413c80c100de16ac368846711ae21244b5466fa52642fc1bc901b00de010c058866f241e0aa415a81e723b24a6c84a86c702ce40ac9338485285940ae3a8939c8cdf01bc02190bf037209e4060902b11521d14a3a866f25360ab48ec806929560982337c3af00de1ba415c94ad0cdd51d6037837f070a4764972836328af517494d502b84f20edc1bf902b070a4a6ca1bc2ad23b140ae1d7806f0dd20ae4337c36328b906e613c80c100de0abc15282b3241e476494d80690d8e19bc1c288970e8a510449793b9248a4ddc0b281b886f342fc949943720aa40aca3a827906f20abc15282b3241e476494d80690cde0e14a724379a8ae51d413c806f019a465417b803905b62d849619245009202c41bc83dd241d0de6024919506f24604950834f07724e041214379875e465484a8167069a2d74121837911161adc43494dd0ada0622a3fc6a927864c5c225547580de03340598049008e49148ca82f705b64b0ca2b8b60a587122c248847924fe4b0c94d502ba05651ae933945f8952129c81d929aa0574a4c85f943720aa40aca2b845f0b5617345a9946b28be4a6aa35c0cd095e12c4922927f0a02135c5d3545f80de0a1c8ec822f28bb1d4494e502ba86e41548159457828644ca815c0ad04f211d403790bf28ae4764a2e920f055e0ad48ca929b00720b6c484888520564274933545d875e0e141d58b22a8af0334152919505ee0b6c58e5451a5364764a26c6d90d5e512ea5e827304b24b5412b54498d760962a23c2b5241d50de088821ca85f1aec12b542d8b5606eaa14c0c30b564df69be88d2a7ff01c40f280aea7834ce493353bb808e094a9d9c38529e94ebe05b901aa73b4dfc94e5385807e10b40b3800d29c14e0e24b847f253616fc933536d8a1e415299cc50f24fd4cc603a84a901654c4603a94eaa58f143c93352c3a6ca499a8c7c049095e02ca8b9c3af07560e1466a51698332103c3168214a2af06dc84a509d894e40ee3ad927e91a3010422582490ada234281cc6c7051a0992818c84310824da43a28249278609947b583f906960b1420c885f114b22941c9450780be0a34a3345018a0217d4283502f8e8a408c4128021270940ae368806d046610bc3a293c92046209423380bb036a) (ReplayFast.packedGroup 6 0x3f3a9c2d2a50f924a829c0c8c11196408c425812b01154db69c083b4a58f1294933437981263f241bc847d009e49128abc6a726d9052e0a59132a13b1ab49224e2da7d609920dfd29d01263f24716915725364b1c0df901b009a4272963d2c7270a4912963c2790d5a4b1a9c2c0931f9240962499292837f455c94d802d001e09e40498fc9050a0a6c148813f23b2483c8ca86d908b6015402894bd217e491484a837f00ba059c044884310824c9c43681bf0b42409493f938924ce4e0e2d59292a04b14348129266a6db1f349505339827a44ca99bc4a506f940969b2927f09ae40949495177a2ee4a82963d29308ea024c7e4848724ce1b5c37d52c380fa51328bcc4a108b145ae3e792a4a2af024c14f8fc8a28f04c4899437981263f2423a848308fa0de2716c0931f9238b484ec291232938b60498fc91c5a0a148ec4e2d84f24a740498fc91e5e0a7c94d944d010201e4933851b20a90bae1b082ea92d701cc05a48b182aa52fc058488380de0544060902290fb00e416d93c290d300fc1a6824890bb38b4442406980d20e147b5485b817a253a42bc8f31165214635c825882d30cfc1d440938126517c0b443038cee4d5a0b4c09300ea05a484e418b881a4ba20b4d311012504660e481788127024c8ca818b24ce05a4169830325361b14428811904f20a948ec885b00da04ac9a68307112a228419b4851a4ce062c0a881572672415208cc16901264654023901b02320964206885082334a4c93383032536121436281190126465402386bb0d72491495087d5007651cc46093c9018608ac85f485182d24ba417c929324ce0c0c94d84850232024c8ca80470316215c8ec885110b741540aa903a90af0fbc039826f016a09cc1df83a90d0a071c9fe4851850e0c1c66243038232499c049919503164a4c15986af060611fc93f815520aa1bec369851b25390c0e04991950566011c357825902320c0c82a806f06174bbc05a4303a4ce3cbc0499195043e476436881690566011c3578259081a04640c5812b25260c1c963927f02ae4ba4662885d050642fc907822b80e2079405a421f8566011c039944c83731abc12b4169812646540238169055e0acc3ea86b902d74ad412d41698232499c0499195008e094c12b86af0d7205a405a83d50fa905a604991950d5e4a6c36292930d76491423c818b025601cc038806f23b242fc82a830710b904669338093232a011c0c592931e5e11d405580a9023249140b4927f02aa055c258905520364a6c01d80bd0d3a05ac12982570d724a84a3993271262146ca18929d053a0a1c90791d906c20e5a0b5c6c5248a406c01d913301264654023818b02564a4c169816b04b21ae49509473118223149e488550186036c85f81fb03fa50e484a416ba266406c9228093232a103421093a706ca4a8484a859b042215f49de4169a4ce0464922818b015202ac04b8093232a011c79785290966513435791d904b2095c2068169241e0a0c287905502a2406c28084d717bd05a608c9245031602a40499195274e0d9495090950b3615f4287905502a244cc10893bd20350466257946b2535024e0c580930232055493f8169095e1d6c94d4169a526062c08c815524fe024c0a8823d05ee406c16d81b924ce11fc0b590bf28ba32ec0538168837301bc251937f24fe1d4c94e41198126046485f8071037249fc256821f24ce42742569362843f41540c581b924fe055c80d80bd05b600e404984ad023242fca2e8071009204ac9498067043e4a6c99f84d101be214442c8745111a4f0c121866b22ae4d34a1b80b4843f1a7c484848526d224c4a1841b9823242fc82a81b9012508063289132837301c40dc850f0a224e7493341b989464b1a0b5c1b32526499c2e685ab08fe34b20b4d27f27062fc208cc1b30439027e05e82db007207f406d8857110608a2049c23103164a4c922809f217e024c13c829304f60a3c94d91d9241e01cc08c815502ae12c482a901b29261f3403180bd212a4a841a993848233027c85f9293248a44cc049827904f64764039829325361b64a5e837f04e60bfc147920f00821aa411e818b24fe122c08c905502a2406c17b850110d20b6c26b80a91a51046694986510916062c095809510fa23041159475089651cc0fd90950ada4a840f394c8812b018c42d886d11620462049d2452526062c04a8093258644cc922929302d242542bc818b012a029c054804128fe0b6c80d815724fe05ac8b54169812a079c0b4416ba48a4a4c84a857919b618742cb85f90cc1025604a821f24fd0256922823d0316055c80d82f705b62f54055809503722fc20b4c09f217e491402086a9085a08c40c5812b25263cac796896b24fe05540ab9055203644cc03180bd05b64f0c442888910b6208c42a8881023205ac0b480db01be08b4260830b060608040ff864f126d25ae94992450316122c10f80a9014e44cc32890c919bd087e92292930916027c0c5886902a244cc32893370156087a434c529248a08f480d82f70a020b6c26b8bf2813f49140c5812b2526517404f88692036055c899927f091619444b5887f04592e7e02086a928ea0d345a8c8cb106a09224b5d45d00821aa4993936928ea112c12490950ada0d248ab941e90d3517404f807100821aa40c5812b25260b6c9e18889111a21549b581b928ea))) (q (ReplayFast.packedGroup 6 0x45aca76929aa96b52d482a54a98d7652a2a76c15d23b2024c7e4828d00624154a73c05b026653ec8bf54b58126451c7e4542da8b2022a992d47524894a9614886a706a64a92174c887049105ae028944682bb05ac94d815d05d2483a468c6a911a105760ae919520aa05ac992929a862b1924111415d81263f2414d831502d64a6c82a8133037e1b7c02d87f3054e539c9228035285a211c9bc815d00fa52d4a5e415d82d64a6c15387f301263f2414d831520aa04cc7978b1b29ae0204252944d009a0572a73c2a71e5e527c250807d29af4a4c93385cd217e16ac5f1431582d64a6c82a8315248a535c9079325232a4f043f954d78d5a06fc36f82ab0df64f0625084ab27810c560b5929b01263f2482a813300b606fc01a83152542535c90794e7232a0a440438843264e4a4c2499472a9cf0aac36f86af07960f54a5e94e5801e0962a6bc0931f9200d414d942d10864c9c9b49389232a1fcc23a947325250c5618a816b2536024c3e681f0862b05ac94d9055037e1b7c03e845b241e0c54a5e82a7264a4652a4ac04b086a164c015845d01da06ba992c0931f920a6c019813300b6021c1dbc84326d24e249c2431581263f240b5929b08b6483c14d807d20aa04cc02d8f2f06fe0c549929195289a00b41db532581263f2402d8033076f021c423937907690c561d081bf0dbe3cbc1db83f5062a52621dbc1c706fe024c7e4816b2536116c907829b20aa04cc02d9325248a00d4043884726f2024c7e4845b241e0a6c1db532587d60d240b5929b08b6483c03e82371e5e10d4356949f232a0d3c1a692a1212a014c2c994a5005613b422e416b81263f2482a8133037e1b7c14f816b264a0004420884726f2535c13994bd05fe0dfc04a90bf29825252a52c04b2949538635d80552895535e99280931f920a7c82a8133000221049e4808100fa499c85f86c525ab030c9494a3784e64b54a5e417fa64e024c7e4802f22ee214c12a825905a6015406d9245085a1a74225818302fe28dc41351778d2e1aec35c91772489530603e839b2979514e1b287d4a64b06fc36f809329823f22952c249111a516404341c980a21ae41b8825882d7024c7e4829f20aa04cc0df86df00b605ac93380812886535c92280350116210c420932726d221b499e85a12526242ca39909525420724952816502de514c85f52a58d3a024c7e48035089615b414f888f232a5324468804b2035072682a80931f9204cc14f816b24ce02040df86df2886016ca6b9245006a022c34e8843264e40ec99e85a12526242c84a947325424f3426884370dd208dc992864d0ab24a9485f81c903c60b040ac80510d720dc401580e704b54a9604981b303e2535c92281bf0dbe05ac93380812886024c7e4803520aa016c14f81330116210c9939293254a51cc3e592a0a64b024c7e4805b053e04cc992808aa9b723e42db54d782d6499c040902ba0561d6c24f927e82d74a4c36280931f92122414f90550266535ca2c893502d64ee4922416b81263f2424490550266535ca2c8935053e05ac90782a3232a1a7ca18416b81263f2414f905502661224a6b9459126a248c95086b70dd20ebc160805525e605aaa6bc27929a7024c0008fc8a9931a7c43e54c38d76015422e42d185a20fd2992d325108d42760498fc908ea11f484e86faa98311d424494f924cd52fe01a808c8f7306fc99e87410e86168434486790f724a4c2ee856d10261e4aa5dd459126a024c7e494b3891250c2a56d487100b00bc02d8804a95705bc1b281aca9530154a6e54a7a6d221f2a2bd47f000106fe0df9456a90f5164a43414b8126052c7e454a3893e02daa4ec5932526248c95041bf81263f240df947f829244ca963c6a9279a4f0c26882d328354a7635684ab016d06fe0498fc928fe499c0df8517890e4a4a0dfd29d28fe499c36480931f9201840df8517248a1ab496391d906121434132927f113212aca2c80b7011600bc80d52c78a2e491494e947f24ce024c7e48061258e06fc7978079293e5274286927ea93f0154a26549d8d5a12ac05b901b01263f248ca80330116210c9b482f705b621f41218cbb0d4e0aac950920f069a4254a4bc053230102de02780b68a2f4a74a3f92670d92024c7e48061258e06fc7958f2d006a022c28985170a1a210c4208847264e4da43a293c910da4de4a3b846723b2525c8ca86a910fa112c9e686110abe526e27288c91159525e03c86d901263f240308f2f289a0a9c02894bd212a0dfca4b94f5217d525e36c8079054e52f41bf845b292b0edc907548d8d4e21f2a44d30f248952160498fc909324a4aa26c2a72899520e3569178a8ef1b2ca3b547fa53a4b1c99b875324fd4b1e9639054a04b4094922546ba8ba1ab4029944708b24654268945f85b6037aa2ec0931f9200b40198031232a4254a23c2b10d5e50961b28258a58f024c7e48133037e4a74a12901b258e00b40198035232a49143579293288e21040008475093202dc93f544781263f243a294470a364764933945181024c3a963d2c72539511e3658912a7130d3c9c454378f924a92a12c0931f924a7401792c78a22146ca1292c724fd50b604980871f9150960498fc90266016c0df929d0a36499c9b18081010e476442086cb277b1d1448953af80fe4d8a9cec6a927994cde36b9336a7131a9c1244fcf8d52) (q (ReplayFast.packedGroup 6 0xd7c94d869b0d8e01440ae92930dde24c499394a1248a1aeca29825886bf05740498fc9094249149498201806a11aca3941778376002c93381bf0dba04b499e85a101263f2411791d900be05740188177248a4a4c0468579272d0616949817f8062519c9f1890a82ef06ec0059267037e1b74096933d0b424dfc0498fc9045e476402f815d093e49fc9499467108e4d6410085de801706ec0df812d045e47640498fc91e5e002c94d86af02fe4254018818502ee0dac1ac836706c24a841af825706da0d74922843527fa0fd21b6c0931f9200c402f815d08d50d7e0498fc90062017c0ae812d002201541af924486d706140498fc902fe4254018800b25361abc0dd81bf025a08bc8ec805f02ba09640088055248a1f34950835fa7020d720bbc18501263f240bf90950062002c94d86af037e1b4c096822f23b21b4411a805f02ba3cbc009825906b20d9c1b08177123242fa0bbc02902ee1dac34a870507e906160498fc902fe4254018800b25361abc0df812d045e476402f815d1e5e0ee4046884310ce0d7c009816502ea096412b8349081a06121afc1bf025a08bc8ec86d101263f2402f817f212a00c40ae808d10824f2423385a10e8a20941bf83b9037607cc0ef435d8afa4d420bfc00b25361abc0df86d30376024c7e4812d045e476402f815d00a2511c12c83b906ba0dac0b7817f108245ac046417f837e04b411791d90da2024c7e4805f02ba3cbc3a2826505fe52641fa400b81263f240ae835f0016425402881c906ca4a8412c869b228d002e1af81bf025a08bc8ec86d1085e024c7e4805f02ba00c4046884310821d149e4826508ce0bfc005836725421a6c49f400b8c76024c7e48031264e45dc0dd81bf025a08bc8ec805f02ba04443948f2b1e5a09640088055009a04a4922901b02561a74225917b02fe157c005902486bf06fc096822f23b21b440dd80931f92017c0ae8f2f077245e484a8031011a210ca2c932710ce24d48bb937125424d8c34e924500aa096412b834906be0db48c080931f9200c4797937702ca061689983f5030a0b940fe901aa6c705740498fc9077245e484a8031127d460600880c726e609628bcc1bb02ba04b40498fc9039205bc950869b127e45ae01a802f248a406c0609376a28f1aec9229055806a24fa812d32700be08cc01a869d104e112c9e684c70c22148c187c83b115906ee0df812d045e476403d92670da2024c7e48077217e0c3c94d8489204a00149c181baa04b024c7e484890da2017c0ae8919811a21049e492d490db235496a43b9837e04b411791d9217e024c7e4920f0b3e4a4a187c1bf025a08bc8ec807b24ce01dc85f800f02ba1abc12c8349061e483c2248385276d0c3e00786af04b204b403b807b02ba0f54a6b415d825a06fc13c822f02ba4762117c079045d05760498fc905120a34907916b253504b60498fc902ba47641dc812d04fe0c3c0289194909b1b1c3774591a89e0992096d29302ba476409692450b22024c7e4905500b600d4a5a808b28b224d43fc929b10864c9c402d47327091fe636393b88d07012ca5281af25d6450a2c8c0931f924094096c3b900a60c3c0969292861f0ee40ae91d901263f2413f8289051a46549079447253504b6096901b20aa024c7e4859125364a7493f8135290a0c3a2c8c0931f92415424d9147061f534c0ae91d901263f2482a88410e8a0c3c48c929a861f211c9ac812d20360ee40299055037e1b4c356929d24fe52142879267094253742b69367288904b61dc805302ba476482a80931f9204b494d828d0d8e0c3c8c092a10d364a4c24d94ac867b4fe4132430f88ea0c3a188c68327a10c3e0ae91d901263f2482a812d25361b1c1468805277a2102096d05527820ee494980931f921644933848702ba4764368842f0d5a06fc3699055025a02f4017805302f608cc02d8f2b1e5a116426886fb04f22014421884110a6209c3a293c901be037413288250186119c1ff830f06220cf42d1884d10c5164635683b9037e1b4c02984a129ba16342c885fb26c6511403f85ca8b230ee43568053094253742c89179037e1b4c82a80931f9204b405e802f019a016c797850327321beca2282790c8e1d0c17f808710862104429874528d653d490743b982ba47640498fc920aa016c84a803129de483c14483b90256021c42187f9264e42fc436866b0da21b1c933929b00fe4a4ca4493258062124ca3a486da0aa024c7e4805b02ba476484a803129de483c14494fa877342540498fc929de483c0ae91d9051200c482a805b29da49fc09a808710821d149a6905501263f2402d815d23b2425401894ef241e0a24a76927f026a021c42193270cd64a4c24c83b926491fe6420886d27650ee61dc929b01263f24a77905529da49fc09a850f24ce12840f98b248773024c7e49095006205748ec94ef241e0a2482a805b29da49fc09a8087108e4de4421936929f21fe48ca8055101a0d241dc54f9a9f20b4c84a80931f9253bc907815d23b20a24018905500b604d4043884511420c1c19b54fba9da49fc09a808710821d149a64243869a090aa7cd4ed24fd53d60ae91d901263f24144905500b653d413254eda12a024c7e494ef241e05748ec82890062415402d8133060e53b4043929b10821d149a694f584c21b441c29267217e12949d754efa12a) (ReplayFast.packedGroup 6 0x2c0498fc9005a00cc01a8031005e51748ca9245212a406c9078235054e10d4060837923b24a4c2cf90bf205701dc95f48afa7325372436c14d00011ee636882648ed7061437c800a87730c64a45874286db21f409f93e4837706fc0c286d3025a024c7e4805900ba017c03090bf23b206ec9334185825a06fc0498fc9030a016402e805f00c242fc8ec939124cd06ee18c938f04e906163b59267253606fc36e812d00f6510c0498fc9037642540ae902b030906ee3b59267037e1b74096807b2886024c7e481bb203600bc1b6945907710db694d886d248a1a740498fc90ed6499c0dd901b005e06fc36e812d00f6510c1b691950016057449a88af0dde1b1c8ec8319054609d4907837f07720ed4423834926b21ee43ea486d8ed6499c94d812d00f640aa0ddd29b025a01ec0dd902b248906ee1b6919500a208d421b812d00f60304015816f217e06fc94d86dd2886024c7e480350d3a06ec421884728b24c9c9ac893510da4a84a509292926f05c41a3486d86da46541b8929b037e1b74096807b2886057437786c723b20c643dc82748ed70db48ca929b01263f2422f876b005a00d4018802f248a425480d86bb10da40b4a6e94c309e612ea436d29b0d8a024c7e484890ed600bc80d893705fe04b4060815d126a5164000812b025201dc43690bea05b0574a4e502582ba024ca2b8fc8926f04b40498fc90ed600bc80d80c1006a491421a8031212a00b494d84890d8a0db48ca823502ba06fc49b846711a6235ca208849109640e48ec807906c600ac1bf816f28d242fa49bc12d01263f243b5802f203603041b69195006a491421a8031212a00b411a9025005605bc49b5025825a01dc49bd383217d1dae0498fc92536122436282f110824f2496a876a86c701e41b1476ba26604b494d86c501263f24244836d232a0bc442093c908ce168485f815d0e8a24dc8ec882506fe01dc4228881204a483c9bd9095205a406c3b580c126ee06160c292448ed7406c85f815d025a01dc010876b204540b60fe80931f92052411450258126002c1d782be926f04b403b80931f924a6c24482f1108a22040df8363063224dc84a81d506da46540498fc925361224096807708be08d48998149204a406c02680c102524ddc0158153039a12dc4ee502583fa08a249bc36d232a05740498fc9253612243629459126a4dc495086b9025a01dc11a805106e205bca5d825b0d3a491421a94950b264ff417c8413035d218e0b981a686db002c0968093047a0db403c82ba86db024c7e4929b06da499c244806102ba218c80d890b806604fc9f294c890c7024c11e929b001604b40df80c105760c64094876b82a640ea1b6c23d001604b40df80930dba01ec99e82bb06da1c163248220877304b403d81bf0dba4cf40498fc9037642fc178805f23b20db60ee836285e30574049808d1f9106ee0ae80931f9205fe02e808c829704fc000400b8376024c7e481bf025a08bc8ec805f02ba002c8ca80330296022c421936906da0dac0bf901b10fa5324354929b094249120bfc17f0376024c7e481bf025a08bc8ec805f02ba002c8ca80330296022c423935906da01ec36e933d0b420304094815324fe44cc178929282ff06ec0498fc9037e04b411791d900be057400591950066052c04588410e8a210c9b4932706da0dac03d84371e5e0bfc18b903904ca4a6c335887d09424f0c124901b25264914169834901824c949e6844b212a13442b6804b021a0424106935f0d05052e0df812d06da0dac0dd80931f92002c8ca8033045e476402f815d0256052c93f9337093e4a6c922929302fe42541dc82ff2072224c09f932726d2406c02592c6877304b41b6812b00f6024c7e4812901824ce480d436da4ce0ee40df812d045e476436881bb01263f2400591950066017c0ae8f2b1e5a4a4c1b6812b0116210c420945926d21d149e4893527860924412826501860fe419d8419058a218c453839327121bbc950943725350db69499267077206fc096822f23b206ec0498fc900164654019805f02ba1c141b6929b1216022ca2c893528610db60df812d07720db40dd80931f92002c8ca822f23b205747958f2d095649143b5890b812651fc7e4476b8da200cc02f808b1086210499393690e8a4f249e6844b27860924412826508ce13042af857507f20cec20c82c50c7624da382d29324ce0ee40df812d045e476436881bb01263f2400591950066017c0ae8f2b1e5a49fc0a5808b27ce142c284884310824da43a293c904922094132846722660fe419d8419058a168c32883e716aa21c430394048773002c8ca869f25361a9c9c2436d87724a6c1b6927f037e1b4c096822f23b206ec0498fc900164654019805f02ba1bec34b86ad248a14ec045852d205a210a1b6c1bf0da61bec34b92fd06da04ac2ad91750c861e621dcd03b0016465434f80931f9200cc0ae836d077222142efc33327850ee60498fc9037e04b411791d900be1d14196903886db06ec0498fc90016465401981bf025a08bc8ec805f02ba2d3c04581531086529c80d41bb825a06fc0498fc908ea0dac933848903764a6a1b5c07b26fd06ee0df86d32139002e0df80931f9206ec005847526fe499c244929b06bf1b4c0bbc6af0df5002e0bb909503924a840498fc9037e04b411791d900be002c93381bb26fe))))) (q (q (q (ReplayFast.packedGroup 6 0xedaac9c0410d52564c1c655758d6601242569574ab274c5c9e655918cfa1a2c390558f81521beaac6cb9b167603645b04447a7c6111aac5c2f30e454efe9df80deab134b14a3b555380a2554a9efc06127be203aac3c6d30e7956164d485d31349560e9ef957caaff1accabf54c985265322ac0c053287155fe278808eaafb0184233557b8dfe4fbaabcc435086e12e2abbc6c30ddd55d62788458aae70184ab8c295011955be144808caad355a4123409f8286027aab6c05d010d55ae05e812f01bd55a644694590295559e9e693e3011521ae26e886a913f4da444f556580be51daab1c6d904e54dbe184936ea6fb16a49be948ea9c31b9404094e084ab0d9c12a556181b20822aafc43b086e1722aaec6b30d6216523dac6490f6a07742e5555b8fca1c0c3025559847208dc18d5557a616012ca9241db83ae076c01555558c721f740fa860f10dd554e1b89530aaa310d421c84fcaa9f182c9f3554d8c920774110554b897a12d436b933caa93183c1139534aa8f073410e55458a3e550e41d88fcaa8319240e78220aa7f076410e553d8c1e089ca9a93210ca954ee29c86372a73183c11395352a6f4c8432b553587fe03441045533882e1baaa34c62f28d154963179524aa631ae412d552f8f5e191c3cc552d83365362a83c40f2a0d241e3059267120d54ae0cd8596aa531844a4d552781f24c2aa92c4170429548620b95212615548e4b787feaa4313dc3fb551f81f2084aa8ec153063d546e40d83ceaa331b8c138551787b6545640e8424a60b206c2058621260a1baaa89c3db10421092a4ec3db293954462059328aa1f208433143cf880a0f3c212550d80f209ba9f0d3e112c154263218662907f1cbc41f55078332084295fc17b257d54161ff901b0eea21ec4b3946aa9fb185c3f654fb81b24f9aa7cd40f100553d635a8254a9df10248ca434b8696082aa76c61d2049535e204817b0421534e3ca92f4a9772384a5ac95b295b25a4a53c41b26a152762048424a9331ae435a85c2a91303e498d548588162074213547f8c161c4c29f93e6a8d71c5430b87eea8d3105c994545d8c86205c33154578c2e241aa29c4172559511e4b2944391ba50de29b8652a7f305ec2c053e7898213929f0c8f30b054d4631f9350a1930f6c86453dd92e623742958652a7a30ff43ba87eaa7830f0421040f3903a10a2073c0f301ce00aa9dec33f06ed4ece35994dca72f1c3c26087ed272322bc26f538f87264e16a0787fea70703ec0b153818eea0d5a9bbc19f0b314dce38784dea6db0cec1abc3fd06ae1faa9b3c96910014d8e2b28178a6a31cbc400533987b61082989c6b504b14c1632184250f821e6296ac407084d4afe3b683768723097c1c852a181ee084294dc4c10a45201603c802a8cf719ec402529387b610a293fc5570ccd20fe41f8800a4cf259446e8652a48b1b6c9f0520f878a10828ecc645259142563ee879d067642528cac3c508494606475851ca2f718fc8bcc4c122e945de39b880086af4c141ab5175900223ac291516b9036109a8abc821228d06960d28214a28f0f44214513390e225ca85fc8f30afd42763c486eaa12b22ec401503b8f3a1ffa818c8211e5940b619d882ca04b190433148ff91fe138280dc3f90c2203647e4c18304153cbe09189749e5b18743314f2b87ae10a24aac8210cd12466091831e91ff232443b48bd91fe25ca457c8bd12c922064b188c909c9218607b8216908b43ec0fe9082900b1a2438e476b87764aca2f0c05104a5145e135831a898f01fc23643b9878610921dbc05f090e1b4404693dd08cd0e36354887c871715e42f09359007e231ca3a43798af200fc989844a85e31abc16cc04704ad08b6147887c837f06ec25481d3016906ee2548954830b4e241a7936c82bb016c0998086825b21a44438000812701049c4931728e5002e0df812d001606143b5836b24ce024c36891d905560edc1dc4093900a0bc41168379037e04b43b5836b24ce06ec0c2800b02ba04440498fc91e563cb41db90bf06da0ee415591d9036b0234118842f108621049b4874527924f0c412846705b20b541c6838b036a218441384c710550ee60968093045a08f400581bf07720ada1dbc1bf025a1dac28b884326d24c9c1db909502de2014178822d047a0de40dd8185001605740498fc91e5e0db480d804b0436211492288d103c607341b182b6908b012c35680c5115d145e1789024876f08b41bc81bf025a1dac1b5926703760614005815d01263f247958f2d05e20edc90782ab23b21b4428b880520620232402c3b7241e08b48ab81848a2f06fc096876b06d6499c0058185076e483c15591d90da20bc41bc81bb02ba024c48c8fc8876f0bc41168379037606140ae80931f920edc04642f1837e04b43b5836b24ce024c28b8fc8845b06fc096876b06d6499c0498fc90a2e061400591950562483c0498fc9100a42540df812d0ed60dac93382a723b20de40dd815d05e2210442287451102112485f807722660524114822d03fa406c060902302a614dc93f4805837e04b43b5836b24ce06141bc81bb01263f24816924508fa0bc44219327100a4a4a816c051037e04b43b5836b24ce061400582a723b20ac490786af01263f2479794dd2526121c2cf90bf00ee05bc9bb80c904364e621bcc1bf025a1dac1b59267030a) (q (ReplayFast.packedGroup 6 0x227417156c38e3e1412401c79d10051e9e3f287a6ad83158c312844f0b2907660ec81d500555afeb5e807d06355af618f831b0dbe52f29bac62526e95aee0078128acdf18bca34966f0dfe0ef2b1ac1a5081e18b48b488e30e4e58d4afb4adf95be2b8c01556b986e61ae41bb56b78d6a4c1ab5ac8192c095ace03780ae8bdb18ec99588f70a4617b42dd43cf90320f3ab58c4d527395abe31284fc83bb19240ee8224905320a4046569990f65a62b3fd67f07515ab630085f70b2d5aae32592dead530b1c17a51758c7e45d2b53c28121b159be3ef95df077a192c36d966ead2f0bbc10c4359881a0d64b4b56a58d0a1a2c39e56a38bf603ac06556a188065762b4fc2831ee95a7620192d2ad371cbc89c4fc39f860a4c7b85679819a59e2b4cc9670fdd5a5e17383f4ad070f44b415695844201dc1115693881a068407e8210ad2302bcb43804504215a3e4ad968d92d240eab45c1790bf20882b44c309226d5076a0e821cad0f010c05756859bfe0a747045683881a1082b40c043016159fe371807904e559f6037941cacf715ac3024f4f9e9e0a5414490c09e9f3d4413e8f4ea99b01bca665679907a576ab3bc073297959d623a86eeaa33546413a826f00fa1732b39d3f30ef924963258924ace318f4afa566fa5be06c239dc64b25be1a54b24873b064559b639487952c2d45de31f9176acd701bc03b81eaacd3538c2e645f38be617fc2825667847658eab32d2fb2bb50b2e3f282ca85fb072c17e566380de02cab30c1c526c514d629a84610a3d597e30d84032cbe081ab24c1272c91584ea2b88af2c25597e97d8472acbb0444417565b8ebe53cab2cc223018258a2b2bc6310c0958de0699636ac27185c38a9612acab076c1105653899658a2b28c2bd04ef09dc0f8564f8c4a4b7a492c92500f24ea2b26c6f90371592e06695da85970b2c1fa4fe587de0fac7f25649824a00aab23c18f0055591625d84f10971590e11092e103bd53cea79835cac830dd41bb805104ad58fe5368a710d2958f63888d38ac770d0401556038c4a113cb018594ac73100430d960125f61fb2b1bc8c92c2158d60c9802aac630c74b18831eac67013c25e562f842a58bc10b4fe5a5d63f941fa563180f252f2b17c04b021158b610b82150096506ab15d3f70d2a009409455f9abf20deab0dc40d2c3558a6110822300ee04a2b13c04f08b9589601081deac4713dc2ac56218e1e44d24a8c4bd12a212cab0fc07304dd5876aef95a50779586e17a961986b20fd2b0bc64b1021585639d8694abd718a4af5561381aa584629793e6ac1f1db4aff560d88e6582e0bd876d0b3558269628f6aac0f04449d456058f62577a0d2c40f0349580e2ff84fca9fb1c3ca7e56018c3654d2affc44f0b3557f6470861b25f654d2afdc711226957e61f782faabef103c10a436d85220db2952c03d2549525635b9494a7431f749d05165896245929b0c49326c1568e02f95a2aadf017cab75573890e55ca9efc48727bd242e149890aa5870a9c961472780221c9aafac41d22ed4b7631a92dc87c702041f155c58d3655daab6c6a72b89553e2b1952aa8eb14acaa7534d806255b2435c12f10d51fe614587f88a0f126c2834243807a090a7e7c0391f9d213e01f9474873305d41cc41f780ca4d320b6c1f702d907e60fb884e817f07e405f482b83f220aaab0c3ff2ac140ee20d903aabb7100caed55d180ea57429cec04127391ee603687b884ab1ae412a53d18c264f42a50c49329410d7601f835ca8d71004a354861882621820d2c62903490bae02682eaa2ff0a1c8bf490f80d6243aaf9c4092559575e35a95d6920b1adc482542f80aa50baa99c62f2a650bc615982f0a67f12bc99f4471810211c2406c055101957c630595ef8a7e195aab0c6192ac157b63228662abd7085410b80c1268d4afe201861b10ea4aec10392bf08e540ee31e903aabd31854a9a55d98c325762af3c78f0b31579631a860f0ca9387670e8604801b02f401b800cabc71954af0d35b0ffd4b762e992dcabbf192c3cc55dd898218442f753778f1e4dda1d2c1cd0749545e2059516900b0c7418f80c11009576e30d8208a767014c9cc93b28fef1c6c3fb55d981a60822a5bc7ad296d575e02682ef04b55756358957aaba700d434e893e87c71b94382933c87c30f8c1f088acaa8b18ec2af95450b715296019869f127d51c6025820d28e2529281cc05f2071574625395a091a34c9c9b488d0920b014c48255cf895e16faae6c0410d52112aae5c07102de07840ef55c98dfe571e36e873cab8b0d4c12455c3889e12f2ae0c4f10e3956fe1eb82b6a62f1aa498b4b518d5201045a855bd81f61c7298bc041262d2d461ae835316a10cf6368806d0e8a0cf2addc0410d524f0aadcc2a72b4d4fde00f93f6a62f4f3498b93c2a8b721a4a2d888c825b1aa409648698d5221a2adbcb2103062c62adac8cb10960002ad9c133011556c617f8264ab5f1a749e649138da2244aad6c49f2b554cee99d87ecab5713c413455a7809a569a0adc04b02b553ce41894f2ab53078405755a78d6a0bbc12b55a58db61d02ad1c285060e0e140ae93eb04c156860ab80430165567e354804127cb4f949e1559d84fe022a0c4c61b08061fb2006c00d0311566e36e94aeab3309a4acbc4f105f11ebe3d785c68b3f121c2cf55958b56) (ReplayFast.packedGroup 6 0x11e492b579f869e0b74122579d8efa19cc034579ba30a480c948804127115e6616e95baa7e74fcc124579788c23ea286cc34f247941ee1a9907a9ea7430c86c827f1ea55e568f591e309263e22125c04104955e4e8af91530aee4562bc8c96d25760622bc7c8752f1b2474958578b8c3e5172bc4c6250a095e1e30e8594a5471024b9845f58bfe17d42ca527da4da49f42bb922ca48f491c9514f6daf0e3db47c7827d1efd5e1ebc3829505124522bc3d15d04fe46929d1d3a30bb9578631c95e0af0b18942ca4b9b8a8a152c5cd534f8aee4d3abc1c0fb05ed491e94a8577248d5e063e187c708511bae40f86eaabf3103412695f8aeff186c329931f08e55df6008800f01465ceab79c40b103e109aa88c81d2a211c5e40996f30e2e577abb8c60f0c122cfcbb89715903a5c52b62c6f1096522ee3ee82c5117657d29f0d3d10eea4f82a72c3fb040d09c6138826f0cee5392b4bc3590bee5a5a419c3c310654ae61e092b8aa5718a4a9554a585325292ab9c0332ae559860c89660a2ef10748bb556d807a55b2448c06d112140be03b902ea58f01049634805ad8a201284ac41b212945ce0d99172837b01dc0de54cf885a533a99dc60d26754d9e31c93670ca95a7e20087eaa8f318343078a2683a7074ca3c519b831e2b2c2e98ac4831f175c2ec8aee8233063c08c4f87ad3e466c1428f86ad3f0a6cb4f577ba5f6515abbcc91d0cad5dde3728694aeeb36042e98d84ac4f13ecb135761aec22c92bb9c46f0b8d5a5e20683652d2d5d9ebb28f9b2ece3ee2af0d5e10cad4d9e9b3891aaed708d4bb545c38c5e170abb8c60d0c1e2d12bb7c4dd15815db62c984fead0b5a1414d829f1d8d5d96bb2923708fa4962bb5c23905e95da6bb28f9b2ecf11ec7d457658912125490d57638c1a182457b57618bae2caa08cc56902314e161138bbc872b106c9c28394aebf310c2e98c48a15b42b4904838f23415d76307860b0c12327aaf1c6392bc53d0679f814f1e815d6e1ea81f2aea718b427e4341846a5d4a07ac0f500550b6635a82d882330d0408c57598c1a183c3058ca48eff1dfc861446388c60882babc60d0c1e1824655575581560582ba9c237056d589e3599626ac8f0114b2380b4aea31374694542b83ce0794a15574f80ea011c0595619808e598a1b0c3612c313cfe79f8fdb027e3d6279fc147029a3cfaba6c1cf0b9158ee975963b07e95d2e186830723995d2614387b8ae8f46841849204ae8b183430586091bad5d0e46e8658ac4b18d42db401980325892ba0c62910c1585600d800f035d1e063c09614ae7f029c0b056f38c4e5bca989c2f900a24c4ab9ed42f29ea50ec280573ba68a07cab9cd5f525ee53f2b9bc33b2e255cd6a1d85e104215cce19e8840aa9f18a4aa7545b806a516a443c08d110e4f0ab98c629042d0f361e083cd068d5cbe1e4826b014a145ab96c6b90f255cae35a825aae53203412d86b509f95c9e3148596acdf1f8420b92eb2cdd5c96b02952f03bd3d060a481431e813d363ba81831e995aee00896baae470794110540f808e02ba401c4b90ab51e1e12d805103e51c5e38b87868723106c3ce8803281e0e427e4c3fb1f915c861ee81f09f9318547e4571f84de587c03e81e8ae3b189c2ca571b8d621e4aa7bc62d032e53da8bcc41b0c7e1cbc8bc5427a5aa4a4ca135719858a5042b2ac6492ca95c5e066930aadf7102cb7d571588164272a7bc0ff0425098e11994f704c51d963708764aca717ecb295713858a0fe442f47ef87fa1fbab7cc7430dcd58f6a9295570359377e98386ff2df11fde3fb8ddf0e26352a3fbc70f2c79105620a87f6ae2310541fa570f84d60f1c1d256e181925a9a969d6e125a55a9e31285052d4e140ab86c6b50e395c2e010801b02515c2622a8056ad4f113c2ad502d883240b2876c4032d4d1da63b48569068d043e20a871b21da043aa7cc41b29f20e52b83c6870d1a1cf4b6257058d0e1a3439e57038042004c08355c38df2570a401c63d1005031e06382f8adc74b4c239817b2dc55c061fe94fcadff5b7c97d93d0a8db1924a3656fd846a08dc15c56fb903a465284ec62721395be633b873ea96f22143a287b8828b10bc0a2494d87920e9a3c3c5c5296d1c6624386d11299171631587190f0e1712b7bc6d70d295bd61f483a8ade71e242e256f190260ef2b77c3d901e5051603681450f715bb637c82be8f631ec4b75c8190f315b8e3b692bca9a3100cb71541188321cc431e9094a57309ac95c4833839a53420c0c41b0f3a504481d417d82fa0604419567faa8e0734b3f83a4add30e8418d5637ac6e258ab73c6af04b15b9638382f90586217ab71c87525764b4c1a88472adc30d4c23956df87f618540c18206a703186c0c19380a5f3100c30d887525764be2b53d6a125f653f297cd5db25f21fb2a24c05528915a66009801b015d58563c58694aa2b186c20196992bb543b617c82f5009a21423bfd6a721d91dee21d84350b29104620883d12a2919b63bf866d0ef51ce639c9614adbb0ddc0288374adb7009400b8104adb30f4495956d78c4a14142ff859cadab1cbc58856d38ab643a2b48d691024e01c410e489d8e5e44ba1b9c89d008e0dcab68c4e3115e515ab67c72322695b362b196cb889e4d02b64c6b10e3d5b1e03e8320ad8b08e411b831c913b0dccb5c825685c7))) (q (ReplayFast.packedGroup 6 0x1bd41279419126a5164a80892f279251dc8bf86c71ed60dfc81c82ff1dc238cc70c80c12fa6519473180772fb63b549fa90230b4204ac9bd808b00623922bedc7e50fc25f6abe9cee10fca1f84be98ee4afb3093ca0c96f9126a516481c80352f8b0cb4bd156f9af7209e4426530d8d3a1f8c3ef83670d721e4c2b6844b261a2132a0cc05f049e09e4a3b94192df25f12126c6bb0fca1f7c1b3824d1e52388c27d8724adf35be4127541984f2093c363917f00be51dca0c892f126a5164a80947d2df340e4a63c2ff284151f69e486bb1c763884a51815301823c4c7789023018601dc735541984f2017ca3b97cb0d7610d412786f505621f9430185fd0bee08d4a0c86db0eca3bc478989230f823ccaa0cc75700be51dcbe5947d0dba5062a3ed7cb0dce56b47935419af9640e417f87e12df12446759805f1e3e51dc44c94592a02387c02688d50d9608d421a86bb29463c3c776851b018638e47348911298d4e6e1b2880c922301dc01780311c3e506472847479ed61e749fa45918fca0fcc3f086dd06d60c6c3a3424f8dea0ac475997d71c120f4c1278e690b22244476e880d2fce2aa47764911af7638222c8c3d305625f5c704805f04f21f943f182353026164476e80350116210c42093270e8a51dc78f89111dda10dc36e86950d2e1ae4a588f210aee3c3a488d5951e1d164640697e71dda2444c0a8f22849f1bd41e483d307ba0ac475997d71c1209e42c88edd006a51f4bdd824f30265e8a127c4372fae382402f82790fca1f8c11a884310824c9c3a294771e3e1b7434a97d90d2e093c72894b102de4e6abddc4931e1d51f67048edd006a3acc77697bb298e1b4401a805f0fc2604cbd188410e8a4f2413293f505fe1684a3e98179e46203c78754c79d66017c1f9831d1e3e51dc28d88991c72516403b95010116531c70f4591901a1644c0ac7c51e49604e0a48e848b233accbf38eed2f963c8c37385911c3e00bc09f93df1e1d1646bf38eed2f961afc35d8055086a017c11a8591016e13cc7878475298615b49be459180be1f84780814d0906143c71c8077018200ac0b78e510062022c2c88840afcf5f2c36e8f1f3026387c17797e6b0275f2c36e8f1f07e60fb406682f92b5a60363a98f008deb5f5c37a82beafff3bb413c808b1553121c78746f58de608d435796f72ffe1bd4beb87e50fc65f2c34a8aa91daa00d4bfd8279301a1f0c77d580d9d5a3bd49fd980991325164ab74aa98bfa1f841f88601301211f4c0683a730261be456a8aa90f3a171c56558139d760fcc37c980f063a3cd41848a7eb01b602423e85f70c021f0c3df86f90b2a2b1478d85771e75427e84f93f4b013602477287c31dcd6026755827927f6226446a880f1db55ffec0497d7046a382435786f32f963804b7b87e50fc65ffc34a580b9c221f0c70957ff9bfa1f943f0980b301a5ffac05c43d2ff55bde3f287e3086e5bda235c46b29611bd637a8ebf2f9660243798ec6951b00bc0a0808a8b231d142c846f5afae0afcbeb8dff30163b0423e8ea907e61f8411a86af151a1bd4369831d1d960c24c08c72f1ae92a3675487e507e61f8c3f08695301e0c7476583090e5e2a32c07c7e12d4960361f9872906120c7437c8a7eb0171f943f18235086e602476386af2ded6026beb86e9057d601e26e93ccb00b1f94c01c7e12b8d60067758edb1e261b74be557ff8e7a3832a5fc495297d5ff678784891c0d5feebfd8e071dd611f476d57fbaff638042438ed4aff711e42498e02afef5fdc76d848d1dfd5fe67548ecb2fc651dabfbc491092e3b5abfac7511e255fce3a88f06afe35fc4240848d1da95fc6774847b1dad5fbe2fe97e8afdb5fb423d84851db55fb677584911da95fae3a88f36afd3055411157e78e9a3c72bf2c5fd04415f8e760806d1d515f86757806d1dd15f7e3a88eb6afbb17f411157db8dba1d1abecc7e50fc608d4be586951dba1ae41ae8f20afaf0abcbeac3ed08415f4e36d8746af971f943f18235086a1aec34a426386121bf413153a5886e1f943f182352f961a5435f86dd274a5f463a88ee0af9f1d4479357cb8d6a1ae4be586c72f9b1d5c75a57cb8eae4dc479457c98eb63ababe3c7511de15f163ad8f06af873c44aba8efeaf835efc3a88e3aaf7f1d148bf8eb70a363ab2bdeceb122fe38dabddceed1dba11f470457b98d3a1a6c77157b78da209ec0fb92c52b751bae20586eaaf6b01cc15480b290bb2174add57b385ba4f0abd8d7b108f612147ff57b19ffa12448014fe985ba3fa27a3cfe102923d1abd7c53f0e1e4ceabd6c7130e222ea2bd5c69d08f650c2bd0c5770d4a1df2bcec5a90d9a1e92b74c35129e5056e022815a87df0fbcb7454618e624e829dbc4010e224cea93ac40725f13f0632282209f6300d4350844a910f0b7414888868ce750a42d586730bba1df44a089029f4b01c4022946091573e947e08fb091530e141da88a911561d1433848ab915622a44a087452f3927be1a789ef271122560fb956b10aa225292bd3b71049489e93a9257244e122c9314fc1a44e124c9314fa59f4a3f0423e92409f4b11e42438fa4a4eb5e84920847724e95e8622f847f2f415ea60b3800caf4f0b7c06f5501805e0a14a80559d80665672bd2c5ab0bb95e8e02f82850115542ea8585bca7eb1b449fa51e5a3d211e48f257a1a46a) (q (ReplayFast.packedGroup 6 0xfc41d681451cd6146c7154145860638bc71881451c790c0e1818ea91d763adc2da8389061a358a181c51b1d963cd40a2c2830b6a45ca006c047023209340068475016610d4bf78302801b11d4126804701660fcc301800d26ee56840aa80ca801b09340238475016a02cc08c87e507e6180c3f183ed0bfa17dc1f88601046a00ac0b293772b420554a7f83492c8e05e40f281c706e65ae4b5e82f90d2a5c7caba97ed001a3bac7878e1d1db638dc7628eb10da65d2c01d80bd050608cc0a2400d9c323ab470d8e351daa392c1198065085a15e40064e1988f238647198eab1c923afc01b80bd04660c1c1418144a6ef11d41268047016a04642fb8601060651249bb94a886070c0ca518eeb08ee3bfaa51c48b08f23ba2181ced51dae11fc76d411988ea528ca55824d008e01d405a974f086e0fcc3018235060657440aa80cb005653fc08c917ca9ff09341f983ed04a6096435a82f8860711d418194a32956531cbfb84750606528ca5594c72f961b743ad97f2a98f0934ba783d307e60fb476e942f2f9609a436e80fb1e3e0be4aba980ca97f07f474254a386060f4ca518edd29670f4c12697e7285d528e181849b2966528cbe554b3b00a5f42a55c3031c025f2c36e8e0d08ea0f4c704874f1c0a0934a1786bb07e60fb4ad6939b816e0be2181d39b0606124411a87e30fca10dc34a94a38dba5fd2181d39b0922125423a830300ea381a9cdc3d308ea5eec7048075060609341e997bb1c1211d403a80472e9e10dc11a8ef304b23acc2838f0126bb122c787450784660d2421683f30c0605540ab8e391c3e032c032802b2c8e0594728800d0af23c3a1e9c2350d5e5bda126c24d0a0e11d4a37850707a6093415397d71c063bb4554c49b1dd5141e12682a707a62aa477685072f8d2aa6554824d054e08d43728ef30d6a4e6c9ae541980ba52fa9cdd8130fca1f84a0c535d84f209341538aa9046a3bcc35a86b926ba1b949cd54818eae3c129cdc7e50fc24e6ca0cc7570ea21cf4793539b806a3c8478795b528e54d769ae83d3049a0a9c11a8ed51dba3bcc35a87571dbd4d761e9824d054e1f943f18235086a1aec9f78ef31de21d44776530d8ebe5ba2779c7e50fc610dcbbb4aa987a6093415397d70fca1f8c11a8e091c0610dc3728aa90d2939163f0873c87a75f5c1e9824d054e38243f287e10ea224047064aa98d6a1d5c70543d3849a0a9c1e98aa9049a0a9c1e9806108be09e477997cb0dc63c8c98688d7109639140178e1f1e1e4df4000856d029a530c2798f00a61b0f4c12682a71de65f2c37198169de7117c03083d3049a0a9c76e80351c8a21049e48843264e3c3ca50880f1e4239d679187bd1e49391612682a730265ffa283c7e50fc224021e9c24d04f21f943f186c509120f4c21a86bb27de141c37ac7e50fbe52043ad87511e0e57047934507849a0f4cbe586e304f2122449793c9126a5164283880f0002052474745078002052474143d384f2574c1e9437186e2575a1e9c3d31dc61ae412687e30fc21d5c76f87511dc25a94abd43d389121b1413c83d326e224d4a2c8001029239e21e9c27909120184a7f824f926a5164a5f424dafae09e437a824f049a37f41e98eab0a0e574c756489980a252aa283ceb1086e1f9430185fd0bee08d42838ebb0eca1ad4be64507892a1a7401a87e30fbe1b0cabb81b7126239149938365273651cc2b6972d1d710f4e126824f07a63ab4be586dd2fbd0f4e126824f2f92093413c86f5049e5f5c6fe8eb10912117cbe586bf00aa10d41f985fd046a0f4c01780311c2e391427989051d72248c49793c92afa203c06185a11d76397c36d839f03c60c74be08019037a58a21e9c24d2fae37f41e981491ce90f4e1268279049e5f5c6fe8eb12f964f7c75d86db2fbd093612697d704f2141c497874507a6380c03694771c1a531c3dc43d3849a5f5c1278507125e1d1436382790fca1f8c11a843707a6381c44c86dd2fb65f2c34a82ff1c021ae4132935d0aee383a44cc24d2fae38343a8824e87a70934beb86f5049e0f4c703847507e60fb424884971c02381435d94a32b322032385c70b0889164e23d835c8b231f943ef875b0eae3814ae08e0a8a0f0934beb85071c021aec12786c704f21f943ef85912902382c3ad871d09e238122c8c24d2fae141c700824f08ea1d6c3ab8e052b56382a283d7d7049a093c36382790d3a5eac3778e0308ea1d442c88e0c849b093c37a930d11264c9c1269675049e0934bdc824f261a1d14497827929663bca126c6f5049e4c3444c94590e8a24bc77984890a0e017c13c95010eae164c4918e23049a575c7944593849e09e4a18869b1e29141e35d87e30fbe0d9c3c985930f96141c78d4ef3a61a1d144978893264e093c37a82791de65064b7c45078a0e3972a0cd4192f953bce77996f9acea5ee4426849b092a1d44c0056758fc61f7c1b386b90f2615b43e58ee727371a7424a94b09de714a49cd96751de54e6e9cd96758f965be29cdc6c7273659d4ad5539ba736127cbe9c7571ddd4e6e35d83f307da17dc30094a9016e166417c939aa8331d6c77486dd2fe54c3602f824f04f24c3424d849509125062b7cd7eb300a3bea779c6990d363ca478495ad1de55066a3b9800a61b093c37a827928325be43e58ee7006a4c32b7cc24f28325be4bec805f04f2) (ReplayFast.packedGroup 6 0x15e47078e5711f64ee4736892f2792030a0f7c1c32f72164c30085f70b2a1b14002811908be003412683ed0fbe0fc466d8a4719e212e402381ef11f60ddc12c8ccf0d6a1114385c1b71cad1116362842f12461dbc498892f036e249c993870b1ca507be3f08cf30fbe33c4362845f0fb217f430085c919de16a42d585a70b4639b46f7937112624c9c2228617098221bc4b692f4838700142c9811908be003412685fd0bee180476e81ef0b2a3c842bb8cdb0972070c4a288fb0b9239a42d58cee928b3b1c79083ed07e23944237c37706a2333a0f7c1190b26003412687e30fbe1ae40e496ad0f260d244a240058b26046422f800d049a1f8c3ef80050972392c76e8e0900c2398435c81c92d5a39443c993610af20d9c0f7937d1d8e3c8c144846f1d65398608c8e4b1dba001470480350b2600341268f210aee528446088c711964f249ac884b101e5e947918e6908de3accab798151d8d392e0028e4b053e3802725c119000a09343f187df2d0a392c35c81c906ce5ab43c94e4b8232164c002845f097200343f185f70c02165472586b5053e383c2bb8287158a37f4abd8e5f8ea23832725c0050eae37c614f8e0a9bcf1cbc79340058b260464006824d008e00140e493a710a20d244a28df11bce0a747234df1849a003408c8593008e00140e493a710a20d246f889449bcf093400681190b26011c00281c90d724e9c4288349128a5ab445f857911824f247258de70f7a3b426f3c45f0fca1f8c2fe87e10c02171c76785a9291e2bbc6f397e327de1cbc7654e4b801a093408c8593008e00140e4885106920a744a2cedd1ca215e473a89398b5225149be40058b2604642fb86010b2a001476e8f2103865f5247dc071008e09341f685f703c2503c9da8157042d070e352800d0bc2394442788c726b2070c73485ab281100162c986010bee1654023800d049a0fcc36297b9000a3b8c72580c31cda24e447d82871d7124e600289389c9700344679327109e395c2f08939853a3b322f0c24d204e0d949e286b51c321782002c0051272164c00686c5050e3aac2bb94289273001449c8287053a3aa249cc1c3050e397a0e1c047049a17f4bf493fe800b164c362800d049a00140e180c311a622dc49c85770af63b94724875f2f3a0dfc1c496771d7e19dc8134939801a50a20e1c5932f720014023800d049a0fcc0e188fb1cde398c2bb80098b5200249be48fb80e64ffc1cd81552d7a587a0e1c00502321f52002c6c50b26003412688cd08de001406188fa800b0934371967706fe164c466800d119e234c9939441127201ac6f89473000a070a6f8c29d1d7d24e6126846f119a23ee14e8e60838716ac0e14593801a24e49fd94251c963b6c762829d1d8a3c5c6f8869b0d8a1f649b88931125e24d49938745279251642c988fb1c9e381c8508eb10dc61f943f0873d2fe9428603690a103824fd4733941986fe1684ae548fb8d8a00d4a5894192afa4f342af863b0982184447d546780c2519aa51c7450fca1f8c3f08a4119c61a5437186db1d563b8439b87b8a84b24e478b8f150f7a3c6a9fdc9391e2e1f1478d4ccb99c2336c3ba8ccaa78b011c1b281e72d3206b29bbc513113524e676d8e4b127209342fe822320aa381c14f95d29cd70e9c14493c4927339ac08c845f001a09343f08f0f1db63c4c25c804712724e9c78a875f25fa409c12c8e4f069253ca49cc69d001a1f943f08ec512722404758493980da24e282ac1552c31409e02894249cd71d44725c1191e1d37fe3978a569bef0a8482a411982321abc12687e50fc608d43788695002e5b9c1e897d49beb0a249fd4ba39e66072472a4145936a1c3c4d041198232051412686af297200341f987e10fe60c746298ba3066a2dca5d1c7e10e620cd45d14c5399c61cc46624145828a093435794b90232003411a8e890fca1f8c0a48b4f133a0a1434a86d91d6d046612686af29720514030845f001a0fb42fb97dd02a6085c08c86d90daa37d475b8f351c423a24142950118a621040fe87451caa02440b597f89beb5f7400687e106471ccc0919810828b17f419197e9049a0c8c02396e709620512191c6af064638c412695a70fca1f847008df31bee153cac38e0700761abc006824d0fca0fcc3f182351c1a1b2428d8df50de258acb18837f1c261f0c3e48e111c1e16a48134df78d5e003412683f329721fcc7068dfd063a0c2466282831bfd0c8e1918df71c150c8e126804709620bc4b738e19028b586405c80b300e217f422f824d0d5e52e41f986012f021fcc19183d50ba2051270cc3f307da38626fbce010d4237dcc058e0f1c021abc22f800d0fca1f8c2fe85f70c0208d43ca85951c0e171c2bb85a91b8e2bbc71bc6f10d2937fe6ff87cf1c2537de700800d049a07246fb8e070f7e38442d483789c631f943ef871c823309340bb400d9c62392cbe586d50db20934a24834908ea52a400681190bfa0fc43008e3702d6067c1d385c71cd64ddc70884871e2d4dde9bb8e071bfe37f42d48387184d4dde2438ec5125a3ac2735ce031dea3ab44968ec09c97003408c97fa9c77093430185f709fe569c27e4e378bee1804af34e319c62003408c8e091dda121cbfe4e31823200345548e2b9c0638762428e06955312245544e1982ae0be21b9c50d1c750036006806f0bfa0c0e0388224828b)))) (q (q (ReplayFast.packedGroup 6 0x1114704430387a6380c25882f11c320c0a45fc7970232001445f8eed11f61f3c77d48fb800a23ec378800503de1f943f0874d0e7a3bc247dcec10d5e003412687e50fc608d447d86950536290247dcec107e21b5436c8ef51cd63ab245fc3d30f2e601478f81190e9a07ba3f9c0712b511e5e08c875703dd0c0e023824d0bfa598c18180b2888b09342fe84448a0f0c2481c41ef800a09340f78ed51dde569c70d803b0a0e3bb4be3824d0f2e380c16c82d32b4e386c01d85071dda1a7400683b509a256bc462932710aa24c4ab58e35045e3ab4143884c8f2f0934ad38e1b0076141c776800d0fca1f8409f87511de20ed448084d11d5a56bc385d3e32f45141e12695a71c361ad400687e50fc61f8411a8e310a0e380c09f870b1d5a1b643f986950a9e5a944dd872f1de11c2e09f87e50fc20a1402f97a310821d14a3b95871de1141e006824d07e61f84258916529723ab4778831d18a60a0c77d87cf1d8107be006824d0fca1f8c11a843707a607bc76e8f1d2b4e1ad470f8ef30d2a00ec75986bf0dba3c7c18485e11c12011c03a84a72e9e141c12c45e1850a04fc02f8e2d2f4507be3f287e12b8e07ba237d38d28e507be11a81ef08de3bcc35a946f094e37c2237c24d0bfa0a1c14f8dfd088b129cbf4974e83df5f44006823503de5f3c35a8ef3274907be4989327001a09343a88f272b4e388401d8f13117e51cc5d141198fca1f7c71d81ef000a3ba41e9870a800b001408c84450bc21e5c78088fb1e122514006824d2b4e1ad414f829d050e38147618eaf008e233481394ff1e1611bc72649458bc2001478287970e1523ee14f829d1c0a4e9c7614797800a38ec3578e310bc2001478287970e9a3c1a3cbc7e50da639122f0c7e50fc21e5cac380051c760ed42f087d98eb23c722f0c0051c760ed43cb8119049a0fcc1f687e10f7e178406682f90fb2011c97e82568fb31d546f847bf8fca0fcc3f0873d0e861b7c18d45e18232001422f824d045e1efc02687d9053e17846fe47d9850e04622f0c06f02a217823dfc2871c2d1e5e28680051c760ed43ac8f2688df0d24b2d4445800a38ec3f287df08de3b74357844508de3b740028ed70fca1f843a595871dc1178625980b288df001476b8119049a14342878ee11c6608bc1438eaa888b1c7476f41c39dae1d6c76e4119800a046471d87e50fbe070cb868ede8387001408c8ed703861d5476e41c38d5e001408c8ed70fca1f8c11a874b1dc21b4cc0786948233001471d800d049a1f943f1823503861114357811909aa23ec66c4119888a1abc0e1811902f6001471d800d049a08d423796ad0fc61f7c3c987bf06923bfc7858579127111be0bd87e50fc617dc3ef86010b3a3c243ec857d11f61c3c6784445838604640bd80051c7609342fb87df0c02111435c859d08de1d54784857d0bc111be7808f2109aa15f4672444583861a8408c803f000a38ec217800d049a1f943f187df0fc208d42228f0109aa33ac5228a4319da4f34384869511821d2c35f87451e3e249c9f786db1d663c8c3cb8824888b1d5c0e1c0051c761f943ef81c303df5c3478241c3823205ec0028e3b08be003412687e50fc608d4b5681ef0d7211142bc8cdb1492070a222c7e50fbe1c7478841ef823205ecb56800508be003412681ef0dd212cc66d85790afa3c520f7c11902f65ab40028e3b08be003412681ef128a15f466d84b3076a11ba0f7c17b049a0fb42fb80cd09ae08646728c550afa060c7908ccd17be0f542224119849a17dc3008119039216540f74945849a3ca4ad38e2291f7291471b47d999b615dc77f470b8eae3c020f7c1ef0232001471d83b51e0a09340e48f090fbe3bfc2bb85e199e21c3c67245938076601a1dac7e50fbe5c320f7c24d023207240028e3b0fca1f7c1da84d503de1abc38e846f8d5e09343f287e3046a3ca423786950da61434793446f949215dc78844438a1a38820f7c4d709aa093400681ef08de336c22084430b26178470f8df300c25eac49a81392859178612695a71d923c746fb8e0a8b2709342fe8fa5044111be002845f096507be12681c9000a117c00687df204e0d9435a81ef1e511116766824d148a1f943f183f1046a1abc34a86d90daa0e9c75c8f39070e334a1dac24d000a38ec522800d19b2117c3f287e3046a12cc3578e368233001471d845f001a093472683b519b25ab408c8ce51c9e12d42bb93a71cad0ed612684d509ae394cad38e148233393c002845f001a09341f687df07e208d4b5681190d721abcb5c8e5703df12cc665411988be1f943f185fd0c0204642e38e590b52292c66e81c3ad8a1a5208cce4d0fca1f8428693031ca9001600286b90fc61f7c12681c92d5a1e4c1b397d4800b070c36280050b26046422f800d049a1f8c2fb87df0fc2180411a85952f7207bc77186ef125e24cc9e493790186398c222857b1c9223ec25c8e011996203cabe834906ca3b942d08ebf29460ed433b8fe6888b3b8c30085f70b2a003412683ed07e2336c25c88fb1c9211142378ebe888b07945f041ef8b2618042fb859503861b14002811908be003412695d303de111466d84b9008e17843858923126224bc0db9327279251cc061803b1c8238540ab93fe8e171b1438544458aee15e470785e11cad07be0e180050b26574c30085f70b2a1b1400681ef0aee) (q (ReplayFast.packedGroup 6 0x5c012871d020e291c26ccc5309b133be87689ac99d75b6454e44d9886a33ac26c90fe99d710d47ec4a478a76268247dc87525765834b4e450b99d62b3430d8a47158a142c47d891d0c6e195c29489010a562b0262accd90b29314e26b84d51289142e21b843521f6442c285891d10ea4aec62a95db03121894bb7450b99d62b3430d86590a161952523cceb159a186c0fd87e7086a15b452390fb1d0633b448e86590caa14a43198c530c624b7a676c87525765a742be8472948f33ac5668537148d33ae675861f1582333c56287e70d1619f421a871d0e1e449449690fe99d71a2c342945d15aa1cf43978e8919cb191496f4ccf886a10ec30e8ccf19b3165c669c76d02f6597a667c43508765e1a666c87b2bb9332e3f0864325bd315621a843b10ea4aecb4e847302f61db42ce4c53948a187c31b8acc974710d487d4a478ada183447d919b123a277432b8633039e557a522c439086a554427f8707148703344a2d665031124b62bb85792cbd244621a9106920310e421a843b0c4a1654b5784ff0eda1c1c066951491f74aec43a843508e65a743b6817b0af6166c56248bf886e10d424c84872431221e021963290131a8c443479782ae5a1a3bec6ff0e020c7a3b2c6a700824fccbd0474f80e6524a375c05d0dd51c2e38586c50256055c0aa8fff208a02f43a782a5129e46c23a7c1571ffe0554822851b247602f4362804702561d3c04b90451db64ea44a792fd23621b7ca25474fa08a253c8d886df00e659dcaa380b48e171d6c91446f580c200cc9f246eb806655c2371c4010e2218343f646b9881257aa330c4f724c9173e26b95928b271a842c943d387a6448c88a8481221516462c890990b5a44422c8c5ab0b52426a27cc4f920ae15dc82d44f98af615e488144458a1e40a2221c6a302310f4e1e99117090a44221e9c49708fe44321b3c8090e790936020844a83df1884375411985ba0a3c9e1400da9c2001611a87e30fca09340068005086a1aeca2497cb069204642218eff03de3b0c1b3856d07a63c0422293ef2fe5111621a87e50c0617f42fb8eaf088a173c3b28e05125a3c2a222ceaf053a3ba4a6587511e161b6c78343d38886046400281ef1d863bfcbe5800d07a61b5436c8ee91e1641ac75743678886046477f80052f9600341b38f0107a61b5436c844486cf110c08c8eff000a5f2c00683671e0e1b7436f86db088b3ba4bf0937d1e150d9e08c844303de3b0c12680052f961afca2483490d760034394829d09f21bd20f7c11908863bfc126800528920d24be586bb001a0d9c8138f091c9a15ec2228f010d365fcc36e86df0db63ba4bf081ef1e151116126800528920d9c35d90270bee18042cc94a90de25f2a221c24d000a50bc1f983ed088a093400294490f1e0934002944907a20014126942f07e60fb42218445a98613ccacb4443800a5f2c22286e30db6110c25584ad001a5a142c889111c1116460028443095a12acb4297cb088a1b8c36d849f049a51241f683f106ee067c35f86bb001a397c37a892f0e8a164475695651de116461f9831d000a5f2c35f800d125e018449a9459049a5efc2c88eb72a0251f22c8c7e1272511160028443095609349c594488887093400283ed0d7650bc1f995ab27350ed63a48f3086073bc479a85a91e2504663ad811883df1d7ca4794010ef904660f78759000a5f2c12694490d7650bc2fe85f70c020ed418184af1e3a3bb478795a71c3e04649d390272d2e3c842cc8e510af60dcc36d8f230b8e16a4a5f8ca886e71d4c78f411983de001418184af1e1e0ed477697cb0d7610d400687e50fc63b1c2228eb327de0462181c1ef076a0014be5824d28920154a54844306e616440cf80b500de1efc181459187da0fc43c78376888b0a0ca65850d1e461b6c78f4443800a52a413481ef049a1aec30093a7028d0ed6002843d0946531a0f7c1ef000a5f2c3ad94b306e73bb436987531de107be3f28005086a1f8c35d81ef27de5f2c36c875b023107be00297cb0d7607bc2c887531c121b4c70641ef8eb20014be5824d029a1d6c3a983731e3e3c9c0f786d52b4e110c79a802f27be3c4a1b9c0052f961afc006824d0fc21b4c78e8eb32b4e387c017944f0bc10c0e287837283df0a1475b4147a04e170208cc50d1e3d001608c8529028e020c00283d303de12f4a3741ef83de00141e98147023200343aa8edd1d6600d435084d5029a1c2c9e641ef888a00141e98f1d0eb60462002c147010604642948e3b000a00341268ed503de3bb425b83b51dde569c70d84d706050ed60028ed503de3bb408c8529028e020c25b8e3b001a093426a8303853e33620f7c147000a3b5404181190a5238ec00687e50fc608d435784451dde13543a58ef10da61a5425a8ac0828f00140a383d3023214a471d8759076a3bba0a3c119000a051c77684450eaa3bba0a3c1ef028e0c0c22287e530063c9a222c1190a5238ec1da43038e9e04620a3c1ef086e04642948e3b001a09343f283f30fc608d478e8edd1c12569c35a8e1f1de61a5426b8eb30dba051c78f831d061235ac5ba80a9180907be21b81190a5238ec3f287e30bee180411a81ef06063b7478f84d50dba1a5435c8f211e1e16542bb8f0f0a5217f42fb8e850cc219446ea43038eaa04620f7c74b0233001408c81ef0e0e1e5c45f83031dda) (ReplayFast.packedGroup 6 0x10d421d847912f2063c6f885950c4e1c7449e8fac92f310dc488847909223eac7d78435087625e42ca85f12f02171a4bcc9110aee55044f4418f831e2bfc2ea8af2922310d47cd84371f2e12147ce8911125b1f24455491188ea19f434284351f3610dc7cb84851f3a1bec1ec88fb0d1624b42ea85d915fe25e43238911162125e621b843b29be171a496c4750cfa1a1421a8f9b086e3e5c2428f9d0df60f64345843b08521f0c40c881d1f4624b46f885950e3a17c47cf85c70b5224f656e870f160524b621a868b0d0a2bec488c73d0e5e3e82232c64708c924061c3925691ff12447d548fb91fe144c21a84372ff623ea47fc435086e5fec44e88fb8cba22aa45fc73d0e5e3eea44ec437086a22747cd8fa908ee3eca44ec437086a2274241848f2435227621b8435245211f4925485190324b521e9c0cf0fce1a2c33e83d310a2187c311871d142a1c3c296911890a30f4ca02476f8a1a44da3b2c7c90ef5164e397911a87a7164c1e980cf1422188c6658ad50d161a143b2865d0e7a5a6a3b2c59307a6033c508862319962b54396c68b0d0a1cb22c9c0cf0d161a142a68593142a188c6658ce515d61cb639e872f1d11164e3f3854d0d1619f438e870f226a3a1c32e43d38e5a0f4c21b8e7d08f6164c74243d38eca197421b859307a5197621c843b0cba197c30247658e5a10dc8898479225515ce21a85728e5b244421b84350e59033e0678437086a164c3b290f721fa121487d4765819e164c3b2847908f6448a3b2c0cf086e164c88684912215164e23a86850cfa10dc2c9876f22261bec3e482792f021f3c88791112216439c3af84931eae0acc863834f0ec91dbe2c984790ede44aa3d7d2c527111dbe2c9847908fa11d4342867d2f021f243e78f5b224e44a487586cd0df609e415982ad21964374020806d070e58249c4459388ea1a1433e8437086a441c87b86fb0f9209e4bc087cf2206441487d90e50ebe1b342438f55055a436c03683870b263daa396d0f708fe43ea2f5c437086a4864248924d244e1f24bc0925324aa0d3c3af87648b27225c45b979c8a27144c21b84350b263e5c23f8f988b27122c23c8fa68a27124c45f450baef65582272c5eb2d41136630d9391031105f649e875c819f033c1ea817d15e65bfc67543d587aa142c272855328090f560be850b09ca10dc21a8553096a02a41ea84d90b2624b44f444e58a1629140be83d509b2144c2c9892d09c9164e88a865f2255144e1ea8513125a3a0c67245138a1629140be84e595b243b44d2417d999e033c0be84e50c4a005c0148025003e2b7c58887e70d1619f4b52871d0e1e22720bec0cf09ca17c40be846515fd139621a843b18a905f627280cf02fa144a272c43508764d046698df082fb10d406784d90a16100c30d87e70d161a1433e8029003e005c347802502fa153c56f871d098253f4387896312ca232441e84e52d3a5584066817b2c7e166c3c789f319e2214417b417d819e05f42b684d90806186c0fa87e70fb61a2c33e843718a62404260871d29fa1c3c4ad924f24da168c44d417d819e18cc667863f162205f4232c43708761eba0bec63b15fd044e05484b4819f136430d92af11fe23ec1ea84d90a1610ac21a891b123a4cac43a92bb19da5a74aed8473031205ec06685930eda1c1c46088cb2dae14044bc854f134a57f438480cf0c6e2994089876f152a57e419a8a4882271a94a79892702fa1cb408984650a4923fe1ea88ff123a21d495d95db09ba062247fc4d90c364aba47dc4d90c3623ec32b863311fd23ee1ea8435123a33b447d8ad891ff10dc21d86570c6a18e456e87af15d5144e014801f002e00946778ade87ab33cc26c89110a16100c30d8029003e005c21a802507aa144c47d891d255e375456f89ad098257642f5c0d311fd144e1ea8cd909b224442f58af287ab336426c89110a16186c21d83d508e6259441e88dd2d3a05ecb6592af15e50f5621a910709b2244466c876d1be22bcc285851319e6186c958891d10ea5a740bd854f134a57f45328ba303f61a1400f843513d233c46f78a49152a0f5420692bf07e228dc1ea975b21ca436c258828b21f937c6312877a9bdf0d24342867d086e007c00b843519e209646f783cb0f8a52f487b910521b601b49be4def869200a400b84351bde37cc1a78e951be2418a6f9c029002e10d483c8ebf1be3593c0d74def86a20d4c8a94cf1886e10d437c80ad0971336626c89110c365bfc67586370cae247443a92bb2d3a11cc2bd8ba28ae73b6c96f451389b2186c0fa87db0be218cc66c86571236247443a92bb2d3a11cc67885730af6226c3458685086e10d4920921b0a2648ec403873c99e310e421a863309b2186c2f88cd90cae247495d81890e0e21d4aed80cd0a0a23ec2f5c5eb15b1336626c8911086a10ec67596ff15e633643bd45eb8806186cbd794fd0e1e17ac9c8491199e2244421a865d0cbe39e496f4dd58806186c014801f002e00942a7939715bd35ae46484de99e71364678c43521f129162a68a4489b313642854a47923a291a629caf312022b8a523c6370ca9136629b8529148e27cc26c8a458c3e291226cc7e70d1619f438e840309b221ec4b394fd13c51366aed80cd09b2278a523c529086a10dc29b84b50152291c522861f19d65bfc4808af2948f07ec3f3868b0cfa))) (q (ReplayFast.packedGroup 6 0x10408c834f0ebe1b34442888b124e250c38487788c4f10d41b381850c4e11ec3ab92388c4f1a4c0c2904f0c4e146c944462786ce4a1c349904f086a48dc0c2809504f20ecc23a868b0d0a1cf43a082ff0e9204ac0ab90110c4e00ec16f84dd23921b4444a462784f20a948c186270e7656ea3a4c5570ab6187c665470b863204a2349c6930766055442d84750e164a32349c01f076605540128129030a11ec1d9815510b610d423a869324760c6418b469386ce10d40c2847b0e9248e21b3c3b308ea0d9c0ab84f7108915ce2f8821486cf1a4c27a8475087210ec4038605113e22fc21c869309ea10ec2b988070c0a1a2c34283672512192c39e43678d260ecc0aa8095014e04ac45f843909ea10ec403860509a2061413c868b0d0a00a400f843505660ab415a88fb122e40547f78ff912b20d9c39e972f202e191c0ef8387122a2ac248bc0bd086a245c8a286d1129d245e01c82db2ad6216444693c32b7619ac44a91b091f741148288fd1206640f44ac838d05fe52da45fc573030a025413c83b3086a23ec0aa88bf05660ab428d90451fa240cc81e838d00da562245fc8bf030923ee21c869309ea10ec40388fb0c09245680b85b51fa923ee23a889f8c8a156a403c68b0cfa1f7c1f683f3000a0bcc38f45738d2613d40c2847b0ae61a2c34284350ea248ec39e880724811a4e349889e917f146c827489f88ea211242dc437086a5fb478748458cfa38c442246938766055423a89750aa9061604a827907661a2c33e84370052005c21a921b030a46dc15482a5055a47ac8b692590082123492586931112215442d812b014e05540ab910b208e400c3ab80bd05b655ac931925b01b613440fd81fd0e3a42143f888bf0351216e1d98095086e06148db82ad24b210d447d921a908b157432e927e8d2710dc21a921b0d52010400b80252992242408c900305a6216a0c2c437086a486c422916d0082025413c83b30d26492c2469259056a47ac0c2926290b7055c08484f724b51cee44f83368d2710dc04a83b310b6496415a91eb108a45b413c891524c50c5e349868b0d0a19f4014801f002e1a3c012855b0aae04a439e861f062e1cea48ac437086a486c02081858f921f0c92f9261070e061242dc437108a45b41d9847510b605540ab9047200645fc96294c8908b10dc21a921b012a09e41d982b324b21234363924b122a04ac0aa81571089245621b8435243602541d982b324b223ee246924b08ea216a455c70b0851216e21b8eeb24c61c2e32e855a812b11d4342867d0df602540028017003e11d41d980b30d0a19f421a944b1156216c91b91b1050e1c2a42dc3b3002e007c23a80b3086a22ac23281552b420254002867d0d0a512c05a8259069204ac215847b23924044827823300da1b4442d8283240207949d3836521764a2c847857d2f51216e42d904e9157005c04a8005003e19f43428435086e512c1d98475016604ac90d9259236e123414386c7249656840aa8845a006216c823409588ea1a1433e8437108a025437d9258812b10dc422916d086a486c0208017003e0ecc23a80b5016604ac342848d249656840aa90032216411c16d94c9017a2214444874510aa45fc06d91b703fa52f4139908506fe0bfc0f080952169211623a86850cfa1bec422489d886e10d44af4845802e007c1d98475016a02cc0958685086e10d423295a102aa227423d97b122ce411401c80bd05b6532444288890e8a21548bf80db23622114a5e827303c20dfc17f809521652276342801f086a48dc8c19011209e0b6cbdb91c92a8e52f2313d18305ba4a1a289c4750d0a19f437d448185b6404a232c465245211ec9354465890211dc91b43b388ea1a1433e8437086a189c4bc86fb086a10dc313897911561f0c3e4897b146e09e4232851311f600d423e926124be0ecc8db82a713de45b21d9c43724be37d41c38915112e42149bc889d06920eca44ec029002e10d421d889c91f710d421b862712f21f0c3e48a3708ca5fec014801f002e10ec90d923f247a23ec8b3944d2362245c48a85a10b6a420c85981df270e227644e81ac91f7119421a84370c4e25e43e4923d146e00cc4f74513886a10dc313897908ea22ac3e4851311f629146f88554948b11d44bd851311f607cc01480170ab61554a4492b5035d28de2328627086e10d48f5847d23cd22ae21a84371155119621a84370c4e25e447d84750d161a1433e848709261bec4bd979511565e043e49225244628dc232818f122237c438e872b243d11963458685086e10d423296d50e7a488251bc75f04f2124c2438437086a175c2ec8917235a0a9c8b180330d4e4e241a7967292f710d421b862712f21f3c4554979aeca121c24d8493243924b623c84851f3924463c488be913b165431481a68a27144c44e4627886e10d431389112ed224b47dc494b89ee4c2a488c627122210d421b8479092224b47d5472b95c61c3c5864627922223ec345867d086e189c2d0872b08f2175c0c78df1117e2b8c38e8b0d0e1e3eb245fc43508765c72395c4372f2e189e313872b117e10d421b8819115524f611380ce917f2c1c3458685117d1cae3428627086e3ef47d489110d1610ec49e8fbf0b8e191c39e8fbb0ebe1b34352842b0e5e25ec395894a927b189c21a84372ed25e047dc4627922223ec345867d086e) (q (ReplayFast.packedGroup 6 0x10d40c58793248d0f563458685086e10d480390011fe200d4bd182852e650d9e1b383d38292050c7a143679fba04fc7af418f813e155c2588017023204f401281070fc202440a2865d07a63f840c7836715cd063e387818e87a7051400b8025020e3d1c0a1814486cf0f5450a418f81a6289a09ec6231995046634586850e7a027c048941302322b4458b84b10aa61cbc4da813d031e05243968366831f383432e413da27205247e6411987a61a2c33e85eb0e3a504c342873d013e024408c8017004a188c32f818f0e5e4a7c3878ac10962154c7e68145020e04f4810418f8cbe2b5457584b10aa61c3c7e581491375046632283d30d1619f42f5871d28261a1439e809f012210e421d86630c0a063c3138ad515d612c42a9870f1c16052408c4627800a0fcc3978f2705ea0cda2f5d4130d161a1439e809f012219f421c84350876187c2a686fb15aa09e439786450cc618143e487cf000a3b847898f331d96024c750451395d6515c53e444d819e284208cc1190d161a1439e89bb028a379a1d9c6210fbe33921b3c65d2271027e04f867d0d1e20843228663084a188430e84050f261f5a19bc70f0e2229820c7c3ed0cb9027e04f9412823315342a8899c81e72b142a989a4813f10dc00f8017086a027c25c855307b60f64057409f87b602564ee8091803e005c23a83b3012a024404f80b102aa25d204fd0c90123024404f85d701e6063c4888b03023257cc50e8095076611d421a843b019e089c4d481552a8e08742aa95cb2681027e079809f15fd04664f985d713d903ce04a83b308ea156c0aa8314813f118408c867d013e0cdc1b3868b01e50cde08c8337013e0ecc178836708ea1a1433e84370df6113421480a7103a272c4fc871122e20b6c803444d88ea0ecc04a801f002e02c4864855a866f025404f83670766005c0128157020a061e20484208233027c1b392f281e703cc38f409f813e10dc21a801708ea007c1d98095023202c40598ed507ae22aa08cc435086e487423a867d003e005c0aa815720863ff408c80b5030e11348b14187886a10dc342801f0526532416d8885145e1d14203917f20ca52f48d64119886e10d40ab8ffd02aa04ac90e868b0d0a09e408c916329920b6c44488a1066e1d4417f8741244104660538435086e410c3458685054a46b418389d10cd2206439e8320813f025404883b308ea19f421b801f002e124404f80b1016a04ac0aa815704f24124802811923720c1c0c3916f055e4bcc959825a830f0b6c39d838c823310dc80282a9054a45bc16d94f0813f10dc04884911dda1a1433e801f002e027c8f6811904f20a3c141916f289646e208cc437012212441d9867d002e04648b78187014e11369778258830f0ecc23a867d002e061c12d8017003e02cc20292f0830f005c00f8475076610ac0594119886e024424883b3013e005c04a8119004a061c22682d305ba1984084444d802e0104354843709223bb401295bb111a4dac214865d25e629c408485d909a21132232d0672695061e21b83b308ea005c00f80b3200a0b6c0c3898b0857101c9784187886e050c8864119886e055c053900505b64bcc517409f8122124404a83b308ea007c00b83dd016610dc886815502ae029c04f9048812b024421b8119012a11e4248848b249904661d98091023211e424585130566227415a8435086e479413c85ea823311d4342867d0df6046404881870766029c21b8119086a486404890f70ca2504c4f94187886a10dc90c90f70ca2053ca0989ac8233046421a809108fe10dc23a83b30f9e4794342867d0df61f2413c82b3055a1f0c918889d235e48cc1a78900813f10dc80280bd007619f4215801f002e02d41159493216e421c0c3806302ce07f404f886522de208c12c950712ed0d9e1d982b50a250c5e32286230cc5061635197b2823310dc21a9226812b10dc21a8095243a125c90c4095890a11fc9154091830a10d41d98095012211941568317236201b415a81190566227413c8437244e10d43e487c3247a48fc1a794e8862f10d40c28091012a0ecc23282b502320acc44e82ad04f210dc23b8041238601b491397810f9249cc3bc927084c756c439f4119a3ce11dc8fb4091812202541d98627056646340c2811900da02441d980950c4e0ab41b3827908ea10d492092951e365e64349888520a61d140aa9477062e4a6208cc0910766025431382ad23a5024631387c30f9202541d982b5055a0acc1b3818504f210d408c86d100da1e84048889326d2098c8b391e7247a1a8cbcf4263812a09e41d98627055a0ad423a87c3030a0d9c15987c902321b443a4806d0122224c9b484350f4210ac35097991d3640cc8ac9189231605543af8387062e098c8c340918d161a14a3b826505fe1ebc04887412e8d1ebe34586850e824a5a3d0d239230a002c901929100821de63d780908e93061404a83670766189c15982ad056a1f243e181190da209e421a81f711264da43a4979b24711d260c2809506ce0ecc31382b3055a0ad43e487c302321b4413c81f711264da421a851b0e921a8c16e82450d2643648f34749830a02541b383b30c4e0acc15682b50d0a1f243e181190da209e40fb8897116e1a2c8ac918923160e1c8c3875f0f421fec39e469385ba5eda08cc42b086a46c48d091452396473c8e882310d52) (ReplayFast.packedGroup 6 0x2a419b95790d1619f438f81130a52027c083888b0dd21ebc1ed8a05145e29f43978fc50536482a502ca0512764aec371833114a528163ae83311bfd27ce0488a5f066229024e2d2670dc52226517832914691376089809f0aa9044e21b843513e62714089868b0cfa10e426e843511125d4c38f9517138b272c26e868b0cfa10e421a89c5111218b4ba9873b140a1c7a500c09f020e222c50089ba940b027c083888b13fa280640e8760938b27cc21b8435138a02ac37c84b6938b0cc44e249f38122137404f8107111610dc3d78ad50e5e1d8429b926f24a22774aa08acb233616a46f887bd250527beb7a9064922f20dc3f647218812419226ec09f020e137448b84dd0d0a19f439086fb07b210d44f99591245a27bc00380410d5210dc9278721002e009450082ad1f6a11f4030836d2012061c0864a0193e656448fc8435245a27bc00386a904f2222c93d8437249e47140368a0128ee224c9b4822d2012515428d904a94030adc4f7c7210cfa005c12d82b125651c86345867d0e4227bc4f9ca010eae27ca500c4dd0d0a19f419b96ef0df527ce445874d24f127be445899da4f61d4493b44dd886a10dc259868b0cfa1c844f68475086e10d425a82f1000e137419b89ef249e48b493687c90f861aa493e8009001513764f68435086e12d417880070d1619f4390881d002e10d401294692502043426e899d201d27be345867d0e420cdc94049ed813e14dc08349ad883a1cdc08a9174934b2bdc3888a6493430b747984109802e00940a98108933b0b84530489f87e6227a4c5ca5714961e7451c497ba5ee515a4bbc29104f60a4c7be495fa27e0a147b4494f8ba6194a1e6c67d0052005c3478897058e0bd41fa961b079a09620eec12303b9249e5258a99047e29aa48bc52b0a622b0248ad191050e4542488cb17154a4f4457d490188364e8247dc123044523962039338917f048cb5e48b7902a4cba19bc33714ee1c4c57348ab887210d4bc448a1880e45aa44fc00505e922761ef94fc889b113458b4897800a0fcc1f682f491171a2c34287af0e792226345867d087210d4b6d84ff0a0218ac38f4865844e25fa3d7c029003e201c32588190f5d216e09193a8908b20641de482383064242403c81925251fa629f8b9a8faf2064a4e47afae4a08823d0c8c91241026e11f809a8f1f2394329477981b23f823b9d1690212541a083c107144227cc3a4c40926711cfe002944a8e771f84b5546278336189a396c52d27cd1cae39095108d27156488c465f8ab2446a083c107150e197c1ec832b149d198616d820a8cbf041c54392f30cbd041e0838b1110321982083c1070cc3007c96a8429084e29c41ec83c507d6293cb5e8123065e26b2083c661149e041c1e292f3066229c2083c67d002e5b643308259149e2ad4b6c8a9d07620cec0fd81070052005c21a881d161a186c9c0835715e61db434983db034e166a349c67d0d162c349798a710e3e08fc388915c8cc31f74b6c8a9d07f607d40838661156a0cec20d83d9103a4bcc5868a710c3623844ad8965105a20f416b820a8cc319f400b83c104d6108497983e904b60e9c3e182b88cbf0ca4538465d87a21082083c10713e5189e21a843b2e4d086620b8218877710141dd461d8c5a547a271d4fd0e1e258c46484e2871745341428f6e84830f6c0f94107aa2e02445668cf1149e05ec33e8017086a10ec0128b0d031e18742cb859b2a564d042f8878f14424b2454e825903fa2ad41d883db0bd6041c7fc8ff51fc609041c5461d961a10dc21d861d15fe05ec33e868f15e6184c1ed81ed039a2ad4313876d0f262c341e78b11207625b495d84730fd228848b4872a8c4f05ec1ed81ed039a2ad40d98091159a17ac4d684370876187457f855f0d0a1a3c21a942710322c443dd863d20761e744b788390b7615e42bd92488c3b1924ba645eb815207ca26ed23509ba403a1ddc33f07760dda212c63707ab14ac48343b393c6005c01292d5021a3f4c06c89ca831f0ecc1a487e7013e19f400b868f086a10ec1ed83d519e209640c78a4f019e2884a958af30f261dd4879828f21a5063e1d983d519e20f6c0c78819293a1094203867d002e0d2412c80cf21ae280411f8a04831f18341ea83b307fa063c2268639019e17ac32b891d25764f443f58a190eda37c4a7e8a148bd710dc21a8529096a02a42a58984889b033c515418f8cfa005c1d9834907aa33c412c83db0fce10dc3478435087654ac3c9844d031e295c57d87750ba643cc58383b103a62af20c7c3b307b619f400b834907aa33c412c868f0fce10ec21a952b0f2611341fe8639031e1dd42f58a49218608fcbd78a6502062b620c7c3b30c1a0ff43f5818f12c917ae33e8017069209641fe8091086e10d41a787730eea431452483b12f5e2abc9d181cd212d113689390eb069e432a1eac3b306921f9c04f80910cfa1a3c56683d52be62b143c98775224e55048cd43d5812211321d9c0cf267210242028a0886cf247495d93d0831f23740c5c5370cad04f62a0865682334d6c32940f38566096204fc3b3023240dc08c809f0d0a19f4bc580f30aa61bec40b866881e7024408c868b0cfa1c740c78ccb0c3a005c09e8025020e027c2ab84b10fc219741b380f3134226149d48091003e009409483bd0632062c4c580d907aa3d0a0c5c67d0d1e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4f242894267817222fcb0f424b800a3a9c133824b1e4a0a0433e424b84ce137472e84631e7a189c0028ea707da17dc3ef83f10c021b5c3e68f3b06f60d4c1b48ee70b3a15f46cf8a932dee1aac7988f1b0ebe1a9cbd08947106a1c441254369802e39740028ea71e760d4c1f883ed06f61f943f185f70c021ab434a8f1b0b3215ec549426784ce3c6a170c1572d01099e2318f3d0bfa0fc430082671dce0b8473885cb0b5a11c475e83ad071e36b424884931e4a06ec70942e184ce118c79e82e1275e3c92170c0051d4e3b9c35480410c4e1f8c3ef86c3092211bc0db93b91e763974498836902de078c99388d1049a012c2b6971b05c1099e13386d70dba5fac792426788c63cf40028ea70bfa18043428f250d3e0ed4abb892f0e8a099c73885cb28ca11c475e426788c63cf43428f25000a3a9c34f83b52aee24bc3a2893126d2099c70980331212125c75e82371de61acc4d04497800a3a9c79e8f250d3e55dc019893528b2017c046426780fe189c0028ea70092099c0f28ebd016245fca648e3f02a238a21dac6851e4a126c24b8e131e1a01d41da46858fca1f8c35693f726ad118e2fe84628cfb51bc75e465f802e08dc3f287e3090a11e47928ee70db21ab434a462787da108a289c6db0fc61f843dd85a108ce1214bc08f24876b4dfcaba83b51e6d13760028ea709ba0a3c76844dd84f20014753829104f6384c3a78ebc85c33b9c79880051d4e0fcc30183ed0bee38a417d850505c25d42232c539255d03d600b80e901e9113600b80f12285056e00b815b005603940d34447802e1ad4abd4439806a111c0454437886e3d7414290de886f0a7c1438f50886b0efc0b44411a88625ca1e6d3f92a49063e0919546828b23cc46f41138c7a1f742af86090ca6246c4b488f70ffe1ff42db83e526ed041e4b288dd2561033e2da8f3c813f18e42a28095823257d2048c64911f500a632187aa804b143488f401f852a516a00bc411003e024400b8025080e108496a8437086a27743e784b302aa12e200fc017080e00a400f8315043a483c0ef40258226222c01296f1012a027c2ac8a00804b0254345867d004a1c7406781070be258a2083c113012a1a2c33e871d019e263c0a289ed013e222c39d89bb0e62156493d40cf802e101c1e6409593da044c00b809f020e222c0819771130a033c04a87af031e55044dd93011412263cafa896d12e64aec46e86532b0a18943bd95170eda11cc4da40cf8226005c0818985019e10544da41138f5e27b420889fd089a005c081843909ba005c203888b0d0a2074232811289bb4b5400b4415903a1052232c2c725e6483c1ec9630889b1cbc21c809f1116197a21cc411002e027c0838095020610e421dc81d266510e600b84070d1619f438e832d079a2742089c09f020e152ca3c844d066e044a208c8e5002d0f361e692f2876718e4afa4337883a51820c7c017080e222c342818f058e4bc48339630831f005c342801f08c904f607b82f28227281c49e8a8a821318e409e4017813e041c0c78109002e044a12bc8150f05044e4e589c12a7625fa04ac8651381005e084818f1382063c04f81131396095cb8a818f13d2042401480170352044c04a8411103a153c4eb81830765095e083860f0a5227e4470871112c6232404889dd0a9e53ec4f141098d1619f4084862f0e56042431795110226252c084c18f0212005c21c8029081218b410a96d90359042604f81130aaa095c21c8409031e044c01480170212535432e81ac84af10249078337013e10e40c7811311161a1433e84370052007c00b84350ab210ec25c81570156535412b94bd035a0c841e8827d111110ee345867d0e3e222c342801f002e1be4258964d297a0c844448f6d0f9e465c1488fca8873044c28986292632055c21c8435087613742ca95790f9a255a289c4390c521024012962e887310e4a4483a50c521d9400f818f002e02bc089809f086e10d44014439803e063ca448017074a02bc0898629013e10dc21a84290ab612e43e6877a874b1024a03427d9d320a3c149827b2345063e50289f30226027c34586850cfa007c21c8435031e52f496485f12a2e1c84b6d827c831f20cc4f98113013e1a2c33e9517031e189cb6d871f115615620c7c09f020e545cbb181130a5228143d79541074a0f6c0c78a0913e6144c3299585044e1a3c2e98af714ca1dfc200896d257626943f6468f802e19f412b868f086a2ac45778a1d0ee61e4c54c892707625e4a289c91b123a25a495d877f0a26244481d89a91606089c9e88a1d0ee62a62488c9991576089c9e88a0d0ee62a3a289c9bb162e2444289822722d228aa3bfcafb15de40ec55743a59412295c5258a39149240ec30485d30231063e4f98a050cfa044c04f868b0d0a007c21c84352a2e063ca5e872125925b6c2f8827dad8615620c7d51707b655043d780170cfa281412b89f3022610dc13e83a5039a0cfc0c78a5314ee2c0c550823f212d09f6342801f002e1a3c3dd827d21864354860898b05163d3c50890cc84fb1a1434787bb0efe43d4870827d031e294a3bfc01f002e262c147877f1ea6284625880b28ee7005c01287729177107445d4a098c7218d45834a0599e227cc089809f0ab527ce4f9888b140a4bc41f58918940b27cc678809114be0ca453f49f3a526207408989f30a9e) (ReplayFast.packedGroup 6 0x5e413398051cbe0fccc02831d2fca5f740f2830d80ea22c2181c0752ba20f74170426782f2099c71597ed0a5255d4be984850eae5f0cbf6426780ce05e412580cf064600142fe87cb0f8a0d5c1868931125e4da43a282671c223aec7528ef522fe5d24a648e3d05fe38940aa965884cf18042fe85c706460c0c1334323800a0a4c1438e90860718042fe85c7000a0c34498892f26d21d141818e971d5a53248bf94651c3638d47328157008601bc0f280b086074f243a2890f06063ac4bde8e6702aa07948174303800a16a4a478cdd27ea01641ee8e9105c2532470b4267800a0aec1b98e031c0e16a466e406782f214a406780050f8a099c1b9946f060637ec7088e0304621a7c361842f1c561f2ca188e0f1c0e24c4497875f0b524f244a489290f4a1e7c233841b00ce1cd42629174860751bc5548369019e1f1418185fd0c020f742e38c2e860717f41bd82210736088c1b1814906d2033c3e287e107ba0c0c1918b2486f7033c13383730f8a00147398e8f1cfa3a0c34f880f28f655da1b4c0cf02f2099c1b987c528de0da46fc8aa90bfa18042e38cdd1d0639f403080052ba616a42d58ea51dca39bc48594c11c4a19dc05b43698bfa0da41cd822086d30dcc2fe94e306d205245548223169e048ca864369a9c60dcc7018e1d29c61f142fe86010446543409185c706d10dce0028293053e37ea1b4c7e119a2338c66e8b4f0f3a052470842678bfa088403982a907e60e6c0f2826686af001434f869b1d450c3642686ef0d863aea0e1c30d038638ba126ce890ea23a120f3c29304f63aca0e1c6030bfa17dc300830726dd05e612581790386079c3ec8f0083cf070c3ad94808387070c3f287df0d661c7a0e1c00507e60fb417993e9113d05e61258005049a3a747808edd0d52070c16981791c12123c0a682912b3e1bd402f8eed28de3aca0bcc3f307da001417982d31d3a1aa402081791d6609ec9e18885111a4dac1b48eed06ae079c7878e510916213a1b4c50f110638e21abc0430bfa01d405881510445070e125824d1dba3c049ae81c284c70fcc1b5831d0dca254a0e1c24b049a070c0028e9d0522382413c827b1d661d3c7288edd0bee180478785970af20cc469541c38496093476e8f0103860dcc7808f0f000a3a742e78e1f0fca17dc3ef87e10c024c1c6ef87232d9219fcaae84d11e42098c2bb8e0919b6053415d84390632016c71c424d8386033c002875b000e0a4cbf98ed7000a001c3f287df049a381424a835705a61c8cb6484d11e124e7499389312b8a1f147854357892a001400380410fca1f7c98b890909a2223438e936b0d623c24a508efe849b09343f287df2842098c33f9559260e1c741b582d309a25fc498b424d800a0fcc30183ed0bee1f7c126426384c61efc00b804307e218040a880c1285602c2131c06f0f7d093627f958a82f3005c02183f10c0208dc154874f00e65ed4115817901cd070e12581c30496033c12687570eb23c02126c0051e0a3a7c78e8293091a1f2c00b8f1d000a1f943f186bd1e52093435f86c70d2a08dc75a424d800a3a7c020846f1e21092e3e780ce84931ccc3978d8683831cccc0840cf800a3a9c313824b1df60704792824909ba39741318ee70d523c6c23c884f11824f240678ebd06ae4fd2067c62704963bec0e08f2504923c6c26e8e5d000a3a9c1318ee70d5211e442788c127920da470985790c0217dc2cb845b049a233473880cf1b8d0da640797811e79098e00b824b1df60704792824904f2189c35687c71e7a1b3426e8e5d000a3a9c3f287e30bfa180478d85c70b520da41318ac711a61a54a2086d91d7a09fc0368e13009208ac738838f29890da678d81c11e4a1ab412484dd04963bec31385f70c02121c709804922b65372124c1c11e4a092c77d86270bfa180412487c706ae171c78d8369090e11e47098ee7056a012411543699ce23cf41f884870cbe384c75e83ad056a0e3c66a424983823c941258efb0c4e09241abc7c71e7a16a478d424983823c941258efb0c4e0d5c1248f370d92098c46b8849049a3af40369476849b17f4300824c84c74fd42338ebd00d6116c7384249802e0d5c0e08f2504963bec31380051d4e1f943f185fd0fbe18043698263147a33843e686951e761a5c3568ee70492233c9fa8ebd049b116cbc085d0849301049939369049a1dd412442638da61f943f082ab1d7a1b4403693f511ae2124131435783823c941258efb0c4e00147538cdd05560ad475e8e130da201b49fa803311ae212442597c504c907061258efb0bfa1f843008f1b090a070479b83571e7a171c2d4872f1b9d0d5e31380051d4e0d5c14082991d7a2334709435783823cdc1258efb1e36189c24286c5000a3a9c34f87c10dde3cec498892f26d24f24ab680c30a3639747388e3f03c605bc1cf80771122077c75e85a1119a55f470941c184963bec78d84850d8a189c0028ea70fc61f840e08ebd0dbe0d5c1ce88cd0f821eec7098f3b0b420a64abe947b12450d5e00b87e30fca092c77d8f1b03823af49f786df046e12143748627075e17f43ef86011e7a171c2d48dcd0fa21e343b687810d6e36546e38ee70aea15e41ab8e5d067613746d683c919b9070624280051d4e1a7c140806d03823cf4abb947b291d070603680051d4e0a0424286c50d3e21340e0892f06fe)) (q (ReplayFast.packedGroup 6 0xec44af43418f56271a011c41f068229443888a2c803b4bac2028409003a008c20f83410cc21a3433f8237046a1c7c7b64023a526008a13fc6910715036e091831a804710a41ec827e803b4bac00e8409080a0fdc011841f01b60ad41e9d29304ff271c19889c281b74bac2028409003a0fdc011841f01b609fc1e99293138d0f4e94989c3047e0e1e11b8235122909fe20f84052526274a06dd2eb080a102400e83f707b2008e11b8015047608d4011842901b604144c08991070e261c13f827d076226543e183a6870f26c40c48965107a186c4c489910d1a19fc11b823b046a5bf438f87c90f4a0f4c1a787c322922534005838713291e968ae82db1ff5036e214868d0cfe0054013823501b609fcb7e80a70e3e1f240d3920d22ba41fc1a989d284ff1e9413f89fe8f4b1a3433f8237046a1c7c8ae827b234909fe13f842881b710a411b823501b65bf413e866193fe09fe528818912b625a413f8819149a295431c95f52e0e28c21e9d193069a198206dc4290d1a1a1c33f871f0f92036c0a7c0a72b1d036e00a8027034e036c11a89d3069a0d448c940db846a274c83f9093069e41a200ed2eb0812053c00e80db07a6270c00e8409002a008c09581050d1a19fc11b8235056e1c7c40243d3865e271a06dc3d3066a036a1e9c237046a56fa06dc9ff14a258e4516401d8812101411b823507a6007406d827d066628b206dc12b002a008c082868d01b50f4e1e98409002a008c0958105080a1a3415a80db81b608d47ee90ef0852433c3d287c914b60d3c8984805846a0f5c7ee87a5138d007600a812b003a0f6c05743d387b25bf20a7d2eb080a102413f8015004604ac082868d0cfe1c7c0a78143025608dc11a83d31fd63fc4804827b0ab2156c2688475095a40041999316900708e411d840707e91ffe20592ea8f270cec0c04691852209ec7c1427fa19219fc34896f30fca1e4c3ff8015004e06b44e989e504fe270c1ec834084ff27d43ba8237046a200c30f9335137a3d340c1906d04fe41d2401c9f50d1a19fc11b82350e3a277c38791d7232609fc7e347ff802a00744aa80b50aa602ba3f2c6452061154e2a994128fc71a3433f8239046a5dacade82f28aa3187c2a89404862f208418b47d990ea4aeca6892d321851f46346867f0206104c38e976a8e170f7438547bf902e54ba3ddc6110982526a3d7c5c70b921e540d9938e8f571c444fa47a585be0b6c86747a38a5a4a6a3cfc6d72a051e4606a80d318dd1e36bd68b630e1e2daa3c2d27512391e064968f9685730ae413e8a2c8eff1f6c309886e8ccb1914332477b88c214922a3c5d70a8e19623b9c12304391d962c0817b2bed06c60d88798892f088cb4a84968d5718d4355473b898239fc81a47398fba1424286886f12da1ff239ac6390c1220dc9e84447858e4d0c18d92e9088e0bca395c64310361e62392c87525765b8a390c5992b02165238bc87525765a7496d87ea8e17029c0f944838c465422176c48f01610b9e17382ed07e9028e019814d0906560a04cc0a3013200aa37ec28528ed1bd601d844a8d9f01e438546cd806a123c02f95668d87030402580168d7b124c00041b18db64ca437f81b0887310e437f87850e491ae602d95b28d6f1bfc36e837a8d63447c81481351ec51aae30486548d2f1f8497046958abe18d42dc46658c3e154433241d1838e074407a468f82a6506a345c48310d9005e00b902a8d0b005c35c4683802e1c5a33ec0172ca9197e00b977c8c4f005cb334603802e5cea2e8c0172c75167600b878083b3005c0ec42fd802e0bf22bec0170e7115d600b96348a27005cb2444dd802e3f9224bc0172bd5124600b880488c7005cabd4439802e57520edc01703b50fc600b934487ab005c9a343b5802e1a0a073c01701cd06f600b81bc875b005c9fe439f802e4fba1cec0170f2106c600b81b086f7005c34a402b802e00aa1b9c48f2d610da6363805f052a00cc046869f290d0d8e0aa9662863b01d43d1430d80a25132079c04701e50c269e6952908950c0e3068639122d099e2af82638c264f82125c63907a905fe019817e838705bc0f0804511a105e602592c682930524388870f1a1d05266cc87131a2d04de00281371d263a8c1a88e42826f4f5c1a783531c8d036e355871e819f1b64156967680cf019cbea40b19f9e4f8c5464067819e092c0bc806701b63bb40a48e090bfa5f74b91815500de001474e80b905c202c413c82a91c3e00440248eb305b63b74368806d10b9036e033824b019e05e40a48e0904c638e406d81371d09036e033824b02f2033c0a48e0904c638e4c028f1f000a3a7429483f328de0c740f381c31d660c0c36581f711264da442980051d3a0fcc1f687df1c3e0bcc01c80bd05b655ac3a6838d0982036c26c8d0684c717f4300837d0dc245f42e581e504c60c320a4c1490f8a3c8ca378eed1e1e001474e82910066604c9ef41499d661f2c3e28f211e463c3c3af86cf04ce05247424267800a3a743538eb300be020c15d829104620fcc18e8f1f061251dc6628a331126124c9b489291dba523437e8e1f27d23c720a4c1490106001415d8e9d052217f43f098051dda3c3c243836880cf099c033849b15526014bfa406780ce0014125826701060aec191836286d3088c5a781230e850d8e1ed8bdc86af017cace426780ce) (q (ReplayFast.packedGroup 6 0x91216ac1e7220a00e4888875706ae1d4400582ff2b3644da0f3c05f0072444413d81e7225a0b54a3b917f226e40a41b584db893e124e3ad911e85ab00cc449874526d2172ca64818508ea0ad67ef93e90015079e019805f0072444413d84a103ce0ad481483070d72210c42093690e8a0614132800b0cd64fa443e8fde856b00e4888933706d6447c0b9913683cf00e488881e720524cdc88f84992251079e01c911109421b5c041827b047a097408881332252126488f929d03ce3f7c0ac82b705b6202c17b8b48848b0c1c13d86a9048a0614add800b05a60ad41ab82d522590d5e02f827b092a40e43a285ca85ab518c89b81f70fbd0ad626884f70d9a447a122c88d28b21ae40fbc4932251079e01c9111266e129436b95cf0d5a4a740ac9365001e1f3c2ad944529da537201cc1e700723d8c24391288073079c01c9105036b11e4894403983ce06d401c81f6845b1d643f641b583ce06d40fbd11f08fe44a20dac1b503ce11d4368806d04f655d494e800b1fbe091c442874528ee099489b82ff0e861cac2ad41e7836a1b44036827b047a07dc7b18245223e00e4258822d220a55d494e800b05ee3f7c0f3824716c222143a2832d04c908b60da81f71ec6091488f84b10072117c13d822d05aa43d415a81e5017107de0da86d100da00cc1ab911f03ee3f7c1b0813f0bc21a8c3ef82ff0016256489b4357806606d4368806d04f614340a6913706ae1b4c421884126d21d140c2826500160bfca5741f7806606d413d929d220a1aa40fb8841110a230435c818527864e74814800b05a6134434741f78da201b43a2947704ca07dc89b82ff20521d0c0a980c1204601dca4541b580da44b434f85b309b63d8c3ad8361036a447a26dd12d0b661d4413d8e8b1d1a091488f85df2992221444687570e8a4f249b5800b22fe4fd4aba863b220a564cae684db09a61e8c2af830e8b6716cc89645dfa25a06d42d9c485225106d67ef869f0da201b413d8e8b1d1a16cc7b180330b961d14489903920520bfc0a980c1025201dc0da909a8b9700cc34f8841110a177c04545b38d3e09ec9ca85b18e8a220c8bf9028848b091419ec75b2259091613d850f205201bc19e8fdf0086220c0a8888511824b1c88284af27d2463c00582b50d46061416e90f5007a091482e834f292e44ea19ec50d226e1d6c89686d304f61d64005913d0dfe1f2419e913b110a523201cc6d104f6055c0aa8fdf20520b6c01c81f7112a5edc44984d1220a4da499f89092259130e286851b223e055481442d585aa41745cf912885ab1b4403681c31126233c7b5941927e908b6888827b045a0ad489482318b9a164466e422da1361aa413d825d1d163a3487a83ab08920e14449909f171a4c9c9b485b10b6657349ce9799045a14bc3dd4173829a1f7a05fc291006608c481480c1019a3a2c746823700f200ac1ea86c302ca05ccb13909b220a0174216848f0d52022cacf850d10860b548889327104e52c49ce84c3017e1e7c30885cb225218cc2b785ee8fbf0d5c9f586868d1f1a3c0a987232aae042a3e8c0c3213502c6058801f1fbe1b0c82e45838c2a060c2c147b58e2a5b423d5c5630f69170e20b85c288d700d4235420189260802009c013001e077a3d2c04712d5051e9d382af028d111ea248500868b0fa41a1834501ce111a3c9d78f2dbd1d3e05481f08d2b174c34a42e7800a0b9a34bc64b0d2d0c36002830c8e97121c49646fd80be5402357c005293d1a4600292c28d1b0014a26468780be1bf233fc0450fe51986154874e8a6b078c44c421f800a087a079c6af01e5137625393ec883f5a54b2143f38c7e20fa1e9c3f92e310e9e31e9094871709748b94359800a0d621b6c63b0a690d8601c836c825b0a5409642b9800a0d8212bc3f309b906c640a81b104ad08ee40c952e8473522c0de93a8802b005411c823b002a101c3f183a7131a0cd451892f1139908ee15c8014847308e411d838a8573101cbb587070cc20ae43f187d1083e0f4c0c4895b12d20cb48bb89b68cc308e411d87e107e9107e19689b087a70cb44c043a7846e4c0440187e12e090e2e3ef9710827b104c09e438783661e4a1a9c039277e4f0a1a0c27b05264752191c3fb2bb10ae63ef87fe84ff152ca3042198c1a11920f3c2df05ba3f5a0a7c6391001009e317821880471b8c162895c803b52d43714015802a0fb4213802307b60f6400a87cf003a270a011d7d50029007611b82350646079c74e4015847208ec00a840b07e9005600a823904760fd420f83d907a5005600a801d08420fdc2028409004629cc52d80270852280c343867f046e08ec11a882110321f0c5368a79074e297420d827f138e089c0a7898884ff18e430d87d912da2474400874b0cad009e11b82350571008e2108331003a0fdc202840908521c4454f8a512dfa288c0fa82370476208440c87c316122c4c4a6863900460cec45d97071511008e3888ab6802b007401183410852102420283d9002a4a4c4e18237046a09fc3e68977070d005600a9293046e08d44e189d306a6198200ac015004e4a4c0d3838b138d19867b8828522a10e2e11a82dd20dd0d062138023803a08e411d83f5083e101411b823b046a008c13e88190f860e9c1a081f103660e2c52d8a5d14f20ec419d81812a82299a1c5c711046e08d454f8ab7047e) (ReplayFast.packedGroup 6 0x11d4374819f213644a425d84f3285215b4a61419f853e00343618001a05204cc88886c50106021c23a86e9001a12ec00084f328b224140b9c93526e244ea0b3c6c31fbd051e26d8086818f00e486a4087810e0ebc374800d292e1f52043c087001a525c89d869b21ea051c86a82352952031c2b682af054644a47b190e1093621343a8892f126624d489b874526b251648bf86fd20523f7c1b586c30b2217720a3d0f5007243840a382a91ec600cc0b3800d02e6426c02e890b10120ad20b9c23700a605bc0f1807d0736077c015864902e61634a3785c682e7014c3fa87272769059e0a3812f05523d8c24480bc828f00e487081471ec605cc0438167225105cea5283cb29c644420b3c49b17b9051e0068661025f00e48704087801a09e404390f5018e435414c82811ec6198487040c78d76409a043c279001a014c150829705163d8c86a90e10f4a1aeca54819f04b101d6222911e80cb51bc87040558eaa447a018d3a721e900360068065225a00c4256849280630194006807521aa1aeca5482690062051c02a92f3101901569c594a8806301d486a94a90ada00c48888065225a44a4242800d0d7601542c5913b0d361f54157822b04b2426c1a486728063090c006c00d205201940189111225a031c0b98086818f124c89640319ec60194896849300ca44b414f80c720ba00c4032893f2259031e032912d00ea43543a891370d761a6c34c913b001613c437f871d0fe244f2043c49f06f901d6006902900ca021c05b800b1ec600e4870912d00ea4444244875b00c2447c48587511fbe44dc06081530d9d01d601c90e1225a01d43728319295d021e896803d806e55d4249400d810e00347b184a3095a031a006c08708ea003486a803921c20194896829320ba00f402d86b9121604bc4218fdf00164da435984fb2c4e2424ab682d3227610e403a412f80ca02de3ab912c810f003486a8065225a021c7b1805b0eae002c9f48fdf121602dc3a88489001e44dc9bf9110810f012405b80871fbd02f6a379110816f0a4c34f812f017a0b6c1a9875709a2372c0054087a7d200de3ab800a801b417435d800d006e00c47ef8f6304864444287911f095a02da006c6bb00aa021c7b18245054a01cc00681670e7d09160438f630d76019489690e122fe224c42982432222143c88f84ad2aea09a405b800b09a23f7c09780bd2f4d090e03281b9a25a0c740b9c6dd00e9021e03280872259059e88886df0275021e043816709b644420b3c29f29ce438404186bb02221d5c28d850f001644dc88f957f0dfe1b7c27882ef0e7a1c740ac93050ab1021e14f94e721c209a4a3791110eae143c00584f1223d019682e80652052021c88884a12b9e3d8c018813328a2438401c828521aa015498794a900fe15b484d81672b464d3487a88430562219ca4896e6810f0194814905d02e6447c94e84ab1fbe00dc0b2933f04d23d8c04390d482cb0594870929d1fbe02f409784ab0d5a1344278800b2f4e2164446851b226e52e413c82a7048e43520b2d29d1fbe12ac35686d100724354ad582690016134416f889504f205920b9c06508890596a5c813b8a3644da063d1110a1e447a032d05d00ca01dc037807b00f2426c7b1911121c200c41429595225101960329128818b1d340054065a61e444403290d502763d8c35790e1050a4174018805f0d5a3a2c7478e8d2b2a0edc243909b0b42169c2d1808d10821d143438825226e0dfc10d80c5223e12aca5c8269056213bc27581f3083d0316142805f011a21043a2882506fe1ee417f821b12b20c04217823300aa04442948509018e0ac40f981df205e05940b18829019a0314415841f0c0e22b2063c7450f720bfc0dc96e7081a05cc8119659018d05ce206816302360b942e8413b80aa0acc25796632b9e444425786ad098652e489b4065a0ba00e48708065223e4a7499b84ab1fbe44440438f63055a01241b1408785b600f4148813f00c24a94043913b10864da412187cd21e90196894905d00724384032813b02e63d8c1568049016505ce0418291029a12645a78b25055607ca09dd05d00ca12bc2508f6322220a440a6868b0a1a210c89b9369045e0c6415592ab21ea2c7c194824280cb14a436c8237007a1ab4095806508ea12bc2508f6302c64444030850d10124a9489b800b22761bfcb1384fb073a1c72032d12900ca3d8c15695cf045e1dbc8884065825614a401e8083052212640b1800127d2210c0059369030900e601c911102e63d8c03291052b9e44b424981731ec600e48888065220a573c09d41e789ba01d2032c06503ce447a032c065205205cc7b1803922221d4c89b836b09520cf20f3c065205205cc7b1803922224cdc09dc4dd225a01d63a8913680cb00e488881731ec601d4032813b223e137489b93650ea244b2032c1731ec6010401c911100ea019488f875b29d644b2032c1731ec6079c7ef8065060e044421e8039222201d413d825d094e13741708157226e0c84a3b8b7311264da40c295bb00160b4c27b8b75021610fc5bb954f22f9079e03286a902e63d8c01c911104f60b6c1c6812f017a22141a9874509ae51dc88f84dd226d05ce0f3910503ee0b5489681e7220a1aa4019805f0072444413d83611fbe09148149337223e05340b986cd2b3e44dc26884d505a6518c00542458266)))) (q (q (ReplayFast.packedGroup 6 0x44140da886a80c701cc36c822f226e018c88f84b110160312031c50d012500be0009105043e435435480732ac61b64b3b837f001a41740218063005e08bc189815109224cc497280af222211d40e39129213601ac041406389625682017d02900e6447c0178063012753ac8884063a136018c0009105043e435435486d92cee0dfc006905d08be11dc89480838b22533a017c0430002441410f90d50db259dc039800d20ba116c87a81bf222211dc000910522520a3c5cf400d8db208dc0008e8f001a1684049802f1ec601ccb3b8045037644a4ab1859102de078433f83a1005606f411182cd0bf217c42fd83f5019608340ad836f276900be049911f000244140418035091e00bc84d805d0162435418681c900f244ec35886a50112210c99393cd09aa135c00595b91fbd02c6017909b0126447c058808d811a43d2058c001220a1aa402e848f006a0a5437582ed10863f7c993936906e64f349e1800b09a20b4ca3191370a22000488280350d524f0c169848f279a13441b9800b28c644dc0259029258e030409580bf021900be00685a10db201f4017933d222100be03e830d21aa116c87a829b00024414049911f091e020c11b845f00c202c481484b5005d024e0068001220a03747b18093094a44a4888859100c2116c87a829b040201d206fc13b2051024e89480dd1ec60004882800d0b4211c4888847d0db2202c00582370b22116c03e90f5061a024c14d90d5205255a40b340dd801a168425881bb22523e942c840bd800244143e69129294244ea051c7cd22750036006808d8f9e44f2017d11f026a04440009105091e020c0b08b4e801b0234814802f001a3d8c049d0f5053602f436c880b00160004882847d006a1ae442193692f32146c86a835f226d0236017800d1ec643d436c8001220a01e4117830d226e0a6c86a808d223e4cdc4059111001611f403086c92f324f2c233408d845e44dc28680bc805f00347b190f508ea00bc888808122520c3414d90d5000244140498075a27600f63e4913c805f00347b1806108ea43d40009105053600bc03c822f061a44dc86a86c90d52119c0518361119e447c7ef932726d2054c0bc402fa05201d40068f6308ea43d4294912900c2000488280351d163a3428a851902660a6c35e82011086210489d932726d24f240e4957d21aa19ac40495cd071a15bc184400d846e01cc0229563001a3e940b7867f096212a4015811d223e1114888400d80e61b64b3b821f21aa011487a8237000244140b483a9068600ac0068475096212a488f91110a1e40a40608fdf051e173a006c045046e01cc36c9677068600acab1821f21aa44a4000910525ca04741a280bd08be11e42e68cdd1b2a08fc6964001801a014c0008f63005e444401e912d0d5a12bc89494972276023487086d9043e45943308073055a59dc86a911f21ea02d47d2843503a60d3c23f85911b290236017800d007a44b489480011ec612bc0468fa50b22173484d803921aa05ac87a82830715023601e912d00023d8c043c2b3018d00f6000803d1ec500cea189110805f00047b195cf03710006000912d010e426c017911100fe4c3a017c00d000244b401990d502d643d4029808721361a44870828900be08cc894823502f63a2c7478e8d085e121c04690290d86005c7ef80bb019200bc0a588290e320edc42188410b46214c3a2882507060e040fc821b273252a4a6184ab09a2447c0a080dd01be0ffc16283e6811b00cc86a8001225a0034029808721361a448709129090e05ac87a8289122604cc9e74087801a00048969129006643540b590f5010606cc0f88087222217342c8859f21c20a9c14d8be2810f0034000912d006643540b58083036607c487a86ad00a6128498794512906525ca6e801b21c244ec2b6828911520d244068103034d00ce000912d00664444a28812e80670a44000912d2252121c0308147006600e4870808721360234421884126d24f2406186c9226e05cc814850f02ca447a0b9c31912b2061400540878072438411b800d000244b4894814709a200cc041805302de116c03e90f5005655cc04380bb108644ec42994970956447c22282370d863f7c7a2945e828f04bc0068001225a44a402994832222241489d808721ea1ab422c84ab223e11742b684750556116c84d85cd0b220a440bf8ce7108e4d6429585da810f1a9c0199573069e0a541744001828e444400094a521a90006000819f21c100060438475001a1b1c146800102e6210c42093692792090c2278245093e13cc278912922223f7c00580c3048e426c29a90d4848b021c121844f02e621043a2903905fe0004041800d00a600e486a8365101a040c9c1917f035e58545ce9028848705cca2c8935051a021c23a800d120a44ec34d884c82e7031c04384750dfa3f7c006800106ca575c01b4001810e11d487a82a10dd2020c00680011fbe090c87082bf0d8e0da437e90d528b207240b94243810e11d40a3911100c2242c0cf90d48003021c23a8243028e0002121c6e9010643d487082bf06d243540f1d5a7006d077e84d86c3205100060cf90f50ea244dc15086e901060b041178000833f0a7c0a3911100c21b1411b808708ea003435d8751226e067c7ef802f027e1d5c045800b28b2118c49a93712276554c3b182e6833f44443628083010e) (q (ReplayFast.packedGroup 6 0x4882800d225a1a744989327089615b449793c9004a007c2539129222211bc42780c32276417484d81e1038605bc44790d4807b0004882800d225a00ec7ef804121aa0a940f14025807a3d8c006912d00b600940058279001a44b435a804705b2096414e835921e9009613c800d225a0004882829f050e0a4c14e8f6321c2435487a80251fbe21ac3a69029045e44da012d3a7227601cc00f800d225a3a3c1758397226e009488884a700a90096006912d0d820004882850d223e1e5c89481e50aee50a484d401f804a3d8c00f803d801a0a7c896401f807a24d4a2c892f0e8a007c8888001220a00947b18035001a44b435c902906d60df489b86e50a0e438200fc001220a00947b18035001a44b403097ab126224d499394592b5e022c268812b0272007a01ec001220a0034896869d28621bbc888800d225a1b1c0324025807e0034896803d22221b1401290e100024414894805d054a0aa486a90f5173e5eac82e8931125e070c9e487d080bb44a401f800d225a00f488886c5000244141188fa5036e417201fc00d225a00fc02dc29321a900fe13c803d004a4384006912d0002011c14e90f522524e9c11586610b22166c27c85cd1b8d00f60328025801a44b41438001220a0034896802520521a748bf8745125e2132012c025001600348968001220a00e486a802f223e011c1b18155055e155c87a84d109ee3f7c01d95af264e24c43fc9128805f003419e4025801a02da00fc557223d003600690e1018e44a400f8f63005e4c4488882f1046a016c00690e100024414012905d02d60724034913b0b421734352857727ea01c40b7867f119e039c9938074804b00f401f86d3226e007c7b1802f2622444402d8001220a15e400690e10da250a484d802500e205ec17880f3081a011c89d83770d4a189c1bc85a100d6146c059811b2051009600f8f63005e4c448888047045612c4012403f803e3d8c0179311222203cc1a482f105a6011c02d800d21c200048828e8b1d1a0174258911f00c605ac9d3905d227613e401f835d1182231446393c910aa250c9fa850f0b2218ec2d1850920524ffc0a8812b1fbe135c0718205040621c44b2822d0cd9018e02e8063003e3d8c017931122220bc411a805b001a4384000910500d616842e693f5119e234c9939359281241740e4816f0cfe44ec07386a50aee01d637a8fde80d7007c7b184b1223e016c000910500d2417401f803d227614dc9a74069801a438400f8f63005e4c4488886d105e203cc206805b0002441474781c9227615dca14909b2b9602949f84063803e3d8c258911f26224444037844480bb00bc0bb405b803e3d8c000910508ea44a423c85bf222100be00f8f63001a021c870401f811a00348708001220a00d40179809003d00be00081f72209007e00690e10002441401a801f00b6232a00fc01f21aa0034870828900be00048828035005e4444031909b00fe44a49b294a1223e44ec034866b0d42099402e800a80d3000488293cd109e135426b905d00160dc47ef4063805e444400690e10512017c0009105006a0e14034867104c21b2c9e682ff226e256400584d5223e4cdcad19028805f00348708001220a00d401788d700b7212cab7402f801a4384144882507021ee417f8449003e43549fa802f00b6002a017c05f0002441401a82330d423ec49e6802f108655ba02ec2ff00b7003487089592d1100be260863b213608d40009105085a3a2c746855f0882184445988390b76213c82e802f00a2209c05d8117002e40a2017c56102da577200fc12f001b0004882800d055a3d8c0fb801f20ba0004882800d054e435435482ad1ec600d415590f504f208dc017911100c20d847ef805d10864c9c9b4939d088656ec02d84d100160b4c88f94630edd01760009105006a1ae437581de80b70004882800d054e435435482ad1ec600bc888806106c23f7c01a82ab21ea09e422195bb00160b4c27b94630d1e037a017c001220a00341568f63006a0aac87a82a721aa09e4017884326d24e2403a402f803e41740009105001a0ab47b18035055643d415390d504f208dc35c86eb2052426c99b86c3223e173c7ef401f8002441400682ad1ec600d415590f5054e435413c806b111a51640ae9029003e444499b911f00c6123c096401f88fa519a006c07921aa016c02e802f1ec60004882800d20ba04cc1489029266e444423e8061003e2d4405190f480f3016c0178f63027e04cc7ef9029009a01e4346406b852a21a202dc02f1ec60004882800d20ba00fc035902900b6020c465884b03ee0222041c06b005e3d8c006905d0db2000488280830016202c05e847521ea07cc096829b16364354adc8158810700bc7b1800d20ba000488286a1264a44a2035c05d005e3d8c0009105001a417401f9337222211f4030808910864c9c1ae807480bb00bc7b18001220a003482e911f091e018c02e90f5025a435414d808300f21a34026816300d5020e88f802f00c6017487a8f63053600340b0806b83e62c6a031d11f029a3d8a02ec02f1ec6116c84d805d00024414247800d20ba00fc0448843264e0d74051402f80024414006905d007e1b6410f90d5005e3f7c031902900d640a47ef911f0002441426b82db2ad621544628fcf091644a2035c4b11016002c035911109ba1d3489b406b8002) (ReplayFast.packedGroup 6 0x4440fa861b0a42239c059863b15b655044f0413f89d21ca4294842d085e10c409f861901a6138446d932b0a4204444ba413f89d21ca4294813b885a10bc218831712ea289408886170e1e1484a1184de82732b6ca938a1a826b1cbc29d917482671cbc8c0412f8a861382096c433085e1e742de41178156570a084c42d086610c430b889b01eb236c9b940f3815207aa073c61b0c2e284a06fc70f0311037638784d8818f42fc45940c58b0a17942c440bf806a179c4d6402d805a02f69908322816f185c08440b3886210cc43740af88064cea052c6252cbe11cc0bd89652cf24b2a036c0872332032a030c18d010d011e0e6954703d2046c08f8040805b182c0844015881618ac00a4029a4ba16d485e4009801202dc3e487cf00521bc437986d50db21b4c36b802d06620cac02391a1235241c48d3857b0ea61d348cf91a500c2166caba95ab1ee60a4489f40619ada4c046954047865601b4147829b014a011c7c180611e9102968e691cf20e645143a9874d261a470c8e595ab2361011e2d480bd008e4184030914c808f03cc023830a80db47448ee91ab20ee47843a9874d06560a6c147857b238e002c7c2806d229d00b600487c90f9e00a437886d50db21b4c016832b050a0a0c13d8f9521024824909921722c215ec3a9874d23fe002c036c0a52b560c842cd8d6c805b02dc03680090f921f3c01486f10db21b4c33b80af050a09ec016907d1f1a48148ac92070ea61d34079875f23ee480c1a494f32b56479a016d48f119e4c9c016895f1f223e4c7a587530e9a0d747c58f8f2b563e1a016c02d2422457c3a991fd014a146c820402da91e233c993802d26fa15b42bd857729ba41e2016c02d28e602ca05ec06f00e20c842e68d6e8167011c0249152815f0a0c01440618af60d4449c4009805200241418061016e00243e487cf00521bc437986d90da602bc036828504f63e347c88f9312be523c3a9874d0ebe02f44678f8b1f1e0d244a095ab2f423e1a057c061001202dc3e780290de21bcc36a86d90da61b5c7d283ab0b9a02cc057825f215a42bc2d48753017e42aa030c009016e1f3c01486f10de61b5436c86d30dae0a0c904921306560a143a98f9523fe3e9405f85ab2161002605b87cf00521bc437986d50db21b4c36b800923a247748d5875306560a6c8e38f85017e3e942d590a8801302dc3e487cf00521bc437986d50db21b4c36b8677018e00247d283ab01660e2419590a7214a1d4c2d480bf21450026030829b1ef63e0c14787530e9a3d9c7bc8f7f00a256ac0628f870d4a0022063d1a12352469c19585a90ea61d348cf91a5017e3dcc148880f227e233cad5932729423e1a05fcfa5008a17341b183211add01868ee91cd23b602fc7c0806126fa15b42bb94a9236503162b6857729ba3dd2061c02b034e06b40759730817f469c7c08295229502f602896e6816f1f3c01486d90dae02fc05e80b6817f1f243e780290de61b5436c86d30dae030c8ce91bf236e46f48e0828f0ebe1d4c3a69141236a46ec07995752b4e0d248d680bf1fd9030e141827b23e247ac8f991f522aa1d4c3a6875f01e647a48f783492aea569c8f18ff7017f1a942bb97a110621bd205ec2850536467205bcf8905063dda014c6f30de200a436a86d90da6585c05b8ce3017a33141948427080e32ea05eccdf0ec2156c05dc123064102de36986f30de200a466f86d52c2e338c29b86d90dd21f3c40e8ce1016e33149808cbb0dc61c44397817d12c502de1d9896d25761b8c9798cba8053208437986f10da61b540148ce30e5e1bcc37886d30daa00a46718a3b147e1b6436b86810cee1afc95491df24d201b405b92a70ebe5bcc67080bb0e1a1c2445a867511aa21243a340b78de61bc436986d50052338c36c86d70f9a02da014c817005102ee41084e901764a7c96a871e81771cbc67140b7816e4aa48ef926929964a6205bc72f242902ce37886f319a21b4c36c80b326020cac6ae40b38de21bcc66883311a3502c6397929e815f0e3c6d685ad0b6a47aa052c2b320a9005600a81b08147005411c4099802a1b0a049c0150131023600a81d08117005435b4089802a125a043c0150899020e00a80f4802f005400b4081802a1a1203cc0150d0501d600a867c80e7005432f406b802a180a034c0150b39019600a81d880c7005417e405f802a15f202ec0150ae9016e00a851280ab00540ed4041802a0fc201fc01507a900f600a80e680770054a4a4039802a0dea015c015005500de2f88220806b107413f40338a964eda018c60d24ce4f42017c4370f9e3d9414290e2803f538cbb9400d8dda021424e4001801a44b40009105003e12547b1848d223e11ec0f39110804b15cc110401fa25200348968751226e00dc0068001005e007c25c803121c21b7c040933d220a3d8c01a8025225a1bfcacd95c90632191c81487990d72210c99394a12b5e44ec26892d8806300048828025001a44b434e884d005e3d8c0009105001a44b402f8025049d00be012801f001a44b400091050066438401c90d5005e447c2539129222200ec49187f9006244ea01dc01f005e447c2539111001a44b401990e10d8e00940009105125e00fc2d8803b1fbd00ce00f800d225a00cc3629111094e124a019c02500024414006912d0d3a00f43a8875b226e447c26e8033007f))) (q (ReplayFast.packedGroup 6 0xfa407880e503d107e6062860d0c2e2b820f4d661043d031e0e181d9018e5494aab818d03d607e410180e703d22be455687dd0401080ea92817b085a10cc217858111de23d447b88c92c4a54940c6930b019a555c21680e703d2080c3ce88ed1555080e21688ed15d107e6a92818d02f6555c062842d086610bc578858101ce07a44778b0f156623dc31e879d0b6d07ae06281eb15e2184457040c7818a07e430385e30bd25d1496880c7161507e6062842d086610bc0fc817b032e06341018b0b15ea079c0f4858127522ae44778b1511ee1e74b12420383f206340cb817b085a10cc3ed82030b0223bc47b8204843f079c031821c840b06640628205041b076c54d4205831a065c21786950366079c10e4203818a2bc40f381e927522ab457c82018f3a04fa0a8c42d086205420fcd4d501e203940fbc063028107ae304860b15ad031e0628af1018e2a6a0ecc1c30c5a076430e8177a9ee06340f3821d0446072c0bb806283cf047c0f341e9aa8e07440f3c11b005507660e181d903ce07960cd92ad29ee07920f3c1e70c6a07ac0f489a322d207be0ed899283d318b40f4810329ee298c99a9319031a03b403181df064e2a020f4c1e70c6a07ac30686350c5a10b4219842f086253dc0f441eb95ea26cca7b86090c5a10b4219842f086207a699a931902f603b42c080630a7223bc10e932b0222147a0f3c0c5161603148b494f71536076c578819b255a0796a9683e901da5984031802b03c759ac10e41df80b608720edc61302e5031e3ed842d086610c43098775018d0766a8b81c283a72074a1341c3818a27c40e186090c1a279cb8a89f6838703144f8842f0866070c3ca96251072247c31a8653018a14dc4f841c3838627eca4581b3018a27c431a8433085e10c42dc88fd1076192cb0b82230e520444293417f83a218a410e822303aa17ec043806d02fd074608f953e838703144f88635018a27c421784310e5e14dc3c7851c827f18d4219842f2c4a04fc41c83e52a4506fe32987a109c106ee0a593a8837318340dc40158c9600520dcd715144906de3ed81b882ff00fca6c41778bf601b20a5c11f02fd02262048088828b0194ae54141806e4cd2084c8f127f1039ea45930b2a4a02649d440c5836e031206ec42d086610c40a240c581ba031441080e7160a120c50d40dd818a2084084856d01ce03740db8ac9160a190c9828b01028205dc331951b2a26187c54b840715b654145344141836e03140738b050376042430a842d086605040a541bb8212039c0c189eb2a362a5a0a5c1b701ce031458284e90e5206fc473842f0862052a0dbc0dd036e43244ed41b7821217540df8109085e10c44ba816b1f81031608481b7018a07d430a81c30baa06ec0da41c38c7a1f7405988f901ba3f040d9812d154e47644ed40c5836e18f441080c5062e03745078431038625d433288fd0222260c41d836c818b5bcc0e880c5062e284a062c0c5036e18f40e988db11ee0c5c0e1c10901ba10cc2178a0f0baa070a0e9c1bf085a10c49b941d1862e28920e1c5b9037706cc7e040c5836e18f40df842f08620314477932b037503160db81c30c7a06fc2178431018a23f441d81ba838704243098611104203742ea8667159e283ca908abe818b04243098607036e18f4410842d086610bc2db879d0386102c0f7876d018a05ec99a91951415070e51294ef157106de07381b70fba06fc084842f086207d430a863f0166239c0dd41bf904214a433341bd88361e742db88392a4505ae0d981112a89055621984310fba18f444d41098fca042209fc433085e05aa084c15515f24c1457a87db027e285c40d864303ea039c57694130a52198c30f8ad70c76042209fc155104207ec241813e82ab05544108645062e3cb450b41bb8e5e14720dcc61702a506de18b8a1a82ab43240fa87dd01ce03743f28aed158605dc31e8fc12de606cc0aa8152836b1f7431e8152828b184427081450b0106c6216843109c9067eb4e861b27b5061656b95f313c1039e32080e70c46543a0b3c63f1135039e320818501ce08ec5748a2902ce04cc58a416781ba059c56940e78c82061407341338c42207c33140e781ce04cc0cf40e78c0e039c331413383ea0f940998a12833f1cbc31f87dd085e10c405988e725ce149a073c81f01ce289430c8ae4830b190430f950e82a710cc217815282ff046c01f861c82fb550c2934179808200ac22a859682ef279c2ea89ea82b71f74219843102b505ce216843327a21dd49ea416da87e17243d9837c82d702cca6d4133885e10c4296863f02664d420b4c7dd086610c431e91332075059e387842d086214f426c414bac0e148209dc8752c95029622780a50eda580c2fa870714864eb206ed6f30276154c4d9814b085a10c4a0985290a9a03744cf4165883a0576296917482b745dc31f913282ab186c30a8af482a702cc47c85b8829704ec0a54151a8ae1c540a6c9631192139a0a5c3170aa6260a0a3c76d0fda1c1cb01414191e2160209dc13b282504fe18b8a28827714a42a6813f2de610cc217843102762b9457483170fb618fc3978a130a3a07d430d830e827710b4217843112ea04ec088861901a6138446d932b0a3e18ec31f8b052a8227ea09dc31702761cbc514413fa60a13a4394854d0a5210bc218813f15ca0c5c4ba87db1426) (q (ReplayFast.packedGroup 6 0x26fa02ec13913cd00fe063803f00ba10ec0a541bf8166068e29b9778830b03b407f802a82972bd42e989f72a822c02063c03f2e2a031a07cc44f0a9e17d427f40c7abe627da01fc03f018e03e209fc9fb13ce08ec09cc5d313d503e60cc89fa818f017401f80c6809f013ca0640f5885a10cc3ba93d127a6161a063d5f32a821f5c05bcb050ba62be201fc05d01ea02dc2e9803f030a183431c852b027100fe05b85d70ba618e4081803f01f24c6c0a580c712f900fe98d80b70bae174c07c813f0ca2040c316860d085a10bc21880ff01da052c4f389db1392102499a8089089e1004a05803f0bf25e144d6876d139e1fac0ef895b00fe3b4c0aa414b81da03fc31680632be62b0c99a83db031a024c0f8413f827e25f44cd844f29ee54b4a9580ed0bf21594b4a802a81f303e40bb89e713b6052c2a79433275905de30e862d02ed02de05b8adb034627acaf9916915da4f4454b41a38c1a10b4219896111e64c6c07f80ed13d657cc8b481f715da2a5c0bd87750b0d02de05b86510c72183409cc70f085a10cc21884df1192258c1f087ec816f18e430687db086610c40df89a7016e04e498d842d1cee13cc0d140b7837e269c31c860d0fb610b4219842f08622b6c2a080b71236247444d88b91cf639dc73f84e113d6127c06695f30fea53520dfc6390c1a10bc218948915b614acaf7891b123a25a499592bb22ee147c28e945715060444394934314d1068e29c8e7e827f269c2e989a28273226c48d821881eb550407a41098a62195a07ac05d027e04e44f0810912fa1834216843101ea25a40489177139d04fe0fc8139821252244be41098c92042432883150442044409c89e10c5a4c6c04c93348273070c306842d086203d2084c12b0c7218343ed80c5085a10cc2178431021227842a080b71236226c73b8e7b1cfe127c2ae41098c72040c063c03313910176063813f0212076409c81bf034655044be860d0c72192418a80892d2a04444f381db13aa01744f085410ca6246c0e1d32b025d068e0d195410386272420992a08387068c30e9541049627820d1c6390fba05ec0d18053041a08140e181eb11de0f944b488010402024439b89ce841b065411541a382f608341028195034608ae324821f83ce088a106c42d1db207aa102c9e7032e08060c681e7276106fe1008adb037e2a5c0ed8aed13d618349a482052a5906fe31c820115b60694576860d085a10c42958653123a22e447884e1037e070a102c0cd02a229a2100c9eb22d22a5c0ed81e515d904e60638139040227aa101c72f02d5080609f81bd03b2042421783152a9a044455c841b125507e629589e0827304240ec8639027e031c21684332a822c04a92930b28a605ec0668aed0c12160447a88f111922474329853911da04e44d341ef869a43aa0ecc0c5018e076457e41eb886610c4309885703850766aa089f08337066c4f841c3885a10cc3098580837f0334a6b41bd8c920c5498595250373026411041b7acb24c6a084c13f0212066640c933282e710bc21886370a390426063813f02e62c54582819915d20314587810913721504306842d086610c40dc80cd09c2237c4798409036e2be42bf87750cba2a8a0dcd4d7018a2c3c08489b90a821834216843308621c3c26f88df11e616040db8af882130314587860d018a2c3c21684330c920c5404482212d2a044457c81d7010e14ac09794d50212239a0ccc0c7160a04fc0b98b15033206de3248088833318b40628b0f0c1a10b42198af9036e1dd4551819912c223cc3b241938ad2075c0c992ec836f2be40628b0f0c1a10b4219857f11e625840ccc0c5161e1b8c0818a7a82e720740b98417213a59bc5748b052a821c9caab807482e703140b98813161e2c1429f819915f2158c3c4943d13f50666305842d08620664b8b84e0833310b421988df11e60f320b9c41728d254cc84e87070eda59bc26881eb018a10b42198431161e2be42bf853f1ad623d20b5c42f086214dc28e41538e6e45dc4758526827f031c50d9541137d04be21784310c6e147a063c42f018e04bc514948b0366054c32596eb10324e7c77b412f818e070c0b580c5143e1f74097813f14161e541ed81cd13dd054e063816b018a287c31a81530fb6289440a8f1882d7031c0628a1f01bb18240dc8a16818f070c0ec80c72a2e0372097c63d086610bc0de40dd81ba080c0fc80c5085a10c4a6a80cd02d626ac570812f018a57cc578842d0866236c46f896911e615fc3b687750fae2a6c58783bb20762aca0b5c0dd29aa0334af9820303f210b4218863502e605ac4cf852b037d05ae29c93350be210bc218814102d6088a0b9c635019a10b4219842f0862268c56b85410401037610181f9085a10c40bd819b033207bc0db80cd01ba18d40b98ad70a8206fa0b9c0dd0c6a07e421684330b0223c448e81730ca6150454840dd818a2bc4570852f01b906de0cc819b040607bc0db8ad703b62a420f7c199033607bc4d141b78332066c06281b7041a2bc20dbd3190be218d42a080c5044206cc0db85591df9080e062842d086610bc4d98ae51616150431a860b040605ec0cd8af50b02037447780cd01aa23dc53a85b9082606cc01b8216840753540628b0b0c1618d42a0842d086610bc21880cd0403138446d88f70b7206cc0a040c78386031c0f4d2ad2a5a) (ReplayFast.packedGroup 6 0x5a607a8169031a0ccc6a3416982d243240b941d9a5fe0d1a0b4c16901ea06341998d4483730cd41998cbc82d303d40c681d9040a06e41138168840b1d240b941d9865a0ccc681418d91ca05ca012c2c70826076401281df00b6018cb518222804b07140c6802484070fec10442018e0e17ca0fcc8e11a7d07de201861b0e1e58dca7e41db88a214020bec559201d05a607a817311ca14e40ed81f70c1a0f6c232891d10ea4aec0fc84032a92576cb4e818908e603340bd87070eda05a468996ff0fb205f440696d682d31834232891b12d20f3c1dd8169294e34820fcc637018e31a20fbc62d263653dc99a80ed031a018c0ef41eb8e0e5a9a0f1c1e301aa034c63441e39a6e034465041db8e461a4c38787111a6d07660cb80fd29a906fe8bb8cb2807f00fc45a417382e603d441092d506662fda0dcc33318d106c638786172c22236c464896912c622749a8419b89661b844a84173988e03d462481730362066c0cc8bcc833718dc0cd41b5923a08620d8c173189203d4625863903362f341d2819f866a2f8a0cdc54b0c1a089cafe86570f0a2fda0b4c1691a91065698d88e3281603b403281de82fb54ec69f417381ea0cb4604416b87fa5eba0b4c637006502fe29c80be828f051c3f54167a5f2247209fc33f2cfd03fea86826f00fa087207ac0f516ce04fc410842907b203fa04cd52501324c2a09fc13f100e2caa0adc71528ae054e4579474827f04fc5bc8bb51762054c5d980f516ce2cac99c83e90dc6256c4b48331294e2d4cb878b9282a7545c59541518e6e14ac8bd413f96560ca44728b66825b10f42cd40c5818a04b4b79813e825b2ecc0a883171682054c5da881b09d2056c5b38711025a25120adc12f02a1054e31f80c482a3031409fc63717610376ba18964818b03145d896f3018a2ec406e8317168103760628bb101ba04be41092d481bb03145d88bb316ce1c444a280dd176a206c274812da26a5adc16d90d681bb23844ad89692bea4bd4a538b790f2a04b45c940c5818a10ec06e412da57203fe1988b52818b037440e80c481bb03745b380f5880e4ce459540c5a5aa2d9c0638bb3018a03d400a8bb481eb031c5d9840b2ee214dc39783311202108c5a983c1172503165b380c5168103765d980c78e22100429b933a818b2e9c0858778816f0654b65405d88a2552a01fc0c7025a037401f8ae900ba2c5409780f513710176a8b812c807f03740969541007e545c58a403f81ba2c1407f805d007e031430781f5086610c43ed8153206a21c40bd80b70bae2594569960f08e504b609689f7007e031430781f50fb618dc02e81be825f017401f80c50c1e15040d8412d818a18dc0978815025a017401f80c50c1e07d421984311e3240d2097c0dd13f504b6b8a80dd027e031205bc0dd016e031206ec0c5007e183c02e843308625554bc6405d807e0314113805d12fa545caa089b3134e18d409688192916577c0d980dc825b00fc0fa843108660314307822700ba25f4a8b89b30fb655044d38635115a20ec4dc8169132e551c0888537025d0176063805d290a031401f843308622c5431b955511ce080a02ec0c7007e031430781fb03ea10cc21887db01ea27ec31c955502b621c447c89cf12ca23ec3b9809108e617e42f881b313d61db40da812d00ba27643b5872081eb1f6c01f80c50c1e07d421984312a820f6c07a80ff10e225cc4b288e111ca29ecafa8a5881ff031431a8639160903d63ed803f018a183c0fa8433086223ec3b984210246063c31981cb07d622b418f96bd10761ca4b9f852902e503763ca80dc818f031431b803f0c1e07d4219842f08624ea40888819077a577c39487ad0a4e20ec456952f1df24cf49cf807b105d031606280c715e2054406280f5161e18fc3ee803f03ea10cc218861b01fe21c44ad8973294e23845598a6f02ab101c9074153807e07d42198431033d0546b8a8b0a818f031406389f081ff031407a8b0f0fba00fc0fa84330862059a063c03f0c2a031407a8b0f03ea4bbc54d95412a2e2bf458581550eea23bc06340f5818a03fc57e80f51616522c0d9864b04460444409863b086610bc21895df077a1e54394817d0b7904e63db881081ff031407a8b0b102654ba07ac0c504762bf440c83bd2bbe1ca43ca803f0c361f6c0fa8433085e10c431d88ad01ba20ec0d9965d0a4d037601f861b0fb607d4219842f0862542a063c03f085a10cc0c18586807f00fc06289f1018a00fc50f80dd29aa4c642f8822102de088c3eb8197018e2c3a06ec0c5007e03745788a1f01fe05ec10781391616184c4f892d101ea2a6a0a6c64903720c5209cc0c5007e545c4f840ff818a00fc50f814d15c218b407f80ed042a0fa44f880632d1604e20a6c03f018a287ca928b0b019a0374578814d02a229bc07e80eb13e2018c01b41518c2605420a6c03f018a287ca928b0b0c2610b421882152bee104c54d8a6f0eea1c540a6946a81bb031401f8a1f0c52037499a4139a9ee03b40c2806303c5037601f80c50336287a063c63f018a10bc218811100b6054c54240b380aa089201fc03f01ba18dc01f813902d6239c474883b107225c40598a290c6e031c01f8433085e5504325948b143606cc2de81c38f2a5baa059c7dd10020f94059414b8bf215940ce805b044504e601f87290e5e211451440c7807e))))) (q (q (q (ReplayFast.packedGroup 6 0x11209ec24d074a04f2184c409241d0c1e29f86530603246c48e896926560bf63ee84c10e5e4bd49a8851d0b5e0f9443742a38246101c16392f326864f6417a92ff25fa118c15196a885f75c546bf4045844608742f8804485ef1e7408942f582465afc3b9417fa07645dc639404583a205fc0ea8087259e0564022821285e3555ca0f952485db4aec371403980720bb400f8b2706662fca177c54b2a71091e98f86e284672fcc5939539179100e6176824704760bb4324803904460444177954d04661304178953b2c260bd4aab8c2b026a314217acbd3026a2f12178cb2316621cbc20d917485df553400f8b1d17de130411d8bfd026b106c09a42ed8c9223ec01c40b387fa02ca175c0d50e265842174c33906a90aa61e4826b01565bb2138cc6128ae325a136c2cf0e7904f6163813c84a31024951940b010d093607b80c2837b4cac3d140b3883604441f9409982be0584021810c807308ec05980990072301204cc0b3187d00e60598039003e2c9c1938bf2807352140598649187a45dc4b692bb00722f2404c8089055100e60598c3d22ee25b495d954d062a192411081d703ce0444b4a841d03121c1c3a186e312562fcc22f840725aa00f497982f70f9e1f141e883d904a209c413680390b8d02ce0598c0f016614fcaa68315022245e460040b3849a0c5408881510166007c0c940b38c92022462281bd18a2026460f873301660982126d485062a04441748c5117a6037c4ad932b04990ba618a811102a10b961948b3285c30ca463742d9a70a2c6a16acbc3044e2c82168c63901290ae65e9822716610ad658e8227177d0ace5e88227165d054ea2b871501b2054a158c63902321ff2157c737223504f620480f7027a4c4ca6a42478a82091a156c41d0fba5cda155c2ab2eb103762a580dd0dc500fe9b5803e85575c54bae42a9986e4f4460a42a78e1e1c4c5fd42a58f222d1c06c8b6c85430ca45b6429d8f461cbc3998c0e81f3189407c402d844e00b2006c54900190a6e2e986aa818f18dc06341738fce05ca0cfc01f033d030e97982c7080e030a14cc4030fb10a5e31f8738852b100c39241138ba6044a094c539025108c629c8b26843f183c3058c768343182c3048c3683272cc41938bfc817301140ac40b3a6a64f4204cc6490326026407880e503ce02ca04cc6490326087c20781a1042101563878d4e809b5d6432b402784b601440268026803f4b54472801e805f1cbc480401fadb2553401782c7080e08c49798649005e015404c83d90f9e4b8c110801f01722c6a13fc41b04fd0a4e39b8b70817302e421b402faa8200ba148c537066d00bea0a8055080e026458d920f2a320c54a66802f084109fe20e8b7084df0cac5bf426d8f661b9a126c73304c1091614f8291232108de1a7907a846b0f5c15f4085858e101c04240c984da4f62061c2b905e502e6a0793c6811701240228596810b4c5413f82f480ab015496a407583e6241425c405580aa0c54092808525e61924b6c82c70476101c1e283d90f8a08c42e3822100ea007c0809301262a091497f808a810b0c5402a8099010a0b1c09381250c9a15649799541080e0f643e78075110e3cfca0782f280ab0c54a0a95412d765acc18a84070132015421096bb2e1608ec3a18649080e0f141e887cf00ea596411a80c91e820934118826f05f1015618a96bb00aa19342ac94031e81021604296d9282a101c05c8421241e1f141638649046208dc2e340b9a6864f6436f92f3078a1f14a609668810b5504326855b010a505405c8f41020203bc03a4085a82a207402a823b013202e4326855d0fd23d6406180850656300a061d75901862f5a147c99d0e9a1d5c93c41d98c1a182c61e401b880e4d0c9ec801b25fe4bf43d3839e80370b1cb5e93430036076202ad68300a90a360758074848b0be435a82f2846318043b483f48073159c3b482cb0071030e19b8be880ab101c324954104425a5402a81d729aa030c028824504610a2e32685590a6e4482144d77125610a1e08393d0850b5b0466996cc850736ac6f496df19710a06a68891c82db073c324816c84ff0134a01427984f22eba13dc0410b3109e65a38b8b2dfe2eea137c4f50c0909a6adb8b2884cb470c1c291f684c318dc3d1425f896a12cc37c867e84b31c0c06484ce849f2374af8424b8a562e92123c52b164d091616382f28487156c27f93b30a0508e648d896925e9015607580fd00a908dea37836b260108260758208845b18241164235ad2a0eb2119c649044608840eb805a845b182c6ec42258a6e00c2094c52b17550266324954d044a104c0818129058e088c11081250132015407e9693042221e402885f705f60fd433d893682530894324822103ae0c54aa08129045a061a0a8c41d02a108c6aa086490442075c0948314845f152c0184129ad2a104c09496590022030ca6a422d8c9208840eb96952d260eb4b2c931929aa17dc1ad422ba7ba0eca112c6492a82088c08892f3075e08ec1ec94852db2089419a9384844b2c64aa6864916462cc45978b210c6e106c495833b08be4e043d785631651067e0b496ef2a2e067c07a42198f2a4ae210ac81d02d106b600d800f035905c6010817105a1083e21d8168841b1cbc8ba420981fa00aa102c813077a577c2e287a900bd02de2b280b6831b18dc08a87330f45) (q (ReplayFast.packedGroup 6 0x317a209c32718bd06b6a0f81ad28391036b6c840c881f34441938b86828b0514b3e821c881b0cb45904401923a0a6a1ffc5d313890fc61948bbe827718342a580af0cae1c1c48e813b0be50806aed8189019a08021f3c0dd177d045608a891a87cb23845d641158a7204542f643e18a8a4eda168c53705a10a5e30781f50abe174c08982970b6d099613290b887bf14c41ebc5d70ca50f5646e88d9256e194a1e8c6e316390f3e1968b30879b18d41dd86528797053401c4319968a2ccc18c83b287932d143718b32829b18b499a814d042d0f1e26095550783168c28e43bb8ba631121dbc5d7014a30d21d6d03b18010e8660680c717d50e7e2eb8c02873b55845fb439b8a9e02920edc54f023e079c04181da872f05fc0df42c9859213b21c7c1bf12f632821c6cc9f027a32421c5c5a511350e2629b894e870b1e7481d88bd25b90e0e29f83818f3a57821becc6f207631821bdcbaf20762e4205cc6250529012ea1c804b01710dde6148c4f0f3a311a03ac7730246029cb9f80b1038a020c2aa86f900ea1f52059d3c107d20f040e680b307510d2e05382352696047c0e5821c846b0f5c11a82b70dee1e1a171c61b0fb60fe406c82e328ae256c4b2882d107a0d2a059c0a70cd20f043e180b306ee08d21bcc33b08325c4c4524377878e029c1ad81f30746554c3ea4373831e0dcc99c41798c4a05e21b9c3eb05e90236046836d01050b8e38a80d905c6515a173d43b05cd0dc6a578677260d028622793ad09921404b6480f8812f028404b802a86df004ca1c436d868606449b142f383a20874179815e86d750ec9dd815886d3153cbaa435b814e4b321a9c2ad12da529a188c5630e410bce0ea808285d3153cb0142cf8de61f52135c12304d6145cb9780bb059e4c0a173c80d29ea1412109d39f0fa907de299877a82730c4409c416d8322010404184ec804f105c3179499004d05760b693b0826b029c1e380468267065c109412fa63a0e4a01ec2c70ee6063c09181c503960bd401e80b081671f0cb2840b1814e0562042c0b3016225d4088812f2a9a0c5c09a8b271792308c11d8c3f083604cc29d8c3d08060ccc1f98bf30e0e02141968c04826b25d4088812f2a9a0c5c0fb813305ce04d4410815c826b25d4088954d1856130409a42e796322c8c597852d0e1e100c0e941f7862e04cc17381f729da1efc812914717a631446228607183e034c38782e883ef206c5e981f718a10b9e11d8b3082671904099412f8fca5bcc0978c3d164e30dc18b8bc91042451c60a93d112ca20f47e480d125aa2fca097c7e510425bcc097831705ce0576387815c85cf20848a3831702d218f43ee8b2f18862f4460e855f03ea034c6668fc8825f2084b798317228e0b9c30b870f025e2cc46228bd305e6307a097c6452d2a3f0418b88212e4a5c0c96a8723025d0b9e18b8821228e2cbc6218c5117a2307430880d31f9221dc46488a105cd0bce06982e98eea1fbc97d8fc882bb4b54391810b025f0d1c80e40b1816202cc797815d180a0ca40978bf282bb25d408896f31e5e057214ec40308022efa058c0b1016604bc797823b02cb2ff41948c0e816302cc09780b082bb1cbc0b2829d07be057214ec7fb29fa256c995829c851b0ff42018bc281630a3405988211e5e5bcc39182e9054e1fec3a180b082cb1cbc0b28c0c85cf0a9c396428d816604bc059828d062e19144ba8fc11e5e5bccb4a811b1042154c334914705ce0ba65f9832918090b9e81881ab098e1c8c1ad84e90e561ec436d95a5002619e40868457016a094c37d82e9054e0bcc06c82e717e10bce80390191e8652947f542e9977e2f2c5de8713178e10fc376924285cf03640fe8bf708c2422211ec11122e904f6b479456818707d480d855f199902ce61d8353080e030c59694270a8604f4626870f03ee2f3c1968c0b2db20e9440c920f1836006c62780b31851074e20d83f2827b030c0e98b2c81870d4c2038c3b051a0da416392f3027a0ebc5e78619290a3134387840301be25844b188a311921cb406681fd262a030c1798c1b047a0ba4173436986a6302c203842106560f645f2435398762fe43898353179e18641ff80d90e5a23244b1948529fa31321a9c35317f10d9639688c912c606221b1c33b07210d86600879d18110d7e5e2879d17990d76615879d18910d6e5fe8c51183e2f4ca828c4486b3100c38b435787d60b34b174355aa9a3002146d48505190d1630c871306890cf6bb389790f010a3619e8c3b189a0a345fc850b179e0d4e1988356851b0cf46268c3b06aa0d4c62796d918365c044ad8969080e185c9078c292076311c1ac80fd05190d662038211254605ec620877526da0ebc0c34357874a2f921aac407067a313461d8bcf01be256c4b48353189e483ca538c2886a7206419e8c3b189a1c3c96a96ce867b0cf4097872306a62084afd8bf286a704bc391833d104258821a3c34701aa034c5df43479632036458e415d8982057214ec975022218fc14e433d90420cf20b2c4c102c90cf696a833c868b558406c887711921cb219ecc3d0e460a9c89a43399af61b8c67f431d8a6e271218cd2f70dc50c4e208903a861f1044afa430d859a00aa185c53f24cd093e127897285f75a3448d404f8b86013c25c424d85f6361207bc0f710c253542f881872d2a4dec11040458246) (ReplayFast.packedGroup 6 0xf9206bc5370e5e0ac201fc4d100ba0b44a8b8537044e550407a96d9044e18d4329891d257611e42af88f10b061ddc3b88031091221d47e480d7135e060c2c0891b265625a418e955520760f54aa3811102261cbc0fb84c5279a1e6c01f4479971223845ae43d5923625a448e863508fe1212168c80705a1070e0e1816885a301741688b3f0666319a168c05d2a820e2416843d38926325a1c4c5d305ed0b46aa0805d05a20bdea8b816885a30174b6c863505a20f0c0e685372a2e08bc089879513dd08be1178c8c85a3550402e8225aa2e0892117cb47045e32e2112c537071232e417b8c9683f314e45a2405d900e0f54014d5170c6e00a41238225085e0b441ad81f52a825b64afa896d257601740fc8de480bb091c01a85d700ba0f4c3718db880bb550469583db0bd602a42a7961503e201740e281ae85a30b44217c3291a8508960148247006a5504112835baa8e0f0c0e6835b03e259fc04e834303cd0f8e1948d48844b18dc0fa8225083a0b442e98249100225b495d93d11b760ab46a34225844a0ca423d42258c6e08941d5c3291a9d00a612380352a8200a432593a92916545cb4a811b0366018c04e83ab1a0236046bf86350a6e23844b288dd0ca6175c23c8d6c87570eac23c842e8757070c6c287750c6e14dcbbf41c38c6a14dc329891b11ee070c96e4029848e545c0148d811b0602ceaa08d7f1a0223844ad833112d2331c81d80b31ac100a6a8b8247006a550431b874307fe122c1e181cd00521d3c2174029806a127c0e685370e5e044c3ca83ab07c600a2245c6370932174cbba8d630492122c9e844998932127e1128d848933060c2af840d04c6359a1ffcd870a6e0ffa1eac247006a550424c849d2752545c08883d50652319a1eac637065231b463493d10e6614dc2e983d4893b091ca8b82e122ee25b495d849d18ce1b8c655449d85c245dc4b692bb006a4f4424dc32918d912661239541006a545c24c42678ba6099a24cc63718fe31e429b8c7b092f174c0184495aa2e5d5a123c45f0ee6048c0e581c50929058e01c891d2576058c1e68246892b020c0ac4493996240ec65c42598bae0962247c4cf2cad0c765b6831d17750f3648d891d12d24aec190903b0dc630aa123cc5117fa091c1e640978196025a1c4c7e702d20e241bdc7e702d218d4371895b12ca25a446e848f0ba60dec1778cad092340ec648448f8c6a50da1c4c635090a25cc46e8389091b319c1138b648917106c337448998da089c5b5448586fa089c5af94a716d9120e01c8231129e05a223fd2bb08fe238421b447f8dc6325a23ecb9905de326202ac0551a7911ee6a185d31a9111e62a7805c88ef031c5d64471806632aa237c60d0c1e31b2233d2f72d3d11861ac891c80ef01dcb63445f8ee6072c0e2818f02460274053830c88bb316c660953b16ad116e6dc903b1bd1084e05686f903e2084cb22427184e2323a21bcb97086e54e4692439d987a2fecab08bd082c730e4624945717ed04861dd8c4a823b00e461c839d1799032e166811d099603a406540978a9e025c0b081630242020a1a0c34112291166307860b17910cf6bb3833d12f21d2c47f445797e630f44708bc884db5afc10e40bb824602ec18d86d304d909161228fc286432fbc81d8bfc861b0c34b5e4257a82e095c190434597be2ef41a28bd488a3031c5af444d923a21d448d89690c1e54d4aed8d252076353a118c53f0461112e225874d0ea24a1a225d28f0eae4a22224cb4d20762d62222c123282e02ec12bc31b25fe4bf436e825688871df4b644441859a13b221fc60d0c1e2f4221cc7010e3d10de2a58b96886b1be4160431986322d1a219c625052a291a218c1f50c1614ac2609177012a25b495d877f0ae211ca17dc5d70c1a151412c865305f633ea217c5d30bb235ba211cb7d2e2a2dda209cd072e2a34021d6cc7f2e2a31e212cc60d0dc6151493340a38c1e182463c404792d20eb201ac03504b24bbca8b8d59008e1b8c4728cf8808f00d412c841325de545c6ac860d0a6e0f6c31b95411aae256c4b2896911ba194c2eb85d31aa6355405485eb00e6011c0518d512076356a1ffc6351a1236341ff8d82862718d418943d587aa2592209c25911ca00d412c92ef16de33e42098c712a9221ec4b395170dc63562209c74904b10c2e18580de881b40ec3ce896f10720a5a12cc0352db22ffa068d48b038a192cb4a93a90fc2066440c93ab07b6545c3c1806b04b218c4b3d4035806a201c01a96d910324b542114035adb2103401a832911ca346201ac40d2db200d4472917712da4aec1ed95170652343c68b818701be034201ac40d11ca5b6401a840d22ee25b495d94890c725504a8b80d10c1e14dc04a83291a26345c2e985d708063444686840f8a9e051a206d6d90846101c21083d906562f621b8c96d12e2555441d83c0806b5b64196840d006a10ac1958b4a822b089c32b4035adb200d41948b5c81a30ca462f4035806a1034b6c8413291606cca8b954102d2192c32688192dd60ef43ca86db0e5214e4b2c96290e820dc426681152d4e034208ac6352eae103c2e981150ca5104e01a87d7081900d620695412db2545c0b486350e9200d41138412806b14e420b860f2a7200d468c40d18826089c7f080d301a2343a216c4bf26e9105e20b8c8a88470ca45f644178066))) (q (ReplayFast.packedGroup 6 0x23631292c92a8e07440e681350bf6046c046836d05ce00ac020809d2e1104ceaa08d8681d300a40998179018a00d40bb80e902ba45dc4b6817d03ea068c15695411b75068eaa08d4682fb5504658415daa820f8a074c029018a1d0c0998179006a05dc074815d065234920aec79d207625b424d81f50c1e0ab439b80d70a6e175c0ae8d3081d300a409983ab02f10286054854f014201cc0f880e900c505e60628d6702ee031463f860f1b1a106c31c856d0e8614dc397935112e6550412688dd0f3a194c2eb8d7302bb02a4227854f097a1d843e1928282675c5401441198ac6057204fc5d7013d044e2eb8312818b23ec3b980cb0bf2072c0e2817881874aecb80408784fe40ec149814e80531d24014406d91f61dcc09185f10bf6072c0e2808700da04cc015403faa820bda014c8072a820314061803f0052044c30796d92a76119469f8d11123624741fd896910ea40ec1038d1f02f607341e181ec8053030c014803f16ca545c23b4113aa76350a062d541018632b46548029167e00fc062849508c9031648d8969207632440e694d30231030e014803f0c12030c3c981132a8203140e681190f2a068c0be8168834718e414d9323052d0316b6c80c5034654ec68941a38c725b642e9953d081a342a062c1f7018905f610a81be82275b640898875123a0a6c0be9541034506fe20583b883475bfcb6c811310ea247414d848a82fb55046d2415190ea068a089d6df171657a468c40f5872e05fc63d40c3805200fcb6c9541071218dc06180c5191214e41f240c38c12550431b803f00520e2432a891d2576246c4b496d901861824aa08637071219540e6855f123623dc4b480f502321e543fe96250a1a044a08cc3c313dd03d6aa086370712545c11740c3adb202cc9e8951707a502ce646903b190500a640380f506b605440fa80f5006a030caa0817d005236dc69f83531afd00a606180f502a205f43078029023214ac059402982a2183c014417d885e360a0a8c0f5006a030c01f8c67195a31e40a88c9102fa55046544151818603d463c8cad2a8e04440a8849d193d05f631c903b12da25cc15688dd0bd2062a07ac0c3007e5b64aa0845f0ee6048c0c78637036603d4307824702fa05840ac8529019a195c990820282fb36446d08d9d1b2e106c1c140f5990e32b46488ca906761e740c083950762097411a8c56818700fc061803501ea5b7cb7f8875123a0a6caa09517093d03d60618609007e550407a817d0a6e0dea0bec63718f6328412781be81eb55040618035007e127463d8c810ba61cd4a8b8c7e81875b64120403f85a203d4061948b0366550432582d1007e5d741c495170385030e16880c301eb123401f80f5044e2e9406c975d04961304a8b8bad28ae1c5444040f586662cfa061c2d102fa089c01f975d2a8203d431a82b103c6545c29b805d063a00c43ee80c30911078eaa080f50abe5b645c2818304c6545c5d441bd968a0c9c63f417d807e0b44085864d2a8206f407a8539042a078c0be41bdaa8218dc1688389007e5d74b6c8371044a551c0889517045e14dc329891b0e5e06f2112c03f2eba0b44aa0822486e3321459e85390062545c652430f858a106417142d185a2522c9d4811b00c60274aa0803f0c9a0342183c5d30a561304329891b265623dc291966d25b90b46b6c82d1060e550469f8241065235fa183c38505a200fcbae96d9071a04641838651048202ce1838635098202cc8bb873706e102cea8b80b31b010c1e31a8306823334d408c85d71b860f6ca8b80a903e2375c0e688e12d1e36c208cc63502320c3c6bb41198c6a117c091818f1b62058481d852902310e362d096d91bb2350c1c685d71b920f6ca8b80a90bd610bc1ff8123084251c40ac438d884a545c6f4438585a200fcbae8c9f18ce32b4aa08ca90a560e142eb8c9b07b6545c05481f1195607341c643858c7202543298c791236063c4b4849085a300fcbae96d905a2550431b838508f2124c1da85d909320904a8b849f2a0a10c4681449f9b0a0ca46a34499aa82371405483db2a2e07c46ed81cd27a252d46d943b5aa820ed424c852b0ca6247443a901b012a340a24cc30f1af1124eaa08d491bba5414245d5171bd511e6b6c824100690e1631b85d3070a0ed423c85370fba060c2af85d304c607d4329891b123a226c43a88f11f921604269809508f7545c6bd4479870a060c2af85d304c618dc23c891d286d11e643a84792036545c6a74479aa2e378a1dac45f024605840ac8529019a194c9908fc8870b157c2e986372db200d422f87730246063c0d981610a52194c48e83b5070a55542608d8e876b5b6468c8d9b120e545c6d542d1807e5d74b6c954104820ed4aa381110a6e0b441bdc6370ba60dec2e98653123624744b4932b082345dc17e8c76876b5b6401f975d048255041da8c69065231ea1dac6370ba60dec208817e86f7329c637842506f5090622f88fb0ee6048c2fe81cb038a05641da824087cb5504018951719610deea8b8cb885a332cc650815118f500fe24a8807007d0176b6c944708f100fe168822700ba00fc328864f05621234aa080f52a2e2eb45d788e106f6256caa3872f12d24cac08885250b524bd2158c2270ba6550407a41f78c6a2e2c2068b80807f0b44113805d007e12345d786390a6e194c48e92bb2a2e) (q (ReplayFast.packedGroup 6 0x17601d803506760024b29864d00520f6c00795170022183c31285a10366072c031933907da017422795ff0b2a05ec0f085f92a96596429496a700aa1c1c10994e5044e01d481d818112da0ec495d818908b901d61378b5880bb0fec30786252db219342ad85372e52001c02a805d043603041218237211a44740fe900c80bb088c2fc85c12f0a05ec229820b019a01aa02ac60f0c6a21d4bbc822706fe21cc43d896912ce40ec24288e1177500ee326802900120f6c00795170022183c1bf86352db2015c0e581c500c6016c1668441044603342fc80552a624a4c18f830d06361f24394825d058202b429b803b044e113432b403b8052015c0d9837f0c6a1684004805d067600ec5b6879d29f1017630786352db22e0c2eb805c80ab00a4008860f06fe18d400485c12f0a05ec227853726720fdc105887310ea21ec4b4891d12ce195c3298227090a175c3718ba0802300240088055065a0b92035d6a7087213b202acb3506663172008c029001201041bf85a12db21934a8b83db001e015c0e2805b044617e400880552b9654c4b65803b18c631bc237811280af077c0c881ec8077015432681c52b96016c11184430bf25b2c2ad8537000e00ec1a682dd23f100ee16e908a80231934014800907b6003ca8b804106fe1894b6c81f103e6072c0e2806300b60b3422084cb044617e400895310076110c27e855b086a09b2008c1b306761684b6c9785101a113c2798537098e001c008834f207e06047c590e902622d1a008d11d1f6e494c938904d090e04c459d400f8022003c0ce845500e601ac2ad804325ad015602a81df032215942e04055838a572c02d85c10bf2088a020d6d9166e0ccc62f401d9cb607f471340098012522c9d4811b00c60274014808d0c9a0344004948b2752046c031809d0c965a540148041038a020c22a8057008201ac2cd83dd04a9002603a8055003a0024014808d03d202846d98d2102a6324a03ac0a9003a01d401a83fd0c6a015400480a101d203d40a9973919f503d66af83291a3903a669383291ad102a600e807500aa002401487e703d2028464c827112b625a40bf4075831e01d202ac029011a002400e805501d200d40f480a901ea18e41fe81191a6e5ce46814119883618e40fa803507fa0cec08c945712b625a41248800823322ec6bc40f583ea35246ee830f1b0d02a6634838f18f5015600e80e9006a015481d896d25761e7420d833b2e0200743ed803507fa00a40f48009257603d40fa885f058621d430687e707b60ce416280d70bae34a405485eb00e607c40bd819100c6082c0f380cd286903d6b8086e318c901560748635003a18343f387db001200a40f480f303ea1d0c39180f502a6342402a852b09820624399895b251e4cac1e0889a81eb34f41948d7c81e70b8464040e986fe01d60148075011b4ec408f811b0082073c0798118803b00a4326808d01d203d400e832902650076048801c81eb0284aa08d2081d300a4050808d01d25c5469240e9811a168401480a10c9a007419480c5ae2a359a00ec01d0143063c1ad408d80520284046971503450236050808d0c72031419d802907f203a40fa80f5117604ce2b69541049903d61bf864d01220072074c0a1005207a4b8a817c818b00a4b6c803501225c546d1408d81420234aa08d48811b0ca4050808d012204ca050c009005207a405080e9207625b44b8883b018a03d430786352a2e34ec39b822b0a5604d631a83c681eb5c5463640e980520314b8a8d4e818b00a40f483290143028407480290ada104c05080e9005203d4050903b01d225b445c8009018a11ea07ac56d075903a6074833b207625bc453879d083600a431a87730246117c0d981cb07260e541d7825d00d60b3418d40e986fe1684326801d0069031606c947e8143168404680a106b635a2050c029031e5c546e0408d80520234b8a8d8c811b0dfc03ac64d003b1dcc0e5845f02460f6c99c837304ae05840ac83eb00ea4914a8e4009803a5b6401480c5006a023407480092a820f8c20e83fd0c1a09240a7896d07b64aec3f5876d05da0cac65e815d059e0d2a00ec0292a820024b6c808d01d203140998d63003a340a011c09f18c5002609a80230c6a5b64014808d01d218343f38009065214dc04a83db0bae028468d4009805205dcb6c80c5011a03a401a83fd004604d407a81f50e86183419d879d207625b495d82ad08e61fb43b6870705d2035c2eb81c10012057465d83b1072105761ed80a704ee08d2004c3db24261f4c3ea83b100120d2c65d40f58c6a168430680f512da25cc95d88dd0fda1fac383876d05d214dc37183d718c504d601481772db2031404680e9006a0ff401181350c6a1f9c3a1815d20760bec6ae85370e5e02a4227854f097a02843e7928482bb18d4306896d257611cc3f6876d0e0e0ba438882fb19f904d631a85a10c1a03d44b68973257623743f687eb0e0e1db417483df18e9008e09a96d90052023401183291a4d008e01496d9011a03a43f38135018a00d431a815d07b602843a180231a661ccc2eb853707b600a4b6c80c5006a023407483fd0c1a194c902891d07624aec66187ed06961c1c379844a8047106419d81f507fa1f6c011415d82ee0b8209ad6d9005203146848635011a03a430687e70dc614dc4b288dd07b6194c2eb80a11ae9) (ReplayFast.packedGroup 6 0x133c247841f0d2e04e42b54047827600e431b9485008e04fc0988bcd189204541fd9738806300c403bcbf706523022018c0ff0c6e03d404780770062174c05dcc0706522fd2047cc37092e30f203bc307188500c6018890717e9007600e804f827600e4326885b11f61dcc2fc85f101fe11140a79741034a4a8c1288409030e4ccc06680f1029201dc03e80710aaa4bf404780bb04b6013c3e58595087a05dc0ae8bec82ef0aec1988bdf0f6a2f9a0aecbf302ba2fea0a7c13b02ee5c54b6c812f029d05de47d85f10bf21dcc091813b007219341a4804b2e2a04bc0ab80130032043404c81590aaa12b42cb41578276216c097814d0e4623ec31987730246483c13583eb06360e8c0ab816d97fa0cc45f441578fba055c0bb815386622ef40a98be682af11645f98bbf17f60a9c0fa80df098204d4005838b12b504be42d807f82aa0a8a00ec13b006a193407f801d2e824a8c1289333030e03340a4811f0aaa055c10e807f2e2a0f643e784b9087a04bc0b68bf302ef0cc45ef416d82a205761fe84e282a30ca45fd412f980a30340ad8bea803b030c096948b03664ea408d81110c9622dc09d80e100725ad440c96eb124a004c1b792d508520ef433487950f8e043412983af0e520d0400e812f17bd04b6061864b291622dc09d803901fe03846028c0d1782130438796b510325bac26c836f08521f0409640c3827600e4b8a8047027e45dc098896d1892030c08a413f987e2f4c628815302672ff41958407265a1082098c13b08b218dc07f917712da25cc95d88dd0ca604cc203815508420ebc1ec87330262308c1b18bde82635c040988bd0826745dc4b692bb08b218dc07f83f10266115a023c13b007230146048c0f181a04fcb808155008e256a0a7cc1d178630540a98bec829b00e45e68bf71892054c08a414b984240ec61a412f829607d409782c501b20b8c1828ff2825f2fbc130833b083204ba0a5c14b177d00765fd8c2b17a207d400e8378829709849a994568293047c10e807102c104fe5e08c0d02a62faa099c737026504ee472800e826b183c1854133812a04c6b38896d12e220ec09a4119a892582a08ac039187101b620483ca808b01b402241138462021207fc537010903d60d0808481e710240a640e983b20212071c0ef059103861a4803481a70efc09f400381c6000c07040d18a8254dcb5040ad8a52195c48e8875257602b205ec13b08c102b61008358815305840b68554813b18d412c409381264b04015408d8066367a045c637092d021e04382df1fd1021e240918480eb105c59b406f8306099a035c36705350176053972080af071c1b64055992e4f44648403b8a8200ea020d2b10ac6118201fc637286d003e40380098012003c01f403b817a195a014c0d9201d008eb6b880d0531003e01495f3001e002429b864d0ab2042c31a96d90556545c1ed8723004600ec11395391fb6195c874911901a624740a494d11a7500ee004800f0a6e19342ac95170e46042c3c69009007600a488c802303fa422c0c8819d24da175cac681ff07b618d42d096d900822d8c24484c12e7213645ad843d00ae016c12b825e808307d406c8329170a2dd43978057039a0b5c1d38b8e80770a945d54023aa2e003c15580090a6e18d4b6c803b0046195c20b891d257601ac632970118d9008e0079517001200a4155803b07b6010402e81cd259217e42f8802306660cb462e404180aa010481d896d257601ac6329701091101ae95d88b90dc60bac652405598de329cb098cb880771c8c29b864d0ab218d45a38b3d0f1a0f243ee84c124da3c0c4ad889b12d2169497a402383e2022c02b400f80520794007401198de00cc65c400f804618d401d80110786073430780290012193400781ed00ae05ec01a815129c9004601d80230c1e004401486250c6a00243269517086e1144232891d089a4aec1ac80cd031217fc0f5403b8076551c08892c90bf617e41e181cd0046089c0148625001215b43269517001e07c402b900b00de00d4b5383fb0e0e557438f868100d602b429b805500ea2d6c5b5841d07e501d631a8329084609645b9405585422dfa01dc023044e004400485370c6a01543978b5f0c1e00a4b6c864d2a2e0f6c1ea847f086e003c329896d12761c442eb80870eba0cc45c6803b00ae1ba45a692ab2a620784160405588fa349a011c3db2a2e00a4008862500121934007805500ba0734964954703e2015c2fc85fb201601bcb53955d0e3e1a04079806b015a008c30681bd08dd01ae139883280470ccc0118c5c80bb0ccc630405596720c640e68057166900ee22786252bfe052c2ca40118022183c1bf8635001200a4b6c864d2a2e0f6c007803b00ba1db4a988055089e01ac07f84290f9209f429b845d08e6256c4b2896911ba0454224406b815a1be415e82750971015602e80090076594c01a864d00520f6c00795170022183c31296d90ab614dc02a806b043a07b4805976c80d70f6c00795310ab6001c033878b07f6545c2d08063098e01ac066820b25260d343de91ff23ee16a48f4406b8c4a01ac27f821b0b1d0176008803b006a0fec00496530c9a00a41ed800f2a2e183c1bf86252db2017410e822103da07c480585f902f601bcb5397852aba5cacaba844f0e3e14dc340800700aa4d2c10594e504ca089c2eb82db16c1)))) (q (q (ReplayFast.packedGroup 6 0x576cb4e87eb019a05ec3b695ff2dae30d421e85d7001a4cb4b694109802a00d4b7f8c450c4a18340018c4b0c6e0a54142891d021230d2071c0350216039c01d8035069200743f3802902d201ac0688635001e0ff4306842b01c60f6c08a854b0cae247443a92bb05325a7408c87ea822b005400e87e7005205a431a816b194d038e01a801d0fce00a40b486350692038a068c015003a1f9c01481690c6a18346ec827901a232b2085c10b002a04ec08a410b802a039c09d8bd318a200d41a48c450356060c40e905e80bf017cb6f403b8216005400e802917a630fc598809d0075042e00a860f0c16329a073c11701ce042c00a81032912064a085c11701ce042c01a8015003a00a461f809d02d5045e01a810b002a045c03d8c4500d601b46254117821600d400a801d0052083c31a806b02d63762085c0150216039c08ad71518a1042e085803506920054081800918a258f417895272e160872085c015045a0074014820f0c6a04a432b891b2656042c5dd818d1bc5042e00e80ff903a0a2a07cc035180a00b45e040f7806a31fc0358c7881c700545d5816b1715013629b804c8183038c06096e081cf4d24007407b8206003a02fc875080100a601c801f001d005600a885b01ed0056428805f0c9a5b64007807b102a005407385370ab2042c60a8bed00522f0a03dc00f2db2017c0cc82d500f3003cb6c8c1d018e2fb202fc851001e017c9d4948b0c960d2440c823b03325814b75842900261f1c1ec96b305b2094c122405f916e206496a80f70476201c31b8537033210fc32b891d257621d440c83bd0c964eac02f816901fe193407c8079053a01ac3f587ed00662fd43b68707177e114caed80cd00f50436007953b17f503fe45b8851001e2c740638b2e81f35d64089803902d218d432b891d10ea0d241ce8233051a5eba07bc8b710a2066407b800f01f22f041138b1f007e08ec60440f9801e03fc01f832901f103fe07b800f06520ad207bc0f5001e013c07b803f018e03e611d8bf681ef03dc007832d163903de063804f801e013a07ac00f0741032ea44801c81875b6459040bb8676309204ec6350c72312a03dc5f52d4d01e61998bfa80cb432c0f79058808f19a4213842907d60f1417a404588da131c03d821c807f04ec01f80352db2048c00e9485183a04bc5f6809d18260cc41b48bd8807f007409d80470006192c01f8103037623ec30e817b04ce02ea01fc00310b6011c01f804500de000c09d8c07065221445fa404580060074312864b0fc2168409d8045083e132440c961c808b5ad4001403f800604ec5e0885107e1000e00e9489008e0d2409d800300d600fc02380030c1a04ec02281f5008e01ac09d80c700f204cc607404597a60a445e04003808e0d2409d800300de030c01fc12311f61dcc2fc85f1025e012c022803f0c1a007409d8c4517fa0274032403f8c1a1f9c00e813b079a00fc2eb806517ea3094b4786e280cb1c84b65876d17e2119c0a54045825e1f9c00e813b008a01942a78bf5013a30b2032c12f11f617ec2f887730196074490781d500ca0fac041845512324c2428240c3808e000c03781f5027601e404acc0f065204ca03cc5370e86011c1fe860d0c6a007409d807922ee0ca404a896d0bae4aec3f6870701862fd42078bf08187101c0aa80fb25aa4bcc17c87cf05860a3ca08854f184101e6306801d0276301c03c8beb013a0cc4601803117ad01e62d0801d0276101c0aa80fb25aa10841b087cb01ae03e41cf40038b42007409d812b045221fc4298003024604bc5df809d178e0cc41b48bbc80072f4c39784d102561d0c5e083f10652101c0aa80fb25aa000c210835f0f8a407a027cbfb06523032023c047009e04ec42d8819181a4b543348bfb064a2f9a027c64b0b420074315820500f2204cb0e83bd0d121324aad86970ad5011e00e94890276011c0278c5117a6183c958891d10ea5b7cb8a8c44809f011c1a4801d027652145e8843f0a6e1cbc9588337120224746068c2b10ea032c09188fb0ee65b7c2fc804b00ca310c22a9340808f0d242d0813b008e31445e9881d2e2a06ac62281211045011e1a485a1003a04ec02386510bae5214baf8c330a9e013c47d8773008a17e41b796ca809f0074227854f02761cbc2d08c0d0e861d84027835d25061f0c0cd404f82aa0542023c6350b4204eca42843f0a6e035c04a835d181a05541358bfb06622f9a022c12305e500c62a78116803b04ec00e96d90c6e011c02780ff01ea011432b8031123a2f0ca428c152576037c60e40478186066409d80ff006a18dc00e948501d2011c32b891b12d245dc0478c3e818704ec01a801d0062030c09688190cd24b541958344813300e408a816b1891023e0b58c50808f30140b58c0c803b00740238045827600e404788fb0ee601142f88013266a5b64a0f408f806a066409d948501fe00e431b840901ea483c07b81630ca60484baf83fd011e3024b9c8114811f00e4baf83fd011e174cb9c8c06808f007409d80390c6e00c4a4296d91786305c60a8c19183a174c09a4031827603fc01c863701ea1934018885b02461dcca428157025e004c00c8163029a043404c8653011e05642aa85d30156054c5fa4031827600e43268047116e4ea4a4581110236047c0d981310062101c1658399084104c6318864b0fc2) (q (ReplayFast.packedGroup 6 0x1ca41618918802300440064027801a04ec00480150006009a012c009001a04ec0008015078a048c135821d025e0dac0258064804303ec98a4011827600040048015000602445e6400d8052017c006813b002218e4010860f0caa246c48e896910ea00e4047807302d202e40124073802a40ec1909549164500e631c860f0caa246c4b48b2f185654f481d819f17f5008600886390052017c006813b000200ac30683fd06061954383891d10ea4aec3f5876d0072067c0b480250ac6189495e97850e42203402981a700420414039841b2bc61e54a364073810e318201cc05f001a0044015860d0c72195448d896902760004035402b8276008e0008bd0802300a402f813b00e6183c03d808f005605a42198038801b017c0148001001a004430783fb078a01e431c8655123a21d495d820329ca03340bd8093011e0c0c23983470e0e1db404c953d00462fca04cd2bb07a1024e31c83c5165e54f49798bfa80f300a402f800d002201ec047802b00f1023e004819f080e059caf2407b802a314203cc7ab02d10046006807900be00440aa860d0c72195448e92bb00f600041f3407b80020f2203cc05f002205540008b45001201e495c81f90f2a08e432c407998da0cbc62d4011800200545a38cb90022067c06e8c6e80230f140008015168e18d4979801080bf5c54014405580022c62017c015166100ae00a8635166254f45fe40298002002400a94852eae00a401786390caa246c48e896910ea00ac1fd805f04065b7c81d80cd184a116c00783030e0e4c52015c001290a5d5c01786390caa247495d891b12d200a402a903b033e01e4015402980025214bab8009005e18e432a891d10ea00a41fd820329ca5b7c066800d021609a418196010e0e4c545fa402b80f62cfa014c001290a5d5c017813b035618e432a891d257600a40048079167e32ac1fe83030fd61c1c3b683c5026e00ac03dc47118cd00ae1638407262a0fd408080ef0686016c064802a80f304ec00097570c72195448e88750e6a042a017c13b00e600bc31b805e80e7000400a813b17a501ae81d8bc480bf067c09d80010c1e195448e887529ca5b7c134953d17e9015e2058009058e4f04087402f802a00ba026c001002a2f4a017c05f188900a6a4280012eba00a40b486350caa247443a802f027600a40b48001021601ac5e58b29005a30da017c001002a0a0c03580d0804b000409d819f02390036833800e800310ec03d807900f60c240268639001a00942a580010c1a00cc0178bee80030034026843b061200942a5807300f604ac5fd8c2b07f20cec02b804d0612003421d8c2b0836009431c807b08121f74b6c8015079a1e7481d829b0a8e195c4b68c43186617a442f8089016e000416185fd0ecd01ce31c8073013101ee184843b009a0034b6c80250256067c2a5807b183a3044306841b070101ee012812b033e10ec026800d0a96040c039c63901d2195c48d8969207630ac0b58c2280b310240ca405780da05a2026c015001a10ec628804d0206031c5fe404d802a0034b6c8c1f004a04ac0148c3f013a023c012812b01fd00960658024804f024462540258812003406196d9004a2c741d297351636031c11f8b2f103a435a012c409001a0024326933302060e940c385370ab25a447ac8b1b0f9e0a7c88b400d801200940074009801a002409d8c0900da2f043078015181e1cbc29b890106a90026013803f0c6a003401a80150c9a1d0c0268c0f1782042458f872f0a6e183c1fd800901f2240432b8c01082a0f1448e8c0d10ea4aeca6887eb29ca47ec3b6817b2bfe156a026c027007e18d400680350c9a003c02c807b2e2a028c29c83db009a594c02b860f0cae246c48e896910ea4aec81d820329ca03340bd96a703da1c1c0e681890189015e1ed856d001e00543a1800d006a19341d6872f0c1a0ff499d911b12021c1c2ad8c73018201cc02b8092809b003429c8635006a193410f8559009a43a448d891d12d24cac43a8411064653446bd40a3802a1d0c0068035166a1cbc5be828907b60a04878407b807e009c0078059002a1d0c31a800d006a028c05f85392a2e0f6c32b80f7123a017c6c0872f29a243c202cc635001a00d400a864d1902045c5bf85370c1e195c48e887504060c8c0668d7d2ca65a9c383871b015e3632013c409007e16840068035069200543268743023201ec3978537223615642ad862d01c6040c98d88e308ea113c99a856d28162fac07a802701da05140c29623220243447b08059225e1a8c11f846a80f700543a1864d00f614dc2ac8592823300fc31a800d002a193460785372be601ec6c1822d0ab235f42af85d31d021cea08bc00d006a00546c1805f1901002600a800917d60bbc5e04109801a00d45e0805f180d039e1d88386817f003401a803f166a017c5bb400d801a02fc00680e70276042431c917712e623740c58035002a000c20e85e70c1e2f3418a87310a6e08f2085cbd12dbe310a084d7710521039e00680bf0196039c03d810306522c72036d54100d9039e06580150e86003432685590a6e0aba071c62d08124c6c99a88e30359003600a80e70216038c09d8bd302122cc40068115833e54ec5fe400d8c6a04ec00a810b01c6039c5e98109166200d4b7f8c4507fa1834326854b2676195c383891d124221d495d94d11186) (ReplayFast.packedGroup 6 0x19c01a93d1083a0444324832917ea14dc216820c80230004003803f001a04ec01a801d001e100c3ed81f501f6101c0aa801118123004a5383150a6e106c19d896d02225b941f9401180024b54203842107b21f2c0aa801d01f6003409d8007006a038400784030fb607d420e917712da4aec0c493d10e0e5e0c17c9449058617cc42f97850175003600a813b0129000609d8001000e07ec007800d02e60c54088801f056a005415c822700222c8c20d84030a6e1c441f9400d800e003c09d8001002a07ec15c822700222c8c81d896d257611cc3b681890e0e003431c840d16521e742d0860f11c2035c06f8b1d2ec22c9c20382c725e6225c98a95ff07ea04044864011800e07ec000813b001a0f1497982b5002a0ae400788e112b625a419892f504320b62006c00703f604ec00080150572003c11381f5006a2c7c0068173003e553415a8353164500360008007044e04ec0fd8035001e01bc5948b1f01c2005415c86390c1e193400683b3013e594c312896d164a4aec22788e1031211cc58e87070eda5a9caff85950202218a007c0070276003c0088091007e52146244011800e04ec0078011290a013a008c01d082a101c2108c0d07b20cac5f3400f800207eca4282b2800f001c09d800f00360044048803f1799006e000801b2db20b52010c71103a5006e58c8011000218343f38333056a007c0b485a10002005415c82c725e60ebc1e283d9178a0d7c136841b0676035c08881810b5624aa008c0e10c1a00545e0828d17a600d4008801d007e2f348bb870512da4aec9e887eb17961db4312831080232c641968bc0801f04ec0038011001d006603e93d880230e9400881032db200645f6833117b100660088103019614dc3f3806d02d20e9404580190036008402c86e30662256cb468bda80430cc45f0401b8812238c0818bf517aa0164a058bef01ce077a00cc01502d90046065860d0fce006400896d917da2c8400d8c148023032c29b806d002a18dc0b496d9183e305400883010905006606585370fce01b40b484090692022c00880210c5202241ab962f2c5a17f410e83f507de0062010cc3716522fd400dc0d502b500460658409074a0054907801b024e0204594833517c1003e09d8007006a0ff403680cb01c2003c081862d01c606dc2fc801100422c7c1998bea804314dc3f381690c6a18348bb896d12e64aec46e87eb0ca61db42eb8595089e5d841938bf0802300540b2400f81961f9c0368169006a0384089808b001e004458f8c05180e4a8c06681b08023032c3f3806d02d218d4196800d801a2c9a007c015079e303a006c32d2e720ff45904009843a088409281270bf217c413d40078002001c0959485001204ec159400982760e9419a8be6800f001ca42813b17a1001e21d80cb02762cba000d6d9000204ec0038009007e024460c4001801a0044000800f0276001cafe8bec801b003400880010066003e09d800701850006003813b183a5c540038009001a18e401087e70c1a00940008023170e02342a5804b1a21000601280210c1a003431c80070002195448e88752d3a023c00782692a7a2fb2012c0210c1a1f9c0068639000e000400a8b3700ea152c0cf8657123625a4059840720ca2f0a010c00d0c72001c00880210046367ca8b8c168047001c2e9813b033e030c1778bec804304ec008860f001a18e432a891b265625a448e8007183a030c2a582ef17da067c81d8c1100ae0bf460a40118276001c0008bc2801b0054003813b183d001e01280070c1e004400e800d004618941cd8041003a04ec0048015013a009c2eb854507c202bc0108bf6804f04ec01f8c2e8047009400396ff002204ec00a8c450c7200740048537018e02bc0108bf4800f00940089485001a183c09d8009002a314431c80071866175c2a28c490cae246c4b494a703ba000a003c01d0c1e04ec01386250ada005462884750a9e113c018803f18921774b6696c10046240c29b81c900d24c9c39780070cb61bfcae6922e804f04ec000978f02150096a42801100560054000813b17a618e41fe801d001200940138bc70a8a0f8499d8bbf00431c1c010402787fa183400e854f020e051a012c60d027600041438bca804711a4b624011a90a003409d8011005a008c0178029004a05a40138625052a06d2013c025033e5bfca9d8bf4804b175c31c8033004a009cafe8bf0804f189430780268067183c31c80090a96012a014c023001a521409d8011005a00bcb7f86390052067c0b496ff16522c7414283e1164900a630785a12ec200a4594402f965e00bc0cf810c805f2cbc307863905de152c5fd8657080e246c4b4903b241e30aa011c0110c7204eca428023005e00e40cf800100662efa01cc60d0c720004019854b177e195c48d815512d201aa017c13b00a900b6008813b290a00bc01d802d007203a431c80010012044c119804b8f0a195a01dd4850276004401780390c7205ac5934039987a00b4597402f8c7200045e8816b1791004609d9485001a0054008804d00f600bc08a860f002a18d42eb83bb076e30d43128529089e02f432b402f827600ba014c625004f113c05680a4804b174c5fa82ef16510046000803a801b00240068025004e1f7431c801103ea183c1fd8655123600a4001c13b002a000c0488c268053106c19d9367105a))) (q (ReplayFast.packedGroup 6 0x1ac19d800508164d5403483fb2a820064010800d2076000c004896d06a221d4a6881430415006609582151e5606e200ac0390001004e199833500b1004600b800a801f187caf6400b80162394018400b8016003cb7d802e801f01b4031806d001600fcb5a802511c2256c4b492f50f2a0cc495c8032801700fc03680ad001610a41ec83310065002e40c881d004a52ec0174005802e00da000c01d0002003c0558005290a002c04480272db201e419d801701320fec31f81f507b21be4979843500d2203445d809d0122111425c400f803a521400280270fba002c044841b002e02640fa96d900f20cec1fd94a712da217c161805505ea0cac04e400ba90a0074002815500d2000400582a906520272005d485000a0554034833100a9001600e800f0016004c002400f803a002c0028001002e0ca401682a906620062005c01d0036001400e8001002e02443b9800b009a01f4049813d008201d40e2809680170074b6c81230122001400088e10016256c03b94ad011d002e16988e112b625a4005800f294e00a42a7836902c25cf404d803a801f02341b4833100ad002e30d80d90015001600e8017000a5b64007801b00fe23ec0488773004201ac01b808100f618cc0d9872f002a0cec0fa8403074e0e54161825d01b5003e0aa80a3031e02ba002c01d0002005ca4282ff003655340aa8011006e4d5400f896d080602cc95d854f0fd61db41e28147001e101495a833f277a034cb6e83752c8206a4002867902e1007e0089791006d007600e802310324b5400f805880470cac42d801f10a2028a00fc85b0652007c00ec8190cd1006e3ed802303ea100c00e88e112b625a400d9177058a021c195902d00764ad403b401d803a028c2039339013d0076015801d004100ae0118403000218fc8bb973912da4aec0c4870700564ad41ec86f90156108416082bf080e203413a80670a9e12da015c0010656016401a80fb2f06153cb6c84468047005c0168329006e0076203842126720f64025401b812a529c011401391c2256c4b48001078a483c00983e922ee4bd43ca83a9039a0cc403282a9013d004e000832900460aa4198803a80171c3c1b24001803a00f403f80910056002c091877300e2004c05a948507b210841f5831b019e0c7c97f92fd08c649141fb80170faa1db40008021006e01a49aa8081000601aa000c00100e5002e01e812302c215540ac84f709e60074048802b008a01fca42801b008e010c005842080871f3c19e400b87d60c7c922800b00e500ae3b9812303a20754021816100560562021c1d111f617ec2f88123241e09ac1f580b5063e0c6c021804925fa4bfc231815f0a0a155201ec01d007a0074203842107b2027c025c32b00c900f604f8329015d002e05780018e220004005401daa824bbc01c80a107b6006c022801726720fac203801d014e1c2c02e816f039600f402581af03ce02a2025c05300a20cf415b86f3269500f609180b12e7e00ae0418554803b0bd400e80a3003f0cc402f401d86560ca402c401b8072013c00e801f003600f4037401f809e007400f808b031e01ba00fc04f003a5214015801710b6012ca5d801e809f013c00b804a809f5214015804f003e45dc4b692bb11c2006c203933900dd013e1948851003500e68648551010900de5df954118d2013c8ec8039006e0df44b692bb2de631b49e887e518cd00e662f9157009d00de4038bbe8013000c0c0876d0366002200cc039002f005caa080f30109005e18b80170e92006401b809f00620c9c05740378e92040c04240198612102405292f3058e00dc07e80eb016e077c104805b003100de10b80370be25a52052c0170e920c5c0188333015d018e19480a480c30ccc19680a2802f0c2400b8063043a050408f80610171018e00b80e501e2018c05cd4890109005e2048211042e17c411182210236005c0cb8012806f084410b937b006d02de20480b7044608840ba801707ea17dc99a40b7881217c42fe935f266900060008376810b000404240b380021fda057c00117f102b60008b94814b00045bd40a38002341204fc001181502760008d888133000465a409580023592049c0011929023e0008d92811b00046da408b800236ba044c0011b79021e0008dbe810300046a2407d800232ba03dc0011a2901e60008da680ef00046d4407580022f3a039c001189901be0008c3080db00045b4406b8002348a034c0011a95019e0008d3880cb00045f2405f8002332202cc001197d015e0008cd680ab000467a404f800231aa026c001196d012e0008c9c80830004651403f80022d0a01dc00119ed00e60008c58806b0004674403380022d52018c001165900be0008bb6805b000463e402b80023742014c0011bc1009e0008dec804b00045dc40238002362a010c0011a99007e0008dd2803b00046b8401b800234ba00ac0011a461e746a240118002351468296711a99003e0008d151a964f446a0400d80020ff46918d411a9a1dd43098002800f0004a134003ad1e1faa000c00d00025b6409d8007007e024460c80151896003c03f8bf711c2256c198896917c6529c1358002801b0004003803f001a04ec0078403002201dcaa683150222006c5f58c010a6e008200dc0010276001c007803f002201dc38281d7003a0c54006917712da4aec0c4870703b6) (q (ReplayFast.packedGroup 1 0x12003c821002e0054005833506660194a0a80ae800b001c0054003a192000c47280608007432400388192192239419992ef00f6004c97883e92e1e) (ReplayFast.packedGroup 0 0x290c9000200440018005810a001c00a8017001e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok41305 : (runProg 6 (evenMask 217) (s41305,get4 s41305 0) p41305).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1_H2_R1_H3_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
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
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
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
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z535 := (m.lowC 10 0 [11, 8, 14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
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
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1153 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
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
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1488 := (m.upC 28 1 [29, 60] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1495 := (m.upC 28 1 [24, 60] (by decide))
  have Z1497 := (m.upC 28 1 [20, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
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
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1784 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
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
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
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
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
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
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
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
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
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
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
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
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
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
  have Z2641 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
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
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2966 := (m.upC 57 0 [49, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3022 := (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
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
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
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
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3366 := (m.bitC 4 3 (by decide))
  have Z3370 := (m.bitC 4 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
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
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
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
  have Z3902 := (m.poolC true [13] [16, 32] 0 1 (by decide))
  have Z3946 := (m.poolC true [41] [16, 32] 0 1 (by decide))
  have Z3970 := (m.poolC true [62] [16, 32] 0 1 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4041 := (m.poolC true [7, 61] [16] 0 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4067 := (m.poolC true [11, 22] [32] 0 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4259 := (m.poolC true [19, 22] [32] 0 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4261 := (m.poolC true [19, 25] [16] 0 0 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4273 := (m.poolC true [19, 35] [16] 0 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4275 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4277 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4285 := (m.poolC true [19, 41] [16] 0 0 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4315 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4348 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4395 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4448 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4475 := (m.poolC true [26, 35] [32] 0 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4479 := (m.poolC true [26, 37] [32] 0 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4488 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5890 := (m.poolC false [10] [12, 60] 0 1 (by decide))
  have Z5926 := (m.poolC false [43] [12, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6099 := (m.poolC false [5, 63] [60] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6231 := (m.poolC false [9, 63] [60] 0 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6309 := (m.poolC false [15, 33] [12] 0 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6313 := (m.poolC false [15, 34] [12] 0 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6317 := (m.poolC false [15, 39] [12] 0 0 (by decide))
  have Z6319 := (m.poolC false [15, 39] [60] 0 0 (by decide))
  have Z6324 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 53] [60] 0 1 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6341 := (m.poolC false [15, 58] [12] 0 0 (by decide))
  have Z6343 := (m.poolC false [15, 58] [60] 0 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6533 := (m.poolC false [33, 34] [12] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 43] [12] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6597 := (m.poolC false [34, 63] [12] 0 0 (by decide))
  have Z6599 := (m.poolC false [34, 63] [60] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6601 := (m.poolC false [39, 43] [12] 0 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6609 := (m.poolC false [39, 53] [12] 0 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6651 := (m.poolC false [43, 63] [60] 0 0 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6681 := (m.poolC false [53, 58] [12] 0 0 (by decide))
  have Z6683 := (m.poolC false [53, 58] [60] 0 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 58] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 54, 58] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 27, 58] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 58] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 39, 58] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 43, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 54, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 54, 58] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 57, 58] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 54, 58] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [43, 54, 58] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 63] [] 0 0 (by decide))
  intro h12 h24 h39 h56 h64 h79 h80 h96 h103 h108 h120 h124
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u88 := (R u24 Z1201 24)
  have u29 := Z1466
  have u93 := Z1467
  have u95 := (R u96 (R u93 (R u79 Z1582 79) 93) 96)
  have u32 := (R u96 Z1606 96)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u77 := (R u109 (R u93 (R u79 Z660 79) 93) 109)
  have good : Claims4 f s41305 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z3235 u64 64),Z6996,(R u1 Z3 1)⟩,⟨Z686,Z4128,(R Z7712 u108 108),Z686⟩,⟨(R u29 Z1509 29),(R Z4967 u12 12),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u109 Z2323 109),Z5992,(R u109 Z2323 109),(R u109 Z2323 109)⟩⟩,⟨⟨(R u65 Z130 65),Z3471,Z7246,(R u65 Z130 65)⟩,⟨Z993,Z4395,(R Z7811 u64 64),Z993⟩,⟨Z1824,Z5114,Z1824,Z1824⟩,⟨(R u113 Z2511 113),(R Z6319 u80 80),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z292,Z3725,(R Z7449 u80 80),Z292⟩,⟨(R u24 Z1149 24),Z4687,(R u24 Z1149 24),(R u24 Z1149 24)⟩,⟨Z1973,Z5424,Z1973,Z1973⟩,⟨(R u113 Z2714 113),Z6608,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z476,Z3978,(R Z7545 u64 64),Z476⟩,⟨Z1362,Z4826,Z1362,Z1362⟩,⟨Z2158,Z5570,Z2158,Z2158⟩,⟨(R u124 Z2975 124),Z6814,(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u124 (R u96 Z3309 96) 124),(R Z7033 u64 64),(R u65 Z28 65)⟩,⟨(R (R (R u79 (R Z773 u77 77) 79) u80 80) u95 95),Z4172,Z7737,(R (R (R u79 (R Z773 u77 77) 79) u80 80) u95 95)⟩,⟨(R u96 (R (R (R Z1653 u80 80) u88 88) u95 95) 96),(R Z4992 u12 12),(R u96 (R (R (R Z1653 u80 80) u88 88) u95 95) 96),(R u96 (R (R (R Z1653 u80 80) u88 88) u95 95) 96)⟩,⟨(R u109 Z2358 109),Z6088,(R u109 Z2358 109),(R u109 Z2358 109)⟩⟩,⟨⟨Z180,Z3547,Z7316,Z180⟩,⟨Z1009,Z4464,Z7846,Z1009⟩,⟨Z1847,Z5159,Z1847,Z1847⟩,⟨(R u49 Z2528 49),Z6388,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z332,Z3761,(R (R Z7467 u64 64) u80 80),Z332⟩,⟨(R (R Z1199 u88 88) u95 95),(R Z4738 u12 12),(R (R Z1199 u88 88) u95 95),(R (R Z1199 u88 88) u95 95)⟩,⟨(R u39 Z2000 39),Z5448,(R u39 Z2000 39),(R u39 Z2000 39)⟩,⟨(R Z2783 u120 120),Z6664,(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨Z502,Z4016,(R Z7581 u108 108),Z502⟩,⟨Z1400,Z4866,Z1400,Z1400⟩,⟨Z2189,Z5637,Z2189,Z2189⟩,⟨(R Z3021 u60 60),Z6844,(R Z3021 u60 60),(R Z3021 u60 60)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3351,Z7125,(R u1 Z45 1)⟩,⟨Z898,Z4276,(R (R Z7753 u64 64) u108 108),Z898⟩,⟨Z1729,(R Z5037 u12 12),Z1729,Z1729⟩,⟨(R u109 Z2409 109),Z6172,(R u109 Z2409 109),(R u109 Z2409 109)⟩⟩,⟨⟨(R u65 Z221 65),Z3632,(R Z7398 u80 80),(R u65 Z221 65)⟩,⟨(R Z1041 u88 88),Z4556,(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨(R u45 (R u39 Z1873 39) 45),Z5325,(R u45 (R u39 Z1873 39) 45),(R u45 (R u39 Z1873 39) 45)⟩,⟨(R u49 Z2576 49),Z6500,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z366,Z3843,Z7492,Z366⟩,⟨(R u93 Z1286 93),Z4762,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2045,Z5489,Z2045,Z2045⟩,⟨(R (R Z2836 u103 103) u120 120),Z6723,(R (R Z2836 u103 103) u120 120),(R (R Z2836 u103 103) u120 120)⟩⟩,⟨⟨(R (R Z537 u12 12) u15 15),(R Z4052 u12 12),Z7603,(R (R Z537 u12 12) u15 15)⟩,⟨(R u96 Z1444 96),(R Z4907 u12 12),(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z2232,Z5707,Z2232,Z2232⟩,⟨(R u124 Z3082 124),(R (R Z6868 u64 64) u108 108),(R u124 Z3082 124),(R u124 Z3082 124)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3408,Z7202,(R u1 Z92 1)⟩,⟨Z957,Z4336,(R Z7780 u108 108),Z957⟩,⟨(R u39 Z1770 39),Z5090,(R u39 Z1770 39),(R u39 Z1770 39)⟩,⟨(R (R Z2483 u80 80) u108 108),Z6252,(R (R Z2483 u80 80) u108 108),(R (R Z2483 u80 80) u108 108)⟩⟩,⟨⟨Z271,Z3675,(R Z7421 u80 80),Z271⟩,⟨Z1114,Z4603,Z1114,Z1114⟩,⟨Z1946,Z5380,Z1946,Z1946⟩,⟨(R u113 Z2615 113),Z6556,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R (R Z404 u80 80) u88 88),Z3876,Z7520,(R (R Z404 u80 80) u88 88)⟩,⟨Z1344,Z4803,Z1344,Z1344⟩,⟨(R u45 Z2090 45),Z5525,(R u45 Z2090 45),(R u45 Z2090 45)⟩,⟨(R u113 Z2921 113),(R Z6789 u80 80),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z593,(R Z4087 u12 12),Z7630,Z593⟩,⟨(R u29 Z1471 29),(R Z4945 u12 12),(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R (R Z2268 u12 12) u60 60),Z5810,(R (R Z2268 u12 12) u60 60),(R (R Z2268 u12 12) u60 60)⟩,⟨(R u109 (R u93 Z3147 93) 109),(R (R Z6945 u64 64) u80 80),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3254,Z7011,(R u1 Z11 1)⟩,⟨Z695,Z4140,(R Z7716 u108 108),Z695⟩,⟨(R u96 (R u93 Z1529 93) 96),(R Z4973 u12 12),(R u96 (R u93 Z1529 93) 96),(R u96 (R u93 Z1529 93) 96)⟩,⟨(R u45 Z2330 45),Z6008,(R u45 Z2330 45),(R u45 Z2330 45)⟩⟩,⟨⟨(R Z163 u12 12),Z3491,Z7260,(R Z163 u12 12)⟩,⟨Z997,Z4414,(R Z7819 u108 108),Z997⟩,⟨Z1828,Z5121,Z1828,Z1828⟩,⟨(R u113 Z2515 113),(R Z6336 u80 80),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z296,Z3730,(R Z7453 u80 80),Z296⟩,⟨(R u24 Z1155 24),Z4702,(R u24 Z1155 24),(R u24 Z1155 24)⟩,⟨(R u39 Z1978 39),Z5430,(R u39 Z1978 39),(R u39 Z1978 39)⟩,⟨(R u56 Z2736 56),Z6620,(R u56 Z2736 56),(R u56 Z2736 56)⟩⟩,⟨⟨(R Z483 u12 12),Z3990,(R Z7549 u108 108),(R Z483 u12 12)⟩,⟨Z1370,Z4836,Z1370,Z1370⟩,⟨Z2162,Z5579,Z2162,Z2162⟩,⟨(R u124 Z2984 124),Z6830,(R u124 Z2984 124),(R u124 Z2984 124)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3320,(R Z7080 u80 80),(R u65 Z32 65)⟩,⟨(R (R (R Z798 u12 12) u15 15) u32 32),Z4187,(R Z7741 u108 108),(R (R (R Z798 u12 12) u15 15) u32 32)⟩,⟨(R u96 (R (R (R Z1657 u80 80) u88 88) u95 95) 96),(R Z4997 u12 12),(R u96 (R (R (R Z1657 u80 80) u88 88) u95 95) 96),(R u96 (R (R (R Z1657 u80 80) u88 88) u95 95) 96)⟩,⟨(R u109 Z2362 109),(R Z6100 u64 64),(R u109 Z2362 109),(R u109 Z2362 109)⟩⟩,⟨⟨Z185,Z3581,Z7330,Z185⟩,⟨Z1023,Z4476,(R Z7851 u64 64),Z1023⟩,⟨Z1854,Z5172,Z1854,Z1854⟩,⟨(R u49 Z2532 49),Z6408,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R Z349 u103 103),Z3767,(R (R Z7472 u80 80) u108 108),(R Z349 u103 103)⟩,⟨(R u56 (R u24 Z1205 24) 56),(R Z4744 u12 12),(R u56 (R u24 Z1205 24) 56),(R u56 (R u24 Z1205 24) 56)⟩,⟨Z2030,Z5464,Z2030,Z2030⟩,⟨Z2787,Z6680,Z2787,Z2787⟩⟩,⟨⟨Z507,Z4028,Z7585,Z507⟩,⟨(R Z1409 u95 95),Z4874,(R Z1409 u95 95),(R Z1409 u95 95)⟩,⟨Z2197,Z5646,Z2197,Z2197⟩,⟨(R u124 Z3026 124),(R Z6849 u108 108),(R u124 Z3026 124),(R u124 Z3026 124)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3357,Z7139,(R u65 Z65 65)⟩,⟨Z907,Z4288,Z7766,Z907⟩,⟨Z1735,(R Z5045 u12 12),Z1735,Z1735⟩,⟨(R u109 (R u79 Z2421 79) 109),Z6196,(R u109 (R u79 Z2421 79) 109),(R u109 (R u79 Z2421 79) 109)⟩⟩,⟨⟨(R u65 Z233 65),Z3639,(R Z7403 u80 80),(R u65 Z233 65)⟩,⟨(R u93 Z1076 93),Z4567,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u109 Z1905 109),Z5335,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u49 Z2587 49),Z6516,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R u24 Z370 24),Z3850,Z7496,(R u24 Z370 24)⟩,⟨Z1307,Z4784,Z1307,Z1307⟩,⟨(R u56 Z2049 56),Z5498,(R u56 Z2049 56),(R u56 Z2049 56)⟩,⟨(R u56 Z2841 56),Z6751,(R u56 Z2841 56),(R u56 Z2841 56)⟩⟩,⟨⟨Z542,(R Z4063 u12 12),(R Z7612 u108 108),Z542⟩,⟨(R u124 Z1448 124),(R Z4912 u12 12),(R u124 Z1448 124),(R u124 Z1448 124)⟩,⟨(R Z2237 u108 108),Z5773,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u124 Z3089 124),Z6876,(R u124 Z3089 124),(R u124 Z3089 124)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3417,Z7210,(R u1 Z102 1)⟩,⟨Z962,Z4347,(R Z7793 u64 64),Z962⟩,⟨Z1799,Z5096,Z1799,Z1799⟩,⟨(R (R Z2487 u80 80) u108 108),Z6272,(R (R Z2487 u80 80) u108 108),(R (R Z2487 u80 80) u108 108)⟩⟩,⟨⟨Z277,Z3683,(R Z7436 u80 80),Z277⟩,⟨Z1131,Z4619,Z1131,Z1131⟩,⟨Z1950,Z5385,Z1950,Z1950⟩,⟨Z2628,Z6572,Z2628,Z2628⟩⟩,⟨⟨(R u1 Z420 1),Z3880,Z7527,(R u1 Z420 1)⟩,⟨Z1349,Z4808,Z1349,Z1349⟩,⟨(R u109 Z2122 109),Z5531,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u113 Z2939 113),Z6795,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R Z612 u80 80),(R Z4096 u12 12),Z7697,(R Z612 u80 80)⟩,⟨(R u93 Z1485 93),(R Z4951 u12 12),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u45 Z2301 45),Z5852,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R Z3179 u64 64),(R Z6952 u108 108),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z3263 u95 95),(R Z7016 u108 108),(R u65 Z20 65)⟩,⟨(R (R Z718 u77 77) u80 80),Z4152,Z7727,(R (R Z718 u77 77) u80 80)⟩,⟨(R u93 Z1533 93),(R Z4979 u12 12),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u45 Z2334 45),Z6024,(R u45 Z2334 45),(R u45 Z2334 45)⟩⟩,⟨⟨(R Z167 u12 12),Z3498,(R (R Z7277 u64 64) u108 108),(R Z167 u12 12)⟩,⟨(R u24 Z1001 24),Z4435,(R Z7824 u108 108),(R u24 Z1001 24)⟩,⟨Z1832,Z5131,Z1832,Z1832⟩,⟨(R u113 Z2519 113),Z6352,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z300,Z3737,(R Z7459 u80 80),Z300⟩,⟨Z1165,Z4708,Z1165,Z1165⟩,⟨(R u39 Z1987 39),Z5436,(R u39 Z1987 39),(R u39 Z1987 39)⟩,⟨(R u56 Z2749 56),(R Z6636 u108 108),(R u56 Z2749 56),(R u56 Z2749 56)⟩⟩,⟨⟨Z489,Z3998,(R Z7556 u64 64),Z489⟩,⟨Z1382,Z4842,Z1382,Z1382⟩,⟨Z2180,Z5591,Z2180,Z2180⟩,⟨Z2989,Z6835,Z2989,Z2989⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3326,Z7087,(R u1 Z37 1)⟩,⟨(R u49 (R u1 Z840 1) 49),Z4258,Z7745,(R u49 (R u1 Z840 1) 49)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5016 u12 12),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2381,Z6128,Z2381,Z2381⟩⟩,⟨⟨Z189,Z3589,Z7351,Z189⟩,⟨Z1030,Z4492,Z1030,Z1030⟩,⟨Z1863,Z5181,Z1863,Z1863⟩,⟨(R u113 Z2553 113),(R Z6424 u108 108),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z358,Z3794,(R Z7480 u80 80),Z358⟩,⟨(R u56 (R u24 Z1214 24) 56),(R Z4750 u12 12),(R u56 (R u24 Z1214 24) 56),(R u56 (R u24 Z1214 24) 56)⟩,⟨(R u39 Z2035 39),Z5471,(R u39 Z2035 39),(R u39 Z2035 39)⟩,⟨(R u56 Z2796 56),(R Z6688 u64 64),(R u56 Z2796 56),(R u56 Z2796 56)⟩⟩,⟨⟨Z511,Z4042,(R Z7590 u108 108),Z511⟩,⟨Z1415,Z4889,Z1415,Z1415⟩,⟨Z2204,Z5673,Z2204,Z2204⟩,⟨(R u124 Z3032 124),(R Z6855 u64 64),(R u124 Z3032 124),(R u124 Z3032 124)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3372,(R Z7154 u108 108),(R u65 Z69 65)⟩,⟨Z928,Z4306,Z7772,Z928⟩,⟨Z1751,(R Z5056 u12 12),Z1751,Z1751⟩,⟨Z2453,Z6212,Z2453,Z2453⟩⟩,⟨⟨Z261,Z3645,(R Z7407 u80 80),Z261⟩,⟨Z1091,Z4584,Z1091,Z1091⟩,⟨Z1924,Z5353,Z1924,Z1924⟩,⟨(R u49 Z2591 49),(R Z6532 u64 64),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z380,Z3856,(R Z7500 u64 64),Z380⟩,⟨Z1323,Z4792,Z1323,Z1323⟩,⟨Z2071,Z5509,Z2071,Z2071⟩,⟨(R u56 (R u24 Z2847 24) 56),(R Z6780 u80 80),(R u56 (R u24 Z2847 24) 56),(R u56 (R u24 Z2847 24) 56)⟩⟩,⟨⟨Z546,(R Z4068 u12 12),(R Z7616 u108 108),Z546⟩,⟨(R u124 (R u96 Z1452 96) 124),(R Z4919 u12 12),(R u124 (R u96 Z1452 96) 124),(R u124 (R u96 Z1452 96) 124)⟩,⟨Z2241,Z5781,Z2241,Z2241⟩,⟨(R u124 (R Z3099 u108 108) 124),(R Z6894 u108 108),(R u124 (R Z3099 u108 108) 124),(R u124 (R Z3099 u108 108) 124)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3430,Z7216,(R u65 Z116 65)⟩,⟨Z984,Z4352,(R Z7800 u108 108),Z984⟩,⟨Z1815,Z5102,Z1815,Z1815⟩,⟨(R u49 Z2494 49),(R Z6292 u64 64),(R u49 Z2494 49),(R u49 Z2494 49)⟩⟩,⟨⟨Z284,Z3708,(R Z7440 u80 80),Z284⟩,⟨Z1141,Z4655,Z1141,Z1141⟩,⟨Z1962,Z5401,Z1962,Z1962⟩,⟨(R u124 Z2662 124),Z6588,(R u124 Z2662 124),(R u124 Z2662 124)⟩⟩,⟨⟨(R u65 Z440 65),Z3884,Z7534,(R u65 Z440 65)⟩,⟨Z1353,Z4814,Z1353,Z1353⟩,⟨Z2139,Z5546,Z2139,Z2139⟩,⟨Z2956,(R Z6805 u64 64),Z2956,Z2956⟩⟩,⟨⟨(R (R Z616 u80 80) u108 108),(R Z4103 u12 12),Z7701,(R (R Z616 u80 80) u108 108)⟩,⟨(R u93 Z1495 93),(R Z4956 u12 12),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2313 109),(R Z5926 u108 108),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3195,Z6966,Z3195,Z3195⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u124 (R u96 Z3297 96) 124),Z7022,(R u65 Z24 65)⟩,⟨(R Z722 u77 77),Z4164,Z7733,(R Z722 u77 77)⟩,⟨(R u29 Z1564 29),(R Z4985 u12 12),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u45 Z2338 45),Z6064,(R u45 Z2338 45),(R u45 Z2338 45)⟩⟩,⟨⟨Z176,Z3505,(R Z7298 u80 80),Z176⟩,⟨Z1005,Z4448,(R (R Z7829 u64 64) u108 108),Z1005⟩,⟨Z1836,Z5137,Z1836,Z1836⟩,⟨(R u49 Z2523 49),Z6372,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R Z321 u15 15),Z3756,(R Z7463 u80 80),(R Z321 u15 15)⟩,⟨Z1193,(R Z4733 u12 12),Z1193,Z1193⟩,⟨(R u39 Z1995 39),Z5442,(R u39 Z1995 39),(R u39 Z1995 39)⟩,⟨Z2777,(R (R Z6651 u64 64) u108 108),Z2777,Z2777⟩⟩,⟨⟨Z497,Z4004,Z7562,Z497⟩,⟨Z1389,Z4848,Z1389,Z1389⟩,⟨(R Z2185 u108 108),Z5623,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨Z3015,Z6840,Z3015,Z3015⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3333,Z7093,(R u1 Z41 1)⟩,⟨(R u113 (R u65 Z875 65) 113),Z4268,(R Z7749 u108 108),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5023 u12 12),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u45 Z2385 45),Z6148,(R u45 Z2385 45),(R u45 Z2385 45)⟩⟩,⟨⟨Z193,Z3595,(R Z7370 u108 108),Z193⟩,⟨(R Z1037 u88 88),Z4507,(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨(R Z1868 u108 108),Z5192,(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R u113 Z2557 113),Z6440,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z362,Z3823,(R (R Z7485 u64 64) u80 80),Z362⟩,⟨Z1254,Z4756,Z1254,Z1254⟩,⟨(R u39 Z2039 39),Z5476,(R u39 Z2039 39),(R u39 Z2039 39)⟩,⟨Z2828,Z6704,Z2828,Z2828⟩⟩,⟨⟨(R (R Z533 u12 12) u15 15),Z4047,Z7599,(R (R Z533 u12 12) u15 15)⟩,⟨(R (R (R Z1439 u12 12) u32 32) u60 60),Z4897,(R (R (R Z1439 u12 12) u32 32) u60 60),(R (R (R Z1439 u12 12) u32 32) u60 60)⟩,⟨Z2211,Z5691,Z2211,Z2211⟩,⟨Z3044,(R Z6863 u108 108),Z3044,Z3044⟩⟩⟩,⟨⟨⟨Z88,Z3378,(R (R Z7195 u80 80) u108 108),Z88⟩,⟨Z933,Z4315,(R Z7776 u108 108),Z933⟩,⟨Z1761,Z5083,Z1761,Z1761⟩,⟨(R Z2460 u64 64),Z6228,(R Z2460 u64 64),(R Z2460 u64 64)⟩⟩,⟨⟨Z267,Z3656,(R Z7412 u80 80),Z267⟩,⟨(R u24 Z1106 24),Z4596,(R u24 Z1106 24),(R u24 Z1106 24)⟩,⟨Z1940,Z5373,Z1940,Z1940⟩,⟨(R u113 Z2605 113),(R Z6541 u108 108),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R (R Z400 u80 80) u88 88),Z3868,(R Z7515 u108 108),(R (R Z400 u80 80) u88 88)⟩,⟨Z1335,Z4798,Z1335,Z1335⟩,⟨(R (R Z2080 u103 103) u120 120),Z5519,(R (R Z2080 u103 103) u120 120),(R (R Z2080 u103 103) u120 120)⟩,⟨(R u56 (R u24 Z2856 24) 56),(R Z6785 u80 80),(R u56 (R u24 Z2856 24) 56),(R u56 (R u24 Z2856 24) 56)⟩⟩,⟨⟨(R u79 Z555 79),(R Z4075 u12 12),Z7625,(R u79 Z555 79)⟩,⟨(R u124 (R u96 Z1457 96) 124),(R Z4939 u12 12),(R u124 (R u96 Z1457 96) 124),(R u124 (R u96 Z1457 96) 124)⟩,⟨Z2253,Z5801,Z2253,Z2253⟩,⟨Z3105,(R Z6936 u80 80),Z3105,Z3105⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3456,Z7238,(R u65 Z126 65)⟩,⟨Z989,Z4366,Z7804,Z989⟩,⟨Z1820,Z5108,Z1820,Z1820⟩,⟨(R u113 Z2507 113),(R Z6312 u80 80),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z288,Z3718,(R Z7445 u80 80),Z288⟩,⟨(R Z1145 u88 88),Z4671,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z1967,Z5418,Z1967,Z1967⟩,⟨(R u124 Z2674 124),(R Z6599 u64 64),(R u124 Z2674 124),(R u124 Z2674 124)⟩⟩,⟨⟨(R Z455 u77 77),Z3946,Z7541,(R Z455 u77 77)⟩,⟨Z1357,Z4820,Z1357,Z1357⟩,⟨Z2151,Z5553,Z2151,Z2151⟩,⟨(R Z2968 u60 60),Z6810,(R Z2968 u60 60),(R Z2968 u60 60)⟩⟩,⟨⟨(R u45 (R u29 Z638 29) 45),(R Z4116 u12 12),Z7707,(R u45 (R u29 Z638 29) 45)⟩,⟨(R u29 Z1505 29),(R Z4961 u12 12),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 Z2318 109),(R Z5972 u80 80),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3209,(R Z6985 u108 108),Z3209,Z3209⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3237,(R Z7002 u108 108),(R u1 Z4 1)⟩,⟨Z688,Z4130,(R Z7713 u108 108),Z688⟩,⟨(R u29 Z1510 29),(R Z4969 u12 12),(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u109 Z2325 109),Z5996,(R u109 Z2325 109),(R u109 Z2325 109)⟩⟩,⟨⟨Z141,Z3472,(R Z7250 u108 108),Z141⟩,⟨(R u24 Z994 24),Z4399,Z7813,(R u24 Z994 24)⟩,⟨Z1825,Z5115,Z1825,Z1825⟩,⟨(R u113 Z2512 113),(R (R Z6324 u80 80) u108 108),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z293,Z3726,(R Z7450 u80 80),Z293⟩,⟨(R u24 Z1151 24),Z4688,(R u24 Z1151 24),(R u24 Z1151 24)⟩,⟨Z1974,Z5425,Z1974,Z1974⟩,⟨(R u113 Z2719 113),Z6609,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z478,Z3979,(R Z7546 u108 108),Z478⟩,⟨Z1365,Z4828,Z1365,Z1365⟩,⟨Z2159,Z5571,Z2159,Z2159⟩,⟨(R u124 Z2976 124),Z6815,(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3317,Z7039,(R u65 Z29 65)⟩,⟨(R (R (R u79 (R Z774 u77 77) 79) u80 80) u95 95),Z4182,Z7738,(R (R (R u79 (R Z774 u77 77) 79) u80 80) u95 95)⟩,⟨(R u96 (R (R Z1654 u88 88) u95 95) 96),(R Z4993 u12 12),(R u96 (R (R Z1654 u88 88) u95 95) 96),(R u96 (R (R Z1654 u88 88) u95 95) 96)⟩,⟨(R u109 Z2359 109),Z6092,(R u109 Z2359 109),(R u109 Z2359 109)⟩⟩,⟨⟨Z182,Z3566,Z7324,Z182⟩,⟨Z1017,Z4467,(R Z7847 u64 64),Z1017⟩,⟨Z1848,Z5160,Z1848,Z1848⟩,⟨(R u49 Z2529 49),Z6392,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R u79 Z334 79),Z3762,(R (R Z7468 u80 80) u108 108),(R u79 Z334 79)⟩,⟨(R Z1200 u95 95),(R Z4739 u12 12),(R Z1200 u95 95),(R Z1200 u95 95)⟩,⟨(R u39 Z2001 39),Z5449,(R u39 Z2001 39),(R u39 Z2001 39)⟩,⟨(R Z2784 u120 120),Z6668,(R Z2784 u120 120),(R Z2784 u120 120)⟩⟩,⟨⟨Z503,Z4023,Z7582,Z503⟩,⟨Z1406,Z4867,Z1406,Z1406⟩,⟨Z2191,Z5641,Z2191,Z2191⟩,⟨(R Z3022 u60 60),Z6846,(R Z3022 u60 60),(R Z3022 u60 60)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3352,Z7128,(R u65 Z62 65)⟩,⟨Z904,Z4277,Z7754,Z904⟩,⟨Z1730,(R Z5040 u12 12),Z1730,Z1730⟩,⟨(R u109 Z2411 109),Z6180,(R u109 Z2411 109),(R u109 Z2411 109)⟩⟩,⟨⟨(R u65 Z226 65),Z3633,(R Z7400 u80 80),(R u65 Z226 65)⟩,⟨Z1042,Z4563,Z1042,Z1042⟩,⟨(R u45 Z1880 45),Z5326,(R u45 Z1880 45),(R u45 Z1880 45)⟩,⟨(R u49 Z2577 49),Z6504,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨(R u24 Z367 24),Z3847,Z7493,(R u24 Z367 24)⟩,⟨(R u93 Z1292 93),Z4763,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u56 Z2046 56),Z5493,(R u56 Z2046 56),(R u56 Z2046 56)⟩,⟨(R (R Z2837 u103 103) u120 120),Z6726,(R (R Z2837 u103 103) u120 120),(R (R Z2837 u103 103) u120 120)⟩⟩,⟨⟨(R Z538 u15 15),(R Z4058 u12 12),(R Z7605 u108 108),(R Z538 u15 15)⟩,⟨(R u96 Z1445 96),(R Z4908 u12 12),(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z2233,Z5754,Z2233,Z2233⟩,⟨(R u124 Z3083 124),(R Z6873 u64 64),(R u124 Z3083 124),(R u124 Z3083 124)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3410,Z7205,(R u1 Z99 1)⟩,⟨Z958,Z4343,(R (R Z7781 u64 64) u108 108),Z958⟩,⟨(R u39 Z1783 39),Z5092,(R u39 Z1783 39),(R u39 Z1783 39)⟩,⟨(R (R Z2484 u80 80) u108 108),Z6256,(R (R Z2484 u80 80) u108 108),(R (R Z2484 u80 80) u108 108)⟩⟩,⟨⟨Z273,Z3677,(R (R Z7422 u64 64) u80 80),Z273⟩,⟨Z1120,Z4604,Z1120,Z1120⟩,⟨Z1947,Z5381,Z1947,Z1947⟩,⟨(R u113 Z2616 113),Z6560,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R (R Z405 u80 80) u88 88),Z3877,Z7522,(R (R Z405 u80 80) u88 88)⟩,⟨Z1345,Z4804,Z1345,Z1345⟩,⟨(R u109 Z2110 109),Z5526,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R u113 Z2928 113),(R Z6791 u80 80),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z594,(R Z4088 u12 12),Z7688,Z594⟩,⟨(R u29 Z1472 29),(R Z4946 u12 12),(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u45 Z2297 45),Z5816,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R u109 (R u93 Z3150 93) 109),Z6948,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3258,Z7012,(R u1 Z12 1)⟩,⟨Z696,Z4143,Z7723,Z696⟩,⟨(R u96 (R u93 Z1530 93) 96),(R Z4974 u12 12),(R u96 (R u93 Z1530 93) 96),(R u96 (R u93 Z1530 93) 96)⟩,⟨(R u45 Z2331 45),Z6012,(R u45 Z2331 45),(R u45 Z2331 45)⟩⟩,⟨⟨Z164,Z3493,Z7267,Z164⟩,⟨Z998,Z4416,(R Z7820 u108 108),Z998⟩,⟨Z1829,Z5125,Z1829,Z1829⟩,⟨(R u113 Z2516 113),(R Z6341 u80 80),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z297,Z3732,(R (R Z7454 u80 80) u108 108),Z297⟩,⟨(R u24 Z1156 24),Z4703,(R u24 Z1156 24),(R u24 Z1156 24)⟩,⟨(R u39 Z1982 39),Z5431,(R u39 Z1982 39),(R u39 Z1982 39)⟩,⟨Z2742,Z6624,Z2742,Z2742⟩⟩,⟨⟨(R Z485 u12 12),Z3992,(R Z7550 u108 108),(R Z485 u12 12)⟩,⟨Z1374,Z4837,Z1374,Z1374⟩,⟨Z2170,Z5580,Z2170,Z2170⟩,⟨(R u124 Z2986 124),Z6831,(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3323,Z7082,(R u65 Z34 65)⟩,⟨(R (R Z799 u12 12) u15 15),Z4188,Z7742,(R (R Z799 u12 12) u15 15)⟩,⟨Z1659,(R Z5000 u12 12),Z1659,Z1659⟩,⟨(R u109 Z2363 109),Z6108,(R u109 Z2363 109),(R u109 Z2363 109)⟩⟩,⟨⟨Z186,Z3582,Z7345,Z186⟩,⟨Z1024,Z4479,Z1024,Z1024⟩,⟨Z1856,Z5176,Z1856,Z1856⟩,⟨(R u113 Z2549 113),Z6412,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z353,Z3773,(R (R (R Z7473 u64 64) u80 80) u108 108),Z353⟩,⟨(R u56 (R u24 Z1208 24) 56),(R Z4745 u12 12),(R u56 (R u24 Z1208 24) 56),(R u56 (R u24 Z1208 24) 56)⟩,⟨(R u39 Z2032 39),Z5466,(R u39 Z2032 39),(R u39 Z2032 39)⟩,⟨(R u56 (R u39 Z2790 39) 56),Z6681,(R u56 (R u39 Z2790 39) 56),(R u56 (R u39 Z2790 39) 56)⟩⟩,⟨⟨Z508,Z4031,Z7586,Z508⟩,⟨(R Z1411 u95 95),Z4875,(R Z1411 u95 95),(R Z1411 u95 95)⟩,⟨Z2198,Z5652,Z2198,Z2198⟩,⟨(R u124 Z3028 124),Z6850,(R u124 Z3028 124),(R u124 Z3028 124)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3359,Z7147,(R u65 Z66 65)⟩,⟨Z908,Z4292,(R Z7769 u108 108),Z908⟩,⟨Z1736,(R Z5046 u12 12),Z1736,Z1736⟩,⟨(R u109 (R u79 Z2424 79) 109),Z6200,(R u109 (R u79 Z2424 79) 109),(R u109 (R u79 Z2424 79) 109)⟩⟩,⟨⟨(R Z244 u77 77),Z3641,(R (R Z7404 u80 80) u108 108),(R Z244 u77 77)⟩,⟨(R u93 Z1077 93),Z4568,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u109 Z1906 109),Z5342,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u49 Z2588 49),Z6520,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z371,Z3852,Z7497,Z371⟩,⟨Z1315,Z4786,Z1315,Z1315⟩,⟨(R u56 Z2050 56),Z5501,(R u56 Z2050 56),(R u56 Z2050 56)⟩,⟨(R u56 Z2843 56),Z6753,(R u56 Z2843 56),(R u56 Z2843 56)⟩⟩,⟨⟨(R u79 Z543 79),(R Z4064 u12 12),(R Z7613 u108 108),(R u79 Z543 79)⟩,⟨(R u124 Z1449 124),(R Z4914 u12 12),(R u124 Z1449 124),(R u124 Z1449 124)⟩,⟨(R Z2238 u108 108),Z5774,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u124 Z3091 124),(R Z6877 u64 64),(R u124 Z3091 124),(R u124 Z3091 124)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3420,Z7211,(R u1 Z103 1)⟩,⟨Z967,Z4348,(R Z7797 u108 108),Z967⟩,⟨(R Z1812 u103 103),Z5097,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u49 Z2490 49),Z6280,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨Z281,Z3684,(R (R Z7437 u80 80) u108 108),Z281⟩,⟨Z1138,Z4620,Z1138,Z1138⟩,⟨Z1951,Z5388,Z1951,Z1951⟩,⟨(R u56 Z2641 56),(R Z6576 u108 108),(R u56 Z2641 56),(R u56 Z2641 56)⟩⟩,⟨⟨(R u1 Z421 1),Z3881,Z7531,(R u1 Z421 1)⟩,⟨Z1350,Z4811,Z1350,Z1350⟩,⟨Z2133,Z5542,Z2133,Z2133⟩,⟨Z2942,Z6798,Z2942,Z2942⟩⟩,⟨⟨(R (R Z613 u80 80) u108 108),(R Z4099 u12 12),(R Z7698 u108 108),(R (R Z613 u80 80) u108 108)⟩,⟨(R u93 Z1486 93),(R Z4952 u12 12),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u45 Z2303 45),Z5862,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨(R Z3181 u64 64),Z6954,(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u124 Z3291 124),(R Z7017 u108 108),(R u65 Z21 65)⟩,⟨(R (R Z719 u77 77) u80 80),Z4155,Z7728,(R (R Z719 u77 77) u80 80)⟩,⟨(R u93 Z1534 93),(R Z4981 u12 12),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u45 Z2335 45),(R Z6028 u64 64),(R u45 Z2335 45),(R u45 Z2335 45)⟩⟩,⟨⟨Z172,Z3500,Z7284,Z172⟩,⟨(R u24 Z1002 24),Z4442,(R Z7825 u108 108),(R u24 Z1002 24)⟩,⟨Z1833,Z5132,Z1833,Z1833⟩,⟨(R u113 Z2520 113),Z6360,(R u113 Z2520 113),(R u113 Z2520 113)⟩⟩,⟨⟨(R u39 Z307 39),Z3738,(R (R Z7460 u64 64) u80 80),(R u39 Z307 39)⟩,⟨Z1186,Z4730,Z1186,Z1186⟩,⟨(R u39 Z1989 39),Z5437,(R u39 Z1989 39),(R u39 Z1989 39)⟩,⟨(R u56 Z2750 56),(R Z6640 u108 108),(R u56 Z2750 56),(R u56 Z2750 56)⟩⟩,⟨⟨Z491,Z3999,Z7558,Z491⟩,⟨Z1383,Z4843,Z1383,Z1383⟩,⟨Z2182,Z5593,Z2182,Z2182⟩,⟨Z2997,Z6836,Z2997,Z2997⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3327,(R Z7088 u108 108),(R u1 Z38 1)⟩,⟨(R u49 (R u1 Z846 1) 49),Z4259,Z7746,(R u49 (R u1 Z846 1) 49)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5019 u12 12),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2382,Z6132,Z2382,Z2382⟩⟩,⟨⟨Z190,Z3591,(R Z7355 u108 108),Z190⟩,⟨Z1031,Z4495,Z1031,Z1031⟩,⟨(R Z1865 u108 108),Z5182,(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨(R u113 Z2554 113),Z6428,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R u24 Z359 24),Z3797,(R Z7481 u80 80),(R u24 Z359 24)⟩,⟨(R u56 (R u24 Z1217 24) 56),Z4753,(R u56 (R u24 Z1217 24) 56),(R u56 (R u24 Z1217 24) 56)⟩,⟨(R u56 (R u39 Z2036 39) 56),Z5472,(R u56 (R u39 Z2036 39) 56),(R u56 (R u39 Z2036 39) 56)⟩,⟨(R u56 (R u39 Z2797 39) 56),Z6692,(R u56 (R u39 Z2797 39) 56),(R u56 (R u39 Z2797 39) 56)⟩⟩,⟨⟨Z512,Z4043,Z7593,Z512⟩,⟨(R (R Z1435 u32 32) u60 60),Z4892,(R (R Z1435 u32 32) u60 60),(R (R Z1435 u32 32) u60 60)⟩,⟨Z2207,Z5674,Z2207,Z2207⟩,⟨(R u124 Z3033 124),(R Z6856 u108 108),(R u124 Z3033 124),(R u124 Z3033 124)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3373,(R (R Z7157 u64 64) u108 108),(R u65 Z70 65)⟩,⟨Z930,Z4308,Z7773,Z930⟩,⟨Z1755,Z5078,Z1755,Z1755⟩,⟨(R Z2456 u64 64),Z6216,(R Z2456 u64 64),(R Z2456 u64 64)⟩⟩,⟨⟨Z262,Z3647,(R Z7408 u80 80),Z262⟩,⟨Z1095,Z4587,Z1095,Z1095⟩,⟨Z1931,Z5354,Z1931,Z1931⟩,⟨(R u113 Z2602 113),Z6533,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z383,Z3857,Z7512,Z383⟩,⟨Z1327,Z4793,Z1327,Z1327⟩,⟨Z2074,Z5511,Z2074,Z2074⟩,⟨(R u56 (R u24 Z2850 24) 56),(R Z6782 u80 80),(R u56 (R u24 Z2850 24) 56),(R u56 (R u24 Z2850 24) 56)⟩⟩,⟨⟨Z548,(R Z4070 u12 12),(R (R Z7617 u64 64) u108 108),Z548⟩,⟨(R u124 Z1454 124),(R Z4920 u12 12),(R u124 Z1454 124),(R u124 Z1454 124)⟩,⟨Z2243,Z5782,Z2243,Z2243⟩,⟨(R u124 (R Z3101 u108 108) 124),(R Z6916 u64 64),(R u124 (R Z3101 u108 108) 124),(R u124 (R Z3101 u108 108) 124)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3451,(R Z7220 u108 108),(R u65 Z117 65)⟩,⟨Z985,Z4362,(R Z7801 u108 108),Z985⟩,⟨(R Z1817 u103 103),Z5103,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u49 Z2496 49),(R Z6296 u80 80),(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨Z285,Z3710,(R Z7441 u80 80),Z285⟩,⟨(R Z1142 u88 88),Z4656,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z1963,Z5402,Z1963,Z1963⟩,⟨(R u124 Z2663 124),Z6592,(R u124 Z2663 124),(R u124 Z2663 124)⟩⟩,⟨⟨(R u65 Z441 65),Z3885,Z7535,(R u65 Z441 65)⟩,⟨Z1354,Z4816,Z1354,Z1354⟩,⟨Z2146,Z5549,Z2146,Z2146⟩,⟨Z2964,Z6807,Z2964,Z2964⟩⟩,⟨⟨(R (R Z617 u80 80) u108 108),(R Z4104 u12 12),Z7702,(R (R Z617 u80 80) u108 108)⟩,⟨(R u93 Z1497 93),(R Z4957 u12 12),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 Z2314 109),Z5956,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3205,(R Z6970 u64 64),Z3205,Z3205⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u96 Z3300 96),Z7029,(R u65 Z25 65)⟩,⟨(R u79 Z768 79),Z4167,(R Z7734 u108 108),(R u79 Z768 79)⟩,⟨(R u29 Z1566 29),(R Z4986 u12 12),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u45 Z2339 45),Z6068,(R u45 Z2339 45),(R u45 Z2339 45)⟩⟩,⟨⟨Z177,Z3506,(R Z7305 u80 80),Z177⟩,⟨(R u24 Z1006 24),Z4451,Z7835,(R u24 Z1006 24)⟩,⟨Z1838,Z5150,Z1838,Z1838⟩,⟨(R u49 Z2524 49),(R Z6376 u108 108),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R u79 Z328 79),Z3758,(R Z7464 u80 80),(R u79 Z328 79)⟩,⟨(R (R Z1195 u88 88) u95 95),(R Z4735 u12 12),(R (R Z1195 u88 88) u95 95),(R (R Z1195 u88 88) u95 95)⟩,⟨(R u39 Z1996 39),Z5444,(R u39 Z1996 39),(R u39 Z1996 39)⟩,⟨Z2780,(R (R Z6652 u64 64) u108 108),Z2780,Z2780⟩⟩,⟨⟨Z498,Z4011,Z7578,Z498⟩,⟨Z1394,Z4859,Z1394,Z1394⟩,⟨(R Z2186 u108 108),Z5624,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨Z3016,(R Z6841 u108 108),Z3016,Z3016⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3335,(R Z7094 u64 64),(R u1 Z42 1)⟩,⟨(R u113 (R u65 Z876 65) 113),Z4273,(R Z7750 u108 108),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5024 u12 12),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u45 (R u39 Z2393 39) 45),Z6156,(R u45 (R u39 Z2393 39) 45),(R u45 (R u39 Z2393 39) 45)⟩⟩,⟨⟨Z194,Z3596,(R Z7377 u108 108),Z194⟩,⟨(R Z1038 u88 88),Z4508,(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨(R Z1869 u108 108),Z5317,(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨(R u113 Z2558 113),Z6444,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R u24 Z363 24),Z3827,(R Z7486 u80 80),(R u24 Z363 24)⟩,⟨(R u29 Z1255 29),Z4758,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u56 (R u39 Z2040 39) 56),Z5479,(R u56 (R u39 Z2040 39) 56),(R u56 (R u39 Z2040 39) 56)⟩,⟨Z2831,(R Z6708 u64 64),Z2831,Z2831⟩⟩,⟨⟨(R (R Z534 u12 12) u15 15),Z4048,Z7600,(R (R Z534 u12 12) u15 15)⟩,⟨(R u96 Z1440 96),Z4903,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2212,Z5696,Z2212,Z2212⟩,⟨Z3051,(R Z6865 u108 108),Z3051,Z3051⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3382,(R Z7199 u80 80),(R u1 Z89 1)⟩,⟨Z934,Z4318,(R Z7777 u108 108),Z934⟩,⟨Z1762,Z5086,Z1762,Z1762⟩,⟨(R Z2461 u64 64),(R Z6231 u64 64),(R Z2461 u64 64),(R Z2461 u64 64)⟩⟩,⟨⟨Z268,Z3671,(R Z7413 u80 80),Z268⟩,⟨(R u24 Z1107 24),Z4599,(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨Z1942,Z5375,Z1942,Z1942⟩,⟨(R u113 Z2612 113),(R Z6544 u108 108),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R Z401 u80 80),Z3873,Z7516,(R Z401 u80 80)⟩,⟨Z1336,Z4799,Z1336,Z1336⟩,⟨(R (R Z2081 u103 103) u120 120),Z5520,(R (R Z2081 u103 103) u120 120),(R (R Z2081 u103 103) u120 120)⟩,⟨(R u56 (R u24 Z2859 24) 56),(R (R Z6786 u80 80) u108 108),(R u56 (R u24 Z2859 24) 56),(R u56 (R u24 Z2859 24) 56)⟩⟩,⟨⟨(R u79 Z556 79),(R Z4083 u12 12),Z7627,(R u79 Z556 79)⟩,⟨(R u124 (R u96 Z1458 96) 124),(R Z4940 u12 12),(R u124 (R u96 Z1458 96) 124),(R u124 (R u96 Z1458 96) 124)⟩,⟨(R Z2264 u12 12),Z5805,(R Z2264 u12 12),(R Z2264 u12 12)⟩,⟨(R u45 (R u29 Z3115 29) 45),(R Z6938 u80 80),(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3458,Z7240,(R u65 Z127 65)⟩,⟨(R u24 Z990 24),Z4367,Z7808,(R u24 Z990 24)⟩,⟨Z1821,Z5109,Z1821,Z1821⟩,⟨(R u113 Z2508 113),(R Z6313 u80 80),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z289,Z3719,(R (R Z7446 u80 80) u108 108),Z289⟩,⟨Z1146,Z4672,Z1146,Z1146⟩,⟨Z1969,Z5419,Z1969,Z1969⟩,⟨(R Z2677 u120 120),(R Z6600 u64 64),(R Z2677 u120 120),(R Z2677 u120 120)⟩⟩,⟨⟨Z459,Z3970,Z7542,Z459⟩,⟨Z1358,Z4821,Z1358,Z1358⟩,⟨Z2152,Z5557,Z2152,Z2152⟩,⟨(R Z2969 u60 60),(R Z6811 u108 108),(R Z2969 u60 60),(R Z2969 u60 60)⟩⟩,⟨⟨Z671,(R Z4119 u12 12),Z7708,Z671⟩,⟨(R u29 Z1506 29),(R Z4964 u12 12),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u109 Z2319 109),Z5976,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3211,Z6987,Z3211,Z3211⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3242,Z7003,(R u1 Z5 1)⟩,⟨Z689,Z4132,(R Z7714 u108 108),Z689⟩,⟨(R u96 (R u93 Z1527 93) 96),(R Z4970 u12 12),(R u96 (R u93 Z1527 93) 96),(R u96 (R u93 Z1527 93) 96)⟩,⟨(R u109 (R Z2328 u77 77) 109),Z6000,(R u109 (R Z2328 u77 77) 109),(R u109 (R Z2328 u77 77) 109)⟩⟩,⟨⟨Z160,Z3488,(R Z7258 u108 108),Z160⟩,⟨(R u24 Z995 24),Z4403,(R Z7814 u64 64),(R u24 Z995 24)⟩,⟨Z1826,Z5118,Z1826,Z1826⟩,⟨(R u113 Z2513 113),(R Z6328 u80 80),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z294,Z3727,(R Z7451 u80 80),Z294⟩,⟨(R u24 Z1153 24),Z4691,(R u24 Z1153 24),(R u24 Z1153 24)⟩,⟨Z1975,Z5426,Z1975,Z1975⟩,⟨(R u113 Z2720 113),Z6612,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R Z480 u12 12),Z3980,(R Z7547 u108 108),(R Z480 u12 12)⟩,⟨Z1368,Z4829,Z1368,Z1368⟩,⟨Z2160,Z5575,Z2160,Z2160⟩,⟨Z2978,Z6816,Z2978,Z2978⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3318,Z7054,(R u65 Z30 65)⟩,⟨(R (R u79 (R Z776 u77 77) 79) u95 95),Z4183,Z7739,(R (R u79 (R Z776 u77 77) 79) u95 95)⟩,⟨(R u96 (R (R Z1655 u80 80) u95 95) 96),(R Z4995 u12 12),(R u96 (R (R Z1655 u80 80) u95 95) 96),(R u96 (R (R Z1655 u80 80) u95 95) 96)⟩,⟨(R u109 Z2360 109),Z6096,(R u109 Z2360 109),(R u109 Z2360 109)⟩⟩,⟨⟨Z183,Z3574,(R Z7325 u108 108),Z183⟩,⟨Z1018,Z4468,(R Z7848 u64 64),Z1018⟩,⟨Z1850,Z5163,Z1850,Z1850⟩,⟨(R u49 Z2530 49),Z6396,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R u79 Z340 79),Z3763,(R (R Z7469 u80 80) u108 108),(R u79 Z340 79)⟩,⟨(R u24 Z1202 24),(R Z4741 u12 12),(R u24 Z1202 24),(R u24 Z1202 24)⟩,⟨(R u39 Z2002 39),Z5452,(R u39 Z2002 39),(R u39 Z2002 39)⟩,⟨Z2785,(R Z6672 u64 64),Z2785,Z2785⟩⟩,⟨⟨Z504,Z4024,Z7583,Z504⟩,⟨(R Z1407 u95 95),Z4869,(R Z1407 u95 95),(R Z1407 u95 95)⟩,⟨Z2192,Z5642,Z2192,Z2192⟩,⟨(R Z3023 u60 60),(R Z6847 u64 64),(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3353,(R Z7130 u108 108),(R u65 Z63 65)⟩,⟨Z905,Z4280,Z7761,Z905⟩,⟨Z1733,(R Z5041 u12 12),Z1733,Z1733⟩,⟨(R u109 (R u79 Z2412 79) 109),Z6184,(R u109 (R u79 Z2412 79) 109),(R u109 (R u79 Z2412 79) 109)⟩⟩,⟨⟨(R u65 Z227 65),Z3635,(R Z7401 u80 80),(R u65 Z227 65)⟩,⟨(R u29 Z1044 29),Z4564,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u45 (R u39 Z1885 39) 45),Z5330,(R u45 (R u39 Z1885 39) 45),(R u45 (R u39 Z1885 39) 45)⟩,⟨(R u49 Z2578 49),(R Z6508 u108 108),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z368,Z3848,(R Z7494 u108 108),Z368⟩,⟨(R u93 Z1293 93),Z4766,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u56 Z2047 56),Z5494,(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨(R (R Z2838 u103 103) u120 120),Z6729,(R (R Z2838 u103 103) u120 120),(R (R Z2838 u103 103) u120 120)⟩⟩,⟨⟨(R u79 Z539 79),(R Z4060 u12 12),Z7607,(R u79 Z539 79)⟩,⟨(R u124 (R u96 Z1446 96) 124),(R Z4909 u12 12),(R u124 (R u96 Z1446 96) 124),(R u124 (R u96 Z1446 96) 124)⟩,⟨Z2235,Z5755,Z2235,Z2235⟩,⟨(R u124 Z3085 124),Z6874,(R u124 Z3085 124),(R u124 Z3085 124)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3412,Z7206,(R u1 Z100 1)⟩,⟨Z959,Z4344,Z7782,Z959⟩,⟨(R u39 Z1784 39),Z5093,(R u39 Z1784 39),(R u39 Z1784 39)⟩,⟨(R Z2485 u80 80),Z6260,(R Z2485 u80 80),(R Z2485 u80 80)⟩⟩,⟨⟨Z275,Z3680,(R Z7434 u80 80),Z275⟩,⟨Z1127,Z4615,Z1127,Z1127⟩,⟨Z1948,Z5383,Z1948,Z1948⟩,⟨(R u113 Z2617 113),Z6564,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z406,Z3878,Z7523,Z406⟩,⟨Z1347,Z4806,Z1347,Z1347⟩,⟨(R u109 Z2116 109),Z5527,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R u113 Z2933 113),(R (R Z6792 u64 64) u80 80),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z599,(R Z4094 u12 12),Z7689,Z599⟩,⟨(R u29 Z1475 29),(R Z4947 u12 12),(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u45 Z2298 45),Z5841,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z6950,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z3260 u95 95),Z7013,(R u1 Z18 1)⟩,⟨Z714,Z4144,Z7724,Z714⟩,⟨(R u93 Z1531 93),(R Z4977 u12 12),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u45 Z2332 45),Z6016,(R u45 Z2332 45),(R u45 Z2332 45)⟩⟩,⟨⟨(R Z165 u12 12),Z3495,Z7269,(R Z165 u12 12)⟩,⟨Z999,Z4420,(R (R Z7822 u64 64) u108 108),Z999⟩,⟨Z1830,Z5126,Z1830,Z1830⟩,⟨(R u113 Z2517 113),(R Z6343 u80 80),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z298,Z3733,(R Z7455 u80 80),Z298⟩,⟨(R u24 Z1158 24),Z4704,(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨(R u39 Z1983 39),Z5433,(R u39 Z1983 39),(R u39 Z1983 39)⟩,⟨(R u56 Z2745 56),(R Z6628 u64 64),(R u56 Z2745 56),(R u56 Z2745 56)⟩⟩,⟨⟨Z486,Z3994,(R (R Z7551 u64 64) u108 108),Z486⟩,⟨Z1377,Z4839,Z1377,Z1377⟩,⟨Z2171,Z5586,Z2171,Z2171⟩,⟨(R u124 Z2987 124),(R Z6832 u108 108),(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩⟩,⟨⟨⟨Z35,Z3324,Z7084,Z35⟩,⟨(R (R (R Z802 u12 12) u15 15) u32 32),Z4254,Z7743,(R (R (R Z802 u12 12) u15 15) u32 32)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5014 u12 12),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u109 Z2364 109),Z6116,(R u109 Z2364 109),(R u109 Z2364 109)⟩⟩,⟨⟨Z187,Z3585,(R Z7346 u108 108),Z187⟩,⟨Z1025,Z4487,Z1025,Z1025⟩,⟨Z1857,Z5177,Z1857,Z1857⟩,⟨(R u113 Z2551 113),Z6416,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z354,Z3774,(R Z7477 u80 80),Z354⟩,⟨(R u56 (R u24 Z1211 24) 56),(R Z4746 u12 12),(R u56 (R u24 Z1211 24) 56),(R u56 (R u24 Z1211 24) 56)⟩,⟨(R u56 (R u39 Z2033 39) 56),Z5467,(R u56 (R u39 Z2033 39) 56),(R u56 (R u39 Z2033 39) 56)⟩,⟨(R u56 (R u39 Z2793 39) 56),Z6683,(R u56 (R u39 Z2793 39) 56),(R u56 (R u39 Z2793 39) 56)⟩⟩,⟨⟨Z509,Z4032,Z7588,Z509⟩,⟨(R Z1412 u95 95),Z4887,(R Z1412 u95 95),(R Z1412 u95 95)⟩,⟨Z2199,Z5666,Z2199,Z2199⟩,⟨(R u124 Z3030 124),Z6851,(R u124 Z3030 124),(R u124 Z3030 124)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3366,Z7149,(R u65 Z67 65)⟩,⟨Z920,Z4294,Z7770,Z920⟩,⟨Z1737,(R Z5049 u12 12),Z1737,Z1737⟩,⟨Z2435,Z6204,Z2435,Z2435⟩⟩,⟨⟨Z247,Z3642,(R Z7405 u80 80),Z247⟩,⟨(R u93 Z1082 93),Z4572,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u109 Z1917 109),Z5343,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R u49 Z2589 49),Z6524,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨(R u24 Z372 24),Z3854,Z7498,(R u24 Z372 24)⟩,⟨Z1321,Z4787,Z1321,Z1321⟩,⟨Z2067,Z5502,Z2067,Z2067⟩,⟨(R u56 (R u24 Z2844 24) 56),Z6761,(R u56 (R u24 Z2844 24) 56),(R u56 (R u24 Z2844 24) 56)⟩⟩,⟨⟨(R u79 Z544 79),(R Z4066 u12 12),(R Z7614 u108 108),(R u79 Z544 79)⟩,⟨(R u96 Z1450 96),(R Z4915 u12 12),(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R Z2239 u108 108),Z5777,(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨(R u124 Z3093 124),(R Z6880 u64 64),(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3422,Z7212,(R u1 Z104 1)⟩,⟨Z979,Z4350,(R Z7798 u108 108),Z979⟩,⟨(R Z1813 u103 103),Z5100,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u49 Z2492 49),Z6284,(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨Z282,Z3686,(R Z7438 u80 80),Z282⟩,⟨Z1139,Z4651,Z1139,Z1139⟩,⟨Z1957,Z5389,Z1957,Z1957⟩,⟨(R u56 Z2647 56),Z6580,(R u56 Z2647 56),(R u56 Z2647 56)⟩⟩,⟨⟨Z429,Z3882,(R Z7532 u108 108),Z429⟩,⟨Z1351,Z4812,Z1351,Z1351⟩,⟨Z2136,Z5544,Z2136,Z2136⟩,⟨Z2946,Z6801,Z2946,Z2946⟩⟩,⟨⟨(R (R Z614 u80 80) u108 108),(R Z4100 u12 12),Z7699,(R (R Z614 u80 80) u108 108)⟩,⟨(R u93 Z1488 93),(R Z4953 u12 12),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u45 Z2306 45),Z5868,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R Z3182 u64 64),Z6962,(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u96 Z3294 96),(R Z7018 u108 108),(R u65 Z22 65)⟩,⟨(R (R Z720 u77 77) u80 80),Z4156,(R Z7729 u64 64),(R (R Z720 u77 77) u80 80)⟩,⟨(R u93 Z1535 93),(R Z4982 u12 12),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u45 Z2336 45),Z6036,(R u45 Z2336 45),(R u45 Z2336 45)⟩⟩,⟨⟨Z173,Z3501,Z7285,Z173⟩,⟨Z1003,Z4444,(R (R Z7826 u64 64) u108 108),Z1003⟩,⟨Z1834,Z5133,Z1834,Z1834⟩,⟨(R u113 Z2521 113),Z6364,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R u39 Z310 39),Z3739,(R (R Z7461 u80 80) u108 108),(R u39 Z310 39)⟩,⟨Z1187,Z4731,Z1187,Z1187⟩,⟨(R u39 Z1990 39),Z5438,(R u39 Z1990 39),(R u39 Z1990 39)⟩,⟨Z2754,(R Z6644 u108 108),Z2754,Z2754⟩⟩,⟨⟨Z492,Z4002,Z7559,Z492⟩,⟨Z1386,Z4844,Z1386,Z1386⟩,⟨(R Z2183 u108 108),Z5611,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨Z2999,Z6837,Z2999,Z2999⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3328,Z7089,(R u1 Z39 1)⟩,⟨(R u113 (R u65 Z866 65) 113),Z4260,(R Z7747 u64 64),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5020 u12 12),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u45 Z2383 45),Z6136,(R u45 Z2383 45),(R u45 Z2383 45)⟩⟩,⟨⟨Z191,Z3593,(R Z7363 u108 108),Z191⟩,⟨Z1035,Z4496,Z1035,Z1035⟩,⟨(R Z1866 u108 108),Z5185,(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨(R u113 Z2555 113),Z6432,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z360,Z3799,(R (R Z7482 u64 64) u80 80),Z360⟩,⟨(R u56 (R u24 Z1220 24) 56),Z4754,(R u56 (R u24 Z1220 24) 56),(R u56 (R u24 Z1220 24) 56)⟩,⟨(R u39 Z2037 39),Z5474,(R u39 Z2037 39),(R u39 Z2037 39)⟩,⟨(R u39 Z2801 39),Z6696,(R u39 Z2801 39),(R u39 Z2801 39)⟩⟩,⟨⟨Z528,Z4044,Z7597,Z528⟩,⟨(R (R Z1437 u12 12) u60 60),Z4893,(R (R Z1437 u12 12) u60 60),(R (R Z1437 u12 12) u60 60)⟩,⟨Z2209,Z5675,Z2209,Z2209⟩,⟨(R u124 Z3035 124),Z6858,(R u124 Z3035 124),(R u124 Z3035 124)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3375,Z7165,(R u65 Z71 65)⟩,⟨Z931,Z4310,Z7774,Z931⟩,⟨Z1756,Z5079,Z1756,Z1756⟩,⟨(R Z2458 u64 64),Z6220,(R Z2458 u64 64),(R Z2458 u64 64)⟩⟩,⟨⟨Z263,Z3649,(R Z7409 u80 80),Z263⟩,⟨(R u24 Z1096 24),Z4588,(R u24 Z1096 24),(R u24 Z1096 24)⟩,⟨Z1936,Z5357,Z1936,Z1936⟩,⟨(R u113 Z2603 113),Z6536,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z386,Z3861,Z7513,Z386⟩,⟨Z1328,Z4794,Z1328,Z1328⟩,⟨(R (R Z2077 u103 103) u120 120),Z5514,(R (R Z2077 u103 103) u120 120),(R (R Z2077 u103 103) u120 120)⟩,⟨(R u56 Z2852 56),(R Z6783 u80 80),(R u56 Z2852 56),(R u56 Z2852 56)⟩⟩,⟨⟨(R u79 Z550 79),(R Z4071 u12 12),(R Z7622 u64 64),(R u79 Z550 79)⟩,⟨(R u124 Z1455 124),(R Z4937 u12 12),(R u124 Z1455 124),(R u124 Z1455 124)⟩,⟨Z2244,Z5797,Z2244,Z2244⟩,⟨(R u124 (R Z3102 u108 108) 124),(R Z6925 u108 108),(R u124 (R Z3102 u108 108) 124),(R u124 (R Z3102 u108 108) 124)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3452,Z7224,(R u65 Z118 65)⟩,⟨Z986,Z4363,(R (R Z7802 u64 64) u108 108),Z986⟩,⟨Z1818,Z5105,Z1818,Z1818⟩,⟨(R u49 Z2505 49),(R Z6300 u80 80),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z286,Z3712,(R Z7442 u80 80),Z286⟩,⟨(R Z1143 u88 88),Z4667,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z1964,Z5410,Z1964,Z1964⟩,⟨Z2664,Z6596,Z2664,Z2664⟩⟩,⟨⟨(R u65 Z446 65),Z3886,(R Z7539 u108 108),(R u65 Z446 65)⟩,⟨Z1355,Z4817,Z1355,Z1355⟩,⟨Z2147,Z5550,Z2147,Z2147⟩,⟨Z2965,Z6808,Z2965,Z2965⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R Z4114 u12 12),Z7703,(R u45 (R u29 Z628 29) 45)⟩,⟨(R (R u93 (R Z1499 u77 77) 93) u95 95),(R Z4959 u12 12),(R (R u93 (R Z1499 u77 77) 93) u95 95),(R (R u93 (R Z1499 u77 77) 93) u95 95)⟩,⟨(R u109 Z2315 109),Z5960,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3207,Z6982,Z3207,Z3207⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u124 (R u96 Z3303 96) 124),(R Z7030 u64 64),(R u65 Z26 65)⟩,⟨(R (R (R u79 (R Z771 u77 77) 79) u80 80) u95 95),Z4168,Z7735,(R (R (R u79 (R Z771 u77 77) 79) u80 80) u95 95)⟩,⟨(R u29 Z1568 29),(R Z4989 u12 12),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u109 Z2356 109),(R Z6076 u108 108),(R u109 Z2356 109),(R u109 Z2356 109)⟩⟩,⟨⟨Z178,Z3531,Z7311,Z178⟩,⟨(R u24 Z1007 24),Z4452,Z7844,(R u24 Z1007 24)⟩,⟨Z1844,Z5152,Z1844,Z1844⟩,⟨(R u49 Z2525 49),Z6380,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z329,Z3759,(R Z7465 u80 80),Z329⟩,⟨(R (R Z1196 u88 88) u95 95),(R Z4736 u12 12),(R (R Z1196 u88 88) u95 95),(R (R Z1196 u88 88) u95 95)⟩,⟨(R u39 Z1998 39),Z5445,(R u39 Z1998 39),(R u39 Z1998 39)⟩,⟨(R Z2781 u120 120),Z6656,(R Z2781 u120 120),(R Z2781 u120 120)⟩⟩,⟨⟨Z500,Z4012,Z7579,Z500⟩,⟨Z1395,Z4862,Z1395,Z1395⟩,⟨Z2187,Z5632,Z2187,Z2187⟩,⟨Z3018,Z6842,Z3018,Z3018⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3337,(R Z7100 u108 108),(R u1 Z43 1)⟩,⟨Z883,Z4274,(R Z7751 u108 108),Z883⟩,⟨Z1712,(R Z5027 u12 12),Z1712,Z1712⟩,⟨(R u45 Z2394 45),Z6164,(R u45 Z2394 45),(R u45 Z2394 45)⟩⟩,⟨⟨(R u1 Z195 1),Z3613,(R Z7379 u108 108),(R u1 Z195 1)⟩,⟨Z1039,Z4512,Z1039,Z1039⟩,⟨(R Z1870 u108 108),Z5321,(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨Z2574,(R Z6448 u64 64),Z2574,Z2574⟩⟩,⟨⟨Z364,Z3829,(R (R Z7488 u64 64) u80 80),Z364⟩,⟨(R u29 Z1266 29),Z4759,(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨(R u56 Z2042 56),Z5480,(R u56 Z2042 56),(R u56 Z2042 56)⟩,⟨(R (R Z2834 u103 103) u120 120),(R Z6712 u64 64),(R (R Z2834 u103 103) u120 120),(R (R Z2834 u103 103) u120 120)⟩⟩,⟨⟨(R (R Z535 u12 12) u15 15),(R Z4050 u12 12),Z7601,(R (R Z535 u12 12) u15 15)⟩,⟨Z1441,(R Z4905 u12 12),Z1441,Z1441⟩,⟨Z2215,Z5700,Z2215,Z2215⟩,⟨(R u124 Z3079 124),(R Z6866 u108 108),(R u124 Z3079 124),(R u124 Z3079 124)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3385,(R Z7200 u80 80),(R u1 Z90 1)⟩,⟨Z936,Z4322,(R Z7778 u108 108),Z936⟩,⟨Z1763,Z5088,Z1763,Z1763⟩,⟨Z2469,(R Z6232 u64 64),Z2469,Z2469⟩⟩,⟨⟨Z269,Z3672,(R (R Z7416 u80 80) u108 108),Z269⟩,⟨(R u24 Z1108 24),Z4600,(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨Z1943,Z5376,Z1943,Z1943⟩,⟨(R u113 Z2613 113),Z6548,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R Z402 u88 88),Z3874,Z7517,(R Z402 u88 88)⟩,⟨Z1341,Z4800,Z1341,Z1341⟩,⟨(R Z2082 u120 120),Z5522,(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨(R (R u56 Z2861 56) u64 64),(R Z6787 u80 80),(R (R u56 Z2861 56) u64 64),(R (R u56 Z2861 56) u64 64)⟩⟩,⟨⟨(R u79 Z557 79),(R Z4084 u12 12),Z7628,(R u79 Z557 79)⟩,⟨(R u124 Z1459 124),(R Z4942 u12 12),(R u124 Z1459 124),(R u124 Z1459 124)⟩,⟨(R (R Z2266 u12 12) u60 60),Z5806,(R (R Z2266 u12 12) u60 60),(R (R Z2266 u12 12) u60 60)⟩,⟨(R u45 (R u29 Z3121 29) 45),(R Z6941 u80 80),(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3469,(R Z7241 u108 108),(R u65 Z128 65)⟩,⟨Z991,Z4368,Z7809,Z991⟩,⟨Z1822,Z5110,Z1822,Z1822⟩,⟨(R u113 Z2509 113),(R Z6316 u80 80),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z290,Z3721,(R Z7447 u80 80),Z290⟩,⟨(R Z1147 u88 88),Z4675,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z1971,Z5421,Z1971,Z1971⟩,⟨(R u49 Z2682 49),(R Z6601 u108 108),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z465,(R Z3975 u12 12),Z7543,Z465⟩,⟨Z1359,Z4824,Z1359,Z1359⟩,⟨Z2156,Z5558,Z2156,Z2156⟩,⟨(R Z2970 u60 60),Z6812,(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨Z682,(R Z4120 u12 12),Z7709,Z682⟩,⟨(R u29 Z1507 29),(R Z4965 u12 12),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u109 Z2320 109),Z5980,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R Z3232 u64 64),Z6992,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3245,Z7004,(R u1 Z9 1)⟩,⟨Z694,Z4136,(R Z7715 u108 108),Z694⟩,⟨(R u96 (R u93 Z1528 93) 96),(R Z4972 u12 12),(R u96 (R u93 Z1528 93) 96),(R u96 (R u93 Z1528 93) 96)⟩,⟨Z2329,(R Z6004 u108 108),Z2329,Z2329⟩⟩,⟨⟨(R Z162 u12 12),Z3489,Z7259,(R Z162 u12 12)⟩,⟨(R u24 Z996 24),Z4404,(R Z7818 u108 108),(R u24 Z996 24)⟩,⟨Z1827,Z5120,Z1827,Z1827⟩,⟨(R u113 Z2514 113),(R Z6332 u80 80),(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z295,Z3729,(R (R Z7452 u64 64) u80 80),Z295⟩,⟨(R u24 Z1154 24),Z4692,(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨Z1976,Z5429,Z1976,Z1976⟩,⟨Z2734,Z6616,Z2734,Z2734⟩⟩,⟨⟨(R Z481 u12 12),Z3986,(R Z7548 u108 108),(R Z481 u12 12)⟩,⟨Z1369,Z4831,Z1369,Z1369⟩,⟨Z2161,Z5576,Z2161,Z2161⟩,⟨(R u124 Z2983 124),Z6829,(R u124 Z2983 124),(R u124 Z2983 124)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3319,(R Z7068 u80 80),(R u65 Z31 65)⟩,⟨Z792,Z4184,(R Z7740 u64 64),Z792⟩,⟨(R u96 (R (R (R Z1656 u80 80) u88 88) u95 95) 96),(R Z4996 u12 12),(R u96 (R (R (R Z1656 u80 80) u88 88) u95 95) 96),(R u96 (R (R (R Z1656 u80 80) u88 88) u95 95) 96)⟩,⟨(R u109 Z2361 109),(R Z6099 u64 64),(R u109 Z2361 109),(R u109 Z2361 109)⟩⟩,⟨⟨Z184,Z3575,Z7328,Z184⟩,⟨Z1019,Z4475,(R Z7850 u64 64),Z1019⟩,⟨Z1851,Z5164,Z1851,Z1851⟩,⟨(R u49 Z2531 49),(R Z6400 u64 64),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R u79 Z343 79),Z3765,(R (R Z7471 u80 80) u108 108),(R u79 Z343 79)⟩,⟨(R u24 Z1204 24),(R Z4742 u12 12),(R u24 Z1204 24),(R u24 Z1204 24)⟩,⟨(R u39 Z2003 39),Z5453,(R u39 Z2003 39),(R u39 Z2003 39)⟩,⟨(R Z2786 u120 120),Z6676,(R Z2786 u120 120),(R Z2786 u120 120)⟩⟩,⟨⟨Z506,Z4027,Z7584,Z506⟩,⟨(R Z1408 u95 95),Z4870,(R Z1408 u95 95),(R Z1408 u95 95)⟩,⟨Z2194,Z5645,Z2194,Z2194⟩,⟨(R Z3024 u60 60),Z6848,(R Z3024 u60 60),(R Z3024 u60 60)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3355,(R Z7138 u108 108),(R u65 Z64 65)⟩,⟨Z906,Z4285,(R Z7762 u64 64),Z906⟩,⟨Z1734,(R Z5042 u12 12),Z1734,Z1734⟩,⟨(R u109 Z2420 109),Z6192,(R u109 Z2420 109),(R u109 Z2420 109)⟩⟩,⟨⟨(R u65 Z232 65),Z3637,(R Z7402 u80 80),(R u65 Z232 65)⟩,⟨(R u93 Z1070 93),Z4566,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u45 (R u39 Z1886 39) 45),Z5333,(R u45 (R u39 Z1886 39) 45),(R u45 (R u39 Z1886 39) 45)⟩,⟨(R u49 Z2579 49),Z6512,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u24 Z369 24),Z3849,Z7495,(R u24 Z369 24)⟩,⟨Z1304,Z4767,Z1304,Z1304⟩,⟨Z2048,Z5497,Z2048,Z2048⟩,⟨(R Z2839 u103 103),(R Z6730 u64 64),(R Z2839 u103 103),(R Z2839 u103 103)⟩⟩,⟨⟨Z541,(R Z4062 u12 12),Z7610,Z541⟩,⟨Z1447,(R Z4911 u12 12),Z1447,Z1447⟩,⟨(R Z2236 u108 108),Z5768,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u124 Z3087 124),Z6875,(R u124 Z3087 124),(R u124 Z3087 124)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3413,Z7207,(R u1 Z101 1)⟩,⟨Z960,Z4346,Z7789,Z960⟩,⟨Z1789,Z5095,Z1789,Z1789⟩,⟨(R (R Z2486 u80 80) u108 108),(R Z6268 u108 108),(R (R Z2486 u80 80) u108 108),(R (R Z2486 u80 80) u108 108)⟩⟩,⟨⟨Z276,Z3682,(R Z7435 u80 80),Z276⟩,⟨Z1128,Z4616,Z1128,Z1128⟩,⟨Z1949,Z5384,Z1949,Z1949⟩,⟨Z2626,(R Z6568 u64 64),Z2626,Z2626⟩⟩,⟨⟨(R u1 Z408 1),Z3879,(R Z7524 u108 108),(R u1 Z408 1)⟩,⟨Z1348,Z4807,Z1348,Z1348⟩,⟨(R u109 Z2121 109),Z5530,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u113 Z2934 113),Z6793,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z605,(R Z4095 u12 12),(R Z7690 u108 108),Z605⟩,⟨(R u29 Z1483 29),(R Z4950 u12 12),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u45 Z2299 45),Z5842,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3158,Z6951,Z3158,Z3158⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z3261 u95 95),(R Z7015 u64 64),(R u65 Z19 65)⟩,⟨Z715,Z4151,Z7725,Z715⟩,⟨(R u93 Z1532 93),(R Z4978 u12 12),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u45 Z2333 45),Z6020,(R u45 Z2333 45),(R u45 Z2333 45)⟩⟩,⟨⟨(R Z166 u12 12),Z3496,(R Z7272 u108 108),(R Z166 u12 12)⟩,⟨(R u24 Z1000 24),Z4424,(R Z7823 u108 108),(R u24 Z1000 24)⟩,⟨Z1831,Z5129,Z1831,Z1831⟩,⟨(R u113 Z2518 113),(R Z6344 u80 80),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z299,Z3735,(R Z7458 u80 80),Z299⟩,⟨Z1160,Z4707,Z1160,Z1160⟩,⟨(R u39 Z1984 39),Z5434,(R u39 Z1984 39),(R u39 Z1984 39)⟩,⟨(R u56 Z2748 56),(R Z6632 u108 108),(R u56 Z2748 56),(R u56 Z2748 56)⟩⟩,⟨⟨Z488,Z3996,Z7553,Z488⟩,⟨Z1380,Z4840,Z1380,Z1380⟩,⟨Z2179,Z5589,Z2179,Z2179⟩,⟨(R u124 Z2988 124),Z6834,(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3325,Z7086,(R u1 Z36 1)⟩,⟨(R (R Z803 u12 12) u32 32),Z4256,Z7744,(R (R Z803 u12 12) u32 32)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5015 u12 12),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u109 Z2365 109),Z6120,(R u109 Z2365 109),(R u109 Z2365 109)⟩⟩,⟨⟨Z188,Z3586,Z7349,Z188⟩,⟨Z1029,Z4488,Z1029,Z1029⟩,⟨Z1860,Z5178,Z1860,Z1860⟩,⟨(R u113 Z2552 113),Z6420,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R u24 Z356 24),Z3793,(R Z7479 u80 80),(R u24 Z356 24)⟩,⟨(R u24 Z1213 24),(R Z4749 u12 12),(R u24 Z1213 24),(R u24 Z1213 24)⟩,⟨(R u39 Z2034 39),Z5468,(R u39 Z2034 39),(R u39 Z2034 39)⟩,⟨(R u56 (R u39 Z2795 39) 56),Z6684,(R u56 (R u39 Z2795 39) 56),(R u56 (R u39 Z2795 39) 56)⟩⟩,⟨⟨Z510,Z4041,Z7589,Z510⟩,⟨Z1413,Z4888,Z1413,Z1413⟩,⟨Z2203,Z5667,Z2203,Z2203⟩,⟨(R u124 Z3031 124),Z6853,(R u124 Z3031 124),(R u124 Z3031 124)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3370,(R Z7152 u108 108),(R u65 Z68 65)⟩,⟨Z925,Z4296,Z7771,Z925⟩,⟨Z1749,(R Z5050 u12 12),Z1749,Z1749⟩,⟨Z2442,(R Z6208 u108 108),Z2442,Z2442⟩⟩,⟨⟨Z249,Z3644,(R Z7406 u80 80),Z249⟩,⟨(R u93 Z1083 93),Z4583,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R Z1920 u103 103),Z5345,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R u49 Z2590 49),Z6528,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R u24 Z373 24),Z3855,Z7499,(R u24 Z373 24)⟩,⟨Z1322,Z4789,Z1322,Z1322⟩,⟨Z2069,Z5508,Z2069,Z2069⟩,⟨(R u56 Z2846 56),(R Z6779 u80 80),(R u56 Z2846 56),(R u56 Z2846 56)⟩⟩,⟨⟨(R u79 Z545 79),(R Z4067 u12 12),(R Z7615 u108 108),(R u79 Z545 79)⟩,⟨(R u96 Z1451 96),(R Z4916 u12 12),(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R Z2240 u108 108),Z5778,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u124 Z3096 124),Z6887,(R u124 Z3096 124),(R u124 Z3096 124)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3427,(R Z7214 u64 64),(R u65 Z115 65)⟩,⟨Z983,Z4351,(R Z7799 u108 108),Z983⟩,⟨(R Z1814 u103 103),Z5101,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u49 Z2493 49),Z6288,(R u49 Z2493 49),(R u49 Z2493 49)⟩⟩,⟨⟨Z283,Z3707,(R Z7439 u80 80),Z283⟩,⟨Z1140,Z4652,Z1140,Z1140⟩,⟨Z1961,Z5397,Z1961,Z1961⟩,⟨(R Z2652 u60 60),Z6584,(R Z2652 u60 60),(R Z2652 u60 60)⟩⟩,⟨⟨(R u65 Z434 65),Z3883,Z7533,(R u65 Z434 65)⟩,⟨Z1352,Z4813,Z1352,Z1352⟩,⟨Z2138,Z5545,Z2138,Z2138⟩,⟨Z2953,Z6803,Z2953,Z2953⟩⟩,⟨⟨(R Z615 u108 108),(R Z4102 u12 12),Z7700,(R Z615 u108 108)⟩,⟨(R u93 Z1493 93),(R Z4954 u12 12),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 Z2312 45),Z5890,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3183,(R Z6964 u108 108),Z3183,Z3183⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u124 Z3296 124),(R Z7020 u108 108),(R u65 Z23 65)⟩,⟨(R (R Z721 u77 77) u80 80),Z4163,Z7730,(R (R Z721 u77 77) u80 80)⟩,⟨(R u93 Z1536 93),(R Z4984 u12 12),(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u45 Z2337 45),Z6052,(R u45 Z2337 45),(R u45 Z2337 45)⟩⟩,⟨⟨Z174,Z3503,(R Z7293 u80 80),Z174⟩,⟨Z1004,Z4447,(R Z7828 u108 108),Z1004⟩,⟨Z1835,Z5136,Z1835,Z1835⟩,⟨Z2522,Z6368,Z2522,Z2522⟩⟩,⟨⟨(R u39 Z316 39),Z3741,(R Z7462 u80 80),(R u39 Z316 39)⟩,⟨Z1190,Z4732,Z1190,Z1190⟩,⟨(R u39 Z1994 39),Z5441,(R u39 Z1994 39),(R u39 Z1994 39)⟩,⟨Z2768,(R Z6648 u108 108),Z2768,Z2768⟩⟩,⟨⟨Z496,Z4003,(R Z7560 u64 64),Z496⟩,⟨Z1388,Z4847,Z1388,Z1388⟩,⟨(R Z2184 u108 108),Z5618,(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨Z3012,Z6839,Z3012,Z3012⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3331,Z7091,(R u1 Z40 1)⟩,⟨(R u113 (R u65 Z872 65) 113),Z4261,(R Z7748 u108 108),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5022 u12 12),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u45 (R u39 Z2384 39) 45),(R Z6144 u108 108),(R u45 (R u39 Z2384 39) 45),(R u45 (R u39 Z2384 39) 45)⟩⟩,⟨⟨Z192,Z3594,Z7364,Z192⟩,⟨(R Z1036 u88 88),Z4506,(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨Z1867,Z5186,Z1867,Z1867⟩,⟨(R u113 Z2556 113),Z6436,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R u24 Z361 24),Z3800,(R Z7484 u80 80),(R u24 Z361 24)⟩,⟨(R (R u24 Z1222 24) u32 32),Z4755,(R (R u24 Z1222 24) u32 32),(R (R u24 Z1222 24) u32 32)⟩,⟨(R u56 (R u39 Z2038 39) 56),Z5475,(R u56 (R u39 Z2038 39) 56),(R u56 (R u39 Z2038 39) 56)⟩,⟨(R u39 Z2807 39),(R Z6700 u64 64),(R u39 Z2807 39),(R u39 Z2807 39)⟩⟩,⟨⟨Z532,Z4046,(R Z7598 u108 108),Z532⟩,⟨(R (R (R Z1438 u12 12) u32 32) u60 60),Z4896,(R (R (R Z1438 u12 12) u32 32) u60 60),(R (R (R Z1438 u12 12) u32 32) u60 60)⟩,⟨Z2210,Z5687,Z2210,Z2210⟩,⟨Z3038,Z6860,Z3038,Z3038⟩⟩⟩,⟨⟨⟨Z87,Z3376,(R Z7192 u80 80),Z87⟩,⟨Z932,Z4312,(R Z7775 u64 64),Z932⟩,⟨Z1760,Z5081,Z1760,Z1760⟩,⟨(R Z2459 u64 64),Z6224,(R Z2459 u64 64),(R Z2459 u64 64)⟩⟩,⟨⟨Z264,Z3651,(R (R Z7410 u64 64) u80 80),Z264⟩,⟨(R u24 Z1098 24),Z4595,(R u24 Z1098 24),(R u24 Z1098 24)⟩,⟨Z1937,Z5358,Z1937,Z1937⟩,⟨(R u113 Z2604 113),Z6540,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z392,Z3866,Z7514,Z392⟩,⟨Z1330,Z4797,Z1330,Z1330⟩,⟨(R (R Z2079 u103 103) u120 120),Z5515,(R (R Z2079 u103 103) u120 120),(R (R Z2079 u103 103) u120 120)⟩,⟨(R u56 (R u24 Z2853 24) 56),(R Z6784 u80 80),(R u56 (R u24 Z2853 24) 56),(R u56 (R u24 Z2853 24) 56)⟩⟩,⟨⟨(R u79 Z551 79),(R Z4072 u12 12),Z7624,(R u79 Z551 79)⟩,⟨(R u96 Z1456 96),(R Z4938 u12 12),(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨Z2247,Z5800,Z2247,Z2247⟩,⟨(R u124 (R Z3104 u108 108) 124),(R Z6932 u80 80),(R u124 (R Z3104 u108 108) 124),(R u124 (R Z3104 u108 108) 124)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3455,Z7225,(R u65 Z125 65)⟩,⟨Z988,Z4364,Z7803,Z988⟩,⟨Z1819,Z5106,Z1819,Z1819⟩,⟨(R u113 Z2506 113),(R Z6309 u80 80),(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z287,Z3716,(R Z7444 u80 80),Z287⟩,⟨(R Z1144 u88 88),Z4668,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z1966,Z5411,Z1966,Z1966⟩,⟨(R u124 Z2669 124),(R Z6597 u64 64),(R u124 Z2669 124),(R u124 Z2669 124)⟩⟩,⟨⟨(R u65 Z447 65),Z3902,Z7540,(R u65 Z447 65)⟩,⟨Z1356,Z4819,Z1356,Z1356⟩,⟨Z2150,Z5552,Z2150,Z2150⟩,⟨Z2966,Z6809,Z2966,Z2966⟩⟩,⟨⟨(R u45 (R u29 Z637 29) 45),(R Z4115 u12 12),(R Z7705 u108 108),(R u45 (R u29 Z637 29) 45)⟩,⟨Z1500,(R Z4960 u12 12),Z1500,Z1500⟩,⟨(R u109 Z2316 109),Z5964,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3208,Z6983,Z3208,Z3208⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R u96 Z3306 96),Z7032,(R u65 Z27 65)⟩,⟨(R (R u79 (R Z772 u77 77) 79) u80 80),Z4171,Z7736,(R (R u79 (R Z772 u77 77) 79) u80 80)⟩,⟨(R u96 Z1645 96),(R Z4990 u12 12),(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u109 Z2357 109),Z6080,(R u109 Z2357 109),(R u109 Z2357 109)⟩⟩,⟨⟨Z179,Z3546,Z7312,Z179⟩,⟨(R u24 Z1008 24),Z4462,(R Z7845 u64 64),(R u24 Z1008 24)⟩,⟨Z1845,Z5158,Z1845,Z1845⟩,⟨(R u49 Z2526 49),Z6384,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R u79 Z331 79),Z3760,(R Z7466 u80 80),(R u79 Z331 79)⟩,⟨(R (R Z1198 u88 88) u95 95),(R Z4737 u12 12),(R (R Z1198 u88 88) u95 95),(R (R Z1198 u88 88) u95 95)⟩,⟨(R u39 Z1999 39),Z5447,(R u39 Z1999 39),(R u39 Z1999 39)⟩,⟨(R Z2782 u120 120),Z6660,(R Z2782 u120 120),(R Z2782 u120 120)⟩⟩,⟨⟨Z501,Z4015,Z7580,Z501⟩,⟨Z1396,Z4863,Z1396,Z1396⟩,⟨(R Z2188 u108 108),Z5636,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨(R Z3020 u60 60),Z6843,(R Z3020 u60 60),(R Z3020 u60 60)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3341,Z7120,(R u1 Z44 1)⟩,⟨Z894,Z4275,(R Z7752 u108 108),Z894⟩,⟨Z1723,(R Z5028 u12 12),Z1723,Z1723⟩,⟨(R u45 (R u39 Z2396 39) 45),(R Z6168 u64 64),(R u45 (R u39 Z2396 39) 45),(R u45 (R u39 Z2396 39) 45)⟩⟩,⟨⟨Z218,Z3620,Z7390,Z218⟩,⟨(R Z1040 u88 88),Z4555,(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨Z1871,Z5322,Z1871,Z1871⟩,⟨Z2575,Z6496,Z2575,Z2575⟩⟩,⟨⟨(R u24 Z365 24),Z3830,Z7490,(R u24 Z365 24)⟩,⟨(R u93 Z1281 93),Z4761,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u56 Z2044 56),Z5488,(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨(R Z2835 u120 120),(R Z6716 u80 80),(R Z2835 u120 120),(R Z2835 u120 120)⟩⟩,⟨⟨(R Z536 u12 12),(R Z4051 u12 12),Z7602,(R Z536 u12 12)⟩,⟨Z1442,(R Z4906 u12 12),Z1442,Z1442⟩,⟨Z2229,Z5701,Z2229,Z2229⟩,⟨(R u124 Z3080 124),(R Z6867 u108 108),(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3405,(R (R Z7201 u64 64) u80 80),(R u1 Z91 1)⟩,⟨Z941,Z4332,(R Z7779 u108 108),Z941⟩,⟨Z1765,Z5089,Z1765,Z1765⟩,⟨Z2475,Z6244,Z2475,Z2475⟩⟩,⟨⟨Z270,Z3674,(R Z7417 u80 80),Z270⟩,⟨(R u24 Z1111 24),Z4602,(R u24 Z1111 24),(R u24 Z1111 24)⟩,⟨Z1945,Z5377,Z1945,Z1945⟩,⟨(R u113 Z2614 113),Z6552,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R (R Z403 u80 80) u88 88),Z3875,Z7519,(R (R Z403 u80 80) u88 88)⟩,⟨Z1342,Z4801,Z1342,Z1342⟩,⟨(R u45 Z2084 45),Z5523,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u49 Z2895 49),(R Z6788 u80 80),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z562,(R Z4086 u12 12),(R Z7629 u64 64),Z562⟩,⟨(R u29 Z1468 29),(R Z4943 u12 12),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R (R Z2267 u12 12) u60 60),Z5809,(R (R Z2267 u12 12) u60 60),(R (R Z2267 u12 12) u60 60)⟩,⟨(R u109 (R u93 Z3141 93) 109),(R Z6944 u80 80),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3470,Z7243,(R u65 Z129 65)⟩,⟨Z992,Z4384,Z7810,Z992⟩,⟨Z1823,Z5113,Z1823,Z1823⟩,⟨(R u113 Z2510 113),(R Z6317 u80 80),(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z291,Z3722,(R Z7448 u80 80),Z291⟩,⟨Z1148,Z4676,Z1148,Z1148⟩,⟨Z1972,Z5422,Z1972,Z1972⟩,⟨(R u113 Z2708 113),(R Z6604 u108 108),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z466,(R Z3976 u12 12),Z7544,Z466⟩,⟨Z1360,Z4825,Z1360,Z1360⟩,⟨Z2157,Z5566,Z2157,Z2157⟩,⟨(R Z2972 u60 60),Z6813,(R Z2972 u60 60),(R Z2972 u60 60)⟩⟩,⟨⟨Z685,Z4126,Z7710,Z685⟩,⟨(R u29 Z1508 29),(R Z4966 u12 12),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u109 Z2322 109),Z5988,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R Z3234 u64 64),(R Z6994 u108 108),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p41305 ok41305)
