import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H1_R1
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
private def s27273 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3219847) (lf 57349) (lf 57349)) (node (lf 990895282651873428) (lf 7379400274593406222360) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 1581245) (lf 85221680873486) (lf 1581245) (lf 1581245)) (lf 5973385241)) (node (node (lf 1122313) (lf 3162419) (lf 1122313) (lf 1122313)) (node (lf 22542605918217) (lf 7084333436405832597532) (lf 22542605918217) (lf 22542605918217)) (node (lf 15503909063) (lf 6789041407241773760524) (lf 15503909063) (lf 15503909063)) (lf 8523603999)) (node (node (lf 5435924489) (lf 3514795) (lf 5435924489) (lf 5435924489)) (node (lf 1581229) (lf 1008901980485435432) (lf 1581229) (lf 1581229)) (node (lf 100344827939107644646129676) (lf 828743699054985236) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (lf 7986864231)) (node (node (lf 118208171532435) (lf 105564055535656) (lf 118208171532435) (lf 118208171532435)) (node (lf 105015642742935) (lf 1008901982499110958) (lf 105015642742935) (lf 105015642742935)) (node (lf 102762974708232082422267924) (lf 6789149506826970382372) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (lf 7852679219))) (node (node (node (lf 1597579) (lf 3440913) (lf 1597579) (lf 1597579)) (node (lf 18144022470681) (lf 6641611576436974796824) (lf 18144022470681) (lf 18144022470681)) (node (lf 8523341871) (lf 1108015261108060268) (lf 8523341871) (lf 8523341871)) (lf 1008925627905638600)) (node (node (lf 109961364447364) (lf 3522875) (lf 109961364447364) (lf 109961364447364)) (node (lf 11611234443) (lf 900805695837372444) (lf 11611234443) (lf 11611234443)) (node (lf 44535120437257) (lf 6125057699778824273932) (lf 44535120437257) (lf 44535120437257)) (lf 123710025179345)) (node (node (lf 46731190509587) (lf 3285391) (lf 46731190509587) (lf 46731190509587)) (node (lf 64324987412517) (lf 112158642372648) (lf 64324987412517) (lf 64324987412517)) (node (lf 8707854109071898083468) (lf 972859988789952534) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 1908841)) (node (node (lf 31338296188951) (lf 94566456254508) (lf 31338296188951) (lf 31338296188951)) (node (lf 3825655849) (lf 1008905281033994292) (lf 3825655849) (lf 3825655849)) (node (lf 134704470204565) (lf 7674737337554715590692) (lf 134704470204565) (lf 134704470204565)) (lf 8523800631))) (node (node (node (lf 10000343173) (lf 3391773) (lf 10000343173) (lf 10000343173)) (node (lf 6510092321) (lf 864774699795087384) (lf 6510092321) (lf 6510092321)) (node (lf 614467) (lf 747672307484590088) (lf 614467) (lf 614467)) (lf 1827037)) (node (node (lf 3020136461) (lf 3260743) (lf 3020136461) (lf 3020136461)) (node (lf 11611234445) (lf 774706005782396958) (lf 11611234445) (lf 11611234445)) (node (lf 128107668906183) (lf 666610812324053006) (lf 128107668906183) (lf 128107668906183)) (lf 1990887)) (node (node (lf 117108525703317) (lf 963877532842246168) (lf 117108525703317) (lf 117108525703317)) (node (lf 103916265447573) (lf 7822320301741961707564) (lf 103916265447573) (lf 103916265447573)) (node (lf 53331750395977) (lf 1062939679260966944) (lf 53331750395977) (lf 53331750395977)) (lf 13429720636300764741676)) (node (node (lf 101715094462613) (lf 107214598553654) (lf 101715094462613) (lf 101715094462613)) (node (lf 105565532897460) (lf 900825487046672448) (lf 105565532897460) (lf 105565532897460)) (node (lf 135804250415315) (lf 7674737338654227218470) (lf 135804250415315) (lf 135804250415315)) (lf 974905))) (node (node (node (lf 2617368583) (lf 3162407) (lf 2617368583) (lf 2617368583)) (node (lf 1026915284114751620) (lf 6641539521041959993372) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 112713432342661) (lf 7305793433487435923464) (lf 112713432342661) (lf 112713432342661)) (lf 15101305045)) (node (node (lf 1171471) (lf 3408215) (lf 1171471) (lf 1171471)) (node (lf 11142112669538808283150) (lf 7822320294045380313118) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 8560262142083443769480) (lf 7305649321597894688782) (lf 8560262142083443769480) (lf 8560262142083443769480)) (lf 6778560549)) (node (node (lf 47832447000599) (lf 918841536836894748) (lf 47832447000599) (lf 47832447000599)) (node (lf 65424633159703) (lf 7896026214343152943150) (lf 65424633159703) (lf 65424633159703)) (node (lf 7718215763) (lf 936856480001851424) (lf 7718215763) (lf 7718215763)) (lf 69826438291503)) (node (node (lf 221195) (lf 112158642372643) (lf 221195) (lf 221195)) (node (lf 1564861) (lf 963880279876485192) (lf 1564861) (lf 1564861)) (node (lf 9076798002144061472918) (lf 9076861041537218084932) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 16443613405)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3326211) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 18144022421519) (lf 7379409281792660979736) (lf 18144022421519) (lf 18144022421519)) (node (lf 12684992669) (lf 107756703186971) (lf 12684992669) (lf 12684992669)) (lf 5973286937)) (node (node (lf 2751537157) (lf 3473717) (lf 2751537157) (lf 2751537157)) (node (lf 57727112241161) (lf 7379508363183486566428) (lf 57727112241161) (lf 57727112241161)) (node (lf 44535120453701) (lf 738667307118886924) (lf 44535120453701) (lf 44535120453701)) (lf 1827031)) (node (node (lf 1225023081257484300) (lf 3309923) (lf 1225023081257484300) (lf 1225023081257484300)) (node (lf 3557187603) (lf 900819985864507432) (lf 3557187603) (lf 3557187603)) (node (lf 112713566560397) (lf 7231862348601457147924) (lf 112713566560397) (lf 112713566560397)) (lf 7986798631)) (node (node (lf 118209782210711) (lf 123156241842216) (lf 118209782210711) (lf 118209782210711)) (node (lf 9076653869361651925142) (lf 7379562419573154644020) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 119311307530389) (lf 8560036937906308562980) (lf 119311307530389) (lf 119311307530389)) (lf 16443662515))) (node (node (node (lf 1089541) (lf 3195157) (lf 1089541) (lf 1089541)) (node (lf 2214846489) (lf 6715425574329711493144) (lf 2214846489) (lf 2214846489)) (node (lf 12953575583) (lf 6051162634893771505672) (lf 12953575583) (lf 12953575583)) (lf 1008925627905540248)) (node (node (lf 9597722763) (lf 3440961) (lf 9597722763) (lf 9597722763)) (node (lf 8633859947400709554314) (lf 8265096193911231774748) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 57730333810761) (lf 9076536751577721241612) (lf 57730333810761) (lf 57730333810761)) (lf 123709958062288)) (node (node (lf 46732801187861) (lf 3539315) (lf 46732801187861) (lf 46732801187861)) (node (lf 64324987297813) (lf 8264925065921484406828) (lf 64324987297813) (lf 64324987297813)) (node (lf 14966988943) (lf 7674584207470803320854) (lf 14966988943) (lf 14966988943)) (lf 13282128667113555558440)) (node (node (lf 18143619751945) (lf 1008901980485607470) (lf 18143619751945) (lf 18143619751945)) (node (lf 4362543157) (lf 7896107283534492270646) (lf 4362543157) (lf 4362543157)) (node (lf 9003002017000365523092) (lf 8707800041680603316260) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 135805928259798))) (node (node (node (lf 11074117765) (lf 3522845) (lf 11074117765) (lf 11074117765)) (node (lf 1351843) (lf 900803496814116888) (lf 1351843) (lf 1351843)) (node (lf 1663171) (lf 1107960283042938888) (lf 1663171) (lf 1663171)) (lf 1827027)) (node (node (lf 95118293049483) (lf 3375437) (lf 95118293049483) (lf 95118293049483)) (node (lf 11611185293) (lf 7379508364282998194206) (lf 11611185293) (lf 11611185293)) (node (lf 128107132035269) (lf 9076473702282449567758) (lf 128107132035269) (lf 128107132035269)) (lf 1990851)) (node (node (lf 99516339626117) (lf 107212585287704) (lf 99516339626117) (lf 99516339626117)) (node (lf 134702591025301) (lf 8265060173910305767468) (lf 134702591025301) (lf 134702591025301)) (node (lf 1513262256791060552) (lf 891803990382395424) (lf 1513262256791060552) (lf 1513262256791060552)) (lf 15906726093)) (node (node (lf 119309428007063) (lf 1008911876090257472) (lf 119309428007063) (lf 119309428007063)) (node (lf 105565532881048) (lf 8265096213702441074752) (lf 105565532881048) (lf 105565532881048)) (node (lf 122610110881943) (lf 9076861025044543668262) (lf 122610110881943) (lf 122610110881943)) (lf 958553))) (node (node (node (lf 4765048839) (lf 3326247) (lf 4765048839) (lf 4765048839)) (node (lf 30239724216359) (lf 7895918118056491204636) (lf 30239724216359) (lf 30239724216359)) (node (lf 8412634141899923931268) (lf 7674737322161552801800) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 14832804045)) (node (node (lf 96217938911367) (lf 3178841) (lf 96217938911367) (lf 96217938911367)) (node (lf 11745452175) (lf 8265060166213724373022) (lf 11745452175) (lf 11745452175)) (node (lf 1679563) (lf 8707601871202370748430) (lf 1679563) (lf 1679563)) (lf 15638241445)) (node (node (lf 84023517438318590189256710) (lf 85770363232284) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 93696104703966975552176150) (lf 7527136368864564609070) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 14295916691) (lf 972886377069330464) (lf 14295916691) (lf 14295916691)) (lf 1958119)) (node (node (lf 1269899) (lf 963886881576763476) (lf 1269899) (lf 1269899)) (node (lf 1564843) (lf 963882478899740748) (lf 1564843) (lf 1564843)) (node (lf 48934106603593) (lf 9076861042636729712710) (lf 48934106603593) (lf 48934106603593)) (lf 16376365244)))) (node (node (node (node (lf 1335429) (lf 3514795) (lf 1335429) (lf 1335429)) (node (lf 86441664369572064459407374) (lf 900803493189976088) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 4362592311) (lf 118753161642011) (lf 4362592311) (lf 4362592311)) (lf 119311441764505)) (node (node (lf 79791760605869319544422404) (lf 3408183) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 57728185999369) (lf 8264961085922410414108) (lf 57728185999369) (lf 57728185999369)) (node (lf 48933703852103) (lf 891789696731185164) (lf 48933703852103) (lf 48933703852103)) (lf 6510338129)) (node (node (lf 1543675923) (lf 3309929) (lf 1543675923) (lf 1543675923)) (node (lf 12148170899) (lf 900825483422728232) (lf 12148170899) (lf 12148170899)) (node (lf 130306155323533) (lf 7969822183543728963604) (lf 130306155323533) (lf 130306155323533)) (lf 15638257863)) (node (node (lf 7896026202252887867526) (lf 13087260712) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 35737953558581) (lf 7822320306140008218676) (lf 35737953558581) (lf 35737953558581)) (node (lf 134705007239381) (lf 7969822192339821985828) (lf 134705007239381) (lf 134705007239381)) (lf 16443662549))) (node (node (node (lf 4630585349) (lf 3211543) (lf 4630585349) (lf 4630585349)) (node (lf 6509830175) (lf 8264952076524132401176) (lf 6509830175) (lf 6509830175)) (node (lf 864796144030826654) (lf 7674476113383164837896) (lf 864796144030826654) (lf 864796144030826654)) (lf 761931)) (node (node (lf 13624270987) (lf 3195205) (lf 13624270987) (lf 13624270987)) (node (lf 59927477723173) (lf 900806791724859422) (lf 59927477723173) (lf 59927477723173)) (node (lf 99135754527527676485877768) (lf 7674674273965792755724) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (lf 827459)) (node (node (lf 83418980840616371656237060) (lf 3449251) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 93091568007182266614972436) (lf 810742499382820908) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 16040648847) (lf 9076861016248450646038) (lf 16040648847) (lf 16040648847)) (lf 7449976939)) (node (node (lf 31338296188937) (lf 954862082686738484) (lf 31338296188937) (lf 31338296188937)) (node (lf 4362543145) (lf 8265060179407863906358) (lf 4362543145) (lf 4362543145)) (node (lf 48934106488855) (lf 8560262117887677497380) (lf 48934106488855) (lf 48934106488855)) (lf 135805122822326))) (node (node (node (lf 13221798021) (lf 3473695) (lf 13221798021) (lf 13221798021)) (node (lf 1351717) (lf 8265096191712208519192) (lf 1351717) (lf 1351717)) (node (lf 46734412128261) (lf 7969732104954111623176) (lf 46734412128261) (lf 46734412128261)) (lf 999920077649821850)) (node (node (lf 112710479093893) (lf 3490125) (lf 112710479093893) (lf 112710479093893)) (node (lf 103915460010125) (lf 7379517371482252951582) (lf 103915460010125) (lf 103915460010125)) (node (lf 128106595131529) (lf 891790796242812942) (lf 128106595131529) (lf 128106595131529)) (lf 7852597349)) (node (node (lf 7822122132367603810436) (lf 107212853018652) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 9002857885867424759972) (lf 8265105209906579554348) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 15101206729) (lf 882806686598234144) (lf 15101206729) (lf 15101206729)) (lf 15906676941)) (node (node (lf 119309428007049) (lf 954873085252239432) (lf 119309428007049) (lf 119309428007049)) (node (lf 1007677) (lf 1008911878103760960) (lf 1007677) (lf 1007677)) (node (lf 135804116164807) (lf 7969885260326791331908) (lf 135804116164807) (lf 135804116164807)) (lf 7852466233))) (node (node (node (lf 13355786375) (lf 3375405) (lf 13355786375) (lf 13355786375)) (node (lf 88859811120682653817520134) (lf 1008892084880736284) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 12027664485213765386246) (lf 8560226073697495678984) (lf 12027664485213765386246) (lf 12027664485213765386246)) (lf 14832738461)) (node (node (lf 783713206178758790) (lf 3440987) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 12819226767) (lf 954849990877544478) (lf 12819226767) (lf 12819226767)) (node (lf 1679437) (lf 7969822180245194080270) (lf 1679437) (lf 1679437)) (lf 16443547845)) (node (node (lf 100615582834835) (lf 918823944785068062) (lf 100615582834835) (lf 100615582834835)) (node (lf 135802102669491) (lf 7896107279136445759534) (lf 135802102669491) (lf 135802102669491)) (node (lf 1744981) (lf 1062963868517138464) (lf 1744981) (lf 1744981)) (lf 1958121)) (node (node (lf 85837127537679366701088780) (lf 1008923970718318659) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 4362575917) (lf 1008923972731666518) (lf 4362575917) (lf 4362575917)) (node (lf 6510288983) (lf 9076861061328427384936) (lf 6510288983) (lf 6510288983)) (lf 115457101795695841518534718)))) (node (node (node (node (lf 1335431) (lf 3293449) (lf 1335431) (lf 1335431)) (node (lf 999886538786652302) (lf 7379472332187444281368) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 4228309039) (lf 135248185573408) (lf 4228309039) (lf 4228309039)) (lf 123709622493385)) (node (node (lf 900803497552822404) (lf 3359035) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 10920940896786378424328) (lf 864776898818342940) (lf 10920940896786378424328) (lf 10920940896786378424328)) (node (lf 48933166964745) (lf 1062926485121400844) (lf 48933166964745) (lf 48933166964745)) (lf 53332287299617)) (node (node (lf 12013723795) (lf 3309933) (lf 12013723795) (lf 12013723795)) (node (lf 8929043885775664726162) (lf 963880277192015912) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 8117504253868195217548) (lf 747680004065984534) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 16040911015)) (node (node (lf 13745439023113) (lf 954870334929666092) (lf 13745439023113) (lf 13745439023113)) (node (lf 35737953558569) (lf 8265060178308352278580) (lf 35737953558569) (lf 35737953558569)) (node (lf 134704738771093) (lf 7305793448880598712356) (lf 134704738771093) (lf 134704738771093)) (lf 16443416757))) (node (node (node (lf 2483200005) (lf 3408153) (lf 2483200005) (lf 2483200005)) (node (lf 4362346525) (lf 8264961083723387158552) (lf 4362346525) (lf 4362346525)) (node (lf 12953559225) (lf 639585916024897544) (lf 12953559225) (lf 12953559225)) (lf 1007711)) (node (node (lf 5167489035) (lf 3342661) (lf 5167489035) (lf 5167489035)) (node (lf 11068532857727317475340) (lf 7379472335485979164702) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 110514274869385) (lf 7674728317161321299980) (lf 110514274869385) (lf 110514274869385)) (lf 1990885)) (node (node (lf 99516339626131) (lf 3359103) (lf 99516339626131) (lf 99516339626131)) (node (lf 101716973740181) (lf 7379562415175108132908) (lf 101716973740181) (lf 101716973740181)) (node (lf 1071978771065159822) (lf 891802890870751264) (lf 1071978771065159822) (lf 1071978771065159822)) (lf 1941613)) (node (node (lf 84628054252200188107210772) (lf 864791188510081078) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 101717107974297) (lf 1008906380545622070) (lf 101717107974297) (lf 101717107974297)) (node (lf 103366625961301253300994070) (lf 9076843009546522525732) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (lf 7986913369))) (node (node (node (lf 1543577607) (lf 3227941) (lf 1543577607) (lf 1543577607)) (node (lf 88255274414894044026257412) (lf 1008889887871205400) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 97926681115941660810297348) (lf 8560036922513145774088) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 6510321693)) (node (node (lf 918820095354028164) (lf 3424597) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 61026049810471) (lf 7379562407478526738462) (lf 61026049810471) (lf 61026049810471)) (node (lf 8560262142083443769540) (lf 1107963581577822222) (lf 8560262142083443769540) (lf 8560262142083443769540)) (lf 7315693637)) (node (node (lf 7822230220957885309060) (lf 819740898585133084) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 31339772796967) (lf 7379508373079091216430) (lf 31339772796967) (lf 31339772796967)) (node (lf 15101206733) (lf 1044936275599491104) (lf 15101206733) (lf 15101206733)) (lf 15906676909)) (node (node (lf 972878684850667656) (lf 954875276826345539) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 417835) (lf 918844283602698312) (lf 417835) (lf 417835)) (node (lf 9076798002144061571270) (lf 8560226106682844512324) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 7047159865))) (node (node (node (lf 11208417415) (lf 3506477) (lf 11208417415) (lf 11208417415)) (node (lf 1035923583015338118) (lf 7379472334386467536924) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 14430052551) (lf 9076842994153359736840) (lf 14430052551) (lf 14430052551)) (lf 8523620447)) (node (node (lf 2214715401) (lf 3375457) (lf 2214715401) (lf 2214715401)) (node (lf 8781505959233624260750) (lf 1008900880973791272) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 59928551661581) (lf 9076770939857856561166) (lf 59928551661581) (lf 59928551661581)) (lf 7449944167)) (node (node (lf 118208171548823) (lf 1008913529518686238) (lf 118208171548823) (lf 118208171548823)) (node (lf 101717107859607) (lf 8265096203806836424750) (lf 101717107859607) (lf 101717107859607)) (node (lf 64327135043605) (lf 1108013059601661984) (lf 64327135043605) (lf 64327135043605)) (lf 1908945)) (node (node (lf 103914386137229) (lf 123153758814275) (lf 103914386137229) (lf 103914386137229)) (node (lf 4094009373) (lf 85221546655756) (lf 4094009373) (lf 4094009373)) (lf 53332287332425) (lf 794689))))) (node (node (node (node (node (lf 155653) (lf 3260675) (lf 155653) (lf 155653)) (node (lf 990895282651873420) (lf 8264843990133075312664) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 12685058221) (lf 91269867290656) (lf 12685058221) (lf 12685058221)) (lf 6510288969)) (node (node (lf 1677795335) (lf 3375413) (lf 1677795335) (lf 1677795335)) (node (lf 57727112241189) (lf 7822203199355556839452) (lf 57727112241189) (lf 57727112241189)) (node (lf 14430036103) (lf 7674485122781442850828) (lf 14430036103) (lf 14430036103)) (lf 15101321431)) (node (node (lf 5436088333) (lf 3162467) (lf 5436088333) (lf 5436088333)) (node (lf 12886327468) (lf 95665967710248) (lf 12886327468) (lf 12886327468)) (node (lf 100344827939109294114897932) (lf 936830091722489876) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (lf 7449927751)) (node (node (lf 118209782145171) (lf 109962102112296) (lf 118209782145171) (lf 118209782145171)) (node (lf 135801968320663) (lf 7084369478396991160372) (lf 135801968320663) (lf 135801968320663)) (node (lf 102762974726246480931749908) (lf 7231871364596804927524) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (lf 111830139851395719213236274))) (node (node (node (lf 1335443) (lf 3457297) (lf 1335443) (lf 1335443)) (node (lf 2214846493) (lf 7084333434206809341976) (lf 2214846493) (lf 2214846493)) (node (lf 8523341855) (lf 5239505895649074839560) (lf 8523341855) (lf 8523341855)) (lf 8265118743802991411352)) (node (node (lf 1138699) (lf 3350935) (lf 1138699) (lf 1138699)) (node (lf 15772000427) (lf 7896125283639350624284) (lf 15772000427) (lf 15772000427)) (node (lf 57730333745221) (lf 6789140486433576091660) (lf 57730333745221) (lf 57730333745221)) (lf 1013431976714764496)) (node (node (lf 29139004497941) (lf 3309935) (lf 29139004497941) (lf 29139004497941)) (node (lf 33538930286629) (lf 1008922871206674472) (lf 33538930286629) (lf 33538930286629)) (node (lf 14027415695) (lf 1107967979624333334) (lf 14027415695) (lf 14027415695)) (lf 7047274537)) (node (node (lf 48930482233367) (lf 107213927465004) (lf 48930482233367) (lf 48930482233367)) (node (lf 3825655833) (lf 7379562420672666271798) (lf 3825655833) (lf 3825655833)) (node (lf 8117540287063797563540) (lf 7969885242734605287460) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 7986667575))) (node (node (node (lf 11074084997) (lf 3440925) (lf 11074084997) (lf 11074084997)) (node (lf 303139) (lf 7822320290746845429784) (lf 303139) (lf 303139)) (node (lf 680003) (lf 828737101985218568) (lf 680003) (lf 680003)) (lf 1810643)) (node (node (lf 5167620109) (lf 3293511) (lf 5167620109) (lf 5167620109)) (node (lf 15906218155) (lf 7822203200455068467230) (lf 15906218155) (lf 15906218155)) (node (lf 119310502125705) (lf 6051198666989325418510) (lf 119310502125705) (lf 119310502125705)) (lf 1892547)) (node (node (lf 99516071190661) (lf 1008889885857701912) (lf 99516071190661) (lf 99516071190661)) (node (lf 134702859493557) (lf 7896107278036934131756) (lf 134702859493557) (lf 134702859493557)) (node (lf 5436448841) (lf 1098968476816801824) (lf 5436448841) (lf 5436448841)) (lf 1639370194860736556)) (node (node (lf 119307280507029) (lf 918839888039215168) (lf 119307280507029) (lf 119307280507029)) (node (lf 864792845495992472) (lf 8265060184905422045248) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 119311441748119) (lf 9076734924254977064998) (lf 119311441748119) (lf 119311441748119)) (lf 7986815065))) (node (node (node (lf 4764852231) (lf 3211559) (lf 4764852231) (lf 4764852231)) (node (lf 1026919682161262724) (lf 6715326497336932417564) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 117111747289221) (lf 7674728314962298044424) (lf 117111747289221) (lf 117111747289221)) (lf 15101305037)) (node (node (lf 3154370575) (lf 3424599) (lf 3154370575) (lf 3154370575)) (node (lf 11142328850567594852390) (lf 7896107270340352737310) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 8560262142083443753096) (lf 7674584203072756809742) (lf 8560262142083443753096) (lf 8560262142083443753096)) (lf 15906709733)) (node (node (lf 47830836371463) (lf 1008895937198424092) (lf 47830836371463) (lf 47830836371463)) (node (lf 93694038668630720082395158) (lf 8264961095818015064110) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 5704933395) (lf 972885277557686304) (lf 5704933395) (lf 5704933395)) (lf 1648386740300103782)) (node (node (lf 1286299) (lf 112161125810252) (lf 1286299) (lf 1286299)) (node (lf 1548467) (lf 1008916276150272072) (lf 1548467) (lf 1548467)) (node (lf 9076798001593970114710) (lf 7969930297422576746566) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 16443613373)))) (node (node (node (node (lf 1106053) (lf 3350935) (lf 1106053) (lf 1106053)) (node (lf 86440483642843358226989070) (lf 7895918115857467949080) (lf 86440483642843358226989070) (lf 86440483642843358226989070)) (node (lf 1548461) (lf 107760394469408) (lf 1548461) (lf 1548461)) (lf 103971162662587912732344344)) (node (node (lf 2751668233) (lf 3506485) (lf 2751668233) (lf 2751668233)) (node (lf 31338833158153) (lf 8264952078723155656732) (lf 31338833158153) (lf 31338833158153)) (node (lf 48933166964805) (lf 747674506507845644) (lf 48933166964805) (lf 48933166964805)) (lf 14967038111)) (node (node (lf 1225023081257484296) (lf 3342691) (lf 1225023081257484296) (lf 1225023081257484296)) (node (lf 7717953587) (lf 918834384642424872) (lf 7717953587) (lf 7717953587)) (node (lf 121510062301381) (lf 7674584206371291693076) (lf 121510062301381) (lf 121510062301381)) (lf 6912794663)) (node (node (lf 118209782145159) (lf 123151745310760) (lf 118209782145159) (lf 118209782145159)) (node (lf 9076626847213796245654) (lf 8265006135112823734324) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 134704470319301) (lf 9076545771971115532324) (lf 134704470319301) (lf 134704470319301)) (lf 16577880243))) (node (node (node (lf 872488965) (lf 3277077) (lf 872488965) (lf 872488965)) (node (lf 35736342749209) (lf 7084360455804573614104) (lf 35736342749209) (lf 35736342749209)) (node (lf 12819292335) (lf 6124949611188743929864) (lf 12819292335) (lf 12819292335)) (lf 1008925627771322520)) (node (node (lf 11476770955) (lf 3473729) (lf 11476770955) (lf 11476770955)) (node (lf 1417261) (lf 8265105201110486532124) (lf 1417261) (lf 1417261)) (node (lf 48933703852041) (lf 6789149493632830849036) (lf 48933703852041) (lf 48933703852041)) (lf 123709823844560)) (node (node (lf 83417800140907063963435012) (lf 3252619) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 93089501971846011145191444) (lf 783720901618548780) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 16040730767) (lf 7969732112650693017622) (lf 16040730767) (lf 16040730767)) (lf 15638257865)) (node (node (lf 48930482233365) (lf 1008913530592428078) (lf 48930482233365) (lf 48930482233365)) (node (lf 31339638497305) (lf 8265042165009354391606) (lf 31339638497305) (lf 31339638497305)) (node (lf 9003002018649834291348) (lf 8781587017975575740452) (lf 9003002018649834291348) (lf 9003002018649834291348)) (lf 135805928259766))) (node (node (node (lf 13221601413) (lf 3359007) (lf 13221601413) (lf 13221601413)) (node (lf 1368227) (lf 8265060162915189489688) (lf 1368227) (lf 1368227)) (node (lf 1728707) (lf 6125057697579801018376) (lf 1728707) (lf 1728707)) (lf 1827019)) (node (node (lf 112710479093899) (lf 3391821) (lf 112710479093899) (lf 112710479093899)) (node (lf 15906218149) (lf 7896017198347805163550) (lf 15906218149) (lf 15906218149)) (node (lf 114912455598217) (lf 738668406630514702) (lf 114912455598217) (lf 114912455598217)) (lf 8929278100447367282850)) (node (node (lf 117108525670533) (lf 734173611149213724) (lf 117108525670533) (lf 117108525670533)) (node (lf 134702859460773) (lf 918828890439909420) (lf 134702859460773) (lf 134702859460773)) (node (lf 14027432137) (lf 936839987327189024) (lf 14027432137) (lf 14027432137)) (lf 15906726061)) (node (node (lf 101715094446217) (lf 1008913531800387648) (lf 101715094446217) (lf 101715094446217)) (node (lf 499763) (lf 954868682575216704) (lf 499763) (lf 499763)) (node (lf 135804250415303) (lf 9076770962947600744504) (lf 135804250415303) (lf 135804250415303)) (lf 958521))) (node (node (node (lf 9597689991) (lf 3375401) (lf 9597689991) (lf 9597689991)) (node (lf 25841275035655) (lf 8264852999531353325596) (lf 25841275035655) (lf 25841275035655)) (node (lf 8412670170696942895236) (lf 7969885227341442498568) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 1810645)) (node (node (lf 10671480967) (lf 3277145) (lf 10671480967) (lf 10671480967)) (node (lf 12819226791) (lf 918821193858514974) (lf 12819226791) (lf 12819226791)) (node (lf 13758980235) (lf 9002749776382260445198) (lf 13758980235) (lf 13758980235)) (lf 16443613413)) (node (node (lf 84023517546404981246148614) (lf 107212853723164) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 93696104730989123407757334) (lf 8265006131814288850990) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 16309215443) (lf 1044943972181000224) (lf 16309215443) (lf 16309215443)) (lf 1958063)) (node (node (lf 1286173) (lf 1008922871206674499) (lf 1286173) (lf 1286173)) (node (lf 1564827) (lf 1008918475173527628) (lf 1564827) (lf 1564827)) (node (lf 5973401685) (lf 8560262142076933308496) (lf 5973401685) (lf 5973401685)) (lf 15839494332)))) (node (node (node (node (lf 1597573) (lf 3547567) (lf 1597573) (lf 1597573)) (node (lf 105014031999119) (lf 963853888912687128) (lf 105014031999119) (lf 105014031999119)) (node (lf 4362592303) (lf 118755510911008) (lf 4362592303) (lf 4362592303)) (lf 123709622509769)) (node (node (lf 110511187370119) (lf 3424567) (lf 110511187370119) (lf 110511187370119)) (node (lf 10920724715757726105608) (lf 819740902544556060) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 57729796874311) (lf 936825693675978764) (lf 57729796874311) (lf 57729796874311)) (lf 6510321745)) (node (node (lf 3422740499) (lf 3342697) (lf 3422740499) (lf 3422740499)) (node (lf 16308936883) (lf 1008911876090232872) (lf 16308936883) (lf 16308936883)) (node (lf 121509793800333) (lf 9076770943156391444500) (lf 121509793800333) (lf 121509793800333)) (lf 15638257831)) (node (node (lf 7896026205551422750854) (lf 878300894926897196) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 31339772813353) (lf 7896107282434980642868) (lf 31339772813353) (lf 31339772813353)) (node (lf 121510599237781) (lf 8560118002699601379364) (lf 121510599237781) (lf 121510599237781)) (lf 16443662517))) (node (node (node (lf 1409392645) (lf 3227927) (lf 1409392645) (lf 1409392645)) (node (lf 2214830105) (lf 810731504266543128) (lf 2214830105) (lf 2214830105)) (node (lf 1581121) (lf 7969624018563054534664) (lf 1581121) (lf 1581121)) (lf 1007709)) (node (node (lf 7453250302387237781643) (lf 3227973) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 59926403915789) (lf 963857187447570462) (lf 59926403915789) (lf 59926403915789)) (node (lf 114912455614661) (lf 7969822179145682452492) (lf 114912455614661) (lf 114912455614661)) (lf 106994141370981130044981282)) (node (node (lf 86321931657363) (lf 3187075) (lf 86321931657363) (lf 86321931657363)) (node (lf 93091568025196665124454420) (lf 7527091331768779194412) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 1071978771065159878) (lf 747687700647411744) (lf 1071978771065159878) (lf 1071978771065159878)) (lf 16040960235)) (node (node (lf 48930482233353) (lf 1008905283517022260) (lf 48930482233353) (lf 48930482233353)) (node (lf 4362543129) (lf 918834387998048310) (lf 4362543129) (lf 4362543129)) (node (lf 65426915254295) (lf 8707836070477622345764) (lf 65426915254295) (lf 65426915254295)) (lf 1112522164304265398))) (node (node (node (lf 7231862348606289805445) (lf 3522847) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 29140078370853) (lf 954846692342661144) (lf 29140078370853) (lf 29140078370853)) (node (lf 97926681115943860034904130) (lf 8560027915313891016712) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (lf 1810525)) (node (node (lf 112711552835717) (lf 3244369) (lf 112711552835717) (lf 112711552835717)) (node (lf 130303739076749) (lf 7896026205547059920926) (lf 130303739076749) (lf 130303739076749)) (node (lf 119311039013001) (lf 936826793187606542) (lf 119311039013001) (lf 119311039013001)) (lf 7047258181)) (node (node (lf 7822230220957885309074) (lf 774708756574732316) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 9002857885867424759956) (lf 963864886713696300) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1712329) (lf 891813885987192864) (lf 1712329) (lf 1712329)) (lf 15906676909)) (node (node (lf 828746454143238280) (lf 963880284506996808) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 516147) (lf 7822338331533634011208) (lf 516147) (lf 516147)) (node (lf 118211661586583) (lf 8560181070686570725444) (lf 118211661586583) (lf 118211661586583)) (lf 860249))) (node (node (node (lf 10134610055) (lf 3391789) (lf 10134610055) (lf 10134610055)) (node (lf 88859811120685952352403462) (lf 85770363011100) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 12027736542807803314182) (lf 8707800026287440527368) (lf 12027736542807803314182) (lf 12027736542807803314182)) (lf 1810589)) (node (node (lf 1006739465) (lf 3473755) (lf 1006739465) (lf 1006739465)) (node (lf 16040452239) (lf 8265105202209998159902) (lf 16040452239) (lf 16040452239)) (node (lf 59928820162629) (lf 8560117990604973473806) (lf 59928820162629) (lf 59928820162629)) (lf 16443547813)) (node (node (lf 118207768879251) (lf 918821190502998046) (lf 118207768879251) (lf 118207768879251)) (node (lf 105015777091751) (lf 8265042160611307880494) (lf 105015777091751) (lf 105015777091751)) (node (lf 64327403610181) (lf 1107999865461932064) (lf 64327403610181) (lf 64327403610181)) (lf 1958097)) (node (node (lf 85837127663781805736280084) (lf 1008923977362178134) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 4362575901) (lf 85221278220296) (lf 4362575901) (lf 4362575901)) (node (lf 53332287348761) (lf 9076870070726705397868) (lf 53332287348761) (lf 53332287348761)) (lf 1040481)))) (node (node (node (node (lf 1597575) (lf 3326217) (lf 1597575) (lf 1597575)) (node (lf 999903581552459926) (lf 7895981166252251250712) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 4228309023) (lf 936838892849070116) (lf 4228309023) (lf 4228309023)) (lf 123709622493337)) (node (node (lf 109960357789828) (lf 3391803) (lf 109960357789828) (lf 109960357789828)) (node (lf 1400875) (lf 7527172387765978988572) (lf 1400875) (lf 1400875)) (node (lf 57729259986953) (lf 1071933684510359564) (lf 57729259986953) (lf 57729259986953)) (lf 6510288929)) (node (node (lf 14161207443) (lf 3162479) (lf 14161207443) (lf 14161207443)) (node (lf 1482805) (lf 1008916274136809512) (lf 1482805) (lf 1482805)) (node (lf 8707800064226900869260) (lf 828744798566613014) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 16577781959)) (node (node (lf 31337759301653) (lf 1008900885470511148) (lf 31337759301653) (lf 31337759301653)) (node (lf 35737953558553) (lf 918833288486420532) (lf 35737953558553) (lf 35737953558553)) (node (lf 134705007206597) (lf 7674728330355460833316) (lf 134705007206597) (lf 134705007206597)) (lf 1103514964915290292))) (node (node (node (lf 4630683653) (lf 3424537) (lf 4630683653) (lf 4630683653)) (node (lf 6509830173) (lf 819738703521300504) (lf 6509830173) (lf 6509830173)) (node (lf 106115624304824) (lf 9076437670186895654920) (lf 106115624304824) (lf 106115624304824)) (lf 680011)) (node (node (lf 42333143932939) (lf 3162439) (lf 42333143932939) (lf 42333143932939)) (node (lf 11068532865973856059404) (lf 7527046288075924013086) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 119311039013063) (lf 8560172032700990390284) (lf 119311039013063) (lf 119311039013063)) (lf 1876163)) (node (node (lf 117108525670547) (lf 3383707) (lf 117108525670547) (lf 117108525670547)) (node (lf 134702591025331) (lf 8265006130714777223212) (lf 134702591025331) (lf 134702591025331)) (node (lf 1071978771065127054) (lf 936838887815544864) (lf 1071978771065127054) (lf 1071978771065127054)) (lf 59930564993069)) (node (node (lf 84628054252200188107210760) (lf 963877534855512118) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 106115288719513) (lf 7822320312737077985344) (lf 106115288719513) (lf 106115288719513)) (node (lf 103367511432038939215151126) (lf 9076861023945032040484) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 7986913337))) (node (node (node (lf 2617319431) (lf 3260709) (lf 2617319431) (lf 2617319431)) (node (lf 99517413499013) (lf 711654505716105244) (lf 99517413499013) (lf 99517413499013)) (node (lf 97926681115943859833552900) (lf 9076545756577952743432) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (lf 6241820749)) (node (node (lf 918828891447050372) (lf 3473749) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 34637770711055) (lf 8265006123018195828766) (lf 34637770711055) (lf 34637770711055)) (node (lf 7969930299079227113608) (lf 6125057700878335901710) (lf 7969930299079227113608) (lf 7969930299079227113608)) (lf 7315693605)) (node (node (lf 1237015) (lf 864780749122306076) (lf 1237015) (lf 1237015)) (node (lf 31339772698647) (lf 8264952088618760306734) (lf 31339772698647) (lf 31339772698647)) (node (lf 15101206729) (lf 1062950674377408544) (lf 15101206729) (lf 15101206729)) (lf 15906480301)) (node (node (lf 972878684850651272) (lf 1008918473160097827) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 417819) (lf 8265096218100487585864) (lf 417819) (lf 417819)) (node (lf 8191327264458147414166) (lf 8560262135479863541828) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 13872483031964266987576))) (node (node (node (lf 13355901063) (lf 3359023) (lf 13355901063) (lf 13355901063)) (node (lf 1035927981061849222) (lf 7895981168451274506268) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 15503794375) (lf 9076861008551869251592) (lf 15503794375) (lf 15503794375)) (lf 6510338079)) (node (node (lf 5435940873) (lf 3408225) (lf 5435940873) (lf 5435940873)) (node (lf 12953444525) (lf 94566456066088) (lf 12953444525) (lf 12953444525)) (node (lf 100344237589254090412032012) (lf 9076861011850404134926) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (lf 7986815079)) (node (node (lf 118207768879239) (lf 86869874860062) (lf 118207768879239) (lf 118207768879239)) (node (lf 135802102669479) (lf 954858786970566702) (lf 135802102669479) (lf 135802102669479)) (node (lf 102762974726248130400632900) (lf 1108015258624950304) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 130857723298000)) (node (node (lf 121506572181645) (lf 123158389571680) (lf 121506572181645) (lf 121506572181645)) (node (lf 12953559221) (lf 76974068596748) (lf 12953559221) (lf 12953559221)) (lf 6510288981) (lf 3162371))))) (node (node (node (node (node (lf 286727) (lf 3293443) (lf 286727) (lf 286727)) (node (lf 8117414155484147122316) (lf 702645113209454616) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 12685058205) (lf 101165472088096) (lf 12685058205) (lf 12685058205)) (lf 53332287234073)) (node (node (lf 2751537159) (lf 3391797) (lf 2751537159) (lf 2751537159)) (node (lf 31338833174537) (lf 8264925057125391384604) (lf 31338833174537) (lf 31338833174537)) (node (lf 8486466154191170060422) (lf 5534689831825006821388) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 1843423)) (node (node (lf 5436088329) (lf 3195235) (lf 5436088329) (lf 5436088329)) (node (lf 1466419) (lf 900818886352863272) (lf 1466419) (lf 1466419)) (node (lf 114912724082885) (lf 972858889278324756) (lf 114912724082885) (lf 114912724082885)) (lf 7449927719)) (node (node (lf 100615985488007) (lf 109955995164712) (lf 100615985488007) (lf 100615985488007)) (node (lf 7010591510958326464662) (lf 7527091336166825705524) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 102762974726248130400518164) (lf 7674593222366639472676) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (lf 16577896691))) (node (node (node (lf 1597587) (lf 3490065) (lf 1597587) (lf 1597587)) (node (lf 35736342749213) (lf 8264925054926368129048) (lf 35736342749213) (lf 35736342749213)) (node (lf 12953575607) (lf 5460866824533992112136) (lf 12953575607) (lf 12953575607)) (lf 1008925627905638552)) (node (node (lf 1006739467) (lf 3375425) (lf 1006739467) (lf 1006739467)) (node (lf 11745452171) (lf 8265060165114212745244) (lf 11745452171) (lf 11745452171)) (node (lf 48933166948361) (lf 7674584201973245181964) (lf 48933166948361) (lf 48933166948361)) (lf 123709958095064)) (node (node (lf 46731190542357) (lf 3342703) (lf 46731190542357) (lf 46731190542357)) (node (lf 31339638464533) (lf 1008923970718318632) (lf 31339638464533) (lf 31339638464533)) (node (lf 16040730823) (lf 6789140491931134230550) (lf 16040730823) (lf 16040730823)) (lf 7047258185)) (node (node (lf 31337759301641) (lf 918829992434565166) (lf 31337759301641) (lf 31337759301641)) (node (lf 35737953542185) (lf 8265006136212335362102) (lf 35737953542185) (lf 35737953542185)) (node (lf 9003002018649834406036) (lf 7969930278730879074340) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 69826975031351))) (node (node (node (lf 13221568645) (lf 3473693) (lf 13221568645) (lf 13221568645)) (node (lf 319523) (lf 7896107267041817853976) (lf 319523) (lf 319523)) (node (lf 1614019) (lf 1044909887320227848) (lf 1614019) (lf 1614019)) (lf 1810635)) (node (node (lf 5167751181) (lf 3342663) (lf 5167751181) (lf 5167751181)) (node (lf 130303739125901) (lf 8264925058224903012382) (lf 130303739125901) (lf 130303739125901)) (node (lf 128106595147913) (lf 675618011578810382) (lf 128106595147913) (lf 128106595147913)) (lf 1990891)) (node (node (lf 117108257235077) (lf 1008913529116033048) (lf 117108257235077) (lf 117108257235077)) (node (lf 101716973625493) (lf 8265042159511796252716) (lf 101716973625493) (lf 101716973625493)) (node (lf 6510223437) (lf 1107975676205760544) (lf 6510223437) (lf 6510223437)) (lf 1639370194458083372)) (node (node (lf 101715094462601) (lf 1008911876090232867) (lf 101715094462601) (lf 101715094462601)) (node (lf 101717040857240) (lf 918839885556187200) (lf 101717040857240) (lf 101717040857240)) (node (lf 122610110881991) (lf 8560262118987189125158) (lf 122610110881991) (lf 122610110881991)) (lf 7986815033))) (node (node (node (lf 2617434119) (lf 3260711) (lf 2617434119) (lf 2617434119)) (node (lf 8412526040113556504708) (lf 7084261378811794538524) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 8412670172896167502018) (lf 7969876220142187741192) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 1843421)) (node (node (lf 96217938911371) (lf 3490135) (lf 96217938911371) (lf 96217938911371)) (node (lf 11142328850567594852366) (lf 8265042151815214858270) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 1663051) (lf 7969732108252646506510) (lf 1663051) (lf 1663051)) (lf 16443580645)) (node (node (lf 47832447049751) (lf 1008892084880957468) (lf 47832447049751) (lf 47832447049751)) (node (lf 93696104730989123407855654) (lf 819750798149206062) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 14430150867) (lf 1062957271447273504) (lf 14430150867) (lf 14430150867)) (lf 1648378493627318318)) (node (node (lf 1302683) (lf 112158642372675) (lf 1302683) (lf 1302683)) (node (lf 1548443) (lf 8265096220299510841420) (lf 1548443) (lf 1548443)) (node (lf 1777753) (lf 8560262136579375169606) (lf 1777753) (lf 1777753)) (lf 16376496348)))) (node (node (node (node (lf 1138821) (lf 3449251) (lf 1138821) (lf 1138821)) (node (lf 86441664369572614550798358) (lf 8264852997332330070040) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 1548445) (lf 108856349032475) (lf 1548445) (lf 1548445)) (lf 123709622509781)) (node (node (lf 4899151881) (lf 3522869) (lf 4899151881) (lf 4899151881)) (node (lf 57728185999397) (lf 810733703289798684) (lf 57728185999397) (lf 57728185999397)) (node (lf 57729259987013) (lf 828739301008474124) (lf 57729259987013) (lf 57729259987013)) (lf 1826975)) (node (node (lf 1225023081257467912) (lf 3178857) (lf 1225023081257467912) (lf 1225023081257467912)) (node (lf 92487031301390908245950482) (lf 963870381587218472) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 130306155323589) (lf 7969732111551181389844) (lf 130306155323589) (lf 130306155323589)) (lf 16040927463)) (node (node (lf 6715326495144419672198) (lf 123158389325864) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 9076653869361651826838) (lf 864790092957876276) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 117112149942421) (lf 7231952429390097743908) (lf 117112149942421) (lf 117112149942421)) (lf 2007157))) (node (node (node (lf 1409359877) (lf 3293461) (lf 1409359877) (lf 1409359877)) (node (lf 53328528793625) (lf 7379508360984463310872) (lf 53328528793625) (lf 53328528793625)) (node (lf 12819292319) (lf 6789032397843495747592) (lf 12819292319) (lf 12819292319)) (lf 778333)) (node (node (lf 13624254603) (lf 3547567) (lf 13624254603) (lf 13624254603)) (node (lf 24741897609229) (lf 963856090620674076) (lf 24741897609229) (lf 24741897609229)) (node (lf 57729796874249) (lf 9076545758776975998988) (lf 57729796874249) (lf 57729796874249)) (lf 843877)) (node (node (lf 83418980732527781374738436) (lf 3375481) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 93091568025198314593337380) (lf 7379508371979579588652) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 13624729743) (lf 8560027923010472411158) (lf 13624729743) (lf 13624729743)) (lf 128108541542600)) (node (node (lf 31337759285257) (lf 107214061682734) (lf 31337759285257) (lf 31337759285257)) (node (lf 3825639465) (lf 900819989488533558) (lf 3825639465) (lf 3825639465)) (node (lf 1761367) (lf 9002947946860493013028) (lf 1761367) (lf 1761367)) (lf 135805928128694))) (node (node (node (lf 11074183301) (lf 3408159) (lf 11074183301) (lf 11074183301)) (node (lf 1400995) (lf 918817895323631640) (lf 1400995) (lf 1400995)) (node (lf 46734412161093) (lf 6789140484234552836104) (lf 46734412161093) (lf 46734412161093)) (lf 1728715)) (node (node (lf 112711552835723) (lf 3440973) (lf 112711552835723) (lf 112711552835723)) (node (lf 12684992653) (lf 8264952079822667284510) (lf 12684992653) (lf 12684992653)) (node (lf 128107668906181) (lf 747675606019473422) (lf 128107668906181) (lf 128107668906181)) (lf 1876069)) (node (node (lf 117110136348821) (lf 711654507528044572) (lf 117110136348821) (lf 117110136348821)) (node (lf 134702322458773) (lf 8265096202707324796972) (lf 134702322458773) (lf 134702322458773)) (node (lf 15101206733) (lf 1044926379994693664) (lf 15101206733) (lf 15101206733)) (lf 15906726061)) (node (node (lf 119307280490633) (lf 105561572532288) (lf 119307280490633) (lf 119307280490633)) (node (lf 499755) (lf 8265105220901695832128) (lf 499755) (lf 499755)) (node (lf 119311441649815) (lf 9076861034940148318264) (lf 119311441649815) (lf 119311441649815)) (lf 7852597337))) (node (node (node (lf 10134560903) (lf 3457321) (lf 10134560903) (lf 10134560903)) (node (lf 56628003282983) (lf 711654511487467548) (lf 56628003282983) (lf 56628003282983)) (node (lf 8412670172895966150788) (lf 8560181037701221892104) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 14832803997)) (node (node (lf 11745222791) (lf 3359067) (lf 11745222791) (lf 11745222791)) (node (lf 11745419407) (lf 7896161313535881281566) (lf 11745419407) (lf 11745419407)) (node (lf 1925323) (lf 9076536752677232869390) (lf 1925323) (lf 1925323)) (lf 15906676933)) (node (node (lf 84023517546408279848181766) (lf 89620801191966) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 101717107957927) (lf 864786794422992942) (lf 101717107957927) (lf 101717107957927)) (node (lf 14430134419) (lf 1107994367903711264) (lf 14430134419) (lf 14430134419)) (lf 16040960209)) (node (node (lf 18143888187405) (lf 1008922877850550356) (lf 18143888187405) (lf 18143888187405)) (node (lf 855787295240175770) (lf 963886876946251860) (lf 855787295240175770) (lf 855787295240175770)) (node (lf 48934106603545) (lf 9076861048134287851600) (lf 48934106603545) (lf 48934106603545)) (lf 134156258083004)))) (node (node (node (node (lf 1138823) (lf 3178761) (lf 1138823) (lf 1138823)) (node (lf 122606218043535) (lf 1008889885857480728) (lf 122606218043535) (lf 122606218043535)) (node (lf 4362592287) (lf 135247849324571) (lf 4362592287) (lf 4362592287)) (lf 123709622509721)) (node (node (lf 110511187370117) (lf 3473719) (lf 110511187370117) (lf 110511187370117)) (node (lf 10920940896786378440740) (lf 7379562406379015110684) (lf 10920940896786378440740) (lf 10920940896786378440740)) (node (lf 44535120453641) (lf 972854491231813644) (lf 44535120453641) (lf 44535120453641)) (lf 6510321697)) (node (node (lf 10134659219) (lf 3195245) (lf 10134659219) (lf 10134659219)) (node (lf 12282388627) (lf 105561572507688) (lf 12282388627) (lf 12282388627)) (node (lf 130305886822541) (lf 9076861015148939018260) (lf 130305886822541) (lf 130305886822541)) (lf 16577847527)) (node (node (lf 1253401) (lf 918828892922937388) (lf 1253401) (lf 1253401)) (node (lf 31339772813337) (lf 8265042163909842763828) (lf 31339772813337) (lf 31339772813337)) (node (lf 134704738771141) (lf 9002839860469435924516) (lf 134704738771141) (lf 134704738771141)) (lf 16443547861))) (node (node (node (lf 2483134469) (lf 3277079) (lf 2483134469) (lf 2483134469)) (node (lf 35736342732825) (lf 7084369463003828371480) (lf 35736342732825) (lf 35736342732825)) (node (lf 11806208975238779568160) (lf 8559919828922833928200) (lf 11806208975238779568160) (lf 11806208975238779568160)) (lf 778323)) (node (node (lf 1155085) (lf 3260741) (lf 1155085) (lf 1155085)) (node (lf 11068316684945203691532) (lf 1008893184392364062) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 119310502125765) (lf 8560117989505461846028) (lf 119310502125765) (lf 119310502125765)) (lf 1892581)) (node (node (lf 99516071190675) (lf 3219847) (lf 99516071190675) (lf 99516071190675)) (node (lf 93091568025198314593222676) (lf 7896026213243641315372) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 999913480043151502) (lf 828752495148040224) (lf 999913480043151502) (lf 999913480043151502)) (lf 15906726059)) (node (node (lf 48932092846089) (lf 1008905279020490804) (lf 48932092846089) (lf 48932092846089)) (node (lf 3825541145) (lf 8265096208204882935862) (lf 3825541145) (lf 3825541145)) (node (lf 65426780905495) (lf 8781623046772594769956) (lf 65426780905495) (lf 65426780905495)) (lf 974965))) (node (node (node (lf 1105927) (lf 3178789) (lf 1105927) (lf 1105927)) (node (lf 88255274378863047984037892) (lf 8265105198911463276568) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 97926090784102505085681668) (lf 6789149491433807593480) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (lf 6510321749)) (node (node (lf 112711552966797) (lf 3375445) (lf 112711552966797) (lf 112711552966797)) (node (lf 8707709974640019669132) (lf 8264961087021922041886) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 128107132035209) (lf 972855590743441422) (lf 128107132035209) (lf 128107132035209)) (lf 7047258149)) (node (node (lf 7822230218758660702340) (lf 878296495806578716) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 9002857884217955877012) (lf 1008900882987483180) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1843409) (lf 936849882931986464) (lf 1843409) (lf 1843409)) (lf 1941709)) (node (node (lf 972861642219094152) (lf 1008916274136809539) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 516139) (lf 7896125307828606435400) (lf 516139) (lf 516139)) (node (lf 135804653068487) (lf 9076689904751377694788) (lf 135804653068487) (lf 135804653068487)) (lf 860217))) (node (node (node (lf 11208351879) (lf 3440941) (lf 11208351879) (lf 11208351879)) (node (lf 819750800901554310) (lf 6420241642551826022428) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 98531217821732469624815622) (lf 9076734907762302648328) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 1826911)) (node (node (lf 2214715405) (lf 3539291) (lf 2214715405) (lf 2214715405)) (node (lf 96218744414351) (lf 963857190132301854) (lf 96218744414351) (lf 96218744414351)) (node (lf 44535388872717) (lf 9076734911060837531662) (lf 44535388872717) (lf 44535388872717)) (lf 15369543845)) (node (node (lf 87421443301511) (lf 1008895937332641822) (lf 87421443301511) (lf 87421443301511)) (node (lf 105015777091735) (lf 8265060175009817395246) (lf 105015777091735) (lf 105015777091735)) (node (lf 48933972254741) (lf 1044953867785797664) (lf 48933972254741) (lf 48933972254741)) (lf 1941737)) (node (node (lf 85837127663781805736280076) (lf 117656200593475) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 4094074925) (lf 666609712476880908) (lf 4094074925) (lf 4094074925)) (node (lf 5973401673) (lf 9076897092324469669996) (lf 5973401673) (lf 5973401673)) (lf 1040449)))) (node (node (node (node (lf 1204363) (lf 3358987) (lf 1204363) (lf 1204363)) (node (lf 999903581552459918) (lf 8264916047727113371672) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 8523341879) (lf 1107986671322202139) (lf 8523341879) (lf 8523341879)) (lf 119311307448473)) (node (node (lf 900803497552822404) (lf 3440955) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 3154485291) (lf 7822320292945868685340) (lf 3154485291) (lf 3154485291)) (node (lf 48933703852101) (lf 1098955282677235724) (lf 48933703852101) (lf 48933703852101)) (lf 6510223393)) (node (node (lf 7748434236364146507923) (lf 3211631) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 31339638579237) (lf 109959619084328) (lf 31339638579237) (lf 31339638579237)) (node (lf 8707854109071898132620) (lf 891795194289324054) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 16577781927)) (node (node (lf 48929945346069) (lf 1008900880973979692) (lf 48929945346069) (lf 48929945346069)) (node (lf 4362543159) (lf 8265096207105371308084) (lf 4362543159) (lf 4362543159)) (node (lf 121510330671253) (lf 7969876235535350530084) (lf 121510330671253) (lf 121510330671253)) (lf 2023543))) (node (node (node (lf 4630814725) (lf 3522841) (lf 4630814725) (lf 4630814725)) (node (lf 4362346521) (lf 7379562404179991855128) (lf 4362346521) (lf 4362346521)) (node (lf 565315) (lf 666607513789169672) (lf 565315) (lf 565315)) (lf 1007699)) (node (node (lf 42334217674763) (lf 3211591) (lf 42334217674763) (lf 42334217674763)) (node (lf 11068532865973856010252) (lf 7895981169550786134046) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 128107132035271) (lf 8560262104693537964044) (lf 128107132035271) (lf 128107132035271)) (lf 1876131)) (node (node (lf 86321931657349) (lf 878287699444989976) (lf 86321931657349) (lf 86321931657349)) (node (lf 134702322573477) (lf 864785694911365164) (lf 134702322573477) (lf 134702322573477)) (node (lf 1071978770662473870) (lf 972867685371379744) (lf 1071978770662473870) (lf 1071978770662473870)) (lf 1639370194860933196)) (node (node (lf 84628054252200188107194376) (lf 1008906378532118582) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 106115288703129) (lf 7896107289032050409536) (lf 106115288703129) (lf 106115288703129)) (node (lf 103367511432038389123694614) (lf 8560118003799113007142) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (lf 974953))) (node (node (node (lf 4764803079) (lf 3309861) (lf 4764803079) (lf 4764803079)) (node (lf 810742502000967812) (lf 6346391615862070296604) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 117111747322053) (lf 7969822176946659196936) (lf 117111747322053) (lf 117111747322053)) (lf 6241820701)) (node (node (lf 918828892453707914) (lf 3539285) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 61027123585063) (lf 864777998329970718) (lf 61027123585063) (lf 61027123585063)) (node (lf 8560226109437932765320) (lf 6789140487533087719438) (lf 8560226109437932765320) (lf 8560226109437932765320)) (lf 7852564549)) (node (node (lf 30238650343447) (lf 900827138327379996) (lf 30238650343447) (lf 30238650343447)) (node (lf 65424767508519) (lf 810743598894448686) (lf 65424767508519) (lf 65424767508519)) (node (lf 1728595) (lf 1107986671322202144) (lf 1728595) (lf 1728595)) (lf 1957999)) (node (node (lf 237595) (lf 1008918473160097859) (lf 237595) (lf 237595)) (node (lf 1007667) (lf 954873080621727816) (lf 1007667) (lf 1007667)) (node (lf 9076798002144061571222) (lf 9076770969544670511172) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 1040507))) (node (node (node (lf 13356032135) (lf 3440943) (lf 13356032135) (lf 13356032135)) (node (lf 8486322024707295297670) (lf 8264916049926136627228) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 13490512007) (lf 639588115048153100) (lf 13490512007) (lf 13490512007)) (lf 8523604055)) (node (node (lf 5436088335) (lf 3440993) (lf 5436088335) (lf 5436088335)) (node (lf 1433773) (lf 900815587817930792) (lf 1433773) (lf 1433773)) (node (lf 100344827885064449117683724) (lf 738671705165398036) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (lf 7047274567)) (node (node (lf 118209782161559) (lf 107212987940894) (lf 118209782161559) (lf 118209782161559)) (node (lf 135802102669463) (lf 8265105211006091182126) (lf 135802102669463) (lf 135802102669463)) (node (lf 102762089264516544363790356) (lf 1108016358136594464) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 1990771)) (node (node (lf 846763051944411276) (lf 5829873772398985314328) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 12953559213) (lf 738667312957390860) (lf 12953559213) (lf 12953559213)) (lf 53332287332377) (lf 3187075))))) (node (node (node (node (node (lf 286739) (lf 3318163) (lf 286739) (lf 286739)) (node (lf 1302559) (lf 7084261376612771282968) (lf 1302559) (lf 1302559)) (node (lf 1548469) (lf 101163324604448) (lf 1548469) (lf 1548469)) (lf 6510288921)) (node (node (lf 4899020807) (lf 3424565) (lf 4899020807) (lf 4899020807)) (node (lf 57728185999399) (lf 783712105525526556) (lf 57728185999399) (lf 57728185999399)) (node (lf 1646665) (lf 666609712812425228) (lf 1646665) (lf 1646665)) (lf 15101321375)) (node (node (lf 1224996691770441736) (lf 3228003) (lf 1224996691770441736) (lf 1224996691770441736)) (node (lf 3691421747) (lf 1008905279020367912) (lf 3691421747) (lf 3691421747)) (node (lf 114912724082829) (lf 1107966880112705556) (lf 114912724082829) (lf 114912724082829)) (lf 7986798663)) (node (node (lf 118208171532423) (lf 109964249595944) (lf 118208171532423) (lf 118208171532423)) (node (lf 9076653869361651925158) (lf 8264961099116549947444) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 134704738771155) (lf 7969741127546529169444) (lf 134704738771155) (lf 134704738771155)) (lf 16443662547))) (node (node (node (lf 7158066364012550996100) (lf 3178773) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 53328528793629) (lf 783709906502271000) (lf 53328528793629) (lf 53328528793629)) (node (lf 12953575599) (lf 630578716770140168) (lf 12953575599) (lf 12953575599)) (lf 977398781112287384)) (node (node (lf 80396297311661228071944203) (lf 3408193) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (node (lf 15772016811) (lf 918820094346887196) (lf 15772016811) (lf 15772016811)) (node (lf 57729259970569) (lf 8560027917512914272268) (lf 57729259970569) (lf 57729259970569)) (lf 123709958095056)) (node (node (lf 46732801155093) (lf 3482023) (lf 46732801155093) (lf 46732801155093)) (node (lf 64325255864357) (lf 123153758814248) (lf 64325255864357) (lf 64325255864357)) (node (lf 14027382927) (lf 7231862349700968775702) (lf 14027382927) (lf 14027382927)) (lf 7047028777)) (node (node (lf 48929945346057) (lf 1008901984982138926) (lf 48929945346057) (lf 48929945346057)) (node (lf 35737953542169) (lf 864791192469504054) (lf 35737953542169) (lf 35737953542169)) (node (lf 9002984002601856041108) (lf 8560226089090658467876) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 135805189939383))) (node (node (node (lf 10000375941) (lf 3490077) (lf 10000375941) (lf 10000375941)) (node (lf 417827) (lf 8265042148516679974936) (lf 417827) (lf 417827)) (node (lf 1630403) (lf 1062924286098145288) (lf 1630403) (lf 1630403)) (lf 1810587)) (node (node (lf 42334217805837) (lf 3490121) (lf 42334217805837) (lf 42334217805837)) (node (lf 12684992677) (lf 783713205037154334) (lf 12684992677) (lf 12684992677)) (node (lf 119311039013061) (lf 6051207674188580175886) (lf 119311039013061) (lf 119311039013061)) (lf 1925315)) (node (node (lf 117110136316053) (lf 83571339976728) (lf 117110136316053) (lf 117110136316053)) (node (lf 134702591025317) (lf 900814491930394668) (lf 134702591025317) (lf 134702591025317)) (node (lf 6510223433) (lf 828753594659684384) (lf 6510223433) (lf 6510223433)) (lf 1941739)) (node (node (lf 119307280507017) (lf 1008911880586788928) (lf 119307280507017) (lf 119307280507017)) (node (lf 105565532897432) (lf 7896161332227578953792) (lf 105565532897432) (lf 105565532897432)) (node (lf 135804653084887) (lf 9076843010646034153510) (lf 135804653084887) (lf 135804653084887)) (lf 958569))) (node (node (node (lf 4764917767) (lf 3309863) (lf 4764917767) (lf 4764917767)) (node (lf 1368103) (lf 7526983236581629083676) (lf 1368103) (lf 1368103)) (node (lf 7822338331541218279556) (lf 8560172030501967134728) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 15101304989)) (node (node (lf 10671480971) (lf 3539287) (lf 10671480971) (lf 10671480971)) (node (lf 11745452199) (lf 900806795349000222) (lf 11745452199) (lf 11745452199)) (node (lf 7181279307) (lf 8560027918612425900046) (lf 7181279307) (lf 7181279307)) (lf 15638241477)) (node (node (lf 84022336846697872777953286) (lf 1008913529384468508) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 93696104730989123407855638) (lf 7379562416274619760686) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 16309199059) (lf 1107993268392067104) (lf 16309199059) (lf 16309199059)) (lf 1958123)) (node (node (lf 1269907) (lf 112163273293900) (lf 1269907) (lf 1269907)) (node (lf 1564851) (lf 954875279644983372) (lf 1564851) (lf 1564851)) (node (lf 53332287348821) (lf 9076843028238220197958) (lf 53332287348821) (lf 53332287348821)) (lf 16376496316)))) (node (node (node (node (lf 1204357) (lf 3482023) (lf 1204357) (lf 1204357)) (node (lf 86441664369572614550798350) (lf 711652312464211992) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 1564735) (lf 108859906113568) (lf 1564735) (lf 1564735)) (lf 119311441764553)) (node (node (lf 4899282953) (lf 3359031) (lf 4899282953) (lf 4899282953)) (node (lf 57727112224777) (lf 7896026204447548293148) (lf 57727112224777) (lf 57727112224777)) (node (lf 40136939708425) (lf 882782497342226444) (lf 40136939708425) (lf 40136939708425)) (lf 1843297)) (node (node (lf 1204243) (lf 3211625) (lf 1204243) (lf 1204243)) (node (lf 12282405043) (lf 1008906378532012072) (lf 12282405043) (lf 12282405043)) (node (lf 114912724033677) (lf 8560027921910960783380) (lf 114912724033677) (lf 114912724033677)) (lf 16577798375)) (node (node (lf 7895918115861830975622) (lf 10939777064) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 1515577) (lf 7527172400960118521908) (lf 1515577) (lf 1515577)) (node (lf 121510599237829) (lf 7674674287159932289060) (lf 121510599237829) (lf 121510599237829)) (lf 7852433461))) (node (node (node (lf 2483101701) (lf 3162391) (lf 2483101701) (lf 2483101701)) (node (lf 4362346527) (lf 7896017195049270280216) (lf 4362346527) (lf 4362346527)) (node (lf 12819226783) (lf 7231754255613330292744) (lf 12819226783) (lf 12819226783)) (lf 761939)) (node (node (lf 11476787339) (lf 3178821) (lf 11476787339) (lf 11476787339)) (node (lf 59926403964965) (lf 1008892086894460956) (lf 59926403964965) (lf 59926403964965)) (node (lf 57730333745161) (lf 7231952416195958210572) (lf 57730333745161) (lf 57730333745161)) (lf 876645)) (node (node (lf 83418980840614172431630340) (lf 3424633) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 93091568025198314593337364) (lf 8264952087519248678956) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 14966907023) (lf 9076536757075279380502) (lf 14966907023) (lf 14966907023)) (lf 1925227)) (node (node (lf 48929945329673) (lf 918841538447507508) (lf 48929945329673) (lf 48929945329673)) (node (lf 3825639449) (lf 7896125297933001785398) (lf 3825639449) (lf 3825639449)) (node (lf 65426915254343) (lf 9076734923155465437220) (lf 65426915254343) (lf 65426915254343)) (lf 1112522164304265398))) (node (node (node (lf 13221666949) (lf 3440927) (lf 13221666949) (lf 13221666949)) (node (lf 1466531) (lf 7896161310237346398232) (lf 1466531) (lf 1466531)) (node (lf 55531042086981) (lf 7674584199774221926408) (lf 55531042086981) (lf 55531042086981)) (lf 1663131)) (node (node (lf 95118293049477) (lf 3457357) (lf 95118293049477) (lf 95118293049477)) (node (lf 15906218125) (lf 810734802801426462) (lf 15906218125) (lf 15906218125)) (node (lf 119310502109321) (lf 828740400520101902) (lf 119310502109321) (lf 119310502109321)) (lf 7315726437)) (node (node (lf 6641530511650192507012) (lf 878288799225069596) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 6936804533563976614036) (lf 954857687458938924) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 1712333) (lf 1107976775717404704) (lf 1712333) (lf 1712333)) (lf 1941733)) (node (node (lf 119309428007061) (lf 107215269642304) (lf 119309428007061) (lf 119309428007061)) (node (lf 499739) (lf 963875881829974080) (lf 499739) (lf 499739)) (node (lf 135804250415255) (lf 7674737355146901635140) (lf 135804250415255) (lf 135804250415255)) (lf 7852597305))) (node (node (node (lf 11208302727) (lf 3506473) (lf 11208302727) (lf 11208302727)) (node (lf 88859811084653856798556166) (lf 864776894657396764) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1630279) (lf 7969930263337716285448) (lf 1630279) (lf 1630279)) (lf 1810637)) (node (node (lf 11745353871) (lf 3391835) (lf 11745353871) (lf 11745353871)) (node (lf 16040452263) (lf 8265096195010743402526) (lf 16040452263) (lf 16040452263)) (node (lf 1663115) (lf 9076545759876487626766) (lf 1663115) (lf 1663115)) (lf 15906676901)) (node (node (lf 87421443301523) (lf 864777994370547742) (lf 87421443301523) (lf 87421443301523)) (node (lf 101717107957911) (lf 7527172397661583638574) (lf 101717107957911) (lf 101717107957911)) (node (lf 8929188018558074372242) (lf 1044949469739221024) (lf 8929188018558074372242) (lf 8929188018558074372242)) (lf 1958125)) (node (node (lf 85835946946058649289785356) (lf 116556688949315) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 4362575925) (lf 1008922873220038740) (lf 4362575925) (lf 4362575925)) (node (lf 53332287348809) (lf 9076861052532334362712) (lf 53332287348809) (lf 53332287348809)) (lf 8523800687)))) (node (node (node (node (lf 1204359) (lf 3211529) (lf 1204359) (lf 1204359)) (node (lf 855771350710796430) (lf 83571339755544) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 8523358271) (lf 135250333057056) (lf 8523358271) (lf 8523358271)) (lf 119311441666201)) (node (node (lf 83572078723204) (lf 3506487) (lf 83572078723204) (lf 83572078723204)) (node (lf 89464347826474012186542088) (lf 8265006121918684200988) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (node (lf 57730333745223) (lf 1044912086343483404) (lf 57730333745223) (lf 57730333745223)) (lf 6510288977)) (node (node (lf 14161191059) (lf 3244397) (lf 14161191059) (lf 14161191059)) (node (lf 16308953267) (lf 954873077803057192) (lf 16308953267) (lf 16308953267)) (node (lf 8707854109071898132676) (lf 738672804677025814) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 16040911047)) (node (node (lf 18143619768341) (lf 918841537910636588) (lf 18143619768341) (lf 18143619768341)) (node (lf 3825655861) (lf 900818889976905780) (lf 3825655861) (lf 3825655861)) (node (lf 119311307415701) (lf 9076626836764408348708) (lf 119311307415701) (lf 119311307415701)) (lf 16443547829))) (node (node (node (lf 4630618117) (lf 3326231) (lf 4630618117) (lf 4630618117)) (node (lf 53328528777241) (lf 7527091320773662916632) (lf 53328528777241) (lf 53328528777241)) (node (lf 12953575609) (lf 8707493781512778776584) (lf 12953575609) (lf 12953575609)) (lf 778315)) (node (node (lf 3020005387) (lf 3293509) (lf 3020005387) (lf 3020005387)) (node (lf 11068532865973856059428) (lf 86869874638878) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 128106595147973) (lf 9076626823570268815372) (lf 128106595147973) (lf 128106595147973)) (lf 1925349)) (node (node (lf 117108257235091) (lf 3416479) (lf 117108257235091) (lf 117108257235091)) (node (lf 101716973740197) (lf 8264961094718503436332) (lf 101716973740197) (lf 101716973740197)) (node (lf 1071971074081079438) (lf 882795691481792544) (lf 1071971074081079438) (lf 1071971074081079438)) (lf 1071986469458493610)) (node (node (lf 84626873552489231146975240) (lf 1008913530995081268) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 106115288719541) (lf 8265105215404137693238) (lf 106115288719541) (lf 106115288719541)) (node (lf 103367511432038939215151174) (lf 9076770951952484466724) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 7986913385))) (node (node (node (lf 1006706695) (lf 3195173) (lf 1006706695) (lf 1006706695)) (node (lf 88255274414891845003001860) (lf 963853891597418520) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 97926681079912863791333380) (lf 7969741112153366380552) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 6510321741)) (node (node (lf 774704907278172292) (lf 3391829) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 1433647) (lf 819742002056183838) (lf 1433647) (lf 1433647)) (node (lf 128107668906121) (lf 1044913185855111182) (lf 128107668906121) (lf 128107668906121)) (lf 7852630117)) (node (node (lf 7822230220957683957892) (lf 878300893853155356) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 1499191) (lf 7084360467899201519662) (lf 1499191) (lf 1499191)) (node (lf 14027432137) (lf 972878680487821344) (lf 14027432137) (lf 14027432137)) (lf 1941677)) (node (node (lf 972878684850667668) (lf 109964250038344) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 1007679) (lf 8265060189303468556360) (lf 1007679) (lf 1007679)) (node (lf 135804116066455) (lf 7969930296323065118788) (lf 135804116066455) (lf 135804116066455)) (lf 729145))) (node (node (node (lf 13355835527) (lf 3457325) (lf 13355835527) (lf 13355835527)) (node (lf 1035927981531652258) (lf 6715389547731715719196) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 12027736550504384708614) (lf 8560262102494514708488) (lf 12027736550504384708614) (lf 12027736550504384708614)) (lf 6510338135)) (node (node (lf 5435940877) (lf 3318163) (lf 5435940877) (lf 5435940877)) (node (lf 131403384938639) (lf 1008893186406088734) (lf 131403384938639) (lf 131403384938639)) (node (lf 59928820162573) (lf 8560262105793049591822) (lf 59928820162573) (lf 59928820162573)) (lf 1892455)) (node (node (lf 100615985504407) (lf 1008893184392585246) (lf 100615985504407) (lf 100615985504407)) (node (lf 135802505339063) (lf 918829989951537198) (lf 135802505339063) (lf 135802505339063)) (node (lf 64327403610133) (lf 1108004263508508704) (lf 64327403610133) (lf 64327403610133)) (lf 1941713)) (node (node (lf 85837127663780156267462668) (lf 117660831432790) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 4094074909) (lf 666609718919331852) (lf 4094074909) (lf 4094074909)) (lf 5973401625) (lf 8523620417)))) (node (node (node (node (lf 1335435) (lf 3408145) (lf 1335435) (lf 1335435)) (node (lf 8191210140077751713934) (lf 774702707247513624) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 4228243487) (lf 972885277557686299) (lf 4228243487) (lf 4228243487)) (lf 123709622395033)) (node (node (lf 109961364447366) (lf 3473723) (lf 109961364447366) (lf 109961364447366)) (node (lf 11745468587) (lf 8265042150715703230492) (lf 11745468587) (lf 11745468587)) (node (lf 57729796874309) (lf 1107962482066194444) (lf 57729796874309) (lf 57729796874309)) (lf 106389051217826615441096736)) (node (node (lf 1220629) (lf 3244399) (lf 1220629) (lf 1220629)) (node (lf 29140480991253) (lf 1008918473160097832) (lf 29140480991253) (lf 29140480991253)) (node (lf 8707854107422429315212) (lf 936831191234117654) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 15503777959)) (node (node (lf 18143619768329) (lf 1008913530458210348) (lf 18143619768329) (lf 18143619768329)) (node (lf 31339772715033) (lf 8265105214304626065460) (lf 31339772715033) (lf 31339772715033)) (node (lf 134705007206549) (lf 8560172045895129923620) (lf 134705007206549) (lf 134705007206549)) (lf 8523800663))) (node (node (node (lf 9463472261) (lf 3375389) (lf 9463472261) (lf 9463472261)) (node (lf 6509830169) (lf 8265006119719660945432) (lf 6509830169) (lf 6509830169)) (node (lf 581699) (lf 738665108095631368) (lf 581699) (lf 581699)) (lf 104576584825608356753915930)) (node (node (lf 3020005381) (lf 3227975) (lf 3020005381) (lf 3020005381)) (node (lf 11611234469) (lf 8264916051025648255006) (lf 11611234469) (lf 11611234469)) (node (lf 114912455614601) (lf 9076861010750892507148) (lf 114912455614601) (lf 114912455614601)) (lf 1925351)) (node (node (lf 99516339658901) (lf 878296495538143256) (lf 99516339658901) (lf 99516339658901)) (node (lf 103916265447589) (lf 7527172396562072010796) (lf 103916265447589) (lf 103916265447589)) (node (lf 1712209) (lf 1044925280483049504) (lf 1712209) (lf 1712209)) (lf 1639370194860933164)) (node (node (lf 84122774184073) (lf 1008913531129298998) (lf 84122774184073) (lf 84122774184073)) (node (lf 864792845495992472) (lf 8265042170506912530496) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 119311441748167) (lf 9076626837863919976486) (lf 119311441748167) (lf 119311441748167)) (lf 974937))) (node (node (node (lf 1543626759) (lf 3326245) (lf 1543626759) (lf 1543626759)) (node (lf 1026919682631049378) (lf 6420178592157042720796) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 125907840344261) (lf 8560117987306438590472) (lf 125907840344261) (lf 125907840344261)) (lf 6241755165)) (node (node (lf 918828892453707908) (lf 3359063) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 61026049777679) (lf 7527172388865490616350) (lf 61026049777679) (lf 61026049777679)) (node (lf 8560262138234951729288) (lf 7231862345302922264590) (lf 8560262138234951729288) (lf 8560262138234951729288)) (lf 7852564517)) (node (node (lf 47830836387863) (lf 918823944650850332) (lf 47830836387863) (lf 47830836387863)) (node (lf 30239992635415) (lf 7084369475098456277038) (lf 30239992635415) (lf 30239992635415)) (node (lf 5839167571) (lf 891820483057057824) (lf 5839167571) (lf 5839167571)) (lf 69826438324271)) (node (node (lf 253979) (lf 1008918479804039244) (lf 253979) (lf 253979)) (node (lf 94905178124558540946620442) (lf 8265105225299742343240) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 9076770979996205891734) (lf 9076843027138708570180) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 1007731))) (node (node (node (lf 7305658333200028598407) (lf 3457327) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 31338833174565) (lf 774704906270769180) (lf 31338833174565) (lf 31338833174565)) (node (lf 118210990497927) (lf 6051171644292049518604) (lf 118210990497927) (lf 118210990497927)) (lf 6376054815)) (node (node (lf 2214699017) (lf 3473761) (lf 2214699017) (lf 2214699017)) (node (lf 1581231) (lf 963865983540641832) (lf 1581231) (lf 1581231)) (node (lf 100344827939109294114947084) (lf 747678904554356756) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 7047274535)) (node (node (lf 100615985488019) (lf 95668450738216) (lf 100615985488019) (lf 100615985488019)) (node (lf 135801968418983) (lf 963865986225324078) (lf 135801968418983) (lf 135801968418983)) (node (lf 102762974726248130400632852) (lf 1108019656671526944) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 7986913395)) (node (node (lf 990878240020267148) (lf 7084252369413516525592) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 12953559197) (lf 1107962482402443276) (lf 12953559197) (lf 12953559197)) (lf 5973385289) (lf 3195139))))))
set_option maxRecDepth 524288 in
private def p27273 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x3c6669d8f17805a342c08a80311b3611147818029183603e467180a9004e093c12681f907da084c1788eba83f30b340fc8eca9e2b10f436e857308b124be45188c508e5178622384b9125d177e2ef86490bc13c4e2ba84589e2310f4033848d0b6a3c3e3838f0d9e0205aa785c62b08f21892749c6f10b2a3a4a708c4451c213c260488f07833e34ea782c3611de13c0e017802b194905a621f847502d23c0677688c08e0f1c1c2da84749dff244477ec0911df723dc40c4e8b838e3a2a1c6c71b00e212121c5c38b07ce0e3277cc03f1d6d3bde372872c9d03090c7404ef1848a3bc277ac5cd09093bce007800b03193bc637f806504e13bbe4328eed924220d2775c4d701413ba634484790bb1390e03e8e429dcf05e434585dc9dcb155434286a69dc700fc04b801501b53b867708ee31a7e0a2c6ac4ee3851e0a4469a4ee1988a310c1468c3e9dbf0924024825c9dbb0ed41d88a2a9db713a429a4ed9822a053a76bc01d0196385243bc92710ed3b5629d8533016203c2769c90d126622ec7514ed1853a0b92767c6f504c93b362c686509d9702a406b4ec981ce009a763c37706e20fb2762c115031d33de3ea8cf69d8703145524ec19146244a75fc4290875370637e86ff1b81095612180350566095275ec11502a93aee05480f09d731a243284eb78152036a3d8c7850f351eb63d686c10f61389e0f28e270ca13ace32086450a65086e346821a8d5735bc75946a98d56190435448a187be22b445048939262224a75ac4450de211b433685a11bf13ace7588a0304462832758c229046629aa757c66d1bf1281e6b58eaf048208c45034eaf9ad628341178a3e9ad708a411f823d15b50876217821c8407078c10149ff9ad6090411f823b13fd27f6757823d045e08e44fe4eaf9d5e27fc1118a069d5f08a41198a649d5b02a406c4eab849a0a840134ea9902a1ff63fe8ea7917611ca752c0190d953a8e3858473887e11ca750c43f00d211d274fc30f07d9201e4338807118611da74ece0d10293a6e0358e7e90af215c74cc935102d3a5e706890c9d2b22ec499881491b324c446c4e93888a133c497c04508d52036406892e9d2310f422b4e8f926622ea746c24304a93a2e03680989c2f385c51e4e89887a1b4c24f84569d0f13a428c4e858d0a1a8a741c7870ca13a0619286d50072095a73fc29f015e03c273ec7990fd1037e08a815081bb037400680de9cf7151411881089c2710b47094e798cd2117428c4e7783be106c0ae820c8c631e543c886ca8a07079410d44fd89fa18c42814e6b8b763986471884e9adf08fc11d823113f935ae6b58a03047228fa6b5c233047a2a5a6a5c66f0fd505663f487eb0f0a1bac365415382a6003c0ac4d1f8492010c379834704c50286050800b013d334e036809e99a3013c2334801801220043ff4507815a141c06d483b926220ea13ec6e708c9021e02c805b00ba015c02a80ff010e334468e8d4905da092c7388d6b04fa1c746b687c51aa60de413a427d9ce235ac1258e6304fa354c1c187c51ad912f636a8254810f03fc080805900ae021c68f85271989021e07f810100b6015c02a808719a6352c176871f1ce2392c7318d6f070635543e28d72810f03fc0428083010e016c02b80551cc21c7c4058e63097a149c7388e6b19ad12f638f8e6310160bb425e8e6b99aa1f646674e63849639da405c447101512f6125871f05da335c25e8e631cd539de1bc827a9cc7398c13d4e758b321892739c85d025620b6403882c8b37172c242458b8b16166c3284e7184961c4c13c4e6f815e0bd40784e6d8e361e141be87ae862f0c5c1f64e6b888e12f438884849cd3013c0aa4e6783c61942732c1150321398e0be8a109cc3149c6664e5f8f86335a72ec5650ca1396e19e834b07d9396649a8828923724cc48d4e578dea01442344e4f926a215a42fc7850f5d202e2e684bb09090bae405885e816707a405942e785d60b9c1f648eb924223aa425ce4f10953956125827c9ca704640c64e51822a0632727c93b11f104ee0a5813b004d051609b8145004d080633682009c9b19a42d1421d8d1a0794077821c9c7f078c71f4e4b84961c7c13e4e3d83c638f2724c8b5105724844154e4788ae245e720873c911b24ac48b481390262232722c9351161390e38f827a9c83245c49588b291bf24ec46f48e5904a23ea439c93710e5238e40688e2912f239448088969c6b078c71a4e3f8ce238f61ff82029c7722dc47b885c81ab19c406a4e39910e24c44214e019c0222ba71ac6731c6938de4588935121d38d620682029c671ad43d54e3181a2080a717c24d049e0fb2716c861126622ba715c40b0eb61fb2714c1d506720762407c80f10460422420c8a7104b24dc420481190222092713c11b0435389619788a7110b24dc4424e238892112c3284e218bd6157c2bf4e1f8abe16ea70ec30f053e100c1f64e1b8ade194270cc405027e37e270bc23d0472280270ac20303fe10140aa4e1383ca05dc10d4e118de211aa707c8551c1b24cc43049038ffa240c359487f924e21fa43dc93b10f5382e08a80269c13079410e4e078aca1692702c8a51c0724ec4254939927624e2700c933120503560f180d50812080a423c811108d37fe0ee80c103ea37f60848dfb908224dc40f420183c605041004df983c608026fbc4ed0a65) (q (ReplayFast.packedGroup 6 0xba47ac8e4798360b0472383ec9edf3aec0bc87ac86ff1c3c385843f048a34a41bf85b11edd3d1e38782851b1e3d1c1be85cf03921ebc42f83c703220f143c58439022a0d527a3c7751b521c3c1428d8f183634a41bf8f47087210dc10d82e91ee53d1e3ba8da90e1e02a4385843f050a363c60d87090782073c68581111e8e0bc417982e91b561cc417e8e471ee70fb47acc78b0f55391e20280dd01ae13c40258e471b353d1e75d820702d23c262d687ac86ff306c1ab837106ee0b041bf843907da0ba410dc21b1d750dfe387870b087e09141bf4861822205aa384c2851b1e0f1c1ab83c9061e1c2c21f824518361c3c3ba83771b520b041bfc30305ae09cc4318869126a228c48288c51e5e3d1c23a41b18362016c02b8f731b0906c60d881b3994a03fc69d41b1836236847c9837f1b5e3d946c28709048a21846948f8f1b4a34ec0d98091103223dc433827106ba363c7ac8f8490c31c24122836104e2218449988151e113e3e38884471f1d3e4e3888447183600a4018802d1b36342c37384b708d211ac2898509090a163475c4f8f89823bd27b9cce31e330bb473841b180ba0dfc6d78f651b0a3e3c6948f1906fe01747b28d851a763cb404881b11b1e3a8c46188f710ce3d141ab8f729f230dbc1f64f8f887e0d843838f451e533ca44614f659ce23d3e17685d599c603e469d437f8eea0dfa2e8c51508d10dfe6d4837f1b0a016c7a78da10b3636942e88f651a76363c0d98f5901211746223870f183600a40188f031b361b9c25b848508d217442ea8f8d8a2614243284f658b363d327a7c37f1b0a016c3858f4f1b4a3cb469d80f901fe06cc6718ca50122000c78b8f5f9a5216c40b48207045e08c475d86a905fe2c4a7a7c37f1b0a016c79b8f2d0122065469d81b10352067c6c78d0b1a523d947af4dc18af236b21bfc70f1836092c6e08da10b36369413c827b1eee0dec1bf83831b36363c694843d006206d402c8091102e24d44588f4f080e0b9a2cdc4470e1e13042cd4dc184961c3c02e827b06ae0dec1c18d8f1a5206947c6809100063cdc6d285b102d620d449088c11b813e3602e881b1f17228c4628dc19b8236ac7c4c70308e53e1e7bb8f8685870ba416180af055109f622284cd0b2a1e6c13e84071a953dee39684cd1ef53e1e6cd86d91f0b1dd46d44f838dba36b27c0cf551b493dfe3c483ec9efb192c3534f7b8f7e36927bcc935120a1aca7bbc711096e3d727bacf4d1b1d3dae38884470982121477b85cb1ed53c6e78d8da49ee706546d783c51a7606a468583491e931ed46d643438efe36b426685951e9209f41a18d4a9ee316841a4879a9edf11d445e8935120a3cbc3d54f6d8e621d8a7b5cdad0f6a36ba7b4cd0b035234ea7b3c8bd1d453d961be8f071a513cbe3be86b30ee23cba7b1c37b04f53d8621e803108b139960e08e649e6b111479a4f3b8f0a3cea7afc5cf1cc93d6640b893511623d647af84b71b3610f4018845908ae3c542ba8f570ae213e46d68d0b1b5e32941a48361008e34a40e08ebc9ebf1c447af8daf0f723bdc6d64f5f9eae366c7aec6e70e593d6e3e48dac9eaf10f47ab4f5980b6091440c88f710ce09c438287711b553d5e01884591e2a15d47a78dad0692342a7aac7bf1b5d3d4e412884c854f0a9c1f64e999d3222c27a8c0311e293d3e01884591e2a15c46d686e50f613d363eb8da49e97082469d4f498efa1dfc6d686e50f353d1e2d687a89e6b013c79a4f3b8f3615c42ca8f3a9e8b091438582709e871c4c7314f418f5e1e1479fc7cb1b593cf62b885971e7711646cd4f39849609ea79bc029006200b46858d9b0b2e11143738f35899a11aa799c1b11a753cc64618f2904dd3cbe3988daa9e5b206c791c8a3118a3a8a6e0c2ef1ce10b361668d3b1b82121c7968c4f00e2368424b8da51d263c8a796c0f90936338c03b8da09b830b346e08c4f0fa63694795ce93099e3c8e6d687cf1b1e3bfe0e880a09b8334ec02a80f919c601d403b8d851b8236841448ea79d4e24cc486872889b3002c00d86f10b2a11aa166c0551b3613646278031094e34ec07c8ce300ea01dc0398d851b82368469482891e46067c77f42c1859a0b041f647fd9c8a22f226ccd9b0e420154038806d00de01ac6e08d291b0a338c3fe80030076342c69d82090342363c0e580a109b23b4c792c7c71b5924be49788689ddf228c4624ed38016005c4fec599069205520d0c24503420d6c14381671dde09c23fecd9b00e23684246806b19c601bc6c2806d1a5237046d4872100aa3b4c1438d8f0ffa329469d82091e4e028426c89fd1c5b1ef46d749fd80aa01c46d0806f1b8201b4694848d00d6338c69d82091e4e02846c2843d0016005460d89fd087210dc10b87c71b5a38b42d68475117a0c0449a8f249c5b38b431286ab0b2216646fc4e2d8f0a006400d86190f5a0edc3cd86b50d6e19940ac49fd848a10f402a800b002a0f241e38357061e0ddc10b89fd080a0fb416080db060613c416b84571c5a09ca794c8f710cd3c9e0ca81d10396369468585b1022205a23fec43d09f2115c3fe88ae9e4b22c406d84f108ad3b4e2468ed31e4712343944f21859e036c27885151b3600c422b4f1f801600543678f1e8b930b3c2e44f1f9b521b4c1678d9b0b93145406d45c38b92170c3284f1d86fa36ba78dc1b31a75) (ReplayFast.packedGroup 6 0x20d445e8935105204440b4816b04460d5c095831b078903b63878c4f1e6e20dc6d087b51b0a1c2c12282f1087e00640058015183638040fc82e906ee0dc439f83ed01da0aa436287a885d3006400a83c5078e1ebc19c84370d8a0b041f682e90551380660d8d0b1c021cfc7658eb70ce237e421c8405079137de3c287a8906f313c41b80730ba920de0ca8da10f6a36143858c4f05e210fc02a800b1a5201fc41b8da50b6211d445d893311d234ec0ea87b19eaa369434d860b0f9215c46d686e506921ec241bcd29032a10fc79b81cf1a76342c08880ff194a20dc6d785b50e0e0d847864837839e342c0888d3b032a1c2c122843f0e1e37dc70085ad0c22185430b81690e5a08c441b8bda9c031c3c42f87af1b5a1ae439684cd0eea366c6d485790dba3cbc70084589bef306c39f8ecb1d6e19c46e0c40d1bf120de37386e51b82366a3dac7b5189d0bc66d082f11b1e3d34775806f00da01ac67180551b1e3d340ca8d851b1e34a41ad81cd1a76342c10487710222059c6d588371dde3e223a0c5b10e811eee451883685e336846278f751b1e01543dd80791b0a3cdc799828505e11eee79b8d8f00aa34a43dd87b51b091eee0d287ba86ff0dfc79e4a139036228c4628471887e11c248cc073116f17546274741887e0a143a047bb850a024474e809e8f6b01d42ea47418e16391c04fc35b1e89000e6d38003189e027c38884c50f763bdc050809b1b5a06540e281d10396011401f8d291b4a342c69d8d9b194a284c7248296825b0734089c0410131027e0018c4f1b4e368421f87410f6a3bac04f80971b4a13440078029008200fc6cd8d0b194a15d40898f43025a3614034870b08ea22f449a88b11bee1152089c003189e369c3a087b5012e0104685809f09a2366c7758da51a52067408947b59b4e000c6278741032a07140e888b7013613443da48b78006313c6d38741038a07440ca80450f6b044c6cd47419b1e1d043da809e8e83363c6d087b51b1e1d0470b8d28911301a44448f448e83026c0208d0b022200fc65280451b3600a4033843f1a7603d467187750ee23c646d48dab1b0a13e436c8731048a115c45b88af11ee24cc48c87fb0e8202dc0044f0f8496390a517c1bf01391eee6c78711098a1cb43728dad0f761f446d247bb9b5a363c2cd87ba942700a40228f151b3516ae02080968b4f169c32185aa91133c8c43443318412338a113c6870d4d065e68581971a7504b62d685af1e3a0642089cda50006313c6d0843f1a52019c2d88113048a1c2c23a88bd126a22c43ff8829044e025c0148041007e342c65281110aea002409680bb08a9089e2d8843f00ce11d445d893311d222f449a882903963c9c6858d3b022200ec2ba812d044e182a089cda11b4a34a42d880671b4e000c627843f1b0a044c125871304f6072c1ab837b1a1636bc0888f0e852f00dc088857503da04b2089cda11b4a34a42d880671b4e000c1c7843f1b0a092c389827b06ae0dec6d785df0e0e284c46082970f7224844368dad106a249c0b58889022604441988d0b069228ba78bc44508d5391e79484749c53193432585d89c2f071c7a64df789f23e1251dc8b1126a01a47b349238fae363a417c03f01351eee3dd8dae8f6b135c7a6478b8e261c262688f5c8d6300ec2ba811108b205ac45786ad926620ba001c0031b4d021638886cd0496390c396837b09823e02001c0851f0e000a2e8c35b04e1136e222804b0ba1000e0018f1b032a02143668f331b1e34ec07f819f035232946948d0b022a0dfc0238f3502aa366c1a48f8286ff165c2cc8f831b350dd61a485990f35000e04280031eca36141428d8f1a7603e407f8ce3194a0dd46d28f551b4a368402e86cd0d621ab435780810e1e1dd43968da909b61dc436b8dab1b5a1e147b88d0b124634a41be87aa86eb0a146c78da100ba306c3c58daf0e1234a40e4837f0e1a36ac1ba83c7078a10dc1fd87ef14761ed41348dad144e0cec17483ec86eb0dd4215836f05d20fb421c83c9080a1cac70b437f8d9a1dd47bd837f1b511e2e366878a924716c4088847502d2230c10388f71d76248c16b87648f171c3c3ba872d1b5213341bfc6d91b35000e6d0805d010a1ab41bf80031e063cdc6d28d3b01f23c5c7af8ce286ff0174048837f10363e2c6c2437f80ba0bc67968090836713a429c41b199c603cc6524085810a06ca044c7310e8102161bf80851ed63e02042c1b106fe3ddc6cd8f651b0a0a146c78089010a02043ba859b1b5236947ab88b711ee2464484886705e2175239fc37106ee0b02178c71118360bc421c84370e7e0ba41f683711eb11cfe10d85d705e70df43d642f18152166c7bb8d9b087a1c44122873f05ae0bc417982e91b561c143988f2f04e60d5c1e083c70f5e391c2eb8e288e7f0c0c29882ab1b561cc439f437f83623d946c280890116021469d80f919c60dfc6d08daf0e163a8c46188f712461dd43b88da91b561fbc7b6437586ea0dbc16080a91d760c0c10a84390ee238bc1f68df705511c26385843f048a0d842da87071186230447b892110ce20d4139816d05ae081c75d437f815236841428d8f18361c3c3ba8da91e8e36941bf837d0ee21c2421c843705fe0c047178ebb042a37dc3d582a90f160fb2384c7751b5236ac39882851b1e0df438780a9087e1c241e08f6f05e2))) (q (q (ReplayFast.packedGroup 6 0x1f438f8e4304f20db417682ef023a338c29c80f309de3294025802681db313c0038003094e366c24d8da1090e1c94076844500061c6c242807719c60b3407986ed09b6329240cc007090e313c00184a71b36126c6d084af1b4a20646c748d791f6217e49b88d69033111400187cf0f8a36b46d784d90b961c6c24247bd887a1b4c789477f908210d2003c0070df71fbc6d2456f887e1ef208dce830ca2046c2b7437b8b3a3b32179c2ed11d109c61ab83611e1e3612003c003000e1dfc179400785e6313c45d8763000638b400382f30df634a403d88bb189e1c6c1be89051231001e17986fb1a5201ec45d8c4f0006205c40c837b126a23dc6c288b110ce091437f827106ae3994685802d01da01ec7328d0b00061c6c003885f096a36b46cd86d10af2116621e84588df7244c6d78c4f11761bec00187b71b5a3c1c0488919005a1b0435a83751a15244e62786fb05e61c6c78389188df70bcc001881b1032228c47b891310ce0dec6c286ff1e0a3bc46d783570e36217c6d686d10e510dee40d88a3122622ec17984470006092c03e871f090a390c25a837b1b3636bc36986fb0e5124661798447189e000c0488031005a3c0c6cd8d0b096a165c66884850a2a3c7c16645d1848a09c22cdc2450dfe1742179c00305e6166c48ac5cf1c59166e001859b1c590b0e39a82c29217101c1f6490784ea1c64176853685e703b42cd82f3117524167328f6890df09147c482df1e61166e6d08d29189e3c1c43788bb189e01740018091006200b46cd8d0b0b363c92474c2ef0a6d231e37e8ea8917712c46c74899989e000c00a8f1f1e420b32437cc4f00ba206c45188c5000620ce37e84728fdf1f4c001473f84961cfa3e4c02d035e02423dec5b108e91ee63318485002e13a43428e1a8ec7016c3b1824b1b091dfe2e58e2c8ec7016c02c8d851a521cfe1bc8e428e1302b432847018f8a36ba36bc7b71b5d166e3c286f11ee1162638e8f6289631f54001437f90363b0439442f18f6e36b213ece99012103b66d780058f7a000e6d3827d0006121c3888ef70dae001400180ed05e209f41c7846f0bca12c4463890110de0a62002cda70006121c13e871105e2313c0388ef71b5a001469480071f1e36bc3dc8da4800b369c001848704fa1c4477b8dad06fe00140328da70006121c13e871105e2313c39686e31b523ddc6cd843d0d721b3477b8dad00e216242cd87628daf36b41bfc7c91b49044e0e5811285e300141228da704fa1c4400184871dee3ddc3968dad1b361b3435c86e30ee210f42528da91b563694382873105e236bc3bf87ef06fd162600282451b4e09f438887711b560bc438287311b5e09c43bf88690d66228c485452f80f63e3a1a1c5890ca102162978650800f111c03d85d7090900166c28343189e03b46d3827d0e22000c2438ef71b5a01f4125827b06f636bc3bf835704f20b5c22384850b5a398c694878b0e5a02146cd876b0dc610f46d58da90e021cc43b2891d123e24d4495890510661acc00280070f7205ac6d281951dd50d0e13e807d1b4e1c440768e631a52016400184871dee36b4125827b06f636bc3bf835704f20b5c22384850b5a3ddc39680851b361dac371843d1b5636a438087310eca247448f89351256241441986b3000e02340b5427d868601546d0843f1b4e09f4627806d00de01ac6948d8519c6091438587090e1a1c3c6d58daf05be16d41b086d68e13000c6d3827d189e1cfc6d087091b36122c6d2883783a23baa3b1c3611b5d1cfe1a1827d189e01b4694806f1b0a363c1ad8da1068609f4627806f1b0a1c2c122806b19c601546d387710eea36ac6d482df0e621cfc139427d9b42000c2478d9b0932369413e8762900f24d448a476386863684001848f1b36121c24c8da509b236b43e58d8e8daf201c13945c18ee214da29dc4e90ca114de29b864b0a750d0e6d0843f0006121c6d380ed0686369424c848b0b82313c6cd8d85008a1c24034870b013a1c3c0ca81c5039636bc6948d0b0b5e04441b0816b106a248446084768687000c243827d1b36123c77f8c4e84fb369c00184870ee236ac3ba8da90e621c0c21f84450dce1cb436087130e1e09f46c28daf1b5a09143f783430dae0dfe35989070ec624ac48f40ed9b1e000c2438da701da1c3c1bf47b18b2a189a39fc76510d2228c49243398dce0ce22e3c6891da917060018da70932122c627878b1b350dfe77b8f3e81db03b46d743398b2e3cd2076c7c11b1d01fe49d889907bd000e00180ed00fd0bc62e587a881db01c462780770ba901fe00180551b4e368421f82f100fe01b4037806b1a523614671870b06723bac6d285b108ea230449088351a7608240d1816902da04441ab80ed1a150ce67a58f2680ff369c001891900fd03b61e283491eb501fe6278d291e0e1ed469488371b4236143858c4f05e210fc02a807f1b4a16c423a88bb126623a469d80ed0f62342a076c02d05d101fe3da8d29106e36846c2870b189e0bc402a8f371a7601fc6d785b505d2342c7698f4880ff34ec62780ff194a3cdc3da807f1a5220dc6d08d850e160bc421f80550016005c60d80ed0b5a171c2e08475117a230c49a88f71162219c1748d0b06fe05440aa81fb0672194439f83c7086e0b042748eb68e7f09141ab873f076e09cc16b830285d310fc23a88c11242) (ReplayFast.packedGroup 6 0x21b2411c927104522064988886901724dc4054803926e200a434c9371195206649d8818814f24ec05348659276223a41ac92b11a50c36499830c8ff724cc3fd478392521e0a359c9090d6518fe47a863e905323c431f481d91e618fa40cc8ed0c7d202e477863e87bf22741ef4809913e0f7a401c89b07bd0c36440830c814f20740534009900600223fdc7fb0011201640280088fff202400447ef80c63e223dec1cf1da51ee60348f44871b111c1c647b784923b3a12ac6db04a91ed60348ea28ec70a347404725888a3342383c07b10151c0603a8e6e823b079c08e42a9849a0aa213cc24b04f109de125827683fb078c0fe41ff83c607fa102c1e304090996124826484c70924131425f8492097a130c24904c109d6125827488cf1114233446d888a11b2242c44709090c66127831884bb092412e421983ca086210fc1e5043d085e0f2821688d311142344465888a119237dc0791e850b0e12682c28daf01d478c45d780fa392a2eac4451cad172e3378e2a8177018c0348cda800f143c2344005804e1b0c13c4003800602ec6d0800500d236142ea800685d315942ec419782de009a05dc007000602ec0cb8da48363071466940bb8176000c3ec87c30f9a363c6d78dad0bae39b205dc1b11b1e001c694800305d2019c05d8da0896301bc12582ed04f10dde322853885d3001400381b11b1e000c05dc2e901763692174c923036306c46d282e9000e06c46d281d11a52019c6d084c3014106c600381b100aa3d520d8cd291b0a06c41bb86fa8707128c3de437780ca001c00284c31dfd06c60018d8f036234a46c28d8f000601940028007017702ec38042f580761ef2174c007000a000c0cbce2d0177130c22385cb0719001600380031b42001424b848d05d23692002c003070602ec6c782f5000902ee00280bb0006368437e83b50746065c6c2892f1e89065e00187d906ee3692002c0bb1a52065c3f78da5017606542588d8f000a36bc00187c70dae16646d646d780061f1c6d6878506920dd41e481530dd610e433987ea8bab12c46c780551c59171e320859b8c8a14d226dc6ed09b516262158e1c88d70c6c0aa40bb800602ec1c1c7d31b4901560378054817702ec00184b11b1e00146d783831e49115e45188688707001c0e680410b320d243c289fd02a60dd40128023081a19cc35a86b702b10dde3e28daf0e3a173c1c18f4086e30a1c2cd433186da0fb205dc0030fa6368400380031b4a02ec24682e99e56366a13dc4e90a3902ee45d8da504f6361468580031b420cc46948f25000e074400186fd1d26366c01d80bb06c236bc69d82e906ae3c2205dc0071d26366c01d811103a2000c7888daf08d60dc41bb8245017505b610384731e02059a05dc003000e3a4c6cd81111e2236bc01d86d303a21bf421f80bb08e622f449a88b108ae3cec2c486eb1b5102ee001811100761b4c37e843f000e306c18d8473117a24d445887ff1052115c004812b09e202ec0b64589800e306c27884f902db05b4652446b80061bf469d8f0905d10cc66d282f580060cc400381d10006245417a433186fa38b217ac00700da0644007809685e73a5c394427b9176000c003806f00aa36bc1798007117601bc6d0800303a209ec243848d013a01146cd427b800e22ec0e8806f00aa36bc1258d0b0006368437e8c1b0f6e36b47498d9b04f634a408885b502d23c441ab8275078a0f1c1fd833b084e0fb469d82f5066109ee001800700de01546d787b71b5a07441258c1b06f209d413d83c5078e1c641fd833b084e0fb417a853683631f646d2416d85823b8a076c64d0bc5001e0018c4f000e0a446c780ed00ba1d8c6d040ed989e000c00382891b0a03b4125807d0e3e3d3c13c40ed8006313c00382891b0a092c1488d8f08d6313c78380031b421bf421f8c4f093603b42d68475117a24d445881b1189e000c0038da10dfa10fc24d80ed0b5a11d44608921106a0a246c285d50b5a092c176827904ea1c641ab816d040e171a0d8c003189e001c14481b11b0911ae694837900f209d417688b68363002c03a8899036103b60768003189e001c1448d8500f2092c1488d8f06f23d3c13a40ed989e000c00382891b0a1ed46948003189e001c1448d850522363c02a8daf01da0bce3e18da481db313c78380ec85e31a34138c4e90a65043e125827b04f20db417340ed989e000c00382911b1e03b468581cf1b4210fc24d82891b0a01546d787071182248441a85b504961c8460d8941148a13742cb804f04e209e413a86b506ae11b40b5810f004e0544166c6711dad09c60018c4f000e0a241798d8481db000c6278007051236143da8c4f033204440018da1093610fc00382891b0a092c1488d8f00aa36bc38385b51182248441a816b06ae241c13d405584961622003cc4f0006001c24384a7093612bc6cd8da11b4a1114076805500b601646c28d290e3e3bd2076cc4f0006001c2538d9b088a12bc6d2849b1b42121c60d881901da073c2cb804f19a211ac35c86b50de236b413885cb0dad09c63dc862281db20646278003000e129c6cd8445095e369424d8da1090e03b40e485cd00f6121438d8daf0f620bc2076cc4f1a1620640018007094e366c22284af1b4a126c6d08c1b1a5204440cc80ed0b5a17142e585bf1b5e09c40b58835124221947788d850496)) (q (ReplayFast.packedGroup 6 0x249e2938de8924b00f436a8729121e39147278e911d1a13c41558ef88d3301ac01f8c21090e12fc26584d31bd237846f788ed1242372425882ed0d861a62476c06b115e0bd468a80970fb223ae0e58dcc91a7215412b48c18dfe22fc04d80971246243c4868e451c1a24846f484c31bde0bd468a81cb037e37344988d30917f00fc41ac1a1197d1ff63ec8dcc88d700f422c82570ae211aa3e1c6ff051209ba290c89106cd146e28d86450a411cd601d893a8d3309d412580a90686164a17bc2f711a5164e13a8ebb085a086a1a1c02702fe03c20d0c92f1209059e2c98342817704440cd816680ab068402a80bb19c2130c49b8ce48adf019c2b742c5858a1cd41c6460b8ffa1fba02ac055017711bc05d857780de23b22a4c5a108d90e3605582a880ab0684001805501fa34e42618d3c80ab02ec0d0800301fa34e42628d3f19a61f0c02a8d4483471eb465440bb871a336c0d08487000602ec67284d70986133c6738ce119be068c49285490da6249c3da454989e213cc77182cf19d1068e0e381d1198e222466e40bb871a332c66d81a10006179434c893719c202ec3eb8cdd0a922b8c66385b103461aa452a45498e16121c0ca8095038a072c6638cc30b6211d445f88c1106a23ac30585710aea15dc66f8ceb0de211b42788548926f068426287d319cd0e361c681a1098a1702493c8bf106a22f472284530a9215c43478624871b06840018ce3128234944938c7f000634341c681a1099e121c00187b5118a115c45e8063087e03f44788d371a2e24dc01f88ad06e2005c69a889f0f8e350a49bce451a1633f401d8e8909e213cc49b4a4589e63a22493cc7f032a018c24387b51182231477684571a1207340e889271a5a29146878d9302220d6c0b3492781fa249a692cce30342000c68484c31a7203f40014d0d8006342607e8d3c9283338c001806d1282071c0e28db10faa3642671c0030fa60e3263fc0fd1a652b8e0368941915a23c249dc57508a924de6a08933859e3b8a492c92518fd0dbe1b78190926301941b849279a6a0dc468b492594762412490ce8f0f69247e37e891988e63a3c4868922922b1ff4482c03712091b7636e84589227058423a41a183420282484c0450dce11a2468c06f0139166e387872c86bb01c404e41a18b3623441ae8927034224cc01f8361198e336c67081d119ba22242e08ce691a3166c1ae81a11266249c2e0803f06c2000c0e888d10006242407e8d351a7e34cc444c35b050e2222484c00301fa345a47ac3ff1bf1234607e8d388f8b10a410b459b86ba1f146708927198e33942d881a10b351f161ae81a1124e000c29b89fd11a203f407187c50ed62dc2468cae301fa1f166718d388f770c4408e435d926601c441741a180060d7449388d1039a07440d08003126203f469b84891a71068603888bb1186246469281a1093e0e3607e8d3e86bb000c1ae838d0b82247a1c6c0711176244a1b0c06f01350d761b0835d0b810d861ae800301fa23d21aec93309b600fc493800300e20e3445d88c3124212144fe86f70d6a11a428485390d0a0d740e680fd12290d760ca836103a23a4c1c587c50f76151c07e8ad51a6a0d7469947bb926e29141048d0c86c324ec48a89411212044410483611b6236e434c85b315e50d8602f84a91b6636dc6da873106c20b7c3b281670f7624920d0cd8300c234246cf8d371b1a044410481a09a4b34b424f8d2697bf168c3268518925701bc47447c59a5a34943e28d2e91a3234403888bb1256367424f8db08b37000c66586990b362f7a686c7cf1a85342e030824519fa322468b8111006602944004ce39a7a16c468b4cd39a7e1f6469a4cd18b423842652c0711175313e38685369227339c48981d11d2633743e78cea983713ac05940099dda0022522cd2d041234fa4fec68d0431250669584a91a5924ee68784a91a1924de69282091a690d761ad835d1a5d24d627a8e90926723c4001493199c2122466f49278006249c01f88f191e2332c07b8c88925f38dc491492b895212746cf492992461b4c01d890f1c8a1162493c06d0135248e369872892431c5c242491f99ce124c670491999ce127c66f49159a7e12a469e491399ca12a467349099b0e12a46c449079e521ee2482c4f51d11240608a88ce91ef1924326853491eb34fc2498d3891e71a1c70448f181fa040c63f48ef9d0a1a141bb48ed8a6e23a617788d38e3209e2468c8d11b4612246ce48d1893a12446cc412b825620ac00448cf831e0644216868d1c11232e1118a9e91871c7c24248bb8e2212122cdce850d0a166a358c19d0d61046e711811a82d3019c0b441a18dfe068245bc1e31c2921be1fc8dfe852f1c0c43741ab83560a5a3a0c0690e81001e2228006916301d404d48ad807e025a451c06b012d227e0e789fc813f01a404f44bd848612f244ec23f1d6107ce0ee81f28417077c105420f83be083a44dc6711c610966121825884af090c12b41f583ba07d20fbc1dd03ed07be0ee81ee83e307740f84453887a114a22ac43d08a9116e21e845a8423077c108420d83be0832139c24504e511d621f847484df091413747f18fba1fc223bc43f08ed0bd625182f490a722b44294849915a212241ec8ad1079226648088d08fff228c3ff481b9146206a402c8f71009223e47b88c2910f249c467486d924e) (ReplayFast.packedGroup 6 0x37a43f788bd1c8a01bc05e8d15007e026c0ce84d509a6132c6f88def05ea37820d8c6f504c1067600480b9017615dc6e440098176372403780b919f6002465f803f013612fc1b88dec801302ec6e48f0f06ae01bc05e8d15017233ec0528033033a12fc461809b014216b40228043032a05f46f08dbb1a6210f4121805f022200240b5419d817233ec07b8dec8177164c6f780bb017a34543fe8df1033a01b44758de1007615d40d884d5098a37b46f487b5117a391422c84550d9a1b8427a8dbb197e010c34cc2c904c106c60ce806d017233ec04d803f0d3106763fe8df10b2637bc05d80bd1a2a34c40ce8de900e21c4426288eb090a028404d8de10d1200a4021803f0aea17746dd8cbf0aca1b8458b81b104fe37320cec0bd1a2a164c6f7819d022202ec05c8cfb0e1616c40b482091af5200603681c5012d1ff64588593817602f468a8593099e130c26984d71bc237a46f68df100761ed445e8e451c9e3a2448284f1197e1ff477181d1038e37344448d308ffb0aac1648dbb050612f23dec04304b9164e05d8267017233ec77f8dcd0142071c6bd8d31071608241ad89fd15a102ee24380a10f7a36ec2c98de10dc2121c3fe8eff1b9a09fc05e8d1500760c9412b88550d5a02e467d8061038e35ec698820906b602ea3dec0bd1a2a164c6f0803b087a121c3fe8eff1b9a02e467d8061048a010c04d8e8b00e234c46bd8de902220d6c104848d017637c441886e91002098405282c9197d164e24387bd1bda02e467d85931b7617542878699997e03d607a8d7a8b2702f468a84870f7a37b43fe8eff1b9a3a4c6fa804500721b7c13f85931be21b9c34c8007197d1ff62438def0ffa37c424b84a31bd237840388827808a026a3fec7bd0ef237b23fdc7ff118a11da3dec0b919f60dc607e8d7a817b0dc46f48071017a37bc261812c8963393c1cb825686e302f46f781cd00820e046e4837101410e06037809686e302f46f784d71be202e467d80630dfa121c23988c508ae0e040368d3106e237343de87c71be90e0605e8def039a16aa05ec041017a34c41a1c06d037e025a0d5ce4f04ad02f66bd815b0bca010405c8cfb041202f46f681ab1bd2177c2d887d31be213541b080a11b92072c6e6838b06b627f456941ab817a37b40208071118102f605c80fd19f502e603580b91bc223ac6f88343197e011404d84cb0ffa37b205cc06b017a121c1c08dcd0962372405c8097039607440e28d7b1a2a37bc69887fb117a209c45a882b035632fc1a18df1098a37a4385856e904f0e046e6806b0172025c0e58d1503a237bc2ba803b017a121c17a84591be21b844138dba8ff70e046e6806b0172025c0e28d3103a237bc0e58d151af602f42438e451cb220d40d58cbe817312c46e480bd090e02e40148043008236ec68a86e1050637c426b84c51bde37a42ba8a3b08b112c61c08dcd017a121c03586d709620bb46f8871f04ea1b4c6f4835706f20dcc69887fb012e0034078882d8d1a140a3fdc067087a072c0e88d151bde16c43584381817a121c05c806b18421fec6dd8043104e37c41a188ed050e32fc6e484b105da1ad438f827504c2098c6f4830f058e0afc1f683811a62019c2a98473122a37b2413c043017a13543748ded04c20b2465f87fd820635ea05ec0b900d6028404d80290086010401f8dbb1a2a32fc37080bd036237343fdc28d04fe37c436b8dc8836307440d88def1a6235ec2ba81ab1c92116205ec06b0172026c0218dbb01421fec6f886d71b9209fc6e681d11bde127424580bc8ff70a342518dcd03a237ba05ec9271bd902e603580bd0172378402284cf013502e605e80b90052010c020803f1b76345465f86e10d32121c26184d709a637a46f88ded0dfa22fa34cc0a11dfe06540e38dcd1af634c419281ed022239cc12b41319056216a05ec06b1bde1ff468a88b11be21b5c6e488eb1bc200ec2ba80b9008600fc6dd8cbf0dc224bc0508195017a3734192825710b620ac34c8130817b1b842ba803b087a09140d88d311af6044403281ab104e20b441587fb10ba22d474680bd08b524be24384c508b228ec6f440b980d6026c24380b891d70114268809a91631f4c6f747fd80d6010404d8097090e072c05c8dcd1bc213443ec8df0817301ac45180b91be21b5c6e4809b098a135426b8de91bde35ec3fe8921115e20d468a81bf1a62177c2d888eb071e0e2c1ad8b0c906b00ec2ba845508b213c43708ef9059236ea3fecded020632fa05cc8a3087a0d0c3698cbf006e23b43fe8def039a07440e38d151b9a34c408888351b920914032837110c6391440080b91d2120d647687fd1bde0d0c458883509a637b2476c6f70dfe12c46e447fd86861ff441a8dec8ffb1ff46f4806b118312fc04d47fd91461bf44768e8f0ade34c40e287fc8d3307b46bd45939d261f3c6fa43438b2602a401f806b0136121c4978dbb0daa1a646f08445099e12e46f78de90dfa1ca44868e8f124215bc6e48d3104960bb41a182748d3324bc6dd806b007e026c24385930d3237b446089251b921bdc258492f80d600fc04d84870b261a646f680a90592036c13086b508be12c46f088c11b91164e054803f00d6164c04b8dbb05923b7c06d80d7027e10143388df88b2701ac01f809718420a341418dcd1b92071417685928d3301ac01f86990135)))) (q (q (q (ReplayFast.packedGroup 6 0x168a6dac40d1c6a14446a548cb8c363662404c6151b311d4e40487531bba378472d88cb07fe08041188b1b17b60bfc5b98e57053a19cc6fc811f027e2e541fa82530f1e38c46da82b49cc71c7413b4e5b84622d1272cc56d0239395e05a80c51c7e2f5a725c4011a1539261ff8d0a8d4715343514e4788021faa721c3fb077a10ea71dc07504e938de30d86a89c630fd412983ad066938b627780b29c5704fc0fe4e1d8dde098270dc37900f2394270bc3fb087520266ee88091bba360c1188229148d385603c82749c230fd4183839304a60cac6da82bc9c171bbc12f48098452088c500420984d2106c0ef83df1012224c43f82089c0309a41704dff8cc23b92696c6611a5937d61ff8eae9be70f641964df190f2211c0fb4def8de61bbc3f64ded880237a63aa8d4a9bbb37745728de18cca3b926eec7f315cd373620687ea9b9313a428b4dbb881a08026dcc2bb065e36d644088749b53047c2be4d8d8d061a9a3a9cdb51b52102c6c6824115c91d2e3a9874b0d9536d66d4830115b136ce33983fd87fa36126d4c301152b08bc6d48d83152936be2058d8c9b5b1bb478b4813902623726d5c89706cd36a61188bbe952b088c54a4da79126213a6d2c71904ed368e2b4811c9093212446e420986c6082417048cb8462232a6d0ce350ce60b3c3f54d9f8aca176a6cec4810d95366e134836497531e845d44d998cca363a6c8c6830c2a1a926c7c6850d49225643f88949b1b19946c2c7570fd5360e3338ee49af71a1c7094d438e7213fa6a0ce830f3534f609181f29a7705346fc45e9889a17a46ee45878b0e194269bc66711e934c6183807e9a5b1a0c6964d2f825207da696c60d0d4934ae38982769a531bcc12f4d27904a20e2692c04d04b93456374825e9a1f097c12e86b5001609e2686c6670405342e21283bb0875342606280e3041e39ec67ec82310a10be6215833105f111d602d84990e16024474a847499f71ba4021826082fb3294262817d013932962628ca4924f01cc705490b8e1609ba476c79b061e242a3e1c8d50b05021e04380908a571bfc02d87c30ba20c1c20c82e510fe2022004c00911da14ac4934ceb84fa3c521c1c02d0f923a641c146dd8af21b72057c00d015e396c13142f780ea0bda674c31b04ad339e03f887105753396025851308d1338e01684a505e9337e024826082db1bd40b64cbf90ae095a63dc04d19bd11ae370846a92331a2c70443198f120c6205cc6f500a202e2460c00b04c122fe02584668e0f1bd4028846c8d9b00c404846c58d8a1adc3cd45cd8b9a12d446145d5809a0d3442d44c1868e098a0b6c0511e2d002600484c1197d04c6282850b025717142df8650801304c46f8816d001231ec0958487095a126c25784a71bda37a46f78de10096143c67185d508ce1b3435a86f11b7615c42cb87071bea00bc68a8d3106520664088812f825e095a095c9191bd2230467d88bf0255338e25980069233002463d805d1be604c46f886f902da338c02589191bc1338e0048c7b00ba37cc0988df102da338436686d50d3236ea670c6f91d4d334637384c9000d24de0278cd0800f012c003452d8dce24da042c52d0109337e3748cdb868a098a663c327198d334e3708e90998f1b7c12b49358dc224d2098c779124d04be098812e998704542814c7f8e0a09ba610c92110292c3637384cd0e5925061c5835b161124be33287ea924f37b445fc00918f604146bd42d180fa043a0b6cdf3001231ec168816d1be2249c65f80491b760a0445f8dc8924f05b46f88009125e31ea260c00918f603fc6bd436d8e221304396416d801600340048c7b05121be4148828f1b9237346dd8051009a01246f08d15197e129c1b68de902da34c41bc827505da25020b6c00918f601740cc811101e633ec176827501e20d5c0b6436d801231ec493894085a30b441b68cbe95c701e405d4ad19276043c35a826304c20cdc15f82e707da0dcc13a494181e633ea49dc2c7067e097249bc4b708d124be3bc81011bd9249e03b800918f60a246e482ed122b1c7c13c436d801231ec61081011bda03cc67d87791be20a24148828f1b9237346dd807505da09d413c836d06e61ad41318261067e22d615f83ec85a3002463d82d11b760a046e4828f116a37c245fc6d7117e33ea476ccfb1183002463d88bf81f235ea45ac6d719f6002463d877901f637b2168c00918f622fc6e682d11b920a2445a48bf801231ec14888b59be20b2425f42d198420b4416482611dbe1ad435b8337021e0b9c00a827705520dcc1f642d1867e0b4205ec0bd1d210c9601d832504ad22c626b80431d150196032835b0ba1222646c882890b71bcc13148358dd21314415c7110e591ff60b9811c8b27010c03780ba897f1ba413044558aca3ae21b8c03d0dc20bd419288b905d6095a17ac57508b102f672280bc85a30b4412e419d8daa1ca2095c5271bd903d63708e8d1c76116205ec90f0e5102ee38986e901733ce413c82630b120982004c0bb1b9201bc004819d05ea378405c8def09460dc205cc0b919f6002424380bb1b9201bc0ce809b007e32fc05280431b76090c17a8de1087a02840ca8029017a345477f81c71b9a35ec698832503da017c088812a8013002465f80b901ea33ea1b8c7791be10bd602284cb0135002605c8cfb017637244958df30012) (ReplayFast.packedGroup 6 0x1fc12388d29e3b3f5418784030eae1f9c3c987971fb63ebc5578f45164e0fcc41283b11e393f6e0f281771e9a10b41f683890e3a0a8c75282789fab2ee42088fd5080e37a45578b5517d60e747ecc3f31ecd3f562088403155e3d141ce8fd49faf0fcc7c783dd1eae2d227eac3f30efd3d1655787571a960fcc7a24fd39602038c55a4fd180d601cc0ea4fcf8392140a27ec4790a6d06ce2a1844d09f903be346876b01de06ca7aac1791ea90d7e0ef8e0310f60d7c03f4f938d023e4a0cbc175032d3f36035809a9f9729ac0718a84901f203c4284fc982de368a764c0eb1d910d96047872705310b661ec82d906c93f1e20f820e9f5303a47d44fc596d62e945898e3b1f870e7c7df4f7381c6107c7b94fc1999e38ec6a34fbf84d2351a7dec87710893eee75d800b1d6d3ee609c8149004d3ede1d9839d14713ed60bb8f548a37117428d4fb3943a0ecc6464fb187620ecc50a4faf882610545624fad876628927d5ca5502ca28327d4c0e5004d3e9e51c8bb702be2b527d2c35106a601341304fa39336267c365473789da1cda7d0cd3b17910d7e170835f04153e7e79e83549e4f1934299464f8c8e193c793851c9f3b10542088ad4897f012425f4f9588263e527cdc2031bf2011c75b4f9984d233327cbcccb19ae0a3c1418c391f0a33327cac41116c53e4e071820e9f1f2aa41ee8be49e33112478c4e059c0a10d27c5c403066e22d27c4c04b08d93e1e070815b042d3e1603782749f070f641714f8188ba145a7bdc45d0c3a169a7bac14d04093d7e3368f5e86fb0df42814e578c3a395a7b9c67f041d3dc620a820e9edf152c73c4589882610445c0858917711a6602486989a77101469d4f4587ba2faa797c2bb09fe226443c4f298ece1da43654ed3818a3b4a057c1e9015d342620f8d08829719b40a54f2189aa0d82786c70b1e513c262498f449e0b1bfc7904ef180b63c32751c4991e113a7601a8f048707128c1c142d18e3e0b42670c49319c10b3600682cc9b431bc475143298dbe0ca269ec05d1e5d24d62b28e9c8fbf08dc7784783881636822e4c3f71a79021e015808686df00d449a40f5807a03d217ac03b05e9046608c836e861b012c2e44247848e0c320f0c7df0f05029e0f080a69e030fe47804f6d8d0a1a8a669c03d19a5242e034890a9ea312947a846dd80761b7270dc1c11c3534ee3368d3a8b9b01ec2e641f9808e07e2479c42911e5226e0f1889a9ed70ffc1004f558d1a3d52169c6ef05a515263788548836301440d8492f880224ba461c07d11851ede02887b69ed310a47544df39be60ad2780c65f1e013d9e32f877f1e013d96343861b0d493d8e1018eef01b53d7e6fc8203015204ea0a5cf3d0dde098c0a582049ebb101c0a3879906a53d6e1f884349d4711943388ea29eaf197474443dd8cbe0f727aac42f01de087a351c6630d4539ae735820c8217083c67e810a9e9f19fc0af820c9e9b05dc2168384977715343534909809e0dec6d6481d8eb6352a2f0c54f04f50f7606181f487b717ec5dd42d380920b4c132436b89d21944285853886d30dac1e9836887a30f741ed881c879f0f441e7881c88d73914727846a8a93013c2a4453b994a1a2426286e70bc2242433485650a753d2e01e86e108b13d2633484e908a93d1e0368115037e0642794c56f1e520192194c32904ad3c4e3768f129e8b01a467042f385e609ba76dc54b1db53c4603980f0852f01a414b4e8d807a1b847464ea580363a9277ec4c91e21217619281ad1dfa2172192c6e106493d0e42a86ad02d53d063698e90896712cc7884f3d80923cf279fc04d1e613cf637782d304c13cee0f181e51bb925d64b1822312e93cde25c809a9e6b010c7984f3383ca078c3554f318596387274cce990f913c0e2a580dc8b4301d41768f0289831bcc26041578b42055a097c6df065204ba42bc8570ec50d36378834c9c1f383c7464f2f891e11ca796c5950f353cae3888b0c9e4f193c0f1864703d2037406b804b0a2d3c961bc82749e471a041074f218d9e0a243944f1f96261fd4593491580fa245278ec8a708691d0624c87409e37069c2d884749e33111c2994f1597d61fd45e1434d898e0d32739c04d1ce53c4e263850d069b16542324157869a055a26fc445088e137a788c6ed0a1a11a20d0c49f03413c2602e828b1e113c361428f09836a0242783c867111e11da782cf0504a929e653c80c3167d3c1642e8efb010d21862d6835700b206644304f0383d207940784e7d8cd6101c73e40b98e3e01f405c4ddd84823772780c0c703e91d263a487510d953bd622584470bb53bc632c8d3c9ddf38d40238dc09ddb06040c380269ce70d347394eeb8e9e1d1c3654ed78f261e5c3654ed381160432767c42d0d1606242814ecd8cee19e45e746c18d821ad43cd4ec18cb208ec7444eb1885a05dc10b4eaf8d1605e410c4ea98d1605e42814ea7811e0432751c6f1126e3c5c0688204857b193432585dc85730af41e682b89d3b184472b4e9781c214f2076c68901da14f20d9c54f03653a261fc80c103e93a1633c867b15b9377611d823114c9256e11d895a952b157c2f6857e8ea71d4c54a8ddc9b8319cc6e04e8187e239b273dc673081a1fa26e6c6731b9939ce37982649cdf19cc70c4e2b880a38aa736c29d057539963aa85169cb7199c3534e578282)) (q (ReplayFast.packedGroup 6 0xd6621280dd0e960a740ee83f9018232346008c03107e21ec170835f15ee2b543ee835900fd0d7e701835f1f262ee2601c3f91eae3e3a600c0e315aa0e847e94385879a1e5c3c9879916f22a147ab883f1c062b145c084230d0208340ad8f2301c2211441188df018226ac4d383fb006a3ca46f480dd16ea30047e988d316e6154c29b891508f20e145be85bb16c530062128b63191a0e8458045bb8f46157c2f581650b750f3601a8a7d07f637a406e803507f637a45a48b29157e107c5aa8f93109a2094428887f1046030c01a8b29157e107c0718af9079a32325f9c35f107d21667de82b48e97107c2108af68e3b1bac372877a8e033154625828d18b11bde2a785390ed21b2c3a486f10a2d162641f84211c063e4a2b0c29d10ee0ad2218ca2516f218040de440f90d2208c27f810909ca3a5a12cc7a30abe048633f8e6a806b00d412c8757024109662018dc1069209621a8ca3f06a22a5a090c2fd080604843f3433b9a4e06f2090c403103a0482160c65d1eb90486180803502420d243cc82c1071e100c3f586470b110b061e3838f162628fc54b8bc90116180432e8125037a30f468288390142189426988251d9e340c0f88f9901ee3302090c4030fce100c40e8301048e1e645e4803506761e4c1a48b1316d60ee45d28269152e100c5e180c3024215846458c030581048654b81210fd505a675d800b1d590486322864116262dac5d2826908622f443d081210bae369471d853c8243081c0ca8d4f19fe1eb43d5870f0e3604842d681790dee35346a481691a310fae6e083491cf50d460928bc882eb05d44fe42598ce638d416787ec806b0bf4180840305560c6c3ab83eb081e09640f28701061e0fb41608fff057e0d448018d5b006a3232380c259081e0c0435787010e3a2c4a380c301081e1abc12c87010e3b07943ab8403103a37342c4470196d63f9c5d28f851f7d1abe7db8ffd1625096620783eb06021d5c20182ab06361c047d88c051ab61c7418783ed05823ffc15f8c8d06a200d669a80350db6096442c888d0d5e13c427c85491aa11c76180840f07d61c047d884030e3a2c3c50a8fd3156a057473f471d8602103c1f587011f62394c2eb8da51c763e1429b874b1885103e1f58301048e2c4c5b5840f0e3a2e941d082691fd2351a207c301048e39bc54b8b6b16260fac3ab840315b6038c7e0830f103a1fac2078bc30c8e030c1608c8c881f20743f58bc30c8e030c1f682c1057e322463e828b1d36309a1f5c7830602103c5f983eb18013f1632e83f31ebb04940f94c01885a2c4c5b58ff518012fce3c18bf29e8b0a0c6a34bf38602103c5f983eb9f620fac201881d0b131fd42c48aae97e72c4c51f8b6b1f8a2b6a207c301048e2c4c5b5840f15b63fd42168bf31749103e18082471cde2a5c1f38f5d179219745b58b13081e100c0718bd11f2621344288825104621fc7a2840f07ce100c0618ff9079a323408f90049f832dac5898fc1174905a63938168a00b0b241a74fe7962628fc7f38ba4a0073ec458983b5147d3d1640e8bc2879b0f7406183cd1e8940061d18b0e9fff100c1f682bf069d3ff61d083b514711c76187871d1e993fee20187970eb21f9a7e0c26907423f027fcc0c303e13fde32580c9819202ca7fac42d1c7609d403c89fc9fe73b244fe4fd588f614da3a5c5531fa91cde3a587370d953fc63cf8bb6870b0c3c1c24fc38a0601cc7044f8b8806052406781fc9ce3025c456804103f922d632086450a7902be05780f08b431eb4664456196262dac13382751c7601e410b8adb01c616847c585608c731a2431c471d861e1c740f2830f080605dc0c28fc31ce222d47704fe781160e7c6214e539ca62d8c56a8a391f8b038c04583b5199e310c7ccc06b1f8a025a729c3a11f32351c1348a25011605746218d1b00da394c7e14fd780d6026c7e2c00d01e13e665f98ac49cff346c66780731ca639fa61cc865107d2fce1348fe68e032dac56d80e31626100c51f808b17e6099c2d08f99061e3f5c3808c389f332c4c5d2839f1f812fce51f84031f320c3c1c28fc318722fcc1f68073054203c27e1c40300da3f0c04b4f9996262dac5d28fc51f313fbe0bb871d1e9934ae34685031a5638227f6c28d1a651c761c4871d04f201d410b4fd788060e047e1c25b1fad300651f8fc3174916862d08c00998b01d403c8cc48fe31e743f847018e020fb273fcc05199e0fb40398e7e9fd701bc79c4fe984ea38ec03c82169fcf0e846a34e1f8bda387a7f2c15b043d3f8e0ae83669fc3056c2814fdf811a18240de4f758cda3dd27eec6811ced03b603c80ec9fb705843d283688e8b047c3a24fd780820d3a7eac08b011e291a7d7c87710a13d9e55f8f9316513d16083828505c106ce5a48b4d168a030c0d94f279d9238223a2c0b503dd1d0e3bf81ee8d5f1d1435787429e3b1a2446142478fea091a695c16f1d91234e2a18ea68c733c9c2ed42479cde091a1afce0301c60d7c31c820e8c7b388c0ac458987e62fac2c4877f07b9091e7ea83b9048e0bf45578b55080e37a406080dd191a0ec459345619f2e34ac66642479faa0c3c1ab831b1e3a101c7ae8de9155e2e045aa8bef17d607741f98fd70826030414e865d1ece20fc422884307621f5c3e5887711b20ad415d82510db60d3c08f857f0b0a18f42b08563007a) (ReplayFast.packedGroup 6 0xd420382470ce602bc0c2842b061e078c1f682a506263d8a153cf451ab1091e12380af05fe06141878407006a37a406e835917f20a9c1738c8b1cfa101c1a88f1f190e0d241a287e719121dd4387c283192d0a9e01a80af048e101c6f482ff20063162123c0af05fe091c01a8185077232d44e389cb08560c3c2038de901ba31645fc87d5054e1f2c3e08c97193a1c3c64f48ed880e0fac21d4185815e08740c2435186a21fd4476470f8e1e3b5a213c3c71fe22ee21e3c7a10f462fc20c2c42706be061466086af084e38d401a83c718b132d659d80c1152d109e6608185080e00d43578cb5078e3bbc6e68de90eee3b8c75b8d55188603ec66743cd992e1f4c64a41859cde3a5c213824715b62a5c01a8b3b018202bc589831317863c0441f88451c06208c3b5818519262e9420d8bd10f423c8c64f80fb079a1eb274bce6f196b00d418980dc996732cc3e98cb49cff005400580da9cbb1a04211820c9ca7101c3cc866b0fd9393601f83609c47108c7914d9d8aa61cac23d84dc8a3f19a428f864d0b510d4e1a98d2780860d3a0c2c53f0aa6061267ec3fb19bf0edc21d4bdb99be18243008bda99bf29442ff8a4699830bfc0574c9187363d6a62cc0dd06b23232213c0af084e390a622c2a50196306a620c4110869300e0b0815d15e5269e22e8e4c86c7369c1b14353869e0d4c13041859d4e2efa0bfc18502fe009a170c7a1196d02be01a80af05c20edc18145e18cd23972218cc4518820a0c61f435f8cde1d542f04313880e37a2170ccc1015e0ef42038035071e39f41f5843119be0c4c4d38c59018210dc6f48c030e721f9c3c9879706920d7c64382e1024a022c591431399be10dc6f4831306b30d6453e80c316910c4e1c78431184e02847c2848719160c4c170882d02b601b4400800f0082010c0228191190e322464785ad0d161b8470480e108f2041c64888210e1601a423b883b117a06ec72282f486273e146458f9918fa038c1898fd299bf37a406e4c599406022c5384c05915a00fc00a80d6934f33f450e43cd821a041c2a180e109fa2efa1acc0c11d850b861e68a03143a296451c8a15053a1e84134835910f621941708f8706d110c65428b29144a2c045bc808b024a3d5c693843091db2abc52c812517dd233e339840503c610a46e08eef1c5e04e43b3c68d1c463c9a3a5c84f107606e2276c5390a6e13b46ce46f386a6337c1a74353869e1bcc1a940af806a1d2c05784051b9a1ce43b38bd117022d54123841314b20ecc7ad88a710e63a040628de917d51d9e3fa8766870f10b41c347678e962dac01a8b3b138e272c0578e7b0f26373437587390ce610140f18de917860314794876715b61a346e08e6f1c6a3bbc7b181391d6e00540568219119e19442e9853c8ecf0a7421080e31f2621344288873104621fc15c810705c20a0458946f789d2153c29c87670ded1d2e05784051d7e269c73d87930ce638646e68e7d03c600d46f4874711da10ec6e684250e9628345748ad5018a0e8c6468775156a3b8c79e8ee08e9710943a58dcd0e7239ec0718c050eea370471a8e731f763e5c8008cce980b038c14e8a5914963e4c062884d10a221cc411887f0572301408348ed8e961bac55f8b55143a2d347d18f670c02213c41d8e53084a23b4161876f0eee2be404583b518b214da729ca1d166e05741d181bb19fb022c57c49a7815e39ec3c98dcd0ce6386473e84051d7e00d45948b81144a2de43008ac5084626ac4d38de91dd62dd4062876f0eee2c0404583b518b214dc07081b31e453166785847b01423172600c11f1b811c6e08382b510fe3002189c26915a906ce67e8106815f02bc20387e70e9e00d40d98a7d0fd219bc55280c501ba259c4b18aaf0ede1ddc5388fa506260c3c7758a910e361e841d08cb68e371914320871b0a6531563378e52836731540d98407015e39f43f387e90e7219bc6018c589ca71d543f64c55836600d420380af0fd219bc06e8c548367101c0578e7d0fce37a439c8e530366300e1fc80c1053a300c735cfbd057506ce72980af080e1fa432986450c821f9c3a787470e7237a473e803516aa10840d9884d1d7e3d9a0d9c0351692266c4cf882510d23fe40d9811f06a6154c18986cb1e5211ec2994e53880e37a473e80351652300c41f8e031d7e2e0405784070fd21f9c01a89ab134e1914320874f158a1a04211820f01c23e941898f290eee14e20c6c0730319385e1da808b037935260608d19853a0ad213dc27b0a2e012c7654d038852390a67fca970fea2aba057c0af198300d41814c59806a037459d8b49048e030c7d94c55806a2dac594824701823eb464646478fea2bda057c647015d30f632e8c3c989713cc6694c3d824a18042c24c0594b228542108c0185020b82460c3b50375191e2148e16879b10642108bb8870b1a34709435990e220fc1fc80c118060aec39c8d4a815f0f341c287970f261e641fd80350e960a746f480dd06b20d7c5578a6b1f962a945388f93018a2144411887f020e0b8414282811902328c46080ae86bf37a43a5829d07f20304601883f108a380c43d882310ee0aec15a87390fd6190432286471c5e0d7c4bc8ae9156a234c5728c0105c20a040834c0181c23ca42a9853886bf038c7c982e1020e0a04593435981ba10941ac8a91154a031464683a114e1))) (q (q (ReplayFast.packedGroup 6 0x116c3bc848c88b7116c635448d888e1114246495592aa030c4cb4c6198c2128c6364c6b888e111468e8c6518d612246374d1d888e111468e84950942374268ec447088a375c2478de298d31a1478c44918d0a194222dc45b088e11146348c610922318a634c49d091631a222dc4a508b51eae3d589f6922700d44db44f789ee35923d5cef5088e1eac0c4897c88b7111c22284ab0932373a1b9c57908b50cc61b98330822701bc08945b180b216c22d9ce0d1d1e244c2e845b1805e06941458090806f1b6401b45af8b5e34742d98d6c8b5f16c42d78d229477122451d8c4a88b300f422c4e078cca381a821c07d11d141060e8809ca07f0a2402d82f296c3018c41942f785ee14d201bc03716c13d1e1ab85ad1e8d40f637e8d3c805b017401681ad012140ee51d86dca07308fc34f4cdb809a336a81bc1cd014140d6243809a9ec3115c1394e9180622912403c8070e79284e509809098431b4c2538f608f9330843e44907920e3a825b2c04905923ada13ec27d1ec1055e028815696c313e474846cd894e1b324e0cb610f3e2d924ddc9c10f3e26ea7ffcddd1ffd381e20087e888e71bc470341fd87fe07f2000c48909e61b6423980011d210bce37f82f2a06710c414782891a6540c63318ee4a05f08e41ee502d8d0e10a4281474b82ba39dc1ca874a830b0d1c0c24f0d84fe3c32517c06d008228ba25fc2c9097d3a863858ea09f0f3e1c21a502b83e24066472869e952b10043f348d78caa19dc54a88d70d3d381e330860d1c0d16ee33f85ba9ff3197c7fc4e578cda395a751c02f1d450b360f182cc9f8f08ac7e34fc9883640627b2c3ff1d7d37ce09b8fc898ef19847b2432980720ca23efc3f70fbd14ae144852a96bf0fd46f946b1887a1ac250dc41d16bd27a6632849f18ed274e3038a1a93a30fe40fa45ef8bde274c2f389d08bdf17bc2fc89e8800b092c0024311826a0c42814c6790cf619dc57a4cf58de211b261dc10501fa30ea63acc7501f233d27e3c4151e9d364e0718fc68bb71a242ed453d8c9214f239bc0150016035a28ac5151b250a8e36582a30e6d1236632848d18ed409e10e8302803b101c3f6400f803a003c06d502589f2324a7bac6730fd910162028f74a047129c6eb50218eae394a3d5c44b0d921b0c3d585d8a03f0fcc0fa4de5a03e376c2478de4891b1234635501f8936129c6e84fcd8fe62f02188c56d06213e263398f9a9b8b2a640618bc4951f1e845474aed8be217ec5764dbd8be217ec5f647fd880e3b5c3f645178cde145a2c8c0c314b90c4618887fc854f0a9c69a40f1801a002c07845878b22161a6d8c6ed08c9364e3768f889b13050c0294d87999e355407b8c8c949f181c5274c5f90960832533c0c50182299a527c5f1149d314e0218fcc8e03314c6c38c5f05060a3c3804d8798a60a44143870098bf31341448d8098a7314c62f827f05161c0262fcdbd0502317a629cd931b120a146294c57828604d47644c519b623144141828f18ad314662882891b0d36c66d88c77050237125e3c5f10bf62f1a80ec1790c2e176a1edc60307b5366e20c8d9aa0371a3c5034a1b8be2286a29ec64d0a79293e2fd8a4e8b6f19dc2db50198cfe059410850178d921aec3cd5015882e105457b5013871e10ea806c29d05c53ede24085e29f6319ac31887e89f571e3c7d84fa78bee057c3a58f4e9a4b10747db4cf7845e2b32679cedf1a4a07f231ec1e30c79300e6018fa68c7b19cc31e49358cda24d242ec03110b933c667b8cf30fa633c267bc7d719ed3a967d68ea50d950636806818c9807300c7d540cf819e04f40fe49c792c608e44e3501192ce08e44e54895912a0da2807c1c50a05403600e801701e13a96752802101e1402e545823917150d6620d83589a5f0fdc6974fe39b8204cc7f18eb0a013094c5894d2f8cba34ba7c1c26907423e0c6cd500784ea3e1403c81d2a00b07740ef8a6aa0030fd46734fe78ce204f47f34fff9ffe08e41178a6a9fff2a5c1118ada9fc31a347f04e2b958a088c54246f3877a04fc7158e4307ce1bca7dfc78d0fc93e4e2108f929f1f048c7c747b787263efa28fcd291c163b7c3db8d250a3d3fd66948e0b0fcd3fc605a8e349fd3323476f8d349e9b3d341768eb09fcf03440ff4fe39dde3ea27e9c66d08a905d67648175004d3f2e2a1810c9f83049c54a4fb79fba213c44987a11f6d3ef620d842317713eee14e83f510053ede18383951fc53ece1ca832e82ab003400e81549c4f37047778154864321cc4018321056d226e34681e31c5e19c444d84e91c4e1d9a7d8c3f706a233027d6c01f003203c21b3c39506cd34c620c8d3098b30fdc0918c590b913b867d68ee117153eb61d4839717490dde32083769f4b1e847f84fa3872a0caa40ec40b10393e5e3c683329f1f049c5544f87908233021a8c12906a13d9e01f80d89ebb1d543f24f458822105c5dc4f278f0a1eaa791ce3903dd3c7e3fa8ba09e1704a43c7832e84f719bc3aa84e904f53b861ce8b869d970ea421a4ec387c2382275dc7850d821eaa74dc40108750c7e18f82b49d2f0f6418e82b48a37155c28d4da78dca166a6a4c2531a913566442832c99830fdc32e812903e532d6020814e98b3210c440832a86b3059433f83671b4e08321a8ce39065d091e0078017012d0616024885a815f007c00880d8806b) (ReplayFast.packedGroup 6 0x3e021c3c49f0179008e21484011c5d006612580190046093c0c78387032110c681984311a9a0a0469f495f8f4a0d9a4a9c953018a257a057c011003e035c40e80ae93cf092c1248c89191609fc64649d78eee000a1b3c30706cd273e06280c314fd26be34484791db5004e21486871f8640b447981e5080224bc21d82c3002509662f582589347197c09281f1089a2114421888711b213ec31d857c93333ebc15d49978eba14da4c9c15b0415026604c8c428f531a347048fc30f5117762b681810bb926460608e6b1d81261e214889a92fb11e42ed496b84523e4a4b0c6650d49251632e8129128924a61bc8f848e6700bc140805b1c1e1742049c0950126009a38ac0a9008e00122bace0907c2080a0acc7150fd61ccc0ac41ab80721ca4494890f024e06aa22cc6e10aea11624aec1990a511c5e39987170d75255e6b98cd901f631224aacc3b18e914660838dfb03e9118623080d10a310ba634182e8924f19ec62f869e8e331c64177833104ed1fb6025851508da1bc43f64005800a249a151c00505451ff600287fc92a3001462b4949800a3ec249fc0051f7105fe002817e82eb00140ba4197800a065a49ec0051fe524260028fe28def001437b44ed800a13b242ec0051e511ece0028d2a8f63001476447ab800a3ea23d4c0051ebd1d260028eec828b00140a246cb800a3baa364c0050e911b1e0028ed68277001409d46c3800a3aaa318c0050c61056600281588d7700143654027800a009a310c4a1189512c637f805b051600bc31085d109620e8c04844b18daa12c440b462180b61b54145802f10c6219c7278efb04ae0ebc04842cf859e3ada05dc04d0175187e74c8ce283930724263834d0f62142c28285c28bdf165c73445b580ce33822c3c04508cd14a601780590121144608a81bf008211aa26fc06f02590bce1768f2480c30b7c03082f288b71ad43d441f1824a07c2224c51d12123a1a15cc2530571111e3f987f9178911162da8d688583236446641ed8c3e3662002c00513ce273c0f641678516217208ccfcf1d7d00966a78d7d05be3362002c30113ce07b460085ef13ce001408c89e703da111429f8c01000a00946f6896102ce1a7c47d88251d1224fc4aa899318d6255c73e899882cf07b433a86790cf619dc4be89d70f5607940b389ae823307b43f986071291009611f823b127900861fc82c08037108c7a7401382320fb2002c6c30036111c002821d04f100162238445000a3ac42948e12800b1b0c36484471ed21ecc00986bb04c2279c2c38005004a1884010845b130d00962a98444804307b436186bb0036004c396809b0c42137a002c013000a11144f381ed00363dac010823b0aa6257404d89f2804308ec4a84005888e004c35d82611ed210a44f381ed0d861b243468e130f66006c01280130042087400285870a2235146a7827f050235748078c48888f11244f381ed088e17be3f9896a888f279c0f685ef088a14fc17f84470cb221bc3f989968a231fcc4c844499ed60ffc2228013004238d43398e6f01b6144480b87ec888f1fcc4d14445888e111429b84490a661a3436386c30d761b2417f8ea493cf15546348445888a37840f644458fe611124c6ce051f8d11163b789cf131a279c2a28773002611140108c0112d6036411d89ba93af154c4eb45fd8bfa31aa4e7c7f90fe6273a4c6c54f131927de27a84f3193127b673d85991b8126ee6b090251ae1161e4dd87a10f4627da225cf611189059e22484450896059c2c389ec92fb19e433d897c929f203c10745ef847608c44a744df98a2137c2f74c79a032330219dc2c1024a0cea4e5c78d135926be243862b08b5264e11b89ca92af26bc4c98f0112ad31b632c823b10dd27ee3aa8dcc93971a7c47287de9097212c34f49618cb2195c4b049679c06364a0f6c9fb139607b44b38c0198da38d24efc65d0f1e38824dbc673081a37344bccde912f126b620587570fcd26ae2058d84933f104c21a498d8cde26b24bcc7571ec5251666088490afd244e33583fc83db0bfc4d58913136e0fdc0f683011bda26344cf89df1a92030432f8df092270fec18d8913046625e44a241ed980207b44b34c6d802600846f6878301b507b60f68945024608cc48949f38d861aec2238445090e1c9c3968c791bbe123c6f349ed8cd616a20f6c1ed13f6272a4dfc307072e1e8c1ac47af874209a46df41ed823e1b0c00d8dc1080237b417f8d0b135639544df89df12ce07b436180130d92008406c80c312f204a44f6861113e61ebc3d18cad04d226324bcc9b712260ef41118c6c83db30044b381ed023e35944f6812912f107b608f8d6513da07b44db81291b82259a0f6ce6f196e07b26e7c68b203932de08f89671b9e40441de8cb7136d373e08f8dce83db259c08f81ed2022373e4898cb7825235944f641ed92ce047c361801b00261b240108f6903ae27cc4c68177137e1ebc79c87a3074235746df81ed04d232dc4d582fb01ad25e64b389790446244a6b2c4450896347633585a293f71fd44fd4c6d9d7e25e2635c237024a40aa630c23b0d3d26b622484451cc9265e4be80e3135924662d78d20892f10a448c448d8cce1a92245c6411bf1116e009801b090e026c2458447088a116c3bc8de5093212bc2528dd28917121c36186bb091a1cb4223844518c2122c24b8c66891b)) (q (ReplayFast.packedGroup 6 0xdfe0198d79051e341c2e0807500fa01e466c8d6d1a46126c07d895d1ae6205c2638e4f09b20f7a179c045099e07444684063800e353c2e08d070f9235fc7498c4906fe018c4ae80f31a46336466282f286ff00cc6bc8d07039212b44188d731c9e12ca0e4c487093635b439f8f0f118621846914007806635e468384c11a8a0a0c283858f1892001c0258c9f039235fc1948855020203cc6b98cd91242201a0e4c0070096327c2608d45006635e414185070b1e31242e08d07182e018c080895d1ae607246914063806635e436a837e800f13046a285070b1e31242e08063193e001c6bf86f10b2a3c5c263885b820235ca003c05b006635e41418d070b820ca442a81011ae6131c00381ae80c713046a280331af2163c6248063006635e42e086f10b2a11b42878d73104f086c3fdc0fb19b1163e2e084cf1dfd141e2608d450b8212f43e98c48897b121c0198d790506099c02d849b095a35b46b980070096149464f84b310aa38343fd826e89671704683832904aa35fc7898008800f170460b84b3001212f415582b3193e001c28786b5117e39fc283858f0256121225ec0331af20a0c683803904ce12f442a8e0d04de14943fdc52700491f4e2438efe898301442608d7f0f9300cc3e38d788e071bfc37c8d4f208635f22efc8c7005917066bb80330fa635e2109c7b51a9d02963e68d7e81371f546ae40638f8e35fa019c21300661de47958c4f161900ce1098cd91a0e305c6bb85df189214ec02284d10ee235b46be843f00c61c0c2e08cd11e42327c6a7809b00660294122806d1a4616bc08887fa8b83305c29d85c08bbf084c2ecc7790102255a24accd9097e03cc64f4213892a01ac03a8c491a9e084c2958d44892b12546a282b1189214ae25f8c9f02020c32289c051096e22ec2968f4902d9125624a86d71a9d12560c8830d8ef235ca109c2b118920a0401786e7001601cc03b8d231ada3c6c6bb84cd0672136478b8d071afe15c40cc8111025d07e63ba8008835f24846b64191843635e41588c49050200bc373830d092a12dc2668d6d1aee3c6c69185131a0e013c08a81910b5a241c23a8357032a3944109868b0202176464f856503f211b444d81508323086c6bc82b118920a040178495096e35b42668d771e36348c18685131a0e045402d8c170a5620540808091193e06540d781f91d8a06442168e2e8a57086c6bc82b11892125425b8d6d061a2482289c21b1af20ac462482811aee016c3e44495843635e41588c4905020c34017805b0dce305c4c18101193e012c0548ce51e2e11a401385090ad2194434488bb1ada248440a8855012206bc6bb83390b2a341c1efc3291afd0c363738495095635b41b68d76856301ac475421b8bbe327c025821b189201ac81a806b00960a0c37f86d50e5224344908f371ad9086e2ef8c9f01520c34004804b05061bfc36a80e1182a305c60c805b005e12b42588f05207e3574487890d12220b5c7278e0d1df612f412b85d101220aac15882af060e106475b83df100614ac28485131126229c7848367086a35b40ad81a702c201dc10d8d77086e12d40958bbc8bbf177c0808c488bbf01ac022885b104e133c4518d77050614fc3ec8d5d038a177c2d786a90d2e2c924c4ce9310c71f3c6bf485b808a01ac79b48078a4e35b22eac70b00d2144443188bd0ba23d1c750435385223122000c4f30e621be4369833d0002201c45e434b8baa35fa19ec731122d02264958d7d1aba0a346a280431e6a00244c484cf09a6359c6b984f30f9e35fc2ea885b06960cf4683835300760aac5228e41011126263ec8d7693031f4c6bb497f8dae255a3a2c10102ce327c38a8d06835f06bc0d38d070e2a348a325c64b0c9239e43a289a692f31974094857e92e319ac4b84975881a3dd24b8c6e50dc61f924b6c3bb0f5909f6018827c8d43194409586a10c45258e01884a519d5127e334849e88c319c42304259883609620f8c65d03e1256e09489de86e700ec1b940898d9e022216ac67b05a90d0e020834285d3183417445dd8d16177211ac2351f89137e26b84de8927124c5b0495387e640ba190c3f50641252e20c8f828ecf07943b344ed8d1213b2151c85d0545234e1e58e968e1f031446942d988320b6216ac2311a11093612686570fe62c82127c5650c1e25f2126c6590ff227ec6f68a6e81af136c60040af8e723732011c01f004638d4635840d0ce625e2011c0231bc202bc4e3824112b502be0118de10022007c05782fd01ae0934127895305aa15144e142d5849232241258c8b192626043bc870e849f02bc17e8011003e035c1af424d8022007c06b824912c600d44d9899b018232241298988815f02bc0118303049a092420580d98eae0b52011cde100220934127801f0802008c6f682ff1f5a326418080d912a6252c5fc8c7d07da25c421b89e7131225fc634896c9297252c4ba4c999bda100433983fd1ec5252e11d8231129531d6061880e98d737340574c698a8a203a4f1ccb10ef232ca4e1c9c30fee278a4c7c3f707b926064c489810fee263a4cac3490785254e4ca895280470794011480f93e6038c40749a58eee0b524cac0c1018626524b8c9a501c625c262fc55f1289184e30986a884b3059412c4c578cde3d72628c0c103dd30ee3fc8f94980319cc0ff49f38cf608c46c9449f8aae) (ReplayFast.packedGroup 6 0xce46bb8005189213440158d6d04ce01a43858a2f1a4616bc1588771004a02840e584771aba23141ad8f60805f00146248007068600146248051099600ac039802f0aee353a017c02b000a312402884cf1aee16bc6918033118a115c0178d45090e35b400382831262241c3e68d5d06ae35fc0e58349078901ce0178d45005635b40028c4900a2132c6b986d5000e013c035821b1a9e025c1a1892b0396348c6be80890b6900ce0028c4900a2133c6bb8487005635b437e80070ade0d0c691402f800e0d2c02880051892133c08b402b800a312460b853b097201446bc4005982e00cc6bc802f1a8a02e469180051ada01ec2894005800e00cc6bc802f1a8a31ec6ae8c17009e02e46918ae31a9e0a1408a83391aee06d41248499014a33640398715000a327c058802b010e11d440a85ad1c1a1ee41ab8193042a0dec0b684c910b502e600380331af20ce46bb802f1a8a31ec6ae8c17017235b43a08d4f017601d424a40b9800e00cc6bc8339005e351463d8d771aba12dc49b87d11afd00be00380331af21b9c0278c17005e35b425b8f170b3a16340428cd9014b00cc6bc80fb061900be0198d79010200bc1408d4f00c71b5c3bc8956805f001c0198d79067235dc24c805d08de00bc0318d230b5e069c5094063814a353c00380331af20ce46bb80810df635740318d7f126e13244bf40a5800e00cc6bc83391aee1264052802f0dce013c60b8f1b0e16348c05c8d7319a2132477e8505193e3c5c004837b0db609541598e9d10aa1ccc0ca8e0d06ae03cc4858cd905ae08540c640b9805e001c0198d79067202e46bb40a5805e001c0198d79067235dc373804f0a5a11a46b684c91ae602946a7828101733c6c69180fb19b201cc0c840a5806635e403bc6d70bb1018e36f802f1d460c9c1458cbe8067001c02880330a9235fc03184c7022d018e0528d72806700cc6a7808100ee018c03a8956814b00cc6a780fb19b201d4031407780a2121c00384c70a1e14346bb8c9f001201dc6a2828f1d3a06540d380b91a4501de285850f00a2131c22f845d0066353c0408007009e018c66d801700f2076445b815080670144052845f00ee001c0198cdb1a8900ce0198efb12220a2437f8051090e0672052c051000e15246bf87cd1aee165c26387071ae6209c6a2403380b60a2402884870102001c0198d45005e02440ca8113098e35dc0d38d23014a02e608a804f08ba143c28588b701bd00ce03b8033000d01de0288487000e35742588d45017201dc64f82c91ce6218a05cc007102a383449887cf1a4635fc08a85491ce603540ab40778056121c0808ef11ae6131c6bb4063800e013c60b806305220a3c6ae8ad11a89018e03188e91af9018e03b8d6d0dfa020402884870e42001c0278c17017235dc27087d91aba2b446a28131193e018c69181a70ade3a5429440638496001c02781151c360de413a87ab00c504c605c8d77000e143c052c549014902e602e8051000e165c2638d7319c204043678c9f0a2a002203bc051096a2602028c007126e35fc3e78007126e35fc0288d4502da165c08b40519aba001c60b80b9189201dc6a78051095e126c2568d771ada35cc2cb8f1d118616fc293852506d61c92028c0771a9e092c0288007126e35fc027813102d6165c3928f171b5a2c5c35a86b70c56198c3c787fd160905ae0038937022e35fa03bc007126e35fc03b8131839e045a03bc007126e35fc03b81178f9a35da03bc07701723124003804f182e165c3928f170d6a045c24d84ad1ada35cc0988484822f001c02785971b5a002439280b91892016c37f8051182e2844089816b0a1e14142858117193e1a8412a8d6d10aa16cc08a8d22822735cc10d895680ef02e46248051000e005c0898d6d00ee01ec69181ad1aee05ac4ab41ad895e069c508416b809e165c2f7872502a20d04287850b0405044e00b805b0dfe00bc0288007126e35fc368849b1422209c6b9811319b201cc69181a70b6635dc42a8ce90bdd044e14b87731af902e600381cb01410146003816b1aba00cc6a2828f050631240898d4e80671bd466d4007806635e40038d5d017201440b5c291050e31246a7804506c101460038d5d006635e443180b900a235b40038d5d0b8200cc6bc8d071d261654624816d093600b442b8d44817301446b680071aba17040198d791a0e121c2678c49052201742ef4051800e35742e080331af212d40288d4502da165443140518b82001c6ae80331af201444c48c4880a301440038d5d006635e405c8d4f097a12c205cc0071aba341c0d680331af21d8c42a86ad0b8212d42e688c31a4616b402c811102d60d5c7874051800e35742e080331af2341c60b86fd0dfe1be46b68d4f1afa12d405c85cd118624ac1778d451a4616b462485d70ec601640cc811106ae3d0a003c0331af2001c01cc6fd0e0635b2003c5c1182e001c6a782f3189200e46a280510dea2b4434c8075193e018e0798cd8807317040038d4f05e631240198d790daa0a3c0318c9f06fe23a46be81c9007212d42638d6d1ae6017467041c9806635e42e082f318920a3c68381c9095a20c46b98e4f0a1e0ca41a68d7e8073001c6a785c105e631241bf88e91afa00cc6bc828f00c6327c26d80090e621b546838039048626140ce890f1c9e3de419482570efa35fc18d86f11e59))))) (q (q (q (ReplayFast.packedGroup 6 0x2b440248c9f006e13e448b4039800e35e46ae808906a500ce0038d79000a359c60b8015001601d4037807d19b231246b682911aba24ec01982c9057e327c38c8063006d00ce49d825d04c20cdc35a86b705ce09dc1548330801b1bbc1658f3104be0034005833f066e043c17386bf05520cc413a402f800a359c0038d790da600e45b282cf0d9a351402381ab1a0d009601280071af21f540288d5c804b1ddc0038d79000a359c0128c49006200bc7228f4109e2393c6b984f5148a327c00480330faa1f1c6ae8d7f00b2351474682ab0fc21f8c4ab8f9b01b901661a382d28067001c0198d7880a3001c6bc80051ace00946248031005e39147a084f11c9e002401b8c9f0f8e35fc0c28d45051e3a341558dcd01b900ce1478f3d1a8900be0128c49000e35e40028d67117a2474019829105120a3c3918d5d1a9e35140178c17122a0b4416b82ef058e0cfc6be8e0b0eca1cc4004403980b601646a7873f1a4500ce48780051ace001c6bc802d124500be69e8d6c805b001c01c8d78804b001c6bc8981000e35e477f809a80330c5472c40119e6a0022003c011189200646838025039602840038d4f005e35140088c490032341c01281cb005a00146b384d5098a35cc6b687b5117a28ec722800919a60dbc2788933193d009600c8d07005e351401680111892001c6a780051ace357413f80331aee00942628d6d1e1a17546914025805e35140038d4f1aba09fc00c8d07005a00446248a2f004900ce0178d45000e353c6ae827f0022312400c8d07008200b426b8e8b004b25046914019800e353c0178d45005a004462480051ace00646ae827f064a0dc442a8d771d1e135c012805e803300b40178d45000a359c00c8d7708b222cc446802f1a8a00146b386e10ef21dc43ba8d731afa002427987310e7900be0168011189200146b386e9008620d46b6802f1aee135c0198d0700a2074468f809d0e5a35fc035870d0dba3364031c60b1af901460088c49005e35dc4588d2309ae33ec01680071a9e35741c5835b16120c041d88ba280670044624802f1aee135c81b402f8022312441a8d6d005a001c6a780051ace00cc63d8d1f005e341a019c7d71ab900be81d8d7e805b00146b3802d1aee1274186402d890e00bc6a286e9005a20ac6b6402d800a00b46b3402f8032357424380051ace00946b6802d89120c32012c0051ace00f40038d4f04fe004462480710e2214bc0968ef71a46341c6bf819b022215e40974019802220dc6244011800a359c0178771003200446ae80071a9e016c0028d670eea0024016803318f61af43728d451afe0a042b98f5112c603d445781a7056638346918c9f0e2a0092019cd7d0eea002439880051ace1b640038d4f0e0a00640088d5d00b600c4122843d182a30640168c7b1a8a0a040198d7f0ae63d444b180f5115e22e40d38e0d12060bac13785d10f02095c16e8fbb11220d9a019c0071a9e00446ae802d18f635141408d7d0eea002439880051ace1b64382805b048a10f4019877d12061de445786211ae500ce1a4879b0ae2167c13e81951c8e0f22016c0071a9e00640028d670eea002436c8d0719c622bc747805b0c3e0a046a284bf193e03cc66c810100c635ca00cc0071a9e00146b38d770a5635143bc8d730ee235f400c836d1ada28ec0fc4019800a359c37086e300121884279833c8023001c6a7805b000a359c0188285006600444338efb111e3bc40488d77034a348c297805e8023001c6a7828500b600146b38031002222bc45c881b1de202446bb81a51a4614bc0d74011803235b40038d4f050a016c0408011004a14944ab4011803235b40088d45000e353c14280051ace149c2988d731afa1c140328d23097e14bc64f8d7709ea00dc39a80091e7e341a00cc0111a8a09240038d4f050a016c0028d670062027c48587b91a460b5c1ab8019118a206c01680911a0e0654026811500a21ec40c64051800e353c142805b0ee2009200cc007042500460038d4f050a016c0028d6700621b8401981671a0e004440b88151c8a393c7478e8d04ae331c18e8323003235cc02880638a4e017e3da8d6c80a300146b38cd31e963a3c70680071a9e1b84122843d182a306466c80250eda0024157873b0a4a35b4385890b1d42240c16d855f11420782012cd4f1afa009463f4019800a359c66984f10202188464f8009008e0b3c3fd4011800e353c02d80051ace00cc0b38d07050a0e3c01880811de216c40488d771a46065408a852f1ada1de46b989570e8a004400c846b0b5a22f47504033800a359c017c4a1061900b6247802c800f1de44bf8007193e1b5c66c877901ee35ca003c06f005e1b5c003402f89aa20ba003ccd9007e35cc01780071ada131472640079a46017c0028d67182e164c6a286e10e263fac1ab806f000e341c237848900a235dc26b904100660272028c5af0d6100ce0038d070e26075c01984d71dee35fa017c03f000a359c60b85931a8a1b843898feb00de001c683817d1ada122445681c71aee00bc17a4033800a359c24486dd005f22bc74787ef005724ac6be4007800e16b403b8c4909be32946bb83430b5d001e0318343182e164c6a28d23000e121c26a84c51ae635b403380051ace11c445e8e45189607e2003c04106c100160028c49005e35e4003878b1a9d001e003802f1af2) (q (ReplayFast.packedGroup 6 0x237c2dc815b087a110c220807712e6077c1188c0b103106660118677087a110c21f84410a8a195c6e0811f028204fc71a80b509f606bc46488cd110e26c446f8881079e0f442db8e7b0f1a1f04197418d9bc202d40628205081226720bfcde102fe27ac32d89dc82ff195432b89d8815f02bc2804159885e017c10b40238046251c6f087f31285008e0ac815f004625340b08959085a3f82011c15902c2057c011817f0ff2056c4b789b9085a20b20bfc15b02be05fc21482170a06190471e80a9193105fe3f9897a82b3008c09d823f0cee3bbc6e68e7b081a10f44fd8eb5181630240bf87770d26358209dc7f312d1008e09d8de112ca27ac4fc867d1bc2008c0ac89768047378469d89b5031a26f4206842d0045063633e841d0f4a05840b58395060e36aa09dcde103d2259409d8571081a05d471a85151a9505d620686730fda3004027854908da1bb44ba413b9bc207a44b2843d087e04ec0ba8dd118ca01c42068e7082eb16b42b881e68277378409d81e912ee25940c681750cb627742b885ad1bc2066411e810f139106666f0843d0c4a358a0bac67d0ae216b40cc81ab087a110c21f819f035205d42dc41998cfa1f7421e844303c205fc46a819883d31fcc0c64199833215f20f3cde10c4906ae6f0843d087e304460681ab181106360c68968835712d4311419784d20da20c6c43d088619cc20681970caa063446d88871b9a1ce40d589fb13c906ae21e84411fe214020cbcde113f1055e09381aa82773784221844103be065c33f815f02ae238447388e310be214c09d820d07ae20a432a865b12ca27244ee83ff1bd104ee6f0843d045a25946e0811f1cf61e3409d41af887a110c22081ae83c3110c22087dd0cfa20620e6c66713da363a0e4c42304423d3a0e3c42519f906d62128cde835f196c27d82c10af906b63338683177505fe221843f02fd06ae3c7813a834b13a422a856503d2079c0d2817b0906367a0d2c05b004e118c2d141a19cc216e20cec6811031066e444857c832f19fc0ab8e611f8d0646099807c831b36a46fc41858f1e25120bfc11511c216e20bec8870a0105d6470885f0af905b633286a682d7110c21f87a50b79059e275805a82b3055c473885302be08a472e4157888610fc0af85b882a3022c1d581bc828b0fec74f413b8b0218bc2c2413199aa397c000412f9ca61e647cf412d8832380208bc5c918720d9a08ac4410886202a089c45d0c3a19a40a08e57006e2f7c2b4856700ae032c049872b09c5007e1ce83a3072e28aa004c009003d04460438502821f0ffc4c340f5881a3e2206fc0351729036e342854d04e102f6034844b0f6902ee05d80bd140204a452140bd8246049c54e40bb951228b40928b908047008c3d440b980461c52049c023012502c60118716814b008c0ac409f80460a8a04ec02312a1026e01189488123008c49f4089804618f2043c02302fd01f6011817480f7008c0cb4077804624f203ac023121101ce01186f680df008c276406780462172032c0230f65018e011876680c3008c3d8405f80461eaa02ec0230e91016e011814480b3008c365405780461b22028c0230d8d010e011813a807b008c318403b80461aea013c023004d00e67bf87e8806f127c32689a680671a1c72d402f81c631f2016c7a3000100ae3ba8dcc8053094c19a402589ae1aa200fc9f7191d00361d28fd8801326ec4fb84f6800f199c34385550d4d00160d8804d0b4d00060038d790136001c6bc80051ace00042538c4909461f4c6bb4001800e35e404d8007004a0014006801f09ba35cc6b38c49006200046bc802d0052243c4888e451df63d04748890509e2002464f802f12ad00a60038005005a359c00089231af1007e0068c49000200940028d67000e35e42a8801f102e20547228e8f184240f46b684bb08f235dc2fd85eb1649007e0068c49000200940038d79000a359c00f84bb0a4e11e423e8d7719b2015c1c186cd1a0e06540d389011a45007e0028d67001a312400080071af235b402e891e8023122c281400d800200146b380071af21b4c0088009001a35cc279801f0e520e1c0d0890f121a00a401d803d193e39147068d071a8a0b242298e730f7a35fc1a183450ae6348c6ae8d77126207341c08d4e803f001c6bc86ff0df200ac6a7401180221dbc6be4011800a359c79a8d45007a000401280071af21b4c37c80bd0e5213c4487890d1c8a393c747891b1d1a0aac0068d730342327c01f89251cfe036c66c801f0fde01846b68d4f09861c7c7f583811aee09e421587cd05ea0b5c6bf8d070eca1bac0e585110e5e1aec3c48388801b009400380331af100060008009001a0044624403389a62602006c0331a9e001c6bc8c1705220a3c6ae800d1a89004600080090066353c01280071af200146b3806f002235141468d5d1302130c26981d11ada35cc4568c9f06de03dc4578cd91d1e0bb4419892900ce348a008c001002100ce0038d7905120a0c6248f351a89000601280051ace001c6bc86d30002353c1448283050e31246a28d5d1302010c68f81d10986134c4518d7f1ada35cc66c84f3092603dc45e8c9f1c8a0b2476f8373068a341a000c025000a359c0038d79006635141478c49130224ac26184d31afa35b40008d728067009401c80051ace001c6bc86d3182e00cc4748d7d0e62) (ReplayFast.packedGroup 6 0x13bc0484245874e048c3a1424387da0c6473d421b84362f343fa8bf0845b3ebc7c942278a6e3ddc3bd407389d23a0c039421b8ff2059e3f98bce806f146c24f80370e6e059a10ac87307de104c14e831f1f7500ee3ac874d0075084e76c8d00840b0c1c1cb8faa83f307e45a94203846208ec534405f885e0a7c20480cf0022056402f807b1fee3822008c16f026600420fac3f703e906ae118854518e9033e20480ce835306a40d541f98f422cd20f4ca8f1559079e6c98f531d8107865bf87a1138105ae0b58af4835f2fa43d08bae8047008c3ff41ab80461aca0d4c023100906965d48be0833b18044bc4009801226ea0ccc08d1f95063602f8c44819313bc064418b860e366a0bfcbb70f5a0f1c000417d846208fc505410b81c6107c045810a82d71e845694119861e3d3203cce3b04ea01e43e240138d0e10a420080130232258209dc6630ab2089a087c4290d1a043c07a8e0881a71d5c34681e50b9619bc1af84e90a9e145c74186f10b16034c033809f1e2e11ec1784117935a1d5c7fd879300ce027c395877a800b09746948004822b19bc28e40d7881620742328db10de21f9a011c1171bda035c3f989e500460454723866b02d604ea011c0d70476008a08ac02301ae196421e84410e721d5c08a413b81ae1fcc08b8ded152a391c3c6866b060204ea0b5c0d70fe6063209dc02301ae196421e844313ca27bc4d0857b10923c0204dc4010135045e06b87f901ae1fcc4e641159342031c780817d1089035e6f089f90332378401180d70cbe37b44ee40d79bc227e43ee802303ba110c22080d71032045441f88e1022e250c09d89f102fe088c0b5417f9bc204ec4f88441088627e43ee802303ba035c40c883f022e250c08a88e102fe05ae4bb8de113f210a434685031c26056c0b589bc82ff11042218de113f21f7401181dd01ae206441f8e89133a18fc4298f9305f626a209dcde10882110c4fc87dd0046077406b8819107e045c4a1863f10a63da44bb82231f263a244d482fb1339045e0118de1046600d409d40d79bc2035c4f589f9004619d4340867d12ee27c47b48565128608cc01a89b50b92048c421883b075e3f7c4ea860f08f23ba46cf879d02b606244de841d022d035e6f08023087a110c32e80d7128604941198035136a330442188d90c0215f206bcde10046197406b817f107e33040c5417f9bc227e401181dd033a05fa06bcde101ae26d47218de1004610a4111897681af008c32e8de113f207743c7812901ae06a446a817f92ee07847b489f0828313a47b740cb8c22032a09dc5c91369035e011843d088604a42c140cb8cd20692011cde1027627e409d8de112ca008c0658977081a035c10089430bee06ac4f840d79bc204ec4b28e7b1b9a1bac0658977004617944f586010bd6250c4f88e6f1d9e1e6c75d87871dcd032e6f0813b035e250c4b280231b9a032c4ea85f50bfe27c44f589350282035a065cde10276259473d878d1b9a103433981af1286008c21e843f0fea27247b58e1913d638d46e08d0b0bd6145408f8133137a3aec4f881a90f4205fc6ea847f019506be6f0813b004618044f58e7d136a259473d87911b9a17dc4f885650c1227542f2822900b234944de87a71dd106a621e84430f8606760ef844308821f740ce419b8d16078c2a584e9135e1944230856d00c104ee09d87f3033606340114043881a010c6d081a91801032e06580d1004d066e01187f31b76181c4a3418d8bf627ba089c557022502a605481d51fa200fc01340af8d16159433681e3043215d4384805c8087013c49b8dad12e9008e01187f30319008e0c680af004637844f88043035e250c0cd89c9045e25dc7578dc11dde04cc030419b9bc202bc0c6802313e2010c6f081af12863da44bb868103be3dac3ee8dc1023e37b40cd41af9bc206bc11e89c8835f378405c822912ed066e6f0843d088611044f5817f0335010e6f089f1008606bc4a183af031506be33980431bc206bc70c89b4835f37841d6898a8087378402181998fea27220abc5650cda06643cc8e53029a101426d85a8808737840f1843d07fe010c4a18f6b0ce6370471a81571ac614546e64157887a10fc0e78d531aa216fc2e28f8d0fd9010e6f0804313d6055c093818b806a26d2021cdf51bc2047c0d789770d02055c4f5814d136a1d2c4de866d03c610f421f868908aa13bc021818b0906367c2cb8d5e82af378421e81e7006a055c4da41e79bc2237441e81bd0116262a0d7cde103571fd405c89c8835314544ba418d9bc227e40c680af0ff206a4336843d139a39ec05c8f6b1bda25ec4a3822d11ea27b42a48d6283531fe40c680af087a110c22089cd13de39ec05c86550f1a25ec0d4857b03be19ec46a88190ce6078c21e843f1c6a37046098c0b181e165c0958509096a1c9205cc68b092e10a471a8dc10172140a0d4c1a9047e251a0d4cf69046225ea0ccc6730aca1e640a6860f0b49063601189f4830315b40c081390f75008e01180af9bc204ec4b24023804627ec0cc80af1b7605fa057cde113ba10f40578dc1027a05040998175031a077c60f8977038601da0c6cde103c227e2057c673087a110446488d50352063405741a99bc210f4221811f028215f44f54199804627ec0cc8dc10cee10f4221843f023e04f40a0813302fe05d44ec857d11aa))) (q (q (ReplayFast.packedGroup 6 0x932041c6570cb201be3f98aa680d71fcc5a540318a8a030c092829f03e218dc31a88451086221c46c84ff064e15fa011c7f300120c7c5a5829d149a092c14b83250a7e09bc348854700462a9c0f180b90ce6373473d810f00d61ce43a78d9317360b4c426884f075e0fd42778873107601bc15d8be70202049c0de402393c229340608e8907f209f441f884510861ce4411887711b2391c54a82b50cd6060c3c68be7051603842bf8c3d020e18ec2b18cd30062020c053802311710c9614e80cf15d602e45538e8904fa210c412873911b223ec7238a950d3e19ac3c6863517ce0a2c2bf431f8fe6092c19c82d506520c7c50780b914090c7e12587f30672031416a8545064a02e46e6831f0e720b747698ab6864b092c3f983290672031416a8545053a002434780dd14da181c0f2868b06760c943158aa1011a0284619433b8802159473e866b0ca22a343f584e507ea1ce4797432986720a7413e87391c8e19ac780882511f62114443854518da038406282670d3e18dc27d833b06520c6219dc5451e0221144118c6d01c203140cc8ed306522c72037c24f1e2201ba19cc009143e00242a28607019e2b0405c8a7f139e0ce4086808b15f50ce640f82dd104a1ce40f88e470cd62d3a193c739064d0cde1fc833a866b0e7c0cb43298aa6060a087c10f15d50c9e3c68a94864b154c6494323818a164218fc607141d0c763038a26863329242268a52862f2b047808a6c861b030c0628a748367181c30185fb1485033e11880ce833b08c40d941918f1e067208bc553022d042e114810a827b04f40c8412f880e04ba17ac1e31fa50b2e1fb82ca817b1c2c05e4145884a051215fc41d057d05ae004816a85e717cc46b42db8462203a15fc16112bd09f61fc8990841f19646304089881a0222037c7910f2a01ba106c4230419055e344827c80d737343a3874f0ce626ac73d868902ae05d4035420d88f21a247018939041e0834070815b09fa23dc3ae87f10bc5092e22385450495014620380510fd1092e3fc82ef0ff2092c16d87f3178a195c15f80ce85b70b6c17542f188a2113c0d4406f80ce01ba177c7f316d90b6e1258ecf05b50bb620387970fcd0bae3f98adc85b71fcc16d42e78c0a0b740cc42db80121fe416d8447018a1a3c5d38a41057e0e8c17380dd192a323464983c30aa639f431542e7818a373439c82dd1da62c5216ec657103e208c43488ff09fe18dc34f42db8fe62cf2132c8fb081e23fa059ce0907d202cc2ba404d82f60d72024c265009a0124600417b807e05ea169c689054e3502168ce351b8239fc72842cf8fe62a1a160c55309f9009e01382d080130c0400442a78cd6115214fc6590bf90a1e2b28d1c84ff1ae4719411589d21d6c08a4045808a01042d140cb8d12032a0c1c4790b8d00660c1801884f32e6c3d08b8482d30a9c0b482871fd905a669f827f1a9903b62eb8e3b1b4a09d473180ec819f19ec42589f2813f11345734009903a00247fd89ad0f26111c2a289ab0ca61d5c6e68e7d0ff2033c033809f05fa120445a8eb301c2154c1ed81691d0a1a7c47c88ff1c06208c16080c3021105a60048e7d0ff226ac7fd89ad0f26019c04f84811d66154c1ed88b501c2111c2a286410f1a1d5c6e680cf1d9e3f343f98a99179637145d389a3148205e414f879d02122c5441083a10e4e20343ed400985fa1fe44d5866b0c8a190432189ad0f1a1d5c6e680cf088e1514167855308f214d413c80f102d233d400442799b9e09e2167c3db0fe62a645e58b8d1782251431a82ce85a3185c4be42cf8cb217e463c42cb860e048c7d942c7895e128c63142c1950227cc53242bf8c0e2902158c5fb17950aa6629834e85471a2404f828580ce1204142429f9ff626b44d587930c863edc04f42978c0e2932145cbe7024a293213ccecf04f10a16274854f0a650a060708e2284af185c12b404f808a013c0ea419b8ce2066a13ec8f70bc509e600f83c31aa9007e00f827884af154c23c8256803f007c1d983a9145109e600f8a35075e2e0a138c4170842286a137c5470a8a2f62059c645016505ee0208c00804f05ec01342678bf6181c529425f8caa097a130c3e91f861b0a12fc65717cd033e067868f0f060c047ff41738fe629b2013c173004d095e76a817b0c71033e18080cf0497090411f81878fe62902064c1811f1601dc030818700ba1b0c06440cf8496033c12acea907ce3abc0bc80e700fa064472c424b8602086e120823b03f31fcc54c41e1847608fc0d7c7f3140905ae1808090826302442008673043604c47b58e191c7a370405a811f1c8e39ec68587390dd61e6c3c282ff1bda0ff477281af02d608c45cf8b51176e384459241af95662b4c55e8e11159505ae0bf800102d607e40f082d5035d04c610d867303c602442008e3d1b820bfc6f683fd136e03d47238e7b01561d3c7398255084a0c5c21d8ee306ea1ddc3ba8ec706621aa4098817d049504c621881311566038c57f42558ce602441fe8dc11cf6086c6f68e4701ea0bfc12a868f1cea1dd412b42559dca095212bc7ad02fa0004098816b01c6078212ac17f049729541148af284931fcc52b409b8c4a18a42ca8d9d013506ce4f980e30365086e3398091085223d477780638d1a330c03140919bc2086a035c79300a2019c6ce8fd508f63be403585331802) (ReplayFast.packedGroup 6 0x101c08bcde9007a061a06bc3130fe608ec73e803d052e19643478a4d14ae151433b835d0d3e23ec4128f01143e045c3128a4901ae0c640508a17011e31921afc5471d4d0d762f985e714a50d6e337807318a90a861508c1a86b3180c2fd8bdc86a70a7413e4295882a0a521a8c30708323eec290434f87ea197c06383d918b1089620a8224845708ac21a42e382ca0d8c7e4429584562632088c42d022109b613682e30df20a52190c2c7064104761f1811c858f0d3c163814a869f127425484ab18cd0c864f48c6e841b2afc1908acc829f1a04106400b8016053a1a5c30705150c5633589aa846f19f411b4225844a0b0a09bc315026e368a1a4c5ff177d0ce65838307161d05fe5c08bb904d22c9a016c17f06721eb40168bb886731eb47d2800086571e3c0948cc11c7238c2156c41107e210d445381dd02460c1c156432184a62ad2159c95b10260ce210ac82513a207bc3198214855b221441281f303de0cac197863305660ab4190416d875205b2145c3a71c4a0a2a1a2c3cb06b10d0e2068cf2809337bc02443418b7639847e441db83a6173c0ed433f84a62c3a19ec42d1fdd0b0e1f982c286730fdc785430587ee34bc3c7835085a334bc424895a830b157c2f5818482db0ec4583414d8d0619940b6814d12c105166f0814484b3196c7104145828a096421482ff144a292c1808a1d14b21a34281815b1c12038414e8a15080210ec1c7816701ba0b4451c82690f42225409642d1943a031450a8401085210ec76783b714aa28c47fa8a5904df094c3cf8ca90d1a0df20a2c25904de1aac7998a0d03be0bfc6d980f51c6a19cc51289b71b9a39ec50e80b5083e0a7407180ab015a1d3c3a3814514720b4452c87a100a2300c2d041459b9a1ce46d98a1d07fe10940a283ed14b228c418287dd20010cde393808f18690b9e1cc843484df3784137405980b21faa161ccc1074a1dfa137c2590602096417f82c3143a289414e826f141a09641fa8a4b142a094c0638167140509be50e8a4b04de0b0e01a8a3084df28941fa829d14b2285412980c71406373439c822d056d031e06388591e01097e070899684b328fc3fa8a58829b148c2e1414b9bb237ac2528c70825f21f44498334807b08fc01882e7067200c43f982e7007a097c206829717d217cc317865315d6057c0878bb3025e2e6c34987eb13562d2c590814b0243094c4eb410f88361e8c090403d847e00c417383390062111c3f9803115d60b9c20686730fd60a5c5f481e30d1e00f45cd8e7d17ce189412c8bb3028a0edc17f87750586029c0718cf0807b1fcc01882e7052e2fa4575815f0ce626ac5a5840d0fd61d1c3a787e90f1a17cc33b868f07ea0ebc5908253029a043c41c853f04de217c01e83368673111c0b3cdb302cd0cde7e08be685cf08fc17380310672111c2f9803100de1fcc73e8be706022c8403583b501160cda19cc2e7006217cc03787f317361f7c09188431076385c590432581822cca18fc7f315d50b9e14b80310fe62fa2145c3a707de10d2018c7f90061007e00f83c31a3509961298560846f05843d28e1e8137094c1348d32806308dc14b80310136059c11f8ecd05ba181c6e6874f0e7239ec33981e30cae1fcc2a280c50d3e23ec43484ff09ca1a34741805900ce0b9c132847b1781059e206867303c610a47b288ed01ea3d8c71a83c50f8a02ac7c8409b847e0a5c11b80311cf61a3c3f9809b0516181c0b3815f1b8238d473a8e7f1d8a348204dc297026217cc2a2865720521a7c47f882311fa20ec19285f3156e033c17f8b02807b1e4401e80670e5611ec17f8fd51f32026c270410f8d3e249c47d83d31ab100c611f8297046e1fcc01885f30cee195c4e7810f067a17cc33b865706720c7a087c6770be6195c087833d94fe151434f88ff10463b4c539410f8be619dc32b8339021d00c632b816716a62ab40638f010c0e211441285450062221c47d8bed0d3e19ac31b8d431c8d0ce641288fb0a8a1a7a179c253191108de3ab8dcd05e608dc18081f885e70a5c19c89ab0cd6293c4d6878d0eae373418087f315322f2c2af8125128a0bcc5c685410677045c5e043398602059a0a6c08b118104be187814d025e1012194c3d906550c9e2168062864b3b4c0458ac1076a057c0dd40638ce63bbc0318dc0863f3c040f88e7d169d021e0738086863b3bbc75e8dc0852f008c14b844683c31fcc5264023804608740f04029875e0fd401441e183c20c7c14b831c863f1fdc0f08297030d0c763fc8a4083c3008c0f082ff203507860f082970515099e3f98ac083c30a5c00482dd018a151433d86570fe60c7476981e1104639f447f82670d3d0c763fc8b1483c30f2404581e118863b8c64642dd8fe61fe459e429f82a6321a14bc2ff00450a2e3f9824d8ff22b72125c7f9153107861d58edc821f17247808b3082171064134900c81731fcc51340838fe62b1a011c0230496020c05c81e08107008c3478d6f00123ccc07a89b70ce6373473d8e35015a1d3c3a380518d120b4c741865100a2019c240853c8047008c05386570105029e3f98b768107008c12580090fe6289c18e8b2b0a8a03140418a871b9a1ce416e8ed31605020e062854508023c040188845104a2dec44388fb0cd640e43f586371a85008e01186570496020c05c86930c5a1fcc5268aeb0216)) (q (ReplayFast.packedGroup 6 0x9960da8ecd04971dac160424983f2029c0fc89fb02423b044218881108a21dc41180c118ae1e343aa83f50556094c5af83a511a60ccc09482e3006e0d7c7e641f985fe01aa084c253187d01ae3fc810902d601ac4d6875713561e346e6866b03c31fcc54c8329179506ae1c8836c833b19bc0f0410980d60b6403582dd07ea0a740ce89fb1b9a00f422387390e9e151432b80c505aa0aec43c8899102213fc08484e501c2061c3f98e7b081a19cc0f1831b049a0b4c34689fd0402046a0cec06b05ba048432c8e89107e380c4f981ab033a07a601e818683c31a3409b8072835701ac16e812101820a7432c8e89107e380c4f9827d0e720674223854503ea03843f9824d1d6206ac3fc8ba7040a0b8a0d5c68d0cd63b0c3f5419d8fe637a41f2866f18ae04dc039868d049904860fc87f70495029e3fc82ee80d701ac05389131b6626b40b5878d059e0ca41ae40a79bda01ac0538545033a0c6c0d583431b9a04841a941ab80d606746f680a7061a0374200831b1fea0bcc1a9419d8fe62caa0b4c00319461de41488ca680d70c0403540ab8fba34c2035cded007a01ac055829702ce06ac0be85450cae0b544e980ce815701ac6e6874f1cf619cc0f1840106363fd46f68f6b136e38d407a8d0b0f361b040558277007210a471a80b5005610dc0b4836501c60b6c0ce8ccb199e333466b8547096101ae6f6803d00d606bc1fb81ab131e030c3f98845142e099450f41ab807a0782035cded08020c6c7fa837701ba06ac1248f690f5a01e4000806b05da07a2035c65900d6151406181f51926322c16f8773193501ae32c806b07ee077414e8e89018220fc5fd8c891a62094c58541ab93e606ac427836700de224c2a2865705aa033c53b87bf0315092606e8249064632221bbc3bb1d7e0ddc0d5806f05aa0de63f98a7e83cf06ac0f3865700dd0dde06e824906460d941d68ca283cf06ac03785450be2033a0d5c1ab03cd0dd614e885886e70a74698414f907e154c0a741f59bfa07d20c7c06d031d0dc61f783a50869062e1c9818a86df0fbc1d2899e86db0fbc62043678fe629ca1b2c7f3156d0d4e3f98b02818f1fcc56b400d801a094c1ea80c6823b0fd408e43298bce317a192c7f3159d0c8e3f98ac104a62ada18cc29d018d0c5e52e825314b5061e3fc818685df1fcc58a42e38fe62f2a163c1291a090a963ee8ce680f701ec53f42a1860e0e4c15040278ada009a0acc25302b104661dc81188543106c171422b882a08aa063c3f9018d043e20c810e84f7179416341b383662f6a011c5ad0045090e0188b5a81730c6c05c40678636019a066c0cd054100f60ca803c84130bfc018418d875a094c5af41718056137208ec29d023905be19482b482b30eb41b241378a9e09ea08ec30707260822072c171026d01ee546825314e501d60728092806f187401b4011802210bc0f28dc10ce601d420681331ec60a9412140119fce00440b7818d00f5004621781590a0604cc008864902390bb63cf87a315250ace767809084af0c1c1cb82b284930c8c5338aba841f030c192409f862600f418d809f0ff20bfc0c3420389d2127a0dac367041d02e601880d7013e08fc34e869b0d2a033c0be409f80ce00c406b8319013e05f473e8ded07f6080c0da85ad149e19dc4f980b91095080e3f98545149902e62d68a4f0c5e195c05c8a3682fb1fcc507409f85de0c62033c0d70046019c0be8e6f0405019e0b5802306da00c406b80671cde37b4814809f1b26213441282491d821fcc5a9424994f60b54551409f8fe62bd2033c02306da37b401e824880470dbc033823101ae13c40118e6f047605ca033c36d06de00c406b80671cfa1fcc004865705aa2d3c2a285fb019d019e3f984f1004639f473780090cae29b44e7831715822bc42a28353108a20942fd8739110e23ec3448a9505da1a7c3c980670c6e095c04f84fa86df0dbc118837106de0db40188ded001239bc0f3c06f0fe619ec0f38b4a86e30db46f6829686df0db406b8ded063d0db6048836d062600c4223800905aa0b721b6c7f901ae0baa087c29d1c0100c61b6803101ae0b640878e6f046208ec52f410f8106043c73e85fb06bb1fcc5bd410f9cde39f46f680a7021e19ec3f98a870a8a1a7c47d88251e020c04595410f8cb2195454140b982ca043a018c0b900622884177cded007902e601887f916ad00c605c83130ff200c206bc7f901ae0d74177836d8fe62d72177cd0305dd0d9e4728ec08063288c0188b6886bb035c1ae80b99bda00f405c435d81ae0b663fc82ee81af035c1ae87f906020b621aec35d0ff2035c1b382d9085237b420080dd1d7e0da432c823b06d603043468e091f9e038464a869710dd0dae3f98b3086d31fcc546436786ba0d9c1ff8f651bd2370407a81c10f890d9e06b83618ff20b621aec0d70ff20b646f6803d06771fcc51941679bda059a16cc7f31719035e06b87f91a060d7432c823b0fe60d84004816b1d9a17c440e9021135a111c5e5878d0a8a157c34f88fb10be15ec226833a825b219443d83a112960b6409643618fe60d7432c8b3d1d8203041a98845104a1ce444388fb080e37a473e87e70fd60bb42238bcb0f26019c2a285fb18da083c070863706ee13ec2a9844d17810d766818e6f03f1035e06b831906ba233c0d7435d87f637a401e43198ff2) (ReplayFast.packedGroup 6 0x9ee0048b0684f30024580427780122be2133c009156909960048b0e84bb00245894259801229f212ac009152d09360048aae8497002454f424980122a92120c009151508fe0048aa884770024593423580122c8a118c00914e108be0048b1e844f002458d422180122dd210dc009150908460048b7c841b00245b5420980122f42100c00917d507e60048b8083e300245aa41e980122f8a0f3c00917ad073e0048b94836b00245b941af80122d120c9c3f918a1061e1118e88829b0794009902d029a23ca0bec65f018608cc28c4173844207c20b6c3f30efe08d20b5c00916d608e4542416980122a4411c8ba482cf0024805416580122abc11c8bd082c7002457b8223155d05660048e2a829716bc22280008237046c004875308622c6a09ec01102621e0c73d8dcd0dd636ec3628e350ce6078c4fd8051936e03d4056805082670024323412180120d245e4411b864209ec08d814b0942376a08dc4ad2045045e0048b3b20122e2a084c0090419035e00480d7177d03de004816c81af00243fa8be2813f00240b68b8b075a2c4a041c00916762e2c5898bc304a6150c001405f8cce00446c88130802339bc6c18009002201bc05382ff1715004603782ff00221fd40048783068610342d68b3b0f3e08046e08bc90bd6002473d8b130d820eb41298df71b6e073c6cb401180de020c02f80108107002403785ad03c6020c5e88af716aa0ea41f79015081a0d0c33f822f137e3d6c5dc88a5114e22ac701887310da3dc4070876b164e094c0ac8be30aa6000c02a80f701f60ad4626829b05f1020e17e806f9b0601bc0418e6f0485020e041809f018f10a4031409f80de031a041c06f01ae020c737809e81af01bc72480c7818e39bc053c0091e3d020e00480831ed639bc5ce4083818e39bc0048b87159a3b8404187a3068a029a067c0091f41027e0048b87013e2b32063c0091cde2e2a041c00919ed01be04186731b8236ec71a8eef00de39ea05cc0090171028e00484268107360c0518083017b00243fa8b80814f104c1178e051ee5028e6c180830012028c3c189fb157e2ba473d8dcd018a1e3439c8e8110ea23640048dbb1b82029c57740a388260fbc1178f731c06229476540838106028c1ff8e351b8236cc05a811f1b9a342c39c80bd1b0600245808b291c222d8a05ecd830012370409983ff1a1616b471a8ded1b6639fc0c98dcd0e72047c05a80bd157e2b547088ab4817b37b46d9867307fe3e6c18d8eef04ba342c07180090b5a3e943d68cc919da059405cc33f166d028e4fd80831b7637840048dc1023e38d405a86730cfa1f744e28adb17862dac5e481df0846038c2af865b1cf637344db89ab0f1a1ce40518b3b07ea0a7467382bb06160c2443888751c0621ec40c88d904223b44273858302c61d84178409f81c60d02041c08307fe342c04f40838012020a053c11f04b1027e6c1800915ee2e040bf8b271772038c15040839bc22f4203dc6251a0901ce2748eb880cf2ac40458108807b0ebc7ef40398d1a079406981371d860d6a018c68900e5008e17a81308013008c3fc80088047019c189803d004639bc0c3400980720bf401182dd0062151401180671cfa101c0048117007205a47aa824c80131fe400440398ff200e406b80098012008c175400980121514018c02300720d8418984468013019c1898e7d004600e4223865700f60b74004824d019e0bf4018407b80f6019c1188e6f013d01ee01c802300ce0c4c22382d5006203141558e7d046203740b48c9300f61fdc2a9835880f7008c0908ec1107e380c0338313088e08c401c82d5006205a473e83db05620a041254067804600e41b040239bda01ec0418e7d00720bfc06b80b91cde019c33b802315da0c7c2a28173036a0c04133408380f600e419282ff01ad01ee6f6807b05fe02e473780390062019c180823103cd01ee6f6803d00720cec6f6803900f60bfc4d5816b0be200c432980cf0a8a1fcc5cd407b846210046f6803900f6020c7b58e7b05fe342c75d803100020b5413c408380f600e41b48ec1107e380c4f9820880f700e41b5406f826607943468077027a0954056811a80d7057405e404984a60ae415a873907b23e5c54a403980de00e40f4803900de078c035831b048208c43398e7b1b9a26dc6dd8e350dd61e6c0568e830d1a0baa01cc06f00d608c411f803902ce05f201cc06b00de0ffc685820104620bfc0f1831b0ce639ec6e689b71c6a36cc02486eb0d821e6c16280151e7200e4214808306ca031c1918269072610dc6c0406f80d6086c035806f060208ec1bc406f80d6029c01e823b035e01ac05384011a1608ec11882ab01ba0c6c03780c50fe610045368f69155a1eb41768ff500f632a2053cc5700d637b46ee881d1e760672035c1f9014e061c01e89fb00d607e40538187007a078640e81e083d327ec0f441e18ed61d5433781370a9e089c6e440a783f2029c16e816b135a1d5c4d5878d1b9a19ac3fc81e0814f0924053424d978e1fdc6de4169824206d433d8679043a0932053c1f9088e1514155831b014e094c0b48dcd0686275a0b4c1f9014e111c0628545055601ac06e81211d820034636884510860384411887711021c3c0868fcd04ca17940b4824b8a8a09941258bc682d30ae439c825305560c6c33580050fca05a43c6838f16bd)))) (q (q (q (ReplayFast.packedGroup 6 0x7ec32885d311ee1dcc29e405b803200d46e089fe80b334ec4ff40538486086c660833a804f39bc09e40199ed23d5400c89ad0605006675483e11d5e3b3c00c861102f21a2c02d8527004e1b0475d85e30c8615ac02c402780b6153c00c834d1d520f841f38eaf0c2e18540bc8f69062202747378061010a07441a3802700a5021615481d280b7079475780190c2e016c24085bf0a6202143f0877b0e3a1cb202dc05b1d520f840bc868b0bc6190c326856b0a661da402c405b9d520f847578ecf0032185c30886151ed2079413f8ebb06220274737819d00c2050c23281d1068e3624013c0c901b9006600c86a900323abc0bc85270bb6190c6c840199ed2081475780e701d60064767805b048a0b6c1ad8307004d016e767820502f23da41e081d6804f04f412a82db00ca016c19f8039060a030c17840199d5e03ac0738f69040a04f4108801900b63b3c0f940199ed20844102813d04aa0b6c75781d901ce0194013868b050e07cc19f842d003204a4807809302423442108c259042209641108eae84b33da41028251827a0ec20eccf69040a05e476783c103b1091611c813d0fea0932108c2051ed201940138f55050e08420edc1db0cba0d4a110cf69040a039c075805b00ca3d54108c7f507e607e416c833308263e1a102cf551ed20324181404f84720ec2013c179009e009a0fec24d12a608020f9c2db04aa0d6c102833e8387070c1b241db87e6254c0f982eb02520d4a013c1791d5e039c030856d004e176c2408ecf0bba3d642ee8df304fe3c5a0cec0d30339073617882eb07220d7a0e4c84106d9070e4a9835e819300d4064804b809627fa0e0c33504f506fe34284c30b8e1a9a0d1c6451ef905be1d78fa682cb0fcc122415988220b9a0a3cc1d06a104fe5a381c9168504d66f08258825b0c3411183648237090411182f882330a841118258820b0424111825904a60902081c231018e099a008c2ff002103fe1fc8df1057503e6118822304cd03de18f8223049101ae422884310ee22040b74011860203dc1ff80110de603dc1ff80111a160d9c7b5830106f209e41218cf304a60e4c03581f904860d9c19d878f0f42365475d8d9680d703dc180800e807f0ffc679800f1a69004607b80c706ee0c041bc801107fe09e41b5808b045200d41218cf304a60eac6448d35187e22b4050803f10020e0403884871a2e34cc0358d3881ef0c041bc8279043603dc1b58233076a00d41218253069e37b411040f781ee00d4721842902b103de18083790436030413c824304a60eb407b81591fd210e46f68ff501ba322207bc0f706ce342c1dd83e3067903de1bc821b0182090c7b4821104f2094c1ab87a3080237b47fa80dd034501f611981231e4601f206cc21b04f20dac119808b006a090c09183ab00a3340462182471969004605a80c51c7e0882007cded001e073406c400f9b8237b41ff86730fd2152400887eb0e8e0d0c06381e31dde38d4007838d1dc60f1444f833100561ddc271811a80230ffc33987eb0e8e1fa43758ded03c6004471a8051026103661ff86730fd234dc6868047001e389c44f80110d4a1a0c098403f808200fc0fe409f988e30dc0818c7280fb0c1c0918fa280cb019403e839d0fea0d6203ec38300ca03dc1c7807d00690196032838f05e6027c12e803507420d6c03ec07d1cde3ffa03ec30f02320cf2032c1950705012e7ff868d1c260bf40b58169019a04fc025813504d21a3470982fd00ca27f470a81c519de03e462d4065874209a43468e1305fa038471d812d10d6036403283e900fa0944164829301fe32b203ec40300fa034c75640d98806096c6c580d918b6403c01f83e900f90366082828f1b861de46e3407d934a32b40818dc280973ffc3468e1302d203341d082fd02d601f4201879d0f5a09fc1888eaf02f23aa403080e101ce0f9c1f4825b025a0d54496878d1e4e1e1415180d9009602a47b38d9d0bca1f6c39380d6827f03347ff868d1c2605a417e816b00fa100c803813f0f5a050e1888eaf1d52076c03083e71a4d04fe3d781358f420592066c25d047208c203ec135028e050c09f83011ffe0874346809d1d6201f403b82611d5e38b406681c1037e070c04887ad014605ac0b489551c2a154c3d788bf045e089c2f48234801300247c743b1801233fa19cc009067105fe004817e828b00240a2402d801200b206fc00901bd0ea60048f14874b002480a43a3801240121ccc0091f790e5e0048f4487170024770438980121aba01ac00900690e1e0048ffc87070024801437f80123e721bec009176d0dee0048a1c86f30024594437780122b121b5c00914490da600489da86cf00245b1436580122a421b0c009170d0d7e0048bb086bb00245d5435b80122e921acc00917710d4e0048be4869300245774345801229421a0c00917690cfe0048bc8867700245bc433380122fba194c00916a10c960048aaa864700245724321801229aa18fc00915d10c360048ad485f3002456642f580122b6a179c009147d0bc60048bc285df00245df42ed80122cba175c00917310b8e0048a3085bf00245ce42dd80122e7a16dc00917150b660048ba085ab002451c42cf80122962162c00914050b060048a468563002459b42a180122afa14dc00916910a5e0048b3a852300245a642818012285213ec0091649) (ReplayFast.packedGroup 6 0xc0400f802900fe00ac18680c706c901fe15080c7026900ae00f8029010a37b403f802a810b0be4063824080ff01cc06280c7063d00ae014801f1bda00ac06380dd00fe0a74008407f818e0fd41ca8307032a021439c8a951c8e1e34335815300122fd41978bf700fe220a042c3f5010a39b400840859bda031c124887110ca021203fc07f083a0932042c0c70126093415f8324805737b417f802a8053007c00a8ded03ba07ac06e802905420be4186831f14ce0fe44c782ff17f620fc1b983768053007c00a808506c237b41af898f10862204091820f0562010c1be809d0f1a00a4132409d88021fa433582d10681021600f80151bda0214176829b131e20fc432804303e20afc1944085885237b40f5801f002a01cc04282eb1e0220fc4228865104609ec045810701c202ac346821f05b20b740ad87a5066a0042042c3f91bda07ac03980dd080206541838395024607bc4218881065e1e343f4866b053d005600a81950602100417f8ded046600ac063809d0482086c09a80dd049203140818079010900ae150832105f20c3418f8377053a03141fa8dcd1cf6370418383950e721e3408f8db8802b0654180823305fe035c1908e7b136e37041f580151ce616ac13a810300561c0206bc31b05fe37b4063809d043604d406e824d049203143d0810300f209a405587ad1959007e00f8229006a0bfc06b8ded01ce244c3358e470e7203ac1af836706c20ac47c9829d018a0fd44cc40e781ae0bfc01a80e701d71a0473b884f1126057469287a10382090a073c36704ca0d841a08f93024e1804427883b1c2d035e11482ff01ce00d406b40e782ba0d6206bc39906b2039c16c817f04160c1c1ca8362803f035c0ae8195040e281c01a8065032a007c1e18ef3014e03ac1d889b71b82005472840eb832a07ac0918212814f029c16d40e781c607e206bc3590fea0d6a064c043012102960ee83ef01820852044c035131e0b6a041c9ff1c263ffa03ac6b908b501ae03583af075a0a02035c27b076a0b8a006c66309d21242002c065027a00140b382db04823f6420b82d8800b04f40328005076208e40068fd9082e08ea002c4f1055604f406e8065018a097408b82550cbe01ac094833f00ea00143de8d150c3a0cdc1774075827a0954155865f060601d443c8847030e087417a4075855613c409e80dd022e031418180651946095432f806b02520cfc08f825d07ea0ae415a873907b20f0403a82ef01061c9c3bc8ca680eb0394335865f07ea18747df832d1116211c0c382f502ee3ac403a81d480d70fd403581f680e70314060824880bb0aac05980c11535016e3008bdc80af15547598ee4809b013410684210411013620b841303f1010e02181e5054e13bc4db805c8087010c02e805b00320c72021c05d009a154c23c804302ea05c402b805d003205ec451405780ba01342a984790ce610340ab80a509f9013602e8673018e0064021814500ca016c34581e50c5606cc06b8e7b1b9a023436086c50e9e022416982bd1c52062402683c318b9010e02e81e51e92066c02e86710d160794039856b09d2153c02b80430a2d015e3a8828500ad017602e80c900720922064c019019208cc07f40c981ce0c0406440e780323b3c10e80c900ba016c07383f7103a0514178835f024626b461d83070f1a0a2a073c81d05d5032602e805b00321a2c0f280c901820bb41bd829b0cde13a42f08073052215740738cc08193017402d80190d16079406482ed06f60a6c33783f7024613a42f0807303de03ac148410b824a0b7a064c019019203fe01c8144819300e406440eb8aba039e42188d9032103261fc805d00b60bac091820103de2114421882510ee220445380c9043a3b3c1788271039a3d6a064c049045d02ce06180c50269017600c84f1028a016c02e824104660b6405582fd1d9e090c1b0842106020b6c1f9895307361dfa055c05b01563b3c1b040ab80b6090400c84f1028a08cc1768f01104a229c16c841d0156324416d40ab80b6090400c84f1028a08cc1768f01108a208c41f887b018600440cc827b01be042c08784790aa6097a02ec05d012602cc76784f101ba00640a2823307ee0f744228823107e197c06181dd019206640fa80e1043a039c0558553030613f43b78e46815706d40f481af06ba0a7405540c9843a13c406e8019028a08cc1fb83dd108620ec41f80c30246077407384290192038407d821702b606dc1ca83ab04c9039e1ad820d052e2fec1b940c989e200640a284010a8614fc11983dd107e21ec32f80c302fa022c13c823b04ee089c210829d05ca03fc23c875d0e723acc3f540b39d9e00642788145012608cc1fb83dd1086220402e830106b6272c165409380ba09541808ecf026a031427880dd00b6081c1b2801105ae100408180ed010b3fd413482531941017600c84f1028a016c219823d043a3b3c61d805d04360d941df823100ef03b43db405d847a030c0b2405b80321a2c103805b0852031c01a8497043a3b3c28180e102b601dc04e80b3010a024c0648233026a1e8402e40c9840e00d404980c7016602741bd810f10fa224c1c387a1032d02ce10d823306d502761b2823305a9024e081823305010216180805a80ef093411982ce80bb04bc087405b80b6006434581e5006a27fc0c0814900ee018402e84ef0166)) (q (ReplayFast.packedGroup 6 0x392c02f80230065017e01980ab0ce2019c6da8d8d0d52017c313406780f2003401f8425006634dc08f80c70ea60ffc21180670262404c7d34067806606b4055405f801a031c69d8ac90156035455c87530142147c033403f8156003401980c70ea606b400c4033801a0bfc00680c70ea6037c11383ad006a1e0c01f8253035d003604e8bc1013a0bbc0558f6d00662b643a9805f147a108c0068b6701c63e4c428887f015a1d7476880a2815b13a43428671015a399a006c09d05de02ac0f1800d013a0bbc0558f6d00662b643a9805f147a1dac056c55d0d021794274854d0d0a19c40f180db0a7211bc09580e10262388c0af81a08157360c04e82ef0022027417780c706461d4c0f380df01c60c0411381af04a603141fa829d056a21c47018e2303d102763fa8078804740c40a2401b804613c41038753013a198473e80ad1b5e006c01c898f107e380c6c7860d0c3604fc0a2401b813a081c3a98d2d13da0064278809d0156392c0a2802301721a141038753015e123441f80391c0604fc7c9801b05f62dc205ccd2d013902be10387531cfa123401c865f0b9202b66d78b2c8157027401180a38fea36bc59c409d80460c540d740238d02081c3a98023109a37fc3fa8d9300220bba011c4230556081c3a988251e0200e404e87f505de3dac16082070ea6037c1d7840d0cda13c46e08e351ec6047c0568fa7004502761038753104a3c0401c866d013a34dc70385991b1d02761038753104a3c0401c8d3b0fea22144398b89018a39ec3c6818d162100ce2a680328127047c69b80ba810b071c00c407d9c96006203ccde103d101de5618223150501ce2aa8c3080c3321c612819f1909012e16c833302520932004c009058a0b8c0948344801300240858240807b017453c40399bc2092a016cde106b90076234847308cd00663d68001034a1e7c3d18bac802b005400c814506260072013c7f5059d00760a2801d13f60b1200ec1451bda0bcc16a82e307220c1c1f784110eaa077411c8435114e0f0c6ad8c07100600741bd80c1055e3fa200ec81d0289006600e802d06020074013802d0f060064018c03105b60fcc120403187de0fdc12a4019803a009c0168783006200641af82f1007a0924175841105860c541a94019803a009c0168783006200641b082db02ce09044a9884102b1006600e802d004e1e0c01882fd071600e400c83b080730d6c0b481c306ce2094453836e8033030c3c1830700723ffc11c816b0032082404887a5031622444128d2f062a0cfa01cc3dd107e20947018865114e05641068d9b04123e4c3d282f500320242018c38b04f6099411780cd046209740e483dc805b009c016827b04ee0ce4132822f07ea03140028011053a106401881eb1b9a040c39c81df054a08ea018c277053a100411780c507ea099406e823103ba00c475f8f6908520e3c05187ad17fe3f841a840318462106407c826717e60f72016c027005a04f4018838b07820142018c027005a04f401580dd08020bfc0088ff5191200c401c8c8a806301e471d802f021100b6013813d004e0374015802d007a00140188296805b100417f80111fea00b475f8f6900f225b40518cad195200e613480b906c100b608c83a3020a2ff4016832106ca0474120402d853a088c1fc830d05f20ad46988870804f00d4737802706020bfc72183bd01ba00ac214801102c603e40168223061a09a41d08cab1cc60b82016c32106ca038c13483a1190238ec6554027806a39bc02580351cde409c7ff401d804e00746f68fff0059007600e813d007100760f287550cde39bc0ce801c806308e409a402d8a9e1d54337881d18ae04dc32780310059014606e802b191900f617882390491007e3fa8332802b005400f8051007a19cc4d5819500e60d6c17a820900ee0b6c01a8059019e18046e08eef0f4204e402180610f5a189467c407786360d0c1ad839505ea0a5c2068195078601dc1068195022e097466e808b01d239c4626407786b608243d0819506360f0c1ca87dd008602443d68161028d01ce03983a7047a00d40ca83c313f603d46674073847a00d4042403d802a007c0ca89ff006a01dc03e803d04820be41768361073610447ec803905d500f603e819513fe00f41b282b101820e5c0b2403d80fa00f409a832100720e9c0ca89ff006a037403983bf191900f60ca89ff00fa06ac454883b114e209420883a7055a0594091816d12a602d4148829b0eaa146c01e809c80fb06544ff803506b60a5c12a82db07ea030408b807c80a3005400f80510eae373403bc19513fe00d41e1807680ff04cc17a4077806a0bf406c8085005a010c186807704cd014600a801f032a01fc4ff803507120f0c055805102a634040048092815706541c489ff006a0f0c04e808d0142310a042c08505f1027612582ef01be0d7415681ae80a3014462180f301f632347818d5480a300d4070808100a2301408f8d870996134c143802c81270b6c12082df072e05b203fce7b0f1a01fc07081951b8201940498995006a34ec11e833f04120d6c3d0860100861eb473a8dca812701946e081950786024c04880a30f5a39d42fb8dca81273bbc34580af063a0862042c043005901fe15082f5061a35ac1bf83f11b8200d408f834b05f100ae0598073053500a611b88971fb5005600f8015006a) (ReplayFast.packedGroup 6 0x325c0008da71939016e0ca80a10076309a02acde10691013e13e829504cd012e3af81a8809300f40e88d98807b00541c2838f03a2071400a83b9077600f409e803103963ffc02482db05f2090420a8435114e20944a982eb0a96012c16f865d1eae407c17680b50229012e2a584e901ca080c0a089a71ef6192c37580a90f0e23dc0588538809300541dc83bb007a04f47ff80950092095417a804b0122061419f80810412154c3cf800100ea19ac131804f01c2038c02a820d05fa045a027ce2310a2208c4d582970182041a025c3b9077604f412a81c5049e0cfc104814f1981012600a83b9077600f409e8fff0092012c1d283710586229c41289530fea0ea419987550405012e00a83b907760942024c25d0fea08ea01ec01507760ee41c7813d006200f47678fff009209741188267082a1dfc13d8953198208bc0658234809300541dc83bb027a00f47678fff00620e3c040804b0092013c45388250fea07f2027c3a50869012612a82f101860124030884510460432025c01507720eec09e803d1d9e3ffc0e881cb0196012c16d825502420b1c19f404b802a0ee401e81cb01960eec09e8ecf1ffe0744027823f00be012a027c015077200f40e580cb077604f47678fff03a2013c17c83490252017c682404f802a0ee401e80cb077604f47678fff00620e3c20a8435114e209402782df1eae2074176404f871e020400a83b9077604f401e8ecf00b23ffc0188415086a22ac436829901960894129881d052100f600a83bb01220ee409e81c503a2072c02d803d04ba0164104879f009e020c3468ffe809f35d400080750b3500f6033805b009e1fd411d80591aea32944b8859b0079019e02d804f009734143fa804a801b023c00640618a86003202fc5ff0019016e2fa800c80b31c9c006404992a6022200bc70b002d010e16b806e806f044c01b401780d23c1c139400b802e002a01ec14b123100ee046800c8073378400d402d83d60374015819503d608cc01a80090246100464381530cd6391c3f487750b320f32004c02d046600d40f5819500720be42148ded05d6197c13d806b0116010c34682d905ba17dc3cf800905da0fe4744884302fa20ec0708fe50375002648989ad0012054c31286c11bee344a01cc02d046600d46f682ff05d60c0412182ed04f6038c1fc808b02f900b61198035014d008e02c8034804307c43fa8296803b0c9c00a401b802a006c01a801d038e281a00ec0350036007477781c713fd0076216868d1c12021c281401b80360e1400a401b802a00d473781c71ffd0066226800c8027071c00982d7001f10940078e9a80270bfc1bb400d813a00346f082ee801b006c00c800d0072004c11982c0803700643a9813b0032003401c80130466051200cc049029a0124703892f004600640108013001a00f43c8801b103a00ec02d86830c1a12041748d9f0f4e3bcc76c801d050d006e0068039005a0084024892f0e72006c02f8019165a37b44c78b3e80bf0fe40608e891cda18b44b388708037012400c802d0026003401c801b0126064c02f881d16823304596401b80460064010800d007237b402f8123172e006c5c7405f805a003401c8ff903262dbc17d8b3e80b7003401c80790846006c5c78bd5024605ba00cc019007b00840168013007a003401c8145148620747ab8a18807b00b4006803900b605cc6f68049001a36bc01e405b809200b400680391bda2f4c7808daf168100660e38067003100860098a09005a003401c805b159239f4570812500422ae440e8ff915bd016e0098a09005a003401c83f70b92048c32f81ef15be20740608ab8805b0124030802d029a2b24024802d029a004c50488431076003401c8e7d15c204943008e17156100b60248e070f1a210c46c883f1c06004c006803900be39f40168a4917ba016c092865d0afe18d473b807c805b017c41f8e030026071c0168fdd1bda051202fc04900c2210c41d8013001a28b45cb8ded171e2c1400d83b50126054c02f407d838e00b2033cd2d0091008e024801300450186421883b00c20c6c009800d02a601240498ded028a0ebc02fc0490cca004c6f681451b5e363c2f2805e80c301240068039108620ec00986611bda05141d781231b1e004c6f68145009236bc70385e50b32017e0dc81bd02b602040098ded028a003401e80dd00c10126024800d007200d40e783f700bd012600982c1001a00e401a81cf0246210c41d8049044e244c0d98150809300d40e781af044e003401c80c110862204422887700260b0409183f70091017e1ee8ded03cd01761168d188027004c02e805f00fa1d4c21483011c862cb202ec03f1012004c02e8753007e019c18088cb1681019e0068039030a0c045a1405d807e003401c8f69060235ec63b8b43005a095c5a04013807e0174009875280bb019c17f803f001a00e402e80a3163202140c28c77162d028e00680390182019c1d68253007e017418d82ab1fd20eec00c4085801a00e457e8ab11632030420f80e30cfe06144a78b170a7e38da033c2ff007e019c3a9805d01460214582405d8556003434186150d461aa402e80dd0ef20f32051c753010a1d4c006803907f22d645648b9301823dcc20f829d01c62134428887310461c6a033c03f00273da4009405f901200fe20080339a160052006c00d007e))) (q (q (ReplayFast.packedGroup 5 0x41d84005852e0014178401184aa061419f400f9886355c0d38d1a8007003401d8280800337b4001800108520c04015800f0166037400d84011d3600fc00a8ff5028a3b3c0168135048208c4126826f0649000e0a6800180260044180802b001e02cc06e82ff005e00040d88003185e309c2aa8c3101fa13cc611809f01e23872001c301000200e43de4001802200bc00083010056003c05980dd1852000c17f8f9903da3f5a001c0010602003c06e801111e21554001401180020c04015800f0166037417f80110032009401a8c891a1e34543de8c8b192e0a24613402580220c04015800f00020e8c05986ab0232058c00d829d0fba046c1fa8d1910e234c4725812c803303e4118831904ed00060008013801e00ac1808de1002203e4118827704ce08ec32f85891d110006180802b001e02cc06e8013005e0004025802b05fe0c0400780dd0166004c01780010032156c01280330d0a30d41418c2b0346245417b40258ab60bfc0128c35050630ac48a8056804b3e6429b84c311dd006601783010056003c05980dd0ef21dd400c8025186230dc2798c2f099a1aa200cc0a100c230c2000c01300021dd44974001802607b401783010056003c05980dd0002012402c8c34800300ac00981ed00c2003c18080b3005e000401480dd05fe016c00c861b00b2278c3eb8cbc803301dc2c3801900a900a6009802f060200ac00780b301ba0bfc01481ed0aaa010a02dcc2d051a30d202accaf051a32ea021c0610d5230c430d8fd70b0e320c65c80e300320152014c043002600bc180802b001e02cc06e8145046608a418b8a61038e298c134839f0096156c35486130c3229a402a802914d9012e050806100e5010e009802f060200ac00780b301ba0bfc000814500b6309c2ad80339f3206fc35440018602037461381ed00920004646402f811600340f6814480270c04015800f0166037417f8011002600fc0a24013832a022c44e8035184e04247cc802e801f004c6c1803506020bfc007801480270ffc6c1801300660512009cd83018e0c041148013002900ae6f08043028a017c180829b045e0da414e808b04021f74210802b018e0c7c0ef80e3045225ac01a884d10a20bac4398fbb104621b443f83ab04a60fd415b83090616041c136829905263b4436780bf016e09ac025402b853600ac12483f9001208cc091825306ea064a021c05f0602378400d829b045e0bac14e825307ea08043ee80430056092468c81dd10e234c41af838501ee017418f404384021f74175822f06020a6c17f80c707fe010c679831f026239241af80ed023a026a02fcde1002100063ea87c10f96) (ReplayFast.packedGroup 4 0x2c76c8d1b001a004c048815f00fd004e1278006801b00ec04c40058036001418a8006800b001c00f803d00220054009825d022e001428f8c3f001a1d5401b4013804204f40098011002a00c40328023086a229c41289530752029c05281e10179007e09e8029003e019400380510a3e34d43fa8024805301940038117000a147c18180ef002a34d2013c18f02be346a011c0110749007e11e823904a2006200ec023000d006616781451bda1fd417940159ffe006c09e8a0680230004008866b1356409a008c001000f006c0538019003e005400e800700220aca00cc01d002a10b400c806313fd007e00e80150032079400f89ff047a0514166867109d21a342a7811101a2118422481fe803f0064013801f002a006400d801d024e001c0a98ecf012217b403d4019802a006400d813d003a029c0148011019100a600e801b027a00c400c8029014e01940268013086a229c412895303b6014c66080a501a60a42014cfb50039006600d801d002a04f400c4007800e007600d801d00623ffc009806500520b6c19f82f50412330412e883f0656380c14b8f9305fa0832014c3a5086a229c41280a71982007a00ec13d1b8205544db40038142000c6214007800e0072012c1f10476094c16c40098012004a00cc68d0105002609180088027)) (q (ReplayFast.packedGroup 2 0x1b46678d471aa6346c071815d002d002e0028011002a007400c8065000e0f240018c430aa6022c6aa827b04ba099c07d83ef082a08ac02788a50c1e380c4c9800e8013001400e83c9000a00640048011002a0194680800b008e01046468c43007604042a98d548017001400e8011002a019400c80091a02) (ReplayFast.packedGroup 1 0x37840008011000e01940028019002a0024336800b003a0f24001807f048e00340138090801b16b42b2860f008a025c451838100e2))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27273 : (runProg 6 (evenMask 217) (s27273,get4 s27273 0) p27273).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H1_R1.H3 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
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
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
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
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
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
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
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
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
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
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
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
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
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
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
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
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1478 := (m.upC 28 0 [24, 12] (by decide))
  have Z1479 := (m.upC 28 0 [24, 60] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1487 := (m.upC 28 1 [29, 12] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1491 := (m.upC 28 1 [30, 12] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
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
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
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
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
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
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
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
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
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
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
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
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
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
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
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
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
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
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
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
  have Z2628 := (m.sepC 51 (by decide))
  have Z2637 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2642 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3053 := (m.upC 59 0 [58, 57, 63] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3057 := (m.upC 59 0 [58, 63, 51] (by decide))
  have Z3058 := (m.upC 59 0 [58, 63, 43] (by decide))
  have Z3059 := (m.upC 59 0 [58, 63, 27] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3064 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3065 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3361 := (m.bitC 4 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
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
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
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
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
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
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4275 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4295 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4533 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4571 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4601 := (m.poolC true [37, 47] [16] 0 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4617 := (m.poolC true [37, 62] [16] 0 0 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z6033 := (m.poolC false [5, 9] [12] 0 0 (by decide))
  have Z6035 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 15] [60] 0 0 (by decide))
  have Z6047 := (m.poolC false [5, 17] [60] 0 0 (by decide))
  have Z6095 := (m.poolC false [5, 58] [60] 0 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6307 := (m.poolC false [15, 27] [60] 0 0 (by decide))
  have Z6309 := (m.poolC false [15, 33] [12] 0 0 (by decide))
  have Z6311 := (m.poolC false [15, 33] [60] 0 0 (by decide))
  have Z6313 := (m.poolC false [15, 34] [12] 0 0 (by decide))
  have Z6315 := (m.poolC false [15, 34] [60] 0 0 (by decide))
  have Z6321 := (m.poolC false [15, 43] [12] 0 0 (by decide))
  have Z6323 := (m.poolC false [15, 43] [60] 0 0 (by decide))
  have Z6341 := (m.poolC false [15, 58] [12] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6343 := (m.poolC false [15, 58] [60] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6525 := (m.poolC false [27, 58] [12] 0 0 (by decide))
  have Z6541 := (m.poolC false [33, 43] [12] 0 0 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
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
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 27, 58] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 58] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 43, 58] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 58] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 39, 58] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  intro h8 h60 h64 h72 h80 h84 h88 h103 h120 h124 h126 h127
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u24 := (R u88 Z1201 88)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have u125 := (R u126 (R u109 (R u93 Z3141 93) 109) 126)
  have u62 := (R u126 Z3158 126)
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s27273 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3320,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z720 u80 80),Z4911,(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u126 (R u93 Z1530 93) 126),(R Z6110 u80 80),(R u126 (R u93 Z1530 93) 126),(R u126 (R u93 Z1530 93) 126)⟩,(R u60 Z2258 60)⟩,⟨⟨Z141,Z3553,Z141,Z141⟩,⟨Z992,Z5104,Z992,Z992⟩,⟨(R u103 Z1808 103),Z6890,(R u103 Z1808 103),(R u103 Z1808 103)⟩,(R u45 Z2398 45)⟩,⟨⟨(R u8 Z366 8),Z3763,(R u8 Z366 8),(R u8 Z366 8)⟩,⟨(R u120 (R u88 Z1242 88) 120),(R Z5335 u84 84),(R u120 (R u88 Z1242 88) 120),(R u120 (R u88 Z1242 88) 120)⟩,⟨Z1949,(R Z7191 u80 80),Z1949,Z1949⟩,(R u49 Z2586 49)⟩,⟨⟨Z551,(R Z4270 u84 84),Z551,Z551⟩,⟨Z1403,(R Z5580 u127 127),Z1403,Z1403⟩,⟨Z2160,Z7490,Z2160,Z2160⟩,(R u49 Z2902 49)⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3394,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z778,Z4966,Z778,Z778⟩,⟨(R u29 Z1568 29),Z6682,(R u29 Z1568 29),(R u29 Z1568 29)⟩,(R Z2289 u124 124)⟩,⟨⟨(R (R Z193 u72 72) u84 84),Z3596,(R (R Z193 u72 72) u84 84),(R (R Z193 u72 72) u84 84)⟩,⟨(R u93 Z1076 93),(R Z5156 u127 127),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1831,Z6946,Z1831,Z1831⟩,Z2466⟩,⟨⟨Z466,Z3823,Z466,Z466⟩,⟨Z1316,(R (R Z5389 u84 84) u127 127),Z1316,Z1316⟩,⟨Z1976,(R Z7300 u80 80),Z1976,Z1976⟩,Z2628⟩,⟨⟨Z571,(R Z4367 u127 127),Z571,Z571⟩,⟨(R u60 Z1422 60),(R Z5646 u127 127),(R u60 Z1422 60),(R u60 Z1422 60)⟩,⟨Z2182,Z7531,Z2182,Z2182⟩,(R u60 Z3006 60)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3452,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u8 Z797 8),(R Z5011 u127 127),(R u8 Z797 8),(R u8 Z797 8)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z6780 u80 80),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,(R u109 Z2313 109)⟩,⟨⟨(R u8 Z261 8),Z3647,(R u8 Z261 8),(R u8 Z261 8)⟩,⟨(R u88 Z1124 88),(R Z5221 u127 127),(R u88 Z1124 88),(R u88 Z1124 88)⟩,⟨Z1852,(R Z7038 u80 80),Z1852,Z1852⟩,(R u113 Z2512 113)⟩,⟨⟨Z498,Z4100,Z498,Z498⟩,⟨Z1345,Z5466,Z1345,Z1345⟩,⟨Z2041,(R Z7406 u80 80),Z2041,Z2041⟩,(R Z2757 u56 56)⟩,⟨⟨Z594,(R Z4512 u127 127),Z594,Z594⟩,⟨(R (R Z1461 u84 84) u124 124),(R Z5716 u127 127),(R (R Z1461 u84 84) u124 124),(R (R Z1461 u84 84) u124 124)⟩,⟨Z2218,Z7597,Z2218,Z2218⟩,(R u64 (R u60 Z3059 60) 64)⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3498,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R Z932 u84 84),Z5060,(R Z932 u84 84),(R Z932 u84 84)⟩,⟨Z1751,Z6839,Z1751,Z1751⟩,(R u109 Z2356 109)⟩,⟨⟨Z300,Z3718,Z300,Z300⟩,⟨(R Z1169 u24 24),Z5270,(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨Z1869,Z7086,Z1869,Z1869⟩,(R u49 Z2532 49)⟩,⟨⟨Z522,Z4156,Z522,Z522⟩,⟨Z1380,Z5526,Z1380,Z1380⟩,⟨(R u45 Z2089 45),(R Z7445 u80 80),(R u45 Z2089 45),(R u45 Z2089 45)⟩,Z2805⟩,⟨⟨(R u45 (R u29 Z638 29) 45),(R Z4617 u127 127),(R u45 (R u29 Z638 29) 45),(R u45 (R u29 Z638 29) 45)⟩,⟨(R u93 Z1484 93),(R Z5778 u127 127),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨Z2240,Z7761,Z2240,Z2240⟩,(R u126 Z3201 126)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3327,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z729,Z4927,Z729,Z729⟩,⟨(R u93 Z1534 93),(R Z6309 u80 80),(R u93 Z1534 93),(R u93 Z1534 93)⟩,(R u60 Z2262 60)⟩,⟨⟨(R u8 Z153 8),Z3568,(R u8 Z153 8),(R u8 Z153 8)⟩,⟨Z999,Z5117,Z999,Z999⟩,⟨Z1819,(R Z6932 u80 80),Z1819,Z1819⟩,(R u109 (R u103 Z2419 103) 109)⟩,⟨⟨(R (R u8 Z377 8) u24 24),Z3773,(R (R u8 Z377 8) u24 24),(R (R u8 Z377 8) u24 24)⟩,⟨(R u29 Z1260 29),(R Z5353 u84 84),(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨Z1957,Z7205,Z1957,Z1957⟩,(R u49 Z2590 49)⟩,⟨⟨Z557,(R Z4294 u84 84),Z557,Z557⟩,⟨Z1409,Z5598,Z1409,Z1409⟩,⟨Z2166,Z7495,Z2166,Z2166⟩,(R u113 Z2928 113)⟩⟩,⟨⟨⟨Z35,Z3413,Z35,Z35⟩,⟨(R u8 Z782 8),Z4979,(R u8 Z782 8),(R u8 Z782 8)⟩,⟨(R u93 Z1582 93),Z6717,(R u93 Z1582 93),(R u93 Z1582 93)⟩,(R Z2293 u124 124)⟩,⟨⟨(R u65 Z221 65),Z3616,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1091,Z5173,Z1091,Z1091⟩,⟨Z1835,Z6957,Z1835,Z1835⟩,(R (R Z2486 u80 80) u128 128)⟩,⟨⟨Z478,Z3841,Z478,Z478⟩,⟨Z1327,Z5426,Z1327,Z1327⟩,⟨(R u103 Z2012 103),Z7312,(R u103 Z2012 103),(R u103 Z2012 103)⟩,(R Z2651 u56 56)⟩,⟨⟨Z576,Z4403,Z576,Z576⟩,⟨(R u60 Z1426 60),Z5666,(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨Z2187,Z7541,Z2187,Z2187⟩,(R (R Z3046 u124 124) u127 127)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3458,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u113 (R u65 Z866 65) 113),(R Z5020 u127 127),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z6791 u80 80),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,(R u109 Z2318 109)⟩,⟨⟨Z281,Z3671,Z281,Z281⟩,⟨(R u88 Z1133 88),Z5237,(R u88 Z1133 88),(R u88 Z1133 88)⟩,⟨Z1856,Z7066,Z1856,Z1856⟩,(R u113 Z2518 113)⟩,⟨⟨Z502,(R Z4120 u127 127),Z502,Z502⟩,⟨Z1349,Z5476,Z1349,Z1349⟩,⟨(R (R Z2051 u39 39) u56 56),(R Z7414 u80 80),(R (R Z2051 u39 39) u56 56),(R (R Z2051 u39 39) u56 56)⟩,(R u120 Z2763 120)⟩,⟨⟨Z601,Z4535,Z601,Z601⟩,⟨(R (R Z1465 u84 84) u124 124),Z5733,(R (R Z1465 u84 84) u124 124),(R (R Z1465 u84 84) u124 124)⟩,⟨Z2222,Z7625,Z2222,Z2222⟩,(R u64 (R u60 Z3064 60) 64)⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3506,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z941,Z5067,Z941,Z941⟩,⟨Z1761,Z6848,Z1761,Z1761⟩,(R u109 Z2360 109)⟩,⟨⟨Z343,Z3725,Z343,Z343⟩,⟨(R u88 Z1177 88),Z5280,(R u88 Z1177 88),(R u88 Z1177 88)⟩,⟨(R u109 (R u103 Z1899 103) 109),Z7090,(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,(R u113 Z2552 113)⟩,⟨⟨Z534,(R Z4187 u127 127),Z534,Z534⟩,⟨Z1384,Z5533,Z1384,Z1384⟩,⟨(R u109 Z2116 109),(R Z7454 u80 80),(R u109 Z2116 109),(R u109 Z2116 109)⟩,(R u120 (R u103 Z2819 103) 120)⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4652,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1490 93),(R Z5806 u127 127),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨Z2244,Z7789,Z2244,Z2244⟩,(R (R u126 (R Z3207 u125 125) 126) u128 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3337,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z750,(R Z4942 u84 84),Z750,Z750⟩,⟨(R u29 Z1554 29),(R Z6321 u80 80),(R u29 Z1554 29),(R u29 Z1554 29)⟩,Z2272⟩,⟨⟨Z165,Z3574,Z165,Z165⟩,⟨Z1009,Z5133,Z1009,Z1009⟩,⟨Z1823,(R Z6937 u80 80),Z1823,Z1823⟩,(R u64 Z2443 64)⟩,⟨⟨(R u1 Z408 1),Z3799,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u93 Z1286 93),(R Z5363 u84 84),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z1966,Z7241,Z1966,Z1966⟩,(R u113 Z2604 113)⟩,⟨⟨Z562,(R (R Z4312 u84 84) u127 127),Z562,Z562⟩,⟨Z1414,Z5610,Z1414,Z1414⟩,⟨Z2174,Z7515,Z2174,Z2174⟩,(R u126 Z2978 126)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3424,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u8 Z786 8),Z4986,(R u8 Z786 8),(R u8 Z786 8)⟩,⟨(R Z1604 u127 127),Z6723,(R Z1604 u127 127),(R Z1604 u127 127)⟩,(R u45 Z2299 45)⟩,⟨⟨(R u65 Z233 65),Z3633,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1113,(R Z5198 u84 84),Z1113,Z1113⟩,⟨Z1843,Z6984,Z1843,Z1843⟩,(R u49 Z2493 49)⟩,⟨⟨Z485,Z3861,Z485,Z485⟩,⟨Z1331,(R Z5442 u127 127),Z1331,Z1331⟩,⟨(R u103 Z2022 103),Z7390,(R u103 Z2022 103),(R u103 Z2022 103)⟩,(R u49 Z2682 49)⟩,⟨⟨Z582,Z4443,Z582,Z582⟩,⟨(R u60 Z1431 60),Z5675,(R u60 Z1431 60),(R u60 Z1431 60)⟩,⟨Z2198,Z7546,Z2198,Z2198⟩,(R (R Z3050 u124 124) u127 127)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3464,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z883,Z5037,Z883,Z883⟩,⟨Z1730,Z6799,Z1730,Z1730⟩,(R (R u109 Z2328 109) u125 125)⟩,⟨⟨Z291,Z3677,Z291,Z291⟩,⟨Z1138,Z5248,Z1138,Z1138⟩,⟨Z1860,(R Z7073 u80 80),Z1860,Z1860⟩,(R u49 Z2524 49)⟩,⟨⟨Z507,(R Z4128 u84 84),Z507,Z507⟩,⟨Z1355,Z5494,Z1355,Z1355⟩,⟨(R u103 Z2061 103),(R Z7434 u80 80),(R u103 Z2061 103),(R u103 Z2061 103)⟩,(R u120 Z2772 120)⟩,⟨⟨Z611,Z4564,Z611,Z611⟩,⟨(R u29 Z1472 29),(R Z5746 u127 127),(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨Z2229,Z7734,Z2229,Z2229⟩,(R u60 Z3068 60)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3527,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z960,(R Z5083 u84 84),Z960,Z960⟩,⟨(R Z1787 u39 39),Z6857,(R Z1787 u39 39),(R Z1787 u39 39)⟩,(R u109 Z2364 109)⟩,⟨⟨(R Z347 u72 72),Z3737,(R Z347 u72 72),(R Z347 u72 72)⟩,⟨(R u88 Z1182 88),(R Z5297 u127 127),(R u88 Z1182 88),(R u88 Z1182 88)⟩,⟨Z1924,Z7121,Z1924,Z1924⟩,(R u113 Z2556 113)⟩,⟨⟨Z541,Z4218,Z541,Z541⟩,⟨Z1390,Z5545,Z1390,Z1390⟩,⟨Z2136,(R Z7463 u80 80),Z2136,Z2136⟩,(R u120 (R u88 Z2873 88) 120)⟩,⟨⟨Z693,Z4675,Z693,Z693⟩,⟨(R u29 Z1502 29),(R Z5856 u127 127),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u60 Z2248 60),Z7835,(R u60 Z2248 60),(R u60 Z2248 60)⟩,Z3237⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3357,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z772 u80 80),Z4956,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u29 Z1564 29),(R Z6343 u80 80),(R u29 Z1564 29),(R u29 Z1564 29)⟩,Z2279⟩,⟨⟨(R Z189 u72 72),Z3589,(R Z189 u72 72),(R Z189 u72 72)⟩,⟨(R Z1015 u24 24),(R Z5147 u127 127),(R Z1015 u24 24),(R Z1015 u24 24)⟩,⟨Z1827,(R Z6941 u80 80),Z1827,Z1827⟩,Z2453⟩,⟨⟨(R u65 Z446 65),Z3816,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1304,(R Z5376 u84 84),Z1304,Z1304⟩,⟨Z1972,(R Z7294 u80 80),Z1972,Z1972⟩,(R u113 Z2614 113)⟩,⟨⟨Z567,Z4344,Z567,Z567⟩,⟨Z1418,Z5620,Z1418,Z1418⟩,⟨Z2178,Z7522,Z2178,Z2178⟩,(R u126 Z2991 126)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3433,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u8 Z791 8),Z4997,(R u8 Z791 8),(R u8 Z791 8)⟩,⟨(R u88 Z1643 88),(R Z6733 u80 80),(R u88 Z1643 88),(R u88 Z1643 88)⟩,(R u45 Z2304 45)⟩,⟨⟨(R u8 Z251 8),Z3641,(R u8 Z251 8),(R u8 Z251 8)⟩,⟨(R Z1118 u24 24),Z5212,(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨Z1848,Z6993,Z1848,Z1848⟩,(R u113 Z2508 113)⟩,⟨⟨Z491,Z3880,Z491,Z491⟩,⟨Z1336,Z5454,Z1336,Z1336⟩,⟨(R u103 Z2027 103),(R Z7402 u80 80),(R u103 Z2027 103),(R u103 Z2027 103)⟩,Z2734⟩,⟨⟨Z588,Z4471,Z588,Z588⟩,⟨Z1442,(R Z5701 u127 127),Z1442,Z1442⟩,⟨Z2211,Z7555,Z2211,Z2211⟩,(R u60 Z3055 60)⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3491,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z908,(R Z5050 u127 127),Z908,Z908⟩,⟨Z1736,Z6812,Z1736,Z1736⟩,(R u45 Z2333 45)⟩,⟨⟨(R Z295 u72 72),Z3710,(R Z295 u72 72),(R Z295 u72 72)⟩,⟨Z1161,Z5258,Z1161,Z1161⟩,⟨Z1865,(R Z7080 u80 80),Z1865,Z1865⟩,(R u49 Z2528 49)⟩,⟨⟨Z511,Z4143,Z511,Z511⟩,⟨Z1362,Z5511,Z1362,Z1362⟩,⟨(R u120 Z2070 120),(R Z7438 u80 80),(R u120 Z2070 120),(R u120 Z2070 120)⟩,(R u126 Z2778 126)⟩,⟨⟨(R Z616 u80 80),Z4595,(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R u29 Z1477 29),(R Z5760 u127 127),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨Z2236,Z7742,Z2236,Z2236⟩,(R u60 Z3072 60)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3533,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R Z985 u84 84),Z5092,(R Z985 u84 84),(R Z985 u84 84)⟩,⟨(R u103 Z1796 103),Z6872,(R u103 Z1796 103),(R u103 Z1796 103)⟩,(R u45 Z2385 45)⟩,⟨⟨(R u8 Z358 8),Z3758,(R u8 Z358 8),(R u8 Z358 8)⟩,⟨Z1200,(R Z5322 u84 84),Z1200,Z1200⟩,⟨Z1943,Z7156,Z1943,Z1943⟩,(R u49 Z2576 49)⟩,⟨⟨Z545,Z4236,Z545,Z545⟩,⟨Z1394,Z5567,Z1394,Z1394⟩,⟨Z2156,(R Z7477 u80 80),Z2156,Z2156⟩,(R u120 (R u88 Z2885 88) 120)⟩,⟨⟨Z714,(R Z4707 u127 127),Z714,Z714⟩,⟨(R u29 Z1508 29),(R Z6042 u80 80),(R u29 Z1508 29),(R u29 Z1508 29)⟩,Z2253,(R u64 (R u60 Z3283 60) 64)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3323,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z721 u80 80),Z4916,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u93 Z1531 93),(R Z6298 u80 80),(R u93 Z1531 93),(R u93 Z1531 93)⟩,(R u60 Z2259 60)⟩,⟨⟨(R u8 Z146 8),Z3563,(R u8 Z146 8),(R u8 Z146 8)⟩,⟨Z993,Z5108,Z993,Z993⟩,⟨(R u103 Z1809 103),Z6893,(R u103 Z1809 103),(R u103 Z1809 103)⟩,(R u109 Z2409 109)⟩,⟨⟨(R u8 Z368 8),Z3765,(R u8 Z368 8),(R u8 Z368 8)⟩,⟨(R u88 (R (R Z1248 u72 72) u84 84) 88),(R (R Z5339 u84 84) u127 127),(R u88 (R (R Z1248 u72 72) u84 84) 88),(R u88 (R (R Z1248 u72 72) u84 84) 88)⟩,⟨Z1950,(R Z7194 u80 80),Z1950,Z1950⟩,(R u49 Z2587 49)⟩,⟨⟨Z554,(R Z4274 u84 84),Z554,Z554⟩,⟨Z1406,Z5587,Z1406,Z1406⟩,⟨Z2161,Z7491,Z2161,Z2161⟩,Z2916⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3395,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u8 Z779 8),Z4968,(R u8 Z779 8),(R u8 Z779 8)⟩,⟨(R u29 Z1569 29),Z6713,(R u29 Z1569 29),(R u29 Z1569 29)⟩,Z2290⟩,⟨⟨Z194,Z3613,Z194,Z194⟩,⟨(R u93 Z1077 93),Z5159,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1832,Z6948,Z1832,Z1832⟩,(R Z2483 u80 80)⟩,⟨⟨Z471,Z3824,Z471,Z471⟩,⟨Z1318,(R Z5398 u84 84),Z1318,Z1318⟩,⟨(R u103 Z2007 103),(R Z7305 u80 80),(R u103 Z2007 103),(R u103 Z2007 103)⟩,(R u60 Z2637 60)⟩,⟨⟨Z572,(R Z4368 u127 127),Z572,Z572⟩,⟨(R u60 Z1423 60),Z5653,(R u60 Z1423 60),(R u60 Z1423 60)⟩,⟨Z2184,Z7532,Z2184,Z2184⟩,(R u60 Z3009 60)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3454,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u49 (R u1 Z840 1) 49),Z5014,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z6782 u80 80),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,(R u109 Z2314 109)⟩,⟨⟨(R u8 Z262 8),Z3649,(R u8 Z262 8),(R u8 Z262 8)⟩,⟨(R u88 Z1125 88),Z5228,(R u88 Z1125 88),(R u88 Z1125 88)⟩,⟨Z1853,Z7039,Z1853,Z1853⟩,(R u113 Z2513 113)⟩,⟨⟨Z499,Z4103,Z499,Z499⟩,⟨Z1346,Z5467,Z1346,Z1346⟩,⟨(R u8 Z2043 8),(R Z7408 u80 80),(R u8 Z2043 8),(R u8 Z2043 8)⟩,(R (R Z2758 u56 56) u62 62)⟩,⟨⟨Z595,Z4518,Z595,Z595⟩,⟨(R Z1462 u124 124),Z5720,(R Z1462 u124 124),(R Z1462 u124 124)⟩,⟨Z2219,Z7610,Z2219,Z2219⟩,(R u60 Z3060 60)⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3500,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R Z933 u84 84),Z5061,(R Z933 u84 84),(R Z933 u84 84)⟩,⟨Z1756,Z6840,Z1756,Z1756⟩,(R u109 Z2357 109)⟩,⟨⟨(R u8 Z308 8),Z3719,(R u8 Z308 8),(R u8 Z308 8)⟩,⟨(R Z1170 u24 24),Z5271,(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨Z1870,Z7087,Z1870,Z1870⟩,(R u113 Z2549 113)⟩,⟨⟨Z530,Z4170,Z530,Z530⟩,⟨Z1381,Z5527,Z1381,Z1381⟩,⟨(R u45 Z2090 45),(R Z7446 u80 80),(R u45 Z2090 45),(R u45 Z2090 45)⟩,(R (R Z2808 u39 39) u56 56)⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R Z4618 u127 127),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u93 Z1485 93),(R Z5782 u127 127),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨Z2241,Z7769,Z2241,Z2241⟩,(R u126 Z3202 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3328,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z745,Z4931,Z745,Z745⟩,⟨(R u126 (R u93 Z1535 93) 126),(R Z6311 u80 80),(R u126 (R u93 Z1535 93) 126),(R u126 (R u93 Z1535 93) 126)⟩,Z2264⟩,⟨⟨(R u8 Z158 8),Z3569,(R u8 Z158 8),(R u8 Z158 8)⟩,⟨Z1003,Z5122,Z1003,Z1003⟩,⟨Z1820,(R Z6933 u80 80),Z1820,Z1820⟩,(R u109 Z2421 109)⟩,⟨⟨(R (R u8 Z378 8) u24 24),Z3774,(R (R u8 Z378 8) u24 24),(R (R u8 Z378 8) u24 24)⟩,⟨(R u29 Z1261 29),(R Z5354 u84 84),(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨Z1961,Z7207,Z1961,Z1961⟩,(R u49 Z2591 49)⟩,⟨⟨Z558,(R Z4295 u84 84),Z558,Z558⟩,⟨Z1410,Z5603,Z1410,Z1410⟩,⟨Z2170,Z7499,Z2170,Z2170⟩,(R u113 Z2934 113)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3417,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z783,Z4980,Z783,Z783⟩,⟨(R u93 Z1590 93),Z6718,(R u93 Z1590 93),(R u93 Z1590 93)⟩,(R Z2294 u124 124)⟩,⟨⟨(R u65 Z226 65),Z3617,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1095,Z5178,Z1095,Z1095⟩,⟨Z1836,Z6960,Z1836,Z1836⟩,(R (R Z2487 u80 80) u128 128)⟩,⟨⟨Z480,Z3854,Z480,Z480⟩,⟨Z1328,(R Z5430 u127 127),Z1328,Z1328⟩,⟨(R u103 Z2013 103),Z7313,(R u103 Z2013 103),(R u103 Z2013 103)⟩,(R u120 Z2660 120)⟩,⟨⟨Z578,Z4404,Z578,Z578⟩,⟨Z1427,Z5667,Z1427,Z1427⟩,⟨Z2188,Z7542,Z2188,Z2188⟩,(R (R Z3047 u124 124) u127 127)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3460,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u113 (R u65 Z872 65) 113),Z5024,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6793,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,(R u109 Z2319 109)⟩,⟨⟨Z282,Z3672,Z282,Z282⟩,⟨(R u88 Z1134 88),Z5241,(R u88 Z1134 88),(R u88 Z1134 88)⟩,⟨Z1857,(R Z7068 u80 80),Z1857,Z1857⟩,(R u113 Z2521 113)⟩,⟨⟨Z503,Z4122,Z503,Z503⟩,⟨Z1351,(R Z5480 u127 127),Z1351,Z1351⟩,⟨(R u103 Z2057 103),(R Z7415 u80 80),(R u103 Z2057 103),(R u103 Z2057 103)⟩,(R u120 Z2764 120)⟩,⟨⟨Z605,Z4536,Z605,Z605⟩,⟨(R u29 Z1469 29),(R Z5737 u127 127),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨Z2223,Z7716,Z2223,Z2223⟩,(R u64 (R u60 Z3065 60) 64)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3508,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z942,Z5068,Z942,Z942⟩,⟨Z1762,Z6849,Z1762,Z1762⟩,(R u126 (R u109 Z2361 109) 126)⟩,⟨⟨(R u103 Z344 103),Z3729,(R u103 Z344 103),(R u103 Z344 103)⟩,⟨(R u88 Z1179 88),(R Z5284 u127 127),(R u88 Z1179 88),(R u88 Z1179 88)⟩,⟨(R u109 Z1906 109),Z7092,(R u109 Z1906 109),(R u109 Z1906 109)⟩,(R u113 Z2553 113)⟩,⟨⟨Z536,(R Z4188 u127 127),Z536,Z536⟩,⟨Z1385,Z5537,Z1385,Z1385⟩,⟨(R u109 Z2121 109),(R Z7455 u80 80),(R u109 Z2121 109),(R u109 Z2121 109)⟩,(R u120 (R u103 Z2823 103) 120)⟩,⟨⟨Z671,Z4655,Z671,Z671⟩,⟨(R u93 Z1491 93),(R Z5810 u127 127),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u60 Z2245 60),Z7797,(R u60 Z2245 60),(R u60 Z2245 60)⟩,(R (R u126 (R Z3208 u125 125) 126) u128 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3339,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z767,(R Z4946 u84 84),Z767,Z767⟩,⟨(R u29 Z1555 29),(R Z6323 u80 80),(R u29 Z1555 29),(R u29 Z1555 29)⟩,Z2273⟩,⟨⟨Z176,Z3575,Z176,Z176⟩,⟨(R Z1010 u24 24),(R Z5137 u127 127),(R Z1010 u24 24),(R Z1010 u24 24)⟩,⟨Z1824,(R Z6938 u80 80),Z1824,Z1824⟩,(R u64 Z2449 64)⟩,⟨⟨(R u1 Z420 1),Z3800,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨(R u93 Z1287 93),(R Z5368 u84 84),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z1968,Z7276,Z1968,Z1968⟩,(R u113 Z2605 113)⟩,⟨⟨Z564,Z4320,Z564,Z564⟩,⟨Z1415,Z5611,Z1415,Z1415⟩,⟨Z2175,Z7516,Z2175,Z2175⟩,(R u126 Z2979 126)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3425,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u8 Z788 8),(R Z4990 u127 127),(R u8 Z788 8),(R u8 Z788 8)⟩,⟨Z1606,Z6724,Z1606,Z1606⟩,(R u45 Z2300 45)⟩,⟨⟨Z244,Z3635,Z244,Z244⟩,⟨Z1114,(R Z5202 u84 84),Z1114,Z1114⟩,⟨Z1845,Z6985,Z1845,Z1845⟩,(R u49 Z2505 49)⟩,⟨⟨Z486,Z3866,Z486,Z486⟩,⟨Z1332,Z5445,Z1332,Z1332⟩,⟨(R u103 Z2024 103),(R Z7398 u80 80),(R u103 Z2024 103),(R u103 Z2024 103)⟩,(R u113 Z2708 113)⟩,⟨⟨Z583,Z4450,Z583,Z583⟩,⟨(R u60 Z1432 60),(R Z5679 u127 127),(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨Z2199,Z7547,Z2199,Z2199⟩,(R Z3051 u127 127)⟩⟩,⟨⟨⟨Z87,Z3467,Z87,Z87⟩,⟨Z894,(R Z5041 u127 127),Z894,Z894⟩,⟨Z1733,Z6800,Z1733,Z1733⟩,Z2329⟩,⟨⟨Z292,Z3691,Z292,Z292⟩,⟨Z1140,Z5252,Z1140,Z1140⟩,⟨Z1862,(R Z7074 u80 80),Z1862,Z1862⟩,(R u49 Z2525 49)⟩,⟨⟨Z508,Z4130,Z508,Z508⟩,⟨Z1356,(R Z5498 u127 127),Z1356,Z1356⟩,⟨(R u120 (R u103 Z2062 103) 120),(R Z7435 u80 80),(R u120 (R u103 Z2062 103) 120),(R u120 (R u103 Z2062 103) 120)⟩,(R u120 Z2773 120)⟩,⟨⟨(R Z612 u80 80),Z4568,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u29 Z1473 29),Z5754,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨Z2230,Z7735,Z2230,Z2230⟩,(R u64 (R u60 Z3069 60) 64)⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3528,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z962,(R (R Z5087 u84 84) u127 127),Z962,Z962⟩,⟨(R Z1788 u39 39),Z6858,(R Z1788 u39 39),(R Z1788 u39 39)⟩,(R u126 (R u109 Z2365 109) 126)⟩,⟨⟨(R u8 Z354 8),Z3738,(R u8 Z354 8),(R u8 Z354 8)⟩,⟨(R u88 Z1184 88),Z5298,(R u88 Z1184 88),(R u88 Z1184 88)⟩,⟨Z1936,Z7122,Z1936,Z1936⟩,(R u113 Z2557 113)⟩,⟨⟨Z542,Z4219,Z542,Z542⟩,⟨Z1391,Z5546,Z1391,Z1391⟩,⟨Z2150,(R Z7466 u80 80),Z2150,Z2150⟩,(R u120 (R u88 Z2876 88) 120)⟩,⟨⟨Z694,Z4676,Z694,Z694⟩,⟨(R u29 Z1503 29),(R Z5970 u80 80),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨Z2249,Z7844,Z2249,Z2249⟩,(R u64 (R u60 Z3270 60) 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3359,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z773 u80 80),Z4960,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u29 Z1565 29),Z6370,(R u29 Z1565 29),(R u29 Z1565 29)⟩,Z2281⟩,⟨⟨(R (R Z190 u72 72) u84 84),Z3591,(R (R Z190 u72 72) u84 84),(R (R Z190 u72 72) u84 84)⟩,⟨Z1042,Z5148,Z1042,Z1042⟩,⟨Z1828,(R Z6942 u80 80),Z1828,Z1828⟩,(R u64 Z2454 64)⟩,⟨⟨(R u65 Z447 65),Z3818,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1307,(R Z5377 u84 84),Z1307,Z1307⟩,⟨Z1973,(R Z7296 u80 80),Z1973,Z1973⟩,(R u113 Z2615 113)⟩,⟨⟨Z568,Z4350,Z568,Z568⟩,⟨Z1419,(R Z5624 u127 127),Z1419,Z1419⟩,⟨Z2179,Z7523,Z2179,Z2179⟩,(R Z2996 u124 124)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3434,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u8 Z792 8),(R Z5001 u127 127),(R u8 Z792 8),(R u8 Z792 8)⟩,⟨(R (R Z1655 u80 80) u128 128),Z6746,(R (R Z1655 u80 80) u128 128),(R (R Z1655 u80 80) u128 128)⟩,(R u45 Z2306 45)⟩,⟨⟨Z256,Z3642,Z256,Z256⟩,⟨(R Z1119 u24 24),Z5213,(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨Z1849,Z6995,Z1849,Z1849⟩,(R u113 Z2509 113)⟩,⟨⟨Z492,Z3881,Z492,Z492⟩,⟨Z1337,Z5459,Z1337,Z1337⟩,⟨(R u103 Z2028 103),(R Z7403 u80 80),(R u103 Z2028 103),(R u103 Z2028 103)⟩,Z2744⟩,⟨⟨Z590,Z4492,Z590,Z590⟩,⟨Z1445,Z5710,Z1445,Z1445⟩,⟨Z2212,Z7559,Z2212,Z2212⟩,(R u60 Z3056 60)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3493,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z926,(R Z5057 u84 84),Z926,Z926⟩,⟨Z1737,Z6816,Z1737,Z1737⟩,(R u45 Z2334 45)⟩,⟨⟨(R Z296 u72 72),Z3712,(R Z296 u72 72),(R Z296 u72 72)⟩,⟨Z1165,Z5263,Z1165,Z1165⟩,⟨Z1866,Z7082,Z1866,Z1866⟩,(R u49 Z2529 49)⟩,⟨⟨Z512,Z4146,Z512,Z512⟩,⟨Z1368,Z5516,Z1368,Z1368⟩,⟨(R u120 Z2073 120),(R Z7439 u80 80),(R u120 Z2073 120),(R u120 Z2073 120)⟩,(R u126 Z2780 126)⟩,⟨⟨(R Z617 u80 80),Z4601,(R Z617 u80 80),(R Z617 u80 80)⟩,⟨(R u29 Z1478 29),Z5769,(R u29 Z1478 29),(R u29 Z1478 29)⟩,⟨Z2237,Z7748,Z2237,Z2237⟩,(R u60 Z3076 60)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3536,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R Z986 u84 84),Z5096,(R Z986 u84 84),(R Z986 u84 84)⟩,⟨(R u103 Z1797 103),Z6876,(R u103 Z1797 103),(R u103 Z1797 103)⟩,(R u45 Z2386 45)⟩,⟨⟨(R u8 Z360 8),Z3759,(R u8 Z360 8),(R u8 Z360 8)⟩,⟨(R u88 Z1229 88),(R (R Z5326 u84 84) u127 127),(R u88 Z1229 88),(R u88 Z1229 88)⟩,⟨Z1946,Z7165,Z1946,Z1946⟩,(R u49 Z2577 49)⟩,⟨⟨Z547,(R Z4251 u127 127),Z547,Z547⟩,⟨Z1395,(R Z5571 u127 127),Z1395,Z1395⟩,⟨Z2157,(R Z7481 u80 80),Z2157,Z2157⟩,(R (R u120 Z2887 120) u128 128)⟩,⟨⟨Z715,(R Z4708 u127 127),Z715,Z715⟩,⟨(R u93 Z1527 93),(R Z6043 u80 80),(R u93 Z1527 93),(R u93 Z1527 93)⟩,(R u60 Z2254 60),Z3317⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3325,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z722,(R Z4920 u127 127),Z722,Z722⟩,⟨(R u93 Z1532 93),(R Z6306 u80 80),(R u93 Z1532 93),(R u93 Z1532 93)⟩,Z2260⟩,⟨⟨(R u8 Z147 8),Z3564,(R u8 Z147 8),(R u8 Z147 8)⟩,⟨Z997,Z5110,Z997,Z997⟩,⟨Z1815,Z6901,Z1815,Z1815⟩,(R u109 (R u103 Z2410 103) 109)⟩,⟨⟨(R u8 Z371 8),Z3767,(R u8 Z371 8),(R u8 Z371 8)⟩,⟨Z1254,(R Z5342 u84 84),Z1254,Z1254⟩,⟨Z1951,(R Z7195 u80 80),Z1951,Z1951⟩,(R u49 Z2588 49)⟩,⟨⟨Z555,(R Z4275 u84 84),Z555,Z555⟩,⟨Z1407,Z5589,Z1407,Z1407⟩,⟨Z2162,Z7493,Z2162,Z2162⟩,(R u113 Z2921 113)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3397,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z780,Z4974,Z780,Z780⟩,⟨(R u93 Z1580 93),Z6714,(R u93 Z1580 93),(R u93 Z1580 93)⟩,(R Z2291 u124 124)⟩,⟨⟨(R u1 Z195 1),Z3614,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u93 Z1082 93),Z5160,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1833,Z6951,Z1833,Z1833⟩,(R (R Z2484 u80 80) u128 128)⟩,⟨⟨Z472,Z3825,Z472,Z472⟩,⟨Z1321,(R Z5403 u84 84),Z1321,Z1321⟩,⟨(R u103 Z2009 103),Z7309,(R u103 Z2009 103),(R u103 Z2009 103)⟩,(R u60 Z2642 60)⟩,⟨⟨Z573,Z4386,Z573,Z573⟩,⟨Z1424,Z5658,Z1424,Z1424⟩,⟨Z2185,Z7539,Z2185,Z2185⟩,Z3018⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3455,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u49 (R u1 Z846 1) 49),Z5015,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z6787 u80 80),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,(R u109 Z2315 109)⟩,⟨⟨(R u8 Z263 8),Z3651,(R u8 Z263 8),(R u8 Z263 8)⟩,⟨Z1131,Z5230,Z1131,Z1131⟩,⟨Z1854,(R Z7053 u80 80),Z1854,Z1854⟩,(R u113 Z2515 113)⟩,⟨⟨Z500,Z4104,Z500,Z500⟩,⟨Z1347,Z5468,Z1347,Z1347⟩,⟨(R u8 Z2045 8),(R Z7409 u80 80),(R u8 Z2045 8),(R u8 Z2045 8)⟩,(R (R Z2760 u56 56) u62 62)⟩,⟨⟨Z599,Z4533,Z599,Z599⟩,⟨(R (R Z1463 u84 84) u124 124),(R Z5724 u127 127),(R (R Z1463 u84 84) u124 124),(R (R Z1463 u84 84) u124 124)⟩,⟨Z2220,Z7612,Z2220,Z2220⟩,(R u60 Z3061 60)⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3503,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z934,Z5062,Z934,Z934⟩,⟨Z1759,Z6841,Z1759,Z1759⟩,(R u126 (R u109 Z2358 109) 126)⟩,⟨⟨Z340,Z3722,Z340,Z340⟩,⟨(R Z1172 u24 24),Z5272,(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨Z1871,Z7088,Z1871,Z1871⟩,(R u113 Z2550 113)⟩,⟨⟨Z531,Z4171,Z531,Z531⟩,⟨Z1382,(R Z5531 u127 127),Z1382,Z1382⟩,⟨(R u109 Z2110 109),(R Z7448 u80 80),(R u109 Z2110 109),(R u109 Z2110 109)⟩,(R (R Z2810 u39 39) u56 56)⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R Z4619 u127 127),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1487 93),Z5797,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨Z2242,Z7776,Z2242,Z2242⟩,(R (R u126 (R Z3205 u125 125) 126) u128 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3333,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z747,Z4932,Z747,Z747⟩,⟨(R u126 (R u93 Z1536 93) 126),(R Z6313 u80 80),(R u126 (R u93 Z1536 93) 126),(R u126 (R u93 Z1536 93) 126)⟩,Z2269⟩,⟨⟨(R u8 Z159 8),Z3570,(R u8 Z159 8),(R u8 Z159 8)⟩,⟨Z1004,(R Z5126 u127 127),Z1004,Z1004⟩,⟨Z1821,(R Z6935 u80 80),Z1821,Z1821⟩,(R u109 (R u103 Z2423 103) 109)⟩,⟨⟨(R (R u8 Z379 8) u24 24),Z3793,(R (R u8 Z379 8) u24 24),(R (R u8 Z379 8) u24 24)⟩,⟨Z1278,(R Z5357 u84 84),Z1278,Z1278⟩,⟨Z1962,Z7208,Z1962,Z1962⟩,(R u113 Z2602 113)⟩,⟨⟨Z559,(R Z4296 u84 84),Z559,Z559⟩,⟨Z1411,(R Z5607 u127 127),Z1411,Z1411⟩,⟨Z2171,Z7512,Z2171,Z2171⟩,Z2946⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3418,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z784,Z4981,Z784,Z784⟩,⟨(R u93 Z1591 93),Z6720,(R u93 Z1591 93),(R u93 Z1591 93)⟩,(R u45 Z2297 45)⟩,⟨⟨(R u65 Z227 65),Z3620,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1101,(R Z5182 u127 127),Z1101,Z1101⟩,⟨Z1837,Z6969,Z1837,Z1837⟩,(R u49 Z2490 49)⟩,⟨⟨Z481,Z3858,Z481,Z481⟩,⟨Z1329,Z5433,Z1329,Z1329⟩,⟨(R u103 Z2016 103),Z7314,(R u103 Z2016 103),(R u103 Z2016 103)⟩,(R (R Z2678 u84 84) u124 124)⟩,⟨⟨Z579,(R Z4420 u127 127),Z579,Z579⟩,⟨(R u60 Z1428 60),(R Z5671 u127 127),(R u60 Z1428 60),(R u60 Z1428 60)⟩,⟨Z2189,Z7543,Z2189,Z2189⟩,(R (R Z3048 u124 124) u127 127)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3462,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u113 (R u65 Z875 65) 113),(R Z5028 u127 127),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1723,Z6795,Z1723,Z1723⟩,(R u109 Z2322 109)⟩,⟨⟨Z283,Z3674,Z283,Z283⟩,⟨(R u88 Z1135 88),Z5242,(R u88 Z1135 88),(R u88 Z1135 88)⟩,⟨Z1858,(R Z7069 u80 80),Z1858,Z1858⟩,Z2522⟩,⟨⟨Z504,Z4123,Z504,Z504⟩,⟨Z1353,Z5489,Z1353,Z1353⟩,⟨(R u103 Z2058 103),(R Z7417 u80 80),(R u103 Z2058 103),(R u103 Z2058 103)⟩,(R u126 Z2769 126)⟩,⟨⟨Z606,(R Z4551 u127 127),Z606,Z606⟩,⟨(R u29 Z1470 29),Z5738,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨Z2224,Z7725,Z2224,Z2224⟩,(R u60 Z3066 60)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3512,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z943,(R Z5072 u127 127),Z943,Z943⟩,⟨Z1763,Z6850,Z1763,Z1763⟩,(R u109 Z2362 109)⟩,⟨⟨(R u103 Z345 103),Z3733,(R u103 Z345 103),(R u103 Z345 103)⟩,⟨(R u88 Z1180 88),Z5292,(R u88 Z1180 88),(R u88 Z1180 88)⟩,⟨(R u109 (R u103 Z1911 103) 109),Z7093,(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,(R u113 Z2554 113)⟩,⟨⟨Z537,(R Z4190 u84 84),Z537,Z537⟩,⟨Z1388,(R Z5541 u127 127),Z1388,Z1388⟩,⟨(R u109 Z2122 109),(R Z7459 u80 80),(R u109 Z2122 109),(R u109 Z2122 109)⟩,(R u120 Z2869 120)⟩,⟨⟨Z682,Z4656,Z682,Z682⟩,⟨(R (R u93 Z1499 93) u125 125),(R Z5842 u127 127),(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨Z2246,Z7810,Z2246,Z2246⟩,(R u126 (R Z3209 u125 125) 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3351,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z768,(R Z4947 u84 84),Z768,Z768⟩,⟨(R u29 Z1556 29),(R Z6341 u80 80),(R u29 Z1556 29),(R u29 Z1556 29)⟩,Z2275⟩,⟨⟨Z182,Z3577,Z182,Z182⟩,⟨(R Z1011 u24 24),Z5138,(R Z1011 u24 24),(R Z1011 u24 24)⟩,⟨Z1825,(R Z6939 u80 80),Z1825,Z1825⟩,(R u64 Z2451 64)⟩,⟨⟨(R u65 Z434 65),Z3811,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u93 Z1292 93),(R (R Z5372 u84 84) u127 127),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z1969,Z7285,Z1969,Z1969⟩,(R u113 Z2612 113)⟩,⟨⟨Z565,Z4334,Z565,Z565⟩,⟨Z1416,Z5612,Z1416,Z1416⟩,⟨Z2176,Z7519,Z2176,Z2176⟩,(R u126 Z2989 126)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3427,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z789,Z4991,Z789,Z789⟩,⟨(R Z1627 u24 24),Z6725,(R Z1627 u24 24),(R Z1627 u24 24)⟩,(R u45 Z2302 45)⟩,⟨⟨Z247,Z3637,Z247,Z247⟩,⟨(R Z1116 u24 24),(R Z5203 u84 84),(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨Z1846,Z6986,Z1846,Z1846⟩,(R u113 Z2506 113)⟩,⟨⟨Z488,Z3868,Z488,Z488⟩,⟨Z1333,Z5448,Z1333,Z1333⟩,⟨(R u103 Z2025 103),(R Z7400 u80 80),(R u103 Z2025 103),(R u103 Z2025 103)⟩,(R u113 Z2714 113)⟩,⟨⟨Z585,Z4451,Z585,Z585⟩,⟨(R u60 Z1433 60),Z5688,(R u60 Z1433 60),(R u60 Z1433 60)⟩,⟨Z2209,Z7548,Z2209,Z2209⟩,(R u64 (R u60 Z3053 60) 64)⟩⟩,⟨⟨⟨Z88,Z3488,Z88,Z88⟩,⟨Z906,Z5042,Z906,Z906⟩,⟨Z1734,Z6807,Z1734,Z1734⟩,(R u45 Z2330 45)⟩,⟨⟨Z293,Z3707,Z293,Z293⟩,⟨Z1146,Z5253,Z1146,Z1146⟩,⟨Z1863,(R Z7075 u80 80),Z1863,Z1863⟩,(R u49 Z2526 49)⟩,⟨⟨Z509,Z4132,Z509,Z509⟩,⟨Z1358,(R Z5502 u127 127),Z1358,Z1358⟩,⟨(R u120 (R u103 Z2064 103) 120),(R Z7436 u80 80),(R u120 (R u103 Z2064 103) 120),(R u120 (R u103 Z2064 103) 120)⟩,(R u126 (R u120 Z2774 120) 126)⟩,⟨⟨(R Z613 u80 80),Z4571,(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R u29 Z1474 29),Z5755,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨Z2232,Z7739,Z2232,Z2232⟩,(R u64 (R u60 Z3070 60) 64)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3530,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z983 u84 84),Z5088,(R Z983 u84 84),(R Z983 u84 84)⟩,⟨Z1789,Z6861,Z1789,Z1789⟩,Z2382⟩,⟨⟨(R u8 Z355 8),Z3741,(R u8 Z355 8),(R u8 Z355 8)⟩,⟨Z1186,(R Z5302 u127 127),Z1186,Z1186⟩,⟨Z1937,Z7150,Z1937,Z1937⟩,(R u113 Z2558 113)⟩,⟨⟨Z543,Z4234,Z543,Z543⟩,⟨Z1392,Z5554,Z1392,Z1392⟩,⟨Z2151,(R Z7468 u80 80),Z2151,Z2151⟩,(R u120 (R u88 Z2879 88) 120)⟩,⟨⟨Z695,(R Z4691 u127 127),Z695,Z695⟩,⟨(R u29 Z1505 29),Z6033,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u60 Z2250 60),Z7846,(R u60 Z2250 60),(R u60 Z2250 60)⟩,(R u64 (R u60 Z3271 60) 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3361,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z774 u80 80),Z4961,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u29 Z1566 29),Z6525,(R u29 Z1566 29),(R u29 Z1566 29)⟩,Z2283⟩,⟨⟨(R Z191 u84 84),Z3593,(R Z191 u84 84),(R Z191 u84 84)⟩,⟨(R u29 Z1044 29),Z5150,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1829,(R Z6943 u80 80),Z1829,Z1829⟩,(R u64 Z2455 64)⟩,⟨⟨Z455,Z3820,Z455,Z455⟩,⟨Z1309,(R (R Z5381 u84 84) u127 127),Z1309,Z1309⟩,⟨Z1974,(R Z7298 u80 80),Z1974,Z1974⟩,(R u113 Z2616 113)⟩,⟨⟨Z569,Z4351,Z569,Z569⟩,⟨(R u60 Z1420 60),Z5633,(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨Z2180,Z7524,Z2180,Z2180⟩,Z2999⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3439,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u8 Z794 8),Z5002,(R u8 Z794 8),(R u8 Z794 8)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z6749 u80 80),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,(R u45 Z2307 45)⟩,⟨⟨Z257,Z3644,Z257,Z257⟩,⟨(R Z1121 u24 24),Z5216,(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨Z1850,Z7016,Z1850,Z1850⟩,(R u113 Z2510 113)⟩,⟨⟨Z496,Z4052,Z496,Z496⟩,⟨Z1342,(R Z5463 u127 127),Z1342,Z1342⟩,⟨(R u103 Z2029 103),(R Z7404 u80 80),(R u103 Z2029 103),(R u103 Z2029 103)⟩,(R (R Z2755 u56 56) u62 62)⟩,⟨⟨Z591,Z4495,Z591,Z591⟩,⟨Z1451,Z5711,Z1451,Z1451⟩,⟨Z2215,Z7582,Z2215,Z2215⟩,(R u64 (R u60 Z3057 60) 64)⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3495,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R Z930 u84 84),Z5058,(R Z930 u84 84),(R Z930 u84 84)⟩,⟨Z1749,Z6832,Z1749,Z1749⟩,(R u45 Z2336 45)⟩,⟨⟨(R Z297 u72 72),Z3715,(R Z297 u72 72),(R Z297 u72 72)⟩,⟨Z1166,(R Z5267 u127 127),Z1166,Z1166⟩,⟨Z1867,Z7084,Z1867,Z1867⟩,(R u49 Z2530 49)⟩,⟨⟨Z518,Z4152,Z518,Z518⟩,⟨Z1369,(R Z5520 u127 127),Z1369,Z1369⟩,⟨Z2083,(R Z7442 u80 80),Z2083,Z2083⟩,Z2787⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4603,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u29 Z1479 29),(R Z5773 u127 127),(R u29 Z1479 29),(R u29 Z1479 29)⟩,⟨Z2238,Z7752,Z2238,Z2238⟩,(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3539,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z988,Z5097,Z988,Z988⟩,⟨(R u103 Z1798 103),(R Z6886 u80 80),(R u103 Z1798 103),(R u103 Z1798 103)⟩,(R u45 Z2394 45)⟩,⟨⟨(R u8 Z362 8),Z3760,(R u8 Z362 8),(R u8 Z362 8)⟩,⟨(R u120 (R u88 Z1231 88) 120),(R Z5330 u84 84),(R u120 (R u88 Z1231 88) 120),(R u120 (R u88 Z1231 88) 120)⟩,⟨Z1947,(R Z7188 u80 80),Z1947,Z1947⟩,(R u49 Z2578 49)⟩,⟨⟨Z548,(R Z4252 u127 127),Z548,Z548⟩,⟨Z1396,Z5572,Z1396,Z1396⟩,⟨Z2158,(R Z7484 u80 80),Z2158,Z2158⟩,Z2893⟩,⟨⟨(R Z718 u80 80),Z4904,(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u93 Z1528 93),Z6047,(R u93 Z1528 93),(R u93 Z1528 93)⟩,Z2255,Z3318⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3326,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z724,Z4926,Z724,Z724⟩,⟨(R u126 (R u93 Z1533 93) 126),(R Z6307 u80 80),(R u126 (R u93 Z1533 93) 126),(R u126 (R u93 Z1533 93) 126)⟩,(R u60 Z2261 60)⟩,⟨⟨(R u8 Z148 8),Z3566,(R u8 Z148 8),(R u8 Z148 8)⟩,⟨Z998,(R Z5114 u127 127),Z998,Z998⟩,⟨Z1818,(R Z6902 u80 80),Z1818,Z1818⟩,(R u109 Z2412 109)⟩,⟨⟨(R (R u8 Z374 8) u24 24),Z3769,(R (R u8 Z374 8) u24 24),(R (R u8 Z374 8) u24 24)⟩,⟨(R u29 Z1255 29),(R Z5347 u84 84),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z1954,(R Z7200 u80 80),Z1954,Z1954⟩,(R u49 Z2589 49)⟩,⟨⟨Z556,(R Z4276 u84 84),Z556,Z556⟩,⟨Z1408,Z5593,Z1408,Z1408⟩,⟨Z2165,Z7494,Z2165,Z2165⟩,(R u113 Z2927 113)⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3412,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z781,(R Z4978 u127 127),Z781,Z781⟩,⟨(R u93 Z1581 93),(R Z6716 u80 80),(R u93 Z1581 93),(R u93 Z1581 93)⟩,(R Z2292 u124 124)⟩,⟨⟨Z218,Z3615,Z218,Z218⟩,⟨(R u93 Z1083 93),(R Z5164 u127 127),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1834,Z6953,Z1834,Z1834⟩,(R (R Z2485 u80 80) u128 128)⟩,⟨⟨Z475,Z3830,Z475,Z475⟩,⟨Z1322,(R (R Z5411 u84 84) u127 127),Z1322,Z1322⟩,⟨(R u103 Z2010 103),Z7310,(R u103 Z2010 103),(R u103 Z2010 103)⟩,(R u60 Z2648 60)⟩,⟨⟨Z574,Z4402,Z574,Z574⟩,⟨Z1425,(R Z5662 u127 127),Z1425,Z1425⟩,⟨Z2186,Z7540,Z2186,Z2186⟩,Z3045⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3456,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u49 (R u1 Z850 1) 49),Z5016,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z6788 u80 80),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,(R u109 Z2317 109)⟩,⟨⟨Z267,Z3658,Z267,Z267⟩,⟨(R u88 Z1132 88),(R Z5234 u127 127),(R u88 Z1132 88),(R u88 Z1132 88)⟩,⟨Z1855,Z7054,Z1855,Z1855⟩,(R u113 Z2516 113)⟩,⟨⟨Z501,(R Z4119 u127 127),Z501,Z501⟩,⟨Z1348,(R Z5472 u127 127),Z1348,Z1348⟩,⟨(R u8 Z2048 8),(R Z7412 u80 80),(R u8 Z2048 8),(R u8 Z2048 8)⟩,(R u126 (R u120 Z2762 120) 126)⟩,⟨⟨Z600,Z4534,Z600,Z600⟩,⟨(R (R Z1464 u84 84) u124 124),Z5732,(R (R Z1464 u84 84) u124 124),(R (R Z1464 u84 84) u124 124)⟩,⟨Z2221,Z7621,Z2221,Z2221⟩,(R u64 (R u60 Z3063 60) 64)⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3505,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z936,Z5064,Z936,Z936⟩,⟨Z1760,Z6842,Z1760,Z1760⟩,(R u109 Z2359 109)⟩,⟨⟨(R u103 Z341 103),Z3724,(R u103 Z341 103),(R u103 Z341 103)⟩,⟨(R u88 Z1175 88),(R Z5276 u127 127),(R u88 Z1175 88),(R u88 Z1175 88)⟩,⟨(R u45 Z1879 45),Z7089,(R u45 Z1879 45),(R u45 Z1879 45)⟩,(R u113 Z2551 113)⟩,⟨⟨Z533,Z4172,Z533,Z533⟩,⟨Z1383,Z5532,Z1383,Z1383⟩,⟨(R u109 Z2115 109),(R Z7451 u80 80),(R u109 Z2115 109),(R u109 Z2115 109)⟩,(R u120 (R u103 Z2816 103) 120)⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R Z4620 u127 127),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1489 93),(R Z5801 u127 127),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨Z2243,Z7785,Z2243,Z2243⟩,(R (R u126 (R Z3206 u125 125) 126) u128 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3335,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z748,(R Z4936 u127 127),Z748,Z748⟩,⟨Z1553,(R Z6315 u80 80),Z1553,Z1553⟩,Z2270⟩,⟨⟨(R u8 Z160 8),Z3572,(R u8 Z160 8),(R u8 Z160 8)⟩,⟨Z1005,Z5132,Z1005,Z1005⟩,⟨Z1822,(R Z6936 u80 80),Z1822,Z1822⟩,Z2435⟩,⟨⟨Z406,Z3794,Z406,Z406⟩,⟨(R u93 Z1281 93),(R Z5358 u84 84),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z1963,Z7209,Z1963,Z1963⟩,(R u113 Z2603 113)⟩,⟨⟨Z560,(R (R Z4310 u84 84) u127 127),Z560,Z560⟩,⟨Z1413,Z5608,Z1413,Z1413⟩,⟨Z2173,Z7514,Z2173,Z2173⟩,(R u60 Z2962 60)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3422,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u8 Z785 8),Z4985,(R u8 Z785 8),(R u8 Z785 8)⟩,⟨(R u93 Z1593 93),Z6721,(R u93 Z1593 93),(R u93 Z1593 93)⟩,(R u45 Z2298 45)⟩,⟨⟨(R u65 Z232 65),Z3632,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1102,(R Z5186 u127 127),Z1102,Z1102⟩,⟨Z1838,Z6982,Z1838,Z1838⟩,(R u49 Z2491 49)⟩,⟨⟨Z483,Z3860,Z483,Z483⟩,⟨Z1330,Z5438,Z1330,Z1330⟩,⟨(R u103 Z2021 103),Z7318,(R u103 Z2021 103),(R u103 Z2021 103)⟩,Z2681⟩,⟨⟨Z580,Z4436,Z580,Z580⟩,⟨(R u60 Z1429 60),Z5674,(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨Z2197,Z7544,Z2197,Z2197⟩,(R Z3049 u124 124)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3463,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u113 (R u65 Z876 65) 113),Z5036,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1729,Z6798,Z1729,Z1729⟩,(R u109 Z2326 109)⟩,⟨⟨Z290,Z3675,Z290,Z290⟩,⟨(R u88 Z1137 88),(R Z5246 u127 127),(R u88 Z1137 88),(R u88 Z1137 88)⟩,⟨Z1859,(R Z7071 u80 80),Z1859,Z1859⟩,(R u49 Z2523 49)⟩,⟨⟨Z506,Z4124,Z506,Z506⟩,⟨Z1354,(R Z5493 u127 127),Z1354,Z1354⟩,⟨(R u120 (R u103 Z2059 103) 120),(R Z7421 u80 80),(R u120 (R u103 Z2059 103) 120),(R u120 (R u103 Z2059 103) 120)⟩,(R u126 (R u120 Z2771 120) 126)⟩,⟨⟨Z607,(R Z4552 u127 127),Z607,Z607⟩,⟨(R u29 Z1471 29),(R Z5742 u127 127),(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨Z2225,Z7733,Z2225,Z2225⟩,(R u60 Z3067 60)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3514,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z959,(R Z5077 u84 84),Z959,Z959⟩,⟨Z1765,Z6856,Z1765,Z1765⟩,(R u126 (R u109 Z2363 109) 126)⟩,⟨⟨(R u103 Z346 103),Z3735,(R u103 Z346 103),(R u103 Z346 103)⟩,⟨(R u88 Z1181 88),Z5293,(R u88 Z1181 88),(R u88 Z1181 88)⟩,⟨(R u109 (R u103 Z1912 103) 109),Z7105,(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,(R u113 Z2555 113)⟩,⟨⟨Z539,Z4211,Z539,Z539⟩,⟨Z1389,Z5542,Z1389,Z1389⟩,⟨Z2133,(R Z7462 u80 80),Z2133,Z2133⟩,(R u120 (R u88 Z2870 88) 120)⟩,⟨⟨Z692,(R Z4671 u127 127),Z692,Z692⟩,⟨(R u29 Z1501 29),(R Z5846 u127 127),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨Z2247,Z7825,Z2247,Z2247⟩,(R u64 Z3216 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3352,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z771 u80 80),(R (R Z4951 u84 84) u127 127),(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u29 Z1557 29),(R Z6342 u80 80),(R u29 Z1557 29),(R u29 Z1557 29)⟩,Z2277⟩,⟨⟨(R (R Z188 u72 72) u84 84),Z3578,(R (R Z188 u72 72) u84 84),(R (R Z188 u72 72) u84 84)⟩,⟨Z1013,Z5143,Z1013,Z1013⟩,⟨Z1826,(R Z6940 u80 80),Z1826,Z1826⟩,(R u64 Z2452 64)⟩,⟨⟨(R u65 Z441 65),Z3813,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u93 Z1293 93),(R Z5375 u84 84),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z1971,(R Z7293 u80 80),Z1971,Z1971⟩,(R u113 Z2613 113)⟩,⟨⟨Z566,Z4336,Z566,Z566⟩,⟨(R u60 Z1417 60),(R Z5616 u127 127),(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨Z2177,Z7520,Z2177,Z2177⟩,(R u126 Z2990 126)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3430,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z790,Z4993,Z790,Z790⟩,⟨(R u88 Z1637 88),Z6726,(R u88 Z1637 88),(R u88 Z1637 88)⟩,(R u45 Z2303 45)⟩,⟨⟨(R u8 Z250 8),Z3639,(R u8 Z250 8),(R u8 Z250 8)⟩,⟨(R Z1117 u24 24),(R (R Z5207 u84 84) u127 127),(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨Z1847,Z6990,Z1847,Z1847⟩,(R u113 Z2507 113)⟩,⟨⟨Z489,Z3875,Z489,Z489⟩,⟨Z1335,Z5449,Z1335,Z1335⟩,⟨(R u103 Z2026 103),(R Z7401 u80 80),(R u103 Z2026 103),(R u103 Z2026 103)⟩,(R Z2731 u125 125)⟩,⟨⟨Z586,Z4452,Z586,Z586⟩,⟨Z1440,Z5693,Z1440,Z1440⟩,⟨Z2210,Z7550,Z2210,Z2210⟩,(R u60 Z3054 60)⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3489,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z907,(R Z5046 u127 127),Z907,Z907⟩,⟨Z1735,Z6811,Z1735,Z1735⟩,(R u45 Z2331 45)⟩,⟨⟨(R Z294 u72 72),Z3708,(R Z294 u72 72),(R Z294 u72 72)⟩,⟨Z1148,(R Z5257 u127 127),Z1148,Z1148⟩,⟨Z1864,(R Z7076 u80 80),Z1864,Z1864⟩,(R u49 Z2527 49)⟩,⟨⟨Z510,Z4140,Z510,Z510⟩,⟨Z1360,Z5510,Z1360,Z1360⟩,⟨(R u120 Z2068 120),(R Z7437 u80 80),(R u120 Z2068 120),(R u120 Z2068 120)⟩,(R u126 (R u120 Z2775 120) 126)⟩,⟨⟨(R Z614 u80 80),(R Z4588 u127 127),(R Z614 u80 80),(R Z614 u80 80)⟩,⟨(R u29 Z1476 29),Z5756,(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨Z2235,Z7741,Z2235,Z2235⟩,(R u64 (R u60 Z3071 60) 64)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3531,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R Z984 u84 84),Z5090,(R Z984 u84 84),(R Z984 u84 84)⟩,⟨(R Z1791 u39 39),Z6863,(R Z1791 u39 39),(R Z1791 u39 39)⟩,(R u45 Z2383 45)⟩,⟨⟨(R u8 Z357 8),Z3756,(R u8 Z357 8),(R u8 Z357 8)⟩,⟨Z1193,(R Z5306 u127 127),Z1193,Z1193⟩,⟨Z1940,Z7152,Z1940,Z1940⟩,Z2575⟩,⟨⟨Z544,Z4235,Z544,Z544⟩,⟨Z1393,(R Z5558 u127 127),Z1393,Z1393⟩,⟨Z2152,(R Z7472 u80 80),Z2152,Z2152⟩,(R u120 (R u88 Z2882 88) 120)⟩,⟨⟨Z696,(R Z4692 u127 127),Z696,Z696⟩,⟨(R u29 Z1506 29),Z6035,(R u29 Z1506 29),(R u29 Z1506 29)⟩,(R u60 Z2252 60),(R u64 Z3274 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3393,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z776,(R Z4965 u127 127),Z776,Z776⟩,⟨(R u29 Z1567 29),Z6541,(R u29 Z1567 29),(R u29 Z1567 29)⟩,Z2286⟩,⟨⟨(R (R Z192 u72 72) u84 84),Z3594,(R (R Z192 u72 72) u84 84),(R (R Z192 u72 72) u84 84)⟩,⟨(R u93 Z1070 93),Z5152,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1830,(R Z6944 u80 80),Z1830,Z1830⟩,Z2457⟩,⟨⟨Z459,Z3821,Z459,Z459⟩,⟨Z1315,(R Z5385 u84 84),Z1315,Z1315⟩,⟨Z1975,(R Z7299 u80 80),Z1975,Z1975⟩,(R u113 Z2617 113)⟩,⟨⟨Z570,Z4352,Z570,Z570⟩,⟨Z1421,Z5638,Z1421,Z1421⟩,⟨Z2181,Z7525,Z2181,Z2181⟩,(R u60 Z3005 60)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3451,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u8 Z795 8),Z5007,(R u8 Z795 8),(R u8 Z795 8)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z6779 u80 80),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,(R u45 Z2312 45)⟩,⟨⟨(R u8 Z259 8),Z3645,(R u8 Z259 8),(R u8 Z259 8)⟩,⟨(R u88 Z1122 88),Z5217,(R u88 Z1122 88),(R u88 Z1122 88)⟩,⟨Z1851,Z7029,Z1851,Z1851⟩,(R u113 Z2511 113)⟩,⟨⟨Z497,Z4064,Z497,Z497⟩,⟨Z1344,Z5464,Z1344,Z1344⟩,⟨Z2030,(R Z7405 u80 80),Z2030,Z2030⟩,(R (R Z2756 u56 56) u62 62)⟩,⟨⟨Z593,Z4496,Z593,Z593⟩,⟨(R Z1460 u84 84),Z5712,(R Z1460 u84 84),(R Z1460 u84 84)⟩,⟨Z2217,Z7586,Z2217,Z2217⟩,(R u64 (R u60 Z3058 60) 64)⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3496,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R Z931 u84 84),Z5059,(R Z931 u84 84),(R Z931 u84 84)⟩,⟨Z1750,Z6833,Z1750,Z1750⟩,(R u45 Z2338 45)⟩,⟨⟨(R Z299 u72 72),Z3716,(R Z299 u72 72),(R Z299 u72 72)⟩,⟨Z1167,Z5268,Z1167,Z1167⟩,⟨Z1868,Z7085,Z1868,Z1868⟩,(R u49 Z2531 49)⟩,⟨⟨Z519,Z4154,Z519,Z519⟩,⟨Z1374,Z5521,Z1374,Z1374⟩,⟨(R u45 Z2084 45),(R Z7444 u80 80),(R u45 Z2084 45),(R u45 Z2084 45)⟩,Z2802⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4604,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u29 Z1483 29),Z5774,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨Z2239,Z7757,Z2239,Z2239⟩,(R u45 (R u29 Z3124 29) 45)⟩⟩,⟨⟨⟨Z139,Z3540,Z139,Z139⟩,⟨Z991,(R Z5101 u127 127),Z991,Z991⟩,⟨Z1800,Z6887,Z1800,Z1800⟩,(R u45 Z2395 45)⟩,⟨⟨(R u8 Z364 8),Z3761,(R u8 Z364 8),(R u8 Z364 8)⟩,⟨(R u120 (R u88 Z1236 88) 120),(R Z5334 u84 84),(R u120 (R u88 Z1236 88) 120),(R u120 (R u88 Z1236 88) 120)⟩,⟨Z1948,(R Z7189 u80 80),Z1948,Z1948⟩,(R u49 Z2579 49)⟩,⟨⟨Z550,(R Z4258 u84 84),Z550,Z550⟩,⟨Z1401,(R Z5576 u127 127),Z1401,Z1401⟩,⟨Z2159,(R Z7486 u80 80),Z2159,Z2159⟩,(R u49 Z2895 49)⟩,⟨⟨(R Z719 u80 80),Z4910,(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u93 Z1529 93),Z6095,(R u93 Z1529 93),(R u93 Z1529 93)⟩,(R u60 Z2256 60),Z3319⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27273 ok27273)
