import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1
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
private def s39254 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 2105569) (lf 9445831926520331796502) (lf 57349)) (node (lf 10330428896601853558792) (lf 819750800632234030) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 4362592311) (lf 123155772080156) (lf 4362592311) (lf 4362592311)) (node (lf 1810635) (lf 936833944711200790) (lf 1810635) (lf 1810635))) (node (node (lf 13355901063) (lf 3211569) (lf 7305658340891777351716) (lf 13355901063)) (node (lf 10847144912193109418018) (lf 1008918477656555596) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 15503909063) (lf 7379562415175108132908) (lf 15503909063) (lf 15503909063)) (node (lf 7315693605) (lf 1098986071620747332) (lf 7315693605) (lf 7315693605))) (node (node (lf 7527046286980775231620) (lf 3162467) (lf 8781695128555888640080) (lf 7527046286980775231620)) (node (lf 1071952929991475342) (lf 7084333429808762830864) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 121510062301325) (lf 112162266251316) (lf 121510062301325) (lf 121510062301325)) (node (lf 1941613) (lf 9445480638052814864392) (lf 1941613) (lf 1941613))) (node (node (lf 83418980840614172431630340) (lf 878300893584719896) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 7010591510958326464662) (lf 7379562404179991855128) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 14430134419) (lf 882790748243132424) (lf 14430134419) (lf 14430134419)) (node (lf 7986913395) (lf 6125057700878335901710) (lf 7986913395) (lf 7986913395)))) (node (node (node (lf 1597575) (lf 3449251) (lf 130853024677926) (lf 1597575)) (node (lf 1269907) (lf 11677491246) (lf 1269907) (lf 1269907)) (node (lf 1581121) (lf 7084360459103108497438) (lf 1581121) (lf 1581121)) (node (lf 14832803997) (lf 13959651408) (lf 14832803997) (lf 14832803997))) (node (node (lf 13490004103) (lf 3350935) (lf 8707908128071660404772) (lf 13490004103)) (node (lf 12416508041) (lf 15033720928) (lf 12416508041) (lf 12416508041)) (node (lf 44535120437257) (lf 116559775957036) (lf 44535120437257) (lf 44535120437257)) (node (lf 7449944167) (lf 1098992668690514000) (lf 7449944167) (lf 7449944167))) (node (node (lf 11745239183) (lf 3342703) (lf 11745239183) (lf 11745239183)) (node (lf 1466419) (lf 7527136352371890192400) (lf 1466419) (lf 1466419)) (node (lf 16040730767) (lf 117659958689846) (lf 16040730767) (lf 16040730767)) (node (lf 1067481769849749676) (lf 1152996279988191240) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 117110136283269) (lf 13087473688) (lf 117110136283269) (lf 117110136283269)) (node (lf 101717107974297) (lf 123155503644696) (lf 101717107974297) (lf 101717107974297)) (node (lf 1098999269653364932) (lf 738675560435449868) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 16443547861) (lf 82473304375316) (lf 16443547861) (lf 16443547861)))) (node (node (node (lf 4630683653) (lf 3490067) (lf 134153572876356) (lf 4630683653)) (node (lf 10551960965571011592206) (lf 878307492667850806) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 1630403) (lf 7527172388865490616350) (lf 1630403) (lf 1630403)) (node (lf 140752589652176) (lf 90170356072484) (lf 140752589652176) (lf 140752589652176))) (node (node (lf 7453250302387237781643) (lf 3293511) (lf 882806687940509752) (lf 7453250302387237781643)) (node (lf 11611234443) (lf 7895891089861657165840) (lf 11611234443) (lf 11611234443)) (node (lf 114912455598217) (lf 8265006131814288850990) (lf 114912455598217) (lf 114912455598217)) (node (lf 16040911015) (lf 1153055655428358260) (lf 16040911015) (lf 16040911015))) (node (node (lf 1140957193) (lf 3211649) (lf 1140957193) (lf 1140957193)) (node (lf 93091568025198314593337364) (lf 5829873772398985314328) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 62127843418129) (lf 116561118134336) (lf 62127843418129) (lf 62127843418129)) (node (lf 16040943791) (lf 90169349013516) (lf 16040943791) (lf 16040943791))) (node (node (lf 84023517546404981246148614) (lf 878301993499017246) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 1515673) (lf 7895981168451274506268) (lf 1515673) (lf 1515673)) (node (lf 103367511405016791359471638) (lf 738675560569667598) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 16577781975) (lf 140747421515796) (lf 16577781975) (lf 16577781975)))) (node (node (node (lf 2617319431) (lf 3522847) (lf 140751448047696) (lf 2617319431)) (node (lf 10773348927599370608674) (lf 963877535526600768) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 117111747289221) (lf 8264925065921484406828) (lf 117111747289221) (lf 117111747289221)) (node (lf 1876131) (lf 1107976778201088038) (lf 1876131) (lf 1876131))) (node (node (lf 112710479093899) (lf 3539287) (lf 9445777908613570691140) (lf 112710479093899)) (node (lf 1062944631225090188) (lf 7084261372214724771856) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 1679437) (lf 131953073193006) (lf 1679437) (lf 1679437)) (node (lf 1908967) (lf 8707538817509052563464) (lf 1908967) (lf 1908967))) (node (node (lf 10134659219) (lf 900827137522073616) (lf 10134659219) (lf 10134659219)) (node (lf 65424767508519) (lf 6641611576436974796824) (lf 65424767508519) (lf 65424767508519)) (node (lf 15101206673) (lf 117661435084876) (lf 15101206673) (lf 15101206673)) (node (lf 7584161873) (lf 9445777877827245113356) (lf 7584161873) (lf 7584161873))) (node (node (lf 7895918115861830975622) (lf 819749701120606252) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 1400987) (lf 7822284264148849655836) (lf 1400987) (lf 1400987)) (node (lf 48934106505241) (lf 747682760227078164) (lf 48934106505241) (lf 48934106505241)) (node (lf 140753999134952) (lf 130851950936086) (lf 140753999134952) (lf 140753999134952))))) (node (node (node (node (lf 155655) (lf 17248821441) (lf 108862657576996) (lf 155655)) (node (lf 101715094462601) (lf 900815587817930787) (lf 101715094462601) (lf 101715094462601)) (node (lf 4228309023) (lf 7084324430306089467934) (lf 4228309023) (lf 4228309023)) (node (lf 1663131) (lf 1098963531296833558) (lf 1663131) (lf 1663131))) (node (node (lf 40133852274697) (lf 3424565) (lf 882795692824231972) (lf 40133852274697)) (node (lf 12282355879) (lf 13690830915) (lf 12282355879) (lf 12282355879)) (node (lf 44535120453701) (lf 8265006130714777223212) (lf 44535120453701) (lf 44535120453701)) (node (lf 15906709733) (lf 936857584546742342) (lf 15906709733) (lf 15906709733))) (node (node (lf 81604190059559036492267526) (lf 3228009) (lf 1062977062656868440) (lf 81604190059559036492267526)) (node (lf 3154485265) (lf 7895990169053459496976) (lf 3154485265) (lf 3154485265)) (node (lf 130305886822541) (lf 117659824472116) (lf 130305886822541) (lf 130305886822541)) (node (lf 13429734148748914294828) (lf 882780299661443080) (lf 13429734148748914294828) (lf 13429734148748914294828))) (node (node (lf 99516339626131) (lf 878307490654584856) (lf 99516339626131) (lf 99516339626131)) (node (lf 9076653869361651826838) (lf 8265006119719660945432) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 64327403610181) (lf 1044920334828765192) (lf 64327403610181) (lf 64327403610181)) (node (lf 16577880243) (lf 8560027918612425900046) (lf 16577880243) (lf 16577880243)))) (node (node (node (lf 1335443) (lf 3211529) (lf 108863999754296) (lf 1335443)) (node (lf 10478164998020038606868) (lf 900818886352986164) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 106115624304824) (lf 7084369466302363254814) (lf 106115624304824) (lf 106115624304824)) (node (lf 6510338079) (lf 15838961772) (lf 6510338079) (lf 6510338079))) (node (node (lf 110511187370117) (lf 3506497) (lf 9445777891021384646692) (lf 110511187370117)) (node (lf 15637880997) (lf 16107044931) (lf 15637880997) (lf 15637880997)) (node (lf 57730333810761) (lf 131952938975276) (lf 57730333810761) (lf 57730333810761)) (node (lf 7986864231) (lf 130852286480472) (lf 7986864231) (lf 7986864231))) (node (node (lf 96217938911367) (lf 3211639) (lf 96217938911367) (lf 96217938911367)) (node (lf 12148170899) (lf 7527172381168909221904) (lf 12148170899) (lf 12148170899)) (node (lf 16040648847) (lf 7822320312737077985344) (lf 16040648847) (lf 16040648847)) (node (lf 13503521126143666995246) (lf 9445795890026731372552) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 7822230218758660702340) (lf 783715955829489692) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 12416639129) (lf 7379409283991684235292) (lf 12416639129) (lf 12416639129)) (node (lf 9003002017000365523092) (lf 891797947766325260) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 1103514964915290292) (lf 90169885884436) (lf 1103514964915290292) (lf 1103514964915290292)))) (node (node (node (lf 11074084997) (lf 3408153) (lf 13288276038) (lf 11074084997)) (node (lf 87421510402190) (lf 963877534855512118) (lf 87421510402190) (lf 87421510402190)) (node (lf 46734412161093) (lf 7896125284738862252062) (lf 46734412161093) (lf 46734412161093)) (node (lf 17181712592) (lf 1098968479434702884) (lf 17181712592) (lf 17181712592))) (node (node (lf 24740957921293) (lf 3457357) (lf 1071957873766629432) (lf 24740957921293)) (node (lf 8633859947400709554314) (lf 6346382602065745772560) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 936859236700815496) (lf 7822320302841473335342) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 9076870068535266164902) (lf 9445363544462503018504) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 79724190736521) (lf 878287698908119056) (lf 79724190736521) (lf 79724190736521)) (node (lf 134702591025301) (lf 7084261376612771282968) (lf 134702591025301) (lf 134702591025301)) (node (lf 62128917192721) (lf 123158187999296) (lf 62128917192721) (lf 62128917192721)) (node (lf 1958063) (lf 135249326424076) (lf 1958063) (lf 1958063))) (node (node (lf 87421443301511) (lf 963877533244899358) (lf 87421443301511) (lf 87421443301511)) (node (lf 1007679) (lf 7822203199355556839452) (lf 1007679) (lf 1007679)) (node (lf 118211661586583) (lf 891797947900542990) (lf 118211661586583) (lf 118211661586583)) (node (lf 16577880247) (lf 1062930883168370708) (lf 16577880247) (lf 16577880247)))) (node (node (node (lf 4764852231) (lf 3260709) (lf 16375513176) (lf 4764852231)) (node (lf 12148121765) (lf 12886237248) (lf 12148121765) (lf 12148121765)) (node (lf 8412634141899923931268) (lf 7379508371979579588652) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1892515) (lf 936849887965347896) (lf 1892515) (lf 1892515))) (node (node (lf 112709673787525) (lf 3359067) (lf 9445669823322025230406) (lf 112709673787525)) (node (lf 1433647) (lf 8855148803294062952464) (lf 1433647) (lf 1433647)) (node (lf 59928820162573) (lf 8855256909476329340980) (lf 59928820162573) (lf 59928820162573)) (node (lf 1908965) (lf 107761266884616) (lf 1908965) (lf 1908965))) (node (node (lf 14161436819) (lf 963877532305375248) (lf 14161436819) (lf 14161436819)) (node (lf 93696104730989123407855654) (lf 7822203197156533583896) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 114912724066449) (lf 123159530176596) (lf 114912724066449) (lf 114912724066449)) (node (lf 132507192107217) (lf 6051198666989325418510) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 7896026205551422750854) (lf 900827139401121836) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 4362575901) (lf 7527172387765978988572) (lf 4362575901) (lf 4362575901)) (node (lf 53332287234073) (lf 936833944576983060) (lf 53332287234073) (lf 53332287234073)) (node (lf 140753864818872) (lf 8560027923010472411158) (lf 140753864818872) (lf 140753864818872))))) (node (node (node (node (lf 1106053) (lf 3162371) (lf 129753378816036) (lf 1106053)) (node (lf 828746454143238280) (lf 918829992434565166) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 12953575583) (lf 8855211861385427648542) (lf 12953575583) (lf 12953575583)) (node (lf 6510321741) (lf 11007123492) (lf 6510321741) (lf 6510321741))) (node (node (lf 9740205143286557491204) (lf 3506487) (lf 8560181053094384680996) (lf 9740205143286557491204)) (node (lf 15503646887) (lf 14228414548) (lf 15503646887) (lf 15503646887)) (node (lf 48933703852103) (lf 7822320301741961707564) (lf 48933703852103) (lf 48933703852103)) (node (lf 16443613413) (lf 1071965573368102982) (lf 16443613413) (lf 16443613413))) (node (node (lf 87420906365067) (lf 3178861) (lf 1153051255569743960) (lf 87420906365067)) (node (lf 7583686673) (lf 98965710602256) (lf 7583686673) (lf 7583686673)) (node (lf 8707800064226900869260) (lf 7896071254737473241142) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 132507057823949) (lf 8707754990291166740488) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 99516339658901) (lf 954852741401444376) (lf 99516339658901) (lf 99516339658901)) (node (lf 31339772813337) (lf 7896107267041817853976) (lf 31339772813337) (lf 31339772813337)) (node (lf 102762974726248130400632900) (lf 1107970729612066824) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 1675403390463279188) (lf 828740402667782158) (lf 1675403390463279188) (lf 1675403390463279188)))) (node (node (node (lf 872488965) (lf 3326217) (lf 134152767569976) (lf 872488965)) (node (lf 121508719730829) (lf 1008905283517022260) (lf 121508719730829) (lf 121508719730829)) (node (lf 140750441922744) (lf 8855256897381701435422) (lf 140750441922744) (lf 140750441922744)) (node (lf 70925010280529) (lf 16510050422) (lf 70925010280529) (lf 70925010280529))) (node (node (lf 13490069641) (lf 3195205) (lf 9445615762534310641702) (lf 13490069641)) (node (lf 127555698213028) (lf 6346364587667236257808) (lf 127555698213028) (lf 127555698213028)) (node (lf 99135164195684672269221896) (lf 7379517380278345973806) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 7986798631) (lf 1099005862830047336) (lf 7986798631) (lf 7986798631))) (node (node (lf 6420178585566483398790) (lf 3309943) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 16308920467) (lf 7822338300747308433424) (lf 16308920467) (lf 16308920467)) (node (lf 130855843971214) (lf 109964048269376) (lf 130855843971214) (lf 130855843971214)) (node (lf 132507192090799) (lf 78074720927756) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 30238650343447) (lf 954852741669879836) (lf 30238650343447) (lf 30238650343447)) (node (lf 106115288703129) (lf 86871887822876) (lf 106115288703129) (lf 106115288703129)) (node (lf 65426915254343) (lf 1062934733606715404) (lf 65426915254343) (lf 65426915254343)) (node (lf 13798700558169410289718) (lf 108861583835156) (lf 13798700558169410289718) (lf 13798700558169410289718)))) (node (node (node (lf 13221601413) (lf 3391773) (lf 135253218738246) (lf 13221601413)) (node (lf 319523) (lf 1080971125167358006) (lf 319523) (lf 319523)) (node (lf 97926681115943859833552900) (lf 8265105202209998159902) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 827427) (lf 882796796832153638) (lf 827427) (lf 827427))) (node (node (lf 42334217805837) (lf 3293521) (lf 8560226106682844512324) (lf 42334217805837)) (node (lf 7315234829) (lf 7084252365015470014480) (lf 7315234829) (lf 7315234829)) (node (lf 1044949476249731208) (lf 8855355985369596788782) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 13282160193960349040712) (lf 5534689829625983565832) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 79724123619464) (lf 783715955024183312) (lf 79724123619464) (lf 79724123619464)) (node (lf 9002857885867424759956) (lf 6420241640352802766872) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 14027432137) (lf 8855392028460266979400) (lf 14027432137) (lf 14027432137)) (node (lf 62129856913489) (lf 882782498684698636) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 118207768879239) (lf 10603749406) (lf 118207768879239) (lf 118207768879239)) (node (lf 1548467) (lf 7527082315773431414812) (lf 1548467) (lf 1548467)) (node (lf 135254360342678) (lf 1062934733740933134) (lf 135254360342678) (lf 135254360342678)) (node (lf 16577896633) (lf 9445777882225291624468) (lf 16577896633) (lf 16577896633)))) (node (node (node (lf 9597689991) (lf 3211559) (lf 140753058660456) (lf 9597689991)) (node (lf 15369412773) (lf 918844288233209928) (lf 15369412773) (lf 15369412773)) (node (lf 12027736550504451858498) (lf 8855247897879028072492) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 1990819) (lf 1107986673805738040) (lf 1990819) (lf 1990819))) (node (node (lf 95118293049477) (lf 3318163) (lf 9445831952908610863174) (lf 95118293049477)) (node (lf 7449468967) (lf 6715389541134645952528) (lf 7449468967) (lf 7449468967)) (node (lf 100344827939109294114947084) (lf 7896071253637961613364) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 1908937) (lf 127552476479496) (lf 1908937) (lf 1908937))) (node (node (lf 29139004465171) (lf 10939924496) (lf 29139004465171) (lf 29139004465171)) (node (lf 93696104730988573316399126) (lf 7379508360984463310872) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 132506252353681) (lf 131956428636256) (lf 132506252353681) (lf 132506252353681)) (node (lf 132507057856721) (lf 90169483231246) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 48929945346069) (lf 1008900885470511148) (lf 48929945346069) (lf 48929945346069)) (node (lf 12953559221) (lf 7822338307344378200092) (lf 12953559221) (lf 12953559221)) (node (lf 12691792317210304249880) (lf 1071941933398343700) (lf 12691792317210304249880) (lf 12691792317210304249880)) (node (lf 140753999085758) (lf 9445615753738217619478) (lf 140753999085758) (lf 140753999085758))))) (node (node (node (node (lf 1597573) (lf 3227907) (lf 140748495257636) (lf 1597573)) (node (lf 253979) (lf 1080959579020197934) (lf 253979) (lf 253979)) (node (lf 1564855) (lf 7822203200455068467230) (lf 1564855) (lf 1564855)) (node (lf 15101305045) (lf 13288824902) (lf 15101305045) (lf 15101305045))) (node (node (lf 9731907719) (lf 3277113) (lf 1071946878650351652) (lf 9731907719)) (node (lf 8486322024707295297670) (lf 1080981571400237142) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 48933166964745) (lf 8855355984270085161004) (lf 48933166964745) (lf 48933166964745)) (node (lf 16443547813) (lf 114359611883600) (lf 16443547813) (lf 16443547813))) (node (node (lf 96216999387271) (lf 3162479) (lf 8781713156148537688168) (lf 96216999387271)) (node (lf 7583834129) (lf 7896026197850478526480) (lf 7583834129) (lf 7583834129)) (node (lf 14027415751) (lf 112162400469046) (lf 14027415751) (lf 14027415751)) (node (lf 1080994218402152652) (lf 8707800026287440527368) (lf 1080994218402152652) (lf 1080994218402152652))) (node (node (lf 117110136316053) (lf 1080953530968047640) (lf 117110136316053) (lf 117110136316053)) (node (lf 1405158271937331224) (lf 112160387203096) (lf 1405158271937331224) (lf 1405158271937331224)) (node (lf 117112149942421) (lf 698136016963354636) (lf 117112149942421) (lf 117112149942421)) (node (lf 13724904574675183108148) (lf 1107963581578280974) (lf 13724904574675183108148) (lf 13724904574675183108148)))) (node (node (node (lf 1409392645) (lf 3293453) (lf 114362363281476) (lf 1409392645)) (node (lf 990895282651873420) (lf 12080144436) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 581699) (lf 7822284265248361283614) (lf 581699) (lf 581699)) (node (lf 12987084341976450695248) (lf 747687708499165220) (lf 12987084341976450695248) (lf 12987084341976450695248))) (node (node (lf 1006739467) (lf 3162439) (lf 1098969576328855590) (lf 1006739467)) (node (lf 127555698196616) (lf 7084234350616960499728) (lf 127555698196616) (lf 127555698196616)) (node (lf 128107132035271) (lf 7379562416274619760686) (lf 128107132035271) (lf 128107132035271)) (node (lf 15638257863) (lf 1099008061853302892) (lf 15638257863) (lf 15638257863))) (node (node (lf 44531361898509) (lf 3219847) (lf 44531361898509) (lf 44531361898509)) (node (lf 64325255864357) (lf 116557896908816) (lf 64325255864357) (lf 64325255864357)) (node (lf 62127843418185) (lf 112163071557696) (lf 62127843418185) (lf 62127843418185)) (node (lf 1974511) (lf 666609716570521612) (lf 1974511) (lf 1974511))) (node (node (lf 47830836371475) (lf 13087506460) (lf 47830836371475) (lf 47830836371475)) (node (lf 12416622745) (lf 7084324429206577840156) (lf 12416622745) (lf 12416622745)) (node (lf 65426780905495) (lf 1153006726154289164) (lf 65426780905495) (lf 65426780905495)) (node (lf 16577880247) (lf 129752305074196) (lf 16577880247) (lf 16577880247)))) (node (node (node (lf 7231862348606289805445) (lf 3359007) (lf 129756331606096) (lf 7231862348606289805445)) (node (lf 1400995) (lf 900825489529700416) (lf 1400995) (lf 1400995)) (node (lf 125908377215173) (lf 131951999451166) (lf 125908377215173) (lf 125908377215173)) (node (lf 106994141370981130044981282) (lf 1044926383417786406) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 86321394720907) (lf 3408215) (lf 1062957271447437380) (lf 86321394720907)) (node (lf 130303739076749) (lf 8855139796094808195088) (lf 130303739076749) (lf 130303739076749)) (node (lf 15772262603) (lf 116559910174766) (lf 15772262603) (lf 15772262603)) (node (lf 16175145191) (lf 9445399573259522048008) (lf 16175145191) (lf 16175145191))) (node (node (lf 114358941237384) (lf 878301992559493136) (lf 114358941237384) (lf 114358941237384)) (node (lf 1499191) (lf 7379472332187444281368) (lf 1499191) (lf 1499191)) (node (lf 15101206729) (lf 131954818023496) (lf 15101206729) (lf 15101206729)) (node (lf 7584194665) (lf 9445669791436188024844) (lf 7584194665) (lf 7584194665))) (node (node (lf 118208171532423) (lf 878297596391964716) (lf 118208171532423) (lf 118208171532423)) (node (lf 1564843) (lf 7527091322972686172188) (lf 1564843) (lf 1564843)) (node (lf 48934106603593) (lf 1153006726288506894) (lf 48934106603593) (lf 48934106603593)) (node (lf 17248985321) (lf 101165136543766) (lf 17248985321) (lf 17248985321)))) (node (node (node (lf 10134610055) (lf 3326247) (lf 140753461313646) (lf 10134610055)) (node (lf 125905692565637) (lf 13422362691) (lf 125905692565637) (lf 125905692565637)) (node (lf 14430052551) (lf 7822239236948668891180) (lf 14430052551) (lf 14430052551)) (node (lf 7852597349) (lf 107762542116932) (lf 7852597349) (lf 7852597349))) (node (node (lf 6346382602072256233604) (lf 3473761) (lf 1071971067906162768) (lf 6346382602072256233604)) (node (lf 131403384971407) (lf 7822194185559232315408) (lf 131403384971407) (lf 131403384971407)) (node (lf 121510062301381) (lf 7822320306140008218676) (lf 121510062301381) (lf 121510062301381)) (node (lf 15906726091) (lf 140746616209416) (lf 15906726091) (lf 15906726091))) (node (node (lf 46732801155093) (lf 878288798956634136) (lf 46732801155093) (lf 46732801155093)) (node (lf 100617327796375) (lf 98966247473176) (lf 100617327796375) (lf 100617327796375)) (node (lf 14430150867) (lf 10402988040) (lf 14430150867) (lf 14430150867)) (node (lf 1085498367919587536) (lf 9530179598) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 31337759285257) (lf 11544059948) (lf 31337759285257) (lf 31337759285257)) (node (lf 12685058205) (lf 8855392004271011168284) (lf 12685058205) (lf 12685058205)) (node (lf 1007711) (lf 747682760361295894) (lf 1007711) (lf 1007711)) (node (lf 2105473) (lf 1098960780235833366) (lf 2105473) (lf 2105473)))))) (node (node (node (node (node (lf 90117) (lf 2105537) (lf 91270471270436) (lf 90117)) (node (lf 10330573028832560988180) (lf 878301994572759086) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 4362592303) (lf 131951865233436) (lf 4362592303) (lf 4362592303)) (node (lf 1810587) (lf 85222218203158) (lf 1810587) (lf 1810587))) (node (node (lf 13356032135) (lf 3244337) (lf 747687704002871332) (lf 13356032135)) (node (lf 10847144907794593103878) (lf 1008918479804039244) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 14430036103) (lf 7527136367765052981292) (lf 14430036103) (lf 14430036103)) (node (lf 7852564549) (lf 1107993270875504708) (lf 7852564549) (lf 7852564549))) (node (node (lf 7527046286980976582788) (lf 3342691) (lf 9445777915210640457808) (lf 7527046286980976582788)) (node (lf 1071961176664260750) (lf 7379481334988652527632) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 130306155323533) (lf 8855392017465150701620) (lf 130306155323533) (lf 130306155323533)) (node (lf 62129722466349) (lf 8707691939896383438856) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 86321931657363) (lf 819744752580083736) (lf 86321931657363) (lf 86321931657363)) (node (lf 9076653869361651925158) (lf 7527136356769936703512) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 16309182611) (lf 891797947497889800) (lf 16309182611) (lf 16309182611)) (node (lf 16577896691) (lf 7231862345302922264590) (lf 16577896691) (lf 16577896691)))) (node (node (node (lf 1204363) (lf 3547567) (lf 135251071254566) (lf 1204363)) (node (lf 1269899) (lf 819754099167117364) (lf 1269899) (lf 1269899)) (node (lf 4362575929) (lf 7527082316872943042590) (lf 4362575929) (lf 4362575929)) (node (lf 14832738461) (lf 1269848) (lf 14832738461) (lf 14832738461))) (node (node (lf 84122371432581) (lf 3375425) (lf 8781695104366632828964) (lf 84122371432581)) (node (lf 15637880999) (lf 15033172035) (lf 15637880999) (lf 15637880999)) (node (lf 57730333745221) (lf 8855401020266358947884) (lf 57730333745221) (lf 57730333745221)) (node (lf 7986815079) (lf 1107999867945271376) (lf 7986815079) (lf 7986815079))) (node (node (lf 96217938911371) (lf 3482023) (lf 96217938911371) (lf 96217938911371)) (node (lf 3691421747) (lf 7822284257551779889168) (lf 3691421747) (lf 3691421747)) (node (lf 16040681671) (lf 123157516910646) (lf 16040681671) (lf 16040681671)) (node (lf 1080994217999302828) (lf 8707908112678497615880) (lf 1080994217999302828) (lf 1080994217999302828))) (node (node (lf 6641530511650192507012) (lf 878288799225069596) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 12416639157) (lf 131951596797976) (lf 12416639157) (lf 12416639157)) (node (lf 990909030104334484) (lf 747682759690207244) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 16443547829) (lf 6789077440436839301140) (lf 16443547829) (lf 16443547829)))) (node (node (node (lf 4630814725) (lf 3277077) (lf 135253084520516) (lf 4630814725)) (node (lf 10551960982613777399830) (lf 900819991971561526) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 1663171) (lf 8855337962174994251806) (lf 1663171) (lf 1663171)) (node (lf 15101296848) (lf 1044925283906158628) (lf 15101296848) (lf 15101296848))) (node (node (lf 1155085) (lf 3342663) (lf 9445615772429915291704) (lf 1155085)) (node (lf 15772000427) (lf 8855121781696298680336) (lf 15772000427) (lf 15772000427)) (node (lf 128106595131529) (lf 8855301942174068244526) (lf 128106595131529) (lf 128106595131529)) (node (lf 16577781959) (lf 76974940848136) (lf 16577781959) (lf 16577781959))) (node (node (lf 44531361882121) (lf 734170311808974864) (lf 44531361882121) (lf 44531361882121)) (node (lf 134702322573477) (lf 7379400274593406222360) (lf 134702322573477) (lf 134702322573477)) (node (lf 62128917192777) (lf 8265105220901695832128) (lf 62128917192777) (lf 62128917192777)) (node (lf 16040943791) (lf 114358605185036) (lf 16040943791) (lf 16040943791))) (node (node (lf 87421443301523) (lf 864777994370547742) (lf 87421443301523) (lf 87421443301523)) (node (lf 516157) (lf 8855211860285916020764) (lf 516157) (lf 516157)) (node (lf 103367511432038939215052822) (lf 747682759824424974) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 16577781943) (lf 8560027921910960783380) (lf 16577781943) (lf 16577781943)))) (node (node (node (lf 4764803079) (lf 3178789) (lf 15570108504) (lf 4764803079)) (node (lf 10773348923200854310916) (lf 1008913531800387648) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 125907840311429) (lf 8855220876281263800364) (lf 125907840311429) (lf 125907840311429)) (node (lf 1925351) (lf 1153012774474874918) (lf 1925351) (lf 1925351))) (node (node (lf 112711552835723) (lf 3211609) (lf 9445804930211334963268) (lf 112711552835723)) (node (lf 1062952877763674252) (lf 7379409277394614468624) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 42336231399437) (lf 7527091336166825705524) (lf 42336231399437) (lf 42336231399437)) (node (lf 16175145189) (lf 9445408580458776805384) (lf 16175145189) (lf 16175145189))) (node (node (lf 14161191059) (lf 918813493921341456) (lf 14161191059) (lf 14161191059)) (node (lf 65424767508503) (lf 6715398552731947221016) (lf 65424767508503) (lf 65424767508503)) (node (lf 16174948497) (lf 123158993305676) (lf 16174948497) (lf 16174948497)) (node (lf 8657969233) (lf 9445795892225754628108) (lf 8657969233) (lf 8657969233))) (node (node (lf 7896026205551489900690) (lf 864785697394393132) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 855787295240175770) (lf 7896071240443822080028) (lf 855787295240175770) (lf 855787295240175770)) (node (lf 53332287332425) (lf 828747553519894548) (lf 53332287332425) (lf 53332287332425)) (node (lf 140753999134904) (lf 135249997512726) (lf 140753999134904) (lf 140753999134904))))) (node (node (node (node (lf 548871) (lf 17248952545) (lf 114360215797796) (lf 548871)) (node (lf 828746454143238280) (lf 900815593925050414) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 4228243487) (lf 7527046288075924013086) (lf 4228243487) (lf 4228243487)) (node (lf 120960373571738) (lf 1107970730551590934) (lf 120960373571738) (lf 120960373571738))) (node (node (lf 9739988966106397196292) (lf 3359031) (lf 8560172045895129923620) (lf 9739988966106397196292)) (node (lf 11745419399) (lf 13691805772) (lf 11745419399) (lf 11745419399)) (node (lf 48933166964805) (lf 8855301941074556616748) (lf 48933166964805) (lf 48933166964805)) (node (lf 16443580645) (lf 108862053744710) (lf 16443580645) (lf 16443580645))) (node (node (lf 9961376916589078724614) (lf 3260777) (lf 1153049056546455640) (lf 9961376916589078724614)) (node (lf 7583686701) (lf 8855220860888101011472) (lf 7583686701) (lf 7583686701)) (node (lf 130306960629901) (lf 123157382692916) (lf 130306960629901) (lf 130306960629901)) (node (lf 132507057873101) (lf 8560172030501967134728) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 117108525670547) (lf 900803493190197272) (lf 117108525670547) (lf 117108525670547)) (node (lf 9076653868811560468630) (lf 8855301930079440338968) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 48933972254741) (lf 1062934733338279944) (lf 48933972254741) (lf 48933972254741)) (node (lf 16309182643) (lf 9002749776382260445198) (lf 16309182643) (lf 16309182643)))) (node (node (node (lf 1597587) (lf 3227913) (lf 114361557975096) (lf 1597587)) (node (lf 10478164998020038606860) (lf 900827139937992756) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 1153027620231151800) (lf 7527091324072197799966) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 6376054815) (lf 15973179502) (lf 6376054815) (lf 6376054815))) (node (node (lf 13490004101) (lf 3522881) (lf 828753596807315494) (lf 13490004101)) (node (lf 15637717129) (lf 16107724912) (lf 15637717129) (lf 15637717129)) (node (lf 48933703852041) (lf 7822230230848925761582) (lf 48933703852041) (lf 48933703852041)) (node (lf 7449927751) (lf 140747891277912) (lf 7449927751) (lf 7449927751))) (node (node (lf 10671480967) (lf 3228023) (lf 10671480967) (lf 10671480967)) (node (lf 16308936883) (lf 7896107262643771342864) (lf 16308936883) (lf 16308936883)) (node (lf 130855844004038) (lf 7896107289032050409536) (lf 130855844004038) (lf 130855844004038)) (node (lf 1648378493627318318) (lf 9445804897225986129928) (lf 1648378493627318318) (lf 1648378493627318318))) (node (node (lf 7822230220957683957892) (lf 878297595318222876) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 1515703) (lf 7526983236581629083676) (lf 1515703) (lf 1515703)) (node (lf 1098999269653250196) (lf 936833944040112140) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 2023543) (lf 91269397528596) (lf 2023543) (lf 2023543)))) (node (node (node (lf 13221568645) (lf 3424537) (lf 127556637229126) (lf 13221568645)) (node (lf 104464276209814) (lf 1008906383028650038) (lf 104464276209814) (lf 104464276209814)) (node (lf 97926090784102505085681668) (lf 8855355976573503766558) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 843877) (lf 1107975678689460260) (lf 843877) (lf 843877))) (node (node (lf 42333143965709) (lf 3539277) (lf 8707755023276515573828) (lf 42333143965709)) (node (lf 1417261) (lf 6420169578360718196752) (lf 1417261) (lf 1417261)) (node (lf 8560226109437932765320) (lf 7896107279136445759534) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 1908841) (lf 78074452492296) (lf 1908841) (lf 1908841))) (node (node (lf 114908697059469) (lf 774708755769425936) (lf 114908697059469) (lf 114908697059469)) (node (lf 134702322458773) (lf 8264852997332330070040) (lf 134702322458773) (lf 134702322458773)) (node (lf 12396716465226405969936) (lf 131954281152576) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 1974385) (lf 140746884644876) (lf 1974385) (lf 1974385))) (node (node (lf 100615985504407) (lf 1008895937332641822) (lf 100615985504407) (lf 100615985504407)) (node (lf 1007667) (lf 8855220867485170778140) (lf 1007667) (lf 1007667)) (node (lf 135804116066455) (lf 936833944174329870) (lf 135804116066455) (lf 135804116066455)) (node (lf 16577650871) (lf 1098959680724205588) (lf 16577650871) (lf 16577650871)))) (node (node (node (lf 2617434119) (lf 3309861) (lf 16509747288) (lf 2617434119)) (node (lf 11611185285) (lf 12885450816) (lf 11611185285) (lf 11611185285)) (node (lf 8412670170696942895236) (lf 7527082324569524437036) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1925315) (lf 101165472350264) (lf 1925315) (lf 1925315))) (node (node (lf 95118293082253) (lf 3391835) (lf 1062958370959065158) (lf 95118293082253)) (node (lf 3154468903) (lf 86871082516496) (lf 3154468903) (lf 3154468903)) (node (lf 59928551661581) (lf 100067638165556) (lf 59928551661581) (lf 59928551661581)) (node (lf 16175145161) (lf 108860778528776) (lf 16175145161) (lf 16175145161))) (node (node (lf 7748434236364146507923) (lf 1080953530431176720) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 93696104730989123407855638) (lf 7895990173451506008088) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 132505178579089) (lf 131955623329876) (lf 132505178579089) (lf 132505178579089)) (node (lf 141303419363561) (lf 82472901722126) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 1253401) (lf 918828892922937388) (lf 1253401) (lf 1253401)) (node (lf 4094074925) (lf 7822320292945868685340) (lf 4094074925) (lf 4094074925)) (node (lf 12691792317210438565960) (lf 85222083985428) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 17249001711) (lf 8781388851895389683734) (lf 17249001711) (lf 17249001711))))) (node (node (node (node (lf 1138821) (lf 3187075) (lf 130852890460196) (lf 1138821)) (node (lf 101165338640520) (lf 918841538044854318) (lf 101165338640520) (lf 101165338640520)) (node (lf 1581247) (lf 94568603549726) (lf 1581247) (lf 1581247)) (node (lf 6510321693) (lf 11141341222) (lf 6510321693) (lf 6510321693))) (node (node (lf 9740205143287027277830) (lf 3522871) (lf 9445624768634053771300) (lf 9740205143287027277830)) (node (lf 15503515783) (lf 14227767363) (lf 15503515783) (lf 15503515783)) (node (lf 57729796874311) (lf 8855337969871575646252) (lf 57729796874311) (lf 57729796874311)) (node (lf 15906676933) (lf 1098987171132375110) (lf 15906676933) (lf 15906676933))) (node (node (lf 96216999387275) (lf 3195245) (lf 1108016358136594520) (lf 96216999387275)) (node (lf 4362444817) (lf 7084369458605781860368) (lf 4362444817) (lf 4362444817)) (node (lf 8707854109071898132620) (lf 8855301946572114755638) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 132507057823917) (lf 9445624753240890982408) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 117108525703317) (lf 954870333587488792) (lf 117108525703317) (lf 117108525703317)) (node (lf 35737953558553) (lf 8265042148516679974936) (lf 35737953558553) (lf 35737953558553)) (node (lf 102762089264516544363790356) (lf 1152996279987691528) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 1675403390463279156) (lf 8707745986390446866446) (lf 1675403390463279156) (lf 1675403390463279156)))) (node (node (node (lf 1409359877) (lf 3178765) (lf 135252279214136) (lf 1409359877)) (node (lf 846763051944411276) (lf 1080962877555081268) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 140750441906360) (lf 100066161770526) (lf 140750441906360) (lf 140750441906360)) (node (lf 106390194929471084095537232) (lf 16509788278) (lf 106390194929471084095537232) (lf 106390194929471084095537232))) (node (node (lf 13490135177) (lf 3227973) (lf 9445624769733565399078) (lf 13490135177)) (node (lf 127554490237064) (lf 6420151563962208682000) (lf 127554490237064) (lf 127554490237064)) (node (lf 114912455614661) (lf 7822239238048180518958) (lf 114912455614661) (lf 114912455614661)) (node (lf 6912794663) (lf 1108013062084804712) (lf 6912794663) (lf 6912794663))) (node (node (lf 1187857) (lf 3342711) (lf 1187857) (lf 1187857)) (node (lf 8929043885775664726162) (lf 8855355968876922372112) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 130855441318030) (lf 7822338327135587500096) (lf 130855441318030) (lf 130855441318030)) (node (lf 16175194343) (lf 639588118806249484) (lf 16175194343) (lf 16175194343))) (node (node (lf 47830836387863) (lf 1080953531236483100) (lf 47830836387863) (lf 47830836387863)) (node (lf 12953526453) (lf 6420241642551826022428) (lf 12953526453) (lf 12953526453)) (node (lf 48934106488855) (lf 1071941932861472780) (lf 48934106488855) (lf 48934106488855)) (node (lf 1684411688424226870) (lf 114359142055956) (lf 1684411688424226870) (lf 1684411688424226870)))) (node (node (node (lf 11074183301) (lf 3440925) (lf 140750776959046) (lf 11074183301)) (node (lf 352291) (lf 12215148598) (lf 352291) (lf 352291)) (node (lf 117111747322053) (lf 8855401012569777553438) (lf 117111747322053) (lf 117111747322053)) (node (lf 942183) (lf 891803996086911014) (lf 942183) (lf 942183))) (node (node (lf 80999653353768227677749252) (lf 3391829) (lf 8707800059272789360708) (lf 80999653353768227677749252)) (node (lf 59926403915789) (lf 7379400270195359711248) (lf 59926403915789) (lf 59926403915789)) (node (lf 7181279307) (lf 112161863598126) (lf 7181279307) (lf 7181279307)) (node (lf 1621353597059760200) (lf 81372987424776) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 936828446616682632) (lf 878297594512916496) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 9002839869819446395028) (lf 6641602569237720039448) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 15101206733) (lf 116561655005256) (lf 15101206733) (lf 15101206733)) (node (lf 7584211049) (lf 9445615748240659480588) (lf 7584211049) (lf 7584211049))) (node (node (lf 118209782161559) (lf 13087522846) (lf 118209782161559) (lf 118209782161559)) (node (lf 1548459) (lf 8855247889082935050268) (lf 1548459) (lf 1548459)) (node (lf 135254360244374) (lf 1071941932995690510) (lf 135254360244374) (lf 135254360244374)) (node (lf 17249001705) (lf 9445831925420820168724) (lf 17249001705) (lf 17249001705)))) (node (node (node (lf 10134560903) (lf 3227943) (lf 135255768875116) (lf 10134560903)) (node (lf 15369281669) (lf 954873085252239432) (lf 15369281669) (lf 15369281669)) (node (lf 12027664485213765386246) (lf 98967589650476) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 8929278100447367282850) (lf 1153022670079524920) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 112710479093893) (lf 3375457) (lf 9445840960107865620550) (lf 112710479093893)) (node (lf 7449468943) (lf 7084324422609508073488) (lf 7449468943) (lf 7449468943)) (node (lf 114912724082885) (lf 8855301945472603127860) (lf 114912724082885) (lf 114912724082885)) (node (lf 1925227) (lf 129751499767816) (lf 1925227) (lf 1925227))) (node (node (lf 46731190509587) (lf 9664225296) (lf 46731190509587) (lf 46731190509587)) (node (lf 101717107859607) (lf 7822230218754297856024) (lf 101717107859607) (lf 101717107859607)) (node (lf 8855446076609772716176) (lf 698134917183275016) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 141303419347153) (lf 91268994875406) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 31337759301641) (lf 1080958476085461027) (lf 31337759301641) (lf 31337759301641)) (node (lf 12953559213) (lf 7896125283639350624284) (lf 12953559213) (lf 12953559213)) (node (lf 778333) (lf 1153006726691160084) (lf 778333) (lf 778333)) (node (lf 17181884606) (lf 9445624760937472376854) (lf 17181884606) (lf 17181884606))))) (node (node (node (node (lf 1138823) (lf 3260675) (lf 107763280150566) (lf 1138823)) (node (lf 221203) (lf 1080971124630487086) (lf 221203) (lf 221203)) (node (lf 12819226783) (lf 7895990176750040891422) (lf 12819226783) (lf 12819226783)) (node (lf 15101305037) (lf 13288562758) (lf 15101305037) (lf 15101305037))) (node (node (lf 110510650499207) (lf 3359035) (lf 1098968476817227812) (lf 110510650499207)) (node (lf 12416508069) (lf 14362632278) (lf 12416508069) (lf 12416508069)) (node (lf 57729259986953) (lf 112161729380396) (lf 57729259986953) (lf 57729259986953)) (node (lf 15369543845) (lf 1044949473161969744) (lf 15369543845) (lf 15369543845))) (node (node (lf 9731956871) (lf 3244399) (lf 9003074085033454960744) (lf 9731956871)) (node (lf 1369155862459154448) (lf 8855256889685120040976) (lf 1369155862459154448) (lf 1369155862459154448)) (node (lf 16040730827) (lf 8855392018564662329398) (lf 16040730827) (lf 16040730827)) (node (lf 1080994218402152620) (lf 9445669789237164769288) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 99516339626117) (lf 1080971123154092056) (lf 99516339626117) (lf 99516339626117)) (node (lf 1405158271937314840) (lf 116558433779736) (lf 1405158271937314840) (lf 1405158271937314840)) (node (lf 134705007206597) (lf 698139315498287116) (lf 134705007206597) (lf 134705007206597)) (node (lf 1675403389523623988) (lf 1152999578523074574) (lf 1675403389523623988) (lf 1675403389523623988)))) (node (node (node (lf 2483134469) (lf 3162383) (lf 13154058308) (lf 2483134469)) (node (lf 8117414155484147122316) (lf 13087703092) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 614467) (lf 7896071241543333707806) (lf 614467) (lf 614467)) (node (lf 12987084341976450662480) (lf 828752501791981604) (lf 12987084341976450662480) (lf 12987084341976450662480))) (node (node (lf 9597722763) (lf 3211591) (lf 1107976775717814310) (lf 9597722763)) (node (lf 3154485291) (lf 7379382255796850196496) (lf 3154485291) (lf 3154485291)) (node (lf 114912455614601) (lf 7527136368864564609070) (lf 114912455614601) (lf 114912455614601)) (node (lf 15638257831) (lf 1099009161364930670) (lf 15638257831) (lf 15638257831))) (node (node (lf 1140973577) (lf 3416479) (lf 1140973577) (lf 1140973577)) (node (lf 64325255864341) (lf 117657408552976) (lf 64325255864341) (lf 64325255864341)) (node (lf 44535388905489) (lf 7896161332227578953792) (lf 44535388905489) (lf 44535388905489)) (node (lf 16175194287) (lf 8707529812508821061644) (lf 16175194287) (lf 16175194287))) (node (node (lf 47832446984211) (lf 878297595452440606) (lf 47832446984211) (lf 47832446984211)) (node (lf 12953526425) (lf 7379472334386467536924) (lf 12953526425) (lf 12953526425)) (node (lf 103367511432038939215151174) (lf 698139315632504846) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 2023655) (lf 130851816718356) (lf 2023655) (lf 2023655)))) (node (node (node (lf 1105927) (lf 3408159) (lf 130855843250256) (lf 1105927)) (node (lf 1466531) (lf 900827140743299136) (lf 1466531) (lf 1466531)) (node (lf 117111478853765) (lf 7084333445201925619756) (lf 117111478853765) (lf 117111478853765)) (node (lf 1892581) (lf 1062940781927301158) (lf 1892581) (lf 1892581))) (node (node (lf 95117487743115) (lf 3424599) (lf 1071964470836396100) (lf 95117487743115)) (node (lf 130304812884109) (lf 85771570872336) (lf 130304812884109) (lf 130304812884109)) (node (lf 13758980235) (lf 8855401021365870575662) (lf 13758980235) (lf 13758980235)) (node (lf 132506789404873) (lf 82472499068936) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 114358941221000) (lf 864780748316999696) (lf 114358941221000) (lf 114358941221000)) (node (lf 31339772796967) (lf 7527046284777389129752) (lf 31339772796967) (lf 31339772796967)) (node (lf 16174948553) (lf 8855392030659290234956) (lf 16174948553) (lf 16174948553)) (node (lf 8657969261) (lf 1062926485121859596) (lf 8657969261) (lf 8657969261))) (node (node (lf 118209782210711) (lf 810742494416699427) (lf 118209782210711) (lf 118209782210711)) (node (lf 1564827) (lf 100066027552796) (lf 1564827) (lf 1564827)) (node (lf 48934106603545) (lf 698140415546802196) (lf 48934106603545) (lf 48934106603545)) (node (lf 17248985273) (lf 108861718052886) (lf 17248985273) (lf 17248985273)))) (node (node (node (lf 11208351879) (lf 3162411) (lf 135256305746036) (lf 11208351879)) (node (lf 8412526040113556504708) (lf 13423370312) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 15503794375) (lf 7896026213243641315372) (lf 15503794375) (lf 15503794375)) (node (lf 7047258181) (lf 1044942876092203076) (lf 7047258181) (lf 7047258181))) (node (node (lf 7526974222789667537028) (lf 3490145) (lf 1107999865461997648) (lf 7526974222789667537028)) (node (lf 131403384938639) (lf 8855211853688846254096) (lf 131403384938639) (lf 131403384938639)) (node (lf 130306155323589) (lf 8855337974269622157364) (lf 130306155323589) (lf 130306155323589)) (node (lf 16040943819) (lf 8707601867903835865096) (lf 16040943819) (lf 16040943819))) (node (node (lf 29139004465157) (lf 774708756306296856) (lf 29139004465157) (lf 29139004465157)) (node (lf 135801968418967) (lf 7084369463003828371480) (lf 135801968418967) (lf 135801968418967)) (node (lf 16309199059) (lf 738675560167014408) (lf 16309199059) (lf 16309199059)) (node (lf 1153054011731804368) (lf 130851414065166) (lf 1153054011731804368) (lf 1153054011731804368))) (node (node (lf 48929945329673) (lf 11543273516) (lf 48929945329673) (lf 48929945329673)) (node (lf 12684992669) (lf 116558702215196) (lf 12684992669) (lf 12684992669)) (node (lf 680011) (lf 828747553654112278) (lf 680011) (lf 680011)) (node (lf 70926084087873) (lf 1153003976569585686) (lf 70926084087873) (lf 70926084087873)))))) (node (node (node (node (node (lf 155653) (lf 17248952545) (lf 101166076067876) (lf 155653)) (node (lf 84122774184073) (lf 864786796906020910) (lf 84122774184073) (lf 84122774184073)) (node (lf 4362592287) (lf 6420241643651337650206) (lf 4362592287) (lf 4362592287)) (node (lf 1728715) (lf 1044920335768289302) (lf 1728715) (lf 1728715))) (node (node (lf 7305658333200028598407) (lf 3309873) (lf 8560036937906308562980) (lf 7305658333200028598407)) (node (lf 10847144912192639614982) (lf 1080976073842098252) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 8486466154191170060422) (lf 7822284272944942678060) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7852564517) (lf 1107993268728021060) (lf 7852564517) (lf 7852564517))) (node (node (lf 1171471) (lf 3178857) (lf 8781713142954398154832) (lf 1171471)) (node (lf 1071961176664227982) (lf 7527055287578597376016) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 130306960629957) (lf 116560312827956) (lf 130306960629957) (lf 130306960629957)) (node (lf 13429734148749317144620) (lf 9445561702846107680776) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 99516071190675) (lf 878301993096364056) (lf 99516071190675) (lf 99516071190675)) (node (lf 9076653869361651925142) (lf 7822284261949826400280) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 8929188018558074372242) (lf 936833943771676680) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 16443662547) (lf 7305649321597894688782) (lf 16443662547) (lf 16443662547)))) (node (node (node (lf 1335435) (lf 3383707) (lf 140748629475366) (lf 1335435)) (node (lf 1286173) (lf 864790095440904244) (lf 1286173) (lf 1286173)) (node (lf 8657575993) (lf 8855247890182446678046) (lf 8657575993) (lf 8657575993)) (node (lf 1008927826794610844) (lf 1007704) (lf 1008927826794610844) (lf 1008927826794610844))) (node (node (lf 9731907717) (lf 3408193) (lf 9003056033251550101540) (lf 9731907717)) (node (lf 15637733513) (lf 15033983072) (lf 15637733513) (lf 15637733513)) (node (lf 48933166948361) (lf 117659287601196) (lf 48933166948361) (lf 48933166948361)) (node (lf 7047274567) (lf 1153035864219058256) (lf 7047274567) (lf 7047274567))) (node (node (lf 10671480971) (lf 3195253) (lf 10671480971) (lf 10671480971)) (node (lf 3691405331) (lf 8855301925681393827856) (lf 3691405331) (lf 3691405331)) (node (lf 13624729743) (lf 131953610063926) (lf 13624729743) (lf 13624729743)) (node (lf 1957999) (lf 9445777875628221857800) (lf 1957999) (lf 1957999))) (node (node (lf 7822122132367603810436) (lf 774708756574732316) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 12953526455) (lf 6346391615862070296604) (lf 12953526455) (lf 12953526455)) (node (lf 1098999269653364884) (lf 828747552983023628) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 16443416757) (lf 675621313871790100) (lf 16443416757) (lf 16443416757)))) (node (node (node (lf 9463472261) (lf 3162391) (lf 140750642741316) (lf 9463472261)) (node (lf 10551960982613777399822) (lf 900819985864613942) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 1728707) (lf 109961766567966) (lf 1728707) (lf 1728707)) (node (lf 17181712604) (lf 1062939682415673380) (lf 17181712604) (lf 17181712604))) (node (node (lf 24740957888523) (lf 3457353) (lf 936849883469054008) (lf 24740957888523)) (node (lf 11745452171) (lf 83572547584016) (lf 11745452171) (lf 11745452171)) (node (lf 128107132035209) (lf 105564793733166) (lf 128107132035209) (lf 128107132035209)) (node (lf 16577781927) (lf 630578720528236552) (lf 16577781927) (lf 16577781927))) (node (node (lf 5435957261) (lf 878285499884830736) (lf 5435957261) (lf 5435957261)) (node (lf 101716973625493) (lf 7526974227183351070744) (lf 101716973625493) (lf 101716973625493)) (node (lf 53331750363153) (lf 8855401031261475225664) (lf 53331750363153) (lf 53331750363153)) (node (lf 1958119) (lf 9395961868) (lf 1958119) (lf 1958119))) (node (node (lf 100615582834835) (lf 878307491057238046) (lf 100615582834835) (lf 100615582834835)) (node (lf 1007677) (lf 94568469331996) (lf 1007677) (lf 1007677)) (node (lf 103367511432038389123694614) (lf 828747553117241358) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 16577650871) (lf 9445624759837960749076) (lf 16577650871) (lf 16577650871)))) (node (node (node (lf 1543626759) (lf 3195173) (lf 15838576728) (lf 1543626759)) (node (lf 10773348927598900822020) (lf 1080969474624847936) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 8412670172896167502018) (lf 95669054717996) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1990887) (lf 882806692436803640) (lf 1990887) (lf 1990887))) (node (node (lf 86321394720901) (lf 3277145) (lf 9445831951809099235396) (lf 86321394720901)) (node (lf 8707709974640019669132) (lf 7526983229984559317008) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 59928820162629) (lf 7896026217641687826484) (lf 59928820162629) (lf 59928820162629)) (node (lf 16175145189) (lf 90169080578056) (lf 16175145189) (lf 16175145189))) (node (node (lf 12013723795) (lf 918841536031588368) (lf 12013723795) (lf 12013723795)) (node (lf 65424633159703) (lf 7084333434206809341976) (lf 65424633159703) (lf 65424633159703)) (node (lf 123709085556937) (lf 131955086458956) (lf 123709085556937) (lf 123709085556937)) (node (lf 132507192107241) (lf 9445831921022773657612) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 7896026202252887867526) (lf 878307491996762156) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 4362575925) (lf 8855301932278463594524) (lf 4362575925) (lf 4362575925)) (node (lf 53332287332377) (lf 882790749048438804) (lf 53332287332377) (lf 53332287332377)) (node (lf 135256306679992) (lf 140747555733526) (lf 135256306679992) (lf 135256306679992))))) (node (node (node (node (lf 155659) (lf 17248952513) (lf 11006574628) (lf 155659)) (node (lf 84122707067016) (lf 900815587818102830) (lf 84122707067016) (lf 84122707067016)) (node (lf 12953575607) (lf 7822194193255813709854) (lf 12953575607) (lf 12953575607)) (node (lf 1810525) (lf 1153006726825377814) (lf 1810525) (lf 1810525))) (node (node (lf 79791760533807327459983364) (lf 3408183) (lf 9445615761434799013924) (lf 79791760533807327459983364)) (node (lf 15503581351) (lf 963886881576763476) (lf 15503581351) (lf 15503581351)) (node (lf 57729259987013) (lf 105564659515436) (lf 57729259987013) (lf 57729259987013)) (node (lf 15638241477) (lf 1044943975603830854) (lf 15638241477) (lf 15638241477))) (node (node (lf 9961448974183116652550) (lf 3309929) (lf 1071986461069115480) (lf 9961448974183116652550)) (node (lf 4362461201) (lf 95667175669776) (lf 4362461201) (lf 4362461201)) (node (lf 8707854109071898132676) (lf 131953475846196) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 132507057873069) (lf 8707745983091911983112) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 117110136283283) (lf 900827138058944536) (lf 117110136283283) (lf 117110136283283)) (node (lf 1515577) (lf 105563317338136) (lf 1515577) (lf 1515577)) (node (lf 64327403610133) (lf 1071941932593037320) (lf 64327403610133) (lf 64327403610133)) (node (lf 1108019665060905138) (lf 9076536752677232869390) (lf 1108019665060905138) (lf 1108019665060905138)))) (node (node (node (lf 7158066364012550996100) (lf 3260681) (lf 12348751928) (lf 7158066364012550996100)) (node (lf 103914386137229) (lf 954862087988478004) (lf 103914386137229) (lf 103914386137229)) (node (lf 1153027620231151800) (lf 7822239229252087496734) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1843297) (lf 16375832692) (lf 1843297) (lf 1843297))) (node (node (lf 10268844169) (lf 3547567) (lf 882796792335859750) (lf 10268844169)) (node (lf 15637880969) (lf 5756068777307456864272) (lf 15637880969) (lf 15637880969)) (node (lf 57729796874249) (lf 98967723868206) (lf 57729796874249) (lf 57729796874249)) (node (lf 7449927719) (lf 1062977065811017832) (lf 7449927719) (lf 7449927719))) (node (node (lf 11745222791) (lf 3252619) (lf 11745222791) (lf 11745222791)) (node (lf 12282388627) (lf 8855337954478412857360) (lf 12282388627) (lf 12282388627)) (node (lf 114362766901390) (lf 8265042170506912530496) (lf 114362766901390) (lf 114362766901390)) (node (lf 16175194347) (lf 9445831918823750402056) (lf 16175194347) (lf 16175194347))) (node (node (lf 7822230220957885309060) (lf 810737553593761820) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 12416639129) (lf 7822131141761518780444) (lf 12416639129) (lf 12416639129)) (node (lf 1761367) (lf 85221547114508) (lf 1761367) (lf 1761367)) (node (lf 65428660084791) (lf 101165002326036) (lf 65428660084791) (lf 65428660084791)))) (node (node (node (lf 10000375941) (lf 3522841) (lf 129755660517446) (lf 10000375941)) (node (lf 104464276209806) (lf 1080963977066709046) (lf 104464276209806) (lf 104464276209806)) (node (lf 97926681079912863791333380) (lf 112160789856286) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 876645) (lf 1153011674963247140) (lf 876645) (lf 876645))) (node (node (lf 42334217707533) (lf 3178833) (lf 9445624786226239815748) (lf 42334217707533)) (node (lf 3020201997) (lf 6641530507245635469328) (lf 3020201997) (lf 3020201997)) (node (lf 1044945627757707400) (lf 8855337970971087274030) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 13282160193960349040712) (lf 639585919782993928) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 114908697059465) (lf 774698305241579536) (lf 114908697059465) (lf 114908697059465)) (node (lf 6936804533563976614036) (lf 8855148807692109463576) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 12396716473473078722576) (lf 8855355999663247949896) (lf 12396716473473078722576) (lf 12396716473473078722576)) (node (lf 62129856946281) (lf 9445471633052583362572) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 118208171548823) (lf 1080971123556745246) (lf 118208171548823) (lf 118208171548823)) (node (lf 94905178124558540946620442) (lf 95667980976156) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 135254360342726) (lf 85221681332238) (lf 135254360342726) (lf 135254360342726)) (node (lf 17249001717) (lf 1153002877057957908) (lf 17249001717) (lf 17249001717)))) (node (node (node (lf 4764917767) (lf 3326245) (lf 17180917848) (lf 4764917767)) (node (lf 15369347237) (lf 13087801408) (lf 15369347237) (lf 15369347237)) (node (lf 8412670172895966150788) (lf 7822230229749414133804) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1925283) (lf 101163324866616) (lf 1925283) (lf 1925283))) (node (node (lf 112710479126669) (lf 3440987) (lf 1153030364848652358) (lf 112710479126669)) (node (lf 3154468879) (lf 6420241635954756255760) (lf 3154468879) (lf 3154468879)) (node (lf 100344827939109294114947140) (lf 7379562419573154644020) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 1974505) (lf 114358336749576) (lf 1974505) (lf 1974505))) (node (node (lf 1220629) (lf 1080971122617221136) (lf 1220629) (lf 1220629)) (node (lf 93696104703966975552176150) (lf 95667712540696) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 123709085524113) (lf 123159664394326) (lf 123709085524113) (lf 123709085524113)) (node (lf 132507192074449) (lf 6051207674188580175886) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 13745439023113) (lf 918841537910636588) (lf 13745439023113) (lf 13745439023113)) (node (lf 4094074909) (lf 8855337961075482624028) (lf 4094074909) (lf 4094074909)) (node (lf 12691792317210438565912) (lf 1044920335634071572) (lf 12691792317210438565912) (lf 12691792317210438565912)) (node (lf 17248936127) (lf 9445471638550141501462) (lf 17248936127) (lf 17248936127))))) (node (node (node (node (lf 1204357) (lf 3195139) (lf 134151425392676) (lf 1204357)) (node (lf 101165338624136) (lf 963877534318641198) (lf 101165338624136) (lf 101165338624136)) (node (lf 12819292335) (lf 6715398556030482104350) (lf 12819292335) (lf 12819292335)) (node (lf 6241820701) (lf 12349300792) (lf 6241820701) (lf 6241820701))) (node (node (lf 9740205143287027277828) (lf 3178809) (lf 1044925280483475492) (lf 9740205143287027277828)) (node (lf 100617059360903) (lf 14228676692) (lf 100617059360903) (lf 100617059360903)) (node (lf 44535120453641) (lf 109962706092076) (lf 44535120453641) (lf 44535120453641)) (node (lf 15906676901) (lf 1107994370387132486) (lf 15906676901) (lf 15906676901))) (node (node (lf 9731956875) (lf 3244397) (lf 1153052355081388120) (lf 9731956875)) (node (lf 7583834157) (lf 7379517363785671557136) (lf 7583834157) (lf 7583834157)) (node (lf 8707854107422429315212) (lf 105565330604086) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 132507057627309) (lf 936823495189987336) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 99516071190661) (lf 963877532842246168) (lf 99516071190661) (lf 99516071190661)) (node (lf 35737953542169) (lf 109961363914776) (lf 35737953542169) (lf 35737953542169)) (node (lf 102762974726248130400632852) (lf 1153006725885853704) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 1675403390463148084) (lf 9445615749340171108366) (lf 1675403390463148084) (lf 1675403390463148084)))) (node (node (node (lf 2483101701) (lf 3195149) (lf 140749837434936) (lf 2483101701)) (node (lf 990878240020267148) (lf 1080971125033140276) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 1597507) (lf 7379562407478526738462) (lf 1597507) (lf 1597507)) (node (lf 12986944728738600517712) (lf 17181139072) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 7379382255801213173892) (lf 3293509) (lf 9445669805729839185958) (lf 7379382255801213173892)) (node (lf 1044936279761125512) (lf 6641512492847125954576) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 128106595147973) (lf 8855256906177794457646) (lf 128106595147973) (lf 128106595147973)) (node (lf 16040927463) (lf 1153049058358591592) (lf 16040927463) (lf 16040927463))) (node (node (lf 9346855575561) (lf 3449251) (lf 9346855575561) (lf 9346855575561)) (node (lf 1482805) (lf 112159850332176) (lf 1482805) (lf 1482805)) (node (lf 1712209) (lf 7896125303430559924288) (lf 1712209) (lf 1712209)) (node (lf 16175194343) (lf 9445372553860781031436) (lf 16175194343) (lf 16175194343))) (node (node (lf 47832447000599) (lf 10940022812) (lf 47832447000599) (lf 47832447000599)) (node (lf 12416622745) (lf 6641602571436743295004) (lf 12416622745) (lf 12416622745)) (node (lf 65426915254295) (lf 1098963530625744908) (lf 65426915254295) (lf 65426915254295)) (node (lf 2023667) (lf 9932832788) (lf 2023667) (lf 2023667)))) (node (node (node (lf 13221666949) (lf 3473693) (lf 13959364688) (lf 13221666949)) (node (lf 1351843) (lf 12214362166) (lf 1351843) (lf 1351843)) (node (lf 125907840344261) (lf 117658348077086) (lf 125907840344261) (lf 125907840344261)) (node (lf 843843) (lf 936839992360697894) (lf 843843) (lf 843843))) (node (node (lf 81000833945388945089052676) (lf 3424597) (lf 9445669822222513602628) (lf 81000833945388945089052676)) (node (lf 103915460010125) (lf 7526974222785304559632) (lf 103915460010125) (lf 103915460010125)) (node (lf 5167996939) (lf 7896161322331974303790) (lf 5167996939) (lf 5167996939)) (node (lf 1621357445551800392) (lf 666607517547266056) (lf 1621357445551800392) (lf 1621357445551800392))) (node (node (lf 936828446616682632) (lf 810737552788455440) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 9002857884217955877012) (lf 6715389545532692463640) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 16174948557) (lf 117661166649416) (lf 16174948557) (lf 16174948557)) (node (lf 8657969263) (lf 9445624755439914237964) (lf 8657969263) (lf 8657969263))) (node (node (lf 118208171532435) (lf 783720896249823267) (lf 118208171532435) (lf 118208171532435)) (node (lf 1548443) (lf 98966515908636) (lf 1548443) (lf 1548443)) (node (lf 1108003719927611542) (lf 1098963530759962638) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 17249001657) (lf 90170020102166) (lf 17249001657) (lf 17249001657)))) (node (node (node (lf 11208302727) (lf 3260711) (lf 140753327095916) (lf 11208302727)) (node (lf 99517413499013) (lf 963880284506996808) (lf 99517413499013) (lf 99517413499013)) (node (lf 12027736542807803314182) (lf 7084369473998944649260) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 1876069) (lf 891820488761327684) (lf 1876069) (lf 1876069))) (node (node (lf 112711552835717) (lf 3408225) (lf 1044949469739286608) (lf 112711552835717)) (node (lf 25841409253391) (lf 7379472327789397770256) (lf 25841409253391) (lf 25841409253391)) (node (lf 130305886871749) (lf 105565196386356) (lf 130305886871749) (lf 130305886871749)) (node (lf 7449976939) (lf 134149546344456) (lf 7449976939) (lf 7449976939))) (node (node (lf 29139004497941) (lf 13087408144) (lf 29139004497941) (lf 29139004497941)) (node (lf 135802102669479) (lf 8264952076524132401176) (lf 135802102669479) (lf 135802102669479)) (node (lf 1728595) (lf 698136016694919176) (lf 1728595) (lf 1728595)) (node (lf 9445818464107210014928) (lf 108861181181966) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 48929945346057) (lf 1080958479508570156) (lf 48929945346057) (lf 48929945346057)) (node (lf 12953559197) (lf 8855355975473992138780) (lf 12953559197) (lf 12953559197)) (node (lf 761939) (lf 10403102742) (lf 761939) (lf 761939)) (node (lf 17181819070) (lf 9445669796933746163734) (lf 17181819070) (lf 17181819070))))) (node (node (node (node (lf 1204359) (lf 3285391) (lf 114360350015526) (lf 1204359)) (node (lf 1286299) (lf 11677319203) (lf 1286299) (lf 1286299)) (node (lf 1564847) (lf 8855220868584682405918) (lf 1564847) (lf 1564847)) (node (lf 15101304989) (lf 13959299099) (lf 15101304989) (lf 15101304989))) (node (node (lf 10268778631) (lf 3391803) (lf 1107975676206186532) (lf 10268778631)) (node (lf 11208532105) (lf 14362001475) (lf 11208532105) (lf 11208532105)) (node (lf 48933703852101) (lf 7896161321232462676012) (lf 48933703852101) (lf 48933703852101)) (node (lf 9003074085041038983332) (lf 1062963871671484496) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 96217938927759) (lf 3285391) (lf 9445831971600308535400) (lf 96217938927759)) (node (lf 1369155863667130384) (lf 100065222246416) (lf 1369155863667130384) (lf 1369155863667130384)) (node (lf 16040730823) (lf 116560447045686) (lf 16040730823) (lf 16040730823)) (node (lf 8855504637150434525356) (lf 1044909887320686600) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 117108525670533) (lf 10939990040) (lf 117108525670533) (lf 117108525670533)) (node (lf 106115288719541) (lf 8265105198911463276568) (lf 106115288719541) (lf 106115288719541)) (node (lf 121510330671253) (lf 698140415009931276) (lf 121510330671253) (lf 121510330671253)) (node (lf 16443662549) (lf 8707908115977032499214) (lf 16443662549) (lf 16443662549)))) (node (node (node (lf 4630618117) (lf 3244303) (lf 127556503011396) (lf 4630618117)) (node (lf 1302559) (lf 864791194952532022) (lf 1302559) (lf 1302559)) (node (lf 680003) (lf 8855301933377975222302) (lf 680003) (lf 680003)) (node (lf 12987084341976316444752) (lf 882795697320525860) (lf 12987084341976316444752) (lf 12987084341976316444752))) (node (node (lf 11476787339) (lf 3227975) (lf 1153012772662607910) (lf 11476787339)) (node (lf 90068884478223274941366282) (lf 7526956208386795044880) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 128106595147913) (lf 7822284274044454305838) (lf 128106595147913) (lf 128106595147913)) (node (lf 16577847527) (lf 1108016360619688046) (lf 16577847527) (lf 16577847527))) (node (node (lf 44531361898505) (lf 3383707) (lf 44531361898505) (lf 44531361898505)) (node (lf 64324987297813) (lf 123154966773776) (lf 64324987297813) (lf 64324987297813)) (node (lf 62128917192781) (lf 8265096213702441074752) (lf 62128917192781) (lf 62128917192781)) (node (lf 16175194287) (lf 9445399575458545303564) (lf 16175194287) (lf 16175194287))) (node (node (lf 47830836371463) (lf 878300893987373086) (lf 47830836371463) (lf 47830836371463)) (node (lf 1581241) (lf 7527046286976412385308) (lf 1581241) (lf 1581241)) (node (lf 103366625961301253300994070) (lf 698140415144149006) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 2023639) (lf 134150351650836) (lf 2023639) (lf 2023639)))) (node (node (node (lf 1006706695) (lf 3440927) (lf 134154378182736) (lf 1006706695)) (node (lf 1351717) (lf 954870336271843392) (lf 1351717) (lf 1351717)) (node (lf 125907571875973) (lf 7379481350381815316524) (lf 125907571875973) (lf 125907571875973)) (node (lf 1925349) (lf 1071947981182058534) (lf 1925349) (lf 1925349))) (node (node (lf 112709673787531) (lf 3473751) (lf 1098986069003272260) (lf 112709673787531)) (node (lf 846771849111306380) (lf 6420178585559972954128) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 1925323) (lf 117659421818926) (lf 1925323) (lf 1925323)) (node (lf 16175145191) (lf 6789077433839769534472) (lf 16175145191) (lf 16175145191))) (node (node (lf 1543675923) (lf 878307490117713936) (lf 1543675923) (lf 1543675923)) (node (lf 34638441930791) (lf 8855211858086892765208) (lf 34638441930791) (lf 34638441930791)) (node (lf 14027399313) (lf 116561923440716) (lf 14027399313) (lf 14027399313)) (node (lf 7584194641) (lf 1152998479011446796) (lf 7584194641) (lf 7584194641))) (node (node (lf 118209782145159) (lf 810742501865848876) (lf 118209782145159) (lf 118209782145159)) (node (lf 1466539) (lf 7379562406379015110684) (lf 1466539) (lf 1466539)) (node (lf 53332287348809) (lf 10403086356) (lf 53332287348809) (lf 53332287348809)) (node (lf 16443580601) (lf 114359276273686) (lf 16443580601) (lf 16443580601)))) (node (node (node (lf 13355835527) (lf 3309867) (lf 140753863966836) (lf 13355835527)) (node (lf 1368103) (lf 954875276826345539) (lf 1368103) (lf 1368103)) (node (lf 13490512007) (lf 8855256905078282829868) (lf 13490512007) (lf 13490512007)) (node (lf 7047258149) (lf 1062957274601717828) (lf 7047258149) (lf 7047258149))) (node (node (lf 7527046280383705464964) (lf 3514795) (lf 1153035862406791248) (lf 7527046280383705464964)) (node (lf 855780147877691534) (lf 94567664025616) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 114912724033677) (lf 109963242962996) (lf 114912724033677) (lf 114912724033677)) (node (lf 16040943787) (lf 9445471630853560107016) (lf 16040943787) (lf 16040943787))) (node (node (lf 46731190509573) (lf 878297595049787416) (lf 46731190509573) (lf 46731190509573)) (node (lf 105015642742935) (lf 8264961083723387158552) (lf 105015642742935) (lf 105015642742935)) (node (lf 14295916691) (lf 747682759421771784) (lf 14295916691) (lf 14295916691)) (node (lf 1153054011597586640) (lf 135249460641806) (lf 1153054011597586640) (lf 1153054011597586640))) (node (node (lf 48932092846101) (lf 13087637548) (lf 48932092846101) (lf 48932092846101)) (node (lf 864795044384964764) (lf 8855401011470265925660) (lf 864795044384964764) (lf 864795044384964764)) (node (lf 104576584825608356753915930) (lf 882790749182656534) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 211114890494048) (lf 8707908120375079010326) (lf 211114890494048) (lf 211114890494048)))))) (node (node (node (node (node (lf 90119) (lf 17248952513) (lf 107763145932836) (lf 90119)) (node (lf 101715094462613) (lf 878307492130979886) (lf 101715094462613) (lf 101715094462613)) (node (lf 4228309039) (lf 6641602572536254922782) (lf 4228309039) (lf 4228309039)) (node (lf 1728667) (lf 1071941933532561430) (lf 1728667) (lf 1728667))) (node (node (lf 1122313) (lf 3391797) (lf 828752497295687716) (lf 1122313)) (node (lf 88859811120685952352403462) (lf 13691543628) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1646665) (lf 7896071249239915102252) (lf 1646665) (lf 1646665)) (node (lf 6778560549) (lf 1153029267149291588) (lf 6778560549) (lf 6778560549))) (node (node (lf 25840603766799) (lf 3211625) (lf 9445831958406169002064) (lf 25840603766799)) (node (lf 4362461229) (lf 7822203192758487072784) (lf 4362461229) (lf 4362461229)) (node (lf 121509793800333) (lf 8855401024664405458996) (lf 121509793800333) (lf 121509793800333)) (node (lf 110016382146554406048989228) (lf 7674728314962298044424) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 117108257235091) (lf 864780748853870616) (lf 117108257235091) (lf 117108257235091)) (node (lf 9076626847213796245654) (lf 7896071238244798824472) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1744981) (lf 85221278679048) (lf 1744981) (lf 1744981)) (node (lf 16577880275) (lf 738668410120208398) (lf 16577880275) (lf 16577880275)))) (node (node (node (lf 1597579) (lf 3178761) (lf 107764488110136) (lf 1597579)) (node (lf 10478164980977407000588) (lf 878307492533633076) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 11806492703664705601592) (lf 98966650126366) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 6510338135) (lf 15570526312) (lf 6510338135) (lf 6510338135))) (node (node (lf 10268778629) (lf 3440961) (lf 9076843009546522525732) (lf 10268778629)) (node (lf 12416491657) (lf 16107462768) (lf 12416491657) (lf 12416491657)) (node (lf 57729259970569) (lf 123156845821996) (lf 57729259970569) (lf 57729259970569)) (node (lf 7047274535) (lf 127553751547992) (lf 7047274535) (lf 7047274535))) (node (node (lf 11745222795) (lf 3277173) (lf 11745222795) (lf 11745222795)) (node (lf 12282405043) (lf 105562780467216) (lf 12282405043) (lf 12282405043)) (node (lf 16040681615) (lf 7527172407557188288576) (lf 16040681615) (lf 16040681615)) (node (lf 1648379043718709350) (lf 9003074032256896827400) (lf 1648379043718709350) (lf 1648379043718709350))) (node (node (lf 7822230220957885309074) (lf 878296495806578716) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 12953526455) (lf 7084261378811794538524) (lf 12953526455) (lf 12953526455)) (node (lf 1098995421161226388) (lf 882790748511567884) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 134705544077493) (lf 9445408587055846572052) (lf 134705544077493) (lf 134705544077493)))) (node (node (node (lf 10000343173) (lf 3326231) (lf 114362497499206) (lf 10000343173)) (node (lf 855771350710796430) (lf 954870335600754742) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 1613893) (lf 7822338308443889827870) (lf 1613893) (lf 1613893)) (node (lf 140752589652176) (lf 1071946881670430756) (lf 140752589652176) (lf 140752589652176))) (node (node (lf 42333143932939) (lf 3391821) (lf 1062950674377670712) (lf 42333143932939)) (node (lf 15772016811) (lf 5829873768000938803216) (lf 15772016811) (lf 15772016811)) (node (lf 1044949476249747652) (lf 7527172397661583638574) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 15503777959) (lf 9076428662987640897544) (lf 15503777959) (lf 15503777959))) (node (node (lf 5435957257) (lf 734172510832263184) (lf 5435957257) (lf 5435957257)) (node (lf 134702591025317) (lf 85772107743256) (lf 134702591025317) (lf 134702591025317)) (node (lf 62127843385361) (lf 117660629778496) (lf 62127843385361) (lf 62127843385361)) (node (lf 16040911023) (lf 129751768203276) (lf 16040911023) (lf 16040911023))) (node (node (lf 118207768879251) (lf 918841536971112478) (lf 118207768879251) (lf 118207768879251)) (node (lf 516147) (lf 7084333436405832597532) (lf 516147) (lf 516147)) (node (lf 135804116164807) (lf 882790748645785614) (lf 135804116164807) (lf 135804116164807)) (node (lf 16577880279) (lf 9445669795834234535956) (lf 16577880279) (lf 16577880279)))) (node (node (node (lf 2617368583) (lf 3227941) (lf 15972810840) (lf 2617368583)) (node (lf 88255274414894044026257412) (lf 1080971125838446656) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 7822338331541218279556) (lf 7084360466799689891884) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1892547) (lf 891813891691561016) (lf 1892547) (lf 1892547))) (node (node (lf 95117487743109) (lf 3293529) (lf 9445840959008353992772) (lf 95117487743109)) (node (lf 1062952877763625100) (lf 7822131135164449013776) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 44535388872717) (lf 8264961099116549947444) (lf 44535388872717) (lf 44535388872717)) (node (lf 15638241481) (lf 101164197019656) (lf 15638241481) (lf 15638241481))) (node (node (lf 14161207443) (lf 954870333050617872) (lf 14161207443) (lf 14161207443)) (node (lf 93694038668630720082395158) (lf 7379481339386699038744) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 132505178579145) (lf 117661971955796) (lf 132505178579145) (lf 132505178579145)) (node (lf 141303419363565) (lf 81373390077966) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 7896026205551489900678) (lf 900814494413422636) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 4362575917) (lf 105563585773596) (lf 4362575917) (lf 4362575917)) (node (lf 48933972287513) (lf 891797948303196180) (lf 48933972287513) (lf 48933972287513)) (node (lf 140753999036600) (lf 6125057705276382412822) (lf 140753999036600) (lf 140753999036600))))) (node (node (node (node (lf 77978150488493595035746308) (lf 17248821441) (lf 127554355527716) (lf 77978150488493595035746308)) (node (lf 101165338640532) (lf 900827139535339566) (lf 101165338640532) (lf 101165338640532)) (node (lf 12953575599) (lf 7895981169550786134046) (lf 12953575599) (lf 12953575599)) (node (lf 6510321749) (lf 1153003976569872406) (lf 6510321749) (lf 6510321749))) (node (node (lf 9740205138888510980100) (lf 3424567) (lf 891802892078989348) (lf 9740205138888510980100)) (node (lf 12282290311) (lf 1080980471888609364) (lf 12282290311) (lf 12282290311)) (node (lf 40136939708425) (lf 7527172396562072010796) (lf 40136939708425) (lf 40136939708425)) (node (lf 15638241445) (lf 1062958374113345606) (lf 15638241445) (lf 15638241445))) (node (node (lf 9961448981879765196806) (lf 3342697) (lf 1099008059235991640) (lf 9961448981879765196806)) (node (lf 7583834159) (lf 7527082309176361648144) (lf 7583834159) (lf 7583834159)) (node (lf 8117504253868195217548) (lf 7527136373262611120182) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 130307900154029) (lf 9445615746041636225032) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 86321931657349) (lf 918841536568459288) (lf 86321931657349) (lf 86321931657349)) (node (lf 35737953558581) (lf 7822320290746845429784) (lf 35737953558581) (lf 35737953558581)) (node (lf 64327135043605) (lf 1098963530357309448) (lf 64327135043605) (lf 64327135043605)) (node (lf 2007157) (lf 9445471634152094990350) (lf 2007157) (lf 2007157)))) (node (node (node (lf 1089541) (lf 3293449) (lf 129754720993336) (lf 1089541)) (node (lf 121506572181645) (lf 963877534721294388) (lf 121506572181645) (lf 121506572181645)) (node (lf 140750441922748) (lf 8264961087021922041886) (lf 140750441922748) (lf 140750441922748)) (node (lf 70925010329681) (lf 16509747227) (lf 70925010329681) (lf 70925010329681))) (node (node (lf 110511187435657) (lf 3178821) (lf 8707745999584586399782) (lf 110511187435657)) (node (lf 101166211170440) (lf 5829855753602429288464) (lf 101166211170440) (lf 101166211170440)) (node (lf 57730333745161) (lf 7084369475098456277038) (lf 57730333745161) (lf 57730333745161)) (node (lf 7986798663) (lf 1071984265065775208) (lf 7986798663) (lf 7986798663))) (node (node (lf 11745353871) (lf 3277175) (lf 11745353871) (lf 11745353871)) (node (lf 16308953267) (lf 109960827043856) (lf 16308953267) (lf 16308953267)) (node (lf 130855844003982) (lf 8855337980866691924032) (lf 130855844003982) (lf 130855844003982)) (node (lf 16175194347) (lf 9445840926023005159432) (lf 16175194347) (lf 16175194347))) (node (node (lf 1237015) (lf 878301993364799516) (lf 1237015) (lf 1237015)) (node (lf 12953526453) (lf 8855148809891132719132) (lf 12953526453) (lf 12953526453)) (node (lf 48934106587207) (lf 1044920335097200652) (lf 48934106587207) (lf 48934106587207)) (node (lf 1684411689229533238) (lf 107762072190996) (lf 1684411689229533238) (lf 1684411689229533238)))) (node (node (node (lf 11074117765) (lf 3375389) (lf 134153707094086) (lf 11074117765)) (node (lf 303139) (lf 1080963973643788342) (lf 303139) (lf 303139)) (node (lf 97926681115941660810297348) (lf 116558836432926) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 942181) (lf 828753601303609382) (lf 942181) (lf 942181))) (node (node (lf 42333143932933) (lf 3244369) (lf 936856480538820676) (lf 42333143932933)) (node (lf 7315234853) (lf 6715317483540607893520) (lf 7315234853) (lf 7315234853)) (node (lf 1044949476249747592) (lf 109962840309806) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 1621357445551800420) (lf 9445372551661757775880) (lf 1621357445551800420) (lf 1621357445551800420))) (node (node (lf 114908697043081) (lf 878296495001272336) (lf 114908697043081) (lf 114908697043081)) (node (lf 9002857885867424759972) (lf 86871619387416) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 101553901350691461164236816) (lf 112163608428616) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 7584211053) (lf 9445480640251838119948) (lf 7584211053) (lf 7584211053))) (node (node (lf 100615582834823) (lf 10940039198) (lf 100615582834823) (lf 100615582834823)) (node (lf 1564861) (lf 7379508363183486566428) (lf 1564861) (lf 1564861)) (node (lf 118211594469526) (lf 1044920335231418382) (lf 118211594469526) (lf 118211594469526)) (node (lf 16577896681) (lf 8707908119275567382548) (lf 16577896681) (lf 16577896681)))) (node (node (node (lf 4765048839) (lf 3162407) (lf 135255500439656) (lf 4765048839)) (node (lf 12148056197) (lf 918844280247222307) (lf 12148056197) (lf 12148056197)) (node (lf 1630279) (lf 7896017206044386557996) (lf 1630279) (lf 1630279)) (node (lf 1990851) (lf 1071957876786708536) (lf 1990851) (lf 1990851))) (node (node (lf 112711552868493) (lf 3539291) (lf 9445777909713082318918) (lf 112711552868493)) (node (lf 3154436111) (lf 6641602564839673528336) (lf 3154436111) (lf 3154436111)) (node (lf 100344237589254090412032012) (lf 7527136372163099492404) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 16175145161) (lf 9127526408) (lf 16175145161) (lf 16175145161))) (node (node (lf 15944596496403) (lf 9663963152) (lf 15944596496403) (lf 15944596496403)) (node (lf 93696104730989123407757334) (lf 7084360455804573614104) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 132505178546321) (lf 131955757547606) (lf 132505178546321) (lf 132505178546321)) (node (lf 141303419347177) (lf 9445408583757311688718) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 31337759301653) (lf 954857684640038947) (lf 31337759301653) (lf 31337759301653)) (node (lf 4094009373) (lf 109961632350236) (lf 4094009373) (lf 4094009373)) (node (lf 12691760790363645214744) (lf 1062934734143586324) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 17181884654) (lf 828744800714293270) (lf 17181884654) (lf 17181884654))))) (node (node (node (node (lf 1335429) (lf 3219847) (lf 135250937036836) (lf 1335429)) (node (lf 237595) (lf 1008901984982138926) (lf 237595) (lf 237595)) (node (lf 12819292319) (lf 7084333437505344225310) (lf 12819292319) (lf 12819292319)) (node (lf 6241755165) (lf 13154607172) (lf 6241755165) (lf 6241755165))) (node (node (lf 84122371432583) (lf 3211577) (lf 1062939679261392932) (lf 84122371432583)) (node (lf 127005875364007) (lf 1008923975214694486) (lf 127005875364007) (lf 127005875364007)) (node (lf 57730333745223) (lf 7822338316140471222316) (lf 57730333745223) (lf 57730333745223)) (node (lf 16443547845) (lf 1153030366660919366) (lf 16443547845) (lf 16443547845))) (node (node (lf 87420906365063) (lf 3309933) (lf 1153055653616320600) (lf 87420906365063)) (node (lf 7583670289) (lf 7527091316375616405520) (lf 7583670289) (lf 7583670289)) (node (lf 8707854109071898083468) (lf 109963377180726) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 130307497500845) (lf 8560226073697495678984) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 117108257235077) (lf 1008895936929988632) (lf 117108257235077) (lf 117108257235077)) (node (lf 1405154423445291032) (lf 8855355973274968883224) (lf 1405154423445291032) (lf 1405154423445291032)) (node (lf 134704470319301) (lf 1152996279988477960) (lf 134704470319301) (lf 134704470319301)) (node (lf 13724904574675183108148) (lf 1062927584633487374) (lf 13724904574675183108148) (lf 13724904574675183108148)))) (node (node (node (lf 4630585349) (lf 3244301) (lf 108864805060676) (lf 4630585349)) (node (lf 990895282651873428) (lf 12080930868) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 565315) (lf 7527136360068471586846) (lf 565315) (lf 565315)) (node (lf 12987084341976450695256) (lf 17180917883) (lf 12987084341976450695256) (lf 12987084341976450695256))) (node (node (lf 1138699) (lf 3342661) (lf 1062940778773020710) (lf 1138699)) (node (lf 127555698213000) (lf 6715299469142098378768) (lf 127555698213000) (lf 127555698213000)) (node (lf 110514274869385) (lf 100067235512366) (lf 110514274869385) (lf 110514274869385)) (node (lf 16577798375) (lf 1071986464089030764) (lf 16577798375) (lf 16577798375))) (node (node (lf 1140973581) (lf 3187075) (lf 1140973581) (lf 1140973581)) (node (lf 31339638464533) (lf 8855391997673941401616) (lf 31339638464533) (lf 31339638464533)) (node (lf 53331750395977) (lf 8855355995265201438784) (lf 53331750395977) (lf 53331750395977)) (node (lf 132507192058031) (lf 81373255860236) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 30238650327059) (lf 10469531676) (lf 30238650327059) (lf 30238650327059)) (node (lf 1515701) (lf 6715389547731715719196) (lf 1515701) (lf 1515701)) (node (lf 65426781003799) (lf 1107970729880502284) (lf 65426781003799) (lf 65426781003799)) (node (lf 16577880279) (lf 127553281785876) (lf 16577880279) (lf 16577880279)))) (node (node (node (lf 13221798021) (lf 3522845) (lf 127557308317776) (lf 13221798021)) (node (lf 1368227) (lf 13087719478) (lf 1368227) (lf 1368227)) (node (lf 112713432342661) (lf 123155906297886) (lf 112713432342661) (lf 112713432342661)) (node (lf 942187) (lf 91269867700262) (lf 942187) (lf 942187))) (node (node (lf 81000834017446539126980612) (lf 3359063) (lf 1044942872669519940) (lf 81000834017446539126980612)) (node (lf 130304812884133) (lf 7822122127965194256400) (lf 130304812884133) (lf 130304812884133)) (node (lf 1679563) (lf 8855392014166615818286) (lf 1679563) (lf 1679563)) (node (lf 1621357445551784008) (lf 8707529810309797806088) (lf 1621357445551784008) (lf 1621357445551784008))) (node (node (lf 114358941237388) (lf 819744752043212816) (lf 114358941237388) (lf 114358941237388)) (node (lf 9002857885867424645268) (lf 7084324427007554584600) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 14027432081) (lf 123158724870216) (lf 14027432081) (lf 14027432081)) (node (lf 7584211025) (lf 936825694213242892) (lf 7584211025) (lf 7584211025))) (node (node (lf 118209782145171) (lf 783720904101576748) (lf 118209782145171) (lf 118209782145171)) (node (lf 1564851) (lf 7084369465202851627036) (lf 1564851) (lf 1564851)) (node (lf 53332287348821) (lf 1107970730014720014) (lf 53332287348821) (lf 53332287348821)) (node (lf 16577798329) (lf 91269531746326) (lf 16577798329) (lf 16577798329)))) (node (node (node (lf 13355786375) (lf 3309863) (lf 135255903092846) (lf 13355786375)) (node (lf 125906229502117) (lf 1080973874818842696) (lf 125906229502117) (lf 125906229502117)) (node (lf 98531217821732469624815622) (lf 7527091331768779194412) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7315726437) (lf 936856485035114564) (lf 7315726437) (lf 7315726437))) (node (node (lf 112711552966797) (lf 3440993) (lf 1062963868517204048) (lf 112711552966797)) (node (lf 61026049777679) (lf 7527046280379342618640) (lf 61026049777679) (lf 61026049777679)) (node (lf 112713566560397) (lf 7527172400960118521908) (lf 112713566560397) (lf 112713566560397)) (node (lf 16040960235) (lf 135249057988616) (lf 16040960235) (lf 16040960235))) (node (node (lf 46731190542357) (lf 734172511369134104) (lf 46731190542357) (lf 46731190542357)) (node (lf 135802102669463) (lf 8855247886883911794712) (lf 135802102669463) (lf 135802102669463)) (node (lf 5839167571) (lf 698139315229851656) (lf 5839167571) (lf 5839167571)) (node (lf 1153054011731837160) (lf 114358739402766) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 48932092846103) (lf 1080971124496269356) (lf 48932092846103) (lf 48932092846103)) (node (lf 12685058221) (lf 112160655638556) (lf 12685058221) (lf 12685058221)) (node (lf 778315) (lf 738675561106538518) (lf 778315) (lf 778315)) (node (lf 16510730430) (lf 1062931982679998486) (lf 16510730430) (lf 16510730430))))) (node (node (node (node (lf 1335431) (lf 3350935) (lf 11140792358) (lf 1335431)) (node (lf 1302683) (lf 11678277678) (lf 1302683) (lf 1302683)) (node (lf 1564831) (lf 95668115193886) (lf 1564831) (lf 1564831)) (node (lf 14832804045) (lf 13959913552) (lf 14832804045) (lf 14832804045))) (node (node (lf 110511187370119) (lf 3506491) (lf 1153011673150980132) (lf 110511187370119)) (node (lf 15637733541) (lf 14362894422) (lf 15637733541) (lf 15637733541)) (node (lf 57729796874309) (lf 8855392013067104190508) (lf 57729796874309) (lf 57729796874309)) (node (lf 1892455) (lf 1071971070926241872) (lf 1892455) (lf 1892455))) (node (node (lf 10671497359) (lf 3309935) (lf 9445840978799563292776) (lf 10671497359)) (node (lf 1369155863667114000) (lf 7379562399781945344016) (lf 1369155863667114000) (lf 1369155863667114000)) (node (lf 14027382927) (lf 8265105215404137693238) (lf 14027382927) (lf 14027382927)) (node (lf 1080994218401956012) (lf 1062924286098604040) (lf 1080994218401956012) (lf 1080994218401956012))) (node (node (lf 117110136348821) (lf 10201096216) (lf 117110136348821) (lf 117110136348821)) (node (lf 12416639157) (lf 117657945423896) (lf 12416639157) (lf 12416639157)) (node (lf 134704470204565) (lf 10403020812) (lf 134704470204565) (lf 134704470204565)) (node (lf 16443662517) (lf 9445831922122285285390) (lf 16443662517) (lf 16443662517)))) (node (node (node (lf 2483200005) (lf 3293455) (lf 129755526299716) (lf 2483200005)) (node (lf 10551816850382935736334) (lf 864791188510081078) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 1614019) (lf 105563719991326) (lf 1614019) (lf 1614019)) (node (lf 141302345474257) (lf 891802896575283236) (lf 141302345474257) (lf 141302345474257))) (node (node (lf 13624270987) (lf 3260743) (lf 8707908129171172032550) (lf 13624270987)) (node (lf 11745468587) (lf 7822104113566684741648) (lf 11745468587) (lf 11745468587)) (node (lf 128107132035269) (lf 7896071250339426730030) (lf 128107132035269) (lf 128107132035269)) (node (lf 16040911047) (lf 1153052356893474926) (lf 16040911047) (lf 16040911047))) (node (node (lf 5435957263) (lf 3178881) (lf 5435957263) (lf 5435957263)) (node (lf 93089501971846011145191444) (lf 131951059927056) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 53331750395921) (lf 8855392024062220468288) (lf 53331750395921) (lf 53331750395921)) (node (lf 1958123) (lf 9445408582657800060940) (lf 1958123) (lf 1958123))) (node (node (lf 47832447049751) (lf 819744752982736926) (lf 47832447049751) (lf 47832447049751)) (node (lf 12953526425) (lf 7822194192156302082076) (lf 12953526425) (lf 12953526425)) (node (lf 103367511432038939215151126) (lf 10403037198) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 2023607) (lf 135249863294996) (lf 2023607) (lf 2023607)))) (node (node (node (lf 1543577607) (lf 3490079) (lf 135253889826896) (lf 1543577607)) (node (lf 10773132750418740527108) (lf 963875879145463872) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 125908377247941) (lf 7527055302971760164908) (lf 125908377247941) (lf 125908377247941)) (node (lf 1876163) (lf 1098969578946330662) (lf 1876163) (lf 1876163))) (node (node (lf 95118293049483) (lf 3490135) (lf 1153029265337024580) (lf 95118293049483)) (node (lf 1062952877763674276) (lf 6641539514444890226704) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 1663115) (lf 123156980039726) (lf 1663115) (lf 1663115)) (node (lf 15638257865) (lf 675614716802023432) (lf 15638257865) (lf 15638257865))) (node (node (lf 82814444134824463330082835) (lf 900809545336029200) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 31339772698647) (lf 94568200896536) (lf 31339772698647) (lf 31339772698647)) (node (lf 16175079633) (lf 8855401037858544992332) (lf 16175079633) (lf 16175079633)) (node (lf 8657969257) (lf 8707908114877520871436) (lf 8657969257) (lf 8657969257))) (node (node (lf 6715326495144419672198) (lf 810742495423397932) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 1466523) (lf 7527136358968959959068) (lf 1466523) (lf 1466523)) (node (lf 53332287348761) (lf 738675560972320788) (lf 53332287348761) (lf 53332287348761)) (node (lf 17248886969) (lf 10067050518) (lf 17248886969) (lf 17248886969)))) (node (node (node (lf 11208417415) (lf 3178801) (lf 140753998184566) (lf 11208417415)) (node (lf 10846928735012479320070) (lf 963882483530252364) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 118210990497927) (lf 100067101294636) (lf 118210990497927) (lf 118210990497927)) (node (lf 7315693637) (lf 1071964473856475204) (lf 7315693637) (lf 7315693637))) (node (node (lf 7527046286980976582794) (lf 3539297) (lf 8707908152260916215888) (lf 7527046286980976582794)) (node (lf 1071961176664260774) (lf 6715398548333900709904) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 130306960662733) (lf 8855355988668131672116) (lf 130306960662733) (lf 130306960662733)) (node (lf 1071986469458493610) (lf 8707610875103090622472) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 46732801187861) (lf 810737553325326360) (lf 46732801187861) (lf 46732801187861)) (node (lf 135801968320663) (lf 100065759117336) (lf 135801968320663) (lf 135801968320663)) (node (lf 16309215443) (lf 828747552714588168) (lf 16309215443) (lf 16309215443)) (node (lf 1990771) (lf 140747018862606) (lf 1990771) (lf 1990771))) (node (node (lf 48932092846089) (lf 878300895061114926) (lf 48932092846089) (lf 48932092846089)) (node (lf 1564735) (lf 117658213859356) (lf 1564735) (lf 1564735)) (node (lf 1810643) (lf 891797948437413910) (lf 1810643) (lf 1810643)) (node (lf 2105585) (lf 9445777883324803252246) (lf 2105585) (lf 2105585)))))))
set_option maxRecDepth 524288 in
private def p39254 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4aae46092ab0d994ab695486d2a55723c448652a9a40a2412953c2f105054a9621b86830b12113a951c6f1099d484622084b724214a862bc85d0a53f1e0c34b8672a53b162c227513f887e44fa945c3652515243e450890f0d9d4a6e35785b908ed4a6693d8063121a4a5e048882f91e220ba1c4c6c300ee12121c3c38707ae0e2294ac045029249528f9c24f23e54a2e128928aa52709441b08285243a1b52948c873107b24b441e528f802a00440ef528d84a20a0c9148090a5171a9c0358284a513158432143578f7a1efc0f1435386ae0f441a9528788f21732942c1930c4216928e3c7390fdd45e620e917883cf0f941f38c7283c7079c00e81e29deb1efc8e34ee59da63bd419e8ee4a507135c2965281a5023ed481681ef1fbd4a069408fad03ee3e82940c1fd03e23f6293fc16103451c8e30c86428e3f008c07091448cbb1c8c32e871ea4fb14c429580bf026149ee35286d2a4f31a6c13d52778b32182a93ac0bb01f149ce092802ca4e31c942954299882e106c14c51ef867247ba937c415070149b6338802ca4d705840f05269901e1922933c6930a121c8a87cd0f921ea1d3487b52659142243a931c69322bd4986353806f24bf1b4c92ec8131209098e127803b05a6098a92dc161035149660cf8350a4af02ec0985255817603f2929c2570d8b1b1414c52518c0214aa927c3bd086149362c085cc911f24d4447424d88360932925c58d16e508e610e8238a4930ef421452478a121c62922c0bb01f5490e111821d01f549062bd878c924b24e4492523f84b20b04016521980c6486291ec361050948ee4138813902622e423a5239803e19ca91bc6b308eb10e423a5235887201bc23b47998f3248ce4348927923a249a918c32707c548be1ea83e105b948b612b86c10ce548ae1429229a276209a763c145028e3b1a913c08f10cb2194912c9391051488e4848883925a220a910c6d1243f0a0c90ed13b1209234647888d0a43724dc43f5219887211d490bc08f242b22e449b882691ab24d446a52138e9204c42965211809611aa907c6730f0e182a906c3e9084d113621b844ca4171a8c904c43908e1481e4319205926e22e2901c6030c12143a900c00701ad47fe1278262a3fb01cc05a51fb80e201dc2964ac195822adc0df8aaea3f310dc33d849f089947de41b8866a3eb135c28747858f0a182a8f9c3370cfa00fc13251f18cf6128c36951ef84a201ac1af8283072e21bc49b8894a3db0afc05e8130a3d747ac0a281371eed47ae798813f1e8547a60b081a48207107c3fa40ff81fe004c08141cb882e072a8f3c61f08a6143a8f2c7cb0fe5478e10c84090362090a8f0c4130f6a477e40187f2a3bb23ec47e88a88497087c12546338c1e178c31951db9012476620987f4a3af16fc219c82110b906b626e873f0fea0f6437f41a7834e00540d6443188660f3c21851d580aa119a40bc829102b003c40b8814a3a71ed43f9484b926a212a8e8c41d0fed473e3468464a39b1d4c35086d4a39719f413151c9875a1f9a8e3c4190fe147161c285d1064e15e40d551998b2e166c305400b801600048cc51c3865e0f8a8e0c61f0a2546fe3d287e4a37b110425c86b9090946ee1938382a37301540d451b7a33a225a472c9371209207640e88e50bdd46d60b081e49133247444c51af887e46ba8d9c43f04aa015c01651b18af2182a8d7c46d0aa211aa8d6c5870bdd46ae30f860aa353468c3694919926e24628d3c5190b92182a8d2cdd30c15468e8ce8906a3431a6c02b8468916b23c445a519f91c6467649c8864a337162c5c7486d80a60d2c0d4481f903e21b2060c2230181466633d86d322c2113a8cbc0cb019a2f0a8cac91d11c9464e30d84d70aa6143a8c8c26b0059461628f851d0605208e4308639104623fa42cd18510b1463e14c86c10d8a1fda8c6c2570531462e0b081dea3130afc1815187825e0c0a8c2c93d11e5460e0ce818b005946060c38197005908de3108236a2ff187c2d1517d831e00b28bdc5210a52411a126c21f025e09328b4c21d22d145e63a487f4a2ef095c3638298a2eb0fd421751739002200c6a448b3916620de4968836908724744214915925a24528b8c939116145be00580010cfe1c1c2268915125a22ca8b6c8f311af24f446b48df90a223d246dc8fd11bd208641088daa2d7237c47e8890a2d3188c1fa8238a2cf22d4478886aa2cb1bc426851298c4644a28b1c889126a214a8b0c8b11272241a8afc6f70e35457615f82fe8343068423085aaa2b70eec2145159876244b28abc25904b60f8a8aac2bf05c545268a48b2d0626324a412c82511160daa8a1c4012285454e45288519276214243dc81310f60af28a8c26907ee0b72443c93b110d258622184450c15257e4b0895f0059453e2bb85bea29b0c9c8a5c2bf07ee0f8a8a4c31506322bd28a3c3f90322449a8a2c239046a0fe40d4514386460daa8a0c1990429072e10f81cb049544fe34b846aa27b218c89dc93710dd22ae41188aa9203204c4808658a27305840165137843e093289ac5790b4944ce4519131927a216242fc8fd10bd44be1d7912d87e210a2895c3f705bd44a610e80f707f608e211bc21d032608da893c21d046d449610b861307d208a231ec2190c521014121463b816608522f9c63d0be618ea891c6ff07c2182a890c4dd0a55) (ReplayFast.packedGroup 6 0x405480b87cd20314a4e91081eb040a02b48068f71201e40247d480690d4a4cac23a9007240a4a4c4828631125a1b5480c90150a922cac2d887cd202d48860398485260e4a6c35f8f71201e400c80b922120254d560b092aea6a718142965351882a0e0a9a6c38d00e6402c9a69299269f40342489008a69b0ac494d908ea6930364016533f901e10c299cc8010c914a7e08692910505423e94f908f09264252993d2370d660bbc989c8c310f20a0a985c475240a241436a52f1901a10c296fc41f226d4b6e421800ea443019c3a89220a55f07840f28417226d4a7e254849121214a6e3638484a5331ae424252938d4a11d445f9205232a24142f8927b0b0e19d497648e591ca190a235c43f08d54a3625b933ea4431a9c94951cb80c24a328c7c49b2531451610e9144a2871a9c910493d8cee4c2a49dc6a7243d24e610f9326926f01bc957493584ae463a497c43f269124b624b93129247017498c491d8e9e4b7a47ec06125791946035865091f710fc94f48f180de4b6a477c439253523b603792f091d7093c8e541a18c3e0682114c217045108fe10c823e848b08641224261849e0982133c24f04cd097e127825e84cb093c132422b842e08aa113c217044d112e21b844a88a310dc22848e9871e450a121c2190485090610c8240850f0944143427f84a209fa23bc43908ed0a0e12882828503094414048ad89464ce2449c8ad11252186456886090af22b442b484d915a21320afc8fd02bd228647e88fa9063228441848c191e2230241fc8f1107d20e647888389193248c46448c592462312444c9351111210649d8840903724ec40d48c79276231a43ec93d10f9222e49e888a919f2474497489f925a233a41ac9391069204649b88108bfb23bc2fe489d91da17f243ec8e90bf9210647585fc879b227c1e6481b913a0f3215ec87d0579057e420815e801f206c00748199032003a408c811001d4ba610e92e8a5ab01a496a534b8c3a190a95fc06f257d0e262208388a59f1264967429984ae0a6293cc25524f1098e3408262a46f01bc91b51d5887e47528e7c43f239d05ae110816a859309641644233843a08ca11ac21d046908ee10e823a84f7095413d4467887e119a236c43f08d9121622084848667096c1994585888a1612124c21f0491091e10f824688d310fc2344465887e1192983c6c3260d479620c91e4a2ef020c8bb51a1887e46829a4c4fd08d14ab61ee83d9070511c63528439255a11c29a3c5790b994d160e1802ca6870444016532b89464caa994c64d0e510b9e1d581e2850b1a9c128932905090b8617083d305cd4d06300852ea67f012c2208697242211a42cdc59b0b2e4bfa99ec16d041d4a76251929ca6771ca432686cea673010494e53378242055a99ac6a326524a2a999c04b098d2396300852c90df1a9443788e524f5141e3498506a29b10548a65331866a06a245cc8f50c6921e6450887890df094421c886f11720a1423b83590b5a079290fc251239a0bc490f532f89ae144a910c25105e21d4c910532da43a1b42995c04123e2458494e5329a43a1b4a92fc67b0d4a497a993c2570532091a38fc6230e3d16462c8932591ea234e49d88d2a53b10dc33d929ca63710e498d527789ba1c622cec59d24ed113e21b844ea647094414252e784a21a9c9735321826a023a362c07f04ae0dfc362531f8d4a11d298ec03303f60242093c12700594c6e2d98476a54f094495353198d4e4af298bc67b0d421d4c36853158282023a989c67924f54c4637b8718a4cb20c493286d0a61f4994418530d8e924742985c7590da14c260ae81f10381240e914808a8cb321e432c88a112054c1e22080810b961212982c61f0b494c0e006810c88d7015423584690b3a4bfa980c4250731244e49c8912a5ff135c305483b926e20ea48dc92d12354b7e168867f09d64b7a97ed21b06354bee359806f04a20bc437a828312431ca443c88a11241191e4028646a5f30b4427580d6913724f444d83cca57b094495e52f78dea1c12957c5b3255d211e4508846a5eb1a2437b87650e394bce41888a1118611ce21c8472a55f10e435992af25e30d7c95f48b1886e07f445852ef808e02d295cc6f10169239e209912e91c701bc95c92be8b571f141c345a78b4e17fc2d548b18b1601042f788e311ce24e447888b11262113c32787b0a5c701bc97152b9a57221e2976c43f08d54abe9578476a5d7043441e88bca5d3188411a52cb916224e403792caa437486c4374845926e2112328c6510c964b9e1af8284a5cb18142e64507887e014428352e3a56a4abc91e52bba5760242970c4d70a5d48f6128923ca5bf1bd438352dd8692069a333c6670cd200b296dc43906ca4a6c95f92afa55e230296cc4410d12014425a85078a1211a227bc50709ee182a96bc6ab0e514b563558474a5a7074c10952d18f6a19ca967c06325694b363259218a59722ec91b52c9800a070291ec6b12479025637b871c8127024c0008094a36b081c8da52c78d664862962c85110b5489616383e28f674894458422d845a06aa3d7c7b30ca61eba961c03725494b0612886b106ca0a1295fc2510d660a12915c25103e60d7c9158092a57b0bbc14152bb90624ae645088c3246d4ade02691e8a56b10e435785b108ed4ace20f824a921f243c43c52b1a2e222ea957c8f110ed)) (q (ReplayFast.packedGroup 6 0x3fa603d8fe8a7c300d40a0922727654f7e0ff93dd8282024a9edc6a70cfa1d84368529d80664c743d9929ca627163c98953d98d4e1b4a9ebc6a723e108b6026822d0356455c9a453d5817209fc9e9c10927a306dc40a53cf904e44ec49153cd8a3a144a9e5c033094a42529e4c4ad0da94f1e19b825ea7471a6c9d1454f8c62153a9e2c685067a022c9e1c86504c92e4e3438b92a783056407f53bf884a0e6a9dec82d11320e5a116c04d04594eee417808aa77323642dd53b780a2119a9dac13b24314ece33e9334a7631a6c02b846ca75f023c8d4c82f23514eb6352849b006a4eae33e93a08dfb00c490c42c98dfa0b229d4c03701214e9e33e86a10ea61b3499a53218062017499053a582c20d140d453a380ae4bb29d0d265011d404e8098264a73f0bdc9b1539d896624ba3a8c6a10ea14e6e3439094a7331a1c22691ff09c20b2c92a53978d1a12fc497513f80aa44fa497c051125d4e56166831aa7271a1499a53918d1a4dea292c5250c154a9e35692a6a71f152c44f882aa71b0b3406b538b8d5a23f29c2c33927094e2627093878d0e11329c2c68504c94abe34392aea7071aac018814324314e0626c86fea36f46dc1cb5013a0260602842c58b21094dfe3568282a6fb023c9148282a6f712d4234537980ba4b5490a808ca6cf1d8424986d0a6cb227c2a54f6d9eda11329a1c06725cd4cd601d82cd23fd4cc6020931b866e0992975c06b06be4c8a973c0b9026e4a7a46ac8d511394a46021848d25220992911c31b24461b52955c1c702d51b368ce86cca5234674483927aa353243436a50a78c3e4cba852c0430d0e425419b90a3916e207c13250958b16113a848d01510c5422e44c839aa10b1a1c8ff9167089d2cae5958abb03662b8a40ecf710b66207445f5081a3e619f48d45013908621a2807c3f90c46449a803c0430cfa1b444839171233a11348ff84e105964a525c9c043089e09942c393308a2f1a9c5c945118a22180428b48b18b661abc1b188b0a0071acc03782f125251536020854c9fd30bec7eac6c123193f0e0b0934324d53e369b3934c9ee301b498d400b80163dc27c5c4e10e313e2631b884111e93e1603492d505e64baa379c6f30e513e0e19792409f030b1c3394b918c0a14ba366c9070d9924e6304852c92131a2498848d18b3e11b2005c00b11a20a9480748e58cc61c62468d00b11a201a4472848717212346806800b11a22424152909092133e0447248d1a012402c00588e5096e1b1c7c18761027e01d424382a1016223443b0813f0c62401c80290190daa241c4849171113e22b42a58fa909ca4d5480889391faa07dc5618ac10ece0a2480982f315653e0e05988e49f0312f48074f6da2c21b327b4d34f26c122ce33f80b9007a0b4406b88b308992ade20891368bd713948fc454d8b16112a1bbc41907c50a1e43b828685cf2144892410f80d64b9a005c8e50de22394805800b090e3e24842930b212212dc845909505de04fc03382b1016602c41738fe906ee1ac485387d521521d8c318854d119a20ec89d810f04fe08f41ac81b115810dde09f8067257a4a4494f8871000645c495290a506ee1f44853437786ca0eac55b42e7a10a3e24177813f0562028405980b1096e425484582e70d5a1ac485190a706ee46d43ea87d11f8642a42d3858b0ec62cdc39e8b0685cf3e2484282b1252208f4173400b85622394805800b090e17ac7b480650dae2e4484045eb890e12dc8018f811f0e3e0c03586a70cf647c499a828512163e348ca87d10faa3e2c7c785890c6217c40da85ea80172394005900a97274c643b0936480170ac4243800b17263da67c08f850ec24d3c36a4b938dae2e4c840400b814202cc0558487096e400c7b68f811f0e3e0c353867b26563da40b091b506b20e7c14281a90b0e002a801d0030daf4c643b0913b0dad1d4623a875125554d3e4829015a40a48da47dc6f711f523462a688d10da9239647282a5269e239403a929b20294dde0c6816aa6af19e43695015a02a402a9a6c03d26994c4e341844e91cb23949a7936d26ad23967b888e5269e4c4a49dc67b22852396472934f00ee4d7c49d4819903204329aec04b26b31a342344b19a6b2043a55bcab703662c6294fc2ef253d4a4609f9290a6b70fd48934feb86be238a7f3cb15037e2caa49dcfe700ca403c801893b20253f9e7f48fe726ba3faa9a7d00b26b64d3a9bac25700594d6e805807725324d6a41ec64b0899206641e8818a6e7187c9b8c5a30c0a143a36bc9050dab1b5c32586d4a6df1a4c997513f8b3e44fa9b6c07725314dae26d80c0a6d338fc30552af89ce1132472c07311ca005405392aea6cf45849b05365a43a4d82847d3610cf601044839171089d239684788e5055a401298cc06726314d8e353828291a3234448653618cf61b429afc6bf0909423e472935f2016423c80282a126254d7e039900b090a4a6c35f935b1ee2403c801901326bb019c49d535ba01e12a4806529180ce0bbc1419291021d4d66948827ea6af0a94989534d89ce47e2472c073269a2394152929926273dc48049003261701a49935293a62648da910c69308d140567b8900f20122e4e0348b918d4a1d8498548e5a69a01cc80592212526402c8068f7111ca403c957900900d21a940b084751f5248140fe890517222e4c49685b10c62) (q (ReplayFast.packedGroup 6 0x269433089eb09d6032c4a5855d0ac611a44fa87591cf552fe16889d90cc21db44fa875b06220c3c4a589e30aae15744f5846909d6200c74353cd87aa0f841718def1026269c33086090c06144c29689eb279a3a72409cdef07aa0f8417189a70c12180c29085130a5214841108223297e0b444f58e9d09d210fc8d98e551d1200b480586b300de1984131846910c6121c40954bf8a420884111821f1b561d74a6e8da1059e27ac74e843f005a19c433086690cda27d4234873d297e02c409854dd8a5236a42908dab0442088c10f8255236600b46d38e9d09122a14538873d0dde04c405884caa9af48a404749ed880a109a4f5c221044627ac4f6802c9d3b3a7427484e51b4d3a766d584eb1ced37be1ea83e105c6269c11082231cb637bc01682550cc23a7473e93cd1d1e1acc6d882551c8a0b3410e89a500761984a6b89eb08d2032c243894b243202c46c554d79b62095472282cd0c12180c28985570a42252c09b8dd0a79b182430194d7279a11a2a6bc4b7096a0aca74ec3d507c20b8c72d82551c8a36c416686090c06111c9fa851510c627ac89d84e71d3a535c28e8e8ea9af1acc03794d69bdf0f541f082e3134e396c6d886090c0610fc22085151cfa3a3c01e86b300de37bc72282cd0d0e27b48ff84e710c63a7489d94d7a57a14846e84def9cb6110474786b3087e39f401e865f04f637bc75682ab1b16050424792189bdf396c2208e8f00de1acc21f8e7d091a19ec6f794d7118211d2a6bc06f0d66088c10f8877121a4c6414193671ba20ba474e8eb9829a04c26f7c43f1cfa1104747848d0d96396c037803d1b160adc0a08345068e023c6f78eb9105245c498949a78c120884301822304ae00b421f84410a2a535c6d88e7d1d1e00f44d38e45053a0a7c6c58ead0282129ca6dc6a52431269e21f8e7d007a087416689ed134e032ca6ad4db1d5a10fc73e8687007a110474782a51b16123ca6a54db929e1104747843f1cfa123447589e910d602c44178d8b00c6023aa6bc6030c1210fc28a94d729a1536636688eaa9af0b3c4fe54d580c64f9aa69d19d120e1b3aa68c441087e0874a6882d113da269c27584e9019639dc71e8e75129e0a7414f8d811cf6126c3ac89e90ade27daa68c221043a369c6d48da10cfe0a6c14e829f1b4a35cc6d78037094e018c3ac86a50da2241c4869171105e113c048858703d607e40d28d9aa99f36cc6d8867707aa0f84171822107b6088c6d182ff05e227641678da104aa46cc0168da7088236a4037848d22852766110822313b2275c01654cd859e3682a65c223044246cc6d3802f0092014c6b98d9b094e1b44486882f299207e414d8da4a99302449f880631b32531e28f8da8a98b034411554c385120ea415b54c183320ed410854bf8dde0acc12a802d04e619ca388c70b0e2219caa5ec6930d221682453c88f114d1bee37d860aa977096412b82fca973184ca0b41d983aa076401654938696524aa5bc2c5060552d620b81db049552ce30994a0a963073412554af8c26528446f8636a95b184ca5088df0c7152ae079823aa95318142e854a7848a529642c8636a947155497054a187de0324115549f89ae145204ac769012952761448300a937046c24185308b2b15dc2ed8594a8ab02b4a2a54998f7e10643f95497815a056aa4ac55723e9524e34c827aa9231ef4a47c6ed0fcd52362418532a9171d241805489883a0c163de87f286030c141ec8300a90f071c2e8548583264ba2a35c3f928d5520e3ff87bd238d52063de930ca8ff01f4242547d900a51d639d9474a8df1f2ca37547b8326168aa3cc289255a0bfaa3bc80128eb10743fa547381da08d21d8c41310120ec28adc40f22b551c62419282a8bb0efca2e43b187e20ec4216546f83a60e12a36c4df018151ae0c88232a8d3103c8ac47878f0e1612a33c37300fe462aa32c3f10859518e1d9842ca8c31efc3f9545f900645e2a2ec3f5085945a60769168a8b72004322545989ae14328bec0ad0782084c0a8821502c201e4089917ca8af1ffc39d8ef4a8ab0f0437682b8a8a702b41da8214a87f137ca1f470d8e261c3433954519016157c324544f82420bf2a26c3bf267d5076406941c874b0e94214544b84d20ca41a65449835e4cf2a23c61b0c85510e0739442a88b0afc0908749083a0c0aa21c0db005951064009422a87f0454060543d84d20abaa1dc69325d945ae8b5836aa87303bc0ad543783321692a1ac88f10b950ce34b8468a8631cec20e82ff00f60c0aa17c73d05fd50b62be816aa8571874322542984d20d3aa05c3f32815509e2bc85cea84b2034a0154238ac21922a10c19906a1507e03d802ca83b0ecc218541b88264922a0cc40d074e10b2a03c41b280d505e0ba8228a82b0f7416f54138af21682a08c429281f0f6416f442f8826202421745f78bee13c2a06c19f224d502e207842ea813203ca0253ffa7fe13baa03c11d226d501630c8644a8070eec2185401882645d29ffc8c910a94ff60758238a7f70b74896c2c30e310e76206839d22594fe614482fca7ef018424c86b30122485423b53f58d0e4cd29b6c4bd26d94fce9c28339236d4fc602e813b01154fbe0fc933110ca024a9f6c043270a459c952446b8d1a11aa89cc07922714fae0a38092a7d31acc14153e7a66a050491353e58c960a0a9f1c82f0125) (ReplayFast.packedGroup 6 0x24746c6804b1cfd247672d8681059e0ba41f083db0dea1d3c39487070d5624740258e9d230a39d248ec3e107b635cc6c18145230a3612488c3d507c20b8c174891f07b60c0c3048603088e145450d8e7d0dea1d3c75b8d73028a24746c28911230a246496b8d829d6f01247084e7d9b1a01247234a1b8cfe00bc10e82cf23fe218c433886b1232245445a8e7d1b6636342758047177a286c2284e7d8cfe111c37a874f0e52247438386ab298e3a7248fc02f123e1d3c73e8d73009601246d393271b4219fc18d91ff1d1f46744404e7d8e9e0b4418d88811226467448e82631cb7396c02b804b1af5396e6c080491c79247e30486031b663634168804b0a2a39fc27580a515ed22161f083db0d520bfc18182e9102600bc44293271cb61a048ff886310ce2464441891f06361d3c3ae8db31d3e147c748806327ce1264754491f87c20f6c1748147028236ac6d991850dea1d3c39486ab1b5122161f083db0d520bfc18182e91026088411191b3110a051c0a08dab1b663a3c8c286f50e9e36a435580630e5211d4460891e910b014c111822123660ba4017821f1cfa3adc3a78eb91d1e0b4418d8881110a244c417891d011637940f581ed03f237f4732912386e64a3a747cda7091e3a3a75cc74f044608848d9808f105220ac8b888831d713ade1748db31cfe0b4414f8eaf0eb2129c9114e7d844608848d980071cfa3adc0498829105645c441a8883224636cc97c8e7ea2471d3c75cc31b05a2369c6cd867f279636b275bc223044246cc75b829b1d7207e40ff8dea9d731d3c37a8da51cca0b44275916e9d6f37c40fc829b1cdd39f603180071d1e39f473f8e9109423ab628f8e9e9d1f369c6d484a10a3e36aa73ec74f05a20c6c4408913106a247406b8e750a3e3a7272dc02f0c12180c30393271b42391c0a0874f063622044428913106a20bc48e8e3d00aa377c6c5808b000e018c06b936909d2147c8054d8b8442087c0f581f903da38ec6fb891786e6077a354c9170d5238425adc629294d277e4ef890127b9277e0a09327005e18243018607090e24049f8808b1b82018c02f93691bee147c94d81d30a26402c2748b5a920307fc720477fa61e023a354c6a9122e38ac37a93270e9e1a04131870590ce245438246a99b160f541f082e31026245c71593270c0618243039123005e36846b9868123fe218c89d86a91b461b9603092a68d531bd43a78da10d0200bc8ff8867122a1c1c8ce890710d620bc431824f002e00641ea83df1cb636bc35d82a3231a36943548da71d3a10dc4ef89010efe19cc34586e51b6a0d3c19c8c7093bf1aac6d4851f1b5a36640ff93f08d5336946d0824f002e00641ea83df00aa1a346cd834d0ce60cdc3bf89df12021aa43e48db69cb71a8436884af1b59362e6c58d9e9ba3088c10f8eb89b17180c3048813009614541ea83e105c6245c715874f0dea4c9c111821f1b161a041318867122a220c48e87071d3a36c475c8dc69b630bcc09b831a9b17012c111821f1c7a13ac62f82f3014a04c46e04a1b814e37c4490c17716b5245e71586030c12088c11091b30a2a204c1ea83e105c61d3c0298049044608848d9802f04de248416889171b0237940a08a1b1ca20bc435680610636486c1414a1b844608848d9829b053e399473d81f90d4227f449e930f27b927f62578e78922f0b4410e84eb0cfe247462f8bbd18d6245c17888b5089a11440bf8de11aee0a7c2538dec92431d3c37a8049044608848d9802f1b4e35cc33f89211b460a7c6d784a70d42532c49e8dab120e45c42f5492185e21ab403089210505204e1ea83e105c6182411083db0c06088c40989fd04aa09748d9802d0a2a11046e88d8b05a253446d98da71b52368ca6782ff0e9e0bc46d78a1b05561bbc6b9848f141d362e22086030c1214541f0821d07b636c475b8e7d1d1e362c17f8e5b05e2284c06889aa9b171aac01e829d053e362c7568141091e018c0478753261e4d826e8ce2907aa0f8417186030c12088c11089fd236614544f58255005a097440983db29a20bfc9ba94be93fb204c1ea83e105c608841ed8223279a4c9c6e882ff04ae27f40164e459b6e1f3c6da4dd1a64e27ac1108223043e2764a5f93751d6e391417882f30076396c6e88257026200b409994d4a6eb27644f586090442088c27484eb29be533474f852b05e211049ba8e54a9bf182411082231bde095c01684410a6553361108223043e04c42b1855d29be00b433089f508d25332a6fc43f13ee53363a78e7ea97f27641108223043e36c46d9874f05e20bcc6d18d9904ae04c4016843f13ee158c74e5327a64e53346d853cd90260f541f082e30c1208841ed86030446144c28a843f005a095c17f89a71bde276499394bf1b614c9e16682d11c8937be6f782f305de39726f7c6090c06181c6e182f12349269e111821f0aae04c2409c3d507c20b8c304822107b6180c11189a71bde204c17e93cd04aa46cc01685150882537c6d18d991b4e36a40339327091a123c6d782ab1ae5537e16894df13b14f361ed83d507c20b8c4d3881305fa37bc30482210c06088ca5f82d1279a2764016843f0a2a537e4f584eb29bb39441778dc6a97f368c6cc8da105de0b3c4ec53cd87b60f541f082e3134e204c17e8def05a227649e694bf29ba155c2aa894b062227d2a6ec21d05a2)))) (q (q (ReplayFast.packedGroup 6 0x4c0612a825705614be63499264a5af1a8c369526d84ea0b72337c221044619bc936526589f611a275bc0631d3b07fc0484e738ee21c6a333c2210446199a6a8c7652621277e3b884fb0cb925363a686ce92432194045490193be098a409c14509ce2bda063c0c71c511aa602f81ed011505be1ea821d07be2ef464b817f124231ac1da834c818f204c1ea83e105c61aa40638901015605ba490c921177905be30386030096011c2d186090a2a05bc168894d09d6323c64b8e731bd6354424e8de70a3a37a2739c58b1c4525360258e1692030f541f082e310261aa4063816f05a2361c480894d0a3a360c74e84eb1cb63604340805504c646744838e731b121d6435284970da139ce27086030c0e473c73985a49d3b031c354881307aa0f84171816f1202253428e8d831b0e0b440178d511cb6098c43388371cfa14846ba4e7d817204dc06b4d518c12180c223848b0a2a323a4a6c8130d52031c1ea83e105c605bc48086090c06354422384eb0a2a25326a8c4871cb6360434084bf096636246c187590d4a1b34131494d90261aa406383d507c20b8c0b7890105a214846ba813702a22bda480c2d107aa0f8417186090c06144c6c284e9028a2402442ce19091a389a384c0a515ee051470f416f805e18243018d730096012402385151b4e4c9c6d0816f1b5e1c244428e9d1b36369c30186071b5a168c2c58c96910b366c6d386030c0e13143b6851d1b521f646dc8dad0b461d6c245858b1aa11c266cd8da11b4e0f5430183df0c0e36d41aa85a9110905be33f875911d621ac8ce88b5120e17ac6d5851d1b52123435286d0818f367c3548813005e0f541f082e30282031c384894d02de22cc2908dce9167018c3ac867709361a949d0416f80c610e40a082d1005e02e473e88b31cf6015c02a8e431bda093c131886310ce21ac4088837105e034c0b7808a9167050424788b29cfb1d6433b849b0d4a4994990494d805e14740a082d11d1a1d644a6882910e2220418d82e91cfa01546f385211b924c649f88e5303da07e4360918d1bfe0dcc7334e7d8c12180c28a8e7509d6129c57b8c990ade323a4a6c6770c1208843018607044645c48ce826326d246cc73a84eb094e1132384c0c702820b4404386a9102600bc1ea83e105c6182430185130e1239f42748e9d1d363a2402b900b049e4ecc431886b105e14a40aa8dcb00ba25349f84e7d8c12180c289814105a2021c1ea83e105c6240250dc4ad0a523a324efc86b105e4f72384c6090c06144c063814105a2021c40983d507c20b8c384890182b62bda384c063028213a474e8e9b00ae1d649d6900a818f050416886a9102600bc1ea83e105c6182410e860307be240412e824f0d024cd4431886b105e277c50d85130e1210e403193e70116123c24a8e771d4201541aa8de9067a2ed463580c702de2042384c6090c06144c340933510d620bc4338837122a218c127814105a2021c01783d507c20b8c73e808b129a05542948e890eba13a4384494d805e087457b8ac9129a13a474e80c700aa20440b78de89cfb001c02e80d709d239f250dc9010d024cd4435882f0d52204c017851d14364f9c99080630a42372250dc76d07aa277c340933510d620bc0a082d1005e0f841718a1b00c6123c24c808b1cf2015475b8deb1d5607e43ef8e6aa2df0ce46394a1b87aa0b441f082e31d2609741ea860307be181c74584a51cea01541aa8de70b4a0cf42c68c6c93bf1a0499a886b105e219c41b814105a200bc1ea83e105c60f6c50d80d7000e02e49f3808b22de1db43ec87dd0856277c24c81ff1cce14a46e249df9cd6277c755516f82820b4404383d507c20b8c30486030a262bdc0aa85291d733ae474484ab1d153ae624a84991d31286e340802f07aa0f8417184e91436015475c8487097e12d49f380631d113ae62748681266a21ac41782d11ce637a474c81fb27ba4fc424c8e7d9b9614a47444e7389c2473c1ea83db0eda1f643ee87a5085631cc73e8e731d6f1d6c6544e7d93be0cdc6f94a1b89d60b441ea83db1d3a1db43ec87dd08563a1c73289df8eb6247e2128c8a92031aa40a082d1102600bc1ea83e105c6182411086030446240448f91b300a609bc154851513be286c2758e651ca237940fc80610116209c89d923d0f9e3a0a50dc21d177a31ac3018607143605fc2d18c96943737943788c8f094a37aa4efc6030c12145464d84eb1cca3a046f2833b18e5247e168808707aa0f8417186030c0e0abc3ee891f09c213ac71e86f100aa16948e7491f8c12180c48f876d1936145402a8ddf07821f7c7208e4d03f61d6c5ae491f8c12180c2898c9a923b1134488c7b3011d240648e86a902820b440438813005e00641ea83e105c6180c303829f13be3704488891f01722404414883501ae13842758e3d00aa1a3425f91cf245a1e742d249df82823fa44ef882b0a4214a444f900b1c7e1d7427484950a95247e48e86a90d6a204c1ea83e105c6370405c891f0e864632480c02f12024fc248fc14105a200bc1ac89df105220b441a889901ae13ac71e80551bbe362c1cb9301067639343ec8e48923b0a7c1518e3a916713ac459491187aa0f8417186090c06144c0aa900b09d22bda442c58f067a31b2354c3e10d520ba4409802f07aa0b8c442891f1222396c167868123fe218c4338919122a) (q (ReplayFast.packedGroup 6 0x88c3ab82f1254e21cc43b8883105e0c6c04782cd0942390c8d98e7a8b1f001c2c78e26934f39ec8d982b28b1f269c1f08d8307aa163c16e8e4529d145266d18e5d1ca601646e14e4584aa088411184412321269e111822107aa0f842c782dd04aa031c3b886891b060f6c14f82ff134e09ac016866b0e3135d66d38da91b5a4b0c95a8e4493bf00c401b8da68b1f031c4ef858f2446360c06389df0b1e53942a8877107c20f6c92482ff06060a7c28f94e10546539c6ba94c722de38446cf8e35059a10946404b1fa2922c7a6bac7d31ae9539e1ea83db08514926a7383d507b64922a74c6090a65539ea7289a7018e1dc40a88b0b96164a7c579830b16494a7e183830f15f52c2e576929f1615539606394e38ee2197294fc315160132e662e8ccd062a32e2749ce931d764b546ea51f78d5648628b7cda51cce399471d80630d0e4f9a6c7cdb71d064fd47254d758a3e531c6ba9149190234bc18b8b1e9aeb04cc7188e19259e388a2c7cd831b1a35cc063877107c20f6c32e858f1afa0bfc35689a7268635d248fc067253d163e6c180c70d121dc46b9865d0e36088c110866d0cd600b42c78d8d054635cc14f8d7b059a1f6448f4caba3ee035a2c7c58f05460a7c6bf8d8f07aa0f7c6bd834f059a45ba2c7cd811b1e1a0c6c683e107aa0f6c30183df0c0e35f417f82f1134e35d40338cab00a60aa46bb85a906a2163c6bf4cab9afa35ec99a913d254d163e2c7833b1955247e6bf83d507b636542158755123d537e89e82829b07031c37b87691b06537c344871aa9c300d40188da0a9bf001c71354d58a52373aa67c0532925360e0038d831c4d4b3e0319217259d0d262d6834892cf25a42eb89669b070f541f082dd1b06088c110825504d600b43788a7a9b07088c11091b30a3a531c6c18d810916361aa63d4c7091e129474554c79cea126473c4007818e0f8411083d50446001ca6394cf29aa46cc16e8916a9ab1474a6a84a7093611daa6acd83091a3602a67c0c7298e1bdc00383e104420f5411194d10d2646cc16e94cf1ae635ec6c282cd00764ecc24988671b0620dc2948d751cfa138439054cfa996001aa63c0070442088ca6394cf23665346a6884a7095a39daa68cd85093e3602a67d4c7000e088c10f94cb1ae636346bd8d850ea60b349d9814510ce220c6d8831b1aea0ba4a66c15b0261532e25784ad1d31531e00394c7299612bc24d8dad299238ac28f87531c82373416693b31d1e36c2a64c6090c06181c9b494c91d21532ea638d731b1a35eca64c7530d4219f4a6993b2a98f001c1f0822107b6088c8d994c71ae636346c08753091a360c28f8d75060604dc179822304420954220802d043a53245858bcb04d6318c068855719a15326111822104aa1104016821d0ac615545658b0504d6034457654c7844608848d989fd894e27f2a5fcea9262e39e29efc05d1b99245e3498916a75b0bec71c537586e60ae296ece75239a38f23bfc77f26c149fe0a381411b55488e0a08d9ea39b018c9d64ebf811e018c70c4007800e388a75ec6090a553646037914280b302e409b8f84800f08841118059000e35cc6c091b31af64ecc9d3919d1b1a241c1118221236635ec33e86d524f63afa003c0071c2d11de28e8e74800f031c1f0822107aa087411191b305ba001c6d0867d006a3644483890d233a20bc1328477066a07ac0fa81fb1b3a366c704c05524fd364611182212366368433e86d5239a49ec3b08db31b5214746d540078d26001c0a08223044246cc349875f105e243436a91cd0ec2391c805891789f602523afc0310442087c9ee808f03d607fc0fa80611c7637dc48b8e388d3f468c96b4477a9920dd2003c14100620b349d993e1274e219c435919d000e018c41b882f120e035c36a84e10e961d8438e8d910dee3a421bac09327ba051c6d5405980b2031a1a4c06308ed016602c8829105e45c448686d50ebe47c202cc69f1d7a19ec02c9171120e1b5498b91f125ae49ec3b086a7069236446d48e911d2a394c99083751fd237226c8cd911b563a7c99085291b95364628e851f1b664c846e943499cde399c28e8e6880b300dc33d8447115a113c95285871c2a0d240a093dd011e07ac02c8061043a397c96e8de080b30d240a0808f00c64f740fa81eb0442088c12b829b1b22379c02c93de9b23087410f8d90869308746cd8db50692069c0f582070122017c6ce4d91a8ce069c1a48e088d3f3af46b98d7f26ea1a7c35086a30d4e36346c88d7d06ea46347f4829b05d235d46bd8137059a4ecc911886b116a1d7a9bac03d0cf6088410e86d32656241c6bb9171233a113c95293f50b0e363c6bd834900a606aa75ec67b0442087475e86d32656241c4869171233a20bc9ba8d731aee00f49fa844f254a35ec2c38d8f00a60d2c0d54ebd8d421a94a5f8829120e3af49ba86d51d7f360c3b08ebea97f1a9c3528221044645c48ce88ad0ebe1b54486882f26ea35cc6c18d7d1aee4fd412b8d7b00a64f7e220802ca6eb00dc0ff809327ba051ca648daa9d7b36349ef8db28ebf1a9c35286a30d4219ec3a587610ebe4dd475e8d8d1b063afe28e8d849d7b00dc961844d09c24c9c75e8ebb0a3a3a8275ec6911d7e4c4475e4ebf8d221e0c3e68ebf1cc64f3637b922ca64f3a549938e96a6eb11046c18e951d2e4b0c993c7cd1d25) (ReplayFast.packedGroup 6 0x1c2c7831f02e6031c30483e107aa180c018883d04ba0dd416e816f0a1e39d497a93831cfd05be2c7844b107a0f541f0825d05ba49fc18f825f13d6323c02a845b02de269c6f3425f887e0f541f0825d05ba163c93f82210446097c016815b1295097e1ea83e104ba0b74018858f24fe0c7c10e805508ae11845dd8c91134e379c0bb817f0126219412f49a78062018c2a6483d8b1e001c18f8173018e18241f083d50c06181c41e82dd26d21a249c18d76907b00c42c7927f000e0c7c0b98221044646cc41e8e75053e0aa47298e6700c2023c4148827105645c489d889f089a48f434193270ec6152a41ec58f006249fc031921700c6163c1118221236600c493f8007063e05cc047882922e20a7c91b8475107a394240ac7570a95112e225882722760b34165858f018e001c18f81730d1220544d3938316b235de7238cf78dee31763b2871a96b30b2c30482210c06088c8d9850f14df4bd429549a7859a0b2c30482210c06088c71f91b30a1e4bd474892a7053e394a40ac58f000e0c7c40a817288970b342c78007063e05cc225881580c60184729829f1c7d112e018858f24fe023a0b9c6090442087430182231b5e362474d8e8d006249fc24a843900c6269c5ac82cd1c8609548d9850f099639ec5f48a6f14e2031401680531bda05cc414808e82e745c440a817308952d666d78d891d363a3493f89a700c61254018860904420874301822316b2390c12a91b30a1e132c73d8be9191e29c4016805304ea37b467b817502fe02343d9844a96b3018c24a80310a99269e03184950062088411184e71cf646cc721854da59a4f9a18fc007063e389a1bac4a11d750c7e2a680c707c20f54344831f0dee1d9414f82dd0e350c7e2a682a3063e0dd42c789a71103220473c84a11d31220625284ab1ced0dd637883748ebf0b7432e43758c12163c301831f0a1e031c1ea83db06ea35cc6c28d8d1b0235fc3ab84e71a9a1dbc6ca842b084a349a1bac54d053e163c2a6929b063e0f841ea83db05ba360c1ba47279cca07fc73c4375a4fe182429787271b3e0b341ba472787b60f7c57a812122ee1f141c24375a4fe402c7238e3b1bee38f43ab81f309ce4e3c1ba431f818e088c11084410a9a095c016858f07c20f5410e83df236612d402a82dd063e49fc39382a3069a3174983821111022d64166900b1c821d7c7238ddf10561d5c6c5889f168603442a54c5d87b61fda5acc21d177631a45ac8175163f37ac0ff8de291030f541ef834d1b42366c6d281f910ff0cdc5b847278b1e031c2a683d507c2088c11091b305ba0c7c93f92af0c1212d4297929b044608842208257005a01548d9802f07aa0f7c393900b1bd20b3474c81fb10fe0a8c1a68e69066e2bbc5a9812103a645da43fce9903f6181c70085d100be4f143e78ea08e4f12d494d82230442110412b802d00aa46cc1ea83df09561c9c8bb82a3069a39046f58e6b059a07e419b8b5303a60842393c1211d52088c11091b30eae1c9c1668e408e4f1bb457d431f844608842208257005a01548d98447005e35cc6c28d8d1cb605143ab82cd1aee0f541ef82a31afe0d349e3833710ce31c4441876f063e10946ca454d8b1e0884111854d1ae636146be8145163e1c9c6c682f10d5a1d5c4d391b31af600ec166831b110221fc8ce8919265247fa4d3cd851b0212746c347278a9a35cc2c78d85028a269c2208727272a480a58fc58f134e110430482210c06088c62e8b1f2366143c3934b1f818e269c62e87650dee15346b9858f1b0a0514344860907c20f5430182dd163e143c38e4c5d8a9a35f42c78d851ae6269c1f0822107aa0f6c11182ff1b1a0bc43ab94d5236612d416e8d7b059a3172a6acd851ae61824301850f1b02139c66386ef19a14b0e34483df0c0e1bdc33987dd0fae1e322a6c58f24fe269c06386890c12180c2a68da300c24b0ca6a850f13be023c413913b254e35446d954d5a58615346d180610b1e49fc110822323664e54a708db3299b023c91492a6a58715342c792af9b5612ac6d6454d8b1e49fc2a68441134e4b0c9ca92af1d3e12ac754539587aa0f84111822123660b744d3858f018e0f6c3b2852902aa0bf415783bd16154abe1f082230b1e18241ed821f0e4a4aba961c58f0c120f841ed86030446087c2878727255f0bfca66852ea49339dc71e87572729391672a84a11ca1240e0308903254d1c9e063868907c208841ea82230dee1d9438e82dd04d60954016454d8b1e49fc4d380c70d12182430187270a1e354401884410442088c7228255005a014c9248061011e20a4413917122764a9c74f8e7f1be2139c2a68ea8a493391411182210882095401680531caa39747288de10eae139c9c78093244707ec72b4e458062391472a8e511c723aee9fa9167255d39160188061011e20a4413919d22764a9c72393f51cfd1c9e2c7927f134e031c1f0822107aa0f6c11191b3096a0b7458f872700c2017c6fc8d83a60e1fda393c223044246cc018808f104e24646c18e551cba38e43ab93e70c9a192c3934d838062023c413913b044608848d992a71c8e4f9c34282af0fba3aea58fc4b50eca14a40aa82af077a2c7a4d3c58f000e08841118daf1b123a6c72c89a71b063abc03081410062139c250808f1052209c8b8913b089a192c47e94d49b0701840a080310442))) (q (ReplayFast.packedGroup 6 0xf6c06280950e3a1dcc4d582a1053a10ac4ec892119220b347218e3b1c9a12342128a5a93b3163c4f249ab87c208741ed82ff1ba237bc4d589d901a2284a062cd9f044608844d4802d0882031c00380a5102618241f083d507b60b2c16e829d054e283c4f58e751ca21a9403780c51026394429092e71b8d283e2208e591d1a1acc0378a0f0a424b9c6e74a0f888218241f083db018927ae22083e107b627ac17f8dd11bde283c2468e531b923a4498c8753243636c24f5c44107c20f6c3b4852105fa27ac2468e531b921a9c9a149eb87aa0f6c53b8a0f061e10a452d49a9818e001c052881307c20f5410e83db04aa095c33682dd0e3a02543b882ff1ba237bc4ec8a0b1352284449080d11b5e128c6d648138d26012c26092648e13221470b40c585fe374429940a5800e031440980a5054a3a6a052c007018a095c6b988131cee19ec6d580c716b21bdc30486030a1e0f8411083d504460a8414e82dd13d6402c99a919d120e029401684410cbe3a2438e848d0d4a1d2c9b040a5a01639a41ea821d07be011c0528de9069a1c2419b8bb501962bba409c6090c06001c06282571ae6143c1f0822107aa08741ef82231b3e051415282a1053a0b746bd8441005a011c05280ab014e0d345698813093e24846f28ac9156205d457748139cf6390c16688129af735ec73d8e431d1a139c01e82cd0d0e47fc2448d7da2ce11326bdc6090c06181c3b08d7b1afa4d347c688b70d4a207c9d993689afb39d471e86a50d9b4ecc33e86cc9af7124c24f8e749aef00b4220852c96b3001c06282571ae6088410e8b5905420a746be8d771b4236bc6d98da71b4a010c33e849f262e241c8b8919d089e09948f98587066a366c02381aa9aef001c06282571ae62d6414e8d7d07aa0f8416e86090c06143c2958145053a095c6b9860904420874111821f088200b405280ab15a614bc09882e91af6204c24f8d769afb36ac73b8e9f1d36402c9fa86a10ea619eca694d7b9cf638f473f92491d1e4eca6bbc2cd1c852d6600382a5018927ae6d582cd201524864f58da68b1f38d42128e14818b001c1f083d507b6088c10f892105ba03145ac858f05fe04c409988b519ef33dc6cf48b595da27622c7c0c50b1e22d2648c6090c06181c6d482cd26d12d66062858f116a384c1788e2a916b14a470c40c587aa0f8449082dd1c3e001c0638b59018a37bc12f854d059a31749d9886b116a32449a694dc992327e46b94c5d9b9e0bbc72c454d9c720bbc6e040c59c3e2d640a283db07c20bf41ea892105ba031c304821d0a9a198433689d713520b340628e391b82019c297810d107e21dc62e8c8f9c724c64721454d9c3e2d640a283db07c20bf42c783d512420b7400380c70c12088430182231ae6143c648854d005a323c57682cd1c7a127c7214aed814a2bb2647c609191d35ce1108223087e012c0164c919c3e2d640a283e10b1e0f5449082dd000e1824110821d0c06088c287854d1aee00b2647d2f50a5d2d661f0858f07aa248416e8e1f000e031c30482210c06088c6d48da31b3211042978c8f005a012c2878da716b24bd428b8dae991f387c1ed83e105fa368c6cc813f05de055c4a84b598c12180c2878da725ea127c6d7458f8c1211bc296858f08de0f541f0892105ba387c00380c70c12180c5ac8ebd191e32442878d730926122473d4d73828a08746b98d7781560294569cb2915a6034457a4d73828a08841118d73005932460a282210446012c0168c911ae735cc6bb82cd0162252a6bbc1450446087c7218761016204c439e896a9ae7279c67bc2cd1c21324624984911d4d323e06386f707aa0f8449082dd0d1231725acc46f0c12368c6d08b591b5e097c2954b59892629c69a793da934f19b4390458f87aa0f8449082dd1c3e031c3048603087e197c335850f0e3a1d2c2c78da71b46122435990031b664bd47b48dae8b1f269c33583d507c2248416e80c70cbe1824301843f0a1e1c7470f800707b650bc2c749eb859a38f22c7c43f0446087c0988e1709ce12242c749a78c1211bc29649219c3e088c11091b30c12180c2878255000e0124016854d1b3e088c1108255009200b48d98e17028a139c24489650b1f02c4538454d88823862225c3e107b6088c10f81310a520bfa18fc2dd0e3905ce2378ebc82df24849e340078b1e05bc6c2831f1d12018c4d3927f1b56001c0b986090a56112c9638e55053e1534805444b8b1e0c7c0b78e891b0a001c0b980c707c208841ea8223091e097c73b91b305b905be06380070b1e0c7c0b9860907c208841ea822302de1384225927f134e14ac97a82dd2366531c14f89eb09ce39d4537d2c71ca127ae6d492c71b45269e110822329c246cc4ef444b82de1384003858f063e05cc063860907c208841ea82231ae6139c6c091b305ba29ba0b7c0c7000e163c18f81730d1218241108603044605bc2258d7b2366143c6a88ebc907b0ed4157444b863e163c304852b07aa0f8412e82dd018e001c2c7831f02e6097e3448cf682df031c003858f063e05cc34483e104420f54111816f092a128473a91b305ba097c67b8e9084bf1824938416f8b1e49fc003831f02e605bc6d480630442088c12f8da12366277c6d38375811e20a48b892cd0899097e03180c70d120f841ea825d006a0b74047882b113e205467b8db282df) (q (ReplayFast.packedGroup 6 0x48ac33c8da50fa236d23e4c00700b60254047882722764d8c17886a7012a486474846fd800e016c04a8daf1cb23abc01894cc8527245c1498ded1d190a4e24d86fc82170164290800700b201ec49d80950f92042c7468daf1cb200c4963410b9276016414987c91c521bdc003805b012a042c352921908ea277c01888bd0d2636ac44f87611f16152a085c93b000e016c04a8e890ec2042a3e4c9a91d36126c74447c79b5e36746d18db7093623c2149c2930062367a149c095000e016c49d805900f61d2c7148769021623ec6f692c71cb1042e7468da91d1200c425693ae80b324ec003805b00420254714860905261a5402c8e8d1b9236a405c86fd2642209c89d883b2632394c03f8dff021604341798e910dee48b414787c90dee016c30486070a5a1f1c38c85d50aae15447f346fd895a3a2424384a71b4239d202cc00700b6025402c849b0d4a1bf4352849b1b3248ec6d348fb8d4a126c04a921891df19ec2264059800e016c04a8daf1b9e00c46f6808f104e44ec02c8e0500fe3964042c6b311f901667148dcf1b5e001c6f680591d5e1bdc04a805b0062023c413883b240a02e41498695127600840438609035e23bc0428eb3245a1f1c3e4c7690a591f1e37b86090e3214b42a887c90f8e155c7f3810a852724ec003805b012a38a4a708917011e20a48ce82931d1a32444758e3e85270254a708e291276245ca6d8007010e0acc149807f012a016ca708e291276245c0478827240a20a48ce801f1c8636bc6e78e0527ea4f9c02c88ef1cf61a147578eb311f63ac248bd22f1bda3a346d484ad094e3a2473a8917299137b624d84991d4d37466e092d51c8d24ee0038087010624ec1594b5989664be249dc00700fa020c02d8e2916b214746ea8dd11bda374c6e78dc31276371a6f6cda7104e20bc89d890d1bc6248c9c58eae9bc7396472e93171ca137562598da09ba338a42438da113fa36c673d84a51d4d2d66003809516b2532c74d84ab1d4d2d6603e80810106016c6d88daf1c0a373c72c8c5d16b136c602d8083010201f408486091b6214ba084cdcb1c0236ac72a8da7006202e417781089b63007c71486f70d2a008435f867300fa0204041805b0ec236c46e18dbd1b321a9c018808f104e20bc89d890d25161b446eb86790f0637526d8c0831b4e209c89d93191c25369e9908d9e9b4313ec8d04d8d9caa0bbc6e54d898e3215442964d8788fa1322395c91b0e552dce2c6833b16e5361698181c09b071a4c21f8e41095e095c30482210c06181c1118055142600b49b4807f0d4a37dc0fa85b31ee222fc8ca91ad287611b427d84ce87171f2c1c54d8183a6083a6bfc503248535f60a480069af70884111866b0cda00b26b9c60923f51ece3d9931c99ef07ec8c74cb98d0a0cf48094b5980624c8405c81098212209a576c2ef03e60d7c9f8922904fd2b4e02884fd248529de1f083d5043a088c07d80ff009e0b7a515c48f08e9286e9659386942708841118257010600b2508c04d0201283e343804313d7489c8ff49e983e6024a4ecc061011d195624f8f8c8213094441d913b050609fc0848655036e20424d5c2ef160926a624a8a1a92bf19dc368477fa9a21dfc73b494f9d3e4a9c72a4949a266109a49ec5e10366380a49bc6090a5d24869d988b59d1e0c6a442d30f12791d7e2128db88cdf0bc497e92a689c74b6c0c0428589c621f2063c8f30c6903163de85cc8157126449b40a583ea16cc9fb4095800e367c09b81411b7e01c46bc4007818e001c0528813012a121c26284bb0156031414e8d9f1c2e389c70c8e13026e19ec6c88dbf0a4238aa062c0ab000e029404a84c5090e367c45a81370a4236fa055c007012a02c405583e104420f5411180c5005a095416e8cf7129503160528007012a12ec0638813016602c4262848707c20f5410e89451292367c70b8e271c3219ec06282dd0ebe03444a740c587aa0f6c14e82a71c2610a470a806f12ba0e4c1424095818e001c052881307c20f541ed8095018a0b74136826b04d21c3c12a82ab054e199c33786730882221421487090442088c4af8a2b14b638540568395131922160638007014a204c1ea83e1018a0b74135866704da095433780950e1e19cc22082a705561c541ed84290e1229dc18c8a5a818b02540638007014a204c11083db0446031412a869500920a74155827b005a1104442912f0e12296c18989e8910b1104409822104462214384895e910b0f841ed814d0ad636fc17e912f0e12384c1778cb8818b031c00380a51026385c00380a5018e204c04a8d9f110a13841f083db007a384416693f510ce20dc73e80c4910b13843afce111c2e0c7e02186871afa4fd2062cdbf1ba2148428f82ff054a221204ac0a5018e0f541f08007018a012416e831f012a204c1ed8d9f1c561d7c18182ff0a3e0a9438488b48ebf012470882cd1ba236fc09b82f315d90c7e0638007014a03140248689063e1da43af88b59c4e367c70893a71c551d7e05280c7063e1da41ea8007018a012434483e105ba204c1ed87090a3e46146cf8e111c5636fc166813705e622d218fc0c707aa0f8400380c500921d7a062c2210446031432f8661005903160638007014a0f8411083d5044626a4016866b018a1dc4155831e818b367c1118221135200b43358441018e001c052881307aa) (ReplayFast.packedGroup 6 0x11042378a1300a211dc73b46fd80b2000c1a386d708821bf45098051009a013c73b8e7f0ea6207c09d851f1b8d1bf602c8003068e1b5c37e8e290442088c3bf91b31246402c74f8e550cfa1f1a3bfce510efe01846e3813b116e023a491c693273922de6f788b68dfb38a43a8801100b6020c03e9243124604cc5ac808f1ca24f3c6e346d7868e000c02c8e29043a088c22386fd0dae004402d807d1246140c28e8d7f020204cc16582d9011e283c2a688b69247248c72a46d78dfa0d1c00186d71353147472a80610a3a14a4491cdcb0276535c49146d78dfa19ec2238347000601643bf8def0dae017445b88ef8276023a45bc827105e44ec48693631bc51b5e6e186d70f8f01848a1477f810e041422586d70266052c35087531caa01843bf46fd868e000c2208059142601343e3813b0dfa37a428f8dba8dfb26a409984411426013c041867b1c52087409d86d70dfa1a843a98907121a423c8b8919d105e162c45b88ef012203fc9ef82cb0a3e23ac80549a98a52147448bc13b1b9522f609d8dba8f8f016400184411426013c026867b068e22f43e38de9262e14746f847c7800611045098059009a013c33d88bd068e021c714821d0f8e20a48b8919d11de22b448b85290a3a402c47582cb2781245e22394be8f8f1104509804d009e19ec45e808f012601740fd93df0a521bf698b86d78c12180c3038ead23490d1e0018059068e1b5c028804d009e1bf40a387610f8e14a440f867b0daa22f6008821f120e24348b8919d105e113c047809300be07ac45b8ddb22462c7a45bc8bd1b15207e10f8e3d1bca19f473f86a10da2241c486919d105e47cc04986a91cca07ac8918dfc8f8f1d840288147009e01342208e29103e38f46f28dc70cfa01740478829105e467448682650da20cf435186a11d023a0c3e38e7e903f1d840a3804f009a14d422080871c52087445b91f909c2056407f82cb122e20a4417919d121a23ac98b93611bbe1a8c989881e922f023c02e8dbe916f087c45b91711062241c047809326c2017402f81eb0d4636f46eb837f251d22f60bc8264903f391c7258e490f8f1bdc3c1869124591bf60a380590dae01341a386fd011e024c03092231bc11bf602c86d7009e01340288017068e000c417890d0dfa1f1c417890d105245c42208e291ca2378c6f087610dee1afc98993611cbe1a8c3488e610f0619ca3e3c82f121a4f6a37ece3d1c7219ec3b086a70da11b5e1a380030882016471482210446284c36b84e10a12051c3e3881f011e20a44139171227647e471e8e5104aa248c016807d0df9207e110822300b6018401682551c711f1e00184411426021c12e82b28daf000c2208a1300b2021c714821d0446040416c82b2868f000c2208059010e38a410e8223000200bc01b80350066284c0a387610216142408082cb05b238e433787c70dae14a437e410b9c7a379434a82d904f60d1415b400380b2021c7148003021600bc01b803500660d1c40f8535117a23ee2848e16917b0874111810105b223ec71e481f810e38a410e82230ea222f408082d91c7a377c349846d0b3e39046c18e49191e4874496410b9c520874111881f122e26a409980fb1afe03e447782cb05b222dc085900a9353245c40f94db135123be27088ef0ea126a6714821d04463a242818d7f029604046e482cb05b2017471f808f10ca23aa48bc81f028e245c4148ebe922f051c7148609043a180c303822322e2467448b8e1723f2138408082cb05b223aca6d9368922f14d40438e2911f7133c283481f9c521bdc0088051009e245c40f84e101d223ec8b888ef1cea1d4471e893b828e1d848e64917809e004416580e711f646744758e1091f723ec45d931f1c3123ee111821f00c6018402e8e531b920bec098481f809e0134028821d043e03fc099881f1052023c049806300c2017c0f58e751bce38fc7298dff0cf64fbc8918e66903f38a48ce881f1bca4b7471e874b0cfa099438e833d0d223a0240fd17129b6379c4568e8a8217207c475400380b2000c0998e29043a051c08580630d4a23ec74f85031afe03fc017804f0596391c475920708e923ee3528e29043a1d4c47d8751248603fc0178051009e0b2c71e867d29b123ee352806324ba4c5a085ce29043a3a4474485031afe2b4c07f802f009e39d41658e3f262e468c475400380b2088410e821f0216095c00194db1d221a843a988fb262e19ec483890d22e220bc227808f0126161c02d805f03d637fc0ef83731cce07e495b8de691f738a411082231cea10fc028802d068e016c9d548f18596040245ec751043a088c37e80fb0202052c3e4c2d920151d4628185091ced000e12b8e29044208741118001005e000c01b803500661f1c3a983471f0a1bf403d802d087e4b746f282d92926040474085030cf21d4473b43478c120874301860704464da41a38e748f8f08741118e7f068e391a37ec21d0446371c6e083478a120a4e16c81008217042c71586a700c2487a085c059010e38a410e82231ca639740318753239a38e434a82d9009e0adc13d8101068e140c72f8e550cf21d4202cce29000e025402d893b00b201ec03c810b05261bf43e38da31ca637e401886a5011e209c9028f711cad1f1e003805900f6042c714893b05261bf403c805b012a1a9c3e480311b5236743e38db31b22))))) (q (q (q (ReplayFast.packedGroup 6 0x253c01b94d68ea308741118e471cfe00d4507808f059620a4080917127110dd610e82230eae0dd4165810109c2153c953936510e5153e71c8e51006a24449c343758cde38e45078e508213153c02c8173000e0254084837500b638a400186891b5200c40478827227624e403d8e53254e3544748454f80b205cc003809502120dd402d80211c52000c344808707c20f6c35c8a13010201f49bd82fd02aa277c04788290f06153c6d18d9d1b322bb46d2454f87be0f6c1c0821f0a9e39446fc8dc3086e139c05c896315ca4f4458b454f8ebe153c6fe87511b791e0e003801f004238a496189368ebf39946e2875189ce26aa2a7c3db07be0e341af8aed0702371c2738b168213016c0108e891426020403e810886eb1384003801f0042025402c8e2900061a2404383e107b6153c1ba86b9142601f417e8155160637bc2f8c6f70f050dd6003805b012a05cc0018e291b52207c018808f1056227c1ba454fa4061384003805b012a05cc0018e29096a36a47458031011e209c415913b113e0dd4491807b00f2394c6ff854f1d2e1fac9608e948a9f1d8c2a74375902a3a420b9c059000638a4110821d00c605cc018803305260dd404a89df29c2366c6d582a91b5a36940ff8093104e20ac4169205113e226495a8db70be24ec40d584e1066a20546d987eb0ebe0e6a2f8c00306ea05cc0188dad00c60254a7082a91b4a07fc0498827240a4ad46db882d232a44ec7148059052636ac00385870bde17c42d986311b3a36e403c807f0fd622f21bac173006a3844714805902e600dc10e822305b223ec0804293806a00dc10e822308ee277c71e8503052505ce0318059000638a410e822310fe0dd40b984770a0635fc0a5810102660b2c16c808f104e48146e88a0f1b8e4b5473f417382e60dd643f846f1c52000c34486f70eca1c6438d84e10a06142416582d901de0dd49418aad14de051c72a8a1b0ea129be0318a0f14dd2ab6111821f05f601ec0984917828e245a1bac063201638f40a3837493fb385c5078e109353008491c49238d121bdc3b286091b1123c605c93d290ff001c0018e29103e05cc7148003000e207c0318095011e209c89d805908ee21fc45e8063011e209c902829f1ba220a48ce917108de0a8c8b793851d261f3c6ba8d8f27ea4b3c73c48bd88de45246f793e890ff018c04a808f104e44ec003807b1c564a9c709481f803e008434486f70d6a1e0e33983db07be181c3da87f30fb21e3236bc44d22ce47fa23bc4bf25f10d1e27088f080b30044003804f009a0144017800300b20d1c23b86d70f060a8c40f8063124622f40fc89a9012221fc41392051ba126a673f8dc702764de245ec011000e01340178df1117a47da491ce6f1b8a1aac9da487f8f8e07e494b886a903f39d46f38e3f1b92399c343813b27dd1e0e10e8011000e0144026805908ee38a436b87830c1214ac28180ff0596013c0178e231bba38448428e168f0718240a5852a8daf00440038051298d11de714878300050d1e23b80590022001c71480030dae004400380511ca2394c247802f1cba0d1c35593b51b851e0e00886d7000d11de008800700a20164a638e2900061b5c23b46fd8d664a4a23bc27d005e00441a384771b92400c6e9447780c204ec04788272276481495392371d210d1e1f083db05fe001c111821f1d7a052c09840598022001c001808700b209f423b80610d72013c0268051005e005c00c8e290d1222041a386fd1bbe37a40a3808f141e20a441382cb22e244ec9c392a709c24bd46f846fd80a22204030804f005e38a437e8829104e45c489d92a70f06051c40f93cb089a390475484e1141e0b2c97a481f809e38a434386d71c8d1e0e805939b1d311bf6047931d028e3a6236bc6890dee1d9438c80f50e350d1e44080611c52379471e8e771cf20d1c0a3931d12064f144138e7f1d0244ec37b86730f063a0c35888fd0a52371a02cc0030022001c027804d00a20f841ea83db0c060f7c30380591c261b5c25c91bd0a3e46148bb82a30f8a0d342e885a303a61bf440f8e3d1cca1c9c43f481f916e207c09d8dcc916f07ec8cd46d79c2601640018011000e013c0268051116e051c15186d6916f000c0088007009e01647098051005e1bf4151881f03f6024c414882d22e2467444c88b71cca4e6c71d48b78022001c028804d009e1b5c30386030b4600bc45b8e3d0b164c4c72487d907aa0f6c301842b0c82393421286311a7922de19b87c7270a3a043ec93bf1d0d207e73c8e411cd61f2634393ee8f8f1a1c998477f8efe2ad40bb8acc8eff05fc0bc8aac8dfb0044003804d1bb91b5e73b8de9201639a48528e9888ef0044003804f0442181c10f91bd055e0f043eb83ab03be174202cc059094a395c25280030022121c94c8007009e013402883e107aa0f6c1ef88810a3a147c8c2917705461f141a683851b9a39046f58ea91cd6074c179833703f22d8202cc011000e01340288de51ca201641a3c1fb1cf101660088007009e014471e804d1bca000c01783e107b62204151851f230a39946e39177066e4fc41ac93bc800738a402c8003090e141c4fe800300b238a424385071b61042e12a804f0059000e7138059010e38a410e8223000611041a38477005e00dc01a803314261d44085810112461f2223bc3470006016436b86fd1352) (ReplayFast.packedGroup 6 0x9ee02782d904f513d627a85050c150dbe34893cc86db0dbc1e3836c8dfb00d433e918e8ccf163419e81808c9b01849b14609a2e246745c9458f80aa23422a7d36d097a1a34908837526b915360218687089d112e34684b526f6020c976929906eb187c26b91b0868f01cc0b0820503c9042e110822302150a4e19e82648213114c26840a1a65a0a0a04ec5512505016e03c81e8801719ec25191428007000c6bc800b00b602560388d7c80b738a4005805b0132121c3c186090442180c11180070526141c32180950882284c016852f1c3e385c1ed83e105fa127c24e8ea71b9a395c3b282ef142e150c50c4095812a3a2c744849d1ce9025604a8e79092239da04ac48b09123a6202dc00b0f0638a43048221044602640038293016235dc6df83db04ae52ec50582ef1c25002e3c18e290442088c04a80070526490c284800b04ae00b422082a50c99002e3c18223043a025400380f9059638a4921850909c21d7c0058487043e016c92b844b05d21bf42f8872680b7025400387831c521d7c005848724861424111821d01f20b2c270829307c208841ed82fd013a016c2a6895112a600b202dc00b090e38a43c18095000e0a4c3af924309c21424111821d01f20b2c04e805b0442163c2f88441097a39ec73b802d0ec225aa04ec3750be20d1a04ac0a10017002c003809507b601d41f0807105fa153c08480770c0e01cc2e78e29043e31743338709013a2caa384cdf905de36f2333c7091026363424984a91d15153e03b860700e6173c10f8b0316122b7404e893d1565042600580071c52207c03b810880171e0c714860705261d7c283854f0cce01dc03a807100e6173c005858f0e121ad4a74458f8446087407c82cb248613842f887508a9f38a43c185070ebe0a4c2a7858f016a19342208a1307820ac2326d2431c52088c10e80f9059613843af805b0e121ca47218e7b0be31a1c326458f8f0638a41498d728a9f1e0c71485070ebe0a4c2f8854f103e3af22a7ce290f060a4c3af8507044608742f882ad054a08841ea83db0c060f7c303821f016a07ac2a7802d0b1e1f643e985a1069e17341c181ab03d2083a2c7c3d507b610ac70c8e231c3e163c2488a5a8a9f153c1ea83db085638647118e1f0b1e124452c454f9c52087402d85070ebe08841ea83db0c060f7c303821f0fb21f4c2d0834f0b9a0e0c0d581e91272495c174854f10fe20546ff8dfd1bf2382c7018dfb09164b8a40ac82d102921fe52189570a8e2932416c35f06ca39c240ace531cae39447278e611bc2124445845f18f060f6c3038077090a02d43de85d10fe608143ec8e231c2e387c7088ddd1c5a127434380430be11fae07787188f07004402280068ebf087411182d901f11d4673a8e512616371a394c21d044603ec27080f90596182411086030c0e087c394802d0ea219ec326936920161a949b38761120a25b41a39257202a4eb429547518c12087c73a8e771c7a1a943b0867d0da225b44828375202a495c72882fb0a551ca610f82571272495c17486fd0cfa1934393ce750dae394237ec6090c06181c9b48e390daf01bc37e464d80861b5a2f8d313067a428a2a7ce5520163a8c7348e011d123a8435791ee86eb39dc09f8dc6868f402c09f8dc08527053c6bf417380861a1c8ff41098c1201c4299405b843a088c07c80598e2a03ea001ce2900060164084805b298e11dc75c405b800638a43048173000e01f42f8852f088201645098e290006042423b805b1ca2129472b405b800604242208059142605cc04a8007010201f471483db07c20bf42f8847705261dc41a3805b06ea0aa41de922f0cba155c585437586ea129473f872712050dd67018aed1cd50d1e6e384a51b9905ce2208059142604242438e290a0e0d1c0b9806100ba391428f8dc2868f11045098133028e04ec6bf8dcb00fa112a0b9c109090e38a428381730a3e22020b9c109090e38a428381730a3a22020b9c6090a5e04242438e290a0e110402c8a130006021c10e82230a06040416582d9055e1f7c70b84a51cae3aa43378ea90eaa3aaa084c0591c52000c1f08221043a0f6c11181090ee211dc14981730882284c25c851f05fa14746f78a0b199a00b402d8081068e140c6bf810102660b2c16c89fc868f0f6c1f082fd1bde282450683df012a023c4148827227620ec1a392a70eaa368c6e18df91cc623c43ef838119610d1e30486030c0e36cc72e91a527aa381a084c10902e705cc70c4109821201640018e290882284c96c864d06ea112c099854f1c2e11045098223044200b412a8347006e023c413913b254e14a43a84347868e39422a7c0611c250dd6220805914260dd4030805d1b850dd61ed844100b2284c1f082fd122e088c110864d005a09546bd8109000638a496c83750eca153c6e38e5105de1bc4505454f84aa000c71492d9088201645098037011e20a4413917122760d1c2a784e1270e11342a693e48a9f000c71486890e310d1e10e82231c72153c1a38a0e8c9b04240018e2925b2110402c8a13043a088c02d808100fa245c2f88def06ea0b64154810109c21e0c01b808f1052209c8b8913b123211344a7875f0c961f641418e631cba19343b187288f0737f47288e7f1cca1ab4915475f806e113432586830506397a2f8c01f0d72110434485f086eb245c3a883751cee)) (q (ReplayFast.packedGroup 6 0x1a641a8519b8c56176c8cd522f833e44d2916c85f079948ae15882b900ea46326e4c7f91b91429e2aa90a6a44f01e40ef51f9882647e2911c8031d6d487e2fd85bea2b3104c8ac521d8dd61fa290dd257002249d290bc4e51ae9205e40b8090a40f104c403842aa3f7156c74451f9900e39ba84ac6b52129454e8a98426a3df15cc83051ed8aee27f631589fca36718548d951d7a4ae004492251d1839209228e6c61507d246ce0bb822886870f741a182dea35b503c21551a58e7a0c02705c57f0f6e1e7c70551a38e1a3804339519b8aee27f28c7c3270701461e22490cea30b07c476c405980b20b728b7c24b00f244da8a7c12b048d452e3008532a293135c299512380e6077a851c52d250649da84ac6b70fed423e23c852aa10b011405a50138a52414a7f3c0130261138e2c684e2903f23ec40f87f49fab222c4274f8d82da0842741c24b1d0644da7c5c1f31e413e1619387bf07053e0603981e49ed301e48f64ef584ee240a75fc01503c93af6207912e9d770ae4158807524a53ae603a8fd49bfb10746fe4eb78f7e24da759c4470b253a5615f841b1d293ac62ed914e9d5f1f140ed83849d5b06c41b54dab8e7236aa754c0f71d1537363108dcc9d4f1ce47234e9788321f2c74b4ea381ee3a86311932e9d3f4d4c2e74e9d8ffe39ba74dc4010726109a49ac41f12693a663e587f69d2f1ce43fb4e958e7a461a749c08705713a463d283529d1f1e940cc83529d1b030c74547c387ee1f0c1a64e8b84d20b82744c6eb099d3a1e18c8d709bfb1d1c3a08dfc9d07070c0954e81861a337a73fc7a304e20d4a73dc71505c11416081872d0a0939e613483529cef0b1c7004def9bde173a37fc4dd0e7e1bfa73ac479099139c63d591c69cdf1ce43fa4e6b832a0d32734c3e90ebd399e09c90609ccb01aca6f4e6180e201e41064e5f8de21fa272ec4790a61396e053821488ff074423f85d29cb317fc30285149caf096c6ff4e558e76040a703c7491c0d394e30691469ca30fdc13b87a3069d393e0e493449c971fe4a304dfb81ee37ea724c2770f460d4a723c7ff1de9391637687749c87070ca16412b825649ca720c7ff238d38fe3fc91c69c7b1bb413482b09c7715e4942412d88160912093c12d024d38e61108329229504a637387a30fc9048e09481229c6b09d40ca83528337066ca554dbd820e102c6de4e2d80ee0842715d25700224952713c62112c138660c4819b005936a637587ff0f7e1f9a377c6ef1b51385630f8dd09c270fe492c4935926a01ec89b4e118c1a25825cec3dd07a60f846f54b4b973a06fc5a54d1f87ba0f4c1a74123824600b2617c18500592df65be8d1f036630ba705c32b0f19381e20e812f231138163de91d09c03137437f4dff865200b26fec3f72296455c19586729b67187c2298db30b4137ee311823a9bf3030c11d4df7833236ba6f8c5750b7d37be302852a9bdb01442684de5a24e379411c4deba2ae3e041f14de9880a10046174de784fa0db26f2c04d01f9378e39c86eb0ffe1dea6f0c7ff12310d563e183549bbf25248f14ddb80a211b26ebc02303c9374e3fc91789ba3114c2864dcf883e1fda6e6c19f0475372e3a3867295cb18845724dc98f7e471a6e3c7ff22f1371616193809b871efc9864dc1a27a4c8a6dec62b048936ee2a891e69b6f1cec3bb4c8f87f2323a6dac1bf0c56090a6d9c6050a1936c60cc85a688ab115434e4daf88a6169a6d6c6730e6a0a5c1c147c387ba0b9239ac7b90f8619ca397c72f0e6a19ca6d5c55b0ef536a60598da784d20ae26d2c2bf05bd1cde23c85d28e631cc439b86729b4700fc9e24b1980ce2c62333c03f0ccd22de25288b695db0184576495f8d4e257a6cfc0611d39367624c8eb69b37128c94e4d998d0e4a426c7c6a526cd145e24f851694df123492f471f80261c7a52dc62114dd284e26b8a5a929f189c4a7444b9426112a149c68505253636186929e9457018c5154d8b883251ba6c4c581290d360e2bc947a8d5300cc3544d7f87da505a6bec3f7285135e601f93c69aef01849cf42bd8082425210dc0672579057e10d815e84a7094c15e487b84a621ea584c3ef161123c630d88f09aeb010c9c34d7380de4fa26a8c20728cd32461fd93fc991f1884a064c5d87ea08da13dc69504f5163e34b858e942711045094b6189864d72595c08325352c7e02b9278851b10743a3828d22b92c5e308853d0c712c2630b94c49607185c213915329892b9689382390176460a0cec19d04752b76144926e8ebf185c3af4ad3883604bc1234aad8d86171c2424a6f833e1e942d24a5ba6de143a52cc0eb28d529360769484948706c431e4a1b8f7e0e12506c6270c2618da505c73b0ffe040a504c61b0aa619024fed1d70485277e29786010c8126ae1fc823689c702e401c84e292c718ac0d9824292af177c2f94953823e44da4a7c5d7229d24f620a93f8926f107c3f949238f4a50da48cc7390205245e17f83030176507a481c3f7120524461fb83b704d2240ea0a942891f71d143dd87ee91e3135c2a9851291a31ef43f148bd900222c63de87ee910301ec92947518ea214ba43fc0550b3a50ea416c6230471207e39f8672902b104c69847838aaa4cba3afc0cb04551d4692b807d0a551ca637687768e4f107439d87f08e131eec9684505883e040c3f9873325a1) (q (ReplayFast.packedGroup 6 0xd561aa84668d3b09dc34e51a38ce60b0c8d1551f8cb61212a8ec13702763b12a8dc3ef0451546626f852caa2f008c00a80fcaa2b058c0d2550984aa5422a89c61315b554463098bee9b9b0fe46e653778afa4ddaa87c4a7219d2c0e1f78b02aa1b03d41aa851086873864893427587ee09d471a83430699542e1f4822aaa13096416f55078c22183c69955058322085255fcb2f0bd2178c55f5503969217a461a54df80c629baa6dd4df29b554063808002a55716049554bb9aa022ee41868bb2aa030c4c1848bc6a9ff468423291d50d2e0d4a347c68b0d1e0d3aa7ec68d25d953ee3078d409a770f9c609426f84de01541a94b87970e2e142ef8d3a970f17942eb8b86a9f353e45cd85df1acd53e62f285d7173d53de8bb82b4a9eb184c308860f17e10d5602b835486870fdc1a154f387f2395c1a8834f04aa3862a78c6c50b99533612a94cca9df032c5d242418c52208c12054ed92a2256c502830913c52546a768951060e252aa76c313061a275a074c0e9005953ae20c8380a6ef0ca49bb49a78cc2269a955c329255553a607d94baa9cf04ec09f8eeca9cb184c3088bf6a9c3184459a40138026004409854df8a6e151459a54dd8a7e349aa6dcb2f0a7e353aa6ccdcf083e4c1c12554d78c26183c5fd54d5879e1fdaa68cd151b6a351a617c04d185d533612b82aea997214458454c98d2611926edc6931bb53b0e09d81371d85531e53b8006a98b0fa41f38bc4a97752ec09c8f43026a3bb209cc139027a3b0aa5fc859048552ee7bb8f3102863b2aa52c629294a090aa55c0cd01922eaa1bbc32706ed529e313863686ab0fdc028805506a95276a4e8f4302823bb2a4ec145028e3b0a2c2c4850cca16128c7c07900f6463aa49c0cb1771521e3088c4ca8df15e48d885190b9d519e3088d38a8cb0fe410e8dffa2ae37fc1f1502185e60bbc810546187ae1fda751c7150aaa3a8a41ec269107920b6076882ca86f18a420294358c722164122542988162d6aa10d0ab05e24322a0fc6110c1e3572a0dc56301d6056aa0bc629080a529a258c5e9011215142584b51861a0c4c5a854158c4e16ea6ebc01b1bad503e95e92c51b69226e205821911354a763ce929ca81b135c077855723814ff608f92dea7f3460410a53ef8822254a44dd1311116226c11f82f506cd2df60e78295070d2d2e5a58b7c9d5b102475653e98d12457a8b3d1670f8d360e3108d82a7cb024443291fea7bf188411c49a9a73626a43394fe780e23f9c05a52ad87560a24956893ca7b701fc8c6522787ea506a0b2c16507c5016e9e9805a98a34f4c9134b4b98a22d2a32fc65f0e3139fe1db8e7ea7ab03c41bdc18f046505961bd8164a7a7008c00e8130a41f258490749a99352009c09853d18a52148426353cf8d2e1ea20b2c1650f120cca9e3c0a704e60ad294fc32308124a7a9e2c3c104254f0634887a8846b188c0c7823485f3071417c53bf8f4a50821d7c3af28c937ee1fd8dfa833b18841fd80f10339458e1f994188cb30c8c8b1434187ca0d0211ac0f304690a06128865905014cb69968d0aa77b1edc2bf85cc85d70bac1b351d182564744016529b8d86483a756c85d111e3a1e19183911d593a0694d852e885b0fd420883bd0859358e6b18ca70e0635c2453ce810ffe3a1c8b943698646100495b88a706d13a068bc8e80a76b44cc95b53af87560e0a9d6c26d05614b661e086ed056d3a0674092d8a7571ce46e7539f85ba1bdc34a8718a5b34b646a4516387da458c95e539d81c60b929cdc025003e04c29cac41926f61cfc3fb538f8f7a4a829c5c7bf0fed392e20c8e4aa7131364305538787220daa96cd2d927070fcca0d537b8ce61cd43a287f6a6f31f2c950536f8f16160419953698ff2502a9b3c32f07054d96144841522b94d8e25d80b48b07160c3c64f599eb205140a38ec8a6c30ac495cd2b9055d3d667ac81411e354d7619883e2a68b008c00a80fa881b15cc29641098de204221d2c40d07494cc63be85210eed4cb61c78d22a6530e548a98d7ea64f09ac05382b8a2c705fc8b15313808a03ea981c32d07094bf63d588e8a5f31f2c98651cb89321acc8e54e9988323a62973c7f9249d4b8e37882b695bb24f41ee8adca5bb10643df91dea5b71cf4a4e523ba476214a96ccca725a20c4c6a452d58ffe3ada17cc32d15b902f617c80bca5a3200c92752cf852a0bf2920c79d24814b3634782e0a59749cc30291e6a5871e843ce8dcaa5831e843f452bd87da18540bf8228a56f10042134db5881236d2957c85104514a7e0df862b06d650d4121442b881e10aa8b1d16306814a763d086728f37009400b80fa8f2b013c026834c8c9f1e6c32787949d7f1b6c75f80fca53714cc23c8572a52f1be42994e6b8022069236dc01b002203f2265c26f1cd511ee36d847b099547f694791fca52704bc56984d70e924c34948c52f22921544983528b8bc2350a93fc68f0d160d4a93cc4791d3d49de3488720a34b04bc8d24c51836a06c4628527388a645fa938c25904ae0bfa932c4dd2361497e19387a30f3e36b26e5c7431b95497630f9134a4b3013402783528593187c8d840bd817a0b220cdc62307f2066a924c5810c15490e42e923b9096080a2cac78f02da1652757c39320592a0e20b8eae95032a04541802c9c271e94709522f8f4a18849175239869a) (ReplayFast.packedGroup 6 0xe5a017c7d320da1f4c017849120a500be00487cf0fa60c9401783d51d4a3aac72684ab055636521eac7d30f9e0024192802f090e4c1c1c095530a9e11ac790909f03e64e8c2c3839706760f547e6446b8fa61f3c0048325005e121c98383812aa607dc23584ab20164e8c2c3839706760f547e3446b8a9e1f4c3e78009064a00bc24393070702554c77e93a30b0e0e5c19d8ed907ab1664235439786be0e5c44a847722761942192d117220e3b04255854f1e5900beaa987d30012121c983838106be1ba419c8685064a0f542a7802f25da161c23b839703ee3e2a23bc897112a249489d954c87033fd47fd8e0d0956153c77143258fa61adc3e787d70dd2121c13e825d2aa60c9423b835f070111de21f826f06a60d3c97684690b320f7c3c4861f271219ca1c0d5530672121c98380090dda1ba43eb87d308ee4db401792ed08d2135c50486030c9e1c1c2ce83df07b60e02383d56504222ddc2a18b748c9f43f478d81f72ab5180e6748ce519ce150c2ee90fc88ef554c19c8009087e1bb424386e90f9e1adc3e987b70f8a171c3398ce908ee153c01792ed08d24c1426c859c805f00bc02a956527e511de3018ea50c82150c673432584ba4c1c12d801f002e121497684690f8a0dd41ea8ec11c1a0d3c19c835f1445002623b80090a3e121c98393972aa61f5c3e787d3064a38346ec864f0896398c3838d9500ee001a383c03115d9193e7558e0d03ee3b04301860704de015402582111be616945b94325890e002435b832500221ef424244778012147c2439307272e554c3e787d31eba3d946dc8f3f1e6a153c0fb80651d9211dc7a7829f08963d3402a813b1b463cf223bd3970fa63d74aa9848700124c1c79f81f71b721f3c7b2835f064a00bc02b93f31e990c9637487cf0d6e1f4c976846908ee13e4279859d226a46f400f851d241d00269cb86ed090e554c37487d70f9e1f4c004832500960aac4098b6125da0b8427085870c9e3d947aa8f4d1ec63d3c19c86850d660b3c130886310ce21a489d8915124e35cc10d87971e6a195c0a68707086236341888af28ccf3e6c0fb8f6e8c9f0c9415587d30c9e00ec80c464f8dd2121c192804b25da1f4c3e795530cce41f42c3864e8ccf0aac3e99018864b0c943e9906d0932414a211cf9b06e3148488a43258fa63be2006c21b1cfa20dc4394009a72e121c152829f2ac655ac004805525da11a423b858709c2003477c81ff20d900360068035270a219c4358837105e0c9424c80631eba05040454325806a3d540a082cd2402022a006c3390d0a3b247948263059a00ec433886927e6245441b892706b239f43cb8ecf0cae3fa4383874f1e550026ab28fd3064a002476c8ec900720a4c9f98869001a422a004c03500124e12192cf2121da3f347ae80632ad100362008869124e210c431868504fa1eac0048d931b2e3b6476484230b1a199c1668797001a057419286571dc60dc4362888d05d221ec40d400990d620bc43488431b3a3f147aa8667028200246d1556ba22e3cb424c90f0aad305046d15567aace55a4876849521f955a624c84ab21d1559e7908f1b09223c4aab2d5651e4207f476c556583fe07e47e655639dfa427c24c9092aa7754ec87490cd093a43b27e9c33706723f4aab0c4a5006e42f45768ffaaabf433425290ecaabb3e6c2528f94a1ab43547878f21093a3c6a86ad55d0956129486a555da1be128487e555b806a4fcaaa8d5511e42123c86f555189161264787553baa76437c24490fcaa7711bc2489550a70354ec84f520f8c3e483c9c083d90fe9556603880b4a62b00c498a5557806a023aaaac05f0121554e3e987d7206948d63599234aaa3435424590e8aa9f0ce41678260a187430c872908d1fe242c40fb835f06720e5aaa6c7970ca64baaaa5d097218e443caa4c0432709193e19c864f270948ce9198264aa8f0ce486e55458bae28326a6c61b28b52cce30286010b412cb66a68b2d0a6e2cca6a6c5450a7e3532aa1c61f0b4155062a18549165139ae00e8e6aa35b0fcc8d64f059e0a07fc25290c29e0b3c3c782848b03ee3c4c9838ee2aa7f123c0f990ed260e3fea327d2330c9d54f646f8634aa77424c245908ca64b4c9431a553983621024a5255378c3244d2a9ad2c5048554ce6bf92c512c554be8ee85f2a97310743f8547b8e8a14aa9ccc3ed04513e161d18f849cbf0f0472f4da9874636a271ec3b71c794d76310947a9b3b00d46ce471f843a1c7a73bc3e92a5d0be61d482f89c87061c7214293807e0a4a2c1c3ed29710cc619885828e871d0c73b43e187c2000c38083d505c54cee01a900a90df01bc437527180864e6248bd271122d3f0e03c8fc2970b1a8499d4b81970a34a42f28b80970b17a42f18b84a2a70fa48a94ef584424d72345c68b1de93c7634684b525d9127e784849f1e3954c61f7822aaa5f0fbc6464d679ace35542eb8d529acf17742f18d6694e754bc53a85d714e53a3e1dc8e8eaa5f17742f18a8ca2a7454c11552ab830a4aaaa96c69708d950a60839428aa5710144b1520d880a4832a94c1070259549e0408484aa4b52fc31c552399b2175c66e55219a82175c6a34f3398aa175c6274ecb8c52213c428913111ea091409f86389d873b0c76581411e613b36a8e8ecd02823cca6edc5091bb5539ea738ecb028e3dda34ec7a30d39)))) (q (q (ReplayFast.packedGroup 6 0x2a1686e8f59221d193e19b83391f9608147fc4435829a10c47cb875b14cd0a0679f87d30fb219ac15682a5055613fc79e843f0c9e1acc7a7806f150a3d54438919d0502422486090dd0d02553a140c66b1e7e0a9415687d31e7a13fc15587d90c9e1acc7a7806f1eaa21c48ce843f150a10d433f8f591f0e421c84d909d0f020d84290828121313d6616781729eab4a9c1418f55247a50842908f909eab444c2908f98950b436484b9073218e443c0218a8524793d3e79e84ff0cd63cfc15582a5055a1f643e9864f0d6610fc10d8871233a3d3caa590d89e9f3cf427f866b1e7e0aac15282ad0fb21f4c32786b3043621c48ce843f1e9e1a0416782611e6a551c8604f4f8cd63cfc155900c9e6b0b3c328464f887e42b48559083216e42e485d86870086193c19c87811e693d360a780b489ff110c7a684ff088a1c04001860a9e9b197c79fd063087e3cf4246903a8cbf1dc432f46678d42199a79ec44120913cd643489270f25295e52b8f05836206d44e44ec18882398e21f903694c3177453047058cfe010c16787050c9d29860628a608cd710fc731866b09323a962458ee88cd711047528eea8cbf19ac32f4ea59cc610fc22084a5206d398e220843f1c9b40ec824848f1ddd370631484092a492a6637584c6951f3fac8194a8d955615244ba46af8886111423bc63f0c1511ae220846b0d5e414c3ec80090fbe413c828904920521e042528eeb0556402419c84768d5f11ac24586af20d92a1689e93848d5f11ac245848f00121f643ef8eef20d241ac81686af05560a94806901f008601bc1b08dc1270911ae220843f208a40dc3ec80090fbe4104821903b204e1e0435784991dd20a9480d806f06c24c8c43a88cf08d526ee50189bb100636d41828a1488570fc42154a7f888610fc30f85690a1d031622084450189264e06593fe931f110421f896d8de202cc266496792da2a3454c85e50a92259c4ca496d8bae177c54789930a92259e057896692cb25b453f8a850bbe15244c780af12c925b629e853f153225b42ef80af133537ce39c852a9bdb01146f6402f8d0200ba020c0410d0e459c22844778d0a010c9198476811704d40454dd980ba04f4256808e9b47017c6d149eb80c600d44f54db98cfa1b426d1c03503e602426cbc2091f010c7e273831e807b19fc01e4ce599ca418c82a84932091364e7ef8fdd0c623f922d8c5b11fb616d482845b18b6616c47f1458b8b163ebc2c48fbc8b1716342c5904099cf1a043274ce599ca415c24b904699cb12a4248904a996719f46c74b7780ae1a6c8d747978d4e051c3b0879696eb0bc43264b73828201849be4b63a54a45848f846b780d24c7a01ec03d0d6d28ae0fb881c93b30d642d6834692bf45b431a494d8d4a28aa48ac063006607e4048490f921e4c6244ad1a9012521ee0a3854a906f4bcc048480d869609ea3d8c05327491e5e368930f13b11e263ac895e8e0f110494d46b789d61132341c4a72751199e33b894c8ca71f042e6428185e21bd414046518d66086c89e81728c9f0b3c8ff40a180ce0bbc050442b901a0ecc2154603967e1c0c59a45c78cf6123493d44778b121a0c3cb446b8b621abc3d840a18d4e0282211c51923610f560bb923b23650e060568158864b104c8ef427f8362478c1c8924284df135c8d54267807e1a14133402f859e4f92004c7d3005e002415290248013002424395530fae1f4c1378f0521be54fc790426f8fa6002413795512abe3c4a137c7d30f9e554c004802f2aa24354137851f1df200dc252955d222e42f49f8829f1052427c8ce938484df43948588f0f219a0a7c28f908d1f2a00d49f88865270900be3e98009208a1f4c3e7955300121f5c017826f090e122c13f930720a509fe3e987cf2aa600243eb802f04de129413f832505563be213fc7d30f9e554c37680090fae00bc137848b094a09f4878910720023cb428f835f00d607dc9b68f9f0a3a1f14177830104fe32d45b18875015a226457f831907310c963e987cf2aa600243eb802f04de122c2c4832527023fcc19c83d4864b1f4c3e7955300121f5c017826f0b121a0c252832500860ce49c283d510c621a47fa913b124e147c3cb8f6f0ca6086a192c7d30f9e554c37680090fae00bc137827d1fda39348058efd06be07dc28f936d1f1e14743e285c705de14641808cb30c162d8c1ba8619015a3a02137c27d090e437c88b90fd04de554479090ed260e147cab0955c84df0aac84f8043270a218c89d826f260e43b4359806f04364a9c211426fa70a218c89d8ffb11da0d7c03590ed27e609fc28f82ef0ccd00be243853521aa54ec15582a526da4c1c2d6802f04de437c88b909f1ff6010c1af806b270a218c89d92a704fe445417785291f3509be24e90e5211a430c7f8889506be01ac0fb884525924fca017d0b1093a42f2004c6ed090e554c3eb87cf0fa60024017846b04de445c85e82a5053e559c790909f260e0e0422581f3028e017c02a8da31f9909be2358487092212ac23b83250c064c1c1c081f704dd180e155829f1e0111deab382a5216509be13782a51cc6153a137c4ab090e3c0477e8b2b08960ce413780550e0e3b641089537249511ae24390fd220e42d4152829f2ace3c6c99d900b260e112c0ff938507020144435805f1eb24eea017c0090fa600bc83043d583ee) (q (ReplayFast.packedGroup 6 0x10ba062c16d0186089a015c3f50851006624480191549009e0d78dc0804307e47d24019873200649fe80c5083e27dc015802113424b7c12581e50f7e2a3454f8dcf0bbe148482a4019873227dc0158021004e25641cd801903be11144a2862906e2266c5338a51146a031c1c983e52262228c4b092b686e325141b889890ff6197a1b8c9450c52110422180c72262228c47983710a5a04844b3896514820c3c5014967944e0c3c4ff4965872229b43fd83e5256d25164fb89cd12f227044de89c513920e441f287fb0c4e4adc45288a910a222842c18b17134629744e3465f930a26044ca838f07ca4ed46da4019803252622eac61314c110fea95913313d900664e98399018a00644d081b3153d0066314895913ee370c1cc802b004203140f087f9004e110422185d5226223cc00c896912ce18e432f85350a5a10fc4a2898c887f14d4220843f0992052453f896492cf184c5398a7b29f2259c4dc49699c06384431b45d58c5218f4121840b140d0e6e1cc85d5073626822eac02b00420e8c43480c503c10e6e1cc802b0042077c2228a5707363f7a222c441088a1ef42ea49618ff62aaa063d1e3018e1014520495993a6200c8bc92dd073226844ac840914c5256631483250f56200c2098305018e21744478821075e25642ef81b30b7e253c2fa8a3b2a663a1c4d78a47043a389a4acca491d0e28ba1b8c5350aba155c539863506e225162ef8a74818f478c4b18a48804f0e644e986291d82009c4ba84131006476496e8325060a14843d5897d081625844a2895912d2478c0d885df13fa44c42fa80c692fb25d419287ab100645e4209830525ba3b044e986290732263c4be8a15140644c42ef81b3081223cc31a85f513f925867608629020e102c122913111e6008401581df088236fc7ba8f6b12c2183431a85b3132a3c14524497592ea29b2760c535004d25d64ba89f7155525d618c8974937754f495e498f882652648bc89ba8733263c1cc4e79837e47b26f9c4131be5398e4019402804f11040108443004e484c2954b2d965a14f4aa04df3900651724fbc7ff13ed23e646488f89b63177c42c952a922710744894a99873e35f24fbd47508820084221802713ed2a568ee84269517532c47a49f78e7214cc4fb891902612a1620f830493ef158c4fb4a738c222a2a531c40b140509fe0bc827e94c318d446f858290b3216431a4a5d843a188c4b04a1b881654ca4fbc441088637ca4f2c7a51b61259e0768a7e92bb0a241d582b0924f03b46e6458b8b163ed2489c73b0605226631180ed0475225e20f94b090eb188ca394869864e106450d4793815e08523adc41128c51c161db8e788d5f2c2433fc8df0be519ae2a486388cbf006432f8441087e18dc31c8535099229cc220843f0a6a2a644b3465f94ea29cca53465788323e12327c0af2a0913fe0d7863c8737006453d839b152a17944c789a0873710fc3d285a7033226842ef839a89130e64235c559267110d629086488733006453d42818b623f7a00cc43f050200642458497207a10d42448399267d10d61408aa50bba0e6e0628a9e86e317742f48994803310d41b88281073600642a98a6114c5006623584350cbe00641cdc46b07320e6c2184019804211ac27f8019000e0dc44f2864f06e210d4140866b062e257405689890bd2179c5318a5d0d5e501200cc4350cd60064013814f01fa03e4280821d12c113fe235839909fe12241f9941089ff11ac155866a88d711ac760448986e229b2235c2810946110482544358502110421a848b093a411a21ac4411cc60a0421f849120710e6e3fc846a86e30a0421a849707360dc43fc843f08d640f221ac43f0736110481b439b86e21fe4140848b09461104235904a87330ab43354371850219ac2208399055a0e6c24583708737110421f903d092e40da1ccc39905021104829843f091641121ccc28108821094814843f0916409a1b8c4a320950a0621f903b1e7a0a04244905485033cf4335843f09fe3cfc15582a5055a0a0486090ab218e421c7ac8f3500de218c7c8913b254e10d2140c2810cd63cfc15682ab09fe3cf432b8371212e427c3ad842507321db497d9098873310c453343719e7a195c037828109fe10fc1cc90df22223d6479a88631f3644ec953837087330a043358f3f055a0aac27f842507320b3c3ad86ed14ce46b44fb4399884a3cf432b806f073619ac79f84ff090e008400c843f21b21f3c839923d06c221c443a919d11324fd41cc8f5b03d63d3232bc2810cd63cfc15284ff216e42f43ad8425055a10c4327c6ed14cd0e6e140866b1e7e0ab415282ab09fe10fc1cd90ad2156420c85b90b9217a19fc19c89130eb621a438289270cae1e4a1cdc2810cd63cfc15682a509fe3cf403786b30c9e21c410d839b1ea9193e15682ab087e4674489909f0c9e225a489ca8512261a141678f5904c20ce48604897a12e1d6c555464fa33a10fc3a5876d0c9e225c97d9096912f4674542889712274364aa490c6912f4674542868512260b3c97b464fa1b642647ac910c87373cf4359821b00de4a9c3358f3f055a1bb4004839b1f2210d629090c887373cf4359821b00de4a9c140866b1e7e0ab415584ff090e008400c843f084a23b421a80b507363e1c2909098873707ac327839b112e46745428685270a098402182cf21b1) (ReplayFast.packedGroup 6 0x9450b83b707f24c048468c2f105a1bb43ec87cf134e275c85a9035203241d41678a18942f28b450b8970945b4b442b289ad208227e44ce8aa114020eac52992b7114644c452189cf13620c1c50f4a0184aa4014167866d260240d43b7902e93cf0b444f349bf8802100c4df89b1140127d612a90ab01da279e1678f4093c327844f389f5256e17a42a1952e944741d43ef902e942f0c4c4fc49dd84ae096c20c93ae939718a48f14987843e261a1c5cf211ff607b47e641db882e095c12d81db071526fe2028401137d26c612b8259083639324d6c3e507ce27724cbca311496265c6f489cb07ca2514191843f0362228c54b89490f7a17e444d930d142d26462f28dfc930f107c8ab4977930e25dc4c84987935a26c4516496b84ae0964a17494b930e42e44a5831512d5261e4ad8a65062e278a4c1c987130528664f1897b072627824c1ca23147a0e544c149d7a186275c50283151431430e86189e3061e27d2861c30706162992860c3bd210537462b38dd0a15b27e4855caa70e062a1a84cc1751339393608e82fc9393096412d83f32a1254041f1497792fe05fc4bb405987e6005c12c8255004a0164a8449b182ea26c22c5c9c91c991596400942b0c9250140149099002e068c33086710f5242ac548858b08da1594976458b935a162a855c99d213342b41e09099215542ee336866122520fec38c9508a1730c4c18c89f4a16b095c12d9350a1671864a2d50ada89a29a2855c017005225c494486190c3a06ac782c3c11e0942761e0909b815a533284cc31921062a9a846c257002e007c12a92b92601422e1d586f10fc9422630c8640935b05dc0bc89aca10f18ac0d98f3ca1071bb498045ab83a616aa834c2cd134928961f69328930f28941c8838f130d28964bf83931449413e00b802904b609541a7834d0f4a069219bc33723e607f48db495192a20bbc50249a593ba25ec0ba89a4a0230b441669010a083267451b839514d140a61919386a0370e3c94f4659871e1962804c0a704d60aba800c73b0fed3fe614491ba8c07180c57e43038606290417e401b8036004407d409d88f202724a4c94904853fb64f291a11d1d298631486130bd229827f5c32707420d427b5c8010f7a1fbca2d86490bfe3daa7edc557265d3f4e2ee85450be53f2e0d985df29493f1e08f82489f87106c08e82468f771eec3a394b89f5f1874a2d4fa58bbe18da7cfc1110031291e89b916f148d3e663138dfc83ab16040ea85d09f23008c00e8c2e9f1f177c5064f8b8ba6174428e8f878bfe19027c2c6292a513e061ca8f3c9eeb11e42e74f6f89ae4a427b5c51d0b993d9640484130fe538262d28e090b413d8e37891be9eab44c431e4f4f8af24a1a47cc8f909d93d368bc8cb49e7f15643244f3d880a3cd692182429e0b02b410a4ecb8366466a054c7450e7e19ca04fc0a9013e00b2760d353250d1f163e281d30ba5247601b84a100c22472752c2d101ad3a0e05d804d0031395e89b83cf047128ee33183a3064e199432d8a3a9c9f0afc8ae83cf05bd389e03392a69c331bdc39048ef80ba23ba4e2c1ed1389384698c922927e1380e37b86bf0ce5022e02e8031011504f682f8f7d027a3bda6ffc7bf239137f630786368737202c1cd4deb88ae03cc2874dcb8c5252fc31a4dbf8ff652926d6c4dd0e7e14ba6a1c14b24a934f624a93ea8033006489c434380320d0a617c01929e5303600c91a2973b006472b4b8980324fe25c3c0191bfd2b9600c9464955700646174aa58032386254fc01925392a3600c91d094ff00647274a7b80324dea53ac019272929ce00c925e94db00646e54a6780324b0a397c0190e5d207e00c881e94c700648a74a5d80323a0a093c019024d04ae00c812a824700640914a57803237f2528c0191bd5292600c8b9c8a0b00642824a4780322b9248bc019122d1c2600c8708948300649e6436f80320dba386c0190e1928ee00c8dac8e630064398473580321cd20ecc01903b128d600c91808e2300643884a2f8032460a116c0190459289e00c9442942b00648be4a0780323f0a501c019247d19ce00c8672805b006401649ff8942485a4fbc04b00ee12dc242921106ea11a24e9c13d243127361d191ba912b1d840a388948f671ecc9e549c993923a9477549c9894a126481b49c78096119a4e2c0352aa918260b08205008e18224e0c13f021926f645589b9871e4ada4d7c1ff23951dbe344876f0e35268e34b87e493430184aab46a38d464caa4cdc6a51b712656954892c931f053c842498d826e24824c4c04700e6081405a4985880a0fa43098ecb045510fe1ca843e844f05dc113487f8a2621fc8fa498180320b8c16f80bb23211e5600c8415057e0c9c8a68e3904460f843ca802d231e4b3a4bec3dd07a60d32490c2cd124103a600c80dd01d125e600c80e5269125d67ec8ee703da3eb2275cb8712e9042e00c810b000d13a64bc84e91eae13947a844e989d213ac8674979a1ee3d6c27390d892eb34f46a185db171125a62ae84d092cf4af460649658b7241224b0c2090fcd25662a485f285cf0b9c47a494587ca0e54213467f8bbe197e0d98fde8be3408c83b82f71ef912261f9915a888b03ac16e44298ade10a2221c16d0451110637587e6885f048418044298dd61dea1cdc6ed0ef50e6633f858286e30b3c2f840c787e6))) (q (ReplayFast.packedGroup 6 0x182443888bb2646276491a430186021c9403980b520d60ab41028e8720651c9682882ad151e3f8a180c27d00ee02d415690331d823f8c1c3835f162a0c0483b851d0a52417c09f8f7c860309f439282f11e8232c482f851f06013d0680190511bb63bdc03b87570d5a04cc09f81451efa3d2402282b12086401c83784bd016a0ab48198ec11fc64bac4389171233a49c2760c2051d7f41ac743d0a51f7d0ac603b825d04fa38c42a784b720de02d433e9143056208240358fe29bb7051c4d0422f806a08bc7be80bb1c62095c03d802d145e058c6ed9043094247dc29290509343268491486e49cf71d4c3508257028e12b49d086d100be24347f1882f1d06024c7df8e4f83f641aa726c29d05b2408c94a8e271ef937ae7df8609120d37a60fd81f51f7e3a0c7f14431a06641fc21884251a5d37463dc832f070937162bd826e99571ba49604c0d8fc600243f441e5802a00440f24a9b8442289c1f04a978b06237c7c7493d857e24f254ac53524f12a463ff8e47075a1efc3968733153e1f8a543c3e91146229489888510c7a07c4114436987ca0da24d8c3a313612a0630f8dd094f7188c6f5443f87ca10fa113c615044d1d6e1f8875a94e7018498a4a6583a64de24eec7bf13b9294e20e9000949300547c84a3d8c32504a434c3a310d11ec610387b08d6f124c35b4267867a099a519c3d91491287e400949893c71c3c6e24369871e0da24e4cdd71d7d26c620a8a7284eb065413a4355a9920d521a1c3f9068526763978c0c92e3106453d496b80764f9a345c6890d1525561dc93be9273102474344cb876a132a282c7ff0a091fae2ab83751272088c110848301d200b423092028ecf135c2ab852e8c8f15e47ba44f5832637ea228c41310060c12207c24b1f3e4b7a16dc7ab0649096e54a863683b703bc73d4095879e254a02cc9e3012a096c1f9950904b2095416e805901d603dc33686610e32287c12b81db08224e6c16d87672042272216dd02505de3dfa02cca1f05b601644b88311154d0b6e1f990c10fd5096e04a89e304b2095412d950905c244ac1fd8a69018626d43238a1f061a100c4b880ef12d60e3484d904084b702544f18a6905b60f3c1ff840f04b2095416e80c30e2a096c12c8255088a2a1c4da8a33137d0b6e12c8255081e1c5412d8445150e26d430b8a1f04b2095422289b507d2095c20181db07ee0b6c51b9329133a02b4a4b87710565103e50f830f154d096e50f830d12e1076e380800322ad025604a8a69081e278a04ac9e308a2076c1128095002e096412a802504b60f3ca8482dd01f61c543cd425b812a095c12c82ff0e7a1e6a0edc66d0cc226d41fd950904b2095416e80f71479025612c8255088a26d412a8259088a0fa404a81db13da228c45288a922622144450899d12aa184c314863d224a07c431b41db9362273a04ac38d04aa096422289b10842095c00b801f0052096c98094cd14a6260c0d1893d216a49bc0ed8149012a1f3c0f085a70af20b8427a8b6094a70e341fb904e88a311444f14a4b883a0f8a228d09d08a125ae00b801f005200948a989bf0c262a02228ca4b08a21e6e4b88319154d114612b82550f361c54228479b84aa09643cd82dd079e25aa525c25904aa0fec16e80f72a1219b43308a3d92ee1c62519c38d210511161fd844493c74b444f14a31892e41c2516c1bf1fc928663238a688fd719b4330825904aa0b743f59508942f2a9c53487fb076e159455049e38082278a4f8c03b195647fa4e4cf7b05e23dca4dfc61722a526ce3d5901a935b0e3c191834092ef095c12c8976881f103c4e449a78c0a148c2e649a590a223d458b499987da1d7a4cbc4791d8125fe17b905a92f70fa430b822892ef1074a1745ab8bba28320edc977136a0fa412b89550c262a4451b92bd10a2229447a95451536076c9948427133a0e341c785ab14a525de3238aa112ee1fe44da87fb15362a4451b8aa712f624644e7497ba57a213c898825704b654aca07863d133a294c0d783ad29d525de3fc89550ff61ef48e38aa692ab191c55041db880a10044e781db14a5191e7b58565153626d412b864707ee261c4e78d4d12aa213c8988db50cae294a4aaca870c2e0fa412c82550456030c16e4947873e3fe2323c64713f1250e081843525bd191e18a8307154e51f450f45718ae2191a34fc7bd1e9d114639e8e4e81f30f048414041a5a201041e0909b26021bb44a5404184ae005c00f802904aa00944d38041211a03e41db81a308a2265c3ea87df056602d424389431f7a3edc7d48fbf1e6e1a1434f939292872694189894312aa05d44a344518052005c0d1825520323f048348f4a8083269c12b801700520954012813313e2068c4bd9019204a3f044d28977007e0b3416785871e9641d408085030a12138483090450d0e247402084511df240d445782ad029244ec83893191efd25ee4d389f104ae09544bf930105660eac05887ff12f525fe3768a1712fd265e3ec87db260125ee4df92d1130615944d689d71362265c4bd8427062a22944d98999146621442c1497fa5a2260c01480170346007c12a87df0fb2275c4d881df1f5a4a048029031067a25fa50bc3ab26021f4c4ee49f1934e0edc98086ed209e0f3c968825704b2513c4eb49e1a022279c7a3497b92f628644f089f0934f4b4400b801f04aa) (q (ReplayFast.packedGroup 6 0x5bc82886b720be130449740a5814a3bdc14e80a51dee1a6c006906f20460bbc98c887110e621dc89d883512362304482816f20a21adc82f84c110264684497907309c23d2409b80b91d4905be006906f0d3638c44fb86bf20ee1d4c5c240a5801a41bc7df8e4f011b023424380a501fb4144259889520bd0296046848727e2209c902805d263d02369f88827240a3844811813b1c624e8c8d0808d20a222cc35b907309f6417a046c375165500367df8e31014a3df400690510a9e3bdc019808d2046002c80b84bd01023f8c57682a920650236718854f1dee00cc041844b097a014480b8f49059a0a8c81980fd1af221949f8400d814a3df47df808d20be4e5c25f8f490072003481182d1234205bc80b42d1801a408c9cb8f49017204dc27084fb20e63a9441c886b053e098c80b400da72e3d2425f86b30016405c6d091a120e61384168800c811b023423ac2a520460c0600582ab202d02367df80a51efa01a409f808d1dee00cc24a92c72046029429a81591dee3efc326906a811b121c2618ef720d600cc96381fb204602344148827233a481423a864b05460a7c819931b202d0ac624a89d2814b3efc158807900e201f403d8fe31dee4144811803301490ac68358e310562405c25e830120a112f602b84b525324e441ba93a286030ac480b82ab1dee0a7c8118fbf03f600cc030849925750ac67df800b20460ac482f93970a3e3d24828816f859a00fc1528ef70282018c151903301fa05ba158d06b1f7e002c81182b1097a0c04326c087028e12ac0fd8abb0546085225ecfbf056200fc24384c3096a3bdc828814703f6018c69e91f7005e20a483b9073233a0bec3b282a30c7640cc5598ac3061635e2158c535007e1a34099906b0562121c26184b51dee056c82881fb00c647dc017907720e61bdc3b29246856341ac1588301854a3bda158c1330a6a00fc04384ab03f6056c0498507105241cc8ce8ce6814b0294835426182ba32e207ec1ff20d500ee1028fbe801738c401d905104c23bdc00590430a9e41bc07e905f0ec20c047be852920ee0bc41588133029224847a442b18016410c1308ef7007641441808f7d0a5241dc07e905f1c62153c837804b056212a4835430184c23bdc01d90511c62002c821854f20de03f482f8761096e0bbc98c898d027e21cc7a488830a0e0c6c167907281fb098477b803b20a238c400590430a9e41bc353867d0a3a41dc3a980fd121e3df2005c00b0c9a417a005c00b1efa00ec82886f300163df41308ef70076414435687570cde0c7c7a480450292401c83784bd06011d8e29490508de714a483b466f893a41aa326c00b1efa03f601d851f20a1002e021803b20a20bbc033864d1e9203f409f905f0a3a41dc35692a710e221cc8ce891b19ce05cc83982cb062e140c337906f001641aa337c6890ee21bcc38e40fd84c23bdc3268f49008a019c17780430076414403b80fd20be145c837866f115e05cc43188671076220c4e0831b016e1d743b1907320fe016434487d91c060cc401648af85960b3c12f90728cdf417c033810520ee14bc970875709ba19bc16582cf20e61a2439040fd84c23bdc3268f49008a019c01d90510a3a053c83b86ad254e21c48ce8ce702e641cc165850301fa02dc48f464d80ce1a1c01d9051059a4fd409b80b910c627c489d84e7254e1db2130c26120862764457906f04c2410c343803500c200ec828896b1e9219347be851f20be051c6ed891d141e41dc27084e505964bd4839464d82761932457c26120861a1c01a80610076414425391430f2e1db63b6907684c3018401d905104c241bc35388af254e4c6483b85291ef922be01a88712276467453893b319ce121c141cf490a0e41ca130c03500c200ec82884b504c222bc7be82ef11de20a4413919d2276339c14190730c96141c99a8f48915f00ec828851f0a52417c6ed907684c341ac255826120bd1936177803b20a21a1c4578ce702e641cc16588bb0c9a2684837464d80c21a9c253864d227629c24d0d2f520ee26844ecc4a520d522ee2708503123a417a457c06110c621ac89d882f254e23bc83b84a10edb147482f42618076414428f8f7d272e3d2413087258a3a41da130c6ad268500ee130803b1dee1264835403b84c200ec821848b20d500ee130803b20be1244835403b93b22d8427086b300de0974409939720e63d244f38263007600344318f7d22764a9c328c52120ed09864ec86b300de09744578ef704c2417c32884c50e4a410c409939720e60b847a489e704c62bd4431913b254e0a0c83b83110eda324a392c9d9115e3bdc237872511760ab481948af806a2c5482f88af1e9205049634b15806a2a3e0a392c6915f00d44ec939720861a1c80a8863115e339c8ff8d7520e60b2c27094e293b341bc4ec906f092e41aa538c0350cfa209c4318905011e47fc18b86d093b319f4930426184c229c48374681a69e363a130d30b1efa27647a48045202a052443188af24e2410c261850720e60ab43408ce7059e40cc01f82611f7e0ce489f907a93b3400c83b831f2086130c4ec90910076339c9c9907320f61d943ec82ad0861276635986cd20de1d8c83f87d9202a41ec43193928d9b1d8436646518d66053c0a68f491efa0b3401d821b001a194443884e1208646745b088eb20dd22ee75f86b300de) (ReplayFast.packedGroup 6 0x4342a5864b061647fa09fc2571d063d24763938c81fb0294006808320de41ac02a939120a2163c83d808d054640ca046c685006a367419c93c2810700340178487011a408c04190510d4a03f42c7907b20d604fc80b86fd125a07fc0fa890520663f8c902807f06e60d248da413f81fa00bc835808d2046020c82886a5090e050414d93b100fe40cc2c38a2b1fc503f60469023010641440178487010e03f482f813f202e050414d807b00fe40cc7be813d1fc61adc90a89e8827f023481180831276414207ec02f090e003427e84fb20d63d2483980fd202e24040f581f5027e3f8a07ec4f909fa00bc229808d2046021c006805502820a6c00e807f042645140d2408d805e121c00686a7011a03f44148827233a4814103845304ba12cc27e84fb20d641447a490731ee2098c7f187b1202d0976017820709c203f4415889f090e417c3b0887a840f03f4417890d005e121c006858f20f619e49ec40fd81fa002c80b413f82c2015422984fd09f245148f440fd805e121c5398f4904aa0034046834504f641cc33b802f090e1d640508f7d1d063f8c3c48905240a1a9c8358de91ee203f2049cd9f20d5023681986cb010e024c7a482b7006200bc243808320a2018c9f09017028201ec03f8f7d1fc607cc0464093840e024c041c083027d081e3658087056d05be7f18e831ef9024e819816f028201ec049416f8d963a4a0a0c13f20a21a9412b802f090e0a6c819816f1e9200c40a0921882df41443528087005e121c365816f1fc641ac26784fd1456161c9d8416f801a3a0c049cf7d027641ac82886a5010e00bc24386cb001a07fc267809309fa20bc2c7890d26ae41ea09fc02f0966417c09f906b0d8e121c44a8257001a01540ff81f520663f8c0b08d5106e600b414c918d024652da09fc02f0966417c83586c7090e003444a81ff03ea40cc7f18d5106e60a647f4913680670a7480b402f805e0e34365800d227e1f92017c00d227e41ec33c9033005e405c12a93a30b0e0a9c14d906b1dee408c257806127b2450c482890b121a41dc89d9195105e4c645398f7d1e9214a47418de90b6217ba017d0330016408c1508ef7006a00cc0068e3120d604fc7f1805f03ea4f840178282827f095c02a8161040e01fc016813f09be167209fc05523aa1c7c8f4403380660296005902280670a841668ef6801b003401980a50982417c0b79051027e097480b42d1a46e408a12ed06f0ec241ac24b86d5120a0a7480a9022814b04fc80b8e312746468430f80a50b361692052c13f202e4e8c00680330b2e02920b7c033027e405c0068e31251a029615387e4806702947be800d20de3efc77b803302de097482882cd0a3e3bdc811806120de417c0a3808f104e44ec5ba86f284bb3bdc0b79023001a41bc7df803309360974547905e84bb0034837849b04ba3efc019800d20de33dc835425d801a41bc0528f7d027e405c7df803302de408c12e90770d3619dc83984fb0ed24c4212ec6a700c2015c178914316e619dc7a490730a120b646a1416f801a41bc7df825d20e619dc3ac82d120ee1a840b790510936018c368890d105e4c74835416f801a41bc16890770d42097483987590cee04fc80b80a51efa3efc18d851f0da2417c486882f02dd0b4612e9073001a41bc09f9017014a3df47df829b20661d8c24d86a5110a245212ec13f202e02947be800d20de3efc12e9077053640cc0fc852120be12b444a425d801a41bc09f90170ea60974417890d05a24f2482f42d19b42121c36a425d801a41bc09f90171f7e05bc82f8dd51b424144243906b00c64c720b7c4ad028e024c0fc829b206504fe0528f7d001a41bc7df803f001619f4811813f1dee0974839869302de241c8ce93b311d63d2416580510a12350c70c905f1cf641da0b7cef720de05bc8288cb305a2417c3a9865082df3bdc837831b0a5205ba12ecef70016408c837803f04ba1d64673886b233a20bc48382d120a20c6c6dc89c50d423f8c83b93751fd10c6e256851f20bd0b4624d899a827f41bc09f919d120e0b44839875906360cdc828431ba0e641bc294849485a3002c811867d1c621a4c409905f1b1e414436389f6827f4ecc4758ce71e920b2c839850925290296006906f014a405c33e813f05a23bdc25b84c120a2417c35b92a91b1d0b4609f8487014a405c006906f1f7e00fc02e88ef27c20b44414882f1e9241cc8ce890d0d26142447582cb1c3205be83b86a10ea636e209fc0a5202e002c811800d20de3efc01f813f05d20bcc83b816f20e60c6c1688ef686370a8475c835906350cde33e86a50d9d0c6e819800d20de3efc19b906a85a3003483780a5202e3efc01f8ce710d620bc47782cd895e41aa0b7c0a5202e002c811800d20de3efc01f813f05e641dc36082e90cfa1a4c2838f49026e02e49d982cd13e221ac270882f08d20044025918d1dee0ae435483731fc504fe09f8ef700ba04ec0b790730a0e3d244c693e10ec21d4c24d905f20ee1474828416f8eb2339c16788b4827f012c1688f490a0e05bc83990510eb2339c1678867233a220c483831b027e417c28e84958cce41da168c67d026e02e44c682cd13e21d64270922120e505be352867d0a0e41cc3ac94d319cd0296006906f1f7e1a6c052803900663d2477b829d20460bbc98c887310ee44ec48d88c1120a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3482186f70daa241c8b8919d053a405c0218d7502e64a9427082cb24ee41ea022c00d20860064837867b00c201143a9876120ee417c28e8063011901160069043003241bc030867b0da2018c82f86551e923db44839171233a1384017906b16c60af483d8fbf0106405c0598173059601145c980b12a2d018e0069043003241bc33d890722e2113c2c38905240a00bc25d906b20a22d8c15e8f7120f63efc7f182050c120584436901680c300348218043006500be00c906f005e1b540368060805f0214828800d208600bc77b8037003241bc33d890d105e018c7a4806720be37647be852920ee1e5c73d902280cf2434417808520a20034033904280c70064837800d208600bc77b890722e22434417808520a24d34990806320bd02160069043005e3bdc00c94df20dd01d6a6f905080db0034821801920de19ec93d803d8da600f48284067805e3bdc01b88ef00c7147c7be403d803241bc3508724805f0064837803d20a21a940179023001a410c14e82a1202e40cc03185c7210237aa031cfe300da0064837800d14de410a01ec02f20460064837800d20860a7480b803d1e924e9c18f876c807b41ac0069043005e408c14e9017054240cc8528fbf003241bc5958075007a18241028907131e1b54030c76120bd00f6006904320d60a7480b82a120664fb483d801920de010c33d92a10ba215fc01e8907233a339c1329073066a4f0201ec01920de003482193170daa41dc3ac836f20e500be0179051007a4c2c7be403d803241bc00690430cf600bc8288d9120ee00ec290905e80770064837800d208619ec340402f807600bc7be403b801a410c00c906f0cf6145c033905f22861c92017c0770016405c01790730092006483786a7001a410c33d852920ee450c3a99317000201ac48389051eda3f8c8b8913b09c239347a4865520be41ac0a682bd007602d2017c00b202e095400c906f0d4e0034821867b005e1b44483890522e244ec01e8f49054e40cc98c810f1efa3f8c7418fbf115a41aa017c0190eb241ba00cc01908ea3bda00cc0192066018c154901680330064811800d208600dc017806110ee20bc0494083801a410c22682bd09ca139c7df9073101a3d22030c01920460034821803701223df40308aed1fc5018600c902300c2003482180370122021c04290510106147409e808f104e20ec82f8f7d00c6405c040906b014a3efc3d9864b11f9029612a80192046014c0b0802d016e0bbc4e04091810a414400c90230a521b9483b408580c6405c12a8019204601840069043006e23b46b992bf1fc60ba41ac80a5118620c40428091011e3efc0f5813300a60584055812b18a102ae09d8f7c814b00641684083a04641dc2f8937e80c70064052402f801a27648214019801a410c1528ef713b202ac7df800d20860a7c80b8687054a3bdc01b82a32066095c00c905100c625ac7a480d5105245c48ce8d7519ce05cc01784e120e60b2c04192f523ee41da06ac00d208600dc4778da302dd00be0069043053e405c34382a51dee0064828806312d63d2401b8ce702e641cc165850329c500660069043054a3bdc01b82a320660a7c80b80d5105220ac8b8919d110635d46738173270a138483982cb20f61f6497a907f20ee1d54212802f09720064218402f853e405c006904327ea3d240558fbf054a3bdc82f8083005e0bcc18e40d581563efc0069043054a3bdc01b82a320660a7c80b825711de368c7be8fe30a3e3a0c82f831f1e9102ae0069043054a3bdc01b82a320660a7c80b81f90f8e21ac41793f11efa0214828851f20be020c25087c8810b123c48a4083a0be051c77b402f801a410c01b868723fe0b2c250844d09c227fc83992f520ee01347be9271017604cc11781008033003482187711eb241ca006c0191dee0034837802f054a408a017c00d20de00641808ef6801b021480b80191dee00bc260905f20d6121c04190510d4a00340558905240a3dc435b8fe31efa002c81182571d061b347a440ab810a405c33e802f090e020c046d27b20a1021601780191dee0034042907b0b3e163ca67834b225202cc0d34085805e121c04190510d4a41ac0428fe3132a3dc2042c0191dee021414e9022810b006477b802f001a0584102808520f619e40398487010621bc82840858b3e21b2041c0191dee38c42a784b7005e41ba00cce31010641bc046901701563f8c00c9051010212f200cc00d010641bc0469017055240cc718805501563f8c14f902300c2094483581ff04aa05b47178e33087212640428f7d1d0600647a480b7017e00c49ee8817135e4fdc41488270b5e20d489d92bf06ba0d6c0af859d27464ec425f84e120be050c06a80d707de0aec1e64085811a405c041906f053e408c8358499055240cc0ff808502764f8c43b40ab810641bc835808d202e0aa481980fd20a202ac14f902281fb0034041906f011a405c1548087035e084c835903303fe1a3402a8e31096a12f42259391227e4bb400e902320f6161c1cb8335163e44a40d1408d801a0154041906f011a414422580a4811b41ac24c806308de00d40468fe30b6207d441b408d8016408c12b800d010641bc835849900c603f42708035010e01540b082a300fe40cc0168d9d011a02dc4148827105641ec41a919d1076227c89f84bf20be04fc7be813d0562) (ReplayFast.packedGroup 6 0x203c19b447b887a10e423d44e586e6502454944c3836627f2260c45106e512fe407837386e629aa1bcc43d08720de225ed2df0a52536225dc11100ce21d203ac4d7236215e4111822100ea0744241942680eb01d401684610b4512e6230802c896b06fc6da84330b790dce1b98d4d151112ce4028739238e157c4ef864124a21b0ca3f4495871a51221b9d45106e62aa223dc2d9277111d64cf8a9d08622742227c46708ca0044a8f444d91aa164a222c04b00ee02d21b9cfaf06e510c63158339086654aa212c41f12a625ca1b9c34b136e29e429c8373288225ca1a5c34b0ada4ce21a5c55906950d6e117912686970d2c9a589b6869725cc324835b0696511c544434b86e615041a5440f864e2a0a1d0c3270742362a1bec4790b9e37bc74f857f0b021dac9e880f908ba02921bcc2d911b216f21adc55906b50dde26f84c7099e012c0414373886e10ec734861713250dc610c843d087617f4430824286df1ef4943435d815e08321add26914d50d2e4058aa8869302bc0a94345815e08421a1c62b06722384430821905b20f244b14339887a10e40d985bc866f14d4324431f857e0f4419682df22aa013c016431d91be266218dc2691d750c0670587a5011e244217ecd7f1faa40a2179c02f0c4208742bc85cd090646c426e84df002d0b6621d843d10810b4620a94788077114c30f819326ba00ec9b8857d0af601b4070809f08f50b3e03e9298859b060c0b7406f80de122c95a92b10a990ac6370826922561a2c48182c30f3e0102154c4fb29910a7e2a99282834700b40d181a901be4f7a14dd1290ae50a661fd8238850720043f742658a9252b2131c26304ca2d0c0bf8b8e84cb05d40bc8bea84c72f3c5b8817719f1098637b929684bb0cf43cc826480331a4437c8040802f005c00c4259802e2a6a12bc0171521095600b87ea8463005c207422f802e3a0a04fc017013d086e00b8e028153005c0544207802e28ea0fcc017148d076600b879482e7005c4c0416f802e25e2074c01701d1057e00b899c829b005c5c44147802e2aaa0a0c017154904fe00b8a9e827b005c383413b802e2a32095c01714fd049e00b89708247005c53a410f802e26c2080c01714d903f600b8a6681f3005c39740d7802e207a06ac01714c502de00b8a5c8157005c09340a5802e04aa050c0170245024e00b85048123005c384408f802e1c32046c0170e61021600b87348107005c0ec4075802e28d2036c0170e21019e00b8a2e80c7005c5134059802e2852022c017140d010600b8672805b005c016403b9502181493940298b1a00fc130401f90ca0a4a00bc01f27fa005a012c7bd1b9d007e00b801f25a208f4316806304ae0164165894b004a256c18491a514090096968823d0c5a018c020401f802e00a4550856507f2261a00bc259005209540418067088a4b4410e866d0cc2005c311872113f200941189157083a275c00f86ed0ef21fb43be401f84ae095401d814f0565005e041802900ce005c00f803b84b20954222866d0cc227e4739825904aa111412b802501da053c03a82ae803f4b4412c8255088a095c00f82b30162263c0a68239079e0bf42b189d6804b09544f04017810600a4968825904aa019c222866d0cc2095c00b93010566009438d89d7142e107402c82fd202205244fa8f46804b1ffc39c877a802f020c0148067010a0ab401d87f900b21fe412c8255088a4b4400b801f004a1f6450089dd185e260a01dd2d10076096412a8067088a19b433086ed0e3601140364085810600a412c825500ce111412b82af02b603b403ac6ed071a4b4433686610e36285c8568a228077096412a8067088a4b4400b801f004a18742b889d7083a00ea033d2d100ce252c4bb94ec80cf019c3fc8257002e007c12a90bb0dda0acc6d580b480cf019c968808512ee4e6c3ff8074810b4b444a5408380524b4484e80f92176252a03ac257204a25447bf406d84aa41d480c82cf00b100a696889b5005229a4020c04100cf0b2c02c4029943201143fc8067002e00a484183b7034628dc84c825504ae1bb415989770e9619b433486610ce23ea47d58fb70cfa1a9c3678907120a467489d93b304363cdc7b38149123226a2033c3c1210629a484e879a80c71fe44e78919008b011455040618aae03b475040499d920b4c794404594d21fec55340438e72528a01ec3f706ed00ee5728564806709b46d24019953e0062017c5790902194a00cc621145e44d2006c37d06f20f8a005c06501722062000c01920de00348218001094641aa000c019005e003400084d100023bdc0069043003241bc33d800b104e20bc902890d129a00f2005c0011dee00bc00c906f001a410c005851f08f211f48358f7d00ba366c3418fbf03d607d49aa8fe28017003482180011dee006403a906e80030064837800d208600cc811906b27ae00bc000905f09764144019934f2045000600090730066408c00590170092095400c906f0d4e003482187610caa00ec28b8f4920a23df40a480bb04f60b6403b929524ea142c1a14001803241bc01990230d4e00bc00690430cf61d6436880a1120e24147be9171202a414425d905f0bd600048a186f2806700bc00c906f001a410c02286a520a212ec82f804320e613941b8803280870064837802f008a1a9482884bb20be1d8483586a120ee)) (q (ReplayFast.packedGroup 6 0x1e74091459f8056085c21d843d0762184c31485fd10c22a7427c863d035e4e3a16cc02b042e0ec4314861305b223d421d843d0bfa215c1b8816d224a4e6451c8199133e3e3c27c459b8b4e0ec42cd8a8908a64c1453c85790bba2a722cdc02b042e0ec4309862906e20b6447a86390a6a14dc58b8a790b2f378c55443cb8d2e11921b9c2691d1d0dc61e584f90ff20f2c1b883b114d60dcc2ef85d7133e2a4c1df8413096b47842cb437386e6166c4e884b5293229521b9ca6b126e1eac11e859b076213e42d1859f0a920dca2d1c9370f6a107c1d885df0bae267c54983bf0b2d167e01583b10c2610f421c895f2829166e1d8862709f10dc6554859b07961fe46f0948323f2471c52f89c30f560ec4313843d08720dc22cdc7f929320f2c51f91f9149d0f2e3fc83cb080a10044e88eb714a90f2e1d887fb0ae21fe41d887fb07962aa45498a9d0bae189ca4c8a55096a37844e845979956035a1e5c7f907621fec1e58aa9153a267c12b8a5508ea28e471f83c10f5632ac80d809313a111d61dc847488f70e341c78a3908eb1bb43d287e887970ec40f5857107962a741c985df14aa3adc23a43cb83d600ac1d88613042e10f421c8a9d0bbe189c23a89371d6e1eac52a941508f606d447083cb11260daa2b8d483155115b63e087b700810e9e1d392f08acf0fa40df862b1291159626b8dba8a9f07349c7433988be1184054833901aa3dbc6e740758c3e01d22a6c47909ae154429545038c4615a410e84d7013a29ec30581150236160401643378822140c55b402b866e00ac551454187f6145e075823a8a17154470a44338f4a37da1b8c1bf1b6a10cc2e2402b936e0dc4285802a81e70384079802c8a172a4c30785e50bc6175c4cf8a79153a13e43de88972906274455487fb06de11e46c4857f0f8a174c52a81af0a0e370429e8a888a0f188c26b8551013a29ec8478079005a02a405d8a1286e300ac28b899f18ba29ac1b88a89149a25cc27a831313f50dc628b899f0a82317453581930c4218442858aa92906095c3ff8a9d14aa177453c83710c62246421b843b13a236d442d88c709de030ca42437198ba29ac31081930a82142c554825714aa1004a418a9d0ffe184421b850713a206fc71b83708a171fec28545418c4e18a454e889713a1142e29e8611086e10ec2858b170e0623d44fd88c707f637e427745178bd2177c53c869f1539142e21b843b0c2214f447c8b168a13114c2b48b330a1d141e3ff809308b24112282c4bd0b9900ee2b3803a812f0644955946b02de074404b820c8a0708bc12544e78826201c8ba402b8056139c27c44fb887a10ec10c86291f1113e654e845114d5139e54e948315521ef498684e5861e2882260c16d113112e639988b0848f0dd412a82230442385c08d84b88463048412a40958ff62562015c9b7005608c404a8337086e10f44b98a89154614fc3138611048e05b40c98a93264a164a123c33715461844313853f086e10ec123863511ea231c27780cd13f60d0e1fd8232848f0cdc55186110c4e14fc21b843b068502560158095032608dca4283d1079e039406c8247066e2a8c4e88627096a29541d684bb874a10c6056820a874b07140e7816e848f390c226812b048d025601583a5012a063c0c189d1089a4b7a04ac9d1012a039406c8430812b0254119443182563f1a1d2c02b1be608c41d883a50c1e184453e43a5876218ac1d288f314d612d431b8a55083212ea1d2c62b043210f421d8e2510f908c601583370c4610c452680ed047221d411a83cf15460e94118444d822e04440164231846227421d2c62702da08645498e25074910c60158431089a31741d8862712e612d452a8a6b1b860c3451044bb8ff21fec7378aa8886311344e88193046e08d4218444d889a27444b9912913f612ec1898a6a897708d420880b6889b0ec43138a9312e612d42268a54896b10f421c84b4889b1efc30786270832113447991311f0a4c34510444d8c6e1fe43f94431a90a0f440708e43025600b41e78e61048d0e9621b843d0876183c226402b8056267a1bcc3f5074900ae01581b3035e4acc4e84339886209ba015c3b106f20ce44db802b13a212c63fc842c86730de419c83b1136e00ac3fc8439087a189c2de88e1112629ac54989d1191e526449b8a3925fa29521bcc3b1087210f431385bd104223dc2f985350c6e184419c89b7043a00ac46e88c5086e2a4c4e88a8906f225cc258854914f22aa439c84d704de4b8453d84318afa02921bcc4bb25bd00ae21c843d0c4e16f4470884d10c20864218824307920de430689b704860ffc535935b02da080c1c6802a897f019c97444bb822e12ea1d8c33715450dce4e893ef12e50d0e06184ef118e22e219cc33906850d2e21e8439282a45b47cc4343866e10f421c8aa313a2189c1a18dfd11e6235c2de81af25650d0e19b8aa30c1e10dc21e84390ff224dc3d5941511b2234c2c9816d02f228e43ad8a6b0ff62aa473f809286730cdc21e843b043218ac0d9833911c220844308243079222743078aa2866f0cdc25f942b136d0cde2608a9d066e0d2c31584e50c2a0dcc21b843d08723d943d585bb11b2234c1a1899f0b260ec40bf8a3886970dcc272834b0bb2176c4c583b1143e28a4a078a44866f27441b98ab70696476c25e8521066e10e4823433786e6) (q (ReplayFast.packedGroup 6 0x6a4117875b0a65068e07887bd29060d0c55f94830c5a1d8c3b4875503450d0e1a185ff250e18b46fd8abf0e0f15cc0d1cb2d20a903c61fd80f10c4206749c7818b032619cc06f823a83174e3c3de85790b9a0204310922f033a0fec1a1818b03450d0e1fd912681e31ef40788d890686174c37e84830e0d1db631494348ed72054a1b8c4486871ef40788d8903a2194c1a186f9250d0d0e3de80f11b12074432981af112e520c3168343031e08143398a03225251b42b98b2d23aa507c0828eed2072415412084a518890d0e3de80f11b12074432983428cdf2cb43378c3881e3520c3de862d0e6a0d6c3b58dfb0ae62cb43b680810ee203c49db80b51f66415477688b720711dc639a835b0ed60d0a3b6c3fb0b9a08cc2c0935300f2194a3b5d4830c5a05844c487630102194c3b484bd231652ec2948e988ed308742b98623234d1d8ea4187bd0b9a1be407b822f0ae64d4a1adc7bd07f611e494393bd0bfe1604283829903520d6c23c93bd0f7a4b94a41862d1d021d6e39f80a90daa1e8c1db87e48e6b1ef42e986fd0ba2120c39a4755843a188c07b84d710fd1cd62c087068d47415481c8fb30d46415a399c319061a3072398c26922551cbe2a4853f1a6d1c9657185e9155d1c4659c8b35165e11242f187108e432cc42f18b288e3f2b8c2f18ae68e2314dc867440f8746103a386c4790f891c2656285e516711c1e32982988df71bec6c146fd8bfe174237dd4331c751be62ff82988def1c5c38780408d8f1b1c01646f38c1e2ce2373c7cd0faa0d42372c3d7076e394236fc0a50b0214942e7427984f20b8236ac6df0dce0102369c4810f82174a368c5e30be51b3e37d89e28d9b15e409f856d0d97117caa146c794064daa360c54529b91ade30080c0881b4b94266840c8d6711e44b646a987ca26e2339c1d10ce5194e06f86528d3b1cf49b2469b811e057c371869c83530fec2ff85810532449c07881a88d0f01dc9b14683857e0b72340c60f0c22311a33ec5790c3e248a33dc4830ba519be61b862d186a15cc33746338a6e18ca33cc73b1c0919ce0e3802c8ce3071c0c1820e8cdf178c8c3466d85ba0b84344912c86fb156c1be46698c52208c7c24667803a00440d4466185120ea49b3465381e200b2244d2e12292154455643bb8f6a0402015cb3b0056194c1dd8ca5062e50946b743bb8056194c59d848919ba0c446b783f30776481a32ac8ff07ca26f2329cd4716760c3466e8313194a0c646b7828d851a1cec20e86ed0ffe36dc3f887b5011d194637683c1264d193665580908a9f1bb420dc7ff11f6471c39c87b5011e1dda050c41b0bfa153c05091368a9f070c125443d8f4610f206bc7a101ae02a42a7464b80e607a230ad2690a42476a304c41f016e17f61fd93d4867309bc2be8dc5083e0ce22f8c4d7261a1e1c30545efa58a52ca0e5c3bf0822072c401893508aa02dc37493c68bd71f4c37480a91b9d171e0b191b8805713ec59d802b1a8e0c641868d6f28fa3372015c4fb101245e427d880908262cec66e83111cde35ba005c02b0015138e01584e2801f00ac00745bb805620422d7c4050806306a2d2c8f12876464a2d1c1f51fc907e61fd81f88b3f101c81444ef8186111c277454f8f9a373a27dc4fb1676153c6a38de10b3d153e2a78d6c8ae30e4c6ef454f89f62cec2b88c551a8e153c2cfc3191add153e2028629173e374c1898ca5057e244c08282452262228c47989450a9e342421383f7071a0e4c0ec8d208b37290c69045978a6a0dee3ff837a8ae32cec6a3830d19b9153e1f483e517fe34248948c8f1ac253e4a0f853f0c6905164c28137028a50da27dd45f167647e466e83111add13960d88dca885b200c216431f811e0c7a175c85b10ba206c44782ea86371bb418d87e688f73ab48f144558fe61ed406b443b8772392221bc80f141110963759298876320142af837ba38e1ce43da88fb011e057c371877486e320048bc434b95162c5a129c10d107e094a16cc16f06f500ae16c802b0f7a1094542402b886e1eac015837107622a7454985d7069510de16c8937084b373c3ff8aa9086e29ac3a484e4805700ac3ff8aa9086e1094535402b805610dc53583e908760dc4a4c8a55256e11ec55484258632109416c443b8876267c452885100560ec422a912502da22a445082d906e2184c7c78d7f153a1ef46e78a3909f3382c73f80a888ab10dc535443d84ee115221dc8a9114210ec16c841f06e200ac1d88a932a8a52c454e443b85b2153c45488a1114a214416c843706e200ac1d8861314d62a741f4950b224a189c2d580c302da18e453c853525962a243af8424887309a4a2a42d985b2274221bc2d913a2104c89b83710872200c809810285b300ac1d8861306e20b6471284fa85b30b641d88a930bae17942f18a9d133e29e43de84f90ae20c644b980af08f2157473a92e5099e4ef429583c98d1a02a216cc2d9153a0ec43148371086e4e3c27c81af0ae20c6431e8973226223cc1238b1715110b6616c83c5076218a41b8802b0c26177453c83c910b644c442888f3045608a431c80c302da14d49658a89162e165a1e4c2d90762177453c85df133e0f243148437048636d40d785b514aa10641d687bf1ba23a1422c812285b30ec4314802b0c26085c21e843b0bfa218416c859b0b3e36d452a87bf0f42) (ReplayFast.packedGroup 6 0x75e04094e5035e18b42b98b2d016a3a642948f7703ae041c314863911e623d48988851048618f41e18cbb0ebe2f1a0ebc7332a0502d69478c5103be02d401194e8838f15e40e0c7bd0a0906a60e381d10ce6280c9ce41378c5a1c1a078c3e915b5038e59691ee800b075c06f80e32a2604dc00284790f8a4ef457587bd0e6e4b940d780d30a6a423c14c873f0152082436a89a3098d034e31486391b8223cc7aa8b12800b037c09b81d701c6001429181af2a262baca4081a9165e178c5918b37061e2c1a002c62d026e038c596857320aa1c8438f80df01c6544c314863911ea214447991311c4238740eb905503d60b2c2d68b270f7a5204a1b863d1b1200040828065035e3a7c2e880f10aea1ebc43e89291266135441a8847261207047d99125000a06ac02680d31e8504de44b81d681e30d641b291772039038e07182b501e2075c0f580df0da604dc9de85d30b9e1bdc2c0906d1fca414c26681ab1f82083c3e887d720fa41c42c684970d4a2072266c0f505ca396209bc0e30da603c415a84d703ae037c23c84cd0d3236242c787b70dee04dc28085ca826f3d2c09b8f7f0a3e14449d182e08d3306ac1e0820e8b93029420644cd8da603d40a187b708c63d2c09b8f7e88c71bdc07a851f0a5214444f184630081050e07a86fd0ba213342bf84630dee0104997851d13c5038e0eb82b50b9203c40a187bd0ce6038c0e381d10ceb17342ff93bd0fde1bbc29245c98f7a075c0e682b501e207440e385c8828707440e384790286103428f85cb8eaa41820a1c0f51e96029c77c813502863dfc28f90608b9303d47a594810fde004c3778e671efd0ad607881d7056a148a2c7c2212491148e3de85d30da61ef42e8857f0dee181c37e8d8909ae120c291840d0156147c36f92570a25148e3de86d301ea0b94266c6fd0ba2527c2bf86f685cb012c02a820c856b075c0e680f1056a11e404e8551277a148c33980e306de0af62ff8524856b037c0eb81cd03a2071c07882b5099a3da429180ab24ae06ac15e93bd0f7a17342ff85250a421fdc1e782e505ba3964155829d0d921bda292c4d70a56284c0544523a902004a266c6c722910ad606f81d703a2071c07885c90b96120400082b5040a029c339840d1406038c28f85290fee0f5c1e782e50a221bdc3c687d90eaa1a8a15ac5cb0b9207340e881c703a60ad40d582bd8782085215ac481290203d48c68013297614744f183c104d60ad43ec86e9008251843c642638fc24f3c26640f183ae03c43de81dd81661acc37883c1042a163c3f2406b9fba16b400085d322ee01ac80e40f183ae037c3168573165a16b43de9481000236240788fdd0ba601ac80e917708320eb4109820f014e4712035c06b0d620d943d7893310f24c8a078c62d0c4a225c2b98b2d20aa074c0ee85e319b2098c67280f1208d098e70f85c922ee182c292901d0a4625fc7bb41dd835e18b431294f503ba4b94296810523ae09047a18ba9019631020eece1f0b9245dc3058525203a148c7bb905b05ee333a0ebc0df04c6075c23c84870f96000474c873f06b2069c2d693bd0f5e1b5405489291262233c8b8919d1182242c0ee8fb724163ec20eec675090e00041d587e50d321a5c0ee9063201a47cc81641dda5ae0af481e41d781be098c0d3872b0f963a644d387450df2075c2e885d30dfa15fc2c084830a3a14a405486f7081a118c28641d79d321f2ca5a92f903ba075c377875b0a52495c9de85cd015217fc509475b881a03d48f546ef8a3a1484363c735081b1b1c071802c84c7098c23c848701be069c31682cb0f7a520439b928725ca4ef40b3845d25be02744cb8e8103be14d439f80a900e61b5433a840d0dde4ec437a8fa91f6227ac769445d98a2373c05285210e7e02a422e86d5098d1bbea7a87bd0e6e4a1c0b381af08f24ef49729481034e18b496f8e8103be1cfc054801b00e61b54377840d27621a5c3b18c270eb63b943b88f788ec709046e08107196d1d6e6138ee503f62d3a131c0df034e098c395cabf1f6a1bd63bf8b3885cb4e8ca1d82e48ddf1d8c7b3426381be1be43aa875b0f7a0004a4085ad0ed217442e9857f22ee120437b82630dde3f7c82a901f20ca147c28e83650d623de483387af0dea0bdc395892a84c745dc0d382631f663e847d5851f0a3a0d947b38fbb05ee32c23b4c6f90eaa52043de81a718a24a3c3b48f7920aa3ed413187770b9a059c0ef80731dde162c09a84fd1e891dde7118081234e02d4280951c8ee304d47a24769a51e520462881af0df21d54a6b87bd0002069c2d686ef04c63ecc7b387691f6201a495a88bf119e1ebc6e08c448ed3377404091a7016a14043b1ced3026a3cda3adc7bd25be04946e784bd25661cd404147558a8a15246ac473581ea1d143de93bd0b9a02a437b84631cb11be631681a7165a15cc7d9826320aa1bbe2f185e91735062e96f8dcf097a45ec672905501e3473c245903881bf0fec0c580f10af218840ce84f503261bec11d80df0ca719cc7ba43c9876a1bba1a1c68d08d90a6e15f8a4a853311e48478e750792133a0d4d4a5080a068e2058b0081e3062c316948303460a6c07841a38f7a36240d440f1a252062c3de8d8901e217f40d181a988fe0dbc32986f88347119c388418b83161cd407887bd29060d0c0d1847906de4ef497285ff0532)))) (q (q (ReplayFast.packedGroup 6 0xf8a09bc61119a50016228800481c70fb45f340df8c26178c4dd40d3895e128c78340798bd2372a035c3b706350016a41800500d601be59387fb167d01ae00287f900d6034c542830507b601bc894807906ea535c071813680f31ef4a448a85013a11e439b807927a6495c33a406b80d600143fc87bd060a22c41eb924101521e84052c6e90fc101ae0358e0b01a6541c39780050ff245e454287bd060a22c41eb80a901be394440a83b90e6e0d6c052406b80d6034ca83872f026f00143fc88b10e7e0c143de917923ca037c40a84790e6e4ef41b786d50b02098c1ac912281bf33146a08c3f1f0a178c314885881a700143fd87f922f2062a035c00500d31fe4542400d99863e1461e4005800a01bca4087ff00d200345934069800a01ac006814501c60014035813701a6225c95580df29ae003429181af03a201a40828241182e0c4461e4137800a0dfc27c40e38a92151469740d381c601ae0068b27001a1cbc06f94e500d6225c61f86290c7223cc89880b59f0a3312035c06b0d3e001406f80a58f7a382c2a687bd0e6e382c0ea80d3081d01ae06f94e50f7a003439780050c5a15cc052889707423fb40358355035e19bc6e08d13062232ba052c7bd001a001470580df0c5a04dc5c080a5271e07042a680b4801b5204006406f9c161ef43f787f30dca02a2034c3b9081a065472d400d80d20034291800d03a2037c002806900de051444b867d25561ef4705951307ee09a42078195131206a420687170dee50ec08280a909021fdc93e858b0a6a1daa006c0050f7a01a41fb81430af20dfc3d2938f03824c140d0818d001905163de8e0b079202742a8873706de11e403c92570579050e03480e381be00141e487bd1c160edc20780e301a60c9c28040e38f7a174c36985d102865452069d28f23d101a603480051c160ee406980e3028a1bac90e87e70f461f040af41458772382c7f694ff028a1f0434d41458772382c3f187e70f461b640af40e38ffe034e3de800500d20e8403780d31fda038a069c00500d20ee4094847f1c1601bc06f84790e6e06bc0e69513015249f429a80d281c70ee4316857329fe1c42034c005034a071c2bc87a500d2038c3e0830081c71e94705814480d316b4071848708f2068c8298069118224340ee41c780de0694384906c834b1ef43ff81a50af2071c06f806f2a264e3c0d79287165a04dc3928629104618f20d2c00500de382c14880051c1606942a6c327074614067288122834b4a1c2c08737038e001470580df251e06942074291957e04dc1db8e3d0a0253fc148869a83bb1bc483e906d125a41c20ebc55b2666075a0e3c1dd000a01bc0e341458fc21b8c0a241c7838e52d455f81370a030cd41db82691c7a1bb4a7f900d22ee418c81d8d9920910d56232869706a910f63d386ca838315e42e6808125410516017815e80df01bc00281c1028a01bc27c9481087913e600287a50af20fdc33e9305034206343de938f0b9a0204006ca03005a462c111800d0cad10f631680df028a01bc2bc8005271e1ef42e6808106de1e9405a8327153102d62b98fed01690dfe10f87a50af24c1430f95430342167436784db01060dfa0e0c02f0601051603780a58af21ef42e68479038101bea40806f014a184c0a2830d183d103e1fb83b704d239fc1a680a928c101be1be824d00dd062e1868ce080df10f4052800500de062c47a406f800a103c49a87bd1b9e4b7c002840f1c1602a40ea85290a4209dc3d18b2d06aa411c805905d0be640e4000901d0b1201ba0c5c851224a05b43de84f91b9d029605280df031610f428094811799140647991311f0a2ec221ec0050793382c3de92df1b9e0494290874501521bdc3d192b32a1a020a0c5c0a501be062c21e88f322621ef439b81af079110f60c581dd800a103c70581d588f21ef496f841f29021cdc0ea94b108b9062ea41818b014a037c479913129020c640ee43c98c7a2ec20eecbaf1f0a2f2a0c5c0df03160c3474a8bcc831718b4596818a814b037ca6b80a503ba10f400241dd81be14040528005079214fc31c85f30c522eb42f287bd03ba2d021e4cbab17e218a431c89910a922d141e48bf48a03001406f80a50a022fdc21ece0b09ae15342a8847928f61cfc05486f70daa10f2280c53f0be62fec2f287bd168e073439b40a581be535c06f80a50a0215145f745018c7217cc3148500814b037c31680a50b9614fc1be818b8f7a2fbc2b9818a814b1ef496f8dcf0a52493439a80a48b972fa45f885450da116ee2dd88328a0b184c0a24501975a178c5d444cd8c262f9a239c6130c1e2f821e1c6e927590dfe95087c10d990df63ff8a8486cb34a45ee92bd19d90d8626b85550a550d664b085d2856b14fc3344005a9060012104d04720ae123424d903900963bb20ebc55b08f20df404181252a31068e23c9053090e0d649438f7506fe238c81240e38c5a038a034c473246e482403490250d563dfc7f49078800b00142bc836f0c5a00149c781af0af2037c0e381a300ea074c59685730f7a520400085cd22ee539480e81d701a7034c57541d783ae09046e08107196a0c6465741d7878240ac1b08c29061a30520d1c57906ae068c1ba861f07be0f6c70492410fee1e8405441a3826e2cb42bc81af06ae52042e694e503ae1c94314863911e644c4121863d0345) (q (ReplayFast.packedGroup 6 0x1c0c2fb47558512522a022d2b325be079402282328ea7107471c82bf07ee244ca18811304b2018c9368b868d3f34342c18c028d071c9461f45a980e2351a142d3fd164d089e3088c3f0e4a331210bc2170aee46cc1138177050916565ff8d7f1a1113be310823b09de16a220bc327073e09a41a685951af90d461ee83d306a10f161348682818b0edc06241f9882e07e2142c593078a0a121a9c2710109077634f8bc4818b09a40ee80c506a51d3e6478d408137046c04d473596123292395d1e31a411c962058fca8e43150c2f94707872a1c1a38fc401080a30aa173d4672a72343a0eac3e90c2618a420281d50c6e096c17394a48e2335fc67747098a86349a383c39319c51be620286ef87ce15c2372cad51afe2c3a36fcce30b062f6236dcbab1afe308a34ac69517791b663818d4a8d3f033434f8f468da300bc09f409b81360562367c17b02e2002a038d48100e11b3620a92308d9730cc1c98d3b256d1b1e0898119005902c61d5828901624b8a35bcbb11612304a359c315176d1aae5f388f510a22c2464641d9874607620eac3e90d5607544f6884f03ee3d52355d12507d207540fe89ec8d4b2ed418a8bd28d3705dc34d427f8c5209fa351cd7f161231ca038c45100e11a8658485372a791a7e3818c028d3706c479a427f8bca09fa03cc53700f11a6629b853f15e91a5e29b853f165d1a566bf8c6a8d230334a7746778aba49e213dc27b0ef10e665b683991959026604c8158863709a40318e8b063607720d1c1a30bd2179466442f3a32e0bca291d5391a490bce56c8b0915f5075e314834a826f14f429f8ac2814b0f9c64d4071814a14d4179813700e2520c0eb85231ac90b9e0f782e68ceb1fec6b245678812159a284c61f0a110b6600a82d885630edc15841d58c262a1a09bc4e1026d020e0ea81330105098e3ae82628673087c19c4661882a1982337c3f72895191e1e0863a8bd7175c7cc44758ffe11d2071c3e501c512e6002802a896f1ffc25c4445896e11122e5c415128d081e20a82068b1710144a44589880a36fa0ecc3f703b115b63158db08a9b184c31a45238a860c3c6634137814a04dca4184e58a7a14dc6ac4137814a14d40eb853d0a7e14d409b87bd167e047c4cb44c78806101460e440d8c260fa412d41df8726077a179cd39014a0bcc1e4c5371a610bce052853500e2075e23c93bd0f7a0dbc39b92e50b0215e484782990e7e448c36a82dd211504de23c86eb23f60bcc09b81d7098e0f24349933086ef30fca9c8d14826f11e4375852d06ee49e2052c137081a02943fd948319c1103609b8071014a100c3fd87f9081a1394a4191e51aca349430881b11b9617a42f28d590d3e35aa272d48318b11036a418ba285e715e423c855b0dd64a1c9de84c708b215b407c9120814b519c0388137171a30fc3fc830507fe0f5c45887bd23ca34540d88dcb0bca23ec39f8d41248204fc05280a8826f10342728629080a0bcc09b863911e623fc89888ab048606bc5b68a43128a140665b886919590bce272840d0a022e643de852329ca0bcca0f4523880a18a431c88f311fe44c44558243148625140d78d1910d23402280c40d09ca1404a4186290c2218e447f88ab080a251447991311486090c0d7852310d20c3c6864523861e3492280d48309f30c3c5d144e580e2307c2068071290611fa25ec307182511fe1878c58881b10346624471835e21a2206d46700e2103461f8669164d1036a33807108e23a5c61f840b0c5218e44799131048634e42068d4b06163232206c1af271e1f2c39b8b810c5218e447a88d3118e2e34698938f10d210643e591e519ea3504530817908922f9c2c983fb01d617ec2ba84ed081a1c041c283dd05c511c623894670c5218e44799131171a478c68a400f9086003a238c071187d117613b912a881f0c1c5ae420981a22bca0efc3e9256d01c6a5a8a8527fa01c20eac1d519860c5c62d41d586220c2464541cda26e0f6435b8e56824b382c3d1804081070c646c6831318c501c6038808308f20494375855b098e073423f86470da64ec491541cd88f2075c2ad86eb1c1631440e68e5d04e203e2038c005081e020c09286eb23f6156c0eb84c7163e012c0e68c5100e211fc0ea9360839b14b44cb84711d7504962078083277a00143de836f0e6e160422e92df03be448c36d8ec31615020e20784bd290600143168573165a2c2c0e680050cba049495980830b5a08249de85ea897b520c96f840f000a18b42b98b0b26a6539c8fe85ce83af1bac0eb91fa88ff1f542e944718faa4b92207c00508f2103c28f9483161612f40e6ce2b0399103e207862d08f2520c2b9440f890611e400294831616539c84291ea86b7401458f90268413415c82c904704120d6a206c7d50ba1042e15f810a865f000c19783e086ff45dc1bf85ce87c7179427243c9809611b21bfd17729e10d6e33b8470863f4ecc35082f11cc9042e14a831f02160f8a197c70114ed0c7e1978297063d0d6634492cc86ab25f48a8431b8d22090216ec4c705ba133a180c5491ac90b76025952c857b196c47241438c0e050a148c26321fe1d4c88242638e9e1d648804241a7f60b820eec2691a3e45420ead17724a6174a0e6cfe72939071e3088b98834b18a442c8f8483472da42f18b6682bf50ec8fa414585c61a5416e4143a6de) (ReplayFast.packedGroup 6 0x235c4638eb727de1a8c56d8bdb178a03340da870306d91a8e30886270bbe18d447a88510d45146e0158ca5280e0c2c66e42f38b2a026c0cf87f900e24e0c36b82f30a7e4fbc59f42f39d6e177c31389370f56040c208821f0c2218b431a88f311ea235c4288d25036a16fc2ba93ef01fe0bcc1de8f570a3611543058cab0c491b5e9f7802a8b2b16540cf87f90c2201c43958d47187e177c0d986d7013616546a5872b833e1ade3fc94008b2b026c2ca8c3f00e2067c04d85951a8e177c3fc861103661adc36bc53d1b961024a4c8d148d6f026c6a58595a70601c40cf85950bbe189c30886d70e561ada36bc5950ff21d64473853d0366189c209949908aa0c9436b87ab10ba0ef44108d25129e11ec6558d028eb306cc2ef862708261fe430886351b9623d420588510eb21a8e1d786a28eb345e45e6472b90a223d43ac86348daf478c4b1840b1e9916562098c550b2a1b5c3088bff194a0344a9846d78ff2213c89894990d95165662a87f90c22458c1d786cb258a1652365c6290e5519fe0ba923a87e30fc4a0c409b833e1fe448c819f1b92026c8fc8071005616bc178c5df082d026e038819f01360bc433f85df0c4e139c3fc8611090e16bc7378739238e13c41ff87ab08de170c470882110c223dc4b186350a6e10a461a44ef8f4a13ba33fc4e71b9234443fc84e7187606c4308840900f234ac2b9c6eb1b550bc6038819f0136139c1788dc909ce16bc2ef86270ff239bc8e383ff0f5613c423785c311c221844498963184240a461444f1a38e158c39c912101221b8c3bd42f18ff230ec67886291b923444738847a8137067c3fc807109e2078c2b9941d0136177c2d78fde813718445f18c3b1a2218a40d8840923c601e442d8d2b10a215bc5848c870ea6026c65f8739238e494c7f082f11fad15ce03884f103c6067c8fc85728b5f06d40d98c288ae7351c3fc86111cde471c1ff87ab0cfe2e9c61081dd185113c66e4819e890f1efc1d1948e86db487c27842fd82da1c120eec1b505f9067e308807103ba067c3bf836d115222843b1802b27fa22a445086110ec61dda1b6c07103ba067c3bf86110c5a1b2c32e85af0c4e177c3b188f31116235c9fe879505d22b4c986874922f2370c0d787ab0fa61e342e1853d21f215cc24386d706da31fc1898b1c86db0e4c1b647958d9607740cf80710efe4ff421087348f1b32a43c4c313167d1b2e03881dd033e1dfc30887890ec623cc898952b0d96370c3be47899ade0c54652477f9bc21ffc7378dc707fe18443b58fcb0efb304c3b8c307183d1dae6528733860e33722d7d3fd0055067e0ee819f1bc208f49fe8e070b5e37849fe82168b5f16a418c8b0c842f0c3c1868b3e833f085c0ee861100e2067c2d786270bbe18dc47991312a561dac399930d22f2370c3ea8eaf18651cce3998aea8ed7184431385df0c6e23cc898952b288a1dac60f45af8c22067c01594450b5e22a445087768b5f16bc4a287710eef35bc58b862918a91dc662a88f32262290c31e81af1a1221a4690419f8ffe0a341bd8e6f2932158c1ff81e300563f2c7f2819f036a30523b5c6110c4e177c31b88f3226254ac23f419f8c4e177c31b88f3226254ac47f88ab0ffe100c0cf81e31fca06d461947638c4e3e920cfc6270bbe18dc47a88d3128a067c613459ba262166c62a473581062c2a2fbcc1d062a3012022c3fb01d601120cfc3fb073e067a120c53d0bee0d2a10bc21703ba184403894c504822ffc31385df0c6e23cc47f9131115654ac5d88e9b17b63adc3df87ff1b9e1d2434fcbcd07330c1c1878bc28483085c0ee94c50c2201c41208f8f11ea23fc42888ab161225ec8e68e9b02da0e646f086a30d3e31946e18c7e8d3f3a6c1878d25193e1efc3d28f831cfe048a1ccc2411f1e23d44288b0903aa304a120d4c5044e33746e18241114a3a6c690424190a21cd2113c3071949085e0ee861100e2089c3b586270bbe18dc47988f522622144469952b0732090410b8e070ec5085e2ef86270c222f3410b9125076e09a466c816d1d2116a662c8e0719c1090630886270bbe0c3c1fb863711ea2144601950b224a0edc13480c302da392412043998c2218dc47a88510d3e16a429e8dc307311dae0158d6f288a0c3c66e42278c22089c31385df0c6e23cc47f9131115654ac6f08e9d176210641f48e9b1865089e6f082268ed3158c1bd4763857e2ec4a8580c322a10e661cc875f861e2f321ccc30f07311d7610f803d074609a468f45a991fe22ac2d48bdb0d522f522d4c8ff115623d442883e91afe3a6c67542858f4a1c12113cc5503aa2ffa0eec61100e218b414281330a7e089c3ae81dd0056189c2ef863511e6222c46b85a91bc2020c174812f0e922b4c9868dc3035e1eac4e48d150b86253c23785310ae6121c36b836d072233d43af8dcd062e32122d4c071050a04cc0ee802b0eba16a20eec75d044e0a140388803026610b407f802b0bbe378432e81dd01963d723aed383050a089c6f0875c8ebf34940da85bf1d6215d452d8d3e8ebb381c662875b8622352a2cfc1b50b3d105e0f18fde833f09a41938417069a067c62747598a7a31622d4c6110b511aae6da8c748b53189c2ef86ab0c6d0dde5848c64850b4b4414282278c2216a42ef92d1044e370c1bb45a9a5a216a23aac1210ea909ce13981008bef))) (q (ReplayFast.packedGroup 6 0x13ee898800b048912ee374826d05710b0e16186fe85f352140c984ba85630ee405682b0823b3f0c08e81c30392018c27d42d188324e2a158c2b11b4d09ce1d687bf16fa02b4956828905f20abc33082d1022609cc01643a5a8d60e944344517815e450227dc0ad02a106160c2819500590d262ae8348890f06bc7c643a987522b721aac269076a0d52160c2c1287d103e400810287630ec42078b8a87630c3c1858b568133046c04c41238f7e048a167c2cf0a5d031e1d891f9018d021620a8289075602149b343b19742031c1d8848689df36d45bf44879742031ca3e848689634edc4f04487971a11665b6830716bd10861c785668823185ca8543c5862a0c6455843afa1a243d42528f16868f134435c84c8818f2e84063834686f336d459d40c7974620240638b5f061645e45b64347971a2e8c1a3836b862a2d7a1a3cba3171a0d1c1878b6c868f2e34a22831915890c067c588bc85e308741fd829a85cf1ef445e81af1f150b6e1fb83c4814b078405f803d00f20a140528d1905b6239c68042db850a10b4626862905b611ea05fc03d00f202fc0f082858cea34e20f0c03d0ff22464753807103c601e46b085df068e3f7a0eec40923d902fe209803d0ff20ebc03880791ac2177ca7280bf036a2fdc68081418722026a05fc0791a320296725803c813719fc6bf403d80f20114093803d166a34e418c8de11ac900f63168071008a13ec03c803d1a3206d41784045813600f403c8071024e02fc1fc80a507f2107c02292b322de4b7c6eb81e5173a2b940a080bd02061b9c6e740a59ac2189c2ef82e70e3e34641c98c4d2a7215c4843860d014a05b428b40bf817e539409380790ec623fc45581dd17ee077c69c41dd80f200f468c40bf824e01e40388bf327fa02fa093c8e7013701c4180803d00f2026c1428d010056177c3138d19036a0e4469c83e508021aa412d88a3115217d446b88a10b7e07743d593aa8137026c2168071060200ac2ef803d00f2078c1a388031ff5026e0938079060201c431684fb29ca1d8c47a88ff10a222ac372836b01364b7c6f0812f03c10daea72876311ea21442ef862706d62f44a5793830d290dae54b8bf686034ff4142425d8d0a0972142c03d00e2078c03c8d610bbe34041a3828505ce1c7c3838300868f06d40d98c2a8603177c313843f07ca521c12d42e785ce30da142c8031fc9049e01e807900e253946b085df0ec623d442886db2a721b7a01ec127007a01e496a8d39050a501c6b2830f19a50bce69c82859aca0c6459a41e19a0225142018b0506323342093d223007b049c193803d07f201c43df88690cae0e8c03f81e124d6292491c879f024507762ef87630be60c04a704127807a01e403883791ac2049ca439467087e340205fcd3503aa312201ec07917ee01e496e8285017e34e43df803d0b96077205fd4e500e201e46b0876311ea214405f4285a9ca049e038807925ba35843b188f32262049a101c7ff090d049e626952b1a7100f61d18327043e1d7401e82c31ca21e7c09341dd9936067e1838cd2817f35fc680409b8e222f7a03cc0710c22067c3fc809b08421fec03c81dd017e24dc3d58d6f1d6e189c2ef8d25072606d4208863511e623d447b888b11ae231c42588e91d6216fc1018d0d1ad617ec2ba816d07f213ba0eec071033e026c03c87fb0ff202fc14281dd0ff23adc2ef8627083e1fec2108611180634941f48393036a0f546b587a505e618d429a85370a7e35641a3806e85e70fa41c983d51ad61e9447a885112f62c240b687051951077649b87ab0c223adc6018d0d1a4a10040ee4285833e01c404d8079018b1fec6b740bf80e2067c04d80790ff21fec6b785df18b206cca4c841680f3067c3fc8919018a067c04d87f900e201e42cb80bf182645e43b840bf80e2067c3fc809b018a01e42cb82850c6218bc29a952b036621744108e6f0e72471c1e787ab0b8611bc278852b0a62494405f8de4850b32948bc873280f318442a780790c4e177c2b68635182623cc44588d7050a0c1c60f873b0e4e391c3d58c33080206d48148eb106d6309c6278321076e384a142c3950726309c2438c3280f318440158c55194a1014399873b1c8e10a46908d55036201e2062c19f01361fe403889190ff21844062828505e62ec42b685370ae62fba179c2f30a6a471c8bc83570efa06cc6c942f38bbe189c308856d0c6a2a2c60942858c220a145d885970ad90a162cb85df0c4e18442b686350baa23d4613885112f647340b68285189d0316308802b18aa2ffc314840505e603142f48d550ade11646528b09109e44c431e91e303ee34841d5902a88b300ac2b7837a85e714d48bc837b0ed5031631485d51b9634240d884871a41026e038819f01360bcc6a387f90b2a3adc68a81b5018a104449b87ab0bbe189c081821f0c2218d447988d71d6216fc6a085750c42182c29392de882314fc9fe806e818b0bcc04d861100e2351c31385df17ce03146468b0910a223d431a836d8a7a352a062c19f0ff2165417989370f5601c46a385df0c4e3adc308836d0a7a18d45f38d1511e623d42ea81b511ae214467a8eb11a821e94062436d85e6026c6a54347823e115412486e908b213441a385a685e716540cf84b10b2a10440cf87f90c2201c449b87ab05e614f49c1851b0c4e177c31a88f311ea) (q (ReplayFast.packedGroup 6 0xdbc1b18d4082fb382c1dc92ab005e155c1fb84630e8a1cfc05481250dee09dc71a81a902f9118e07782c109ae155c3b3949b0a5600b42408462887b1ef426b85571c1652945ad81af020a1b4c37e85d10ece18ec6d681250c0e02a407487e510fe49fa1b1cd311a2a150c2f18dc121f60d8c86241a18c0a00be3de8e0b0f4a15e401783750342070421e8d7b0081181620594fb171a35042f294a52a7206bc4348d148b7f0fe4305452d800a1cd226fcb2709931524334436f86de157430285be88b715e423c855d015e132422d865309be0454296444188f202bc04e84c902360454220464b8a7a1c2231dc55728e1170e2e1830f060e30422e1cc3d061630222cbc1af0a2705b41c684308a1b025c65641c98bc6072204bc8e7012d14062a487ae88af02b4a1e432983320ee433e863b1fd9068e3ff87bf291d05f61dc87bd0ba61f94a5486fd0a26143492c8f1c812f068c1948097198a05f421c86ee86ef184c202862911e623d4898885106ed110622b802c82fb068c52c8bcd0c260fd460f83b902fa338423a87ff088212dc2cb417d83460dcc0d18a59179a184c1fa8c1f080a33640be8cdd2a461404a52417d94b22f3430982cb1c160e843de8cb702fa334c29e8dc1035e174c0569177107905f63098629143a13840be86370c72178c29a8ccf09ae16fe057829882fb184c202862911e623d489888510c7a0914892950b00ca06dc0be85be8b7716ec73e43778c7a09142e1912486870d0c26740978652068c1fa809703321e944d580ad298206bc60f8cc5179a18f442d913110a223cc1bb8daf0cfa333c66e85ab08ea1bba04bc1a307720fd460f8cc519b2101404b87f90dde110425b8cdd0efe17a6a4c8cb6896f0ee425b88d111621cb4092409787ea025c60f8cc50bd21ec40d183b90ffe11043c6949119b9170e2e1950a812f0ca40d183f5183e331466c8405012e3374a91864b0ff21bbc1d2877f196d192e19481a3012e548c1fa8c1f198a1014388819107721e54a5245978f1a3372194c1a307720fd43db83f7000a165c0cc87a512aa3fac194820f0c9645022cbc7b7000a0fd43e285e9183e1f1c66295230b2e1eca3e3cc1f198a2c345e686ef0a091f163db84b9000a068c1fa81911bf6307c6628b0d0e22548c66984050a7e372c280c1af037e14023e0c50517991ede5868cc5062631923d9c4051b961ecc0d78500888333642f19523199e1ef422047b3880a372c0df948319b91e560d784308f1b1014a5281bf1d4e32da3bfc1bf0e5739c48f645e98c26183c5e445bf9cfa02e42dd45038a7a1eba0d1c1a3195913062df8dfa8347239c1fa850316da1bbc1018cc5183e32dc0f081b11396216c42881a3179a184c1f4822902da1e543d2872b1b5e078c2f48fde8347307c6628203196e0e4c0d8862903c20fe48948c8f18ca068c1898f3d09822c32377c78d1989068e3ff877f03461ef425b88b10dd61cb409287e08a072db41fa85030f6600f460f820322523314202862918ca1bbc65b450387ea140c3d9cc1f198a07545e647b1998a338418a8c648a0700f41fa87b1124e1c4460f87b30346140c3bf47b38c5254e431b88f32262331427f85008f6300f489487348f5f06fc6e047118c1e33621fac3f5195a239c38847a791be52ca388c3f50e2233121fac3f527de1e9a199c78b06650fd61fa93830f4f1e9c3888cf487eb1e9c58887a71bc20c441848c70839b0fd40e647a7a7fa1e9a3d1c7a301511e9e47387111bc2352c1888b268f3700f45c64433886634ba3a7c5d71a810cde2eb85dd1a510b66307874e847315dc75941cd8c464d6c19b82388393151431a4165860e31ba09dc3fd02c9047e08f89531f8e0f3c0e181c902de0b640e6813a8f3315ac07794968f2f340403c8b788f2b2db40bb8cd886ef0ddc669478d8ff633822f4c5df0bd2332a3bfc77f0bbe179466a418da6ee06340b393048eff2da42eb8b6a8e234ff438847218bc61c823bdc7fb17451dde183830f1951051e8a3946b01ca03640a3476b8c262f523aece8d2a151d662eb953c8e7b152429f8b968e3f0c6439e47118e221c7c39ec30f16191cae3d2925c8e3f0c64388471b8e2a3aa2388c7111bc22cfa388cde103151c1e3fc8eb682cb087c20f8103126e4b7c0b292b28e0b15bc26842ff94660bfa381c56f099d1bfea068dc50ded1b9e26b861f2382498c8fa46e588321efc1d681c52605054e2ab943f0a5e054a36fcfdb23ea284c2b2844724c61c6c295824725c2198c08d84848c17188c305449f81a6127a36dc015002207a20b2c0bd02c912763ff8dad0122471a069c49d01a60eba24ec49d095212ac78546d7a0ca3bcc0fd8fb88d473ed47d081f51da5127e24f8f148d2b0154234467fa87e00b22ffc7bd0fcd11363ff87750fae1fba125d28b1a59092630b8a2482d7073c0e28062828f04ac2ff824b04920f5c08b844d028e05aa33ac563070110be39e842e865b044ca5b4187865a061ca16466189a22c7c15c462f875a4b4a042c0850081182e2df88988a1f118428745c382ba05f40054595824216522dfc0ed043a135c2ab850310fd16563a4876687ab176c1ea430387ba0cac1814571815a1bb4a61456d815a4b6228dc0ad0a35159e07583fb0466060c2fe80ad0a630544160852f823600b228dcfc7023e070c0e4806302a1) (ReplayFast.packedGroup 6 0x25401e80c10972177c08c8e232299046619a809501ba00f406091290231030620e8e3907ee03bc06083e10535046610180dd000a078c25c85df066a025475e82db0186197c0ab876311ea214461f950b176103061fb82bf01de030411c82e3028a0464016419b8dee11720c4c7150e61037619a80951b8e0372089c06d0e51043e33c8d2081bb037433e80a506d62e8a06ec335012a374c2e5867d191e182c08985bf1736183c807818903360fe410e8b9f29f2043c06e41138b7e172c33e900f0312323c305819b07f20874a7c810f0d1e044c291410f866a025420a83270746489408786cd069e0b14016829506a62732089c68f2a7234540898d1c8d1f18a430794fb19421be468e460b8406182c62c4683862a304a33ec3351d7a02522e5c335012a374c2e58ba30b96239c33e8c0303aa352a33ec20318b1172e2e588e706d70dac5c645cb8c1616fc47385cb17ce0c545e245cb866a0254473861303aa351c2ef95390b963452305c8e70406304c303c315187d172e3df85ca8b7f0cd4a408094822710143078fcb062a31ea06ec5bf080a10245bd40c1858a044c26d80dd01810c0e2b491e68233046418145b397fe36d45ed450b89ae142a2a6c7a70a99143e95788f4897b43f47fa85b321d1105e3cf8a5087c74254364439f87de184c1144399873e2b7209bc1370e7a2af211cc2bf07ee49b2101c335049a02520edc613168d045630f84d702360454074850f005900860108ede812b239c017850d07ea02540ed823908060e643fc8b4f04062dfc6da81bf10b621441f187a5060e2d7c6478b4705fa44921f1c5ad29f21cac5cd4399812a0fd401781db0732080c3ff85ad03c628b45bf439983b60fd45a742d99d4e2dfa11ccb8d03b70fd4286802f012a076c11c802f0366177c2d683f50406105a11cc5ad0406078c61981b507260edc7ec41db83c230fc0ed8c8f099a08e438a85df081606cc6e585350f4a36cc69883db281a2c9a11cc1e1191e102c4b1885b10a216b46468be72966109459341db987e076c2058d411d961eac71f41db83c208e416c81d5060e0f8c647839904d2076c1868ada87c71c94303871b29ad0b6611c81e107c6323c0ab876311ea214416c87150eba2ec21f1c23903c201043b188f510a20b648948c4f239a2ec216cc4bd047330fc39282d909990256017850d07ea08e404a84f917190ae637882b8812b025430281b30bbe16b47258416812b177c052860b07c611fc39281d52a56535c8988c0311e6255c04a85350a862b6c26b951101de479a305c3e3099a1a0a1f1d12901490ec65a48db516f508e6017850d07ea0ec411c85ad0bbe182c302840b036619f43fd83e28cfb18143fc84cd1b9614d472581e31b2519ee69885431a95182e30587770999182e39285c2847308e41d844418ef62e3211cc5c308160fe40528c8f0c0e392c11c87fb0882349211cc0a50e6a06cc2ef840b29f6372c4b1885b11a6188c44c80ed02da14d4a7d8d41047247d2303c40b12c644c447987250bd653ec1838ca08c0b31643fd8c3e8b7f52940df8d2516f60c545aa4443815a5412218c851088610c2017c8e7005d16862a18bee896f50fc339448395b61324601446389ae15541b08751090201b43c1436f845e084a12ac451005d091e2ab84d70c3e091c12a83750b1e111c08d80e9240500be286802f08c60dbc0158d47090612dc21c82268ad726ac3278d66896f01e45cf448388c60dbc6b04463805e0dbc01584258ffe15ac26b80430e72471c47d811b0a561ed4212845780da1dd221ec1c91a61057e311806101da057a1edc54503490e665af81d517890dbea41802e84771ffc25b41578c262ec2017c50d07ea00bc0ab8d6f0ff2382c1cc8e0b0ff21ef48f2830511620f6c1ff837518b2352c692823b180610f46b5862917460dbc1c9869a847708ec220c62917460dbc1c981b11e6a05b46fd83e3860e32a20abc7fb1a8e1fe47058157073301c41dc83e31161055e70587fb0ff2479418288b1187e34541ed83ff06ea3504a7d815717ce0e645c6843d87720f8e3d188d0873318a43de8e0b0bca06c40bb83e31e6a150c1c68d31025202a20abc7fb0ff20c141ed87bd06ea53ec6a083ff23ca345461f815707c608ec5c641578a9216fc037402f805e055c6b7431b807a2e7a0abc02f0a1a0c3c6a3402f82ae01c401784b907ee0ee49558e0b015a0ac422b831b09761c64520807b09ba5232017c50d005e1ddc6a541a197f2178c5f6415787ea14340178d4b18b211041cc84b902fa0684a6b8557073203bc0ab810506de505a1ccc40307324aac1dc867d29ae363418381a9193e324c2f1843c87330e640ea83b0888314340178d4b0b7e00146c643a18c1e35aa1b7cd6b0bca2e8a017c50d061e00ba1b1c5431a9d08ee95583f90c46066c0c8823b01c203cc339867a8083183c627402f8a1a0fd461f802f008109de23c855d015e4a8a020d46704ee01c41dc92ab081618a470587bd06de192c31c88f32262090c0d786d30ba6120c02080630582061401680a3042101063de83b91c161974020873f0152049437487e480831ef41dc8e0b0fee0f5c1e783d91c020494020868f0fc909dea3384de805f0fd42868c3f005e14b20d4c557088106863d285790c3e16842238246805f155c70587bd005e53ec0d083b90742))))) (q (q (q (ReplayFast.packedGroup 6 0x304a241c7bd132d110e06b8595088511762018c1e8887170c2fb442ba57a319a1cfcb09073e34cc0bf8cee858f2e9c6048c37058e30f220bc417179a0c1c7538bb6882f515c5ed43f980e631ca1f0c07317a90e6647a839910a2259a1eecc25062a301a1ced4d705c50e6647a88ff10a222ac95e86a9060e30b496d8c1886a3035c5d8431d80e6309a13dd4550dda09ea171c4050c520f94a52825b035e0e3c0cb427180e61a920cbc69f07521acc69240d7834637849fe824d0e6902de10f8dc5083e035c20f8197016d088618e8638839721444cc4197832e11842d341a3849a072a0c6cc030a922b6a022c045169d06261dc864e824b04549704109844215f497f407391ce0cd40398097024a04241fa8307187d0496084833500e60fd4609410981ba042472981250346062406e810903220ee4039818d066a00bc04b83070e9d06363d28e8f13ca373452d8e1308ea0d44138857b07ae499c0548e0101221fda0c4c0dd1be6042619a8073012e03741dc810929ae0624a7281990f4a36bca888c0d10060c1c2664109866a01cc04b81a307c204941718109060e2f9a084c33500e600bc04b840b01ba189c2d6839908ea02b40c681af048644c44798307021218e21ccc3072a410b8e19a8073005e04942eb85dd07c2068c04b80dd05c60e6423a848287332f841868ad685c7037414e8b390332191c597412587c2068c19a8073012e102c01786270b5a529431b81af10d20c1c09241a3866a01cc04b840b01ba0ee401785ad073221a43df81a3035e52942ee839d0eee0ee41718f6319010e6619a8073012e0374017839908ea08e41ee4399866a01cc04b802f0b5a03741f083dd0bba08e40cc87a50eee0e646d78c8087bb102c1ee43e1a2b203721d0c64715e90ca672994d6853b17bc6de41098a6a352c33d834b021234e20c6c0ad2981049609281379a8e06fc68a41258c5223cc898863d026e090a039c0dd049a04941948e8f0f4a0ee40cc8647041e45047f68073053a063432b81e883370c543c4412581ba066c1dc84430249081e18a8c58824b371c103824d024a0d3e1a78c1286ef1004619434f86260c545744207849a049475e8c3e824b371c06e819b07720ddc0928207069e451c30683a1062a35bc2b5836a8743329463f80dd228e183420281bf0ad652921a7c0dd0336081c092837700560d3c1f0831507410f861b585d707c20c4c59b43e186322ce21b5c405294a06fc1b5434f833603741bb8207024a00ac1a78239080a0f76a5281bf18fd049606e819b032204921bbc0dd03360644a2983768733322c63a8c830a06321a1bbc0dd0336394c0c88df3024a00ac10395210c5218dc4799131064f36d468a4207883a0ee40c883f9043a0c9c1038feb2472105a1b5c3151a490d3e3078ca085c732142eb8c86858f14f435741db8daa1f920cdc24d03b6066c60942c5815e0d3a14ac6ab190d066e0ed80dd28d232342028bc51cee3284a6b80dd07720a542eb85e3194a066c64a42958c52037431b94a511e623d40d7913110a221a41148c7f02da36d40928ca483b7371c162829529ae0dac0ed86290c6e23cc89880dd28d22f9ca0b863d020a06bc1cc86790b65076ea6b82950c5218dc47a88512a3605b41b580dd03b60ee41719417020a1ffc489872707ba0f4c163923901210b8e314863711ea214458482e283b7535c14a86290c6e0dac0ed82e9167225bc2158377164d0e8e1bc8b1c86d703741b58c0328d20c545f3436b852a535c0ed836b167e0c5475e8b2686d718a431b88f510a2546c0b68b0911e644c406e812505c618f418a81af1ade21a41a9cdb51a490b8e06e94690b2a34e2092c3b91c161ef470287470e820404092927f0fc90a5614a81db049a03741718aeb189e175c2f18c55053631121a7c4791d110b8e14a82c5849a037462c94690c0d0a5614a80dd07722fec2eb85e317fe066c5f7429b8dd602bc23c8702852b371c0ed862929020a542eb8b391ad616541a58d5c852b2cec6b7859506963582101cd350bae34ca0edc1db29ae080c14a86290c6e23cc8988133290200ac6da8dc317b50a560ed8505052a18a4a6b82030c6e23cc8988133290200ac6da945f1b8631d214ac41d03b618a41018313295e44bc5f3420383b603741dc8203052a2efc2eb85e31782066c5dd429582661414a40802b0bae517c64242398bae3282101c1330406520401585d717f5080e0ed945f0c5252b4282841d1d3a152409982031a7d076e09981db049a313c101c5d703b1066e70587bd033638120edc24d1762076ca57862703b1076e1268c1283b35204015419b825204020c4c6131789055e34894ab181505160df858a826f102468a40f58c1e17ac2bb859081bb037419a8095288a030606080a501ba0cd404a9369051a1102060c0dd066a02540ec80dd01820cd414680948183037425c8627014a080c0608137038e18e4479913109de2d3a060c335012a037475e84b9014a080c89481db018203d45bd8ab90a022e2a08cc5491b8103d65628505168d03065a68b4906322aba052c0dd066a025408c87f9014a0304a4c80dd014a080c00281e301ba0cd404a82bf031204643fc80dd028a080c25c8335012a181420e91d3036637d420e8e39057e0b6c07a89170e8e066c52b414582321fe406e83352816025208cc0dd066a) (q (ReplayFast.packedGroup 6 0x97e189850506323042118c1b70c26003c03982310c5209c412f827d15ee2bbc0d086390a6a1a6439c8e5d167610847238af084fb097c007807316220c1c5868a5329161eac13e828906d22c72138c04304bf003c57e800f04be1cd418a948b261a09f43d5828906d22c6a12fc073162108c606b800f15d506de06b825f036e09c41188313177a184415a8dc7176509c61898ba484bf06dc0218231862608ae18c8bc2836f003c56d41a191e623d447f913110a222ac31e9125092a48320cbc0d715d5060642792bd167105ee191922d1b6905c639c934117221ffc24e86e3297a1dd2067c6eb0e0a027658f9454801f19d40074039835e162a007c00f1a96027401c800f02e2033a04ec00f191a00e4314800f013a033c30983ef0aae4b840bd86e7018608ac42888f50cf618e20bdc0af08a6142c12f896882e33234314834b1a71043e6458b091a6d033e0078be68073035c61f800f807232a4007803901630c1c6704039801e0c541878c64801f13bc202862900720274099807305d2003c0b8810f07d205ec63889f3193202c46518a6518fa0e3c354858b137e228c0db80cf09f502c60398c710bba108464980b118f905ee0bd819703020fa42028629071e162c58181af271e357a0cbc6130c5201cc67f85031a0e18e429b845b19f505ee03985dd02f610840c0cdc31a4905ee67f8cfb1612213c89880b11b6a33a20b8c00f007202740b882311add05c62ee8d59015e114c2b49164821f300c007c4ef013a161c0f58595021e184c18a800f1b8652049868ca50f56406c63f400f8c5201cc635853d162e50dc47988f522622144007863c821f18a40398315177a0e745da406581ae304a01cc039013a5394032839905c609c2032c0d700e60f741a880651822312c5848851114a23d43548a0d18622994629406581ae1a0a01cc5950072184c34f4039813a16542218065080a18a431b94a511ea00e40d7885107ca0b8c12d851322490196270858700ca184c08781970be6150c29a92e12a2202bc229850b27d21342087c58709c2019430983e080cb18a40f594170b1218dc03288f510a20c5400782e3224a542c187817b02e202e44ea85ba807301cc2818bd2801f019403986a513b64494a85803902ba060405c800e813b043c6a081a1021e02742eb81d7a906351a0d0c10f1a82043c0b2862908e60b1a0b2c0d7187d027608780d703ae027418e862902ca2f8469f8c85069634ca0b2c0d7021e075c04e831d0c5201cc0b281a110a223d46a58b171a710c766048c3d0616305a04ec10f01ae350418e85e30bae0cb41cf862908e601cc206885111ea18e46a3809d0cf510361b292bd013a33c21cfcc35013a30ea196cbdd013a2f8a18ec473187e350431482c78c6e23d4428807317ce4af467a41d7821e035c2ca82c7063a30e45f08d3f190a075c699431d88e601cc2eb8be70342215442888c911ea090418e94811a890c763148b172902080a120cc09187a30dc0688240858f1654087847301ae01cc16386290c6e23d4428831d17c20e7c642431d821e11cc06b8595058e18a431b88f510a201cc5f381a1873e10aa0b2cbe7021f0c740d0832d021e0fe40b287ff290652648e38c9d136631e20b2c6130c524af442888f50c6e178c3ff85731929043e1968165021e371c1d4c30719b1043e95e8851114a23d418386a90bd6043c66e8e97196d043ea2b810e82cb0cb40398d050732175c03983a90a1a520c0b243a980e61cec7028d0887330fa430984050c521034a528637071a06bc21888f4865b010ca7a832d177e0e642f185d717760a6c5e0439980e62ed41f284050c52096c1c78416828b0e3c0a2432d860e371c5e641a1863a18a41cc94f50342120c19683a91932327c95e884f10a244c447a863d0bd618cc0d78ca30cee324a1d4c3e90c5204cc1d48c9713de2c5c29e88f311ea50dc187913110a215f431e43a98c524af442788512262229447a830f0c7a1aa458b8c5f035e0ea463b432d863a0e64a7a81a10906101418a832d1ab60c1c5818cd7071e09cc68d432da9ea06842418629257a213c428913111ea0c1c31e86370bd606bc2f1832d199a19dc66d432d834253d424192bd10a2229431488f50c72213c898863d035e14d41f489ed071a1d2420e832d015a0554508821089070fa43148073090631ac6388501162d120e03983151a190686314827103422ef45e1839d832e2c5a0d0d4f504e20b8c31481970c7214d418a8bf90342175c2418bfc87330c741cc839d0af6152c65083e90c2618a403992bd0bc6214445288f513da18e41c685350b2e324c05685228b2f0c3c2ca8c648a970c741cc857b073a07ac2a58591862a35aa2bec2290d9e08aa2a5c61309c210143148133257a175c2f1884f10a244c445288f5060e0c5431e82450d5218e4032854b119a20ec4228d848af70e74039857b18da175c2f18c6f013a31a22bdc39d00e634142eb85e3062a33ec04e8d068a471bc4330450387d2184c280c8f311ea23fc8988851115618f4114859713d90e761f48613080a18a420694a50c6e0e340d788f510a24cf41144399863a2fec1cc85d70bc62fbc04e8bfe832f23cc47f9131115618f435481af032d0e661ce8270863b035c2778351063a313c2eb8500863b0c741cc8a0d0a03371c60f83072906303a277c0d7040e) (ReplayFast.packedGroup 6 0xf3c74e80b08087010c6e3819a813f054c588404387ce027c18a8629001e020c0c9803b00e6010c11b92e907a6039404e8d25028a3432053c3151ac9027e06b800f010608dc1e78e9d040d02764898d4302c9020e041809d013e1ccc18a8dc71add027e3088315001e01cc04f80a70752101431483e7043a175ca0b94a504b604141898307037e0e3409e8ce1196e02b42b684190dca08540a8828f0459029e039809f014e371c2c840a78c22175c189813d1b8e09cc1b5409f813e0c1c286409f8c220c5404f8dc71a05027e20285d7294a34340df945719d50276041803b1ac200eca0f8d5d080a18a41f385d7282e529412d8105060e06bc0df838d19a62b7468c40838076035c6268c550076035c3408073036e020c29e8c590ffe313c2eb906c8107189c31c88ff184e22ac18386a9040e088460f4065862a35ba021c3ad05f100ee04e800f0c46087406b809f0106003c04f80650086027406b802b014e00ec5938fd3102a3a72053c623043a04b497f409f801e087405a837501ae003c04e8043016a2c9c0328623043a135c97f857f014e163c23c855105321494070809e814f53ec0798629087a029a079cc3d18721c8461a40b580ca010c04e800f0c4600ac31385eb164e3f4c05381091a62135c0c985651b5e142c2a880f30f42457c23e852a814f53ec3358d3e81074bfc39c857f1b8e118a032c8f32262010c06b808300ca520405a8c3e810723cc8988043013a035c015862700ca30fca948db5198a370c68a40658086027459340438246003c09880a7013a01cc03280430106095c0878c73032e31fa041c0430246019400780a7013a020c4519131021d020e039831918e21aa4041404380ca101431481310246029c04e88f3226218f412281af020a4e3c0158db50086020e18c80831b8631f2032c0a700c904c6053809d001e035c0918623043a04c418c8ca88247029c04e8afc814f0c4c053410f8c52101412281050c7a06bc1868623043a043c0c9938f005636d497f8dc502be32dc091845f0f42169a0afc749261a45e48a487d51c5a1222087c629061a057c0159481021e336438881c9199d057e6da85eb1a3a370c66c40a7814e01cc04e815e832f44c445186a882bf2c440af802b2906066a0afc62907ce04f40cd825702a7051458e413d880a18a41f386f31672175c12d94a5282e0c1c1c6838f035e04145868add163904c697f9483025b371c02187ff27a61e1c8e340a78626029a087c21d0c464bfc2bf84d70b1e1ef42838736814f065c04ec00f00fb20b41e98875030608d40768a4d0aae50fc0a9809f02bd003e0078105013a029c087807d048218a43ff8e6f07fe091442d8c8d10a22c2469c407d821e029c04e800f01ae135c2aa822b025a187c03a873906c201f4118921b0262429c50982230e1604f472042318e720d8403e861f021215548bc930d01561b0c230848523ea51646f6870b0edd04b603987ff1b8e004c9e9921b19ea06ac096422b82ae043a096cf4b1f8205fc115410f814e0274007810501ae04b41188121063a18a412f840b048a216c428810f001e035c04e80a7025a08c4090831d0c52041412f840b0c261db429e8d3884bf32ec62d834b198504b604e8d4b013a04b46468317164d04b606b800f013a029c096861f02120452120c0d7013a30fa096c073187e32340828317025a0484593412d8c5233d46a092bd109e3314898812c822b155c08a422b9646032464241c58a1a4af465e418785a20f04a7b41818c220ad20b2c56d05f604e2053cbe7013b029c0b281c50c52003c0828405048a44c4451920d071a216c428912502da23cc282809d00e62bbc3548af11b0208ac1d040a7838a02740b28629001e041420282452262228c906838d10b62144892816d042a141403983071622060435480a7163a2c340c380aa838b035c0e28c12845716ac01541c581ae02740dbc31315d502760b28613001e04140db8629080a50dc122885b013a04840e2822b00e6326c29b80ad0dda515464a8b1f12d108ae3148405048a216c11581c590a22c240cf409d8c520414202824510b62144892816d0c26505c89888a32a16030ca1b853500e604840e2824104be4af4650809d26e5097e03980ad0dda515458f870501a631a2120c12104571ddc63241c590a20c54183850d257a1aa46708cd904ae32da0dbc0d71826035c0db8770830f07140c342218ae230ca0dbc121001d0596007810500e605941a88629080a091489888a3036e08845648bb50d522edca2b8bb884430f9c189830713da2b34565838f28ae2b3a0dbc1b704562b220dbc313062a2b620b2c00f02422f141838bcc82af520c212413984f6525a007c0d700e6003c0ab81b70c26059409c8c0915e6320c63386290a7e088209cc0d7001e055c0db816501fe30fc3148b27019252b479886c1016604e2118c073046230245798c8318ce322c31489a5133108c6118862904821cbca56424196420d2c59242318c26090457088cb10ae52820b2c043036e184c0ab80d7001e01cc0b28c0915e6319c64586290a92132431c8c5b11e623d48988851257a321403a8dc3052905960db8157001e05943148b2704ca352a0b2c15702c906de5f38157801e06dc118827104be141406b815701fe1ffc7a5425f8462035c12f81b684e306dc118804301ae))) (q (ReplayFast.packedGroup 6 0x45c016812d198a351c67a8d31081617741f680ad01f1053609681111a9504c630988f3079218e2096c131001e036c08b812d02ca05340b080e1005a02bc0b7830f2a45038607081a882c3003c3cc802d015e05fc0b7414d82ca00b40b0830f029a33643908cce82c30594007812d0f3203bc08b802d07d2184c0078d591ad6178c0b0803a82cb003c095812d805a045c096811102d60594057816f032635742eb82771ac1064e016812d02220594057816f0a7a05fe6b582770bae35ba0b7c40507d218a4309825b071a03e20b5c117022204b4016816508b605ac6b2816f061e14320b7cd610246108468c416b822e04b40888165001e14f40b583731a1905ae29e845b005a35bc21081231a4905a637892e30fce1b141a2416589ca0d8c6b2416182da35ac0bf83551a19053647a8851224a14340bf8cd8827312ec15c916504d611b2096c629005a184c0d08638825703bc2ab861f281a0424509870f022a0244970874501521bfc1ef9240803302bc2b484530a120c0c28883470f3a006208bc131001e146c61f800f0a36044423f8c1e82231da40074093a2ee15b2011c023012503e6309803b090e5292070c015025900b600780e1005a02b4a0d4093876a0614337406381264b7c959811702221c4c0e1812b00c609e2016c0e1001e18b42b180db015a10e42b68651078212ec04c9439070204e412c802d029a03e47f485270c4a1ee43c2833082a7060c09ec0db0a5d038673180e08267155ca1c412d8b02194a070c12d17ce03846014123875a1efc168873f0e8a04fc7c181da81c31d7c00780e1024604f409994e4827b1d7c007813d0a6a14f409085a1015e05540778bf6827b18a4a1b8639020a23fc45586a9127a2f6a091c00f0a362ec2070cc0301c2054c308853d17aa04c4091813c82a72f540708131024600bc00783f701b6057c0a9860d29ae5394491810903322554a0685570f16045421d90a304364b820a9c13d0a86054a0afc869039e05ac0c2835482a710145fb8bef17b603bc2b281bf0086529209ec4050c5218e44799131048611c42d9413381de155c99b4131a88a003a070c00f01c22ec2096c00f0bfa03ac1fd8233030602b4298800e824f1ffc27841098c3e0422091c5ad04a9046e08d863a823b07ac093410f83d6078207ac1c7018d02960f580a4812b0cd404a402f866a00ba079c1690665025e19a8096807b07ac01e407989c201e206dc0db058102fe0f580be81cb101c175403f807e0972070c11d07e902d620980b481b3525c117838081af135c30f85570dbd033e20983bf016b200c25a409d88a200aa041c36f0429019631495352579010e5fd85d717fd00ee314850f0c6d003e731800e807305840f4400f8072323400780430c2200e406b8c3f164e18a429f82b50c7233144799131007634546da81d88077184459382b5198a0c5ca2b8d4a801f00e401d800f013a01946a0800f007602740328083008600e414d80731a6214dc22485e320aa40ec8368773163e12c204ec00f007202742c380830086184401c80d700e630fc67a8d472a4217ac47991311b6a34541d680b5088e112469880af0dd61c1205ac5eb11ea234c2bb807301ea164c19d833d06b502c631386291875027602c8d408107003c02180390076197404180650db241946a085e304ee34c2041c00f00b200ec32e803900861b64a90906480b3064c7824043807200ec69c4039807201643148043007601cc0f38c9b0c220fe4041802b0162027431c853f0d321c34578409d8086016401c807303ce00ec64d83f9010600ac05884050c520272058c611080a18a41c786a90b16228c45481af226222841228639020a14d493c86988107010c02c803900e6079c01d8c9b07f2020c3088629028a02c42f586390a7e2bc412b8af8816301cc0f380590c52010c01c803b19360fe40a28405013b23cc47f9131115618f412289ed035e04141c68c7f0c222bf415a8add18c9020e2028629013a23cc47f9131115618f412286a913da06bc0828083071a2b7439a409d8c222c5c31c853f15f5020e578831918f900e602c8629008600e4041809d016202bc31780af00e6033c6548c7f0caa2c5a058c08300b2010c64a86110c5214dc05a409d80e6010c639403980e6079c00780590c52010c04e80390162329201cc0af03261e4c106838d007102c603981e700b218a4021808307f2051404e80af0c22101463f83ad042606bc11c94a4813b010c652804300b2020c1fc8133192a01cc0f38629028a184420282190a6e1774a1b8639294a096c45081af037a0e3463f87bf083200041c383850b7216dc59583211c363e241e684d309aa0bb41294083808600ec64d405981ae304c021c083013a101431480590c22010c05888a3115244c4450863d048a18e40d78105152a1a5a058c0b100b2010c0cd8313060e1aa433c8e9715fd02c602c807306262c4202cc0830086003c039809d016218a41f380ad0782029c33892d3035e07442c5816f071e01641838cb68163184418a86291a1a02c405ac63911e644c427f80a6816314d429b82c519f9029e05693c4813b010c06b9483040d020e01d8043014e19e40cf40658326360c974805101b21bec339835c8087003c0418193007601cc021802b046e4ba403283d301ca02743994043801e020c0218315046e) (q (ReplayFast.packedGroup 6 0x4ec03a882d1ad6049c32c878f0782234203ec7f9015e0064062948900ca1fec670806923ca04ec1c7860507ca0c8c314821911621ef403e828504ee356429b80e1024e037c6b5938f268e06bc28e863d1c420392070c0af00ca1fec00c80c500fa1fe4a448ce101c20c1c09f4065815e006406280690c0a18a43fc8305079e479409d87bd01c6019422091e304fe216c6a080e990a24e3c0e0858323162264093406581c602bc3fc8019018a0c141ff83cf00d2181445887bd00ea3504416812700ca06bc37e85d10afe16040548557023603a450940e3815e1fe400c80c52912331403491e502760c8c302862904320c141ff88b10f7a01f4075812701c609dc07c8d3101be35042bc938f268e0dfc0d7851d0a52090c710901d1eee217c17a83cc81d702bc00c80c500fa1fe418283d90782029c782867103a2063c166867e81c30c141ec87bd192203ac2fe84b70df903160628d46815f1fe48bc8019015e520c66e8769044d02be00c81d6812f2d3c02c8c3281273504a9089ba80c745ac4a740199ba6006202cc61300b10066973801880b3177c04b401980c6016409386130032025422085df015e1fec6708d0d012e286c0498d24815f177c3098cc519ea025c50d8d1501271c1c30240199c96018c02c81270ff24ff4302813b1b6a216c42880190bba024c3fd91251ab205b405783c102d1024e00c85dd0c62018c9fe8605027636d442e882110b6231c0df809300b2049c30986270b5a1fe4a908d31015e038414288fb0aba03bc161873f22421c043f7846f0f5617142fd84ed088e4592077c7f90249006603193fd0c0a04ec6da885d1042216c42881bf0812024c02c81270c26372c00c87fb224a542c670816d01860f041aa8d0d01ea0e3c736401980c6016409387f9026219ec07780191a824af44a78cf50f560ee409487ef0fc61e7c05440939c96018c3fc8059012604ec30281271cee184c6da885b10a20444114413f991a1fec654413b9a4a1fec68a412797ce1fec6014063a5ce018a092c13f1cbd03d66da81bf04320f941c7832301c9018e0ab806301ea1fe402c8125080a02fca728154824b055c05f8b8c81eb055c02c80630ff202fc48c8b4e812f06d40a0406382ae018a049c09707e9018e3fc917900c6095c3fc8563238e05c4440856c80c71da4031823d00b216b43fc8093080a03d42b786eb015e13446ff87390eea1a4c23686db05c903d63fc8e4b0b5a359ca7291c70f56035c07a8d191cf2357207ac5ad1ace189c07a81bf18fe1a8468b40f58b5a359c6e591ed0a6e354a06bcbfb1cf22f6a049c06300b21fe404987f91c960cdca728e6f238e0ffc3d580d71a1e39e469940d78b5a04dc19b8dcb23da14dc69440638ff245e43b487f900b2018c3be8c3e80c70fd40318097866a04ea02cc0f5012e03b402c812b01ad047e37381090249016602c80f5012e45a422085df1ba6025431385ad0ff2047c30281b3024e1fec6a08cf51c9609fc68a41279ad634340bc8d4b1f02343208fd2b31d6e21d40f2925a812f03d402c86b700fb0a1403c844080b301f46f980f51ba616b4142861100b251ac6478147074a29640c88189012e0ee4a7f86050816047c3fd8d250ad635640df85371b95047e32e82850ff2350464680f91a621b6422490d30296053c47d8f9304160bbc9ed90ae80b3016407a8dd3024e1fec6708d6b1a1a175c1f28e4b023e349430281bf071e0c8c10c863d1c4a0392093c0f5029a35042eb815301d60fec2fe81270691054e142865d191a1b64832414d81ea0a143088dd30b5a4ff4302814d0ff6131c6b38d590a6e372c72581bf1a49053607a8dd3029a159c646414d998a0c2c6a5412782a608ca07ac1570ff2049c9fe810f169e03d40a6840502ab2e640aa8b950e7210a20aac5dd0a6e372c0df8e4b16fd053609384e7021e2e32049c0af0ade1bac2678dff0125049e6e98e4b0126049a09cc8ff115625142018bcc825b2f540ea8c26822f055c022d2d1020a00f45c6810501ba00f45bc80450c520f940828117028a00f45bf8dc3025a041401e8b6d007a13e2096c10500e200f45cf810501ba00f45bc8105007a011431483e5028a0b62091c105171901169fe81050089045e038831a822305b478241059cc6009e0079445004d03860778018805b34fc2eb8d44804f00b408b812d024602bc088800f004e036c070855701de184c662952108162d6c08281548247003c0138111025a045c016879901b618a43098cc51a8234c433d840b01be178c67a8dcb02fa057c09b4111801e04ac013c12d022e18a40168613001e009c088876904ee04e431b8203162e048a09cc00f004e044408b812d027209dc0a641398aba02bc1d68138824734fc2f58d448223009c09681170c5200b4309845b0222048c0a681310c710536479913129a104c61b68d38804f04b408b8629005a184c112800f004e04c42d6802f0ed203e431c88f510a20d946a080df19e904c6096800f02621da407c4131805a045c314812d004e04c489886130c7223d442881c50816090c09b8027001e036c09681170c5200b46a08d3101be057c67a41318c2623cc09882030c6d03e63258d370a6e34ba013c12d022e00b4309814d0c9603e45328d15004e4e3a07cc02d022e04b40a6864b0c52184c31c88f322623fb46a38327075a) (ReplayFast.packedGroup 6 0x2bc61f40fd8e961cd207cc0190f3503ce006833500860064007809d164e0394075d30d22f20bc46e187cd01e64a12006c043001a520c070d4810a5900360758623008653ec10e80190c5a00ac0588b2701fa13ac31b88f3226203e40068dc71b86038462c400d80860034036c5550ffe01b207cc04329f602c400c862d09d618dc479913125fe03e42f8930d22f2370c0b181670faa4a041d840fd8c4608740218019001e37ec75181830be2352c07cd4fb01cb006407240f5801e2e32075c04329f601c405880eb00e200ac00c85eb0c722c8c29f8d3281d7010c03888f322622c9c0758ea701dd03ae02194fb01d6370c077d4d1187d03ae00c800d01cb30fc2648cc481c7038c59b8313193d038e18c831515f1037e1e28ac306262d7206bcac706322eba067d4950b8e4bfa038c01900e2001400740c5880a0dda060c40508b902fe1238d46813b519ca7d84f50999024e00c8b8d158a14145a740758b2a0112021d45f008501a600c800f00e62de2032c47b1a49010e02181eb012a019403483f50a1a006408e91690ed6114400c8c270e4a3422034c0690032010c08e806522d201d42288bfe80eb160c4279131100611449f794990d963152034c01900862a5c08e806522d22f349f785df0c4e00645d8840b0e4a06cc4b185f529ae21742ab8109104204542de846f2505019604e80190086047403281cd07ea47e42ef8a97179a06344018eb7064a17cc5ed87ab11e60c8c1c88407036a2092032c04303d602548fc80650a1a114401585df1622309c00c8f85226223cc4ac8d0c80cb4e0c02184510056177c40184130032019403485490be623cc898888b00ea307ca4c87f318661eac2cf40759f0a272c2f440699006010c0f580e280cb47e46548ce106122cfa021d3830085018e40191d880870064007804323f22e8c5af831727de2b12021c803293211440318019001e01cc0218b7880c700640078b6c808700640078b4f0032003c0f1840b16be2e7c5bf82bb07d606fc70780c48033006403192e700861fe406f860480331fe48bc801900d2018c05f806515d501be2aa806c80d302fc03192e7187d0196021830d0a19018e032806325ce01a402187f90eb6035a034c06325ce0064037406580861fe406b801925ce018c186806e80c71fe48bc806500c614fc318853500ea010c2868f8510ba208400c8069018208ec01583b908ea1fe4a6d8d5d0dd636a490e91c70aee0b7468c87ab08de06fc2e0407580c614d43fc806d8e72471c47d8e450f6a01b2031c0430a1a0194186806500324b9c03480c1047611d4194806280d30194021801900d200ac25c867900ea1432034c0430ff2035c032830d00ca03940678f85226223cc973804328ce024c0348cec81cb019402180e5051a143418692e7008633d2072c0430ff2039428687270e761eec3da811281cb0194067c04300eb0c246394065819e010c00c87f9018211d411d802b01ca01d42eb80eb0a1a1c9ca2b87ab03ba0192075c019019e030411d802b08ea01d42eb80e50ff2102c39540e5835e06fc434806481c323cc898835281bf040c3a483f481af45e428640cf8086006458840bf80861fe472a83f4812f524c64140938c4e15142ee863480eb006459c40598c26024a021c7f922f2010c03a801900de01643fd807d86223312031d521034901660218075003201bc0c58d4a80874e0c3fc9179019e1fe402189370f563adc216821f08a201d400c802b0c4e016404b854901ae02fc2ef807d17b62f341918407036a0e44814806311222fec46d8df104dd035e5b6830916bd016600c8adb158a016458e40cf8346010e91393830ff245e4021409798062e8c02c8d248087006402184510056037c07285491c96078c04b8b4717622f6c0d98391077a3f6204bc09700fa2db414e8b5e80871fe48bc80df01d6152400c84510056189c72580431762304c2a680cf1e65010e2a48451019e535c19287ab01c22f34021840b01ad03860708cd9053a3282075c7f922f20392074c74101fa19343f140e58032114401580df00ea32a462c8c03053a338203cd129166a01e456240df8ff245e406f8df300321fe4071c45116762bac5868ac5081606cc4b1885d2932223c1928b1d0f5640a206fc7f922f2037a070c6270eb24af206fc0192a261fe42288b3b15d62b6c5868a1b158a52640678b1d281e2ce2062c21902f501f62ef86270ba901d68fc8de100fa01d43fc9499238e520c3d580b1015e0064a41802b00ea1fe48e383570f6a23eca4c873900fa2d3c614810f0b5e0e440368555089a3f62057cb8d08f6345203ec0750ff21ce48bc91c711f61ed4376854f00fa043c22c40758ff245e403a407d8aaa115a03ac7f907821bb42ff8919066a00643fc802b00ea39bca4c91c7015e0ffc3d588150bba031460f8caf160201f40df85451b95031600c802b0bba30fc03e83db164d01f62fa813713f901d600c802b0ff252648e387ab00fa0c3403a40af8a9e1ce437680b30ab647ec8b28b1f030d01f600c806520362baa03acc1f203632da034c55b06f5019658e8019a5ce02bc00c87f9018a5224032802f1a1a1fec67a4065815e006406280690c0a18a43fc8305079e479409d87bd00ca1fec03e80750882478c13f885b01d235aa03ac07d0ff202bc00c80c500ca1fec18283cf23ca)))) (q (q (ReplayFast.packedGroup 6 0x25940004059a4ca1b42022c00518ad010e0028ca6808313f49db403d893e034c01e83af0942435a01ec4ad2a1d00ee0028d56805f0014996402d800a342a013c005167900967d78019800a2cf4007c005114d00360028d4880130afc20a91c3011a0afc20a91c322ba0a5c085808f05bd001600c800500e6153c0044005800a00341fa8a0b0011003600c8009022e00346e38008801b0024002850d001e01b4006400f800a2c42006cc27003206046804009801a0374004801900e6107471c9179261a1d241dc87cd1c6a02ac8c4400d800a3434004801900ea0014012800d0012009c0079293003204b40344027801a002401380051c0e0c6456f4027800a00940068019162214145ea40258012006403a821d001a00240028025001e188c0139293184d009e002800d001e0024202806929024c3497f802b0f5615d42ef84c2804b002400280252252309c0508796804b12e489486270012001400c8d01162e23cc8988dc31b6a33aa007c019007a003c5a9831315690036002804319e9002600c8009020a0254002800d1a190026002850d00120c3459f800d800a14341878009800a010c00c8009020a025467a4009800a010c00480a519e9002600283f5008601a40068009187d003604e8b8c8013003400485ad000a14340218019004a1324a148b8b19e61774219802c804b010c593400d800a0fd428680430032519c26f80f2801300140218019005e12e40078b6e800b002400c800500da00f2004c019000a003401e85950012001400c8613004a289400693fd0181009600693fd000a002400c8a97001a00f402180bf000a010c0ba83ed0c26006461f8d410bca00ea004c0250032001401e800d0b2a002400280270082003400c803d008a091c5ff4045a9ae00645d8813917f618a42f286368083006421f8bb0804b4ff4006c019000a00f40f58009066a010c00683950082107c95992df035e01143098a9702ea160c512809b005612e442983c70bca0094a5a83fd017a22241a080e302861e3c30f8e08808b01041268009008a0032020c00d000a006402081d5152e12e41a74041800a016400680090082076202cc0610019010600c843f01ad0036006824d0086001400c8027152e12e439a40278012010c5f3400d800a00640068027152e0762013c00900860064002800d099a2e9c5f28ad10c52152431c88f32262272c6e18bd6800b01046f08005049a0102002c00500de00140218b8c800b01046f08041000a00640078043004e08f402c82170b51016600c8043004e003c703871e808b1d7c6014005808200240218019001e133401384b90c4e00145f38d4b164e152402c8639016e23d40e58d38808300640228117008101160208009008600642a7800f00cd010600c8065020a01142ca804100df13e45b6406580820024021801900ce003c25c83e500120cd400c862700c2370c0328081028a14145ed406180c20202033c093168d0186004801900c20c343e04061842e2c32020c0190082045c0209483005601b43ff8e6f1b8e010c00c80eb001e0dec836855b0bba2052020c041008600640918043003212e407a40418086006409185ad0012010c00c800d261a1efc2668b27187e352c68a8137023100360048043099a2c9c0728d4a80130064006804502ae0064006804501da01c400693fd00ce010400c800d008a188c07681050012087419a859500c2033ca4a80c11bf6498c4a280af05a2228c3de859a808300240338395001a0f9400c8627087e177c020825b01821d5406240678032003402280ed00e200640068045020a0024033859508b1019e00c800d008a188c0768105043a0cd40678540801b019c6f0806f00ce003400c803d2526010c39a400d80de019c00680df001101be0338de100ce01bc00680092252006401e8319174501be033800d00f1019e033948300860384033c06700121ffc00c8dc7238e52642a7800f06ae3f940378019001e00f45a88ac081032bac18c8c5880cf00ac313800907ca0cd400c80171b86019418c8c59028a3492032c09f15d5005e38f818b167d002600c8009008a019404087bd043a15e416485cd09b2136c0e0801700ce1afca6a889881030064004804502ae01943de8019001201140828335010202be31180ed043a018406794951132498ca6a408180ca006400480450c461302032c00927fa0064004804501da0194038c5570256055c08f40658086002400c81050c5a13aca7d80b1008a0cd431b88f32262188c076821d02ae018406794951bf6498c16880ee80130194002800906fa010ca40873480cb00246f080650086003407c92930e6a0ce4949821d1b8a042426b8621083e03dc0fc819d0a2a24d42e480d50e2e1c3c37b8081012202a41f1406580860024006862d09d62c9c19a8de101f24a4c39a8623043a4bfc6fd80f70cce058c2e487872372011c6e791f50a423b32006c0190c12003a004c21d001a00243de80710af20b240e084db00ce12fc27b917e8013010c058800d015e002407e930d1b8e370c3d58b8b00ca30f207ec04301d601b46a540eb803200f4a338b8316922ae415a8b6480130cd40218019001e13d404e800901d603ca004c0190ffe0dec73791c70ab62054004841a81e700645928c3d19861cbc33440af808602c407980f9225203f49868dc30f56) (q (ReplayFast.packedGroup 6 0x4a640089358810f021c07a81f3013501e603c80e9167d0416066801921c103ae0828f208107009ca048083163a0474075811f044a069c37a8027101e50641f980ff0c0619740688f3a81d703ac0418b1c823f020c1d38b1c823b513401341138cba044a041c11d15d6020c013411d8812239c0468b3b004e2cd430b8b112a66513405240b5876602d208dcff30b6a43ca068cb3515b6034457e41078abe0032075c107004d02be3bc80af00c903a607480eb1ac903ee8d3952681ab03ec777903b01aa412207dc0fb0032037481b41198a3a445208bc0cb01ce473c88441159df2411406a90528227044c7888f1f019e3c32089c11321b2037486541138032035487540e781ce039486c411197f605d4087cd0502ee2f52085ceef01b63baa084d10b019643f2080cef102023bba083c80f07e102167538dc30109040e5f0803b17bd02060408102820b3c940768f0e820700ec784410181da3ba207ecf211e4a036c78940fb9dd6033c774404d809a353492240f98fbe2822029c04b08d2271c32d805281ef3e1c2e740f59dce40b40fa8fd881e73be482280e720c1034e069904b20c6033c81e40d381a6036c076903681a74124069903a8033129400c40ef894e0062076c4a3003103ae29d801881d3151c00c40e789420062072c4ab0031038e2f0801881c3176400c40df8936006206ec4990031036e24b801881b3124c00c40d78922006206ac48f0031034e2468018819f122c00c40cd895e0062065c4ad0031031e2548018818b1d9448440a380e62c9a04ac05508d24bb42cc826e81271a3434a408d9ed652042288089810a00363a5800c810b028c03240818bce0062000c001050101ae0448018804325d40358020805b0834016403d807a134400c40798a720062035c1ef03ee07cc76a4061a3424e8c27982c880a701dc28c80bd090900ce01980188077112400cc01911ce33f4030806b00a62fbc01d8d7f0c2e10dc6a7406b909e44c401d845100f235546da806a80c301845ca40798076203c6228ab7086a476a035ca1f1a2d0186a01880f0075014e01d942b101e0066698801900a61d2c030405380a6333a00cc03b0032520c259401980a600ec00c8ccc80c3006401d405386e200ea022c1b507260f52016c07901490066400894310023ebc6a68bef0806508c0168d6518862cfc7348107109e44c46de8018805b0c645974019847e0b9c015400d9d4e019400c91f9001a0c346e380668033009c00c806100f9006600c80b100890066063924f018e019400c8073005a371c033806b060e010a016c01900e600b41f2808d064606c41c98401018e01940408053012625142c580c5114617e444d806681030e4c0b6817502f202540428621290615040408043253e0c1c3d5872700cd014e49f913b12822494016832303620e4c20080531092216c4468201047e24e41b386b111f9014e01683e506460e4c44389ad067e1a1402994830101014e1c98053253e1eb43c840c78ffe0192062c0c507ca0f9c0168753008503160d883930802109c4518a5311161eac6f3842e8183107408082fe817f50140d34097816e025c0648bde806700cc5189052817b18648d840bb86220c6465e40b7819603345e240b1816202dc0328319001a2adc097831100cd02de05b91f9001902de058824d061a019a058d3fd004d02ae4008454813707fc7ef40798d4601e40f681fb1fbd01e677781f11db5016602c8079061e026a051c00d061e019a02cc30b062a016204cc7f90c89014e2ed80528107185455b40698292020a029c39502f2421a017c61b28b10086017802103fe07f4768402f9dba3fbc0fd8fa28047398c0298567005e02b402983c101560fdc05182691b4e20f43458b2b00d219b415880e70e32008c0a5826080d3158c034802382b20264011813c814702b41e080ab01b6145c2ae8793030a065423e83431b0d014e05683c10426036c1e081d10ce6028c07381d30156056c0a885630242085402982e1057a463480440af84c60a443ab8761223102ae0568132811f1634133919f011d0016002824a814b001406340a1800a2d2a04fc0051ac502760029172813700146304095800a3002049c0050ff9023e00285ec811b00146914085800a35a2040c0051ad901f60028ba080f300146444059800a3302027c0592269000e00193650d3a01e435a83591212013a03cc00326ca1a7403c895d05ae09b41e8828900fa0eac15b407d8512105415383830d7a013e3a180848067442c86f848d21d9000e001841507f60afc10e91c326ca0a241d583c30201002677c85a320d9000e144800305aa24f400483ab055d002605d81492625000e49e80bb26ca0afc20a807d00060b7c019804f011a03ec77a86c680071c043898003001101f69b2893d05120afc09080bb00364d14922931302e609ac9888689056501e615f939f22a901c60028d490abe352c0398b2700fa01c48bc4075a3aa01542d24073800a3524a118071800a20046a4406f900201bc20e87f280df0eeca3b406d80ee1212034c3f7076a4c9c13a84cb0dba0cac0474067800a337a032c0051ae100be0068005288201949fe8d0b1ada300462b8067005e348c94f8421281e1eac3fc8d69061e337ca5c83c101d1019e002830f04e6337a032d44100c300146b885631e0a036405340018b62) (ReplayFast.packedGroup 6 0x3c4c0fa8030806f014c2e980318f9e00a487840098012006400880932379006e00c801121da46f40188092803304ec02980191e4243b428f8f9b0136437c01b808d16564a6485e80890a3a445417b86ad0017094402f80d70056006c7ae813501720434005883f03760a1a018cf2100d6022401340198136002401880190126045428f8ecf02762cac94c8f010112147479586ad01ae006c9a18ec8813702249ac40318276014c08a8f0f0a3e3e54044851d01ae438c04d8b2b253200ac858801b0b6a094417b8f5321ce00c409a955300160d7c0dc8b188137014c78781f50127024c0524053816a3fd404480b51fea02747fd809b1ffe02d47fa8e0d01da036c0668ff11fe6014c771409b816a3fd404d84c516c23fc47fd80cf01de3fca04dc0b51fea02747718e0d1ff6006406e8ff11fe6473c04d809f28dd02d629a807e80c739ac9774023812a018c011810705e5018e0318023016a31342908ab6816b03a468c808d00560c943d58e63014a18ac204847b1d96340405a8d5c81671fe406b40958ff201fa042c2050107021c000407b823643b2000c105000101364e380d28003023401583c10166003406b820f015a000409487b500ce0e244e380d30dd202ac04880a9079e06b48a5804d0271000603f87ef0a3a0002032c10b1de2418c06e904a804f041c01180270146048400b40278046021406b802680bb034402e80b701922fda02ec0d1016e326a02cc20915a10146028805901b101460329048809f041c28c8089004600540088585090a04c432d8663298e0cbc38e4043aab20472013c08315b50096087833502f20442002c00520c9007e057813700f900160028ef301ba4132002c0051de6006483240059c52007c012804f00ce022426b8027000a0144021868d29fa46c46e280a9059d013e012801f1c52013c28c903f011601ec24080bd00ba473c01f80fb00e61f8203dce290116468428f851d1656113c04d806100f50176714808b2342147c28c80bd008247548e791091ebe3f3c8508f9d22363ff40ae81fb049e017419e84e28127084c3eb87df025d013e027802501ce434a027c025003e38a40278093017a473c87f80e5022d013e012801f009e024e04d804280f742847ce9119217e446c7e78e27227a0a4a027c601004a007c714804f0087010c87f404fa39e024c0274025803e38a47868f230d1a00942328469013e004494c91b10a3201ea012c6b90d1a38a426b8027012a014476b92ed0896161c16491991dfe04ec78f802b2a4e3c9c07180f91dc202ec781401f9c52007c7868f1f018e3c640128f270112022e1e585192331009678f80c71e3204ec714802520e64c1c770808923423bec28c803f089e16740158ed701c600a201fc0890a324c1c05e91d50059009678f80c71e321e040448f1f018e3c6471491a11df600942c3803f1dae018628c859c804b468477d8f1f23aa3b5c2c6803e803f40fc00f80cb019a38a487b80250a32022405e91d50dad009671485190112113c2ce86d6803f032c066813b21ee007c59590b70a3e022428e8f972342443401290971aee21c443b919d006a20bc475808b059603fc7ad401f819a032c87b8e29003e027c211401f9c52018484b80411eb6147c04480751f2e0f2c7e4808b003e443a09ec13b0055036683180d920a904ee011812a820b008c03f40ef811a4db2075c0eb020a442c07790de826304c403e41398cba0aac3364101820204e406680ef207504e683180192079042e08580cd01be412209bc06708c904ce00390f91ac902ee19d8396805f02ec66b830d1a7e00ec6b24005805e0012098c477000903de07b8004825f0c0400240f981f20012029c053000901360268004825b3cfc00240bf817e001205ec0bd000904ae99c8004825342cc0024127881e0012055c0ab0009026604c8004824b11ac002406f80de001203ac0750009048e7d7800482430dc4002411f8506001208ec29f0009044e844800481eb0e6c00240e9943e001206bd42b0009030651e80048163282400240afa80a0012056d45b0009029e39180048143464c002409f8c32001204ec559000902262a98004810f20040024085901e001203fc649000901f6322800480f7190c00240798c820012039c63f000901a630e800480cf186c0024065a08e031c825405981ae036c82b404381ca442201ccd4d0009009e478800480471584002400f8716003c8c28ee2801f07ec0fa8fa6801b5144002400781d201e459a4005813a00340078027000a027c2ca8042800b010c00780270072008c0f58007001a02c43a48595261a1974057855d28be02343df8357000a02847fb404380ce0034032830b008500e600680f500c9008e03e8e630112398c03940078046016415282a3000e02c404680a50142078c0438eda80474b44042400780720eb40468059014e0a943788b2b0dd201ec00780271e0a01a4003815b001a003c01380230aae025403f40a7811a0164006800f004e02b40ac8151272e1bc459580230aae01fe04f81128073016403f828b011a02c40078027014e00e4782407f80b20a8c15286bb231a01fc109405980b202760078027270651140444059813a1b84374800d00ca047402c841d23a6030208ed24f013b00340328043062a0272039c00d00ca003c0138073288a03d618a80428137))) (q (ReplayFast.packedGroup 5 0x4ec00f8019167200e459a84010726048c00d8adb0c2e26fc12481df00ba2c4445287a510a20bf4114401f827600640048b38803304ec00f80250ff252640468b1d00322cea012c13b003e473442888a503be008e0748b1c803f04ec0918ada803704ec078401987d2011200ac00d1951003e7318d388017021c47d40078276025c02c8b34800b00048e783cb0fd10006002800100a2000400280070016026404f80670099002e0038001000a02b404f806700e6271c0194007800200140324001800a002c08080010ff2023400283b700da0e24332865b0fc202bc3d44001827602341e08005000e002c1d581010d0e00540078d970001003e09d83c100ee4bbc0038687011a002c3ed80730b4e013a005c007011204ec1e0808d0056001c00280a501c6002c04380011d564c1c007400b889e00263fc80ae800f00e40028007007a0234053844e800f04ec04680050782111403b806d210a4d7c05080f50056029415e80e309d204ca002c3c1000a04ec37486ed077a0ab43ef8007005602c4052806b01c63c84057802301c601ac2328f09010201bc01740078dd20edc15687df0fba0294035801f018201f403480bf004a3b4a002c7df0162009c03f40018016002403f8001000a014c00382a7054207ac019851d00ee263c8389025203241e418f8f4a800f07ac004807f027600040028007008e1a1c0194007800e014a004c00500a6002400582ad000d002e0028083014900260028085014a00141568053206a07dc8364007a06a07bc7e04001827600140008009000a111407b802b001a12f40038005009611140214009800a012c04480af08cd001600280f30012002c00c910301ca3c9200cc0cd018e3c6a005c0f3001204247904009822601e403391ce800b014c00480eb000a3c84885800b0112442c06f90ed1d56003e04587e080173c8406f90ed1d5604ec28f86c3011200fc7cd91a11656121428e909f217a445401a86a705ee002a002c00f0012014c002801901fa033406e90ee8033006c07580890032022c8d080610062033477e8f2d00523b62018d11d215200a47e8401b9b2a033475a4019811200fc2274005801e0024075813b00a6006c2da802b25422ddc1548041000a006404483ca8033006c2da80eb00ea006200dcf2f019a447a00cc019019a3cb477e8ed90092023a00cd11d21523d847e882d3011d003e00480eb0276014c007913f00aa006407181f5005603f46ca803f0fc10066075810702763c8488580df00d643b459f8b59000a1d3408c4009801211bc08a868d003d002609d80530032006c0048f13022a07d402a80571f8a424c01b802b00f6) (q (ReplayFast.packedGroup 4 0x48c007801f000e3504070803b1ea1000e3fc80b1000a4b44046813d014a038c00180b3003e001c7a88ec5020600ac79c81771a81000600c87f9002e035c3fc80b10012002c3f9811f079e0f640928001000a1f9c062812b0a3a035415582de8017006c004800b0f6a0484074808d0ff202c4000800501a61ba43e780ab012202a41eb83cf09ba06b42998d7d0052009c01280130356003410880210149002e005808d0ff202c400d8001000a4c1c2428389003a004408086e90f9e02ac1eb8d7d035600b200dc09d0129005600d8023002900ae09d8062801b003409c400380d6000a009c13b002500a609d805a804f04ec9e940258276475a011c3130005007e09d80fe80334b440568019027604ac043808d02420274836802b01c20034001809f1a7e0c3466b40198032006e18c8002803301c40954003a5a2028c0018017a5be049c290812a8007048c09d8adb02762bac09d8039166a185c00d8019014a000c3fc80e9011a2c7459d8db510b621441148b092a1605b457e80c3002e007c5884017801a04ec80d87ab261a005a00fc00d07820fdc134843b0f860d3498883d70fe9000e09d8003114644c4074808d0745000e006813b00722cd459f8315241a2bf400b8003163a0e3c58882db018610444279131011a0de200cc13b0046) (ReplayFast.packedGroup 0 0xc87f9015e000400c80150ff204b4968808d027a1fe405880050006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39254 : (runProg 6 (evenMask 217) (s39254,get4 s39254 0) p39254).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1.H4 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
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
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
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
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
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
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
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
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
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
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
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
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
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
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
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
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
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
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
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
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
  have Z1479 := (m.upC 28 0 [24, 60] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1487 := (m.upC 28 1 [29, 12] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1491 := (m.upC 28 1 [30, 12] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1494 := (m.upC 28 1 [24, 12] (by decide))
  have Z1496 := (m.upC 28 1 [20, 12] (by decide))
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
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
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
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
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
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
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
  have Z1977 := (m.sepC 38 (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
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
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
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
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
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
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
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
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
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
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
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
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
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
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2849 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2855 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2858 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2860 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3022 := (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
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
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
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
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3853 := (m.bitC 58 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4013 := (m.poolC true [7, 37] [16] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4041 := (m.poolC true [7, 61] [16] 0 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4313 := (m.poolC true [21, 22] [16] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4317 := (m.poolC true [21, 25] [16] 0 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4341 := (m.poolC true [21, 41] [16] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4353 := (m.poolC true [21, 55] [16] 0 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4381 := (m.poolC true [22, 35] [16] 0 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4383 := (m.poolC true [22, 35] [32] 0 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4413 := (m.poolC true [22, 61] [16] 0 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4431 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4448 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4472 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4475 := (m.poolC true [26, 35] [32] 0 0 (by decide))
  have Z4488 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4499 := (m.poolC true [26, 55] [32] 0 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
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
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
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
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6025 := (m.poolC false [3, 63] [12] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 63] [60] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [12] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 63] [12] 1 0 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6282 := (m.poolC false [10, 57] [12] 1 0 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6290 := (m.poolC false [10, 63] [12] 1 0 (by decide))
  have Z6291 := (m.poolC false [10, 63] [60] 0 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6315 := (m.poolC false [15, 34] [60] 0 0 (by decide))
  have Z6317 := (m.poolC false [15, 39] [12] 0 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6319 := (m.poolC false [15, 39] [60] 0 0 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6323 := (m.poolC false [15, 43] [60] 0 0 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 57] [12] 1 0 (by decide))
  have Z6341 := (m.poolC false [15, 58] [12] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6343 := (m.poolC false [15, 58] [60] 0 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6347 := (m.poolC false [15, 63] [60] 0 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6507 := (m.poolC false [27, 43] [60] 0 0 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 58] [12] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 58] [60] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6650 := (m.poolC false [43, 63] [12] 1 0 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6670 := (m.poolC false [51, 63] [12] 1 0 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6698 := (m.poolC false [54, 63] [12] 1 0 (by decide))
  have Z6706 := (m.poolC false [57, 63] [12] 1 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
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
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 43, 57] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 63] [] 0 0 (by decide))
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
  have Z7413 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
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
  have Z7470 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 43, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 63] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [43, 54, 58] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  intro h16 h24 h62 h80 h84 h103 h108 h124 h126 h127
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u20 := (R u84 Z989 84)
  have u88 := (R u24 Z1201 24)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u111 := (R u127 (R u109 (R u103 Z2422 103) 109) 127)
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u125 := (R u127 (R u109 (R u93 Z3147 93) 109) 127)
  have u63 := (R u127 Z3211 127)
  have good : Claims4 f s39254 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R u127 (R u124 Z3296 124) 127),Z7396,(R u1 Z3 1)⟩,⟨(R Z586 u16 16),Z4374,(R Z586 u16 16),(R Z586 u16 16)⟩,⟨(R u29 Z1554 29),(R (R Z5185 u62 62) u126 126),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u109 Z2315 109),Z6262,(R u109 Z2315 109),(R u109 Z2315 109)⟩⟩,⟨⟨(R u65 Z129 65),Z3546,Z7492,(R u65 Z129 65)⟩,⟨(R Z958 u20 20),Z4602,(R Z958 u20 20),(R Z958 u20 20)⟩,⟨(R u103 Z1808 103),Z5454,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u49 Z2529 49),Z6558,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z298,Z3765,Z7804,Z298⟩,⟨(R Z1197 u88 88),Z4815,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z1965,(R (R Z5623 u62 62) u126 126),Z1965,Z1965⟩,⟨Z2734,Z6817,Z2734,Z2734⟩⟩,⟨⟨Z483,Z4072,Z483,Z483⟩,⟨Z1407,Z5002,Z1407,Z1407⟩,⟨(R u109 Z2122 109),Z5990,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u49 Z2895 49),Z7082,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3333,(R (R Z7419 u16 16) u80 80),(R u65 Z27 65)⟩,⟨(R u109 (R u93 Z663 93) 109),(R (R Z4415 u62 62) u126 126),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨Z1606,Z5236,Z1606,Z1606⟩,⟨(R u109 Z2362 109),(R (R Z6319 u16 16) u80 80),(R u109 Z2362 109),(R u109 Z2362 109)⟩⟩,⟨⟨(R u84 Z177 84),Z3613,Z7552,(R u84 Z177 84)⟩,⟨(R u84 Z1023 84),(R (R Z4702 u62 62) u126 126),(R u84 Z1023 84),(R u84 Z1023 84)⟩,⟨Z1831,(R (R Z5492 u62 62) u126 126),Z1831,Z1831⟩,⟨(R u49 Z2576 49),Z6618,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R u103 Z336 103),Z3825,(R u103 Z336 103),(R u103 Z336 103)⟩,⟨Z1254,Z4850,Z1254,Z1254⟩,⟨(R u103 Z2013 103),(R (R Z5696 u62 62) u126 126),(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨(R Z2785 u126 126),(R Z6868 u108 108),(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩,⟨⟨Z505,(R (R Z4116 u62 62) u126 126),Z505,Z505⟩,⟨Z1442,(R (R Z5049 u62 62) u126 126),Z1442,Z1442⟩,⟨(R Z2183 u108 108),Z6046,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R u124 Z2986 124),(R (R Z7173 u16 16) u80 80),(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3408,(R (R Z7450 u16 16) u80 80),(R u1 Z44 1)⟩,⟨(R Z746 u16 16),Z4472,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5268,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R (R Z2482 u108 108) u111 111),(R Z6374 u108 108),(R (R Z2482 u108 108) u111 111),(R (R Z2482 u108 108) u111 111)⟩⟩,⟨⟨Z244,Z3649,(R Z7690 u108 108),Z244⟩,⟨(R u93 Z1076 93),Z4745,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1857,Z5537,Z1857,Z1857⟩,⟨(R u113 Z2614 113),Z6706,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u24 Z365 24),Z3888,(R u24 Z365 24),(R u24 Z365 24)⟩,⟨Z1330,Z4904,Z1330,Z1330⟩,⟨Z2046,(R (R Z5736 u62 62) u126 126),Z2046,Z2046⟩,⟨(R u127 Z2828 127),(R (R Z6932 u16 16) u80 80),(R u127 Z2828 127),(R u127 Z2828 127)⟩⟩,⟨⟨Z536,Z4208,Z536,Z536⟩,⟨(R u124 (R u84 Z1459 84) 124),Z5096,(R u124 (R u84 Z1459 84) 124),(R u124 (R u84 Z1459 84) 124)⟩,⟨Z2213,Z6114,Z2213,Z2213⟩,⟨(R u124 Z3033 124),(R (R Z7201 u16 16) u80 80),(R u124 Z3033 124),(R u124 Z3033 124)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3467,(R (R Z7467 u16 16) u80 80),(R u1 Z91 1)⟩,⟨(R Z905 u20 20),Z4532,(R Z905 u20 20),(R Z905 u20 20)⟩,⟨Z1756,Z5426,Z1756,Z1756⟩,⟨(R u113 Z2510 113),Z6442,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z282,Z3724,Z7758,Z282⟩,⟨(R Z1144 u88 88),Z4773,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z1924,(R (R Z5582 u62 62) u126 126),Z1924,Z1924⟩,⟨(R u124 (R u84 Z2663 84) 124),Z6774,(R u124 (R u84 Z2663 84) 124),(R u124 (R u84 Z2663 84) 124)⟩⟩,⟨⟨(R u65 Z434 65),Z4012,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1369,Z4966,Z1369,Z1369⟩,⟨(R u103 Z2065 103),(R (R Z5805 u62 62) u126 126),(R u103 Z2065 103),(R u103 Z2065 103)⟩,⟨(R u24 Z2859 24),Z7026,(R u24 Z2859 24),(R u24 Z2859 24)⟩⟩,⟨⟨Z560,Z4322,Z560,Z560⟩,⟨(R u93 Z1496 93),Z5141,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨Z2251,Z6182,Z2251,Z2251⟩,⟨(R u124 (R Z3099 u108 108) 124),(R (R Z7303 u16 16) u80 80),(R u124 (R Z3099 u108 108) 124),(R u124 (R Z3099 u108 108) 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R u127 Z3300 127),(R (R Z7402 u16 16) u80 80),(R u1 Z9 1)⟩,⟨Z599,Z4381,Z599,Z599⟩,⟨(R u29 Z1565 29),Z5211,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u109 Z2326 109),Z6282,(R u109 Z2326 109),(R u109 Z2326 109)⟩⟩,⟨⟨Z159,Z3566,(R Z7524 u108 108),Z159⟩,⟨(R u84 Z967 84),(R (R Z4615 u62 62) u126 126),(R u84 Z967 84),(R u84 Z967 84)⟩,⟨Z1819,Z5459,Z1819,Z1819⟩,⟨(R u113 Z2549 113),Z6570,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z321,Z3795,(R Z7818 u108 108),Z321⟩,⟨(R u24 Z1204 24),Z4820,(R u24 Z1204 24),(R u24 Z1204 24)⟩,⟨Z1969,(R (R Z5641 u62 62) u126 126),Z1969,Z1969⟩,⟨(R Z2760 u62 62),(R Z6841 u108 108),(R Z2760 u62 62),(R Z2760 u62 62)⟩⟩,⟨⟨Z491,Z4080,Z491,Z491⟩,⟨Z1411,Z5007,Z1411,Z1411⟩,⟨Z2150,Z6006,Z2150,Z2150⟩,⟨(R u113 Z2934 113),Z7089,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3352,(R (R Z7435 u16 16) u80 80),(R u65 Z31 65)⟩,⟨(R Z694 u16 16),Z4431,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R (R Z1653 u80 80) u88 88),Z5247,(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨(R u45 Z2386 45),(R (R Z6330 u16 16) u80 80),(R u45 Z2386 45),(R u45 Z2386 45)⟩⟩,⟨⟨Z182,Z3618,Z7556,Z182⟩,⟨(R u84 Z1030 84),(R (R Z4715 u62 62) u126 126),(R u84 Z1030 84),(R u84 Z1030 84)⟩,⟨Z1835,(R (R Z5504 u62 62) u126 126),Z1835,Z1835⟩,⟨(R u49 Z2586 49),(R Z6638 u108 108),(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨Z343,Z3852,Z343,Z343⟩,⟨(R u93 Z1286 93),Z4859,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u103 Z2022 103),Z5710,(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨(R Z2810 u39 39),Z6877,(R Z2810 u39 39),(R Z2810 u39 39)⟩⟩,⟨⟨Z509,Z4134,Z509,Z509⟩,⟨(R u84 Z1447 84),Z5063,(R u84 Z1447 84),(R u84 Z1447 84)⟩,⟨Z2187,Z6066,Z2187,Z2187⟩,⟨(R Z2997 u126 126),(R (R Z7188 u16 16) u80 80),(R Z2997 u126 126),(R Z2997 u126 126)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3433,(R (R (R Z7454 u16 16) u80 80) u108 108),(R u65 Z64 65)⟩,⟨(R (R Z772 u80 80) u111 111),Z4492,(R (R Z772 u80 80) u111 111),(R (R Z772 u80 80) u111 111)⟩,⟨Z1723,Z5279,Z1723,Z1723⟩,⟨(R (R (R Z2486 u80 80) u108 108) u111 111),Z6390,(R (R (R Z2486 u80 80) u108 108) u111 111),(R (R (R Z2486 u80 80) u108 108) u111 111)⟩⟩,⟨⟨Z261,Z3675,(R Z7714 u108 108),Z261⟩,⟨Z1091,Z4753,Z1091,Z1091⟩,⟨(R Z1866 u108 108),Z5544,(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨Z2626,Z6730,Z2626,Z2626⟩⟩,⟨⟨Z380,Z3980,Z380,Z380⟩,⟨Z1349,Z4926,Z1349,Z1349⟩,⟨Z2050,(R (R Z5745 u62 62) u126 126),Z2050,Z2050⟩,⟨(R u127 (R u103 Z2833 103) 127),(R (R Z6944 u16 16) u80 80),(R u127 (R u103 Z2833 103) 127),(R u127 (R u103 Z2833 103) 127)⟩⟩,⟨⟨Z543,Z4232,Z543,Z543⟩,⟨(R u29 Z1476 29),Z5108,(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨Z2230,Z6134,Z2230,Z2230⟩,⟨(R u127 Z3038 127),(R Z7273 u108 108),(R u127 Z3038 127),(R u127 Z3038 127)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3493,(R (R (R Z7471 u16 16) u80 80) u108 108),(R u1 Z101 1)⟩,⟨(R u84 Z920 84),(R (R Z4546 u62 62) u126 126),(R u84 Z920 84),(R u84 Z920 84)⟩,⟨Z1761,Z5433,Z1761,Z1761⟩,⟨(R u113 Z2514 113),Z6502,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z286,Z3733,Z7775,Z286⟩,⟨Z1148,Z4780,Z1148,Z1148⟩,⟨Z1940,Z5594,Z1940,Z1940⟩,⟨(R u124 (R u84 Z2669 84) 124),(R (R Z6783 u16 16) u80 80),(R u124 (R u84 Z2669 84) 124),(R u124 (R u84 Z2669 84) 124)⟩⟩,⟨⟨(R u65 Z452 65),Z4028,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1382,Z4972,Z1382,Z1382⟩,⟨Z2069,(R (R Z5845 u62 62) u126 126),Z2069,Z2069⟩,⟨Z2869,Z7039,Z2869,Z2869⟩⟩,⟨⟨Z564,Z4332,Z564,Z564⟩,⟨(R u29 Z1503 29),Z5148,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨Z2260,Z6202,Z2260,Z2260⟩,⟨(R u124 (R Z3104 u108 108) 124),Z7314,(R u124 (R Z3104 u108 108) 124),(R u124 (R Z3104 u108 108) 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3317,(R (R Z7406 u16 16) u80 80),(R u65 Z19 65)⟩,⟨(R Z615 u108 108),Z4386,(R Z615 u108 108),(R Z615 u108 108)⟩,⟨(R u93 Z1582 93),Z5218,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u45 Z2331 45),(R (R Z6294 u16 16) u80 80),(R u45 Z2331 45),(R u45 Z2331 45)⟩⟩,⟨⟨(R Z165 u20 20),Z3578,Z7533,(R Z165 u20 20)⟩,⟨(R u84 Z971 84),(R (R Z4666 u62 62) u126 126),(R u84 Z971 84),(R u84 Z971 84)⟩,⟨Z1823,Z5466,Z1823,Z1823⟩,⟨(R u113 Z2553 113),Z6586,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z328,Z3810,(R Z7826 u108 108),Z328⟩,⟨(R u24 Z1211 24),(R (R Z4836 u62 62) u126 126),(R u24 Z1211 24),(R u24 Z1211 24)⟩,⟨Z1973,Z5657,Z1973,Z1973⟩,⟨Z2772,Z6851,Z2772,Z2772⟩⟩,⟨⟨Z497,Z4094,Z497,Z497⟩,⟨Z1416,Z5015,Z1416,Z1416⟩,⟨Z2157,Z6022,Z2157,Z2157⟩,⟨(R (R Z2967 u60 60) u62 62),(R Z7121 u108 108),(R (R Z2967 u60 60) u62 62),(R (R Z2967 u60 60) u62 62)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3359,(R (R Z7441 u16 16) u80 80),(R u1 Z36 1)⟩,⟨Z717,Z4450,Z717,Z717⟩,⟨(R (R Z1657 u80 80) u88 88),Z5254,(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,⟨Z2452,(R (R Z6342 u16 16) u80 80),Z2452,Z2452⟩⟩,⟨⟨(R u84 Z186 84),Z3633,Z7596,(R u84 Z186 84)⟩,⟨(R (R u84 Z1037 84) u88 88),Z4736,(R (R u84 Z1037 84) u88 88),(R (R u84 Z1037 84) u88 88)⟩,⟨Z1840,Z5522,Z1840,Z1840⟩,⟨(R u49 Z2590 49),Z6662,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z347,Z3856,Z347,Z347⟩,⟨(R u93 Z1299 93),Z4869,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R (R u103 Z2028 103) u111 111),(R (R Z5715 u62 62) u126 126),(R (R u103 Z2028 103) u111 111),(R (R u103 Z2028 103) u111 111)⟩,⟨Z2817,(R (R Z6886 u16 16) u80 80),Z2817,Z2817⟩⟩,⟨⟨Z518,Z4162,Z518,Z518⟩,⟨Z1451,(R (R Z5071 u62 62) u126 126),Z1451,Z1451⟩,⟨Z2197,Z6082,Z2197,Z2197⟩,⟨(R Z3023 u60 60),(R (R Z7193 u16 16) u80 80),(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3452,(R (R Z7459 u16 16) u80 80),(R u65 Z68 65)⟩,⟨(R u49 (R u1 Z846 1) 49),Z4500,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1737,Z5298,Z1737,Z1737⟩,⟨(R u49 Z2494 49),Z6410,(R u49 Z2494 49),(R u49 Z2494 49)⟩⟩,⟨⟨Z267,Z3694,Z7742,Z267⟩,⟨(R u24 Z1111 24),Z4757,(R u24 Z1111 24),(R u24 Z1111 24)⟩,⟨(R Z1870 u108 108),Z5555,(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨(R Z2651 u20 20),Z6748,(R Z2651 u20 20),(R Z2651 u20 20)⟩⟩,⟨⟨(R (R Z400 u80 80) u88 88),Z3994,(R (R Z400 u80 80) u88 88),(R (R Z400 u80 80) u88 88)⟩,⟨Z1356,Z4952,Z1356,Z1356⟩,⟨(R u103 Z2057 103),Z5770,(R u103 Z2057 103),(R u103 Z2057 103)⟩,⟨Z2846,(R Z6994 u108 108),Z2846,Z2846⟩⟩,⟨⟨Z547,(R (R Z4247 u62 62) u126 126),Z547,Z547⟩,⟨(R u93 Z1485 93),Z5118,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R (R Z2238 u108 108) u111 111),Z6150,(R (R Z2238 u108 108) u111 111),(R (R Z2238 u108 108) u111 111)⟩,⟨(R u124 Z3082 124),Z7282,(R u124 Z3082 124),(R u124 Z3082 124)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3500,(R (R Z7478 u16 16) u80 80),(R u65 Z115 65)⟩,⟨(R u84 Z924 84),Z4556,(R u84 Z924 84),(R u84 Z924 84)⟩,⟨(R Z1786 u39 39),Z5439,(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨(R u113 Z2519 113),Z6526,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z290,Z3756,Z7795,Z290⟩,⟨(R u24 Z1155 24),Z4801,(R u24 Z1155 24),(R u24 Z1155 24)⟩,⟨Z1948,Z5602,Z1948,Z1948⟩,⟨(R u124 (R u84 Z2674 84) 124),(R (R Z6787 u16 16) u80 80),(R u124 (R u84 Z2674 84) 124),(R u124 (R u84 Z2674 84) 124)⟩⟩,⟨⟨Z465,(R (R Z4042 u62 62) u126 126),Z465,Z465⟩,⟨Z1386,Z4981,Z1386,Z1386⟩,⟨Z2076,(R (R Z5864 u62 62) u126 126),Z2076,Z2076⟩,⟨Z2878,(R (R Z7068 u16 16) u80 80),Z2878,Z2878⟩⟩,⟨⟨Z569,Z4350,Z569,Z569⟩,⟨(R u93 Z1527 93),Z5158,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R Z2268 u60 60),Z6218,(R Z2268 u60 60),(R Z2268 u60 60)⟩,⟨(R u127 (R Z3259 u125 125) 127),Z7361,(R u127 (R Z3259 u125 125) 127),(R u127 (R Z3259 u125 125) 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3321,(R (R Z7410 u16 16) u80 80),(R u65 Z23 65)⟩,⟨(R u45 (R u29 Z634 29) 45),Z4406,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u127 (R u93 Z1592 93) 127),Z5228,(R u127 (R u93 Z1592 93) 127),(R u127 (R u93 Z1592 93) 127)⟩,⟨(R u109 Z2356 109),(R (R Z6314 u16 16) u80 80),(R u109 Z2356 109),(R u109 Z2356 109)⟩⟩,⟨⟨(R u84 Z173 84),Z3585,(R Z7548 u108 108),(R u84 Z173 84)⟩,⟨Z988,Z4680,Z988,Z988⟩,⟨Z1827,Z5477,Z1827,Z1827⟩,⟨(R u113 Z2557 113),(R Z6602 u108 108),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z332,Z3818,Z7833,Z332⟩,⟨(R u24 Z1221 24),Z4843,(R u24 Z1221 24),(R u24 Z1221 24)⟩,⟨(R u103 Z2004 103),(R (R Z5678 u62 62) u126 126),(R u103 Z2004 103),(R u103 Z2004 103)⟩,⟨(R Z2781 u126 126),Z6858,(R Z2781 u126 126),(R Z2781 u126 126)⟩⟩,⟨⟨Z501,Z4106,Z501,Z501⟩,⟨(R (R Z1438 u20 20) u60 60),(R (R Z5027 u62 62) u126 126),(R (R Z1438 u20 20) u60 60),(R (R Z1438 u20 20) u60 60)⟩,⟨Z2171,Z6030,Z2171,Z2171⟩,⟨(R Z2971 u62 62),(R Z7156 u108 108),(R Z2971 u62 62),(R Z2971 u62 62)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3378,(R (R Z7445 u16 16) u80 80),(R u1 Z40 1)⟩,⟨(R Z721 u80 80),(R (R Z4463 u62 62) u126 126),(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5261,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R Z2459 u16 16),Z6350,(R Z2459 u16 16),(R Z2459 u16 16)⟩⟩,⟨⟨(R u1 Z195 1),Z3642,(R Z7615 u108 108),(R u1 Z195 1)⟩,⟨(R (R u84 Z1041 84) u88 88),Z4740,(R (R u84 Z1041 84) u88 88),(R (R u84 Z1041 84) u88 88)⟩,⟨Z1850,Z5532,Z1850,Z1850⟩,⟨(R u113 Z2604 113),Z6678,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z357,Z3868,Z357,Z357⟩,⟨Z1322,(R (R Z4887 u62 62) u126 126),Z1322,Z1322⟩,⟨Z2042,(R (R Z5723 u62 62) u126 126),Z2042,Z2042⟩,⟨(R u127 (R u103 Z2821 103) 127),(R Z6910 u108 108),(R u127 (R u103 Z2821 103) 127),(R u127 (R u103 Z2821 103) 127)⟩⟩,⟨⟨Z525,(R (R Z4184 u62 62) u126 126),Z525,Z525⟩,⟨(R u124 Z1455 124),Z5091,(R u124 Z1455 124),(R u124 Z1455 124)⟩,⟨Z2209,Z6098,Z2209,Z2209⟩,⟨(R u124 Z3029 124),(R (R Z7197 u16 16) u80 80),(R u124 Z3029 124),(R u124 Z3029 124)⟩⟩⟩,⟨⟨⟨Z87,Z3460,(R (R Z7463 u16 16) u80 80),Z87⟩,⟨(R u113 (R u65 Z875 65) 113),Z4514,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1752,(R (R Z5308 u62 62) u126 126),Z1752,Z1752⟩,⟨(R u49 Z2505 49),Z6426,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z275,Z3718,(R Z7749 u108 108),Z275⟩,⟨Z1140,Z4764,Z1140,Z1140⟩,⟨(R u109 Z1905 109),(R (R Z5570 u62 62) u126 126),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u124 Z2659 124),Z6763,(R u124 Z2659 124),(R u124 Z2659 124)⟩⟩,⟨⟨(R (R Z404 u80 80) u88 88),Z4004,(R (R Z404 u80 80) u88 88),(R (R Z404 u80 80) u88 88)⟩,⟨Z1360,Z4956,Z1360,Z1360⟩,⟨(R u103 Z2061 103),(R (R Z5784 u62 62) u126 126),(R u103 Z2061 103),(R u103 Z2061 103)⟩,⟨(R u24 Z2853 24),Z7015,(R u24 Z2853 24),(R u24 Z2853 24)⟩⟩,⟨⟨Z556,Z4316,Z556,Z556⟩,⟨(R u93 Z1490 93),Z5129,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨Z2244,Z6166,Z2244,Z2244⟩,⟨(R u124 Z3089 124),(R (R Z7296 u16 16) u80 80),(R u124 Z3089 124),(R u124 Z3089 124)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3506,(R (R Z7485 u16 16) u80 80),(R u65 Z125 65)⟩,⟨Z928,(R (R Z4583 u62 62) u126 126),Z928,Z928⟩,⟨(R u103 Z1796 103),Z5447,(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R u49 Z2524 49),(R Z6542 u108 108),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z294,Z3761,(R Z7799 u108 108),Z294⟩,⟨Z1190,Z4806,Z1190,Z1190⟩,⟨Z1961,Z5610,Z1961,Z1961⟩,⟨(R u113 Z2713 113),(R (R Z6792 u16 16) u80 80),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z475,Z4056,Z475,Z475⟩,⟨Z1400,(R (R Z4989 u62 62) u126 126),Z1400,Z1400⟩,⟨(R u109 Z2110 109),(R (R Z5970 u16 16) u80 80),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R Z2889 u88 88),(R (R (R Z7075 u16 16) u80 80) u108 108),(R Z2889 u88 88),(R Z2889 u88 88)⟩⟩,⟨⟨Z579,(R (R Z4362 u62 62) u126 126),Z579,Z579⟩,⟨(R u93 Z1532 93),Z5174,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u45 Z2304 45),Z6242,(R u45 Z2304 45),(R u45 Z2304 45)⟩,⟨Z3264,(R Z7380 u108 108),Z3264,Z3264⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R u127 (R u124 Z3297 124) 127),(R (R Z7398 u16 16) u80 80),(R u1 Z4 1)⟩,⟨(R Z588 u16 16),Z4376,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R u29 Z1555 29),(R (R Z5188 u62 62) u126 126),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u109 Z2317 109),(R Z6266 u108 108),(R u109 Z2317 109),(R u109 Z2317 109)⟩⟩,⟨⟨(R u65 Z130 65),Z3547,(R Z7494 u108 108),(R u65 Z130 65)⟩,⟨(R Z959 u20 20),Z4604,(R Z959 u20 20),(R Z959 u20 20)⟩,⟨(R u103 Z1809 103),Z5455,(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R u49 Z2530 49),Z6562,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z299,Z3774,Z7807,Z299⟩,⟨(R Z1198 u88 88),Z4816,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z1966,Z5634,Z1966,Z1966⟩,⟨Z2750,Z6834,Z2750,Z2750⟩⟩,⟨⟨Z486,Z4074,Z486,Z486⟩,⟨Z1408,Z5003,Z1408,Z1408⟩,⟨(R u109 Z2128 109),Z5994,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R u113 Z2921 113),Z7085,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3339,(R (R Z7421 u16 16) u80 80),(R u65 Z28 65)⟩,⟨(R u109 (R u93 Z664 93) 109),Z4422,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u24 Z1617 24),Z5238,(R u24 Z1617 24),(R u24 Z1617 24)⟩,⟨(R u109 Z2364 109),(R (R (R Z6322 u16 16) u80 80) u108 108),(R u109 Z2364 109),(R u109 Z2364 109)⟩⟩,⟨⟨Z178,Z3614,Z7553,Z178⟩,⟨(R u84 Z1024 84),(R (R Z4703 u62 62) u126 126),(R u84 Z1024 84),(R u84 Z1024 84)⟩,⟨Z1832,Z5495,Z1832,Z1832⟩,⟨(R u49 Z2577 49),Z6622,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨Z340,Z3830,Z340,Z340⟩,⟨(R u29 Z1255 29),Z4852,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u103 Z2015 103),(R (R Z5700 u62 62) u126 126),(R u103 Z2015 103),(R u103 Z2015 103)⟩,⟨(R Z2786 u126 126),Z6869,(R Z2786 u126 126),(R Z2786 u126 126)⟩⟩,⟨⟨Z506,Z4124,Z506,Z506⟩,⟨(R u124 Z1443 124),(R (R Z5052 u62 62) u126 126),(R u124 Z1443 124),(R u124 Z1443 124)⟩,⟨(R Z2184 u108 108),Z6050,(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨(R u124 Z2987 124),Z7177,(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3417,(R (R Z7451 u16 16) u80 80),(R u1 Z45 1)⟩,⟨(R Z747 u16 16),Z4474,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5273,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R (R (R Z2483 u80 80) u108 108) u111 111),Z6378,(R (R (R Z2483 u80 80) u108 108) u111 111),(R (R (R Z2483 u80 80) u108 108) u111 111)⟩⟩,⟨⟨Z247,Z3651,Z7696,Z247⟩,⟨(R u93 Z1077 93),Z4747,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1860,Z5538,Z1860,Z1860⟩,⟨(R u113 Z2615 113),(R (R Z6716 u16 16) u80 80),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z366,Z3974,Z366,Z366⟩,⟨Z1342,Z4911,Z1342,Z1342⟩,⟨Z2047,Z5738,Z2047,Z2047⟩,⟨(R u103 Z2829 103),(R (R Z6938 u16 16) u80 80),(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨Z539,Z4211,Z539,Z539⟩,⟨(R u29 Z1468 29),Z5098,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨Z2214,Z6118,Z2214,Z2214⟩,⟨(R u124 Z3034 124),Z7209,(R u124 Z3034 124),(R u124 Z3034 124)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3488,(R (R (R Z7468 u16 16) u80 80) u108 108),(R u1 Z92 1)⟩,⟨(R Z906 u20 20),Z4536,(R Z906 u20 20),(R Z906 u20 20)⟩,⟨Z1757,Z5427,Z1757,Z1757⟩,⟨(R u113 Z2511 113),Z6446,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z283,Z3726,Z7765,Z283⟩,⟨(R Z1145 u88 88),Z4774,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z1931,Z5589,Z1931,Z1931⟩,⟨(R u124 Z2665 124),Z6778,(R u124 Z2665 124),(R u124 Z2665 124)⟩⟩,⟨⟨(R u65 Z441 65),Z4013,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1370,Z4967,Z1370,Z1370⟩,⟨(R u103 Z2066 103),(R (R Z5809 u62 62) u126 126),(R u103 Z2066 103),(R u103 Z2066 103)⟩,⟨(R u24 Z2860 24),Z7030,(R u24 Z2860 24),(R u24 Z2860 24)⟩⟩,⟨⟨Z561,Z4326,Z561,Z561⟩,⟨(R (R u93 Z1499 93) u125 125),Z5142,(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨Z2253,Z6190,Z2253,Z2253⟩,⟨(R u124 (R Z3101 u108 108) 124),(R (R Z7305 u16 16) u80 80),(R u124 (R Z3101 u108 108) 124),(R u124 (R Z3101 u108 108) 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R u124 Z3307 124),(R (R Z7403 u16 16) u80 80),(R u1 Z11 1)⟩,⟨(R Z612 u80 80),Z4382,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u29 Z1567 29),Z5213,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R (R (R u109 Z2328 109) u111 111) u125 125),Z6286,(R (R (R u109 Z2328 109) u111 111) u125 125),(R (R (R u109 Z2328 109) u111 111) u125 125)⟩⟩,⟨⟨(R Z162 u20 20),Z3572,Z7525,(R Z162 u20 20)⟩,⟨(R u84 Z968 84),(R (R Z4616 u62 62) u126 126),(R u84 Z968 84),(R u84 Z968 84)⟩,⟨Z1820,Z5460,Z1820,Z1820⟩,⟨(R u113 Z2550 113),(R Z6574 u108 108),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R Z322 u39 39),Z3797,(R Z7822 u108 108),(R Z322 u39 39)⟩,⟨(R u24 Z1205 24),Z4822,(R u24 Z1205 24),(R u24 Z1205 24)⟩,⟨Z1970,(R (R Z5645 u62 62) u126 126),Z1970,Z1970⟩,⟨Z2763,Z6842,Z2763,Z2763⟩⟩,⟨⟨Z492,Z4083,Z492,Z492⟩,⟨Z1412,Z5008,Z1412,Z1412⟩,⟨Z2151,Z6010,Z2151,Z2151⟩,⟨(R u113 Z2939 113),Z7092,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3353,(R (R Z7436 u16 16) u80 80),(R u65 Z32 65)⟩,⟨(R Z695 u16 16),Z4432,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R Z1654 u88 88),Z5249,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u45 Z2395 45),(R (R Z6334 u16 16) u80 80),(R u45 Z2395 45),(R u45 Z2395 45)⟩⟩,⟨⟨(R u84 Z183 84),Z3619,(R Z7581 u108 108),(R u84 Z183 84)⟩,⟨(R u84 Z1031 84),(R (R Z4716 u62 62) u126 126),(R u84 Z1031 84),(R u84 Z1031 84)⟩,⟨Z1836,Z5514,Z1836,Z1836⟩,⟨(R u49 Z2587 49),(R Z6650 u108 108),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R u103 Z344 103),Z3853,(R u103 Z344 103),(R u103 Z344 103)⟩,⟨(R u93 Z1287 93),Z4862,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R (R u103 Z2024 103) u111 111),Z5711,(R (R u103 Z2024 103) u111 111),(R (R u103 Z2024 103) u111 111)⟩,⟨(R (R Z2813 u39 39) u63 63),Z6880,(R (R Z2813 u39 39) u63 63),(R (R Z2813 u39 39) u63 63)⟩⟩,⟨⟨Z510,Z4136,Z510,Z510⟩,⟨(R u124 (R u84 Z1448 84) 124),Z5064,(R u124 (R u84 Z1448 84) 124),(R u124 (R u84 Z1448 84) 124)⟩,⟨(R Z2188 u108 108),Z6070,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨Z2999,(R (R Z7189 u16 16) u80 80),Z2999,Z2999⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3434,(R (R Z7455 u16 16) u80 80),(R u65 Z65 65)⟩,⟨(R (R Z773 u80 80) u111 111),Z4494,(R (R Z773 u80 80) u111 111),(R (R Z773 u80 80) u111 111)⟩,⟨Z1734,Z5281,Z1734,Z1734⟩,⟨(R u49 Z2490 49),Z6394,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨Z262,Z3679,Z7736,Z262⟩,⟨Z1095,Z4754,Z1095,Z1095⟩,⟨Z1867,Z5545,Z1867,Z1867⟩,⟨Z2628,(R (R Z6733 u16 16) u80 80),Z2628,Z2628⟩⟩,⟨⟨Z383,Z3990,Z383,Z383⟩,⟨Z1353,Z4932,Z1353,Z1353⟩,⟨(R Z2053 u39 39),(R (R Z5748 u62 62) u126 126),(R Z2053 u39 39),(R Z2053 u39 39)⟩,⟨Z2840,(R (R Z6945 u16 16) u80 80),Z2840,Z2840⟩⟩,⟨⟨Z544,Z4234,Z544,Z544⟩,⟨(R u29 Z1479 29),Z5111,(R u29 Z1479 29),(R u29 Z1479 29)⟩,⟨Z2235,Z6138,Z2235,Z2235⟩,⟨(R u127 Z3044 127),(R Z7275 u108 108),(R u127 Z3044 127),(R u127 Z3044 127)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3495,(R (R (R Z7472 u16 16) u80 80) u108 108),(R u1 Z102 1)⟩,⟨(R u84 Z921 84),(R (R Z4547 u62 62) u126 126),(R u84 Z921 84),(R u84 Z921 84)⟩,⟨Z1762,Z5434,Z1762,Z1762⟩,⟨(R u113 Z2516 113),(R Z6506 u108 108),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z287,Z3735,(R Z7777 u108 108),Z287⟩,⟨(R u24 Z1149 24),(R (R Z4782 u62 62) u126 126),(R u24 Z1149 24),(R u24 Z1149 24)⟩,⟨Z1943,(R (R Z5596 u62 62) u126 126),Z1943,Z1943⟩,⟨(R u124 Z2671 124),(R (R Z6784 u16 16) u80 80),(R u124 Z2671 124),(R u124 Z2671 124)⟩⟩,⟨⟨Z455,Z4034,Z455,Z455⟩,⟨Z1383,Z4973,Z1383,Z1383⟩,⟨Z2072,(R (R Z5848 u62 62) u126 126),Z2072,Z2072⟩,⟨Z2871,(R (R Z7053 u16 16) u80 80),Z2871,Z2871⟩⟩,⟨⟨Z565,Z4334,Z565,Z565⟩,⟨(R u29 Z1505 29),Z5150,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R Z2263 u60 60),(R Z6206 u108 108),(R Z2263 u60 60),(R Z2263 u60 60)⟩,⟨(R u127 Z3242 127),Z7316,(R u127 Z3242 127),(R u127 Z3242 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3318,(R (R Z7407 u16 16) u80 80),(R u65 Z20 65)⟩,⟨(R (R Z616 u80 80) u108 108),Z4388,(R (R Z616 u80 80) u108 108),(R (R Z616 u80 80) u108 108)⟩,⟨(R u127 (R u93 Z1583 93) 127),(R (R Z5220 u62 62) u126 126),(R u127 (R u93 Z1583 93) 127),(R u127 (R u93 Z1583 93) 127)⟩,⟨(R u45 Z2333 45),(R (R Z6298 u16 16) u80 80),(R u45 Z2333 45),(R u45 Z2333 45)⟩⟩,⟨⟨(R Z166 u20 20),Z3579,Z7538,(R Z166 u20 20)⟩,⟨(R u84 Z972 84),(R (R Z4667 u62 62) u126 126),(R u84 Z972 84),(R u84 Z972 84)⟩,⟨Z1824,Z5469,Z1824,Z1824⟩,⟨(R u113 Z2554 113),Z6590,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z329,Z3811,(R Z7828 u108 108),Z329⟩,⟨(R u24 Z1215 24),Z4838,(R u24 Z1215 24),(R u24 Z1215 24)⟩,⟨Z1974,Z5659,Z1974,Z1974⟩,⟨Z2773,Z6855,Z2773,Z2773⟩⟩,⟨⟨Z498,Z4096,Z498,Z498⟩,⟨Z1419,Z5016,Z1419,Z1419⟩,⟨Z2158,Z6025,Z2158,Z2158⟩,⟨(R (R Z2968 u60 60) u62 62),Z7132,(R (R Z2968 u60 60) u62 62),(R (R Z2968 u60 60) u62 62)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3372,(R (R Z7442 u16 16) u80 80),(R u1 Z37 1)⟩,⟨(R Z718 u80 80),Z4454,(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R (R Z1658 u80 80) u88 88),(R (R Z5256 u62 62) u126 126),(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,⟨Z2456,(R (R Z6343 u16 16) u80 80),Z2456,Z2456⟩⟩,⟨⟨(R u84 Z187 84),Z3635,Z7604,(R u84 Z187 84)⟩,⟨(R (R u84 Z1038 84) u88 88),Z4737,(R (R u84 Z1038 84) u88 88),(R (R u84 Z1038 84) u88 88)⟩,⟨Z1845,Z5525,Z1845,Z1845⟩,⟨(R u49 Z2591 49),Z6666,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z353,Z3857,Z353,Z353⟩,⟨Z1304,Z4872,Z1304,Z1304⟩,⟨(R (R u103 Z2029 103) u111 111),Z5718,(R (R u103 Z2029 103) u111 111),(R (R u103 Z2029 103) u111 111)⟩,⟨(R u127 Z2818 127),(R Z6894 u108 108),(R u127 Z2818 127),(R u127 Z2818 127)⟩⟩,⟨⟨Z519,Z4174,Z519,Z519⟩,⟨(R u124 Z1452 124),Z5088,(R u124 Z1452 124),(R u124 Z1452 124)⟩,⟨Z2198,Z6086,Z2198,Z2198⟩,⟨(R (R Z3024 u60 60) u63 63),(R (R Z7194 u16 16) u80 80),(R (R Z3024 u60 60) u63 63),(R (R Z3024 u60 60) u63 63)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3454,(R (R Z7460 u16 16) u80 80),(R u65 Z69 65)⟩,⟨(R u49 (R u1 Z849 1) 49),(R (R Z4506 u62 62) u126 126),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1749,Z5299,Z1749,Z1749⟩,⟨(R u49 Z2496 49),Z6414,(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨Z268,Z3708,Z7743,Z268⟩,⟨Z1114,Z4758,Z1114,Z1114⟩,⟨(R u45 Z1879 45),(R (R Z5557 u62 62) u126 126),(R u45 Z1879 45),(R u45 Z1879 45)⟩,⟨(R (R Z2652 u20 20) u60 60),(R (R Z6749 u16 16) u80 80),(R (R Z2652 u20 20) u60 60),(R (R Z2652 u20 20) u60 60)⟩⟩,⟨⟨(R Z401 u80 80),Z3996,(R Z401 u80 80),(R Z401 u80 80)⟩,⟨Z1357,Z4953,Z1357,Z1357⟩,⟨(R u103 Z2058 103),(R (R Z5772 u62 62) u126 126),(R u103 Z2058 103),(R u103 Z2058 103)⟩,⟨(R u24 Z2847 24),Z7000,(R u24 Z2847 24),(R u24 Z2847 24)⟩⟩,⟨⟨Z548,(R (R Z4248 u62 62) u126 126),Z548,Z548⟩,⟨(R u93 Z1486 93),Z5123,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R (R Z2240 u108 108) u111 111),Z6154,(R (R Z2240 u108 108) u111 111),(R (R Z2240 u108 108) u111 111)⟩,⟨(R u124 Z3083 124),Z7291,(R u124 Z3083 124),(R u124 Z3083 124)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3501,(R (R Z7481 u16 16) u80 80),(R u65 Z116 65)⟩,⟨(R u84 Z925 84),Z4564,(R u84 Z925 84),(R u84 Z925 84)⟩,⟨(R Z1787 u39 39),(R (R Z5441 u62 62) u126 126),(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u113 Z2521 113),Z6530,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z291,Z3758,Z7796,Z291⟩,⟨(R u24 Z1158 24),Z4802,(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨Z1951,Z5604,Z1951,Z1951⟩,⟨Z2681,(R (R Z6788 u16 16) u80 80),Z2681,Z2681⟩⟩,⟨⟨Z466,(R (R Z4043 u62 62) u126 126),Z466,Z466⟩,⟨Z1394,Z4984,Z1394,Z1394⟩,⟨Z2082,Z5954,Z2082,Z2082⟩,⟨Z2880,(R (R Z7069 u16 16) u80 80),Z2880,Z2880⟩⟩,⟨⟨Z573,Z4353,Z573,Z573⟩,⟨(R u93 Z1528 93),Z5159,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u45 Z2297 45),Z6230,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R u127 (R (R Z3260 u111 111) u125 125) 127),Z7369,(R u127 (R (R Z3260 u111 111) u125 125) 127),(R u127 (R (R Z3260 u111 111) u125 125) 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3323,(R (R Z7413 u16 16) u80 80),(R u65 Z24 65)⟩,⟨(R u45 (R u29 Z637 29) 45),Z4408,(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨(R u93 Z1593 93),Z5229,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u109 Z2357 109),(R (R Z6315 u16 16) u80 80),(R u109 Z2357 109),(R u109 Z2357 109)⟩⟩,⟨⟨Z174,Z3589,(R Z7549 u108 108),Z174⟩,⟨(R u84 Z1017 84),(R (R Z4686 u62 62) u126 126),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1828,(R (R Z5479 u62 62) u126 126),Z1828,Z1828⟩,⟨(R u113 Z2558 113),Z6606,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R u103 Z333 103),Z3821,Z7834,(R u103 Z333 103)⟩,⟨(R u24 (R Z1224 u20 20) 24),Z4845,(R u24 (R Z1224 u20 20) 24),(R u24 (R Z1224 u20 20) 24)⟩,⟨(R u103 Z2006 103),Z5689,(R u103 Z2006 103),(R u103 Z2006 103)⟩,⟨(R Z2782 u126 126),Z6862,(R Z2782 u126 126),(R Z2782 u126 126)⟩⟩,⟨⟨Z502,Z4108,Z502,Z502⟩,⟨(R (R Z1439 u20 20) u60 60),(R (R Z5040 u62 62) u126 126),(R (R Z1439 u20 20) u60 60),(R (R Z1439 u20 20) u60 60)⟩,⟨Z2179,Z6034,Z2179,Z2179⟩,⟨(R (R Z2972 u60 60) u62 62),(R Z7157 u108 108),(R (R Z2972 u60 60) u62 62),(R (R Z2972 u60 60) u62 62)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3382,(R (R (R Z7446 u16 16) u80 80) u108 108),(R u1 Z41 1)⟩,⟨Z722,(R (R Z4464 u62 62) u126 126),Z722,Z722⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5262,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R Z2460 u16 16),Z6358,(R Z2460 u16 16),(R Z2460 u16 16)⟩⟩,⟨⟨(R u65 Z221 65),Z3644,(R Z7616 u108 108),(R u65 Z221 65)⟩,⟨(R u29 Z1044 29),Z4741,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1851,Z5533,Z1851,Z1851⟩,⟨(R u113 Z2605 113),Z6690,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u24 Z359 24),Z3875,(R u24 Z359 24),(R u24 Z359 24)⟩,⟨Z1323,(R (R Z4892 u62 62) u126 126),Z1323,Z1323⟩,⟨Z2043,Z5732,Z2043,Z2043⟩,⟨(R u127 Z2822 127),Z6912,(R u127 Z2822 127),(R u127 Z2822 127)⟩⟩,⟨⟨Z528,Z4200,Z528,Z528⟩,⟨(R u84 Z1456 84),Z5092,(R u84 Z1456 84),(R u84 Z1456 84)⟩,⟨Z2210,Z6102,Z2210,Z2210⟩,⟨(R u127 (R u124 Z3030 124) 127),(R (R Z7198 u16 16) u80 80),(R u127 (R u124 Z3030 124) 127),(R u127 (R u124 Z3030 124) 127)⟩⟩⟩,⟨⟨⟨Z88,Z3462,(R (R Z7464 u16 16) u80 80),Z88⟩,⟨(R u113 (R u65 Z876 65) 113),Z4516,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1753,Z5420,Z1753,Z1753⟩,⟨(R u113 Z2506 113),Z6430,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z276,Z3719,(R Z7750 u108 108),Z276⟩,⟨Z1141,(R (R Z4766 u62 62) u126 126),Z1141,Z1141⟩,⟨(R u109 Z1906 109),Z5573,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2660,(R (R Z6764 u16 16) u80 80),Z2660,Z2660⟩⟩,⟨⟨(R (R Z405 u80 80) u88 88),Z4006,(R (R Z405 u80 80) u88 88),(R (R Z405 u80 80) u88 88)⟩,⟨Z1362,Z4957,Z1362,Z1362⟩,⟨(R u103 Z2062 103),Z5798,(R u103 Z2062 103),(R u103 Z2062 103)⟩,⟨(R u24 Z2855 24),(R Z7017 u108 108),(R u24 Z2855 24),(R u24 Z2855 24)⟩⟩,⟨⟨Z557,Z4317,Z557,Z557⟩,⟨(R u93 Z1491 93),(R (R Z5136 u62 62) u126 126),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨Z2246,Z6170,Z2246,Z2246⟩,⟨(R u124 Z3091 124),(R (R Z7298 u16 16) u80 80),(R u124 Z3091 124),(R u124 Z3091 124)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3517,(R (R Z7486 u16 16) u80 80),(R u65 Z126 65)⟩,⟨Z934,(R (R Z4584 u62 62) u126 126),Z934,Z934⟩,⟨(R u103 Z1797 103),Z5448,(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨(R u49 Z2525 49),Z6546,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z295,Z3762,(R Z7801 u108 108),Z295⟩,⟨Z1193,Z4809,Z1193,Z1193⟩,⟨Z1962,Z5613,Z1962,Z1962⟩,⟨(R u113 Z2719 113),Z6801,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z476,Z4062,Z476,Z476⟩,⟨Z1402,Z4991,Z1402,Z1402⟩,⟨(R u109 Z2115 109),Z5974,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R Z2891 u88 88),(R (R Z7078 u16 16) u80 80),(R Z2891 u88 88),(R Z2891 u88 88)⟩⟩,⟨⟨Z580,(R (R Z4363 u62 62) u126 126),Z580,Z580⟩,⟨(R u93 Z1534 93),(R (R Z5176 u62 62) u126 126),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u45 Z2306 45),Z6250,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3284,(R Z7382 u108 108),Z3284,Z3284⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R u127 Z3298 127),(R (R Z7400 u16 16) u80 80),(R u1 Z5 1)⟩,⟨Z593,Z4378,Z593,Z593⟩,⟨(R u29 Z1556 29),Z5208,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u109 Z2322 109),Z6270,(R u109 Z2322 109),(R u109 Z2322 109)⟩⟩,⟨⟨Z139,Z3550,Z7495,Z139⟩,⟨(R Z960 u20 20),Z4608,(R Z960 u20 20),(R Z960 u20 20)⟩,⟨Z1815,Z5457,Z1815,Z1815⟩,⟨(R u49 Z2531 49),Z6563,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z300,Z3793,Z7808,Z300⟩,⟨(R Z1199 u88 88),Z4817,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z1967,(R (R Z5636 u62 62) u126 126),Z1967,Z1967⟩,⟨(R Z2756 u62 62),Z6838,(R Z2756 u62 62),(R Z2756 u62 62)⟩⟩,⟨⟨Z488,Z4076,Z488,Z488⟩,⟨Z1409,Z5005,Z1409,Z1409⟩,⟨Z2133,Z5998,Z2133,Z2133⟩,⟨(R u113 Z2927 113),Z7086,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3341,(R (R Z7422 u16 16) u80 80),(R u65 Z29 65)⟩,⟨Z671,Z4426,Z671,Z671⟩,⟨(R u24 Z1624 24),Z5243,(R u24 Z1624 24),(R u24 Z1624 24)⟩,⟨(R Z2381 u126 126),(R (R (R Z6323 u16 16) u80 80) u108 108),(R Z2381 u126 126),(R Z2381 u126 126)⟩⟩,⟨⟨(R u84 Z179 84),Z3615,Z7554,(R u84 Z179 84)⟩,⟨(R u84 Z1025 84),(R (R Z4704 u62 62) u126 126),(R u84 Z1025 84),(R u84 Z1025 84)⟩,⟨Z1833,(R (R Z5497 u62 62) u126 126),Z1833,Z1833⟩,⟨(R u49 Z2578 49),Z6626,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R u103 Z341 103),Z3843,(R u103 Z341 103),(R u103 Z341 103)⟩,⟨(R u29 Z1266 29),Z4855,(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨(R u103 Z2016 103),(R (R Z5703 u62 62) u126 126),(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨Z2787,Z6873,Z2787,Z2787⟩⟩,⟨⟨Z507,Z4130,Z507,Z507⟩,⟨(R u84 Z1444 84),Z5058,(R u84 Z1444 84),(R u84 Z1444 84)⟩,⟨(R Z2185 u108 108),Z6058,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨(R u124 Z2988 124),(R Z7181 u108 108),(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3422,(R (R Z7452 u16 16) u80 80),(R u65 Z62 65)⟩,⟨(R Z748 u16 16),Z4475,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5275 u62 62) u126 126),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R (R (R Z2484 u80 80) u108 108) u111 111),Z6382,(R (R (R Z2484 u80 80) u108 108) u111 111),(R (R (R Z2484 u80 80) u108 108) u111 111)⟩⟩,⟨⟨Z255,Z3656,(R Z7705 u108 108),Z255⟩,⟨(R u93 Z1082 93),(R (R Z4749 u62 62) u126 126),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1863,(R (R Z5540 u62 62) u126 126),Z1863,Z1863⟩,⟨(R u113 Z2616 113),(R Z6724 u108 108),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u24 Z369 24),Z3976,(R u24 Z369 24),(R u24 Z369 24)⟩,⟨Z1347,Z4912,Z1347,Z1347⟩,⟨Z2048,Z5739,Z2048,Z2048⟩,⟨(R u127 (R u103 Z2830 103) 127),(R (R (R Z6939 u16 16) u80 80) u108 108),(R u127 (R u103 Z2830 103) 127),(R u127 (R u103 Z2830 103) 127)⟩⟩,⟨⟨Z541,Z4212,Z541,Z541⟩,⟨(R u29 Z1472 29),(R (R Z5100 u62 62) u126 126),(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨Z2215,Z6126,Z2215,Z2215⟩,⟨(R u124 Z3035 124),Z7264,(R u124 Z3035 124),(R u124 Z3035 124)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3489,(R (R (R Z7469 u16 16) u80 80) u108 108),(R u1 Z99 1)⟩,⟨(R Z907 u20 20),Z4538,(R Z907 u20 20),(R Z907 u20 20)⟩,⟨Z1759,(R (R Z5429 u62 62) u126 126),Z1759,Z1759⟩,⟨(R u113 Z2512 113),Z6494,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z284,Z3729,Z7767,Z284⟩,⟨Z1146,Z4775,Z1146,Z1146⟩,⟨Z1936,Z5592,Z1936,Z1936⟩,⟨(R u84 Z2667 84),(R (R Z6779 u16 16) u80 80),(R u84 Z2667 84),(R u84 Z2667 84)⟩⟩,⟨⟨(R u65 Z446 65),Z4016,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1380,Z4968,Z1380,Z1380⟩,⟨Z2067,(R (R Z5812 u62 62) u126 126),Z2067,Z2067⟩,⟨Z2867,Z7035,Z2867,Z2867⟩⟩,⟨⟨Z562,Z4328,Z562,Z562⟩,⟨(R u29 Z1501 29),Z5144,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨Z2255,Z6194,Z2255,Z2255⟩,⟨(R u124 (R Z3102 u108 108) 124),(R (R Z7306 u16 16) u80 80),(R u124 (R Z3102 u108 108) 124),(R u124 (R Z3102 u108 108) 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R u124 Z3308 124),(R (R (R Z7404 u16 16) u80 80) u108 108),(R u1 Z12 1)⟩,⟨(R (R Z613 u80 80) u108 108),Z4383,(R (R Z613 u80 80) u108 108),(R (R Z613 u80 80) u108 108)⟩,⟨(R u93 Z1580 93),Z5215,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨Z2329,Z6290,Z2329,Z2329⟩⟩,⟨⟨Z163,Z3574,Z7530,Z163⟩,⟨(R u84 Z969 84),Z4652,(R u84 Z969 84),(R u84 Z969 84)⟩,⟨Z1821,(R (R Z5462 u62 62) u126 126),Z1821,Z1821⟩,⟨(R u113 Z2551 113),Z6578,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R Z323 u39 39),Z3799,(R Z7823 u108 108),(R Z323 u39 39)⟩,⟨(R u24 Z1209 24),(R (R Z4824 u62 62) u126 126),(R u24 Z1209 24),(R u24 Z1209 24)⟩,⟨Z1971,(R (R Z5648 u62 62) u126 126),Z1971,Z1971⟩,⟨Z2764,Z6843,Z2764,Z2764⟩⟩,⟨⟨Z495,Z4084,Z495,Z495⟩,⟨Z1413,(R (R Z5010 u62 62) u126 126),Z1413,Z1413⟩,⟨Z2152,Z6014,Z2152,Z2152⟩,⟨(R Z2942 u125 125),Z7093,(R Z2942 u125 125),(R Z2942 u125 125)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3355,(R (R (R Z7437 u16 16) u80 80) u108 108),(R u65 Z34 65)⟩,⟨Z714,Z4442,Z714,Z714⟩,⟨(R Z1655 u80 80),Z5251,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨Z2435,(R (R Z6338 u16 16) u80 80),Z2435,Z2435⟩⟩,⟨⟨(R u84 Z184 84),Z3620,(R Z7590 u108 108),(R u84 Z184 84)⟩,⟨(R u84 Z1035 84),Z4733,(R u84 Z1035 84),(R u84 Z1035 84)⟩,⟨Z1837,(R (R Z5519 u62 62) u126 126),Z1837,Z1837⟩,⟨(R u49 Z2588 49),Z6654,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u103 Z345 103),Z3854,(R u103 Z345 103),(R u103 Z345 103)⟩,⟨(R u93 Z1292 93),Z4864,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R (R u103 Z2025 103) u111 111),Z5712,(R (R u103 Z2025 103) u111 111),(R (R u103 Z2025 103) u111 111)⟩,⟨(R u127 Z2815 127),Z6882,(R u127 Z2815 127),(R u127 Z2815 127)⟩⟩,⟨⟨Z511,Z4138,Z511,Z511⟩,⟨(R u124 Z1449 124),Z5066,(R u124 Z1449 124),(R u124 Z1449 124)⟩,⟨Z2189,(R Z6074 u108 108),Z2189,Z2189⟩,⟨Z3015,(R (R Z7191 u16 16) u80 80),Z3015,Z3015⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3439,(R (R Z7456 u16 16) u80 80),(R u65 Z66 65)⟩,⟨(R (R Z774 u80 80) u111 111),Z4498,(R (R Z774 u80 80) u111 111),(R (R Z774 u80 80) u111 111)⟩,⟨Z1735,(R (R Z5283 u62 62) u126 126),Z1735,Z1735⟩,⟨(R u49 Z2491 49),Z6398,(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨Z263,Z3689,Z7740,Z263⟩,⟨(R u24 Z1107 24),Z4755,(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨(R Z1868 u108 108),Z5547,(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R Z2649 u60 60),(R Z6741 u108 108),(R Z2649 u60 60),(R Z2649 u60 60)⟩⟩,⟨⟨Z386,Z3991,Z386,Z386⟩,⟨Z1354,Z4933,Z1354,Z1354⟩,⟨(R Z2055 u39 39),Z5757,(R Z2055 u39 39),(R Z2055 u39 39)⟩,⟨Z2841,Z6958,Z2841,Z2841⟩⟩,⟨⟨Z545,Z4240,Z545,Z545⟩,⟨(R u29 Z1483 29),(R (R Z5113 u62 62) u126 126),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R (R Z2236 u108 108) u111 111),(R Z6142 u108 108),(R (R Z2236 u108 108) u111 111),(R (R Z2236 u108 108) u111 111)⟩,⟨(R u124 Z3079 124),(R Z7277 u108 108),(R u124 Z3079 124),(R u124 Z3079 124)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3496,(R (R (R Z7473 u16 16) u80 80) u108 108),(R u1 Z103 1)⟩,⟨(R u84 Z922 84),(R (R Z4548 u62 62) u126 126),(R u84 Z922 84),(R u84 Z922 84)⟩,⟨Z1763,Z5436,Z1763,Z1763⟩,⟨(R u113 Z2517 113),(R Z6507 u108 108),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z288,Z3737,(R Z7781 u108 108),Z288⟩,⟨(R u24 Z1151 24),Z4799,(R u24 Z1151 24),(R u24 Z1151 24)⟩,⟨Z1945,Z5598,Z1945,Z1945⟩,⟨(R u124 (R u84 Z2672 84) 124),(R (R Z6785 u16 16) u80 80),(R u124 (R u84 Z2672 84) 124),(R u124 (R u84 Z2672 84) 124)⟩⟩,⟨⟨Z459,Z4036,Z459,Z459⟩,⟨Z1384,(R (R Z4977 u62 62) u126 126),Z1384,Z1384⟩,⟨Z2074,(R (R Z5855 u62 62) u126 126),Z2074,Z2074⟩,⟨Z2872,Z7054,Z2872,Z2872⟩⟩,⟨⟨Z567,Z4336,Z567,Z567⟩,⟨(R u29 Z1506 29),Z5153,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R Z2265 u60 60),Z6210,(R Z2265 u60 60),(R Z2265 u60 60)⟩,⟨(R u127 Z3246 127),Z7319,(R u127 Z3246 127),(R u127 Z3246 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3319,(R (R Z7408 u16 16) u80 80),(R u65 Z21 65)⟩,⟨(R (R Z617 u80 80) u108 108),Z4400,(R (R Z617 u80 80) u108 108),(R (R Z617 u80 80) u108 108)⟩,⟨(R u93 Z1590 93),Z5223,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u45 Z2336 45),(R (R Z6306 u16 16) u80 80),(R u45 Z2336 45),(R u45 Z2336 45)⟩⟩,⟨⟨(R Z167 u20 20),Z3581,(R Z7546 u108 108),(R Z167 u20 20)⟩,⟨Z979,(R (R Z4668 u62 62) u126 126),Z979,Z979⟩,⟨Z1825,(R (R Z5471 u62 62) u126 126),Z1825,Z1825⟩,⟨(R u113 Z2555 113),Z6594,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R u103 Z330 103),Z3813,(R Z7829 u108 108),(R u103 Z330 103)⟩,⟨(R u24 Z1216 24),Z4839,(R u24 Z1216 24),(R u24 Z1216 24)⟩,⟨Z1975,(R (R Z5661 u62 62) u126 126),Z1975,Z1975⟩,⟨Z2776,(R Z6856 u108 108),Z2776,Z2776⟩⟩,⟨⟨Z499,Z4100,Z499,Z499⟩,⟨Z1425,(R (R Z5019 u62 62) u126 126),Z1425,Z1425⟩,⟨Z2159,Z6026,Z2159,Z2159⟩,⟨(R (R Z2969 u60 60) u62 62),Z7136,(R (R Z2969 u60 60) u62 62),(R (R Z2969 u60 60) u62 62)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3373,(R (R Z7443 u16 16) u80 80),(R u1 Z38 1)⟩,⟨(R Z719 u80 80),Z4456,(R Z719 u80 80),(R Z719 u80 80)⟩,⟨Z1659,Z5258,Z1659,Z1659⟩,⟨(R Z2457 u16 16),(R (R Z6346 u16 16) u80 80),(R Z2457 u16 16),(R Z2457 u16 16)⟩⟩,⟨⟨Z189,Z3639,Z7611,Z189⟩,⟨(R u84 Z1039 84),Z4738,(R u84 Z1039 84),(R u84 Z1039 84)⟩,⟨Z1847,Z5528,Z1847,Z1847⟩,⟨(R u113 Z2602 113),Z6670,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z354,Z3861,Z354,Z354⟩,⟨Z1307,(R (R Z4874 u62 62) u126 126),Z1307,Z1307⟩,⟨Z2030,Z5719,Z2030,Z2030⟩,⟨(R u103 Z2819 103),Z6900,(R u103 Z2819 103),(R u103 Z2819 103)⟩⟩,⟨⟨Z522,(R (R Z4182 u62 62) u126 126),Z522,Z522⟩,⟨(R u84 Z1453 84),Z5089,(R u84 Z1453 84),(R u84 Z1453 84)⟩,⟨Z2199,Z6090,Z2199,Z2199⟩,⟨(R u127 (R u124 Z3026 124) 127),(R (R (R Z7195 u16 16) u80 80) u108 108),(R u127 (R u124 Z3026 124) 127),(R u127 (R u124 Z3026 124) 127)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3455,(R (R (R Z7461 u16 16) u80 80) u108 108),(R u65 Z70 65)⟩,⟨(R u113 (R u65 Z866 65) 113),(R (R Z4507 u62 62) u126 126),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1750,(R (R Z5301 u62 62) u126 126),Z1750,Z1750⟩,⟨(R u49 Z2497 49),Z6418,(R u49 Z2497 49),(R u49 Z2497 49)⟩⟩,⟨⟨Z269,Z3710,Z7747,Z269⟩,⟨Z1138,Z4759,Z1138,Z1138⟩,⟨(R u45 Z1880 45),Z5566,(R u45 Z1880 45),(R u45 Z1880 45)⟩,⟨(R (R Z2653 u20 20) u60 60),(R Z6757 u108 108),(R (R Z2653 u20 20) u60 60),(R (R Z2653 u20 20) u60 60)⟩⟩,⟨⟨(R Z402 u88 88),Z3998,(R Z402 u88 88),(R Z402 u88 88)⟩,⟨Z1358,Z4954,Z1358,Z1358⟩,⟨(R u103 Z2059 103),(R (R Z5777 u62 62) u126 126),(R u103 Z2059 103),(R u103 Z2059 103)⟩,⟨(R u24 Z2849 24),Z7008,(R u24 Z2849 24),(R u24 Z2849 24)⟩⟩,⟨⟨Z551,Z4313,Z551,Z551⟩,⟨(R u93 Z1487 93),(R (R Z5125 u62 62) u126 126),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R Z2241 u111 111),Z6158,(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨(R u124 Z3085 124),(R (R Z7293 u16 16) u80 80),(R u124 Z3085 124),(R u124 Z3085 124)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3503,(R (R Z7482 u16 16) u80 80),(R u65 Z117 65)⟩,⟨Z926,Z4568,Z926,Z926⟩,⟨(R Z1788 u39 39),Z5443,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨Z2522,Z6534,Z2522,Z2522⟩⟩,⟨⟨Z292,Z3759,(R Z7797 u108 108),Z292⟩,⟨Z1160,Z4803,Z1160,Z1160⟩,⟨Z1956,(R (R Z5606 u62 62) u126 126),Z1956,Z1956⟩,⟨(R u49 Z2682 49),(R (R Z6790 u16 16) u80 80),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z471,(R (R Z4044 u62 62) u126 126),Z471,Z471⟩,⟨Z1395,Z4986,Z1395,Z1395⟩,⟨Z2083,Z5958,Z2083,Z2083⟩,⟨Z2887,(R (R Z7073 u16 16) u80 80),Z2887,Z2887⟩⟩,⟨⟨Z574,Z4354,Z574,Z574⟩,⟨(R u93 Z1529 93),Z5161,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u45 Z2298 45),(R (R Z6234 u16 16) u80 80),(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨(R u127 (R (R Z3261 u111 111) u125 125) 127),Z7376,(R u127 (R (R Z3261 u111 111) u125 125) 127),(R u127 (R (R Z3261 u111 111) u125 125) 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3324,(R (R Z7415 u16 16) u80 80),(R u65 Z25 65)⟩,⟨(R u109 (R u93 Z654 93) 109),(R (R Z4413 u62 62) u126 126),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u127 (R u93 Z1594 93) 127),Z5231,(R u127 (R u93 Z1594 93) 127),(R u127 (R u93 Z1594 93) 127)⟩,⟨(R u109 Z2359 109),(R (R Z6317 u16 16) u80 80),(R u109 Z2359 109),(R u109 Z2359 109)⟩⟩,⟨⟨(R u84 Z175 84),Z3591,(R Z7550 u108 108),(R u84 Z175 84)⟩,⟨(R u84 Z1018 84),(R (R Z4687 u62 62) u126 126),(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨Z1829,Z5488,Z1829,Z1829⟩,⟨Z2574,Z6610,Z2574,Z2574⟩⟩,⟨⟨Z334,Z3823,Z7841,Z334⟩,⟨(R u24 (R Z1226 u20 20) 24),(R (R Z4847 u62 62) u126 126),(R u24 (R Z1226 u20 20) 24),(R u24 (R Z1226 u20 20) 24)⟩,⟨(R u103 Z2009 103),(R (R Z5691 u62 62) u126 126),(R u103 Z2009 103),(R u103 Z2009 103)⟩,⟨Z2783,(R Z6863 u108 108),Z2783,Z2783⟩⟩,⟨⟨Z503,(R (R Z4114 u62 62) u126 126),Z503,Z503⟩,⟨Z1440,Z5042,Z1440,Z1440⟩,⟨Z2180,Z6038,Z2180,Z2180⟩,⟨(R u124 Z2975 124),Z7158,(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3385,(R (R Z7447 u16 16) u80 80),(R u1 Z42 1)⟩,⟨Z724,Z4470,Z724,Z724⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5264,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R Z2461 u16 16),Z6362,(R Z2461 u16 16),(R Z2461 u16 16)⟩⟩,⟨⟨(R u65 Z232 65),Z3645,(R Z7617 u108 108),(R u65 Z232 65)⟩,⟨Z1065,Z4742,Z1065,Z1065⟩,⟨Z1854,Z5535,Z1854,Z1854⟩,⟨(R u113 Z2612 113),Z6694,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z360,Z3881,Z360,Z360⟩,⟨Z1327,(R (R Z4896 u62 62) u126 126),Z1327,Z1327⟩,⟨Z2044,Z5733,Z2044,Z2044⟩,⟨(R u103 Z2823 103),Z6916,(R u103 Z2823 103),(R u103 Z2823 103)⟩⟩,⟨⟨Z530,Z4204,Z530,Z530⟩,⟨(R u124 (R u84 Z1457 84) 124),Z5093,(R u124 (R u84 Z1457 84) 124),(R u124 (R u84 Z1457 84) 124)⟩,⟨Z2211,Z6106,Z2211,Z2211⟩,⟨(R u127 (R u124 Z3031 124) 127),(R (R Z7199 u16 16) u80 80),(R u127 (R u124 Z3031 124) 127),(R u127 (R u124 Z3031 124) 127)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3463,(R (R Z7465 u16 16) u80 80),(R u1 Z89 1)⟩,⟨Z883,Z4528,Z883,Z883⟩,⟨Z1754,Z5421,Z1754,Z1754⟩,⟨(R u113 Z2507 113),Z6434,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z277,Z3721,(R Z7751 u108 108),Z277⟩,⟨(R Z1142 u88 88),Z4770,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R u109 (R u103 Z1911 103) 109),(R (R Z5575 u62 62) u126 126),(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨(R u84 Z2661 84),Z6768,(R u84 Z2661 84),(R u84 Z2661 84)⟩⟩,⟨⟨(R u1 Z408 1),Z4008,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1365,Z4962,Z1365,Z1365⟩,⟨(R u103 Z2063 103),(R (R Z5800 u62 62) u126 126),(R u103 Z2063 103),(R u103 Z2063 103)⟩,⟨(R u24 Z2856 24),(R Z7021 u108 108),(R u24 Z2856 24),(R u24 Z2856 24)⟩⟩,⟨⟨Z558,Z4318,Z558,Z558⟩,⟨(R u93 Z1493 93),Z5138,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨Z2247,(R (R Z6174 u16 16) u80 80),Z2247,Z2247⟩,⟨(R u124 Z3093 124),(R (R Z7299 u16 16) u80 80),(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3524,(R (R Z7487 u16 16) u80 80),(R u65 Z127 65)⟩,⟨Z936,Z4595,Z936,Z936⟩,⟨(R u103 Z1798 103),Z5450,(R u103 Z1798 103),(R u103 Z1798 103)⟩,⟨(R u49 Z2526 49),Z6550,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z296,Z3763,(R Z7802 u108 108),Z296⟩,⟨(R Z1195 u88 88),(R (R Z4811 u62 62) u126 126),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z1963,(R (R Z5615 u62 62) u126 126),Z1963,Z1963⟩,⟨(R u113 Z2720 113),Z6805,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z477,Z4068,Z477,Z477⟩,⟨Z1403,Z4997,Z1403,Z1403⟩,⟨(R u109 Z2116 109),Z5978,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R Z2892 u88 88),(R (R Z7080 u16 16) u80 80),(R Z2892 u88 88),(R Z2892 u88 88)⟩⟩,⟨⟨Z581,(R (R Z4364 u62 62) u126 126),Z581,Z581⟩,⟨(R Z1552 u126 126),Z5179,(R Z1552 u126 126),(R Z1552 u126 126)⟩,⟨(R u45 Z2312 45),Z6254,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R (R (R Z3285 u60 60) u62 62) u63 63),Z7383,(R (R (R Z3285 u60 60) u62 62) u63 63),(R (R (R Z3285 u60 60) u62 62) u63 63)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R u127 Z3299 127),(R (R Z7401 u16 16) u80 80),(R u1 Z8 1)⟩,⟨Z594,Z4380,Z594,Z594⟩,⟨(R u29 Z1564 29),Z5209,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u109 Z2324 109),Z6278,(R u109 Z2324 109),(R u109 Z2324 109)⟩⟩,⟨⟨Z141,Z3564,(R Z7515 u108 108),Z141⟩,⟨Z962,(R (R Z4614 u62 62) u126 126),Z962,Z962⟩,⟨Z1818,Z5458,Z1818,Z1818⟩,⟨(R u49 Z2532 49),Z6566,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z308,Z3794,Z7816,Z308⟩,⟨(R u24 Z1203 24),Z4819,(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨Z1968,Z5639,Z1968,Z1968⟩,⟨Z2757,Z6840,Z2757,Z2757⟩⟩,⟨⟨Z489,Z4078,Z489,Z489⟩,⟨Z1410,Z5006,Z1410,Z1410⟩,⟨Z2136,(R Z6002 u108 108),Z2136,Z2136⟩,⟨(R u113 Z2933 113),(R Z7088 u108 108),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3351,(R (R Z7434 u16 16) u80 80),(R u65 Z30 65)⟩,⟨(R Z693 u16 16),Z4428,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R Z1629 u16 16),(R (R Z5245 u62 62) u126 126),(R Z1629 u16 16),(R Z1629 u16 16)⟩,⟨(R u45 Z2383 45),(R (R Z6326 u16 16) u80 80),(R u45 Z2383 45),(R u45 Z2383 45)⟩⟩,⟨⟨(R u84 Z181 84),Z3616,Z7555,(R u84 Z181 84)⟩,⟨(R u84 Z1029 84),(R (R Z4714 u62 62) u126 126),(R u84 Z1029 84),(R u84 Z1029 84)⟩,⟨Z1834,(R (R Z5501 u62 62) u126 126),Z1834,Z1834⟩,⟨(R u49 Z2579 49),(R Z6630 u108 108),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u103 Z342 103),Z3847,(R u103 Z342 103),(R u103 Z342 103)⟩,⟨(R u93 Z1281 93),(R (R Z4857 u62 62) u126 126),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u103 Z2019 103),Z5708,(R u103 Z2019 103),(R u103 Z2019 103)⟩,⟨(R (R Z2808 u39 39) u63 63),Z6875,(R (R Z2808 u39 39) u63 63),(R (R Z2808 u39 39) u63 63)⟩⟩,⟨⟨Z508,Z4132,Z508,Z508⟩,⟨(R u124 Z1446 124),Z5062,(R u124 Z1446 124),(R u124 Z1446 124)⟩,⟨(R Z2186 u108 108),Z6062,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨Z2992,Z7187,Z2992,Z2992⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3430,(R (R Z7453 u16 16) u80 80),(R u65 Z63 65)⟩,⟨(R Z771 u80 80),Z4488,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨Z1712,Z5278,Z1712,Z1712⟩,⟨(R (R Z2485 u80 80) u111 111),Z6386,(R (R Z2485 u80 80) u111 111),(R (R Z2485 u80 80) u111 111)⟩⟩,⟨⟨Z256,Z3672,(R Z7713 u108 108),Z256⟩,⟨(R u93 Z1083 93),Z4751,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R Z1865 u108 108),Z5542,(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨(R u113 Z2617 113),Z6729,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u24 Z372 24),Z3978,(R u24 Z372 24),(R u24 Z372 24)⟩,⟨Z1348,(R (R Z4919 u62 62) u126 126),Z1348,Z1348⟩,⟨Z2049,(R (R Z5741 u62 62) u126 126),Z2049,Z2049⟩,⟨(R u127 Z2831 127),(R (R Z6941 u16 16) u80 80),(R u127 Z2831 127),(R u127 Z2831 127)⟩⟩,⟨⟨Z542,Z4220,Z542,Z542⟩,⟨(R u29 Z1473 29),Z5104,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨Z2229,Z6130,Z2229,Z2229⟩,⟨(R u127 Z3037 127),Z7271,(R u127 Z3037 127),(R u127 Z3037 127)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3491,(R (R (R Z7470 u16 16) u80 80) u108 108),(R u1 Z100 1)⟩,⟨Z908,Z4540,Z908,Z908⟩,⟨Z1760,Z5432,Z1760,Z1760⟩,⟨(R u113 Z2513 113),Z6498,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z285,Z3730,Z7768,Z285⟩,⟨(R Z1147 u88 88),Z4777,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z1937,Z5593,Z1937,Z1937⟩,⟨(R u124 Z2668 124),(R (R Z6782 u16 16) u80 80),(R u124 Z2668 124),(R u124 Z2668 124)⟩⟩,⟨⟨(R u65 Z447 65),Z4024,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1381,Z4969,Z1381,Z1381⟩,⟨Z2068,(R (R Z5841 u62 62) u126 126),Z2068,Z2068⟩,⟨Z2868,(R (R Z7038 u16 16) u80 80),Z2868,Z2868⟩⟩,⟨⟨Z563,Z4330,Z563,Z563⟩,⟨(R u29 Z1502 29),(R (R Z5146 u62 62) u126 126),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨Z2257,Z6198,Z2257,Z2257⟩,⟨(R u124 (R Z3103 u108 108) 124),Z7307,(R u124 (R Z3103 u108 108) 124),(R u124 (R Z3103 u108 108) 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R u124 Z3309 124),(R (R Z7405 u16 16) u80 80),(R u1 Z18 1)⟩,⟨(R (R Z614 u80 80) u108 108),Z4384,(R (R Z614 u80 80) u108 108),(R (R Z614 u80 80) u108 108)⟩,⟨(R u93 Z1581 93),Z5216,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u45 Z2330 45),Z6291,(R u45 Z2330 45),(R u45 Z2330 45)⟩⟩,⟨⟨(R Z164 u20 20),Z3575,(R Z7532 u108 108),(R Z164 u20 20)⟩,⟨(R u84 Z970 84),Z4660,(R u84 Z970 84),(R u84 Z970 84)⟩,⟨Z1822,Z5464,Z1822,Z1822⟩,⟨(R u113 Z2552 113),Z6582,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R Z325 u39 39),Z3800,(R Z7824 u108 108),(R Z325 u39 39)⟩,⟨(R u24 Z1210 24),Z4829,(R u24 Z1210 24),(R u24 Z1210 24)⟩,⟨Z1972,Z5654,Z1972,Z1972⟩,⟨Z2770,Z6847,Z2770,Z2770⟩⟩,⟨⟨Z496,Z4088,Z496,Z496⟩,⟨Z1414,Z5014,Z1414,Z1414⟩,⟨Z2156,Z6018,Z2156,Z2156⟩,⟨Z2946,Z7094,Z2946,Z2946⟩⟩⟩,⟨⟨⟨Z35,Z3357,(R (R Z7439 u16 16) u80 80),Z35⟩,⟨Z715,Z4448,Z715,Z715⟩,⟨(R (R Z1656 u80 80) u88 88),Z5253,(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,⟨Z2443,(R (R Z6341 u16 16) u80 80),Z2443,Z2443⟩⟩,⟨⟨Z185,Z3632,Z7592,Z185⟩,⟨(R (R u84 Z1036 84) u88 88),Z4734,(R (R u84 Z1036 84) u88 88),(R (R u84 Z1036 84) u88 88)⟩,⟨Z1838,Z5521,Z1838,Z1838⟩,⟨(R u49 Z2589 49),Z6658,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨(R u103 Z346 103),Z3855,(R u103 Z346 103),(R u103 Z346 103)⟩,⟨(R u93 Z1293 93),(R (R Z4866 u62 62) u126 126),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R (R u103 Z2027 103) u111 111),Z5713,(R (R u103 Z2027 103) u111 111),(R (R u103 Z2027 103) u111 111)⟩,⟨(R u103 Z2816 103),Z6883,(R u103 Z2816 103),(R u103 Z2816 103)⟩⟩,⟨⟨Z512,Z4144,Z512,Z512⟩,⟨(R u84 Z1450 84),Z5069,(R u84 Z1450 84),(R u84 Z1450 84)⟩,⟨Z2191,Z6078,Z2191,Z2191⟩,⟨(R (R Z3022 u60 60) u63 63),(R (R Z7192 u16 16) u80 80),(R (R Z3022 u60 60) u63 63),(R (R Z3022 u60 60) u63 63)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3451,(R (R Z7458 u16 16) u80 80),(R u65 Z67 65)⟩,⟨(R u49 (R u1 Z840 1) 49),Z4499,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1736,(R (R Z5296 u62 62) u126 126),Z1736,Z1736⟩,⟨(R u49 Z2492 49),Z6406,(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨Z265,Z3691,(R Z7741 u108 108),Z265⟩,⟨(R u24 Z1108 24),Z4756,(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨(R Z1869 u108 108),(R (R Z5549 u62 62) u126 126),(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨(R (R Z2650 u20 20) u60 60),Z6747,(R (R Z2650 u20 20) u60 60),(R (R Z2650 u20 20) u60 60)⟩⟩,⟨⟨Z392,Z3992,Z392,Z392⟩,⟨Z1355,(R (R Z4935 u62 62) u126 126),Z1355,Z1355⟩,⟨Z2056,(R (R Z5759 u62 62) u126 126),Z2056,Z2056⟩,⟨(R u24 Z2844 24),Z6970,(R u24 Z2844 24),(R u24 Z2844 24)⟩⟩,⟨⟨Z546,(R (R Z4246 u62 62) u126 126),Z546,Z546⟩,⟨(R u93 Z1484 93),Z5117,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R (R Z2237 u108 108) u111 111),Z6146,(R (R Z2237 u108 108) u111 111),(R (R Z2237 u108 108) u111 111)⟩,⟨(R u124 Z3080 124),Z7278,(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3498,(R (R Z7477 u16 16) u80 80),(R u1 Z104 1)⟩,⟨(R u84 Z923 84),Z4553,(R u84 Z923 84),(R u84 Z923 84)⟩,⟨Z1765,Z5437,Z1765,Z1765⟩,⟨(R u113 Z2518 113),Z6518,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z289,Z3741,Z7786,Z289⟩,⟨(R u24 Z1154 24),Z4800,(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨Z1946,Z5599,Z1946,Z1946⟩,⟨(R u84 Z2673 84),(R (R (R Z6786 u16 16) u80 80) u108 108),(R u84 Z2673 84),(R u84 Z2673 84)⟩⟩,⟨⟨Z460,(R (R Z4041 u62 62) u126 126),Z460,Z460⟩,⟨Z1385,Z4980,Z1385,Z1385⟩,⟨Z2075,(R (R Z5858 u62 62) u126 126),Z2075,Z2075⟩,⟨Z2877,Z7067,Z2877,Z2877⟩⟩,⟨⟨Z568,Z4341,Z568,Z568⟩,⟨(R u29 Z1508 29),(R (R Z5155 u62 62) u126 126),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R Z2266 u60 60),Z6214,(R Z2266 u60 60),(R Z2266 u60 60)⟩,⟨(R u127 (R (R Z3258 u111 111) u125 125) 127),(R Z7346 u108 108),(R u127 (R (R Z3258 u111 111) u125 125) 127),(R u127 (R (R Z3258 u111 111) u125 125) 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3320,(R (R Z7409 u16 16) u80 80),(R u65 Z22 65)⟩,⟨(R u45 (R u29 Z628 29) 45),Z4402,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u93 Z1591 93),Z5224,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u45 Z2338 45),(R (R Z6310 u16 16) u80 80),(R u45 Z2338 45),(R u45 Z2338 45)⟩⟩,⟨⟨Z172,Z3582,(R Z7547 u108 108),Z172⟩,⟨Z980,Z4674,Z980,Z980⟩,⟨Z1826,Z5474,Z1826,Z1826⟩,⟨(R u113 Z2556 113),Z6598,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z331,Z3816,(R Z7831 u108 108),Z331⟩,⟨(R u24 Z1217 24),Z4840,(R u24 Z1217 24),(R u24 Z1217 24)⟩,⟨Z1976,(R (R Z5670 u62 62) u126 126),Z1976,Z1976⟩,⟨Z2779,Z6857,Z2779,Z2779⟩⟩,⟨⟨Z500,Z4102,Z500,Z500⟩,⟨(R (R Z1437 u20 20) u60 60),Z5025,(R (R Z1437 u20 20) u60 60),(R (R Z1437 u20 20) u60 60)⟩,⟨Z2170,Z6027,Z2170,Z2170⟩,⟨(R Z2970 u60 60),(R Z7153 u108 108),(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3375,(R (R Z7444 u16 16) u80 80),(R u1 Z39 1)⟩,⟨(R Z720 u80 80),(R (R Z4462 u62 62) u126 126),(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5259,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R Z2458 u16 16),(R (R Z6347 u16 16) u80 80),(R Z2458 u16 16),(R Z2458 u16 16)⟩⟩,⟨⟨Z194,Z3641,(R Z7613 u108 108),Z194⟩,⟨(R (R u84 Z1040 84) u88 88),Z4739,(R (R u84 Z1040 84) u88 88),(R (R u84 Z1040 84) u88 88)⟩,⟨Z1848,(R (R Z5530 u62 62) u126 126),Z1848,Z1848⟩,⟨(R u113 Z2603 113),Z6674,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u24 Z356 24),Z3866,(R u24 Z356 24),(R u24 Z356 24)⟩,⟨Z1321,Z4885,Z1321,Z1321⟩,⟨Z2041,Z5721,Z2041,Z2041⟩,⟨Z2820,(R (R Z6902 u16 16) u80 80),Z2820,Z2820⟩⟩,⟨⟨Z524,(R (R Z4183 u62 62) u126 126),Z524,Z524⟩,⟨(R u124 (R u84 Z1454 84) 124),Z5090,(R u124 (R u84 Z1454 84) 124),(R u124 (R u84 Z1454 84) 124)⟩,⟨Z2205,Z6094,Z2205,Z2205⟩,⟨(R u124 Z3028 124),(R (R Z7196 u16 16) u80 80),(R u124 Z3028 124),(R u124 Z3028 124)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3458,(R (R Z7462 u16 16) u80 80),(R u65 Z71 65)⟩,⟨(R u113 (R u65 Z872 65) 113),(R (R Z4508 u62 62) u126 126),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1751,(R (R Z5305 u62 62) u126 126),Z1751,Z1751⟩,⟨(R u49 Z2499 49),(R Z6422 u108 108),(R u49 Z2499 49),(R u49 Z2499 49)⟩⟩,⟨⟨Z270,Z3716,(R Z7748 u108 108),Z270⟩,⟨Z1139,Z4761,Z1139,Z1139⟩,⟨(R u109 (R u103 Z1899 103) 109),Z5568,(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨(R (R Z2654 u20 20) u60 60),Z6759,(R (R Z2654 u20 20) u60 60),(R (R Z2654 u20 20) u60 60)⟩⟩,⟨⟨(R (R Z403 u80 80) u88 88),Z4002,(R (R Z403 u80 80) u88 88),(R (R Z403 u80 80) u88 88)⟩,⟨Z1359,Z4955,Z1359,Z1359⟩,⟨(R u103 Z2060 103),(R (R Z5781 u62 62) u126 126),(R u103 Z2060 103),(R u103 Z2060 103)⟩,⟨(R u24 Z2850 24),(R Z7009 u108 108),(R u24 Z2850 24),(R u24 Z2850 24)⟩⟩,⟨⟨Z554,Z4314,Z554,Z554⟩,⟨(R u93 Z1489 93),Z5127,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨Z2243,Z6162,Z2243,Z2243⟩,⟨(R u124 Z3087 124),(R (R Z7294 u16 16) u80 80),(R u124 Z3087 124),(R u124 Z3087 124)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3505,(R (R Z7484 u16 16) u80 80),(R u65 Z118 65)⟩,⟨Z927,Z4576,Z927,Z927⟩,⟨Z1789,Z5445,Z1789,Z1789⟩,⟨(R u49 Z2523 49),Z6538,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z293,Z3760,(R Z7798 u108 108),Z293⟩,⟨Z1167,Z4804,Z1167,Z1167⟩,⟨Z1957,Z5608,Z1957,Z1957⟩,⟨(R u113 Z2708 113),(R (R Z6791 u16 16) u80 80),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z472,Z4050,Z472,Z472⟩,⟨Z1396,Z4987,Z1396,Z1396⟩,⟨(R u45 Z2084 45),Z5962,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R Z2888 u88 88),(R (R Z7074 u16 16) u80 80),(R Z2888 u88 88),(R Z2888 u88 88)⟩⟩,⟨⟨Z575,Z4356,Z575,Z575⟩,⟨(R u93 Z1531 93),(R (R Z5163 u62 62) u126 126),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u45 Z2303 45),Z6238,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨(R u127 (R (R Z3263 u111 111) u125 125) 127),(R Z7378 u108 108),(R u127 (R (R Z3263 u111 111) u125 125) 127),(R u127 (R (R Z3263 u111 111) u125 125) 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3328,(R (R (R Z7416 u16 16) u80 80) u108 108),(R u65 Z26 65)⟩,⟨(R u109 (R u93 Z660 93) 109),(R (R Z4414 u62 62) u126 126),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u127 (R u93 Z1595 93) 127),(R (R Z5233 u62 62) u126 126),(R u127 (R u93 Z1595 93) 127),(R u127 (R u93 Z1595 93) 127)⟩,⟨(R u109 Z2360 109),(R (R Z6318 u16 16) u80 80),(R u109 Z2360 109),(R u109 Z2360 109)⟩⟩,⟨⟨Z176,Z3595,(R Z7551 u108 108),Z176⟩,⟨(R u84 Z1019 84),(R (R Z4688 u62 62) u126 126),(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨Z1830,Z5490,Z1830,Z1830⟩,⟨Z2575,Z6614,Z2575,Z2575⟩⟩,⟨⟨(R u103 Z335 103),Z3824,Z7842,(R u103 Z335 103)⟩,⟨(R u24 (R Z1227 u20 20) 24),Z4849,(R u24 (R Z1227 u20 20) 24),(R u24 (R Z1227 u20 20) 24)⟩,⟨(R u103 Z2010 103),Z5693,(R u103 Z2010 103),(R u103 Z2010 103)⟩,⟨(R Z2784 u126 126),(R Z6864 u108 108),(R Z2784 u126 126),(R Z2784 u126 126)⟩⟩,⟨⟨Z504,(R (R Z4115 u62 62) u126 126),Z504,Z504⟩,⟨(R u84 Z1441 84),(R (R Z5045 u62 62) u126 126),(R u84 Z1441 84),(R u84 Z1441 84)⟩,⟨Z2182,(R (R Z6042 u16 16) u80 80),Z2182,Z2182⟩,⟨(R u124 Z2976 124),Z7171,(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3388,(R (R Z7448 u16 16) u80 80),(R u1 Z43 1)⟩,⟨(R Z745 u16 16),Z4471,(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5266 u62 62) u126 126),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2475,Z6366,Z2475,Z2475⟩⟩,⟨⟨(R u65 Z233 65),Z3647,Z7618,(R u65 Z233 65)⟩,⟨(R u93 Z1070 93),Z4744,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1856,Z5536,Z1856,Z1856⟩,⟨(R u113 Z2613 113),Z6698,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R u24 Z363 24),Z3887,(R u24 Z363 24),(R u24 Z363 24)⟩,⟨Z1328,(R (R Z4899 u62 62) u126 126),Z1328,Z1328⟩,⟨Z2045,Z5734,Z2045,Z2045⟩,⟨(R u127 (R u103 Z2827 103) 127),Z6931,(R u127 (R u103 Z2827 103) 127),(R u127 (R u103 Z2827 103) 127)⟩⟩,⟨⟨Z531,Z4206,Z531,Z531⟩,⟨(R u124 Z1458 124),Z5095,(R u124 Z1458 124),(R u124 Z1458 124)⟩,⟨Z2212,(R (R Z6110 u16 16) u80 80),Z2212,Z2212⟩,⟨(R u127 (R u124 Z3032 124) 127),(R (R Z7200 u16 16) u80 80),(R u127 (R u124 Z3032 124) 127),(R u127 (R u124 Z3032 124) 127)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3465,(R (R Z7466 u16 16) u80 80),(R u1 Z90 1)⟩,⟨(R Z904 u20 20),Z4531,(R Z904 u20 20),(R Z904 u20 20)⟩,⟨Z1755,Z5422,Z1755,Z1755⟩,⟨(R u113 Z2509 113),Z6438,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z281,Z3722,(R Z7753 u108 108),Z281⟩,⟨(R Z1143 u88 88),Z4771,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R u109 (R u103 Z1912 103) 109),(R (R Z5579 u62 62) u126 126),(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨(R u124 Z2662 124),(R Z6772 u108 108),(R u124 Z2662 124),(R u124 Z2662 124)⟩⟩,⟨⟨Z429,Z4010,Z429,Z429⟩,⟨Z1368,(R (R Z4964 u62 62) u126 126),Z1368,Z1368⟩,⟨(R u103 Z2064 103),Z5803,(R u103 Z2064 103),(R u103 Z2064 103)⟩,⟨(R u24 Z2858 24),Z7022,(R u24 Z2858 24),(R u24 Z2858 24)⟩⟩,⟨⟨Z559,Z4319,Z559,Z559⟩,⟨(R u93 Z1494 93),Z5139,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨Z2249,Z6178,Z2249,Z2249⟩,⟨(R u124 Z3096 124),(R (R (R Z7300 u16 16) u80 80) u108 108),(R u124 Z3096 124),(R u124 Z3096 124)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3545,(R (R Z7488 u16 16) u80 80),(R u65 Z128 65)⟩,⟨(R Z957 u20 20),Z4600,(R Z957 u20 20),(R Z957 u20 20)⟩,⟨Z1800,(R (R Z5452 u62 62) u126 126),Z1800,Z1800⟩,⟨(R u49 Z2528 49),Z6554,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z297,Z3764,Z7803,Z297⟩,⟨(R Z1196 u88 88),Z4814,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z1964,Z5621,Z1964,Z1964⟩,⟨(R Z2731 u125 125),Z6813,(R Z2731 u125 125),(R Z2731 u125 125)⟩⟩,⟨⟨Z478,Z4070,Z478,Z478⟩,⟨Z1406,(R (R Z5000 u62 62) u126 126),Z1406,Z1406⟩,⟨(R u109 Z2121 109),Z5986,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2893,(R (R Z7081 u16 16) u80 80),Z2893,Z2893⟩⟩,⟨⟨Z585,Z4372,Z585,Z585⟩,⟨Z1553,(R (R Z5181 u62 62) u126 126),Z1553,Z1553⟩,⟨(R u109 Z2314 109),Z6258,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R u127 (R u124 Z3295 124) 127),Z7387,(R u127 (R u124 Z3295 124) 127),(R u127 (R u124 Z3295 124) 127)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39254 ok39254)
