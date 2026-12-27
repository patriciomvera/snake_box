import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H1_R1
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
private def s34994 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3359007) (lf 57349) (lf 57349)) (node (lf 10330573028832560988180) (lf 7379409277394614468624) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 1581241) (lf 1130534358286712852) (lf 1581241) (lf 1581241)) (node (lf 14564384969) (lf 7305793435686459179020) (lf 14564384969) (lf 14564384969))) (node (node (lf 1122313) (lf 3211601) (lf 1122313) (lf 1122313)) (node (lf 10847144912192639614982) (lf 1008905283181117470) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 106115691389105) (lf 1130512369127571492) (lf 106115691389105) (lf 106115691389105)) (node (lf 7852564549) (lf 6125057705276382412822) (lf 7852564549) (lf 7852564549))) (node (node (lf 81604190059559036492267526) (lf 963859940119330832) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 1433647) (lf 123159530963008) (lf 1433647) (lf 1433647)) (node (lf 48933703852041) (lf 1130538758749208632) (lf 48933703852041) (lf 48933703852041)) (node (lf 17114718439) (lf 12348883000) (lf 17114718439) (lf 17114718439))) (node (node (lf 117108525670547) (lf 123156980588590) (lf 117108525670547) (lf 117108525670547)) (node (lf 64324987297813) (lf 936833944040112140) (lf 64324987297813) (lf 64324987297813)) (node (lf 14027399313) (lf 78074452492296) (lf 14027399313) (lf 14027399313)) (node (lf 140753999134904) (lf 9076770951952484466724) (lf 140753999134904) (lf 140753999134904)))) (node (node (node (lf 1204363) (lf 3309863) (lf 1204363) (lf 1204363)) (node (lf 972878684850651272) (lf 1008911879311458320) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 1466523) (lf 936833944711200790) (lf 1466523) (lf 1466523)) (node (lf 1728667) (lf 134149948997646) (lf 1728667) (lf 1728667))) (node (node (lf 110511187370117) (lf 3228009) (lf 110511187370117) (lf 110511187370117)) (node (lf 12416508041) (lf 1008901985585709100) (lf 12416508041) (lf 12416508041)) (node (lf 1459221259681833026) (lf 882796796832153638) (lf 1459221259681833026) (lf 1459221259681833026)) (node (lf 7449927751) (lf 7674674279463350894614) (lf 7449927751) (lf 7449927751))) (node (node (lf 11745222791) (lf 94568940011564) (lf 11745222791) (lf 11745222791)) (node (lf 131403384938639) (lf 1130481580922486792) (lf 131403384938639) (lf 131403384938639)) (node (lf 972891882211819656) (lf 1130538759554515012) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 140753461969072) (lf 129755660517446) (lf 140753461969072) (lf 140753461969072))) (node (node (lf 7822230220957683957892) (lf 900825489529700416) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 1499191) (lf 698140415144149006) (lf 1499191) (lf 1499191)) (node (lf 14430134419) (lf 129751499767816) (lf 14430134419) (lf 14430134419)) (node (lf 1720445434923434046) (lf 936849884542795832) (lf 1720445434923434046) (lf 1720445434923434046)))) (node (node (node (lf 4630814725) (lf 3408183) (lf 4630814725) (lf 4630814725)) (node (lf 105014031999119) (lf 1008906382290108440) (lf 105014031999119) (lf 105014031999119)) (node (lf 12685058221) (lf 16845766704) (lf 12685058221) (lf 12685058221)) (node (lf 123709958062288) (lf 8781623034677966864398) (lf 123709958062288) (lf 123709958062288))) (node (node (lf 1155085) (lf 3309941) (lf 1155085) (lf 1155085)) (node (lf 11611234443) (lf 7896026214343152943150) (lf 11611234443) (lf 11611234443)) (node (lf 8412634141899923931268) (lf 1107976778201088038) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 197919140266056) (lf 11006705700) (lf 197919140266056) (lf 197919140266056))) (node (node (lf 10035389090457605750792) (lf 810737553727979550) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 106114751783085) (lf 1130512367248523272) (lf 106114751783085) (lf 106114751783085)) (node (lf 936861435992506508) (lf 972891879123910736) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 16443547829) (lf 16509747304) (lf 16443547829) (lf 16443547829))) (node (node (lf 87421443301511) (lf 963880277192015939) (lf 87421443301511) (lf 87421443301511)) (node (lf 135802102669463) (lf 1130517865209397262) (lf 135802102669463) (lf 135802102669463)) (node (lf 1761367) (lf 891787499989942280) (lf 1761367) (lf 1761367)) (lf 2105537))) (node (node (node (lf 1543626759) (lf 3473729) (lf 1543626759) (lf 1543626759)) (node (lf 10773132750418740527108) (lf 963870386285101110) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 12953575599) (lf 16846274670) (lf 12953575599) (lf 12953575599)) (node (lf 1892547) (lf 6789140490831622602772) (lf 1892547) (lf 1892547))) (node (node (lf 112710479126669) (lf 3506559) (lf 112710479126669) (lf 112710479126669)) (node (lf 59926403915789) (lf 9371846808334429126708) (lf 59926403915789) (lf 59926403915789)) (node (lf 48933166964805) (lf 1071953478740197424) (lf 48933166964805) (lf 48933166964805)) (node (lf 1067481769849749676) (lf 135251071254566) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 1204243) (lf 878307491996762156) (lf 1204243) (lf 1204243)) (node (lf 3557187603) (lf 1130484879725854732) (lf 3557187603) (lf 3557187603)) (node (lf 1071978771065159878) (lf 1130538760896692312) (lf 1071978771065159878) (lf 1071978771065159878)) (node (lf 16577781975) (lf 7969786163542802956324) (lf 16577781975) (lf 16577781975))) (node (node (lf 7896026202252887867526) (lf 123159665205334) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 12416639157) (lf 738675560972320788) (lf 12416639157) (lf 12416639157)) (node (lf 135804116066455) (lf 9396092940) (lf 135804116066455) (lf 135804116066455)) (lf 3326217)))) (node (node (node (node (lf 286727) (lf 3490079) (lf 286727) (lf 286727)) (node (lf 101715094462613) (lf 7379472327789397770256) (lf 101715094462613) (lf 101715094462613)) (node (lf 417835) (lf 16845553686) (lf 417835) (lf 417835)) (node (lf 119311307448473) (lf 6051207674188580175886) (lf 119311307448473) (lf 119311307448473))) (node (node (lf 9740205138888510980100) (lf 3424599) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 15503581351) (lf 954868684722536478) (lf 15503581351) (lf 15503581351)) (node (lf 9445602264933595545776) (lf 137999715991588) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 15906676933) (lf 7305649325995941199894) (lf 15906676933) (lf 15906676933))) (node (node (lf 87420906365067) (lf 1144003925214478352) (lf 87420906365067) (lf 87420906365067)) (node (lf 61026184060967) (lf 123159531028552) (lf 61026184060967) (lf 61026184060967)) (node (lf 119310502125765) (lf 1130517868833275972) (lf 119310502125765) (lf 119310502125765)) (node (lf 16040960209) (lf 135252279214136) (lf 16040960209) (lf 16040960209))) (node (node (lf 117108525703317) (lf 900818892459933748) (lf 117108525703317) (lf 117108525703317)) (node (lf 93091568025198314593222676) (lf 85221547245580) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 14027432137) (lf 6124994647185017716744) (lf 14027432137) (lf 14027432137)) (node (lf 140753864687800) (lf 7969786164642314584102) (lf 140753864687800) (lf 140753864687800)))) (node (node (node (lf 1597587) (lf 3457325) (lf 1597587) (lf 1597587)) (node (lf 1269899) (lf 123158993698832) (lf 1269899) (lf 1269899)) (node (lf 2056347) (lf 85222218334230) (lf 2056347) (lf 2056347)) (node (lf 15101321431) (lf 6789140487533087719438) (lf 15101321431) (lf 15101321431))) (node (node (lf 13490069641) (lf 3178861) (lf 13490069641) (lf 13490069641)) (node (lf 12416589961) (lf 1008911881190506540) (lf 12416589961) (lf 12416589961)) (node (lf 117111747322053) (lf 936839992360697894) (lf 117111747322053) (lf 117111747322053)) (node (lf 6912794663) (lf 9445624760937472376854) (lf 6912794663) (lf 6912794663))) (node (node (lf 9346855575561) (lf 105564056289344) (lf 9346855575561) (lf 9346855575561)) (node (lf 8781505959783715651726) (lf 10402988040) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 13758980235) (lf 972886381565771846) (lf 13758980235) (lf 13758980235)) (node (lf 16443662547) (lf 129756331606096) (lf 16443662547) (lf 16443662547))) (node (node (lf 47830433718291) (lf 116561118781504) (lf 47830433718291) (lf 47830433718291)) (node (lf 65424767508519) (lf 738675560569667598) (lf 65424767508519) (lf 65424767508519)) (node (lf 134704470319301) (lf 7305658325498614562824) (lf 134704470319301) (lf 134704470319301)) (node (lf 9445881521099734106302) (lf 891820485338775620) (lf 9445881521099734106302) (lf 9445881521099734106302)))) (node (node (node (lf 13221568645) (lf 3211577) (lf 13221568645) (lf 13221568645)) (node (lf 999903581552459918) (lf 123158993764376) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 1564735) (lf 16845930564) (lf 1564735) (lf 1564735)) (node (lf 843877) (lf 91269397528596) (lf 843877) (lf 843877))) (node (node (lf 9887652990688889487364) (lf 3252619) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 15771984011) (lf 1008916279371300910) (lf 15771984011) (lf 15771984011)) (node (lf 12027736550504451858498) (lf 882802294390292528) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 15906726059) (lf 135250937036836) (lf 15906726059) (lf 15906726059))) (node (node (lf 114908697059469) (lf 900806791725080606) (lf 114908697059469) (lf 114908697059469)) (node (lf 12953460911) (lf 1130522262853320712) (lf 12953460911) (lf 12953460911)) (node (lf 14027415751) (lf 1062963871671484496) (lf 14027415751) (lf 14027415751)) (node (lf 69826975260759) (lf 135255768875116) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 118207768879239) (lf 1144024264971190339) (lf 118207768879239) (lf 118207768879239)) (node (lf 9076653869361651925142) (lf 137998239596558) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 65426780905495) (lf 78074720927756) (lf 65426780905495) (lf 65426780905495)) (lf 3219847))) (node (node (node (lf 4764917767) (lf 3178821) (lf 4764917767) (lf 4764917767)) (node (lf 12148121765) (lf 116561655595080) (lf 12148121765) (lf 12148121765)) (node (lf 12819292319) (lf 16846340214) (lf 12819292319) (lf 12819292319)) (node (lf 1925283) (lf 7305739396888977145876) (lf 1925283) (lf 1925283))) (node (node (lf 112711552835717) (lf 89620667826192) (lf 112711552835717) (lf 112711552835717)) (node (lf 97318390292645) (lf 1144037462735044660) (lf 97318390292645) (lf 97318390292645)) (node (lf 57729796874311) (lf 1107982275759226928) (lf 57729796874311) (lf 57729796874311)) (node (lf 1648378493627318318) (lf 108863462883376) (lf 1648378493627318318) (lf 1648378493627318318))) (node (node (lf 12013707411) (lf 123156846370860) (lf 12013707411) (lf 12013707411)) (node (lf 16308936883) (lf 738675560435449868) (lf 16308936883) (lf 16308936883)) (node (lf 1071978771065127054) (lf 138004682096744) (lf 1071978771065127054) (lf 1071978771065127054)) (node (lf 9372058511608756486326) (lf 7305739405685070168100) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 13745439023113) (lf 5829855753602429288464) (lf 13745439023113) (lf 13745439023113)) (node (lf 106115288719513) (lf 1130500273425743892) (lf 106115288719513) (lf 106115288719513)) (node (lf 9076770979996205891734) (lf 140746884644876) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 3162383)))) (node (node (node (node (lf 1138821) (lf 3227941) (lf 1138821) (lf 1138821)) (node (lf 119307280490633) (lf 7379481334988652527632) (lf 119307280490633) (lf 119307280490633)) (node (lf 1548459) (lf 1130494776001740822) (lf 1548459) (lf 1548459)) (node (lf 14564270233) (lf 101164599672846) (lf 14564270233) (lf 14564270233))) (node (node (lf 84122371432583) (lf 3318163) (lf 84122371432583) (lf 84122371432583)) (node (lf 100617059360903) (lf 116561924046878) (lf 100617059360903) (lf 100617059360903)) (node (lf 1153027620096901296) (lf 1130534359360454692) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 15369543845) (lf 9002749780780306956310) (lf 15369543845) (lf 15369543845))) (node (node (lf 96217938927759) (lf 900809545872900120) (lf 96217938927759) (lf 96217938927759)) (node (lf 34637770711055) (lf 123159665279062) (lf 34637770711055) (lf 34637770711055)) (node (lf 119310502125705) (lf 138001863475268) (lf 119310502125705) (lf 119310502125705)) (node (lf 16040730801) (lf 118760409858116) (lf 16040730801) (lf 16040730801))) (node (node (lf 99516339626117) (lf 123157382455348) (lf 99516339626117) (lf 99516339626117)) (node (lf 134702859460757) (lf 1071941932861472780) (lf 134702859460757) (lf 134702859460757)) (node (lf 14027432081) (lf 90169080578056) (lf 14027432081) (lf 14027432081)) (node (lf 8658002029) (lf 828759095439196208) (lf 8658002029) (lf 8658002029)))) (node (node (node (lf 1409359877) (lf 3506479) (lf 1409359877) (lf 1409359877)) (node (lf 103364630364300) (lf 123155772538904) (lf 103364630364300) (lf 103364630364300)) (node (lf 4362575917) (lf 1130534358420930582) (lf 4362575917) (lf 4362575917)) (node (lf 1827031) (lf 738668411193950222) (lf 1827031) (lf 1827031))) (node (node (lf 1006739467) (lf 3211631) (lf 1006739467) (lf 1006739467)) (node (lf 101166211170440) (lf 116561924161580) (lf 101166211170440) (lf 101166211170440)) (node (lf 117111478853765) (lf 91269867831334) (lf 117111478853765) (lf 117111478853765)) (node (lf 16577781959) (lf 1153003976569716758) (lf 16577781959) (lf 16577781959))) (node (node (lf 44531361898505) (lf 14228414620) (lf 44531361898505) (lf 44531361898505)) (node (lf 35737416622125) (lf 747682759421771784) (lf 35737416622125) (lf 35737416622125)) (node (lf 114912724082829) (lf 1062958374113345606) (lf 114912724082829) (lf 114912724082829)) (node (lf 16309182643) (lf 140751448047696) (lf 16309182643) (lf 16309182643))) (node (node (lf 47832447000599) (lf 123158187761728) (lf 47832447000599) (lf 47832447000599)) (node (lf 65425170161703) (lf 792718756098211854) (lf 65425170161703) (lf 65425170161703)) (node (lf 119311307415701) (lf 7305739390291907379208) (lf 119311307415701) (lf 119311307415701)) (node (lf 2105473) (lf 972885278631592004) (lf 2105473) (lf 2105473)))) (node (node (node (lf 11074183301) (lf 3440955) (lf 11074183301) (lf 11074183301)) (node (lf 319523) (lf 116558837022750) (lf 319523) (lf 319523)) (node (lf 8523358271) (lf 16846028880) (lf 8523358271) (lf 8523358271)) (node (lf 942183) (lf 114359142055956) (lf 942183) (lf 942183))) (node (node (lf 112709673787531) (lf 3219847) (lf 112709673787531) (lf 112709673787531)) (node (lf 26941055131661) (lf 1144037462332391470) (lf 26941055131661) (lf 26941055131661)) (node (lf 13490512007) (lf 936845489918836784) (lf 13490512007) (lf 13490512007)) (node (lf 7315693613) (lf 107763280150566) (lf 7315693613) (lf 7315693613))) (node (node (lf 114908697043081) (lf 123155906060318) (lf 114908697043081) (lf 114908697043081)) (node (lf 1450157) (lf 1130533257969762312) (lf 1450157) (lf 1450157)) (node (lf 14027382927) (lf 1130537660848177232) (lf 14027382927) (lf 14027382927)) (node (lf 13798732086116386390070) (lf 6494001601647080685604) (lf 13798732086116386390070) (lf 13798732086116386390070))) (node (node (lf 118209782145171) (lf 15034056771) (lf 118209782145171) (lf 118209782145171)) (node (lf 1515577) (lf 1130534357884059662) (lf 1515577) (lf 1515577)) (node (lf 1540295949585793046) (lf 90169349013516) (lf 1540295949585793046) (lf 1540295949585793046)) (lf 3326211))) (node (node (node (lf 11208302727) (lf 3342661) (lf 11208302727) (lf 11208302727)) (node (lf 15369412773) (lf 123159664885846) (lf 15369412773) (lf 15369412773)) (node (lf 17114325151) (lf 1130494776941264932) (lf 17114325151) (lf 17114325151)) (node (lf 1876069) (lf 101165136543766) (lf 1876069) (lf 1876069))) (node (node (lf 7527046280383705464964) (lf 774698305241579536) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 130304007577741) (lf 123158994010166) (lf 130304007577741) (lf 130304007577741)) (node (lf 57729259986953) (lf 891813891691561016) (lf 57729259986953) (lf 57729259986953)) (node (lf 17114718439) (lf 130853695766576) (lf 17114718439) (lf 17114718439))) (node (node (lf 1220629) (lf 810743601377476654) (lf 1220629) (lf 1220629)) (node (lf 1482805) (lf 792718755963994124) (lf 1482805) (lf 1482805)) (node (lf 184723389874192) (lf 138005219033192) (lf 184723389874192) (lf 184723389874192)) (node (lf 17249001689) (lf 9076626836764408348708) (lf 17249001689) (lf 17249001689))) (node (node (lf 48929945346057) (lf 954846693550129168) (lf 48929945346057) (lf 48929945346057)) (node (lf 12416639129) (lf 1130512368053829652) (lf 12416639129) (lf 12416639129)) (node (lf 48934106505241) (lf 7305649320498383061004) (lf 48934106505241) (lf 48934106505241)) (lf 3457297)))) (node (node (node (node (lf 1138823) (lf 3162407) (lf 1138823) (lf 1138823)) (node (lf 972861642219094152) (lf 7379508356586416799760) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 1564843) (lf 882790749182656534) (lf 1564843) (lf 1564843)) (node (lf 2056415) (lf 118756785979406) (lf 2056415) (lf 2056415))) (node (node (lf 13490004103) (lf 3228003) (lf 13490004103) (lf 13490004103)) (node (lf 12416508069) (lf 1144030864188882974) (lf 12416508069) (lf 12416508069)) (node (lf 1630403) (lf 1153011674963247140) (lf 1630403) (lf 1630403)) (node (lf 7986815079) (lf 7674638250666331865110) (lf 7986815079) (lf 7986815079))) (node (node (lf 10671480971) (lf 123156242300952) (lf 10671480971) (lf 10671480971)) (node (lf 91277957943850287122169870) (lf 1144037465016746070) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 119311039013001) (lf 1130534361507938372) (lf 119311039013001) (lf 119311039013001)) (node (lf 17248690353) (lf 140750642741316) (lf 17248690353) (lf 17248690353))) (node (node (lf 6641530511650192507012) (lf 900819991971561526) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 9002857885867424759956) (lf 1107970729880502284) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 14430150867) (lf 108860778528776) (lf 14430150867) (lf 14430150867)) (node (lf 1711438234930479164) (lf 1153018270220877872) (lf 1711438234930479164) (lf 1711438234930479164)))) (node (node (node (lf 2483134469) (lf 3309873) (lf 2483134469) (lf 2483134469)) (node (lf 157232243326990) (lf 1008901984243531800) (lf 157232243326990) (lf 157232243326990)) (node (lf 499757) (lf 16845668388) (lf 499757) (lf 499757)) (node (lf 1826975) (lf 6789194530728616263694) (lf 1826975) (lf 1826975))) (node (node (lf 13624254603) (lf 3342703) (lf 13624254603) (lf 13624254603)) (node (lf 3020251147) (lf 1144037462198173740) (lf 3020251147) (lf 3020251147)) (node (lf 125907840311429) (lf 1071947981182058534) (lf 125907840311429) (lf 125907840311429)) (node (lf 1621353597059760200) (lf 107763145932836) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 44533509398541) (lf 15033983132) (lf 44533509398541) (lf 44533509398541)) (node (lf 1369121227842879504) (lf 1130504670667014152) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 114912724033677) (lf 1098987171132375110) (lf 114912724033677) (lf 114912724033677)) (node (lf 1675403390463279156) (lf 140751984918616) (lf 1675403390463279156) (lf 1675403390463279156))) (node (node (lf 84023517546404981246148614) (lf 112163609403464) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 93696104730989123407855638) (lf 1130511268139532302) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 972894631594852500) (lf 7969876220142187741192) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 17249067201) (lf 972891875701358672) (lf 17249067201) (lf 17249067201)))) (node (node (node (lf 1006706695) (lf 3350935) (lf 1006706695) (lf 1006706695)) (node (lf 1466531) (lf 123156846313516) (lf 1466531) (lf 1466531)) (node (lf 4228243487) (lf 2056296) (lf 4228243487) (lf 4228243487)) (node (lf 1990885) (lf 134150351650836) (lf 1990885) (lf 1990885))) (node (node (lf 86321394720901) (lf 3539325) (lf 86321394720901) (lf 86321394720901)) (node (lf 26941055082509) (lf 1008911881727377460) (lf 26941055082509) (lf 26941055082509)) (node (lf 14430036103) (lf 96767425970224) (lf 14430036103) (lf 14430036103)) (node (lf 130307900154029) (lf 11140923430) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 7674638247921714299016) (lf 783720897659125804) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 1581233) (lf 1107970729612066824) (lf 1581233) (lf 1581233)) (node (lf 13624729743) (lf 1130533263338471512) (lf 13624729743) (lf 13624729743)) (node (lf 16577880247) (lf 7969741127546529169444) (lf 16577880247) (lf 16577880247))) (node (node (lf 118209782145159) (lf 15034122307) (lf 118209782145159) (lf 118209782145159)) (node (lf 35737953542169) (lf 1130538755930636302) (lf 35737953542169) (lf 35737953542169)) (node (lf 122610110881943) (lf 107761535320076) (lf 122610110881943) (lf 122610110881943)) (lf 3178761))) (node (node (node (lf 13355835527) (lf 3260743) (lf 13355835527) (lf 13355835527)) (node (lf 1368103) (lf 1008900885134540830) (lf 1368103) (lf 1368103)) (node (lf 11806208975238779568176) (lf 1130504672546062372) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 7047258149) (lf 118757322850326) (lf 7047258149) (lf 7047258149))) (node (node (lf 1171471) (lf 864780748316999696) (lf 1171471) (lf 1171471)) (node (lf 8707655931444491223180) (lf 7896107289032050409536) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 57730333745221) (lf 1130533261190987832) (lf 57730333745221) (lf 57730333745221)) (node (lf 17114718383) (lf 107764488110136) (lf 17114718383) (lf 17114718383))) (node (node (lf 86321931657363) (lf 900827139535339566) (lf 86321931657363) (lf 86321931657363)) (node (lf 31339638464533) (lf 882790748511567884) (lf 31339638464533) (lf 31339638464533)) (node (lf 15101206733) (lf 1130537662861443182) (lf 15101206733) (lf 15101206733)) (node (lf 17248985273) (lf 891802893152731172) (lf 17248985273) (lf 17248985273))) (node (node (lf 48932092846101) (lf 783712106733486096) (lf 48932092846101) (lf 48932092846101)) (node (lf 12416622745) (lf 1130522263658627092) (lf 12416622745) (lf 12416622745)) (node (lf 119311441764553) (lf 8707601870102859120652) (lf 119311441764553) (lf 119311441764553)) (lf 3277079))))) (node (node (node (node (node (lf 90117) (lf 3408159) (lf 90117) (lf 90117)) (node (lf 10330573028832560988168) (lf 954849992085061648) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 12953526425) (lf 1130537656821645332) (lf 12953526425) (lf 12953526425)) (node (lf 14564384921) (lf 81373390077966) (lf 14564384921) (lf 14564384921))) (node (node (lf 40133315338247) (lf 3244369) (lf 40133315338247) (lf 40133315338247)) (node (lf 88859811120685952352403462) (lf 954863187164315678) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 106115557171377) (lf 972867689868099620) (lf 106115557171377) (lf 106115557171377)) (node (lf 7852564517) (lf 6493992586751244533782) (lf 7852564517) (lf 7852564517))) (node (node (lf 9961376916589078724614) (lf 123156242235408) (lf 9961376916589078724614) (lf 9961376916589078724614)) (node (lf 26941189349415) (lf 1008923977160769600) (lf 26941189349415) (lf 26941189349415)) (node (lf 57729796874249) (lf 891820488761327684) (lf 57729796874249) (lf 57729796874249)) (node (lf 140203773452463) (lf 129754720993336) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 117110136283283) (lf 123156979802158) (lf 117110136283283) (lf 117110136283283)) (node (lf 93089501971846011145191444) (lf 1130517865075179532) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 1843409) (lf 6789041405042750504968) (lf 1843409) (lf 1843409)) (node (lf 1153056760913395896) (lf 1071946878650482724) (lf 1153056760913395896) (lf 1153056760913395896)))) (node (node (node (lf 1335435) (lf 3326247) (lf 1335435) (lf 1335435)) (node (lf 1286299) (lf 918844284810625040) (lf 1286299) (lf 1286299)) (node (lf 2056371) (lf 1130517865746268182) (lf 2056371) (lf 2056371)) (node (lf 2056395) (lf 135249460641806) (lf 2056395) (lf 2056395))) (node (node (lf 13490004101) (lf 3260777) (lf 13490004101) (lf 13490004101)) (node (lf 12416589989) (lf 7379508371979579588652) (lf 12416589989) (lf 12416589989)) (node (lf 11953940559313576148996) (lf 1130511269750145062) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 7449927719) (lf 7305793441184017317910) (lf 7449927719) (lf 7449927719))) (node (node (lf 11745353871) (lf 95668451639342) (lf 11745353871) (lf 11745353871)) (node (lf 7010555477762724118670) (lf 698139315229851656) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 972891882211803272) (lf 1153059506470518852) (lf 972891882211803272) (lf 972891882211803272)) (node (lf 140753327751344) (lf 135253218738246) (lf 140753327751344) (lf 140753327751344))) (node (node (lf 7822230220957885309060) (lf 900825483422752832) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 31339772796967) (lf 1130485979371716622) (lf 31339772796967) (lf 31339772796967)) (node (lf 16309182611) (lf 134149546344456) (lf 16309182611) (lf 16309182611)) (node (lf 1720444884563640382) (lf 1153022668267388984) (lf 1720444884563640382) (lf 1720444884563640382)))) (node (node (node (lf 9463472261) (lf 3424567) (lf 9463472261) (lf 9463472261)) (node (lf 855771350710796430) (lf 1008911879848329240) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 12685058205) (lf 12349300792) (lf 12685058205) (lf 12685058205)) (node (lf 140752589668568) (lf 82473304375316) (lf 140752589668568) (lf 140752589668568))) (node (node (lf 24740152582155) (lf 3342709) (lf 24740152582155) (lf 24740152582155)) (node (lf 15772000427) (lf 1008906383766503470) (lf 15772000427) (lf 15772000427)) (node (lf 8412670170696942895236) (lf 1130538757541249062) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 197919140249672) (lf 129753378816036) (lf 197919140249672) (lf 197919140249672))) (node (node (lf 10035389090457605734408) (lf 819744752982736926) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 11879702701) (lf 936833943771676680) (lf 11879702701) (lf 11879702701)) (node (lf 1062963875027697804) (lf 1130522267685158992) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 16443416757) (lf 17180917864) (lf 16443416757) (lf 16443416757))) (node (node (lf 100615985504407) (lf 123158724673603) (lf 100615985504407) (lf 100615985504407)) (node (lf 135801968320663) (lf 972862741193359374) (lf 135801968320663) (lf 135801968320663)) (node (lf 65426915254343) (lf 7969930263337716285448) (lf 65426915254343) (lf 65426915254343)) (lf 17248821441))) (node (node (node (lf 2617368583) (lf 3506497) (lf 2617368583) (lf 2617368583)) (node (lf 10773348927599370608674) (lf 123157517402166) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 12953575583) (lf 16375832692) (lf 12953575583) (lf 12953575583)) (node (lf 1892515) (lf 7305649324896429572116) (lf 1892515) (lf 1892515))) (node (node (lf 112711552868493) (lf 3539327) (lf 112711552868493) (lf 112711552868493)) (node (lf 90671650296583557193433100) (lf 123158993993780) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 57729259987013) (lf 1130534360165761072) (lf 57729259987013) (lf 57729259987013)) (node (lf 1957999) (lf 140748629475366) (lf 1957999) (lf 1957999))) (node (node (lf 1543675923) (lf 900814494413422636) (lf 1543675923) (lf 1543675923)) (node (lf 7717969971) (lf 698140415009931276) (lf 7717969971) (lf 7717969971)) (node (lf 999913480043151502) (lf 129752774836328) (lf 999913480043151502) (lf 999913480043151502)) (node (lf 16577781943) (lf 792723701350400036) (lf 16577781943) (lf 16577781943))) (node (node (lf 7896026205551489900678) (lf 139653010448510) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 101717107974297) (lf 1130493676355878932) (lf 101717107974297) (lf 101717107974297)) (node (lf 9076798002144061571270) (lf 130851279847436) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 3457291)))) (node (node (node (node (lf 548871) (lf 3522847) (lf 548871) (lf 548871)) (node (lf 119307280507029) (lf 918828891647606800) (lf 119307280507029) (lf 119307280507029)) (node (lf 1414164371881738282) (lf 738675561106538518) (lf 1414164371881738282) (lf 1414164371881738282)) (node (lf 14564368537) (lf 90169483231246) (lf 14564368537) (lf 14564368537))) (node (node (lf 9740205143286557491204) (lf 3490135) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 12282290311) (lf 1008911880250982430) (lf 12282290311) (lf 12282290311)) (node (lf 1153027620231151800) (lf 1062939682415673380) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 15906676901) (lf 7969732112650693017622) (lf 15906676901) (lf 15906676901))) (node (node (lf 9731956875) (lf 89620667891736) (lf 9731956875) (lf 9731956875)) (node (lf 61026184060943) (lf 1008923977697640520) (lf 61026184060943) (lf 61026184060943)) (node (lf 110514274869385) (lf 972885282054144068) (lf 110514274869385) (lf 110514274869385)) (node (lf 16040960177) (lf 140749837434936) (lf 16040960177) (lf 16040960177))) (node (node (lf 99516071190661) (lf 112162266964020) (lf 99516071190661) (lf 99516071190661)) (node (lf 103916265447573) (lf 137998105378828) (lf 103916265447573) (lf 103916265447573)) (node (lf 114912724066449) (lf 7305586267904576503816) (lf 114912724066449) (lf 114912724066449)) (node (lf 2089211) (lf 8781623047872106397734) (lf 2089211) (lf 2089211)))) (node (node (node (lf 7158066364012550996100) (lf 3359023) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 103914386137229) (lf 123159530569744) (lf 103914386137229) (lf 103914386137229)) (node (lf 9224227824150015983770) (lf 137998776467478) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 1843423) (lf 7231862345302922264590) (lf 1843423) (lf 1843423))) (node (node (lf 13490135177) (lf 3195245) (lf 13490135177) (lf 13490135177)) (node (lf 828759099600830600) (lf 918844286689673260) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 125907840344261) (lf 1130517866820010022) (lf 125907840344261) (lf 125907840344261)) (node (lf 16577847527) (lf 7969930271034297679894) (lf 16577847527) (lf 16577847527))) (node (node (lf 26939175854093) (lf 109961632350275) (lf 26939175854093) (lf 26939175854093)) (node (lf 8781505959783715618958) (lf 16845438984) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 1925323) (lf 1130522267014070342) (lf 1925323) (lf 1925323)) (node (lf 16443662515) (lf 130855843250256) (lf 16443662515) (lf 16443662515))) (node (node (lf 30238650343447) (lf 963875884313002048) (lf 30238650343447) (lf 30238650343447)) (node (lf 65424767508503) (lf 1130493675953225742) (lf 65424767508503) (lf 65424767508503)) (node (lf 117112149942421) (lf 7231916385199915925512) (lf 117112149942421) (lf 117112149942421)) (node (lf 9445881521099733975230) (lf 9076689904751377694788) (lf 9445881521099733975230) (lf 9445881521099733975230)))) (node (node (node (lf 10000375941) (lf 3277113) (lf 10000375941) (lf 10000375941)) (node (lf 8191210140077751713934) (lf 123159530635288) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 4362592311) (lf 13288824902) (lf 4362592311) (lf 4362592311)) (node (lf 876645) (lf 96766955749396) (lf 876645) (lf 876645))) (node (node (lf 1206988890263601156) (lf 3277175) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 8633859947400709554314) (lf 123158993944622) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 12027736542807803314182) (lf 1130511270421233712) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 9224444023324234301610) (lf 140748495257636) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 97316511015049) (lf 112161126072350) (lf 97316511015049) (lf 97316511015049)) (node (lf 11879702673) (lf 85221278810120) (lf 11879702673) (lf 11879702673)) (node (lf 14027415695) (lf 1130533262801600592) (lf 14027415695) (lf 14027415695)) (node (lf 69826975260727) (lf 140753327095916) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 118209782161559) (lf 14228750499) (lf 118209782161559) (lf 118209782161559)) (node (lf 9076626847213796245654) (lf 1062934733740933134) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1540295949653041222) (lf 81373255860236) (lf 1540295949653041222) (lf 1540295949653041222)) (lf 3285391))) (node (node (node (lf 4765048839) (lf 3195205) (lf 4765048839) (lf 4765048839)) (node (lf 11611185285) (lf 123158725361736) (lf 11611185285) (lf 11611185285)) (node (lf 17114325175) (lf 17181139072) (lf 17114325175) (lf 17114325175)) (node (lf 1990851) (lf 7969930269934786052116) (lf 1990851) (lf 1990851))) (node (node (lf 112711552966797) (lf 107212853870608) (lf 112711552966797) (lf 112711552966797)) (node (lf 103915728511141) (lf 1008911881861595190) (lf 103915728511141) (lf 103915728511141)) (node (lf 44535120453641) (lf 1130538758212337712) (lf 44535120453641) (lf 44535120453641)) (node (lf 13503584176538450182190) (lf 114361021104176) (lf 13503584176538450182190) (lf 13503584176538450182190))) (node (node (lf 14161191059) (lf 123156845584428) (lf 14161191059) (lf 14161191059)) (node (lf 12282388627) (lf 1130493675819008012) (lf 12282388627) (lf 12282388627)) (node (lf 1071978770662473870) (lf 134150821412968) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 17249001717) (lf 7969822192339821985828) (lf 17249001717) (lf 17249001717))) (node (node (lf 31337759301653) (lf 6420151563962208682000) (lf 31337759301653) (lf 31337759301653)) (node (lf 12953526455) (lf 1130504671472320532) (lf 12953526455) (lf 12953526455)) (node (lf 9076798002144061472918) (lf 6125057699778824273932) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 3244303)))) (node (node (node (node (lf 1204357) (lf 3260709) (lf 1204357) (lf 1204357)) (node (lf 119309428007061) (lf 954858788178214928) (lf 119309428007061) (lf 119309428007061)) (node (lf 1548443) (lf 792718756635082774) (lf 1548443) (lf 1548443)) (node (lf 8265118743802991411352) (lf 107761669537806) (lf 8265118743802991411352) (lf 8265118743802991411352))) (node (node (lf 9731907719) (lf 3514795) (lf 9731907719) (lf 9731907719)) (node (lf 127005875364007) (lf 123158993813534) (lf 127005875364007) (lf 127005875364007)) (node (lf 565315) (lf 1098968479434702884) (lf 565315) (lf 565315)) (node (lf 1099008066820014244) (lf 9076536757075279380502) (lf 1099008066820014244) (lf 1099008066820014244))) (node (node (lf 10671497359) (lf 900803493190197272) (lf 10671497359) (lf 10671497359)) (node (lf 61026049777679) (lf 139653010784382) (lf 61026049777679) (lf 61026049777679)) (node (lf 119311039013061) (lf 1062957274601717828) (lf 119311039013061) (lf 119311039013061)) (node (lf 17248919761) (lf 13154189380) (lf 17248919761) (lf 17248919761))) (node (node (lf 117108525670533) (lf 123158390014004) (lf 117108525670533) (lf 117108525670533)) (node (lf 134702322458773) (lf 1130534357749841932) (lf 134702322458773) (lf 134702322458773)) (node (lf 15101206729) (lf 96766150443016) (lf 15101206729) (lf 15101206729)) (node (lf 1056885) (lf 9445615768031868780592) (lf 1056885) (lf 1056885)))) (node (node (node (lf 2483101701) (lf 3178801) (lf 2483101701) (lf 2483101701)) (node (lf 846763051944411276) (lf 954849992621932568) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 532541) (lf 1130537656955863062) (lf 532541) (lf 532541)) (node (lf 17114587351) (lf 9002749776382260445198) (lf 17114587351) (lf 17114587351))) (node (node (lf 1197980591564357643) (lf 3244399) (lf 1197980591564357643) (lf 1197980591564357643)) (node (lf 101166882275464) (lf 123158993928236) (lf 101166882275464) (lf 101166882275464)) (node (lf 125907571875973) (lf 137999850209318) (lf 125907571875973) (lf 125907571875973)) (node (lf 16577781927) (lf 91270471270436) (lf 16577781927) (lf 16577781927))) (node (node (lf 44533509398543) (lf 15033663523) (lf 44533509398543) (lf 44533509398543)) (node (lf 26941189365777) (lf 1130494775062216712) (lf 26941189365777) (lf 26941189365777)) (node (lf 130305886871749) (lf 1130533262130511942) (lf 130305886871749) (lf 130305886871749)) (node (lf 9224480056519836713138) (lf 14496366680) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 30238650327059) (lf 123158390112320) (lf 30238650327059) (lf 30238650327059)) (node (lf 65424633159703) (lf 1130500273023090702) (lf 65424633159703) (lf 65424633159703)) (node (lf 134704738771093) (lf 7674674271766769500168) (lf 134704738771093) (lf 134704738771093)) (node (lf 8658083905) (lf 7969930297422576746566) (lf 8658083905) (lf 8658083905)))) (node (node (node (lf 13221666949) (lf 3473723) (lf 13221666949) (lf 13221666949)) (node (lf 1351843) (lf 123155906789406) (lf 1351843) (lf 1351843)) (node (lf 4228309039) (lf 14496784472) (lf 4228309039) (lf 4228309039)) (node (lf 843843) (lf 118757188632596) (lf 843843) (lf 843843))) (node (node (lf 95118293049483) (lf 3375485) (lf 95118293049483) (lf 95118293049483)) (node (lf 59926672416811) (lf 7379517383576880857140) (lf 59926672416811) (lf 59926672416811)) (node (lf 127008023060679) (lf 1130517867491098672) (lf 127008023060679) (lf 127008023060679)) (node (lf 1639370194860933164) (lf 108862791794726) (lf 1639370194860933164) (lf 1639370194860933164))) (node (node (lf 114910844559501) (lf 123158389833758) (lf 114910844559501) (lf 114910844559501)) (node (lf 12953460909) (lf 1071941932593037320) (lf 12953460909) (lf 12953460909)) (node (lf 14966988943) (lf 1130538760359821392) (lf 14966988943) (lf 14966988943)) (node (lf 13798700558169410289718) (lf 6789149506826970382372) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 100615985488007) (lf 15034056899) (lf 100615985488007) (lf 100615985488007)) (node (lf 35737953558581) (lf 1098963530759962638) (lf 35737953558581) (lf 35737953558581)) (node (lf 119311441748167) (lf 91268860657676) (lf 119311441748167) (lf 119311441748167)) (lf 3350935))) (node (node (node (lf 13355786375) (lf 3162439) (lf 13355786375) (lf 13355786375)) (node (lf 99517413499013) (lf 139653010391166) (lf 99517413499013) (lf 99517413499013)) (node (lf 9371810785588483047582) (lf 792723704772952100) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 7315726437) (lf 107762206408726) (lf 7315726437) (lf 7315726437))) (node (node (lf 7527046286980976582794) (lf 783715955024183312) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 130303739076749) (lf 123159530881078) (lf 130303739076749) (lf 130303739076749)) (node (lf 48933703852101) (lf 1130512370469748792) (lf 48933703852101) (lf 48933703852101)) (node (lf 1958119) (lf 134152230699056) (lf 1958119) (lf 1958119))) (node (node (lf 29138736029715) (lf 819750800632234030) (lf 29138736029715) (lf 29138736029715)) (node (lf 31339638579237) (lf 1130500272888872972) (lf 31339638579237) (lf 31339638579237)) (node (lf 22549241872) (lf 1130534364192292972) (lf 22549241872) (lf 22549241872)) (node (lf 17249001657) (lf 7305793448880598712356) (lf 17249001657) (lf 17249001657))) (node (node (lf 48932092846103) (lf 7895891089861657165840) (lf 48932092846103) (lf 48932092846103)) (node (lf 12953526453) (lf 936833944576983060) (lf 12953526453) (lf 12953526453)) (node (lf 189121973370952) (lf 7674584201973245181964) (lf 189121973370952) (lf 189121973370952)) (lf 3391763)))) (node (node (node (node (lf 1204359) (lf 3211559) (lf 1204359) (lf 1204359)) (node (lf 972878684850667668) (lf 1008905282241593360) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 1564827) (lf 1130511268676403222) (lf 1564827) (lf 1564827)) (node (lf 1826971) (lf 9530310670) (lf 1826971) (lf 1826971))) (node (node (lf 84122371432581) (lf 3342691) (lf 84122371432581) (lf 84122371432581)) (node (lf 11208532105) (lf 1008923974879068190) (lf 11208532105) (lf 11208532105)) (node (lf 1663171) (lf 792724804284579878) (lf 1663171) (lf 1663171)) (node (lf 7047274567) (lf 7969786155846221561878) (lf 7047274567) (lf 7047274567))) (node (node (lf 11745222795) (lf 123155503407128) (lf 11745222795) (lf 11745222795)) (node (lf 97318524477583) (lf 698134917183275016) (lf 97318524477583) (lf 97318524477583)) (node (lf 972891882211819716) (lf 1098986071620747332) (lf 972891882211819716) (lf 972891882211819716)) (node (lf 140753462198480) (lf 114362497499206) (lf 140753462198480) (lf 140753462198480))) (node (node (lf 7822122132367603810436) (lf 123157517459510) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 9002839869819446395028) (lf 1130538755796418572) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 16309199059) (lf 114358336749576) (lf 16309199059) (lf 16309199059)) (node (lf 2089087) (lf 9445840948013237714992) (lf 2089087) (lf 2089087)))) (node (node (node (lf 4630618117) (lf 3375413) (lf 4630618117) (lf 4630618117)) (node (lf 157234323775510) (lf 7084360455804573614104) (lf 157234323775510) (lf 157234323775510)) (node (lf 12953559221) (lf 11141341222) (lf 12953559221) (lf 12953559221)) (node (lf 17114587295) (lf 7969786151448175050766) (lf 17114587295) (lf 17114587295))) (node (node (lf 11476787339) (lf 3482023) (lf 11476787339) (lf 11476787339)) (node (lf 7181017131) (lf 7084360467899201519662) (lf 7181017131) (lf 7181017131)) (node (lf 125908377182341) (lf 1130534359494672422) (lf 125908377182341) (lf 125908377182341)) (node (lf 197919140266084) (lf 108862657576996) (lf 197919140266084) (lf 197919140266084))) (node (node (lf 44533509398537) (lf 139648916750462) (lf 44533509398537) (lf 44533509398537)) (node (lf 1369129474381430800) (lf 882790748243132424) (lf 1369129474381430800) (lf 1369129474381430800)) (node (lf 130306155323533) (lf 1130537660177088582) (lf 130306155323533) (lf 130306155323533)) (node (lf 16443662549) (lf 15838576744) (lf 16443662549) (lf 16443662549))) (node (node (lf 87421443301523) (lf 116561655652424) (lf 87421443301523) (lf 87421443301523)) (node (lf 93696104730988573316399126) (lf 891797947900542990) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 1098997070630109332) (lf 882780300735184904) (lf 1098997070630109332) (lf 1098997070630109332)) (lf 17249067233))) (node (node (node (lf 1543577607) (lf 3375425) (lf 1543577607) (lf 1543577607)) (node (lf 1351717) (lf 123156980531246) (lf 1351717) (lf 1351717)) (node (lf 8523341871) (lf 15838961772) (lf 8523341871) (lf 8523341871)) (node (lf 1876163) (lf 135249863294996) (lf 1876163) (lf 1876163))) (node (node (lf 95117487743109) (lf 3359103) (lf 95117487743109) (lf 95117487743109)) (node (lf 59926672416805) (lf 918844287226544180) (lf 59926672416805) (lf 59926672416805)) (node (lf 8486466154191170060422) (lf 138000521297968) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 15906676941) (lf 129753513033766) (lf 15906676941) (lf 15906676941))) (node (node (lf 936845489248256140) (lf 878297596391964716) (lf 936845489248256140) (lf 936845489248256140)) (node (lf 1450129) (lf 1130538755527983112) (lf 1450129) (lf 1450129)) (node (lf 16040845511) (lf 1071975468972752984) (lf 16040845511) (lf 16040845511)) (node (lf 17114783975) (lf 747687705076613156) (lf 17114783975) (lf 17114783975))) (node (node (lf 6715326495144419672198) (lf 15034122435) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 1405154423445291032) (lf 1153006726288506894) (lf 1405154423445291032) (lf 1405154423445291032)) (node (lf 135804250415303) (lf 108861046964236) (lf 135804250415303) (lf 135804250415303)) (lf 3211529))) (node (node (node (lf 11208417415) (lf 3293511) (lf 11208417415) (lf 11208417415)) (node (lf 10846928735012479320070) (lf 954858789117739038) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 96718788228421268288241712) (lf 882795697320525860) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 7852630117) (lf 10067181590) (lf 7852630117) (lf 7852630117))) (node (node (lf 17043571204107) (lf 112161125957648) (lf 17043571204107) (lf 17043571204107)) (node (lf 8707709976289488486540) (lf 1008916280579260480) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 48933166948361) (lf 1071957876786708536) (lf 48933166948361) (lf 48933166948361)) (node (lf 1958063) (lf 108863999754296) (lf 1958063) (lf 1958063))) (node (node (lf 99516071190675) (lf 112161864310830) (lf 99516071190675) (lf 99516071190675)) (node (lf 64325255864357) (lf 1130511268005314572) (lf 64325255864357) (lf 64325255864357)) (node (lf 1712333) (lf 1130538762373087342) (lf 1712333) (lf 1712333)) (node (lf 16443449529) (lf 9002902910864219226148) (lf 16443449529) (lf 16443449529))) (node (node (lf 48932092846089) (lf 123155772473360) (lf 48932092846089) (lf 48932092846089)) (node (lf 1515701) (lf 85222084116500) (lf 1515701) (lf 1515701)) (node (lf 14564384981) (lf 8781388846397831544844) (lf 14564384981) (lf 14564384981)) (lf 3375385))))) (node (node (node (node (node (lf 155653) (lf 3440927) (lf 155653) (lf 155653)) (node (lf 10330573028832560971784) (lf 1008893187613507600) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 1515673) (lf 1130538756333289492) (lf 1515673) (lf 1515673)) (node (lf 15101272277) (lf 6051198666989325418510) (lf 15101272277) (lf 15101272277))) (node (node (lf 40133852274697) (lf 3293521) (lf 40133852274697) (lf 40133852274697)) (node (lf 12282355879) (lf 1008906382692761630) (lf 12282355879) (lf 12282355879)) (node (lf 141300197695665) (lf 1130522264732368932) (lf 141300197695665) (lf 141300197695665)) (node (lf 6778560549) (lf 6789140491931134230550) (lf 6778560549) (lf 6778560549))) (node (node (lf 9961448974183116652550) (lf 123154966536208) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 26941189349391) (lf 1144037463540351040) (lf 26941189349391) (lf 26941189349391)) (node (lf 57730333745161) (lf 1130512371275055172) (lf 57730333745161) (lf 57730333745161)) (node (lf 17114718383) (lf 130854232637496) (lf 17114718383) (lf 17114718383))) (node (node (lf 86321931657349) (lf 123158389964846) (lf 86321931657349) (lf 86321931657349)) (node (lf 93091568025198314593337380) (lf 972862741059141644) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 15101206673) (lf 81372987424776) (lf 15101206673) (lf 15101206673)) (node (lf 135256306548920) (lf 1107975676206317604) (lf 135256306548920) (lf 135256306548920)))) (node (node (node (lf 1597579) (lf 3375405) (lf 1597579) (lf 1597579)) (node (lf 1302683) (lf 7896107262643771342864) (lf 1302683) (lf 1302683)) (node (lf 1400987) (lf 972862741730230294) (lf 1400987) (lf 1400987)) (node (lf 1663131) (lf 140747018862606) (lf 1663131) (lf 1663131))) (node (node (lf 10268844169) (lf 3309929) (lf 10268844169) (lf 10268844169)) (node (lf 11879620745) (lf 1008905284120641580) (lf 11879620745) (lf 11879620745)) (node (lf 11953940559313576148996) (lf 891803996086911014) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 7986798663) (lf 7969876227838769135638) (lf 7986798663) (lf 7986798663))) (node (node (lf 6420178585566483398790) (lf 107214061928494) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 8781505959783715651750) (lf 1130484879457419272) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 1679563) (lf 936857584546742342) (lf 1679563) (lf 1679563)) (node (lf 7986913395) (lf 118761215164496) (lf 7986913395) (lf 7986913395))) (node (node (lf 1237015) (lf 900827140743299136) (lf 1237015) (lf 1237015)) (node (lf 31339772796951) (lf 10403037198) (lf 31339772796951) (lf 31339772796951)) (node (lf 8929188018558074372242) (lf 135249057988616) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 141304358953199) (lf 7674737355146901635140) (lf 141304358953199) (lf 141304358953199)))) (node (node (node (lf 10000343173) (lf 3506487) (lf 10000343173) (lf 10000343173)) (node (lf 999886538786652302) (lf 918844285347495960) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 12684992669) (lf 16845832248) (lf 12684992669) (lf 12684992669)) (node (lf 140752589668560) (lf 6051207677487115059220) (lf 140752589668560) (lf 140752589668560))) (node (node (lf 24740152582149) (lf 3211639) (lf 24740152582149) (lf 24740152582149)) (node (lf 11745452171) (lf 1008911881324724270) (lf 11745452171) (lf 11745452171)) (node (lf 8412670172895966150788) (lf 1153059504457252902) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 7449976939) (lf 130852890460196) (lf 7449976939) (lf 7449976939))) (node (node (lf 79724190736521) (lf 864780749256523806) (lf 79724190736521) (lf 79724190736521)) (node (lf 12953460911) (lf 1130517864806744072) (lf 12953460911) (lf 12953460911)) (node (lf 1062962225558880396) (lf 114359612014672) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 1103514964915290292) (lf 130857722298476) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 118208171548823) (lf 123158725681224) (lf 118208171548823) (lf 118208171548823)) (node (lf 7010591510958326464662) (lf 1130522263255973902) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 48934106488855) (lf 936823496263729160) (lf 48934106488855) (lf 48934106488855)) (lf 3162371))) (node (node (node (lf 4764852231) (lf 3522881) (lf 4764852231) (lf 4764852231)) (node (lf 10773348923200854310916) (lf 123158188490816) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 17114341567) (lf 16846323828) (lf 17114341567) (lf 17114341567)) (node (lf 1990891) (lf 7969732111551181389844) (lf 1990891) (lf 1990891))) (node (node (lf 95118293049477) (lf 109962102112323) (lf 95118293049477) (lf 95118293049477)) (node (lf 90673421238059478307651620) (lf 123159530864692) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 40136939708425) (lf 1098975076504469552) (lf 40136939708425) (lf 40136939708425)) (node (lf 69826438324271) (lf 101166881374256) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 1234013787166769171) (lf 112161730093100) (lf 1234013787166769171) (lf 1234013787166769171)) (node (lf 12282405043) (lf 10403020812) (lf 12282405043) (lf 12282405043)) (node (lf 1071971074081079438) (lf 138004547862632) (lf 1071971074081079438) (lf 1071971074081079438)) (node (lf 16577650871) (lf 9445525689442251440164) (lf 16577650871) (lf 16577650871))) (node (node (lf 7896026205551422750854) (lf 139653010145347) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 12416639157) (lf 747682760227078164) (lf 12416639157) (lf 12416639157)) (node (lf 8191327264458147414166) (lf 134149814779916) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 3195149)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3178789) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 101715094462601) (lf 1008900884195016720) (lf 101715094462601) (lf 101715094462601)) (node (lf 1564861) (lf 1130493676490096662) (lf 1564861) (lf 1564861)) (node (lf 15101272265) (lf 91268994875406) (lf 15101272265) (lf 15101272265))) (node (node (lf 9740205143287027277830) (lf 3539287) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 15503646887) (lf 7896107270340352737310) (lf 15503646887) (lf 15503646887)) (node (lf 1153027620231151792) (lf 1130533259848810532) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 16443547845) (lf 738672809240461334) (lf 16443547845) (lf 16443547845))) (node (node (lf 87420906365063) (lf 774708756306296856) (lf 87420906365063) (lf 87420906365063)) (node (lf 25841409253391) (lf 1144037464077221960) (lf 25841409253391) (lf 25841409253391)) (node (lf 119311039013063) (lf 1130522266879852612) (lf 119311039013063) (lf 119311039013063)) (node (lf 17248936145) (lf 108864805060676) (lf 17248936145) (lf 17248936145))) (node (node (lf 117108257235077) (lf 116560313475124) (lf 117108257235077) (lf 117108257235077)) (node (lf 101716973625493) (lf 1062934733606715404) (lf 101716973625493) (lf 101716973625493)) (node (lf 15101206733) (lf 7674521149379438624776) (lf 15101206733) (lf 15101206733)) (node (lf 2056435) (lf 7674674293757002055728) (lf 2056435) (lf 2056435)))) (node (node (node (lf 1089541) (lf 3408175) (lf 1089541) (lf 1089541)) (node (lf 86321998758028) (lf 1008923973939544080) (lf 86321998758028) (lf 86321998758028)) (node (lf 1548349) (lf 1130533258909286422) (lf 1548349) (lf 1548349)) (node (lf 17114603743) (lf 7305649321597894688782) (lf 17114603743) (lf 17114603743))) (node (node (lf 7379382255801213173892) (lf 3244397) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 101166882275492) (lf 1008916279237083180) (lf 101166882275492) (lf 101166882275492)) (node (lf 112713432342661) (lf 972868789379727398) (lf 112713432342661) (lf 112713432342661)) (node (lf 16040911047) (lf 9445669796933746163734) (lf 16040911047) (lf 16040911047))) (node (node (lf 44531361898509) (lf 13691543708) (lf 44531361898509) (lf 44531361898509)) (node (lf 8781505959233624260750) (lf 738675560167014408) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1663115) (lf 108862053875782) (lf 1663115) (lf 1663115)) (node (lf 16577880275) (lf 134154378182736) (lf 16577880275) (lf 16577880275))) (node (node (lf 47830836387863) (lf 123158187737123) (lf 47830836387863) (lf 47830836387863)) (node (lf 30239992635415) (lf 747682759824424974) (lf 30239992635415) (lf 30239992635415)) (node (lf 134704470319253) (lf 7305703361494888349704) (lf 134704470319253) (lf 134704470319253)) (node (lf 9445881521099197104318) (lf 7969930296323065118788) (lf 9445881521099197104318) (lf 9445881521099197104318)))) (node (node (node (lf 11074117765) (lf 3359035) (lf 11074117765) (lf 11074117765)) (node (lf 1335331) (lf 1008923974476415000) (lf 1335331) (lf 1335331)) (node (lf 4362592303) (lf 16845946950) (lf 4362592303) (lf 4362592303)) (node (lf 942181) (lf 101165002326036) (lf 942181) (lf 942181))) (node (node (lf 86321394720907) (lf 3449251) (lf 86321394720907) (lf 86321394720907)) (node (lf 1417261) (lf 123159530815534) (lf 1417261) (lf 1417261)) (node (lf 98531217821732469624815622) (lf 891809493645049904) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1941613) (lf 96768163708966) (lf 1941613) (lf 1941613))) (node (node (lf 114908697059465) (lf 116559172583454) (lf 114908697059465) (lf 114908697059465)) (node (lf 12953460909) (lf 137997836943368) (lf 12953460909) (lf 12953460909)) (node (lf 14966988999) (lf 1071971070926241872) (lf 14966988999) (lf 14966988999)) (node (lf 69826975162455) (lf 135255903092846) (lf 69826975162455) (lf 69826975162455))) (node (node (lf 100615985488019) (lf 15034056739) (lf 100615985488019) (lf 100615985488019)) (node (lf 9076653869361651826838) (lf 1130533258372415502) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1540279456911376406) (lf 82472767504396) (lf 1540279456911376406) (lf 1540279456911376406)) (lf 3293443))) (node (node (node (lf 9597689991) (lf 3227973) (lf 9597689991) (lf 9597689991)) (node (lf 15369347237) (lf 15034056860) (lf 15369347237) (lf 15369347237)) (node (lf 12819226783) (lf 17181925504) (lf 12819226783) (lf 12819226783)) (node (lf 1990819) (lf 90170020102166) (lf 1990819) (lf 1990819))) (node (node (lf 6346382602072256233604) (lf 734173610343907344) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 97318390243469) (lf 954873084379725878) (lf 97318390243469) (lf 97318390243469)) (node (lf 57730333745223) (lf 882806692436803640) (lf 57730333745223) (lf 57730333745223)) (node (lf 17114718443) (lf 118759067680816) (lf 17114718443) (lf 17114718443))) (node (node (lf 14161207443) (lf 123158389948460) (lf 14161207443) (lf 14161207443)) (node (lf 16308953267) (lf 747682759690207244) (lf 16308953267) (lf 16308953267)) (node (lf 1712209) (lf 138005084799080) (lf 1712209) (lf 1712209)) (node (lf 16577896665) (lf 828752498369429540) (lf 16577896665) (lf 16577896665))) (node (node (lf 48929945346069) (lf 6715299469142098378768) (lf 48929945346069) (lf 48929945346069)) (node (lf 12416639129) (lf 882790749048438804) (lf 12416639129) (lf 12416639129)) (node (lf 9076798001593970114710) (lf 6789140486433576091660) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3375377)))) (node (node (node (node (lf 1335429) (lf 3309861) (lf 1335429) (lf 1335429)) (node (lf 119309428007049) (lf 7895990169053459496976) (lf 119309428007049) (lf 119309428007049)) (node (lf 2056381) (lf 1130500273559961622) (lf 2056381) (lf 2056381)) (node (lf 1827027) (lf 108861181181966) (lf 1827027) (lf 1827027))) (node (node (lf 10268778631) (lf 3162467) (lf 10268778631) (lf 10268778631)) (node (lf 8486322024707295297670) (lf 963886879093735454) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 581699) (lf 1130537657895387172) (lf 581699) (lf 581699)) (node (lf 1892455) (lf 7305658333195195957270) (lf 1892455) (lf 1892455))) (node (node (lf 11745239183) (lf 112161126023192) (lf 11745239183) (lf 11745239183)) (node (lf 91276186993368266130636814) (lf 123159665344598) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 114912455598217) (lf 1130533261996294212) (lf 114912455598217) (lf 114912455598217)) (node (lf 17248919729) (lf 129755526299716) (lf 17248919729) (lf 17248919729))) (node (node (lf 117110136348821) (lf 1144013272338382900) (lf 117110136348821) (lf 117110136348821)) (node (lf 6936804533563976614036) (lf 1098963530625744908) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 14027399313) (lf 101164197019656) (lf 14027399313) (lf 14027399313)) (node (lf 958573) (lf 936845486496284720) (lf 958573) (lf 958573)))) (node (node (node (lf 4630585349) (lf 3211569) (lf 4630585349) (lf 4630585349)) (node (lf 1302559) (lf 1008893188150378520) (lf 1302559) (lf 1302559)) (node (lf 4094074925) (lf 1130538756467507222) (lf 4094074925) (lf 4094074925)) (node (lf 14967038111) (lf 9076536752677232869390) (lf 14967038111) (lf 14967038111))) (node (node (lf 9597722763) (lf 3285391) (lf 9597722763) (lf 9597722763)) (node (lf 101166882259080) (lf 123159530799148) (lf 101166882259080) (lf 101166882259080)) (node (lf 125908377247941) (lf 1062940781927301158) (lf 125908377247941) (lf 125908377247941)) (node (lf 15503777959) (lf 96768029491236) (lf 15503777959) (lf 15503777959))) (node (node (lf 26939175837705) (lf 15033720988) (lf 26939175837705) (lf 26939175837705)) (node (lf 35737416622097) (lf 1130500272620437512) (lf 35737416622097) (lf 35737416622097)) (node (lf 112713566560397) (lf 1071965573368102982) (lf 112713566560397) (lf 112713566560397)) (node (lf 2007157) (lf 129756868477016) (lf 2007157) (lf 2007157))) (node (node (lf 47830836371475) (lf 1144019869408149568) (lf 47830836371475) (lf 47830836371475)) (node (lf 93694038668630720082395158) (lf 1130504671069667342) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 134704470204565) (lf 7305793433487435923464) (lf 134704470204565) (lf 134704470204565)) (node (lf 2105599) (lf 936857581124190278) (lf 2105599) (lf 2105599)))) (node (node (node (lf 13221798021) (lf 3506491) (lf 13221798021) (lf 13221798021)) (node (lf 1368227) (lf 112161730035756) (lf 1368227) (lf 1368227)) (node (lf 4228309023) (lf 16846094424) (lf 4228309023) (lf 4228309023)) (node (lf 106994141370981130044981282) (lf 9932963860) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 112710479093899) (lf 3391869) (lf 112710479093899) (lf 112710479093899)) (node (lf 24741897609229) (lf 7896026217641687826484) (lf 24741897609229) (lf 24741897609229)) (node (lf 127007083520135) (lf 972874286937866288) (lf 127007083520135) (lf 127007083520135)) (node (lf 15906726093) (lf 114360350015526) (lf 15906726093) (lf 15906726093))) (node (node (lf 114910844559497) (lf 1144003926154002462) (lf 114910844559497) (lf 114910844559497)) (node (lf 11879686289) (lf 1130534357481406472) (lf 11879686289) (lf 11879686289)) (node (lf 16040730767) (lf 118757658525784) (lf 16040730767) (lf 16040730767)) (node (lf 17114783987) (lf 7231871364596804927524) (lf 17114783987) (lf 17114783987))) (node (node (lf 118208171532423) (lf 139651668271230) (lf 118208171532423) (lf 118208171532423)) (node (lf 31339772813337) (lf 1130537656418992142) (lf 31339772813337) (lf 31339772813337)) (node (lf 119311441748119) (lf 96766418878476) (lf 119311441748119) (lf 119311441748119)) (lf 3449251))) (node (node (node (lf 10134610055) (lf 3211591) (lf 10134610055) (lf 10134610055)) (node (lf 125906229502117) (lf 7379472335485979164702) (lf 125906229502117) (lf 125906229502117)) (node (lf 1581121) (lf 1130500274499485732) (lf 1581121) (lf 1581121)) (node (lf 7852597349) (lf 108861718052886) (lf 7852597349) (lf 7852597349))) (node (node (lf 7527046286980775231620) (lf 810737552788455440) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 6936768500368374268044) (lf 1008923976489680950) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 57729796874309) (lf 1130522266074546232) (lf 57729796874309) (lf 57729796874309)) (node (lf 16040911023) (lf 135251742343216) (lf 16040911023) (lf 16040911023))) (node (node (lf 29138736029701) (lf 864786796906020910) (lf 29138736029701) (lf 29138736029701)) (node (lf 31339638579221) (lf 828747552983023628) (lf 31339638579221) (lf 31339638579221)) (node (lf 184723389874192) (lf 1099008061853302892) (lf 184723389874192) (lf 184723389874192)) (node (lf 16577667257) (lf 7969876235535350530084) (lf 16577667257) (lf 16577667257))) (node (node (lf 31337759285257) (lf 1008889889078575120) (lf 31337759285257) (lf 31337759285257)) (node (lf 106115288703129) (lf 1130517865612050452) (lf 106115288703129) (lf 106115288703129)) (node (lf 1549287205854838808) (lf 7969732107153134878732) (lf 1549287205854838808) (lf 1549287205854838808)) (lf 3277077)))) (node (node (node (node (lf 1335431) (lf 3227943) (lf 1335431) (lf 1335431)) (node (lf 7969822186296669536392) (lf 1008906381753237520) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 2056383) (lf 891797948437413910) (lf 2056383) (lf 2056383)) (node (lf 1728715) (lf 129751902421006) (lf 1728715) (lf 1728715))) (node (node (lf 9731907717) (lf 3178857) (lf 9731907717) (lf 9731907717)) (node (lf 12416589991) (lf 1144037461258649630) (lf 12416589991) (lf 12416589991)) (node (lf 1728707) (lf 1130500274633703462) (lf 1728707) (lf 1728707)) (node (lf 7047274535) (lf 792716004769005590) (lf 7047274535) (lf 7047274535))) (node (node (lf 96217938911367) (lf 123158389784600) (lf 96217938911367) (lf 96217938911367)) (node (lf 131403519221927) (lf 1130480481410842632) (lf 131403519221927) (lf 131403519221927)) (node (lf 936859236700815496) (lf 1130537660042870852) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 140753462198448) (lf 118760544075846) (lf 140753462198448) (lf 140753462198448))) (node (node (lf 7822230220957885309074) (lf 123157516673078) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 9002857884217955877012) (lf 698139315632504846) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 14295916691) (lf 118756383326216) (lf 14295916691) (lf 14295916691)) (node (lf 70927023792239) (lf 7305793459875714990136) (lf 70927023792239) (lf 70927023792239)))) (node (node (node (lf 2483200005) (lf 3391797) (lf 2483200005) (lf 2483200005)) (node (lf 157234323775502) (lf 7379508360984463310872) (lf 157234323775502) (lf 157234323775502)) (node (lf 12953559213) (lf 16845684774) (lf 12953559213) (lf 12953559213)) (node (lf 123710025179345) (lf 7674674275065304383502) (lf 123710025179345) (lf 123710025179345))) (node (node (lf 13624270987) (lf 3195253) (lf 13624270987) (lf 13624270987)) (node (lf 7181033515) (lf 1008905284254859310) (lf 7181033515) (lf 7181033515)) (node (lf 8412670172896167502018) (lf 1098969578946330662) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1621353597059760200) (lf 114360215797796) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 10035244958226898321416) (lf 774708756708950046) (lf 10035244958226898321416) (lf 10035244958226898321416)) (node (lf 1369129474381414416) (lf 1130511267736879112) (lf 1369129474381414416) (lf 1369129474381414416)) (node (lf 130305886822541) (lf 1130538759688732742) (lf 130305886822541) (lf 130305886822541)) (node (lf 16443662517) (lf 15972810856) (lf 16443662517) (lf 16443662517))) (node (node (lf 100615582834835) (lf 116561654906947) (lf 100615582834835) (lf 100615582834835)) (node (lf 101717107859607) (lf 1130512367651176462) (lf 101717107859607) (lf 101717107859607)) (node (lf 1098995421161226388) (lf 7674737322161552801800) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 17249067201))) (node (node (node (lf 2617319431) (lf 3408193) (lf 2617319431) (lf 2617319431)) (node (lf 29140078338053) (lf 900818891990171700) (lf 29140078338053) (lf 29140078338053)) (node (lf 8523341855) (lf 16846258284) (lf 8523341855) (lf 8523341855)) (node (lf 1876131) (lf 140747421515796) (lf 1876131) (lf 1876131))) (node (node (lf 112709673787525) (lf 3383707) (lf 112709673787525) (lf 112709673787525)) (node (lf 59926672416781) (lf 7896107282434980642868) (lf 59926672416781) (lf 59926672416781)) (node (lf 1646665) (lf 1062946279485440048) (lf 1646665) (lf 1646665)) (node (lf 15906676909) (lf 130853024677926) (lf 15906676909) (lf 15906676909))) (node (node (lf 936845489248256136) (lf 810742501865848876) (lf 936845489248256136) (lf 936845489248256136)) (node (lf 1466419) (lf 698136016963354636) (lf 1466419) (lf 1466419)) (node (lf 14966907023) (lf 1130534362850115672) (lf 14966907023) (lf 14966907023)) (node (lf 17114783959) (lf 7231916400593078714404) (lf 17114783959) (lf 17114783959))) (node (node (lf 7895918115861830975622) (lf 123159664943190) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 1405158271937331224) (lf 1130485979774369812) (lf 1405158271937331224) (lf 1405158271937331224)) (node (lf 119311441649815) (lf 114358605185036) (lf 119311441649815) (lf 119311441649815)) (lf 3227913))) (node (node (node (lf 13355901063) (lf 3342663) (lf 13355901063) (lf 13355901063)) (node (lf 10847144912193109418018) (lf 1008901984646184990) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 11806492703664705601592) (lf 1130511269615927332) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 7315693637) (lf 135249997512726) (lf 7315693637) (lf 7315693637))) (node (node (lf 25839664226315) (lf 112163273441296) (lf 25839664226315) (lf 25839664226315)) (node (lf 8707709974640019669132) (lf 9371846814931498893376) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 57729259970569) (lf 1130534360702631992) (lf 57729259970569) (lf 57729259970569)) (node (lf 17114718443) (lf 114361557975096) (lf 17114718443) (lf 17114718443))) (node (node (lf 117108257235091) (lf 116559910821934) (lf 117108257235091) (lf 117108257235091)) (node (lf 64325255864341) (lf 891797947766325260) (lf 64325255864341) (lf 64325255864341)) (node (lf 14027432081) (lf 1130538762775740532) (lf 14027432081) (lf 14027432081)) (node (lf 17248755897) (lf 972867686445547556) (lf 17248755897) (lf 17248755897))) (node (node (lf 10330428896601853558792) (lf 6346391609265000529936) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 12416622745) (lf 1130533258775068692) (lf 12416622745) (lf 12416622745)) (node (lf 119311441764505) (lf 9002749775282748817420) (lf 119311441764505) (lf 119311441764505)) (lf 3424537))))) (node (node (node (node (node (lf 90119) (lf 3473695) (lf 90119) (lf 90119)) (node (lf 84122774184073) (lf 6420241635954756255760) (lf 84122774184073) (lf 84122774184073)) (node (lf 499763) (lf 10403102742) (lf 499763) (lf 499763)) (node (lf 14564368585) (lf 82472901722126) (lf 14564368585) (lf 14564368585))) (node (node (lf 9739988966106397196292) (lf 3359063) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 11745419399) (lf 9371765731446508404766) (lf 11745419399) (lf 11745419399)) (node (lf 869299194305118384) (lf 90170356203556) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 16443613413) (lf 7231862349700968775702) (lf 16443613413) (lf 16443613413))) (node (node (lf 9961448981879765196806) (lf 123158389719056) (lf 9961448981879765196806) (lf 9961448981879765196806)) (node (lf 26941189316623) (lf 123158994157640) (lf 26941189316623) (lf 26941189316623)) (node (lf 114912455614661) (lf 936856485035114564) (lf 114912455614661) (lf 114912455614661)) (node (lf 17248936173) (lf 134152767569976) (lf 17248936173) (lf 17248936173))) (node (node (lf 99516339658901) (lf 864790095440904244) (lf 99516339658901) (lf 99516339658901)) (node (lf 93091568025198314593337364) (lf 1130522263121756172) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1712273) (lf 82472499068936) (lf 1712273) (lf 1712273)) (node (lf 140753998905528) (lf 6789194543922755797030) (lf 140753998905528) (lf 140753998905528)))) (node (node (node (lf 1335443) (lf 3391789) (lf 1335443) (lf 1335443)) (node (lf 1269907) (lf 1008916277358034960) (lf 1269907) (lf 1269907)) (node (lf 2056363) (lf 1130522263792844822) (lf 2056363) (lf 2056363)) (node (lf 1126021966727823514) (lf 6125057700878335901710) (lf 1126021966727823514) (lf 1126021966727823514))) (node (node (lf 110511187435657) (lf 3342697) (lf 110511187435657) (lf 110511187435657)) (node (lf 12416491657) (lf 1008906383632285740) (lf 12416491657) (lf 12416491657)) (node (lf 1459221259480481796) (lf 1130512369261789222) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 7986798631) (lf 9445615753738217619478) (lf 7986798631) (lf 7986798631))) (node (node (lf 1187857) (lf 98966986522676) (lf 1187857) (lf 1187857)) (node (lf 8781442908838841073806) (lf 1130485978969063432) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 15772262603) (lf 1130517868967493702) (lf 15772262603) (lf 15772262603)) (node (lf 16577896691) (lf 13959495760) (lf 16577896691) (lf 16577896691))) (node (node (lf 17044108140563) (lf 112163072270400) (lf 17044108140563) (lf 17044108140563)) (node (lf 31339772698647) (lf 16845488142) (lf 31339772698647) (lf 31339772698647)) (node (lf 119311307530437) (lf 140746616209416) (lf 119311307530437) (lf 119311307530437)) (node (lf 9445881521099734106334) (lf 7969885260326791331908) (lf 9445881521099734106334) (lf 9445881521099734106334)))) (node (node (node (lf 11074084997) (lf 3178809) (lf 11074084997) (lf 11074084997)) (node (lf 999903581552459926) (lf 1008916277894905880) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 864795044384964764) (lf 13154607172) (lf 864795044384964764) (lf 864795044384964764)) (node (lf 140752589619408) (lf 90169885884436) (lf 140752589619408) (lf 140752589619408))) (node (node (lf 9887652990688889487364) (lf 3228023) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 15772016811) (lf 7896107279136445759534) (lf 15772016811) (lf 15772016811)) (node (lf 1630279) (lf 1130504673351368752) (lf 1630279) (lf 1630279)) (node (lf 16040960235) (lf 134151425392676) (lf 16040960235) (lf 16040960235))) (node (node (lf 97316511015053) (lf 900809546275553310) (lf 97316511015053) (lf 97316511015053)) (node (lf 1450159) (lf 972862740790706184) (lf 1450159) (lf 1450159)) (node (lf 1062963875027648652) (lf 138002668781648) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 2023543) (lf 134156257230956) (lf 2023543) (lf 2023543))) (node (node (lf 100615582834823) (lf 1144024267454660680) (lf 100615582834823) (lf 100615582834823)) (node (lf 9076653869361651925158) (lf 85221681463310) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 65426915254295) (lf 972852293282758664) (lf 65426915254295) (lf 65426915254295)) (lf 3187075))) (node (node (node (lf 2617434119) (lf 3547567) (lf 2617434119) (lf 2617434119)) (node (lf 10773348927598900822020) (lf 112163609083976) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 12819292335) (lf 16510050422) (lf 12819292335) (lf 12819292335)) (node (lf 1925315) (lf 738671709728833556) (lf 1925315) (lf 1925315))) (node (node (lf 112710479093893) (lf 734170311808974864) (lf 112710479093893) (lf 112710479093893)) (node (lf 90673421238059478307651596) (lf 1008923976355463220) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 48933703852103) (lf 1130537658700693552) (lf 48933703852103) (lf 48933703852103)) (node (lf 69826438291503) (lf 107763951239216) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 10134659219) (lf 112163273670700) (lf 10134659219) (lf 10134659219)) (node (lf 12148170899) (lf 16845471756) (lf 12148170899) (lf 12148170899)) (node (lf 1071978771065159822) (lf 130852286480488) (lf 1071978771065159822) (lf 1071978771065159822)) (node (lf 140204310192311) (lf 7231952429390097743908) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 1253401) (lf 139653010710654) (lf 1253401) (lf 1253401)) (node (lf 12953526455) (lf 1130494775867523092) (lf 12953526455) (lf 12953526455)) (node (lf 9076798002144061571222) (lf 135249326424076) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 3244301)))) (node (node (node (node (lf 1106053) (lf 3195173) (lf 1106053) (lf 1106053)) (node (lf 119307280507017) (lf 6715398548333900709904) (lf 119307280507017) (lf 119307280507017)) (node (lf 1548467) (lf 747682760361295894) (lf 1548467) (lf 1548467)) (node (lf 15101272217) (lf 96766553096206) (lf 15101272217) (lf 15101272217))) (node (node (lf 9740205143287027277828) (lf 3277145) (lf 9740205143287027277828) (lf 9740205143287027277828)) (node (lf 15503515783) (lf 1008916278297559070) (lf 15503515783) (lf 15503515783)) (node (lf 1153027620231119024) (lf 1071946881670430756) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 16443547813) (lf 8781388851895389683734) (lf 16443547813) (lf 16443547813))) (node (node (lf 9731956871) (lf 864780748853870616) (lf 9731956871) (lf 9731956871)) (node (lf 61026049810471) (lf 15034122444) (lf 61026049810471) (lf 61026049810471)) (node (lf 114912455614601) (lf 107762542248004) (lf 114912455614601) (lf 114912455614601)) (node (lf 17248936113) (lf 114362363281476) (lf 17248936113) (lf 17248936113))) (node (node (lf 117110136316053) (lf 123157383241780) (lf 117110136316053) (lf 117110136316053)) (node (lf 134702591025317) (lf 1130533258238197772) (lf 134702591025317) (lf 134702591025317)) (node (lf 123709085556881) (lf 9445408580458776805384) (lf 123709085556881) (lf 123709085556881)) (node (lf 2056427) (lf 7969822198936891752496) (lf 2056427) (lf 2056427)))) (node (node (node (lf 872488965) (lf 3457327) (lf 872488965) (lf 872488965)) (node (lf 103364630364308) (lf 1144037460319125520) (lf 103364630364308) (lf 103364630364308)) (node (lf 4362575925) (lf 1071941933532561430) (lf 4362575925) (lf 4362575925)) (node (lf 15101321375) (lf 7969732108252646506510) (lf 15101321375) (lf 15101321375))) (node (node (lf 1138699) (lf 3162479) (lf 1138699) (lf 1138699)) (node (lf 96768164659336) (lf 9371846803936382615596) (lf 96768164659336) (lf 96768164659336)) (node (lf 125908377215173) (lf 1130522264866586662) (lf 125908377215173) (lf 125908377215173)) (node (lf 16040911015) (lf 972859989864153110) (lf 16040911015) (lf 16040911015))) (node (node (lf 26939175854089) (lf 13691805852) (lf 26939175854089) (lf 26939175854089)) (node (lf 1450033) (lf 1130493675550572552) (lf 1450033) (lf 1450033)) (node (lf 114912724082885) (lf 138001997692998) (lf 114912724082885) (lf 114912724082885)) (node (lf 16577880243) (lf 135253889826896) (lf 16577880243) (lf 16577880243))) (node (node (lf 47830433718279) (lf 123158188548160) (lf 47830433718279) (lf 47830433718279)) (node (lf 65424633258023) (lf 1130494775464869902) (lf 65424633258023) (lf 65424633258023)) (node (lf 134704738771141) (lf 792708308187611144) (lf 134704738771141) (lf 134704738771141)) (node (lf 9408965512754617893054) (lf 936856481612562500) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 13221601413) (lf 3391803) (lf 13221601413) (lf 13221601413)) (node (lf 303139) (lf 1144037460855996440) (lf 303139) (lf 303139)) (node (lf 4362592287) (lf 13959913552) (lf 4362592287) (lf 4362592287)) (node (lf 876647) (lf 107762072190996) (lf 876647) (lf 876647))) (node (node (lf 95117487743115) (lf 3187075) (lf 95117487743115) (lf 95117487743115)) (node (lf 26941055131685) (lf 1008923975952810030) (lf 26941055131685) (lf 26941055131685)) (node (lf 14430052551) (lf 1130512369932877872) (lf 14430052551) (lf 14430052551)) (node (lf 7315742765) (lf 101166210285606) (lf 7315742765) (lf 7315742765))) (node (node (lf 97316510998665) (lf 123156242350110) (lf 97316510998665) (lf 97316510998665)) (node (lf 11879686289) (lf 1062934733338279944) (lf 11879686289) (lf 11879686289)) (node (lf 16040730823) (lf 1130534362313244752) (lf 16040730823) (lf 16040730823)) (node (lf 69826975031351) (lf 135256305746036) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 118208171532435) (lf 15034056867) (lf 118208171532435) (lf 118208171532435)) (node (lf 9076653868811560468630) (lf 1071941932995690510) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1540295949653041174) (lf 7969669056758351577100) (lf 1540295949653041174) (lf 1540295949653041174)) (lf 3318163))) (node (node (node (lf 10134560903) (lf 3293509) (lf 10134560903) (lf 10134560903)) (node (lf 12148056197) (lf 15034122396) (lf 12148056197) (lf 12148056197)) (node (lf 17114325167) (lf 747687708499165220) (lf 17114325167) (lf 17114325167)) (node (lf 8929278100447367282850) (lf 96767089967126) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 7526974222789667537028) (lf 774708755769425936) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 130304007577765) (lf 1008916279908171830) (lf 130304007577765) (lf 130304007577765)) (node (lf 48933166964745) (lf 1130511270958104632) (lf 48933166964745) (lf 48933166964745)) (node (lf 1958123) (lf 11812012080) (lf 1958123) (lf 1958123))) (node (node (lf 7748434236364146507923) (lf 1144008874291871788) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 8929043885775664726162) (lf 1130494775330652172) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 22549241928) (lf 135250333057128) (lf 22549241928) (lf 22549241928)) (node (lf 16577896633) (lf 8781478931584518651940) (lf 16577896633) (lf 16577896633))) (node (node (lf 31337759301641) (lf 7379382255796850196496) (lf 31337759301641) (lf 31337759301641)) (node (lf 1515703) (lf 891797948303196180) (lf 1515703) (lf 1515703)) (node (lf 1777753) (lf 7231862344203410636812) (lf 1777753) (lf 1777753)) (lf 3408145)))) (node (node (node (node (lf 1597573) (lf 3326245) (lf 1597573) (lf 1597573)) (node (lf 828746454143238280) (lf 1008901983706660880) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 1564851) (lf 1130504671606538262) (lf 1564851) (lf 1564851)) (node (lf 1827019) (lf 114358739402766) (lf 1827019) (lf 1827019))) (node (node (lf 110511187370119) (lf 3195235) (lf 110511187370119) (lf 110511187370119)) (node (lf 11879637157) (lf 123159530684446) (lf 11879637157) (lf 11879637157)) (node (lf 1614019) (lf 1130538757407031332) (lf 1614019) (lf 1614019)) (node (lf 7449944167) (lf 6789194535126662774806) (lf 7449944167) (lf 7449944167))) (node (node (lf 96217938911371) (lf 116559172534296) (lf 96217938911371) (lf 96217938911371)) (node (lf 91277957943850287122169894) (lf 139653010849918) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 119310502109321) (lf 1071964473856475204) (lf 119310502109321) (lf 119310502109321)) (node (lf 15906513073) (lf 135253084520516) (lf 15906513073) (lf 15906513073))) (node (node (lf 117110136283269) (lf 864791194952532022) (lf 117110136283269) (lf 117110136283269)) (node (lf 9002857885867424759972) (lf 1130537656284774412) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 15101206673) (lf 107761266884616) (lf 15101206673) (lf 15101206673)) (node (lf 7852630077) (lf 8781623053369664536624) (lf 7852630077) (lf 7852630077)))) (node (node (node (lf 1409392645) (lf 3244337) (lf 1409392645) (lf 1409392645)) (node (lf 1288063580368977934) (lf 1008900884731887640) (lf 1288063580368977934) (lf 1288063580368977934)) (node (lf 499765) (lf 11007123492) (lf 499765) (lf 499765)) (node (lf 2089183) (lf 7969741115451901263886) (lf 2089183) (lf 2089183))) (node (node (lf 11476770955) (lf 3309935) (lf 11476770955) (lf 11476770955)) (node (lf 3154485291) (lf 1008923975818592300) (lf 3154485291) (lf 3154485291)) (node (lf 117111747289221) (lf 1130533259983028262) (lf 117111747289221) (lf 117111747289221)) (node (lf 1108016365720617126) (lf 101166076067876) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 44531361882121) (lf 15033663555) (lf 44531361882121) (lf 44531361882121)) (node (lf 35737416605713) (lf 828747552714588168) (lf 35737416605713) (lf 35737416605713)) (node (lf 130306155323589) (lf 1130534361642156102) (lf 130306155323589) (lf 130306155323589)) (node (lf 7852679221) (lf 135254426697816) (lf 7852679221) (lf 7852679221))) (node (node (lf 47832447049751) (lf 112163609141320) (lf 47832447049751) (lf 47832447049751)) (node (lf 93696104730989123407855654) (lf 882790748645785614) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1098997070630109380) (lf 7674728314962298044424) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 17249067233) (lf 972886378143219782) (lf 17249067233) (lf 17249067233)))) (node (node (node (lf 1105927) (lf 3522875) (lf 1105927) (lf 1105927)) (node (lf 1400995) (lf 116559776546860) (lf 1400995) (lf 1400995)) (node (lf 8523341879) (lf 1269864) (lf 8523341879) (lf 8523341879)) (node (lf 1892581) (lf 129752305074196) (lf 1892581) (lf 1892581))) (node (node (lf 112711552835723) (lf 3416479) (lf 112711552835723) (lf 112711552835723)) (node (lf 59926403964965) (lf 1008906384169156660) (lf 59926403964965) (lf 59926403964965)) (node (lf 15503909063) (lf 1130522265537675312) (lf 15503909063) (lf 15503909063)) (node (lf 15906726061) (lf 118758396592166) (lf 15906726061) (lf 15906726061))) (node (node (lf 792713258540826760) (lf 783720904101576748) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 12953460881) (lf 1130537656016338952) (lf 12953460881) (lf 12953460881)) (node (lf 16040681671) (lf 138003205652568) (lf 16040681671) (lf 16040681671)) (node (lf 16577880279) (lf 7305658340891777351716) (lf 16577880279) (lf 16577880279))) (node (node (lf 118209782210711) (lf 15034122403) (lf 118209782210711) (lf 118209782210711)) (node (lf 35737953558553) (lf 1107970730014720014) (lf 35737953558553) (lf 35737953558553)) (node (lf 122610110881991) (lf 101164465455116) (lf 122610110881991) (lf 122610110881991)) (lf 3547567))) (node (node (node (lf 11208351879) (lf 3227975) (lf 11208351879) (lf 11208351879)) (node (lf 8412526040113556504708) (lf 954857689606094878) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 70922862534705) (lf 828752501791981604) (lf 70922862534705) (lf 70922862534705)) (node (lf 7047258181) (lf 114359276273686) (lf 7047258181) (lf 7047258181))) (node (node (lf 7527046286980976582788) (lf 819734301515366416) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 8707709976289488486564) (lf 1144037462869262390) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 44535120437257) (lf 138001058168888) (lf 44535120437257) (lf 44535120437257)) (node (lf 2089199) (lf 140749300564016) (lf 2089199) (lf 2089199))) (node (node (lf 10182836929063844724740) (lf 900815593925050414) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 64324987412517) (lf 1130504670935449612) (lf 64324987412517) (lf 64324987412517)) (node (lf 14027432137) (lf 1130537662727225452) (lf 14027432137) (lf 14027432137)) (node (lf 17248985305) (lf 7969885242734605287460) (lf 17248985305) (lf 17248985305))) (node (node (lf 48929945329673) (lf 774704907478728720) (lf 48929945329673) (lf 48929945329673)) (node (lf 12953526453) (lf 972862741596012564) (lf 12953526453) (lf 12953526453)) (node (lf 189121973256216) (lf 738667311682322444) (lf 189121973256216) (lf 189121973256216)) (lf 3162391)))) (node (node (node (node (lf 1597575) (lf 3260711) (lf 1597575) (lf 1597575)) (node (lf 972878684850667656) (lf 7379562399781945344016) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 1466539) (lf 1130512368188047382) (lf 1466539) (lf 1466539)) (node (lf 2056403) (lf 130851414065166) (lf 2056403) (lf 2056403))) (node (node (lf 10268778629) (lf 3211625) (lf 10268778629) (lf 10268778629)) (node (lf 11879637129) (lf 918829993038299180) (lf 11879637129) (lf 11879637129)) (node (lf 1613893) (lf 1130504672680280102) (lf 1613893) (lf 1613893)) (node (lf 7986864231) (lf 7305739397988488773654) (lf 7986864231) (lf 7986864231))) (node (node (lf 10671480967) (lf 89620802142238) (lf 10671480967) (lf 10671480967)) (node (lf 105015105872015) (lf 698136016694919176) (lf 105015105872015) (lf 105015105872015)) (node (lf 972888033719779464) (lf 1107993270875504708) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 130857723101360) (lf 13288407110) (lf 130857723101360) (lf 130857723101360))) (node (node (lf 7822230218758660702340) (lf 123158390030390) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 9002857885867424645268) (lf 1130484879860072462) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 16309215443) (lf 9127657480) (lf 16309215443) (lf 16309215443)) (node (lf 1720445434923499582) (lf 7969930289725995352120) (lf 1720445434923499582) (lf 1720445434923499582)))) (node (node (node (lf 4630683653) (lf 3359031) (lf 4630683653) (lf 4630683653)) (node (lf 1288063580368977934) (lf 1008905282778464280) (lf 1288063580368977934) (lf 1288063580368977934)) (node (lf 12953559197) (lf 11812429872) (lf 12953559197) (lf 12953559197)) (node (lf 1153045214564909264) (lf 7305793436785970806798) (lf 1153045214564909264) (lf 1153045214564909264))) (node (node (lf 7453250302387237781643) (lf 3277173) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 11745468587) (lf 7379517380278345973806) (lf 11745468587) (lf 11745468587)) (node (lf 7822338331541218279556) (lf 1130537658029604902) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1621353597059760200) (lf 118758262374436) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 10035389090457605750796) (lf 783715955963707422) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 11879702701) (lf 891797947497889800) (lf 11879702701) (lf 11879702701)) (node (lf 1062963875027697860) (lf 1153059506604736582) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 16443547861) (lf 16375513192) (lf 16443547861) (lf 16443547861))) (node (node (lf 118207768879251) (lf 963880282359513160) (lf 118207768879251) (lf 118207768879251)) (node (lf 135802102669479) (lf 936833944174329870) (lf 135802102669479) (lf 135802102669479)) (node (lf 1098997070629994644) (lf 7969885227341442498568) (lf 1098997070629994644) (lf 1098997070629994644)) (lf 2105569))) (node (node (node (lf 4764803079) (lf 3440961) (lf 4764803079) (lf 4764803079)) (node (lf 55528894341157) (lf 123157383184436) (lf 55528894341157) (lf 55528894341157)) (node (lf 12953575607) (lf 15973179502) (lf 12953575607) (lf 12953575607)) (node (lf 1925351) (lf 6493992585651732906004) (lf 1925351) (lf 1925351))) (node (node (lf 95118293082253) (lf 3441023) (lf 95118293082253) (lf 95118293082253)) (node (lf 59927477723173) (lf 1008916279773954100) (lf 59927477723173) (lf 59927477723173)) (node (lf 44535120453701) (lf 1130533260654116912) (lf 44535120453701) (lf 44535120453701)) (node (lf 15906480301) (lf 134151559610406) (lf 15906480301) (lf 15906480301))) (node (node (lf 936845489248239752) (lf 864785697394393132) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 3691421747) (lf 698139315498287116) (lf 3691421747) (lf 3691421747)) (node (lf 16040648847) (lf 1130537661385048152) (lf 16040648847) (lf 16040648847)) (node (lf 17114783927) (lf 7305703376888051138596) (lf 17114783927) (lf 17114783927))) (node (node (lf 7896026205551489900690) (lf 123159664312387) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 106115288719541) (lf 16845537300) (lf 106115288719541) (lf 106115288719541)) (node (lf 135804250415255) (lf 118756651761676) (lf 135804250415255) (lf 135804250415255)) (lf 3293449))) (node (node (node (lf 13356032135) (lf 3178833) (lf 13356032135) (lf 13356032135)) (node (lf 10847144907794593103878) (lf 7379508364282998194206) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 11806492703664705601584) (lf 891802896575283236) (lf 11806492703664705601584) (lf 11806492703664705601584)) (node (lf 7315693605) (lf 140747555733526) (lf 7315693605) (lf 7315693605))) (node (node (lf 25840603766799) (lf 116559172468752) (lf 25840603766799) (lf 25840603766799)) (node (lf 8707709976289488437388) (lf 123158994092096) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 57730333810761) (lf 1130537659237564472) (lf 57730333810761) (lf 57730333810761)) (node (lf 16040943791) (lf 118759604551736) (lf 16040943791) (lf 16040943791))) (node (node (lf 99516339626131) (lf 963865988708352046) (lf 99516339626131) (lf 99516339626131)) (node (lf 64325524299813) (lf 1130512367516958732) (lf 64325524299813) (lf 64325524299813)) (node (lf 1712329) (lf 76974940848136) (lf 1712329) (lf 1712329)) (node (lf 140753999134936) (lf 8781623046772594769956) (lf 140753999134936) (lf 140753999134936))) (node (node (lf 10330573011789929414664) (lf 6420178585559972954128) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 12953526425) (lf 1071941933398343700) (lf 12953526425) (lf 12953526425)) (node (lf 15101272279) (lf 9076536751577721241612) (lf 15101272279) (lf 15101272279)) (lf 3490073))))))
set_option maxRecDepth 524288 in
private def p34994 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xe7c207839aa1d718c426785e2a1d306242dd50e78b06403e31586449ca718dc37b87a69c9b11bc80741e383c639340fb8efe83c707d40fd8e5283bf078c00d81dea1cb1d7c82850e39b0a368c1c08d909c8714942b141ed83da394c77f81eb1cf107b60f68e4d03e6390a0f6c1f903da39c2870c1670331164e2c9860d20a9437e01080d51fc120a645d8828817b15a42b080bd0249437634d86bea1b70adc18c50d98d2209da86bc5ab0c4d435605a80eca1a70464015429588d211b414a50d1892e1a4413b817f032a00ac06a84c4a19f119c1e250cd82ce0772865c859114d432634e90c780d6431635f90c38f8e2272132c24f00720b8413250c182ce067a40bc69b0d7e093c1708039102d42fe3e08722a17b06541cc50bb816a049285cc6310c4d42de05a80f09fdb08947f68626a16b0954859c6b3052942c6200848e848f18e4123485791c6102c4338856a15f0ee4466c8df10872334421424988da0922118c223046142b62008486a15702d407750a98452088c07750a78b361cca852c89f117b234445e50a384ae0b04015507980be41e2850c3a90501427e087815ca13b1f643e3c7c710e6132a84dc01d0cdd426635484cb892a132a84bc61b0ac5425624a806b099922fe45a88bea1270954357866ea1230a04847cfd30fb142360369042a117169c83750898112203e407908791a21f6a842c8a1106f232441b50838d7a420613f907f9fa62272442c891110941f64678832a0f7417c43f5079892a132c044907790e6233c3ec50758a0613a45a0507399fe0de4601507180da158a837c4970a2e41b602484c2a0d719bc3c6872d0c4d41a6205885b11ba2132833c44d08f5419621987988947124c2515063892a1322830c80d20bf233c439505d8c4a150282dc24f04c927ce03780ac93db0ab415a8287015927a64f989ed036e27a2394c78d0e514166249867709ea128a82bc5250a81415631586408e531ca4313505386f219e401e8266a08f19dc27c86be908f0f6c40c88cf108d410e15f80bb024941060b3819a81ef18ec23887ac81e703cc00880f69fb311a47ec503f8952150281ec78b0c661d9c3d5502b88aa06ac11d5013889a411a37ec225048d173e2e784918faa20120d1c52b0f1e18dc37e87ad08321b2a0cec19d0026068a247c491081a123a808c053097d3fe62d085510bc914c605c853101e139de3c587550f56185439947fd86823fe23e4c8cd0ff9020e23787ae8013016c02e805f00b2020c09b81350f923c6c70a8e751dd23b4c18d8e770d2a0022803c67904c9002678f800900020a5c8214e7780ae3c7c12a800900020a5414b83c31d763c8c33c869920811f2609b805b00b21f2473b85511c0d394624c902a8f9304dc02f80590f92394470b90131e5539463e480590aa2153c70f47c9826a04dc041805d00b2015c004800120223bac70b8ed50636403479383bd07860a5c34b8efd1d7a19e480386bf1e1e227c3e4880f04ce09941b8837906f60b847288f2d1e52059c02985b5033e1c541058786a023016480885511c35404681e808300ba0164808903f0932015c35a900d077a0f0c2a8905309b6177438c8786a0a7141c8038e12a0a311ac3d4504f8d2e1b02826c7430f09412e1b283c6a093014c0cf5047886611fa424d02d1091223e467889c8f971f2c44785f4a04b088c812504582ce07823d7c78b0f5d212e45a884aa0873aec33c90418d7e227c3e4880f04ca0b8438b8f20a07f15447065011826a04dc02f8059068e404281ec135026e017c02c9010a06f125c81b503b892e094c02a802aa073198432b9037898a15dc26148c1a0661afa457c8cf115d1f3e3e788c0a06b2f445e78626a06740b444f50318d220154260502f912221ba816c8d1101d40ae2ee850d09b540a60288393033d205e45382650fa71f4c40b40bf845202fa813c8b5111d409631384150465408e29285790a8140862a8854f0651407e3c582950d5e1acc3d7501d84aa0a5280dc16703b540660918328a02f1114117501583260604015418d82fa063401550138aaa157c78d50119dd6383c2a88ee8849318e411281230491403e3c586370e0a1eb2806c2550d6a0a52805c6cd05c9402643687e791921f9a803c6972001401611190048feb22d43fa48ad919222b2444c8d110d5002e00580010cfa1b4c25188ad119221b2443c8dd110d209e46b88268fab1f54444488b9116224c4225005887e08c2801c86f112220523d4c78b0f51400600580010cee128c7ffc6bf1ffb21ac468889e9fef0d147fb4ffb857e0c927fcc43d090d3fde1ff848687eb0fd47e34ff5879e107c1964ff381ce08c27f8c25704b210aa7efc44b1fbd3fbe134844105e93fb60b682469fd7217441ec8d710793fa624d849d0c4d3f9e1b28fe5857e11042154fe38886061c7df4fe1846208b4221819e9fbf0d7c1dc4fdd87da087a7edc18f04413f6611281c3048d3f5e34684c29fab20347e9c8cf10312196471847b0faf1f5c432482f917620ba415c8dd10553f460b3802a9f9f08941244fcd8b3216ea46ac8d711a93f2e42d880191ba20027e4c8e11013224c40448db91ba236a1f9c3f31f8f10ec2434fc588820bda44ac655113a233c44a4fc391b6237442d4fc1844603ac2228230845f088c0c4822e9f7f088c1174fbd815608827ddc52b0ac1) (ReplayFast.packedGroup 6 0x441e0ee81e108d218e47e74f7f8d3a018c41088551efe3ddc27484ca9eff3f4c44e881d11661a7426d86ad220e3dfa89ac6c522b9448627f84e71ef1444e35a84daa20f0c4c3255101892e459a2d4c50b0b511bae03186eaa1f301d487c50f78d3a43da87fc4f121fd434612990d09fc3088c7f050838d3a420a80fc69d2101401e34e86c09fbf1a748cb48dd8d42448246bc05d22c523460359112919f095480f48cb892e46c2464c4ed22e122ee02c9178916b01748b2489b80ba448a44cc497220d224e035913c91231254880488380d6456243dc24f200d098e127826284c3093c1304267849e099a250c4930941129e24984a690cf0f4c7ef428384a20a0a13dc25104f5133624a84cc84ff094413f427d84a209f242cc4f92349202e433880a8fff224c3ff47d190b21f423f0c8590fc11f3644887cc90ab224443d40b3917602ca3f8c8bb0fe11f1646b87c482cb235c0b2483f91ba20fa429c8b51195214646488828fcb23443f2400d919e003232ac89b0ca9213e44c86548817215420547f390a2102a3f1c85308151f16427840a82cb1fcc0b240b38fc602ca006c7c500191f363e6800c8fa31f44006512780ca44d286cc06b224d0f3624c83cc912f13bc44b429584aa0a52853c25321b142663c690a684cb19fc1324e538f16394a808c06b2131394624b90108ffb11843fe47ad80fa39420b7c22702dd1cce3c687328597095c16547a78f161e9a3d5c78b0f551b2e3c587ac845b088c1164233844608ca13bc25304ed12fe24b84be898b125c26245a58f1e1b2a26dc49909b50dbe12c836e893b12742d24245844a0912125c2250495090e11282428983125c26044bd892e12f2041c637010545a63589168a07b11ac81e40f78f1603da806c07f201940c624b9030a36b1a748cd51b380ca01ac71351b18a7213028d7c41f08320f1a888c87b1122229436044c98d36125488884c8a35b06ec015519b89f2466a8d5c69d00c6229c04742ff87de077a140c69d04a2465414042f985f2104417f45a98092126434685eb098216a42b451a98df61c7a325c6e90c961aea8d3c6fb0e41469601f84a4a347066401080eca3431a648ca9102a277144424c85db0799223e024851a90331a6c40c888f21b93f9e344913a90e7119c7f3482390b2208a40cc251092a20644398281099a0e842e081e0a103094482783092101467e2928542a10709441849082a0db1a6c836519d8d36430a8cdc03f208e46667fe84a4a32f023c8cad07f0d7d464e31c85250ac1464633a86ba894b124c33b84a4a31f0954158518d80ba1afc8b7917ea2f712548bd518b84a20c4c13f518984a20a028a6c2510d3a4532890c251226a0c4c89051878d3642728c2c129011142ce03d8255078642ca8c1c69b0995460632586bca2ff00c40fb808aa2fb046c015517b8b8a1332886c251221945e634e9122817302e431351778cee45d634b86bca2e704d404451718cea4372865c7e121961af28b7d0cb0fc1020e3828082a2db423c043516b8aba189a8b4c49900fa178426d50ef80ce43ba8b3c0530ad21302375c2510d460c4c362828111721baa8b2c1f506fa458a455c8d1115515a629286268acb159430b85688d031a0439c51638752211c04747e9919e1fa2459c8c91165458616e867d2285457e83e83388677094419d515d8dd222e641188591171230e411873910b2230a3ddc7bb0c5a19128adc2dd0191213646e884d0815448e1289122a227171424a86a9222645661d39126a2af08448aac04501594476035911d224d454e3b283caa29301ac8a4515180d6023c88ed11d1045130e24b84c2a227444c266514f820a1fac43b433b84fe0cec83ed07d10311fde46787f6a29b0e9c140514b8c3a178a89dc497009e44ea8a4c6a52226023a8a3c05f223f447c04551458a4a159a047c251011d450e36286d2848f091c85d514182c606e289fc6610cc600aa89ec495076644048939113a22621ea89dc53d098144e629a8626a26f1a8437451358d42132a435c8d110d6442a899c7550cdd225e02f86a490df234444b86548f9f1f3c437513180060412850c25100ba023e35390a0811b0234000808ea08b0824822512f8d5241e2896c2c7085544ae2af815ca10f421c4355129806a442a893c2510d520a02848c25103de0e9c848808ca24b16c48205123860e09fa890c87b222609fa88fc7e1223b216443e90988d4b125435285c30999446e31d86fc914f229c4115119874e0df442390f0a22f1a741d390f120fe176288ac88910e941b68368822a227224441047c78f8e21a2178c2f10a7a03c22ecc6730d7d17562ec85d50c4d444635f910fa0be2272886c30904fd442e2498681094941b642c887d099517ae24c850b20d917a62f486150bd544262cc85e6a20f1c9c346866ea20b1a342d7906e9faf125c7eb400580b606e4002808aa2070ecc87848a790b2229c35d4df3806600bc6f951018d4a172426650ffa1ba017c87ec8a501161f7e44887de879b1ac403984da87970f2c20b83cca1f7010c0a290b6a0a7093c82950f184a243c287cc1e103be004c08980aca1ef09441d4828120fe1b0287ac81d0fd723243f550f38026003c0ed50f18d3a019c14050ef84a2058c0f583a7050206e440f87f9916a1fe2876c58520a90e7e3ae875f03bd065e13781970737)) (q (ReplayFast.packedGroup 6 0x18c74281031ee600ec8b3487789ba02ac6fb80990a2e21dc6fa4ded9ed23d4c0818dec9beb3ddc7ac81031be937de7bc8f5b020637da43bc8771be237ac03291490d36404446e911d1bfe417c6fd83a10d5622740f088c90bb2009c6fe8df923031b1c44c4877825a43c23f5c8a50c91040e03180b1025a404488e887707421fac0ef8235020516f61548283013202ac0548ebd0a22142c2de51718cee0a028b3cf7d10d23f4c006918902c20e840f050f58a4a40fa878c57523be19222dec5bd2362391c75b89f183f23afa2ded1e5220e059c0b685b913e10a0e14185bd00e2444c8de501f830605ba7c0c6750d7d3df601d90588b7b16f47054f6b83621332748c89d1fa6462271ac5b1098516f671a8283238238d414185bd05523e02747c677210538d62de828300e6476c1e68f6b0552407a546ce8d1d023a3c031831304fe20747e988b3113a460437442839d7a0a0c5468e2700e2444c8ec4a8d8b7a0a0c7048ebd151a476471891d3079a1a748828e351c660ecc33a88a721e10a0e141807122e23af2742c69d0d523de2141cebd0506459a375c3071ef90a0e75e85bd151a0a0c03983cd23b6136c34a8e851d662a3475e86eb23dd21f609990f48dd70aa443e8049015a056c7f3877d1d8a3b247618ecb07661e743754e85a3da3a347408e8f220a018c1898e910cea399e453827e85070ab48f78073079a476c26d86950506195c882906f0b6247448f881eb1c8d0a0e74291ed1d1a3a0474791e7220a018c18982831d223f4c33a91d6951b472c75e487d9c162a34733887d0b7a3aec8ea80651d7a0a7c7608eb50d3604cc83dd07b0995475610a8f819d7639b475b8f811d652b1e21f8fbe951b382c733887d0b7a02942b288f723d22a3407f91d50df62b1a8fac46904852a368ea8a8c9f030e9c88e4f6b9f023ada730cf671cc23db48cd8f6aa39b0d9c0b74e6790fa01cc88983cd080a399a80fd1cd00c23b047598ec5203e3ad28e6ce8d1d023a3c8e68e8290fb3af48f7887d22ce3af28f9c36b02dd21f643e80431d7a01cc26d86570986182c8e551f19d6e3b047598e4722323b1a43ecebd10fa47bc75e91e520ae029451151ef9d7213d476051ed9d1a13d474351eb8b7218742a047c78d36019401d87c720b146de428886c9d273a347428e871d263a0433b80631fbd399e8db8eb694330fc41e5487d90fa399c1088215220a3af48f280a50736286475b8e4706fa3b1a361c4c1097e1a342dd46c1913a192636186490d81399e7338ebd23ca21f42de80a523d328948eacebb1d7e171473651c98d12467a7ebc5b51fad399e024807309b6195c261860b0b7a01cc1e684db0cae012426184051ccd471e31d824a90fb3af443e807322cd3fd629480be9eff31fc64086269ef7119c7fa4f51883e0f3a733c21b1cc716d43c2487d9d7a21f4263916691ef18e4122487d9d7a21f48f2916709b6444c34a82ad042a3dfa43ec0490b7a3af4154829f10fa136c32b84c311ee182c8e4487d83ce3a2443e8f7923aa3d5c10891051cc644647bd48f79d7a479402485bd09b60f348ed86950cc6195c26184c10a4a0a7c15480a50092125c47b802b017e0b148f548f785520a7c052816102fa182c1e591c71cce3d44058803711ed399e73384ff1cc923de03191e911ee3a141d98f70a3d70f2c75b8eb323ce283c1898ec4a3d3018c47b91e7874e0ea474948f784a223dc8c487cd8f9a20828f2ce0b025a37422dec06f0b7a004c04f9106a3c33ff48ee51cfa0fe47728e2d1dd0cee00fc8d9c89f234b22242514f7fa38a47248e38063060e09fc40e87eb020a02c47a8cdf709fe37d22decf7f00de473c10780ad024e16f41ad91a51ea20a847148f6d23763da27a8cebd1ea246cc71691e11c4d46ce2ba887f1fa6417c8d98f7920223d6a8d9d1791eae46cc8c1517980c645e28f1c69d04fd3d467a88f5f23c341ec80851df910a22928eec6770d79476e35684da8b7b01bc8e7820f220e05b40b38021015a3dfc75e91d102b646942de82a123ab3db42748f688b7b0ab48ea85bca3b338c42748e2ca3af227435d45bd8c260fbc3bd81df0b7a18e47e78fe71c86103420c82f71f7e03d28d2d10702da059c26d91130cae1ab415691a523ab18ac3be8644a3a738c427a8e2aa34b184c1f7877b03be18e42b385252349473e7bf91cf23a6475283dd07b0ae9475675e887d1d6e0a848e051d39efe47461548eb6a39f3dfc0378ebd09b6444c3568eb70552472c75a8e0b1d823acc76291cd80c6407a8e5cec109fe3afa8e4ce2f09fe38c28e3cf5909fe3d6a87ac063060e09fc87a8106a38b3d8427f8f62a3871e243938786a383382c75d8eb31d6a46fe0328822a3731a242604f7f9efe46e48dece0b1d823aec8ddc06522231a6c88851b980de45a488991b79c163e067608eb31f023b228d8c167220d469626085bca32f185430e85629eff3af47bf806f041e02b41ad83d1055a45c68899166a14b1a6439286bb214a1ce28b3cec109d23aea7bfc3d100de3af47bf82ad222621f27bfc06f053e21f48b48f7f09fe3b02890c0cd00553df608290f504fd21f68908f7709d23df2411d0110d520c1c43e882304fd4596032869b09d2444688884caa2c71f0424751598ce61aea89ec63908e23f3a7c0c06321ed3dfe7178f7d1eb23e040318f7f011d) (q (ReplayFast.packedGroup 6 0x8c290dc05323710f7e22f83df1f8d3a560d28747079136a614283229b171fc44034d899d2a362c03580691b11362e74a8da900ce362a74ac05b00ba017c74a521980ba13bc354808b20ee133290bc6851ecd485610390cca4273e141bd8848a423016409780869ec707d47b1880f0119483e0208f852006442a7e8c0751fa1483609d808ca417059c81d52098d5209fa903cf67026a42220b4c16906dd481613b80eb0339480e03b8df4a40319e401987db0fb240b47e9887b04ce478c8ffc435056e1f8a8fec033026a42248e840098116002404647e38d3a01748f1918906be114c18c882f0fc547ee34e8e26a3f301340af51f7806a43fa8f8c6910a26232a8f7c69d0d7d0c4633c80330d3a01643ed87d9205a3f4c43d82671176478c8c4835f086a0c34188884d104a0b9a8f6c54f0a8547a6281864884c30de4130514f8d22453a8f3c6830702021c4078266a3cb1a1470251e18096125c2da802b098a03540d051df90960f6a8ecc04f097d38d62848e34a3ab00c40fa90fea3a700bc8e551d18cf23d9a8e7c69100aa13128e5c7eb0111470634d84f1006646f633c9114a37700bc83c51b7806a022a3f5c7df0fd545d633c9174a34319e434b88c11ecd4616865917b805e01648c2516b82ce0e340cf51678bba1424889514f80aa130a8a6c02f0d2e04dc88ad0cb0111175e2eb85d30c4d444618991e2a1a34344076510d8a0e232a862c1e90115154e2a98626a10b1a5c8624fd780a63f5a465c04f119541ee2ac916aa0131a8c886489b8d46226a7c2c37b1f093dd6351802f02523dd27c2c68304cd3e0e350802f026e41e27bcc5270b49212642483da9eef1a8c02e81311eeb0c4c7b9c089211e09fa7b8c4e90d793dbe10789f29edb132c88a84a29ed301b40a2820f01593d9e01c82d920b53d8e01f837904cd3d8603383a723113d7e058812b0dd53d76035869d0cee138c8624f5b84ce3d6681986489d1b01042718e8d04cd3d5e719889e9eab0ce484286489ea706fc0b74e93a24641fc8234e8da05a227c86e4e8b8b3242e2744c0410d0a128c1bc88710fa6099a360c4ed0d813a1e27c8e868677018c183869d06753a1e342905b1d0b400c2514a01918221ea0d3c1a7001927be51289ef035a280243cca8d0b8a1f2e3e588789d071a74740d0531ccb19e44604e618cf2397e8298e45a05a227c35d4e33a05a099a718c6390df938be1d391709c5b110c7df4e2b808219e4714d1b30d79389e33c86be9c131a748ee4e058082128a6f5c69d1bd537be1de8def201937fe3e28dfd90820ee26fdc05d22fd37e636f871e9bef1a6c274907a9beb0c846f8c6af203937be142812303bd37b68f08f7c85ff0bfc8314a8d80d245ea1f4c3e9090d01860308e0a94270194893830b229d27a60b3904890ff0b1c337487d8c2a18742b346b9913e1ae2436c61b0c4a158a2fbc30b0dd10a0e2da84c4816f02dc16540619d823af403082830266137487840618bee01822abc5571ef917de14f8eb48be719f4058803b05ba032480484a28aeb16dc0cf4557a36e15c217fd02710f1041e208823081fb019c8a6406185063af407e806109ba38c47ad8f63237e3de4183813300c602ac05482ff1d1a15d443f87e91fa6041c13d8235074206ac4f442ff9eb638c47b1830702660ab404c80ab0152144428582ff0d461a9c7c18f85078241143b785bf0df6284a17fce311eb63d8c156887d046a0bfa030c0fd0506155c26e85f31bda0184546886c8be71374288850b0bee389c7178e2b00ce1a742f945f79d66018434e85bd1ec23d742f9c677208e0a0445190270bee06c42f9455781fa155c1414deba39e45e22abc2ad09ba155c6f58ded9c4e1b047164deb9bd62a362de86c11ebd155e04c84dd0a22142c2ab8e091c4e38bc715869d0cee466c70290450742400414045579d6616f47b085571eb916f62de91788aaf1a740318677208e466c140889d07423f4c8bc8e83208a397a07ecec101fa0aa414184dd0aae389c71480670d3a45341d3882110aa0a0426e86750cee38cc71591050a1638bc8bd8e2c8aaf03f414185571d6521b68888f568aaf37b454682a91ece19dc63c8c770d3a018426e86bf0502468444e83a11ee23f4c82f827f20220c4c7b48f6f0a2221b43588556951b018426e8a8c9bdb0aa426e850b1bda1b047b44ded80c22a362de914c81fb03f47054877913a16b682f901081fb0a0c26e80fd1d1a3a042d68e892022417c44e872d89ba19222d6ce8d1d021a7403182a91816303426e85110a163a2c7498e870d6245c48cd83a11c8a2a342abc5570ab621dc313872d0ed212743d285ad0f1121de0b58626820718ec7e740fd81fa040c1418099015602a405184dd10ee3de47ad911d074207840ef80210c72390c1a880f090ef137443b8deba3763d5a43bc4dd1d761b06808905f0d8103f6141809901561374288850b01f921b67b6869d1cc103f675e8ec101fa3aca3e3c88902c3227c32440fd84a2018c34e87c71eea124c33b9171074207840b081671cca00fc251886910da3f4c00688510ae203f413f47c78d3a018c75c917123360e840f081671c8d16f67e986c082070aa414180990156137475e85bd1bee37b443b8deb02063d5c3e38f54820709440818df509263dca6f5cdf11bd637bc808867720be227486e4df58162) (ReplayFast.packedGroup 6 0x14145bc8b7d170a014c8b39113201a2d7c5b185c10742016c0f4914092cf259c5b24b4f845208945a749678c4a208c02485450826109417d886b18be1b145c689670cfe099440888ad0da52a7e185812b0671259e1148225153e0c2c04e8125175121ae62f86250452089c81d85451046104c21282fb12ce21aa6bac41b0842137427885030a0a340c6838d0b201a444c35a87ad0bb60f224b3c2dd04462952435c6c5008e08a4113903b005a2de458d867d10d62db45c484fd0d2e4bdc2ec8b81113e222482c486b86121a8c02e915d04fd208e4358822925f02248b791dc9047104c21282fb125e208c5c6896699bb12642b54c8b8b0e04925c6cc8b25f22e32411c92f1046104c21282fb0c4a089c20d82290a86151424b802b04aa0c9466e8d1312b6322c9818b8c99170b6416e8c8a9a27344c18583071971344e312861b0c422eb4184903499bb08a41128d12925f208c209842505f61894113841b0452089466e8b7119c231cc49782e10a86151424b802b04aa0c9464d895b06262ec4689c57d0249208e209842505f618941138229104633745b8886b18e60b8449785430a8a125c01582550cba326c6898265199a2034354806b1fa609fc112893d0aaa15f45d880ff11dd24be63982e112cd21ae3128227044608a4129903b0056151449748238826109417d8625044e08a497d886b1aea4bfc129903b0056151424c91ed16da2d745bc8b7d00c6208c2718b88a5ff106c209842505f64bec6ba832310d61894113822926060b7497f802b092e15144b3530599420c1c5db530396da2d745b4830705b6256a97fc413084a0bec435822305ba24826bac86b0826109417d86250aaa150c6ba91ed85ba259a6bacd7516d20b6c4b34d758abe2df42aa8b81044e08a41128253207600ac5bc84df13721bec0928d63815214726a4d08f011134c6227847c92cf089c114896512ce00aa435c413084a0bec113822910d600ac5c6825319160b6411189209a27189465a91ed098132d628582ae979702a4157486b8826109417d92fb171a189424b854510d64bfc645486b8cb609dc6b18cb5093234c403586a9092e344c271867710d62f2c42a84ca979701ac3548229044a2084452917904fe3dc45e583011a922d3e0a6812490d7125c68984991a62138c65a806b00762d3c1598135071e02246ba886b0fb54bee31282270452095401584970932151497d8b8d1a2634c401d92ff19160a6c5a78d63026a13f4980c69b20f14bfe16c8966a5f7189424b854525f60b6c4b352fd9c8a21ea97dc499092e4bec16e8966a5f72de45be8b690cfa0a6c58d8b89006a13f434d8e2892b7089c114895b12ae00aa97cc2db16d14bde114822720762de4016804700a22c6c5af84fd0d7a22943ef92f503ea0a645ba52f58116484402f8b5d0aa22df2979c1ad04711f2e2e187cb0d494bc636a86db0cdd4bbe34486870b6d4bb631a876503ae179a975c44b076a11f4974c84310bd4b9e12b825506454b960e781d500554b8e1c992baa5c30b1419452df892e126c29f52dd88d218d40eb86fca5b711a40e18242a5b318d40e28244a5af18d40e286fca5ab11a40e9824289a7134c28d52d38c3a185c2f352cb868e4b2a968c5fd25554b3e2bd9144a59b3ebc6e284e51f694b2e1428326a593043c26c8564a58f0a2c1e552c58cae197c370871ea58716c42a05273814a0d6c93952c18ebe11ac31b87aaa57f061c1cd52af88620cc495752bd814a0d6c0af52bb8d1e09da195c75d0c661eaa193c32b08320c9a95cc631037e180c2f352b7831208b2947c443251d4ad608a86fb06960ca2959c7b50eba394a958c75d01054abe15b82e68f4b0cbc3d252a98df24aa2956c747078d4a5e3b39296a55706242dc52a988de1b2a953cfc30f3d4a96070822c87ff0ffc94f52a382f24a862d0816ea53f0d648b14ff788c23fda94dc46125354a7626c8e428917183c32144038806122a94dc345090d4a2e22e874f25154a668b49113078d4a5e0e583c8a52b11743d052938a5a02fa948c0c105c54a3e0c38232a51b0ef403d901a82d31cbc0b4528b836e1e8c7e4823ea43f100490f52898f8a21041da5287901220c2919c7c124651eee2c687baa50b1ee47265283850a0c92940c27905591e96208840d081e0a1419287a5078d122e21f848aa4ff0d64247527d88c20d24246527b8c5a1edc32152798a4a14fa93bc2770d1e1e1293ac7b50df24392939c405056949c630790eca4c314b4930526f8dba1b5c337526d88a21e7a935c7bf21cd490e06f80a5248549a6307925087d3117c1f452678c0a43b2931c0db24c549961348394a4c7033c0155261821602fa92fc34f04d20aaa92ec0a504413f6e0528fdaa4b71a2426152598e8e06941e5525785160f12445c88b07712336466879ea4ab210c40252538d1a1302928c62b249f160c320521d888a4872926c6fb0649492e2ce816ea493061c1cc524784d20e5a922c5990bc9490e2c3815ea483135c337523f86a6403e3e08403091d16162c2900ea47b01dc015523b812a0ad291cc62b0c8548de36f80e305f548d63e190b0a44f1d3c1af9226a467117c1f5848aa46311743cf922f9f9208f2916c5990b6d48ae0ca8fbea45318a42ff8642a44f215c3d152258e9e1e7a911c35f109948863028642a43f0d5c247521d81be)))) (q (q (ReplayFast.packedGroup 6 0x2d7c97c8b370be6079c981d13716c54be63ed87df11122294885917723ba2e545c886990d3a1b1c5cc8b6d0e4e424a8e0c22704522df48e0869b00be40ec5bc8035125d314e09d8135170114365948c3f0a1a314c09a8b6498a7002c3848c3f0c4a186c3108c5323824be47bf91a11a694be60179300a3832da45be8c8b80be4702629c00b0e12089c114903b18a62de45c88b7d006a45dc02f8c8a98a708a4113903b25f2345c69a869b18a54be60178229044e40ec34b8c5320f2340a629c02f23ba22943ef8a1f8112017c625450d96520efc629800b0e12161c2a8850d187e1094209841b08420ca497a8a111a261ad480e91130f5a176c1e4829907ce0bd450f833114114bd6097813516b93d66312861b0ac12d66035908292cf02c40958a12877f30fc1138229077e259c58d8b3b20762d645964967987e259c5bc8f590c9147b62a78d029eb304d4017889f114a40b43ef91d10012022463d81fb00ba33b414c8ca092cf30fc1138223045240ec4b38b690cf200cc324889f114a40b43ef8267166e0dc40f381f103ee2d8c5af805321c1259e5ac81350452089c81d87eb005e089c11280090112079c0fd81f100ba31dc605896718dd2cde97a8b3696b33d648e84b37811a002409d8b80877f0efc61f4b3180be13321dfc3bf0f8f1f1c591c03509490efe5918b1b166e47b434a86970d321a745a98b5916620efc80e920305320c0458f8b2d02560b647aa51ed807619dc7144b238cee2c8c35f889f114a22243ef91ed163600ec25141a187260682591c1610d3a1a6c1138229111240b442c8649114a1f7c8f68b1b167e2cc4591921704aa2cb40288499005547b601a81fb011a002409d92f5170146163639092a2c3094c12a82aca27f1a245055137844e08942ee81dc969719dc33c8cc900aa31ca5a3c6990d7d2ac63448513141714dc26048b789ea37b2455c05f115307ec045486b844e08a489f465f8cbe1b82411c8ab04c9002e0058c3e902f04e4505400b8016316a2f9c05b03d2021a005c8230826109417d800b0be644dc40b8621009201142dc86250a8a22a416e8ab0902f17cc00588230826109417d88a9226e21ac40b854f167e2d1c16e802d169622dc13288110fce03242aa8b1e819302c409580c89697189424f84e10a8a2aaa40bc823001617cc454886b0c4a205c24f854522c1205e26e88b7167619fc2838b4b102e2cfa8b0c823001617cc209842505f622a443582dd0aaa2c7c0958157141521ae16e8413084a0bec3128543168604e443551378826109417d8823001617cc89b8b289fab3f5413251379152012462386250092151416e8a550a32153c5558b8d9896138c62b4a55813a282c09c8c4e915300b458d8049008e2de45c68b69171219f443d8815205a40bc44f90591702153c5be84e321b917ce5b2800b104600b4209842505f604d44548a550be633ec2aa8bc699f7017c33984f10d3644522f9c13505ba00b40588cfb0be6343c02a8c8704ca421e40887e7018d17ce09a84e50be533ee33984f10d36461252ac02d0a9e04d416e8d2d14aa1f6c40d883506720c0467d805317de15545dd9179242232940f481f50d5e407460e83bd19e133ee31285451a0613f45058595155529563398625044e186c3108229111240b41328f7f2076340c27e84a2915720543ef8008915318942a1813505ba0204209842505f621ae0af8a0a9073128c8438088801721ac411802d001620e445b82db0cfe416c40888ad11522d4c0248d16915322dc33f82db228520e6209842505f60c0441c841b0c4a127c2a288ab14aa1b1467d8b1b027245845a188a9204222bc89b8b3e99f7011c61b4a5596a6011c64748ab84460b6c52a4839805a20e44558b1b0092011c5bc8b8d16d219f419c905b17ef40b441a48ab85ba0ce441a88ab205a458413288b7916e01540248b2c916f2cec0238c7a907318945c88b5305ba01242a2809d1415002e212841b10d60c941808823005a002c5c691ed0cfe416c4068811115e20dc19c842508360c0409d813517022e4481086c50dd21a845be400b884a106c435832506520c044118227045240ec005813b026a2e045c892f920421b145be86a100be1ba42658855116d002e0288229044e40ec180802d044a002c67d8bf725f20b7419c8835107222ac3ef9161010e2fb40f381e903ea306467692fb877a43ca97ccb7909ca4bea5fbc229044e40ec5fb808899f70c045c88d1705ba359c27e8f54801708a4113903b25f2002c0468bf78fb61f74444883706720b745bc867d0945002e02d805f0452089c81d822503ce33ec00581dd03b62fdc1de8bef03ea33c25fbc05b00160a6498185dd03ea07ec5fb400b8d8a2d8c0058c18a6071b145ba8ced00170b740054cfb97fe07d414c8cfaa5f3017c00392f925f54bfe2a88d4ca5f72de45be84f70aa22e0297cc2dd06724bde41a87e5019147b60168b8d16d2323c09a8339106a20e445587e50fbe458463d805317c247b40438007019147b6113822503ce07d40f48c771816259e1de81da90d721ac4b38c36991745bc044496792ce21ac62f8b8d04ca204441b8a9f0e3e08a41128c8b1749259e4b3882310d6317c5c6802d16d22c6c33f905b101a3f4c8f68b6d00ba40228f6cb690cfe00b482d902d113e20343fb8b890d2e1af426e84fd09e2) (ReplayFast.packedGroup 6 0x3261928b4f0ad500ee01d8d45018e032412a8f590076341c33b8b810c4a150461f8425044e104c114829b05ea2da475e8f67205a227c52a802b0932349440bc4e30d36477201dc625018e032412a8f590a8230fc21282270826088c1148b6502720a6c17a803b093200ac04e80a31446205c27a8a0713ed205e64382d9102d00ee6f68d0f190e34b401d82d90d0a416c26f8e849bdb189430d86211bea40bc7be8ded10e21a6c3e991d11efd40be6818c7b0d36399673291d09beb13a427a8d0298d700ac24c856296f312642b04b6997020b6475e4a079bea2de24b1c1cb168523f66358477188503260638c3f084a104c20d8229044a23f417a80c916d2258c1928125024e256c4dcd1e716c9256e503895a92c703244b189b897b7189430d862116fa0b647bf4b698192258c61f89b918760c2462f49b98abe312a064c413084a23f417a8c4f018e30fc00589b916d2344c8b6803905b2486c8e88811102a1f9c41b902f01923df498240c9827203247ac87070dee25bc19e87b317b5486e5e38307196145b6637830717512da620d84250646088c4918b689aeb31bc8bc8c8696d3313c61f89b90272106c212832312c6104c47e82f5018e089c1148f5916d235d40158a0705b231ec27a8c86940f02745034f59844e08a424b804900552da66278c3f137204e44b180c70c4a089c11485411aea486c01549b992c6313c0638c3f044e08a45be8b6d16ba12645b4802b00922de44dc8deb17112da6627841b084a0c8c61f8b6d16ba04cc183815b11e526e65bc84f51711258e312861b098e158c4dc84c70826109447e82f5189e031c61f800b0c4a2da47ac916d0a82258c27484df1a1d258e09c89632437028c04e8a2292c7089c1148963005545b61138229009200ac8b6896392c608a411280a90df604924b1c96323cf0b6461b516d8826108426e84e909ce496c6438d550b5e16c416c8d6b17f60e741c0895c96d32db45b48b8909d2425e43b91fa9be719a437049b99be6109431284970a82313c063841b249a26e26fac2d918f526e624b8229044a049462384df137137ce31284c7212d23f66278229044e40ec312854104a6031c023802b1aea30fc5b28229044e094c023802b2076311c09c84df11fa26e605489b89aeb12646254c5384a6011c0154bc3884a106c1148225024a157c1924b5f822a05625a1c76507912cfe044908f20112cee02e916d20112cde2a88bc6965b089c1118051071a084c0cc40c7818e315a58fc02f006a2de2350c6a120f11bae03186ea96370f941cc49fd806600bc5b443bf89ca0efa478c05125c50efe2a78d2c834f170459840c78016031c38481a6849f153c12784fd09e247b2127cb3f09c62cea0d3c0c7077e30fc113822916a640ec0d38b1b165a2d0c16c803923a213a44088b3f0fce157c0648b1e834f104c2128229044e0efc5a9903b05ea031c26e8c3f044a141428184f118a635045c08df31d7a349412782d923a2157c8ed880d102a05645df85dd0fbe23c44fe80b100b230840d39210818f0efc1138229018e2cdc81d8b5396a613f42818d0696a72d0c27a8b3a966f031c1df8c3f0452089459b8b1b16a62cb45a182d923a204e44088837153e0ce458f830102be049259bc2270452141427e850309e2314c6838d41170237cc6a68ebd1a4a125c16c91d11022205441b87df06720c24654825522ce00ac61080530be62fca063c3bf09ba30fc0058b371aea141427e84f1018e2e145b48b7916fa00cc3448537243612f42a88b5f0b5e4bd45ae8b9500b2479c0f381e92605031e6178c5f0aa24be40638c831bea2f0a97ccc7b1bea2eda063c5511562014c0638be1173a37d616c91d117ee2a7a063c4250836154419481350446031c16c8ba913f30c2c4fc40c7826a00bc6fa87e5205a47445d480b1018d37d609a802f0fb620d42f98a9f06722e848b38d12985f189430d86211efe30bc69a4d75966e30fc58d8b53165a30be34b86791c8a474259bc3bf187e1094113841b045240ec59b8b1b16a62cec2718b3f0aa22c7c194812b0616088c4fcc58713f12cde1148227207630fc212841b09fa13c45bc8d171a0604d434b855106522edc05880590dd6328414c8d7494cf016402d8bc30f5a2e82286c5130a6e16bc25e43bf987e2ca41df800b0a1a314c59b802f185e299c98086250c3618847bf91fd2342017402c805b1a6a32945dd8c1d1bea47061de82b49ab7340c6458c7a94cf189411382292076150428e822314cd30be594800b187e0efc2868b370c4a089c1118229185e356c641903b0a82148c5334d5ba3fa468402c8d5b0abe2f0a617c00b187e0efc594850d166e30bc61b850d001630fc59483bf166e47046298c2f0932089c1148253207600ac02893071a2e2fb497c904ea613199437052f9805e227c45288890fbe00242f981e7226e4be2983c499005e4c2444f88a511121f7c9838f7d001217cc0f3913718414c268bb85571a99470662987eb23814c1e113822904a640ec015805117e63df45f652f9844e08a46058c2120763df460c51c1805e00248bd808903ce016c89b91c0985f00bc8e891fd2342205402c805b0fbe00240f39137185e47062af8ba0966f314c5c291c125f22da401987eb166e02240f3805b26054be68e08499044e08a4129868b207600ac5bc802d00a2)) (q (ReplayFast.packedGroup 6 0x341a001c25518b6089c1148001005a000c01a8033006227f44b38a13137201dc01584971ab62fb417992e3020a346a4b3c6250446186c31082291efe259c68149fd844608a468b8967191d26e61118229176e259c5d44893801a316c11182291702224601689b8851f003462d822304520a3c34e8891199a224c83c89b9806a00cc6648c7312cf14f417980f4912322441474893805a41e2448cc5f0d3a0174840428f801a020462d8ca51972017c6458c6f0d160bcc02682b304ee0e3c65e81058cea4212006cc5b001600ec0078057001a041403b8075051e224c4b3889116da32946078cb9005e1a6c7c1808919521f643ef905f114a2a345968ab119592246005810500ee0a3c62d800d1126259c03a805700761a744dc802f16e22df45b1889117222d64848867516ea1dbc5ca49b98d3a002c02b803b01121f647e991e313720c2483c8ccc93731a7401d90791a69259e0058057007633645c48cb11ace00bc59f48938016003c4dc8893179e34b2449c4f116b922465c48b6316da2e642788892851f0a3c0178b64851f00ec0058057001a041403b8c5b0e120a3c00789fd179e44bc658428f9a5a2df4692802f0a06472a082c00d0016015c01d8c5b0c4a186c14789671a5a33345dd8b7d01622d748bd87d90fd2041418588911a692d762818d2509ba13f47ac8d0292cf002c02b803b12ce13c434d91bb0d3613c45ae909d19d127f634d84f1007641e24b3cc5b19b22f1c5c4800b001e2f3c4b38d67001a189430d88918e12158a147c00d0016015c01d8c5b13fa26e404487db205a0a3c6968ccd17b621ec63f428f807627f462d800d13724c040058081055e0a3c03d803b00ae27f462d800d137202243ec905f0fb640b400e8cd9190e2e245e38c29242e481c4b388911a1e1a0c6b38d6f230235aa4dcc00b001e26e45e984f1179f2f3c2758d4497a734b45be85031a4a1c246174bcf89e213bc2728d551562343a5c0c9b9199a3364670869720f10036005808100fe003415749a58a0e44fa44dccd909fa3322006c00b00f201fc03e80570076020462d82b3001a153c58f889b19c2332464d8bb119b22dc427e8f749137269444d8bcf178e2eb47478bb6913733a43ec87df1fa6229459688bb1136359a596ccb1197245dc6504b1f8a0e3d624d2cc5b09ba3d6458f8b8117a613f44d28ca118322cb445d8bed10421f7c2f94bd397022c7c5c48c291962486c68780b109f632625c0cbc709fa2eda006c081001601fc159807900fa015c007803b19ca2f4c0068bc70a062efa006c4dd0102316c7af850316a614146108b811952496c6a0802f01620c1c2d8800d17e61f642f94f5f971230a4658921b1a8a00bc0588501193300346aa87d9165a17cc5fd4bd380f201f403f805717a62e246148bc71962486c64c4bd380f2189430d8567003a316c363868b003e1ab4337807900fa01fc02b8f5f175a2e845ae869d005e02243ec87df1fa6229488186bd17ae19d43938bd29ebf01fc67487d91fa645e461d4ce9a2f62d92672c00b00f201fc03e801d18b6326c5d88cd916e2304c668869d005e140c7bb917b19c21f6c3ec87df0d8e1ab44448fd3114a3df48818cc919d222647c08ce49eb314dc8184c0b99520c1c5df47cf892e320c28282550c4a089c30d86210452014c612802b1efe01ec34d8c0b03e221e2340c7cf0d010c6e18d856a9d0b14ec8544df5828a052c0054ded80da21b20d0c5b50341342e0fb90fe993300bc8bd80b1001a1f6263bc80f20a5314e027853921513096113822904aa01fc0154bf78d0a01045c6d08920b52da63128223045203cc076804f0a7d2d3e0f7808c8ca7017404441b38d4622da080c2270452314a006c2510fd23f4c13f827b0202194c0d9800c940f140c34e91bc925f2d4c4978d0693ef3f2c23e49b999b213c466649a589fa141468549798a0619e48a64829905221824b0c5f1035a30924add1d117ee0ce2492d16f0bb123ae2758f8288270c248af9008819319d486340c783e2171490c403b801630fc5b2812b026a2e940368b288017002c61f80c70076282c06484dd0a1e104c475829b16ca311c62b8c4b187604ac33b8b59174a155462f48eb882600ec06484dd187e2d944ad812b0aaa2e92209c0c7019202a40518c3f084a089c209822911d600ac12982f5137223ba475c0c7019202a411188ea8193002c063803b0192011c61f8709124a256e62b8b65186e468462f49258076002c3848413018e0324023842505ea282c61f841b14aa15448108b65186e317c5d282d902560c2c4ad48fd924a23f427184f91a5124966818d0f09da342a47ec9f71a5903265b28229044e2da401584990016031c01d8a0b187e104c20d80c90e121c4c49282a10536122447e8a0717b60b646438c771932138c23b89a491fb23f44b04925884a088c20d8325169e344c49240c996ca08a41138b690056126400580c70076282c61f8625084a104c30d841b059a0bd414d8b8d12f2340c650869b00d603245058ca10aaa3d7c5db4b8d893232c469686a900d62e342aa8f5f178d2e3624c8625084a186c20d80c892f31264212841b0e120c945a78d1312f2138c6528bbb1a6a45e483e8a9e96d3002c063803b187e1094111841b04aa1c241928b4f1a26248a505c689009214545054a55971a311a4fbc4e11aa9) (q (ReplayFast.packedGroup 6 0xca45db812f13f10416001800d18b613747f3889b0102088c1148d0f09ca13dc6968d45093214ec0828c250949041627d8d5509ee35142728d2d006a1374212841b001e012c08283bf17f6359c2a88bc706520164147808716761f6465887f70d6a444c80687ad0b820e848a08c28851f079c0f491371851041609d812f166e3512001cc57001a020462d82230452000c24c8321062200b401a803300623094082828f01ea21c450943118642000c00684cb06221f3c24c84c7184a013c8f68d06862300340018321099612641888c25009e012c0268d0719921f840978551176d0c4600680030642132c1888c5b044e08a42de903b10e23af46a68cd1195219e442c45bd99421f4c02e8cc9176e04bc2de808890e31a2488645bd9992344c438431198b6041406082230452003c02b807f00f203d4854889105e6049c4d28c7b011232841888bb689970c84001800d18b6088c114849f0b7a132c007805700f2224429d854f1d0a03d409382cd05e602245fb8c7322da21c2448ccd1112232a2265c5bd0642000c26587cf8a9e32a402e87cf0a9e157c448cbbf025e352445d44cb8b7a19dc24f83210006126400680810996326c668805d11220134157489198b614ec113822304523a1401580f5024e094c1668bf718e5132e3e98d13099601644388875825e0222438c7d90fbe3f4c45291e31659132e5d684cb10b3017484147d3810203e45e184cb024e052434b8ca900ba24ba2dec321000612640068c25009616f461f812f0fa62fcc2a88b9c8fa71f4c09784cb0d2e47123e9c55f0a9e33440978bbe8b7b00340018499184a012c33b8321236616f45f991770a9e2ffa2dec0030cee0c842de91a50fb51f3e2a78cd08b7b19dc8d986b50112023402c81f70b7a157c8bb84ca8b7b01645338bbe8997189430d862125fe40d2190c003001a0c84265804f009601342de87cf0fa6157c3f08677236619223f0c22518f62fb433c8d170d2e1af444f88a5205a1f7c829808d0be633b40f392fb18311f4e02787cf009a012c24c8c5b0fc231ec5f68bb70cf2016404487db0fbe40b445282670d7a0e0434c86971a36347c3e98d168fc3013c3e79059044a21c444487e1113e022404691dd00b2016c0f3869917422f5c1e190f28fa71b1c393868721251f3e62d8223024e04ec0988cc91762157c670869723ba227c444902d1126224407945bd8996003c00185bd024e04ec0988bc3176116f600684cb0096003c19080030b7a0224046805d00b6079c5f28c0f226e07dc65645bd801a132c026804f002a0c8400187df114a16f43e7805d140d1f3e3ef88a50fb6222424c8c5b19422cb436386ad2216477465e86990d0e3304393866e8b7b31ec7048c6e89970c840018499001a316c1138229184a132c29e85bd0f9e1f4c04487db0fb222247e9889320b231ec6508253117600ac03c89b88fa7089c114805700ba00ac1298c6e8f9f000c24c8c250102096c15745bd98b6088c1148127027603b444890031125132e0018499184a00340408c5b044608a4252c0f505e60aba190c003093200340408c5b044608a4000802d006a00cc01887d3184a04ec147853d01ea0b341798c6f082627f42de855f13710a3e63d8bed0d160bcc13b838d0565000e006808118b6000c1478321005a00d4019803112ce12942b684cb0a7a311a265c223045203d41798c7b17c21a247f384c50b621482252cc5b044608a40828b3f01ea0bcc75e8c7b17c21a242628ab10b6a320c3e78c931aea41fc464432198b6088c114832110b221d409380ef1d0a03b425282cd05e621c42658ebc90eb2164190930110e91296252810490eb316c11182291a4a14ec742814901ea2eec16682f300b231fc044880f10f52166190813b10b21f6c50f4859911240b442c9059188d216609d856d0102316c31282230c36188411486890a7a3f9c26280f50a4216bc16682f310f63dfc649805f0d3619d4044916f1ee10c8662d800f009e013443a885901ba0c8444484a51a06041463d8b4b8276322a43ac04d001e0b3406d8321205a21ec61b4321864221d48c18c4a864308a4112805f00ba01646528bbb0642049242cc04d0096013c111822501e6049c42c87db0112023402f805d00b6079c6818bef18fe329460e86771ec64bec67848599ab6222433b930117de31fc7b1910b10b233c469c877b1a510a3e62d82230452333402f828f0fa602243ed87df111240b44528891112603d45a590dc912714ec29e8cd120b23322448cc5b059a0bcc43d8c728fa7088c1148890851f017c62d82230452049c147802d006a03bc29e8cc8851f049c62d822304520a3c0778e8501da14f466882cd05e6332482c8c7310e2132e3e9887a851f013c6648b4b0d363db2001c00d18b6000c093828f199a338402f84cb0c4a186c742856089972d2c842428f824e316c111813b051e017c34d88931a9a14ec74280f3005a01341668c8f10f6418426548938d36316c1118893020a42a4079802d009e01341668c7b0cf22802449c69b00be430c8bb428f98b6088c69a8d250a763a1462980f3005a013468182cd18fe45dc819887a8007003414782551126000c9808d350d2e2d748cc917696bb316c11382291a06125c027802b12ce015c8de4b3f820a088c11489b901de03d40a48a1385e63af2082c53b0a7a) (ReplayFast.packedGroup 6 0x2a126aac335066e2a826a6c04d21a934a62268d289a93012c0784d458e021d54438801f004604926a0d04321763fba69cc6f71a6b1ed43904d2d8f6a251a694c44b1585349609b8dd49a3f02d47f74d1b86d210aa68bc1b7046d344e456881096f3126c5bc4d0f93ee40aa683c7b51ded340e7e5847899e3013c2624ced80420782674c06d0fed33962218230859712a429f40bb81760b2a670c63b08e21eba66ac195046532966478ca519a9336619a901299ab263c4c98cd50f6a2b8c36a86db10e21e1c3038ae499ab1ed457185890dee1c6a668c7b51c9933361618f78994b32946474cc98fae11f2660c609255532f607f823c9973113c11e4ca595b210cc4c789930f6a3292658c577207d32a622280eb05f5329672987550eb632949788ae2994b2b641e88ca91ca61d7c56b875d15ce329423c885b1002251c64d8a80995b1be41a1871c995311342278abd143e2a02652c32f066a1c7437c8abc991f323c5744873889a112c568887315ed3286221922a993706dc11d4c998c3a14fa647cc2914e62c4c6478b1699270d1c7724c8f8c0e06546394c8784e20ad2641c2e318ff03041184c7b865e0cd419b8ad1157209a415f8fc498e712a42df42938cde31ac14983c698df09c43374c6b8eb21d8c3374c5786862f3c20b86f498a709c41564c4f86ba0e5a625c6ef0de619ba623c57f0e4130fe13482b4987718c42b34c2f88820d0c13a82bf05ed30a63a18b16984b133c2f44c218096481260ec68d23c1306634e8e9298270154868461b8a0a186a188c4e90621303e34e85d89153017445448ab89de22aa411c0391045302e0208e86980f13a48424bff8d0a3a325fdc69b1ee12fde27a8dea97e713e48b84bef8022437a58dc743163529562928a5497db19d45a3441b8d06106a5f2c46b252d2f862d092b897b7166496845f3806217ca5ebc44324910026017800897a70d5491b4bcf8882491a5e3c5051bf5098601e82609787017488842f1809e0bc25dfc06322452eee0f591188e070cfc3814bb788ae489259fc62b167d1c0631b8700976301ac9044bad89f644a25d4c03f22152e86104928c973b01bc90a4b9980a638d25cac07d22cd2e461118ff2971310fc1174a678c72299a3f0c68b0fc10a0e3468282970f12646124b8580fe444a5c0c055214d2dd622e880111b62dd25bec46325ad2dd65b6823b0e8e06942f3470388de1c0c1448ffa96e33efc11880b520292c6e1b2819516352db622e879e96c70a148674b5d8eb21d8c9784b538c5a11ac3d54b3f8a4a15e42b34b3b88620cdc23c4b37913e2d1a596c80111b608ec1d5879e94cf11b4091824a94ab47242a048dd857e111417a80e501a600ac14382ac8deb1bd4337878d06d23f9237ac2890dea3fea395c18707f20e6c1ca872b06ce19bc37a88dc944b038495b485986aa216250fc6f9142b1ed407b4a13970e2e1431341d783ae47d2508c5790c7d281e1b2844124c9173e2e7823a93ff236c3d049fd883210341a782f693f308f46c5814093df06b411d49eb8c7226e60898fce92ef119c6d449678c7611c43d54961838611a41e249478dee03da497c41f081e23f613482f691bb0c9419480b524791c06380875b0f4d224e44985669177014c86b925a913715ec8cf4893a17601e42b0489188de1be43d448718eb644ca435c4710c7603dc3d586f12265216606f844504d20fec7f782b5083e024c04e839502fe428a3fbc471238d0e8e2258331056e11e420583a306291f8602682f304ed1f4e019867921fd1f3e02e91e28c3719dc7ff91288b7b22248f2428380a60a0a286c5251d1510960378167040e0782210cb6502522e9220dc38104cd0efe344850c864318043c3431180d64212127c67921b907961518398820b465413f4101874e0a0204cc07503c9002e33b84f92105000e0018b290132002c0368df48017316c0808099020a024c26e85bd00160c847f38c4f188e13d42798d54820b02642de8c5b0c4a089c30d82290126002c19080a918d630fc5d2841b04aa4b9c4bb83071875026662d85bd0132093c00540998132040462d84250c36106c3108105001600ec039807100da01bc19185e50622108466c8ccd182633541df85c5144910860808105001600ec20d8071084a01b4191831100e6186c310806f0bca316c112921b077e108404a89ee8843303c1838ba0877f23f450583bf09d213fc694431180e6186c310806f0bca08945088a1513fe02544b089ea820b16f41278c5a82030c4408280730a2212642de8c250452089c01581010016316c7f3832110d6136c2ee913b0842106c1e78c570b7a1eb46238c4f044a029427a8947133224440d58c068f5b02b410a82ac894b0f24806410580062ca408284a50f5a189430d86fb0ac11eb611286250c3608a42b18df5024912966f681058b7a129462d84250836282c1908105001601c403683230f9e1eb461f47cf80da2e923d6c07114aa30ec1838093142116f600780430015132e03588dc894b000c5948519094a026400544a598b6189430d8043049e05142b143bf98163342190c1511d090c460018b28851f0104342905a849f088c11480ed03731b7c0774105824e3a1401d401f803e426a006c80d0fee06e2001c08118b61094111841b001a000c26e8fe71136041427884fd16a6340c1278d170aa2))))) (q (q (q (ReplayFast.packedGroup 6 0x2b0c1b2828d179e0e5439e819102fe49bc85182f68cc309541a890df125e40740c8817f0cc200ac851912886430d4413488730882063c1b8812706420fec7bb82b500e202b4072804523033fbc20f8394a1bf0f84220826906ca0e540ca8bcf0e6a1e643668b0f01d6437a8bec6f714291ebe318846b0ece1eba8b6d1970bc9459e3da8f7091fb09a41f08285055921ce8b3916d10e60afc19788fca2ef112c1eb847ca2db459c19a8a5aa2cf0fec8b383651aea2f3a8b3c18f06a2453477241038c7611c4081515f86ce059c1ca514d946245061eb8a62a27f293c647808516191ebe37b87aea26f29e465e8aa0a0331bec80c5133882e0d9c7f28fce9a531b8c69451238c06448a894c0d31fdd448e0e2821aa23318c45c246d58daa3de2889c6e30e35315e937873d18ad44463a386e30f45437e134835105f1434e0dd8fe4a1a31d04138839aa18f1b7c17c486b81ee1bb443550bd858e16925b4cb690bc942a61378394a14f096c1cb4f718dee3dc284ec637259d418607f83ac9efb2cec52c418f87fa063a694c0f9259d332603680750431278666488e2831f3f8c0c741a384de0ad20c7c1a30f661ec40c78e4d14e5254e37d857b0e41068e0d1818f0866254c22889e106ca119c694847f066e0a145b183c712c206943a38a791d2b2db4749cfc9047534a6233885b1002236c7498a531a0f2db474a823a93c3068c4a989e11a0d048e31c86fb0245341e6ba8451086611fc42d88db14c62edc538879f0e8e31ee301878492a729cc0d1895313c30cdc52c4953831e0d1c683412382464b3a395c2591add068e0c7834303461ecc3d882bf088209a417b86df1c9a2c4a0d1c1a30882063c63d81870e560d94932472b830e0d0c22882bf088210cc1348fef125e4afc17b839501ca234c46c86870dae096420b88db0fae1cac23e899f165a2edc4a992d713c131ee1a182bf088209a417b88738dbe29b2365c1c514cd068e0c784410686068c111818719a2278c4f386cb18f61b5c36e82690dea105c1ca46cb830e088c2198f7d08fe310443941a394e633440c7c1a3086634a41b2818f1aaa41843d98ad11572113415b909d104a1b2a84ecad1100220ac6b38a9d08d225840e18279062a41fe07c8242a0c30d9484e90611fc611446aa843308fe216c4008cbd14a63554219845108fe216c46d907ea13b35542198ad11572404c15b885d104e1b2e5398443030e1b2a84dc18724c942463d98a72a1131d94842c6030f0d42063c782c3085509d622082750e820e5a83fc36508d2070c1e4907d8e8e1e7a694c1a31a521ecc7f18a72875b200441583ad109934a669490619fc6296a817c631259d34a67f18d29031e3554219847f10b620048178cbd14a540be0c78d291aaa10cc23f8a6310b6236c0d18a73176e40bc0bd818b127224d45368a710c6a27fc37190359fca4b3a817c43308fe21746ba885b11b62edc413839b04b629645368a71056e071430189ff05ca087437186cd0af60a9438f50038dc61c7a0c7c1a30882063c3d98a73030e3db45894fc5838246b20c7cfe3031d3df642e88d5125d063e52d8f7d031e29ba7bec3352026217446a8433125f11041a88269125d3db6075823283471bdc0d18a158f6a43920d1ca15034603e431b92cf159603fc54941a39efa28546aa8d2908663db40c381a315862a9c54282b71f8a200c6b34fc58886209c3e2835d0d970e5412d92910465068e7e28a151aaa34a4219900308fe1ec43ad8755205e26044c286370d96105c5eb874110e22b2c97881a2a05f3554219847f0f6218dc365841717ae1d0c54b823d100e202441783a31569402e4008d66a0072854694885b10021d748018a7d1a2e2b3a801c7b510ba209c42d8801030e110c50a8d551a5210cc31b86cb082e2f5c1ca874104a6096c11e895314f221c415b900b03453db65318f7d142a296c2198fff1eda201c404882f074629627ffc85b10023db27f9c1bb24953f9608f90d29efb3df47e2c7b51ca524be1ca839b125e1cd436687989f073f2c11d4f7d86a209a47bb923b21693dde1a88f7584d20ab27b8c6370d953db66b38a529ec717f42cc90e89d0b04848be4e35862a10241dd4ce5823a38d2652cd45191e32946968cd115fe162431b86f70a4a224c6728a649acf03fc22c823c9a8b359c6528c8f1d0a00a41908d2d0dee18dc2bf8b790f6a184438d8e530e021e246a287550e86403405582b10a46094c97891ce9a8b02f404b852086433a146478ca51ace00a47b186f70c6e15fc5bc87b525660c8438d8d45259e37d26a2c7b51ca64acc6fa86db0daa351269ac6f706a234d2190c1df073e0c827b1cd2d191d3d7e0bf8191005500a623583650f6a36a4872875f1ad61e1c81e86ed0de2259c1e383c90c22007c849802903b93a4e0e18a669d1f3f2c23f4e8d8952151a743c44321793a166688c8e9beb29245788b1107ae37d2467c44d089e29f2081c8cf00ee040a612c601184939de52681b7146938d608b802a99bb126c66e4dfb94822bd40d68a849beb06c47384ded86d21cca340c681175137ae55383d7146d36a61b4873d1ced35d63a18a6e8b4b14ac2d248fd888223f26b7c367005535ae3a08780875b0c541d682369acf0fec6524b698c3a1582312c62516d2150a6a4cfbf1a9208c243fcff110fe10aa6adc44f0896) (ReplayFast.packedGroup 6 0xa94627884ca06b293c22183d715ee2c6c3c087890eca184a09fd27f027e429c5c880bd112a40d43d9901310b6236c22d907ca06b49fc4d789b306c6434405e8127206a18e489950d1888606441cd804d046540d631c89af136632842218bd7072e0e64028817f1fca3f3c12284690f021e242ef91070c26478c00c857f1c8635221b4c63907360e64868826f06d20d9c6259034a3c701f40f05181a52600aa5c8c13f06c6110c8c089e313ce2e44589518186c602f493f8895027e471439a84391942478c3d991cb10ba23543cc86cd161e275c4ed9180a3c7110c4d989af15fe2e465c891e31f7d2f3e292857b0ace1bbc5e751e382fe40da8e2cca11569429e09f927f06c6110c1118ac513022614568818f0f6628e45658ca11e162fbc5c88fbf07ae05fc561802b06ca24be234892e9ce71d0c5664c7f90ba31fc41390a70f8935562058cbc912b355444a8ac4827f0d8c6508a97017a49fc1b18ca1159a22546a09137056e03fc65e88070fe220bc18c86e3017a328456680ff112a350489b82b7088608c4060813f0ada1c6c3668e72a26f2aa455c843323963f2c89b50619fc60d8a637c1951d0e0e6c1b48c6e9fff06547e6440b9012102a7bec6e30e4107f640287c903f939ce21c82e71ce62092703c2ad056a01c480e4d8b9b1604f244ac33506662aa21b1c127253e29940c780bd06e20d8c3cd8ca5112a18ec23886fd238a29b244aca5b14ca113452c84390666294c44a8d751ffe11fa6bac7b1258122562268a59056e0ccc531914d20c2216c7be4363a53e29940c78a5b089a02f452c8439056e0ccc6ba8a730f66472c42d880111b620ac65e8a530c72478c1b1836508d23f3c07c879f1c0e0c52373c279078d0d8e5328a590872472c42e885b0f66296c22682b7126e24cc531914d23c23b943e286e70dca1c541b18f031e021b4444a86baa3c7296c532844d20fb41f43c051e188b627fa8e5c4510f6611fa3dec4650f79472615b82e2a14f0d7485382e29f9b17ec7e651c78dc628528e2c63b0dee14942bd8ce122d2158280cc6390af6406424c8e42a3031d0439e8c4b0af61c6a81bcfe5203318e496787410e7a312a7e3c639259d3dde2318fc69eeb4bc426b85609d2b15ec2b24e7b8c723f62739c8010479381e13c92ac9a83116422d8a9c985f15fc2904bcf8af6159c379866f25e21a3429f48dd8de21ea236ac6ed0da91ef63de8f7090e70f5c7724441857e0cfc17b41c1838223da139c44104e630ba190c45d06ca0f1c8d682758e8e069474a40bd87f609d405e8461064226bc4d98417088209a419f839514ca05fc46e46f58c2e0d3606980be817b0fec05e42aba302201205ec32104ea0d342328ac508e22a2c07f846b15d6105c2208371024e0aac8068269179e0e544398a430356406480e901b0cae1abc7038e751cf639b40928bff0c6e02f40088e730e8640da155c32104ea0d342328ac508e22a2c07f846b15d6105c220812704d20e544398a4303560d44134844105561bd47bb8e0690e70c8413a834d08ca35021a6c3fb06a221cc2208275082e09a41ca84191fde012c1fb8321069a26bc4d98a6502fe034c01580771ee921ce2208275082e09a41ca84191fde012c1fb8321069a26bc4d98473051629940bf88729eeb01ec47b4ded9fca23da1fbc35107ed35060c38a6487ef0fec7ba434d87ee0d348b147fd8b3e1d5c39e8dec8b4b49bc2d2866e8deb01b46a0427584ea471419087fd135e26cc37a51c5867e09d2749c45d1d264a5237ac2bf088209a417b86cd00061bd28dec6030bd146ee2718dbc8ffb0fdc3fe49ed88ba27b23fec7fd04e946b61b283c4a3031f24101427587f609d2674c06f19d106e60dc82f4a2bf1bf403a8fce9de33b3470783131de13dde8af806f03b538662678d1f8c62158213ac32106a2110468f8f750516121c56289af1366049c70c8a8b1a8203fc5d282749c3311041908487135e26cc11282749a3f09a415a8441090e2bac1348f75158a26bc4d9812700e238645218d1f1516350407f81ab1c0e457c0ed4d1f9c624604134844122be3ddc31a8d1f1f9d46061348441008a010c8c04d1fa5ca428c68f4e199eea01c46a2900d0882121c5758ac5024e027c0558afb235a2a2c6a080ff1c2a388c70d8e11075613b4703820f1c3146ce02180aca35b26bc4d9908096d318c45b450d381fe383285ac45d176e06dc7494c7b8e6a31ea840c6390dfa434c7e7501980ee01ec7034fc986ca1d7c1e34f7780de0782617c04305e927b615f83231ff603e43718c2f047921ce069802a87e7118c1f9427586ca2f3c22082750e7a27b237ac8730dae1bd26f8c2b5055a351603890b498af01c46f84c2f9f924a524f6d0810cde31ac14683c6925f074c92b432188ea0c8247ec75f12cd23661a182bf203121ce36e8c2e86430c841a182bf10e6088c220818f06e2049c219826911fa3fbc17b80e50dba1b5c1fd8f7713da09541448d4508a21ecc49788d311b21f5c23e91ad133e315a8d6c451057e0d0c220826905ee1b5c36e83d7165a247451a846d0de924be1348441235a065449751ad85ea03ac587501988da40628d2c0e505e944a60d583b8a1bf1bdc6234661834a1bf2190c8730882063c219826906a20c8422887b307f63ddc15a825500e2198446c87d719b211f451c898507ae)) (q (ReplayFast.packedGroup 6 0x48f639185550e3948ee135809f05690be62bd8df881d309ac07482f8a46f06c4652522f86d60f223e6c4950f9948ae225845115ed215e16b8856a44b1b3438d521b850a3dea3e6c06b0f9a2ec290cc85b167542c61ac87b12161481e90389768f5711ac3af87b90f55485e3e090b0a42b1ec47b85207883e2d8a8d1c6fb2595458e1ac83e722c546063da88fca29b0f4c57b513f8096468a204c36b16c50b8e204837305c544de3e09099880249fa746c25b2501329622b874f215e2eda1b6c36d0e76426264dc5891d19324e830861d207d314e25a869290cf219c974847897af1cfc3c44b9d889611f2596c455193527ce3d98ae890e706dc1dc92550475209639f866e87eb0134025839487bf04c46c9439d88620b920f2c1e507390b9e21882e685270e64028839684df006400780f0831f117411d413f88ba08f205ec13f04920fd41f2813f07ea49d40c783df027e0fd42338365017a0a145b18347078e09bc53c8a9d15160cdc3d982931dee1d94221876b05662e741cc426f827e119c1b28285078e0d1c5b180bd06e2049c412826f0446110c4678d4110e60c846528b05227e0cdc4f98d9290e740d44f38c5318d509be09f8467050a09bc1908a7284df04fc142834706ca2d8c1b88127242a0ab41598ca504de27ca412cab922660c82149ca530526209490a8b90904b10e442d91cb14c90a4e5548ab9226610cc227847f1722216a0c7c3df07ea063c4d789b3027e119c1b28a650446110c5eb8d4105250f7e1fa813f068a0f7a1fac3fb07ea334409f43f5827e02f41fa9207104a2a1453c8a8b146a0cdc1eb8c92904b481c1fa813f017a0d1c8a68ca115e602f41fa9207027e0d1c8a68825230221cc05e8825087204fc1a3914d1942110c59681ab205620244708b6d226e3b9473783a91d9a0a1c80d8fbea26f0cdc5804b2d88aa290c89b8ee523962cb442d5181827e0d1c8c0921719421ecc580514d94c645344124873960a21cc527514da29a3b9419b8a64a29b45345325217960a21ce19b8872a42b1ecc532482588aa2aa44128a37226610cc68752099f9640aa903c13f08764a6a1facfe3240e482409f834507e9482609f8461240f063c53252058df64b3a8fac2c501aa3fd28f6c44b08f1479e2f88b02a38b0b5c3cc518194861ecc527516d8c6245b289bca43066e28da899caa9225b1ecc55c50d1836206ac54d50a98dc603e419350a78bf21664830c4a90b7140de4f087a093cf26cc3d989e6a06b26bc3d989e29fff0b149494fe984ae09541924c8f9d0a323a739c52b1d1537d694a845d245d37ae3a787a285270d943a0873d052535063c7912c9a3716642fc84a90b6d33760e981cd0055323e19392e1052200aa641c78d1a3531fe025804d0735313e2de889e827f0fec09f4c298f662a725bcc5250dee159a4ebc5a10c4d233e2218191215120966f58aa8873f10c423f4369900220ac11b8315034a09e41e24241900a1f24100413f84821ed409f43638ace159429592408483233c09f8363017a0dc4093839f04822c144f189e7191e2c4c0c78c290c720da44eb88251c5a1bf48af817f03c1275e5868a4f163217c420b846920322bdc30983d71dfd090609f88cf06c602f40938241104b11a41b284430c721bf48af8fcf039a04644eb90d1072e313c129857b1fca4b7c3838b78848304fc4678d411bea0e7c1998363088602f409382410c721bf48af8fcf023220947f181e102ce3efa412c45b08720adc3d88443039e275c4128c7f2025313e4e789d3005520964128afe93af32842218e2d1a92275c4ed8191206d20964d989af06d1090609f88cf1a8237d43d88333056e0d8c2218417083a406431c8cdd1ce63f8c1208399072e43440bf825304b63f9412291e3104a3ffc5788bcf8af6390a412c439104a320a120c41d0c7239cc1118bcf048238b44eb8191189d33761b1813f1bea3504199841d119e18d4739839f0832105c221903507320e5c868817f04a6096c7f28cdc9ce7088c7f44cdd8c6a10e415b87b1048a39cc0ea901310b621748f088270dc60b8c66e80c1230140d6467813f06c602f4093876b0eee418481a811f048217a480684cf1c5a0644478907d815a0ac281ac635082e406420e8223179d40663a18e869fff236c8f08bb70dc64b3c5884bcf8e7a3fa44eb8bcf161d3dd63a18ffe9ce72bfc4d989af20320da26fac0bd238a0d8a6a0c3630886350458d8acc9a830d8c05e8aa1027e233c21c87c1112a1ec45628acb130226147398ad11586115c23f885b11b62edc56783698ffa18d4292857b06d21c1c7ba43698c6a110c44d80e701aa4b941b48c4f82fe3f9412248cf827e1ec41b180bd073e2254627818f119e44dc6a0843108fe216c4008d6719422a5a6a0c8cf086211fc42d88db100229f45688a3913de08f494a8acb159e03e4683c6e3205d313e09f839f017a22543d8836308862b145548b051516350421c82b701fe32f49188803100e1f144178315075e2bac58d8b009723117440088db1a0d0e7e3e0813f827e251c09f83630886049c5c8813f189e063c7b88e53256611ac1cf8df497232e441184c4fa4fe04fc1b18aff128e110c1188127172318dc37b85250af6224a09fc0bd24fe22541b1844306e2429c5c8813f160a2ae46478433031e113415b913f206a11e47728d9510b6) (q (ReplayFast.packedGroup 6 0x4cc507409985364e2c7e9809904fa30f204cc29b187a0a6c15282a727160be41848423083a0f1c9c7861f0132142c875855f084a357468c919b1801026614d82a70602108c20e83c7271e1264023878f0f1a094c3c2868f0cde126426b90f9014a420404c42f99fa610742118c9d198e1a7407e8c15271a0f1c67583a9011e43640318ccf17660be49c7c5110bba083c87c42f9808e400466586910a1617ac2af84c1209a0be413b538d8c92227c444905f0f1e188c214861904a6404466784990d6241ac33d868b0d1e332c66f84a119cd4e2e44e864918b119ee3c7878d04a6125c348866e894319ec2505389860e157c5e453878d361a7465353859a66282c69353839ab2282c6a15381987a31048bc8ba6a6ff32bc66b917917894df66978d1109ca2d329bdc6770cea34729bcc06b02094dde16d905aa6eb018c1838104a6e71b1417086d2820b1a740824549970a1524745534b889e10bc1af8479061a216a190c0a5269509063d9832082ef06ac81583d5048100fe0f58163007e05da407c2db101d4dc63288738908f211c86c48b986161a8c13f88b90bed4dbe0708546a2e700bc8b9536d806602229b5c05b011542563549094a6d30b6c131536788e21bf2953c451254e472a94cc1710b7d42f630e85b69fff0d7c91b4cf199e215927e4c3e51f9100a61f28028915700cc4554bef84462fba68bc4551a2d10261f684089fe705f47f94b1b88862c6a20dc03d083520c608d8ffe8dff1bfc85e43a390620e8a40cc06b103127fe22b89fea44f115c913464b8d2e192a8a5c07d25313e5e089815c9f1717746ea4f898c62452a466c49904aa23326dccdb909ea371a720c3971c773f5c1ca4e379f1238dc72083091c753e267c58f971f114d9620683c8a6c7184430184da9ea705ec7a953618b5e0e629afcd9309fa3b9a9aec44f13dd4d465c285648acf18643118566a67f18c42f253318c2a4cc26eac07d09b5372635a866e9b03375499f8d81026a37226cdc04f098133c661d84da8b4b14f467843df87be366c6c0813b1c2d0b0e33782c30b493e9e7d38db926a2371a9adc52d0ac5105e20b840d072d4d4e1299352a6b3170c26453578c32188c2b04cd58886335280fc59d203d3eb627e8faca6ab3d7c7df4fa79f4e3ec42728fb6a6a7095c17b535189c636fa7d3c4f109fa3e9a8e5c43323954d3e80682b298ff31fc85b534d8d9a000a7a9c5a11ea5233635a92f0897b12f438f43bb88ae23341dd5339a3963f0c9364d25a6723492984c65926111cae221872b07320e5c1298f5ea6970d6c0ae5349886634c29a3d0b30bc5463e129918e91e7130400a866e91df4d1c479833111dd4d1e19b833512ad0fd61fa80f481bb0374015534586ca11ac1e2501f86ce407a6f9c65d1be53d4e1b38f528cbf195c32f4d9b87be04bc0998d9aa68706fc10d4fb39f663ee42788dc2a6833adc1708f02a297452c2b044bd8d1212f2678c68919e14cfe097812b1afd3bae7088efd025a375a6eeceeb267e37740948d9aa67f04b40988d7e9dd7385c6e481371b010f7e70783df1dd54cf60338100a677062c0bd8fe4a6734ce46ee81351b354ce609c813b1afd34967758d251b254cde2cc8e8b0a92179299ac443044635be7f88d6f08553b7618583071db93e2e18583071f153e5e1898f96a667038411840bb8886088c33280bb19054cc630e856aa65f0cc47c74ced803233b2996c11325b10c3622c830c904b1cec412532b8a4a038c2be8542a65311a44f5532788a2113c54e5325822644f2991c45913dd4c86305818d044120fe31c846313710c36400883f109a08dc18683b496eb16645ba4291838e0a441e5531f831208ca73bc28d056537ee73b8dfaa5a31154968480f8116203c82d401fa51a007c33751a58cde005c13b50d18d1609da04cc025013139de8688e7684d709ac8d2531d81ca061411948fd88e223f419581e090cf112c4334dd59baa364c0948e0ea637083437e40258042006c092401f803e009409253198abe155428d472f84b2009c00e81dd079d0dbe397836ea62f1d7c18a83c9034a08fa98ac35f10e71154439531382420c9a988c405043d4bfe0c292fe881306f4204486590ca2eda330c6390cc14c3e0db8ca4a61b0724036821ea617010c10b4f6d888a3db26f5c4571bd527e607f89f8997b116c65e41fd88ae06ac0fe823aa60f1d940ee5305885e0e1a981c63116e94bfe073822ca5f7104411952f986d64aaa973c75725cd4bd62cf8626a5d71d5c2cf85e2a5d31d5c3b0926ea5cf1d84978430386060ed20e0cfe5038200aa971c5a102de108c313506b8d6241aa96fc57b0a7d4b46402884322514afe22a845d15ed4ae615b84350f8932a636f8ca8a2530d7c1ea9128a55b195c3458e06a5570fbc5b14011802200840cf427588ce0a1422e8b6304ea0f1a373c8d50f320b9641387c506ee0b9218ac803100e1f14417835d0dce0c521dbc35f08962e7497483b6a53f0f4c681529b8aaa467a94bc7b5081a3dc2433c3d310cd314e39f8c52a5231014159528d80460074092528187aa0ee2911c45324451cc639885a106dd49fe22e8d0e93db0cfc142846713d949961af8384a4af1bec38e5255867e0a142338ffaa06f114481b524988ae37ac3a781b1215d491e1af92468c371a5c30d524787a64baa920c7450f01) (ReplayFast.packedGroup 6 0x2ee219dc399084610741e284dd008e109c3c686190f16187c9c385e5067a1da434884c10d560c94244833b199e329c60f8d371a560e9c18484ff1a4e1634561433b89da13a4657938306762b52244ccf509da33ca1ccc4dd2276298433d914f220a16c41cc8cf3194e300c60f4399a27629842d8910509d22aec20a842307321aac9c3841d0ee2182c24486bb113a3f4c51d8cc7193e33f4507900894772b5464e8c1117ce32fc66281eb06fa11dc51d4ad580d6220c60a9009186129869c38a6109c6306c6518cef01fa3f4c44e876d15834dec35d4a61a70e2b521d9c2f918b2026426e82a705362b049c38ba30766298456accf3194e307c6828bb301f929862718c488767186430f85ed008e10542118691229e130488285b1073209dc7b683b31a02330c61a88c3980a2eec6be43b3882a108c1cc841d078a1cdc64f8c1719e60ecc2e48a608e6f4e1c39b8c11194e2f9c65f83ab0b920df456a473787521cdc6198bdd183e19d41be87251186436239bc0fd103e214c39b85c9180734ec5dd8bf08e6f0ea48778ad50ea61cdc6014ba3a70e137419e8ba31a56453c6798ca7183e34f42e390ef1cc62fc2560c29b054e0be404c84dd054a186430f80731bf2179c8ed8ac0a32313e427f8d089583109c20e83250c32187c2f38423078a31546208c4518d2302461e8c610752171c1848ac0a1f3315427f8c509bf30be462c8099054e0a6c6fc90f897331a445cc50f998a231146348c09187a13d434c80fd18923f4c882889d232231926fcc07309320be462c809909ba0a9414d8047084e188c211861f04a6161c8ab816f0056154405f91f118d24e04624869917673f4c33b91d685f3026426e82a70536011c20e842300de0be48b483c71766083c2ee8f6f271e476c0ef919b0acd2ece5d9809909ba0be48b4849918b20a9c152829b0f1e1e3412987850d1e19bc34a86ad1bf213e46244df9995e335c67a8d611aba34341d483090cee229c13e4bb3884e0a9417c867b0d5a026426e80470d2213042f582a722d210546fc8a0b11960bec5d94df99bf22ece826827685f30a9414d82a70132316417c8bb30cf6186430f90f927131d842f150f989ba011c5d9914f1ede16c487c4bb39892138c62642f989ba011c20e842305f20f1c2128bb3041e3dbc0ef90f923364e2427484f51a094e2669384e31a11466e30c841d029a3f3a87cc4dd008e109c20a84230d221304882839917a609da5d9d387067a31345d1c4ed09d232bc67a8d61270601ac047833b8ce6229a17cc2f9067a0cec33d433d867a138c2768d0c867b34ac27c8d04867713740238427082a187c32b833b1a5613e427f87631a0a349c212914f1416232c2dd82fb0e8609da19dc4ed18a90be626e8047084e10747b7833d19e6333c653833b0d560c9469b8309199e33cc20a841d08461dc43b68763091234fc69d842508ee2fc41cc82f88677049c33d8d050ee213d469f8d2708ee053419d8bbc867b4e1c26e878d0f16138c274833d0cf61da465183a10eda436455d88a6867b1d8c3558657008e3dbc0938427082a108c21287710eda0e6413b82cd15760cf46658cd31416232c17d433da70e1aec4508837067a2e8c23b8c6c9747327c67e8a0f08252aee339867526f635442baca0b1aed0be61be8aba813302642ba82f91a5d15d604c938b053616b465942f981324e2c7e982a719ee0a6c65982a519b60be4615878d0f1615d45e4830700c62efc13d808f0d2a0e849c68d708aeb0a6c15282a70132336c24c938b1fa633dc659878f0c4610a430c82530abe35a42a886a3061209f42ba83a920d635c22bac68b0e3d0be60338883074e4024697827b271235a204cd38b20be3f4c15382a50536107421182f90c92227c4448099078a2ecc34e91790aea2e8c0338f6120122ed467e8cf5151a157c6794ba38f1a18643c5861f182e2e8c87c8c352336307c2f2806b0ed240243558c30a3371e3c31184290c32094c24c86b120d619ec345868f183630b42508c32a1f3309c1d49149233515d68bc869d0aea305c5d190f9186a0ea486c919b84fa307c184855f186143e689d9011183d15d634e8f612206340489d901119e5026614d8649113e222404c86950d3a15d49c3409985360a94153938b05f23f4c3c6878b01322ecc8bc9189074243e48cd93918d624e362f08768a337417c7e9900923120e843c6878b23361da435590111a6d466e2e084cd189943e69c58fd320120a9c87c8bb519fa157c2d68cf2a1f34e2c7e9900920be023c5ec8d7b0abe42068088d3c97670a6c61e45758846107414d82a717660f1c24c80470f1e1e3430f82530cf619bc651868f04e232fc5d48be7084a081c0b385dd0ae92ece24c878f0c4610a430c82530d6241ac33d868b0d1e328c65b84a1197d026614d82a5054e4e2c17c8649113e22247e9878f0c461e3421486190f16094c000809917661264358913b0bc245a4835867b0ed21a3c1d090811946442c65f5081a2f209f418490811772442c5ea5081a63231825d9c29b157d026614d8099157f31340358c3c941f33cc0358c9e81330a6c1538099187a31141d48c688133108c20e829b054e0f1c152938b05f23f4c21380990646283c55f917906122f44356867b20022ee255fcbaf061632ec356867b2002328a507c27d157e2ebc28780a91956)))) (q (q (ReplayFast.packedGroup 6 0x40665b8f491ab2017428290f6809b18643488253092e1e3c311842920d610542118b990a12453c2d781e517020bbc65b804d1e91021e62280990566001420a84230202021c19dcb990a12453c2d7826d83ca0d445c040878cf61ab430c869104a6125c3c78623085241ac03e86730d2a09b40438c3c84db19cc33d8695198635ec6b0805d0a0a07ec2ec8105114a0c4c3ef8bd9178e00240468c0506762e6a080c673188a0264159867b0d2a001465380871a7a1aac69b8101113a22947e987df17862ef403a826d1a5614140fd8bc7001202345f88b7f0677049c17680b5182509b63b687710f21040633d869522b1021e45390a0809b2ff445a8d76805b00bc09b8088800b02643c6841d0f16108c1e283b3000a2ce464f8cf7182e017434e802d1a0201340438cef23ba229413687df19e6040435881f10ed2176c67a426d8d3a017444e88a51fa6417c3ef90d9099a06c4080408781322ce467b804d00ba1e3c31184290c32094c24b869120d633cc8ce8099167233dc026869d018e33fc04382ef0bb233e2063c69d1f01021e30c8253092e1e3c31184290d2241ac67988f117d600c4063876d19e9013627e84f119de33cc358867a805b02640028b39193e017460b8cf7082a108c88188211fa61f7c44e802d009a137428284fd09e233d46778cf317322e049b0914e809b2fb467f88f117d600c4862402d8766001467b8c9f182e440c7e9889d0d3a0bbc8ac8cf8800b0ecc04c878f0f1a094c0028747005a0cec6598c2b00ba42840f7881b10421f7c1d38d11092600d4045808726fa13dc24c8d4711ae0dc402683ab04da0e6433743ab8d4e094495d82771ada19c434587251aca21bc362854f1ad101360268b8b025215445e443a79966428441087df03de1d1c33d839917020dc446b4399996601741768b8b005e021c09481371792351c2a885550d6d0cee1d9800506761a6401683510732192435d84dd0a0613f4278864d0ce60e9c1d490a1103e214c3a8879d0756342438c8d228757453c5c0837111ae07bc56a43a79956328c6538b1f196d0e6644e88a3114a3f4c42587df2142304402d83ab03de0f6c08083711702328a19dc0050d320ecc0168747084610741e283510676304465d805b03de1c44387870b195632dc28186730d7a1e0445288f10fbe2f9c018808a86771a6402e90a121ee3f4c26e85030a0a13f4278889d05f21aec338833b06e2235c0f78c310e22308a19dc78f0f1a094c19d8b81234a1ab468c433b8e8e186430f85ed1a0a453c2d885af0e6d0be66958d0d1aba1ab433d402d81322d345998b2722063f4c44e881f10a6019c1d4869d013243dc35d84dd0c9a19dc33a8753167a2d5c2e3914f0b5e2d22002c3b3084610741e280990f1a1e2c002802d169a2ccc5938b5b0d3a03f43588fd30cf61da444e8b3d0bb6411c5a4402d89321e3c311878d085218643c58253005a32cc6088cc300b607bc358906b0cf61da43478ca30bb632fc0808caf05f21f6a016c05d005a1a543588d71186a03f40f788211fa61f7c44e81011a42298426e8505229e35842d885af1185040627e91b6805b017424c878f0f1a1e2c129867b0cde19c4347802d067604043b485db073104060808c3487331a7402e81010d7e306c6198c2705f2227a19dc02d0f1a1e2c6158d711a2235b40f78769006a022c2ed87db1aae0be64448bac805b1e343c5802d1ae234443b484fb0bb6355a016c78d0f16141427e8d211a1a176c3b44005884610741e280990f1a1e2c016867b000a0e6419d937d05f21da49c385c1074e13c427e8d04874f026455d8b40800b36241d38005169a2ccc7178b3c800b0e9c0028ba2874f1e343c58c2b186a307c60d93870ed21704266910f102d00161d381ef000a220c07e8d2e800b1e343c5881f10421fe43ef80050116170401a87691a412e8e6598c11194e328c0f7867723ed00b604c8d8907661a540168cb3166630446538cc309e21aac65d8ba30fb21f7c82f88a5151a3e04657876d197d2e8e0f784f10012022c5b7803500620bb46518be711e232fc33a8f81180e2274655905f23e22a34657402d8d2a02646c483b3005a1aac6b88b5b186a34f427880fd03de20847e987df113a2986004808b1f022e6c0188d7d05da23c4602402d813236241d986b7005a0e9c5938c2b183e13c48ce8a6095ab07ec0fa8c270b622f7255dc4dd01322d3459384e321de2cf459285b1229d00b634a91891fa6227401680991a5e34dc8278b4120ea13f42828d271a0a34ac02a8ab10ee21db469987919a7e1e4469d402d8d2a46247e9889d10421f7c40f884b0cae02645308351005a2aec5a6881709da13a435d8b3d11722d14339805515622d4255dc09903de13c41ed937d06e22e02016c0990c922d340f783db01160dc4016827694c32c9c6158c3109e2413a51dc7b3254d22e66ab84f116910ece04c82b287332d6c69e84e51a410cee5998ca709ca328a17cc2f9169234ac2728d0c85f30be459e84ef1a090be627084fb168102663c7862308521864129829b054a0a9c04c8c5905f20ecc1cc833b09321ac4835867b0d16283c2a7855111722ed46638c9f19ea33bc0318c18941f464468684f51a8522e645c8caf19ae309c6ae8d590d3a03f41849134917313e427f8c1b1946332c68a8d191a12019c36285511172) (ReplayFast.packedGroup 6 0x3ff482344c78cee2ea434088890ca21ae2252c0652305128e0f98878893f017c8c143db80be00c40fa808a8767313459584e518910ea662684f11655040683a8b4509e2349a064c6190c4615aa04cc8a722f10016213841d0846026400282970532032426e83a90d6a2e1433d83b307b62d3427b84fb1a8e04046ab43db89ba2e1435a8427083a108c27e84f909ea2d240808b44876713745c286b5084e10742118b3d1a22140c2828d091a1a04068108f8b0bb61292064c10101921f1c62c43ab8a9e35e21d3c7eb011904066248101000a094c1d343a9820231321d3c691189a0e3e3c7878d0932372217dc13b0ae1040604c810116550be62ef81e48203040462c41e58f1a1e2c35983c30ed10146028916a834346744644005987a0014064c099165501ae5a284ff1691001662c806b000a13c402e906c800b01ac7e9889d1036222462c80050342032424f81e51a860be4281904e83430684064c0c91a1a0796282900683430684339864909ba14147ac8d58800b01ac7e9889d10421f7c62c869d000a0a8c3bd81e50d760174339867505f6339c69d8d770a0645cc2848fe7172d09b627e8d0883cb00143bd806b1fa6227462c869d158101ae02e8c59000a0a8c0f285030a0a13f4278826d07f60e3c665806b19a50e3e8bc9009071e01ac68283998a9e3462035c06b17010e3e6a78d270abe2f02035c055084e105403542fb8ce619d46bb8d51163e34ea136ccd720120be20f2cc5904da0794803426d806a09b20f2c05d000a0a8c62c81e51882227480491791a322ee42af85ad1a0909b633b84a31ffa47ba0f2c0050546310402e8c590d3a001480481e504da353c09d82fb071e0e346bc8c010cea00c419dc6bd22de194a17dc05d201245e45e88691092e1a748c4878f0c4610a430c8253067635ec8358d370fd645cc0468b930fc235cc607889d20be42540d88c3100ea0bea19dc05d201245e45e8867b0e8e440c35b8c3100f20bec5c987eb22e50bee02e87e1016a35cc81d8c0f02ce229460087df00620222136cc590c92316402e81e5233a19ec35586ad22f22ef469e8d27220604ec60f87eb00ea01748b9808916fe00c405a920b17e1079602e900918b245e433d81e5113a22943ef917304da1ab417d855517790bee62c805d233a0792136c691172644342d68d3683cb0174804867b0d22015424b8c59000a0a8c3c78623085218641298c0f03ca1aac8358d731a6e2ac46ae88c90ede35e20f2cc0f00ba40248bc867b04da1ab40f282ef8e123d22136c67b0d6e2c7c6b941e597da19ec02a805d0d6e40e42aa8bd50b6a16bc5cf937f177a07dc3e5408f8d5a34ba035d1f115620bea002c00518b10136303819e800b31140028099009a01ac5998b3d0d3a19dc7ae8b41011e00040318b210d76227c444809920b215445a2408f81323d745a0869d0f1a1e2c0f2889d1fa6023c8c48b5b07424e420f2c67703431a7435d406b80d60406278864909e2017c8ce406b809a02641598c45000a094c0808ca300ba1a7403590a11fa6227487b85031a12456438b8d1480d734143c6878b1a4201ac2f086b122d219c43b484dd07420a02080c4fd0f8d032627e8b2280d71e3c31184290c323484682849920d5013662280990566013403580c904da00140d0816709e204040f2802f05de19d46af87eb11510bbe01784f123de43fc45281e703f61f7c40c917b00ea2f12136c1a10b6a09b20f2c0990566079433d86730cea2e5c6bb82ed0a7a197a0f2cc4501320acc026806b0192068408084f121910406278805f0cf632bc0fd8101005e2dbc1768b8111e232fc33a88c9113a229482f87df112e023466181270d5632ec8938c07175e32ac29c8c7e820332bc0fd810121fe0bbc33a88f1197d0686278805f034232bc5f387eb22fd06860d084f100be131c33d80990676148488f84f1006207945fc8bf51fce45245fe8c050ce61aac1888c0086770684278867b00aa0cec01881e517f2054c1768539229242dc6028b9f0d56132c600426d898e1a4402a8099098a453c2c48520834307ec0fa8bf8820332bc65b81fb0ce643fa064c04d00d613c402f8691188a1e340648101197e16bc3a2839303422f9a080c67b0d2a430c7c040c980d6013433d80990566001406486ab0eda1054211810104d90cee278914683cb00bc0188b60820313c433d86950d2201540b3820b0b6213148a785130202353c6a884cb0cea2f0403a8818820313c42d6889d1f0235e44758c0f172e14f46bb40c9809a01ac278805f0cf61a54622810103ca03246be41e58d221e342d78745072630140d0c03103ea43f4324410189e24542035c04d01320acc6228b3300d604040d085af229e13743b690f716b5068633d8099082a108c5ab86750342453c2d8826c834301ac26e85131fbe2d145ad83110d562d52080c0990d822d22043c05503410136348849701320acc622878f0c4610a430c8253009a2ccc5a0906b16b60ea4043810116921e1433d869501320d4438a8b8111e22d441b88b2522b207e48ef88a282031054211833a810f18643488253092e1e3c311842920d61e043c385af0a12453a026c67b01320acc043804d194e34cc02e82ef0cbe1c5c29e8d2716fe140c09b91d2809b021c622809905661a4424b878f0c4610a430c825320d6013408087150f0d)) (q (ReplayFast.packedGroup 6 0x20cc636808f02021ae419784a1084e10743c587e906020c9419186e301f2157c41a82db1aca34cc65b867926f11fa6636808f02021ae4419832f094225b44b285670fd21b8c33c89b705b62f349ba8cb6936f19e43c58aaf14ea4a544708809027e4dd461e496d90661764047810100920cbc25086230c321e2c2b085630dc603e426582dd106b2abc6fa8a748bb31764080483398da04043be88330cf51b0e30f86c290671ae419782a112da1cdc3f4cd471aca19fc16d8cb317920c1c0318133067220d4419902d0fd244c482d496d854225b465584ff0efa32ba4b6c6b90cf225944b68bc109fe1df45e2496d8d3a02624b2c32f0e6d132e30c841d028a132a35cc0051d7a322435c879189fe259235cc61f0c46001430c8c890d723dfc6468673065e0a84638937517561cde2af871e8d73001475e84e9191a19cc5fd889d054216b46384101811e31b4002873712da26dc0808ebd19122cbc640813b0f21040635c81010c92227c44e902d20be21ec000803323062d0235ccd471aca2d34697813b0cfe13ac35c49b78e0e4d5a4b6c00512da3f9c38389b71d7a2cbc6408b6b11d632424dbc2d917162e0c58e8b4b16fd25b6197800512da282409d89b7191a35946458d32936f282409d800505b63224640879180be37da39bc08f18da00143c88737141226dc64482db1ac928260028b2f05b62d424dbcc6d011e1e4439b832f12da04ec28190f112db25b46a54737800a1cdc4db8ebd168a19e4019887b205a227c35d869917e926de39b8791065e1284595832f0a0604ec504912b0e3d1cde3c880051912351c6b28b4d0cfe04ec019905b101a20447e988ad106e0ce418091431ad2157c3568bc90e6e32cc03f89b685bb00145ea82dd19192f5616d82d9171d233603f86b5136d1e4619784a1000a1e3c3c686890dc2233415744a1800a109c20a82f51fce1e42047cc59011e31b40028bd51d7a34243838d4f0d2e12847154bf58ee6354a2ecc0730bb12f9e3be8a1297bb1df45a44bd5811e31245ea8bd9800a30e25eacc6d09ea1c1c6308bd18d2e38aa4dbc3ef203919f61978005055d132e056931b2175023e636808f1a2212840028c7d1a2a0b6c311853f084e0cbc20a82f7155512863be8a0e811f188c29f832f18da0014265867d17aa1a4c4db808f09423af44b6804125f91286047800509ea28042508c9492cb1df4642408f802e0014213832f082a0bdc3c7878d1912351c16d8aab12ca137c38f808f0cdd26de00b86230a7e0014213832f082a0bdc3c7878d0d2a19bc4db8c8905b625924dbc69917a226da5eac77918d92f4627a8a0f0eea354a500c67d00820b6c50044cb9a96359427a8779002e3594002878f0f1a1a4c6bb84cb0d2a1a743378255196d132e0028c8d0082132c3be8d5885bb0b745b54bc3911238125dcd10f11912ed6346838e976705448d94baf825603725d6c00505592ea6022806f040e02b25d1c89f23dd2e7e0b58fed081a3efa5ccc3d9093522ee2a188bb20ad2e3666c8fcb1979256e20f84110729037616c895a81a3005c06880dc9667005c06c9120964f03340cc4b23866e0e7a56ac42f07b211f2560c0810569276e07c89da93f311841a08ffa93cf3b847a683131c45276e76e8ef093a7037c17a49c588ba27ba4d9c35908020ad24cfc45d1aa9264e08a8326930b1f041ac872087d310fc1f4496d800a3af416d8cd28f23109c3c8493989d2140c6da4017a4d6005a48ec60524a11ac63e086b0920f10fc23188fd86b242b245acd0326b91f1e226847e8f23001417b4667800a109c20a834105ed196e21f8ff6890f10fc243449ba6ba3f2c698449989e236da24bc63b11fa4d9a195c47106550b9e3b6860103ba0f2a12fc45913f1005e4ed80171326328449c4017802e126c24b89d312721b7c45a401786e244dc4d9865b0932005c24b896d04ee0b9c19b890704be3aec75c8ec109c61e444e2425fa26e26cc4b68337120e199c32d8499092e097c16d893915821b847908f150f8e3cea173c96d05ce0dc400b865b04ee3ad424b8ee70d0a12647748eef0f8f138c335cc4f21b90b9e1b891371366196c335835b068e241c4c2844d05ce336459d87b113ce0f441ec83d3123a267c3e3875f24810b9e19791371366126c24b885d104e274c17380c10a8a1c5c2a042e7856e126c24b82e70d9a4b7a560c49b092e164407085408f8f182c3e34abb81c233521f9c35707e52986052821691af10cc8bb48c388be0f1245ac0eb0a89205e2358fc88f8f494440b87c71389214e2bc9054902f214c45a8499102e13e478f48b5892e13842768f1291071a6c35d48539e66125c42984e31e2121e634b915890a7126478e48178932125c78647f989de1fe2407c4e11b2d1fe627d8f0c8f2316543c847cb89fa46ea3e3c499092e02ac28f47918932125c6b1401fa326007a3a8c67f101d1cde5df864f0da51c2602c81310a06022235bc05b0d6d1b067e9905f1ed6462235cc05f00662e3235bc03303de022a358c43f24f91a9e31786428cf719ec7998f2509d23c72347c68f1cea171c791468f8b8a170c73e46818cfe4dda33dc67b1e4e13b478d467b89fe139c78f433b8d3a04ec19d45d98c46186483844a18bb212822b8c1330ae11766444889f0bb1194602e81048c9b0c243e7456b826a01747b944cba216) (q (ReplayFast.packedGroup 6 0x13b412a8897071e0e6434683ab1aa10e661cc8a0e912f005c3c7878d067a34ec69b868d212520ce35284ed000a1a5c419833d1a7632047eb8bf122b220d6819905290671a9427f867d0bb209541c787cf1aa21a3450747cf853e1b1434b855122b222744578c410bee2e9a372c96301591a9633e85d904aa00146428d5f0cf21a94507833d1a1a0e3c2a780410aa21a1c6ae8bc51ab21a5c36286e5116240b49bb86c28dcb17dc361c29f19ad1a9600b8005190a19e412a878f0f1a1a347eb866f17f21a5472f467d84aa141427884fd1abe34ac5da8d0c8bb309545a48b5709da13e45a08bb51679023e00380050562188c63685d90e321c541a8835b0f9e001c62c86e5011e19f42a188330d861a92419c0490d4919f620a80431f7e4352047c08f0cf91f3e6368c590bb21b9438787ce8fd319cc08247cf800a30e461e8c61174e1d2e33c81048dcb1c6487c46a598aa30f45ef91b5189119f66048c3d188a445c62e45d9800e2eb22b3c3d31739023e0228207011d132e6ac84ff1a95128624284ed0825121667a837b1abd0ebe1d78c44882734ec1bd8cf287730f5c93f43af86f6319216ec005198e31d41bd8ce6857b001415e8c79192a0df45f142bda0e60dec1c08bea84a3001416e8c7516e60b8466f4101800a325c1bc8c04811f01bc1ad80ac800f316415e808f065e00140038081055d032e02e936c800f0af4047800718da032c33e81010772094215dc0ad008a08ca128c54f0d71040600287790ee61df409c867d077204045cd8cc31066325a080c54f02720cbc213841d064a001434c86bb113e040481683af18e1040634c8427065e105400282f500e604e42a7889f113a40b47e9917922060aec16e810104a2474482d8b9300024022128c251000a324464a83090d8a1c944ac886e8577001450582bb1ece15445d543b980e610145d942bb8c46186430f8a1309f22dea080c005185a323410691d117662e3a065c08f057a0cbc0038c6d0202032c3bc877d02720aec19e9387000a01241dc8c81194e1aec44f889d205a3f4c8e8917916fe2ef40a88539216d0ee619e8049270e0cbc00286230c32187c2768c85195e1aec44f889d205a3f4c8e88bb126fe284c180806d09950ec60028c8505b60ec2065c4a101950ec69c1833c8203023c15e800718da1de43b9877d0272040444e905f0762420466143b18cfa0014080889f113a40b47e983b11902329c8e8917922062dfc5de8c1f02a2010c036820d01590ec682f83b10b5a32ba1d8c0050b861a9484a8057080a31c45d983afa3a22dba15ec08f065e001c63680050ee60a841d882bd165e2d6c5a086790d320aec3be90dd169222742e1905f20c50af66368007011e0cbc1d882bd075d0ec6213841d204223321d7cc6d0ee61df40028c3918d2313462a8679112e443c5a342bb85762d0215ec50509e21df469542bb89da2f72065c77d0679023e6208c6d0e32001e6368c59000e1de409c4007906a31b404780cb18b225b461e805d07a2001400391ef113e2274452902d1fa61f7c3e784530ee6325c019826710f6022c1af92b910820ee40f8877d1ac1001e62c808f019630f45d18007057a31640478c3d0d3a094481682bb10dd001e00b8c6d000e023c2ec80cb12da1d1c3f483d1000a18643c5861f13922394157874f090a27044d187790efa101421985e30bce244c03e927f137a25247e685670232405449542bd98da001c04785d90196316441a896d187a0ebc1d8869d07a21e2c392874b0d7e22743bc84011fa635e457e87cf061e10cc834847a857731b4003808f0bb2032c62c883512da30f41d783b10fd20f44002878b057a0abc2428afd086611ec42d82bb06a22aba15dc2bb10990af634e80050d7e22744528fd30fbe1f3c37282bd1a9e3244019826710f61c24209496d906a31640658c6d000e023c2ec800512da324465d867900ba0a024b6c83518b2032c6368005136e01744b689650ee6325a4dbc08f187925b634b800500ba46247e9889d17da25943bc8c9492cb19e4140483596561fa600387e8820b0c4c03181048fd30aa462040cb98da001c0658cdb0efa351c6ab850105522d32136c26d0a0613d459e426d84da2d12065cc6d000e032c3be82a900d51f9e1bb8791a5722172065c0cb19a517663878cdb19a61764065c4ff019517663878cd319b6001463a8679193a1a743718619083a1de43b986bf19ce33ac44f889d205a3f4c20d910317d230540b382090bb201bc1f7881903b6333c2af8fce8bb322943ef889d1fa6227c8168cdb000a31d433c8c9d166a00cc3e7870910f647fc133441388721f8a09cc0050cf219d464a4101a3de1afc34c8cc280d701ac28185051a85023e0038c6d011e1c3c620408f800e0a749ab8ce319b61a5c0478255071e040466586890e3d04060028e2b18e9032e3be8cd6811f0a7466d8cd30a060a8459a400798da023c08085d91fce1c1c3f482a10c46186430f800717162e0c27f8be6800f001441a80071d7a1e44644400780720b640658d47196604e418484130672001c97b40cb987a474440887e7101a3f4c16c80392012001c0654835800a35a46488cbb0cf220ce8e8869d1c891fa604785d91fce31b438386b9800a30e46308c5923422d9a2ecc08f020217643f482a10d711fa60248619083a4c6c4dc80ac8d73) (ReplayFast.packedGroup 6 0x95400282f906520c6c5b98c75199e00e433c90dd113e40b4133877705b90c6e17c831b0c92227c5ec902d065210548d08b7720a62d8402285bd16f608c4892432980863da218dc0051a6e324467e867921ba227c81691d120a62e4c600804307310be66308649189a227482f9127174d040614f8007020201ac6368c5900ae023c3bb82bd06520be418d4329800a108c20a8395042e302451e8b2b03d22f7a18dc005063633cc6408d3b1a7a2fc441a8bec863704e400290dd113e2274816905f093e2cbc59c905316490406636800700ae001420a8423053e04043bb8396820331b40038c5900ae07940808777011e00146268c3918920ebc5ff4101811e107421180530b62130c32b81012092006c0b3901d0ee20f22080c00503ce313461c87d3165501ae636800718b2015c047806b053e0ea2035c005000e015c6368777020231b40038c5900ae01ac04782fe80d731b462c80570eee04e43b8870d0e2601ac35d889f205a00146208c3926d2317217fcc4d09d231420f2cc6d000e316402b808f0c4618640f2831d0635079600b8c6d000e316402b82870f1a1e3c12a82890cde1dc437d806b084e107419481e518da001c62c8057011e4d5a0f2c005056a1ddc09c8415029a455c15e8fbf0e261aec3498441113e012481690d504a2098c61c408f883a108c35a8b851f16176c1e4900d0df61ddc2118b850bb6107435a8f8b0792403403f8255071e023c3448005084e10741a382b520420ca408a9157057a2f7c6288c65189213d4263408f800a109c20e869326c60d1c15a832900920454056406b8d321a5c6bd4057867a023c12a800700ae0e3c346806b0f0904061d78c3880d7001c19e808f04aa015c1c7868d000a108c20a8397170a01ac30c878b0e8e45a40808ae10eca40345338a7f246203e49028ada820309541c7868d075e2f62032c03326d5015e00b83a5067a01ac047825518b2001c002878f0c461e3430c861f02023dfc34d81e507560bfc359866f113219c415e90dd00a6227482f8a8d166213346068b2f00ae019485983c302ce081c5d58ce520350bfe30f8623000a18647bf81e518f21e147eb8be303f20bfc2fa43ab811e0e94080861f0c46001430c8f7f03ca001c19e806b082a108c1d587470bc62b7471d87848757005c04783a50202187c31180050c323dfc0f28c5900d609543c7878d192e1acc33786710991079600285c10b86171464b81e51819040600b800718b2023c19e806b04aa00143c7878d082a18643c584230c3e19e41d5868d1fae19bc1ca86950d661afc2f1889f205a04045708add04ce0a3401e8ad30e9e3012080c01718b219e4003808f00d61e343c78255067a0eac346866f1fae1acc1d2810126b233cc1bc8bf08203040468043ab802e001c047833d04aa1e3c3c683ab0d1219bc35987848757001c62c8679011e0e9403583ab19f234cc6bb869b21ba0dec44f889d205a417c3c28267151a000461684cd0b8207921d5c00508461054003839718b219e404783a5067a01ac1d58413057a1a6c86e8053113e2274452902d20be1f7c1328a8d188a005c12a837b11562e5c6198b5700f6059c103802b164e02b21d5c00508461054003839700d631b43df8ade874b0cf4035808f18b2001c00286230c32187c6428cf50cf20e9469590dd113e40b48298bf91fae357c2428f8504c600cc01c8b4914260a7c7f38cd705b635621d2c005190a001c67a833d00d6023c12a84150f16108c1c78b850d121a346ac83971abe121457087970f0a1d943a39169201a2b4c6138a670882115c1d28a7f1546215c5b6433d80d6316419e8d0d02c200142de8c84867b01ac62c833d17b20eac62444898cf22f0a1d5cc4d0cf219aa19ec33d17b10e6600b8429083a02d40a28fd1048d0cf6047806b18b2001c636833d04aa0e3c1cc8649113e229444487df053e01fc5c286b50c461c5438c853f068e40748f28b3d03f61adc52281cb18350e663388cef00821c3c67e86971c510cf60358c59000e31b419e8cef0732331c00284270c461054386870719f20bdc29f82db15550e665e88cfc867b001c00282b518b2023c12a838f0ce201ac62480411eb63164035808f04aa0e3c19e8c49170a1ad4636837118ca3a2434380170f1e186430f876b104a179c1cc83ab008a43021d5cbfd17d2301434c8a008733187c30c85e7040e2f7a19ed20f189101ae047825518b2001c636800507321cd40358a0f067a0e3c389869280d731b40038c59011e0e6439a80050cea09540358c85090a0eac1c786890f2a35621d8c697206645621d5cd2b0d36391469584e911720014642826307621b0a035c3990e6a001433a850509da13fc0358c8109422d046938a0b1a661c3469b869722b2227c816826305b60a7c667406b89fe14141cc8735170a01ac1d58d4f0f0a1d9437d900c875701fc5c286b5000a108c213841d0a9e0eac5aa406b84aa0e3c344807f170a1ad428280050846109c20e806b16a2132c1d5c049053e40842c383aa80d71a5c28286c5091201ac2a88b2122b2227445785f70e322cd2244c6e304aa0e3c344829f0f9e1c7a1d5c6e51c0d0e6612a839919ea122467f84f9071e1a3467743998cfa176412a86a509da13fc27c839910660eac2ba838f270a0cf22bac68d0d0e34521d5cd510aea34721ccc4f909fe)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x145c4858e5703f23cd22a9c127002a0074056918e86e730dc1708c5a825b00540138fe0820b24b448a8443087e262c1ec89a6818b0e8412083d10366041412a8259078a0f1c09688af024e005400e80ad0ada0f4433486630cba0954336825322c20d1c1ac870b0e2a1b841b980c51d66382c34e801f116e142c75c4373824e005400e80ad0ada030433486630cba19b470d801f0a4a44ec81f8647017a0dca062c4dd0ada031406086790c92227c81682671f0a414c1b8855286e7030400a8027033e08b41b945538cd2197400a80270cda1b8487a819f0e8a396216ac5ab20f504b61e8918f018a049c00a801d015a13741e88255003a009c12991610e2e3b5475e8f270cf21a747148f0f1032142c78d410587a203040938015003a094c07c812d025604a416a86cd0aa602b408291610e2e3af22a9cd9308771c5c6ee42d584aa005400e825305aa0b847598d911d7a018c05685190a2a3b0475f8bf31d710dce493890b07b224a216ac255002a00746d08edb1e5202b403185190a2a3cec79a8bf31e2906ce09381b3025a04ac0948255002a007412982d51d6a3acc6c88ebd015a1c5c3888ec109ba3b0c3f48ec485ab0b8412a8015003a094c83e810584aa13748b082d51db63cec7948679020a1c447a242d58e2e1c2c76a8f270e963caa0d9c46908ce4a3412a8015003a094c7058e0d05c20b6470e8e0f0e2e1c2c8c78e1b1c2e387c056867903660c44709850b1c2909061e8825504b225842a9891f05aa09048d69345219e117c49d89230f9e24a2120c25504b2258448f825304820e5410382b084830954206843b1252090440b893a85ab154c1e8825504b225841298927115e22e40d28207119a0f1c1b982d50ebe24ea16ac435123e094c22e823b10061f1495c82d105aa248c472c3471d690dce1ba83731c8d233645c81a5086a247c093844908ce08ec9468923100603fc15b87c506ea380a45cc435123e0f44093825504b2094c1e290cf08d64a34491893b01fe0adc7058373133d22be129825507a20ac22a9c3d1115e030495b822307a2095412c81e7018a009c33682530742484c61c89cb116208c46c8840d025204dc1e28e0b1d7a072c24e85250aa522c612a8259045a08c4103840d078922be060928f0cba19b495b874504aa09641298ec705c20b647a38ef3045a1c5c1188f2d081a04dc1e282071b4522ae22f843f1fe122661af9280912f0f4c98a4889884e44f243fc0bd144d0a26002878f0f1a0ab48b0828904a103be00c800f01dd18be4fb823a8b1f18bc2c74875889e0cd47478d6690e3044c47b486b8dc6159242cc33120cd15e631585790c89215e0848016907318e441acfcf22be0eba2f3c5a1039e179a419c021003619ba412c4cf267d203e15f80d302364a4a3fcc3fd04351f3e3d98b8c8f4f0cdc8e540a18c661e9a04bc0a1012e00aa3cbd19721d519c661c8c370ce219dc0808eb8884b19cc88b8fdf050239b476483a100de059c21288190bc23aea3cac03509ee017441c4777816a012c00b472b9f9e1034118470f80da05148ab470d8ebe2d4a372c6c70dc11b0e02c887480cb07a403246bfa2f2423c90846b98d8e1ab412841319e5e388c0988da4895b12b407385408d67117440088db027e1e8407c86e3167d163e2c786448d4b06f40e380d08293052485b469989d6483200bc0171fa11a5600b88f28cfb005c9aa466f802e1caa161c017058519ae00b933a8c33005c99045f7802e35ba2f5c0172669176e00b8f5e8bb3005c41245c5802e33720e0c0170381170e00b8fc48aeb005c97344cd802e4ba2265c0171bd9132600b8c8e898f005c6374363802e0d8a250c0171895127e00b8e84890b005c7f24427802e3392209c01710fd0f0e00b886a875f005c5b843ab802e21c21d4c01716b90e9e00b9184874b005c42c4399802e49ba1c7c01718d50cf600b92e4831b005c0c64329802e4bc218dc01720290bfe00b926285f3005c85142dd802e424a128c0170cdd00ae00b802a83cb1a7402e8679006607948c4825101160f547ab91ee84a319e486541e58d3a19e48ca413980ba48040654101809201cc28584db0bd6143426040c98cea4dc47c0408f826241e2034c167041617748f1807d219a11a45ca806907ca412a038c13b074d01ae3fc880f1b3101a62d8820b13d1015e2d89048800f015c636877100e201ac0038c5900d2015c6368005055a1c6461e8777084610741e38c4518ca0bfc62880790a062cac0a5938f22ae30245dd8bde80e3001c62c806900ae31b43bb81390ee230f46228ba7235631a2035c06900ae31640038c6d00d6001461e8c39188a2e9c33c80631fbe01c2035c00700d2001403582b080e31dc4634406b800e01a400282ad00da001c02b8005082a108c0a59157072a30e46228fbf17be0de452e4069800e001408082b5020201ac0f28c6d000e316402b808f085210740388069041e029412882f9048e0322034c071020201ac0f28c6d000e316402b808f05ba094403482f98d723102034c0051766313461c8c6118a2302433c8069180d094620e861900e20794636800718b2015c047862308521c342b18251028a091a128c005084e040420a8c6d0e0e0bdc035889b04a10b760478005084e188c20a861905ba1c1c38682f70ac60ca494d825184a22aaa16ec071011e) (ReplayFast.packedGroup 6 0x2274130905f0a161294769427b824e031423383ef074211a48c784dd251a09ec2858373223a3c7a1b9c69d0c9222747e990d92312018c70a427b874203142348467024e164c26e928d04f61a74324889d1fa6462403190011c2509ee12983a11d82386c78980630b7a206c13d80ff129d098626e83cd00c60f0428d871706e609821e6c25504a63acc76c8ed102c316f40b043c18cc6094c34e91891fa6227435e8e270ce10e4612a8015003a008c056822f040e03b46e68dd31bbe37640338bf31bc10dce031896484c309541298eb71d663b047058ec300c61092120c3790249031609683ef0076049c12a801504ae096401183a1078e0f1406280ed16ce2d942158dd704a6374400a876d1bbe463c6f081431b960e4410390e082870de482981f91091031612a83ef04b20f141e3803b024e197400a8257003a19b401183a104461d943af876d0ed645848c7832f048217ac215874504c208b40788373018a050a1b9c25504a6137425483c106e63b3c7598e491d123b421e0cf011d823c4c7448e548287020412a8259078a06941e38747024e005400e80ad079a25841e0867b0ada14e40a185b90fda1fc430a880110c2190c1f68945031e26d21f6d1cb13c50f064e38a3b13410dce34e84dd09520dcc800917086e73be475c8e811c9d098612a8015003a08ac10385b51ba6377c6f080ad1bb21a7426e900117e5090612a8015003a094c20a8c39187a31647df86790d3a081c05684dd0502400455f850b189104b61f7803b024e005412b801d04b2094c0118de518c63c1c6328ec701da0314337812d1de60904215822b1cb20de44ae8337130d090612a8edf08d2119c94681051c4104b6011801507de0074093803b1bca03b463282551dbe094c7638f0718c6095c12c83a1068e04b42348961231e3cfc21580ad0d3a08ac26e8e811cb104b612a8edf04a63b1c9468e2100c63cfc33c869d1d221aea092c94101fe25c2082c8ef060e25d2062c223115500ee08280c50182009c336825906e61e2c01d812512f6248c31b8525025a189c95b83ed17ca1272092c37301820314082803b0482049c1298333024a44f41e083ed04c203fc48f894b0c6e04b2130c0c104c2383c154843a878344f423580c104aa00740138259078e0f147088767025203fc0ee8d951162247a092c46b04a604949a08ee50e2a3dc2092c46b003a008c092911b07820f7637b8ce08077049c112928d00750dce082812706e608d494680c50182005400e83ef1c223bac09480ff1b2a248c1ee88b101590f762bb897a807700ec621842105522ca21b9c0c106e610342348231123d0dce0828241018a03041298373044a18e47ec83dd07ce3adc16c83591dc90f7606083dd125204b44d343dd848203140608337085a04b41ee893a885b094c6f983ef26810f7612a825907de0f1c3a38a3a825b1494116812d0462105486b857b20ad0dce12a893f123e252c4aa83330446401411889450f6610544a692b70a1a1cbc3a392a6820b090406280c1003a009c12c9275049204141b9891f1296088c1188415129a4adc28681dd255504161f3810486e70f744d389d506e61e9a1eec3dd136a10b43d88579135d10b612c83ef04e90f762188337089e11e41b9c85b1002113c12c823b034a4aaa130ce0b05c23872120c3ef018a049c0d98957048211a449e928d01fe3842120c255018a3b3c1298eb704b20e841e383c5048220348168fd3113e436477d916909ba47ec7804241807221ec78040c587a203140d9c34722c104161a29160818b03141e8812704aa005400e825904a6041449e846912c20f1c486824112be06cc05689b284831d1c12a83d911de257440b8a3b12dd0416062895707a2049c12a801d004e096411a80ff251a0904486826112be0f644ae8105078a0cb698383c684c32e945d38372848303144ab80ff024e08d49468ba5174e09041e880c104c21d94196895f06e7117c7f8843f12410cb61298e0b04aa383409388ef1c1e1c5c3858e171bba387c70d80ab079a19e41888e1484c3255c12a8259078e117c235895f0f9e25ba120c0c507a2095412c824112c224f413083c708be11ac233895f12de1f3c4ab426187a20954120825304c202ac1584261818a0f4412a82590482258449e8747024e094c1308eb31db60994409884b065a255c94690d2865b09541e8825912c224f40f382570742119c5b183dd034a113c11d880911c20cb41a38324865b1b8c38287a312dd098600e866307a20314120876509b6095412c896104ae0e841b9846704c209f607c86fb065909861e88259018a0e8412a824112c20074331876509b60dcc5b181a5060224f40f382391002216c13090d904fa1a7478f42618cba00541d0881b103e40b442583dd085a00e4132828f04c23e1478a8e571e8e16d4261442d84a630dc2338c391fe210b41e88259089e11dc13a847f1d961e944b7447784a611dc4724373927a049c1298957251a03fc70e8e151c163f5486c424187a2049c12a8015003a094c83e80c50367164c4b4410584aa205c4b784690f9e24f2062c3d10182005412b802704b2094c12081b3018a0dcc2a985ab05c230e421581050b123af42a3813709523644096819b0a2e242c4f88e468b57030400a8257004e096462e842b020a16247948547026e12a46d0812d0336)) (q (ReplayFast.packedGroup 6 0x9841589161055e0f441f780a90f6a24c433486630cba007433685bf0d2a16447e684db0cf626fc48889c713123ffc4cc42b18efa4582126c24d1de509863bc9160849b044401380150332392c1298eb50702249a088c111036b0fec8b04111a42e095400a801d004e094c0d981b5022245841268ef71d9a3bcc75a87730d063bd41578eef015a13745f6889f113a2f0c7e98ee7220632d473788191dd10936481833712d1044608883ef22c1044690b81b3131e24641ec8969049a266c041835f022226041308791173909f61e8916084c3112c2268261022225ca0dad1610cba19b43a2801504a6008c3bc876f0ef60ac40da82bd01e209f215ec4dd04a612a415e8f9b1f263d947cc86850b7a2cda15ec8ef0b12469a158c25504a60abc32e801501520ac40a880e1028a13047718f431dee3c647988bf71c490ac632e866d0e8a094c13ec22d0b6a3b2c6f48f431dee3ce478c82d9181509ee09f90a925290986227844b1285097637c83248223095412b846d02210936217843112b9020e4c7899b1232356c4a7842f15aa0d7c5cc81ab24fe216c4ee89e30eba0c34041898084831dd44b341ed8b120b2a088c1110645077620091608397095c12c843d26a64d3421541b584aa005400e8253080a018207dc1b303ba06cc934865d002a0074013866d036a10fc0cc80fb0c0a18343a280ad137609040e540fb83661f0c35381b324d207b41f580fa83db00540d981b5087e009c9348199003a076c126848303da242a126d235036506d60d987c3036a49a432e8015003a009c3368593015a48e43028745033e26ec0e582e7200a09064748085121506d60d987c3048248740da4241836609040dcc43d002a095c129802306a606e49a94241836607763e1921e836706cc0ee88f924ce26a20eed269002a009c12081dd033e093495289ca849b07740d988fe83bb09341208433036649a4302927b24ce239c48481dd07b21ecc6988b9910b624043148b74849b06cc1264241926206cc93388e883bb0054013926903ba18140cf8240849b08e447a424191fe3efc20689eb129908e63df858483bb43b447687bf0d4d06ce2c9865d002a49a49288605004e067c3368745024e007405689bb039602140d941cb84a6438c4c6406b80d63e9a0dac62b2452088c9348015004e19b49108645033e3f8424e8fbf082a11142988626836749a448b412d880a497207dc255003a009c12c845f065a03ea092c74f10e503ee12a8259118503163a7889880c302b4157404d87de1e1201dc2d91241007e0938255002a007412c825300460e8401d83ef018a1cd4096801f009a0f14030866f073603b41038dd11ba602b426e86831bc21924140889f000238ca030c25507de096402683c5003e04b404080c50e6a00ec0938015003a257403092dd12c202b407d812512e20adc199813d0fda1fbc3f8882b104e21848b08359130e4abc22686cd073e0c643d886e30f12146438d412587de007c026803b025a02044ae824900c103ee00e802701f2441a030c25504b20f140d282571282018407d827d1b1608e207dc25504ae0cbc9264061928209644b88125056e1164199813d06d21fb2026c01f025a0204062873507de00ec129845f08d611a42338417130e26544a0812512e2257419b8d8b1979007e09680c50e6a0fbc01d8127002a009c129802306e2018405580fb01e2007c02681b3081a0b9c0cf84a9245906ce12a82590eca0f1a026c255002a009c12c85f9033e0b9c20683c70bbe0f1200fc12704a600ec1f780c501f604b40308735002a008c07880ab06e2095400e802704b214942bb801f036606d40cf8235095216dc0ee92790c2a433c44987070f11007e011801501e215dc05586690cc6197412a801d004e19b412c85170a2249e48b0804d05ce10341e283470e16007c883404d802a02ac1b88027009906d600a802301da03c41118371004e214c0d9822b033e12a42db861f1fe211a44a741b380460054078852501da088c12a801d004e19b412c82bd05ce10341e281dd0c72189c639849c81f737441bd8dd680c3049c00e83ef04aa09640968015015a258406280611ede081c0d982530e6a049c32e8015251a072c0da80ff129a03ec4a741b58cba00544be898101f716fc42984c080c30fbc12a8259025a049c00a801d015a2584062803b0cc6093412990cf251a072c12080ff01f6255c8a984db12fe01841bd825d1d9e39c477d81b50f99018600a825300460182120c25307de0314093825504b2433c94683c508be1124096803b002a008c49e8945127e454c120837b00c33744030857b01e1090675b87e71675072e708837b1c1504b61f7918e818b0fbc12a8253056209841d0803b07de04b40628127081a198c32e8255002a00743368023015a09ec0e5821b22a63f5c26d8391048203b40c387448483374c6eb8ddf1bb637346f08dd909f223420e5c261024e005400e80ad03ce0e8401d83ef018a11a4233840d0cc60964129820703960e5426d824105ce375c6e58ddb1ba20de442342e7802a008c7df80ec8483049c946825504a63b3c7598e0d0482392213dc255002a1db47b783ca84c30fbc09680c508d2095400e8027231e02ac1738127018a119c1f783a108d245848c780ab09ba4a3412a825304f63b3c7598ed71db238340a186491c92) (q (ReplayFast.packedGroup 6 0x23a04cc5ad1e4501b60058ef501de379c027814701e2369403684dd09fe3cdc15491051ede1c3c19d8f0880db01b40058ef5028e013c34e86790d7a227c44e902d1fa616b4791850b015a0aa478490531ec20262078c0ef1bce002c77a8147016a0bc47a4804f0d3a19e407c8c6718d20174019850303ca303c3288f09113e22744528301205a3f4c3ef887b04ce462404582cd05be0b5c1af8453216e1fcc3e287e30a6a210c42e8311113211e479181a503e206c403c82471e6e120428485d715f103be07c800b01de369402e8503026e25e409c40ef8d3a19e40058ef500da052c0778f2309d203c428b8f3701560aa478488d11d0239f472d8167103103c6024800b1dea02b41548f0901e23cdc8828f6f22ae0cee7a78e7d1776396a078c69d11a23a0404c40ef8092002c77a814b00da1a7433c8c6718d2157c2858f4d015a12741548f491e121a240338f3709fe3a0499e80999cb6081c73e4067a11641ea005c0ef1e460cec6d28f4101e2388c2af8f4d0612002c093814501ba379a005c00b1e2e0cec6d280ef1e4603c4711855f1e9a02647978f410092142c039832f04b609e43d6806709fe3cda078c33b1b4a03bc791800b1e2e3d0404c8f2f0a160c1c8bc8baf026620746f388371fce0ce4057c2db1e9102667a0869d0cf202bc04c8e228017002c0788f2e8017002c71180ef1e460544351858f09ea3d02147c55f1e4505462af8f4c81e3002c71180af81de01062a88f22801703bc791833b1b4a01cc197825b04f2018c2de8de70086010409381331e5e143c2a78f4d1e821eb40058f36808301040578f2f17ee3d02057c33b1b4a16f46f3804300c603bc791854f02a23d343519009103640b4340828f1e920b3429d80f1015e1baa2dec68506d30b6409580b106d10cee7a085bd1e2e1a14019805d01de3c8c27e90830676179c7a645bd80ba03bc7918f410d3a16f480491791e9a157c71145bd8066206c7e9902d0b7a474434084dd0bd7379c7f38f488bcf153c79745df8a9e3d322cbc13b225d03be7a090971e821aa4197825b04f2137427884e909c613b46d28f2f1e2e3cdc2cb80ef00921eb48e8806d101a388c7e98bbe81df3d04197825b04f2379c84b84dd09e2138c2768da51e2e3cdc2cb80430a721eb4077826f23b211142d88fbe8b7b19e444e86bc8b5745e4711459b90ee2fea2cbc6a902a205346f38e2305b200e45df881b205a21ec7a0458f9c563d02033c073065e096c13c850b1e8202b433c9083055a08340338e7c8b0b1a5c12a813b0a061a8488a86bd1e46016c4528e7d0fbe1ddc0468e5b03ce07dc6f785dd1e6d15e60fb81f11cb61ddc73e45538b3615a228cc4c1098614bc2d386268993189c2eb863d0c25129e2d885a4894b004c00781e0893b19fc1328d1326e5120e37890e488ef1ed43058a1507e21d7c37686f10bb21e0a230c59126dd0ede21783b687d7119c1f54449885e2e6221ec4f50f9510ee02e917286ab0f547ff40e386aa038a0eec35903b910b631a85e6884b004c419405184120142210c4e90949105e3db870c88271b6466642e5886a0b921d6c45307590e8e43183a2880f017490043ed88a638d21dbc3d3076d0fae7f484c886c718c41b143cd888619f2161c4a105850f162178866878710bc92342e3880e0b8a1e0c45522510e561f8908886471ed41e142298afa14344368229044e1364068802b096e417217ac5250afa30ea13ec631240909660c48f6c8397113c59141b9a236215c89e41b3857e32a2071c0e3218d03b620689ea8047008c0e580ed087a0cbc9a9825704a60bd40dc80df01d625ec12a832f0366118c94682590e0e276c19142599dc60c1c71241b9865e095c129843d05ea06e4071892c81db008c19780ed26a6111412e40ed8396008c12c86df01da25ec19a88fa81db095c129832f072a03b212cc02304b209f44d341b3865e1b340018ff104aa30f463683090e0e06ca12cc02304ae094c19783c505e9072e011825903960cbc1e09353078b111449443c18dbe269a13ec0eb1251072e011825513f2072c1e2866684b3008c197827d0cc6197412a82570cda096419780ed044611149a983c1064a104c1e2c70718d90f0619780ed088a095c12982f501d60934236894b086609540da89d4872b11144e941b5836a34c2011c32f242e008a1c8c13f06164a521c0c40503b50dce1fd80fa8047008c4af43698072421c82d434186be4c3a196c9db1de20c8e70f83091c190b9e03390091e9a440c79e42bd889e4a7c59642b187a60d7c982424d84aa095c12641cb88c20d040e54261899e1e5a12ec0ed12510936237825c8367095c12c8c5f18c210aa076c1b3126a1efc2cb892d01da24ec316863f0c0a24c2076c7bf0b1e247c22784330cba00543d992510d661814306885b098611fc81180e301d906d642d880111b609ea0d9c1b5049a11d41fd81b31269093649a8015003a463c2c980ac836b49a449a41998f7e2842076c32f0047008c01dc40522c1008e00a8023022206648b080ed07f600ec130824d12420cdc474403b84a63b2c77b803b1bd106660888255002a009c1298023024e06d40cc82b11d963b8c77b8e5d124200f416c82db1bd23d2c07a853b0a7a3cc478c86850f2a129c6d38869028a3f4c7a191791c490ac608881b5004e00540cc825504a6) (ReplayFast.packedGroup 6 0x41ec4f38e2300c6399a027c00d007a3c247a08e611cb5010614f8ee0801b00f4784803700623bd47a08e5b0d361a7434b8f231dc23d342848297172a2e1414f831d1d9239f42e08da5201a414c02d81e902c60e84006403d80623bd47a080b100623bd40448e5b00ca3b2409c81491b4a017401e804f1bce02647a7841b101a20543ef802d22f63cbc71185ad008102663bd8036807b01947648f41027205246d2805d1cb600f401b803102a2379c04c8f4f0d1a16bc26185090a263c8c79788eb011e101c016409980ba396c01b841b101a20543ef802d1e5e144c0a1809882a301947648f41027205246d286791cb605447a788c1083505467a08e5b007a00dc34685af098a130c29c85091e5e3c8c036808f1c45052601882a91de904e60328ec900623bd409c82a91b4904e626e8f4104f2017427885031e463cbc0a1804f0a9e379c0a4880d1fa604e413f4149806e396c20d82651e9e0efc7a44143806e00c477a8c6718d226947a48143059a0b846f388cb0a72054c32b826f0a62175c26d41439e82396c01e827910f620347e9827f0a9e04e62a889e680cb00c41518ef480b301cc79784e91e4500de0188ef500b23c240328f4100623bd402c8f0901623cdc01b8da50a0a396c33c8139231a3b8209cc0311dea0164095c29d1e1102c634e8089853a3b8202cc0591e463d0479b80371b4a14140188ef51cb6022476481e51d02050c770869707423d3418e900c81133d0479b80371b4a14140188ef51cb60a5c77087eb178d016672d8f37006e36947a0850500be01647848067a30e0f6a02ccf411cb63cdc01b8da500623bd402c806585463b2202cc1f70fa500de79b80371d9201640188ef51e82396c14f82a91dc23a0c784405980623bd47a08e5b09da13fc7918f2f1416153c7a48f4d05523c241d89052806f00c41528ef480630194791803100b23b2402a80371c463d0472d80890a2e44147a780b11e5e13a403340b1829a0a9c14d8f6f1e123b845dd8e7c80cf3d040188089220a3d3c33a80651e461a6c35e889d00620164764806500ce3c8a044c03100ca3c8c02c8ec91e823cdc2768649113a019e14d85ad1dc1019601880591d9200dc7118c6718d201942ae85a9054e1e12032cc690d22319c033403180b23b2401b8e231e82396c6338c691b4a00c403280b11e46022426e8505229e3cdc2d3907a811315446d28ee100ba3d04797813b01121f647e9864d02a102c66d280651dc23d0472d803109e202c42cb8f2e81633d0427880651dc2017472d803100b23b2405881391e92303c67d88a5026a04aa09cce5b006201547a08ab11a163cda058cf41006e388c02c8ec91cb600c40328ee101623d3433982ee81631a7402e80550612420c2b586731bce3d2429e82f3029101967a08e5b0062016476480b11e9219cc09c8f4d0d2e019479184f119f6017c35e813b026a2294797812b9bce1f7c8f8917f1e6d01967a081391e9a1a5c0588f490ce6016476480371c46396c09585510d7a3cbc45287df00c904e60588f491e82016476480371c46396c14c8f09051e13c434d892507b502c67a080591d9202c43ef88a5027247a4797414b8b5e453a09cc72d1eb102c67a080591d92015472d80651e5e2c7c7ac8ab11e46137479b805f22fd0196281813b011a07d414c8f0880b300dc7118f411cb600f400586791dc201646d280651e921a24058889f205a474443d90531bce0b34784804f0a7a05243728f2f0b0a3d32058cda51e8204e40588f22827336947a0812b0abe04e2032cda500163b847a0803d04b60cbc3408815205a1f7c44f80b11e4604ac71380650d2e39f47a691c1240504ae28185511e5d02c6278824e80b33d0402c902d113e02c409582f11e4504ae7a48f410abe04aa058c00b1dc219e46338c690d12282c7978bfb1e461ad40804059a3a221ec3408de7059a3d2429e90fa806f3d0401b8ec90cf202c402c8da50a1614547918f2f0842443c5fd40598162137401b8ec91e82396c01e8059025e1b0c8fe814b0fb61f7c6f38f49205a2294344853d10f60b343728139a2ea3d32058c0371d92002c7708f411cb600f4058830106163d3409c8f490d0240b444f81eb1b4a04bc0a541eb9cb600f47a08c6718d20a8462b8f0907420bc4791911905be16a473e8f4f03d6484a178c67911050b7e7848f411cb62e540a18f3682973d0401b8ec91cb600f434088150fbe002c77086c30be6322c2828e7d1e462e5479b4139806e3b247a086791fce0da46f340b1975e379c7f380b11e923c8c34082db102240b441b889f067204cc797854f025721e47a640b18d3619e47f38f491c8a1a0201bcf411cb61a4405880370062379c6d2829b1dc20c1c8bc881d10423f4c4598855113a052c79184211e5e145446540b18272369414d81391b4a1a447a08ee1060e45e440d881d10423f4c3f288b310aa22740a58f2308423cbc28a8a0b11963d246f3812b0162456a0a5cf410d22319c63481010d5a192c7a641398d2201547a08e5b18ce31a409780f103ea07dc7848f3705323b848bc88210fbe1c243298f2f09ba13c428c854d1e4503c607884dd0272051e791850700e23cba09cc0f109ba48443ec905f00b2460a078d2110fb2417c35f8ee1025e319c634914f206203bc7918cfb08423d2429b8f2e81df14345c2408f89d6)))) (q (q (ReplayFast.packedGroup 6 0x79c906402f84a60034016838d0fc23d24339800b09ba0a8c77a93751c461ddc73e8c0f113a417c34e91cf0b623cdc2bc8a8d028d00b634e800b09ba0034784803903ca3bd47648253005e00b46f382ed170223c47a786751f024cf444e8e7d20be1ddc01e853902a6473c65080f2807b137404081312022023479181fb0a123cda017c69d0016137400687d90fbe3f4c45280fd1f0239f47a78167050623c47e08086805b00bc02e84dd005a22a402040399e12020419780391bce0acc017800b09ba0024791805f23fa3b2401b807700f6388c73e81ef01e100e601e8039001301fc004403d865e020415940399e463c24027803700ee01ec7118e7d025e07bc01c803d1e6d013e1978ac080833cbc2898f36806f00c477a80091e461a6c12a800b09ba0a6478480371bce00bc09a9078806f3c8c34d800b09ba00dc73e81ef007a128c79b403d8d36002c26e800d0a26129c7978f49124a1a6201bc00d00a6059c3bb802b1c4604bc01c8f370b62082c01b91ce80733c8c34d80810016137400685ef03f6148404685390fbe0a0c4528f811e9d00c60048f230d36095400584dd001a319c01c8f4d0d5e0c7414e82971e123b2401880331e6e144c797808f1c4600f409381371bce1ddc1238295217500f601993008073002479180391e6e00c4095403980be002c00685b10a263cbc60388eb0ce6379c2d28f48806307ec3e982971d91002612a800b09ba003428485071e6e3cbc0188f4d0d2e00e477a82971d9200cc71388a50fbe1c24711829d1e1207ec35b80091cfa1ddc6f340398016141c79780310a123cdc35a84dd065e01c412a800d00a607ec0f88f091cfa059c5d083bd00560a5480e842725c100c600585071e5e142479b86b509ba00340188f09053a3bd403881f11cfa2e841de855b052a480c7e740318016141c79785091e6e095426e800d18ce07ec0388ef5052e0c74764900d0cf200cc1d092131e9e0a0c0188f49104619246f3889f114a40b43ef82670d6e0dc473e8167183900c634683a70a66156c394400b801a014c7eb8f4f0062002c6d280391d9200cc7c2902d113e00f492d8f4910f23d3432484f10a06179c791403d80723b24018800d1fae3d3c0058da500663e14816889f102622fc1bd85b10192141479b4039801a3f5c01883d1229e16c43c2400b801600e414d8ec8807300f479b800b006200347eb8f4f0cea319c634837b008200e4409902d117e227c46480c91e4613fc2a48f2e807300347eb8f4f06f63e1413180391bce0a7c7f380af1de901060068fd71e9e00c41bd800b0cea014c92d8f490082098c16d829f1de90106006805324b63d2401e8f3700163f5c7a78811205a214444f88c910f23c8c7a6829f0abe153c77a8e231e5e13fc2b8403d801600347eb8f4f006219d402985b1053e453c92d8ef51d923d2416d837b04c6204481688ad113e1b4c32786ba801700347eb8f4f006219d4770804f0b62453c764800b267a079473e8da5040e00f2005c00d009e16c48a78ec91dc200c47eb8f4f0016369427880331e463e14034880d1cfa3f4c07e400b9dc2003402785b10062084401e8e7d01fa206c816800a807b014c261865d02ce01bc020802a8017003402782111dc216c48a78ec900163bd4029925b1e9239440188fd71e9e099401e8de7015a14e402c404f80620f440068fd70f0900f6152814f1d92379c01c8f84806300347eb8f4f0cea3c240188ec904a6453c2d882a3054e0a6479b8ef51b4a3b84282805d23de420c44e88a3114a3d347e990270fbe45e421d8e231bce157c3bb85790d1e17d2018cf09001a3f5c7a7867500a600f40188ee1053a0a8477a8da50066013c2d8925b1e921a0416d8811205a22b444f86d30c9e1af2027c2a11b4a00cc14e8ef5007a00346338c691e6e013c73e805b03e247f43a885ea809f095402981671742082403d83bd03c200ac31a80410a5a435a020c0531ca200de5f7904080633c2401e800d1fae3d3c33a869d00163bd41548da5006601740188f3723de0a0444f889d114a40b47e987df10f6099c13f808b06ee0dfc22982b703e237fa018c00b1dea0aa46d2805d0d3a00f4006805318ce31a410985b11ca2496c7a48037006214e4297816b02ce379c2648e7d04ca208c79186c1101900f60068c6718d200f4770800b1dea0aa46d2850509e2140c79b8f231e5e084c2d880311ca205ac29784c8807b00346338c690542369428284f11e6e3c8c2d89119170a174c2b48e50806f369402e869d006600347eb8f4f0cea3cbc0368131222900c602985b100ae39440cd838b0a7208c2006c04f1e46019c0068e7d00ca00f478480311dea3d0472d80371e9e47545dd80411b4900de033804f1e4600f478480371e82396c88285af1b4a453c27883db18ee3b22033c04f1e4600f478480371e82396c26e85171b4a017c033400d801a019601b8f410cf219d4764814b1e9d00360278f23007a3c2401b8f411cb601947649053102a1f7c0068f4f220a369427883da801b00f47848f411cb601947649053205a227c0278f23001a00dc0188ef523aa3e046d284e900923dbc0aa8f2e80cb013c791803d1e1200c477a8f411cb647541528da4809f003401e8f09006e00c477a8f411cb6319c6348509009e3b2414b914f1dc216bc2d38f4f0cea2eec73e8f8b0d5a) (ReplayFast.packedGroup 6 0x49ac01f89af06a225a405e801f131e266c22583d306be2cec42e83472572260201fc8ff007e3284474403f81f6240a01ec80111b6063c92c8b6c806f07cc0f78d9c806b176401b40338b3217ec31884d7271100c637d8347006200cc3b984050e4215fc2c38039006a094c00a825500c100e61439312806b0d1c37d803100661dcc390876f0eca092401a8037007e046c20e92e0806b0d1c37d803100661dcc38e87570ec20e6420287210492161c2fd87650af61dbc2bf86cd00061664318803504a21e3c01c403581e6166431883010d121a2c2df901b0bca154419382a11b0200d401e8de11bbe37646bf8de50c36378a01eca23007a3c4c79984fb1b3d00f606e935e806b3afc75c8ec109f2288a019c6fb068e00cc193828722c200c43b28761049200d48d486ff0e3a15fc2ec87b1000e00f401fc5990bf618c411190e91f9a406c99b403d868e1bec01a916100621d8437f85d90eae09448d485870afe00cc19382870c6248142fd803d0d2212ec15a80ad007e20c497080f3081a110201fc18d268600aa01ec5990bf616da01ac6fb068e00cc318916100621d843ab85990bf61b3400180350e261e245eb85d9051200e62958626806b1664977836280670d1c37d85990bf618c401a923d17ae1c8436682890a9600ca01ac12102360d1c8b080310ec21d5c2fd876b006e00d42a5852b217a46a43448250806f0c6c7e6403580621dac090811b068e45843b287610eae09242fd8631006a46a437f857f0aa20944922803721e6027c30c40378242046c08a9161093e005c0df85bf015a1a4415a403580621dac3e087b10242046c08a834722c21d943b087570df617ec31886cd073215d438980031c32158400385e1006e094401c8447006a0c7c156800d04ed00e60cb901f093d00de8b086890d1616fc15a818d22a900d61638d41006a065c2fb403586de05a400991b90b7d00c61a385990c6200c43c786ff0a561b34019c0030c4d00c612486310bf644242cc85e309b200c41a386fb004e00548b083eb070100c62cc86310bf6178c26b84d9221209242ec8785080a0fbc80d8fcc805f1c843638722805b047408b802b0b8a4be2006c34700130acc02382ac80033d040048f17000213d479784e31e46003433b88a71e82002478b800109fa369427a8f2f09c63c8c0168ec9054a3bd42a784f91e6e00bc2ee8e7d05ce00c2017cf4100123c5c00084f51e5e138c79184dd170a3b842a885aa805b00bc784800100123c5c7a084f91e6e13f46d2802d041e084473e8e5b20a60de440987f5007d00b60178f09000213740048f171e8213d479784e31e46003427e8da500e613e479b8bb31bce00b477a829f02aa3b848ab80ad1cb6004c829880d1fa63d8473e85dd0aa2441a016cf4100123c5c00084f51e5e138c791854f1e9a19dc016402f9e82002478b800109fa369427a8f2f09c63c8c2a78f4d00e613e479b84dd0cee08541548bb31dea379c1538ec9005b3d9c16c8811106e2a7c01640019e8219240048f170002369401a91991e8100b62a88e22801b3d0434b85de8003002478b80011dc20a6c76481611e81002e1b592a08003002c76482a51dea0004791800d237e388a006cf4100123c5c33b800b1d920a9477a80011e462d647a6800d0aaa3cba006cf4100123c5c33b859a8003002c76482a51dea00340008e22801b002478b8f410cee2fdc0318f2f2106177a000c00b1d920a9477a8f410d3a002478b86770abe3d3484180011c51002e7a0800d113e002a006cf410012122478b400b8012382478b40099e8200bc76480091b4a002c28a8f2f0a2e3cdc26e802d1e461a6c0068033113a417c54684211cfa388c0368ee104aa0a7c3bb8ef51cca379a019c02f1d9219e400584dd005a4374791402f801600246d2800d005e3d3c2da828311e20e4c7e080ab033900be00584dd005a3c8c34d80091b4a145c79b802f1cfa2ee4546402f80123694017803185363b82017c0091b4a002c0068167040e00bc7a7867500de137401688191e4500be2da9028805b00246d2850b00163d02004cf41001a002c26e802d1dc20024791869b005e0a0c7a780310a263cdc0198ec90fa623240fd81f1113a3c2473e905f00f60ef40d390448067002c01885131e6e00b477080091e461a6c26e8037053201ec78484a31cf900c6017802d1dc200240058081001a3cbc29080310b62473c764402f805a3b840048f2300161374040802f1e5e00c47648037053201dc03d8f091c4604c473e842120ee2d3a018c02d1dc20024791869b0066023c711807700622d2c77a402f8016137400685130a7214dc79b8de71e9200bc764882303ce07c401e8e7c805f14e40058513095200b47708081001a014c01b8299003601ec10f8fe1033500b600584dd001a1a74016802f0fb61f64816905f007212a402085130a0e14e429b8f371e46379c7a48a8d04ca39f40288ec88083002c01787dd10a200b426e8f2f00823b2415182fb1de9010601787df114a1a7400584dd1c4d00e601787df114a002c26e800d0506031c7a7402f80ba002c26e8081001a00bc76480330196022c0f380390a26141c79b8f2303e239f401e828303423d3a01ec16700a612a429c8fe1208100e6797806d026100be016800b09ba0034348838d05463bd421d8de7005e12a429c8c211e5e)) (q (ReplayFast.packedGroup 6 0x93c4c182511006200441e885b071211e412d833506622414071896a84a349ac9ae902b13be1ebc4ce424fa4d64aa437c88910c6628543a389df112e2672126d26b126e062448d89d1032a264456a844910ba277c126896b049e00c44c1424fa4d624dc95c835f02921d944ce424da4d63f0449b4229a4d61ec43d9832b13c9085626c821381aa039c00f420b8eba0f7208bc471022d03b6076822e812f162404b41e5816a08646648043003d02e631a8599044609147e7872b00be107405c41b5a5d6146c2558088802f046400b41778c6a0434122824d0e550556109820b02aa49ac4ef8177036a079448d821503ba267210ad26b07aa26447ba89d8836b49ac4ef8177136206d44a886350452264496e899d07ae085448d4229a4d60f641e9891b1fb226720dac4330f66114493589df02ee06d407c813f1002216c0dc89d908fe08a419789050f4e1f3c4b581b3130506d693589df02ee06d442d81b913b208a448287a71f8225aa114d26b144a038448d8cd5045106d63d9845111b61e8468381b882ef49ac0da895102ee26c43d993490866216c81b89d110021b8c09f80f9205d05de935817703ca246a0bbcac724d606d44a8817113b206544c88177133a093c2d883e71dfd093e24983e71df1080628685250af61e3400381ed00b617e425484d2836b49ac31a8201136206d44ec420188a2093c0b8863524d61ecc219847d10be1f244ec8189123608040d285fb028e4912127d26b13b218d4935824f036a26c2127c59924d611447e685fb1eea1cd497689910f6610cc4ce847d06be21740dc87c5107a23547b683850f320b5c4b5424d819a017a123c50d0371084e0aa821324d64acc4ef422987b2264210ac1c50c06061c3fc4213a4d62792108c5a1039e05fc8e6415582aa082e935893682ab05540dc41f7837a071c078415582aa49ac0fb8a2513b104360868109003d07de0fb81548413062411792ff041107de9358905041625444ec926b03ee170424a8b8904b226c44b58433066e113c43a839f017a260c42d89911002221c02b823b047a172c4ce81a501f21d1c2bd86fb012e4d447bd420ba4d64bfc4ec8189045e082695b840f01aa3fcc04f801f081a182c103ccc9048507f6236807b048507de93587b103ca26c43d989e5128e254405e899113b20964095896b133a07ae19b805683cb49ac5c489d882ab49ac0aa891a820f078423482431f9e073430b80f1020e07020f0c10d25a9077621f923283b711a4718418d831a15a20cdc43f11f906362ce808282c3066c89e4155a4d624dc4ec816113ca32844c88d2d12a206340aa89b1111a4014563880b009605c40c081db120a05dc6b3899d13060d1438283ea83b710fc935933313a1070601d822c82c349ac0e0816112a1058e22b874f0362058c1ea835f111507069358ca1132206e40e089b10f660d544ce846903b6241495281930302066c1218fcf25aa02bc30b8106833704340cd41dba4d632844c881c113621ecc1aa899d08d20f6422881b91f8225ac24a8b3b10b6221c33085cc838310fc2318130837349ac4e841b5887e118c079416188ba05844f741a78a4e009a0d0d2a501c24b0a0cdc10900764a9202ec05d003e12dc2dc41998eca05220cbc7b315a906360aa849126b905ae0bc80aa82d31d1c0d883c482cf133c99f8b6922da167c2d09319011212cc0414163892a1d3c2e84161900a1f540aac495035a17320a9c635248905462338285064a06d420f83d104e9053e40088db0721052e1a882691be1051e0198223099e051a0a4c0330c62088c2fd85990bc643ac0a3c4d9000e3a2c295852d0029025e2548609031233048f5859d01aa025c29141438b12148a083c0f1020e02fa00bc6390a4a020c0a1841d082a1bf400b8fbe8287088c5cf8626827321fc56f40a1a0a2028209bc445046104d630786a68143338405081de806b19d439c4015802a00d2016c015005904c600a88388257005423b411d802a08a208bc0150371044600a8776812f005404b4105802a1a9207ec0150d7103ee00a888881e7005441a40f1802a2cca068c01501a1005e00a801681bb00541e640cb802a0b0a064c0150cd5031e00a85da816300542ec40af802a1712055c0150381027e00a85c281330054266408f802a132a046c015098d022e00a8362811300542504087802a127a041c015090901ee00a842680e30054191406d802a0eba034c0150755019e00a83a880cb00541cc4061802a0e3a02fc0150679017600a818c80b70054194403b802a0c6a015c01505fd009e00a8250803f0054015401d83da18748304015802a017402d81dd003a009c4d7803b003e1ec424b9034803f007c0888fc1139d005601d805d00be00542c3805f003e34e2011c7b721cd005601187b1003e095400a801d04a60abc86f80ac8047007c12a825704a6018416684451f82008c17b824d12f63bdc383928d1de101860ee801f049a4a343da801f04aa3bdc77181051c49017e00f825504a645841578081003a101401383ef03b607741b9903507f60f444a78083136a26a44c38997121e0d540fe81ab135605c473f87791f99017600f921704b9016e00f837322c100ee00f803a80b3110c9994057885e0af200fc35b003d01462be80e1233d013e31485ff033101062028786807f1bdc84e401f86b2) (q (ReplayFast.packedGroup 6 0x4d6a184c80111b60c0e09f8d292529035e0ea808301ad0b9e11389d681af0b9c06b801e85ff09a470342fd888a3efa17dd1970bd90bde0ec81d1003d0bce5ed92531ec50b9e173801e85e314a401d42ef8a4e1512176d2cd087a12647d242eb89ae1d842f442e9800a0bf2173c2f91fe909ae15f833f088a09aa172c4cf185d0b86998933e85bf10bc2b341478b32051c99f41bf839206fa072c0d301c90b6e26c91bc85b313642f441bf837e007a16bc1bf02f2086a165c2f90855067e22285fb026e038c7df40798c060a7496c81c5237a10b403c801f016a04da047c1c5080a023c8914167888a426a00dc57f02cd003e00d800f033d094e3a38252858f104c01340e581ca007a123c59d048d0b0e38186f908de1ed465687a90eaa0192151c4672505098e202923a812f098c9348263012e0a8c197900e854729c404b825105462c0c19b8ab685470a8c0d98b10857b1ed43808e530dee1d54032871c80f711b415f8445053a0aa40fe807b013e1bd47e742a982f23efa151c09704a22c0c19a8ace849f118c3e08402812f025c9348262812f098c151824f05522a6c2278cd116321ecc8e58b1110b6200446d813f0f4203e43718b150af61594538809704f72e141a3827a8553092415142a583fa18540bc91f28547098c128824f08662b3c22682a915361f3c07f80bd16322b9c15e87b105460a9215eca9b086621d2158d297045d0aa61318a71002e2c42152cab7056e0a9457a846b0ebe0fc418a8d66854b0adc07f844d07a60eb490c42a38dee394c3808755053f01941a8871c853b111498e424f96060ffc13140178c724bfc00b88f7049e1caa147c2e905d610aa144c6e911660a2203ec07d0fa10a2603e884e850f01f4437428180fa1952132c73d0e820222131d26b04c60a0413241438952181c0a1428182462c42132ca7104ca0944567826316060a043d887b3128e2c62140c639160610cc526844d017a2b9c1ec833508f221741128b1505022adc15b8b110af6149414186cd11360b2c93c80e7000e12d489c8553031a022443e428391aa0b9483242819f822c4213fc445026106ce1a181b284eb114c44c426f80f647d2133c52d06990996131890714e1098e1289137149a2c0c54d826304ca33445674265949a02f457383d908662a6c22780ff066a11e442d8801046e45f46fd4263960602f457383d90866113c58c87b307721f3c81b8ad515ea2b3c371885b100204fc07c92ca84bb0f5c687425988be0f9c2434257900620143e28843060509561e9835f085e112c198879108f1094e968902a826b1efc09a4251a4d628b2127c0d5013d0936198901284970d941f08274848f0604830422b84d249ca114c0b10f01081e30583fd0e861e220dcc7610eae009a0cac2c5015d058e31c811302ab15f48a241538b324c0a094c4cf0a4a15dc68f408f82f2023a03ed26b13b249ac49b807d025225440aa85ef02a6246c117840f081a4adc7f989d125fe0354109809f040d054e935812912a201f449b81550bde054c4ef85f1138627442929061095215dc2ce8541095a084c04184d1232d054e935893700fa088c7e6803301621e3c123412980fa49ac49b815302c649ac03e8937089e04a448280bd1f7e264420a844507b225ac59d819510b504a603e926b126e04a44b58161888a037c1194129889e058c935843300fa24dc0948cd50466264420a83d9032a216c56a84790f660cc44f28161130506569358937044620049ae81b90a1a277a0b1d26b123649ac49b8b89136201f411181550bde328411792b7202e264420a896b02c6241419b81b90a1a277c02b899d07e2086c0de8177838e084a0b1d26b126e04a495b4153958e26c2094d26b126e03844e840e38456064c05c811100da01e40a9407da4d624dc03e822b032a26440c4891b032606040948951010604c489e80b908d2279407189de825349ac49b8195132210dc0c4891b02e204a44c1845902c627940bb899d03560d7c1ea830d1076216c1c387bd13621e4c56a41778c6e49ac49b81951322062448d875f25821eac3d889b1029211244ef4163a4d604a44c1893700fa08ac0ca89910312246c0b1899d0372038448287cf246626c20b1c45924d624dc1af902b100606e495c80eb12d504a6935893700fa06544c884370312246c0c08223092a04a44ce816113ca058c4ef81b90a1a084c26c8c4c82c349ac72692b10f621ee44ef8b99136104a69358937032606041a380fb8df60faa03ed26b126e01f480289b081c7058c4ce407da4d624dc0c9818100fa1144227844d13ca254407d898280fb49ac49b81951322064c0c08171044605542f789d101c62544094898300fa277c2cc82290c6a05dc9768905133a336442e883d05621cd42db8d1b096a001c880407da4d6274449b8189123606544c883d902aa17bc24984950be2270c2548cb1217a149c29480b1007601f426a8f9d1d461dbc2e38faa80fb49ac49b81550bde00ec03e806f0a3d04a693589370312246c0c9818102aa124c24a807b08da47d401d824b13be17c44e184a9049a27940b087f719d2241403e8db51c7e04a4700424da4d624dc0c4891b0326060403d846d23ea092c4ef81951322058c4ce80af0485092e31a805f0495038e93589370312246c4e8819513220f6421b8171049a1ec43d989e50f26) (ReplayFast.packedGroup 6 0x117440088db007a08f494a8b850711105e80e83ac87d31b7c99543dd86620f721b1c57b06c50e9e2278478831b18e40c6431f885e0e9a014c41700510b962f7831e851f001414742c1821e0b92067c0cf0581095e2298256831b08940c64321a57a0444190434986920fa21bcc34706f1132e052931087530fc41d444bb85ce084a205d2ff045a20c40bc801e81a315f4068417d837a05f2154d2950dc6054210ec35f08162cb20e3c3f1038e08720acc0c10b220562152c3d309750566052835b02b109be1af83d3194907f6305818921d216e439f8d9a83cb18547e741bb885e132a009c013030a0794116416f83860fc41528185261608b204fd2ff02de06ec137809e82df11b40fe86fd02f20aa430a816e854b3f640e182a489a32edc7e182de899b0cc4265c3d302ad101e0e18406895b089c2ce84ac8993233c00f44c78f6a4aa2188c31108fd12ee0db833e896b17ec82641ed8a4a07b218ec6310a4a0c72120c77d048112ce2758fb6895f016c38f41a3813a068a201c6590cae1da2068c525021e042c0688403003d12b63c586370ad103660ae815b01220342066cf53030e4a3c06680d901e206fc048821689571ff439080890db61c8a253c5250af618c40da889309ae128e02d889a87470ccc86d409b81360e8a250c7b50b22127e37b8e530e021d5424ec05b0e35029e30180a685cb18c42be929c814f029c17241f7830e4a3c0fb8a6080531ed481e80288877164421d4009856600247b74499855a0024868449788223de224ac0c10ada069a07ec63501f911863718162887703849528117008a014c0af843b08c1124e2c8863b02262de2248c639022615f48a2822506c71bcc29283630112016c25a853e891302740af448788620cc48e4436d87fa182c7ed430781120c161fd835b04e2381a10ac75906d903f62bd8083042a4b3c72186db01f9085631a85250106226c10a8562846f06ac12b8237060e0c1494444858b221b7c16844819482293c3a78a4c88ef113c45a43bb836e1d3c1dd446f86be114c95c8dfc886b0d7c21a885d08de20f4932446f90b6217442688d52389117e21b86e688af11ac3af83f1088f06f491741a78a8e150c25a81a688830a0c42e442b863e10aa03bc0770ac905be207816e88771c2c38a80f6863f10ec18f832a887713cc27f85011b7510b66e28fb309da36f2215cdb91b85109e8f38afa88431aac01343cd8b0e0f321a5ce77004d0b4e1a586fb13250b461ad872282fb0dac0be924a859f0b4416982cf1bae3c0c3f08eb688370cc477243818b0e0e021bcc45d1002236c09f818f01f20694965911106f1105640088db0c620c0a1e0c3c116d90eae05483aa8783237c42183c0882711740db874f215e37aa203c0a51fb9100e25b854087d72b4412a8af687cf4a1c86d41558c6e0454382815487bb0adc126882907390f6e1eb815686f3119c1bc43cd821e05621e2caef036e2c2a1dfc35b076302941d7c5871f2d0eb61ad80a525210eae2c0815c82af1144432402b8056055a1d4c60b256e06240fb821a874f0f4c93243a38122007a0c5c249153905ee0bd818b003d0e7e8a68ae885830b0493042118c6a08421ccc0f902b90be608782f887271b74391439181121c82162c411058a3522118c35f024905fe2218e2d02fe03c4118438fa4d629221c6d2b3012d0e2e3d989ec871303e4435438793c249b21c2c11302b50cae7d78fb909f63712014c7b500510786142832a83830f6421784788213031c11941078dee161c1ad872080531d7c50a802907ca1bb437882290c261e1a036c1e1020e042403681c10076103c06c80f1015e492a1abc5871a6903ce22280f284eb06c413a40f388e218ec079419581be0d3c1f082691fde256c16080c701260a2c92f402d87de0d1c142800d005a25dc0ca920685c70b8c95c427f88d209fa026c607009909661ab825887031bcc390425d889e09721bfc0a902b100ce01980b086f70d2c37d85870e410de61428f5112ed03d608a91a28087056c0ae804301e90dde054815e8653027415742f9812605720a3c223028e0da419281d50a5a0ca205fc2f9017d051e2fd814686e7089c971416b830a05aa19dc5fb06750da61118e8a82cf0fe40b3426386a2098a15ec3510579081e3da820686c71e342a940c588ae0312188c44f06210d361e9934a868b10c41d1433f889e18ba062c1b101890cf6379876109ae3e2200dc4cf00350bee31882fa8677166431884cf0afe43ac975851b095e06e40448fba848b073c0ea80f08423017c37e41918862216205cc63501720364395410d8c6a08440c880d9019a043402f8244832318d41088191021a1caa0c8c443032208ca19cd00d203a1bcc2b2401b8c02006c617432b855a0acc02380ac865300cc00a4327a01a0c9c99f42cb86de0b2a193d00d268d0c963c78e7283df07bc755412f9c7a3e340978db28093012402285b883f314449a7400b83a2002a0f1c1e31b0a36540fc8d9c85b318841924075a17601d416c43258c3e1cc421543238c46386400340bf803e039405f42678582099a18fc50509f236da18ec2e7010d0c6e04484d703690c561fd904c803715fc447801a862311442258a86861b0cd43e3430b8b3217ec97641b58a4a15ec2b041298c0215ec31884cf036a04a200dc57f099e18c400d805f0232))))) (q (q (q (ReplayFast.packedGroup 6 0x264292857b0012025c09486310c06088c0618369000e0ae4173859f0112295410984d9232e101498640998012025c5878599067607f2043c7b3162500ce192803280f74bfc10c822d01aa06fa024c1890b324adc2fe804905e60b5c10d81c9042501e621582e500f20cac27b8fb080f3140c7d64075912a01d203bc12f026604ec6c14075944228341988a1680832bec51383351591006680680772039005e91f80170012025c00c834301320a74301880f00821dcc92b40418012025c0df82d7043e021c00f80730df60b8200cc009012e005c14e880f17c206fc16d801e802f006400b40258c52493a00bc009012e005c3b2875d08e602643ab8761053a3f04222822f0c06088c0658041004a0dbc03a81c9261a01ec25f809e80eb009482180be8083101414e8009012e099c0df80170eca180c10d821f012a010200bc009012e180c03c801700ea04da00bc009012e0a74301844504ce06fc8de92d31f7e136400b40bfa1760ba4165409f8ee61dbc91e828f0d2501ee41284cf185e423416c406f81fe2b2a020c445044606140bc80170c460b2a00bc18502f202fa004cfe3001100363d98bb6801349a400b80090cb62b6400687b11c9a27ca006c009002e09245408a1b001a2b5c85a8cd115d100360b7927506922a045748ad90f660e2c55281cb10b601bc5714009802e196c00b8041001a027c3d980fb001201ec668818a80f7334457b81eb1571002604f87b100821ecc006801700f60b0c1a18d5b153a2bdc1cf81b706be21cc5968747100a210c20283b50f0e09e430880091ce103ee020809f0f661ec400b8e4d145d027e0068041086e005c0958135013e06cc6ad8177150a29e41e9833701f6055c54b8735153a062430585bb0c2a131a0bbc017008200340958135036610dc2e082a5154e072c42d880111b632e407c8af30df633442bd808f15ee09ec2b24135826a09245494135886e0a94578412b801a010400b8a1d06be0f4c514809f140a4c3c6688a2e81f710dc21a847a8083003400b804115fe027c5458aeb06be1bec668857b160a03ec3d882f081f74c3c1dd83d104f20d1c24c871e818310143c4406f87e2119c22e88db0f3e1d1c22382910426102a006c00d002d010600b81b315fd00361f8834708120a1400680fa802f49a40208017157a02f450b401787fe3f8c0378041002d01be0378041018204ac05e8a051442287451787b3216904ae020806f018202f416e8a288183286c56b8a8115b2114c0db80ff047e20243e7834515d20af4552406f83ba39ec020806f163602f4515406f94362a0456c8069866a359c400885b0f9e404c6ba8ae8802f005c57140619aea21d2020c041026a0184020801715950186020806900de0cd406080610256082458b8af30f6606ea095c33516261ecc0dd8af0818334b4020406f80d210dc0208d2d145e1ecc73d8a1d099a283480b8a2a80d30104127801903ca2c02030ce7b008349ac02083ed00d21ecc0308a9c80d301bc3058189008229f41f68a05066a2a4c16e8a9d03762a141f8817d00d24ada037c041152d018616e8a928083127c305806f00c2127c1f6844f0b82285c0208ad10f6642d456183f1038e2a843d3885b1596200446d803d011e08f494a8b8501f21b8c74a40418c1604ac3da8ac3112e1d1c0204061893e182c1f6806100df1efc2c9848b0c8e18542c681fc80d3088410d806f042501863058189089e10dc1b8817701fe21d419a87cf0646359c12b87b107a2200c403882f00d20e7c0e38ab90f121e1c86d82e30e7e2c4c37180c100c2144424b823280d30f44305818902561e243c391c30e7e1d6c03486ed053e2a9c1718af101824bec36a41778c16062421b82b1145e1ecc80b92b7141a133450e8a2907e205da24fd26b159a0fb424f87cf162e0fb424f843710ea095c6ba82dd15e1127e9348a2a87db49ac89b83ed256e2c021f6ca8b158a288407f849f160a129c554833307da2bac1f88aff16020624305817782fa05dc10d44a7888a08bc58044a3812a128a1f6c459086e06dc1af874f1a2e4a2c4018807100a1f144178843061e0fb2251c28b2521071e222931f0c1606240be81c701c9127e562845901fe10dc15e8aa906660adc24f87c506ba0d7c57583f108d64c5a24fc459100620b468b8319238e2baa191c335089a340c6b342e3904e0b8a15cc5252171030e11186fb064502ce15c80c301650c8e318902f02420c8a214c363031a45120f6c57b0c7208948c984d90645063693c81ed096e0632191c1b50af6149419182e709ae189c109859f0945089e0e18a18831b001c0c6411d8402089c21480d10239071e04a81c686d31494318832325ea129a17ec369012d05ae3da875f02d50b762bd87b5093d05ae2358a15102e36a43768d6b05b9006617e817902d6143400c80e48a1b18e40c2817901061caa0f2c405045e182c0c48209256e10341108fbd21f607940fe42f1868e254a123c6fb188d050e1e9850c811f16240a184a90c0e091c28d8073042640fc1788c9280274b6404781c5002514460338786893b15ec24e450f8eba4212286c42f23d9142e0df92a3003d13ee2fd873b0efd045608a827c89e70cc423b44d5881e4d92169c6fb05a604549a84257965a06dc217805707a60d7c12b44d38eb623720fec1fd256d0f3604983cc8713) (ReplayFast.packedGroup 6 0x62e0a88a4707ae0626994817282a31ecc2288a4708662a3c1dc817302a22c2c22489ef15be2004125885b1592093455683a50301054654787b308a210cc0a8847d206e216c3718801027e03e417a8b0682a31ecc2198a47151e0ee40b9876508ea0f440da84b5161101be0078b0a80d301a466880bd00de2ba437d84330f660ee456b834702a101be034812707b210bc0378477012e00c4668801100d2049c1ec842f00de11dc04b80310c62113c0e0885b03120c24587406f866e0cbc1ec806919a21bec11a81e7024e01bc55c925500722bdc0d581890f62311c5868011010a00c458c81df14e617c47388d8704d639e415382a10f5906266688449012e00c458b406f885e113c3d9844904ba2b5404b885b0062236c1548af280d308d423a812700d210bc0378075066a0af456887b304ba038c561406f80d20f642178127089e070423b885b012e200446d92b30c620624568813f00de1ecc1814189889e0704805885a80d302f455e806908660c8a034c0bd07ae01a456b4187a29e39020c0ca69123a29aa0b9caef123a2bb20b2caef15f60f0c56f4147965a2a3a096c59506fd04860d4836102e60592071c0e3159503f61d4807a81c72b340718a3906e2296c23a8a250091038e53e844914b62b3c3b281491599035e09689fa817f10cc21c8aa8817302f45108a1d13ea0f5c21980b9140a48241d340b9817a287405c8d2d145d02e651089f507ae10cc3d9815700d502ae52f842f14c9028618f8feb05bd01ae007809680bf02a41d7405387f60d6c1fb8c3f0296315c0508e7080970d545754045830e062c0c4819b1b7d00ce04e91f880571a8c8c5401b87ae0f6456b40118f662c5a007c011001e08940198b0e8027004c562845b1609004e228844d15a1004631a82250a4a15ec00987b10036189c008859f028e1c6a00dc0d70a4a003c31a861f0f1a409406a80e700be0dcc07e40118de61bbc2bd80d70a4a18d411282e70022189a009c57b01ae149400d8635044a001c0f682e70c4e1bbc37980118b3e016c01380ab01f9003e00d8011083a004c01580e3001e035c5878635044a14942bd84bb1175004600d801101c62c22008c04b0022014c022807900d618d42a88fce809700440258053008a038c06b89070172004c30080bf02420ecc26b81811f16090a05fc6351f9e18040088053008a038c31a8225017e1bf42ea854b030a2c220daca4715be0f6457d4011802600ac07180110421060626b8551019629541c78e51010a09b45a64121800e1e2c074c1fd15f5038e06b85fb0c6a064c0c0808301c61caa06bd2dd14da06d409084630c6a0d4c36f80e901ad06d60da857b02420d6485f41b5824200ac2bd812308c618d40da900d038a40bc385840109310716090855f130906d60a3859f036a1c2c383848d091e103c3ab85e30ef61cca0a3c6db0636016a090c02b14be02e496e82490242251c0838a6514b6298c19a82551dee0d4409b41218f620894537820114d9035e37e81cf01ad043657f8335159502e605c835b0242161c0864121817229b42488a6e821b044c438824502b502e605c8a21012a006c0038a2b028e27ea05cc90713f500ae69681c5005602e40e2810d0242048c52d4121838a161c089835b02b607141ad80b9021a044c52d846d256a1bec970841f08220fec1fa40b9838a043441f81270172044c0eb801314e628c43d9883f0242216c53189ff08c229b2090c24d0241071605e89fb1eea28aa064c201145102ae25c8c988027101430181c50c6a4b6410f821b023201140558ff920aa4b6420281c50c06087c10d8045023202ac2d0933f0abe032408f8013265a0bac96b829525ba1b2c5be8a6513f6296c52f8a63066a0f4c21781431d9e3c1442d830f244507f63d98b0c83d70e4c1c840b99442044c53280b91601075622682b708820642015c0cf02260d3c4f588710832073c0ea805f04e600aa0f2c58b06ed07261f08a06838f1a1c3bf41bf9d4236cc0f88f9e8337062c2748dc68317061c0c484ff09ce37020c4c5030a0212ca0c3c42d1f6614142778fb4830b0614176843d12710616176818509ee137c6e041859b7613ac7d4417d88a20e1a0b3c23702cd05e6057922f003d05360a6913c82ef2a9455c8a37156e0d545534117822e16fa0b7c45d055608ea0b3c1ab069904de52c891d14ad04d61248a048267116407f83e71acd04b621f812d13ea08bc515412d825a04be232819a825b28ac8588a2f03ce286c50e8907140a03441e087470292025a068c9f5143a286c1aa8a2e807f12b4068803e82570d6c15941298d121c8a090caa911ae2a9a08dc34f248601ea083d09114c900ce0198fcc81f71ecc1dc40e59fc60122069c34f0911032e3c6878f004d02563d887b3128e28ba039c07309b5005e093801700120fe40b38187012e0d9c947829d01a603940df8095042d030e81880ef229d02fe2ac85d6813f1ed4083407ba4e229bc305858700bb04b419084ca8093002404b8603004a0124429809e8093180c0c48f630b3208bc95b90a700f6103c06a8049041a4a8402e876f00e646f204fc0991601009604c8009012e180c0128afe8133026400480970c06009204cc009012e180c00992b3002e002404b809925fe027c3d8912d017e0e543d983eb15d102fe13e812102360c74211850a813f)) (q (ReplayFast.packedGroup 6 0x13c89b8a88809f2a5c0618a330f7e10cc548858d02ca013c54a8167153211443d991cb07b628ec42d885d15061d1c46d88d507de1e043d087350dc648948324167952e1eec548416582ca280c19b833514ee29ec0d98a50818711d40b28a03018629420b2c239152d057658c8a9d15a24c8c52741518362051c10141398e4e1082095c1391e3e3ccc0958f128273057409c81511e19057678e812d1e2105660dd806a82a713742b7402989fa00a20a8c4f90051053627a8028828f17c4014413b89e200a209cc4ed005104d6274802882671394014412d89c600a2095c4e10051045e26f80288223140c014410989fe00a2080c46902f103f6199813281d70afc16240e589ea155a071c35b0259036e054812a804b049c01240d381b6034a06ec127013103262c382d280c7032c080402b80c600aa061c12701c901260938048816b2a140348a408037006c0644085a4ee0ad203fc0e3157901de8a7807080ab0fec7384037817a01ba00bc0850051001601b8017000a01545c380c30a0e1a4435a8101052e01dc0ae806e80ef001402a8b87018618ac28485070c8100de01b80770b4a001402a8b87052e030c8e781e5000a01545c380c3002e157428385090c8201ba03bc00500aa2e1c14b80c30a0e1cda01bc00500aa2e1c16a8299000a1a4402a8b870d6a040406185090952042200bc00500aa2e1c06185070d221ad408082971a4a00dc0938055170e1ad403f8691000a01dc05a801f002e03746a6907b0b46157c16340dd80aa00dc03b801700fe02d407580dd1701005e093838f216e005c855407780aa2e1c14b80050d221ad408080c30a0e0f7a01bc00500aa2e1c06185070a120a6434886b502020a5c08b8037022203f403b8ee4822300dc0028055170e030c283850905321a4435a8101052e06fc09a813b1f1e07c474b40fd8222078a01bc117000a01545c380c30a0e142434886b502020a5c09c80fd07be00dc08881fb03ea39aa09cc00500aa2e1c06185070d221ad4080829707be001402a8b870186142414b8037027607ec7764037806e045e0028055170e030c28386910d6a040414b8d24806f01540028b870186142414c86910d6a04040f18037022d04d60028055170e0a6434886b50202365208bc1111b0d042611081e3071d03f607e81fb03dd01e603c85230051040e7808efb1c22459477e40918122427a07ecdc303e6363207bc29b073503ce37187a081af1b6c06b805a81d336c474f81e91cd1035e06592f481a3450453240cd949e293451f8a410f661342064ca4107a628fa022c521008a00a2058c35515c5012e56c8b0300962c1204aca5f14ca29cc531826f14e101c628e8185005101be4fd806f194228aa037c06f144201c43d98a2f012a35d450e409580e201bc51087b3145e27ec0248095140a1ec44fa8a1b0142285c129889081430d7c22783d9085e059a04ac07100de02545104071945601bc5108a1b13f601244fa83d9085e01c450284491a62025c42d85fb2566054c5174071814201c403789fb009202c4068819f012d02c6038827f13f502864fd80f300e301bc5108a1b13f601244fa83d9085e01c40508251093604d2050ca2b13f6088c0644071941a01bc03a806f1442286c4fd804913ea0f6450b819110b6200451581d514521b3404782dd0a4a15ec44d800705fa0354073935d01a2281423480af031a090a037c9fb03ba035a029c443021100a69358029226e2bea020c4a1071d00a69358053161a1ecc03880290272014c586804102e61344037404180e200a409c8475144e02f40c08049148e014c586845115aa216c46d81b516121e8437180a11592010431c827f155a075458386cd259e15ec0c640a180e2048c5834071805204e423a8a27017a06040248a4700a62c342288ad510b6236c4008a8f197a063c09f929516da40ac56481a501f21b8c3a3921b02e5014e3da805302e611d40148a27017a06040248a47027201a4547820b143e259c04b804102d1014e3da8188805300a402983fd00e205cc0fb818080e300a402983fd00e22c2c066818080e301c45478053005211d40a388031012209c0508ac9045649cc556825b068a121c58380f902b1028605880a101d102c685a8b0d014305545834071877e00a2029c029077e2a3c56f802908ea0eb4202927304f2096c02980e900e205cc0b283b701420f143a38c7a80e300a407e8b0880a700a49398405151e0d6c56f8433024e1ed42878b0b00f6014c0b9875f08ae128c3c080f1243a23c41164053889e0f4c10e825700ae3c041678f5480530544586818b02a22c340148cd1159100a6523843302a22c3401487b1031205cc1eb830100a62a3c238896701ee01c408184d30e8e1bb40cd8adf06b60d7c13a8841107a2c2405881a90482071419482af029a04a408b41c584b61a4494c83828353040c95682b3029a1c8a0cdc151161a00a43d8807108e2134c18081890609014e1808a470866054458680290f6206240b981b107ae11dc12b833115be014c556418989061d7c87286ed16120fbc114402982a22c34523818903362a3c0d48b0b089200a456f41a9831205443d78b0c833706240a89181161906260c08a4702e60f5c0a88b0d08660624547849b03174acc585418988762c1a0a8c151001e05443d984331616062c0be874f0311) (q (ReplayFast.packedGroup 6 0x216c46d8b1700d7003403540a3806e01bc04dc0490039024601b801d160201bc02480c300de01a45254041813e4acc04880091a5a027c037879b008201a406140918f7a2c02004c0090039022e0a38b1481072af41988aa480fb36ac6d6812d1b5d018657587b315ed01760d8818880af0d6c05482b480ab3e0c18840539d3a3a640848e9a807f055401f8f13022e3c7a01fc14d026a3c32005c35b08860d941f287fd00a6002c1cb8293084a00fc14d805509b2015c337400b8b0e1ff43a082652592022c085805d018e002a02ec7fd0b0e1d04132808b02160f941b2805d09b2132202ec76500ba076408782fa80bb0f941b284c880a71d942c08c250c0207640e8826101e2042c029405781e209c41a582c924c101562218b1b06ca061c2c383970526109401f829b00e100fe3b29153235e076417b80f124c1008601b8b1115762c5200fd32900dd007689b8a65007a10cc00e8137023628c400f8a6307ae00fc5ce802110b6003c46d8a71176e34b4539403f807a007409b913706ae041a010c01d026e00f408d8a31003e294c89b8a6514c60f5c21983b909360084539401f807e007409b803d009a007c206841917a629b2026c587007900fe89b8d75020d007e01e835b003a04dc89b803f05f2033c069801f14a629942198055256601345394055807a007409b805714be07240c18a6e809b0dac1ad82f7009a0f445a1404d9a6205f442d874710022e441e7813f05420e6201fd329007b007409b913714ca01bc05e8a5f007a29cc083804d007e294c46c846914b60cd451d874700aa0f441ec8a3104c64b6c223808280ab44dc03780bd007a041c026803f14a6003c53880ab14ca007409b88d914b60c345378a7310be1f2419a8a3b0e8e11a431c8055044e28c47e786fd023206940578189096215fc30380a300f101560379137007a041c532801d026e013401f8a5311b2296c19a81db077a0d44772404da26e00f4083806f14e602f452f8a6514c604ec16f8a7110b6003c4008a53197a29bc0188a5a807f00f4539913700de02f4055801d026e299443a89ed14b500f601f8a5300de013452d913714ca00f453180bd01560182026c03d24ea298a01fc03d2302298a01ed13700de02f40558a5f003a04dc53283d30586296c191814280434acc538401d803a297c01b801d14be0154531803d06b629b42be8091007e008408580d8807f05ec01f81bd020a026c0af403f87c6298201ed13714ca00fc5398451020e00f41248a5b049a29b442d88db01e6058a01ed137003a297c01f810714e601545318a6514a600f4198824b14b500f689b8a5314620d6c00e8a5f007e041c539805514c629948e5885b1002236c1f2935d252a00f453886e314da0a343fe8591095d00fe02a8a63003a297c1f2816a803b0154531801d08d6485400e805514c600fc93a8a5a807f00740268a6d007e29ba026d13714ca013451883d9003a01bc02e8142809b44dc532843100f601bc026887514a5013602a8a632302007600e8a6f14da124400e913714da041c537835b059a294c07e8056803b29cc02a8a63226e29940378107003a294c0e587cf10b60de452d401da26e041c539805514c644dc532806f066e4b74538846906e20b3449991cb14762174430885f14da1d1c3a6874911aa1f24537815714620f64090804d0e6a419436686d10d9e0a0400e8147002e062410281a5035e05d4121807d01f202ca00ec60702ca0072026c46900de38c40d2804d0313051c00b820282af015453181c308d244dc532806f066e28ec3a383f107920d748e5885d08a24ae40168a5a80bb44dc53284310645015e89b8a6514e201ec2248a3080ab055c529805700de44dc532843100aa4acc0838a73077228c43018a6d0b22017204ac3ad24e60016022800500f101560ab8a53226e299453880950f6a015452f835f07a621cc12a87471122296a02ac15714a629c40db83a1226e29940c48a3103be0f5c02a4189812a081c537409582ae294c53881b700ae01bc1d0913714ca10c4083825d012a28c41b68a6e82af015c037835b226e29940ab83d7076228c20abd13714ca015c037824914b60cc4218818914da124c0ab4189a26e015c0379325020d050e6968a5280af44dc5328337017a297c0a1885d06be112c537818914a64ae402b8a5b006229c20c4c0bd1a5a066c52f415794e6055c0c4419ba26e299419b810714e606ec0c441918e8e11ba0c5c3f300dd06260078a7081fb04742bd80fd04010606037833714f201a451b401b803605cc52141559e363c3c0968f2681fb4d3431240238f36061401180418312061451a8181146e055451c804100de10e43de8a43006e0c8c07e91c70035055651b838f02aa4a1403792b3149a28d45218037066e28fc02b9275148106060c2818903020e3c9598a4d146a28e48b3840d083211942358a431482095c51f8bd3006d06266968185830a1efc5274185a1ce293a0c0c2c3149d05e62198478804b02f4012417380362bac1ea8ad882d30cd43d98ad0816f199405b8c828013002404b402985660ad45c2914f005205a203bcb8500ed05a66cb8d9f025a366209dca5f09a2298a099c4c3025500a60148f1302663c7a014c13b00523c32015c6c500561a8c189915c82cf0a840224165a27e326c0ce41398f121e1c09c87208187) (ReplayFast.packedGroup 6 0x216c46d83d90f6a00440078097004a01740478084804b049c04c801f15aa216c46d83d9010a048c7e080268047005c05e8127003a026400f8069150200240114017817a026c00f80130f6a2c1401b8a8b08ba049c56c8437135a1ec40088025003a088c57f808f1f82080400b84271552025c02589c5035a0fbc1c488031d2605bc2e787fb11a61d343a481ff06fa0dd43cc92b90d8a1b4414440378026026c00487b50f62007c007804a804701ac56b401380fa004c004801f017a05cc0118087049234b4004922b024e003c04b8011006e007442d885f11b61f24013805d001a023c5894027824e01d4004801115ae2a9c0308ac315e2009c0ea40878026002403e80bd004634b4915801f024e003c04b817311b200dc42d88db003a3f04042caf1001a2c4a01bc43302f205a423e4023824e004c00780971a5a2c140048aeb00fa007c56c80c5108a1ffc0b981b10022062400e808f15fd004e03e801f024e00dc0098173010a2b645758a8b0356008c5548087160a334472981911589021e22a835f024e0044092902b012e200c01892b91589008e0428a8b004a004c575812700fa00dc56c835f003e05cc00882bd06a20e4c01181eb005e06e427d408580fa049c01b801f002605cc0088069016a2a041af8085057a0d446148a9d246e3bdc04b8335006229f2042c12700fa00dc00f80691502004c05a801114f2095453e8e4d00620bc46148a9d0162025a009c12700fa00dc00f8011042a45f41f78085002602440348025010e2b645828cbd01fe200c40380ab105e0cbc1a88aa9056e0e8c57f86e3093a1c6c3b186cd00021e7422f40aba2fa01f400f8127006e0fbc0488069004a004410a81eb0e46028e0598afe81232a2c0268c291e15021637d83470072091c0f0407d824e004430580c10e86026a035cd2d15b210cc093801f15d201048bb885b11b601aa011cb050742049c04b804b24921ec47be401fa26e01f451a80090046293c520812714861ecc00f8a37066e02e40ac8a3e803f01f451a8023149e290c3d9812700220e3c36f801e80fb008c527807d0f621ecc84c8a4280fb44dc5278127148600dc00887cf147201f401880cc80fb290c3e78a390866049c11a845d00fa216c23f89ed030101f63e78379147101360f3817307b200245404049802e051c102403d805e04e2012c04d007a0094807403d8b0e160c037804d006e012401e40258af6161c2c1806f06b20134012801c809b44dc02685870b0601bc2bd838f010a04342c3806f0afe15b403e4085810e01ba026c5870b0600f435885870b0601bc2bd838f006e01340088085003600c40348097160a2bac1188ad8810b161c2bd80eb0df60d1c151404d99a2160c2c3804d0f7a0af403a404d8b0e00f402684750b0e01bc05e80dd010a03fc04340858b0e013403780bd01ba15fc2c3806f0ada15ec042838e809b161c03780bd0afe15b4026812f158a012407f8a43010b005c0a087ed10020212043ca3900d22b12042d2f3071901f600b825e80db2a4c0048af080cf29f40048ac2808f4afc9938a8a80832ba43d98ad8801345f400440278d9a007e11286390af610a2004d163003e0244124800900da01d2004c01f0156009c05e8ae300820024013838f0492004c1f78091024e007c1858097017e11a40438ab30382217c3e4885b11b621741ec8acb162627340ea93390f421b4436787470e9a1d241438881113e21e47c88fa30e324ae47d0835d02a60f240d28188804f048c069801f0012024402080af00de00dc03a84330026031c23f885d003a023c42d88db004e005c5278a3f146e1e8431c857b056e1b8c96782830d9a0632013c009012202bc063801f006e01d400e808f000e0fbc10a8469044a011c051802700ce074c0e6821311361c54059406787de023c10a83cb07921354077828d05160dac02d82130466069c0c98719010a16c403e4047803e00240488041015e01bc01b80750866004c063847f003a023c42f87c910c21fc41858097042a11a43a3876300ce28ec0c2802d0312069483f8141092a04f2013c3ef011e009c1e584d5051646cc15d402787de023c10a81d3175246cc0568233096e011c20780270db6314a069c009012202bc063801f008201bc01b80750866004c23f801d011e001c1f7885f0f920c2c04b8225157a28e456883d90312051c00b8a3b034a08143a385c9079613540b880ef051608cc8d980e8818f024489980af00de004c0208009006e031c59d885f0f9221843f8885b10561ec403a801f0616025c23487b3030a2b4415b801d011e028c0c4801700ce069483f8141063215b488940c78f6600b2059c05b051a1262057c491003d0106020801c81470fbc10a87810f0e1cfc2d785b3004e103c1b5823301ce084c06a81d30145009e234892f078e0f2414681cd004e016c10982ee815701bc036c06d0039028e96381008123007c13f801c8013007c305840706160022016c02d0309010600f890707de0c2c2348225026218e457f840f0dfa15ec047852506c6452c2b0402d87b22ba200fc01f024e458c008c03715ca2c0400880a3012201bc5258041162e00741ec87b3085e40dc01683ef02fa1b8c566874701562ad47e08b0e81570cd40208b170f66075458786cd1f8e226c08f811901ce0402008c04101222c04579801105be)))) (q (q (ReplayFast.packedGroup 6 0xc58b81990039003e00680f500dd0026006806f0f6212145894005814a00143018008800b161c0528005075900262c38094800f400c3d04003803a000c006921d00dd000e00e8223001a000c0378587001200041ad8007071e003c1fd8443002a11cc00b871f0de61bbc13283051c0e023404491cf016e02ec07187fd000200346fd81df0116184c7558eaf1b9e03947524017801a01bc1ad81a30b0e1c1c32f92ad0196006437080db056614ac364809319e2042c2fb4015801a01bc1ad86fb007205fa007c009000e0e3c00187b10002009c549801515e1001e00e800d000601bc2c387b10012014407086db20ae016400d8b81000e005c00f800f004e290a00fc0e120ae14941ad877d056a06848374017822a0322007cb8100020034037835b001e027492d811d1bf6077c0bb80530662020c5618ad1159e0d0453e400f855e403402240078b0e0d6c054805717962d7c3be900d02cd000e006806f001e0fa4006806f001e15f41ad80bf000e2bac5828aa9003e2b1415b82d10e420e0436686e30006007407080171606489c5808cd515b1005e292863101ad001e00f800d00de003c2be800900020d6c0038dfb03be0b441c086cd0db6000c00b8ead1d6215cc44288a50e5a044409a814d1b1e3aa40318ea6802f02fc0008c290f6644cc527802315a213cc58c4007800e0034037857d001200041ad802918521ecc2558017149d00a605f8009001a01bc08e8a4b001a01bc08e8001009e0034037811d07722c5a003c0bf0012001c0008a8500c22bdc553801f15860cc4126805510b610546fd401f801a0dec037400f95e22bfc007800d00de0d6c00f87b32266161c1bd82d115a20954390838126120c1c020401f80120e3c0008a93002b02fc1dc8b12801f0024000800d00de0d6c067801f15d62c14545858706f61c8401783810dc6003c00d8ad906be104c00e8b011606037c1e68014804f00045458b0515d62b64580804b07821d1c0a4801c803f00241c7800108662a4c57880fb1625005e02080a115a1003e1fd82fe80130024006806f06b6161c0079291000b49cc002860b0c2201da007c00d014a01ba004c00d00de180c2c3833d0012045416084168013003403785870c060cf43188009001e00648069203232e0c9a007c00d075a01ba004c0a70b0e180c1ad86fb0062029425e8078800f011c000c01f0002001c006818a8003003c00b800706e2003403785870e86009c3b8800100123cb47938675214900260048d2d001e005c2fd80270ee200042408029002e009c3be8f01000e003c650800901a100a600b80270efa001c00787430c0e17ec006806f0b0e0024124835b022204d401483f70566024c01584db23b61244962402b801a01bc1ad8017004e1df4156800f0c0e161c01f8491206100a6806803f1b3216c407b4027801e0034037858706b600bc39180070e86002412483fb0f024ab40a584910dc1007e006806f003e005a007c00d00de005c007801f86b60ebc1078870801f007c00b800f0c25007e006806f000e005c004801d0b0e09241ad805907f6068c05481f9190e13140384017802e0fec0034017800e00340378587001209241ad81a3002e403402280930152351480e8657062a04ca00bc00d00de001c00b8d2d0b0e002411a824906b6036c15682b304e209a40528093017e007c01e87b10046003c01381130c7200a41eb8af51586051c71b806d23b62f3a014cd2d0012092451c8481146e0cc499c4027800e00340378aff004b016400e4023960a2bdc1eb8184803f003c006806f000e005c004835b055a09a415980a504e2096c6968587049200f43d8801f149a2adc5818af5159e2c6446b833107ba216c0898f871c7200ac8f0401f801a01bc003801700120d6c1568269017e0acc052808101b634b41248025003e2bac5618a4100462a9a012c00d00de0d6c5828ad1030a2ae4011c147265d007e3a78bb702fa237c52187c902a1005e1ad8f76800f003c006806f06b6017c003800d00de44dc2c3800906b6005c00f80250036008c1c24025803e0034037835b014a01ec076802880473c0477e8111029a04d46ca8ef91df602740a286ad0c724514260401f880a005c006806f0012161c124835b022627ac43886f305f20ce420691b1065a3efc52d4017800e003403785870012005c202811310e218e46ea84a5007e2f3c2604017801a01bc1ad82490012381c0038587006609dc89b811b022621c400d8dd50205001e006806f0012161c124835b0cae001c7038691022621c41d58016800f0034037835b00be101432b800d00de161c1ad80070efa04a443880179baa00fa003c00d00de002469684030cae161c112835b002e1ec4003801f0d221a2408989eb10e218e417c910702b610344fe91b119da05b489c8fbf0085007e095807300f1005e2c381c705a1003689b800c80270044227844d0896019c50f92751509003600987b5002e0034008d327001248aa006c01d004610dc00b80bd00261ed43d881270022026400f806907b22b5442f87c9001a00241f78199153a025c0be8747004a023c5494025809206240b881a509aa3efa006c01700261ec401180bd024e026400f8ad510b6236c034801104461ed401280b5153a003404b82011525009600b80130f62008c05e81270132007c56a885f0f92) (ReplayFast.packedGroup 4 0x8c0c7880311aa419439a801d1d0e01645874023800229e41988a7c803f11d4000800d00de472c42d801d1002063c02680591525006e00a8475002e003403780050012000c1f7800106b6006453c841b14f900663d98433067d005e006809f00dd000e00a84750005005689b801500070034037809f0005005600e800d00de096400a836507de40645804015801a01bc12c83ef00220d6c5808215002a033c36e86d702c20d2c049803a802b00341f7801100de0d6c0514011801a01bc2c382d10f6a1f0400180110f620034037801d033201445874011801a01bc2c382d10f6a00143e087b106b61c7c371801100121bec00a8013001a01bc2c382d10f6a00143e080090f620d6c38f86e30f42238c3eb800114fa28d42199037049a013453c83a50039005694a88e111c620243eb801d002600340378051071e4d740cb802115cd00460008a8b160a290c58181ad1d25003e2199036800f1ecc006806f06b64194366800680130004001800d00de0d6c0078ad10b0e00543d883ef070200bc004815d0eca08a458b4009801a01bc2c387b106b61c8437182d10d9a000c1f780111006201c413882f00122ae419882b7073a3a3418b40158006293c0078ad100022a74219800d00de00540ae8b191002126c42d802d049a00740ca8ab8802b)) (q (ReplayFast.packedGroup 3 0x11d400b8433001a01bc00280090f66000c009800108fa007442d800b0046053c03f8b1b1599002e00a8475002e0034037800500121ecc00886cd002610cc23e885d11aa41940be800f0d3e000c1f7858706b63e347c886750d7622844288572800f006c00a8475000600041ec801d0016001c0268b1b0185001e00a8475002e004c006806f000a00242c391cb10ba235442d88db000e1ecc93687250f421a7c00183a106b606b43a988c5118e22f442880350ae63e52005c01b002a0034037801d07b2000c0418023035a002c010401b802a11d400b800d00de001400487b300060fbc00886cd00360f6400f808306ca) (q (ReplayFast.packedGroup 2 0x1bc00180f5001a01bc00183ef00220d6c003828d0002197c01284988003000c1f780070ec60a341e581a5001a01bc00a8475002e0014004801100021b7c1fb838f00164874529400b80320f6457140078006004400386df00ca08545874007801a01bc00280030022001c1c7805b042a292a003c007002a) (ReplayFast.packedGroup 0 0x190e70001000e3df8001801a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34994 : (runProg 6 (evenMask 217) (s34994,get4 s34994 0) p34994).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H1_R1.H4 := by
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
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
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
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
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
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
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
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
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
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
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
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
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
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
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
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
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
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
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
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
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
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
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
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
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
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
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
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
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
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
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
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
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
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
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
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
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
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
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
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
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
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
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
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3170 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3366 := (m.bitC 4 3 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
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
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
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
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3853 := (m.bitC 58 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3935 := (m.poolC true [35] [16, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4169 := (m.poolC true [13, 47] [16] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4315 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4398 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4533 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4571 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4601 := (m.poolC true [37, 47] [16] 0 0 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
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
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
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
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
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
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 63] [12] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6236 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 53] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 57] [12] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 57] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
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
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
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
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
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
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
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
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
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
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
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
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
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
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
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
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  intro h16 h46 h56 h62 h80 h84 h103 h120 h124 h126
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u20 := (R u84 Z989 84)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u47 := (R u46 (R u45 Z2297 45) 46)
  have u41 := (R u46 (R u45 Z2298 45) 46)
  have u37 := (R u46 (R u45 Z2299 45) 46)
  have u61 := (R u46 (R u45 Z2300 45) 46)
  have u13 := (R u46 (R u45 Z2301 45) 46)
  have u110 := (R u46 Z2329 46)
  have u48 := (R u62 (R u46 (R u45 Z2332 45) 46) 62)
  have u42 := (R u62 (R u46 (R u45 Z2335 45) 46) 62)
  have u38 := (R u62 (R u46 (R u45 Z2337 45) 46) 62)
  have u14 := (R u62 (R u46 (R u45 Z2339 45) 46) 62)
  have u49 := Z2488
  have u113 := Z2489
  have u116 := (R u124 (R u120 (R u84 Z2672 84) 120) 124)
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s34994 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3460,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z588 u16 16),Z4774,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R u124 (R u84 Z1457 84) 124),Z6220,(R u124 (R u84 Z1457 84) 124),(R u124 (R u84 Z1457 84) 124)⟩,⟨(R u124 Z2276 124),Z6992,(R u124 Z2276 124),(R u124 Z2276 124)⟩⟩,⟨⟨Z141,Z3690,Z141,Z141⟩,⟨(R Z960 u20 20),(R Z5242 u48 48),(R Z960 u20 20),(R Z960 u20 20)⟩,⟨Z1637,Z6368,Z1637,Z1637⟩,⟨(R u49 Z2530 49),Z7307,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z321,Z4026,Z321,Z321⟩,⟨Z1148,(R (R Z5733 u42 42) u48 48),Z1148,Z1148⟩,⟨Z1836,Z6528,Z1836,Z1836⟩,⟨(R u103 Z2830 103),(R (R (R Z7438 u16 16) u80 80) u116 116),(R u103 Z2830 103),(R u103 Z2830 103)⟩⟩,⟨⟨Z492,(R Z4402 u48 48),Z492,Z492⟩,⟨Z1327,Z6070,Z1327,Z1327⟩,⟨(R u103 Z2063 103),(R (R Z6733 u16 16) u80 80),(R u103 Z2063 103),(R u103 Z2063 103)⟩,⟨(R u124 (R Z3100 u116 116) 124),Z7550,(R u124 (R Z3100 u116 116) 124),(R u124 (R Z3100 u116 116) 124)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3505,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z617 u80 80),(R Z4854 u48 48),(R Z617 u80 80),(R Z617 u80 80)⟩,⟨(R u93 Z1494 93),Z6262,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2324 109),(R (R Z7079 u16 16) u80 80),(R u109 Z2324 109),(R u109 Z2324 109)⟩⟩,⟨⟨Z182,Z3795,Z182,Z182⟩,⟨(R u84 Z1023 84),(R Z5426 u48 48),(R u84 Z1023 84),(R u84 Z1023 84)⟩,⟨(R (R Z1733 u38 38) u42 42),Z6410,(R (R Z1733 u38 38) u42 42),(R (R Z1733 u38 38) u42 42)⟩,⟨(R u49 Z2587 49),Z7345,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R u103 Z345 103),(R Z4130 u14 14),(R u103 Z345 103),(R u103 Z345 103)⟩,⟨Z1193,Z5960,Z1193,Z1193⟩,⟨(R Z1869 u116 116),Z6564,(R Z1869 u116 116),(R Z1869 u116 116)⟩,⟨(R u120 (R Z2891 u116 116) 120),(R (R Z7456 u16 16) u80 80),(R u120 (R Z2891 u116 116) 120),(R u120 (R Z2891 u116 116) 120)⟩⟩,⟨⟨Z510,Z4514,Z510,Z510⟩,⟨Z1360,Z6106,Z1360,Z1360⟩,⟨(R u109 Z2122 109),(R (R Z6788 u16 16) u80 80),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R (R Z3235 u47 47) u61 61),(R Z7706 u116 116),(R (R Z3235 u47 47) u61 61),(R (R Z3235 u47 47) u61 61)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3574,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z767,(R Z4997 u48 48),Z767,Z767⟩,⟨(R u93 Z1531 93),(R (R Z6304 u16 16) u80 80),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R (R Z2483 u80 80) u110 110),Z7154,(R (R Z2483 u80 80) u110 110),(R (R Z2483 u80 80) u110 110)⟩⟩,⟨⟨Z247,Z3848,Z247,Z247⟩,⟨(R u93 Z1076 93),Z5526,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1761,Z6442,Z1761,Z1761⟩,⟨(R (R (R Z2653 u20 20) u56 56) u60 60),(R (R (R Z7405 u16 16) u80 80) u116 116),(R (R (R Z2653 u20 20) u56 56) u60 60),(R (R (R Z2653 u20 20) u56 56) u60 60)⟩⟩,⟨⟨(R Z378 u16 16),Z4202,(R Z378 u16 16),(R Z378 u16 16)⟩,⟨Z1229,Z5996,Z1229,Z1229⟩,⟨(R Z1972 u110 110),Z6602,(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨(R u124 Z2987 124),(R (R (R Z7477 u16 16) u80 80) u116 116),(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩,⟨⟨Z543,Z4567,Z543,Z543⟩,⟨Z1396,Z6140,Z1396,Z1396⟩,⟨Z2189,(R Z6850 u116 116),Z2189,Z2189⟩,(R u124 (R u120 Z3308 120) 124)⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3617,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R Z904 u20 20),(R Z5132 u14 14),(R Z904 u20 20),(R Z904 u20 20)⟩,⟨(R u93 Z1581 93),(R (R Z6336 u16 16) u80 80),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u113 Z2513 113),Z7204,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z288,Z3885,Z288,Z288⟩,⟨Z1114,Z5616,Z1114,Z1114⟩,⟨Z1820,Z6478,Z1820,Z1820⟩,⟨(R Z2785 u126 126),(R (R Z7421 u16 16) u80 80),(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩,⟨⟨Z406,Z4328,Z406,Z406⟩,⟨(R u29 Z1260 29),Z6036,(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨(R u103 Z2024 103),Z6648,(R u103 Z2024 103),(R u103 Z2024 103)⟩,⟨(R u124 Z3033 124),Z7505,(R u124 Z3033 124),(R u124 Z3033 124)⟩⟩,⟨⟨Z562,(R Z4676 u48 48),Z562,Z562⟩,⟨(R u84 Z1441 84),Z6178,(R u84 Z1441 84),(R u84 Z1441 84)⟩,⟨Z2235,(R (R (R Z6940 u16 16) u80 80) u116 116),Z2235,Z2235⟩,Z3359⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3465,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z594,Z4803,Z594,Z594⟩,⟨(R u29 Z1477 29),(R (R Z6236 u16 16) u80 80),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨Z2283,Z7054,Z2283,Z2283⟩⟩,⟨⟨(R Z164 u20 20),Z3719,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u84 Z969 84),(R Z5261 u42 42),(R u84 Z969 84),(R u84 Z969 84)⟩,⟨Z1654,(R Z6380 u116 116),Z1654,Z1654⟩,⟨(R u113 Z2554 113),Z7311,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z328,Z4046,Z328,Z328⟩,⟨Z1155,(R (R Z5769 u42 42) u48 48),Z1155,Z1155⟩,⟨Z1846,Z6540,Z1846,Z1846⟩,⟨(R u120 Z2869 120),(R (R Z7442 u16 16) u80 80),(R u120 Z2869 120),(R u120 Z2869 120)⟩⟩,⟨⟨Z498,Z4430,Z498,Z498⟩,⟨Z1333,(R Z6078 u116 116),Z1333,Z1333⟩,⟨(R u120 Z2068 120),Z6766,(R u120 Z2068 120),(R u120 Z2068 120)⟩,⟨(R u124 (R Z3104 u116 116) 124),Z7571,(R u124 (R Z3104 u116 116) 124),(R u124 (R Z3104 u116 116) 124)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3531,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u109 (R u93 Z664 93) 109),(R (R Z4871 u38 38) u48 48),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1498 93),(R Z6270 u116 116),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u109 Z2409 109),Z7084,(R u109 Z2409 109),(R u109 Z2409 109)⟩⟩,⟨⟨(R u84 Z186 84),Z3810,(R u84 Z186 84),(R u84 Z186 84)⟩,⟨(R u84 Z1032 84),(R Z5459 u48 48),(R u84 Z1032 84),(R u84 Z1032 84)⟩,⟨Z1749,Z6418,Z1749,Z1749⟩,⟨(R u49 Z2591 49),Z7369,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z354,(R Z4146 u14 14),Z354,Z354⟩,⟨Z1198,(R (R Z5970 u16 16) u80 80),Z1198,Z1198⟩,⟨(R u109 Z1906 109),Z6574,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u113 Z2927 113),(R (R Z7463 u16 16) u80 80),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z516,(R Z4526 u42 42),Z516,Z516⟩,⟨Z1369,Z6114,Z1369,Z1369⟩,⟨Z2170,Z6809,Z2170,Z2170⟩,⟨Z3259,(R Z7735 u116 116),Z3259,Z3259⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3582,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z774 u80 80),(R (R Z5024 u38 38) u48 48),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨Z1553,(R (R Z6312 u16 16) u80 80),Z1553,Z1553⟩,⟨(R u49 Z2490 49),(R (R Z7189 u16 16) u80 80),(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨(R Z270 u38 38),Z3854,(R Z270 u38 38),(R Z270 u38 38)⟩,⟨(R u93 Z1088 93),(R Z5546 u48 48),(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨(R Z1786 u39 39),Z6454,(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨(R u113 Z2714 113),(R (R Z7409 u16 16) u80 80),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z383,Z4215,Z383,Z383⟩,⟨(R u120 Z1236 120),Z6004,(R u120 Z1236 120),(R u120 Z1236 120)⟩,⟨(R u103 Z2004 103),Z6610,(R u103 Z2004 103),(R u103 Z2004 103)⟩,⟨Z3011,(R (R Z7481 u16 16) u80 80),Z3011,Z3011⟩⟩,⟨⟨Z547,Z4587,Z547,Z547⟩,⟨Z1409,(R Z6148 u116 116),Z1409,Z1409⟩,⟨Z2209,(R (R Z6886 u16 16) u80 80),Z2209,Z2209⟩,Z3320⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3632,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u84 Z920 84),(R (R Z5150 u14 14) u42 42),(R u84 Z920 84),(R u84 Z920 84)⟩,⟨(R u93 Z1591 93),(R (R Z6344 u16 16) u80 80),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u113 Z2517 113),Z7239,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z292,(R Z3978 u14 14),Z292,Z292⟩,⟨Z1122,(R Z5646 u48 48),Z1122,Z1122⟩,⟨Z1824,Z6486,Z1824,Z1824⟩,⟨(R (R Z2810 u39 39) u56 56),(R (R Z7425 u16 16) u80 80),(R (R Z2810 u39 39) u56 56),(R (R Z2810 u39 39) u56 56)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4350 u48 48),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u93 Z1287 93),Z6046,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u103 Z2028 103),(R Z6660 u116 116),(R u103 Z2028 103),(R u103 Z2028 103)⟩,⟨Z3051,Z7513,Z3051,Z3051⟩⟩,⟨⟨Z567,Z4734,Z567,Z567⟩,⟨Z1445,Z6188,Z1445,Z1445⟩,⟨Z2239,(R (R Z6945 u16 16) u80 80),Z2239,Z2239⟩,Z3382⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3491,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z606,Z4816,Z606,Z606⟩,⟨(R u93 Z1486 93),Z6244,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u124 Z2288 124),(R (R Z7071 u16 16) u80 80),(R u124 Z2288 124),(R u124 Z2288 124)⟩⟩,⟨⟨Z172,Z3756,Z172,Z172⟩,⟨Z979,(R (R Z5278 u38 38) u42 42),Z979,Z979⟩,⟨(R Z1658 u80 80),Z6388,(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨(R u113 Z2558 113),Z7317,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z334,Z4082,Z334,Z334⟩,⟨Z1165,(R (R Z5802 u38 38) u48 48),Z1165,Z1165⟩,⟨Z1853,(R Z6548 u116 116),Z1853,Z1853⟩,⟨(R u120 Z2876 120),(R (R Z7446 u16 16) u80 80),(R u120 Z2876 120),(R u120 Z2876 120)⟩⟩,⟨⟨Z502,(R Z4451 u48 48),Z502,Z502⟩,⟨Z1352,Z6086,Z1352,Z1352⟩,⟨(R u120 Z2072 120),(R (R Z6779 u16 16) u80 80),(R u120 Z2072 120),(R u120 Z2072 120)⟩,⟨(R u62 Z3169 62),(R Z7637 u116 116),(R u62 Z3169 62),(R u62 Z3169 62)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3542,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R (R Z721 u80 80) u110 110),(R (R Z4916 u14 14) u48 48),(R (R Z721 u80 80) u110 110),(R (R Z721 u80 80) u110 110)⟩,⟨(R u29 Z1502 29),Z6280,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 (R u103 Z2419 103) 109),(R Z7089 u116 116),(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩⟩,⟨⟨(R u1 Z195 1),Z3820,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R (R u84 Z1039 84) u116 116),(R (R Z5474 u38 38) u42 42),(R (R u84 Z1039 84) u116 116),(R (R u84 Z1039 84) u116 116)⟩,⟨Z1753,(R Z6426 u116 116),Z1753,Z1753⟩,⟨(R u113 Z2615 113),(R Z7387 u116 116),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z360,(R (R Z4162 u14 14) u42 42),Z360,Z360⟩,⟨Z1203,Z5978,Z1203,Z1203⟩,⟨Z1954,Z6582,Z1954,Z1954⟩,⟨(R u113 Z2939 113),(R (R Z7467 u16 16) u80 80),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z522,(R Z4535 u48 48),Z522,Z522⟩,⟨Z1378,Z6122,Z1378,Z1378⟩,⟨Z2177,Z6830,Z2177,Z2177⟩,⟨Z3264,(R Z7748 u116 116),Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3593,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u49 (R u1 Z846 1) 49),(R (R Z5066 u14 14) u42 42),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u29 Z1557 29),(R (R Z6320 u16 16) u80 80),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u49 Z2496 49),(R (R Z7194 u16 16) u80 80),(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨Z277,Z3868,Z277,Z277⟩,⟨Z1098,(R Z5580 u48 48),Z1098,Z1098⟩,⟨(R u103 Z1798 103),Z6462,(R u103 Z1798 103),(R u103 Z1798 103)⟩,⟨(R u62 Z2752 62),(R (R Z7413 u16 16) u80 80),(R u62 Z2752 62),(R u62 Z2752 62)⟩⟩,⟨⟨Z392,(R Z4235 u48 48),Z392,Z392⟩,⟨(R u120 (R u84 Z1240 84) 120),Z6012,(R u120 (R u84 Z1240 84) 120),(R u120 (R u84 Z1240 84) 120)⟩,⟨(R u103 Z2010 103),Z6620,(R u103 Z2010 103),(R u103 Z2010 103)⟩,⟨(R Z3021 u60 60),Z7489,(R Z3021 u60 60),(R Z3021 u60 60)⟩⟩,⟨⟨Z554,(R (R Z4603 u38 38) u48 48),Z554,Z554⟩,⟨Z1413,Z6156,Z1413,Z1413⟩,⟨(R (R Z2215 u41 41) u47 47),(R (R Z6932 u16 16) u80 80),(R (R Z2215 u41 41) u47 47),(R (R Z2215 u41 41) u47 47)⟩,Z3327⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3641,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u84 Z924 84),(R (R Z5178 u14 14) u48 48),(R u84 Z924 84),(R u84 Z924 84)⟩,⟨(R u93 Z1595 93),Z6352,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨Z2522,(R (R Z7296 u16 16) u80 80),Z2522,Z2522⟩⟩,⟨⟨Z296,Z3991,Z296,Z296⟩,⟨Z1137,(R (R Z5675 u38 38) u48 48),Z1137,Z1137⟩,⟨Z1828,Z6498,Z1828,Z1828⟩,⟨(R u120 Z2818 120),(R (R Z7430 u16 16) u80 80),(R u120 Z2818 120),(R u120 Z2818 120)⟩⟩,⟨⟨Z459,Z4370,Z459,Z459⟩,⟨Z1307,Z6054,Z1307,Z1307⟩,⟨(R (R (R Z2053 u38 38) u39 39) u56 56),(R Z6668 u116 116),(R (R (R Z2053 u38 38) u39 39) u56 56),(R (R (R Z2053 u38 38) u39 39) u56 56)⟩,⟨(R u124 Z3084 124),Z7520,(R u124 Z3084 124),(R u124 Z3084 124)⟩⟩,⟨⟨Z574,(R Z4744 u42 42),Z574,Z574⟩,⟨(R u124 Z1449 124),Z6200,(R u124 Z1449 124),(R u124 Z1449 124)⟩,⟨Z2251,Z6950,Z2251,Z2251⟩,Z3395⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3498,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z613 u80 80),Z4828,(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R u93 Z1490 93),Z6254,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2320 109),(R (R Z7075 u16 16) u80 80),(R u109 Z2320 109),(R u109 Z2320 109)⟩⟩,⟨⟨(R u84 Z177 84),Z3769,(R u84 Z177 84),(R u84 Z177 84)⟩,⟨(R u84 Z1017 84),(R Z5297 u42 42),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6398,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2577 49),Z7335,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨(R u103 Z341 103),(R Z4102 u48 48),(R u103 Z341 103),(R u103 Z341 103)⟩,⟨Z1172,(R Z5856 u48 48),Z1172,Z1172⟩,⟨Z1862,Z6556,Z1862,Z1862⟩,⟨(R u120 Z2886 120),(R (R Z7452 u16 16) u80 80),(R u120 Z2886 120),(R u120 Z2886 120)⟩⟩,⟨⟨Z506,Z4474,Z506,Z506⟩,⟨Z1356,Z6094,Z1356,Z1356⟩,⟨(R u109 Z2110 109),(R (R Z6784 u16 16) u80 80),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R u62 (R Z3180 u61 61) 62),(R Z7677 u116 116),(R u62 (R Z3180 u61 61) 62),(R u62 (R Z3180 u61 61) 62)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3550,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R (R (R Z746 u13 13) u16 16) u47 47),(R Z4974 u48 48),(R (R (R Z746 u13 13) u16 16) u47 47),(R (R (R Z746 u13 13) u16 16) u47 47)⟩,⟨(R u62 (R u29 Z1509 29) 62),(R (R Z6296 u16 16) u80 80),(R u62 (R u29 Z1509 29) 62),(R u62 (R u29 Z1509 29) 62)⟩,⟨(R u109 (R u103 Z2423 103) 109),Z7107,(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩⟩,⟨⟨(R u65 Z227 65),Z3825,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u29 Z1050 29),(R Z5502 u48 48),(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨Z1757,Z6434,Z1757,Z1757⟩,⟨(R (R Z2649 u56 56) u60 60),(R (R Z7401 u16 16) u80 80),(R (R Z2649 u56 56) u60 60),(R (R Z2649 u56 56) u60 60)⟩⟩,⟨⟨Z369,(R (R Z4172 u14 14) u48 48),Z369,Z369⟩,⟨(R (R Z1224 u20 20) u56 56),Z5988,(R (R Z1224 u20 20) u56 56),(R (R Z1224 u20 20) u56 56)⟩,⟨Z1963,Z6590,Z1963,Z1963⟩,⟨(R (R Z2970 u42 42) u60 60),(R (R Z7473 u16 16) u80 80),(R (R Z2970 u42 42) u60 60),(R (R Z2970 u42 42) u60 60)⟩⟩,⟨⟨Z536,(R Z4556 u38 38),Z536,Z536⟩,⟨Z1383,Z6132,Z1383,Z1383⟩,⟨(R Z2184 u110 110),Z6841,(R Z2184 u110 110),(R Z2184 u110 110)⟩,⟨(R u124 Z3297 124),(R Z7797 u116 116),(R u124 Z3297 124),(R u124 Z3297 124)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3613,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u113 (R u65 Z876 65) 113),(R (R Z5097 u14 14) u48 48),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u29 Z1567 29),(R (R (R Z6328 u16 16) u80 80) u116 116),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u113 Z2508 113),(R (R Z7199 u16 16) u80 80),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z284,Z3879,Z284,Z284⟩,⟨Z1107,(R Z5603 u48 48),Z1107,Z1107⟩,⟨(R u103 Z1809 103),(R Z6470 u116 116),(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨Z2770,(R (R (R Z7417 u16 16) u80 80) u116 116),Z2770,Z2770⟩⟩,⟨⟨Z402,Z4315,Z402,Z402⟩,⟨(R u120 (R u84 Z1245 84) 120),Z6022,(R u120 (R u84 Z1245 84) 120),(R u120 (R u84 Z1245 84) 120)⟩,⟨(R u103 Z2016 103),Z6636,(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨(R u124 Z3029 124),Z7494,(R u124 Z3029 124),(R u124 Z3029 124)⟩⟩,⟨⟨Z558,(R (R Z4655 u42 42) u48 48),Z558,Z558⟩,⟨Z1425,Z6164,Z1425,Z1425⟩,⟨Z2222,(R (R Z6936 u16 16) u80 80),Z2222,Z2222⟩,Z3351⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3647,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z936,(R Z5217 u48 48),Z936,Z936⟩,⟨(R Z1627 u16 16),Z6360,(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨(R u49 Z2526 49),(R (R Z7300 u16 16) u80 80),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z300,Z4006,Z300,Z300⟩,⟨Z1144,Z5711,Z1144,Z1144⟩,⟨Z1832,Z6516,Z1832,Z1832⟩,⟨(R u120 Z2822 120),(R (R Z7434 u16 16) u80 80),(R u120 Z2822 120),(R u120 Z2822 120)⟩⟩,⟨⟨Z486,Z4384,Z486,Z486⟩,⟨Z1321,Z6062,Z1321,Z1321⟩,⟨(R u103 Z2058 103),Z6692,(R u103 Z2058 103),(R u103 Z2058 103)⟩,⟨(R u124 Z3091 124),(R Z7533 u116 116),(R u124 Z3091 124),(R u124 Z3091 124)⟩⟩,⟨⟨Z581,(R Z4754 u14 14),Z581,Z581⟩,⟨(R u84 Z1453 84),Z6208,(R u84 Z1453 84),(R u84 Z1453 84)⟩,⟨Z2270,Z6954,Z2270,Z2270⟩,Z3427⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3462,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z590 u16 16),(R Z4777 u42 42),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R u124 Z1458 124),Z6224,(R u124 Z1458 124),(R u124 Z1458 124)⟩,⟨(R u124 Z2278 124),(R (R Z7038 u16 16) u80 80),(R u124 Z2278 124),(R u124 Z2278 124)⟩⟩,⟨⟨Z148,Z3691,Z148,Z148⟩,⟨Z962,(R Z5251 u42 42),Z962,Z962⟩,⟨Z1643,Z6374,Z1643,Z1643⟩,⟨(R u49 Z2531 49),Z7308,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R Z322 u39 39),(R Z4030 u48 48),(R Z322 u39 39),(R Z322 u39 39)⟩,⟨Z1149,(R Z5738 u48 48),Z1149,Z1149⟩,⟨Z1837,Z6534,Z1837,Z1837⟩,⟨Z2831,(R (R Z7439 u16 16) u80 80),Z2831,Z2831⟩⟩,⟨⟨Z495,(R Z4403 u48 48),Z495,Z495⟩,⟨Z1328,Z6072,Z1328,Z1328⟩,⟨(R u120 (R u103 Z2064 103) 120),Z6737,(R u120 (R u103 Z2064 103) 120),(R u120 (R u103 Z2064 103) 120)⟩,⟨(R u124 Z3101 124),(R Z7553 u116 116),(R u124 Z3101 124),(R u124 Z3101 124)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3506,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u109 (R u93 Z654 93) 109),(R Z4859 u38 38),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u93 Z1495 93),Z6264,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2325 109),(R (R Z7080 u16 16) u80 80),(R u109 Z2325 109),(R u109 Z2325 109)⟩⟩,⟨⟨(R u84 Z183 84),Z3797,(R u84 Z183 84),(R u84 Z183 84)⟩,⟨(R u84 Z1026 84),Z5433,(R u84 Z1026 84),(R u84 Z1026 84)⟩,⟨(R Z1735 u38 38),Z6412,(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R u49 Z2588 49),Z7353,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u103 Z346 103),(R Z4134 u14 14),(R u103 Z346 103),(R u103 Z346 103)⟩,⟨Z1195,Z5962,Z1195,Z1195⟩,⟨(R Z1870 u116 116),Z6568,(R Z1870 u116 116),(R Z1870 u116 116)⟩,⟨(R u120 (R Z2892 u116 116) 120),(R (R Z7459 u16 16) u80 80),(R u120 (R Z2892 u116 116) 120),(R u120 (R Z2892 u116 116) 120)⟩⟩,⟨⟨Z511,Z4515,Z511,Z511⟩,⟨Z1362,Z6108,Z1362,Z1362⟩,⟨(R u109 Z2128 109),(R (R Z6790 u16 16) u80 80),(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R (R Z3237 u47 47) u61 61),(R Z7722 u116 116),(R (R Z3237 u47 47) u61 61),(R (R Z3237 u47 47) u61 61)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3575,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z771 u80 80),(R Z5007 u48 48),(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u93 Z1532 93),(R (R Z6306 u16 16) u80 80),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R (R Z2484 u80 80) u110 110),(R (R Z7173 u16 16) u80 80),(R (R Z2484 u80 80) u110 110),(R (R Z2484 u80 80) u110 110)⟩⟩,⟨⟨Z250,Z3849,Z250,Z250⟩,⟨(R u93 Z1077 93),(R Z5527 u48 48),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1762,Z6444,Z1762,Z1762⟩,⟨(R (R (R Z2654 u20 20) u56 56) u60 60),(R (R Z7406 u16 16) u80 80),(R (R (R Z2654 u20 20) u56 56) u60 60),(R (R (R Z2654 u20 20) u56 56) u60 60)⟩⟩,⟨⟨(R Z379 u16 16),Z4206,(R Z379 u16 16),(R Z379 u16 16)⟩,⟨(R u120 Z1231 120),Z5998,(R u120 Z1231 120),(R u120 Z1231 120)⟩,⟨(R Z1974 u110 110),Z6604,(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨(R u124 Z2988 124),(R (R (R Z7478 u16 16) u80 80) u116 116),(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩,⟨⟨Z544,(R Z4571 u48 48),Z544,Z544⟩,⟨Z1406,Z6142,Z1406,Z1406⟩,⟨Z2197,Z6856,Z2197,Z2197⟩,(R u124 Z3309 124)⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3618,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R Z905 u20 20),(R (R Z5133 u14 14) u48 48),(R Z905 u20 20),(R Z905 u20 20)⟩,⟨(R u93 Z1582 93),(R (R Z6338 u16 16) u80 80),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u113 Z2514 113),Z7206,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z289,Z3886,Z289,Z289⟩,⟨Z1116,(R (R Z5620 u38 38) u48 48),Z1116,Z1116⟩,⟨Z1821,Z6480,Z1821,Z1821⟩,⟨Z2787,(R (R Z7422 u16 16) u80 80),Z2787,Z2787⟩⟩,⟨⟨(R u1 Z408 1),Z4330,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u29 Z1267 29),Z6038,(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨(R u103 Z2025 103),(R Z6654 u116 116),(R u103 Z2025 103),(R u103 Z2025 103)⟩,⟨(R u124 Z3034 124),(R Z7506 u116 116),(R u124 Z3034 124),(R u124 Z3034 124)⟩⟩,⟨⟨Z563,(R Z4706 u48 48),Z563,Z563⟩,⟨Z1442,Z6180,Z1442,Z1442⟩,⟨Z2236,(R (R Z6942 u16 16) u80 80),Z2236,Z2236⟩,Z3366⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3467,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z595,(R Z4804 u38 38),Z595,Z595⟩,⟨(R (R u29 (R Z1483 u13 13) 29) u61 61),Z6238,(R (R u29 (R Z1483 u13 13) 29) u61 61),(R (R u29 (R Z1483 u13 13) 29) u61 61)⟩,⟨(R u124 Z2284 124),(R (R Z7068 u16 16) u80 80),(R u124 Z2284 124),(R u124 Z2284 124)⟩⟩,⟨⟨(R Z165 u20 20),Z3722,(R Z165 u20 20),(R Z165 u20 20)⟩,⟨(R u84 Z970 84),(R Z5263 u48 48),(R u84 Z970 84),(R u84 Z970 84)⟩,⟨(R Z1655 u80 80),Z6382,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u113 Z2555 113),Z7313,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R u103 Z330 103),(R Z4050 u14 14),(R u103 Z330 103),(R u103 Z330 103)⟩,⟨Z1158,(R Z5774 u48 48),Z1158,Z1158⟩,⟨Z1848,Z6542,Z1848,Z1848⟩,⟨(R u120 Z2870 120),(R (R Z7443 u16 16) u80 80),(R u120 Z2870 120),(R u120 Z2870 120)⟩⟩,⟨⟨Z499,(R Z4434 u38 38),Z499,Z499⟩,⟨Z1345,(R Z6080 u116 116),Z1345,Z1345⟩,⟨Z2069,Z6770,Z2069,Z2069⟩,⟨(R u109 (R u93 Z3147 93) 109),Z7614,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3536,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z714,(R (R Z4884 u42 42) u48 48),Z714,Z714⟩,⟨(R u93 Z1499 93),(R Z6272 u116 116),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u109 (R u103 Z2410 103) 109),Z7085,(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩⟩,⟨⟨(R u84 Z187 84),Z3811,(R u84 Z187 84),(R u84 Z187 84)⟩,⟨(R u84 Z1036 84),(R Z5464 u38 38),(R u84 Z1036 84),(R u84 Z1036 84)⟩,⟨Z1750,Z6420,Z1750,Z1750⟩,⟨(R u113 Z2612 113),Z7370,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z356,(R Z4151 u14 14),Z356,Z356⟩,⟨Z1199,(R (R Z5972 u16 16) u80 80),Z1199,Z1199⟩,⟨(R u109 (R u103 Z1911 103) 109),Z6576,(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨(R u113 Z2928 113),(R (R Z7464 u16 16) u80 80),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z518,Z4530,Z518,Z518⟩,⟨Z1370,Z6116,Z1370,Z1370⟩,⟨Z2171,Z6819,Z2171,Z2171⟩,⟨Z3260,Z7739,Z3260,Z3260⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3585,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z776,(R (R Z5037 u42 42) u48 48),Z776,Z776⟩,⟨(R u29 Z1554 29),(R (R Z6314 u16 16) u80 80),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u49 Z2491 49),(R (R Z7190 u16 16) u80 80),(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨(R (R Z272 u14 14) u38 38),Z3855,(R (R Z272 u14 14) u38 38),(R (R Z272 u14 14) u38 38)⟩,⟨Z1091,(R (R Z5554 u38 38) u48 48),Z1091,Z1091⟩,⟨(R Z1788 u39 39),Z6456,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨Z2731,(R (R Z7410 u16 16) u80 80),Z2731,Z2731⟩⟩,⟨⟨Z385,(R Z4218 u38 38),Z385,Z385⟩,⟨(R u120 Z1237 120),(R Z6006 u116 116),(R u120 Z1237 120),(R u120 Z1237 120)⟩,⟨(R u103 Z2007 103),Z6612,(R u103 Z2007 103),(R u103 Z2007 103)⟩,⟨Z3012,(R (R Z7482 u16 16) u80 80),Z3012,Z3012⟩⟩,⟨⟨Z548,(R (R Z4594 u38 38) u42 42),Z548,Z548⟩,⟨Z1410,Z6150,Z1410,Z1410⟩,⟨(R (R Z2210 u41 41) u47 47),(R (R Z6902 u16 16) u80 80),(R (R Z2210 u41 41) u47 47),(R (R Z2210 u41 41) u47 47)⟩,Z3324⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3633,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u84 Z921 84),(R (R Z5152 u14 14) u48 48),(R u84 Z921 84),(R u84 Z921 84)⟩,⟨(R u93 Z1592 93),(R (R Z6346 u16 16) u80 80),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u113 Z2518 113),Z7265,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z293,(R Z3980 u14 14),Z293,Z293⟩,⟨Z1132,(R Z5658 u48 48),Z1132,Z1132⟩,⟨Z1825,Z6488,Z1825,Z1825⟩,⟨(R Z2813 u39 39),(R (R Z7426 u16 16) u80 80),(R Z2813 u39 39),(R Z2813 u39 39)⟩⟩,⟨⟨(R u65 Z441 65),(R Z4351 u48 48),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u93 Z1292 93),Z6048,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u103 Z2029 103),(R Z6662 u116 116),(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨(R u124 Z3079 124),Z7515,(R u124 Z3079 124),(R u124 Z3079 124)⟩⟩,⟨⟨Z568,Z4737,Z568,Z568⟩,⟨(R u124 Z1446 124),Z6192,(R u124 Z1446 124),(R u124 Z1446 124)⟩,⟨Z2240,Z6946,Z2240,Z2240⟩,Z3385⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3493,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z607,(R Z4819 u42 42),Z607,Z607⟩,⟨(R u93 Z1487 93),Z6246,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨Z2290,(R (R Z7072 u16 16) u80 80),Z2290,Z2290⟩⟩,⟨⟨(R u84 Z173 84),Z3763,(R u84 Z173 84),(R u84 Z173 84)⟩,⟨Z980,(R (R Z5280 u38 38) u48 48),Z980,Z980⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6390,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R Z2574 u116 116),Z7318,(R Z2574 u116 116),(R Z2574 u116 116)⟩⟩,⟨⟨(R u103 Z335 103),Z4083,(R u103 Z335 103),(R u103 Z335 103)⟩,⟨Z1167,(R (R Z5810 u38 38) u48 48),Z1167,Z1167⟩,⟨Z1855,Z6550,Z1855,Z1855⟩,⟨(R u120 Z2880 120),(R (R (R Z7447 u16 16) u80 80) u116 116),(R u120 Z2880 120),(R u120 Z2880 120)⟩⟩,⟨⟨Z503,(R Z4452 u48 48),Z503,Z503⟩,⟨Z1353,Z6088,Z1353,Z1353⟩,⟨(R u120 Z2073 120),(R (R Z6781 u16 16) u80 80),(R u120 Z2073 120),(R u120 Z2073 120)⟩,⟨(R u62 (R u46 Z3170 46) 62),Z7651,(R u62 (R u46 Z3170 46) 62),(R u62 (R u46 Z3170 46) 62)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3545,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z722 u110 110),(R Z4930 u42 42),(R Z722 u110 110),(R Z722 u110 110)⟩,⟨(R u62 (R u29 Z1504 29) 62),Z6284,(R u62 (R u29 Z1504 29) 62),(R u62 (R u29 Z1504 29) 62)⟩,⟨(R u109 Z2420 109),Z7092,(R u109 Z2420 109),(R u109 Z2420 109)⟩⟩,⟨⟨(R (R Z218 u13 13) u37 37),Z3821,(R (R Z218 u13 13) u37 37),(R (R Z218 u13 13) u37 37)⟩,⟨(R (R u84 Z1040 84) u116 116),(R (R Z5476 u38 38) u48 48),(R (R u84 Z1040 84) u116 116),(R (R u84 Z1040 84) u116 116)⟩,⟨Z1754,(R Z6428 u116 116),Z1754,Z1754⟩,⟨(R u113 Z2616 113),(R (R Z7398 u16 16) u80 80),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z363,(R (R Z4169 u14 14) u48 48),Z363,Z363⟩,⟨Z1204,Z5980,Z1204,Z1204⟩,⟨Z1956,Z6584,Z1956,Z1956⟩,⟨Z2942,(R (R (R Z7468 u16 16) u80 80) u116 116),Z2942,Z2942⟩⟩,⟨⟨Z524,(R Z4536 u48 48),Z524,Z524⟩,⟨Z1380,Z6124,Z1380,Z1380⟩,⟨Z2178,Z6831,Z2178,Z2178⟩,⟨(R u62 Z3268 62),Z7769,(R u62 Z3268 62),(R u62 Z3268 62)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3594,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u113 (R u65 Z866 65) 113),(R (R Z5068 u14 14) u48 48),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u29 Z1564 29),(R (R Z6322 u16 16) u80 80),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u49 Z2497 49),(R (R Z7195 u16 16) u80 80),(R u49 Z2497 49),(R u49 Z2497 49)⟩⟩,⟨⟨Z281,Z3873,Z281,Z281⟩,⟨Z1099,Z5588,Z1099,Z1099⟩,⟨Z1799,Z6464,Z1799,Z1799⟩,⟨(R (R Z2757 u38 38) u56 56),(R (R Z7414 u16 16) u80 80),(R (R Z2757 u38 38) u56 56),(R (R Z2757 u38 38) u56 56)⟩⟩,⟨⟨Z395,(R Z4236 u48 48),Z395,Z395⟩,⟨(R u120 Z1242 120),Z6014,(R u120 Z1242 120),(R u120 Z1242 120)⟩,⟨(R u103 Z2012 103),Z6624,(R u103 Z2012 103),(R u103 Z2012 103)⟩,⟨(R Z3023 u60 60),Z7490,(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨Z555,(R (R Z4604 u38 38) u48 48),Z555,Z555⟩,⟨Z1414,Z6158,Z1414,Z1414⟩,⟨Z2217,(R (R Z6933 u16 16) u80 80),Z2217,Z2217⟩,Z3328⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3642,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z926,(R (R Z5186 u14 14) u48 48),Z926,Z926⟩,⟨Z1604,Z6354,Z1604,Z1604⟩,⟨(R u49 Z2523 49),(R (R Z7297 u16 16) u80 80),(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z297,Z3994,Z297,Z297⟩,⟨Z1140,(R (R Z5688 u42 42) u48 48),Z1140,Z1140⟩,⟨Z1829,Z6500,Z1829,Z1829⟩,⟨(R u120 (R u103 Z2819 103) 120),(R (R Z7431 u16 16) u80 80),(R u120 (R u103 Z2819 103) 120),(R u120 (R u103 Z2819 103) 120)⟩⟩,⟨⟨Z462,Z4374,Z462,Z462⟩,⟨Z1309,Z6056,Z1309,Z1309⟩,⟨(R (R (R (R Z2054 u38 38) u39 39) u48 48) u56 56),Z6676,(R (R (R (R Z2054 u38 38) u39 39) u48 48) u56 56),(R (R (R (R Z2054 u38 38) u39 39) u48 48) u56 56)⟩,⟨(R u124 Z3085 124),Z7522,(R u124 Z3085 124),(R u124 Z3085 124)⟩⟩,⟨⟨Z575,Z4745,Z575,Z575⟩,⟨(R u84 Z1450 84),Z6202,(R u84 Z1450 84),(R u84 Z1450 84)⟩,⟨(R (R (R Z2263 u42 42) u48 48) u60 60),Z6951,(R (R (R Z2263 u42 42) u48 48) u60 60),(R (R (R Z2263 u42 42) u48 48) u60 60)⟩,Z3403⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3500,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z614 u80 80),(R Z4833 u48 48),(R Z614 u80 80),(R Z614 u80 80)⟩,⟨(R u93 Z1491 93),Z6256,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2321 109),(R (R (R Z7076 u16 16) u80 80) u116 116),(R u109 Z2321 109),(R u109 Z2321 109)⟩⟩,⟨⟨Z178,Z3774,Z178,Z178⟩,⟨(R u84 Z1018 84),(R Z5298 u48 48),(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6402,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2578 49),Z7336,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R u103 Z342 103),(R Z4103 u48 48),(R u103 Z342 103),(R u103 Z342 103)⟩,⟨Z1180,Z5954,Z1180,Z1180⟩,⟨(R Z1865 u116 116),Z6558,(R Z1865 u116 116),(R Z1865 u116 116)⟩,⟨(R u120 (R Z2887 u116 116) 120),(R (R Z7453 u16 16) u80 80),(R u120 (R Z2887 u116 116) 120),(R u120 (R Z2887 u116 116) 120)⟩⟩,⟨⟨Z507,(R Z4494 u48 48),Z507,Z507⟩,⟨Z1357,Z6096,Z1357,Z1357⟩,⟨(R u109 Z2115 109),(R (R Z6785 u16 16) u80 80),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z3211,Z7687,Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3563,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R (R (R Z747 u13 13) u16 16) u47 47),Z4980,(R (R (R Z747 u13 13) u16 16) u47 47),(R (R (R Z747 u13 13) u16 16) u47 47)⟩,⟨(R u93 Z1527 93),(R (R Z6298 u16 16) u80 80),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u109 Z2424 109),Z7111,(R u109 Z2424 109),(R u109 Z2424 109)⟩⟩,⟨⟨(R u65 Z232 65),Z3830,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u29 Z1051 29),Z5510,(R u29 Z1051 29),(R u29 Z1051 29)⟩,⟨Z1758,Z6436,Z1758,Z1758⟩,⟨(R (R (R Z2650 u20 20) u56 56) u60 60),(R (R Z7402 u16 16) u80 80),(R (R (R Z2650 u20 20) u56 56) u60 60),(R (R (R Z2650 u20 20) u56 56) u60 60)⟩⟩,⟨⟨Z372,(R Z4186 u14 14),Z372,Z372⟩,⟨(R (R Z1226 u20 20) u56 56),Z5990,(R (R Z1226 u20 20) u56 56),(R (R Z1226 u20 20) u56 56)⟩,⟨Z1966,Z6592,Z1966,Z1966⟩,⟨(R u124 Z2975 124),(R (R (R Z7474 u16 16) u80 80) u116 116),(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩,⟨⟨Z539,(R Z4562 u42 42),Z539,Z539⟩,⟨Z1386,Z6134,Z1386,Z1386⟩,⟨(R Z2185 u110 110),(R Z6842 u116 116),(R Z2185 u110 110),(R Z2185 u110 110)⟩,(R u120 Z3298 120)⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3614,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z883,(R (R Z5110 u14 14) u48 48),Z883,Z883⟩,⟨(R u29 Z1568 29),(R (R Z6330 u16 16) u80 80),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u113 Z2509 113),(R (R Z7200 u16 16) u80 80),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z285,Z3880,Z285,Z285⟩,⟨Z1108,(R Z5608 u38 38),Z1108,Z1108⟩,⟨Z1815,(R Z6472 u116 116),Z1815,Z1815⟩,⟨(R u120 Z2772 120),(R (R Z7418 u16 16) u80 80),(R u120 Z2772 120),(R u120 Z2772 120)⟩⟩,⟨⟨(R Z403 u80 80),Z4316,(R Z403 u80 80),(R Z403 u80 80)⟩,⟨(R u120 (R u84 Z1246 84) 120),Z6024,(R u120 (R u84 Z1246 84) 120),(R u120 (R u84 Z1246 84) 120)⟩,⟨(R u103 Z2020 103),Z6638,(R u103 Z2020 103),(R u103 Z2020 103)⟩,⟨(R u124 Z3030 124),(R Z7495 u116 116),(R u124 Z3030 124),(R u124 Z3030 124)⟩⟩,⟨⟨Z559,(R (R Z4656 u42 42) u48 48),Z559,Z559⟩,⟨(R (R Z1437 u20 20) u60 60),Z6166,(R (R Z1437 u20 20) u60 60),(R (R Z1437 u20 20) u60 60)⟩,⟨Z2223,(R (R Z6937 u16 16) u80 80),Z2223,Z2223⟩,Z3352⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3649,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R Z957 u20 20),(R Z5228 u42 42),(R Z957 u20 20),(R Z957 u20 20)⟩,⟨Z1628,Z6362,Z1628,Z1628⟩,⟨(R u49 Z2527 49),(R (R (R Z7301 u16 16) u80 80) u116 116),(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z302,(R Z4014 u38 38),Z302,Z302⟩,⟨Z1145,(R Z5712 u48 48),Z1145,Z1145⟩,⟨Z1833,Z6518,Z1833,Z1833⟩,⟨(R u120 (R u103 Z2823 103) 120),(R (R Z7435 u16 16) u80 80),(R u120 (R u103 Z2823 103) 120),(R u120 (R u103 Z2823 103) 120)⟩⟩,⟨⟨Z488,(R Z4386 u38 38),Z488,Z488⟩,⟨Z1322,Z6064,Z1322,Z1322⟩,⟨(R u120 (R u103 Z2059 103) 120),Z6696,(R u120 (R u103 Z2059 103) 120),(R u120 (R u103 Z2059 103) 120)⟩,⟨(R u124 Z3094 124),Z7536,(R u124 Z3094 124),(R u124 Z3094 124)⟩⟩,⟨⟨Z585,(R (R Z4763 u14 14) u48 48),Z585,Z585⟩,⟨(R u124 (R u84 Z1454 84) 124),(R Z6210 u116 116),(R u124 (R u84 Z1454 84) 124),(R u124 (R u84 Z1454 84) 124)⟩,⟨(R u124 Z2271 124),Z6955,(R u124 Z2271 124),(R u124 Z2271 124)⟩,Z3432⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3463,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z591 u16 16),(R Z4779 u48 48),(R Z591 u16 16),(R Z591 u16 16)⟩,⟨(R u124 (R u84 Z1459 84) 124),Z6228,(R u124 (R u84 Z1459 84) 124),(R u124 (R u84 Z1459 84) 124)⟩,⟨(R u124 Z2280 124),Z7039,(R u124 Z2280 124),(R u124 Z2280 124)⟩⟩,⟨⟨Z159,Z3694,Z159,Z159⟩,⟨(R u84 Z967 84),(R Z5253 u48 48),(R u84 Z967 84),(R u84 Z967 84)⟩,⟨Z1650,Z6376,Z1650,Z1650⟩,⟨(R u49 Z2532 49),Z7309,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R Z323 u39 39),(R Z4031 u48 48),(R Z323 u39 39),(R Z323 u39 39)⟩,⟨Z1151,(R Z5746 u48 48),Z1151,Z1151⟩,⟨Z1838,Z6536,Z1838,Z1838⟩,⟨(R u103 Z2833 103),(R (R Z7440 u16 16) u80 80),(R u103 Z2833 103),(R u103 Z2833 103)⟩⟩,⟨⟨Z496,(R Z4404 u48 48),Z496,Z496⟩,⟨Z1329,Z6074,Z1329,Z1329⟩,⟨(R u103 Z2065 103),(R (R Z6749 u16 16) u80 80),(R u103 Z2065 103),(R u103 Z2065 103)⟩,⟨(R u124 (R Z3102 u116 116) 124),(R Z7555 u116 116),(R u124 (R Z3102 u116 116) 124),(R u124 (R Z3102 u116 116) 124)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3527,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u109 (R u93 Z660 93) 109),Z4862,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1496 93),Z6266,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 Z2326 109),(R (R Z7081 u16 16) u80 80),(R u109 Z2326 109),(R u109 Z2326 109)⟩⟩,⟨⟨(R u84 Z184 84),Z3799,(R u84 Z184 84),(R u84 Z184 84)⟩,⟨(R u84 Z1027 84),(R Z5438 u48 48),(R u84 Z1027 84),(R u84 Z1027 84)⟩,⟨(R Z1736 u42 42),Z6414,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u49 Z2589 49),Z7355,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z347,(R Z4136 u14 14),Z347,Z347⟩,⟨Z1196,Z5964,Z1196,Z1196⟩,⟨(R u109 (R u103 Z1899 103) 109),Z6570,(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨(R u49 Z2895 49),(R (R Z7461 u16 16) u80 80),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z512,Z4516,Z512,Z512⟩,⟨Z1363,(R (R Z6110 u16 16) u80 80),Z1363,Z1363⟩,⟨Z2133,(R (R Z6791 u16 16) u80 80),Z2133,Z2133⟩,⟨Z3242,Z7733,Z3242,Z3242⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3578,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z772 u80 80),(R Z5012 u38 38),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u93 Z1534 93),(R (R Z6308 u16 16) u80 80),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R (R Z2485 u80 80) u110 110),Z7174,(R (R Z2485 u80 80) u110 110),(R (R Z2485 u80 80) u110 110)⟩⟩,⟨⟨Z259,Z3852,Z259,Z259⟩,⟨(R u93 Z1082 93),(R Z5537 u48 48),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1763,Z6448,Z1763,Z1763⟩,⟨(R u49 Z2682 49),(R (R Z7407 u16 16) u80 80),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z380,Z4210,Z380,Z380⟩,⟨(R u84 Z1232 84),Z6000,(R u84 Z1232 84),(R u84 Z1232 84)⟩,⟨(R Z1975 u110 110),(R Z6606 u116 116),(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R Z2997 u126 126),(R (R Z7479 u16 16) u80 80),(R Z2997 u126 126),(R Z2997 u126 126)⟩⟩,⟨⟨Z545,(R Z4572 u48 48),Z545,Z545⟩,⟨Z1407,Z6144,Z1407,Z1407⟩,⟨Z2198,(R Z6857 u116 116),Z2198,Z2198⟩,Z3317⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3619,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R Z906 u20 20),(R (R Z5143 u14 14) u48 48),(R Z906 u20 20),(R Z906 u20 20)⟩,⟨(R u93 Z1583 93),(R (R Z6340 u16 16) u80 80),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u113 Z2515 113),Z7208,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z290,Z3935,Z290,Z290⟩,⟨Z1117,(R (R Z5633 u42 42) u48 48),Z1117,Z1117⟩,⟨Z1822,Z6482,Z1822,Z1822⟩,⟨Z2802,(R (R Z7423 u16 16) u80 80),Z2802,Z2802⟩⟩,⟨⟨(R (R Z429 u13 13) u41 41),(R Z4334 u38 38),(R (R Z429 u13 13) u41 41),(R (R Z429 u13 13) u41 41)⟩,⟨(R u93 Z1281 93),(R (R Z6042 u16 16) u80 80),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u103 Z2026 103),(R Z6656 u116 116),(R u103 Z2026 103),(R u103 Z2026 103)⟩,⟨(R u124 Z3035 124),Z7511,(R u124 Z3035 124),(R u124 Z3035 124)⟩⟩,⟨⟨Z564,(R Z4707 u48 48),Z564,Z564⟩,⟨(R u124 Z1443 124),Z6182,(R u124 Z1443 124),(R u124 Z1443 124)⟩,⟨Z2237,(R (R Z6943 u16 16) u80 80),Z2237,Z2237⟩,Z3373⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3488,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z599,(R Z4808 u48 48),Z599,Z599⟩,⟨(R u93 Z1484 93),Z6240,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u124 Z2285 124),(R (R Z7069 u16 16) u80 80),(R u124 Z2285 124),(R u124 Z2285 124)⟩⟩,⟨⟨(R Z166 u20 20),Z3724,(R Z166 u20 20),(R Z166 u20 20)⟩,⟨(R u84 Z971 84),Z5271,(R u84 Z971 84),(R u84 Z971 84)⟩,⟨(R Z1656 u80 80),Z6384,(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨(R u113 Z2556 113),(R Z7314 u116 116),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z331,Z4062,Z331,Z331⟩,⟨Z1160,(R Z5782 u48 48),Z1160,Z1160⟩,⟨Z1849,Z6544,Z1849,Z1849⟩,⟨(R u120 Z2874 120),(R (R Z7444 u16 16) u80 80),(R u120 Z2874 120),(R u120 Z2874 120)⟩⟩,⟨⟨Z500,(R Z4442 u42 42),Z500,Z500⟩,⟨Z1347,Z6082,Z1347,Z1347⟩,⟨(R u120 Z2070 120),Z6771,(R u120 Z2070 120),(R u120 Z2070 120)⟩,⟨(R u109 (R u93 Z3150 93) 109),Z7635,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩⟩,⟨⟨⟨Z35,Z3538,Z35,Z35⟩,⟨(R (R Z719 u80 80) u110 110),(R Z4889 u48 48),(R (R Z719 u80 80) u110 110),(R (R Z719 u80 80) u110 110)⟩,⟨Z1500,Z6276,Z1500,Z1500⟩,⟨(R u109 Z2411 109),Z7086,(R u109 Z2411 109),(R u109 Z2411 109)⟩⟩,⟨⟨Z189,Z3813,Z189,Z189⟩,⟨(R (R u84 Z1037 84) u116 116),(R Z5468 u48 48),(R (R u84 Z1037 84) u116 116),(R (R u84 Z1037 84) u116 116)⟩,⟨Z1751,Z6422,Z1751,Z1751⟩,⟨(R u113 Z2613 113),Z7376,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z357,(R (R Z4154 u14 14) u38 38),Z357,Z357⟩,⟨Z1200,Z5974,Z1200,Z1200⟩,⟨(R u109 (R u103 Z1912 103) 109),(R Z6578 u116 116),(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨(R u113 Z2933 113),(R (R Z7465 u16 16) u80 80),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z519,(R Z4533 u48 48),Z519,Z519⟩,⟨Z1374,Z6118,Z1374,Z1374⟩,⟨Z2172,Z6820,Z2172,Z2172⟩,⟨Z3261,Z7741,Z3261,Z3261⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3589,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z830,(R Z5042 u48 48),Z830,Z830⟩,⟨(R u29 Z1555 29),(R (R Z6316 u16 16) u80 80),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u49 Z2492 49),(R (R Z7191 u16 16) u80 80),(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨Z275,Z3861,Z275,Z275⟩,⟨Z1095,(R (R Z5567 u42 42) u48 48),Z1095,Z1095⟩,⟨Z1789,Z6458,Z1789,Z1789⟩,⟨Z2734,(R (R Z7411 u16 16) u80 80),Z2734,Z2734⟩⟩,⟨⟨Z386,(R Z4226 u42 42),Z386,Z386⟩,⟨(R u84 Z1238 84),(R Z6008 u116 116),(R u84 Z1238 84),(R u84 Z1238 84)⟩,⟨(R u103 Z2008 103),Z6614,(R u103 Z2008 103),(R u103 Z2008 103)⟩,⟨Z3016,(R (R Z7484 u16 16) u80 80),Z3016,Z3016⟩⟩,⟨⟨Z550,(R (R Z4601 u38 38) u48 48),Z550,Z550⟩,⟨Z1411,Z6152,Z1411,Z1411⟩,⟨(R (R Z2211 u41 41) u47 47),(R (R Z6917 u16 16) u80 80),(R (R Z2211 u41 41) u47 47),(R (R Z2211 u41 41) u47 47)⟩,Z3325⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3635,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u84 Z922 84),(R (R (R Z5160 u14 14) u38 38) u48 48),(R u84 Z922 84),(R u84 Z922 84)⟩,⟨(R u93 Z1593 93),(R (R Z6348 u16 16) u80 80),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u113 Z2519 113),(R (R Z7293 u16 16) u80 80),(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z294,Z3982,Z294,Z294⟩,⟨Z1133,(R Z5665 u42 42),Z1133,Z1133⟩,⟨Z1826,Z6494,Z1826,Z1826⟩,⟨(R u120 Z2815 120),(R (R Z7427 u16 16) u80 80),(R u120 Z2815 120),(R u120 Z2815 120)⟩⟩,⟨⟨(R u65 Z447 65),(R Z4352 u48 48),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u93 Z1293 93),Z6050,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2030,(R Z6664 u116 116),Z2030,Z2030⟩,⟨(R u124 Z3081 124),(R Z7516 u116 116),(R u124 Z3081 124),(R u124 Z3081 124)⟩⟩,⟨⟨Z569,Z4739,Z569,Z569⟩,⟨(R u84 Z1447 84),Z6194,(R u84 Z1447 84),(R u84 Z1447 84)⟩,⟨Z2241,Z6948,Z2241,Z2241⟩,Z3392⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3495,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z611,Z4820,Z611,Z611⟩,⟨(R u93 Z1488 93),Z6248,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2318 109),(R (R Z7073 u16 16) u80 80),(R u109 Z2318 109),(R u109 Z2318 109)⟩⟩,⟨⟨(R u84 Z175 84),Z3765,(R u84 Z175 84),(R u84 Z175 84)⟩,⟨Z988,(R Z5292 u42 42),Z988,Z988⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6392,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2575,Z7323,Z2575,Z2575⟩⟩,⟨⟨(R u103 Z336 103),(R Z4086 u38 38),(R u103 Z336 103),(R u103 Z336 103)⟩,⟨Z1169,(R (R Z5838 u42 42) u48 48),Z1169,Z1169⟩,⟨Z1857,Z6552,Z1857,Z1857⟩,⟨(R u120 Z2881 120),(R (R Z7448 u16 16) u80 80),(R u120 Z2881 120),(R u120 Z2881 120)⟩⟩,⟨⟨Z504,Z4466,Z504,Z504⟩,⟨Z1354,Z6090,Z1354,Z1354⟩,⟨(R u120 Z2075 120),(R (R Z6782 u16 16) u80 80),(R u120 Z2075 120),(R u120 Z2075 120)⟩,⟨(R u62 (R u46 Z3175 46) 62),(R Z7661 u116 116),(R u62 (R u46 Z3175 46) 62),(R u62 (R u46 Z3175 46) 62)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3546,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z724,(R Z4932 u48 48),Z724,Z724⟩,⟨(R u29 Z1505 29),Z6288,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 Z2421 109),Z7093,(R u109 Z2421 109),(R u109 Z2421 109)⟩⟩,⟨⟨(R u65 Z221 65),Z3823,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R (R u84 Z1041 84) u116 116),(R (R Z5489 u42 42) u48 48),(R (R u84 Z1041 84) u116 116),(R (R u84 Z1041 84) u116 116)⟩,⟨Z1755,Z6430,Z1755,Z1755⟩,⟨(R u113 Z2617 113),(R (R Z7399 u16 16) u80 80),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z365,(R (R Z4170 u14 14) u48 48),Z365,Z365⟩,⟨Z1209,Z5984,Z1209,Z1209⟩,⟨Z1957,Z6586,Z1957,Z1957⟩,⟨Z2946,(R (R Z7469 u16 16) u80 80),Z2946,Z2946⟩⟩,⟨⟨Z525,Z4550,Z525,Z525⟩,⟨Z1381,Z6128,Z1381,Z1381⟩,⟨Z2182,Z6839,Z2182,Z2182⟩,⟨(R u124 (R u120 Z3295 120) 124),(R Z7770 u116 116),(R u124 (R u120 Z3295 120) 124),(R u124 (R u120 Z3295 120) 124)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3595,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u113 (R u65 Z872 65) 113),(R (R Z5093 u14 14) u38 38),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u29 Z1565 29),(R (R Z6324 u16 16) u80 80),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u49 Z2505 49),(R (R (R Z7196 u16 16) u80 80) u116 116),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z282,Z3874,Z282,Z282⟩,⟨Z1101,Z5592,Z1101,Z1101⟩,⟨Z1801,Z6466,Z1801,Z1801⟩,⟨(R u120 Z2763 120),(R (R Z7415 u16 16) u80 80),(R u120 Z2763 120),(R u120 Z2763 120)⟩⟩,⟨⟨Z398,Z4250,Z398,Z398⟩,⟨(R u120 Z1243 120),Z6016,(R u120 Z1243 120),(R u120 Z1243 120)⟩,⟨(R u103 Z2013 103),(R Z6630 u116 116),(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨(R u124 Z3026 124),Z7491,(R u124 Z3026 124),(R u124 Z3026 124)⟩⟩,⟨⟨Z556,(R Z4618 u38 38),Z556,Z556⟩,⟨Z1416,Z6160,Z1416,Z1416⟩,⟨Z2219,(R (R Z6934 u16 16) u80 80),Z2219,Z2219⟩,Z3333⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3644,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z927,Z5212,Z927,Z927⟩,⟨Z1606,Z6356,Z1606,Z1606⟩,⟨(R u49 Z2524 49),(R (R Z7298 u16 16) u80 80),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z298,Z3998,Z298,Z298⟩,⟨Z1142,(R Z5693 u48 48),Z1142,Z1142⟩,⟨Z1830,Z6508,Z1830,Z1830⟩,⟨(R u120 Z2820 120),(R (R Z7432 u16 16) u80 80),(R u120 Z2820 120),(R u120 Z2820 120)⟩⟩,⟨⟨Z473,Z4378,Z473,Z473⟩,⟨Z1310,Z6058,Z1310,Z1310⟩,⟨(R (R (R Z2055 u39 39) u48 48) u56 56),Z6678,(R (R (R Z2055 u39 39) u48 48) u56 56),(R (R (R Z2055 u39 39) u48 48) u56 56)⟩,⟨(R u124 Z3088 124),Z7524,(R u124 Z3088 124),(R u124 Z3088 124)⟩⟩,⟨⟨Z579,(R Z4746 u48 48),Z579,Z579⟩,⟨Z1451,Z6204,Z1451,Z1451⟩,⟨(R (R Z2266 u42 42) u60 60),Z6952,(R (R Z2266 u42 42) u60 60),(R (R Z2266 u42 42) u60 60)⟩,Z3417⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3501,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z615,(R Z4844 u48 48),Z615,Z615⟩,⟨(R u93 Z1492 93),Z6258,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 Z2322 109),(R (R Z7077 u16 16) u80 80),(R u109 Z2322 109),(R u109 Z2322 109)⟩⟩,⟨⟨(R u84 Z179 84),Z3793,(R u84 Z179 84),(R u84 Z179 84)⟩,⟨(R u84 Z1020 84),(R Z5306 u48 48),(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6404,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2579 49),(R Z7337 u116 116),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z343,(R Z4104 u48 48),Z343,Z343⟩,⟨Z1181,Z5956,Z1181,Z1181⟩,⟨(R Z1867 u116 116),Z6560,(R Z1867 u116 116),(R Z1867 u116 116)⟩,⟨(R u120 (R Z2888 u116 116) 120),(R (R Z7454 u16 16) u80 80),(R u120 (R Z2888 u116 116) 120),(R u120 (R Z2888 u116 116) 120)⟩⟩,⟨⟨Z508,(R Z4495 u48 48),Z508,Z508⟩,⟨Z1358,Z6102,Z1358,Z1358⟩,⟨(R u109 Z2116 109),(R (R Z6786 u16 16) u80 80),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z3216,Z7688,Z3216,Z3216⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3564,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R (R (R Z748 u13 13) u16 16) u47 47),Z4981,(R (R (R Z748 u13 13) u16 16) u47 47),(R (R (R Z748 u13 13) u16 16) u47 47)⟩,⟨(R u93 Z1528 93),(R (R Z6300 u16 16) u80 80),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨Z2466,Z7120,Z2466,Z2466⟩⟩,⟨⟨(R u65 Z233 65),Z3843,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u29 Z1057 29),(R Z5516 u48 48),(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨Z1759,Z6438,Z1759,Z1759⟩,⟨(R (R Z2651 u20 20) u56 56),(R (R Z7403 u16 16) u80 80),(R (R Z2651 u20 20) u56 56),(R (R Z2651 u20 20) u56 56)⟩⟩,⟨⟨(R Z374 u16 16),Z4194,(R Z374 u16 16),(R Z374 u16 16)⟩,⟨(R (R Z1227 u20 20) u56 56),Z5992,(R (R Z1227 u20 20) u56 56),(R (R Z1227 u20 20) u56 56)⟩,⟨Z1969,Z6596,Z1969,Z1969⟩,⟨(R u124 Z2976 124),(R (R (R Z7475 u16 16) u80 80) u116 116),(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨Z541,(R Z4563 u42 42),Z541,Z541⟩,⟨Z1394,Z6136,Z1394,Z1394⟩,⟨(R Z2187 u110 110),Z6848,(R Z2187 u110 110),(R Z2187 u110 110)⟩,(R u120 Z3299 120)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3615,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z900,(R Z5117 u14 14),Z900,Z900⟩,⟨(R u29 Z1569 29),(R (R Z6332 u16 16) u80 80),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u113 Z2510 113),(R (R Z7201 u16 16) u80 80),(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z286,Z3881,Z286,Z286⟩,⟨Z1111,Z5611,Z1111,Z1111⟩,⟨Z1818,Z6474,Z1818,Z1818⟩,⟨(R u120 Z2773 120),(R (R Z7419 u16 16) u80 80),(R u120 Z2773 120),(R u120 Z2773 120)⟩⟩,⟨⟨(R Z404 u80 80),Z4318,(R Z404 u80 80),(R Z404 u80 80)⟩,⟨Z1254,Z6030,Z1254,Z1254⟩,⟨(R u103 Z2021 103),Z6640,(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨(R u124 Z3031 124),Z7502,(R u124 Z3031 124),(R u124 Z3031 124)⟩⟩,⟨⟨Z560,(R Z4674 u48 48),Z560,Z560⟩,⟨(R (R Z1438 u20 20) u60 60),Z6172,(R (R Z1438 u20 20) u60 60),(R (R Z1438 u20 20) u60 60)⟩,⟨Z2224,(R (R Z6938 u16 16) u80 80),Z2224,Z2224⟩,Z3353⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3651,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R Z958 u20 20),(R Z5230 u48 48),(R Z958 u20 20),(R Z958 u20 20)⟩,⟨(R Z1629 u16 16),Z6364,(R Z1629 u16 16),(R Z1629 u16 16)⟩,⟨(R u49 Z2528 49),(R (R Z7305 u16 16) u80 80),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z303,(R Z4016 u38 38),Z303,Z303⟩,⟨Z1146,Z5716,Z1146,Z1146⟩,⟨Z1834,Z6520,Z1834,Z1834⟩,⟨(R u103 Z2827 103),(R (R Z7436 u16 16) u80 80),(R u103 Z2827 103),(R u103 Z2827 103)⟩⟩,⟨⟨Z489,(R Z4394 u42 42),Z489,Z489⟩,⟨Z1323,Z6066,Z1323,Z1323⟩,⟨(R u103 Z2060 103),Z6704,(R u103 Z2060 103),(R u103 Z2060 103)⟩,⟨(R u124 Z3097 124),(R Z7546 u116 116),(R u124 Z3097 124),(R u124 Z3097 124)⟩⟩,⟨⟨(R Z586 u16 16),Z4769,(R Z586 u16 16),(R Z586 u16 16)⟩,⟨(R u124 Z1455 124),Z6216,(R u124 Z1455 124),(R u124 Z1455 124)⟩,⟨Z2272,Z6956,Z2272,Z2272⟩,Z3434⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3464,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z593,Z4799,Z593,Z593⟩,⟨(R u29 Z1469 29),(R (R Z6234 u16 16) u80 80),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u124 Z2282 124),(R (R Z7053 u16 16) u80 80),(R u124 Z2282 124),(R u124 Z2282 124)⟩⟩,⟨⟨(R Z162 u20 20),Z3716,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R u84 Z968 84),Z5257,(R u84 Z968 84),(R u84 Z968 84)⟩,⟨(R Z1653 u80 80),(R Z6378 u116 116),(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R u113 Z2553 113),Z7310,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R Z325 u39 39),(R Z4032 u48 48),(R Z325 u39 39),(R Z325 u39 39)⟩,⟨Z1154,(R (R Z5756 u38 38) u48 48),Z1154,Z1154⟩,⟨Z1845,Z6538,Z1845,Z1845⟩,⟨(R u120 Z2868 120),(R (R Z7441 u16 16) u80 80),(R u120 Z2868 120),(R u120 Z2868 120)⟩⟩,⟨⟨Z497,Z4426,Z497,Z497⟩,⟨Z1330,Z6076,Z1330,Z1330⟩,⟨(R u120 (R u103 Z2066 103) 120),(R (R Z6764 u16 16) u80 80),(R u120 (R u103 Z2066 103) 120),(R u120 (R u103 Z2066 103) 120)⟩,⟨(R u124 (R Z3103 u116 116) 124),Z7567,(R u124 (R Z3103 u116 116) 124),(R u124 (R Z3103 u116 116) 124)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3528,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u109 (R u93 Z663 93) 109),(R Z4863 u48 48),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1497 93),Z6268,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R (R u109 Z2328 109) u110 110),Z7082,(R (R u109 Z2328 109) u110 110),(R (R u109 Z2328 109) u110 110)⟩⟩,⟨⟨Z185,Z3800,Z185,Z185⟩,⟨(R u84 Z1029 84),(R Z5449 u48 48),(R u84 Z1029 84),(R u84 Z1029 84)⟩,⟨(R (R Z1737 u38 38) u42 42),Z6416,(R (R Z1737 u38 38) u42 42),(R (R Z1737 u38 38) u42 42)⟩,⟨(R u49 Z2590 49),Z7361,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z353,(R Z4138 u14 14),Z353,Z353⟩,⟨Z1197,Z5968,Z1197,Z1197⟩,⟨(R u109 Z1905 109),Z6572,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u113 Z2921 113),(R (R (R Z7462 u16 16) u80 80) u116 116),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z513,(R Z4518 u38 38),Z513,Z513⟩,⟨Z1368,(R (R Z6112 u16 16) u80 80),Z1368,Z1368⟩,⟨Z2164,(R (R Z6792 u16 16) u80 80),Z2164,Z2164⟩,⟨Z3258,Z7734,Z3258,Z3258⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3581,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z773 u80 80),(R Z5016 u48 48),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R Z1552 u126 126),(R (R Z6310 u16 16) u80 80),(R Z1552 u126 126),(R Z1552 u126 126)⟩,⟨(R (R Z2487 u80 80) u110 110),(R (R Z7188 u16 16) u80 80),(R (R Z2487 u80 80) u110 110),(R (R Z2487 u80 80) u110 110)⟩⟩,⟨⟨(R Z268 u14 14),Z3853,(R Z268 u14 14),(R Z268 u14 14)⟩,⟨(R u93 Z1083 93),Z5545,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1765,Z6452,Z1765,Z1765⟩,⟨(R u113 Z2708 113),(R (R Z7408 u16 16) u80 80),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z382,Z4214,Z382,Z382⟩,⟨(R u120 (R u84 Z1234 84) 120),Z6002,(R u120 (R u84 Z1234 84) 120),(R u120 (R u84 Z1234 84) 120)⟩,⟨(R Z1976 u110 110),(R Z6608 u116 116),(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨Z2999,(R (R Z7480 u16 16) u80 80),Z2999,Z2999⟩⟩,⟨⟨Z546,Z4586,Z546,Z546⟩,⟨Z1408,(R Z6146 u116 116),Z1408,Z1408⟩,⟨Z2199,(R Z6863 u116 116),Z2199,Z2199⟩,Z3318⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3620,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R Z907 u20 20),(R (R Z5148 u14 14) u38 38),(R Z907 u20 20),(R Z907 u20 20)⟩,⟨(R u93 Z1590 93),(R (R Z6342 u16 16) u80 80),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2516 113),(R Z7209 u116 116),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z291,Z3974,Z291,Z291⟩,⟨Z1119,(R Z5638 u48 48),Z1119,Z1119⟩,⟨Z1823,Z6484,Z1823,Z1823⟩,⟨Z2805,(R (R Z7424 u16 16) u80 80),Z2805,Z2805⟩⟩,⟨⟨(R u65 Z434 65),(R Z4336 u38 38),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u93 Z1286 93),(R (R Z6044 u16 16) u80 80),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u103 Z2027 103),(R Z6658 u116 116),(R u103 Z2027 103),(R u103 Z2027 103)⟩,⟨Z3044,Z7512,Z3044,Z3044⟩⟩,⟨⟨Z565,(R Z4708 u48 48),Z565,Z565⟩,⟨(R u84 Z1444 84),Z6184,(R u84 Z1444 84),(R u84 Z1444 84)⟩,⟨Z2238,(R (R Z6944 u16 16) u80 80),Z2238,Z2238⟩,Z3375⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3489,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z600,Z4814,Z600,Z600⟩,⟨(R u93 Z1485 93),Z6242,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u124 Z2287 124),(R (R Z7070 u16 16) u80 80),(R u124 Z2287 124),(R u124 Z2287 124)⟩⟩,⟨⟨(R Z167 u20 20),Z3729,(R Z167 u20 20),(R Z167 u20 20)⟩,⟨(R u84 Z972 84),(R Z5272 u48 48),(R u84 Z972 84),(R u84 Z972 84)⟩,⟨(R Z1657 u80 80),Z6386,(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨(R u113 Z2557 113),Z7316,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R u103 Z333 103),Z4078,(R u103 Z333 103),(R u103 Z333 103)⟩,⟨Z1161,(R (R (R Z5797 u38 38) u42 42) u48 48),Z1161,Z1161⟩,⟨Z1851,(R Z6546 u116 116),Z1851,Z1851⟩,⟨(R u120 Z2875 120),(R (R Z7445 u16 16) u80 80),(R u120 Z2875 120),(R u120 Z2875 120)⟩⟩,⟨⟨Z501,(R Z4450 u48 48),Z501,Z501⟩,⟨Z1348,Z6084,Z1348,Z1348⟩,⟨Z2071,Z6778,Z2071,Z2071⟩,⟨(R u109 (R u93 Z3151 93) 109),Z7636,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3540,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R (R Z720 u80 80) u110 110),(R Z4897 u48 48),(R (R Z720 u80 80) u110 110),(R (R Z720 u80 80) u110 110)⟩,⟨(R u29 Z1501 29),Z6278,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 Z2412 109),Z7088,(R u109 Z2412 109),(R u109 Z2412 109)⟩⟩,⟨⟨Z194,Z3818,Z194,Z194⟩,⟨(R (R u84 Z1038 84) u116 116),Z5472,(R (R u84 Z1038 84) u116 116),(R (R u84 Z1038 84) u116 116)⟩,⟨Z1752,Z6424,Z1752,Z1752⟩,⟨(R u113 Z2614 113),(R Z7377 u116 116),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z359,(R (R Z4156 u14 14) u38 38),Z359,Z359⟩,⟨Z1201,Z5976,Z1201,Z1201⟩,⟨Z1951,(R Z6580 u116 116),Z1951,Z1951⟩,⟨(R u113 Z2934 113),(R (R Z7466 u16 16) u80 80),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z521,(R Z4534 u48 48),Z521,Z521⟩,⟨Z1375,Z6120,Z1375,Z1375⟩,⟨Z2176,(R Z6823 u116 116),Z2176,Z2176⟩,⟨Z3263,(R Z7742 u116 116),Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3591,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u49 (R u1 Z840 1) 49),(R Z5050 u48 48),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u29 Z1556 29),(R (R Z6318 u16 16) u80 80),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u49 Z2495 49),(R (R Z7192 u16 16) u80 80),(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨Z276,Z3866,Z276,Z276⟩,⟨Z1096,(R Z5572 u48 48),Z1096,Z1096⟩,⟨(R u103 Z1796 103),Z6460,(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R u62 Z2743 62),(R (R Z7412 u16 16) u80 80),(R u62 Z2743 62),(R u62 Z2743 62)⟩⟩,⟨⟨Z391,(R Z4234 u48 48),Z391,Z391⟩,⟨(R u84 Z1239 84),Z6010,(R u84 Z1239 84),(R u84 Z1239 84)⟩,⟨(R u103 Z2009 103),Z6616,(R u103 Z2009 103),(R u103 Z2009 103)⟩,⟨Z3018,(R (R Z7486 u16 16) u80 80),Z3018,Z3018⟩⟩,⟨⟨Z551,(R (R Z4602 u38 38) u48 48),Z551,Z551⟩,⟨Z1412,Z6154,Z1412,Z1412⟩,⟨(R (R Z2212 u41 41) u47 47),Z6925,(R (R Z2212 u41 41) u47 47),(R (R Z2212 u41 41) u47 47)⟩,Z3326⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3639,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u84 Z923 84),(R (R (R Z5173 u14 14) u42 42) u48 48),(R u84 Z923 84),(R u84 Z923 84)⟩,⟨(R u93 Z1594 93),Z6350,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u113 Z2521 113),(R (R Z7295 u16 16) u80 80),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z295,Z3990,Z295,Z295⟩,⟨Z1134,(R Z5667 u48 48),Z1134,Z1134⟩,⟨Z1827,Z6496,Z1827,Z1827⟩,⟨(R u120 (R u103 Z2816 103) 120),(R (R (R Z7428 u16 16) u80 80) u116 116),(R u120 (R u103 Z2816 103) 120),(R u120 (R u103 Z2816 103) 120)⟩⟩,⟨⟨Z455,Z4366,Z455,Z455⟩,⟨Z1304,Z6052,Z1304,Z1304⟩,⟨(R (R (R (R Z2051 u38 38) u39 39) u48 48) u56 56),(R Z6666 u116 116),(R (R (R (R Z2051 u38 38) u39 39) u48 48) u56 56),(R (R (R (R Z2051 u38 38) u39 39) u48 48) u56 56)⟩,⟨(R u124 Z3082 124),Z7518,(R u124 Z3082 124),(R u124 Z3082 124)⟩⟩,⟨⟨Z573,Z4741,Z573,Z573⟩,⟨(R u124 (R u84 Z1448 84) 124),Z6198,(R u124 (R u84 Z1448 84) 124),(R u124 (R u84 Z1448 84) 124)⟩,⟨Z2242,Z6949,Z2242,Z2242⟩,Z3393⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3496,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z612 u80 80),(R Z4821 u48 48),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u93 Z1489 93),Z6252,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2319 109),(R (R Z7074 u16 16) u80 80),(R u109 Z2319 109),(R u109 Z2319 109)⟩⟩,⟨⟨Z176,Z3767,Z176,Z176⟩,⟨(R u84 Z1016 84),(R (R Z5293 u42 42) u48 48),(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6396,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2576 49),Z7332,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z340,(R Z4094 u42 42),Z340,Z340⟩,⟨Z1170,(R (R Z5846 u42 42) u48 48),Z1170,Z1170⟩,⟨Z1859,Z6554,Z1859,Z1859⟩,⟨(R u120 Z2882 120),(R (R Z7451 u16 16) u80 80),(R u120 Z2882 120),(R u120 Z2882 120)⟩⟩,⟨⟨Z505,Z4470,Z505,Z505⟩,⟨Z1355,Z6092,Z1355,Z1355⟩,⟨(R u120 Z2076 120),(R (R Z6783 u16 16) u80 80),(R u120 Z2076 120),(R u120 Z2076 120)⟩,⟨(R u62 Z3176 62),Z7669,(R u62 Z3176 62),(R u62 Z3176 62)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3547,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R (R Z745 u13 13) u16 16),(R Z4961 u48 48),(R (R Z745 u13 13) u16 16),(R (R Z745 u13 13) u16 16)⟩,⟨(R u62 (R u29 Z1507 29) 62),(R (R Z6294 u16 16) u80 80),(R u62 (R u29 Z1507 29) 62),(R u62 (R u29 Z1507 29) 62)⟩,⟨(R u109 (R u103 Z2422 103) 109),Z7100,(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩⟩,⟨⟨(R u65 Z226 65),Z3824,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u29 Z1044 29),(R Z5494 u48 48),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1756,Z6432,Z1756,Z1756⟩,⟨(R Z2626 u116 116),(R (R Z7400 u16 16) u80 80),(R Z2626 u116 116),(R Z2626 u116 116)⟩⟩,⟨⟨Z366,(R (R Z4171 u14 14) u48 48),Z366,Z366⟩,⟨Z1215,Z5986,Z1215,Z1215⟩,⟨Z1962,Z6588,Z1962,Z1962⟩,⟨(R u62 Z2953 62),(R (R Z7472 u16 16) u80 80),(R u62 Z2953 62),(R u62 Z2953 62)⟩⟩,⟨⟨Z531,(R Z4554 u38 38),Z531,Z531⟩,⟨Z1382,Z6130,Z1382,Z1382⟩,⟨(R Z2183 u110 110),Z6840,(R Z2183 u110 110),(R Z2183 u110 110)⟩,⟨(R u124 Z3296 124),(R Z7776 u116 116),(R u124 Z3296 124),(R u124 Z3296 124)⟩⟩⟩,⟨⟨⟨Z88,Z3596,Z88,Z88⟩,⟨(R u113 (R u65 Z875 65) 113),(R (R Z5095 u14 14) u42 42),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u29 Z1566 29),(R (R (R Z6326 u16 16) u80 80) u116 116),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u113 Z2506 113),(R (R Z7197 u16 16) u80 80),(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z283,Z3875,Z283,Z283⟩,⟨Z1102,(R Z5593 u48 48),Z1102,Z1102⟩,⟨(R u103 Z1808 103),Z6468,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u120 Z2764 120),(R (R Z7416 u16 16) u80 80),(R u120 Z2764 120),(R u120 Z2764 120)⟩⟩,⟨⟨(R Z400 u80 80),Z4314,(R Z400 u80 80),(R Z400 u80 80)⟩,⟨(R u84 Z1244 84),Z6020,(R u84 Z1244 84),(R u84 Z1244 84)⟩,⟨(R u103 Z2015 103),(R Z6632 u116 116),(R u103 Z2015 103),(R u103 Z2015 103)⟩,⟨(R u124 Z3028 124),Z7492,(R u124 Z3028 124),(R u124 Z3028 124)⟩⟩,⟨⟨Z557,(R (R Z4654 u42 42) u48 48),Z557,Z557⟩,⟨Z1419,Z6162,Z1419,Z1419⟩,⟨Z2220,(R (R Z6935 u16 16) u80 80),Z2220,Z2220⟩,Z3339⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3645,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z934,(R Z5215 u42 42),Z934,Z934⟩,⟨Z1624,Z6358,Z1624,Z1624⟩,⟨(R u49 Z2525 49),(R (R Z7299 u16 16) u80 80),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z299,Z4003,Z299,Z299⟩,⟨Z1143,(R Z5701 u48 48),Z1143,Z1143⟩,⟨Z1831,(R Z6512 u116 116),Z1831,Z1831⟩,⟨(R u120 (R u103 Z2821 103) 120),(R (R Z7433 u16 16) u80 80),(R u120 (R u103 Z2821 103) 120),(R u120 (R u103 Z2821 103) 120)⟩⟩,⟨⟨(R Z480 u14 14),Z4382,(R Z480 u14 14),(R Z480 u14 14)⟩,⟨Z1316,Z6060,Z1316,Z1316⟩,⟨(R u103 Z2057 103),Z6680,(R u103 Z2057 103),(R u103 Z2057 103)⟩,⟨(R u124 Z3090 124),Z7532,(R u124 Z3090 124),(R u124 Z3090 124)⟩⟩,⟨⟨Z580,(R Z4753 u14 14),Z580,Z580⟩,⟨(R u124 Z1452 124),Z6206,(R u124 Z1452 124),(R u124 Z1452 124)⟩,⟨(R (R (R Z2268 u42 42) u48 48) u60 60),(R Z6953 u116 116),(R (R (R Z2268 u42 42) u48 48) u60 60),(R (R (R Z2268 u42 42) u48 48) u60 60)⟩,Z3422⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3503,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z616 u80 80),Z4849,(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R u93 Z1493 93),Z6260,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2323 109),(R (R Z7078 u16 16) u80 80),(R u109 Z2323 109),(R u109 Z2323 109)⟩⟩,⟨⟨(R u84 Z181 84),Z3794,(R u84 Z181 84),(R u84 Z181 84)⟩,⟨(R u84 Z1021 84),(R Z5422 u38 38),(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨Z1712,Z6408,Z1712,Z1712⟩,⟨(R u49 Z2586 49),Z7344,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨(R u103 Z344 103),(R Z4122 u14 14),(R u103 Z344 103),(R u103 Z344 103)⟩,⟨Z1191,Z5958,Z1191,Z1191⟩,⟨(R Z1868 u116 116),Z6562,(R Z1868 u116 116),(R Z1868 u116 116)⟩,⟨(R u120 (R Z2889 u116 116) 120),(R (R (R Z7455 u16 16) u80 80) u116 116),(R u120 (R Z2889 u116 116) 120),(R u120 (R Z2889 u116 116) 120)⟩⟩,⟨⟨Z509,(R Z4496 u48 48),Z509,Z509⟩,⟨Z1359,Z6104,Z1359,Z1359⟩,⟨(R u109 Z2121 109),(R (R (R Z6787 u16 16) u80 80) u116 116),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R (R Z3234 u47 47) u61 61),Z7705,(R (R Z3234 u47 47) u61 61),(R (R Z3234 u47 47) u61 61)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3572,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R (R Z750 u13 13) u47 47),(R Z4986 u48 48),(R (R Z750 u13 13) u47 47),(R (R Z750 u13 13) u47 47)⟩,⟨(R u93 Z1529 93),(R (R Z6302 u16 16) u80 80),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R Z2482 u110 110),Z7128,(R Z2482 u110 110),(R Z2482 u110 110)⟩⟩,⟨⟨Z244,Z3847,Z244,Z244⟩,⟨(R u93 Z1070 93),Z5522,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1760,Z6440,Z1760,Z1760⟩,⟨(R (R Z2652 u20 20) u60 60),(R (R Z7404 u16 16) u80 80),(R (R Z2652 u20 20) u60 60),(R (R Z2652 u20 20) u60 60)⟩⟩,⟨⟨(R Z377 u16 16),Z4198,(R Z377 u16 16),(R Z377 u16 16)⟩,⟨(R u84 Z1228 84),Z5994,(R u84 Z1228 84),(R u84 Z1228 84)⟩,⟨(R Z1971 u110 110),Z6600,(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨(R u124 Z2986 124),(R (R (R Z7476 u16 16) u80 80) u116 116),(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩,⟨⟨Z542,Z4566,Z542,Z542⟩,⟨Z1395,Z6138,Z1395,Z1395⟩,⟨(R Z2188 u110 110),Z6849,(R Z2188 u110 110),(R Z2188 u110 110)⟩,(R u124 (R u120 Z3307 120) 124)⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3616,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z901,(R (R Z5122 u14 14) u48 48),Z901,Z901⟩,⟨(R u93 Z1580 93),(R (R Z6334 u16 16) u80 80),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u113 Z2511 113),Z7203,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z287,Z3883,Z287,Z287⟩,⟨Z1113,(R Z5612 u48 48),Z1113,Z1113⟩,⟨Z1819,Z6476,Z1819,Z1819⟩,⟨(R u120 Z2776 120),(R (R Z7420 u16 16) u80 80),(R u120 Z2776 120),(R u120 Z2776 120)⟩⟩,⟨⟨(R Z405 u80 80),Z4326,(R Z405 u80 80),(R Z405 u80 80)⟩,⟨(R u29 Z1255 29),Z6034,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u103 Z2022 103),Z6644,(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨(R u124 Z3032 124),Z7503,(R u124 Z3032 124),(R u124 Z3032 124)⟩⟩,⟨⟨Z561,(R Z4675 u48 48),Z561,Z561⟩,⟨Z1440,(R (R Z6176 u16 16) u80 80),Z1440,Z1440⟩,⟨Z2225,(R (R Z6939 u16 16) u80 80),Z2225,Z2225⟩,Z3357⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3689,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z959 u20 20),Z5237,(R Z959 u20 20),(R Z959 u20 20)⟩,⟨(R Z1630 u16 16),Z6366,(R Z1630 u16 16),(R Z1630 u16 16)⟩,⟨(R u49 Z2529 49),(R (R Z7306 u16 16) u80 80),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z308,(R Z4022 u42 42),Z308,Z308⟩,⟨Z1147,(R (R Z5720 u38 38) u48 48),Z1147,Z1147⟩,⟨Z1835,Z6524,Z1835,Z1835⟩,⟨(R u103 Z2829 103),(R (R Z7437 u16 16) u80 80),(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨Z491,Z4398,Z491,Z491⟩,⟨Z1325,Z6068,Z1325,Z1325⟩,⟨(R u120 (R u103 Z2062 103) 120),(R (R Z6716 u16 16) u80 80),(R u120 (R u103 Z2062 103) 120),(R u120 (R u103 Z2062 103) 120)⟩,⟨(R u124 (R Z3099 u116 116) 124),Z7548,(R u124 (R Z3099 u116 116) 124),(R u124 (R Z3099 u116 116) 124)⟩⟩,⟨⟨(R Z587 u16 16),Z4770,(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R u84 Z1456 84),Z6218,(R u84 Z1456 84),(R u84 Z1456 84)⟩,⟨(R u124 Z2274 124),Z6957,(R u124 Z2274 124),(R u124 Z2274 124)⟩,Z3437⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34994 ok34994)
