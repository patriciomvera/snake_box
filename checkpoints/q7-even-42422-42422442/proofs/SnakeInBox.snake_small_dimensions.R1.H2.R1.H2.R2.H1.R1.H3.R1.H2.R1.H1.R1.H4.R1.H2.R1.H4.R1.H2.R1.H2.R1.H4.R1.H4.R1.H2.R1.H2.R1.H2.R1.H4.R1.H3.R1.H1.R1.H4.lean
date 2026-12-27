import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H1_R1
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
private def s27727 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 16577896633) (lf 1153049056546455620) (lf 57349)) (node (lf 253981) (lf 1008892084880957468) (lf 253981) (lf 253981)) (node (lf 1548443) (lf 7896071241543333707806) (lf 1548443) (lf 1548443)) (node (lf 1663131) (lf 130852286480452) (lf 1663131) (lf 1663131))) (node (node (lf 7379454317793297612932) (lf 17248952513) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 97318121824393) (lf 1008918473160097859) (lf 97318121824393) (lf 97318121824393)) (node (lf 46734412161093) (lf 7895990184446622285868) (lf 46734412161093) (lf 46734412161093)) (node (lf 1892515) (lf 5534689831825006821388) (lf 1892515) (lf 1892515))) (node (node (lf 10134659219) (lf 3522871) (lf 10134659219) (lf 10134659219)) (node (lf 131403384971407) (lf 7822230218754297856024) (lf 131403384971407) (lf 131403384971407)) (node (lf 1062970472097464460) (lf 8265042170506912530496) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 13429720636300764741676) (lf 828744799372115990) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 1253401) (lf 3260777) (lf 1253401) (lf 1253401)) (node (lf 31339772698647) (lf 7084360458003596869660) (lf 31339772698647) (lf 31339772698647)) (node (lf 12618104422856315822162) (lf 1062934733606715404) (lf 12618104422856315822162) (lf 12618104422856315822162)) (node (lf 132507057856721) (lf 936839987327434790) (lf 132507057856721) (lf 132507057856721)))) (node (node (node (lf 1335435) (lf 15638143161) (lf 9445804941206451241048) (lf 1335435)) (node (lf 794649) (lf 1080953531370700830) (lf 794649) (lf 794649)) (node (lf 12953559197) (lf 8855401012569777553438) (lf 12953559197) (lf 12953559197)) (node (lf 1810637) (lf 666607516205088776) (lf 1810637) (lf 1810637))) (node (node (lf 5167751181) (lf 3162383) (lf 5167751181) (lf 5167751181)) (node (lf 8560118009301034123400) (lf 1144046257687216240) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 15503908999) (lf 9371864818334892130348) (lf 15503908999) (lf 15503908999)) (node (lf 16443580645) (lf 7674584203072756809742) (lf 16443580645) (lf 16443580645))) (node (node (lf 117108257235091) (lf 3178821) (lf 117108257235091) (lf 117108257235091)) (node (lf 62126769446957) (lf 8265042148516679974936) (lf 62126769446957) (lf 62126769446957)) (node (lf 62127843418185) (lf 9372026958916594040896) (lf 62127843418185) (lf 62127843418185)) (node (lf 8855504637150434525356) (lf 9076734915458884042774) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 48932092846101) (lf 3309941) (lf 48932092846101) (lf 48932092846101)) (node (lf 135801968418983) (lf 9371810766343270563868) (lf 135801968418983) (lf 135801968418983)) (node (lf 53332287348821) (lf 747682760227078164) (lf 53332287348821) (lf 53332287348821)) (node (lf 16577880275) (lf 8781478938181588418608) (lf 16577880275) (lf 16577880275)))) (node (node (node (lf 11074117765) (lf 115457138711704186634747966) (lf 11074117765) (lf 11074117765)) (node (lf 125906229469349) (lf 1144009971319988270) (lf 125906229469349) (lf 125906229469349)) (node (lf 4228243487) (lf 954862088324022324) (lf 4228243487) (lf 4228243487)) (node (lf 14967038111) (lf 7969786148149640167432) (lf 14967038111) (lf 14967038111))) (node (node (lf 25840603750411) (lf 3359007) (lf 25840603750411) (lf 25840603750411)) (node (lf 90673421238059478307651620) (lf 756691609017630744) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 15638077641) (lf 8265105211006091182126) (lf 15638077641) (lf 15638077641)) (node (lf 16040911015) (lf 8781325800401094754324) (lf 16040911015) (lf 16040911015))) (node (node (lf 7822230220957885309060) (lf 3391829) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 1080969475564880044) (lf 7822131141761518780444) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 1080987069898653896) (lf 9372026976508780085344) (lf 1080987069898653896) (lf 1080987069898653896)) (node (lf 140203773485231) (lf 9445480653445977653284) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 972861642219094152) (lf 3441023) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 1405158271937331224) (lf 819747501761806366) (lf 1405158271937331224) (lf 1405158271937331224)) (node (lf 15101272279) (lf 1044925283906158628) (lf 15101272279) (lf 15101272279)) (node (lf 2007253) (lf 9003074054247129382960) (lf 2007253) (lf 2007253)))) (node (node (node (lf 1171591) (lf 17249067249) (lf 1171591) (lf 1171591)) (node (lf 127005338443943) (lf 918839882200670272) (lf 127005338443943) (lf 127005338443943)) (node (lf 70922862534705) (lf 1080969474960392256) (lf 70922862534705) (lf 70922862534705)) (node (lf 1153045214564942040) (lf 7969930263337716285448) (lf 1153045214564942040) (lf 1153045214564942040))) (node (node (lf 5435940873) (lf 3391789) (lf 5435940873) (lf 5435940873)) (node (lf 1433647) (lf 963862689435271192) (lf 1433647) (lf 1433647)) (node (lf 59928820162629) (lf 8855401024664405458996) (lf 59928820162629) (lf 59928820162629)) (node (lf 15638241449) (lf 9445669795834234535956) (lf 15638241449) (lf 15638241449))) (node (node (lf 100615985504407) (lf 3440987) (lf 100615985504407) (lf 100615985504407)) (node (lf 64325255864357) (lf 7084324429206577840156) (lf 64325255864357) (lf 64325255864357)) (node (lf 102762974726246480931749908) (lf 1098963530357309448) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 70926084186217) (lf 8781587017975575740452) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 103914386137229) (lf 1008889885857701912) (lf 103914386137229) (lf 103914386137229)) (node (lf 12416622761) (lf 7822203200455068467230) (lf 12416622761) (lf 12416622761)) (node (lf 778315) (lf 1107982275759226928) (lf 778315) (lf 778315)) (node (lf 16577880279) (lf 9445705844422462865464) (lf 16577880279) (lf 16577880279))))) (node (node (node (node (lf 548871) (lf 16577798361) (lf 1153055653616320580) (lf 548871)) (node (lf 4362330137) (lf 783713201077731358) (lf 4362330137) (lf 4362330137)) (node (lf 1466539) (lf 7527172388865490616350) (lf 1466539) (lf 1466539)) (node (lf 6510321741) (lf 1062963871671484496) (lf 6510321741) (lf 6510321741))) (node (node (lf 1006739467) (lf 3187075) (lf 1006739467) (lf 1006739467)) (node (lf 128104447402121) (lf 1008922875703066708) (lf 128104447402121) (lf 128104447402121)) (node (lf 97926090784102505085681668) (lf 7527082324569524437036) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1089999768121016482) (lf 9445525676248111906828) (lf 1089999768121016482) (lf 1089999768121016482))) (node (node (lf 14161207443) (lf 3309881) (lf 14161207443) (lf 14161207443)) (node (lf 8781442908838841073806) (lf 7379517368183718068248) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 14027415695) (lf 7896125303430559924288) (lf 14027415695) (lf 14027415695)) (node (lf 15906726061) (lf 9445561710542689075222) (lf 15906726061) (lf 15906726061))) (node (node (lf 48929945346069) (lf 3309933) (lf 48929945346069) (lf 48929945346069)) (node (lf 65424633258023) (lf 8855247889082935050268) (lf 65424633258023) (lf 65424633258023)) (node (lf 14564384979) (lf 698139315632504846) (lf 14564384979) (lf 14564384979)) (node (lf 141303419314353) (lf 7969930279830390702118) (lf 141303419314353) (lf 141303419314353)))) (node (node (node (lf 1409359877) (lf 1153056760108089528) (lf 1409359877) (lf 1409359877)) (node (lf 319523) (lf 95668787241006) (lf 319523) (lf 319523)) (node (lf 1548469) (lf 9372026940224896368670) (lf 1548469) (lf 1548469)) (node (lf 6510338135) (lf 675614715459846152) (lf 6510338135) (lf 6510338135))) (node (node (lf 95118293049477) (lf 3195157) (lf 95118293049477) (lf 95118293049477)) (node (lf 11745468587) (lf 6346382606463792283672) (lf 11745468587) (lf 11745468587)) (node (lf 57729796874309) (lf 9372026947921477763116) (lf 57729796874309) (lf 57729796874309)) (node (lf 16443547813) (lf 7674638246268285353998) (lf 16443547813) (lf 16443547813))) (node (node (lf 99516339658901) (lf 3293509) (lf 99516339658901) (lf 99516339658901)) (node (lf 97318524526761) (lf 8265096191712208519192) (lf 97318524526761) (lf 97318524526761)) (node (lf 7583965261) (lf 9371954905720602493000) (lf 7583965261) (lf 7583965261)) (node (lf 13503584177088541573222) (lf 9445705825730765193238) (lf 13503584177088541573222) (lf 13503584177088541573222))) (node (node (lf 48932092846089) (lf 3228023) (lf 48932092846089) (lf 48932092846089)) (node (lf 7010591510958326464662) (lf 7822338307344378200092) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 53332287348761) (lf 1044920335634071572) (lf 53332287348761) (lf 53332287348761)) (node (lf 2007157) (lf 936845484885573680) (lf 2007157) (lf 2007157)))) (node (node (node (lf 1006706695) (lf 141304358953199) (lf 1006706695) (lf 1006706695)) (node (lf 8412490009117514285188) (lf 1008905283517022260) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 12953575599) (lf 1144013272673927220) (lf 12953575599) (lf 12953575599)) (node (lf 1843297) (lf 7674674271766769500168) (lf 1843297) (lf 1843297))) (node (node (lf 11745222795) (lf 3195173) (lf 11745222795) (lf 11745222795)) (node (lf 95119232770189) (lf 7084261376612771282968) (lf 95119232770189) (lf 95119232770189)) (node (lf 15638012041) (lf 7822239241346715402292) (lf 15638012041) (lf 15638012041)) (node (lf 1908841) (lf 7674584206371291693076) (lf 1908841) (lf 1908841))) (node (node (lf 47832447000599) (lf 3359063) (lf 47832447000599) (lf 47832447000599)) (node (lf 3557187603) (lf 9371657643955939688476) (lf 3557187603) (lf 3557187603)) (node (lf 16309199059) (lf 698140414741495816) (lf 16309199059) (lf 16309199059)) (node (lf 16040911023) (lf 8707655926492527198244) (lf 16040911023) (lf 16040911023))) (node (node (lf 972878684850651272) (lf 702645109250031640) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 101717107974297) (lf 963862689837924382) (lf 101717107974297) (lf 101717107974297)) (node (lf 123709622493337) (lf 91269867536422) (lf 123709622493337) (lf 123709622493337)) (node (lf 16443416757) (lf 972878680487919672) (lf 16443416757) (lf 16443416757)))) (node (node (node (lf 1122313) (lf 17249067233) (lf 1122313) (lf 1122313)) (node (lf 100617059360903) (lf 1008911876090232867) (lf 100617059360903) (lf 100617059360903)) (node (lf 141300197744817) (lf 1008916278968844360) (lf 141300197744817) (lf 141300197744817)) (node (lf 843877) (lf 9076734907762302648328) (lf 843877) (lf 843877))) (node (node (lf 106505) (lf 3359023) (lf 106505) (lf 106505)) (node (lf 61026049810471) (lf 6715389545532692463640) (lf 61026049810471) (lf 61026049810471)) (node (lf 100344827939109294114947140) (lf 7896071254737473241142) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 8855486620552901755048) (lf 8707601875600417259542) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 118209782161559) (lf 3318163) (lf 118209782161559) (lf 118209782161559)) (node (lf 101716973740181) (lf 8264916049926136627228) (lf 101716973740181) (lf 101716973740181)) (node (lf 121510599237781) (lf 698139315498287116) (lf 121510599237781) (lf 121510599237781)) (node (lf 62129722499121) (lf 8560262117887677497380) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 990895282651873428) (lf 734173611149213724) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 12953526425) (lf 7379508364282998194206) (lf 12953526425) (lf 12953526425)) (node (lf 679963) (lf 936849882931986459) (lf 679963) (lf 679963)) (node (lf 17114783927) (lf 972891874627551300) (lf 17114783927) (lf 17114783927))))) (node (node (node (node (lf 1106053) (lf 17248985305) (lf 9445705857616602398800) (lf 1106053)) (node (lf 6510092319) (lf 864777994370547742) (lf 6510092319) (lf 6510092319)) (node (lf 4362575925) (lf 8855337962174994251806) (lf 4362575925) (lf 4362575925)) (node (lf 6241755165) (lf 1071986464089030764) (lf 6241755165) (lf 6241755165))) (node (node (lf 11476770955) (lf 3318163) (lf 11476770955) (lf 11476770955)) (node (lf 101716705222793) (lf 1008923975214694486) (lf 101716705222793) (lf 101716705222793)) (node (lf 1761481) (lf 7896071249239915102252) (lf 1761481) (lf 1761481)) (node (lf 7047258181) (lf 936825693676273676) (lf 7047258181) (lf 7047258181))) (node (node (lf 29139004497941) (lf 3506491) (lf 29139004497941) (lf 29139004497941)) (node (lf 1450033) (lf 7379562404179991855128) (lf 1450033) (lf 1450033)) (node (lf 16040730767) (lf 7896161332227578953792) (lf 16040730767) (lf 16040730767)) (node (lf 132507057823917) (lf 1062931982679834646) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 31337759301641) (lf 3285391) (lf 31337759301641) (lf 31337759301641)) (node (lf 93696104730989123407855638) (lf 8264961085922410414108) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 135804653084887) (lf 792718756098211854) (lf 135804653084887) (lf 135804653084887)) (node (lf 8892402629997261095088) (lf 9445705834526858215462) (lf 8892402629997261095088) (lf 8892402629997261095088)))) (node (node (node (lf 4630618117) (lf 17248985309) (lf 4630618117) (lf 4630618117)) (node (lf 1466531) (lf 783720904101576748) (lf 1466531) (lf 1466531)) (node (lf 1564735) (lf 918828893258481708) (lf 1564735) (lf 1564735)) (node (lf 6376054815) (lf 7674584199774221926408) (lf 6376054815) (lf 6376054815))) (node (node (lf 774704907278172292) (lf 3211543) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 15772016811) (lf 7084252369413516525592) (lf 15772016811) (lf 15772016811)) (node (lf 57729259970569) (lf 8264961095818015064110) (lf 57729259970569) (lf 57729259970569)) (node (lf 7986864231) (lf 1152999578522910734) (lf 7986864231) (lf 7986864231))) (node (node (lf 117110136316053) (lf 3457353) (lf 117110136316053) (lf 117110136316053)) (node (lf 132503030849705) (lf 9372026936926361485336) (lf 132503030849705) (lf 132503030849705)) (node (lf 12396716473473078755400) (lf 8855401037858544992332) (lf 12396716473473078755400) (lf 12396716473473078755400)) (node (lf 16175194347) (lf 9003074039953478221846) (lf 16175194347) (lf 16175194347))) (node (node (lf 101715094462601) (lf 3342711) (lf 101715094462601) (lf 101715094462601)) (node (lf 9076653869361651826838) (lf 8265096193911231774748) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 48933972287513) (lf 792718756635082774) (lf 48933972287513) (lf 48933972287513)) (node (lf 13724904574675183108148) (lf 8560226095687728234544) (lf 13724904574675183108148) (lf 13724904574675183108148)))) (node (node (node (lf 2617368583) (lf 1153061708313116862) (lf 2617368583) (lf 2617368583)) (node (lf 56628540203047) (lf 900819991971561526) (lf 56628540203047) (lf 56628540203047)) (node (lf 12819292319) (lf 954863187835650102) (lf 12819292319) (lf 12819292319)) (node (lf 8657838169) (lf 9445561702846107680776) (lf 8657838169) (lf 8657838169))) (node (node (lf 11745353871) (lf 3326245) (lf 11745353871) (lf 11745353871)) (node (lf 130304007577741) (lf 7895918115857467949080) (lf 130304007577741) (lf 130304007577741)) (node (lf 7181279307) (lf 7896071253637961613364) (lf 7181279307) (lf 7181279307)) (node (lf 1621353597059760200) (lf 9076590799171296296980) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 84022336846697872777953286) (lf 3490135) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 16308936883) (lf 864783497901375516) (lf 16308936883) (lf 16308936883)) (node (lf 1089988771796639890) (lf 828747552714588168) (lf 1089988771796639890) (lf 1089988771796639890)) (node (lf 62129856946281) (lf 9076626836764408348708) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 1302683) (lf 819738699561877528) (lf 1302683) (lf 1302683)) (node (lf 12953526455) (lf 7084324430306089467934) (lf 12953526455) (lf 12953526455)) (node (lf 15101272265) (lf 828759098861748272) (lf 15101272265) (lf 15101272265)) (node (lf 2023543) (lf 1153022668267094072) (lf 2023543) (lf 2023543)))) (node (node (node (lf 110511187370119) (lf 141304358772929) (lf 110511187370119) (lf 110511187370119)) (node (lf 6715398561535624495238) (lf 1080969471201927232) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 9445602264933595545776) (lf 1008922876038611028) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 942187) (lf 9002983960264349253640) (lf 942187) (lf 942187))) (node (node (lf 663565) (lf 3244337) (lf 663565) (lf 663565)) (node (lf 91277957943850287122169870) (lf 8264916047727113371672) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 100344827939107644646129676) (lf 7896107283534492270646) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 15906726091) (lf 7674593214670058078230) (lf 15906726091) (lf 15906726091))) (node (node (lf 118208171532423) (lf 3473761) (lf 118208171532423) (lf 118208171532423)) (node (lf 134702322458773) (lf 6715398554930970476572) (lf 134702322458773) (lf 134702322458773)) (node (lf 9003002018649834406036) (lf 828739301008433164) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 111225344864161882050265136) (lf 8781713118765142343716) (lf 111225344864161882050265136) (lf 111225344864161882050265136))) (node (node (lf 2080563215) (lf 819740898585133084) (lf 2080563215) (lf 2080563215)) (node (lf 516147) (lf 9371756724247253647390) (lf 516147) (lf 516147)) (node (lf 1810643) (lf 1062950677531951160) (lf 1810643) (lf 1810643)) (node (lf 140204310421719) (lf 1107999865461932100) (lf 140204310421719) (lf 140204310421719))))) (node (node (node (node (lf 1138823) (lf 16443449529) (lf 9445831958406169002064) (lf 1138823)) (node (lf 532509) (lf 954849988058832926) (lf 532509) (lf 532509)) (node (lf 4094074909) (lf 8265096195010743402526) (lf 4094074909) (lf 4094074909)) (node (lf 15101304989) (lf 7674476113383164837896) (lf 15101304989) (lf 15101304989))) (node (node (lf 1155085) (lf 3547567) (lf 1155085) (lf 1155085)) (node (lf 6789194545579406164104) (lf 1080987066810892384) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 14430052487) (lf 8265042159511796252716) (lf 14430052487) (lf 14430052487)) (node (lf 7852564549) (lf 8781587004781436207116) (lf 7852564549) (lf 7852564549))) (node (node (lf 83418980732527781374738436) (lf 3408193) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 4362477615) (lf 8265006119719660945432) (lf 4362477615) (lf 4362477615)) (node (lf 1958031) (lf 8855401031261475225664) (lf 1958031) (lf 1958031)) (node (lf 15906676941) (lf 7969930271034297679894) (lf 15906676941) (lf 15906676941))) (node (node (lf 3825410069) (lf 3457393) (lf 3825410069) (lf 3825410069)) (node (lf 135802505339063) (lf 7822284264148849655836) (lf 135802505339063) (lf 135802505339063)) (node (lf 14430134423) (lf 1044920335231418382) (lf 14430134423) (lf 14430134423)) (node (lf 7986913395) (lf 828759093023277104) (lf 7986913395) (lf 7986913395)))) (node (node (node (lf 9463472261) (lf 140753864720572) (lf 9463472261) (lf 9463472261)) (node (lf 99517413531813) (lf 1144008871808360492) (lf 99517413531813) (lf 99517413531813)) (node (lf 8523358271) (lf 864786797241565230) (lf 8523358271) (lf 8523358271)) (node (lf 17114603743) (lf 9445471630853560107016) (lf 17114603743) (lf 17114603743))) (node (node (lf 7527046286980775231620) (lf 3375389) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 26941055082509) (lf 7895909108658213191704) (lf 26941055082509) (lf 26941055082509)) (node (lf 57730333745161) (lf 9371810776238875213870) (lf 57730333745161) (lf 57730333745161)) (node (lf 1908967) (lf 675621312529612820) (lf 1908967) (lf 1908967))) (node (node (lf 7822122132367603810436) (lf 3457357) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 132504104607917) (lf 6641539521041959993372) (lf 132504104607917) (lf 132504104607917)) (node (lf 15101206729) (lf 9371954912317672259668) (lf 15101206729) (lf 15101206729)) (node (lf 132507192058031) (lf 9445831926520331796502) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 119307280490633) (lf 3416479) (lf 119307280490633) (lf 119307280490633)) (node (lf 31339772813337) (lf 9371954881531346681884) (lf 31339772813337) (lf 31339772813337)) (node (lf 12691792317210438467608) (lf 90170355908644) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 16443662517) (lf 8781623053369664536624) (lf 16443662517) (lf 16443662517)))) (node (node (node (lf 11208302727) (lf 70927023743041) (lf 11208302727) (lf 11208302727)) (node (lf 10847144912192639614982) (lf 1144014369366499382) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 17114325151) (lf 900825489865244736) (lf 17114325151) (lf 17114325151)) (node (lf 123709890961617) (lf 1062924286098440200) (lf 123709890961617) (lf 123709890961617))) (node (node (lf 3288457229) (lf 3260711) (lf 3288457229) (lf 3288457229)) (node (lf 8707655931444491223180) (lf 819747501359153176) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 1663115) (lf 8265042163909842763828) (lf 1663115) (lf 1663115)) (node (lf 15638257833) (lf 936830091722784788) (lf 15638257833) (lf 15638257833))) (node (node (lf 87421443301523) (lf 3293529) (lf 87421443301523) (lf 87421443301523)) (node (lf 1482805) (lf 1080956280015552540) (lf 1482805) (lf 1482805)) (node (lf 64327135043605) (lf 972862740790706184) (lf 64327135043605) (lf 64327135043605)) (node (lf 62129856913489) (lf 1153011673150816292) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 1946329101) (lf 954846689523687448) (lf 1946329101) (lf 1946329101)) (node (lf 106115288703145) (lf 8855211861385427648542) (lf 106115288703145) (lf 106115288703145)) (node (lf 8265118743802991411352) (lf 1044931880975925296) (lf 8265118743802991411352) (lf 8265118743802991411352)) (node (lf 13798732086116386258998) (lf 8781587028970692018232) (lf 13798732086116386258998) (lf 13798732086116386258998)))) (node (node (node (lf 110512261243017) (lf 17248952545) (lf 110512261243017) (lf 110512261243017)) (node (lf 97318121824421) (lf 1144024264971190339) (lf 97318121824421) (lf 97318121824421)) (node (lf 1153027620096901296) (lf 1080987067146436704) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 1990885) (lf 9445777875628221857800) (lf 1990885) (lf 1990885))) (node (node (lf 5436219401) (lf 3473717) (lf 5436219401) (lf 5436219401)) (node (lf 97318524477583) (lf 8264925054926368129048) (lf 97318524477583) (lf 97318524477583)) (node (lf 1062970472298815690) (lf 9371900852629469298742) (lf 1062970472298815690) (lf 1062970472298815690)) (node (lf 1071986469458493610) (lf 7969786155846221561878) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 7896026205551489900690) (lf 3309923) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 9002839869819446395028) (lf 8264925057125391384604) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1761367) (lf 936825696562053132) (lf 1761367) (lf 1761367)) (node (lf 132507192107241) (lf 7969786164642314584102) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 999903581552459926) (lf 918820090991370268) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 94905178124558540946620442) (lf 8855256897381701435422) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 1827019) (lf 114359611818052) (lf 1827019) (lf 1827019)) (node (lf 9372058511608756486326) (lf 1071975465952673860) (lf 9372058511608756486326) (lf 9372058511608756486326)))))) (node (node (node (node (node (lf 90117) (lf 17249001705) (lf 1099008059235991620) (lf 90117)) (node (lf 4362330141) (lf 1080949679992627228) (lf 4362330141) (lf 4362330141)) (node (lf 1564851) (lf 8265006123018195828766) (lf 1564851) (lf 1564851)) (node (lf 999920077649821850) (lf 135247849619483) (lf 999920077649821850) (lf 999920077649821850))) (node (node (lf 900812294652502150) (lf 17248821441) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 128104984289447) (lf 1080976068271767619) (lf 128104984289447) (lf 128104984289447)) (node (lf 55531042086981) (lf 8264925065921484406828) (lf 55531042086981) (lf 55531042086981)) (node (lf 1990891) (lf 7674584201973245181964) (lf 1990891) (lf 1990891))) (node (node (lf 12013707411) (lf 3178809) (lf 12013707411) (lf 12013707411)) (node (lf 131403384938639) (lf 8264952076524132401176) (lf 131403384938639) (lf 131403384938639)) (node (lf 1062970472298815628) (lf 8855337980866691924032) (lf 1062970472298815628) (lf 1062970472298815628)) (node (lf 16175177963) (lf 7674674279463350894614) (lf 16175177963) (lf 16175177963))) (node (node (lf 1677910037) (lf 3309929) (lf 1677910037) (lf 1677910037)) (node (lf 65424767508519) (lf 7822230220953321111580) (lf 65424767508519) (lf 65424767508519)) (node (lf 12617996333166656897046) (lf 1071941932861472780) (lf 12617996333166656897046) (lf 12617996333166656897046)) (node (lf 132507057856689) (lf 1062940778772856870) (lf 132507057856689) (lf 132507057856689)))) (node (node (node (lf 1335443) (lf 1153056760913526968) (lf 9445831962804215513176) (lf 1335443)) (node (lf 6510092313) (lf 1080950779504255006) (lf 6510092313) (lf 6510092313)) (node (lf 1581245) (lf 9371909846634584522782) (lf 1581245) (lf 1581245)) (node (lf 14832738461) (lf 7674512142180183867400) (lf 14832738461) (lf 14832738461))) (node (node (lf 42334217805837) (lf 3244303) (lf 42334217805837) (lf 42334217805837)) (node (lf 8560118009301034107016) (lf 1144046255204073539) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 126458200129670) (lf 8265105209906579554348) (lf 126458200129670) (lf 126458200129670)) (node (lf 15638241445) (lf 6494001589552452780046) (lf 15638241445) (lf 15638241445))) (node (node (lf 99516339626131) (lf 3195205) (lf 99516339626131) (lf 99516339626131)) (node (lf 7583703085) (lf 8855337958876459368472) (lf 7583703085) (lf 7583703085)) (node (lf 5436448841) (lf 8265060189303468556360) (lf 5436448841) (lf 5436448841)) (node (lf 1957999) (lf 9445669796933746163734) (lf 1957999) (lf 1957999))) (node (node (lf 3825410057) (lf 3342709) (lf 3825410057) (lf 3825410057)) (node (lf 135801968418967) (lf 7527172387765978988572) (lf 135801968418967) (lf 135801968418967)) (node (lf 48934106603593) (lf 792718756500865044) (lf 48934106603593) (lf 48934106603593)) (node (lf 16577880243) (lf 9002839867066505691184) (lf 16577880243) (lf 16577880243)))) (node (node (node (lf 11074183301) (lf 115457138711704186634616894) (lf 11074183301) (lf 11074183301)) (node (lf 125905424130181) (lf 864790095440904244) (lf 125905424130181) (lf 125905424130181)) (node (lf 8523341871) (lf 963869287578779700) (lf 8523341871) (lf 8523341871)) (node (lf 2089183) (lf 9076590792574226530312) (lf 2089183) (lf 2089183))) (node (node (lf 9961448981879698046982) (lf 3408159) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 90673421238059478307651596) (lf 6420178589958019465240) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 14027399305) (lf 8855446057362144362542) (lf 14027399305) (lf 14027399305)) (node (lf 2023655) (lf 9076473705580984451092) (lf 2023655) (lf 2023655))) (node (node (lf 1237015) (lf 3424597) (lf 1237015) (lf 1237015)) (node (lf 1080969475564880040) (lf 7895918118056491204636) (lf 1080969475564880040) (lf 1080969475564880040)) (node (lf 1728595) (lf 698134917183275016) (lf 1728595) (lf 1728595)) (node (lf 16040943791) (lf 6789194542823244169252) (lf 16040943791) (lf 16040943791))) (node (node (lf 972878684850667668) (lf 3473791) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 1405158271937314840) (lf 864783498035593246) (lf 1405158271937314840) (lf 1405158271937314840)) (node (lf 123709622509721) (lf 1062939682415673380) (lf 123709622509721) (lf 123709622509721)) (node (lf 2007221) (lf 9445804919216218685488) (lf 2007221) (lf 2007221)))) (node (node (node (lf 11208417415) (lf 17249067233) (lf 11208417415) (lf 11208417415)) (node (lf 100616656707719) (lf 954868685058244672) (lf 100616656707719) (lf 100616656707719)) (node (lf 8657575993) (lf 1144019869743693888) (lf 8657575993) (lf 8657575993)) (node (lf 1153045214564942032) (lf 8560226073697495678984) (lf 1153045214564942032) (lf 1153045214564942032))) (node (node (lf 401423) (lf 3440941) (lf 401423) (lf 401423)) (node (lf 26941189316623) (lf 1008898685709058072) (lf 26941189316623) (lf 26941189316623)) (node (lf 44535388872717) (lf 8855446060660679245876) (lf 44535388872717) (lf 44535388872717)) (node (lf 16175145161) (lf 6493992586751244533782) (lf 16175145161) (lf 16175145161))) (node (node (lf 118208171548823) (lf 3473755) (lf 118208171548823) (lf 118208171548823)) (node (lf 64325255864341) (lf 7527046286976412385308) (lf 64325255864341) (lf 64325255864341)) (node (lf 102762974726248130400518164) (lf 1107970729612066824) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 62129722695729) (lf 9002947946860493013028) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 121506572181645) (lf 1080947480969371672) (lf 121506572181645) (lf 121506572181645)) (node (lf 12416622745) (lf 7895990176750040891422) (lf 12416622745) (lf 12416622745)) (node (lf 1007711) (lf 1153018270220419099) (lf 1007711) (lf 1007711)) (node (lf 16577880247) (lf 8781713129760258621496) (lf 16577880247) (lf 16577880247))))) (node (node (node (node (lf 155659) (lf 16577798329) (lf 8560262142076933308496) (lf 155659)) (node (lf 6509813785) (lf 810734798842003486) (lf 6509813785) (lf 6509813785)) (node (lf 1466523) (lf 7822320294045380313118) (lf 1466523) (lf 1466523)) (node (lf 6510321693) (lf 1071971070926241872) (lf 6510321693) (lf 6510321693))) (node (node (lf 2885804043) (lf 3195139) (lf 2885804043) (lf 2885804043)) (node (lf 97318121808009) (lf 1008922871206674499) (lf 97318121808009) (lf 97318121808009)) (node (lf 97926681079912863791333380) (lf 7822230229749414133804) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1876069) (lf 828739301813977100) (lf 1876069) (lf 1876069))) (node (node (lf 14161436819) (lf 3359035) (lf 14161436819) (lf 14161436819)) (node (lf 8781505959783715651726) (lf 8264961083723387158552) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 1827025) (lf 8265060184905422045248) (lf 1827025) (lf 1827025)) (node (lf 130307900154029) (lf 936831191234412566) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 1677910025) (lf 3162479) (lf 1677910025) (lf 1677910025)) (node (lf 34638307581975) (lf 9371756723147742019612) (lf 34638307581975) (lf 34638307581975)) (node (lf 135804250415315) (lf 698140415144149006) (lf 135804250415315) (lf 135804250415315)) (node (lf 132506789224625) (lf 9445669805729839185958) (lf 132506789224625) (lf 132506789224625)))) (node (node (node (lf 2483101701) (lf 1153055660596461752) (lf 2483101701) (lf 2483101701)) (node (lf 1351843) (lf 100066833752118) (lf 1351843) (lf 1351843)) (node (lf 12684992669) (lf 783720904437121068) (lf 12684992669) (lf 12684992669)) (node (lf 8523620447) (lf 7674521149379438624776) (lf 8523620447) (lf 8523620447))) (node (node (lf 112710479093893) (lf 3277077) (lf 112710479093893) (lf 112710479093893)) (node (lf 11611234443) (lf 6420169582758764707864) (lf 11611234443) (lf 11611234443)) (node (lf 44535120437257) (lf 7084360467899201519662) (lf 44535120437257) (lf 44535120437257)) (node (lf 7449944167) (lf 8781442890692871716878) (lf 7449944167) (lf 7449944167))) (node (node (lf 117108525703317) (lf 3342661) (lf 117108525703317) (lf 117108525703317)) (node (lf 106114751783085) (lf 8265105198911463276568) (lf 106114751783085) (lf 106114751783085)) (node (lf 6510223433) (lf 9372026963314640552008) (lf 6510223433) (lf 6510223433)) (node (lf 13503521126143666995246) (lf 8781695096670051434518) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 84122774184073) (lf 3252619) (lf 84122774184073) (lf 84122774184073)) (node (lf 9076653869361651925158) (lf 8265060165114212745244) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 48934106505241) (lf 1062934734143586324) (lf 48934106505241) (lf 48934106505241)) (node (lf 1675403390463279188) (lf 1071953475719954480) (lf 1675403390463279188) (lf 1675403390463279188)))) (node (node (node (lf 1543577607) (lf 1153061708850118878) (lf 1543577607) (lf 1543577607)) (node (lf 8412526037914533249156) (lf 1008905279020490804) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 12953575583) (lf 864791195288076342) (lf 12953575583) (lf 12953575583)) (node (lf 8657838173) (lf 8560117987306438590472) (lf 8657838173) (lf 8657838173))) (node (node (lf 96217938911367) (lf 3227941) (lf 96217938911367) (lf 96217938911367)) (node (lf 130303739125901) (lf 7379409281792660979736) (lf 130303739125901) (lf 130303739125901)) (node (lf 119311039013001) (lf 8264961099116549947444) (lf 119311039013001) (lf 119311039013001)) (node (lf 13282160193960349040712) (lf 6789194534027151147028) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 47830836371463) (lf 3408215) (lf 47830836371463) (lf 47830836371463)) (node (lf 7717953587) (lf 774711505353801756) (lf 7717953587) (lf 7717953587)) (node (lf 14295916691) (lf 738675560167014408) (lf 14295916691) (lf 14295916691)) (node (lf 17114718383) (lf 9002803831672416895012) (lf 17114718383) (lf 17114718383))) (node (node (lf 237595) (lf 711652308504789016) (lf 237595) (lf 237595)) (node (lf 12416639157) (lf 1008898686111711262) (lf 12416639157) (lf 12416639157)) (node (lf 14564368585) (lf 1062940781927301158) (lf 14564368585) (lf 14564368585)) (node (lf 16443547861) (lf 1044936275599589432) (lf 16443547861) (lf 16443547861)))) (node (node (node (lf 4899151881) (lf 17249067201) (lf 4899151881) (lf 4899151881)) (node (lf 127005875364007) (lf 1008911880586788928) (lf 127005875364007) (lf 127005875364007)) (node (lf 141300197728433) (lf 1080973873006903368) (lf 141300197728433) (lf 141300197728433)) (node (lf 876645) (lf 9445669789237164769288) (lf 876645) (lf 876645))) (node (node (lf 3288440841) (lf 3408175) (lf 3288440841) (lf 3288440841)) (node (lf 61026049777679) (lf 7084324427007554584600) (lf 61026049777679) (lf 61026049777679)) (node (lf 100344237589254090412032012) (lf 8265006136212335362102) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 1925227) (lf 9076536757075279380502) (lf 1925227) (lf 1925227))) (node (node (lf 100615985488019) (lf 3375457) (lf 100615985488019) (lf 100615985488019)) (node (lf 134702322573461) (lf 8855211860285916020764) (lf 134702322573461) (lf 134702322573461)) (node (lf 134704738771093) (lf 738675560435449868) (lf 134704738771093) (lf 134704738771093)) (node (lf 70926084153393) (lf 8707836070477622345764) (lf 70926084153393) (lf 70926084153393))) (node (node (lf 990895282651873420) (lf 711654507528044572) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 12416524441) (lf 7896017198347805163550) (lf 12416524441) (lf 12416524441)) (node (lf 614427) (lf 936849887965347896) (lf 614427) (lf 614427)) (node (lf 16577781975) (lf 1044949469739221060) (lf 16577781975) (lf 16577781975))))) (node (node (node (node (lf 1138821) (lf 17248985273) (lf 9076843033735778336848) (lf 1138821)) (node (lf 237593) (lf 900809546275553310) (lf 237593) (lf 237593)) (node (lf 4362575917) (lf 9371846796239801221150) (lf 4362575917) (lf 4362575917)) (node (lf 15101305045) (lf 1099008061853302892) (lf 15101305045) (lf 15101305045))) (node (node (lf 13624254603) (lf 3350935) (lf 13624254603) (lf 13624254603)) (node (lf 128105521225897) (lf 1008923970718318659) (lf 128105521225897) (lf 128105521225897)) (node (lf 1892553) (lf 8265006130714777223212) (lf 1892553) (lf 1892553)) (node (lf 7047258149) (lf 972854491232108556) (lf 7047258149) (lf 7047258149))) (node (node (lf 46731190542357) (lf 3522875) (lf 46731190542357) (lf 46731190542357)) (node (lf 35737416622125) (lf 7527136356769936703512) (lf 35737416622125) (lf 35737416622125)) (node (lf 1958091) (lf 8265096213702441074752) (lf 1958091) (lf 1958091)) (node (lf 16175177933) (lf 1071939182068793366) (lf 16175177933) (lf 16175177933))) (node (node (lf 48929945346057) (lf 3342703) (lf 48929945346057) (lf 48929945346057)) (node (lf 93696104730988573316399126) (lf 8855256896282189807644) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 16577667287) (lf 85221681168398) (lf 16577667287) (lf 16577667287)) (node (lf 9445818464107209818288) (lf 9003074048749571244070) (lf 9445818464107209818288) (lf 9445818464107209818288)))) (node (node (node (lf 2483200005) (lf 16443613405) (lf 2483200005) (lf 2483200005)) (node (lf 10773348927599370608674) (lf 918828892922937388) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 4362592311) (lf 1008900885806055468) (lf 4362592311) (lf 4362592311)) (node (lf 8523603999) (lf 7969732104954111623176) (lf 8523603999) (lf 8523603999))) (node (node (lf 918820095354028164) (lf 3277079) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 8633859947400709554314) (lf 7379400274593406222360) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 57730333810761) (lf 7896071250339426730030) (lf 57730333810761) (lf 57730333810761)) (node (lf 7449927719) (lf 9076734911060837531662) (lf 7449927719) (lf 7449927719))) (node (node (lf 99516339626117) (lf 3375437) (lf 99516339626117) (lf 99516339626117)) (node (lf 132504104607919) (lf 756691609286066204) (lf 132504104607919) (lf 132504104607919)) (node (lf 14027432137) (lf 8855446073854818779212) (lf 14027432137) (lf 14027432137)) (node (lf 132507192090799) (lf 9445795897723312766998) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 119307280507017) (lf 3449251) (lf 119307280507017) (lf 119307280507017)) (node (lf 9076653868811560468630) (lf 9371900838335818137628) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 53332287234073) (lf 1062934734277804054) (lf 53332287234073) (lf 53332287234073)) (node (lf 1675403389523623988) (lf 9445669811227397324848) (lf 1675403389523623988) (lf 1675403389523623988)))) (node (node (node (lf 2617434119) (lf 1148553160883421374) (lf 2617434119) (lf 2617434119)) (node (lf 10846928735012479320070) (lf 900819985864613942) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 17114325175) (lf 963870387090407478) (lf 17114325175) (lf 17114325175)) (node (lf 8657838161) (lf 936823494653018120) (lf 8657838161) (lf 8657838161))) (node (node (lf 783713206178758790) (lf 3162407) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 130303739076749) (lf 8264852997332330070040) (lf 130303739076749) (lf 130303739076749)) (node (lf 1679563) (lf 8265006135112823734324) (lf 1679563) (lf 1679563)) (node (lf 1621357445551800392) (lf 828743699860488212) (lf 1621357445551800392) (lf 1621357445551800392))) (node (node (lf 84023517438318590189256710) (lf 3539287) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 12282388627) (lf 900812294920405020) (lf 12282388627) (lf 12282388627)) (node (lf 1744981) (lf 74771354312712) (lf 1744981) (lf 1744981)) (node (lf 70926084202605) (lf 936838887815807012) (lf 70926084202605) (lf 70926084202605))) (node (node (lf 1269907) (lf 864774695835664408) (lf 1269907) (lf 1269907)) (node (lf 101717107875993) (lf 7379472335485979164702) (lf 101717107875993) (lf 101717107875993)) (node (lf 123709622395033) (lf 96767425675312) (lf 123709622395033) (lf 123709622395033)) (node (lf 69826975031351) (lf 7969930289725995352120) (lf 69826975031351) (lf 69826975031351)))) (node (node (node (lf 92919001325701) (lf 2105585) (lf 92919001325701) (lf 92919001325701)) (node (lf 8486285992611741450374) (lf 1144019869408149568) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1153027620231151800) (lf 1080980470076670036) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 942115) (lf 9445705818034183798792) (lf 942115) (lf 942115))) (node (node (lf 5436219405) (lf 3375413) (lf 5436219405) (lf 5436219405)) (node (lf 97318524510375) (lf 6641611576436974796824) (lf 97318524510375) (lf 97318524510375)) (node (lf 100344827939109294114897932) (lf 8855337975369133785142) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 15906726059) (lf 8560036930209727168534) (lf 15906726059) (lf 15906726059))) (node (node (lf 118209782210711) (lf 3490145) (lf 118209782210711) (lf 118209782210711)) (node (lf 6936804533563976614036) (lf 7084333436405832597532) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 1098997070630109332) (lf 828747552983023628) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 111225898279995991998988336) (lf 9445795905419894161444) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 86441664369572064459407374) (lf 864780749122306076) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 516139) (lf 7084369466302363254814) (lf 516139) (lf 516139)) (node (lf 1810635) (lf 1153022668266995739) (lf 1810635) (lf 1810635)) (node (lf 140204310421687) (lf 1153035862406725700) (lf 140204310421687) (lf 140204310421687))))) (node (node (node (node (lf 1204359) (lf 17248887001) (lf 9003074076237361938520) (lf 1204359)) (node (lf 794653) (lf 963857187447791646) (lf 794653) (lf 794653)) (node (lf 4094009373) (lf 8855392005370522796062) (lf 4094009373) (lf 4094009373)) (node (lf 14832804045) (lf 9076437670186895654920) (lf 14832804045) (lf 14832804045))) (node (node (lf 3020005387) (lf 3211529) (lf 3020005387) (lf 3020005387)) (node (lf 8560118009301034123428) (lf 1080987063388209219) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 1892567) (lf 8855337969871575646252) (lf 1892567) (lf 1892567)) (node (lf 7852564517) (lf 8781713105571002810380) (lf 7852564517) (lf 7852564517))) (node (node (lf 83418980840614172431630340) (lf 3473729) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 62126769446959) (lf 8855301930079440338968) (lf 62126769446959) (lf 62126769446959)) (node (lf 1071978771065159822) (lf 9371909865326282195008) (lf 1071978771065159822) (lf 1071978771065159822)) (node (lf 15906676909) (lf 8560226081394077073430) (lf 15906676909) (lf 15906676909))) (node (node (lf 5972893717) (lf 3482023) (lf 5972893717) (lf 5972893717)) (node (lf 101717107859607) (lf 7896071240443822080028) (lf 101717107859607) (lf 101717107859607)) (node (lf 16577650839) (lf 1062934733740933134) (lf 16577650839) (lf 16577650839)) (node (lf 16577896691) (lf 7674674293757002055728) (lf 16577896691) (lf 16577896691)))) (node (node (node (lf 10000343173) (lf 140753327849660) (lf 10000343173) (lf 10000343173)) (node (lf 95119098552453) (lf 864786796906020910) (lf 95119098552453) (lf 95119098552453)) (node (lf 4228309039) (lf 900815594260594734) (lf 4228309039) (lf 4228309039)) (node (lf 15101321375) (lf 6789194527430081380360) (lf 15101321375) (lf 15101321375))) (node (node (lf 918828892453707908) (lf 3391773) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 59926672416805) (lf 8264843990133075312664) (lf 59926672416805) (lf 59926672416805)) (node (lf 12101532535098593321028) (lf 8265042160611307880494) (lf 12101532535098593321028) (lf 12101532535098593321028)) (node (lf 15638257831) (lf 7674521155976508391444) (lf 15638257831) (lf 15638257831))) (node (node (lf 7822230220957885309074) (lf 3490125) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 132504104607913) (lf 6715326497336932417564) (lf 132504104607913) (lf 132504104607913)) (node (lf 16174948553) (lf 8855446079352376918102) (lf 16174948553) (lf 16174948553)) (node (lf 17114734831) (lf 9445840933719586553878) (lf 17114734831) (lf 17114734831))) (node (node (lf 119309428007061) (lf 3359103) (lf 119309428007061) (lf 119309428007061)) (node (lf 35737953558553) (lf 9372026939125384740892) (lf 35737953558553) (lf 35737953558553)) (node (lf 12691792317210304249880) (lf 936838887815544859) (lf 12691792317210304249880) (lf 12691792317210304249880)) (node (lf 16443662549) (lf 9002983982254581809200) (lf 16443662549) (lf 16443662549)))) (node (node (node (lf 1122439) (lf 70927023611969) (lf 1122439) (lf 1122439)) (node (lf 88859811120685952352403462) (lf 900825489529700416) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 9371810785588483047582) (lf 918839888374759488) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 141302345441489) (lf 1098953083654275080) (lf 141302345441489) (lf 141302345441489))) (node (node (lf 5435940877) (lf 3309863) (lf 5435940877) (lf 5435940877)) (node (lf 8707709976289488486540) (lf 864783497632940056) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 1679437) (lf 8855337974269622157364) (lf 1679437) (lf 1679437)) (node (lf 16175145189) (lf 972858889278619668) (lf 16175145189) (lf 16175145189))) (node (node (lf 100615582834835) (lf 3342681) (lf 100615582834835) (lf 100615582834835)) (node (lf 31339638579237) (lf 6420241642551826022428) (lf 31339638579237) (lf 31339638579237)) (node (lf 102762974726248130400632900) (lf 1044920334828765192) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 62129856913457) (lf 7969930278730879074340) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 4093878293) (lf 954846689523949592) (lf 4093878293) (lf 4093878293)) (node (lf 106115288703129) (lf 6641611579735509680158) (lf 106115288703129) (lf 106115288703129)) (node (lf 778333) (lf 1062946279485440048) (lf 778333) (lf 778333)) (node (lf 13798700558169410289718) (lf 9445669815625443835960) (lf 13798700558169410289718) (lf 13798700558169410289718)))) (node (node (node (lf 756688309476966532) (lf 17248952513) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 92919941079177) (lf 954875276826345539) (lf 92919941079177) (lf 92919941079177)) (node (lf 565315) (lf 1144037461929738336) (lf 565315) (lf 565315)) (node (lf 1876131) (lf 9003074032256896827400) (lf 1876131) (lf 1876131))) (node (node (lf 10035389090457404407816) (lf 3359031) (lf 10035389090457404407816) (lf 10035389090457404407816)) (node (lf 131403519221927) (lf 8855220865286147522584) (lf 131403519221927) (lf 131403519221927)) (node (lf 990906280989769868) (lf 8265105215404137693238) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 1941613) (lf 8707655918795945803798) (lf 1941613) (lf 1941613))) (node (node (lf 7896026202252887867526) (lf 3178857) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 9002857884217955877012) (lf 8855220867485170778140) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 48934106587159) (lf 972862741059141644) (lf 48934106587159) (lf 48934106587159)) (node (lf 141303419363565) (lf 8707655927592038826022) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 999903581552459918) (lf 954848888547205148) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 1564861) (lf 7379562407478526738462) (lf 1564861) (lf 1564861)) (node (lf 1826971) (lf 114357464334404) (lf 1826971) (lf 1826971)) (node (lf 17249001717) (lf 1098997064119550020) (lf 17249001717) (lf 17249001717)))))) (node (node (node (node (node (lf 155653) (lf 17249001689) (lf 1153051255569743940) (lf 155653)) (node (lf 6509813789) (lf 1144000075715338268) (lf 6509813789) (lf 6509813789)) (node (lf 1564843) (lf 8855301933377975222302) (lf 1564843) (lf 1564843)) (node (lf 1810525) (lf 140746078847003) (lf 1810525) (lf 1810525))) (node (node (lf 900812294652502148) (lf 141303419248833) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 101716168335497) (lf 1144026463994478659) (lf 101716168335497) (lf 101716168335497)) (node (lf 46734412128261) (lf 8855220876281263800364) (lf 46734412128261) (lf 46734412128261)) (node (lf 1925283) (lf 6789194529629104635916) (lf 1925283) (lf 1925283))) (node (node (lf 14161191059) (lf 3211577) (lf 14161191059) (lf 14161191059)) (node (lf 7010555477762724118670) (lf 8855247886883911794712) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 1712331) (lf 9371846814931498893376) (lf 1712331) (lf 1712331)) (node (lf 132507057873069) (lf 8560117995003019984918) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 13745439023113) (lf 3342697) (lf 13745439023113) (lf 13745439023113)) (node (lf 65424767508503) (lf 7896017197248293535772) (lf 65424767508503) (lf 65424767508503)) (node (lf 103367511432038939215151126) (lf 1098963530625744908) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 141303419347121) (lf 1071947978161815590) (lf 141303419347121) (lf 141303419347121)))) (node (node (node (lf 729663413244969092) (lf 1153056760913395896) (lf 9445831973799331790956) (lf 729663413244969092)) (node (lf 794689) (lf 1144003926154002462) (lf 794689) (lf 794689)) (node (lf 12685058221) (lf 8855446048566051340318) (lf 12685058221) (lf 12685058221)) (node (lf 1810589) (lf 8559955857719852957704) (lf 1810589) (lf 1810589))) (node (node (lf 95118293049483) (lf 3260687) (lf 95118293049483) (lf 95118293049483)) (node (lf 1400875) (lf 5829873772398985314328) (lf 1400875) (lf 1400875)) (node (lf 1646665) (lf 8855446056262632734764) (lf 1646665) (lf 1646665)) (node (lf 16443613413) (lf 6789194530728616263694) (lf 16443613413) (lf 16443613413))) (node (node (lf 117108525670547) (lf 3227973) (lf 117108525670547) (lf 117108525670547)) (node (lf 7583834161) (lf 9371846792941266337816) (lf 7583834161) (lf 7583834161)) (node (lf 62128917192781) (lf 8855355999663247949896) (lf 62128917192781) (lf 62128917192781)) (node (lf 69826572574767) (lf 8707836062781040951318) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 5972893705) (lf 3162487) (lf 5972893705) (lf 5972893705)) (node (lf 135802505322663) (lf 8265042150715703230492) (lf 135802505322663) (lf 135802505322663)) (node (lf 48934106603545) (lf 85222083821588) (lf 48934106603545) (lf 48934106603545)) (node (lf 16309182643) (lf 9076626843361478115376) (lf 16309182643) (lf 16309182643)))) (node (node (node (lf 738671712145571973) (lf 115457138711704186097745982) (lf 738671712145571973) (lf 738671712145571973)) (node (lf 99517413499013) (lf 864790088998453300) (lf 99517413499013) (lf 99517413499013)) (node (lf 8523341855) (lf 1008905283852566580) (lf 8523341855) (lf 8523341855)) (node (lf 1826975) (lf 9445525674049088651272) (lf 1826975) (lf 1826975))) (node (node (lf 96217938911371) (lf 3490079) (lf 96217938911371) (lf 96217938911371)) (node (lf 97318390292621) (lf 6641539518842936737816) (lf 97318390292621) (lf 97318390292621)) (node (lf 15638143177) (lf 9371954891426951331886) (lf 15638143177) (lf 15638143177)) (node (lf 16577781927) (lf 9445408587055846572052) (lf 16577781927) (lf 16577781927))) (node (node (lf 30238650343447) (lf 3473749) (lf 30238650343447) (lf 30238650343447)) (node (lf 1080969475564863656) (lf 8264852999531353325596) (lf 1080969475564863656) (lf 1080969475564863656)) (node (lf 5839167571) (lf 698136016694919176) (lf 5839167571) (lf 5839167571)) (node (lf 17114718439) (lf 7674638258362913259556) (lf 17114718439) (lf 17114718439))) (node (node (lf 7969822186296669536392) (lf 3506559) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 106115288719541) (lf 900812295054622750) (lf 106115288719541) (lf 106115288719541)) (node (lf 14564384921) (lf 1071946881670430756) (lf 14564384921) (lf 14564384921)) (node (lf 16443547861) (lf 9445831940813982957616) (lf 16443547861) (lf 16443547861)))) (node (node (node (lf 1237127) (lf 17249067201) (lf 1237127) (lf 1237127)) (node (lf 127005875314855) (lf 954868679756505152) (lf 127005875314855) (lf 127005875314855)) (node (lf 8657575985) (lf 918844286421270600) (lf 8657575985) (lf 8657575985)) (node (lf 1153045214564909264) (lf 8781587002582412951560) (lf 1153045214564909264) (lf 1153045214564909264))) (node (node (lf 663567) (lf 3457325) (lf 663567) (lf 663567)) (node (lf 61026184060967) (lf 1080956279747117080) (lf 61026184060967) (lf 61026184060967)) (node (lf 59928820162573) (lf 9371954894725486215220) (lf 59928820162573) (lf 59928820162573)) (node (lf 16175145129) (lf 6789140491931134230550) (lf 16175145129) (lf 16175145129))) (node (node (lf 100615582834823) (lf 3490139) (lf 100615582834823) (lf 100615582834823)) (node (lf 64324987297813) (lf 7822194192156302082076) (lf 64324987297813) (lf 64324987297813)) (node (lf 119311307530389) (lf 1153006725885853704) (lf 119311307530389) (lf 119311307530389)) (node (lf 70926084186193) (lf 9076734923155465437220) (lf 70926084186193) (lf 70926084186193))) (node (node (lf 846763051944411276) (lf 1143997876691820568) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 106115288604825) (lf 8264925058224903012382) (lf 106115288604825) (lf 106115288604825)) (node (lf 778267) (lf 1153018272033013808) (lf 778267) (lf 778267)) (node (lf 17114783975) (lf 9445795916415010439224) (lf 17114783975) (lf 17114783975))))) (node (node (node (node (lf 286739) (lf 16577667257) (lf 9002983999846767853648) (lf 286739)) (node (lf 532511) (lf 819741998096760862) (lf 532511) (lf 532511)) (node (lf 1400987) (lf 7896107270340352737310) (lf 1400987) (lf 1400987)) (node (lf 6241820749) (lf 1062968269717995608) (lf 6241820749) (lf 6241820749))) (node (node (lf 5033287691) (lf 3285391) (lf 5033287691) (lf 5033287691)) (node (lf 128104984289445) (lf 1080980466318344259) (lf 128104984289445) (lf 128104984289445)) (node (lf 97926681115941660810297348) (lf 8264952087519248678956) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7315726437) (lf 7674674273965792755724) (lf 7315726437) (lf 7315726437))) (node (node (lf 7748434236364146507923) (lf 3391803) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 8781505959783715618958) (lf 8855256894083166552088) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 1958097) (lf 8855355995265201438784) (lf 1958097) (lf 1958097)) (node (lf 16175177957) (lf 972859988790247446) (lf 16175177957) (lf 16175177957))) (node (node (lf 3825410071) (lf 3244399) (lf 3825410071) (lf 3825410071)) (node (lf 65424633159703) (lf 7084369465202851627036) (lf 65424633159703) (lf 65424633159703)) (node (lf 119311441748119) (lf 738675560569667598) (lf 119311441748119) (lf 119311441748119)) (node (lf 9445818464107210014928) (lf 8707836071577133973542) (lf 9445818464107210014928) (lf 9445818464107210014928)))) (node (node (node (lf 4630585349) (lf 1040507) (lf 4630585349) (lf 4630585349)) (node (lf 1368227) (lf 105564391891008) (lf 1368227) (lf 1368227)) (node (lf 1548461) (lf 864785697729937452) (lf 1548461) (lf 1548461)) (node (lf 6510338079) (lf 8559964864919107715080) (lf 6510338079) (lf 6510338079))) (node (node (lf 112711552835717) (lf 3326229) (lf 112711552835717) (lf 112711552835717)) (node (lf 15772000427) (lf 6641530511643681980440) (lf 15772000427) (lf 15772000427)) (node (lf 57730333745221) (lf 7822230230848925761582) (lf 57730333745221) (lf 57730333745221)) (node (lf 7986815079) (lf 9076590795872761413646) (lf 7986815079) (lf 7986815079))) (node (node (lf 99516071190661) (lf 3375433) (lf 99516071190661) (lf 99516071190661)) (node (lf 132503030849709) (lf 8855446045267516456984) (lf 132503030849709) (lf 132503030849709)) (node (lf 7583965257) (lf 8855392030659290234956) (lf 7583965257) (lf 7583965257)) (node (lf 13503584177088541540398) (lf 9076843001849941131286) (lf 13503584177088541540398) (lf 13503584177088541540398))) (node (node (lf 101715094462613) (lf 3277175) (lf 101715094462613) (lf 101715094462613)) (node (lf 9076653869361651925142) (lf 8855355975473992138780) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 53332287332425) (lf 1071941933398343700) (lf 53332287332425) (lf 53332287332425)) (node (lf 1675403390463279156) (lf 1153018270220582960) (lf 1675403390463279156) (lf 1675403390463279156)))) (node (node (node (lf 2617319431) (lf 1153061708850118846) (lf 2617319431) (lf 2617319431)) (node (lf 8412526040113556504708) (lf 1144013269854871604) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 17114341567) (lf 900819992307105846) (lf 17114341567) (lf 17114341567)) (node (lf 70925010280529) (lf 8707691939896383438856) (lf 70925010280529) (lf 70925010280529))) (node (node (lf 10671480967) (lf 3260709) (lf 10671480967) (lf 10671480967)) (node (lf 103915728511117) (lf 7526983234382605828120) (lf 103915728511117) (lf 103915728511117)) (node (lf 1044953874766045320) (lf 7527136372163099492404) (lf 1044953874766045320) (lf 1044953874766045320)) (node (lf 1621357445551800420) (lf 7674638249566820237332) (lf 1621357445551800420) (lf 1621357445551800420))) (node (node (lf 47832447049751) (lf 3424599) (lf 47832447049751) (lf 47832447049751)) (node (lf 12282405043) (lf 810740302372831260) (lf 12282405043) (lf 12282405043)) (node (lf 16309215443) (lf 747682759421771784) (lf 16309215443) (lf 16309215443)) (node (lf 9372026984762366017710) (lf 9445525689442251440164) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 253979) (lf 783709902542848024) (lf 253979) (lf 253979)) (node (lf 106115288719529) (lf 1144006674933071902) (lf 106115288719529) (lf 106115288719529)) (node (lf 119311307448473) (lf 1071947981182058534) (lf 119311307448473) (lf 119311307448473)) (node (lf 16443547829) (lf 1062950674377506872) (lf 16443547829) (lf 16443547829)))) (node (node (node (lf 9740205143286557491204) (lf 141304358904033) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 127005338427527) (lf 1008911876090257472) (lf 127005338427527) (lf 127005338427527)) (node (lf 141300197695665) (lf 1008918477992099916) (lf 141300197695665) (lf 141300197695665)) (node (lf 942181) (lf 8560262102494514708488) (lf 942181) (lf 942181))) (node (node (lf 5435924489) (lf 3457327) (lf 5435924489) (lf 5435924489)) (node (lf 91276186993368266130636814) (lf 7379472332187444281368) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 100344827885064449117683724) (lf 8855301946572114755638) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 7449976939) (lf 9445471638550141501462) (lf 7449976939) (lf 7449976939))) (node (node (lf 118208171532435) (lf 3408225) (lf 118208171532435) (lf 118208171532435)) (node (lf 101716973625493) (lf 9371720694350722990108) (lf 101716973625493) (lf 101716973625493)) (node (lf 1098999269854716114) (lf 747682759690207244) (lf 1098999269854716114) (lf 1098999269854716114)) (node (lf 62129454063665) (lf 8781623046772594769956) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 8117414155484147122316) (lf 774704902311346204) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 7084382990303170461848) (lf 8264952079822667284510) (lf 7084382990303170461848) (lf 7084382990303170461848)) (node (lf 104576584825608356753915930) (lf 972878680487821339) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 16577781943) (lf 1071971067906097220) (lf 16577781943) (lf 16577781943))))) (node (node (node (node (lf 1204357) (lf 16443580633) (lf 9445777915210640457808) (lf 1204357)) (node (lf 4362313753) (lf 900806791725080606) (lf 4362313753) (lf 4362313753)) (node (lf 4362575901) (lf 8265060166213724373022) (lf 4362575901) (lf 4362575901)) (node (lf 15101305037) (lf 1108015261108060268) (lf 15101305037) (lf 15101305037))) (node (node (lf 11476787339) (lf 3449251) (lf 11476787339) (lf 11476787339)) (node (lf 128104984289417) (lf 1080981565829988419) (lf 128104984289417) (lf 128104984289417)) (node (lf 1646727) (lf 8855301941074556616748) (lf 1646727) (lf 1646727)) (node (lf 7315693637) (lf 1107962482066489356) (lf 7315693637) (lf 7315693637))) (node (node (lf 46732801155093) (lf 3350935) (lf 46732801155093) (lf 46732801155093)) (node (lf 3288719405) (lf 7822284261949826400280) (lf 3288719405) (lf 3288719405)) (node (lf 1663119) (lf 9371900858127027437632) (lf 1663119) (lf 1663119)) (node (lf 16175177901) (lf 1107967979624628246) (lf 16175177901) (lf 16175177901))) (node (node (lf 48932092846103) (lf 3375473) (lf 48932092846103) (lf 48932092846103)) (node (lf 101717107957911) (lf 7379562406379015110684) (lf 101717107957911) (lf 101717107957911)) (node (lf 14564384919) (lf 936833944174329870) (lf 14564384919) (lf 14564384919)) (node (lf 9445818464106941382832) (lf 9445795906519405789222) (lf 9445818464106941382832) (lf 9445818464106941382832)))) (node (node (node (lf 4630683653) (lf 140753864851676) (lf 4630683653) (lf 4630683653)) (node (lf 10773348923200854310916) (lf 1008900885470511148) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 4362592303) (lf 1080958479844114476) (lf 4362592303) (lf 4362592303)) (node (lf 15101321431) (lf 8707601867903835865096) (lf 15101321431) (lf 15101321431))) (node (node (lf 918828891447050372) (lf 3293463) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 1417261) (lf 7526974227183351070744) (lf 1417261) (lf 1417261)) (node (lf 48933703852041) (lf 8265006131814288850990) (lf 48933703852041) (lf 48933703852041)) (node (lf 7986798631) (lf 8781713106670514438158) (lf 7986798631) (lf 7986798631))) (node (node (lf 117108525670533) (lf 3391821) (lf 117108525670533) (lf 117108525670533)) (node (lf 106114751766697) (lf 6346391615862070296604) (lf 106114751766697) (lf 106114751766697)) (node (lf 15101206733) (lf 9372026965513663807564) (lf 15101206733) (lf 15101206733)) (node (lf 140203907735783) (lf 9076870023447705403414) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 119309428007063) (lf 3187075) (lf 119309428007063) (lf 119309428007063)) (node (lf 1515577) (lf 8265105201110486532124) (lf 1515577) (lf 1515577)) (node (lf 12691792317210438565912) (lf 792723704772952100) (lf 12691792317210438565912) (lf 12691792317210438565912)) (node (lf 2007283) (lf 8560262124484747264048) (lf 2007283) (lf 2007283)))) (node (node (node (lf 9597689991) (lf 2105473) (lf 9597689991) (lf 9597689991)) (node (lf 10847144912193109418018) (lf 1008906383028650038) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 12819226783) (lf 1008906383364194358) (lf 12819226783) (lf 12819226783)) (node (lf 106390194929471084095537232) (lf 972852292208853000) (lf 106390194929471084095537232) (lf 106390194929471084095537232))) (node (node (lf 1006739465) (lf 3211559) (lf 1006739465) (lf 1006739465)) (node (lf 6936768500368374268044) (lf 8855148807692109463576) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 13758980235) (lf 8855301945472603127860) (lf 13758980235) (lf 13758980235)) (node (lf 1621357445551784008) (lf 7674674278363839266836) (lf 1621357445551784008) (lf 1621357445551784008))) (node (node (lf 84023517546404981246148614) (lf 3211609) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 16308953267) (lf 918826693429919772) (lf 16308953267) (lf 16308953267)) (node (lf 64327403610181) (lf 85221278515208) (lf 64327403610181) (lf 64327403610181)) (node (lf 62129856946225) (lf 1062939679261229092) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 1269899) (lf 900803493190197272) (lf 1269899) (lf 1269899)) (node (lf 12416639145) (lf 7822194193255813709854) (lf 12416639145) (lf 12416639145)) (node (lf 15101272217) (lf 936845489918836784) (lf 15101272217) (lf 15101272217)) (node (lf 13798732086116386390102) (lf 8560226100085774745656) (lf 13798732086116386390102) (lf 13798732086116386390102)))) (node (node (node (lf 110511187370117) (lf 2105569) (lf 110511187370117) (lf 110511187370117)) (node (lf 8486322021408760414342) (lf 1144019866924638272) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 1153027620231151792) (lf 1008923975550238806) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 106994141370981130044981282) (lf 9003056017858387312648) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 401417) (lf 3391797) (lf 401417) (lf 401417)) (node (lf 97318524510351) (lf 7084333434206809341976) (lf 97318524510351) (lf 97318524510351)) (node (lf 130305886871693) (lf 8855355989767643299894) (lf 130305886871693) (lf 130305886871693)) (node (lf 16040943819) (lf 792716002353086486) (lf 16040943819) (lf 16040943819))) (node (node (lf 6715326495144419672198) (lf 3514795) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 9002857885867424759972) (lf 7527055294175667142684) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1098999269653364884) (lf 85221546950668) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 111225898279995991730552880) (lf 9445804912619148918820) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 855771350710796430) (lf 864776894858919964) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 516123) (lf 7379517371482252951582) (lf 516123) (lf 516123)) (node (lf 1810587) (lf 1153022668267544632) (lf 1810587) (lf 1810587)) (node (lf 140204310323415) (lf 1044953867785797700) (lf 140204310323415) (lf 140204310323415))))) (node (node (node (node (lf 1335431) (lf 17248886969) (lf 9445795934007196483672) (lf 1335431)) (node (lf 6510092317) (lf 1008895937332641822) (lf 6510092317) (lf 6510092317)) (node (lf 12953559221) (lf 9371900839435329765406) (lf 12953559221) (lf 12953559221)) (node (lf 1810645) (lf 5534689829625983565832) (lf 1810645) (lf 1810645))) (node (node (lf 3020136461) (lf 3293449) (lf 3020136461) (lf 3020136461)) (node (lf 8560081976655523119240) (lf 1144037461594194016) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 1761415) (lf 7822338316140471222316) (lf 1761415) (lf 1761415)) (node (lf 6778560549) (lf 9076464695083194810382) (lf 6778560549) (lf 6778560549))) (node (node (lf 86321931657363) (lf 3522881) (lf 86321931657363) (lf 86321931657363)) (node (lf 7583703087) (lf 9371810764144247308312) (lf 7583703087) (lf 7583703087)) (node (lf 1712209) (lf 8855446067257749012544) (lf 1712209) (lf 1712209)) (node (lf 130307497500845) (lf 8707800033984021921814) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 31337759285257) (lf 3178869) (lf 31337759285257) (lf 31337759285257)) (node (lf 135802102669479) (lf 8265006121918684200988) (lf 135802102669479) (lf 135802102669479)) (node (lf 9076798002144061571222) (lf 1071941932995690510) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 16443662547) (lf 7969822198936891752496) (lf 16443662547) (lf 16443662547)))) (node (node (node (lf 11074084997) (lf 134156258083004) (lf 11074084997) (lf 11074084997)) (node (lf 125905692598437) (lf 864786790463569966) (lf 125905692598437) (lf 125905692598437)) (node (lf 4228309023) (lf 963865989043896366) (lf 4228309023) (lf 4228309023)) (node (lf 1827031) (lf 792708305771692040) (lf 1827031) (lf 1827031))) (node (node (lf 1171471) (lf 3473693) (lf 1171471) (lf 1171471)) (node (lf 59926672416781) (lf 8855139800492854706200) (lf 59926672416781) (lf 59926672416781)) (node (lf 12101460473106039078920) (lf 8855337970971087274030) (lf 12101460473106039078920) (lf 12101460473106039078920)) (node (lf 16577847527) (lf 7969669061156398088212) (lf 16577847527) (lf 16577847527))) (node (node (lf 7822230218758660702340) (lf 3244369) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 864788446912544936) (lf 7084261378811794538524) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 16175079633) (lf 9371954913417183887446) (lf 16175079633) (lf 16175079633)) (node (lf 16175194287) (lf 7674593222366639472676) (lf 16175194287) (lf 16175194287))) (node (node (lf 119309428007049) (lf 3383707) (lf 119309428007049) (lf 119309428007049)) (node (lf 35737953542169) (lf 774711505488019486) (lf 35737953542169) (lf 35737953542169)) (node (lf 14564384981) (lf 936838892849070116) (lf 14564384981) (lf 14564384981)) (node (lf 16443662517) (lf 9076770958549554233392) (lf 16443662517) (lf 16443662517)))) (node (node (node (lf 10134610055) (lf 70926084087873) (lf 10134610055) (lf 10134610055)) (node (lf 100617059377319) (lf 900825483422752832) (lf 100617059377319) (lf 100617059377319)) (node (lf 1581121) (lf 954868685393788992) (lf 1581121) (lf 1581121)) (node (lf 9445746397716005191888) (lf 1107960283043233800) (lf 9445746397716005191888) (lf 9445746397716005191888))) (node (node (lf 122889) (lf 3326247) (lf 122889) (lf 122889)) (node (lf 8707709974640019669132) (lf 900812294651969560) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 59928551710789) (lf 9371900851529957670964) (lf 59928551710789) (lf 59928551710789)) (node (lf 132506789388457) (lf 1044916484390289428) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 118207768879251) (lf 3359067) (lf 118207768879251) (lf 118207768879251)) (node (lf 29140480991253) (lf 6641602571436743295004) (lf 29140480991253) (lf 29140480991253)) (node (lf 102762089264516544363790356) (lf 1062934733338279944) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 70926084202545) (lf 8560226089090658467876) (lf 70926084202545) (lf 70926084202545))) (node (node (lf 6241361941) (lf 963853888912908312) (lf 6241361941) (lf 6241361941)) (node (lf 12953526453) (lf 7084333437505344225310) (lf 12953526453) (lf 12953526453)) (node (lf 761931) (lf 1071953478740197424) (lf 761931) (lf 761931)) (node (lf 13798732086115580952630) (lf 8707836081472738623544) (lf 13798732086115580952630) (lf 13798732086115580952630)))) (node (node (node (lf 900803497552822404) (lf 17248821441) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 128104447402149) (lf 963882476215304259) (lf 128104447402149) (lf 128104447402149)) (node (lf 614467) (lf 7084333445201925619756) (lf 614467) (lf 614467)) (node (lf 1925351) (lf 9003083039456151584776) (lf 1925351) (lf 1925351))) (node (node (lf 1204243) (lf 3424567) (lf 1204243) (lf 1204243)) (node (lf 131403519221903) (lf 6715425574329711493144) (lf 131403519221903) (lf 131403519221903)) (node (lf 1062963875027697804) (lf 8855446061760190873654) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 62129722466349) (lf 9002803823975835500566) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 7896026205551489900678) (lf 3211625) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 9002857885867424645268) (lf 9371729701549977747484) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 52232775720983) (lf 1044920335097200652) (lf 52232775720983) (lf 52232775720983)) (node (lf 132507192107185) (lf 8781442903887011250214) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 8191210140077751713934) (lf 963856087936163868) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 1548467) (lf 7527136360068471586846) (lf 1548467) (lf 1548467)) (node (lf 1728715) (lf 118753161936923) (lf 1728715) (lf 1728715)) (node (lf 16577896681) (lf 1153040260453302340) (lf 16577896681) (lf 16577896681)))))) (node (node (node (node (node (lf 155655) (lf 17249001657) (lf 1099009158747635780) (lf 155655)) (node (lf 253977) (lf 783715955963707422) (lf 253977) (lf 253977)) (node (lf 1564827) (lf 9371810767442782191646) (lf 1564827) (lf 1564827)) (node (lf 6510321749) (lf 1044949473161969744) (lf 6510321749) (lf 6510321749))) (node (node (lf 1138699) (lf 3162371) (lf 1138699) (lf 1138699)) (node (lf 128105521160359) (lf 963886874261880899) (lf 128105521160359) (lf 128105521160359)) (node (lf 97926681115943860034904130) (lf 7084360466799689891884) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 1990819) (lf 792710504794947596) (lf 1990819) (lf 1990819))) (node (node (lf 12013723795) (lf 3277113) (lf 12013723795) (lf 12013723795)) (node (lf 8781505959783715651750) (lf 7084369463003828371480) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 16040730827) (lf 7822338327135587500096) (lf 16040730827) (lf 16040730827)) (node (lf 15906726093) (lf 8707691947592964833302) (lf 15906726093) (lf 15906726093))) (node (node (lf 31337759301653) (lf 3244397) (lf 31337759301653) (lf 31337759301653)) (node (lf 30239992635415) (lf 8264952078723155656732) (lf 30239992635415) (lf 30239992635415)) (node (lf 12618104422856248672278) (lf 1152998479010947084) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 132507057660081) (lf 1153012772662444070) (lf 132507057660081) (lf 132507057660081)))) (node (node (node (lf 1089541) (lf 1108019664322756792) (lf 1089541) (lf 1089541)) (node (lf 303139) (lf 1144001175226966046) (lf 303139) (lf 303139)) (node (lf 12685058205) (lf 9371954882630858309662) (lf 12685058205) (lf 12685058205)) (node (lf 1826911) (lf 6789077433839769534472) (lf 1826911) (lf 1826911))) (node (node (lf 112710479093899) (lf 3457297) (lf 112710479093899) (lf 112710479093899)) (node (lf 3154485291) (lf 756690509505986584) (lf 3154485291) (lf 3154485291)) (node (lf 48933703852101) (lf 9371954890327439704108) (lf 48933703852101) (lf 48933703852101)) (node (lf 15906676901) (lf 792711604306575374) (lf 15906676901) (lf 15906676901))) (node (node (lf 86321931657349) (lf 3260741) (lf 86321931657349) (lf 86321931657349)) (node (lf 11216124835161333678124) (lf 8265060162915189489688) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 6510223437) (lf 8855446071655795523656) (lf 6510223437) (lf 6510223437)) (node (lf 69826438291503) (lf 8781623039076013375510) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 5973155865) (lf 3211639) (lf 5973155865) (lf 5973155865)) (node (lf 135801968320663) (lf 8855337961075482624028) (lf 135801968320663) (lf 135801968320663)) (node (lf 53332287348809) (lf 936833944576983060) (lf 53332287348809) (lf 53332287348809)) (node (lf 1108019665060905138) (lf 9445561724836340236336) (lf 1108019665060905138) (lf 1108019665060905138)))) (node (node (node (lf 1105927) (lf 115457101795695841518534718) (lf 1105927) (lf 1105927)) (node (lf 8412526040113757855906) (lf 963869282075697204) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 12953575607) (lf 1080962877890625588) (lf 12953575607) (lf 12953575607)) (node (lf 17114587295) (lf 828737102790721544) (lf 17114587295) (lf 17114587295))) (node (node (lf 10671480971) (lf 3178789) (lf 10671480971) (lf 10671480971)) (node (lf 130304007577771) (lf 6715326495137909162008) (lf 130304007577771) (lf 130304007577771)) (node (lf 14564270217) (lf 7084369478396991160372) (lf 14564270217) (lf 14564270217)) (node (lf 1892519) (lf 6493992585651732906004) (lf 1892519) (lf 1892519))) (node (node (lf 47830836387863) (lf 3490133) (lf 47830836387863) (lf 47830836387863)) (node (lf 3691421747) (lf 8855148809891132719132) (lf 3691421747) (lf 3691421747)) (node (lf 14430150867) (lf 698139315229851656) (lf 14430150867) (lf 14430150867)) (node (lf 140203773452463) (lf 7969786163542802956324) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 972878684850667656) (lf 3539327) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 101717107974313) (lf 954855490583167006) (lf 101717107974313) (lf 101717107974313)) (node (lf 15101272277) (lf 792724804284579878) (lf 15101272277) (lf 15101272277)) (node (lf 16443547829) (lf 936849882932084792) (lf 16443547829) (lf 16443547829)))) (node (node (node (lf 1368199) (lf 17249067249) (lf 1368199) (lf 1368199)) (node (lf 127004935774343) (lf 963875879145463872) (lf 127004935774343) (lf 127004935774343)) (node (lf 96718788228421268288241712) (lf 954873083440300104) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 1153045214430691536) (lf 9002947931467330224136) (lf 1153045214430691536) (lf 1153045214430691536))) (node (node (lf 5436219407) (lf 3506477) (lf 5436219407) (lf 5436219407)) (node (lf 61026184060943) (lf 1144006674530418712) (lf 61026184060943) (lf 61026184060943)) (node (lf 59928551661581) (lf 9372026952319524274228) (lf 59928551661581) (lf 59928551661581)) (node (lf 15638012073) (lf 7674584207470803320854) (lf 15638012073) (lf 15638012073))) (node (node (lf 118207768879239) (lf 3539291) (lf 118207768879239) (lf 118207768879239)) (node (lf 93091568025198314593337364) (lf 7895981168451274506268) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 134704470319253) (lf 698136016963354636) (lf 134704470319253) (lf 134704470319253)) (node (lf 70926084186161) (lf 9445669804630327558180) (lf 70926084186161) (lf 70926084186161))) (node (node (lf 990878240020267148) (lf 1143997876692082712) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 12953526441) (lf 7084360459103108497438) (lf 12953526441) (lf 12953526441)) (node (lf 680011) (lf 1153018270221033520) (lf 680011) (lf 680011)) (node (lf 17114783959) (lf 9445804923614265196600) (lf 17114783959) (lf 17114783959))))) (node (node (node (node (lf 77978150488493595035746308) (lf 17248985321) (lf 9076770976141740277840) (lf 77978150488493595035746308)) (node (lf 794655) (lf 864780749256523806) (lf 794655) (lf 794655)) (node (lf 855787295240175770) (lf 8265042151815214858270) (lf 855787295240175770) (lf 855787295240175770)) (node (lf 6241820701) (lf 1062977065811017832) (lf 6241820701) (lf 6241820701))) (node (node (lf 9597722763) (lf 3293443) (lf 9597722763) (lf 9597722763)) (node (lf 128104447385737) (lf 1144030862041055299) (lf 128104447385737) (lf 128104447385737)) (node (lf 97926681115943859833552900) (lf 8264961094718503436332) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 7852597349) (lf 9445561705045130936332) (lf 7852597349) (lf 7852597349))) (node (node (lf 1220629) (lf 3473723) (lf 1220629) (lf 1220629)) (node (lf 8781505959233624260750) (lf 9371765728147973521432) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1712271) (lf 9371864829330008408128) (lf 1712271) (lf 1712271)) (node (lf 132507057823949) (lf 1044917583901917206) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 5972893719) (lf 3260783) (lf 5972893719) (lf 5972893719)) (node (lf 93696104730989123407855654) (lf 7527091322972686172188) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 14967054551) (lf 747682759824424974) (lf 14967054551) (lf 14967054551)) (node (lf 9445818464107210014896) (lf 8781623047872106397734) (lf 9445818464107210014896) (lf 9445818464107210014896)))) (node (node (node (lf 2483134469) (lf 17248985325) (lf 2483134469) (lf 2483134469)) (node (lf 1400995) (lf 117659019165763) (lf 1400995) (lf 1400995)) (node (lf 1548445) (lf 900814494748966956) (lf 1548445) (lf 1548445)) (node (lf 8523604055) (lf 738665110243147784) (lf 8523604055) (lf 8523604055))) (node (node (lf 112711552966797) (lf 3162391) (lf 112711552966797) (lf 112711552966797)) (node (lf 11745452171) (lf 6715317487938654404632) (lf 11745452171) (lf 11745452171)) (node (lf 48933166948361) (lf 8264952088618760306734) (lf 48933166948361) (lf 48933166948361)) (node (lf 7047274535) (lf 9445525677347623534606) (lf 7047274535) (lf 7047274535))) (node (node (lf 117108257235077) (lf 3408201) (lf 117108257235077) (lf 117108257235077)) (node (lf 106114751783081) (lf 9371954879332323426328) (lf 106114751783081) (lf 106114751783081)) (node (lf 7584096337) (lf 8265105227498765598796) (lf 7584096337) (lf 7584096337)) (node (lf 140203907735787) (lf 9445777883324803252246) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 119307280507029) (lf 3309943) (lf 119307280507029) (lf 119307280507029)) (node (lf 9076626847213796245654) (lf 9371864809538799108124) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 53332287332377) (lf 738675561106538518) (lf 53332287332377) (lf 53332287332377)) (node (lf 1675403390463148084) (lf 7969930285327948841008) (lf 1675403390463148084) (lf 1675403390463148084)))) (node (node (node (lf 1543626759) (lf 1153061708849987774) (lf 1543626759) (lf 1543626759)) (node (lf 1368103) (lf 864791188510081078) (lf 1368103) (lf 1368103)) (node (lf 12819292335) (lf 918834390816620598) (lf 12819292335) (lf 12819292335)) (node (lf 6510288977) (lf 8781478916191355863048) (lf 6510288977) (lf 6510288977))) (node (node (lf 11745222791) (lf 3309861) (lf 11745222791) (lf 11745222791)) (node (lf 130304812916909) (lf 7822131139562495524888) (lf 130304812916909) (lf 130304812916909)) (node (lf 1663051) (lf 7822284277342989189172) (lf 1663051) (lf 1663051)) (node (lf 13282160193960349040712) (lf 9002803822876323872788) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 47832446984199) (lf 3473751) (lf 47832446984199) (lf 47832446984199)) (node (lf 12148170899) (lf 819747501627588636) (lf 12148170899) (lf 12148170899)) (node (lf 14430134419) (lf 792718755695558664) (lf 14430134419) (lf 14430134419)) (node (lf 1974385) (lf 7674674287159932289060) (lf 1974385) (lf 1974385))) (node (node (lf 1286299) (lf 810731500307120152) (lf 1286299) (lf 1286299)) (node (lf 106115288719513) (lf 6420241643651337650206) (lf 106115288719513) (lf 106115288719513)) (node (lf 14564368537) (lf 828759092217905179) (lf 14564368537) (lf 14564368537)) (node (lf 16443416757) (lf 1071957873766465592) (lf 16443416757) (lf 16443416757)))) (node (node (node (lf 92919001325703) (lf 141304358904001) (lf 92919001325703) (lf 92919001325703)) (node (lf 127005875298439) (lf 1080969474624847936) (lf 127005875298439) (lf 127005875298439)) (node (lf 869299194305118384) (lf 1080976072030158924) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 942183) (lf 8707836055084459556872) (lf 942183) (lf 942183))) (node (node (lf 401421) (lf 3506479) (lf 401421) (lf 401421)) (node (lf 91277957943850287122169894) (lf 7527046284777389129752) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 100344827939109294114947084) (lf 9371810780636921724982) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 16040960235) (lf 747680006079299606) (lf 16040960235) (lf 16040960235))) (node (node (lf 100615985488007) (lf 3440993) (lf 100615985488007) (lf 100615985488007)) (node (lf 134702591025301) (lf 6641611578635998052380) (lf 134702591025301) (lf 134702591025301)) (node (lf 990910679573217428) (lf 792718755963994124) (lf 990910679573217428) (lf 990910679573217428)) (node (lf 70926083956785) (lf 9445705833427346587684) (lf 70926083956785) (lf 70926083956785))) (node (node (lf 1302559) (lf 783712101566103580) (lf 1302559) (lf 1302559)) (node (lf 499763) (lf 8855247890182446678046) (lf 499763) (lf 499763)) (node (lf 1827037) (lf 1044936275599491099) (lf 1827037) (lf 1827037)) (node (lf 16577650871) (lf 1098992666072973380) (lf 16577650871) (lf 16577650871))))) (node (node (node (node (lf 1335429) (lf 16443580601) (lf 9003074071839315427408) (lf 1335429)) (node (lf 6509797401) (lf 918821190502998046) (lf 6509797401) (lf 6509797401)) (node (lf 4094074925) (lf 8855355976573503766558) (lf 4094074925) (lf 4094074925)) (node (lf 1843421) (lf 6789032397843495747592) (lf 1843421) (lf 1843421))) (node (node (lf 7453250302387237781643) (lf 3482023) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 128105521160329) (lf 1144031961552699459) (lf 128105521160329) (lf 128105521160329)) (node (lf 15503909065) (lf 9371810775139363586092) (lf 15503909065) (lf 15503909065)) (node (lf 7315693605) (lf 1152998479011282956) (lf 7315693605) (lf 7315693605))) (node (node (lf 46732801187861) (lf 3375425) (lf 46732801187861) (lf 46732801187861)) (node (lf 62125695688749) (lf 7896071238244798824472) (lf 62125695688749) (lf 62125695688749)) (node (lf 1826959) (lf 8265105220901695832128) (lf 1826959) (lf 1826959)) (node (lf 132507057627309) (lf 1153003976569421846) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 1677893641) (lf 3408241) (lf 1677893641) (lf 1677893641)) (node (lf 135802102669491) (lf 7527136358968959959068) (lf 135802102669491) (lf 135802102669491)) (node (lf 16577650899) (lf 972862741193359374) (lf 16577650899) (lf 16577650899)) (node (lf 9445818463007429755056) (lf 9445804913718660546598) (lf 9445818463007429755056) (lf 9445818463007429755056)))) (node (node (node (lf 4630814725) (lf 140753864851644) (lf 4630814725) (lf 4630814725)) (node (lf 10773348927598900822020) (lf 1008900880973979692) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 4362592287) (lf 810743601713020974) (lf 4362592287) (lf 4362592287)) (node (lf 1843423) (lf 8781388844198808289288) (lf 1843423) (lf 1843423))) (node (node (lf 918828892453707914) (lf 3326231) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 24741897609229) (lf 7822122132363240767512) (lf 24741897609229) (lf 24741897609229)) (node (lf 57729796874249) (lf 8855301942174068244526) (lf 57729796874249) (lf 57729796874249)) (node (lf 16577798375) (lf 6789077440436839301140) (lf 16577798375) (lf 16577798375))) (node (node (lf 117110136348821) (lf 3440973) (lf 117110136348821) (lf 117110136348821)) (node (lf 132503030833321) (lf 6420178592157042720796) (lf 132503030833321) (lf 132503030833321)) (node (lf 16174948557) (lf 8265105231896812109908) (lf 16174948557) (lf 16174948557)) (node (lf 16175194343) (lf 9445804904922567524374) (lf 16175194343) (lf 16175194343))) (node (node (lf 101715094446217) (lf 3219847) (lf 101715094446217) (lf 101715094446217)) (node (lf 35737953558581) (lf 8855446047466539712540) (lf 35737953558581) (lf 35737953558581)) (node (lf 12691760790363645214744) (lf 828752501791981604) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 16443662549) (lf 8707836077074692112432) (lf 16443662549) (lf 16443662549)))) (node (node (node (lf 10134560903) (lf 70927023743073) (lf 10134560903) (lf 10134560903)) (node (lf 10847144907794593103878) (lf 1008906378532118582) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 17114325167) (lf 1144014372185554998) (lf 17114325167) (lf 17114325167)) (node (lf 123710025179345) (lf 1044909887320522760) (lf 123710025179345) (lf 123710025179345))) (node (node (lf 122893) (lf 3227943) (lf 122893) (lf 122893)) (node (lf 8707709976289488486564) (lf 9371657641756916432920) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 1925323) (lf 9371810779537410097204) (lf 1925323) (lf 1925323)) (node (lf 16175145191) (lf 9445561709443177447444) (lf 16175145191) (lf 16175145191))) (node (node (lf 84023517546408279848181766) (lf 3277145) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 8929043885775664726162) (lf 1008898685977493532) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 48933972254741) (lf 936833943771676680) (lf 48933972254741) (lf 48933972254741)) (node (lf 70926084202601) (lf 1071946878650187812) (lf 70926084202601) (lf 70926084202601))) (node (node (lf 1286173) (lf 918817891968114712) (lf 1286173) (lf 1286173)) (node (lf 12416639129) (lf 8264916051025648255006) (lf 12416639129) (lf 12416639129)) (node (lf 14564270233) (lf 972874286937866288) (lf 14564270233) (lf 14564270233)) (node (lf 13798732086116386390070) (lf 8707800052675719594040) (lf 13798732086116386390070) (lf 13798732086116386390070)))) (node (node (node (lf 110512261111941) (lf 2105537) (lf 110512261111941) (lf 110512261111941)) (node (lf 8486322024707295297670) (lf 1008916278633300040) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1153027620231119024) (lf 1080981569588297814) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 1892581) (lf 9076842994153359736840) (lf 1892581) (lf 1892581))) (node (node (lf 663561) (lf 3424565) (lf 663561) (lf 663561)) (node (lf 105015240155303) (lf 7379481339386699038744) (lf 105015240155303) (lf 105015240155303)) (node (lf 130306155323533) (lf 9371864823832450269238) (lf 130306155323533) (lf 130306155323533)) (node (lf 16040943787) (lf 7674638250666331865110) (lf 16040943787) (lf 16040943787))) (node (node (lf 7895918115861830975622) (lf 3195235) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 9002857885867424759956) (lf 7822203199355556839452) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1098999269854716052) (lf 936833944040112140) (lf 1098999269854716052) (lf 1098999269854716052)) (node (lf 111225898279994892218925104) (lf 7674638259462424887334) (lf 111225898279994892218925104) (lf 111225898279994892218925104))) (node (node (lf 999886538786652302) (lf 900805692213452828) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 417835) (lf 8264961087021922041886) (lf 417835) (lf 417835)) (node (lf 1827027) (lf 114354578554907) (lf 1827027) (lf 1827027)) (node (lf 140204310323383) (lf 1062968266563715140) (lf 140204310323383) (lf 140204310323383))))) (node (node (node (node (lf 1204363) (lf 17248755897) (lf 9003083083436616695896) (lf 1204363)) (node (lf 532505) (lf 1008893184392585246) (lf 532505) (lf 532505)) (node (lf 12953559213) (lf 8265105202209998159902) (lf 12953559213) (lf 12953559213)) (node (lf 14832803997) (lf 6789068426640514777096) (lf 14832803997) (lf 14832803997))) (node (node (lf 5167620109) (lf 3326217) (lf 5167620109) (lf 5167620109)) (node (lf 8560118005452542083208) (lf 1144037459110920259) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 1892487) (lf 8265060173910305767468) (lf 1892487) (lf 1892487)) (node (lf 15906709733) (lf 6493929531958414721038) (lf 15906709733) (lf 15906709733))) (node (node (lf 99516071190675) (lf 3547567) (lf 99516071190675) (lf 99516071190675)) (node (lf 4362477613) (lf 7896107267041817853976) (lf 4362477613) (lf 4362477613)) (node (lf 53331750395977) (lf 9371954901322555981888) (lf 53331750395977) (lf 53331750395977)) (node (lf 15906480301) (lf 8781587010278994346006) (lf 15906480301) (lf 15906480301))) (node (node (lf 48929945329673) (lf 3277173) (lf 48929945329673) (lf 48929945329673)) (node (lf 135802102669463) (lf 8855301932278463594524) (lf 135802102669463) (lf 135802102669463)) (node (lf 1777753) (lf 698140415546802196) (lf 1777753) (lf 1777753)) (node (lf 16443662515) (lf 8707691961886615994416) (lf 16443662515) (lf 16443662515)))) (node (node (node (lf 10000375941) (lf 70927023792239) (lf 10000375941) (lf 10000375941)) (node (lf 99517145063557) (lf 1008901984982138926) (lf 99517145063557) (lf 99517145063557)) (node (lf 8523341879) (lf 1008901985317683246) (lf 8523341879) (lf 8523341879)) (node (lf 17114587351) (lf 7674638242969750470664) (lf 17114587351) (lf 17114587351))) (node (node (lf 3154370575) (lf 3490077) (lf 3154370575) (lf 3154370575)) (node (lf 59926403915789) (lf 9371648634557661675544) (lf 59926403915789) (lf 59926403915789)) (node (lf 14564335817) (lf 8265060175009817395246) (lf 14564335817) (lf 14564335817)) (node (lf 1958119) (lf 8559964871516177481748) (lf 1958119) (lf 1958119))) (node (node (lf 7822230220957683957892) (lf 3375445) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 1080961229026328744) (lf 7379409283991684235292) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 132506252353741) (lf 9372026971011221946454) (lf 132506252353741) (lf 132506252353741)) (node (lf 17114718443) (lf 8707610890496253411364) (lf 17114718443) (lf 17114718443))) (node (node (lf 828746454143238280) (lf 3408255) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 1405154423445291032) (lf 810740302507048990) (lf 1405154423445291032) (lf 1405154423445291032)) (node (lf 119311441764505) (lf 936838890701586468) (lf 119311441764505) (lf 119311441764505)) (node (lf 2007269) (lf 9445705840024416354352) (lf 2007269) (lf 2007269)))) (node (node (node (lf 11208351879) (lf 2105599) (lf 11208351879) (lf 11208351879)) (node (lf 96218610196615) (lf 918839888039215168) (lf 96218610196615) (lf 96218610196615)) (node (lf 4362543153) (lf 1008911880922333248) (lf 4362543153) (lf 4362543153)) (node (lf 1013431976714764496) (lf 1152996279988027400) (lf 1013431976714764496) (lf 1013431976714764496))) (node (node (lf 3288457225) (lf 3375405) (lf 3288457225) (lf 3288457225)) (node (lf 8707709976289488437388) (lf 954855490180513816) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 42336231399437) (lf 8265105214304626065460) (lf 42336231399437) (lf 42336231399437)) (node (lf 15638241481) (lf 8560226080294565445652) (lf 15638241481) (lf 15638241481))) (node (node (lf 87421443301511) (lf 3391835) (lf 87421443301511) (lf 87421443301511)) (node (lf 31339638464533) (lf 6715389547731715719196) (lf 31339638464533) (lf 31339638464533)) (node (lf 102762974726248130400632852) (lf 1071941932593037320) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 62129856716849) (lf 8707800041680603316260) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 85837127663780156267462668) (lf 1008895936929988632) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 101716973658265) (lf 7379481342685233922078) (lf 101716973658265) (lf 101716973658265)) (node (lf 778323) (lf 1098975076504469552) (lf 778323) (lf 778323)) (node (lf 17114783987) (lf 8781623057767711047736) (lf 17114783987) (lf 17114783987)))) (node (node (node (lf 900812293645844612) (lf 17248952545) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 101716705222823) (lf 1008918477656555596) (lf 101716705222823) (lf 101716705222823)) (node (lf 680003) (lf 7527055302971760164908) (lf 680003) (lf 680003)) (node (lf 1990887) (lf 9445831918823750402056) (lf 1990887) (lf 1990887))) (node (node (lf 1543675923) (lf 3506487) (lf 1543675923) (lf 1543675923)) (node (lf 96218744414351) (lf 7084360455804573614104) (lf 96218744414351) (lf 96218744414351)) (node (lf 8707854109071898132620) (lf 9371954895824997842998) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 110016382146554406048989228) (lf 9445525681745670045718) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 7896026205551422750854) (lf 3228009) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 1499191) (lf 6715425576528734748700) (lf 1499191) (lf 1499191)) (node (lf 65426915254295) (lf 1062926485121359884) (lf 65426915254295) (lf 65426915254295)) (node (lf 132507192074417) (lf 9445525690541763067942) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 2080612377) (lf 1008895937198424092) (lf 2080612377) (lf 2080612377)) (node (lf 1548459) (lf 7822284265248361283614) (lf 1548459) (lf 1548459)) (node (lf 1728667) (lf 129752774836292) (lf 1728667) (lf 1728667)) (node (lf 16577896665) (lf 1108013059601662020) (lf 16577896665) (lf 16577896665)))))))
set_option maxRecDepth 524288 in
private def p27727 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1554246517f8b7e151c2ce517b83021b2423d8691095a438c4be8983136e25a4491889d22f606ac764803522fb155c246517b9c620a8c016806d05f20124750517980b203fc76481b900f945de02c818101020a148bac18d1e9d00160258155000a01b28b9c6ad0f321f6c2bc857f1eb6019c36384a3094a45b42638f53130638c44b4804b005a22740c5806ca2e30e348ad516f922a2614366516d894a45ae36891698d223d4a8b3c98322cb01b48b1c9691139458636183b180b6128a1d7c3af08060ec28afc0392245054e02781f102a545760278089001d00ce1138032a2b708a48a9515982f6005403e51578cfe45562ca84a2a2a71abc0298258a2a308a407f8187070209640aa837d91b22644459437986fa0ff41bc507780ce41da8a7c1630c8216728a6c12b0c3e15c28a5c53d229318dc33147d58cea1f544bb89b7134d451e321873b1095421e22b908682fb114c427417982fa006c0bc50bb8fd242ea8a2c01f014e411a472c99b11c9450e15382f0a2831bbc3a6513f811e02c289ec0c7004944ee228845504ed44e689c8b1b041a2b5289cc207043e301289bc44f075144d60808176a267220c3325131876e2c62897c85715ad40ee178882d207544b60508baaa23b24544c248e1a23a238211ac227005e0afc11a512b820204f2894c6450c05449e04780d2a24b18f43015123811e02d2890c08f0049447e578820717ad44764dc89bea0af074482b8602a237446c596820f15a9446e10382211849446611691178d8a09da889c3e708ed07e632281f88ccf433488946658cce17bc33249c7938e0fe448f8912a22b0e4447ec9c1136623f2889d113157608045695113840e084c5a25111a222444c112820f1591444e8888ad3041a2c62888c2070442087c601510f88aa42220f5c1cf03d544361f3846ea1934324885c2250442086c558465f8c76197a552d10b043e083410c8aa4a217442c55882011591442e10382131679442604780b2a20f07540e780b2a20b08bc1558024a2070e0c12c5101889211ba87fc8cd133f26444cf50fd869a103a862c1b3218943ee11686c10d111636084858d0aa143e64db889aa1ef1b3c12b90f5923a25ea4a1c9b3128543ce5db8201184943c64da8886a1df10d4233448b88f6122a876c227046943ae02b807c9d6f065c0c581a31d6d367e6cf8d490306351a6cfc1970316367a874c47b0d2212a4245419b8336155c59450e789a613ea872c6370cbd1e763ce860280670d7c3498033046d438e34884ad0da143861df90df91a626d448150dd8f9e20e286dc101027102ee323845910a102de05b8013017541062289040a1b321ac42747bb8f961eec34450d783a207e2868c44d0c7221c442786bd0846185c2eec83b0dde0502279c63921a113b627685dd09e5435630385ad0ca9434e30e87c11079434643890cf889a2142866c2210436432e1078aa4a193432455d821916314326109821f1739431e310883a88f3135c321873f10a2101437c4141907220ec3cd86a50d1104ee09d8015028111de23c83fb08ed021604280110105431602b8082a18740c44b550698012000483450c1845a0e6c14382748da71d6c35586d2a17f1a4c11a50bd845a09fc1cd8274a177114c42650b98b26128a85bc6bb04e9223611686bb050609ca444c903120e222444689a5130242d63ed866d0da122a60048001115142ce1aa840ea1631304857c6b9094542b61a683aaa157232448250a9820205ea853c991120d429630d8602934325ec4da898a912322444d050a38a0a142c850c5990c0536766ce8602891325a449440078aae001c0008488919326dc46448d18b2a12fc25148939126234204bc1d5012d22a634886d120ca1232244c5b7091225544db809f11520462834c5b720d2123284fc61509a614d427d509d8476009284dc50f21331434185509784ee1b043628852a12b08b413b502b8c3240aa849c42b03d1424609a908f824a0092846c121025e0092845c50f1ba907a630f81e8a11319140e880d103f541d60e79074a10f190c3a58850a10b08b43638276a107108423a5081883e11ca83fc42308e941f62eb9026a0e7073c839507b924e264445549879356261a83cc9b7124541de3638274929326f44a44951937223824a6c97512a1225644a894c91ff25444ba88fe9377073c4dd50758c4641ce21081eaa0e30cbc238506f925225a4467506d8c421402835c6e7099912260048001091216dc834c923136e2552816c623205926ee31289baa0cf0f9c3738828a0cb248c4db897c937710bc0f54999865e418a4cac9950ee51dd63ba8995937626f44ca4897912e2662831c3e508dd41861ed902ea0bf1024187505d815607aa82dc22f0462103a82cc42d0e3e20f2822c433208922ee4dc88baa0af04240fc5055923223d64dc88f4a0a70d1c1b350518a8a1612827cb3f15962fa4826c427209704a48145049843e0864559504783d6079c213813ca08b0d1c1c8504387a6071a820c1d102c207e281fc8c7123b26d44694899938e119c44c891ca07740ec422503d82ca071a81dc9c311db266c47648e9937a23a281cc101004940de0e881faa06b151c2b848c1937a2302819c9c5118b25d44625031937a26ea817c41d08dd40b60e780af205710ac0f541e9839e04ac0f45029839e07a2813c0790391) (q (ReplayFast.packedGroup 6 0x3d3a0d0cf67001a3cf44bb8f650d6a1f547ad8007094a3d7435c872d00b6128c31e8f4f234215e411481a1131e3b9c4ad825904aa014475085191ec2212c172883f1e8a0a5462b816915cd256e4bb8f651e9e003479e8f5d0d72001c252872d00b6128c8d0857911ba234c48a89b51362240c3ec83c1107e11847b0895b1e89263e029915092ef1f547ad8007094a3d743fe8f63233e3d3c35c872d00b6128c2cd8ee7032a003479e805310063d9c8d08579045216d43598f610a323a844ad8f4505c6118412990df0781256e14a91cc915b3d8c7a78ec906f215cc1b18cc88b6b0654029822904b2237448a895b0ca216d23eacf4f001a3cf47ae86b9000e1294396805b094646842bc90b922aa3d9477386b500a620548d88f628e5b003479e8f4f000e3d74718872d00ca3b9c1c081910faa3d9439e804d2206234c4da89030782206c8d447d59c623d7400388090e791cb6718800d1e7a3d3c7ae86b9000e1294251857923421f547b1872d1eca42e439e47d59eba001c71888150e7b1f547ad472d809a4742006cf4f1eba1ae400384a5045a019c2518579001a3d6c4bb828904e609d41bf87ef1eca1cb47b187990e7a3b241bc81a106c63b247b18f5b1ea615542b991c91602268c0b489151dce22b408d473d80ce475a396c2e11eba1ae400384a5101e1a847b386e90e9e1cf47b086b1107e1f6439689ad1322263a4bbc00d1eb6001c71887d5895e3d4a006cf5d0d72001c252806709463d3c8aa881b102a17142de8ee71ec60034718828923323d4c764837906c6061c2ac8b00801b3d7403390b91eca455477383850d72001c25284a30b1218f42bc822d238a012c4bb8f531ec23d8c7b287991eba11ec34c87d5001a1a7c7af49779eba019c8cb85191e8a037c75047d59ec61a6423d8f650f323d9c7ae86b91ec2212c358883f161e27943ea86eb0d120d543d3400d8d621bb43ed89a7136226dc48a8977116e19d40068154921325a448451cd8efe1ba28e4c6990ab21ec24c6c9ab1319470e15e869509ce470a8ccc1b9230f00ec04051218e56237448a8992a16f036403e80391d05002e0058150921726f448583f8800f001c02d8e3100c2461a08dc0ff0312155c01a811aa0f708a48cc4c4183e2055a528c69f0dde1de4390488d8ab23102003cf5d111a38c42648007052e205c042807f1ec606040d881bd036e00e47738f5b1d923d4c74191c9010741ec8de40078d72132425185791e9e001c8aa859b1eb63d94528808300fa0a2401d8f3d1ea63b248d086b508f606848e64a519e9e001c8aa8f5b0d721324251859b1eca15e40c08169035605747648a5123b23cf47a991a10d6a11ec8e64a518d7213242518289052a01cc79e8f45234203bc0718a512241001e7a786b90992128c2bc8ee723ba3d6c0ca80070512477c79e807d13aa4684029803b1ea63b248c2866922a1001e7a7819500fe42dc01d80391ea63b2474180072395477e7a78ee723ba3d6c0ca86b90992128c2bc8289052a01cc79e8f4523423b9c79e8053045203bc0718e831d42023c28c8f6105ca1acc12b88d9132222cc0aa815701fa07bc0129127046244dc52851dd9e9e1ae426484a30af242e47b291db1d9247742e28084a3bb0a2479e80530d6a45428edc1b923a9448674191211d4142de1bf8381216d47661169076a3af00ec03f51d5807601f28e9d1cd1ea5474635a91b1a2061e643ed91b111b9473e3f783aea393009c8e450b79e7a08b485b4577807601ea2b9c5730be215da8e6c557006a16dc4aa8959136e25a449189af091a19b43ed4891804e00ec7a98ec90d320d8c2ac848d11221ec28e5c0ff0aae05542db88b7122a256a8e0c1831d9146f601880ff0aae076408c51b78076066476451b5834e3d6a8d9c61f03cd461601a855701fe12340aa8921230326d4457488d9eba460444691c5236d22368c091b31e9e46148c080dd01ea3a847a291bd111a3cf4036889d12d2236c88191b4a3770e0412c51b5a36a3d928d5c4d30a3546068dd91bd23023d3c41088171eb63d8c0d29185235601b28dec04d0092470479e5181a30a4714036889d12d2236c8c08f65220646f479e51038452440a8c0c89b136e248c8c051c9a3063d4a8c0c8090ffa3d6c8c08f62a3430e0c1c091a11ec9471e8c2806ca38b06440d48ee722aa3d6a8e1c6ed0dfd0e661cb839905891ca641f872883f307e489351558d7213148aa51c19d42223617c888ca37f1a0401251bda376223417c9186a1731adc26290b8a37703d47a251b98ca216e2163c2f5058e025415951b79e9e46ce40b91b2a36b1ff48d9cf630d323d4a1d2c7df0d110e861d083a5081d46c648a89b0933b08b413a4891912224a23d5c7ab0fb626744da89a4a35f467434451ad832e3b2205cc01f017146ae44d89b7124646067a9847b005a46028d4c4631ecd440e35a9102a34f1bbc39051a5873a09d2854c1ad2151468e22f83c0a343166c773519f8aaa3d4a8cec4d70df143e687c89228fbb078409f47d98fba19bc3ec519b8d7643028ccc2e304ad2b861eb8ae0a32f0bec4465195837a464e1488084a323116432390d6a2df1e643ed50e1a2de2372166c38106c643848ad42c5859a0b14207518f8ad646361b7813ca3171a0c3a6518980ae38c402e918781ba3a828c2c02d1ea5460e23d86992303) (ReplayFast.packedGroup 6 0x25d4488494180b20a140cf489fa2d2001a35ac81323723d9a347c22905ca1d6c87b4669806a438c83281928b6b440c2cdd0f50da11266116913b03e90e768c0897a84ff038c75042778c4645120cfc22d0d6900167188007131e0012040c81f1ecd011e4dc8940800b38c40238f3d009a001c0238f3d0d5e00147ad8e311ea6001c0d2889e808f011c0408579000a3d6c2da8f451c6209fc7ae419388f61a448be4047810216d47a28e310326011c026804b00923cf47738ea1045a1b1c17c827702e603a48938e8283273d3c0028f5b1c6206a400380810326166c57041939e9e001c0028f5b010238c43648ee7073a3d940c9849900ce3cf414f91a10fde31320c9c081000e00147ad8f4f1c623b9c1ce8f6503261b0c0d485b51e8a067c35586af1ec23cf417d87ef04ed067e4bb800683273d3c00386c9045a3cf414f91a10fde28aa040c0051eb616d47a28e31000e19a40c980811eca1ab40cf80650d1e42a479e837f045201346288258833f064c33485b51e8a38c43478f3d009a001c71880051eb63b240cf808115c33d9435689768d1f09fc4ad4081832619a41cf80811d92462485440818cd2064c0028f5b0b6a3d1471880070d86019440090bd1ec63cf434786af009a1b440408b0e8327001c7738ae11e7a1abc71880051eb6012c0c9897695c300147ad8e31032619a42da8f4504fe2b82334c0051eb638c40038f4f035219a479e86af009a001c7ad89779ea6227e016916721c522763ce8603021215421cec57f073919a600386c9000a019c36384cd0945066e0828602800b16d47a28e31000e066c2bc85930b2a3d94773839d1e9e19a40d88915113e22dc002466986fe0e3479e827f23b100160c58004873b0e140c881b1122a41ea0d8c6ad2181066e2da8f451c6219a40cd804d12ee09fc79e419b8cd238c4003839d1dce066c88b8f650d5a06c4032800721520dfc1cd8f3d0452227412c511783360e7477380650cd238c41cf91172239066e003889f0336245479e89850d5e45aa8aac47b0919227646e8915130a1b4434788191ec50e76718839d031644721cec669000e22744b488db03363cf48b8880d1ec9066e44f8915130a19a42da8f45000e08b403386c704fe128c83b839d033519a671880071e9e45547b286ad0cd2011c0268f3d0d8e128c8b68f53130222a44c88907034638c40268f3d00963b9c02385b51e8a012475082f9210a0dfc11683c101d23a0c893808f02d6009401f84631d923d9c2ac91868cd319a47a7518790223d8a8aac5b51e8a38c4334804d0096012479e8ee71d420be486f46698cd238c40d1911da38e38c2334c5b51e8a38c4003889f0cd22454023804d009601244c28f3d1dce3a8436382f90946437c0cd46698b6a3d14003889f113a24544b4898511b619a4032911d1eca1ab4881916d1e7a454636384a2a23b001c36181a122da1aac3578f61223a3cf23b0c22904b119a644e896911b6227c48a8985000e3b9c3b08f3d00ce1b1c33484a30337066c7b2476184521abc8dd46698d86227c48a89850b6a3d140038067094645b433486ab0daa3d843a782fb210a1fa4402874d1ece1bbc3b08f5e858f1bcc163511d85f6437a88bd0a92359437e031822d074e445a860c985136242d27aec007097208b483b895b06fe3d747738915032641ee44f88b700093d764d88985000e0dfc1ce8f650d5a42d2664c8892345314646e8915130a438c7a9495b845a256a570c22d20ee0e747b2857f15c12c3e014819f00d92c06064802495b73d844f2c6d3134f26044c889072345263e2588f5292ef01344bb822d1e7925de026804b1e7a3b9c4adc39b20ed1f56357907a8f57024c301473d8d221aac3ad86ce8e5b3d8c362c8111ecd1ad636291a48b6b03d471841b19d9200a40cb806c83371ab48b64081a23a227a006c7630d9d001e7ae8007094a0034410881d102e3d6c7b380811dce01942da8e31052e165c0d88ec91ea615cc3328651033516d60068f5d000e208439e4081801a3d7440b8f6310163d943cc80810d6a20847ad822900a615fc1c687db135a264446c8258831303fc0c481548b2f06dc8c3456580ca4552289c5650c0509d628b8602834301942cd84a281033cf40068f5d0d72001c2528287102e3d8c033822d04ea0e74251863d21823b9c0d08e3110420f5c7ad859d0102151c01d8f531d9215540c48ade834300347ae86b900ce08b41438275073a001c25284a30c7a43047738273104220741eb83d11eb616747b39087032617c45738adb0cba216c571400d9eba06843508f630faa3d6c7a985550dc2001c25286b90e5a016c251863d1e9e003479e91a11b7a16d435a86b31eca3d842cb87ef0a26314430e86028b6b3d740d086a11ec61f547ad8f530aaa1a2c7a7800d1e7a1ae400384a50e5a016c25191a10af216d47b287990f5516d67ae81a10d423d8c3ea8f5b1ea615547a7800d1e7a1ae400384a50e5a016c25191a10af2166c4018ee70b6a3d9a0d0c00d1e7a25dc7b286b51e9e3d7435c8007094a1cb402d84a3234215e411481a1101e3d8c3cc87db135a264446c825904aa014475085191ec20b947a282950f121ba20d0c00d1e7a25dc7b286b51e9e3d7435c8007094a1cb402d84a3234208a47b381a11d9200ec4c7895b04b2014c77381ab00f9263e3ea8f5b034e))) (q (q (ReplayFast.packedGroup 6 0x8b483b837f12823d94773857f000e06dc07e400b9dce3cf404d80811eb6063c7738f3d01360464750800700a6002c7a98691094a1abc114808b1e8a0b8c2cd8256811700147738f3d0136022c764803b02a6016c0464119800a022c764803b02a6001c029800b1ea61a44252805b0d5e02341be40c1891a460c2a9918d1ec50236148807a8117014c0058f5308f612940408f5b000e1abc1148dbf1b7603fc2ab8a2b006a24a44908923124e25a44da89b71322236c44388af12aa22ac007811b0232076c750808d0116077412d80c102a1077620c838707160fe4489891f12ce16dc2dd857d0af6182c2f641db80a600140058f5301023d6c00384a502a61a4402d86af06fa0014148808300f5054e0038053000a002c7a9869108f612940408f5b0d5e08a46df8dbb036e01d476480ff0aae28ac01a89291242249c4b489b51322260c44388af1156003c8de8119010e3a0c0eb81dd03b602c40a98ea105f63d7c168837d9e8a14643478f6085f7001c35780071ea61a4425285191ec21d44365415380a607c40a9808d011605442be857b070e0e2c167c5ed07f224444b2400b81023d6c0028053000e1abc114800b059e06dc76480ff07423d1417d805304520b8c0a9837d04ad0e860408f5b000a0b3c0db8ec90106016c148807e8107001401c82f31ea6020c74142f3800e009c7a98193895a064a167c053000e1abc11482cf1e8a0bcc17dcea10a323d843ad82e504ae237448a898513261cac17bc66b0d990bce002805b216d0b3e8c98004859b002c002805b000e165c07ecec91ea611ec34884ad23090206002805b000e1abc26389771eca0e3407e82cd1e8a456c46e8915130a227c00386cd0ed60202166c0050522165c8e040fd800a014c4bb8f65071a06f426380070d5e46547a2915b11ba236448a8991130a26c445982cd02aa03f407f8ec90076463c8b78f62859b001c00284c7113e016c357857909461afc7b0875b0d99026e7738f3d00a6001c001809b1eb606c62568f528017002c002409b9dce3cf47a78381000e456c46989b51206014c00184a5000a25dc1d791750782026c0dc8ec908c60b34396409b9e7a3d3c1c0800722b623644c888b311aa26dc445800500a6016c11486c915b2274414d81b11d42476c03e8ec90026009c01c80ff1d06054400781ef0136034c1948ae883630e04003800500a6456c46c89911166016c0d88f610d7e128c2bc8c4083630e0400380050d5e227c8ad88dd122a2614366805b0eae3d9c40891db1ec60b3476440038b6a3d6c77380071e9e000c79e82290d5e0e046289152801715e42bf91611ec9000e2da800500b608b43638003050241dc13982fb05f2002c251863d0a3617f43f7859c801706c4001822d0d8e001402d828104e60be475082f705c241dc1bf85b51eb63b9c7a7819500ea3d4c0058f65075a15fc1a98025010e07c40ab88b313222294061400b800e1a4411686c7000a016c140827305f63d8435582f91d420bcc170907706fe16d47ad8ee7032a36f41d082cf0d9625ec4da81f100150b3e003874f0ea21d5c7af8f67059e11ac1a2400b914222bc00580c283633d4c001822d0d8e001402d828104e60be47508f4f036201ea193c7fb1ec506c623d85b51eb63b9c0ca8005007606c476486730aae22444ec87c11ec506c623d8005000e009c01d80391d923a0c07f819322ba43c449040038d8e16d47ad8ee71e9e0654003800500b63d1400181b1094615e413f8f650d5a0e14664427f8d8e001402d84a30af2001c7a7822d1eb606543f787e123b2421403982e104fe3d84355875b0da625ec4bf8981136a26ac4c8898b11e2255c071872b0b72117c75086eb0dda083c19380ef01a203243448f5f056a3a0c608870f016906c60018f4f1e8a1b1c11685b51eb63b9c0ca800500b601e483b827306fe121c0c4c9e5000d000e0038f4f0b6a3d6c7738195000a000c356857f070a22240d883bf122a0d6445b818902aa3b2407e803b027a154c2db895712b226444b48981135e42d2001cf450d8e16d47ad800500b63d9400184a30fde421436ac005000e01f485b803b1d423d4c76483030cd21aac7b040039eca001c0028f530b6a3d6c7a78f451dce065402d8ae10ff63d8c36a91d9210a01dc00186ab090f3d8413fc30304fd000e17085b51eb61554003869108f608b47738195000a016c33490e31d9225f44bd8981134e26dc4da8991124622844ab9183090e16dc001803109b6053474180c31d4203440649109211e2b3a36ac0070d2211ec363800500b60dfc3f489a70da21b54369866f0e9e1d8c7b08f5f0dde22443a6825d00f5269e2da8f5b1dce06544d34ae19e9e3d147ad8f6708c2199423b8651163128ae01a81928b6b3b9c2da800512ee3d9444f800714561ab42cd9170945700140de84c71e7a0a1404245b5800e00144bb8f650d5a131c44f8ee700b63d3c2da83851e7a08b436384a30af2163c5158f450502466483b82731d920bec17b82f9030e03fc28d83ad1d42055426c8353116222dc01289b7122a009c01c888b13623d4c74187db08f619cc8ae4a2b800a131c02d86c7094615e44bb8f65070a001c356889f0da222244bd89b5134a263e8b98f63000a131c4bb8f65070a20447b384610782061c764803b22ed25de263859322c122fe45f83f91223) (ReplayFast.packedGroup 6 0x95e114825684ab08a412a42df905a210216cc82d108d0b364168842858f20b442242b3923e24020f6c97503d909fe4ba897284e725d44a3427192ea24ea007c969001d096e4cd893884b3266c498424d9336229a125c9b311ed079e4dc81e683bb26e40ee4249937224d20f8c9bd03e1091e4de88fa846b26444d641fd935624f20fdc9790ce907de4b085ec83eb258c2f641f192ba17b20f6c9650bd9079e4af85ec83cb243c1fc41dd921a0fe2007c88f001d076e0e791b2837b186432f41b180ca455a0d0c22d2275063e34b8234831301944684157839e40aa086c1d30219055611782b282a708b41394151839e07920a7c1cf03cd046e0e781ec823308ac12640ff8456092a07ec22b048d030e1158248818308b4138409b84620d5a045c1d103ed020e0e881fc810307440fa404f8d860682005c0632335002611782c6800f019c84240058c424162001c1590049000600480050006000404d8f4f000e131c8da4007800a000c04d8f4f0d8e002402b84a30b2a46d2000c007000a002c7a98691098e3d6c2528f3d0d5e00240c0866921c63b244be89b7124602047a7808b0002013c0414081800a131c7ad81a70011002e79e800b1e9e001c357822900120604002800300ae02047ad889f0b2a128c8ac86bf232a0dfc7b080c11e89020600386af00120604002800300ae030a005c009030200140018057236e01f2004c0070012000c00586c703423d94356800500ae128c2ca8f5b0186001c00186c703423d94356800500ae128c2ca8f5b013605a48ec908522f63d4a005c0090102000c2ca8f5b000e3cf4357800500ae002c061c07d00763d4c7648089895a19a2005c0030b2a3d6c0038f53095a002a040c0071e7a1abc1148009000a000c02b84a30d7e3d840408f5b113e06cc0448f4f232a45647a2837f01830b943ad90e104a90226002800301023d6c0d9800900ae128c35f8f6122c23d940038f3d0d5e08a46de83b507060224750851722b2030412a82e123b601f476480130072034c741845103b20eac42983fd069a07945568abf06c620fc39640c1913e00140018057000e23744698915136a261448186cd077e1d5c7b391db1d920d8c8c34089800a000c02b805105d6440c46b89ab114601f400a803902ee3a0c0f78089018502060038f3d03620024002800300ae001c357889f0da225f44db8923010201f401d82f31d9102060058f528013001400180571b7a002479e822d0d8e020401d81010356009424891352276191406381fa81370a144ad4081800a131c7ad80091e7a1b1c04080071ea6129476485571456248c4db89550b6e15e43348f5b1ea63b242ab8003000a001c35686ab1eca3d844a090df074e1d2c456879b0ff1022e0018101000a00ec003869108f60302004c4a5000a131c7ad8f530016001c35780810d22000c02b8dbd0922002401d8101226a05ec228808300a222a47508553018e436c09e8025084e416a041c6af0452166c12c4009894a00142638f5b1ea6001c35780088103013c79e8003000a0dfc8ec807900ae4214363822d092205e489d9088809f00147a984c71eb6129424880070d5e0dfc002800300ae002c0bd81010011002e00386af000600140d580098cd23b22001cee700123d3c0c680091e9e00140058ee7000e000c0278ea10d8e020c7a285191ec21aac3ad808101163d6c44f89771eca1b344bd8981136a26444d28907131d022e0048f4f1dce000c002800b009e3a8436380831e8a14647b080811ea6001c256818881033b9c001800b0d8e001402c80810946001c0048f4f009e3a840418f4506fe0e148428f650b263d6c04581b10da9022e00380091e9e3b9c00586c7000a016404084a3070a3d942c98f5b036200247a78ee70006002c363800500b2020425183851eca164c0278ea1010609fc7a240818102001c0048f4f000a3b9c00184a50016013c75086c701063d1428c8ada81070164116828105f209ca040c0071dce000c0028f530d2200247a784c71eb61294005837f070a053c8ec8f6520d201e41408555064e2b82001cf5300123d3c00280811eb625dc7b28ee7070a002c3638059000612942518579010646641408f4501163a840f8845f02ae0f0448488b48117002c00280090006129402c80811eb646641408f450076001c7a789771eca3b9c1c286ad0d8e128c44f85790a323d848bc875b0115020e23d800700123d3c00280811eb625dc7b28ee7070a1ab400586c700b2000c25284a30b12020c2bc822d1b7a3b2407f803502aa22c445b89b7122a222c4d887db0fb219cc3cc800f1ec6021c04d8ea122ba3a0c01c8025093204340f88353158d026e00289771eca14647b0883f0d89023616c83ff05bd022e04586cc8107002c363800500b2002400184a5094602042e28f5a8103002400181b1000d002600280091eb606f40058285098e0212004cee7031e001c7738081009e3a840058005050a08b402c86c704e60be47a283031ec21d6c4a08f650afe1ab40048085094a3d4c34890690d9615544c08f631322255c35a400980160014142822d1dce020483b837f00b200244a08f650afe06dc764808300fe001c35684a523a50206773818f1dce001400589411eca15fc142822d20ee0dfc02c8081059a12947a991cb0aee3b22045c39d02a902060058005050a)) (q (ReplayFast.packedGroup 6 0x2c3e587836706220d1c23a844717e93a0e3d480470f82243c6058c0d0c1a15142af859f12712b6e4918219044a2b6a718c42f107536fe43a86609b7b18645634dbb89a613e21f9c6fb0dfa20ec43c8c1087e3104c587891908ce0fcc1f88cf185860d9c12588e2961f254447a8b0e8ac709fc2b184e10ca9332621781e898a302644dd4c4d821e1572620c2a717bd2c3e16183f706cd2ba643a8ae18f8620e21ccc6a5234d05160a2839912451c4613491368e0b1c443828688932f10e41664399828a08641cc899715b7303c2ea8b3f15b3186426f4ac790fe452a4cbc2250289265643f853d0cc9262e30c85d509bf21d449c41458732051459f84df0436303a2c2c3e91315137e1cc85851826051459f8bfb083e21f44ca86170656304441d8bdf122a1c9438f8c090c2221f430b88390f5220b40e587c3123e243c3e08be917ea303460584190c5e15143e9811705b226fc45d804703ce077c26f85608b0b0e640a28b3f17f6107c2268585181e21c4239821307d22b2a2c2c399028a0da610d8b3e828b0e645fd8625073228ac5658221181e220c8a583691826220c195891517be107c5158acb182224e4392859f123e171c2e08bf518160514606862f0a8a1f4c16c88d90b0924a649887730bc224a44cb4a2b90ee279620f898f12e5276630b842d0c72218c229883b109e214438489a4938f10b44ca49bd8e4a0b1a4dcc26307510e661068398936f186482549b391fe0e421ccc399040e26cc58849b5885a21d430b883891fb23f416649b3934e26c62ea89af90ea25924d6c619127126ae31c88630cc1269e1078d00837706ec33049958c2e26524d2c6bd0281266e2a5810c932b21e44a0499390fa25ca489c44d0c7211cc400884e86d3107c48981cf11aa18641b49028932318644a34969889a107c432898f08e90e6620f89690732262c43b898f073b083c1ce498f93761894168883a931721dc23b4985838e437c150490984720dd21ccc3e907310cae20f832b121125fe24d868892f30ce44bac88112e70fa423b49698732259e44185d512cb185c49c49638c2e243a4b0c5c321c9257e098837692bb1c94498495b8aa222da4acc477037624e24abc61912ab220c4a3c5d5127318dc3304399883e081c4a38201041e2acc590893911a90da620f844d0c7221c4162884f08e61e8c08183690732026a4a3c207128e25361078b20928f081c441847707ce2b72493c619124d250638a883a927b053479d493b889a21ac23a493985a2186449ac883107524c64ca82c69257220c23a4929849213ba493c8852295248e106821f1595248631d9040921b20b43e983471219247e22383d108e52456221844517bd244e226887108e9244609b902891f7028c47d490f8c6a1704330490d938e0b62484c44908e9241e30c86b492071f4c16649019106237247dc48111ee236c27648f7882e183405188f1822e077a46ec5c70c26198246dc25b117923664a689c481fb1aa407e48d7888e0f1481748d58c3241ca469c61903d50f3e22383cf08e5234634e802e8cbf132432f48a38d360d84451456b820206bc01f856a8acf17c42b3889c916f00fc09f81cf03c6180a45ac05d207122ce081809a8ad3017c2b448b185e223b40f248af8c72213a0c9c029161e43e40c946998ab21a621e0c05f078122b648588df05851f6e01484af0fb522ae32090368f3f1e7c04d47dd807e1f7207fc0430d520dc407f48a992961602453c6f702a9211e30181050aa1163e34986ab0eb6211c01745898b1e1624301451589de096c0fa42758a2a09d234dc3610d3608da0d2c1a500d922961a683ac914742ac1df48a18202435a44fc78b06892246363815289fb147427184fd1861223e0d990ea805f00bc15c90ec806b00d41af82368ec3014c1c0876083ef250c0fb488b8d5203fa444c5ef0b39221e0ae810c908f23244be86ce908b151c8924843806e1a743ed835f108324ac44982368fb7155c8aa47d986be00cc85583c28fab1a74876906f22a91e6602d84c900fd166e32290d68ad715ac09e457d8252109c31190288a071abc2be44fd89fa17cc281456986061b0484a43c186060f02018c59b0061144e2b485128ed71ed43444763881e1c3e16586f38de61c3a396c2b10d111cae2fb85fd0a351c3e04881548dd7113423a46d5889611d2369c4e121d11b2e30b8834872b0e540bd46c5807201ea2cbc44908e515f62be876d0b2d145e3239036806300c428b46998d3245520a2c6c5181a051467846c58292051c5fa46b5884240a2347c44b01011a361a7810c8ceb155c2c946738512016403f466b87ae0eba334c63b0115197e02d90ae8bdb191c04144d589aa025a2ddc645011516e6772838d1ea116de1c083831dd516d600a80570741166e832857a8b2f43d42bd45938af61a4401a897d20f245522bec0510fa915ee34886ce8aef1afc251451789c643a2279c82b0f3620a224cc1010741123e4428476891b18ec81b448788a240da22fc8690cc90fe630c814e87831b040a943a78c8a116481b43a182ee05ec2288645206d0e761008ba48717073c82343878d5e1a3a006c68d00190df6116909686af1d548e14227844e42fa193d0d109e50bee311905c8467089c1194237844e08da0efc1cb03bd0bce23d848e84a70edc82241f3839a07ca114c22904a5) (ReplayFast.packedGroup 6 0x74c0ea822b004913960e981d514660092270d02b09ca13846ba502b9aee139c6fc500183a607540128dff0802103416d822b1b86360415c86010bea140451984e30a1a38227f9c1d303aa3d9e11680249ecb23244be86cc9463074c0ea8a3100493d8e15d8d6a9ec300f46a180df0a1e359a7afc2a7105a0b0c45688df206223a416c838905dd3d7630e842921b934a61128d289eb721cc21786251a4e20ec3da8f448deb1bd43014f53937600fc4424f5182da05c4012437186e21aa27a7c2af06153d1638687030d111ef63de87cd0d1105ce228864102e6435a79ec6290c56346a79dc45102c20202775c64102c6022a73cc64102c6435a718c5fd0bf216724dbc5bf136d34ae315862d180d34a610d820f167927ce10d89f2934f12ac2548e7892473fcc72f84b72001077e30f88750f82349a0a2c145134e248a0a2c14503be269c1038b109a4f10bc41c4cf38a8a16942af49a7828a077c4d8820d134d336e3128e30910b18944424cd98fd2114c65ec643109d32ee0e38805075d2b1e2098313158d326e312842f10e620e22b1c625085e21cc41d42738c1209cc2b146a98d52046264cc6252099304e1e9826305310c363f3863f109d0c26186840506112e9e31e815d0b8a16720edc12b03b52b1e15382c2942709741d749b7825615ba4c9c875107523be4e082cc91db185c31c88630cc522162179028891f10bc4dd84f7218d0e7630b8ac6837721b48a54145828a077c477839d091e06ec4428421132506ee0dd81df073a23b44c9c201174d23b60a281df11de0e742478885910a284a0ddc14503be23bc1ce848f03761864814811d024e23541f485d51326220c606890f0cca0f3c224833f0a7e02d400c807f02fe071a247c1bb041e31a20ddc3e503760da464d41bb87ca06ec1b4848f041e349a247c3e511da0cec24748ed99b6107410089b7174d06ee476888311da105c1f281cd08ee0c4419d832f197a080422082a7174e108430c88d503760f3c04c8d2b19e620b41a388ad0df63042489c3e506d123b610788ec821b153c08648ed87ca0da4693439d91de077c0a28c13073a10841078c990646244c31290290252336420b8eeb07ca26645928cbb1a52110415380bf0e4a0bc447588ed12a2270c10b8bdf0df621546084eeb8e9e0fa443b8ee508ee3b9e224833e9dcb0fa4691c87708e5266622489989227026405090751a4521c643884230c2e244c41c4ec9884621f41e74e83817e085c17888e911bd30361f48c0c87e70fa41f94c1392ce23ba608c423107524d630b8423126930364418472981721f430b8660981317c42ce4acb8c6611143e98aca837718642109029089a21c431c81bb08e52fd620e83db08e52fa63928bdf888a18cc1634bc58c721982592c44d10ca11ca591c4d9012d2c7e2928930961319fc8c54af7854e22b23d0c7a10aa12bb618b895c95b710742394acb829a0b6481981f291df21dc0ef820711dd25361ee847291df2b6c56581df028a2534210891f161210f45918aed0c32243c58f8631029a2b741f3847708e60c44197844d15ee2c9405f82a70e4a23bc1784adb95b6077a587c7e9109d2b6e103820115652b2e0ef820f159523be0f988c511dd2b2e44081df040e080459085e91565284e29e89158baa19922f4c6192295165e435908687e71084239436990f60cec23b41df828a2f4c0ef841b167e105c5f4862515b62fec1f98369181d0fce211887d15c10da60a28bd303be106c59f84170c4a088482741df95b62fec43b81de864f1aa4353883c83bf0c9c60781df15b62fec21186211072247c3e18bf517d20d1c1f98c13087e08841b48acb17be0fa42cb43f3889a3b921b4c14517a60a9c1938c0f03be2b6c5fd8423218e1c4c60886fb0c4220e4416862b10ae1c9416389bf07e6077404c81cb161d0c9e0ef8adb17f6108c86387131822188441c86fb028a2f4c509832718260da45ef8915054e17a448f890f0f862fd46068be90c5e1f4c4868c0b039626fc59f895120ea026410b436997f6108c2248475065e2f120efcadb17f6108c5098c0903be26fc1b48c0f064e21f430b8c131072247c4878bf5181a18bc3e98c0b089211cc620c8191271302e5ef89150bd20b62327c449066611d22f4c725229630421b4c5e90c4a0da22f4c14517a62b6c5fd842310ee18247648c0b1dce304c416891f17ea10fc1108acb07d211cc2248bdf054e3a0c41d88390df61ea43e18c4117d2237c47188e7068e242c4a182710bd6072c2f484ef167e193c814810f0abd3b9e56d8bfb084611344328ee588e60f9c5e24ec995b62fec211821b167e07a41108aca9d431f0441c41df95b62fec43b81de842f0a9c18b82c283bf2b6c5fd842303be1bec41d86170c4a0da460741df92a222ec0a28bd31d062b6c5fd84231882077c41c86170c4a18746078b3f1816085c47b8acb07b62fa20efc14517a62b6c5fd842312a23a0c6208ea11596077c30b8625181e085c59f41df828a2f4c7418adb17f6108c0ef83f3181d3a0e04c80a3161f26ec59f43f38f5223d44a88adb17f605145e98c41076a3a845658217167e40a4087836f161e2fa20efc9511176108c43e83f31d062cfc051861103be31047508acb0222044c5f490dd18153a861f28bc4988311dc2398311089231041614e83884621f4814810f1d05)))) (q (q (q (ReplayFast.packedGroup 6 0xcc15f80f307823272079c58f14a208b403b8d770c0217d427d82bf081a074c20081d5050a09ec16a8c89004a00046f58401039e102c01d8da706e613941af809f16b901de15f80f3057e294401980770782039c6b340778b1e29441168d7503a20a246be84a915de01dc0a240338b1e294415f81d3039e132415c828504f623445a98d6b1afa360c6ba8d73006e1a4c254873d12fa41e44649155046e00cc2a983591ad200ec09f4b53857e163c52884c9057209ec07988d19aee37e47058e0700022344355875b0d223d9215cc4c90c0217d42c78a51045a13ec15f840d03a610040e781d505722d4c6bb8025007a0b545a5809f18612d4e2c78a51045a074c0ea8cad057e163c52884c9045a2bbc013803b01e635f46ba84a916a52bbe0e981d500490ae666e8c8915de35b42548d7d057237026b6c22d15de074c0ea8025004e00ec0798b53839e35ac6be8d831ad21a743b686ab0b261cf42ab897d1af623242638237022e2d4a264c58f14a20a2435d84c9133932266bb82b900012bbe6c58d748993101c205865f099202141eb816915dd2946206840703aa07445288c89060e034a644c51914a3322415f80f3081a10046c282d519120afc00686010bf617d46b68d670a3613ec6ba8d9714a2140c6be4d978c0217d427d8d7514a212a46be4d8b857236e26c2c58f19bb074c0ea822b195b00f40124c9d81b23652645c40d080e07540e880d30a320c1a644cd7701de0afa34bc4010bea1ba434b829898ff1ed441c4bcf8f6a1e9a518c22d14612bbe3f783ac9467101c20590b90aca0eb2518c69f081617fc3778689102e202c3d349898a1e366237fcd510802101c6b284710eba118465b46ed86c632b2369d03f04ad1a5e40e881710710dc602183708d2b1a546ab84a91aa91a5625884b71bf10626024804b1b2e06246c5458f8b1e03d415f458f857e03bc6a144fd8dde43ea273c491028913862588dd285c7074c0e8859502ed0afe15f8d6f0a1e035c6c842bf9baa03c46b742bd83a607548df42979bba368c6e984010bf6101c2fa840b0bfe205440d88091042377c2ba8de510a237846e883770ab220fc1b18cdc8223074c203840b03a205dc0bf81b5075500360068dd3001a35bc6ed82e302220afc6da803d052d04462fa86010a0200346b78ddb09ce0b8c200840d05b6044414bc0e91a9d04460e78b63007607646d140eb83a20512006c00d0802103416d82e31bfe03ac6ae803d007636ac6e685f50c0214046c081110a1a382427184e48223003417180eb1aba00f46e18dff1b02384414b81111c1e12a415e42f38a1e366a088c00d05c603ac6ae803d0802103416d8dff1b02373401d8dab02220af6704850f01b2366a088c5f50c021404271811109f90a5e0e8858f1c1e13240a240eb801a03ac6c0400d8802103416d82e3001a0bcc07782bc8223073c5b1803b007a10042058073052e2bbc1b9811119110af601386010bea350c01e803b0a0235d46e68d6b0d2a35f415e850d09c220546b48d750bea17fc6bd856f0aae327215ecd691ad635d420085f5081617fc6c2837b0aea0af234ac227119e1224369850d1aed0bce075800d05e6037c6b342f381f214446bb42bd8ab20d94645400d801a0b8c0138989057a28c415d869721da232c4c38e0114621a5c15d840d080e1bb43aa86ff2136138215ec401081a0b6c203830b0c0217d428082bd05e6350c079909b1aad0bce01e80ef1ad50af634a8027039e0aec87688cb119e261c2448a331b06357c273803b16c630c415e82f294671a5437687550dfe143c2704a319aaa00f46dc4989881a101c00680f901d6426c6bb439b8a1e382a1abc1d303a206040ce81851b6e36bc1cd8174801b100420682db05c600344c48dcd06ae073c0e88ff31ace0b9c5ad8201179d0d5e2fa860105c61404200840d05b600344c48dcd03aa0744518818f1196261c1ab80d901a6364a518c1d503a236e42738c7f05ce034c6c649899b9a37145188d830c0217d428089891c0128c634b8d83031e233c2448a3089cb073c2724a319b06009c30081cf0bea140470084e716c60bcc0758d5f00760af60398dad02262bba006c2e30802103416d8601039e17d40218501001a38046c18dad09ce0af4272c1d916c500362fa86010a020b8c01e8401081a0b6c3768755001a28c46a184e5112235b2518c2bd146226262738c30801b010c01e8027047e00344c48a3181d635524c4c2bd039e139c34a835718fe2d8c644898905ca122424582f3022e36846a3827d096236a2006c7550dda00f40138d751a8613946b6827d1afa12c43558f61001a35dc4be90790da5139617286b3009a448412b42e394663724200840d05b6074c20381d509ca0b8c7b3830685c737345188ff303a607547b382e29b9b37347b18d80a00318042fa85009b9b0ae415e8dc285c7400417382e31b99400630085fb0bea17fc6c782e51b393fce0ea81d101a51396200840d05b618042fa8ddb09ca35ba6e4c401081a0b6c30085f51b92376c6b78a3309cb14046da82bf09ca139c6e94dc99466101c200840d05b63fcc8158305200218042fa902f057a28c428084e509ce37241718d92a05f35b46b38d6b05c60aec518502ba002100420682db0c0217d428884ff0a2240bc15e902aa05f14445198d6b057640ae27084e49467) (ReplayFast.packedGroup 6 0x358c6a58d470aca3524200840b1aae20846a88a3306e6061c1c2835f15fa14ac2e18cca84fb004401c8032805300dc01440359b6a374c01b8034844f1a641b28840833f25f44648174832737e40738d92831300040738d8c82eb00dc34e90ec81f3073c0ea80b10e2e02ca077c1cf03aa0b4c05840ed84fa0bca025c1d503a20c0c02f80d28017002c03b800d039e075407680b2806b00340e781d5016602c426d82b505a636d434e8029891641bc876400b80520044019803f01ea374c00584ab095e0e6c14b8dd680170044019803f01ea368c0208db51ba6009c014800d01de002c6e88843006a375c02585651b6103be07a8011005201a4006806d09c23752005c287103a067c0054035806a06748b288ce81c3005c34f84010bea1bbc3bc868906161d3201ac69d006901b635c8011006601040e985fb0bfe07443c084c1216203bc14c83eb10160f5441081750b3901264108298805301a401482f9009212c40368694809300a402482f881bf0ad415c4029805203d46ec404981f2037c4c48e06805301dc034800d005203840248df91ba601b606f850f1b2501260708077001a01240088061057e138a024c0e109ca012434880e100ee01a42068407060e01b46e38dd51bba01340c4803f0082368c14e81931bae12fc28782eb1875062615f800c80db322c06f8d8f06da01341c3404981c201dc06d803f00da037c0248da70a1e3622036cdd50a1e03746c8404989ca036c02086c700ce1a4400681cf01be0db40c486ab0eb625f44c1859320f223248b1855706ae132403680b700920ad428782270001139628c850d09c7375406f8d94873714346ea418983120db439e8d90831302f41b6873d2115012602481891b290db630085fb0bea17fc1cd8d9c81c301dc1b680e086af0d5c08a823681c300340e780f901c2374c6c885191bba1aac3ac857b12fa41e446484e509c602da270c0e1191636421b6c07700d20034014c027005a00ac01480db1b72369435382f305a604641b682a08993136c26484e089cb136c27b8dd521d2374a271c00d056a0b4c1138db489c313dc6fc430b861617ec203840b0bfe1e9c417884e89931a44245430b82821bbc424877b0e990be62708dd885d70bac6c842f380820be2005cde5080e17ec40b8de1001636c435d840d0bea17fc033827b1042036c51880330616375c2ce909b007e422c179857f0c9a19742b68d368913130428d43c185a213dc05b42f98d4e0b4c06142f39b46155c6e942d5839e074469442bf89ee441a141c1cf03a206964ff8201143903b638f80b0806307440e78666801b00340188e09050637fc0768dc3006e003425280311c1212fc70682bf034a0b546d580ed1b8600c4704800d0982383c6ff869d006e129430081d30bf617fc44d9079119245542458237044e154c1ac88b70142360215fc031057e382216ac0311c1200342608e0f097e38346ff84a503260afe02482f281db03b401e8d5d008203a46c040ed801a00c470480ed0507130c6ae40ed81d200340188e09039e07546c08533016500366ff81d1028a003400880ed1aba12c401684af1c1e383406d80651b9636cc1418dc3104220546f88e1303220a261c088a2850700340308d9b0d7200c4704828301be376a141c6a30f160a3437440ed80b600360068d8101da035c6cd40ed8062143c704400d801a383c0e88dff01da00e46ae84b1028903b60068e0f006238242868e110d5637fc34881d3039e075405880db004a143c15a8dcb0456366c6e1805105d600dc14440d5881a10040e781d5016602dc02082d6801b003406a8d5d01da0a1206ac00d01aa0a0c6e580311c1237fc20681d30802101c20581d50a1e14346cd8e11061e0bac61d8a29095e00947068041007e20546e18dab1c260dec1b28c36850703540188e09001a37fc2068401080e17d420585ff0d76054c84d80db0f16010401f86e91b8636ac3508e1306f615d41b2888c81ab003406a82831bb50ae626d80b6850700c4704850f01be366a06acdff005a0744141828d0526372c6e18df1009a035446388cf123a12248818e1505720ca489380dd1b350ae66ff869d039e0754058803f1b561f6c85c8e0c81ab1a740e781d521da00d415a8dab007e02c2006c0311c1236042878d9b001a03546ae400d801a1e2c2068401080e03b40428cdd20020b742a08c0d06890a1601c807e81db103420081cf03aa0a3c14a803305ae00e405840db83a607541168067004900c628e85f50c0213e406d8d9b00623604883803901c2357206dc0db1b8600c46c0851d0c0217d40ea81d1050a376c07682b500c2034c6ff84f905c20bf417c80370d3a441c7088dcb00721acc6ae804d05131b4c876428581b600c46c0851d081a100418882d701db18040e785f509f202da06dc0311b02010428e85f50c0213e48834031806203b46ae403181b6366c28e86010bea026427f840d0802073c02a8285001a0bf417c8e111b9637fc2718cdd05ba00c47078295051100c63598759095200c2144cc31013a2d52142c1d503a20154069427b80ce2242077c69f0dd101de01980771ade03a406b8d4f00aa364203bc0f501de038c6a180551acd00ce15f80ef057e00cc7f98076806700cc206840704f6143c185427b8a1a00ca079c1cf03a22a9203bc0e31acd00ce52880771aee)) (q (ReplayFast.packedGroup 6 0x110c67f4a318c8a4102514c44b20c121be437838e82ab02941688155004926f61b78884937314a418e84430e4a24a20afc15f0b7526960c489a5017513fe27f8c5e936f112c2394425884a1f3438d8836933b2edc3928b78933717e44c7c0a5012d26261fb85ba93071b5c41447b98a9a1f843dc858e92fb1c148d7405da1ae017481b46c5884a04cc054815080f701ec362803b02a125ee818817c83f307440fc8080924b00e403e49118c8603b406f88508eb7191486b875b206d0916212824502660dca481c34d0fd20eaa468c5c5038d233e373829e913700540bd489180b22672446c33508ed219e0b789b88eef1bec3bb48438c5e0db2420c5a520a120860a190d68fbb1f740bd47f395c60eec62a405f8c8e116402f47dd869e04041b947db8f86326a3eac5e505991ab629186ac8f8f10a43c9c8730d9d1e2e20a841316d11e06201834f0ef30fdc81b42e98e2a21cc08842df85d20b7a3b6c6c30d111d7e35e87f88d73175c35c475b82b20fda3a3c6fb05851cf63e3824106f11cde24f80248e6714a46974731856246720a9c40f00da1bdc0a9472d8c422eaa37fc23f06e51bb611f8378871f1cec1c746d3825a0dca367c713218d1b1e02a805d03811aee0da90d68d731b9c41546b38a46120427645018be217f428046af846215ea041c16301051ab624086ab84e213b212ac25505dd000e0af80028d3b015403f4575815e15d234cc5a320a11a5e3c9878d0dca0cf234ac15913350fde066913c871f190c42842e987ee0ba41c740cb819e2c02062c0cb01891a4e122812d06f119d67c58f2307023f6a0aac29b00b20a8a0a9c0c702a9018e03181528ce7191c820465d824604cc01245178c3613e21becf5121ad017e1be805f0a2d193618c83251985180620483ff06e9031606280248bdb435c82b817a8b27175c415458f86a21e9a061c37506ee010c061457f95321a222bdc34f004915d6311811a89931fdc2644567824600922abd05b0e5a103a298c1eb205200fc89140ef90ce03ba281c01f02f513fe18c8c3e89cb0c9418f8ca489c7191c22c885289c31d1c34444c98fe61a2214bc61f052d13164339086898310ac05782da897f114420742eb884e0baa245c26b0755023604682dd05520d0a205c7e30fda1a221d2c7310e6e1a221cdc42720510e5631e851a87131ccc39c8688870f110c57643858bfa159a0c9c859032509de009827686db110c4de41fd8c5207f21b5c54f174d0d5e2118ee4861701bc60943078a8e26da182c42d131d0c0e212890885f700dc3ea42f9820e0e520bec43f02f90446214811081db190c076404980b60122171c06505c50bce2118b2485d7187c48842e78c2e26aa172c44b09190b4e0e782fa858f10840f440838c8a020a02bc6a700ad012e1b5804a857f1894693406780ce454215ec1cf085e20f438c87070c06153434442b9889639e214ec1eb1ea602d214bd02903d6023c8484287826a046a098c1310f9e0dda142c25d226d05f6317890281a318e40be408388aa034404142838fd20eb212ad031058e0b7c2f283891215089e43d907e83fb1684828419388721c9418d89308313191c22c884e82231f0c41b40f98846112c77240ef8e7602ea076c7450fca212a073c7e71095036e06d851a81c31c7c86340df8e7e1a2206dc061224d02e6372878e80ef1f941d2406d88b217b202bc04105a60462028c03f03c202e43ee404b82061e7a024c4c3050900d602b8101035605ea006c0650b2a0442005c00b006a00346ab8d4f0096039c6a2400d80961034203909901be012c024800b006a01dc006805100da1e0435d80ed01b6038415f40db8d76054c14380771a8a353c6af82e70dfe35446aa8d59080217d420585ff01b600fc4078d470ade0dcc6b085570dd901b6028800b006a01246ac8d4f00ee356c2868d5f0eb61aac06d803f1aaa351c256867480a3002c01a800d0092356406f804b1a8a35340288d4d1a9e14346aa8d5f01de356c260806c81df1a44256838680db074c0ea869f0d721e04036802504561a5a06fc077001a004415f404b80c2322c287804b006a002c6af80491ab2353c03b81cf1aae1d7c06d8027007e01046aa8d471a96129c2ab869d0faa455411382b5124a41e46b080b703fa25f426d873d0a62356c326880f1ac900d613e81d303aa016c7b3805b1916016c019827d001a03bc06f84a5220e00d40ea81cf01620ad426d82bf032600a40c440df80ee09f406f805b0579037e006827d01de037c02d807f00fa036c075c3eb053500a634e802881bf09f4883800d03aa073c058870b01f20afc13e86730c0210340e985fb080e075402d84a3004a322c182851b0e9a1f9c427886910d60b541414049809209f402d84c7057a128c2e2807c8093002c00681cf00ee353c02484a5097e13146ab8d5b1aaa1db434880eb01b6009c01f80411a8e352c1138d610d4a037c4be873d0d9e357c35686ef21f61e6c6b140dfa0f2232487480df02e903ae6aa84c51ab61a446a784bf1aae1db42528d4d0d5e140c2bd8d4512f6247428c80611a9a1abc2528d4f03a607446af838705ca014c12a84911a920dfc0bf404981d6002c0068d4f0092356c34a850f01c63512024c0770d3e1ae414b80db01f203bc02486e8852f01dc008803f008242bc14b878109ee17042a04297a172) (ReplayFast.packedGroup 6 0xe0c1b349bd991e32c46658bf70e4a0a9c20b8e8285eb0afc21183cf110a012c0e7844b136e1b54706840f035a0bd40404241914e36e456987411aba108c6068d51079e37c421f882d1bc21c9418e82a701ae37ac1ed8bf508ee100c19f8c0d1aa235643e1883906ea1ae43108241028a15044de80b70e4214b43778e9881af0a9c1a384171162035c4564d5d839607345a24d59981a431c08889bd016e37ac6bf8e089aa31bec6ac86fd218e080460a4c0d96d208045eb4ad38846229c225847308ea0f946e648a79b7235444538ad31b960f9c6ec4ad3914e108c333844b08ea0cd46e948a79b72229c1918c0d223e13bc6e848a79b72108c6ae88a7089211d4197910f1bb1229e4dd8099110a043c66d86fb057e1ea46a888a7084620b47068dd7223e376c2218ad31baa111c1e6833f08e9383636a8e0b89de0cfa6aec667221e108c333844b08ea36e46ae8d51884620b423b8473062210c422584470892375c3338dd5057e336c182888513761ea437d911f021e026456987c31bb52b4e1538347082e22b410b81cd11c62b4c1258d509b73108c4168db9079e33f421f83e908460f3c67e847708e60c44225844921e630946618cdb060a26ec64c81cd0df6329404c8ce3054e382620b8347115936e688d8b2d04262edc2778c789a9f188c0938db882b7056c6a74e079c0e08641068b449c0f2e741008c02913322640be4e01a21e37fe65a821f15f137e6685821f164d37c65c8820117ed37ae5f68201170d37965ab8201179537865f2820116f1377e153890c9bbb05346a44ddb97da081c5814dd995c6081c5e54dd797ca081c57c4dd597ee081c5854dd395c6084c5ab4adb87b22b6a6e8caf104262da21bec64106f915d621585749b9b443c19f42878c3e10ac05482869b970c1436a4dc9887e30ea6e3cee708e537163a48c9c88e3111c2384d7d8846111c6be4dc3884635da6e0c41106cd36e6055814e991b10442098c8c9b6f3d4c0624db58e920c226d9c2d10681352e65783b719611f566a58ce2848f40c441687d5048d36c64dd8f53053a448c7a74daf8fc21fac382415f87ee057c0124dad887a111467f41dd854e105c0ee46d588421b5238bc717098136ae19d91128997132c8ed4da980ae26ea142c3eb085e0a143b58d670db220a40d78884993b32741ca4d8d885e029c3b5802504cf1b640378267053d35461dc836682ab336c38484ef14d60afc352842f0c4a073c63f86890db205546a884550552103c025902882ab0fac4dd88851ea6015c08e81549aa3347468f8cb50e4a336c15f86a50e1229ac3128c7f0d12334c6758347163235446c6849b1a2d369e4428f53027913be66d82bf085e073c22589b71376221423a83cd00960cbc19a84ee9b4b0d1c1384da387ce11ca6d0c645039e416c31182d309a6415c3bc40e1885a03826cec411082a2e1a63fc42d18fd366e216840e9b3319346c08cb4847b08f414d4d9790be35da6cac021003a034a1c8c3b90721356e226886b1ab5364e3d2854f013535466a891309b232e7442c8bb69b1f300c5658d168987130c03e4d8d887e30ec3e981492229362e22a81d1081d02ce00f8015016530ee3178c3a8f2f1e5c288878e9b131f0400242a3847601cc1514d85845608b414d4d838b8a1fbc4144d818c9a0c7468e4d7d90ee11c61e884709af7112c8404d778c3a3a826bac8811ab535ce01c80b29adf112c8314d6d866a112c20f910c9ad705246a44d6980ee35963108d649a970edc67e4d478536352c1504a138f82351a142c3d514260a1217ec0bb05fa0e9a509ca1307fa359e3f6876a9acb1c643df88348ed7188486388390e0e1c643b54d638dce15026a6c7c11a9935863e088349abf10d42218d1e9abb0f9c19f4d5b87ce11c26acc6fb0dfa431c5d54d57946632c421f8cc49aab2fb41db8bf69aa30ee41de8cea9a9f0d4c1424d4d8b9e20aa04ac3010129243621d87250c5e24326a5c03d0d51352621f87d3222a05f213dc16904f6473a6a3c5cf1049351635b87f89a87012c207488b85b60b5c020888a9a4f008400b80b295c310a45704cdd992602745ce4cad88920ccc1134c9f8e4624c23d9c42907ba348a3d7c7b30cda1eba3a0c44906ad13863a084e09137322c44d80b4993b12442a04139802204e2618c7491861322e00c801101691b4e11f86d28f9f10a43e7861d10791fce3f98c5e8e23476418744e589ca324c1918d1c82df05bc3884c31819630c2644c261061130ee3e982d88e931d0c3a48688986f05bc0b5802498630c247a7826900493036619832318f126f66068b69013e327a453c9bd057d025604a88a6934b189466d89a50dde02ea609c7c310be0afa606c09d22592e9e2a786028dff109c09986fe8ef319143bc457d81421bf42b3c60d13710e6e1758427039e188c2be82d304ee159c1cd497f8a36135c4bf45eb8f92187c2f54b0f88a62c3a3c0c6450f012d56032817a90cf114443344bf869a12fa5a9c7c3057d1bce08788848bd704dc58040c386ea1a9c061405985360a8c02c909489df1bcc2074271858622b447385eb04e213ba592c6210e2620f2376c6e1053d095622188e904a90b7e09686ec848f10ec818824705be242a437c44d10dd2c062de903495fb175c371882a95df21ec2394aed88860bc639282f094a3112c81b4a338876))) (q (q (ReplayFast.packedGroup 6 0x8fc03982988487347410c8bb684831e8c04d41f980e6090c14f41e585fa0cfa0aad087067d01b61cb839f081e0c040364153872e0e7c0a940d781ae2a740aa8f53110a26ec0f280a503f22cbc08e82411a3e08340af8c268483055406b81e503f2279459741f9843e081c68f8dcb184d07960aa88851ea60afc21781cf01ae2a746a08ca7064607e4597811d0482347c1068c27049a347c6538c9919ca105c44282bf06e226ec04c810f19b61bec3d48d41198a0d046af82a7042e238c472824b03ca091c63d41e5882e0fc46f38de31e9a0d6c0f242479a3e329c64c8ce5082e221408e82bf06e2043c3d489bb1ea62a7423183eb1b1a0d9c89183471e7633fa120c0d7194e05546a0832303f22cbc64c8ce5082e26ec04c8885021e336c37d82bf0f5210bc1e782f519fe309c1a381cd1b5a31ec4cc8cc5054e085c05f88ad11be238c2f188c111d2092c0f982ed07020d9a0fcc21f040e347c61384ef18f5055606b8bb90402084c10c8c27165e03e468f40d781ae08340aa81f9085e336c7a98885137607a437d811d013209040708305014a091c19288591f5a09b450e8c19182a0094240860d028a26e40388be51c8a032c06e8eae84db443c0af8a3f14fe159c544424793760294442811d1ea62a640af8c24848307e44dd809902aa22140878cdb0df60afc3d48c991ea6035c106824109ca091c42c826d221e2f5c50e8bed07e235541428bca84db216404c80570df610e441683411bc63d341368bd717ca2fb420982a707e20d6c456426d90b2026437d8645208203ec7e18725190632bc6a583f0848f26ec04c8885023a043c3d48c991ea610bc0e78a99184a32941238cc3049b0bc422a8db70096020420782af0005091e6718411158e238c1258645208233f43ea905283f30904703910f01ae08645db81f9048236447038155133a2de410c842d01c22eac294824d20822e4419289ff048e0f8c3e186930f020c0c5ab4247887236745c383b7068e119c48b891b2062091c44b8c3b0fa21dcc5da86fb0b8a20ec2f8914e849b17bc313883b0df6064a0fcc2411c0e443c06b878b04322da45db8325048236447038155105a26745bc82a70c8a41045c88255122e43bc1db8b871eba10a43e18bb1107215f4396415581ae087c120911121922cb466d89bb064a216437d8099221e37fc0aa80e11bf214a44dc85db03250556596872510b20d047e180fb8dde1afc3a640d781ae03ec66d89bb0596073c21682bf110a0934025840f048233ac0528a6b1ea607e408e80250e121a94182862518fe1a240aa845504da09bc15884a11b1d0ac653580bd1b6909be39180cf0611055612080d701f6336c15f89bb0596073c2168885049a012c20781f91932055422d424d81ae03ec4dd80a5048229ac7a9888503f204740128cdb0e120afc352862502ca0f5c63f840b0d1209bc1d741f98482444406b80fb13760afc53580a503f21f0c0aac15518bd07e67a98451186e166a07dc2411c0e443c1208d1d01ae43247038b9d196a3604392842d01c2342c04f8a3119d610fc2948a6b1aee344c07d816b19a610941f187c3022220e437d87090be217bc0fc8c3b1a2e058c2e287b90eda16720fcc9bf1386092444b84ed0ee2120436485931a0105ae20c88a681f710fc45c88bd2062093461d8d1702c63bac2e280bd01f601a462f83eb038d035e1208d1d19260bbc21782d9137602642728885021e05ac67581f91932317c08e81e9057e035c65a804b06e2336c3528f5314d61ed41f58d8d1a16448c3908c8b0a5219f437882b11b16300c6758a6b1b8a345c2a8817f0ff205343e988b70a163c820fcc2411a3a139464982ef057e10bc16c8885021e26ec04c816b19d6035c700911081af10fc3d480d70f86334a0b5c2ef1376026444282411a3a324c21782d91ea605ac64c811d19a6105c0fc844f19b60afc3528a6b0f6a0a141a28c30850b113c66d82bf0d4a0a1412e91230e420ac4377830e85e3221408e8db71e7507e664984e51a3a32d46af82a7042e28c446f8c0311d202fc178416b85de0904535911108a226ec15f8625085e073c6bb87c31b4e007c00d816b06a60a740fc8081081e359c17f83b285df0904703910f05dd229e30788f085df09046498b9d0836072c66e8e072192139468e8cb51abe28c467582ef05b20fec73c8d170852377c66942ef854e1c947af82170c5e237c68b88e91dd602f417842d98df61bf48638d0a8483229c12082d913ca0bba49ec3e511190bbe1f48477066a379216cc0f9114d09064538741114e0fa46dc8423114e0f3c1208c9919b61bec4dd809905ea355c23b8311137a0cfc442811d021e3d4c15f86a90d4a1ea431282d90e4a0bbc06b8bed149202fc6c68acb053a448c3908cdf01261bbc64e42ef8e4a221408e8f5319320afc3548cdb0d4a26ec3128a3517ae363405f829d22461c8456580930dde327465142d984820afc3da8db90846229c1e78c9919b61bec4dd809905ea355c23b8311137a0cfc442811d1ea61aa4352862517ca28fc6c6829d197e322c8918721012614a433e86ef05de0b6464e8cc102fe1fe43e9893c85df32745f28cc102fe1fe43e9814d1e690b665f28757107e3274660817f0ff205347908d631e59035e20b8347105a1c94153821701ae237c47185e5206223a412582d905de) (ReplayFast.packedGroup 6 0x1f9c0888c48913f04446214257846606a615a889e809b12d42578257188e01347e38fd10ea614347e7404d83520132623d0091fde1d4c286900684af00047ac87530a1a3d5a026c02b06c208dc45188c7119a0dfc48e899f0f5a19bc02791d9188e1d840268f1704ae1d9c17083431de9311e7c38f810ea614347c24c3b987612bc7e68f552006013c0d4802b1e22228c1bf838123b23e0a61dce4d1cf638d472c855506c200dc3d790ff046d30e67d38f9f18721d4c2868fa098733e9c7cf87651f351c4615486e10d3e1a8c024850d0e220b7261acfa30aaa3e62617cc2d0dc21b7c62c80510dc21a7c36f87fd1012200c17a81551aca20d46338c2f18ca185c37e8c6910ba29fa028c6e10d3e1b6c36f87fd1012200c0284b59809e476479483811f21014666d811105ea055441b8d65106a185c6358b59188e31cc61a8c6f18f216b408b80a309023b6c0288e929863216c6734c2d8d3e1ff440189e4985739447248e4d0ea614347274c0d8ea6143471b4ba99ed63dbc3a98f6c97471d9c80845fd8bfa17cc2b64b5184362d1a599c9b708ee107c19f4adf8a56149c6924a7f94fe409256ec30123ad2b6e000901906c23f6a09cc01b02712b4e0c8804f1e512a668128fe51ee640141b080370d36233402790a71e662a260ca83c294ff40742aa9004946b107439f847293ff43fc3d7471187fe0fec37086df0a1e1c4418787ef00cd2796211883686fb112c1be49bd90ea0afa4d2c87d10712686009801100ea09324cec5d52265257e1a38d6a9257108c49545398a7243921e4c34d0792257a4bec87718211db63e1876c85db217c1764903884621ec36748fda21e34a2233c3b708cd23c643b8dc2909b115c42648e18e261f2e43982f48e8721cc07047198e321f2c41e46b98796240a21ec3eb0d7109de0e7827682ab10b40aa42ff887a0bfa0adc3d302b50b7e1ef82de8d2b10844db412182421a52398c7430e611036206800b0df6100416d48bd8056000215ec62505791abe213865d0d5e0dea453c8a70b6616bc63348a795be16b456e48879caa12a473647d5a01a3fec2558e708c5b2fcc0be8c06869f047c1a740f78c5618b43148c2281cb03dc0728e1a8f4739a406e8eb28f17043c0df477180ca128a1cac39509451b364d086cc855b1a24156897c8edb10a441e473f88060fec1ba473d803e005405a45e38456178a396c62510791bb620e91008dd7149c2958ba28d3b12c47f444bf83a212fa349c65d2051178e11782d68b3718243038d06869f153c1a745938b262d8418c8b5a8b270c7c18a8b728af71894298456f8442086c5534393887e23f41c945699742027c68745678ace2c542d48d108acf16bc2d08b168a07111c224800689fb182c3048607175113e610d820f1665139631084f8869f0d3c44344a1844a086c5ca4425844a086c5a843f1809e435a019c0d500650f8601e869c87b3086c5c643b3825a047c1fb43a3894619fc2a8439f8a4e2e5a1cbc31519650d6e1ad83968733416c2bd840e872f30e418a8c2c86cf08941078bc286cb3de41c08ef886c71924888435b863e0c6461543098c521602183c0190a050c0e15382708603006c008813e85ff18c40a681f285fb085c470836c85eb18746b042ed81da190c176870708f10bbe21c8437184d0bb63b58d6907f6213a16cc2bf0732336a165c6a50e4109362e7908d03910506223835681e303c436a406d87ce0bca02cc05900da09340a042c5868e0772147c20d17d9050662f80d7841a2f2a036c0d7089a01b421081cf20b6190c42790cf0e7e1d140a0405980b20c4403680d7210e366421086ea828318940a0426f8c3e0c1a136c3cd07b2026a02cc0d7210e035c036826d051e093488883eb18260afc66d87bf0f6a26ec16280570c8603b4587805901ae093416c826d0db20bb4137864305950bb606b8ea51d5a190c425873f09fa1a24751838314a90b666ca864301da0b2e06f884a858b1fa43f288010ffa36a402c42b18db220a2147c4211ab509b606b908704d90a16083840e84df287405f8a3e84db09b41a0830500d909b603680d7084211346d1424d81ae0794036424b98aa31141db8c5e848f0f8439e423b8c3e15ba0f2c459039e10bc82d89a4835702a40938150820f0e8c08340f1831210844db84590c8e435c1cf805d074e02ec0e78107081e02541628151061a42a2036c1ab049606ac11f8e072192035c03684590eb608ec0f240e981d203c407b8e1681d33a340748e4883cb06243ef83eb0c8e410405d83a70ad211643ad81e5122108fe4ff821914d5079603986ec835701b406b844d083e11cc23a833507d2374a069c01f0036034a0aac71b02a71efc41b406d80da092c06b806d1c0e054c1d380bb2192191c820856908b2435c0ac818903a213940aa8429047e416c1fb4155a1920fac123824102aa06ac14786a31012046402181c883570fac6a382a110561ae4039888e82ab0fac14d82990ffa01cc0d5913f02aa3d0c76383631e9505560f2815484832e1c10c8cd283cb0d841af8ece82ab3e8c7658e8506ca02745c3415385fa0d02036c0d708461134036866705e611d41f2815480db035c226842303a2062405d864705e60e9c23a90d700da02540f2840f15b6041e083824080db01b40a9424b98be08645ab4247992608645b4423f87be)) (q (ReplayFast.packedGroup 6 0x269643290ce934721dc088499f878a2292463c32f118d0be617c840e8dc722043718828932f371c23b446f88920ccc2374987889241c21c3c6fd070d259622890d69283185c8a4491d8fb6369a482c27f21a92336432907e9197269c49148c990ee247a463c42108dd227e226889e917b11341ab48ab8176201427148a38a5e2b7a44fc86b07e5224e3898cda91231f0c43b82be8ffb12047d64785857e1e1441e47ef8e2a158a3eac7130ac51ec6312842f19b61ebe36787688f5b10b438a88368f3310b44a0476f8ac61da638a829c8ecf21ec3b2c71518211d8622587b28ebb205c2b946df883a1b7a3aac4591cf113b612d84ec8ea71f0c388c42906ed0a0e1a6845305051c0643b80588dc330d47ce46df869a0f141bb43a9869a0f1422383a88d73112c4a646b788a61ae2028c62b00a11a8e86186548d3718646df468b8c2a14d4872466f831e05122d8c5110cc91556441896488c3112c455423b825608ea1b0c46306c10f0e31d83bf8c3219821b0c4651f310d161c1900e857717bc81442898c42150212bc621107108de31b8602846702fc758422984b613a20d4c0390999065633b867d0e41063e31d866082f7173c2b940538c2e014a0bac54503ee33ca06cc101035e05ea02acd291c0d014e21189a480a3216c4cb404d883e0ce423a40498852185c5744037889a4362017c63b0896435a016c4d3214900ae02a807c804f1b6c3708c2d004e0d144018154804f1a7c351880b0ffa200c0168905119200bc0138fe51ee640140d49024804f00bc35b86e10056202c36f869f185a014432f87ef11221f9c027822902ea1b8461680510056200c3fe880b0dbe1a8c34f8c2f004e00b448288c90cbe1fbc3f38229005e1adc448804f094e014c06c875d006e3f5c2868fe2806f0e0479f81a91f2500be35b86e10056200c3fe880b0d161b7c351869f185a01446178027005a2414464865f0fde22443f3804f005e01243b283be805f00bc01b8f58805f129c01740379fa240247d68361057608ca016c027005630bc0288c2d0dc21a7c35186df0d16202c3fe86b71006013c32f87ef0fce224402684a7006e268c449802c809b013c0268229009205d67e68f1107023e0a026cfd120123d6478b81951f0d01263b287530ece3ea42868faa806f1adc370802b0cbe1fbc44887e70dbe013c0138c2f00a230b434f86a30d16202c3fe8803094e0134463802d80a600b401782290ea61d9c61c838104ad00be01780011e9a14343aa8f74805f00dc0ba818f046e0aec744804915b500b66178027094e1adc370802b0cbe1fbc44886df009e014434f86a30d16202c3fe880301b200b47b98a99064205d2016c04f0eba00b4024850d1d3600bc7b840538512014c7838f3103523ba2144cf391e1206a477640538ece0a2461c404d985e009c25386b70dc200ac32f87ef11221f9c36f804f00a230b434f86a310161ff4401891d009a014c1dfc7530ece30e4114825707020a2677e85551dc5095e7be850d1eed08a6625885918ad014e35b86e10056197c3f788910dbe013c0138051185a1a7c351880b0ffa200c0298f7f1dfe30e47a68fc5032b06541c08361077d014e02787550452014c79b850d1e4508a67c5850d1f2d014e027805304520e0433a850d1fcd08a6625831b0451013648e8c2f004e129c35b86e10056197c3f788910dbe013c028869f0d461a2c40587fd1012200c06c804d1fca3dcc53f8f95204a3ccc1b087b10cde1d8206ccc391e923f0477d8f7b006e0654144404d8dc200ac36f804f004e014434f86a310161ff43ae802d009214342878e9b01b23ad2016c0011fae405c78e836108c22a22013c02b00a21b8434f86a30dbe202c3fe8809100600b4013804d119a429c12b83c3203a1dbc7db43c38eca1da47df425784ae0f0c28685b11f7e1d5481045b18ea61d9c7dc43c397463eba013c6b70dc200ac32f87ef11221b7c0278c2f00a230b436d86a310161ff4404808506860d143cc81810e22009c2968fd30002403478c82891f11095e7b5901d1fba406c7db836108c20f0c0c08084809b01347b58fdd203606a601b869a809b01347a387671edd013601b8175057630e434d8fba8057014434f880910060134015802d9ffa3fdc3a987651ff214347f4402b9006202440586df0d3e0144617804d04ae1b84351868b0ffa00ac01687d5035212ac3b28e728353398400088bd06c21a6c46388cd009e24744cf8f190f5a064433788a30ec20dfc8ec8f8880573dac737901b0056013c792819111460dfc1c091d91f1900b6401880910161a7c0288c2f009a095c61686e10d461a2c3fe802d1ce238cc7398361006e1d9c11b81a91c8100b6401880910161b7c34f8051009a095c37086a30ffa00b20d4c8cb119a261c4cf87af0f5a120433881a90e0100b6016804f0a1a2ea42d8875315a6408c451837f16b116c6793901f0322228c1bf838123b23e3a12bcfdd1fc21d4c3b28fdf0a1a3f4a026cc2f00a230b4370869f0db61a8c36f868b10161ff44018c3b009a095c25385b1113e1554615489f8002303471c45b19cfe399c3a9850d1cf9155601b855506c227fc34d425790061ff4405868b0dbe1a8c36d86e1185a0144617869f1876013472f8e471c5e396c3b3876506c238f47298257119a429c4cf87af0b62168c1e1889f10b2) (ReplayFast.packedGroup 6 0x5c001497f802e36ba4afc01713111dae00b876a85e3005c1784749802e1d22270c01709c10e6e00b839a8aff005c2bf43a5802e0e92488c01712211d6e00b875a8ef3005c3bc40cb802e032a1fbc01707ed031600b80c48993005c2644297802e0a5a03bc01700ed1c1600b8704857b005c15e4389802e0e22205c017081524ae00b8f509247005c846491b802e3d6a465c0171e891ef600b87bc918f005c4ec47bb802e1eea344c0170d11009600b8024829f05440a783fb0bde435a3c4c44320751e0e3c4878319b5226e1538aec90a3101c2fd88508f5f248c4659015096239aa29cc5d10a71174e2e985388f471eec30f909116011e0643b84230ed51dce310883c8d9721d436547698e7a369a15dc2bb21ad1d4e3418720875b1f8c1aa83ac8e6f183c08b855e8e5b152401647198f82326a38bc42f0e591b4e1f187528d9f168460646b98892231a349c41d0d711a1e1dc895e870b17dc1c2436d90ae0db20cec86103391a163208c3a845f08bc3d1428387960a0a340c6210e3119ee56c8b9281a321a406845ed80ba17b22f1c4171bbd0c1e183889a8aff18f44bf4575884e1a4a156c3a5055911a63408736870b17fc1c2413187c604c2186c33b1ae909ce1eb8d82847f0f7c369423184621e02116c63f01ff108c22680af90ca31344d2408d885e001438f80af0aea03fc046422b90c21b3a0d2c44d10d60c32011c2a90e2d00864318bc4803b0d1c6ee4017804200740d2823f045e26ec0118855002e08ac1168459154108b600e81a5141d08ae21786250f5d008e0d2857f0456008c521422b8f861a1a011c6870f5200740d2857f14d608fc442810f085e08bc312822d004608ac010835908d229bc3b48a5f053a1a1466d85e318f2115422c867b14760d0c53987c11026203c1b6862b14c6369c14f89c504e601e452d4685803a06942bf8a6b047e1a141174769803a06942bf8a6b08d208fc4dd822f145a1da400b86858df61a123b4c1a5047e40b400e8687045e31cc1a08455141d1a1e11f842f0c4a008441e8687164a1da2343c23f0c4a10bc41e86fb003a06942bf8a6b045e1a16507867b94de14bc22a8459196115fe11f8885021e08bc2178625034a007434286810cf61a1c50789df044a115422884591932292451f8a55153a104418c83b721de245c48c891b206223d444b817d0ede2a443d48c9b107a15fc37d872514ee1dca3b7c3b7068e3702234c23f0faa08fc217862500421dba11fc1a5003a08fc11289f2834b0074010892b08d21d944f481a48ecb21ec48184230c4a1d9414e4469803a24ac65f822f08d2112422684310c4a083c5128a07144218ac39288570a5e0c74635893088d311246ca86850d0211343a6867b0d0e28fc50e80590afe2a7405f8469063a1c947554cbf925600740d2892b13d3086c10789e8996329cc51d8a6f194f18ac4ff401799b6005a550c8551542016252dca630b5a296a550cca7154229ba653c85d10ae29ca3c2c42f0c4a1e124b0c9610a1e3baa647c30f068129de296849114ed31e62348a0f98f2283c1128a1c98f3083c1068a6a84f70f5c13d45b18baa16c2639c80f102636124efc21f044a277a12ac82d054e1c9412a4aa190b62a8215bc2b7121531be312814e91ef3a8c756838d1d3d22fe45f88f698d71bec4be492b83a2112c4954c4b8c2a312a633c1991c39240631b890097f31754345439182863522070c613135502c63e98390803b26bc2e8801d0d0217042514017802e008405880e11a4d2c3643a8962845f08c411781cf085e103a495c42320b5233e03c88ce87230d1c1c8419d8e06067442885ef0bf220ec1ff86f8833b0fec202883b0be61be20c3c0a1013e2db20c2c1851c563c0c0ce8eba830b061471181911da906160c381851c910b96225863b00ba00bc17281d1084624d443e892b08e6002417c44c18e3e13022f3c4eb0bce157256ccad919fa2fe41128cec95b32c3456c4c658c3218ec6df4b0d8baa2c345fc8c59843e33b262bc31321dd312631a8dbe97f321dc6248bf9040e083c586899119f931362ee884e989718dc29a8662989321dc887844b084211d46e58e0a9647108430c88d3164640a2623c645188740dc02e8296918f0f9c4634c3b8a9e05b42ce4c2d8fea1fc43444b23805e22d4172451b8c421c640e88645005a1524269851b09f6145a3f3c44b1b41037e3f387b501be30b2064c2a9014a03245914c398a2202ea61ac3e3038530be37d90d2985b18fc42542cb8c4a336c15f86bd05952f1631c8617109e177442847458c322f1206fc74501bd01c603a8071004922d6047803f116930ae81b83fb03d51e8e30b863b085e40a44698f53091a435c04788b48d7b10b463f815510761c2434445dd8d7a1772068c7e901a113ee37786bf0d11039607287a2837b14d40de81cf09a618dc30a85c10baa13ec301848d0b7604242288b54981b1514314858281cf18fc0734ba9a0922c441098b9489f714d42698619039e18dc30184fb01560fdc5d1c10520ae0fec81444fb8c3213ea16bc2db05ae023c84e440988120ffc1b94b599d6e387c0c18e268acf159c6898d170b4a2c62574c0e11022001256fcc4d11092b4e4a18936953318e442546bb8d7626da544c647134929fe43b80e093ff0c74221895c933f111c4cf436d8c560db24d3c44b0099))))) (q (q (q (q (ReplayFast.packedGroup 6 0x27d40e580e10c1e044c23d8a3b14ba168c23f855d127e080c53a81810aa60b9c0688049101a293c522813b07723b4a101c47f08fa20b431781f082eb0384586802114ce28ec52e85a302ea253c12c82030ad505d6586802114ce05d453a862f01c228ec52e85a308fe1c442c18a110286052431d82f482eb00841038a1108b208ba070c0210b5629942e385ab004205d453a80e114c916ae48085aa8bdb312c542450788fe141a2d5c17510e22a3a0bac175004216ac53281df13e916ae0ba88830b5618ec4ec88dd13f516ae2f681750bd2220c51d847f0c22285450c89eb05d610841638a0b123e272c50685ab029210fc05888ff0b05184644186110baa26b40ba890113f518460ba88830c6e081c4ed89c90b8e0efa2f6c88302ea2c344fe8a870c32171c49c45e9961a18bc31989fd13b2286a0bac5e912ce05d22f4c175161a24044ed81ff05ca28620bac1cb105a2c34010847f08fa2994533862f02e90bd64b28a4e82eb05d4530861103ea096c2e3847b08fa21d417a86650df61474274453f905a18bc10b45098c1a137e2758ad30ab9117e23d847d013e18442754203804228ec52e85230a5a29841018a70846718d434d421788fe296a0dec8ed10c6123a0bac5c70d1500860108175037a085c43f85d513ae08542f489f8842f05d4101c4d30a7e1c4c27241bd932a05d60de8175043e08344e541bd82ea00840de821f13ad06f60ba81bd040506ee22c875a82eb05d410c80210baa1a2c63289f882eb05d42ea80210c6e1a2c50b869b046505d60108a8317f2008454189e30412288c0de8508804305d431d80210c2e36fa0bac1750c32008426f4175841a08644f5402182ea00840dd8a270412085a0ddc02102ea06ec24c8a04837705d422f80218042185c0dd45078ada22a2010c50700421754284450790d2148430c86390b82008458785d513c6082451188ab08b2292428385ec8ad711ec03584bc8a4321b42f445098a42280a0bac1750baa080c24cc6190c76171c2ea89bd137622147a98875009215ac09e8a490cd214245124203843e08644e441758b8e17542cf81750932080c4e5821513d5080e101820913911266306882d004211fc23e8499127e264c0e689af8c6607c24c9cdbd14451266306847b08fe12620bac175143107de0fb855c8ea326ec39e891c8a4308544f14175841205d224cc55b0f5226f20bac5d513b500864d785c702ea18344d785d5004208244ed4175804207340ba863310b220b40f784db147611ec23f847d03e215b44968933137e2f7c24c84eb09d202643a88145137612ec2cf8232893300840f78a3b0a4205120bac1751326126443a81df137a336c3d486fb13de18645478a09121e2a5a504c47b08fe11f430685a309d22b4c2ad49ef8c72336c15f86a50c32073c0ef80ed0f6a27b606f86f10c06154408288849327008451d86ab83de051224cca3b0a3a14844768a78842f17544f3417582ea080c01041758042136c11981750baa27220bac2090043185c010821902ea21d40c7821f139105d60108a3b08f608bc4dd88851ea6116422a8099042e29e4520852102ea28e40528361043e279a10bc0210c2e18ec26d8a3b042e1aac7a98885137610bc0e88c8b0e7a15ec14e895f0932136485046ab9ea6221421781d103d204741b0895f003213640b183a30c05085e4dd8021045e11547a98885014a0d8410b821f1399085e42c847b0636085a1b0c11d02bd085e43a83051f5905d637e8413042e1aac4734021843227ac21786190e9e117423d8175144e218c0108cdb14120c6c0f582e71b663eb4406836082eb18dc42c882d043227ac217861908f611f4814810f10ea35dc48789bd0cc2286450d87a90baa1834702862f02ea272a309c3a710c630e4476445f8baa08544f34233846621641738219140908ce535823310ea184c49c4233932618cc10c847b140a117c4319087046627ba4c9c2e7039a28ec23d847f08fa185c10189f713f62814290860d105a07c449984e90df61bf44f6842d132529ae10189f88467143c119402188ae0082531c1cb03cd0a4e14982910999297e3d4855a94b715b44a5858294ab252c023855c949318ec30c8662948721d43314a3f8df61c5a51dc6170a7128b64e98a65199227d22c3c47f0fa6161a445ca8d0256280a388c47f028e160a383c7a900a51bfe1a683c70dfe219c0124389869a1c4205cc2a9065a0e2405c888a8bfb1c544308cda802f126c30f81cf093a211426b84d9002d15b623e847f03cd152630d87c10bfa15b428b85490e0e1a22457c42f0c4a36c2406c8630c2e2064406883907f622ba512c1cf1746180a3f3c4210fcd15ee217857a94431bec42a8cda815f11342118621015d287621581ea941f100c82f4a0790d22a620c7c5d5031d1dde3bb87168f47443c0a246f18d4a1bc43444017802e1e8a3c0c0170f0127ce00b8c46815f005c05740ff802e03fa116c017045922d600b88b48a37005c28d4071802e01c227dc01709f527a600b8c2c8bbb005c2ee46bd802e1af2165c0170595037e00b80de8043005c01049df802e310a0dec0170379276600b8b2285af005c16b437d802e0df24d0c017134115d600b85748d5f005c35742ad802e0ab21d9c0170765093600b824c8cbb005c32e42ed802e0bb24c4c017186d057e00b815e8007) (ReplayFast.packedGroup 6 0xb9c51644bd80420264050811b085628da25dc5d70dc5117e001808087eb3d4c1b0438980420e24545860d15010f3643d8cda8713181c3048a7a85eb04ac0f48d4f05e90c26225875a85eb076c1fe80a70242000c01283fb0b9e1b1c040425988aa0314040417580a200840ba88551126016442a88930c52096417a8a7110ae29d40f2820f14210bd642a8893085e1dac42e885b01da2a8a12cc855112611ec1638885091e043c12c82f5059a2a3442b889f151d0bd63298dfa84b3194c6fb417589b6014423d847f02ea117448182c7110a043c12c8629041e0b9c303855d008e25b432a8069042d0b9e07c8a18859b11ec23f847d0c0e07da12cc0210e0105d6028802102ea29b4034822f841a287a034c88513763d4c03441e790be01620bac05103020894516860702ea29d40f387d514e1079e314852f0caa25ac81882031086073451e910f142105d63038629085e11ec23f822b14e214bc32a896d10be011c52f82be80d3029c1b04051804201a44f089c900a2181c4ed88f105cd014602889e700422784312864301fe274c108802f1395014601089e108fe08bc3e88309112a27044a5862908fa20b40ba805103ce21544e981cd13960afc4008694845f00844f0862908f611fc23e82590612252c11789e7105a380c0f3425984b20b344f3822f90be08ba166c02113c218a441682cd10ee0b9e11289d2859b10bc23d847f08fa0afc6bb87a913b6156c49f8e0503e10966217802113c211ec42a8cdb045e279c42d87d310ae20fc4e989d113c6240c23889d70efa1e1c2938fec845f00844f081e5139632f4226821113a505d6314847f0612141c44a83f511dd00b60ba802c82071b542258421039e336c2778dcb0eca002419f840f02060312034c22100d1085e50b8a11120614bc51141758a960fda070c647015d01a6034802114022a2c0708a9f02ea062e1038a1e82eb191c22c842f13bd038601080e1143e08244788a6c81c300841758a4b00f6295c217845113e501ee317843f0fa605242c383b9068e26ca034c021040e05d450f8a0101c2154c2bc847b0316096410b8e5500b601a43068a81085e0b3403d8f0d043e05240c68a6d14ae0f347e442178c5e20b411785790aa611ec01082590c4a10bc4428f5305a6391c0c682171c521834032810115020e6c09e42d39032207c41c422f8af200842a9822e859b10bc442827705a6262401a4259804211ec6fe8d53045f131c2ec418b8042081c0ba8a1f140203840c5860d1502008410f87e714d9062e317847b08fe062c0cb8a550b0505d607085530af2008423d81751bfa17642638d530c0e11ec23f818b032e2954367418387960e220bac60700d318bc416847b08fe080c10b893f00d1044e0878c6e81c3081c01080e10442287a078cc5109d5038601080e101e2088454f40f1804203c40f28a01044627d2078c2210042280434980f081c300841108a9f10d60084068c21f14d901a60c1855c805f46444dd8885116a0e9a010c0d100d200bc1178113004203840ba8a050c32235435a8099021e17b40fac47b08fe11f428440d180d200bc11780e11476167c06885a314f21d144fb40d180d200bc1178b0d152e1d144fe4069805e0084586806910e22a5a034c02f00d218c4068817503ea09640a389e684b30084017806901a205d431881f5029a3b2452c41f581c2183c010847b08fe160c4a580470e0e156a068c1ef01c228ec2d1814480d300bc010806910e2289a034c02f045e044c01080e10896184c0348c4b17ea2a14526809f08be236c0b54069961a0b94010402f8042038423d847f105a07d431782590396183c101893f00d203442d1853f0a0e15742ad81430fa6043c08b87a9005e283436f8a0a81a318bc416856d129600840708a3b142a00bc0a1853f0b0e1694529892113a901a651d81ef028a09640fa862f105a038430781cb03fe080c49f892d03ae044c010847b08fe168c25e853f0a0e15740348143029a1f4408780d107d206fa12cc22f189609640fa822f0226038451d8617059a167c2d1866e859b008402987a9126a1bec31780e108f611fc23e855b127e25144a4820304b6160c0e684e9028600bc50b4259845e008407086050c1a18dc625866113f2276450b82070baa275a0fac82d045e00840708b0d04b227f42f481f50c1a0b320facb0d0042276450d81cd11aa0264117811308f611fc23e81f504b613ac166cc4b14f9096658680e10c1e072c416822f0226008423d847f08fa185c49a805300921bec3d48a47022e158449f894503e2096c31384e90cc614d453e422f91060082089c0211106044a0bac8710041044e28e894081a3008407089c913a2045c4cf89ce804303845868021147611fc23e8a5d14ce168c06889d3022629d4416862f02ea284431d8921149e10fc3e98581129622544e082cd10aa08bc28e8a490cc627d43028a62845f2c340108a67022629d431780d113a605d45088921149e10fc3e980e1147629742d1847f0b0222544e082cd1b92253c12c847b09761d5c1ce8a7082eb21d401080d113a605d428e891482eb0734586802114ce044c53a862f105a03444e980e1147629742d1847b08fe11f46258a610c1a079c29f8203125e050c0a6893f097a293c2ae806907ae1e2a089c02101a2274c2ea82e681a300845868a6702ea)) (q (ReplayFast.packedGroup 6 0x86010805103160864536418b804201440c5821313c1062e010805101f2080450f414187fe4672089c72f033901ee38d883c80a305040108a0100f61f540288a1f0226016203dc1410042014450f807b022721dc1068a6c80f701ec1c4814100422a040288a1f15162804089818b059a2a7a0c5c1cd08fe11f441689ae8227336c37d82bf0f5211ec23f847d126624fc27885610132044a028c021028228044dd80210282064c5368021028201ec5458a0100a208a407c818a832700840a08193043e27820c9c021028228040c981e3209a292c322904114ae0d1c173811d007e043c04c807b005e2a7c0f080212082295c4af814302c6352454941e1804205045458a0108f611fc23e885510b20afc66d8a9b0f521bec3898a81071213c4569856083172a4c2d289e0826f078409a80df00c20a5a03dc0210282280421788f11b2e29b454f80171526062c4f08193024a04d409b8a4b041201ec50f8a570c8a0fdc2434193804205044428a00831705040108cc9140105d682a876e828305040ba8051041e27ac0c589fd0b42169c4fd89f7044a27d422583e913421d6a0c5c175041e27ac0a082b9044a27d20a0c14102eb01440c981750442062c10789cb04520894165418b831616bc10b418b93b616a4543417580a2064c0fb820f044a062c07c817483ef01440c9849103ee083c0a285ad14310b2e53285af13a5039e42f80e719b61afc217885f01ce1dac48d86ef059502ae05380ab004912f642485dc892f1a8434f8716859b190c31281cf10be0afc66d80ed0f6a1efc4f6419380a2064c2178d971992279c2d48017152d064e2a9805111e20884516862b04420b342cf8017085e434c37d8cc913ba169c4ea830913ae14940c98211139a443c4e543098d0214cc2498548859b1c6466489e2842f16844ee418b9436168450c417594ce168453240f1811e070436380390049037e32085470c3e073c0458c2b0f5624aa068c2a70f11014606880510316085c4ee80df0416286a06fc0510316085c4ee80d101be05d40788a7d044a1f9c53340f1885e18ac23d847d0c120b3454a88570a4a03c432a8309150d0b3621786250c5620b423d87190fb621cc5438a47022a0b347028dfd10b60b4c34a8a66842f062c06f80d102ea085c114862b105a22140878497039a082c16688f113b5125e11089ca842f03441128216861325b41248c2f09d1085e0c589d3044203420c5c175110a01440ba818b042e037c0688857061218ac416847b021e04ac24b8a65059a17146fe449780a2062c10b80df01a2215c18480df105a0344315810f02ea171442b847b092e37f4166888a892f0fa41be430994ce2a544898a2e842f062c06f80d10c5620b40ba8051042e299c4428f531992043c54382cd039a0c2450d42178c562214087812b024e0474107821702c6257a10bc47b08fe2864303855d008e25b432a8527042d062e11280d182ea01440108a9301a227840c58a6d041a287c0fbceeb110a3d4c08e83f6831700840ba80df00a22a4c01080d113c20ae450f8633039a0b1c4168885021e07dc481870081a3008406880210452062a0fbc02108f611fc23e8a8b071207da1bec873123617143f5898285cf00841de83b713c2410452b427799b6204438b42298c82118422589bb110a22d486b40ff8c4a03fa111c6c507ed037e0ba805101bd080e0b185c5025230d20fac54f02da048c34640df81be217c101849681bf07d421780211aee037c54f8a85152e080c53a8223041e289a111c2b904ee3d4c1be42038042089454f40df857e336c35280df03ca0084549820f143507d6217802108f611fc23e84db03ea088c24b8cdb057e35dc37d87a907120b9c1018a93150e08a454a449790ee217c53a422383ea008424b885f153e2a8c54b852501e22a3c2a387c10b7a453411189e681e3182423d847d01e211ec23f893712862b7a24bc1f5085e008466d82bf1aee1bec3d482e703ca080c50d821115250b9e26d8389004211ec23f847d153e2a3c55182298ab61494114894484071a9406f41f589b6008423d847f08fa158c38c8c9b123621cc37d83890f520b9c2ad894504b613a41018a9303ea2a7a173ca8703ea2a3a101c51f040603b454b420383ea125c53c41f58e6a039a0bac1f513ea008450081750896083c4f541758042280402889fd02ea082c1ab89c882eb008450089eb0572050611089c880a305d4028820313ea050407c89ea828305d410189f505ce01440e684bd140a14fc0a6814113e112f60ba820313ea11341ab8050879b1f4442f818883eb00840fa42e782ea0084500860713f6080c47889f481ff190c07f4203804205d40fac225140105d6028817505ce07d4664838883eb008454081f5040629b20fac625004211ec23e82c70d6a41cc545810f098e02644a281f504b614a42788a9b0df60f32101c021150211ec25e8885024e047410181cd1bfa287c117c1af12bd080e08e81270042080c54f822f0c62287c1fb83a6845f2524010847f0b06050c4af822e897b1894010847b08fa24cc49f84c7097a13ac27885290df6158c54d44c7804211ec23f810f0256157454542e780a205d417388850c5211ec23f810f024e04ac08e838914f6157449f89490b06050c4af820f142d0b9e02881810a4e2214087812b137602640fa8225041e) (ReplayFast.packedGroup 6 0x9ee13d86e504e515c638a87ca89af187426b84d90f76248c2b8456b8c9215aa2b6c1d3174d01ee21687bf00f50e067c483811fa5046e215802506a6049c08d456b8a82228c808453f86320c9457d45018a5e149c686448f8c4a1fac24786bc89d317c4444437b8e3a1c2c344437386f620041b940a9814a02a2261c7870a8111be23783f6891f1f843fd808c86c315342ce40a9815224aa0b3c5f3012d02362c187168047008c046415d82ce05721a9c0a50b550a5e1a98d9a850f10ac2f8854f143a40a4054813c82e3016c26140c58c82115481b90d702da0312039c0730c9205c402a866710ee24f427c415d82ba00920b8c17110ee189424d86bc8447171461a417180e60d8c06fc1ab110a26ec08e80a5093a0092039c36100e61904111808b02da05c406f86251376369c052857481bf0a1c06f4223885607440668297044618946d3846f8a9e09d21c7c1f50d8a257c1fb817112564414283422383ea088a1b0c073035603da195c5c503563bac342914f00c217c4012808f143903de73c84031dd6058c063815f06c20432039d10f01ee35b407b910b0eaa058c112821b17422dcc31585c507d60cac0e38b9f00f201cc297885706da12841c789c5120a2e621c7ce790806058c090895e8657058c2e283eb038e01cc37283371dd6031c0af836b0a1e25fc28c879081ef03dc21241fb8f5a1e644008c0881ef0ae42b740c18c4a054c06082d118220e3c2c280f712261e1c4ce8bc9041e31d207bc0c102a6221408e82c705a20afc3da85510b0a0c141f4862520e6413460880570846073c4cb8267053a024c11b815301821894839904d05a2304402b8585060a0fa4211899704ce0d5c224889f0df60e3c02c81fb041e03da133c3e9110a047431290730f02099c05542d190ee054a069c04b11661c5c33c8752818318940a980c112061d9c2d740c182a622444788da70c4a25f483980c10e7a13dc43b838f09d2452402c40c1871e054c2118877123e05e4312907312fa224444288f108ae369c15f832b05a2034c23b83e7100214fc0608bc9187a314c05f88f688af006c008813c8813189422b40f781ee30845f18c2310ae27fa0fdc1fb0a0234ea1c7c62502a6112c35a8f530339040e7a986250d6a21dc47888910206369c080868e833b1914450877882a706740a9838f041a087c4d88ad0871f054c0ce8c01040e26c458b433990f21ec20cec153033a126419c8219043e2ae219ccb9b04262c5a16ac48f0cc90aee43a8c4a84c310b46bb425988de1c5a0cec38902a710240a98d17041a15b415d8c1f00d2326466f8cc91a6e221408e842f039e3d4c4dd82611982115400182f104b2328c05a8cfb035a06bc18f8091076e103c3cf819c84c3332464c8cdf1a6e221408e8625039e3d4c4dd831914620d844af864519f6024c0d681af076e22740cec7850dc102e6439842d0e2a1eb40aa87b5017103ae198826101d5054e204820f05aa15ac112821b18022e6c3ea842f03d2344430383391a3620b4684852702a505663c282bf0e2e1dec4574153993233444dd8099110a047421781e91ea618942438a31221e1d6c322836112be32446748159196610c40498417068e0a9c44e8a3f04e101de39d838f228e03b40ce83fb0fbe01dc46581528b63055403b45af8e321d422abc7b5074910262b684091a2e34ec02c8855041a0aec44289bb1ea6332460f811d1a6e00bc69e8557194601a4697857d221e33022d5c0a9004910262b6820f044a086c6008d19173600bc20485ab221e32ca2d5c42f03d23444442811d005e346c7a989bb0aae32442be80691a11155e052815e8813102468c88571a351386364880f0eed121e4428127090e26ea23ec64308f9115e2d78457085e073c609885f0b560afc66d87b50f7e065427085572176012c04d873d18dd16ae217885f057e35943b587b50b550b362178d97059916be42f81550d7a31fc2d5c4e10fca21322c3c6250597217c16545838e361c24344456d8ad62cac10f8d168ad708941e3c221162d09161e38239069a091425f440990ba216c69f40ad815a11ea122c40910ce0914155812300490e5e323845908f905661cb815885471b941f582a28a93083c10d8b428a7f30f418e8c768577089410c8bb482b3320418c8c9080071154154842b0356056412c80c50006266c81b415982b2047415d4509889622041f9446f8f5215820d5c42b0355107e42a83e58e4a1e22196c69521060f9419f423d88420fa423740218f42180a007c00f004107e619b823c806f0fa4225867310d6191c01b805f004f2ccc1e1875b004e07e20fdc52f0e65008601081fa801f008400741f7883e07da011c32d0045141e26c898e8a0314bc2938d3089e3220436a4397863e0e5a274c20f04422b42263c44d10d62532260c6190baa26aa24cc61710ea063a246c44d1199121e052836088ff18943b343c38c860f0a23ec85f02aa0f0a23dc62109a61c7c280860288e300542a843c3909e1f7c488438990ea12641e143559106312a172c63b0896108c43e82e50d76302a19cc86103c90b9e442811d13763d4c12c80a700050b2e07686bc811b0aa404683290981085e441891e83ef0ce4440847080a3116424688690b6202ea010c051043600820f0c355179d064e2e287b902221f0c1f188cb0fd620920c5c6fb0f95))) (q (q (ReplayFast.packedGroup 6 0x55421680ed08fa0b2c201804d08f216e441b404d8be21c242c18833098a1e9a018c031009a220c4b1811282af0c743c44113873a23c41728113033a21f430b84230c6e302c1698477066a055a0cec935032a24d402987b50de221f430b84230c6e14e460582d308e6101c30185510036128a0abcaa704022b02089c87d00a61a54182847710321552054c8d500a624d4352887d0c2e108c14e872101261a0c1df40a389023a5a026c031073a00c402680a3033a00c402680a30152185c216838910ea01241308539156220ec57f8b151752027c37d816b11b61aca054c031009a028c17c80a3221e02a410c8389155502a6051910f0a7e10d41cb8617085a0e2443a883b0152243c29486fb10b21c940a9862f1261028e0518b1302262b2458e8633105a44e429481cd154a1864215902902ae026431b8619039e21d402481df0afe336c6d38b1502a61bec082860d0a8a1454301435b96121542051c0a3227208341928aa50c3214e40a285870d1e21d40ef83050ffa2b3a089c58715490136018811300990c6e8878af48227044c58d82f984320e2455e411382260676589821907122ad2089c63b0c2e044c57586fd0a5202843098b1d221e2bd40c588550a72103446e8ae117522ac458a88fb15fd062e294869a82270c941c48875016e1804309910f01520d0442c8e888153086455f40a3841a2b32026c0310d2a2a92018c0a90316112c0188b27195a108c43d822715f201341888af1054e044c597882d0886190c464869315762c2c581841b0145044e08982f8831702a4333863f006102a601880a90fde4322054c0a90061028e05181cb068e0d6c456818b165102a62d790c880631c0434f841316322cb457c831b219200c402c911110aa00bc5978f53110a06742288b0b01520e441da87f3076e2c0c3e182390e7d0e4687783ef08222c0c1c7812316560e444af40a98c4a3d4c4dd89172062210c59580a908de16ea209c4130d3f443c888441396322bc42098b2d164e2be434f8b2f10b2162234fd0c9005e44422edcaaf0fa62ae2289c6170a25162605086fd0bb60bf2289c90f05c90efe48388d5039e18dc30183bf0a261cf42c485508d3727fc2edc5db13711a5643a840c895f3fac80584af1cc51a3e564885915ad0a5e154844f052d14fe18e853f15e91806050809f155116763238459232201743ee44c9885212fc4328a89078a062437b87f709921ef42ce86a70c010f762258642818704443e1842905d20f743d98dab01851a36225847c883b107448f468b8292051c5f94515899e1452340c1490fa62102337c8ff10810a0e06189a2848b1fa412282830d6e018c271466986362daa17cc64708b201748c883a703a2108c54482f3012a0be2136c2af04d9060e3e181828c873d4c0ce88848c7f11fc2d74639818e262230ec423119118467a9912b1109183e38687030815181643b8ae08bd717ac42e8857163917ae598885b163513c61128aea834b0ccc278407d834a443c03e454d8a9a2f3a206c42f0c4a26ec7a988851aee10322dbc5b7192e217465445b790b6215c64a433186621ce4644407d80e606941b190cd089223c43d9807c870f097414f426d889e43f2123c24710b621746144247980a215c6034229968e215c5a441a5848e06941144113889a18fc86b816d08c207442118865091a0bcc4d2884f012a1fc43fa840f020e09b4089833e84530e1c12385b70442086c1148ab48b6f083c1108acc870f0e1c12385b70442086c1148aaa8b6f083c1108ac28a4b192488d4387870e16dc1234387844217cc3028221070e215c29243878c5601cc2f583870a4b086c55e43878a4a0e1a302c247110201cc2d78dab0add17fe10d8aac8be7086c55f45eb84362aa2162c443105a0b122e5c8f109f9018e36080628187100c06145b98f6a1a222dbc8770afd16c605e8a5086f7134c1bd4097a20a025a122c42b0489040e07c81028613172c184429b8b6e16e208cc1190535131642f85b08813131420445e987d641f2151c3370545064e43981928ba70c5c44d45ab90ae16aa058c43f0161163e30c85d281730ba405c407790c201da0f0c7e303c1131e20e84c68163052405844858e322472241c6b10e51044e43081130852120c3de85f1106e1c3446589e90b1d120e21487bd1071003e2428483001d167621487cd106d16662098c568aff18f400b8625110a3d4c66d82bf15c204f43da856d09361bc2123c0732216091c00b8625137622147a9840d95c21cf409e435b8836072c1a388be85370a6c65b832318f90a6e18e83151929059e81b840502ce30aa08cc32506320c7c64240418232010c0208c6e848f12441b180730b3a16ec43981d10b32091c13a86252215091e2ca8599093612740e8829b081a19242a088a310be442c3dc863d00e617ac31285e90c0615fc26c865d048e229c1ad8fae8b3b15ec885429b80e6442c00b807d8ed226ea01ec29b054200f403e440d80e621cc1a040d5900e207c2ce400b8016103437d80d48bdb187442245179f5e3ec42568fa886f714cc1bd85168bb317fc2ec43e78cf219fc37442b187ce0ac22f4c6f50e99177624e9126850f151c14345d99b26103a04bc02506a6025a283c2ab0a0d07e636e81f8897312e42568e528b7b058c77582238766088a2d5c52f194d15d630586071731) (ReplayFast.packedGroup 6 0x101486984f709a907ae0f58b72843b17dc81b412f825e05ea0d6c8f11719044e2088113043a0f220acc4110225017e20b8159043a017a0acc21d02262df201bc037005e06b2069c2e708aa0744442862505e210bc08e829d055e103c3cf815901a5053e00a812701e2053a0d6c037056615ec77589bb085e189414e80931916221408e8f53221e0744141864512be22741bc88b7035e06b464d819522821e8439590b1104d0ace034803684a70a9c1898411076e0b2c2cc876f12321ea44a887470e2d064e07c8b6081c303e45d0405d974205f45c64037870a086c887802700ba11643aa80e109fa12e40c9886f006d064e8c881430eaa19cc0a983d9079a18a40fe8953112a0acc4b78253073e195202ec3850436038427e8225221e017407c8027016e0db45cb8b6116e6054c29380a1082e064c22182a702e62e341a3838d0c5620b432a896b121621cc6c3405d844a038427e80f90b420db45cb85270c8a410402e4113876e044a070c0e10c0e0e12070c21b01c10d9631087130a6e36ea070c38506ca11643aa84b901de038225cc5a106ae054a070c7550ce646440a1828301c212f40a9862907b20f340fe8953112a0acc4b782530caa14bc5cf436586ca0e1607c845286cb03e41c2815306ca12e473c4365870a054c04181190682058c0b98365071b16b424884a086cb0f642e280071f7e0d947bc8ef91f3a0e344038fbc897b08945c044b987f61e4a1c2c5450b420db4315864520820f640be87d3138222542c0428386b20a0c1c28373221e0d8a253c5b30b4e2c5a1c2cc99070911f61128bfc88a7086c1128b9880bb18a402e83d8870b0a0c1ac83851a510f6611283d887870894603436d843608945d0428386b20a0c1b9910f06d90e6611085f286db0a0c1b6432784362cd2141c359070a0f6c32485850f860a0c43b8327146a0da4145843d051a05142a087ae872f086c1968b48870b443c01341bb829a06ea136c1d504d90e06305860915690dee2538b1c86f3189444e871686e7009c1b1836d91224332196c6290a5e1a8c421431790f6030a183c49b0dd10b2618a9142848b22d40e342118dca20aa105c22115ad04b65ea85ad17a5028e01380a3041e2f6a051c0a3004e04b4448813083d723c45bb4131841e086c59b412d825a08441028c9916e504b65ee821d19322cda051c02701462f6c1058af28147009c0518221158608144488aaa8147009c1b1405f96b60c845bd405d8d4605f2013c027044a017402f80f91955017e07c8c9900bd0176013805d0146091410d8b6e80bb028c013822111220172051c027044a088457a405f84362dca02ec21b1555009e01380a300ba089402f839710aa04b417483e91af504b642a89a70261017e01383970146009c112805d00e603e466b8cd11e7a04b481690930b36017a098c7ef0259017e8169093199a333c29385a10caa28c44b5897b198d009e051805d044a04c442a82c903d60c1c09686472082017c0c48459004d0c1e07c82e999aa215c66b41eb90aa08940f58cd510ae00bc66b42c981460b24112805d01f204b2164c0a3026221540e88719110a18943ea8c9b0f6226ec08e857b0f6a024c7758551225104c609880a3044a017416482e9006e04b2013c3e9004d0ba60178130859303bc098409b8f4a026a0f5c44b065904c605180f9014601741128cd7190e04c40f58cd48263110c098821b199a01a45c041eb80ba089432280a304362e0444287190c4a326c217811d024e0fd40f5895f01ee13641c288b6825b086c5c040a3844a0174051812d048b23c4081c103003e369a0a8c857171504b611085fe8147088457f405d80ba028c22c83e308521f0c42f83c3106e1a9c096837880bb028c263805c80c71cb41bd405d8146191c22c81d122160e9c8c8805d084e3684063807d0cba054403182450d8a08c41cc82c90b3a1abc1b988130311018e32383070e7a1bfc1e587e900c5064e2218b9f16c22e5c42b8131862e114a051c22508fa086c051411187023c62051c0f90146215432483e319322e8442b87c309723d740888b9f15fa2e5c5cc82e9172a1bac5b080b70b2612040508e8709863a42051cc99174218ac25c8b970c12149c0518b9f0b560db437d89c50f9e09fc2de8b990caa16845cd40a3972e1f0c21483e310e60ba40c9813115fa2d8405b8b99172a028405144b98f8610a43e38773097a2e7a23ec22508fa1d841108ab109722c7225ec6fb0b5512e6312876d0fb61bec2d58b1a896b168455b44a782fa2c1a23ec1d70ec2442a23cc85d1861114e31587250dfa2c7a1e4c3130cd10d4611085ea83771f4c0be88d903f904c61f185cf0f9204c41e4882b104a0d446a2412d825a06ea04ac1d108b202ec0c483a7012a46421c9c633029a1f4c1c9441383920dc44154285886a104a0bfc015002205fa04ac095050910d621a84b9095d10d625384b3096a395a209c8871cc105de0328176881b103446c8dc885f317d42fd82f910a11036317868087df197444240b18c5e02c43e981490cdd0efe622834718a90a0e21187b30f860a0a1c8c6fb0ee50c9e310860485f312f44274041885e1894193804085970a9c18988f911ea239448c82c3144216620efc873033b0f5c3e5860f1425044e21c889881db058c468404d90be0132031c453215a22940318852809b)) (q (ReplayFast.packedGroup 6 0x3e427c42cb8926246a160c3d70816122a0efc8850c8a1ec47a989bb023a024c07b895a829f3bac07b8163029d06b620b87cb03be06b437d8da4803f007c24242b787ae102c41440bb90aa421c329864b00da01dc42a822504360b341768cd9009a34a45cf8b73016e2e5c5c6811916c202ec1d383470876105c15386fd014214446bc827080db013403642b386ae4332036c855210e01dc211893b00da0cfa158c29b10ae2e8214dcbbb10b62e7a0fec9b303f905460a88b88852f2b9442b8ae6851308848978288851b20b4456428984422b5212fc5450abe05144a2848109d9042e08580271589095e026801284ab01f41e3417b882205ea126c0c10a9109262cf843480eb10dc03a424584420e0211dc40105f108ae0e98296840b21dc28941fb8fc21532051c0a3195d042e1ac83728137042c04d41b983a211ba096c87303f503ee42a84e0808b01c481e802480270114478820f01f604b40098045110225cc19d8bbc825b081407d804500260a0c097812d0371081600980fb064d06fe391819a81f701140df889f01f6004c43b83570892083c66d86fb183a2f842d58bc71226306a0dfc0fb0026083c10d8b408337136464e40fb81f601140df819b03d70fa425d86c31235066e0cd81be83bb1bf464f41bf81f60114141812f10ee175c1f4842306ae23244cb844900f2419c373902708260a7c1809118825f21dc1f4842300820fcc4648997089204ba07dc01301f616b40a240fb81f606e6022801310ee3d4c4dd858519b606e43ea89130f061e1c645807f0f5e05120dcc04510ee0afc4428283008210841f4899704ce15ac0dc881503b903ee07d819b808a0fa4009836909f105fe1078b5081f703ec02288770ad61e040df81ea81f701142c285c5008a03ec00981eb02fe0fa410283110b8a21dc21186070c9205142a488c90c5215140ee81b9050206cc295865512da011c12287a90ffe156c39b84810336431c2a08675171d066e303865512da011c32483e9084621dc12287a90e6e25441ab84311192105c22e81810df6066c11d822b0a81091641c828915b508ee80a8ee10fb23f6a115c6fb082e181c28e84f70caa25ac4b68951008e157c39b819b06be0d746f98df5056e3a3a0cdcf4105820a6c153819a83bb0d5c1f481dc840b21dc32486d9102a1e042a088a315b50776281829e82ff011400982830c920a34145887708460fa40a288c90f5e05fc12b854081f703ec02288770ad61e040df828303b906fe36182b081f7181c14180130b8a011443b842307d207ac4c380a305e603ec5f7839717d505fe14583710d5205fc0df41eb808a21dc21183e9132d077610d8b4c837709140e441a9968616845a040fb919203ea0cdcb4f13322dc207dc20517162e0c5c281bb16fd01160228225002603ea0afc20f17fd03865ff819b17f50116107815f01c226ec04c8885021e3324022822500262ffc0cd84e682bf03841418041008a08940098153041e18a44dd8099110a043c664860917fe149c0cd85a10a8a051432a896b12da25c48188047112e157c3d482bf0e2e326c42f86fb180a0f0c31685ab06462f742708bc300f2057a022c013044a01141078bfc833b05a4821419b8c12147c24085ad032625b432a85e10bbe137a0c9c249008e179a0bac17502f710cc233415f87a60e1a090c42f045503f624e80ab20d901160098045044a03ee1078bd0808b01143ea80e0808b083c0098225180a14bc191828317ce03846648885137601042178bff021e0474055804506822f7426980fd01f601bc1858bf3024238fc06e80611d5104863038323082e14cc27b81450ee616b43d4855f127e095417683c281f7004c1b3404581c226ec442811d0156029c112801319922ffc1418041180a0c8c6a784d301960d9c07e812108d212540a280fb0c4e011469540fb9376221408e80ab04be01bc6648bff0a5e03ec86a4121937622146648bff0c0e043c217852f0a6613dc0a287730b5a1ea42af804712da19542048d2a81fb150c2a288b70c7a054a07dc971112e10bc1f5876b09c20a7a070c0131a5101d62228441197101163a591aa806f03ec395402d827e074c0cd4013833a004c077802d0026116401b80e10a3a228c2e6804502560e9c0ed875b22be06a43ae81c8808b00b405b803701c2228c141801308b20e9c06680c7124617343ad85e900ea0112070c013221e0d0408c80e0808b15cc07e804481c3217c05d850d1f65004e07c81d1006e004c0a9864102c645fc361849d0a8e16fc26b85ec80bf0d1c1db8d488073173c11d401382be00dc07081db191607a41fe812107f604ac163805f0c8a443c3bc9037002600e4126817b07d6205c3db87c510260cf41d2850f0f29057e10d815f032606764788036832708945b0415f843600dc47880e1016e017c01b8283097a21cc0ce836d044a20b45cb805d171a02844df843f068e361c0ee811391fa2dca070c03711c2017e01b8cc90436443c01386452082038402f8b7b0cf6044c07c8b9e80bf0384016910f004e191482080370aa6057c02f8b5f16b6044c0c9405f882e16245b8805f03d5057e013862916c62dd45c783230e4a0a9c08987890b622e5a070c22501c104be03c86e7000e0a7a016c03709a6191430d81d10f82180c097854b005a1d6c0af82b307f6146a159d03707f6) (ReplayFast.packedGroup 6 0xb3468a40219456008401382cd180d009e442810f1376026431880130b1e05142d182cd19de32e403a8d0f1a42053405f860d0a5212040f981931185008684989bb110a189404c80a5021e047408d801302ca18942a28579039e163c31b88c7028a343c29184810b4618342ae894504b6318c27583d304c6133c01083ae802700241668d1e8013089410d806d008a009c3248009219243342258227067615ba004c0450072004c4bc8039002601dc0368045004e00241b28b96801300e4009807302a601b402280270c92015431580090c12149c32a896b0c8a40c4820805c80ef01cc0a9806d008a009c2d0857108a5009e03f802710f6007a013c07f04421f540138b13018201fc1b182210c56002401c86090a4e190c228837b138a09fc32a84a705962c42022c06d008a01dc07090cd221e088455e8aab0b561bec067862112f9033e01c80cf048a0cb447880e481c303e40bf80e10262112415940e1841e00e40098073168629fc47885cb03520cb203bc04500da03fc03b910f00ee083c11086b9158101de31283dd0442083c2928ac318d616aa022c06d007201145cf910b0026038403b811281c318242ba8d89172d01de03685ab0df600e4885801300e6054c216832d0b42434c2294045844218ac01c89bb1ea601141b18b1b00ee030412a80730c82031405384f115ea24ac39282a7011602f40ab4077844201141b1831b0442011458d842f0b5601dc37d86070e2e1f0458a40778af200e4324832d0b5630bc2b34045910a043c4dd80991ea6083c31580390026424c08e902d00e6029428080c100ee166c01c800917fa057c07085a10bae19544b590310c5a0f5c022406d841e0884004806d06da2afc07c8b4880db040c1078221001203fc0364103841e08840048b1d00ee301a07fc0391456004a072c5a90969033e1108027157103262699124817721cc00f406d80da2b5a03dc07b01921894154842b039e113c11590b31b36046c3a48269019e283a04ac1610cd501b61ee8009007201b458e407f80721fbc0094009859a0024885803904ad01f618f832517b101de01c806d890e004a013c03900fa01cc00940098b2e08840048027009a00e41418013041e2b12004c865089a08ec21183590012088407f806d117a432a036c35910ca108c036868d012901b60eb844d056500260c482f3091a46441d38095020e20046cd800913c900e642a803900da01dc03f80bb16a611e417440bb80da01fc05d885b06d902ee036807700fe086c158407f80ee083c01c88550176217403f81e518262fba05dc20f00da00e442a807f03ca304c5f3407f90aa421c0368039004e34a203bc07f0fb601da03fc07f00da23f203fc22500ee00e4013820f00da1f6c10d8b3c80ef089401c807700da02ec01380b904422bfc069821b00fd02ee107806d00722fc442d8be680ff01b401c8b8110b62e2a036c85500fe02ec036820f01ca1a4c14440e581762244107806d00fe03e410d82288177083c03f88f101ca042c07c810300fe039405d410b80722fbc42b8bf081cb2154843820f0072009c10d80ff167102ee01c821b02a101fe42a80c3041e088401c807f158a042c0d285fe80ff083c01c80f912262efa01cc855017601fc07280390b6e09841a881ad10ba215c10d8155174106b6072807f017600e42db885504c20d4410d829b02ab189415f820f1ea622144dd80f7048d00e603f80bb01ca0d4405d80e500fe083c12388550072189421782bf110a35dc0d64039807202ec072885706d900e603f80bb01ca083c12382b510aa055410d829b0c4a0afc4428039035b3d4c4dd80f7823a0744322895f07ea03dc049889c82ab01fc05d80e502aa216c6304155844a3482097c6d907d6099420582b7075e06cc14f40e5844204bc072807f01762154324815509de083c88d8857041505560728154825f0884072821b025d055603f80bb052d04be03f80bb157a215c55f40e580fe0d6442a8649084603943128cdb1376015c1ab897308920c1419f812f04ce150416c829d0a620654645809307290396107821b01f201fc05d822880ff21540aa801f00fe05541ac88551126246c3f7857b044a083c07280d306622f0a072c20f044a055448d86d71376026444288550f62024466d87030df60afc3df87b511263324217807f039e02ec1ac81df01c904ae20b83150605039608787a90ca6192c328885502be11f4072845b1a85039613d82b702a6175c12f403987d607a42e7812b05ea076c1fd81c922be087401c407f82aa215400f820f02aa108442a80bb079e25cc6d583e912f214244818cdb0f623d4c0f5891b06fa15ec3c3801900fe09343618bcd17821f4c072401f803e1ec20aac1fd01760db442d821b10aa06b45b087ad0f6a055438a84250dca0cdc1d2878e835b07f447e8365017607f41b6885b04362e5c05082b5082e20b48858d290ca6192c42a8b730b260a9c22181ad08a619148208b8d068e09c437d84250dca0fac17685c5105220ac3e882e685db442c1f586e51a5219141b6885502a61f4c1738837087a208c1fd83f085cf02dc32888550f6a1efc1d286970a7612842408e930ffe3a520fec423195a02ec1b2822110aa192410d82e70cce0e6403e8aab0896110c55c861d11e211cc55785db156e0ed43228347104207f2173c8551b56)))) (q (q (q (ReplayFast.packedGroup 6 0x2e7437283eb015603d407180b51052386c2e785d700de476c68981171d3902d605a87ff0f5902d637283eb09e61b0c3fc40ab801201f40a98075012233ac3e98097066e1b940048cd3173a1d0c38a8571085a1eb416d878f1a261ed405981170ebe04fc768405f80120e9c10c8b91170e1f4c1db805f10aa11947d287150f5a1e6c3af878e80bf002402f815902860c64040845516f1029620282ab08bd028e0048242812f08e403e807500aa0f7c3e182df0e7e1d6a048c0091772086468f407d90ee24f2036c0091bc101661898af6801f01b400480030182003c3ea809100b101b60048061000603042e280750c4a10bc073857b189201b414e8d1f012600246018633088a342c64980591a3a215429483230dfa06fc498406d80060304775806d1cf1018600180c10b8a08cc004807500060304312842f04de26ec04c80611dd6039c177809300b22154048820d053a2f5c6138c19184a01f460a819b0a521bf430687231251024e24d891a80c3221408e89bb0af6018405540918c4618f4269849b0ada0af441780fc810f0a141248087095e12ac7fa4087896e1a7203dc009191901de0048c5e80eb000c06f80c080d3000c060848f0006030419580690bba26ea034c003018206ac2e2842b0a0e057471884e920521274034407380121932034c127023a025a023c41102e9008e004807680073264001400f8baa21d416a40038006264443a80038012003c0018023047a334c3f780d300e5008e0048003001e0164887807310ee334a001c0030e82003a00ec3eb0421000e004801d00d2003c011800301a60104023891b01ae1b5c07540478012016442a820d00fa05645fb40038012008c00e8069001e000c05c805910aa011c6128bf7064a0562023c20d0039008e0048069003a10e4317800f05e2113c1eb8023008201d402c8855041a2f5c612807d00fe056c12e88cf181e14b47a989bb008e009405582af011e01ec60a407f80122f2a03ac3d7089e18940e7871910e6326c2b1891b0f7e1ed4381873904d61b5c3f682c1056e283c1d7858d04e9008e03a800e803b003c03f800900d2003c60180870046010400e88550042224c48d857b0662317a00ec00919d61f4c0a683470c5e05f400e839313820ed4125824f112a33244678d130d323402011c009010e33ac1a38c0300d2003c05c802300b2347468588550a5205f400e8393138627141da824b049e225c4628329110a26ec17f811d06a6038c03780fb0541021e0048069001e01d4020808710e6326c2b1891b0f7e1c0c0978c5e810f00240078c0300ea324c222862f110a3d4c4dd811d18be00240658d1d0646016442a83d7089e097402388cf004a02ac3d182af1a1614b403dc1dd061d01a60078069001e01ec03fc00301a501ee004800f0812083461340778f32016203ac62500f501a600484091a3d004e43a86bc801f262c00780131932028a009c00f00ee004c07c889f112200246658bed19ca02fc565872519c625d419d8c44802701d401785790c4a22147a989bb1992121c009806880eb003c64c807480ef1874518800f00ea04a40c140758012334c039c009051d01b61fd853080970374721400f8096003c3128885199226ec7a98013001e15e4036806980d226ec2178625053a024c2988f3b1916221408e8f531992073c32280f712be180c38b90a9035e1e842a88195104e2c2424484a280db121c007404b805e003a009c0f71935003e0098dbd001201b4025800e80db01b46de801280db0024009800f041a1f5438c85630fde305460c86fb17ae028456382cb11ce1ab46074013801e004c4c58009009708345f24013931600240078013041a309402c831910b205645fb8cc91376221460c811d1796011c1a980ab17ae15f460a404787ae0594131806f1975004e004800f041a079c613400f8026003c02389130096249c02ec009187d012e442842110f60f3c15f804b039e26ec66d870f081e10c4493800910f6336c37d89bb120611fc210835912260f3c04c82c7105a07ac6388c6d077e30cc634860d0a4604aa023c00f12ae009c007c0130c5e003c3ea902d17f2002408c8c03196a324c0108d1d017e0a9c20f400f8026011c664839d0012221408789bb01321894317882d14d2300c6858cb51a26073422280bf0a8a183443982bf19b61ec43cc87a90df6021c6498417062a0a9c45682c306960d2446f88e3118223a40f8894303e60b24268856102961c9c00740478026262c004862f105a300c6858cb5004234740e684451992221402e8855063a14a4689810f137e27144ae85450c1a011c0f686fb09ba096202ec0090042347442a8be88027004c02e889f20ea188c35a811d058e15e40e7890300da009a02ec0090026188c2bc81cf085e017468f8cc911a62214053811d0672002468f806d89a618dc29a860306b6036a02ec121037a00e642f802180120162009c0210072004c21081cf137622147a9887b122602d415f83cf0122012c207844d124e01160048c7a80270024009839d1a3d004e2908012807311fc00489c70bfa347a010c0210c4a2554013c0090e01008601080091992344c2608d14804300840048341023215ec0138c071972347c687858f017e34142408ea6804f130400940218042009c0049093110a18944b48d3910fa0c144ac4027a126) (ReplayFast.packedGroup 6 0x5cc3aa8083057202e4093815f000220b41a3812b00c6005c08340638832072c153809d121622e40b5402982c6171415c83eb005213a44b0814f036500a640385c51dd600a4287866480533bac40588070fc20fac04182b90936143c28c80210f1a1e54382833c802f19042e28163093606bc7758e79018e100c1fd84050052070c1f580168053058c2e2849b1dd6033473c81a1080a0fec0638641035e248c2488029036e2b740fc833705ae0ab43f0836a805319042e28163025a03b200bc1c1021a01c41f080f105b900060b28017018a01a4043802900ee01a4097801702a6033c18e8645018a041c0e8874f0dce41ac03c84930ace018c098852900023ec2014c12f019e0c7403b86e720d63fd48058fb50a520a2c0148f68810f04bc067831d018a041c3a786c9099a021c294813100ee01e40dd408980f201da043c12f0d92001c266815302ca033c04380011f523ddc1288077011201e4766813f006a052477b4001825e0d0c149828b00f2000409f85a505f6069c7e340879f123ebc7f4825106860a2c34886d1033e0002034c017019e0c74252852d00d21b24043851700ee0a44140808f1f1204447e9804f0689023e25284ad1f023f1c8b083831fe101a6296801702a6033c18e80c5020e1d3c010885500d2013405c406982fa1c943ba40178c8a0314083874f0042005c26980050c422ba4409856d0376058c0e180ed0076257a00bc1310a52005c075809f019e0c7406281070e9e008442a842d10be02e40c586fb21a6057c034813f0b8a3bac248812f0a8212047d48e910686023c0554069842603aa00bc645018a041c3a78021205a04c4294838f00d2049c09f83b9002e057c248812f0a821204143861101aa3f1a062c0d1219207b40b2874f03d602e4068813f004221540e888851ea618940918127082e1a1c0a980c503ca033c2c480c90261048e3a789bb013218947a988850172008442a876d05d6048c37d910f12be033c392818b016a04c40a980a7125507b622886432192034606881eb8e9e00e2068c3230e9e008442a80b901a2020c775817302c6033c05e8165054e1c942e9878911d617941628223024d034605c83230e9e008442a8153000618bc07581cb03d6049c88780cf0e4a03442f180bd1e7605920f5c00301d6027420d80b90c5e1d3c010885503d6443c06741eb8f8610a405c858905fa0e4409841e985c6367a0f3ce211c4612a471240cb98b60eec62740b582ca02e4206815e8163032c02481eb006207cc60b80b103fe2eb2058c1ed1a1a108c0658617016a07c469a81eb0062079c07a81e919ea34c40588d2c83e7032c0f682051a1907c606581ed10e234320f6c1eb006207b41048c1683db07ac01881ed042a2eb20f6c389019507ae4d880ca83d321d46bb41e78842085a0f2c5470a9e04f20efc87510ee04aa0eec617148503d643a890e80a303d402881e7166a18ec0f2811583d2079c59a849901e90146028887501e9014607a81e7166a18ec46e80f50b822d940ee8b6b03be0d640288b6d01ea079c59a8b6703d62aa409d811501622d7c1028b61077a216476b83d5169507ae2ea80f480a303d44388b6100a207a610f8aa880a3079c59a805101e9079e0f3820d16c1026e04d860283cf081c554896701e907966058b6083bf2d7402480f483bb0e7407a407f81ba0f7403f405d80ba0ccc0ee846b004107760ee84491a450776199846d0041076e06e820100fd017602e833b004e0cbc0ee820503b6235459b86371816084c2ea8ac283b7185c49a887d066a452427b83c10e7a076a0eec87d189618dc60582070baa00c20edc05300921f044ab8da683932d6475b8c66837f061c04e8bae837b2154010401f90f60fa400f4103863a0c5408141bba05a43220d9c077043203720d7c97f06c21c120d6c5050c0506ae41f86b103561f5c338866d0d9a120a0d5c6b1135208d44c6898105ee120a090c717085e1d8c4dd40b5824202d45f781ab040a33520d5c0b517de04840d58499160906ae09080b517de0e2410a8b88816b02d41008b88801300241df4031801200c20d4c0090fe5069600484fe83370024519419380122bc20c4c0091905060e0048be482ff002457c417580122e420b2c00919d5057e0048d1282bb00245da415b8012345a0abc0091a7505560048b4482a3002460a414d80122fda0a5c00917d9050e0048c24827f002458c41318012342a097c0091a0104ae0048d1c8253002458141278012334a090c00919c504760048b0a82370024597411980122cb208bc0091575044e0048b20821700245eb41078012324a081c009194903fe0048ae281fb002462240fb801230ca07bc00918a903d60048b6881d700245ce40e780122ee2072c0091749038e0048baa81c300245c340df80122ec206ec00916ad036e0048c6c81af002463440d380122de2067c0091969032e0048d32817f00245db40b98012347a05ac00919c618641038b050172338431a85c30cc2220c05a40b9840e000c58240b599aa003c1048b04811f023c6b940ab87d606ea009c61700250256205809480bf1c5402f86e5066e21cc3cb40a5801232d410c8b7880fb00245c8821919d501be004824080bf0a8c052807d1dd6054c1d38f3b066e025c03a809107d61b9402f8873001201f40a98075012233ac3e9809719a6)) (q (ReplayFast.packedGroup 6 0x1bc03e885f0f860f8c04887d300e201d40d982df04620ddc08f83b312be3ab401a804a80eb3264000874f00420f8c402880303660b844c2807922c101c61a08097068501be07c806d993201540378c990c3a0152022cc9908520d3c02283e300da0154004806f069a05a422388d7083a267c1d4801f067e0a04131823f04f2067401283750b22162c0ea84d91062180a037c08f000101b664c8070808b0b84041805507b60112031c481007d011602e86ed00d900fe01f806f0d562fec0978499007e018c5d4403f807e018c02280750426044a03ac96710ee00843a78423079e0002031c06f00c601d40a283dd1b7a340a03ac06f025e0f740a2406380c601bc047812e80df01bc0a2849900de051422e8389175101be22e821900de003c022406f843e044a031c389028901660f380591db212dc76e4059896212ac76f404796b206340e4400380061d3c1ce800080070e7430e8873008e246c36b80bb000609cc0a9404780aa011c86483d70e061c342288161012a0eb446582650365011e439856300b2271c0fb80470f31016630e856310e6016441d8617008d016603d887300ea01fc3df868900b201bc3c6856300c60ff41fd8423010e14f4864408788160f5c16083ab04ca0cf203fc8730ac61b2c41a89e5008d01ee03d86170ac617bc30e807680f701644398141107501be439807500c61b6c36b86e50d12187403740758f6a07842f8883480df1cc419e40638ac621cc02c8d7d0f1e1b940d9805910e61e3c36b86db0c2e1b2c41d87b5102a0ffc34486f90bf2198202cc74f073a000402c86d70dca1dfc48d8d7d036501663a7839d00021874439806f073a1d3c000856300b2018a037c06f0e9e0e74000870d0e06102c43983d710461ed427d406f8e9e0e74000877d1afa02ec8644063808e20d202cc7bf0aad011e2f78076808b039430b8875008a2cfc102818f17510116072861710ea251c559804504122e52022c0e5007f185c07a82e50289007e2118aee803b017446b400992f2009a000c093013a000401887c70062240c09f8009063e06ec0c940098062240c09f8129023a1c4c004811711261c5c42a87a90de6011a004c0311206086409f40018126000400e800912f2007a01ec03d024e1054070403d88221064075401f8126000400e800900ea06ca004c009007e21ec211801f07d226dc0ed401f90f6007c23b4009807a0c4407e80fb001203dc06d8417014200fc43d805d054e10ec02c81d70006189466d807f018208b437d81cd051a011202cc0f903b500f618b803c803b0d94049400181260d941f5800101260da400e837d00a900760a9800300a90006049801d07d6028c0778873015600040a9800300c6443c052805f00b1018e098821901c5007643987c305be007411886d3023e08ba02cc07d012210fc416815300de0d1c02c80eb020e018c0af4059868e021c05b862f087e20b410c807b076e045406f8d71054e18342a28059059e137474540ab87d61b946a640a388460cec6b7409d8126060404e90c9030202ea04ec09310f6081c04980c303020274211864f1206084c051844b08ea0cec03f40a3821605540a5814d02a2060c15383150142105c66d82bf110a0d1c1dc86fb0f52043c678409d88fe269c3334093813a02ac0ab80030126028a055c0070286024c106812a813b0464109821f223602fc1ee812a8127008422e81de811b1a1c0b24077a192410402a40418c2a134c11b403f801e06ca01ec03d0366000c1018152807b326402a4029856a06fa003c007110a01c2003c0710052000405580070126008440f8807018d001e057845508a2126c00080290156115c24891d500e20f74003803d12360d0a01ec1a9034a38ec03b80d6800f00fc057845508a2001c24d8001005202ac22b849123aa100c038829f007a010c09e891b07ba0d040fd848f0b0609dc342403f815e115422880070936000401480ab08ae12448ea840300e20f7401f8021101e20740fd8497011a0c1c020809c807f000403886e5005202ac06484910c82022c28780af08a2000403883dd035200a41f680ab08ae475401f81b903c603a201fc03f01d103260b68da6818f1a146d340af8c8601c2049c09300e102ae0388641026a04941fb861f026e30aa04ec341053101de03580fe80e3027403880e306ca01da04ec029000219040e881cb2192084c887817308c2112c2118031025205fc08e80bd0c420d94057841903360d1c0648119006e176418e8725105a0a94458408f8e9e009a043c09f01420142038c07100ef000401390c880e3000426d8031042601c4075844b03de108c186807e80e3000426d821f006101a6069821302fd00de0738213023500a63b080010c82074486481f5005204cc4af83f7125613640b381e3214100a600088852191005e269803709c9000624c8eeb0052058c2e281c70386031c248851907660334491814f15ba143c0878e79086202f40b9875501060ae400080eb01a60384073817501ca0c641db801700d20a9c028807100be1c9405140719f423f6419b852d014501a641683b7068e104448588b111e6245c3928dc102f602fc3d488550421005e6e78ded1bd20a542598dee800317140a78173057201f42e2814f01060ae405282191dd6031c01481630b8a070c28783b3019a248c73c8431029e) (ReplayFast.packedGroup 6 0x19c01b8f0300e23c1201bc09f001e02240358037007e01c47798f2d1e560e0c41f8cf900c633da01fcf1b1de23c7c7908383011900de79180711e5d00a6007808300ce007c01880031e023bbc01b8f0f010e25dc02d80731e2a15dc1c18f1300523c2c3ac81ab1e2e01dc62c4029899600a201bc083003e00c432f8086805300c40cc802880471b9403d80ca8007108c00180610106007c239891f089605e2001c06108ee000c00f800f0136008c0428335001e020c04c81950761008e0118089003e012c0238049027500761718044800301e4000401780620144006c0a3014d002686280890b2a013c0d88067001a163402080a10012007c02e8030801300fc004801f1ca600740448031014e017c3b0813a8013165403f8e651cc6013c01f84e3003a005c04481b5103e206473580090eae20fc01b837f035500de72980650b2a03645aa80370166156470c81d9176500fe2ca803f036a05e440f83d100dd02363ab81aa80df00140168aa4807f165401f8595011206c42c68067009e0034020804d00ca040401b8199011900fe00f8176806b029401a803f00de3c2a053c0a71c91028e0cb81a31da901160178065008a02040c080a2815f206c00240ad804201d46dd408d803e00c2022c02f012206c428280750c0600c4046858c805300c40c681a71d7a003c01881a3031a38740d38ebd076a016c4bb8ec3008a3aec2868925012200e40428ec118de3a04762884b107e118c014888d0ad1011601881a7031a3af40d18e1d015a01c402280830cbd02b60c68eb88157101c200847300d902a60f48030814f066471140a59c5638a40388e2c801339d40048e5a807705c449280150075028e084850f21460e8201ec079004e00f2050c00300a100060ee8000807700ec000406980d20002020c0410001004e0098000813f281c000409d8d96000204dcc4b0001014e0298000813324d40004097936a000204ad14b0001024e84f80008123195c000408d8b920002044c5c70001020e2e0800080f318dc000407790fe000203ac535000101ae43a800080c3220c00040558cc6000201ec661000100e632d8000805f1964000402d8c320002013c6170001008630a8000803f17540004017802e007c73480711ced007e01f80752025005e7ff8e5d00de3fc2007c5d10001001e29e8000800b4524000c003004e00bc00080cf221e0152000c055000211640308093005e000401083fb00d6074400b8359003e04fc007852900f204c42eb80070c8a188400284d3061202b4409889d005a02240e24001805e01dc0b2809300d6074400b8359003e04fc0078001039600f401080390172001c322806105a214a44868131054a1884269809b1b350186049802f00d610b401080b900ee05940e88017003e04fc0078001037a001c32282d102fa18bc4df89ff11761bec869815f02d6026404f847b0261005e00b802f004221dc093402f88ba00bc041806104320002017c45d00a9007e10980010046084c000821f011a024c0de805500ee00bc091801e811b001c010887700a901660c68e48804721dc001802300b20082011c8770c4a108441c8023060a310423b4087834638a202ac055001e444203bc01d00ed01ae0628106803b0e2400e405f80be018c10f8c5a80bf087c62e401d87ba003c00e405180f201ec058404d80a2013403a80711c9501467e38e49007e3f52026ce4700de3f2a01acf1b00ea3c3a004c071007e399a000c00100a2021c8648055002e03840268087001201ac0ba400981ce021c07580090002014406e805f037a0232000c00102ea00d403bc08700d7191403b4035810e0152000c08701d60dfc00080350642005c070806b01ce05640ae800700a902360ac808c811f1e74411408d800e0572043c003004d020e00e90c8809721dc0258003004101f607f82bb00610026004807c80e725dc04140098932443c0018087001201cc049831d019d021e049810306460622041c067075d020628581ac80ff1afc3b8407d801e015201fc4b1007d01ee291803e80f314b401f4075895600fa038c4a9007d01be25b803e8053061c014406d830203ca024c049002d00ee30c83f900760e2a035c003007101a62e386590cae211a02ec06b007d016662580a880970d54018402980523282022c199031a3afa01bc03f215e016201ac74f0379007e093815b011a02e200ec0171376443c00e801f025200c409f80a7006a21543d881bc806b00c4816819313760264442810f04a6190c228811c803f443c00e89bb013200bc217821f0172000c0498021018a1c9442a8107205a04c40c586fb000e190c86980c108a202d200ec0cf043e05fa00bc035003a00043a7801f0ec200dc88790c9019e087c00b40378ec2432401780010e9e0b8400b821f0245005e312876d005e26ec0e88031073613dc27a80cd002e44a200fc035003d007601a801d003f44444488666803b0d3401a8429003e0b8413683cb02de0fbc00e90c8803f11440e8834d006a007c1e290c9110a0dbc090401f885212fc152845102e600d4022801500223d4c86480690992235c20e801f006e0c4442a82d1012618bc1f280bd07420202022c4510c8a40dc31c90d6806b01b4518806d006a011402e8a28808b00d40368c99221e029201ac04500021d3c01082d100da326421482e1063a))) (q (q (ReplayFast.packedGroup 4 0x3c00f80890012005c01a80050019005e17181b10b1a0102006c00f01060024033800d053e000c04980ad0092015a006c01f00f9002602d801f001e2494001802121cd000e0138002800b063402640038012005c00f80310006003c0418089000a007403680190019007601881530292051c02d80730076143c2dd868b042a2cea006c0050012007c01b8030800b00344028004801b0074057800d001e002400f8031002e01340c8805100b10036007808300ce00241d78017003e00c40018089001a0ec433f807903a2022c13a84710055007603b8094801b054c10f868a8013009c0078079011206c42c6801f05c609d430184d90012003c00f80830b6a223a004c00f003e00742b28009010601940338031053e008c050800c804704040218024802f007c018800f01060224014865f215e005c01c81cf0272072200bc00f0106019c40483af215e197c00f803100060224016802f0272005c5ac8023030900e6014881b00f2015400cc00f010642bc00c865f102a007c0188089008e141400380810272115c03487a5084e0a7448483e68053007c018800f005200d401bc039008e02ac01780910072020c0448505010201a408287a1011d00a6001800f003e022402d8079005200ec287808b154900a6007808300b615dc03989770052) (ReplayFast.packedGroup 2 0x2c04083a3093e004c0448083001e0244017800900ea007c0018005001602042a886830cf2001c40c87210139002e0ea81cf03a602a409c80248013001c2828075002a00441d184a30c0619dc33e803300161c82002c02f232a0ec40b8867f002a09f42a880808007000c03a8003000a206c04d40058006)) (q (ReplayFast.packedGroup 1 0xbc001881905a6014c1fd83ff191d00160038075000620640078083000a006c2518097032a0272002c00f005e022400f80830006001403a80910012) (ReplayFast.packedGroup 0 0xd600f400080031032025c00280070a1a143c007808300ce))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27727 : (runProg 6 (evenMask 217) (s27727,get4 s27727 0) p27727).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H1_R1.H4 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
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
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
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
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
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
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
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
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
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
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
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
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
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
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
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
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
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
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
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
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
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
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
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
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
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
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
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
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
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
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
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
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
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
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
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
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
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
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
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
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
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
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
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
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [56, 16] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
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
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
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
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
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
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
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
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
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
  have Z2842 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2849 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2851 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2854 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2855 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2858 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2860 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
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
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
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
  have Z2999 := (m.sepC 58 (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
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
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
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
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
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
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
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
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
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
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4067 := (m.poolC true [11, 22] [32] 0 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4093 := (m.poolC true [11, 41] [16] 0 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4117 := (m.poolC true [11, 62] [16] 0 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4291 := (m.poolC true [19, 42] [32] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4475 := (m.poolC true [26, 35] [32] 0 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4533 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4570 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4674 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5989 := (m.poolC false [3, 33] [12] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6057 := (m.poolC false [5, 27] [12] 0 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 39] [60] 0 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6081 := (m.poolC false [5, 53] [12] 0 0 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6097 := (m.poolC false [5, 63] [12] 0 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6369 := (m.poolC false [17, 39] [12] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6371 := (m.poolC false [17, 39] [60] 0 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6449 := (m.poolC false [23, 27] [12] 0 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [12] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [60] 0 0 (by decide))
  have Z6501 := (m.poolC false [27, 39] [12] 0 0 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6505 := (m.poolC false [27, 43] [12] 0 0 (by decide))
  have Z6509 := (m.poolC false [27, 51] [12] 0 0 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6529 := (m.poolC false [27, 63] [12] 0 0 (by decide))
  have Z6531 := (m.poolC false [27, 63] [60] 0 0 (by decide))
  have Z6537 := (m.poolC false [33, 39] [12] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 39] [60] 0 0 (by decide))
  have Z6541 := (m.poolC false [33, 43] [12] 0 0 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6561 := (m.poolC false [33, 58] [12] 0 0 (by decide))
  have Z6565 := (m.poolC false [33, 63] [12] 0 0 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 58] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 58] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 23, 57] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 27, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [10, 53, 57] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 63] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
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
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [43, 54, 57] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  intro h8 h16 h20 h72 h80 h98 h99 h103 h124 h126
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := posOk (f:=f) (i:=99) ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mpr h99)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := Z1
  have u65 := Z2
  have u29 := Z1466
  have u93 := Z1467
  have u35 := (R u99 Z1765 99)
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u125 := (R u126 (R u109 (R u93 Z3141 93) 109) 126)
  have u62 := (R u126 Z3158 126)
  have u97 := (R u113 (R u99 (R u65 Z1701 65) 99) 113)
  have good : Claims4 f s27727 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R u124 Z3082 124),(R Z7758 u98 98),(R u1 Z3 1)⟩,⟨(R u16 (R u8 Z779 8) 16),Z4171,(R u16 (R u8 Z779 8) 16),(R u16 (R u8 Z779 8) 16)⟩,⟨(R u93 Z1487 93),Z5262,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 Z2326 109),(R Z6554 u98 98),(R u109 Z2326 109),(R u109 Z2326 109)⟩⟩,⟨⟨Z191,(R u124 Z3308 124),Z191,Z191⟩,⟨Z1021,Z4603,Z1021,Z1021⟩,⟨Z1723,Z5425,Z1723,Z1723⟩,⟨(R u113 Z2514 113),Z6901,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨(R u65 Z434 65),Z3579,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1190,Z4984,Z1190,Z1190⟩,⟨(R Z1975 u98 98),Z5712,(R Z1975 u98 98),(R Z1975 u98 98)⟩,⟨(R Z2759 u62 62),(R Z7343 u98 98),(R Z2759 u62 62),(R Z2759 u62 62)⟩⟩,⟨⟨Z565,Z3797,Z565,Z565⟩,⟨Z1368,Z5116,Z1368,Z1368⟩,⟨(R Z2210 u35 35),Z6082,(R Z2210 u35 35),(R Z2210 u35 35)⟩,⟨Z2878,(R Z7589 u98 98),Z2878,Z2878⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R u124 Z3098 124),Z7829,(R u65 Z29 65)⟩,⟨(R u16 (R u8 Z795 8) 16),Z4238,(R u16 (R u8 Z795 8) 16),(R u16 (R u8 Z795 8) 16)⟩,⟨(R u93 Z1529 93),Z5299,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u126 (R u109 Z2363 109) 126),(R Z6754 u98 98),(R u126 (R u109 Z2363 109) 126),(R u126 (R u109 Z2363 109) 126)⟩⟩,⟨⟨(R u8 Z263 8),Z3382,(R u8 Z263 8),(R u8 Z263 8)⟩,⟨Z1040,Z4718,Z1040,Z1040⟩,⟨(R u99 Z1811 99),Z5480,(R u99 Z1811 99),(R u99 Z1811 99)⟩,⟨(R u113 Z2550 113),Z7087,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z489,Z3632,Z489,Z489⟩,⟨Z1216,Z5016,Z1216,Z1216⟩,⟨Z2042,Z5749,Z2042,Z2042⟩,⟨Z2783,Z7375,Z2783,Z2783⟩⟩,⟨⟨Z581,Z3848,Z581,Z581⟩,⟨Z1401,Z5147,Z1401,Z1401⟩,⟨Z2243,Z6182,Z2243,Z2243⟩,⟨(R u113 Z2933 113),Z7639,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3233,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z924,Z4419,Z924,Z924⟩,⟨(R u29 Z1567 29),(R Z5345 u20 20),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u109 Z2421 109),Z6822,(R u109 Z2421 109),(R u109 Z2421 109)⟩⟩,⟨⟨Z314,Z3460,Z314,Z314⟩,⟨Z1117,(R Z4921 u20 20),Z1117,Z1117⟩,⟨(R u99 Z1850 99),Z5572,(R u99 Z1850 99),(R u99 Z1850 99)⟩,⟨(R u113 Z2614 113),Z7184,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z511,Z3708,Z511,Z511⟩,⟨(R Z1251 u72 72),Z5066,(R Z1251 u72 72),(R Z1251 u72 72)⟩,⟨(R Z2082 u72 72),Z5865,(R Z2082 u72 72),(R Z2082 u72 72)⟩,⟨Z2828,Z7500,Z2828,Z2828⟩⟩,⟨⟨(R Z613 u80 80),Z3883,(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R (R Z1438 u20 20) u60 60),(R Z5196 u20 20),(R (R Z1438 u20 20) u60 60),(R (R Z1438 u20 20) u60 60)⟩,⟨(R u124 Z2274 124),Z6378,(R u124 Z2274 124),(R u124 Z2274 124)⟩,⟨(R u126 (R u124 Z2984 124) 126),Z7679,(R u126 (R u124 Z2984 124) 126),(R u126 (R u124 Z2984 124) 126)⟩⟩⟩,⟨⟨⟨(R u99 (R u65 Z127 65) 99),(R u126 Z3292 126),(R u99 (R u65 Z127 65) 99),(R u99 (R u65 Z127 65) 99)⟩,⟨Z969,Z4519,Z969,Z969⟩,⟨Z1624,(R Z5369 u20 20),Z1624,Z1624⟩,⟨(R Z2484 u80 80),Z6856,(R Z2484 u80 80),(R Z2484 u80 80)⟩⟩,⟨⟨(R u8 Z360 8),Z3528,(R u8 Z360 8),(R u8 Z360 8)⟩,⟨Z1148,(R Z4946 u20 20),Z1148,Z1148⟩,⟨Z1936,Z5639,Z1936,Z1936⟩,⟨(R u124 Z2669 124),Z7271,(R u124 Z2669 124),(R u124 Z2669 124)⟩⟩,⟨⟨Z544,Z3737,Z544,Z544⟩,⟨Z1322,Z5091,Z1322,Z1322⟩,⟨Z2161,Z6018,Z2161,Z2161⟩,⟨Z2851,Z7542,Z2851,Z2851⟩⟩,⟨⟨Z714,Z4103,Z714,Z714⟩,⟨(R u124 Z1454 124),Z5228,(R u124 Z1454 124),(R u124 Z1454 124)⟩,⟨(R u45 Z2303 45),Z6486,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨(R u124 Z3028 124),Z7717,(R u124 Z3028 124),(R u124 Z3028 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R u124 Z3086 124),(R Z7767 u98 98),(R u1 Z11 1)⟩,⟨(R u16 Z783 16),Z4199,(R u16 Z783 16),(R u16 Z783 16)⟩,⟨(R u93 Z1493 93),Z5268,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 Z2331 45),Z6610,(R u45 Z2331 45),(R u45 Z2331 45)⟩⟩,⟨⟨(R u1 Z195 1),Z3318,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1025,Z4654,Z1025,Z1025⟩,⟨Z1734,Z5434,Z1734,Z1734⟩,⟨(R u113 (R Z2521 u97 97) 113),Z6981,(R u113 (R Z2521 u97 97) 113),(R u113 (R Z2521 u97 97) 113)⟩⟩,⟨⟨(R u65 Z447 65),Z3586,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1197,Z4992,Z1197,Z1197⟩,⟨(R u103 Z2007 103),Z5719,(R u103 Z2007 103),(R u103 Z2007 103)⟩,⟨(R u126 Z2769 126),Z7352,(R u126 Z2769 126),(R u126 Z2769 126)⟩⟩,⟨⟨Z569,Z3816,Z569,Z569⟩,⟨Z1375,Z5123,Z1375,Z1375⟩,⟨(R u99 Z2217 99),Z6102,(R u99 Z2217 99),(R u99 Z2217 99)⟩,⟨Z2884,Z7605,Z2884,Z2884⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u124 Z3103 124),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u49 (R u1 Z846 1) 49),(R Z4258 u20 20),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u126 (R u93 Z1533 93) 126),Z5309,(R u126 (R u93 Z1533 93) 126),(R u126 (R u93 Z1533 93) 126)⟩,⟨(R u45 Z2383 45),(R Z6769 u98 98),(R u45 Z2383 45),(R u45 Z2383 45)⟩⟩,⟨⟨Z290,Z3413,Z290,Z290⟩,⟨(R u93 Z1070 93),Z4906,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1830,Z5505,Z1830,Z1830⟩,⟨(R u113 Z2557 113),Z7110,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z497,Z3639,Z497,Z497⟩,⟨Z1228,Z5037,Z1228,Z1228⟩,⟨(R u8 Z2046 8),Z5782,(R u8 Z2046 8),(R u8 Z2046 8)⟩,⟨(R Z2808 u39 39),Z7382,(R Z2808 u39 39),(R Z2808 u39 39)⟩⟩,⟨⟨Z585,Z3853,Z585,Z585⟩,⟨Z1407,Z5158,Z1407,Z1407⟩,⟨Z2249,Z6210,Z2249,Z2249⟩,⟨Z2946,(R Z7644 u98 98),Z2946,Z2946⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3242,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z932,Z4450,Z932,Z932⟩,⟨(R u93 Z1581 93),(R Z5351 u20 20),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨Z2435,Z6831,Z2435,Z2435⟩⟩,⟨⟨(R u103 Z342 103),Z3489,(R u103 Z342 103),(R u103 Z342 103)⟩,⟨Z1127,Z4926,Z1127,Z1127⟩,⟨(R u99 Z1854 99),Z5591,(R u99 Z1854 99),(R u99 Z1854 99)⟩,⟨Z2628,Z7207,Z2628,Z2628⟩⟩,⟨⟨Z522,Z3716,Z522,Z522⟩,⟨(R u29 Z1260 29),Z5072,(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨(R u109 Z2115 109),Z5966,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R u103 Z2832 103),Z7507,(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨(R Z617 u80 80),Z4051,(R Z617 u80 80),(R Z617 u80 80)⟩,⟨Z1442,(R Z5202 u20 20),Z1442,Z1442⟩,⟨Z2281,(R Z6410 u98 98),Z2281,Z2281⟩,⟨(R u124 Z2988 124),(R Z7690 u98 98),(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩⟩,⟨⟨⟨Z141,(R u124 Z3296 124),Z141,Z141⟩,⟨Z979,Z4533,Z979,Z979⟩,⟨Z1641,(R Z5377 u20 20),Z1641,Z1641⟩,⟨(R u49 Z2490 49),Z6861,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨(R u16 (R u8 Z364 8) 16),Z3536,(R u16 (R u8 Z364 8) 16),(R u16 (R u8 Z364 8) 16)⟩,⟨Z1161,Z4954,Z1161,Z1161⟩,⟨Z1945,Z5657,Z1945,Z1945⟩,⟨Z2677,Z7315,Z2677,Z2677⟩⟩,⟨⟨Z548,Z3756,Z548,Z548⟩,⟨Z1336,Z5097,Z1336,Z1336⟩,⟨Z2175,Z6034,Z2175,Z2175⟩,⟨Z2856,Z7546,Z2856,Z2856⟩⟩,⟨⟨(R Z720 u80 80),Z4122,(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u124 Z1458 124),Z5237,(R u124 Z1458 124),(R u124 Z1458 124)⟩,⟨(R u45 Z2308 45),Z6501,(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨(R u124 Z3032 124),(R Z7741 u98 98),(R u124 Z3032 124),(R u124 Z3032 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u124 Z3090 124),Z7802,(R u65 Z19 65)⟩,⟨(R u16 Z787 16),Z4211,(R u16 Z787 16),(R u16 Z787 16)⟩,⟨(R u29 Z1501 29),Z5273,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u45 Z2338 45),Z6674,(R u45 Z2338 45),(R u45 Z2338 45)⟩⟩,⟨⟨(R u65 Z226 65),Z3326,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1032,Z4674,Z1032,Z1032⟩,⟨(R u103 (R u99 Z1796 99) 103),Z5458,(R u103 (R u99 Z1796 99) 103),(R u103 (R u99 Z1796 99) 103)⟩,⟨(R u49 Z2525 49),(R Z6993 u98 98),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z471,Z3595,Z471,Z471⟩,⟨Z1201,Z5002,Z1201,Z1201⟩,⟨(R u103 Z2013 103),Z5732,(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨Z2773,(R Z7357 u98 98),Z2773,Z2773⟩⟩,⟨⟨Z573,Z3823,Z573,Z573⟩,⟨Z1383,Z5133,Z1383,Z1383⟩,⟨Z2221,Z6122,Z2221,Z2221⟩,⟨Z2889,Z7617,Z2889,Z2889⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R u126 Z3196 126),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u113 (R u65 Z876 65) 113),Z4314,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1553,(R Z5318 u20 20),Z1553,Z1553⟩,⟨(R u45 Z2395 45),Z6798,(R u45 Z2395 45),(R u45 Z2395 45)⟩⟩,⟨⟨(R Z294 u72 72),Z3424,(R Z294 u72 72),(R Z294 u72 72)⟩,⟨(R u93 Z1083 93),Z4910,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1834,Z5527,Z1834,Z1834⟩,⟨(R u49 Z2586 49),(R Z7136 u98 98),(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨Z501,Z3656,Z501,Z501⟩,⟨Z1234,Z5053,Z1234,Z1234⟩,⟨(R Z2051 u39 39),Z5803,(R Z2051 u39 39),(R Z2051 u39 39)⟩,⟨(R u103 Z2816 103),Z7389,(R u103 Z2816 103),(R u103 Z2816 103)⟩⟩,⟨⟨Z599,Z3857,Z599,Z599⟩,⟨Z1411,Z5173,Z1411,Z1411⟩,⟨Z2257,Z6246,Z2257,Z2257⟩,⟨(R Z2970 u60 60),Z7661,(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z3261 u125 125),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z954,Z4474,Z954,Z954⟩,⟨(R u93 Z1591 93),(R Z5356 u20 20),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u16 Z2454 16),Z6838,(R u16 Z2454 16),(R u16 Z2454 16)⟩⟩,⟨⟨(R u103 Z346 103),Z3496,(R u103 Z346 103),(R u103 Z346 103)⟩,⟨Z1137,Z4931,Z1137,Z1137⟩,⟨(R u45 Z1879 45),Z5602,(R u45 Z1879 45),(R u45 Z1879 45)⟩,⟨(R (R Z2652 u20 20) u60 60),Z7236,(R (R Z2652 u20 20) u60 60),(R (R Z2652 u20 20) u60 60)⟩⟩,⟨⟨Z533,Z3722,Z533,Z533⟩,⟨(R u93 Z1287 93),(R Z5077 u20 20),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R Z2133 u97 97),Z5986,(R Z2133 u97 97),(R Z2133 u97 97)⟩,⟨Z2841,Z7520,Z2841,Z2841⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4075,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u124 Z1446 124),Z5211,(R u124 Z1446 124),(R u124 Z1446 124)⟩,⟨(R u124 Z2285 124),Z6450,(R u124 Z2285 124),(R u124 Z2285 124)⟩,⟨Z2999,(R Z7696 u98 98),Z2999,Z2999⟩⟩⟩,⟨⟨⟨Z176,Z3300,Z176,Z176⟩,⟨Z983,Z4539,Z983,Z983⟩,⟨Z1654,(R Z5398 u20 20),Z1654,Z1654⟩,⟨(R u49 Z2499 49),Z6866,(R u49 Z2499 49),(R u49 Z2499 49)⟩⟩,⟨⟨(R u16 (R u8 Z368 8) 16),Z3547,(R u16 (R u8 Z368 8) 16),(R u16 (R u8 Z368 8) 16)⟩,⟨Z1172,Z4961,Z1172,Z1172⟩,⟨Z1949,Z5666,Z1949,Z1949⟩,⟨(R u113 Z2713 113),Z7324,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z556,Z3761,Z556,Z556⟩,⟨Z1353,Z5103,Z1353,Z1353⟩,⟨Z2185,Z6057,Z2185,Z2185⟩,⟨Z2863,Z7557,Z2863,Z2863⟩⟩,⟨⟨(R u16 Z729 16),Z4143,(R u16 Z729 16),(R u16 Z729 16)⟩,⟨(R u29 Z1473 29),Z5246,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 Z2314 109),Z6514,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3037,(R Z7746 u98 98),Z3037,Z3037⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u124 Z3094 124),Z7816,(R u65 Z24 65)⟩,⟨(R u16 (R u8 Z791 8) 16),Z4227,(R u16 (R u8 Z791 8) 16),(R u16 (R u8 Z791 8) 16)⟩,⟨(R u29 Z1506 29),Z5293,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u109 Z2359 109),Z6723,(R u109 Z2359 109),(R u109 Z2359 109)⟩⟩,⟨⟨Z247,Z3339,Z247,Z247⟩,⟨Z1036,Z4694,Z1036,Z1036⟩,⟨(R u99 Z1800 99),Z5468,(R u99 Z1800 99),(R u99 Z1800 99)⟩,⟨(R u49 Z2530 49),Z7012,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z481,Z3615,Z481,Z481⟩,⟨(R u8 Z1209 8),Z5007,(R u8 Z1209 8),(R u8 Z1209 8)⟩,⟨(R u103 (R u99 Z2022 99) 103),Z5739,(R u103 (R u99 Z2022 99) 103),(R u103 (R u99 Z2022 99) 103)⟩,⟨(R u126 Z2777 126),Z7370,(R u126 Z2777 126),(R u126 Z2777 126)⟩⟩,⟨⟨(R u16 Z577 16),Z3829,(R u16 Z577 16),(R u16 Z577 16)⟩,⟨Z1393,Z5141,Z1393,Z1393⟩,⟨(R u99 Z2230 99),Z6146,(R u99 Z2230 99),(R u99 Z2230 99)⟩,⟨(R u49 Z2895 49),(R Z7633 u98 98),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R u126 (R Z3207 u125 125) 126),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z920,Z4367,Z920,Z920⟩,⟨(R u29 Z1557 29),(R Z5329 u20 20),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u109 Z2411 109),Z6805,(R u109 Z2411 109),(R u109 Z2411 109)⟩⟩,⟨⟨Z298,Z3451,Z298,Z298⟩,⟨Z1107,Z4915,Z1107,Z1107⟩,⟨Z1838,Z5541,Z1838,Z1838⟩,⟨(R u113 (R u99 Z2604 99) 113),(R Z7178 u98 98),(R u113 (R u99 Z2604 99) 113),(R u113 (R u99 Z2604 99) 113)⟩⟩,⟨⟨Z507,Z3675,Z507,Z507⟩,⟨Z1242,Z5060,Z1242,Z1242⟩,⟨(R u103 Z2061 103),Z5846,(R u103 Z2061 103),(R u103 Z2061 103)⟩,⟨Z2820,Z7396,Z2820,Z2820⟩⟩,⟨⟨Z606,Z3875,Z606,Z606⟩,⟨Z1416,Z5186,Z1416,Z1416⟩,⟨(R Z2267 u60 60),(R Z6362 u98 98),(R Z2267 u60 60),(R Z2267 u60 60)⟩,⟨(R u124 Z2976 124),Z7669,(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3273,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R Z960 u20 20),Z4511,(R Z960 u20 20),(R Z960 u20 20)⟩,⟨(R u93 Z1595 93),(R Z5363 u20 20),(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨Z2472,(R Z6843 u98 98),Z2472,Z2472⟩⟩,⟨⟨(R u8 Z356 8),Z3503,(R u8 Z356 8),(R u8 Z356 8)⟩,⟨Z1144,(R Z4940 u20 20),Z1144,Z1144⟩,⟨(R u109 (R u103 Z1912 103) 109),Z5612,(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨(R u124 Z2663 124),(R Z7249 u98 98),(R u124 Z2663 124),(R u124 Z2663 124)⟩⟩,⟨⟨Z539,Z3730,Z539,Z539⟩,⟨Z1307,(R Z5084 u20 20),Z1307,Z1307⟩,⟨Z2156,Z6002,Z2156,Z2156⟩,⟨Z2846,(R Z7530 u98 98),Z2846,Z2846⟩⟩,⟨⟨(R u16 Z682 16),Z4093,(R u16 Z682 16),(R u16 Z682 16)⟩,⟨Z1450,Z5218,Z1450,Z1450⟩,⟨Z2290,Z6470,Z2290,Z2290⟩,⟨(R Z3022 u60 60),Z7708,(R Z3022 u60 60),(R Z3022 u60 60)⟩⟩⟩,⟨⟨⟨Z187,(R u126 Z3304 126),Z187,Z187⟩,⟨Z1016,Z4587,Z1016,Z1016⟩,⟨(R Z1658 u80 80),(R Z5408 u20 20),(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨(R u113 Z2508 113),Z6873,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨(R u8 Z372 8),Z3568,(R u8 Z372 8),(R u8 Z372 8)⟩,⟨Z1180,Z4974,Z1180,Z1180⟩,⟨(R Z1971 u98 98),Z5692,(R Z1971 u98 98),(R Z1971 u98 98)⟩,⟨(R Z2731 u125 125),Z7336,(R Z2731 u125 125),(R Z2731 u125 125)⟩⟩,⟨⟨Z561,Z3773,Z561,Z561⟩,⟨Z1357,Z5110,Z1357,Z1357⟩,⟨Z2189,Z6071,Z2189,Z2189⟩,⟨Z2867,Z7571,Z2867,Z2867⟩⟩,⟨⟨(R Z773 u80 80),Z4155,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u29 Z1483 29),Z5254,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u109 Z2319 109),(R Z6538 u98 98),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3051,(R Z7750 u98 98),Z3051,Z3051⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R u124 Z3083 124),(R Z7760 u98 98),(R u1 Z4 1)⟩,⟨(R u16 Z780 16),Z4175,(R u16 Z780 16),(R u16 Z780 16)⟩,⟨(R u93 Z1489 93),Z5263,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R (R u109 Z2328 109) u125 125),(R Z6561 u98 98),(R (R u109 Z2328 109) u125 125),(R (R u109 Z2328 109) u125 125)⟩⟩,⟨⟨(R Z192 u72 72),(R u124 Z3309 124),(R Z192 u72 72),(R Z192 u72 72)⟩,⟨Z1022,Z4607,Z1022,Z1022⟩,⟨Z1729,Z5426,Z1729,Z1729⟩,⟨(R u113 Z2515 113),Z6951,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R u65 Z440 65),Z3581,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1193,Z4986,Z1193,Z1193⟩,⟨(R Z1976 u98 98),Z5713,(R Z1976 u98 98),(R Z1976 u98 98)⟩,⟨(R u126 Z2762 126),Z7345,(R u126 Z2762 126),(R u126 Z2762 126)⟩⟩,⟨⟨(R u16 Z566 16),Z3799,(R u16 Z566 16),(R u16 Z566 16)⟩,⟨Z1369,Z5120,Z1369,Z1369⟩,⟨(R Z2211 u35 35),Z6086,(R Z2211 u35 35),(R Z2211 u35 35)⟩,⟨Z2879,(R Z7592 u98 98),Z2879,Z2879⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u124 Z3100 124),Z7831,(R u65 Z31 65)⟩,⟨(R u16 Z796 16),Z4239,(R u16 Z796 16),(R u16 Z796 16)⟩,⟨(R u126 (R u93 Z1530 93) 126),Z5302,(R u126 (R u93 Z1530 93) 126),(R u126 (R u93 Z1530 93) 126)⟩,⟨(R u109 Z2364 109),Z6756,(R u109 Z2364 109),(R u109 Z2364 109)⟩⟩,⟨⟨Z267,Z3385,Z267,Z267⟩,⟨Z1041,Z4719,Z1041,Z1041⟩,⟨(R u99 (R Z1815 u97 97) 99),Z5494,(R u99 (R Z1815 u97 97) 99),(R u99 (R Z1815 u97 97) 99)⟩,⟨(R u113 Z2552 113),Z7095,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z491,Z3633,Z491,Z491⟩,⟨(R u8 Z1217 8),Z5017,(R u8 Z1217 8),(R u8 Z1217 8)⟩,⟨(R u8 Z2043 8),Z5756,(R u8 Z2043 8),(R u8 Z2043 8)⟩,⟨Z2787,Z7376,Z2787,Z2787⟩⟩,⟨⟨(R u16 Z582 16),Z3849,(R u16 Z582 16),(R u16 Z582 16)⟩,⟨Z1402,Z5148,Z1402,Z1402⟩,⟨Z2244,Z6186,Z2244,Z2244⟩,⟨(R u113 Z2934 113),Z7640,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3234,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z925,Z4426,Z925,Z925⟩,⟨(R u29 Z1568 29),(R Z5346 u20 20),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u109 (R u103 Z2422 103) 109),Z6827,(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩⟩,⟨⟨(R Z326 u39 39),Z3462,(R Z326 u39 39),(R Z326 u39 39)⟩,⟨Z1119,Z4923,Z1119,Z1119⟩,⟨(R u99 Z1851 99),Z5577,(R u99 Z1851 99),(R u99 Z1851 99)⟩,⟨(R u113 (R u99 Z2615 99) 113),Z7186,(R u113 (R u99 Z2615 99) 113),(R u113 (R u99 Z2615 99) 113)⟩⟩,⟨⟨Z512,Z3710,Z512,Z512⟩,⟨(R Z1252 u72 72),Z5067,(R Z1252 u72 72),(R Z1252 u72 72)⟩,⟨Z2083,Z5954,Z2083,Z2083⟩,⟨(R u103 Z2829 103),Z7501,(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨(R Z614 u80 80),Z3884,(R Z614 u80 80),(R Z614 u80 80)⟩,⟨(R (R Z1439 u20 20) u60 60),(R Z5197 u20 20),(R (R Z1439 u20 20) u60 60),(R (R Z1439 u20 20) u60 60)⟩,⟨Z2275,Z6382,Z2275,Z2275⟩,⟨(R u126 (R u124 Z2985 124) 126),Z7684,(R u126 (R u124 Z2985 124) 126),(R u126 (R u124 Z2985 124) 126)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R u126 Z3293 126),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z970,Z4526,Z970,Z970⟩,⟨(R u16 Z1625 16),(R Z5372 u20 20),(R u16 Z1625 16),(R u16 Z1625 16)⟩,⟨(R Z2485 u80 80),Z6857,(R Z2485 u80 80),(R Z2485 u80 80)⟩⟩,⟨⟨(R u16 (R u8 Z361 8) 16),Z3530,(R u16 (R u8 Z361 8) 16),(R u16 (R u8 Z361 8) 16)⟩,⟨Z1154,(R Z4947 u20 20),Z1154,Z1154⟩,⟨Z1937,Z5643,Z1937,Z1937⟩,⟨(R u124 Z2671 124),Z7308,(R u124 Z2671 124),(R u124 Z2671 124)⟩⟩,⟨⟨Z545,Z3738,Z545,Z545⟩,⟨Z1323,Z5093,Z1323,Z1323⟩,⟨Z2162,Z6022,Z2162,Z2162⟩,⟨Z2853,Z7543,Z2853,Z2853⟩⟩,⟨⟨Z715,Z4107,Z715,Z715⟩,⟨(R u124 Z1455 124),Z5229,(R u124 Z1455 124),(R u124 Z1455 124)⟩,⟨(R u45 Z2304 45),Z6489,(R u45 Z2304 45),(R u45 Z2304 45)⟩,⟨(R u124 Z3029 124),Z7723,(R u124 Z3029 124),(R u124 Z3029 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R u124 Z3087 124),Z7797,(R u1 Z12 1)⟩,⟨(R u16 Z784 16),Z4203,(R u16 Z784 16),(R u16 Z784 16)⟩,⟨(R u93 Z1494 93),Z5270,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u45 Z2333 45),Z6614,(R u45 Z2333 45),(R u45 Z2333 45)⟩⟩,⟨⟨(R u1 Z206 1),Z3319,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1027,Z4655,Z1027,Z1027⟩,⟨Z1735,Z5436,Z1735,Z1735⟩,⟨Z2522,(R Z6982 u98 98),Z2522,Z2522⟩⟩,⟨⟨(R u65 Z452 65),Z3589,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1198,Z4997,Z1198,Z1198⟩,⟨(R u103 (R u99 Z2008 99) 103),Z5720,(R u103 (R u99 Z2008 99) 103),(R u103 (R u99 Z2008 99) 103)⟩,⟨Z2770,(R Z7354 u98 98),Z2770,Z2770⟩⟩,⟨⟨(R u16 Z570 16),Z3818,(R u16 Z570 16),(R u16 Z570 16)⟩,⟨Z1377,Z5126,Z1377,Z1377⟩,⟨Z2218,Z6106,Z2218,Z2218⟩,⟨Z2885,Z7611,Z2885,Z2885⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u124 Z3104 124),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u113 (R u65 Z866 65) 113),(R Z4266 u20 20),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u93 Z1534 93),(R Z5313 u20 20),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u45 Z2385 45),Z6771,(R u45 Z2385 45),(R u45 Z2385 45)⟩⟩,⟨⟨Z291,Z3417,Z291,Z291⟩,⟨(R u93 Z1076 93),Z4907,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1831,Z5510,Z1831,Z1831⟩,⟨(R u49 Z2576 49),Z7114,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z498,Z3641,Z498,Z498⟩,⟨Z1229,Z5042,Z1229,Z1229⟩,⟨(R u8 Z2048 8),Z5785,(R u8 Z2048 8),(R u8 Z2048 8)⟩,⟨(R Z2810 u39 39),Z7384,(R Z2810 u39 39),(R Z2810 u39 39)⟩⟩,⟨⟨Z593,Z3854,Z593,Z593⟩,⟨Z1408,Z5160,Z1408,Z1408⟩,⟨Z2251,Z6214,Z2251,Z2251⟩,⟨(R (R Z2967 u60 60) u62 62),(R Z7648 u98 98),(R (R Z2967 u60 60) u62 62),(R (R Z2967 u60 60) u62 62)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z3258 u125 125),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z933,Z4451,Z933,Z933⟩,⟨(R u93 Z1582 93),(R Z5352 u20 20),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u16 Z2451 16),Z6833,(R u16 Z2451 16),(R u16 Z2451 16)⟩⟩,⟨⟨Z343,Z3491,Z343,Z343⟩,⟨Z1131,Z4927,Z1131,Z1131⟩,⟨Z1862,Z5593,Z1862,Z1862⟩,⟨(R Z2649 u60 60),Z7227,(R Z2649 u60 60),(R Z2649 u60 60)⟩⟩,⟨⟨Z530,Z3718,Z530,Z530⟩,⟨(R u29 Z1261 29),(R Z5073 u20 20),(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨(R u109 Z2116 109),Z5974,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R u103 Z2833 103),Z7509,(R u103 Z2833 103),(R u103 Z2833 103)⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4055,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u124 Z1443 124),(R Z5203 u20 20),(R u124 Z1443 124),(R u124 Z1443 124)⟩,⟨(R u124 Z2282 124),Z6430,(R u124 Z2282 124),(R u124 Z2282 124)⟩,⟨(R u126 Z2989 126),(R Z7691 u98 98),(R u126 Z2989 126),(R u126 Z2989 126)⟩⟩⟩,⟨⟨⟨(R u8 Z159 8),(R u124 Z3297 124),(R u8 Z159 8),(R u8 Z159 8)⟩,⟨Z980,Z4534,Z980,Z980⟩,⟨Z1647,(R Z5378 u20 20),Z1647,Z1647⟩,⟨(R u49 Z2491 49),Z6862,(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨(R u8 Z365 8),Z3538,(R u8 Z365 8),(R u8 Z365 8)⟩,⟨Z1167,Z4955,Z1167,Z1167⟩,⟨Z1946,Z5658,Z1946,Z1946⟩,⟨Z2681,Z7318,Z2681,Z2681⟩⟩,⟨⟨Z550,Z3758,Z550,Z550⟩,⟨Z1343,Z5098,Z1343,Z1343⟩,⟨Z2178,Z6046,Z2178,Z2178⟩,⟨Z2858,Z7547,Z2858,Z2858⟩⟩,⟨⟨(R Z721 u80 80),Z4123,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u124 Z1459 124),Z5241,(R u124 Z1459 124),(R u124 Z1459 124)⟩,⟨(R u45 Z2310 45),Z6502,(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨(R u124 Z3033 124),(R Z7742 u98 98),(R u124 Z3033 124),(R u124 Z3033 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R u124 Z3091 124),Z7806,(R u65 Z20 65)⟩,⟨(R u16 (R u8 Z788 8) 16),Z4214,(R u16 (R u8 Z788 8) 16),(R u16 (R u8 Z788 8) 16)⟩,⟨(R u29 Z1502 29),Z5276,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 Z2356 109),Z6678,(R u109 Z2356 109),(R u109 Z2356 109)⟩⟩,⟨⟨(R u65 Z227 65),Z3328,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1033,Z4675,Z1033,Z1033⟩,⟨(R u103 (R u99 Z1797 99) 103),Z5459,(R u103 (R u99 Z1797 99) 103),(R u103 (R u99 Z1797 99) 103)⟩,⟨(R u49 Z2526 49),(R Z6994 u98 98),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z472,Z3596,Z472,Z472⟩,⟨Z1203,Z5003,Z1203,Z1203⟩,⟨(R u103 (R u99 Z2015 99) 103),Z5733,(R u103 (R u99 Z2015 99) 103),(R u103 (R u99 Z2015 99) 103)⟩,⟨(R u126 Z2774 126),(R Z7358 u98 98),(R u126 Z2774 126),(R u126 Z2774 126)⟩⟩,⟨⟨Z574,Z3825,Z574,Z574⟩,⟨Z1386,Z5134,Z1386,Z1386⟩,⟨(R u99 Z2223 99),(R Z6130 u98 98),(R u99 Z2223 99),(R u99 Z2223 99)⟩,⟨Z2890,Z7624,Z2890,Z2890⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u126 Z3201 126),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z905 u20 20),Z4334,(R Z905 u20 20),(R Z905 u20 20)⟩,⟨(R u29 Z1554 29),(R Z5322 u20 20),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u45 Z2398 45),Z6799,(R u45 Z2398 45),(R u45 Z2398 45)⟩⟩,⟨⟨(R Z295 u72 72),Z3427,(R Z295 u72 72),(R Z295 u72 72)⟩,⟨Z1091,Z4911,Z1091,Z1091⟩,⟨Z1835,Z5536,Z1835,Z1835⟩,⟨(R u49 Z2588 49),Z7150,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z502,Z3671,Z502,Z502⟩,⟨Z1236,(R Z5057 u20 20),Z1236,Z1236⟩,⟨(R u103 Z2057 103),Z5807,(R u103 Z2057 103),(R u103 Z2057 103)⟩,⟨Z2817,Z7391,Z2817,Z2817⟩⟩,⟨⟨Z600,Z3861,Z600,Z600⟩,⟨Z1412,Z5177,Z1412,Z1412⟩,⟨Z2260,Z6274,Z2260,Z2260⟩,⟨(R (R Z2972 u60 60) u62 62),Z7666,(R (R Z2972 u60 60) u62 62),(R (R Z2972 u60 60) u62 62)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z3263 u125 125),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R Z957 u20 20),Z4475,(R Z957 u20 20),(R Z957 u20 20)⟩,⟨(R u93 Z1592 93),(R Z5357 u20 20),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u16 Z2455 16),(R Z6840 u98 98),(R u16 Z2455 16),(R u16 Z2455 16)⟩⟩,⟨⟨(R Z347 u72 72),Z3498,(R Z347 u72 72),(R Z347 u72 72)⟩,⟨Z1140,Z4932,Z1140,Z1140⟩,⟨(R u109 (R u103 Z1899 103) 109),Z5603,(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨(R (R Z2653 u20 20) u60 60),(R Z7238 u98 98),(R (R Z2653 u20 20) u60 60),(R (R Z2653 u20 20) u60 60)⟩⟩,⟨⟨Z534,Z3724,Z534,Z534⟩,⟨(R u93 Z1292 93),(R Z5078 u20 20),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2136,(R Z5989 u98 98),Z2136,Z2136⟩,⟨Z2842,(R Z7523 u98 98),Z2842,Z2842⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4079,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨Z1447,Z5212,Z1447,Z1447⟩,⟨Z2286,(R Z6454 u98 98),Z2286,Z2286⟩,⟨Z3018,Z7705,Z3018,Z3018⟩⟩⟩,⟨⟨⟨Z181,(R u126 (R u124 Z3301 124) 126),Z181,Z181⟩,⟨Z985,Z4550,Z985,Z985⟩,⟨(R Z1655 u80 80),(R Z5399 u20 20),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u49 Z2503 49),Z6868,(R u49 Z2503 49),(R u49 Z2503 49)⟩⟩,⟨⟨(R u8 Z369 8),Z3563,(R u8 Z369 8),(R u8 Z369 8)⟩,⟨Z1175,Z4966,Z1175,Z1175⟩,⟨Z1950,Z5668,Z1950,Z1950⟩,⟨(R u113 Z2714 113),Z7326,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z557,Z3762,Z557,Z557⟩,⟨Z1354,Z5104,Z1354,Z1354⟩,⟨(R Z2186 u98 98),Z6058,(R Z2186 u98 98),(R Z2186 u98 98)⟩,⟨Z2864,Z7560,Z2864,Z2864⟩⟩,⟨⟨Z750,Z4146,Z750,Z750⟩,⟨(R u29 Z1474 29),Z5247,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u109 Z2315 109),Z6529,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3038,(R Z7747 u98 98),Z3038,Z3038⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u124 Z3095 124),Z7824,(R u65 Z25 65)⟩,⟨(R u16 (R u8 Z792 8) 16),Z4231,(R u16 (R u8 Z792 8) 16),(R u16 (R u8 Z792 8) 16)⟩,⟨(R u29 Z1508 29),Z5294,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u109 Z2360 109),Z6746,(R u109 Z2360 109),(R u109 Z2360 109)⟩⟩,⟨⟨(R u8 Z250 8),Z3352,(R u8 Z250 8),(R u8 Z250 8)⟩,⟨Z1037,Z4695,Z1037,Z1037⟩,⟨(R u103 (R u99 Z1808 99) 103),Z5469,(R u103 (R u99 Z1808 99) 103),(R u103 (R u99 Z1808 99) 103)⟩,⟨(R u49 Z2531 49),Z7027,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z483,Z3617,Z483,Z483⟩,⟨Z1210,Z5008,Z1210,Z1210⟩,⟨(R u103 Z2027 103),Z5742,(R u103 Z2027 103),(R u103 Z2027 103)⟩,⟨(R u126 Z2778 126),Z7371,(R u126 Z2778 126),(R u126 Z2778 126)⟩⟩,⟨⟨(R u16 Z578 16),Z3830,(R u16 Z578 16),(R u16 Z578 16)⟩,⟨Z1394,Z5142,Z1394,Z1394⟩,⟨(R u99 Z2235 99),Z6150,(R u99 Z2235 99),(R u99 Z2235 99)⟩,⟨(R u113 Z2921 113),Z7635,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u126 (R Z3208 u125 125) 126),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z921,Z4378,Z921,Z921⟩,⟨(R u29 Z1564 29),(R Z5330 u20 20),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u109 Z2412 109),Z6818,(R u109 Z2412 109),(R u109 Z2412 109)⟩⟩,⟨⟨(R Z299 u72 72),Z3452,(R Z299 u72 72),(R Z299 u72 72)⟩,⟨Z1108,Z4916,Z1108,Z1108⟩,⟨(R Z1839 u35 35),Z5546,(R Z1839 u35 35),(R Z1839 u35 35)⟩,⟨(R u113 Z2605 113),Z7180,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z508,Z3677,Z508,Z508⟩,⟨Z1245,Z5061,Z1245,Z1245⟩,⟨(R u103 Z2062 103),Z5853,(R u103 Z2062 103),(R u103 Z2062 103)⟩,⟨(R u103 Z2821 103),Z7397,(R u103 Z2821 103),(R u103 Z2821 103)⟩⟩,⟨⟨Z607,Z3880,Z607,Z607⟩,⟨Z1419,Z5189,Z1419,Z1419⟩,⟨(R Z2268 u60 60),Z6369,(R Z2268 u60 60),(R Z2268 u60 60)⟩,⟨(R u126 Z2978 126),Z7670,(R u126 Z2978 126),(R u126 Z2978 126)⟩⟩⟩,⟨⟨⟨(R u99 (R u65 Z118 65) 99),Z3274,(R u99 (R u65 Z118 65) 99),(R u99 (R u65 Z118 65) 99)⟩,⟨Z962,Z4514,Z962,Z962⟩,⟨Z1604,(R Z5364 u20 20),Z1604,Z1604⟩,⟨Z2478,(R Z6845 u98 98),Z2478,Z2478⟩⟩,⟨⟨(R u8 Z357 8),Z3505,(R u8 Z357 8),(R u8 Z357 8)⟩,⟨Z1145,(R Z4941 u20 20),Z1145,Z1145⟩,⟨Z1924,Z5613,Z1924,Z1924⟩,⟨(R u124 Z2665 124),(R Z7250 u98 98),(R u124 Z2665 124),(R u124 Z2665 124)⟩⟩,⟨⟨Z541,Z3732,Z541,Z541⟩,⟨Z1309,Z5088,Z1309,Z1309⟩,⟨Z2157,Z6006,Z2157,Z2157⟩,⟨Z2847,Z7539,Z2847,Z2847⟩⟩,⟨⟨(R u16 Z683 16),Z4095,(R u16 Z683 16),(R u16 Z683 16)⟩,⟨Z1451,Z5222,Z1451,Z1451⟩,⟨(R u45 Z2297 45),Z6474,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R Z3023 u60 60),Z7711,(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩⟩,⟨⟨⟨(R Z188 u72 72),(R u126 Z3305 126),(R Z188 u72 72),(R Z188 u72 72)⟩,⟨Z1018,Z4595,Z1018,Z1018⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5411 u20 20),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2510 113),Z6875,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨(R u8 Z376 8),Z3572,(R u8 Z376 8),(R u8 Z376 8)⟩,⟨Z1181,Z4975,Z1181,Z1181⟩,⟨(R Z1972 u98 98),Z5693,(R Z1972 u98 98),(R Z1972 u98 98)⟩,⟨Z2734,Z7338,Z2734,Z2734⟩⟩,⟨⟨Z562,Z3793,Z562,Z562⟩,⟨Z1358,Z5111,Z1358,Z1358⟩,⟨Z2193,Z6074,Z2193,Z2193⟩,⟨Z2868,Z7573,Z2868,Z2868⟩⟩,⟨⟨(R Z774 u80 80),Z4163,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u93 Z1484 93),Z5258,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2321 109),(R Z6539 u98 98),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R u124 Z3079 124),(R Z7751 u98 98),(R u124 Z3079 124),(R u124 Z3079 124)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R u124 Z3084 124),(R Z7762 u98 98),(R u1 Z5 1)⟩,⟨(R u16 Z781 16),Z4187,(R u16 Z781 16),(R u16 Z781 16)⟩,⟨(R u93 Z1490 93),Z5264,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨Z2329,(R Z6565 u98 98),Z2329,Z2329⟩⟩,⟨⟨(R Z193 u72 72),Z3310,(R Z193 u72 72),(R Z193 u72 72)⟩,⟨Z1023,Z4619,Z1023,Z1023⟩,⟨Z1730,Z5427,Z1730,Z1730⟩,⟨(R u113 Z2517 113),Z6971,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R u65 Z441 65),Z3582,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1195,Z4987,Z1195,Z1195⟩,⟨(R u103 (R u99 Z2004 99) 103),Z5716,(R u103 (R u99 Z2004 99) 103),(R u103 (R u99 Z2004 99) 103)⟩,⟨Z2764,Z7347,Z2764,Z2764⟩⟩,⟨⟨Z567,Z3800,Z567,Z567⟩,⟨Z1370,Z5121,Z1370,Z1370⟩,⟨Z2212,Z6090,Z2212,Z2212⟩,⟨Z2881,(R Z7593 u98 98),Z2881,Z2881⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u97 97),(R u124 Z3101 124),Z7847,(R (R u65 Z34 65) u97 97)⟩,⟨(R u16 (R u8 Z797 8) 16),Z4250,(R u16 (R u8 Z797 8) 16),(R u16 (R u8 Z797 8) 16)⟩,⟨(R u93 Z1531 93),Z5303,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u126 (R u109 Z2365 109) 126),Z6758,(R u126 (R u109 Z2365 109) 126),(R u126 (R u109 Z2365 109) 126)⟩⟩,⟨⟨Z281,Z3386,Z281,Z281⟩,⟨Z1042,Z4904,Z1042,Z1042⟩,⟨Z1818,Z5499,Z1818,Z1818⟩,⟨(R u113 Z2553 113),Z7107,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z492,Z3635,Z492,Z492⟩,⟨(R u8 Z1221 8),Z5020,(R u8 Z1221 8),(R u8 Z1221 8)⟩,⟨Z2044,Z5757,Z2044,Z2044⟩,⟨Z2796,Z7378,Z2796,Z2796⟩⟩,⟨⟨(R u16 Z583 16),Z3850,(R u16 Z583 16),(R u16 Z583 16)⟩,⟨Z1404,Z5152,Z1404,Z1404⟩,⟨Z2246,(R Z6194 u98 98),Z2246,Z2246⟩,⟨(R u113 Z2939 113),Z7641,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩⟩,⟨⟨⟨(R Z87 u98 98),Z3235,(R Z87 u98 98),(R Z87 u98 98)⟩,⟨Z926,Z4427,Z926,Z926⟩,⟨(R u29 Z1569 29),(R Z5347 u20 20),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u109 (R u103 Z2423 103) 109),Z6828,(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩⟩,⟨⟨Z340,Z3465,Z340,Z340⟩,⟨Z1124,Z4924,Z1124,Z1124⟩,⟨(R u99 Z1852 99),Z5580,(R u99 Z1852 99),(R u99 Z1852 99)⟩,⟨(R u113 Z2616 113),Z7187,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z518,Z3712,Z518,Z518⟩,⟨(R Z1253 u72 72),Z5068,(R Z1253 u72 72),(R Z1253 u72 72)⟩,⟨(R u45 Z2084 45),Z5958,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u103 Z2830 103),Z7504,(R u103 Z2830 103),(R u103 Z2830 103)⟩⟩,⟨⟨Z615,Z3885,Z615,Z615⟩,⟨Z1440,(R Z5198 u20 20),Z1440,Z1440⟩,⟨(R u124 Z2278 124),Z6386,(R u124 Z2278 124),(R u124 Z2278 124)⟩,⟨(R u124 Z2986 124),Z7686,(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩⟩,⟨⟨⟨(R u99 (R u65 Z129 65) 99),(R u126 Z3294 126),(R u99 (R u65 Z129 65) 99),(R u99 (R u65 Z129 65) 99)⟩,⟨Z971,Z4527,Z971,Z971⟩,⟨(R u16 Z1626 16),(R Z5373 u20 20),(R u16 Z1626 16),(R u16 Z1626 16)⟩,⟨(R Z2486 u80 80),Z6859,(R Z2486 u80 80),(R Z2486 u80 80)⟩⟩,⟨⟨(R u16 (R u8 Z362 8) 16),Z3531,(R u16 (R u8 Z362 8) 16),(R u16 (R u8 Z362 8) 16)⟩,⟨Z1155,(R Z4948 u20 20),Z1155,Z1155⟩,⟨Z1940,Z5646,Z1940,Z1940⟩,⟨(R u124 Z2672 124),Z7309,(R u124 Z2672 124),(R u124 Z2672 124)⟩⟩,⟨⟨Z546,Z3739,Z546,Z546⟩,⟨Z1327,Z5095,Z1327,Z1327⟩,⟨Z2166,Z6026,Z2166,Z2166⟩,⟨Z2854,Z7544,Z2854,Z2854⟩⟩,⟨⟨(R Z718 u80 80),Z4117,(R Z718 u80 80),(R Z718 u80 80)⟩,⟨Z1456,Z5230,Z1456,Z1456⟩,⟨(R u45 Z2305 45),Z6490,(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨(R u124 Z3030 124),Z7726,(R u124 Z3030 124),(R u124 Z3030 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R u124 Z3088 124),Z7800,(R u1 Z15 1)⟩,⟨(R u16 (R u8 Z785 8) 16),Z4207,(R u16 (R u8 Z785 8) 16),(R u16 (R u8 Z785 8) 16)⟩,⟨(R u93 Z1496 93),Z5271,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u45 Z2334 45),Z6634,(R u45 Z2334 45),(R u45 Z2334 45)⟩⟩,⟨⟨(R u1 Z207 1),Z3324,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨Z1028,Z4659,Z1028,Z1028⟩,⟨Z1736,Z5438,Z1736,Z1736⟩,⟨(R u49 Z2523 49),Z6984,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z455,Z3591,Z455,Z455⟩,⟨Z1199,Z4998,Z1199,Z1199⟩,⟨(R u103 (R u99 Z2009 99) 103),Z5721,(R u103 (R u99 Z2009 99) 103),(R u103 (R u99 Z2009 99) 103)⟩,⟨(R u126 Z2771 126),(R Z7355 u98 98),(R u126 Z2771 126),(R u126 Z2771 126)⟩⟩,⟨⟨(R u16 Z571 16),Z3821,(R u16 Z571 16),(R u16 Z571 16)⟩,⟨Z1380,Z5127,Z1380,Z1380⟩,⟨Z2219,Z6114,Z2219,Z2219⟩,⟨Z2887,Z7613,Z2887,Z2887⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u45 (R u29 Z3121 29) 45),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u113 (R u65 Z872 65) 113),(R Z4270 u20 20),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u126 (R u93 Z1535 93) 126),(R Z5316 u20 20),(R u126 (R u93 Z1535 93) 126),(R u126 (R u93 Z1535 93) 126)⟩,⟨(R u45 Z2386 45),Z6773,(R u45 Z2386 45),(R u45 Z2386 45)⟩⟩,⟨⟨Z292,Z3420,Z292,Z292⟩,⟨(R u93 Z1077 93),Z4908,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1832,Z5514,Z1832,Z1832⟩,⟨(R u49 Z2577 49),Z7116,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨Z499,Z3652,Z499,Z499⟩,⟨Z1231,Z5047,Z1231,Z1231⟩,⟨(R u8 Z2049 8),Z5798,(R u8 Z2049 8),(R u8 Z2049 8)⟩,⟨(R Z2812 u39 39),Z7386,(R Z2812 u39 39),(R Z2812 u39 39)⟩⟩,⟨⟨Z594,Z3855,Z594,Z594⟩,⟨Z1409,Z5161,Z1409,Z1409⟩,⟨Z2253,Z6218,Z2253,Z2253⟩,⟨(R (R Z2968 u60 60) u62 62),(R Z7651 u98 98),(R (R Z2968 u60 60) u62 62),(R (R Z2968 u60 60) u62 62)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z3259 u125 125),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z934,Z4467,Z934,Z934⟩,⟨(R u93 Z1583 93),(R Z5353 u20 20),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨Z2452,Z6834,Z2452,Z2452⟩⟩,⟨⟨(R u103 Z344 103),Z3493,(R u103 Z344 103),(R u103 Z344 103)⟩,⟨Z1135,Z4928,Z1135,Z1135⟩,⟨(R Z1870 u98 98),Z5599,(R Z1870 u98 98),(R Z1870 u98 98)⟩,⟨(R (R Z2650 u20 20) u60 60),Z7230,(R (R Z2650 u20 20) u60 60),(R (R Z2650 u20 20) u60 60)⟩⟩,⟨⟨Z531,Z3719,Z531,Z531⟩,⟨(R u93 Z1281 93),(R Z5075 u20 20),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u109 Z2121 109),Z5978,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2835,Z7511,Z2835,Z2835⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4067,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨Z1444,(R Z5207 u20 20),Z1444,Z1444⟩,⟨Z2283,Z6434,Z2283,Z2283⟩,⟨(R u126 Z2990 126),(R Z7692 u98 98),(R u126 Z2990 126),(R u126 Z2990 126)⟩⟩⟩,⟨⟨⟨(R Z165 u20 20),Z3298,(R Z165 u20 20),(R Z165 u20 20)⟩,⟨Z981,Z4535,Z981,Z981⟩,⟨Z1650,(R Z5385 u20 20),Z1650,Z1650⟩,⟨(R u49 Z2492 49),Z6863,(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨(R u8 Z366 8),Z3540,(R u8 Z366 8),(R u8 Z366 8)⟩,⟨Z1169,Z4956,Z1169,Z1169⟩,⟨Z1947,Z5659,Z1947,Z1947⟩,⟨(R u49 Z2682 49),Z7319,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z551,Z3759,Z551,Z551⟩,⟨Z1347,Z5101,Z1347,Z1347⟩,⟨(R Z2183 u98 98),Z6050,(R Z2183 u98 98),(R Z2183 u98 98)⟩,⟨Z2859,Z7548,Z2859,Z2859⟩⟩,⟨⟨Z722,Z4131,Z722,Z722⟩,⟨Z1460,Z5242,Z1460,Z1460⟩,⟨(R u45 Z2312 45),Z6505,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R u124 Z3034 124),(R Z7744 u98 98),(R u124 Z3034 124),(R u124 Z3034 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u124 Z3092 124),Z7807,(R u65 Z21 65)⟩,⟨(R u16 Z789 16),Z4215,(R u16 Z789 16),(R u16 Z789 16)⟩,⟨(R u29 Z1503 29),Z5280,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u109 Z2357 109),Z6682,(R u109 Z2357 109),(R u109 Z2357 109)⟩⟩,⟨⟨(R u65 Z232 65),Z3333,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1034,Z4679,Z1034,Z1034⟩,⟨(R u103 (R u99 Z1798 99) 103),Z5460,(R u103 (R u99 Z1798 99) 103),(R u103 (R u99 Z1798 99) 103)⟩,⟨(R u49 Z2528 49),(R Z6999 u98 98),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z475,Z3613,Z475,Z475⟩,⟨(R u8 Z1204 8),Z5005,(R u8 Z1204 8),(R u8 Z1204 8)⟩,⟨(R u103 (R u99 Z2016 99) 103),Z5737,(R u103 (R u99 Z2016 99) 103),(R u103 (R u99 Z2016 99) 103)⟩,⟨(R u126 Z2775 126),(R Z7360 u98 98),(R u126 Z2775 126),(R u126 Z2775 126)⟩⟩,⟨⟨Z575,Z3826,Z575,Z575⟩,⟨Z1389,Z5138,Z1389,Z1389⟩,⟨(R u99 Z2224 99),Z6138,(R u99 Z2224 99),(R u99 Z2224 99)⟩,⟨Z2891,Z7626,Z2891,Z2891⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u126 (R Z3205 u125 125) 126),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z906 u20 20),Z4350,(R Z906 u20 20),(R Z906 u20 20)⟩,⟨(R u29 Z1555 29),(R Z5323 u20 20),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u109 Z2409 109),Z6801,(R u109 Z2409 109),(R u109 Z2409 109)⟩⟩,⟨⟨(R Z296 u72 72),Z3428,(R Z296 u72 72),(R Z296 u72 72)⟩,⟨Z1095,Z4912,Z1095,Z1095⟩,⟨Z1836,Z5537,Z1836,Z1836⟩,⟨(R u49 Z2590 49),Z7163,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z503,Z3672,Z503,Z503⟩,⟨Z1238,Z5058,Z1238,Z1238⟩,⟨(R u103 Z2058 103),Z5813,(R u103 Z2058 103),(R u103 Z2058 103)⟩,⟨Z2818,Z7393,Z2818,Z2818⟩⟩,⟨⟨Z601,Z3866,Z601,Z601⟩,⟨Z1413,Z5178,Z1413,Z1413⟩,⟨(R Z2265 u60 60),Z6354,(R Z2265 u60 60),(R Z2265 u60 60)⟩,⟨(R u126 (R u124 Z2973 124) 126),Z7667,(R u126 (R u124 Z2973 124) 126),(R u126 (R u124 Z2973 124) 126)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3264,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R Z958 u20 20),Z4494,(R Z958 u20 20),(R Z958 u20 20)⟩,⟨(R u93 Z1593 93),(R Z5358 u20 20),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨Z2456,(R Z6841 u98 98),Z2456,Z2456⟩⟩,⟨⟨(R u8 Z354 8),Z3500,(R u8 Z354 8),(R u8 Z354 8)⟩,⟨Z1142,Z4933,Z1142,Z1142⟩,⟨(R u109 Z1906 109),Z5604,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R (R Z2654 u20 20) u60 60),Z7240,(R (R Z2654 u20 20) u60 60),(R (R Z2654 u20 20) u60 60)⟩⟩,⟨⟨Z536,Z3726,Z536,Z536⟩,⟨(R u93 Z1293 93),(R Z5079 u20 20),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2150,(R Z5990 u98 98),Z2150,Z2150⟩,⟨Z2844,(R Z7526 u98 98),Z2844,Z2844⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4083,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u124 Z1448 124),Z5215,(R u124 Z1448 124),(R u124 Z1448 124)⟩,⟨(R u124 Z2287 124),Z6462,(R u124 Z2287 124),(R u124 Z2287 124)⟩,⟨(R Z3020 u60 60),Z7706,(R Z3020 u60 60),(R Z3020 u60 60)⟩⟩⟩,⟨⟨⟨Z182,(R u126 (R u124 Z3302 124) 126),Z182,Z182⟩,⟨Z986,Z4551,Z986,Z986⟩,⟨(R Z1656 u80 80),(R Z5403 u20 20),(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨(R u49 Z2505 49),Z6871,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨(R u16 (R u8 Z370 8) 16),Z3564,(R u16 (R u8 Z370 8) 16),(R u16 (R u8 Z370 8) 16)⟩,⟨Z1177,Z4968,Z1177,Z1177⟩,⟨Z1960,Z5676,Z1960,Z1960⟩,⟨(R u113 Z2719 113),(R Z7333 u98 98),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z559,Z3763,Z559,Z559⟩,⟨Z1355,Z5106,Z1355,Z1355⟩,⟨(R Z2187 u98 98),(R Z6062 u98 98),(R Z2187 u98 98),(R Z2187 u98 98)⟩,⟨Z2865,Z7563,Z2865,Z2865⟩⟩,⟨⟨(R Z771 u80 80),Z4147,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u29 Z1475 29),Z5248,(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u109 Z2317 109),Z6531,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3042,(R Z7748 u98 98),Z3042,Z3042⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u124 Z3096 124),Z7826,(R u65 Z26 65)⟩,⟨(R u16 Z793 16),Z4234,(R u16 Z793 16),(R u16 Z793 16)⟩,⟨(R u93 Z1527 93),Z5297,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u126 (R u109 Z2361 109) 126),Z6748,(R u126 (R u109 Z2361 109) 126),(R u126 (R u109 Z2361 109) 126)⟩⟩,⟨⟨(R u8 Z261 8),Z3357,(R u8 Z261 8),(R u8 Z261 8)⟩,⟨Z1038,Z4706,Z1038,Z1038⟩,⟨(R u103 (R u99 Z1809 99) 103),Z5474,(R u103 (R u99 Z1809 99) 103),(R u103 (R u99 Z1809 99) 103)⟩,⟨(R u49 Z2532 49),Z7051,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z486,Z3619,Z486,Z486⟩,⟨(R u8 Z1211 8),Z5011,(R u8 Z1211 8),(R u8 Z1211 8)⟩,⟨Z2030,Z5743,Z2030,Z2030⟩,⟨Z2779,Z7372,Z2779,Z2779⟩⟩,⟨⟨Z579,Z3842,Z579,Z579⟩,⟨Z1395,Z5143,Z1395,Z1395⟩,⟨Z2238,Z6154,Z2238,Z2238⟩,⟨(R u113 Z2927 113),Z7636,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R u126 (R Z3209 u125 125) 126),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z922,Z4379,Z922,Z922⟩,⟨(R u29 Z1565 29),(R Z5334 u20 20),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u109 (R u103 Z2419 103) 109),(R Z6819 u98 98),(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩⟩,⟨⟨Z300,Z3455,Z300,Z300⟩,⟨Z1111,Z4917,Z1111,Z1111⟩,⟨(R Z1840 u35 35),Z5547,(R Z1840 u35 35),(R Z1840 u35 35)⟩,⟨(R u113 Z2612 113),Z7181,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z509,Z3691,Z509,Z509⟩,⟨(R Z1248 u72 72),Z5062,(R Z1248 u72 72),(R Z1248 u72 72)⟩,⟨(R u103 Z2064 103),Z5856,(R u103 Z2064 103),(R u103 Z2064 103)⟩,⟨(R u103 Z2823 103),Z7493,(R u103 Z2823 103),(R u103 Z2823 103)⟩⟩,⟨⟨Z611,Z3881,Z611,Z611⟩,⟨Z1425,(R Z5193 u20 20),Z1425,Z1425⟩,⟨(R u124 Z2271 124),Z6370,(R u124 Z2271 124),(R u124 Z2271 124)⟩,⟨(R u126 Z2979 126),Z7671,(R u126 Z2979 126),(R u126 Z2979 126)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3284,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z967,Z4515,Z967,Z967⟩,⟨Z1606,(R Z5366 u20 20),Z1606,Z1606⟩,⟨Z2482,(R Z6846 u98 98),Z2482,Z2482⟩⟩,⟨⟨(R u16 (R u8 Z358 8) 16),Z3506,(R u16 (R u8 Z358 8) 16),(R u16 (R u8 Z358 8) 16)⟩,⟨Z1146,(R Z4942 u20 20),Z1146,Z1146⟩,⟨Z1930,Z5637,Z1930,Z1930⟩,⟨Z2667,(R Z7251 u98 98),Z2667,Z2667⟩⟩,⟨⟨Z542,Z3733,Z542,Z542⟩,⟨Z1315,Z5089,Z1315,Z1315⟩,⟨Z2158,Z6010,Z2158,Z2158⟩,⟨Z2849,Z7540,Z2849,Z2849⟩⟩,⟨⟨(R u16 Z684 16),Z4099,(R u16 Z684 16),(R u16 Z684 16)⟩,⟨(R u124 Z1452 124),Z5224,(R u124 Z1452 124),(R u124 Z1452 124)⟩,⟨(R u45 Z2299 45),Z6478,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R Z3024 u60 60),Z7713,(R Z3024 u60 60),(R Z3024 u60 60)⟩⟩⟩,⟨⟨⟨(R Z189 u72 72),(R u126 Z3306 126),(R Z189 u72 72),(R Z189 u72 72)⟩,⟨Z1019,Z4599,Z1019,Z1019⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5420,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2511 113),Z6878,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z406,Z3575,Z406,Z406⟩,⟨Z1184,Z4979,Z1184,Z1184⟩,⟨(R Z1973 u98 98),Z5698,(R Z1973 u98 98),(R Z1973 u98 98)⟩,⟨Z2750,Z7340,Z2750,Z2750⟩⟩,⟨⟨Z563,Z3794,Z563,Z563⟩,⟨Z1359,Z5114,Z1359,Z1359⟩,⟨Z2196,Z6078,Z2196,Z2196⟩,⟨Z2870,Z7574,Z2870,Z2870⟩⟩,⟨⟨Z776,Z4167,Z776,Z776⟩,⟨(R u93 Z1485 93),Z5259,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2322 109),(R Z6541 u98 98),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R u124 Z3080 124),(R Z7753 u98 98),(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R u124 Z3085 124),(R Z7763 u98 98),(R u1 Z9 1)⟩,⟨(R u16 (R u8 Z782 8) 16),Z4198,(R u16 (R u8 Z782 8) 16),(R u16 (R u8 Z782 8) 16)⟩,⟨(R u93 Z1491 93),Z5267,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u45 Z2330 45),Z6606,(R u45 Z2330 45),(R u45 Z2330 45)⟩⟩,⟨⟨Z194,Z3317,Z194,Z194⟩,⟨Z1024,Z4651,Z1024,Z1024⟩,⟨Z1733,Z5432,Z1733,Z1733⟩,⟨(R u113 Z2519 113),(R Z6972 u98 98),(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R u65 Z446 65),Z3585,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1196,Z4991,Z1196,Z1196⟩,⟨(R u103 Z2006 103),Z5718,(R u103 Z2006 103),(R u103 Z2006 103)⟩,⟨(R u126 Z2768 126),Z7348,(R u126 Z2768 126),(R u126 Z2768 126)⟩⟩,⟨⟨Z568,Z3813,Z568,Z568⟩,⟨Z1374,Z5122,Z1374,Z1374⟩,⟨(R Z2215 u35 35),Z6097,(R Z2215 u35 35),(R Z2215 u35 35)⟩,⟨Z2882,(R Z7596 u98 98),Z2882,Z2882⟩⟩⟩,⟨⟨⟨Z35,(R u124 Z3102 124),Z35,Z35⟩,⟨(R u49 (R u1 Z840 1) 49),Z4251,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u93 Z1532 93),Z5306,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨Z2382,Z6768,Z2382,Z2382⟩⟩,⟨⟨Z282,Z3395,Z282,Z282⟩,⟨(R u29 Z1044 29),(R Z4905 u20 20),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1829,Z5502,Z1829,Z1829⟩,⟨(R u113 Z2555 113),(R Z7108 u98 98),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z496,Z3637,Z496,Z496⟩,⟨(R Z1223 u20 20),Z5024,(R Z1223 u20 20),(R Z1223 u20 20)⟩,⟨(R u8 Z2045 8),Z5779,(R u8 Z2045 8),(R u8 Z2045 8)⟩,⟨Z2805,Z7379,Z2805,Z2805⟩⟩,⟨⟨(R u16 Z584 16),Z3852,(R u16 Z584 16),(R u16 Z584 16)⟩,⟨Z1406,Z5153,Z1406,Z1406⟩,⟨Z2247,Z6202,Z2247,Z2247⟩,⟨(R Z2942 u125 125),Z7642,(R Z2942 u125 125),(R Z2942 u125 125)⟩⟩⟩,⟨⟨⟨Z88,Z3237,Z88,Z88⟩,⟨Z931,Z4447,Z931,Z931⟩,⟨(R u93 Z1580 93),(R Z5348 u20 20),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u109 Z2424 109),(R Z6829 u98 98),(R u109 Z2424 109),(R u109 Z2424 109)⟩⟩,⟨⟨(R u103 Z341 103),Z3488,(R u103 Z341 103),(R u103 Z341 103)⟩,⟨Z1125,Z4925,Z1125,Z1125⟩,⟨(R u99 Z1853 99),Z5587,(R u99 Z1853 99),(R u99 Z1853 99)⟩,⟨(R u113 (R u99 Z2617 99) 113),Z7203,(R u113 (R u99 Z2617 99) 113),(R u113 (R u99 Z2617 99) 113)⟩⟩,⟨⟨Z519,Z3713,Z519,Z519⟩,⟨(R u29 Z1255 29),Z5069,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u109 Z2110 109),Z5962,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2831,Z7505,Z2831,Z2831⟩⟩,⟨⟨(R Z616 u80 80),Z3886,(R Z616 u80 80),(R Z616 u80 80)⟩,⟨Z1441,(R Z5201 u20 20),Z1441,Z1441⟩,⟨(R u124 Z2280 124),Z6402,(R u124 Z2280 124),(R u124 Z2280 124)⟩,⟨(R u124 Z2987 124),(R Z7689 u98 98),(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩⟩,⟨⟨⟨(R u99 (R u65 Z130 65) 99),(R u124 Z3295 124),(R u99 (R u65 Z130 65) 99),(R u99 (R u65 Z130 65) 99)⟩,⟨Z972,Z4531,Z972,Z972⟩,⟨Z1628,(R Z5375 u20 20),Z1628,Z1628⟩,⟨(R Z2487 u80 80),Z6860,(R Z2487 u80 80),(R Z2487 u80 80)⟩⟩,⟨⟨(R u8 Z363 8),Z3533,(R u8 Z363 8),(R u8 Z363 8)⟩,⟨Z1158,(R Z4951 u20 20),Z1158,Z1158⟩,⟨Z1943,Z5649,Z1943,Z1943⟩,⟨(R u124 Z2674 124),Z7312,(R u124 Z2674 124),(R u124 Z2674 124)⟩⟩,⟨⟨Z547,Z3741,Z547,Z547⟩,⟨Z1330,Z5096,Z1330,Z1330⟩,⟨Z2172,Z6030,Z2172,Z2172⟩,⟨Z2855,Z7545,Z2855,Z2855⟩⟩,⟨⟨(R Z719 u80 80),Z4119,(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u124 Z1457 124),Z5236,(R u124 Z1457 124),(R u124 Z1457 124)⟩,⟨(R u45 Z2306 45),Z6491,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R u124 Z3031 124),Z7729,(R u124 Z3031 124),(R u124 Z3031 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R u124 Z3089 124),Z7801,(R u1 Z18 1)⟩,⟨(R u16 (R u8 Z786 8) 16),Z4210,(R u16 (R u8 Z786 8) 16),(R u16 (R u8 Z786 8) 16)⟩,⟨(R (R u93 Z1499 93) u125 125),Z5272,(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨(R u45 Z2336 45),Z6654,(R u45 Z2336 45),(R u45 Z2336 45)⟩⟩,⟨⟨(R u65 Z221 65),Z3325,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1031,Z4671,Z1031,Z1031⟩,⟨Z1737,Z5449,Z1737,Z1737⟩,⟨(R u49 Z2524 49),Z6991,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z459,Z3594,Z459,Z459⟩,⟨Z1200,Z5001,Z1200,Z1200⟩,⟨(R u103 (R u99 Z2010 99) 103),Z5724,(R u103 (R u99 Z2010 99) 103),(R u103 (R u99 Z2010 99) 103)⟩,⟨Z2772,(R Z7356 u98 98),Z2772,Z2772⟩⟩,⟨⟨(R u16 Z572 16),Z3822,(R u16 Z572 16),(R u16 Z572 16)⟩,⟨Z1382,Z5129,Z1382,Z1382⟩,⟨(R u99 Z2220 99),Z6118,(R u99 Z2220 99),(R u99 Z2220 99)⟩,⟨Z2888,Z7614,Z2888,Z2888⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R u126 Z3195 126),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u113 (R u65 Z875 65) 113),(R Z4291 u20 20),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u126 (R u93 Z1536 93) 126),(R Z5317 u20 20),(R u126 (R u93 Z1536 93) 126),(R u126 (R u93 Z1536 93) 126)⟩,⟨(R u45 Z2394 45),(R Z6796 u98 98),(R u45 Z2394 45),(R u45 Z2394 45)⟩⟩,⟨⟨Z293,Z3422,Z293,Z293⟩,⟨(R u93 Z1082 93),Z4909,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1833,Z5516,Z1833,Z1833⟩,⟨(R u49 Z2579 49),Z7117,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z500,Z3653,Z500,Z500⟩,⟨Z1232,Z5050,Z1232,Z1232⟩,⟨(R u8 Z2050 8),Z5802,(R u8 Z2050 8),(R u8 Z2050 8)⟩,⟨Z2815,Z7387,Z2815,Z2815⟩⟩,⟨⟨Z595,Z3856,Z595,Z595⟩,⟨Z1410,Z5164,Z1410,Z1410⟩,⟨Z2255,Z6238,Z2255,Z2255⟩,⟨(R (R Z2969 u60 60) u62 62),Z7660,(R (R Z2969 u60 60) u62 62),(R (R Z2969 u60 60) u62 62)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R Z3260 u125 125),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z936,Z4471,Z936,Z936⟩,⟨(R u93 Z1590 93),(R Z5354 u20 20),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u16 Z2453 16),Z6835,(R u16 Z2453 16),(R u16 Z2453 16)⟩⟩,⟨⟨(R u103 Z345 103),Z3495,(R u103 Z345 103),(R u103 Z345 103)⟩,⟨Z1136,Z4930,Z1136,Z1136⟩,⟨Z1871,Z5601,Z1871,Z1871⟩,⟨(R Z2651 u20 20),Z7235,(R Z2651 u20 20),(R Z2651 u20 20)⟩⟩,⟨⟨Z532,Z3721,Z532,Z532⟩,⟨(R u93 Z1286 93),(R Z5076 u20 20),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u109 Z2122 109),Z5982,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2840,Z7514,Z2840,Z2840⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z4071,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨Z1445,Z5208,Z1445,Z1445⟩,⟨(R u124 Z2284 124),Z6449,(R u124 Z2284 124),(R u124 Z2284 124)⟩,⟨(R u126 Z2991 126),(R Z7693 u98 98),(R u126 Z2991 126),(R u126 Z2991 126)⟩⟩⟩,⟨⟨⟨Z175,Z3299,Z175,Z175⟩,⟨Z982,Z4538,Z982,Z982⟩,⟨(R Z1653 u80 80),(R Z5386 u20 20),(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R u49 Z2496 49),Z6864,(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨(R u16 (R u8 Z367 8) 16),Z3542,(R u16 (R u8 Z367 8) 16),(R u16 (R u8 Z367 8) 16)⟩,⟨Z1170,Z4957,Z1170,Z1170⟩,⟨Z1948,Z5662,Z1948,Z1948⟩,⟨(R u113 Z2708 113),(R Z7322 u98 98),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z555,Z3760,Z555,Z555⟩,⟨Z1349,Z5102,Z1349,Z1349⟩,⟨(R Z2184 u98 98),Z6054,(R Z2184 u98 98),(R Z2184 u98 98)⟩,⟨Z2860,Z7551,Z2860,Z2860⟩⟩,⟨⟨Z724,Z4135,Z724,Z724⟩,⟨(R u29 Z1469 29),Z5243,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u109 Z2313 109),Z6509,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R u124 Z3035 124),(R Z7745 u98 98),(R u124 Z3035 124),(R u124 Z3035 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u124 Z3093 124),Z7809,(R u65 Z22 65)⟩,⟨(R u16 Z790 16),Z4219,(R u16 Z790 16),(R u16 Z790 16)⟩,⟨(R u29 Z1505 29),Z5281,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u126 (R u109 Z2358 109) 126),Z6720,(R u126 (R u109 Z2358 109) 126),(R u126 (R u109 Z2358 109) 126)⟩⟩,⟨⟨Z244,Z3335,Z244,Z244⟩,⟨Z1035,Z4691,Z1035,Z1035⟩,⟨(R u99 Z1799 99),Z5463,(R u99 Z1799 99),(R u99 Z1799 99)⟩,⟨(R u49 Z2529 49),(R Z7000 u98 98),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z478,Z3614,Z478,Z478⟩,⟨Z1205,Z5006,Z1205,Z1205⟩,⟨(R u103 (R u99 Z2021 99) 103),Z5738,(R u103 (R u99 Z2021 99) 103),(R u103 (R u99 Z2021 99) 103)⟩,⟨Z2776,(R Z7361 u98 98),Z2776,Z2776⟩⟩,⟨⟨(R u16 Z576 16),Z3827,(R u16 Z576 16),(R u16 Z576 16)⟩,⟨Z1390,Z5139,Z1390,Z1390⟩,⟨(R u99 Z2229 99),Z6142,(R u99 Z2229 99),(R u99 Z2229 99)⟩,⟨Z2892,Z7629,Z2892,Z2892⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u126 (R Z3206 u125 125) 126),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z907 u20 20),Z4351,(R Z907 u20 20),(R Z907 u20 20)⟩,⟨(R u29 Z1556 29),(R Z5327 u20 20),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u109 (R u103 Z2410 103) 109),Z6802,(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩⟩,⟨⟨(R Z297 u72 72),Z3430,(R Z297 u72 72),(R Z297 u72 72)⟩,⟨Z1101,Z4914,Z1101,Z1101⟩,⟨Z1837,Z5538,Z1837,Z1837⟩,⟨(R u113 Z2603 113),Z7177,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z504,Z3674,Z504,Z504⟩,⟨Z1240,Z5059,Z1240,Z1240⟩,⟨(R u103 Z2059 103),Z5838,(R u103 Z2059 103),(R u103 Z2059 103)⟩,⟨(R u103 Z2819 103),Z7394,(R u103 Z2819 103),(R u103 Z2819 103)⟩⟩,⟨⟨Z605,Z3868,Z605,Z605⟩,⟨Z1414,Z5183,Z1414,Z1414⟩,⟨(R Z2266 u60 60),Z6358,(R Z2266 u60 60),(R Z2266 u60 60)⟩,⟨(R u124 Z2975 124),Z7668,(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3272,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R Z959 u20 20),Z4495,(R Z959 u20 20),(R Z959 u20 20)⟩,⟨(R u93 Z1594 93),(R Z5362 u20 20),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨Z2466,(R Z6842 u98 98),Z2466,Z2466⟩⟩,⟨⟨(R u16 (R u8 Z355 8) 16),Z3501,(R u16 (R u8 Z355 8) 16),(R u16 (R u8 Z355 8) 16)⟩,⟨Z1143,Z4936,Z1143,Z1143⟩,⟨(R u109 (R u103 Z1911 103) 109),Z5607,(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨(R u124 Z2659 124),Z7247,(R u124 Z2659 124),(R u124 Z2659 124)⟩⟩,⟨⟨Z537,Z3729,Z537,Z537⟩,⟨Z1304,(R Z5083 u20 20),Z1304,Z1304⟩,⟨Z2151,Z5998,Z2151,Z2151⟩,⟨Z2845,(R Z7527 u98 98),Z2845,Z2845⟩⟩,⟨⟨Z671,Z4087,Z671,Z671⟩,⟨(R u124 Z1449 124),Z5217,(R u124 Z1449 124),(R u124 Z1449 124)⟩,⟨(R u124 Z2288 124),Z6466,(R u124 Z2288 124),(R u124 Z2288 124)⟩,⟨(R Z3021 u60 60),Z7707,(R Z3021 u60 60),(R Z3021 u60 60)⟩⟩⟩,⟨⟨⟨Z183,(R u126 (R u124 Z3303 124) 126),Z183,Z183⟩,⟨Z988,Z4570,Z988,Z988⟩,⟨(R Z1657 u80 80),(R Z5404 u20 20),(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨(R u113 Z2506 113),Z6872,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨(R u16 (R u8 Z371 8) 16),Z3566,(R u16 (R u8 Z371 8) 16),(R u16 (R u8 Z371 8) 16)⟩,⟨Z1179,Z4969,Z1179,Z1179⟩,⟨Z1966,Z5679,Z1966,Z1966⟩,⟨(R u113 Z2720 113),Z7335,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z560,Z3767,Z560,Z560⟩,⟨Z1356,Z5108,Z1356,Z1356⟩,⟨(R Z2188 u98 98),Z6070,(R Z2188 u98 98),(R Z2188 u98 98)⟩,⟨Z2866,Z7570,Z2866,Z2866⟩⟩,⟨⟨(R Z772 u80 80),Z4151,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u29 Z1477 29),Z5253,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 Z2318 109),(R Z6537 u98 98),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3043,(R Z7749 u98 98),Z3043,Z3043⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R u124 Z3097 124),Z7827,(R u65 Z28 65)⟩,⟨(R u16 (R u8 Z794 8) 16),Z4235,(R u16 (R u8 Z794 8) 16),(R u16 (R u8 Z794 8) 16)⟩,⟨(R u93 Z1528 93),Z5298,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u109 Z2362 109),Z6753,(R u109 Z2362 109),(R u109 Z2362 109)⟩⟩,⟨⟨(R u8 Z262 8),Z3359,(R u8 Z262 8),(R u8 Z262 8)⟩,⟨Z1039,Z4707,Z1039,Z1039⟩,⟨(R u103 (R u99 Z1810 99) 103),Z5476,(R u103 (R u99 Z1810 99) 103),(R u103 (R u99 Z1810 99) 103)⟩,⟨(R u113 Z2549 113),Z7056,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z488,Z3620,Z488,Z488⟩,⟨(R u8 Z1215 8),Z5015,(R u8 Z1215 8),(R u8 Z1215 8)⟩,⟨Z2041,Z5746,Z2041,Z2041⟩,⟨(R u126 Z2780 126),Z7373,(R u126 Z2780 126),(R u126 Z2780 126)⟩⟩,⟨⟨Z580,Z3847,Z580,Z580⟩,⟨Z1396,Z5144,Z1396,Z1396⟩,⟨Z2242,Z6170,Z2242,Z2242⟩,⟨(R u113 Z2928 113),Z7638,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3216,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z923,Z4402,Z923,Z923⟩,⟨(R u29 Z1566 29),(R Z5335 u20 20),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u109 Z2420 109),Z6821,(R u109 Z2420 109),(R u109 Z2420 109)⟩⟩,⟨⟨(R u8 Z308 8),Z3456,(R u8 Z308 8),(R u8 Z308 8)⟩,⟨Z1114,Z4920,Z1114,Z1114⟩,⟨(R u99 Z1849 99),Z5554,(R u99 Z1849 99),(R u99 Z1849 99)⟩,⟨(R u113 (R u99 Z2613 99) 113),Z7182,(R u113 (R u99 Z2613 99) 113),(R u113 (R u99 Z2613 99) 113)⟩⟩,⟨⟨Z510,Z3707,Z510,Z510⟩,⟨(R Z1250 u72 72),Z5063,(R Z1250 u72 72),(R Z1250 u72 72)⟩,⟨Z2070,Z5859,Z2070,Z2070⟩,⟨(R u103 Z2827 103),Z7496,(R u103 Z2827 103),(R u103 Z2827 103)⟩⟩,⟨⟨(R Z612 u80 80),Z3882,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R (R Z1437 u20 20) u60 60),(R Z5195 u20 20),(R (R Z1437 u20 20) u60 60),(R (R Z1437 u20 20) u60 60)⟩,⟨Z2272,Z6371,Z2272,Z2272⟩,⟨(R u126 (R u124 Z2983 124) 126),Z7672,(R u126 (R u124 Z2983 124) 126),(R u126 (R u124 Z2983 124) 126)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R u126 (R u124 Z3291 124) 126),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z968,Z4518,Z968,Z968⟩,⟨(R u16 Z1623 16),(R Z5368 u20 20),(R u16 Z1623 16),(R u16 Z1623 16)⟩,⟨(R Z2483 u80 80),(R Z6847 u98 98),(R Z2483 u80 80),(R Z2483 u80 80)⟩⟩,⟨⟨(R u8 Z359 8),Z3527,(R u8 Z359 8),(R u8 Z359 8)⟩,⟨Z1147,(R Z4945 u20 20),Z1147,Z1147⟩,⟨Z1931,Z5638,Z1931,Z1931⟩,⟨(R u124 Z2668 124),Z7266,(R u124 Z2668 124),(R u124 Z2668 124)⟩⟩,⟨⟨Z543,Z3735,Z543,Z543⟩,⟨Z1321,Z5090,Z1321,Z1321⟩,⟨Z2159,Z6014,Z2159,Z2159⟩,⟨Z2850,Z7541,Z2850,Z2850⟩⟩,⟨⟨Z696,Z4102,Z696,Z696⟩,⟨Z1453,Z5225,Z1453,Z1453⟩,⟨(R u45 Z2302 45),Z6482,(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨(R u124 Z3026 124),Z7714,(R u124 Z3026 124),(R u124 Z3026 124)⟩⟩⟩,⟨⟨⟨(R Z190 u72 72),(R u124 Z3307 124),(R Z190 u72 72),(R Z190 u72 72)⟩,⟨Z1020,Z4602,Z1020,Z1020⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5422,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2512 113),Z6882,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R u1 Z408 1),Z3578,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1186,Z4980,Z1186,Z1186⟩,⟨Z1974,Z5701,Z1974,Z1974⟩,⟨Z2757,Z7342,Z2757,Z2757⟩⟩,⟨⟨Z564,Z3795,Z564,Z564⟩,⟨Z1360,Z5115,Z1360,Z1360⟩,⟨Z2199,Z6081,Z2199,Z2199⟩,⟨Z2873,Z7577,Z2873,Z2873⟩⟩,⟨⟨(R u16 Z778 16),Z4170,(R u16 Z778 16),(R u16 Z778 16)⟩,⟨(R u93 Z1486 93),Z5261,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2324 109),(R Z6550 u98 98),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R u124 Z3081 124),(R Z7757 u98 98),(R u124 Z3081 124),(R u124 Z3081 124)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27727 ok27727)
