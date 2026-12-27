import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1_H4_R1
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
private def s29368 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 918828892922937388) (lf 57349) (lf 57349)) (node (lf 1071961176664260774) (lf 7527172387765978988572) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 2056403) (lf 17181138952) (lf 2056403) (lf 2056403)) (node (lf 9445881521099734106334) (lf 1153049057351761932) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 42334217805837) (lf 1117009268907638868) (lf 42334217805837) (lf 42334217805837)) (node (lf 11511308769138242404392) (lf 7379508369780556333096) (lf 11511308769138242404392) (lf 11511308769138242404392)) (node (lf 15906676933) (lf 90170355646486) (lf 15906676933) (lf 15906676933)) (node (lf 3227943) (lf 1044942872669356088) (lf 3227943) (lf 3227943))) (node (node (lf 1286173) (lf 1135001673762045996) (lf 1286173) (lf 1286173)) (node (lf 1613893) (lf 9150503889449974857772) (lf 1613893) (lf 1613893)) (node (lf 1067481769849749676) (lf 130852286480440) (lf 1067481769849749676) (lf 1067481769849749676)) (lf 3309941)) (node (node (lf 127005338427527) (lf 6198817663272125448220) (lf 127005338427527) (lf 127005338427527)) (node (lf 61028331806791) (lf 8265060184905422045248) (lf 61028331806791) (lf 61028331806791)) (node (lf 69827109511255) (lf 1130538762238869612) (lf 69827109511255) (lf 69827109511255)) (lf 878288799225069596))) (node (node (node (lf 1335443) (lf 918841538044854318) (lf 1335443) (lf 1335443)) (node (lf 3691421747) (lf 9150593952646429409308) (lf 3691421747) (lf 3691421747)) (node (lf 17114587351) (lf 1130531059214909452) (lf 17114587351) (lf 17114587351)) (node (lf 1157564759124213952) (lf 90163711868950) (lf 1157564759124213952) (lf 1157564759124213952))) (node (node (lf 6346382602072256233604) (lf 810733704497758236) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 2056363) (lf 900812289685913640) (lf 2056363) (lf 2056363)) (node (lf 15638257863) (lf 17181925398) (lf 15638257863) (lf 15638257863)) (node (lf 3440955) (lf 140753998102584) (lf 3440955) (lf 3440955))) (node (node (lf 1286289) (lf 1008905282241953844) (lf 1286289) (lf 1286289)) (node (lf 98531217821732469624815622) (lf 8264961095818015064110) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 139654017630382) (lf 1130534361507938372) (lf 139654017630382) (lf 139654017630382)) (lf 3506559)) (node (node (lf 57727112241161) (lf 7379454319987958022172) (lf 57727112241161) (lf 57727112241161)) (node (lf 6510223437) (lf 1008918473160114252) (lf 6510223437) (lf 6510223437)) (node (lf 140204310323415) (lf 17180033032) (lf 140204310323415) (lf 140204310323415)) (lf 918841536836894748))) (node (node (node (lf 13221798021) (lf 1144021519950659638) (lf 13221798021) (lf 13221798021)) (node (lf 1098981675319574692) (lf 9297933719155262193694) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 106994141370981130044981282) (lf 137998239203342) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3211529) (lf 1153012775078117412) (lf 3211529) (lf 3211529))) (node (node (lf 96217938911371) (lf 900806796556959774) (lf 96217938911371) (lf 96217938911371)) (node (lf 12684992669) (lf 1116985074618318888) (lf 12684992669) (lf 12684992669)) (node (lf 136904835899561) (lf 1130538757407031332) (lf 136904835899561) (lf 136904835899561)) (node (lf 3162439) (lf 9076734941847163109446) (lf 3162439) (lf 3162439))) (node (node (lf 1466531) (lf 1008911879311720512) (lf 1466531) (lf 1466531)) (node (lf 57729259970569) (lf 9298167915131978907694) (lf 57729259970569) (lf 57729259970569)) (node (lf 16577880275) (lf 1130537660177088582) (lf 16577880275) (lf 16577880275)) (lf 98966986424372)) (node (node (lf 15570641062) (lf 9150359765465805717532) (lf 15570641062) (lf 15570641062)) (node (lf 64327135043605) (lf 9298167937122211463254) (lf 64327135043605) (lf 64327135043605)) (node (lf 1693419988264484920) (lf 1062940778772611080) (lf 1693419988264484920) (lf 1693419988264484920)) (lf 774708756708950046))) (node (node (node (lf 1188972292462395396) (lf 1135017070347386952) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 135252682399922) (lf 7379472340983537303592) (lf 135252682399922) (lf 135252682399922)) (node (lf 8929278100447367282850) (lf 16844783636) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3277079) (lf 8560226089090658467876) (lf 3277079) (lf 3277079))) (node (node (lf 46731190509587) (lf 963862688898400296) (lf 46731190509587) (lf 46731190509587)) (node (lf 12819292335) (lf 7379508371979579588652) (lf 12819292335) (lf 12819292335)) (node (lf 1941613) (lf 1130534359494672422) (lf 1941613) (lf 1941613)) (node (lf 3440993) (lf 1153052360450097232) (lf 3440993) (lf 3440993))) (node (node (lf 8412490009117514285188) (lf 1144026465202847820) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1053954476615417994) (lf 7822284278442500816950) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 139104933028053) (lf 140754334384208) (lf 139104933028053) (lf 139104933028053)) (lf 116557896908867)) (node (node (lf 130304812884133) (lf 8264952078723155656732) (lf 130304812884133) (lf 130304812884133)) (node (lf 2040023) (lf 107762541953032) (lf 2040023) (lf 2040023)) (node (lf 2072701) (lf 140750776483848) (lf 2072701) (lf 2072701)) (lf 900812289282998307)))) (node (node (node (node (lf 1106053) (lf 963864889196724268) (lf 1106053) (lf 1106053)) (node (lf 8781505959233624260750) (lf 7822338307344378200092) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1126021966727823514) (lf 85221546557452) (lf 1126021966727823514) (lf 1126021966727823514)) (node (lf 9408965512754617893054) (lf 1153035863346249742) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 112709673787531) (lf 1135024766928781398) (lf 112709673787531) (lf 112709673787531)) (node (lf 1548467) (lf 9297969753449839362088) (lf 1548467) (lf 1548467)) (node (lf 15369543845) (lf 107762541953046) (lf 15369543845) (lf 15369543845)) (node (lf 3309867) (lf 1044943972181000248) (lf 3309867) (lf 3309867))) (node (node (lf 1302559) (lf 864786795630952494) (lf 1302559) (lf 1302559)) (node (lf 97926681115943859833552900) (lf 9150539918246993887276) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1957999) (lf 138005219033144) (lf 1957999) (lf 1957999)) (lf 3375481)) (node (node (lf 8486285992611741450374) (lf 6715326497336932417564) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1504262754050629702) (lf 8265096213702441074752) (lf 1504262754050629702) (lf 1504262754050629702)) (node (lf 69826975260727) (lf 1130537662861443182) (lf 69826975260727) (lf 69826975260727)) (lf 878296495806578716))) (node (node (node (lf 872488965) (lf 1135014320159031342) (lf 872488965) (lf 872488965)) (node (lf 12282388627) (lf 6346436652957855711262) (lf 12282388627) (lf 12282388627)) (node (lf 1843297) (lf 1130534357749841932) (lf 1843297) (lf 1843297)) (node (lf 3187075) (lf 936856480001851414) (lf 3187075) (lf 3187075))) (node (node (lf 7527046286980775231620) (lf 918820095554846748) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 4362575917) (lf 9150485872852442087464) (lf 4362575917) (lf 4362575917)) (node (lf 16040911015) (lf 137999715598372) (lf 16040911015) (lf 16040911015)) (node (lf 3408193) (lf 8560226106682844512324) (lf 3408193) (lf 3408193))) (node (node (lf 15101075613) (lf 918834389206007862) (lf 15101075613) (lf 15101075613)) (node (lf 1035937878814244998) (lf 8265006131814288850990) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 909421) (lf 1130538759554515012) (lf 909421) (lf 909421)) (lf 107212853870620)) (node (node (lf 31338833158153) (lf 9297915703657241051164) (lf 31338833158153) (lf 31338833158153)) (node (lf 123709085524113) (lf 8265105227498765598796) (lf 123709085524113) (lf 123709085524113)) (node (lf 9372063017957968363702) (lf 108856348950536) (lf 9372063017957968363702) (lf 9372063017957968363702)) (lf 954870333855924252))) (node (node (node (lf 2617319431) (lf 963877535526600768) (lf 2617319431) (lf 2617319431)) (node (lf 134153036538020) (lf 7379562407478526738462) (lf 134153036538020) (lf 134153036538020)) (node (lf 1876163) (lf 1044920335231418382) (lf 1876163) (lf 1876163)) (node (lf 3326217) (lf 1044925280483213348) (lf 3326217) (lf 3326217))) (node (node (lf 783705509597364358) (lf 1008893187614048286) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 4362592303) (lf 8265105207707556298792) (lf 4362592303) (lf 4362592303)) (node (lf 1117020816129425576) (lf 137999849816102) (lf 1117020816129425576) (lf 1117020816129425576)) (node (lf 3293511) (lf 9076861042636729712710) (lf 3293511) (lf 3293511))) (node (node (lf 88255274378863047984037892) (lf 918844284810657864) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 13490512069) (lf 8264961099116549947444) (lf 13490512069) (lf 13490512069)) (node (lf 2007157) (lf 140754334302278) (lf 2007157) (lf 2007157)) (lf 105562780491840)) (node (node (lf 11745468587) (lf 6715398554930970476572) (lf 11745468587) (lf 11745468587)) (node (lf 1761367) (lf 85221546491912) (lf 1761367) (lf 1761367)) (node (lf 16712130805) (lf 114354578456584) (lf 16712130805) (lf 16712130805)) (lf 954870333990141982))) (node (node (node (lf 1188989886728839174) (lf 963882483530252364) (lf 1188989886728839174) (lf 1188989886728839174)) (node (lf 35737953558581) (lf 9150359772062875484200) (lf 35737953558581) (lf 35737953558581)) (node (lf 7047258181) (lf 114359611818004) (lf 7047258181) (lf 7047258181)) (node (lf 3440927) (lf 9076734923155465437220) (lf 3440927) (lf 3440927))) (node (node (lf 30238650327059) (lf 1144006673993547816) (lf 30238650327059) (lf 30238650327059)) (node (lf 17114325167) (lf 7527091331768779194412) (lf 17114325167) (lf 17114325167)) (node (lf 8389501005) (lf 1130538757541249062) (lf 8389501005) (lf 8389501005)) (node (lf 3539297) (lf 1153052362060709992) (lf 3539297) (lf 3539297))) (node (node (lf 88858040197222780681601030) (lf 1008922874427998292) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 59928820162573) (lf 7896107283534492270646) (lf 59928820162573) (lf 59928820162573)) (node (lf 139104664461525) (lf 1130534363923857512) (lf 139104664461525) (lf 139104664461525)) (lf 123154966773795)) (node (node (lf 1062944631225090188) (lf 7822239228152575868956) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 16711852233) (lf 114359611817992) (lf 16711852233) (lf 16711852233)) (node (lf 9445872513900345131196) (lf 140751447654408) (lf 9445872513900345131196) (lf 9445872513900345131196)) (lf 107213658636328)))) (node (node (node (node (lf 1597573) (lf 1116987276527599660) (lf 1597573) (lf 1597573)) (node (lf 385065) (lf 9371864809538799108124) (lf 385065) (lf 385065)) (node (lf 794653) (lf 1130493675819008012) (lf 794653) (lf 794653)) (node (lf 141304358969569) (lf 936838887815544852) (lf 141304358969569) (lf 141304358969569))) (node (node (lf 112709673787525) (lf 1135030264486920288) (lf 112709673787525) (lf 112709673787525)) (node (lf 1564851) (lf 7896026211044618059816) (lf 1564851) (lf 1564851)) (node (lf 7047274535) (lf 127553751547926) (lf 7047274535) (lf 7047274535)) (node (lf 3424565) (lf 1098992666072973368) (lf 3424565) (lf 3424565))) (node (node (lf 1288063580368977934) (lf 963865987433283630) (lf 1288063580368977934) (lf 1288063580368977934)) (node (lf 8412670172896167502018) (lf 9298167914032467279916) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 7449731119) (lf 1130512371275055172) (lf 7449731119) (lf 7449731119)) (lf 3539321)) (node (node (lf 2751782949) (lf 7895918118056491204636) (lf 2751782949) (lf 2751782949)) (node (lf 1712209) (lf 9150593972437638709312) (lf 1712209) (lf 1712209)) (node (lf 140204444672243) (lf 140754334629998) (lf 140204444672243) (lf 140204444672243)) (lf 810733699330375708))) (node (node (node (lf 1409392645) (lf 918841538447507508) (lf 1409392645) (lf 1409392645)) (node (lf 31339638464533) (lf 8264898036627138740254) (lf 31339638464533) (lf 31339638464533)) (node (lf 1843409) (lf 140747891376140) (lf 1843409) (lf 1843409)) (node (lf 3260675) (lf 140751447654422) (lf 3260675) (lf 3260675))) (node (node (lf 43432789794827) (lf 1008892088102420508) (lf 43432789794827) (lf 43432789794827)) (node (lf 4094074909) (lf 7822338313941447966760) (lf 4094074909) (lf 4094074909)) (node (lf 1908841) (lf 1044925283906158628) (lf 1908841) (lf 1908841)) (node (lf 3522881) (lf 1153049061109858372) (lf 3522881) (lf 3522881))) (node (node (lf 15101075601) (lf 1008906381753581622) (lf 15101075601) (lf 15101075601)) (node (lf 44535120453701) (lf 8265042160611307880494) (lf 44535120453701) (lf 44535120453701)) (node (lf 7315726417) (lf 1130517868967493702) (lf 7315726417) (lf 7315726417)) (lf 107213659177000)) (node (node (lf 7046897705) (lf 6715389547731715719196) (lf 7046897705) (lf 7046897705)) (node (lf 123159329702032) (lf 1008923970718318670) (lf 123159329702032) (lf 123159329702032)) (node (lf 9372058511608756486326) (lf 936838887815544840) (lf 9372058511608756486326) (lf 9372058511608756486326)) (lf 1008913529384468508))) (node (node (node (lf 4764852231) (lf 918844280247222307) (lf 4764852231) (lf 4764852231)) (node (lf 65424767508503) (lf 8265006123018195828766) (lf 65424767508503) (lf 65424767508503)) (node (lf 1892547) (lf 1098963530759962638) (lf 1892547) (lf 1892547)) (node (lf 3162383) (lf 7674728330355460833316) (lf 3162383) (lf 3162383))) (node (node (lf 9731956877) (lf 774711504548495400) (lf 9731956877) (lf 9731956877)) (node (lf 4228309023) (lf 9371954888128416448552) (lf 4228309023) (lf 4228309023)) (node (lf 1117020815994978472) (lf 1130512369261789222) (lf 1117020815994978472) (lf 1117020815994978472)) (node (lf 3359055) (lf 1153055658313941062) (lf 3359055) (lf 3359055))) (node (node (lf 125905692598437) (lf 1135017066924834888) (lf 125905692598437) (lf 125905692598437)) (node (lf 15638012103) (lf 9150485879449511854132) (lf 15638012103) (lf 15638012103)) (node (lf 66528305913909) (lf 1130533262801600592) (lf 66528305913909) (lf 66528305913909)) (lf 109964250185800)) (node (node (lf 1417261) (lf 783712102304301084) (lf 1417261) (lf 1417261)) (node (lf 188024407908374) (lf 16844488712) (lf 188024407908374) (lf 188024407908374)) (node (lf 141303956283625) (lf 936856480001851400) (lf 141303956283625) (lf 141303956283625)) (lf 1135014319085289502))) (node (node (node (lf 2885804043) (lf 1117004870861127756) (lf 2885804043) (lf 2885804043)) (node (lf 66524816023607) (lf 7084333443002902364200) (lf 66524816023607) (lf 66524816023607)) (node (lf 7852564549) (lf 129752774836244) (lf 7852564549) (lf 7852564549)) (node (lf 3178789) (lf 1044926379994841126) (lf 3178789) (lf 3178789))) (node (node (lf 47832447049751) (lf 864785696119324716) (lf 47832447049751) (lf 47832447049751)) (node (lf 17248559295) (lf 7527136367765052981292) (lf 17248559295) (lf 17248559295)) (node (lf 139104127639725) (lf 138001863180344) (lf 139104127639725) (lf 139104127639725)) (node (lf 3178857) (lf 9076897092324469669996) (lf 3178857) (lf 3178857))) (node (node (lf 100617059377319) (lf 1117010364996714582) (lf 100617059377319) (lf 100617059377319)) (node (lf 114912724033677) (lf 9371864823832450269238) (lf 114912724033677) (lf 114912724033677)) (node (lf 9298276040563618513108) (lf 1130538761970434152) (lf 9298276040563618513108) (lf 9298276040563618513108)) (lf 136350381768824)) (node (node (lf 1433647) (lf 7527136358968959959068) (lf 1433647) (lf 1433647)) (node (lf 1843401) (lf 129752774836232) (lf 1843401) (lf 1843401)) (node (lf 2089087) (lf 1108015258624950280) (lf 2089087) (lf 2089087)) (lf 1144021519011135528)))) (node (node (node (node (lf 1597575) (lf 864786796906020910) (lf 1597575) (lf 1597575)) (node (lf 532525) (lf 9298113862040845713436) (lf 532525) (lf 532525)) (node (lf 1024077) (lf 891797947766325260) (lf 1024077) (lf 1024077)) (node (lf 141304224751809) (lf 140753058463764) (lf 141304224751809) (lf 141304224751809))) (node (node (lf 95118293049477) (lf 711654512695427100) (lf 95118293049477) (lf 95118293049477)) (node (lf 1466539) (lf 9371765736944066543656) (lf 1466539) (lf 1466539)) (node (lf 7986798631) (lf 138004682096662) (lf 7986798631) (lf 7986798631)) (node (lf 3211577) (lf 1099008059235991608) (lf 3211577) (lf 3211577))) (node (node (lf 1302673) (lf 1144009972528431150) (lf 1302673) (lf 1302673)) (node (lf 1630279) (lf 7084369475098456277038) (lf 1630279) (lf 1630279)) (node (lf 139654017663206) (lf 1130531062973005892) (lf 139654017663206) (lf 139654017663206)) (lf 3359103)) (node (node (lf 2751782921) (lf 6346436651858344083484) (lf 2751782921) (lf 2751782921)) (node (lf 5436465225) (lf 963880277192065096) (lf 5436465225) (lf 5436465225)) (node (lf 140204444672183) (lf 140754334679156) (lf 140204444672183) (lf 140204444672183)) (lf 864776894858919964))) (node (node (node (lf 4630683653) (lf 107214598160438) (lf 4630683653) (lf 4630683653)) (node (lf 93091568025198314593337380) (lf 7379472335485979164702) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 827459) (lf 738675560569667598) (lf 827459) (lf 827459)) (node (lf 3449251) (lf 747687701855387684) (lf 3449251) (lf 3449251))) (node (node (lf 9961593105863866925062) (lf 756691608480841758) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 16980123837) (lf 9298077839840896450600) (lf 16980123837) (lf 16980123837)) (node (lf 7047028777) (lf 1071946881670430756) (lf 7047028777) (lf 7047028777)) (node (lf 3227973) (lf 1153055658179723332) (lf 3227973) (lf 3227973))) (node (node (lf 352291) (lf 918839886764146752) (lf 352291) (lf 352291)) (node (lf 44535120453641) (lf 8265096203806836424750) (lf 44535120453641) (lf 44535120453641)) (node (lf 1657385143260479568) (lf 1130533262130511942) (lf 1657385143260479568) (lf 1657385143260479568)) (lf 95667175669795)) (node (node (lf 11342758052) (lf 774704903049543708) (lf 11342758052) (lf 11342758052)) (node (lf 16309215443) (lf 9150593983432754987092) (lf 16309215443) (lf 16309215443)) (node (lf 66528440295481) (lf 140748494503944) (lf 66528440295481) (lf 66528440295481)) (lf 1134992876326379548))) (node (node (node (lf 11208351879) (lf 963880284506996808) (lf 11208351879) (lf 11208351879)) (node (lf 135801968418983) (lf 9298167906335885885470) (lf 135801968418983) (lf 135801968418983)) (node (lf 1925283) (lf 90170355646484) (lf 1925283) (lf 1925283)) (node (lf 3178773) (lf 1153029267752779812) (lf 3178773) (lf 3178773))) (node (node (lf 114358941237388) (lf 900812294115098664) (lf 114358941237388) (lf 114358941237388)) (node (lf 8523341855) (lf 7527055302971760164908) (lf 8523341855) (lf 8523341855)) (node (lf 15906726091) (lf 1130531060959739942) (lf 15906726091) (lf 15906726091)) (node (lf 3490135) (lf 1153049061915164752) (lf 3490135) (lf 3490135))) (node (node (lf 99517413499013) (lf 963882480107700300) (lf 99517413499013) (lf 99517413499013)) (node (lf 15638077641) (lf 9150593965840568942644) (lf 15638077641) (lf 15638077641)) (node (lf 136905641320629) (lf 1130537660848177232) (lf 136905641320629) (lf 136905641320629)) (lf 9664315427)) (node (node (lf 7315234829) (lf 9150368772665060474908) (lf 7315234829) (lf 7315234829)) (node (lf 14430150857) (lf 91269867290632) (lf 14430150857) (lf 14430150857)) (node (lf 2072827) (lf 140750642249736) (lf 2072827) (lf 2072827)) (lf 783718705078321192))) (node (node (node (lf 7453250302387237781643) (lf 123158389325902) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 66524279119913) (lf 8264925063722461151272) (lf 66524279119913) (lf 66524279119913)) (node (lf 16443580645) (lf 134150821412884) (lf 16443580645) (lf 16443580645)) (node (lf 3309861) (lf 1153049059096592422) (lf 3309861) (lf 3309861))) (node (node (lf 1286299) (lf 954857688666898476) (lf 1286299) (lf 1286299)) (node (lf 1614019) (lf 7527172396562072010796) (lf 1614019) (lf 1614019)) (node (lf 130307497500845) (lf 138002668585016) (lf 130307497500845) (lf 130307497500845)) (lf 3285391)) (node (node (lf 127005875314855) (lf 1135030261064368224) (lf 127005875314855) (lf 127005875314855)) (node (lf 936861435992506508) (lf 9298167919530025418806) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 9298276040562678857908) (lf 1130534364192292972) (lf 9298276040562678857908) (lf 9298276040562678857908)) (lf 138551552508028)) (node (node (lf 61026049777679) (lf 8265006121918684200988) (lf 61026049777679) (lf 61026049777679)) (node (lf 1827027) (lf 134150821412872) (lf 1827027) (lf 1827027)) (node (lf 141304358953199) (lf 140753998102536) (lf 141304358953199) (lf 141304358953199)) (lf 819749701120606252))))) (node (node (node (node (node (lf 90117) (lf 918841537910636588) (lf 90117) (lf 90117)) (node (lf 1071952929991475342) (lf 900805692616146972) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 1728667) (lf 17181925384) (lf 1728667) (lf 1728667)) (node (lf 9445881521099734106302) (lf 9076861010750892507148) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 9887797112474035109892) (lf 1135023667417153620) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 499763) (lf 7527082322370501181480) (lf 499763) (lf 499763)) (node (lf 15906676901) (lf 91269867290646) (lf 15906676901) (lf 15906676901)) (node (lf 3260711) (lf 1071964470836232248) (lf 3260711) (lf 3260711))) (node (node (lf 1946329101) (lf 1144008873016803372) (lf 1946329101) (lf 1946329101)) (node (lf 97926090784102505085681668) (lf 9298077842039919706156) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1135037413930401964) (lf 138004682096696) (lf 1135037413930401964) (lf 1135037413930401964)) (lf 3252619)) (node (node (lf 127005875298439) (lf 6346391615862070296604) (lf 127005875298439) (lf 127005875298439)) (node (lf 44535523106831) (lf 9150503900445091135552) (lf 44535523106831) (lf 44535523106831)) (node (lf 69827109511223) (lf 140753327317100) (lf 69827109511223) (lf 69827109511223)) (lf 756694358065217564))) (node (node (node (lf 1597587) (lf 107214061289518) (lf 1597587) (lf 1597587)) (node (lf 12282405043) (lf 9298167905236374257692) (lf 12282405043) (lf 12282405043)) (node (lf 14967038111) (lf 1062934733606715404) (lf 14967038111) (lf 14967038111)) (node (lf 1157564758855778496) (lf 936838887815544854) (lf 1157564758855778496) (lf 1157564758855778496))) (node (node (lf 7526974222789667537028) (lf 819740903752515612) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 2056347) (lf 7822320299542938452008) (lf 2056347) (lf 2056347)) (node (lf 15638257831) (lf 747687708499165220) (lf 15638257831) (lf 15638257831)) (node (lf 3522875) (lf 7674737355146901635140) (lf 3522875) (lf 3522875))) (node (node (lf 1581213) (lf 1135006071808557108) (lf 1581213) (lf 1581213)) (node (lf 98531217821735768159698950) (lf 9150404811357684154414) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1144045712696983726) (lf 1098986071620747332) (lf 1144045712696983726) (lf 1144045712696983726)) (lf 3539327)) (node (node (lf 3825541157) (lf 7527028272577902870556) (lf 3825541157) (lf 3825541157)) (node (lf 6510223433) (lf 8265096220299510841420) (lf 6510223433) (lf 6510223433)) (node (lf 140204310323383) (lf 91262015422472) (lf 140204310323383) (lf 140204310323383)) (lf 85767142006812))) (node (node (node (lf 1105927) (lf 900827140743299136) (lf 1105927) (lf 1105927)) (node (lf 134153036538034) (lf 7379481342685233922078) (lf 134153036538034) (lf 134153036538034)) (node (lf 1892581) (lf 882790748645785614) (lf 1892581) (lf 1892581)) (node (lf 3227913) (lf 882795691481956388) (lf 3227913) (lf 3227913))) (node (node (lf 96217938911367) (lf 918821195066474526) (lf 96217938911367) (lf 96217938911367)) (node (lf 16980091053) (lf 1144006672785195048) (lf 16980091053) (lf 16980091053)) (node (lf 128108474212521) (lf 140748495478820) (lf 128108474212521) (lf 128108474212521)) (node (lf 3211591) (lf 1153035867104346182) (lf 3211591) (lf 3211591))) (node (node (lf 1351717) (lf 1116998270368809024) (lf 1351717) (lf 1351717)) (node (lf 57729796874249) (lf 9371954891426951331886) (lf 57729796874249) (lf 57729796874249)) (node (lf 16577880243) (lf 1107994370387132486) (lf 16577880243) (lf 16577880243)) (lf 100066498052150)) (node (node (lf 15570641060) (lf 9297933718055750565916) (lf 15570641060) (lf 15570641060)) (node (lf 16443416787) (lf 9298276029010826690656) (lf 16443416787) (lf 16443416787)) (node (lf 1693419988130267192) (lf 140748628738056) (lf 1693419988130267192) (lf 1693419988130267192)) (lf 878296495940796446))) (node (node (node (lf 1188989884648439812) (lf 1144024269602144328) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 135252212596902) (lf 7527046293573482151976) (lf 135252212596902) (lf 135252212596902)) (node (lf 1876069) (lf 107762541953044) (lf 1876069) (lf 1876069)) (node (lf 3375389) (lf 8707800041680603316260) (lf 3375389) (lf 3375389))) (node (node (lf 46732801187861) (lf 1008898685172187176) (lf 46732801187861) (lf 46732801187861)) (node (lf 12819292319) (lf 7527082324569524437036) (lf 12819292319) (lf 12819292319)) (node (lf 8389501035) (lf 1098969578946330662) (lf 8389501035) (lf 8389501035)) (node (lf 3473761) (lf 1153055658985029712) (lf 3473761) (lf 3473761))) (node (node (lf 8412526037914533249156) (lf 117657408553038) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1679437) (lf 8265006136212335362102) (lf 1679437) (lf 1679437)) (node (lf 139104933028021) (lf 1062977065811017832) (lf 139104933028021) (lf 139104933028021)) (lf 116561319952468)) (node (node (lf 130303739076749) (lf 9297969746852769595420) (lf 130303739076749) (lf 130303739076749)) (node (lf 15101239497) (lf 138001863180296) (lf 15101239497) (lf 15101239497)) (node (lf 141304224719085) (lf 1044949469739221000) (lf 141304224719085) (lf 141304224719085)) (lf 900812289283219496)))) (node (node (node (node (lf 1138821) (lf 1008900885470511148) (lf 1138821) (lf 1138821)) (node (lf 4362461229) (lf 7896125283639350624284) (lf 4362461229) (lf 4362461229)) (node (lf 794709) (lf 137998104690700) (lf 794709) (lf 794709)) (node (lf 141304359002361) (lf 1153049057485979662) (lf 141304359002361) (lf 141304359002361))) (node (node (lf 95118293049483) (lf 1117015860944044099) (lf 95118293049483) (lf 95118293049483)) (node (lf 1548459) (lf 7379517376979811090472) (lf 1548459) (lf 1548459)) (node (lf 1892455) (lf 138001863180310) (lf 1892455) (lf 1892455)) (node (lf 3457327) (lf 140750776483896) (lf 3457327) (lf 3457327))) (node (node (lf 1288063580368977934) (lf 900815592649981998) (lf 1288063580368977934) (lf 1288063580368977934)) (node (lf 112713432342661) (lf 9298113870836938735660) (lf 112713432342661) (lf 112713432342661)) (node (lf 8523735147) (lf 17181139000) (lf 8523735147) (lf 8523735147)) (lf 3424633)) (node (node (lf 8486322021408760414342) (lf 7084261378811794538524) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 1504246261309030414) (lf 9150539929242110165056) (lf 1504246261309030414) (lf 1504246261309030414)) (node (lf 69826975031351) (lf 1108016360619688046) (lf 69826975031351) (lf 69826975031351)) (lf 783712100156727324))) (node (node (node (lf 1409359877) (lf 1144009973803499566) (lf 1409359877) (lf 1409359877)) (node (lf 16308953267) (lf 6715371534432717832222) (lf 16308953267) (lf 16308953267)) (node (lf 23623114832) (lf 1098963530625744908) (lf 23623114832) (lf 23623114832)) (node (lf 3195139) (lf 1044942872669356054) (lf 3195139) (lf 3195139))) (node (node (lf 7527046286980976582788) (lf 85771571281948) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 4362575901) (lf 9298059825442386935848) (lf 4362575901) (lf 4362575901)) (node (lf 16577781959) (lf 882795697320525860) (lf 16577781959) (lf 16577781959)) (node (lf 3440961) (lf 9076734940747651481668) (lf 3440961) (lf 3440961))) (node (node (lf 1581201) (lf 100065222443062) (lf 1581201) (lf 1581201)) (node (lf 8486466154191170060422) (lf 9150449847353957941294) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7449944145) (lf 140750642962500) (lf 7449944145) (lf 7449944145)) (lf 86871082819614)) (node (node (lf 57728185999397) (lf 9371702679952213475356) (lf 57728185999397) (lf 57728185999397)) (node (lf 123159329734856) (lf 9150593979034708475980) (lf 123159329734856) (lf 123159329734856)) (node (lf 9372063017957968232630) (lf 114354578178056) (lf 9372063017957968232630) (lf 9372063017957968232630)) (lf 963856087936163868))) (node (node (node (lf 4764803079) (lf 1008911876090257472) (lf 4764803079) (lf 4764803079)) (node (lf 1499191) (lf 7527136360068471586846) (lf 1499191) (lf 1499191)) (node (lf 1876131) (lf 1062934733740933134) (lf 1876131) (lf 1876131)) (node (lf 3178765) (lf 1062939679261130788) (lf 3178765) (lf 3178765))) (node (node (lf 783713206245908618) (lf 1116979578671136798) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 4362592287) (lf 9371909852132142661672) (lf 4362592287) (lf 4362592287)) (node (lf 1049465172316979368) (lf 882796796832153638) (lf 1049465172316979368) (lf 1049465172316979368)) (node (lf 3342663) (lf 1153051260267364422) (lf 3342663) (lf 3342663))) (node (node (lf 88255274414891845003001860) (lf 109960827093064) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 128106595147973) (lf 9150404814656219037748) (lf 128106595147973) (lf 128106595147973)) (node (lf 66528306159701) (lf 1044949473161969744) (lf 66528306159701) (lf 66528306159701)) (lf 107215269789760)) (node (node (lf 15772000427) (lf 7084333436405832597532) (lf 15772000427) (lf 15772000427)) (node (lf 65426780905495) (lf 85221680726024) (lf 65426780905495) (lf 65426780905495)) (node (lf 141303956300009) (lf 127550328602632) (lf 141303956300009) (lf 141303956300009)) (lf 963877533244899358))) (node (node (node (lf 1188989886728839172) (lf 1008918477656555596) (lf 1188989886728839172) (lf 1188989886728839172)) (node (lf 31339772813353) (lf 9297933724652820332584) (lf 31339772813353) (lf 31339772813353)) (node (lf 7047258149) (lf 138002668584980) (lf 7047258149) (lf 7047258149)) (node (lf 3473695) (lf 1153035864822644772) (lf 3473695) (lf 3473695))) (node (node (lf 47830836371475) (lf 783720902826508332) (lf 47830836371475) (lf 47830836371475)) (node (lf 17114325151) (lf 7822239236948668891180) (lf 17114325151) (lf 17114325151)) (node (lf 8389500973) (lf 140748629696550) (lf 8389500973) (lf 8389500973)) (node (lf 3162467) (lf 1153055660595642472) (lf 3162467) (lf 3162467))) (node (node (lf 88859811084653856798556166) (lf 1135023663994601556) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 59928551661581) (lf 8265042165009354391606) (lf 59928551661581) (lf 59928551661581)) (node (lf 139104664461493) (lf 1099005862830047336) (lf 139104664461493) (lf 139104664461493)) (lf 123156242235488)) (node (node (lf 1062952877763674252) (lf 8264961085922410414108) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 1745097) (lf 138002668584968) (lf 1745097) (lf 1745097)) (node (lf 1153060609606975676) (lf 1099005860212703240) (lf 1153060609606975676) (lf 1153060609606975676)) (lf 1008898686447255592)))) (node (node (node (node (lf 1138823) (lf 1135001675037114412) (lf 1138823) (lf 1138823)) (node (lf 532527) (lf 954848888547295260) (lf 532527) (lf 532527)) (node (lf 696397) (lf 747682759690207244) (lf 696397) (lf 696397)) (node (lf 141304358969537) (lf 140750642249748) (lf 141304358969537) (lf 141304358969537))) (node (node (lf 95118293082253) (lf 1144037459110920259) (lf 95118293082253) (lf 95118293082253)) (node (lf 1564843) (lf 8264961092519480180776) (lf 1564843) (lf 1564843)) (node (lf 7449927751) (lf 138004279394326) (lf 7449927751) (lf 7449927751)) (node (lf 3424567) (lf 1107999865461932088) (lf 3424567) (lf 3424567))) (node (node (lf 12819095695) (lf 1008901983707070510) (lf 12819095695) (lf 12819095695)) (node (lf 8412634141899923931268) (lf 9371954890327439704108) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 69826438094895) (lf 936856485035114564) (lf 69826438094895) (lf 69826438094895)) (lf 3187075)) (node (node (lf 31338833174565) (lf 8264852999531353325596) (lf 31338833174565) (lf 31338833174565)) (node (lf 53331750412365) (lf 9298167925027583557696) (lf 53331750412365) (lf 53331750412365)) (node (lf 136905775538359) (lf 1108019659154571380) (lf 136905775538359) (lf 136905775538359)) (lf 878300893853155356))) (node (node (node (lf 2483134469) (lf 1008905279020490804) (lf 2483134469) (lf 2483134469)) (node (lf 64325255864357) (lf 9150341752166807830558) (lf 64325255864357) (lf 64325255864357)) (node (lf 2105569) (lf 140754333827084) (lf 2105569) (lf 2105569)) (node (lf 3318163) (lf 140753058463766) (lf 3318163) (lf 3318163))) (node (node (lf 43432789794823) (lf 1116978479159509020) (lf 43432789794823) (lf 43432789794823)) (node (lf 12953559221) (lf 7896125290236420390952) (lf 12953559221) (lf 12953559221)) (node (lf 8121032807) (lf 1130531060825522212) (lf 8121032807) (lf 8121032807)) (node (lf 3547567) (lf 9076861041537218084932) (lf 3547567) (lf 3547567))) (node (node (lf 1008911880251736208) (lf 1116992772810670134) (lf 1008911880251736208) (lf 1008911880251736208)) (node (lf 57729259987013) (lf 7822338317239982850094) (lf 57729259987013) (lf 57729259987013)) (node (lf 893033) (lf 1044943975603830854) (lf 893033) (lf 893033)) (lf 94568939913260)) (node (node (lf 7046766601) (lf 7084324429206577840156) (lf 7046766601) (lf 7046766601)) (node (lf 1008921229187940496) (lf 1117015860944044110) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 2039929) (lf 1044925280483049480) (lf 2039929) (lf 2039929)) (lf 1116978477548462108))) (node (node (node (lf 2617434119) (lf 918844288233209928) (lf 2617434119) (lf 2617434119)) (node (lf 65424633159703) (lf 900806792127774750) (lf 65424633159703) (lf 65424633159703)) (node (lf 1892515) (lf 1107970730014720014) (lf 1892515) (lf 1892515)) (node (lf 3211535) (lf 8781532974780047196196) (lf 3211535) (lf 3211535))) (node (node (lf 114908697059469) (lf 783718703803252776) (lf 114908697059469) (lf 114908697059469)) (node (lf 8523341879) (lf 9372062974519473537064) (lf 8523341879) (lf 8523341879)) (node (lf 1925227) (lf 936839992360697894) (lf 1925227) (lf 1925227)) (node (lf 3457359) (lf 1153056757825585222) (lf 3457359) (lf 3457359))) (node (node (lf 99517145063557) (lf 1144024266179592264) (lf 99517145063557) (lf 99517145063557)) (node (lf 14027399365) (lf 8265060178308352278580) (lf 14027399365) (lf 14027399365)) (node (lf 68727329169461) (lf 1071971070926241872) (lf 68727329169461) (lf 68727329169461)) (lf 112159850332195)) (node (node (lf 3020251173) (lf 7822203199355556839452) (lf 3020251173) (lf 3020251173)) (node (lf 16577650887) (lf 10402054152) (lf 16577650887) (lf 16577650887)) (node (lf 17249018101) (lf 1044942872669356040) (lf 17249018101) (lf 17249018101)) (lf 1144021518340046878))) (node (node (node (lf 9597722763) (lf 1135019267223158860) (lf 9597722763) (lf 9597722763)) (node (lf 66524279136297) (lf 7379481348182792060968) (lf 66524279136297) (lf 66524279136297)) (node (lf 7852564517) (lf 138004547862548) (lf 7852564517) (lf 7852564517)) (node (lf 3195173) (lf 1062940778772758566) (lf 3195173) (lf 3195173))) (node (node (lf 10256632915856606773254) (lf 900814493138354220) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 140750441922748) (lf 864785691690139692) (lf 140750441922748) (lf 140750441922748)) (node (lf 130307900154029) (lf 108862053597240) (lf 130307900154029) (lf 130307900154029)) (node (lf 3211625) (lf 1153055660864077932) (lf 3211625) (lf 3211625))) (node (node (lf 96218610196615) (lf 1135024763506229334) (lf 96218610196615) (lf 96218610196615)) (node (lf 130306155323533) (lf 1144014369366589494) (lf 130306155323533) (lf 130306155323533)) (node (lf 9298276040563618513076) (lf 140753058881640) (lf 9298276040563618513076) (lf 9298276040563618513076)) (lf 136349106503747)) (node (node (lf 3154436111) (lf 864776895597117468) (lf 3154436111) (lf 3154436111)) (node (lf 2040033) (lf 138004547862536) (lf 2040033) (lf 2040033)) (node (lf 210015244697710) (lf 140753326931976) (lf 210015244697710) (lf 210015244697710)) (lf 783720904101576748)))) (node (node (node (node (lf 1204363) (lf 900815587817930787) (lf 1204363) (lf 1204363)) (node (lf 532521) (lf 9371900838335818137628) (lf 532521) (lf 532521)) (node (lf 630813) (lf 1130512367516958732) (lf 630813) (lf 630813)) (node (lf 141303956119745) (lf 1108015258624950292) (lf 141303956119745) (lf 141303956119745))) (node (node (lf 112710479093893) (lf 756690508969213980) (lf 112710479093893) (lf 112710479093893)) (node (lf 1466523) (lf 7379562412976084877352) (lf 1466523) (lf 1466523)) (node (lf 6912794663) (lf 135250333057046) (lf 6912794663) (lf 6912794663)) (node (lf 3277113) (lf 1108015258624950328) (lf 3277113) (lf 3277113))) (node (node (lf 1581215) (lf 819754097892048948) (lf 1581215) (lf 1581215)) (node (lf 47834058006599) (lf 7379517380278345973806) (lf 47834058006599) (lf 47834058006599)) (node (lf 1144045712696983726) (lf 1062957274601717828) (lf 1144045712696983726) (lf 1144045712696983726)) (lf 3383707)) (node (node (lf 7046766631) (lf 6420223628153316507676) (lf 7046766631) (lf 7046766631)) (node (lf 6510223439) (lf 1144024264971239496) (lf 6510223439) (lf 6510223439)) (node (lf 136905775440055) (lf 140753998405750) (lf 136905775440055) (lf 136905775440055)) (lf 878307490923020316))) (node (node (node (lf 4630814725) (lf 963877534855512118) (lf 4630814725) (lf 4630814725)) (node (lf 93091568025198314593337364) (lf 7527046288075924013086) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 827427) (lf 747682759824424974) (lf 827427) (lf 827427)) (node (lf 3482023) (lf 7674593222366639472676) (lf 3482023) (lf 3482023))) (node (node (lf 96216999387275) (lf 774706006990356510) (lf 96216999387275) (lf 96216999387275)) (node (lf 12685058221) (lf 9371864816135868874792) (lf 12685058221) (lf 12685058221)) (node (lf 108807751456828358694338600) (lf 1098968479434702884) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3260741) (lf 1153056757691367492) (lf 3260741) (lf 3260741))) (node (node (lf 1351843) (lf 105562780581952) (lf 1351843) (lf 1351843)) (node (lf 57729259986953) (lf 8265105211006091182126) (lf 57729259986953) (lf 57729259986953)) (node (lf 1990771) (lf 1071965573368102982) (lf 1990771) (lf 1990771)) (lf 95668451541038)) (node (node (lf 127554691580068) (lf 7822194192156302082076) (lf 127554691580068) (lf 127554691580068)) (node (lf 14430134419) (lf 9298167936022699835476) (lf 14430134419) (lf 14430134419)) (node (lf 66528306077753) (lf 91263223513096) (lf 66528306077753) (lf 66528306077753)) (lf 1135014318951071772))) (node (node (node (lf 13355835527) (lf 1008916274136809539) (lf 13355835527) (lf 13355835527)) (node (lf 135802505322663) (lf 6420241649148895789096) (lf 135802505322663) (lf 135802505322663)) (node (lf 1990851) (lf 137999715434516) (lf 1990851) (lf 1990851)) (node (lf 3195157) (lf 7674737337554715590692) (lf 3195157) (lf 3195157))) (node (node (lf 1543675923) (lf 918826692624613416) (lf 1543675923) (lf 1543675923)) (node (lf 12953575607) (lf 8264925065921484406828) (lf 12953575607) (lf 12953575607)) (node (lf 15906726059) (lf 1062940781927301158) (lf 15906726059) (lf 15906726059)) (node (lf 3539287) (lf 9076861048134287851600) (lf 3539287) (lf 3539287))) (node (node (lf 125906229502117) (lf 1008918476381487180) (lf 125906229502117) (lf 125906229502117)) (node (lf 1044949476249747652) (lf 9298167918430513791028) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 139104664576213) (lf 1107999867945271376) (lf 139104664576213) (lf 139104664576213)) (lf 9664315459)) (node (node (lf 59926403915789) (lf 9297942725255005323292) (lf 59926403915789) (lf 59926403915789)) (node (lf 1761493) (lf 137999849668616) (lf 1761493) (lf 1761493)) (node (lf 2089211) (lf 936857579513495560) (lf 2089211) (lf 2089211)) (lf 810740302842593320))) (node (node (node (lf 1155085) (lf 139651063988302) (lf 1155085) (lf 1155085)) (node (lf 66524816023593) (lf 9150368779262130241576) (lf 66524816023593) (lf 66524816023593)) (node (lf 15638241477) (lf 138005084798996) (lf 15638241477) (lf 15638241477)) (node (lf 3326245) (lf 9076861025044543668262) (lf 3326245) (lf 3326245))) (node (node (lf 1302683) (lf 963864887921655852) (lf 1302683) (lf 1302683)) (node (lf 1630403) (lf 7822320301741961707564) (lf 1630403) (lf 1630403)) (node (lf 139104127393965) (lf 127553751547960) (lf 139104127393965) (lf 139104127393965)) (lf 3457393)) (node (node (lf 127004935774343) (lf 1144037460319125600) (lf 127004935774343) (lf 127004935774343)) (node (lf 1062963875027697804) (lf 8265042170506912530496) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 2023543) (lf 1099008061853302892) (lf 2023543) (lf 2023543)) (lf 139647641436227)) (node (node (lf 91277957943849737030778894) (lf 9150449837458353291292) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 1827019) (lf 138005084798984) (lf 1827019) (lf 1827019)) (node (lf 141304358953183) (lf 6125057699778824273932) (lf 141304358953183) (lf 141304358953183)) (lf 864785697394393132))))) (node (node (node (node (node (lf 90119) (lf 94568939372588) (lf 90119) (lf 90119)) (node (lf 1071961176664260750) (lf 8265042150715703230492) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 2056395) (lf 698136016963354636) (lf 2056395) (lf 2056395)) (node (lf 9445881521099733975230) (lf 7674584203072756809742) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 9887797121270128132100) (lf 1144030866671910996) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 1414164371881738282) (lf 7822230227550390878248) (lf 1414164371881738282) (lf 1414164371881738282)) (node (lf 16443547845) (lf 137999849668630) (lf 16443547845) (lf 16443547845)) (node (lf 3309863) (lf 140750642249784) (lf 3309863) (lf 3309863))) (node (node (lf 1279055281468375052) (lf 810743600102408238) (lf 1279055281468375052) (lf 1279055281468375052)) (node (lf 97926681079912863791333380) (lf 1008900880974069804) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 9298226494919463764140) (lf 138005084799032) (lf 9298226494919463764140) (lf 9298226494919463764140)) (lf 3309943)) (node (node (lf 6715398561535624495238) (lf 6420178592157042720796) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 61028331806735) (lf 9298077853035035983936) (lf 61028331806735) (lf 61028331806735)) (node (lf 66528440279095) (lf 140754334613612) (lf 66528440279095) (lf 66528440279095)) (lf 774708756574732316))) (node (node (node (lf 7158066364012550996100) (lf 1008901980485607470) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 12148170899) (lf 9371954881531346681884) (lf 12148170899) (lf 12148170899)) (node (lf 17114587295) (lf 1130533258238197772) (lf 17114587295) (lf 17114587295)) (node (lf 1157563659344150720) (lf 891803990382395414) (lf 1157563659344150720) (lf 1157563659344150720))) (node (node (lf 7527046280383705464964) (lf 864776900026302492) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 9224227824150015983770) (lf 7896107275837910876200) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 16577847527) (lf 1130494776941264932) (lf 16577847527) (lf 16577847527)) (node (lf 3350935) (lf 9002902928456405270596) (lf 3350935) (lf 3350935))) (node (node (lf 1843357) (lf 864791193677463606) (lf 1843357) (lf 1843357)) (node (lf 1035945575462789314) (lf 9297978763947629002798) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 7449976937) (lf 1130537660042870852) (lf 7449976937) (lf 7449976937)) (lf 89620667826204)) (node (node (lf 2751766537) (lf 7895963154052764991516) (lf 2751766537) (lf 2751766537)) (node (lf 114912724066449) (lf 9150539935839179931724) (lf 114912724066449) (lf 114912724066449)) (node (lf 140204310192311) (lf 3758276616) (lf 140204310192311) (lf 140204310192311)) (lf 107212853329948))) (node (node (node (lf 1006706695) (lf 918839888039215168) (lf 1006706695) (lf 1006706695)) (node (lf 134152566751396) (lf 8264925058224903012382) (lf 134152566751396) (lf 134152566751396)) (node (lf 1925349) (lf 891797947900542990) (lf 1925349) (lf 1925349)) (node (lf 3260681) (lf 891802890870915108) (lf 3260681) (lf 3260681))) (node (node (lf 6420178585566483398790) (lf 86871082909726) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 16980091037) (lf 9150539916047970631720) (lf 16980091037) (lf 16980091037)) (node (lf 136904835670185) (lf 140754334023716) (lf 136904835670185) (lf 136904835670185)) (node (lf 3227975) (lf 9076843028238220197958) (lf 3227975) (lf 3227975))) (node (node (lf 29140078370853) (lf 1135012668878323776) (lf 29140078370853) (lf 29140078370853)) (node (lf 12101532530700077023300) (lf 9298276001523035996206) (lf 12101532530700077023300) (lf 12101532530700077023300)) (node (lf 16309182643) (lf 1130538759688732742) (lf 16309182643) (lf 16309182643)) (lf 100065222352950)) (node (node (lf 1400875) (lf 9371720694350722990108) (lf 1400875) (lf 1400875)) (node (lf 16443416773) (lf 9372063005305799114848) (lf 16443416773) (lf 16443416773)) (node (lf 141303956300021) (lf 107756703383560) (lf 141303956300021) (lf 141303956300021)) (lf 878300893987373086))) (node (node (node (lf 9740205152082650513412) (lf 112163272900684) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 135252682399910) (lf 774711500119310376) (lf 135252682399910) (lf 135252682399910)) (node (lf 7315726437) (lf 138001863180308) (lf 7315726437) (lf 7315726437)) (node (lf 3391773) (lf 8781587017975575740452) (lf 3391773) (lf 3391773))) (node (node (lf 10182981046450943836164) (lf 1116985076229275688) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 17114325175) (lf 8264952087519248678956) (lf 17114325175) (lf 17114325175)) (node (lf 7315742797) (lf 1130537658029604902) (lf 7315742797) (lf 7315742797)) (node (lf 3490145) (lf 1153056758496673872) (lf 3490145) (lf 3490145))) (node (node (lf 8412526040113556504708) (lf 123154966773838) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 59928820162629) (lf 9298023804341949300790) (lf 59928820162629) (lf 59928820162629)) (node (lf 136905641205941) (lf 1130533264412213352) (lf 136905641205941) (lf 136905641205941)) (lf 117657408553027)) (node (node (lf 846771849111306380) (lf 7084369465202851627036) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 16711950549) (lf 108862053597192) (lf 16711950549) (lf 16711950549)) (node (lf 141304224719037) (lf 1071971067906097160) (lf 141304224719037) (lf 141304224719037)) (lf 918826688060915747)))) (node (node (node (node (lf 1204357) (lf 1008900880973979692) (lf 1204357) (lf 1204357)) (node (lf 385069) (lf 8265060165114212745244) (lf 385069) (lf 385069)) (node (lf 794701) (lf 85221546573836) (lf 794701) (lf 794701)) (node (lf 141304359002337) (lf 9076861011850404134926) (lf 141304359002337) (lf 141304359002337))) (node (node (lf 112710479093899) (lf 1135030262339436640) (lf 112710479093899) (lf 112710479093899)) (node (lf 1548443) (lf 7527091329569755938856) (lf 1548443) (lf 1548443)) (node (lf 7986815079) (lf 108862053597206) (lf 7986815079) (lf 7986815079)) (node (lf 3244337) (lf 1044949469739221048) (lf 3244337) (lf 3244337))) (node (node (lf 157234323775510) (lf 918829991159496750) (lf 157234323775510) (lf 157234323775510)) (node (lf 117111478853765) (lf 8265105209906579554348) (lf 117111478853765) (lf 117111478853765)) (node (lf 8523735119) (lf 17181925432) (lf 8523735119) (lf 8523735119)) (lf 3449251)) (node (node (lf 8486322024707295297670) (lf 7526983236581629083676) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1504262754050629646) (lf 9298113881832055013440) (lf 1504262754050629646) (lf 1504262754050629646)) (node (lf 113038991888536552793096246) (lf 1130538762373087342) (lf 113038991888536552793096246) (lf 113038991888536552793096246)) (lf 783712101566103580))) (node (node (node (lf 2483101701) (lf 1144021519413788718) (lf 2483101701) (lf 2483101701)) (node (lf 8929043885775664726162) (lf 7379454321087469649950) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 1843423) (lf 1130537656284774412) (lf 1843423) (lf 1843423)) (node (lf 3219847) (lf 140750642249750) (lf 3219847) (lf 3219847))) (node (node (lf 1171471) (lf 954848892573876252) (lf 1171471) (lf 1171471)) (node (lf 8389140541) (lf 9371846801737359360040) (lf 8389140541) (lf 8389140541)) (node (lf 16577781927) (lf 891802896575283236) (lf 16577781927) (lf 16577781927)) (node (lf 3473729) (lf 1153035866970128452) (lf 3473729) (lf 3473729))) (node (node (lf 1843345) (lf 954863186225037366) (lf 1843345) (lf 1843345)) (node (lf 1035945575395639430) (lf 9298023799943902789678) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 909417) (lf 140754334285892) (lf 909417) (lf 909417)) (lf 107212988088350)) (node (node (lf 57727112224777) (lf 6420241642551826022428) (lf 57727112224777) (lf 57727112224777)) (node (lf 1008921229187940496) (lf 9298167931624653324364) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 9150697582724241866934) (lf 127550328324104) (lf 9150697582724241866934) (lf 9150697582724241866934)) (lf 963877533110681628))) (node (node (node (lf 1543626759) (lf 1008913531800387648) (lf 1543626759) (lf 1543626759)) (node (lf 31339772698647) (lf 7822284265248361283614) (lf 31339772698647) (lf 31339772698647)) (node (lf 1925351) (lf 1071941932995690510) (lf 1925351) (lf 1925351)) (node (lf 3195149) (lf 1107975676205924388) (lf 3195149) (lf 3195149))) (node (node (lf 783713206245908614) (lf 1134993977180651550) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 8523358271) (lf 9150593959243499175976) (lf 8523358271) (lf 8523358271)) (node (lf 9150634525732254580904) (lf 1130511269750145062) (lf 9150634525732254580904) (lf 9150634525732254580904)) (node (lf 3375433) (lf 9076870049835984470086) (lf 3375433) (lf 3375433))) (node (node (lf 99517413531813) (lf 1008916277358231624) (lf 99517413531813) (lf 99517413531813)) (node (lf 14027399367) (lf 8265006135112823734324) (lf 14027399367) (lf 14027399367)) (node (lf 68727597867093) (lf 1130531063778312272) (lf 68727597867093) (lf 68727597867093)) (lf 109960827043875)) (node (node (lf 11745452171) (lf 7379481341585722294300) (lf 11745452171) (lf 11745452171)) (node (lf 188024407908422) (lf 137998238859272) (lf 188024407908422) (lf 188024407908422)) (node (lf 17249018103) (lf 129749620293640) (lf 17249018103) (lf 17249018103)) (lf 1008893184392585246))) (node (node (node (lf 1138699) (lf 1008918473160097859) (lf 1138699) (lf 1138699)) (node (lf 66524279136309) (lf 6641611585233067819048) (lf 66524279136309) (lf 66524279136309)) (node (lf 7315693637) (lf 127553751547924) (lf 7315693637) (lf 7315693637)) (node (lf 3490079) (lf 1153049058962374692) (lf 3490079) (lf 3490079))) (node (node (lf 47832446984211) (lf 810742500590780460) (lf 47832446984211) (lf 47832446984211)) (node (lf 1581121) (lf 8264961094718503436332) (lf 1581121) (lf 1581121)) (node (lf 7315497005) (lf 140754334040102) (lf 7315497005) (lf 7315497005)) (node (lf 3195235) (lf 1153056760107286632) (lf 3195235) (lf 3195235))) (node (node (lf 88859811120682653817520134) (lf 1144030863249358932) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 130305886871693) (lf 9150485880549023481910) (lf 130305886871693) (lf 130305886871693)) (node (lf 139104664330421) (lf 1130537662458789992) (lf 139104664330421) (lf 139104664330421)) (lf 123154966773827)) (node (node (lf 8707709974640019669132) (lf 9297978754052024352796) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 2040021) (lf 127553751547912) (lf 2040021) (lf 2040021)) (node (lf 1153060609606910140) (lf 1108013059601661960) (lf 1153060609606910140) (lf 1153060609606910140)) (lf 1008898681950724136)))) (node (node (node (node (lf 1204359) (lf 1135014320024813612) (lf 1204359) (lf 1204359)) (node (lf 4362444841) (lf 1008892084881047580) (lf 4362444841) (lf 4362444841)) (node (lf 1024085) (lf 85221546852364) (lf 1024085) (lf 1024085)) (node (lf 141304358772929) (lf 140750776483860) (lf 141304358772929) (lf 141304358772929))) (node (node (lf 112710479126669) (lf 1135043458626453624) (lf 112710479126669) (lf 112710479126669)) (node (lf 1564827) (lf 9150404808059149271080) (lf 1564827) (lf 1564827)) (node (lf 7449927719) (lf 129752774836246) (lf 7449927719) (lf 7449927719)) (node (lf 3522871) (lf 140751447654456) (lf 3522871) (lf 3522871))) (node (node (lf 999903581552459918) (lf 1116988374764159022) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 8412670170696942895236) (lf 9298276000423524368428) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 140203773485231) (lf 1130517868833275972) (lf 140203773485231) (lf 140203773485231)) (lf 3219847)) (node (node (lf 22542605918217) (lf 9150296715071022415900) (lf 22542605918217) (lf 22542605918217)) (node (lf 5436465229) (lf 9371954901322555981888) (lf 5436465229) (lf 5436465229)) (node (lf 140204444672231) (lf 1130538762775740532) (lf 140204444672231) (lf 140204444672231)) (lf 819740898585133084))) (node (node (node (lf 4630618117) (lf 1116999922052169780) (lf 4630618117) (lf 4630618117)) (node (lf 64325255864341) (lf 9297915704756752678942) (lf 64325255864341) (lf 64325255864341)) (node (lf 17248821457) (lf 85221680775182) (lf 17248821457) (lf 17248821457)) (node (lf 3326211) (lf 1108015258624950294) (lf 3326211) (lf 3326211))) (node (node (lf 43433863667727) (lf 1134992877669023772) (lf 43433863667727) (lf 43433863667727)) (node (lf 12953559213) (lf 8265060171711282511912) (lf 12953559213) (lf 12953559213)) (node (lf 8121032777) (lf 1062939682415673380) (lf 8121032777) (lf 8121032777)) (node (lf 3178821) (lf 1153051260133146692) (lf 3178821) (lf 3178821))) (node (node (lf 303139) (lf 1144014370574942262) (lf 303139) (lf 303139)) (node (lf 40136939708425) (lf 8265060175009817395246) (lf 40136939708425) (lf 40136939708425)) (node (lf 893009) (lf 1130531063107223622) (lf 893009) (lf 893009)) (lf 94567664214060)) (node (node (lf 57728185999369) (lf 7379472334386467536924) (lf 57728185999369) (lf 57728185999369)) (node (lf 16309199059) (lf 1135030259721961550) (lf 16309199059) (lf 16309199059)) (node (lf 66528440393833) (lf 1062939679260966920) (lf 66528440393833) (lf 66528440393833)) (lf 1116999920441557020))) (node (node (node (lf 4764917767) (lf 109964249645128) (lf 4764917767) (lf 4764917767)) (node (lf 93696104730989123407855654) (lf 8265060166213724373022) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1990891) (lf 1130538755930636302) (lf 1990891) (lf 1990891)) (node (lf 3244303) (lf 9002893903664964468772) (lf 3244303) (lf 3244303))) (node (node (lf 14026940559) (lf 819747500822282280) (lf 14026940559) (lf 14026940559)) (node (lf 4228243487) (lf 9372080988917983051816) (lf 4228243487) (lf 4228243487)) (node (lf 7449976939) (lf 1130517866820010022) (lf 7449976939) (lf 7449976939)) (node (lf 3359063) (lf 8781695128555888640080) (lf 3359063) (lf 3359063))) (node (node (lf 125906229469349) (lf 112159850348620) (lf 125906229469349) (lf 125906229469349)) (node (lf 128107132035269) (lf 8265096207105371308084) (lf 128107132035269) (lf 128107132035269)) (node (lf 112434528969722038816768052) (lf 1130534362313244752) (lf 112434528969722038816768052) (lf 112434528969722038816768052)) (lf 112159850332227)) (node (node (lf 3020201997) (lf 7895990175650529263644) (lf 3020201997) (lf 3020201997)) (node (lf 1108007568553951430) (lf 16844505096) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 16712114409) (lf 1098986069003108360) (lf 16712114409) (lf 16712114409)) (lf 774711505823563816))) (node (node (node (lf 11476770955) (lf 1135019269370642508) (lf 11476770955) (lf 11476770955)) (node (lf 35737953542185) (lf 7527055300772736909352) (lf 35737953542185) (lf 35737953542185)) (node (lf 6778560549) (lf 130852286480404) (lf 6778560549) (lf 6778560549)) (node (lf 3227941) (lf 140748628885542) (lf 3227941) (lf 3227941))) (node (node (lf 10256777031044682629126) (lf 918828891647868972) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 565315) (lf 7822284272944942678060) (lf 565315) (lf 565315)) (node (lf 139104127590605) (lf 138001997414456) (lf 139104127590605) (lf 139104127590605)) (node (lf 3309929) (lf 1153056760375722092) (lf 3309929) (lf 3309929))) (node (node (lf 127005338443943) (lf 1144031962760986710) (lf 127005338443943) (lf 127005338443943)) (node (lf 130305886822541) (lf 9371909859828724056118) (lf 130305886822541) (lf 130305886822541)) (node (lf 9298276040563618382004) (lf 140754334580840) (lf 9298276040563618382004) (lf 9298276040563618382004)) (lf 136352529252472)) (node (node (lf 7449468967) (lf 7822284264148849655836) (lf 7449468967) (lf 7449468967)) (node (lf 2040009) (lf 130852286480392) (lf 2040009) (lf 2040009)) (node (lf 210015244697662) (lf 140753461166088) (lf 210015244697662) (lf 210015244697662)) (lf 878297596391964716)))) (node (node (node (node (lf 1335435) (lf 900815593925050414) (lf 1335435) (lf 1335435)) (node (lf 1369129474180087848) (lf 8265105201110486532124) (lf 1369129474180087848) (lf 1369129474180087848)) (node (lf 1024029) (lf 936833944040112140) (lf 1024029) (lf 1024029)) (node (lf 1157564759124410592) (lf 140753326931988) (lf 1157564759124410592) (lf 1157564759124410592))) (node (node (lf 112711552835717) (lf 774704907478728732) (lf 112711552835717) (lf 112711552835717)) (node (lf 2056371) (lf 8265006128515753967656) (lf 2056371) (lf 2056371)) (node (lf 16040927463) (lf 138005219033110) (lf 16040927463) (lf 16040927463)) (node (lf 3309881) (lf 140753461166136) (lf 3309881) (lf 3309881))) (node (node (lf 1843359) (lf 918833289694380084) (lf 1843359) (lf 1843359)) (node (lf 98530627489893313900199942) (lf 819750794927980590) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 131407344877742) (lf 1130533261996294212) (lf 131407344877742) (lf 131407344877742)) (lf 3441023)) (node (node (lf 31338833174537) (lf 6715371533333206204444) (lf 31338833174537) (lf 31338833174537)) (node (lf 53331750395977) (lf 9150593976835685220424) (lf 53331750395977) (lf 53331750395977)) (node (lf 140204310421719) (lf 140754334695542) (lf 140204310421719) (lf 140204310421719)) (lf 900827138327379996))) (node (node (node (lf 11074117765) (lf 1008906378532118582) (lf 11074117765) (lf 11074117765)) (node (lf 134702322573477) (lf 7822194193255813709854) (lf 134702322573477) (lf 134702322573477)) (node (lf 843843) (lf 1130494775464869902) (lf 843843) (lf 843843)) (node (lf 3547567) (lf 8560036937906308562980) (lf 3547567) (lf 3547567))) (node (node (lf 96216999387271) (lf 783713206245113886) (lf 96216999387271) (lf 96216999387271)) (node (lf 12685058205) (lf 963862685006020648) (lf 12685058205) (lf 12685058205)) (node (lf 136904835915977) (lf 1130537657895387172) (lf 136904835915977) (lf 136904835915977)) (node (lf 3293509) (lf 8560226107782356140102) (lf 3293509) (lf 3293509))) (node (node (lf 1368227) (lf 954868683783176256) (lf 1368227) (lf 1368227)) (node (lf 57729796874309) (lf 9298122879135705120814) (lf 57729796874309) (lf 57729796874309)) (node (lf 7986913395) (lf 1130534361642156102) (lf 7986913395) (lf 7986913395)) (lf 95667175841838)) (node (node (lf 127554691580068) (lf 7895981168451274506268) (lf 127554691580068) (lf 127554691580068)) (node (lf 8929188018558074372242) (lf 9371954912317672259668) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 1693419988264583272) (lf 891803990382395400) (lf 1693419988264583272) (lf 1693419988264583272)) (lf 1144000075715338268))) (node (node (node (lf 13356032135) (lf 1117002666804314147) (lf 13356032135) (lf 13356032135)) (node (lf 104465887019174) (lf 6641602578033813061672) (lf 104465887019174) (lf 104465887019174)) (node (lf 1990819) (lf 91269867290644) (lf 1990819) (lf 1990819)) (node (lf 3277077) (lf 9002902910864219226148) (lf 3277077) (lf 3277077))) (node (node (lf 115460667555987) (lf 92368641048616) (lf 115460667555987) (lf 115460667555987)) (node (lf 12953575599) (lf 9150368781461153497132) (lf 12953575599) (lf 12953575599)) (node (lf 16040943819) (lf 1130533259983028262) (lf 16040943819) (lf 16040943819)) (node (lf 3318163) (lf 1153051260938453072) (lf 3318163) (lf 3318163))) (node (node (lf 6641602578041397330052) (lf 1117004867438575692) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 15772262603) (lf 9371954894725486215220) (lf 15772262603) (lf 15772262603)) (node (lf 139104664576181) (lf 1130538760359821392) (lf 139104664576181) (lf 139104664576181)) (lf 13087408206)) (node (node (lf 95119232770189) (lf 7084360458003596869660) (lf 95119232770189) (lf 95119232770189)) (node (lf 1843415) (lf 10402332680) (lf 1843415) (lf 1843415)) (node (lf 2056435) (lf 1044943972181000200) (lf 2056435) (lf 2056435)) (lf 819747494782369827))) (node (node (node (lf 24740957888523) (lf 963886881576763476) (lf 24740957888523) (lf 24740957888523)) (node (lf 11511056563710617616424) (lf 9297942731852075089960) (lf 11511056563710617616424) (lf 11511056563710617616424)) (node (lf 15638241445) (lf 138005219033108) (lf 15638241445) (lf 15638241445)) (node (lf 3162407) (lf 1153052357631524902) (lf 3162407) (lf 3162407))) (node (node (lf 1269907) (lf 1008900884195442732) (lf 1269907) (lf 1269907)) (node (lf 1663171) (lf 7822338316140471222316) (lf 1663171) (lf 1663171)) (node (lf 1135037413930598604) (lf 138004279394360) (lf 1135037413930598604) (lf 1135037413930598604)) (lf 3482023)) (node (node (lf 100617059360903) (lf 1144050654458658936) (lf 100617059360903) (lf 100617059360903)) (node (lf 1062962225558880396) (lf 918839882334961728) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 69827109511283) (lf 1130537662727225452) (lf 69827109511283) (lf 69827109511283)) (lf 139651064135806)) (node (node (lf 131403384938639) (lf 9298023790048298139676) (lf 131403384938639) (lf 131403384938639)) (node (lf 2056415) (lf 135250333057032) (lf 2056415) (lf 2056415)) (node (lf 141304358887647) (lf 7674584201973245181964) (lf 141304358887647) (lf 141304358887647)) (lf 900814494413422636))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 107213927071788) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1071961176664227982) (lf 918820091125661724) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 1663131) (lf 1130481581190922252) (lf 1663131) (lf 1663131)) (node (lf 9445881521099197104318) (lf 1153012773601722382) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 95117487743115) (lf 1008923970718318659) (lf 95117487743115) (lf 95117487743115)) (node (lf 1564861) (lf 8264952085320225423400) (lf 1564861) (lf 1564861)) (node (lf 16443547813) (lf 16844783638) (lf 16443547813) (lf 16443547813)) (node (lf 3326247) (lf 936857579513495608) (lf 3326247) (lf 3326247))) (node (node (lf 103364630364300) (lf 819750799357165614) (lf 103364630364300) (lf 103364630364300)) (node (lf 97926681115941660810297348) (lf 8265096202707324796972) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1135037413527748780) (lf 135250333057080) (lf 1135037413527748780) (lf 1135037413527748780)) (lf 3342711)) (node (node (lf 8486322024707362447522) (lf 6641539521041959993372) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 61028197523471) (lf 1008911876090347584) (lf 61028197523471) (lf 61028197523471)) (node (lf 66528440148023) (lf 1099009161364930670) (lf 66528440148023) (lf 66528440148023)) (lf 774704902311346204))) (node (node (node (lf 1089541) (lf 1008913530592428078) (lf 1089541) (lf 1089541)) (node (lf 16308936883) (lf 9298275991627431346204) (lf 16308936883) (lf 16308936883)) (node (lf 1144037465621446814) (lf 1071941932861472780) (lf 1144037465621446814) (lf 1144037465621446814)) (node (lf 3162371) (lf 127550328602646) (lf 3162371) (lf 3162371))) (node (node (lf 7527046286980976582794) (lf 900805697045331996) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 4362575925) (lf 8265042157312772997160) (lf 4362575925) (lf 4362575925)) (node (lf 16040911047) (lf 90170355810340) (lf 16040911047) (lf 16040911047)) (node (lf 3375425) (lf 1153030369411907652) (lf 3375425) (lf 3375425))) (node (node (lf 12953297041) (lf 900819990696493110) (lf 12953297041) (lf 12953297041)) (node (lf 963880284776317062) (lf 9371765740242601426990) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 7449976913) (lf 1107993270875504708) (lf 7449976913) (lf 7449976913)) (lf 85771571191836)) (node (node (lf 7046766629) (lf 8264898035527627112476) (lf 7046766629) (lf 7046766629)) (node (lf 123709085556881) (lf 9298113888429124780108) (lf 123709085556881) (lf 123709085556881)) (node (lf 9372063017957968363734) (lf 107756703105032) (lf 9372063017957968363734) (lf 9372063017957968363734)) (lf 954848888547205148))) (node (node (node (lf 1543577607) (lf 107215269249088) (lf 1543577607) (lf 1543577607)) (node (lf 1098981675319574692) (lf 8264952079822667284510) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 1990885) (lf 936833944174329870) (lf 1990885) (lf 1990885)) (node (lf 3293449) (lf 936838887815708708) (lf 3293449) (lf 3293449))) (node (node (lf 711647915559436422) (lf 963857191340261406) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 4362592311) (lf 9298113868637915480104) (lf 4362592311) (lf 4362592311)) (node (lf 1117020816129425608) (lf 91269867438118) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 3260743) (lf 1153049061244076102) (lf 3260743) (lf 3260743))) (node (node (lf 88253503491431971867082756) (lf 1144019868133081152) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 114912455614661) (lf 7379517383576880857140) (lf 114912455614661) (lf 114912455614661)) (node (lf 9224480056519836713138) (lf 140750777180230) (lf 9224480056519836713138) (lf 9224480056519836713138)) (lf 105564056191040)) (node (node (lf 90068884478223274941366282) (lf 6641611578635998052380) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 134154714497220) (lf 9372081019704308629600) (lf 134154714497220) (lf 134154714497220)) (node (lf 136905775554793) (lf 108856349229064) (lf 136905775554793) (lf 136905775554793)) (lf 900827138461597726))) (node (node (node (lf 9740205152082650513412) (lf 954875284275494988) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 1107989974220161190) (lf 8264916056523206393896) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 7852597349) (lf 108862053597204) (lf 7852597349) (lf 7852597349)) (node (lf 3359007) (lf 9002947946860493013028) (lf 3359007) (lf 3359007))) (node (node (lf 10182981059645083369476) (lf 1134999474738790440) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 12819226783) (lf 9297969755648862617644) (lf 12819226783) (lf 12819226783)) (node (lf 7315693645) (lf 1107976778201088038) (lf 7315693645) (lf 7315693645)) (node (lf 3514795) (lf 9076861061328427384936) (lf 3514795) (lf 3514795))) (node (node (lf 1368103) (lf 138548129792078) (lf 1368103) (lf 1368103)) (node (lf 44535388872717) (lf 900819986267308086) (lf 44535388872717) (lf 44535388872717)) (node (lf 136905641074869) (lf 1071984265065775208) (lf 136905641074869) (lf 136905641074869)) (lf 117660831580246)) (node (node (lf 1062952877763674276) (lf 7527091322972686172188) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 1843413) (lf 138001997414408) (lf 1843413) (lf 1843413)) (node (lf 1153060609606975724) (lf 1107999865461932040) (lf 1153060609606975724) (lf 1153060609606975724)) (lf 918841537642201128)))) (node (node (node (node (lf 1335429) (lf 1008913530458210348) (lf 1335429) (lf 1335429)) (node (lf 4362461225) (lf 9298077833243826683932) (lf 4362461225) (lf 4362461225)) (node (lf 1024097) (lf 738675560435449868) (lf 1024097) (lf 1024097)) (node (lf 141304359002305) (lf 1153052356020912142) (lf 141304359002305) (lf 141304359002305))) (node (node (lf 95117487743109) (lf 1135030259721961539) (lf 95117487743109) (lf 95117487743109)) (node (lf 2056381) (lf 7822239234749645635624) (lf 2056381) (lf 2056381)) (node (lf 7047274567) (lf 114359611818006) (lf 7047274567) (lf 7047274567)) (node (lf 3391797) (lf 1071971067906097208) (lf 3391797) (lf 3391797))) (node (node (lf 157234323775502) (lf 95667175931950) (lf 157234323775502) (lf 157234323775502)) (node (lf 117111747289221) (lf 9150593961442522431532) (lf 117111747289221) (lf 117111747289221)) (node (lf 8523735087) (lf 891820488761327684) (lf 8523735087) (lf 8523735087)) (lf 3506553)) (node (node (lf 1384489) (lf 7822131141761518780444) (lf 1384489) (lf 1384489)) (node (lf 1504262753983447054) (lf 8265105220901695832128) (lf 1504262753983447054) (lf 1504262753983447054)) (node (lf 113039213249465437307715638) (lf 140753461534830) (lf 113039213249465437307715638) (lf 113039213249465437307715638)) (lf 878297595318222876))) (node (node (node (lf 4630585349) (lf 900818886352863267) (lf 4630585349) (lf 4630585349)) (node (lf 1482805) (lf 7527028273677414498334) (lf 1482805) (lf 1482805)) (node (lf 17248821457) (lf 1107970729880502284) (lf 17248821457) (lf 17248821457)) (node (lf 3227907) (lf 1044949469739221014) (lf 3227907) (lf 3227907))) (node (node (lf 25840603750411) (lf 963856091828633628) (lf 25840603750411) (lf 25840603750411)) (node (lf 4094074925) (lf 918826688195428392) (lf 4094074925) (lf 4094074925)) (node (lf 15503777959) (lf 1130512369127571492) (lf 15503777959) (lf 15503777959)) (node (lf 3506497) (lf 9076843027138708570180) (lf 3506497) (lf 3506497))) (node (node (lf 1843393) (lf 963870385479794742) (lf 1843393) (lf 1843393)) (node (lf 1646665) (lf 900815588220796974) (lf 1646665) (lf 1646665)) (node (lf 909393) (lf 936857584546742342) (lf 909393) (lf 909393)) (lf 92369916657704)) (node (node (lf 3825541129) (lf 6641602571436743295004) (lf 3825541129) (lf 3825541129)) (node (lf 123159329734800) (lf 9371954907919625748556) (lf 123159329734800) (lf 123159329734800)) (node (lf 9372063017957162926262) (lf 90163711868936) (lf 9372063017957162926262) (lf 9372063017957162926262)) (lf 1008892084880957468))) (node (node (node (lf 2617368583) (lf 1135012670153392192) (lf 2617368583) (lf 2617368583)) (node (lf 65424767508519) (lf 7896071241543333707806) (lf 65424767508519) (lf 65424767508519)) (node (lf 1990887) (lf 1130534357884059662) (lf 1990887) (lf 1990887)) (node (lf 3244301) (lf 140748494667812) (lf 3244301) (lf 3244301))) (node (node (lf 783713206178758790) (lf 1144001176435408926) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 4228309039) (lf 9298167911833444024360) (lf 4228309039) (lf 4228309039)) (node (lf 1117020816129196200) (lf 891803996086911014) (lf 1117020816129196200) (lf 1117020816129196200)) (node (lf 3457353) (lf 1153052359779008582) (lf 3457353) (lf 3457353))) (node (node (lf 95119098552453) (lf 1117002668415320136) (lf 95119098552453) (lf 95119098552453)) (node (lf 128107132035271) (lf 7527172400960118521908) (lf 128107132035271) (lf 128107132035271)) (node (lf 68727597867061) (lf 1062963871671484496) (lf 68727597867061) (lf 68727597867061)) (lf 109960827043907)) (node (node (lf 15772016811) (lf 7527055294175667142684) (lf 15772016811) (lf 15772016811)) (node (lf 188022327394326) (lf 10402037768) (lf 188022327394326) (lf 188022327394326)) (node (lf 16712130793) (lf 17180327944) (lf 16712130793) (lf 16712130793)) (lf 1116999920575774750))) (node (node (node (lf 1006739467) (lf 1008918479804039244) (lf 1006739467) (lf 1006739467)) (node (lf 35737953558569) (lf 6715398561528040243240) (lf 35737953558569) (lf 35737953558569)) (node (lf 7315693605) (lf 138004279394324) (lf 7315693605) (lf 7315693605)) (node (lf 3522847) (lf 9076861023945032040484) (lf 3522847) (lf 3522847))) (node (node (lf 30238650327047) (lf 819749699845537836) (lf 30238650327047) (lf 30238650327047)) (node (lf 1441187619047702584) (lf 9297978762848117375020) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 139104127639757) (lf 107762541953080) (lf 139104127639757) (lf 139104127639757)) (node (lf 3342691) (lf 9076870070726705397868) (lf 3342691) (lf 3342691))) (node (node (lf 88859811120685952352403462) (lf 1008923973939626070) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 130306155323589) (lf 8265060179407863906358) (lf 130306155323589) (lf 130306155323589)) (node (lf 134705544077493) (lf 1108013062084804712) (lf 134705544077493) (lf 134705544077493)) (lf 123158389719136)) (node (node (lf 1062952877763625100) (lf 9371765730346996776988) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 16711950537) (lf 138004279394312) (lf 16711950537) (lf 16711950537)) (node (lf 1139548161054703804) (lf 140753058463752) (lf 1139548161054703804) (lf 1139548161054703804)) (lf 1134999476013858856)))) (node (node (node (node (lf 1335431) (lf 1144008874291871788) (lf 1335431) (lf 1335431)) (node (lf 368681) (lf 8265096193911231774748) (lf 368681) (lf 368681)) (node (lf 696349) (lf 882790748511567884) (lf 696349) (lf 696349)) (node (lf 141304224751841) (lf 140751447654420) (lf 141304224751841) (lf 141304224751841))) (node (node (lf 112711552868493) (lf 1144050657881211000) (lf 112711552868493) (lf 112711552868493)) (node (lf 2056383) (lf 9297978760649094119464) (lf 2056383) (lf 2056383)) (node (lf 7986798663) (lf 130852286480406) (lf 7986798663) (lf 7986798663)) (node (lf 3178809) (lf 140753058463800) (lf 3178809) (lf 3178809))) (node (node (lf 1302685) (lf 1135002773273673774) (lf 1302685) (lf 1302685)) (node (lf 8412670172895966150788) (lf 8264952088618760306734) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 140203773452463) (lf 1044942876092203076) (lf 140203773452463) (lf 140203773452463)) (lf 3416479)) (node (node (lf 3825541159) (lf 9297870667660967264284) (lf 3825541159) (lf 3825541159)) (node (lf 53331750412361) (lf 7822338331533634011208) (lf 53331750412361) (lf 53331750412361)) (node (lf 140204444672215) (lf 140753864188020) (lf 140204444672215) (lf 140204444672215)) (lf 864780749122306076))) (node (node (node (lf 2483200005) (lf 900827140072210486) (lf 2483200005) (lf 2483200005)) (node (lf 64324987297813) (lf 7084324430306089467934) (lf 64324987297813) (lf 64324987297813)) (node (lf 843877) (lf 85221680791566) (lf 843877) (lf 843877)) (node (lf 3350935) (lf 140753863868438) (lf 3350935) (lf 3350935))) (node (node (lf 9961448981879698046982) (lf 1144000076923781148) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 12953559197) (lf 9150503887250951602216) (lf 12953559197) (lf 12953559197)) (node (lf 8121032745) (lf 1130533259848810532) (lf 8121032745) (lf 8121032745)) (node (lf 3195205) (lf 1153052359644790852) (lf 3195205) (lf 3195205))) (node (node (lf 319523) (lf 900825488254632000) (lf 319523) (lf 319523)) (node (lf 57729796874311) (lf 1008901980485697582) (lf 57729796874311) (lf 57729796874311)) (node (lf 860241) (lf 1062958374113345606) (lf 860241) (lf 860241)) (lf 107213927612460)) (node (node (lf 128104447402149) (lf 7527046286976412385308) (lf 128104447402149) (lf 128104447402149)) (node (lf 14295916691) (lf 1144037459110920270) (lf 14295916691) (lf 14295916691)) (node (lf 66528440393785) (lf 1098968476816801800) (lf 66528440393785) (lf 66528440393785)) (lf 1134996726765027356))) (node (node (node (lf 4765048839) (lf 954873085252239432) (lf 4765048839) (lf 4765048839)) (node (lf 93696104730989123407855638) (lf 9150593953745941037086) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1925315) (lf 140754333843470) (lf 1925315) (lf 1925315)) (node (lf 3293455) (lf 9076680879959936892964) (lf 3293455) (lf 3293455))) (node (node (lf 14026940557) (lf 864783497096069160) (lf 14026940557) (lf 14026940557)) (node (lf 8523341871) (lf 6715398563727063498796) (lf 8523341871) (lf 8523341871)) (node (lf 16040960235) (lf 1044926383417786406) (lf 16040960235) (lf 16040960235)) (node (lf 3424599) (lf 9076843033735778336848) (lf 3424599) (lf 3424599))) (node (node (lf 125905424130181) (lf 954875280852942924) (lf 125905424130181) (lf 125905424130181)) (node (lf 15638012101) (lf 8265105214304626065460) (lf 15638012101) (lf 15638012101)) (node (lf 139104933028083) (lf 1098992668690514000) (lf 139104933028083) (lf 139104933028083)) (lf 112163273441356)) (node (node (lf 7315234853) (lf 8264925057125391384604) (lf 7315234853) (lf 7315234853)) (node (lf 15101255893) (lf 90170355646472) (lf 15101255893) (lf 15101255893)) (node (lf 17249018089) (lf 1107993268392067080) (lf 17249018089) (lf 17249018089)) (lf 878296496611885096))) (node (node (node (lf 13624254603) (lf 123151745400899) (lf 13624254603) (lf 13624254603)) (node (lf 66524816023605) (lf 783718699374067752) (lf 66524816023605) (lf 66524816023605)) (node (lf 15906709733) (lf 138004682096660) (lf 15906709733) (lf 15906709733)) (node (lf 3260709) (lf 8560181054193896308774) (lf 3260709) (lf 3260709))) (node (node (lf 10256777044238822162438) (lf 94567664304172) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 581699) (lf 8265006130714777223212) (lf 581699) (lf 581699)) (node (lf 139104127590573) (lf 114359611818040) (lf 139104127590573) (lf 139104127590573)) (node (lf 3342697) (lf 1153056760912593012) (lf 3342697) (lf 3342697))) (node (node (lf 100616656707719) (lf 1117015862554853472) (lf 100616656707719) (lf 100616656707719)) (node (lf 1062963875027697860) (lf 9150593966940080570422) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 9150688575524852891828) (lf 1071986464089030764) (lf 9150688575524852891828) (lf 9150688575524852891828)) (lf 138549405024380)) (node (node (lf 7449468943) (lf 7896071240443822080028) (lf 7449468943) (lf 7449468943)) (node (lf 1117015867253227720) (lf 138004682096648) (lf 1117015867253227720) (lf 1117015867253227720)) (node (lf 210015244632126) (lf 140753863868424) (lf 210015244632126) (lf 210015244632126)) (lf 810742501865848876)))) (node (node (node (node (lf 1597579) (lf 900815587818102830) (lf 1597579) (lf 1597579)) (node (lf 1466419) (lf 9298122869240100470812) (lf 1466419) (lf 1466419)) (node (lf 17114603743) (lf 1044920335097200652) (lf 17114603743) (lf 17114603743)) (node (lf 9482770506747171569856) (lf 140753863868436) (lf 9482770506747171569856) (lf 9482770506747171569856))) (node (node (lf 112711552966797) (lf 783712106733486108) (lf 112711552966797) (lf 112711552966797)) (node (lf 1400987) (lf 7527172394363048755240) (lf 1400987) (lf 1400987)) (node (lf 16577798375) (lf 17181138966) (lf 16577798375) (lf 16577798375)) (node (lf 3359035) (lf 140753863868472) (lf 3359035) (lf 3359035))) (node (node (lf 12953313425) (lf 963869285968166964) (lf 12953313425) (lf 12953313425)) (node (lf 98531217785703672605851654) (lf 7896026214343152943150) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 139654017663150) (lf 1071964473856475204) (lf 139654017663150) (lf 139654017663150)) (lf 3473791)) (node (node (lf 57728185999399) (lf 7084306414808068325404) (lf 57728185999399) (lf 57728185999399)) (node (lf 5436448841) (lf 9298167929425630068808) (lf 5436448841) (lf 5436448841)) (node (lf 140204310421687) (lf 127550328307720) (lf 140204310421687) (lf 140204310421687)) (lf 918820090991370268))) (node (node (node (lf 13221601413) (lf 1116999922186387510) (lf 13221601413) (lf 13221601413)) (node (lf 103366241173668) (lf 8264916051025648255006) (lf 103366241173668) (lf 103366241173668)) (node (lf 843811) (lf 85221681070094) (lf 843811) (lf 843811)) (node (lf 3178761) (lf 8707610890496253411364) (lf 3178761) (lf 3178761))) (node (node (lf 96217938927759) (lf 864777999537930270) (lf 96217938927759) (lf 96217938927759)) (node (lf 16980091061) (lf 1008898681950814248) (lf 16980091061) (lf 16980091061)) (node (lf 136904835915945) (lf 1107975678689460260) (lf 136904835915945) (lf 136904835915945)) (node (lf 3342661) (lf 8781587036667273412678) (lf 3342661) (lf 3342661))) (node (node (lf 1400995) (lf 963875883037933632) (lf 1400995) (lf 1400995)) (node (lf 44535120437257) (lf 9150593962542034059310) (lf 44535120437257) (lf 44535120437257)) (node (lf 16577896691) (lf 1098987171132375110) (lf 16577896691) (lf 16577896691)) (lf 107214061830190)) (node (node (lf 127554691580068) (lf 8264916049926136627228) (lf 127554691580068) (lf 127554691580068)) (node (lf 1744981) (lf 9150593984532266614870) (lf 1744981) (lf 1744981)) (node (lf 1693419988264583224) (lf 1044926379994693640) (lf 1693419988264583224) (lf 1693419988264583224)) (lf 1144021518205829148))) (node (node (node (lf 108862792384647) (lf 1117002671837872200) (lf 108862792384647) (lf 108862792384647)) (node (lf 1107989974220161190) (lf 7084324435803647606824) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 1597603) (lf 10402332692) (lf 1597603) (lf 1597603)) (node (lf 3162391) (lf 1153030367264423972) (lf 3162391) (lf 3162391))) (node (node (lf 29139004465171) (lf 954855489643642920) (lf 29139004465171) (lf 29139004465171)) (node (lf 17114341567) (lf 9297942734051098345516) (lf 17114341567) (lf 17114341567)) (node (lf 9224444023324234301610) (lf 1071947981182058534) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3375457) (lf 9003083079038570184784) (lf 3375457) (lf 3375457))) (node (node (lf 8412526040113757855906) (lf 1135019265948090444) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 13758980235) (lf 7527136373262611120182) (lf 13758980235) (lf 13758980235)) (node (lf 139104933028069) (lf 140751448268880) (lf 139104933028069) (lf 139104933028069)) (lf 116559172468820)) (node (node (lf 130303739125925) (lf 7527082315773431414812) (lf 130303739125925) (lf 130303739125925)) (node (lf 1761481) (lf 16844783624) (lf 1761481) (lf 1761481)) (node (lf 2056427) (lf 1107994367903711240) (lf 2056427) (lf 2056427)) (lf 864783498371137576))) (node (node (node (lf 42333143932933) (lf 1008922871206674499) (lf 42333143932933) (lf 42333143932933)) (node (lf 11511308765289750364200) (lf 6715425583125804515368) (lf 11511308765289750364200) (lf 11511308765289750364200)) (node (lf 16443613413) (lf 17181925396) (lf 16443613413) (lf 16443613413)) (node (lf 3211559) (lf 936856480001851448) (lf 3211559) (lf 3211559))) (node (node (lf 1269899) (lf 1116987275252531244) (lf 1269899) (lf 1269899)) (node (lf 1728707) (lf 8265060173910305767468) (lf 1728707) (lf 1728707)) (node (lf 1135037413930598572) (lf 129752774836280) (lf 1135037413930598572) (lf 1135037413930598572)) (lf 3178869)) (node (node (lf 127005875364007) (lf 1144052853481914492) (lf 127005875364007) (lf 127005875364007)) (node (lf 1062963875027648652) (lf 7822338327135587500096) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 66528440377399) (lf 1108015261108060268) (lf 66528440377399) (lf 66528440377399)) (lf 711654507528044572)) (node (node (lf 855780147877691534) (lf 9371810766343270563868) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 1826971) (lf 138005219033096) (lf 1826971) (lf 1826971)) (node (lf 140204310388959) (lf 8781587004781436207116) (lf 140204310388959) (lf 140204310388959)) (lf 900827139401121836))))))
set_option maxRecDepth 524288 in
private def p29368 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x91406d8a811f92039a13ecac504f920be7348e610946092c2d982f702e239ac4178e670a7e40342d3482f8a922b14708824501b64074073882f1f930f041ab8e50958b08d4708485d826e126c0b640ed850216cc025901700ca191c36e86850c921a9436586410e2a18ac17b8e231fda39a47e48e3b026e126c0b6832102d603b40f881f3000e381403680c90232033a376c5d71cd50a061408e690096405c03286490d4a1b2c17b901885031bb471d804b202e019432386dd0d3a192435286cb0b9e3f241258e4705020bb442e84931cca39ac21985f90c452176025901700ca191c36e869d0c921a943768e3b1c461b2c2e78fc91c8e092c13f863f0e26197c32087150c560bdc7d6885d15520fac1f88ac508162b3242ec22f1c8e092c2e781711c22036c11a901d1cce217423c853f07d615da80ec0f3000e042403680b1019e38127e4c4a31cd63f2480e84931cca17e4791501d85ee0c841e485ab201b17e480646ed8096405c03286490d4a1b2c17b86ed203739a480ccfed1c45405e0158e108ddb126c09b804b0b9e01a432386ed0dba092c342816c8ddb127c3765011826e09340b690110cf940560f9816a9f930bdc2d68fc9079239942498320a0270bdc09b849b02da0c8412583c90b59403e0f880ce8ddb126c09b82f70c82192432387150d4a1b7437686cb0d0a0c840b583c903e2403c2d650118e2618fc034500f88aa14ec28e844109aa3992806c5291cc93f7e12685bb046a1a5c7ef500b8012006424283c50629402631f8066a00f1b743425005805e0c12801c465097540060fa816a9fff13fc7fec4550ae13fee73485ab0bf239aa7fcc5a90a2a11827fbc05d1e8d3fd629f848508c13fce17a805506660f2c363cfed0d8e03da7f8c2531fbd3fbe1978349097611a47284dfd805a00a46fe46c79fb21b1a7f6c49707960c827f5cfd300961bd47f4c06704cb1b74323426384c60a441324fe788f217542664f89826a3e227f2c571044e141a7efc1371fbd3f8e0f880cc8e071a0432ac7030ca93f867d880669fbf1244029816c864b0bec1924fdd826e036c126816d1fb703dc3418fd98df219827ebc05b065109260a9824584920a241224f3180ba3cc27eac3d3064915e61aa847b098d15d62cc8f6882bb04ec01e815c8a0f15e422385748a07141c22285029fa7123c25d4fd1891205927e7c53f0ae5076e170825c829304d401981db029116be29f8fc88b5716ac22785ae9f9b0b747a146a38e460a1435986a29f97095c38e86938e1a1a4a7e4c4a50bf216a27e3c07301453f1607f80f901450ed61da85469f8701cc0634fc1892e012c7dfc31f1f5601a27d6c04b1f593ef6127816c9f77005c2304fb989360c7e17b831e9f6f088c1524fb5851a0a7c0f24fb3827a12a42304e778092012c73b4fb18a3e18fa7d0c3391f413ebe03286738ce63ea638a86408d1b1c0c3464fa19f423ea40324fad85ee0c7c0328fab8d823ea6389863e9f4f0d0c19b8be69f4b0e6c46e4fa39a0a08c463d454188c217742a084089f430bdc09b867d0d8205b42c383209f3f0d5c2634f9d893a1322385c2ab05dd18e631c870a9f370bd41824f998ce23e5e38986c09f2b101c1bc4f93849e2a2a7c8c13502913e3e0ff851c9f1b12742634f8b85ea11a419e83049f1308c4235803702951a5e13f867d0e261a5a7c3c56d0bd502ae21282eb0c0d029e053800b01553e162ed84210b4a18127c1c2d5016a043a7c0c5690ab611827bfc5d90ac217ba7bec2df0c0d3dee1e88f798dae19a27bbc39b0a1a3b822f6c5d90bd617b429f847f08c118b6003862d0c553dd626e836087f3176c2c8860507f2151a7b9c7190dbd3dc617486089edf11ec1884f6d88fa06dc2654f6b88d605227b4c2e50c053d9e1e9832a9ecb04047b1c42902653d8623c84c89ebf08ac1524f5d8446097a34ccf550d3118262ed86088d371be434d4f5b85f204ec02080248e030acc09946338c661c02627cc4f189a10227acc48900820c4a7abc6dd0d793d5638a86729ea70d3c33dc4a11e9d18de31b867a80f303fc03c4f5185f60c9a7a7c2fb06513d3625782009e8f0bec7a34f45829e0092333cf450ccd3d2e28482049e930e2c785c63b0cd51b4e78586d29e8f12bc194418d827a06327a2c71b0dbd3d0e0e482049e830bec1964f3f827a12bc0c64f3d8c22184c3058b929e771ae4327c7030c9d197632e80e68da31c6c3684f3981ce1aec79bc6f90cb93cd62ec85ec9e671c5435b4f31895e062a36ac71b0da918ee31d86d28db31b9c36c46d78c721b5a797c6bd0dba19e2301c5db0c053cb635b87150de53cae07d80ff018d3ca6109890a9e4f07241004f25893e131a268c4430b51133e267844309a13c8e22784550a313c8622184450a311bee31d86fa9e3f099c78ec29904113c6e09f814105493c660e481ea8e2f176416184fb0bdd199638b86649e2f053415d81e48d1f1c5c3474f1585fa0bfc2044f13813a05640f64f1184463c3e0e482bb05493c3610c88f28dd7252c05a88c08d63088412b45218ce2147e389867c819b147c22685208197032c00980cc8c7b18f435846298c521bac2204f0b8dfa1c7a345c6fd0d153c263538f078e36199a782c50d1e070b64780c5f71dff043c77ec7210cdb1b9c33647198e361c6277dc2bb03cd3be638c871b0d4d) (q (ReplayFast.packedGroup 6 0x3fca562c4ab1fa91bde01780668d830424099430785ea0c1a0b6c13702d91ade15f82a48cb717e42d3464788fe2b121a4c02b00cd0cb609b900081db0cb41f0832d0cb636c470883f50056391c17d80ed0366388c0238647068239441a4832b094e3fba323c2fb01da06cc03386470dba1a1429686b71cca129c19546b781da017402d8e3b1ff63812196cdb101da0cb4197865b1cc206cc72386b707a639a471185b904a22a547fb82628d6f36c4076832d06823944197865b1cc206cc7088e4705f603b47118349065612ac2578e6904c616e41288a94869303b402e900b1c763f7c733432d9b62398432d8e111c8e03b40d98e6b1c4600ac07681b3008e019c32086490e2a1a9435b86f7065a39a42dc834915510cb601580ed0366011c03382fb09561b0471d805d06590d2607681b306923f74728836305ea11a480246c181da124432386dd0d0a396c3604ffb89224052735c3df07a62aa42dc8e689cb7016c7a046c1a02a381232dcdb11cb6196c711804b01da0cec17b86c11fda39a42e68e6a8cb7196c72d4e6388ce16d47e9465b9b62012c076833b091e0bdc0d986c106420f2432d86470dba1a147318e3b10ba092c723813702d607d4732806b1ff5398e17b901b095a398a32dc04b01da0cec0d9865a9cc703b4299852d1cc639ac732902f89ae405e2fc85189fdf14b47324f2d9e5a3f4a7eec0ed091a3fbc2da85330a5a39ac7338e631cca11fc7edc4d71ec3178c27e4e6181da12c40e146c181da0cec0d98f610d811be67d880608653128417d83288ddb014c7ee40ed9cc21bb40764329865e0ca2076d0171c76391c6d880491cc240bc23c8e6701da39a47ed8e1081db03b473086f909420bec1978fd4a05f1be480b8e61094203b419781b9099916360ce8049093216dc2c650179cc21be425082fb01da0cbc02e83289fb708d42db86968df31be43768e609f3f11c41e085548d2f0674127869700d5194638986508e37012c06d825307963f6c42e46f99cb61c6c6d88e3b1c8e015c076832f1cc20cd40dc8e5108f6133424f8e690df2388a38dcdb11cc2128c7cf80ec8d3f1c6c34f82848df309441e59017035e384406d80f700c2198633086f90c893e7e19a8e5101eb11ec7cf40ed81da03d402e805b1c0a36c40218e3b1c8e0674711824d205d4036250900ca05f04dc0f980011f6205a207ac0ed01ea398280ac13703324052798c53f0b4d1b1e23b80688d77124c1c3831e8cbb02d47d640f59b62396c71180f51c8e010c80b835707ea0f7c1f58e511e62405c72382f70086128c70880db0cba39a41e582510d8d19767088e47206240bc35d8e670df208d41e0865ca06338448178e6708e20f04183502f88f214fc2bb85710b5a088c15f823e9ec31c4c31f865ba02e019a07acdb11c8e396c07a865a9e6338ec0ce865f80ce3ec4315465b8086388c32d8e3b09460bdc80b8fe700c6399c32086490e2a1a9435b86cb1fda39a42e784cd08c611ec7288f61060d196e0ce849b202118ae126885c81eb010c71182f7031e36c480b80670c921a943658fed1cd2173c31f87130cbe191c36e86850c821c5432d862b1c8e384406d8f3101ce0efc8178321063a03d421f849b000e38ec05880591c0940be0c7804307920fdc08e812d118203c4493885d02ee38ea798c5cf093e08d47338479098d03b60768db08e0b04f4798458d80d614f42c687050d0d0c5617c83148d8b02e432a86c4a05b111428e502b8e26197a80cc2f9007e4062035c13700d540a606d80f6a04f11442298024a00f0bdc1298fed10ba401c36450258096019a80fc64100cd407617d8477007e0d2c80cc3750625403623d900c9ecf07c4064425b85f6127c1a88f6681db3984076901f04b5404e25184c88cfb19f4389863f0001096e376825a8e0f146421cc59108c1096e13e843884b3096412d82a4887310ec21b8e5b009610e4251849d1c76399480b80650c8e1b7434290008873396c8098e69009610e438350139cb6012c2318439086e405c7d680650c821924323863f0e2a1a9436e87130c561b2c342865f06420f2480c8e3b202614fc80e501988c6132480b84632032407673384711f3e394280cc43b087214fc2d6824b02e2388c80e80db1c211c1e80b80650c921a94365901881db407c07647058d4a1c1a2c7c49705ee3fb41e586c90b1e1b7438246bd88ee063c264418b827a062a319c6330d79408e3208062a04312841a5847b0999407e0d78e4681db398413e80ec9f7b04dc024806b89323ef2034c4d70a010006034800100d540361a584c6860b0bd4017830681db03b41828e3a9ffb135c28e43059c8e396c24d804b2022388a076ce610dda398425180ed1cb6012c17b8477202e019432087150d6e3e7c728830708260c127e4c1d10a013ea67fe84fc9ec30f047084ac58a7e178c2b840ed9cc209f4076482f839e0a9234ecfa90d6d0a0609b849904a605b213ec4a105f60d4419440ed9cc6396c7238e610096405c03286470dba1a14076824b10ba38ec25182810b66192435286cb05ee388c7f68e6904fa124c7328e6b0bf203340b88f21099109f60258e61202e019432486a50d960bdc7118fed0c8e1b7434280ed0496217471d82810c7e1c4c32f869d0c821c5432d862b1f5a0c841e48e610946092c2d9882f1ec2399c13e82771c22) (ReplayFast.packedGroup 6 0x11401790a988d2424e03286411e66424a853cdf1078a3bc470d84670b7600ac38650a59be239841a98edb1c360e0c0158faca14711ac83250a18912010418b4f3f80ee3cfa83acdf1065e0cd483a84ca88ab11542228576a13f00a40228064a13b0f1484dc0410629422603386411eaa4192073c0e70295413e1b18f9a9ddf0d1c84a40f381e6413a6c0c46921250eb621883ac8cef11ec1aa909481e719dc8348eef1be236046bf90891d92012c0799053066a380c75980291c36137c320863f1eaa147c1968e7b00b2427473781d5028e08c474d44df9be2380c014806081e73bbc8448ec9092637c4025906901e63acc23d84df1cf607d47ac816b1db61a141aa8265212a01940148e0289bf03cc7598eef21123b242498df1009619dc8348d811afe016484e8e6f213600b426f8edaa13b0104826509b88f60d5484a8e031be239bc01680650c823d540ea814721333a6c84bc2311c35425601f86ee81e73bbc8448ec9092637c4025867720d200bc7d680650702190431f8edb1e66147c815832d1cf603cc737847521270c1c209c4131f3503ce02c84a31be2012c6c08d7f209a06dc005818b1c36092c71a80db01e6042406a80c6a09b06dc826432d892a0cb2844ceef0cee41c484446779c1a19dc74d50918c7e018233bcdf10cee42360158e1a8cef19dc7018df11dde0114834908b0c8218fc7aa851f1f2e424473d84a321263b248468e691dea39bc847907f1de1424e82986baa1231254372507f846641fa847c4790ba2131a846ceef069e42262978eda8cef37c477781f7008a41a4014806f211618fc32880b9070a0e1c84486771db5422e0308df0a11337c402290691dde0e1c764867b00ba018473d863f092a147c372508784ca0182842c363210711d47cd50818a3e05b471a5071894241c283fc47302953f7e23a8fdea0fb124c01484df87023eb21aec35d09bd41ee11182608d331a6413f4677869e3b22073c67701cd414e6f89053066a00fc759507988620ec283bc5d11de941d623d8eb2a0e701947d8816aa0e30d3c7b7506f86960c4a836c4af031141ae7d5831ea0a737c41978339066a414a833c04520cd41a674d81af1be1419e35d8fab9f56018a832c03303aa3e42831c0390462052a0b6c053049a05b2830c48702c5417e2eb8ef4a0bb088c1708260a0b7110c7a7505985763c6282bc09706fd415623e8160a0a73b6c759847b0ddd413e8278ee6a0a311d47c88f2f060d413e2968eeea09b128c23e818b0312058c7118160a09712240b15049852607aa317c64f0c5d3cde24481608cef3cdc33b5047886a0ec2822c5371db5410e24881a102d53ee62fc8fb89eb3126c02b81f507023d627b3c49b00ae147c7b3816a9e5b11a47968fa0a08307f4254818c9f1307f47c4503f85c6098281ec0db01e540ee2ab8460a0730b6c17946c580a21aec0fb86c4a06f14dc0765035844608fa819c4ad031140c60e78460a03707dc4875019832e18aa79dc46d00de00d40ec80851e763e6a80ac49d08ee13227c5c3651f1540462e88f84a00f0b941525005820204ca7e8c04f1fa1400629f85c50cb53ffe26b86dc9ff7119c2dd84ba9f4300d47d04ff988e20c1a7fac1f302d53cc624f85c71e6138f671e8e49033638e27f9c4371f353816702831e9fdf23741cb88e29fdb12742654feb884a0452657ccad195e102278fc2e11e3d3f7e1b38f9a9fbb17541e34fd7809e07cc248816a8657129c1954fa186ce3e2a7accfa11eb13f5626085cf0baa151c2304fd19efa126c0f98fa09f733c8c32d470381721c0c0b54fa18d961a1c0b54e3d8362065c71e4f89895206227c3c5d701e93dae257832a9cb702bc316471589323e82389c4a51ff11c3619d8fea8dfb0674808469780921a5a2c7c0550b1d1bbe17c8e5a8dcf01147fd458d849e1632372c04920291b7617c8ff48d9f015c80346c985ee3fb2315c0570c551ace09a8f6a8d4b17647c34147826a051a0a5c13502950c0e17a830286130bd4184416f826e05ba0b4c13702d10c8617b832082d704dc0b5431d85ee0c72191c2f70645191e2e286468d2b1acc34a466f8d6619ba350c6e70dc918d635286348c931a9432446918dba1b2232bc6dd0cad1a2637e86ce8c9b1c3434846318e2a1932313c7130c4d11063778440850b1a8414241c78d12071a003c631000d18be31780068c4f189c00346358c6a001a7c2c5e308fe3ffa7bec49b00ae3dd61c1831e8d77014435d485d80ae21727b7c2fb1fad3db609d8fd0876b17741da414988de05227acc0571f713cfe17e8f74835706ac7c44f118bb63df2735c2f91edd39a62518f6c81bb03f406e45478bba151a300c5db0c0118162ed86048c0f176c3034189827a06220c3c13d030d0d8617e8360820f03e40834165827605920b1c13b02c5057e09d815e82c304ec0b04185827a061218bc2f9062d137e2ef84de8bd717642f545e98bb217a22f3c5d90bcd0cae17d832a845b050411643bd85fe0ef208ac0fb022917be2ec85ee86270be4189431185f20c42733c2e51f0902ae2ed80aa9ccb017479f4e6185f23d6272dc3710625394614c829304bd07be31185610c4107a60f4828b03dd0c9e17d83c9064d391e2538f4e9c77120480c4e2385c23c42343c6a50d0d196e252865a9c23129426b84609c0b18b43614db184a2))) (q (q (ReplayFast.packedGroup 6 0x19e40258fe8a1cf075c237844905f60be4254828d00660dac68785331a2e13a469588150bde42dc847818f065e2f84872c04b2111438622482f921c20764401836b195605840db90e38a66345a870cc0f02c206dc3fac533183d1fce07e80ff0fea1fcc01250df83ae303a352c2bf0d4943760b881c0a1b71a4c35550d9827e04f40ff50d7839a081286ac2f905fa0dda2bfc55d0ad611822a5c57f0a9616fa333c6670855434e242831521a3026c08350cf87620dfa754cea91bc60cd475e4f3f858a17aa5b6cf3f08110a4e0b981b8840f165c21086048407081c149820296a305c413145a58b4a09825a3cb6d16a209c45a34b6d84ee09a45b650cd82e2432e7288200a1930ba430350c785723cd2862c2d90bed19363268238a187120c0b046a38b06088435185f49e9702b47a550c18906057a85fc5990c0942f61628f34a177158c2f550b582fa076a846c2cd0be942060a68225047d021e0478086a0d307241748204a0bf0b647735053829a08fa043c087004941160a681b8a07b088c1214f6782ce0952088c2d101e2161c08882571dff1a4c3344ef58952061a1dbc3b701b93bc631e87109dcf14342fb4edb8b0217d2764c14d1d66178c0f34eb3829a090274dc549048539ee02c80249cdf025c0f54e3585b23bfc2fa4e2589560c92369c6d30711144e28985f69c3717dc369838c9c070a640f34df18b7e18e438e43c3878610226dec58b0be936a616985830be9368e2bd82608d3305c40ff468388fa057a029c68300a6015c02a8da280a71a0c6de80531b511a0e023804900963892335c47520c915e60d1906489bf41fc119869888c711e485b41fb808a0182079d07520c501b674d84630cd6380c079862b03f601b424e90691be2019c3208f5520fe3bd477844638cd6380c07984630c5642bc76481fb00da12748348df120a60cd419c8eb31db615e42ea8e9b1de241fc33c826509bd19ae07984630c5642bc764806d093a37c4335833506723acc76d905f0af119ae03686831cde3a6c07984630c5642bc76481b71cf6380c0fd90690cd642ea701d08d1be118ae03683570c551ade24d816a8d1715dc2b882230d6d18ae6f88eb3005e118c3158ec90d16016473d8e351dce18fc28f90191d351a2e759862b1d9237c4017832f03f641a4231868b1cde11d48448e0300e63b9c31f80d120d2118c70d80f29dcf0cbc0fd90ba9c373d9c06481fd1cf51a2e759862b1d9237c4017806d0d060cbc0fd9069036e42ec73d8e9b0cd718fc24d90808c570d4403641fb83f637c2036cdf100da07ee0238e3480db3b9c0368ec9208a03cc231834d215d01b66f8908d1be23b9c19d846301e642ec31f851f205638d403690431cf607f40fd824b08c6386c81e8109216a032a036cdf11dce0cec85d863f1c6a147c834846301e601b412581fb1cf618ac74d41fb80b24102036cdf11dce0cec85d863f1f2e123c71a851f06420c7c815864105ee41a423180f30a12217473d805900da40f470d406d83e202b40848f8301d60b54067866b00da1a2c316813903f542ee83480671be142e60168faf214541d633c900984ca0002341d0751be203cc2318f891cf6012483486831cde00b403286411eaa402485790b91c06419485184751dce0d2c75950b9a172118c804805b00e6034406450b9a0ea37c407984631f1239ec02490690d0639bc01680650c7e147c80490af03e2410c1a88ee6a01341d46f886831cde00b407984631f1239ec024906920123b2407984631f1239ec24d906921023a6a85bc49d0ba2132283ac46301e637c419790af1d920cec83a8ee6a15f016c723507581e6127483a468381e637c434190af065e391c764833b1dce127423e84caa15f1a0c07990af1d92129c7238f4187be3d027fcc3c11ff142d629b80d51db542ce799802f1b011a0e231805b1d9237c43418ee7067642ba858c48906a64252857c0f308c63e2473d849b1c6a37c402486fd1d351a0e07984631f1239ec02d8ec91c6a0024834847d02c608bc74d862b049a1a0c34d827f0b663e727c4c0591f1142b60378169213702dc84cc0e90c591b9e31f851f0dcd425e3248000a11700f40b04e5b8c7e40ac28f8641026e05b412680db087a05a472d903c9c1b08c40a344639c3637c474d84631cf606740158e0d008a07cc030863f0a3e05a41268e34a0ef122484d4f75834a11cc11b80610ce6052a231c4631dce383407984a920ee3acc74d8f751cde0d5c7344f75a12e3dd283bc4631dce37c4706804520ee3bc474d8df1005e03cc0d7908b0c823d5483f8e6f08fa39a40db83f51f3941de2318ee71c1a03cc2548e9b20ee06dc7378f7508c63b9c83b81b7213239ba83bc0f308f241da855c1b702c5429e2ea84c69eeb37c40d7802d008a01843208f5520fe3bc431f8f970296051c21b847503aa3acc70186771db63dd477ad08f1de93dd66f88045065e0d2c7ba8ec8a0ef41dc7ce50a5885e0eba84ec34d1e9d118e07984a908c63b2402e8f4107be3d3a231cdf10366383419d848f21563acc231802d005239bc70190a506e24112231c48f1be20cec0d98e0d1f5a0e0c76d8353214e118c23584671cde427477850a79be20cec2478e0d008a06cc032863f1f2e0c841e48fad07063b6c1a982650dea3f4c2d98ef5085e0fdc8538e9aa15737c419d81b31c1a) (ReplayFast.packedGroup 6 0x100c2f783c715ce2b8c4db8b0315fa154c0718c7895cf0dac6778d2318c608d42748ae69f0f11b456ccf9b14d71a740324a6983120764057828d053e07ac53490ed11a229ac23c90b7198529ae24e8407051a17bc535853509d203b4531837d074a11ec2654a69815e0a3414f81eb080e03f407f8f5b08fa1a0c1be8a6903b2331c677819915b129a60ec828d053606bc534418983b202bc03f828d053e07ac20380fd053603fc87381af1f0e06247ad847d0d060df4534c24314c642dc1b58d2a831312740c481f1031606bc0ec828d05364384661864308c643c4346824114d2087413b8a5c9f0f02bc0db8f8721e703fc07d81fd019d3e1e87381d900fe009c61c8f8700de43d43208631010a0dac655835521e543d60d7802703f543ce1b183ab086a330a878c5b3035e092c87086450d36316413f82351986174465d50e7a1ce06dc65350e7815e03f407f8f89194e3d6c734832f187e33bc79dc36b1e753e1e146829f03d6101c1bd80d901da0da447a40af815e3e1c0d785291a0102be0578f878a522fd23e1cbe100822f5a057c29f052a02bc100820500fe009c87387c308de14cc29485351ace309c6c78d53094641c469d804b21120cd47c38d1ea1cf0a7c14a80af04020a340f5840701fa03fc7ad837d01fe03f47ad852921cd3f9e1ac8fe6a1cf309c68f81d906d6298c0db85331acd1f0e2948cb8815f01fc146829f03d61f0c29480aea1c3009c030804719013fa6655833519592bc606a80c49477011c81440afa1be32e45fa8a3b184e009c0d288d1029219d433c864f015d2b661b58a62815f099405780d503f63132057cc27080e02ba51dcc27004e063c0a4867904ca20845fa40af86f6354c1b480ae9043063c20383ff080603fc07d81fb0fe502be20383ff080603fc07d8ad91476021405787f3819e313a3e1c07f051a0a7c0f5840701fa03e407f8f5b06fa14a468f8c2717ea31d41b581d9136e23d43e1815315c6038c57e812b07da2bc458082771a011f0e53181990366337c6b3878f894606223c2c3d304c101fe146829f03d603f407f807f0f0a04ec7ad8597004a1f0c3c781d921e51e3e203837d053e03e414a8c231aee1fcc1008cdb03ea2084040878e8fe706dc2968d628f870a3414f81eb0f0a03fc07e813b004a101c7ad837d00fe0a5440087c3184635dc68d83670e6e353c7f487f301aa08127f4c1f701aa312a3e1c28d053e07ac20380ff01fa1e147ad837d027600940a1807f052a438410087c28f0b01fc146829f03d603f414a80ff0f0a437c4008fe9040a080409e802505f2439c87887c0a1e714a461350f181aa1cda873cc2321ce32d27f4d0df01fa03fc3f990f10f8635dc65a81f519b604f401284510312063c7f447c38fe603fc07d80cf01fa03fc875813d004a0be43e150f18fe603fc07d8c2703ee033c60250dfa1e2437c611478580fe0a3414f81eb080e03f414a80ff06fa0be4012813d04021fd487587f321e21e1461150f183aa076465a50eba1d607dc0f98cdea1d7101c1ff8403187607d462747f581fe03ec06747859826301460781f303ae1fca2cbc0fd01fe1e1203fc597051a0a7c0f587f501fa03fc03f81d703b2303c09d8025089205840c790eaa1df14d460e50eb83b20bec60c80ff01fa075c6078f5b182e304c875805709362f240178335101143ae22b845121cb0a7c14a8f8e901303fc07d80cf03e241ca3c2c16102761124012407f851a0a7c0f587f50b2e01fc203837d0f0a3cac40080d50f81201616582ee900303f407f8801100600923e0c7c106d20d9460b47c1983a0dac6894785853e03f414a80ff01f607fc3f987c3004a20143e0878510011f0e07d880710061f0c3c2c0b518860dac602407f8b2e0a3414f81eb0fea101c07e80ff05f23d6c0128453100a2024875837b100243b43ea90f1065e03e43c284e7072a30745f480ed1a5e01fc87250eda1da06440d28bd8a1db328c0cc8bd6a1d70d540de87d521d6069c0cd8ca2a1d732c40c88cd690130a3414f81eb01fe03f417c802508961fd4203831306f603fc07e82f9004a1164229829f052a14740ff87fd81aa3caa2cbc28d053e07ac3fa80fd07fe0a5407f8c2319b643b4012813b0896114c22c8cb503aa06443ea90ef1a3643c469b880521e61ff418d90eb101219fc7aa90a320ca358c23984c71af614642cb85d10c0943ce09d828d053e07ac20390f310020dec1aa81bca1e704ec0de8355072a353a878cf4f069606f2877c28d053e07ac66d813b196a064461181d50faa101c180866b06fa19c4400851f06ce353c8758d371ea606f2875c0ff01f6126c02b90eaa1db0a3414f81eb0fea336c61180ff01f60be417d8d1b1a6e00d424d805721de32d40ea847503223e448768670a1df336c17d8d3700ae126c17c8d1b006a112407f80fb02c2063c5f8833500ca18fc876c51f21d73fd4874c16b201e312a3fac0fd01fe04f4254802505f20bec22484570fea308c68d8d37006a439c65a8161031e06dc67f8bf11ac60d04025848f08d2019413286f5097616e428c8d830bf235fa873cfe9034a2fc27f4c2f91a3611d401a82fb1a6e2fc419a90e48feb101c17c837d21c2075c40190e70fea101c17c837d03ae200c8738c1700760bec60c846f089212a414684e9186220542f790b7211e063c1978f911792)) (q (ReplayFast.packedGroup 6 0x32e466186410c7e09947998f970dea342c1e487e106a632ac234830709760efc2d98f851f7232ec2da8c52831b06cc20383ff08063e1c0c68cb92172011406a8c4ea1cf3d1c0de4fa1878a0c42184c3090a6e3072184c40701fe03f41848f5b06f200142418e63005206cc87384d709fa00043208f331f4214dc6898d5f1ff2178c6ab50e983e21fd2873c537206f14b46a943099cc60c2481b49a18366101c1ff8403195e42e43f1c04719191f8601480f90002316464081c30c7e011c06d87e30fc229844d0807d0c4d3e8607e80ff1eb631a47d08c62831b3cac1a6829f052a0a6c102890b21d612bc0c687851ed5398e73190e38a5a2fd2853c06f070e1b12731ce631ec306c45ee4e63800a30048538be11792427426b80ff01f63e1c5f290e117fa398c87180cf179601447b050e39ec2015c0288bd903fa2f2a7b0c6c917a5398e01a84690d861a447998f550dea3e6c85b8e6306c62f5c5fc84831ec14386252902ea16f069c85150a7800a0a7c07e828d01fe3d6c0f2852d17ea135c240850106de427629b8be8a12f0c2c0124fdb9802178c27f4cbf86de01a2629c1b3185e32fc85c852d009201146c58ce721e6314a6cdcd9b095212946734d9b9b1612b466f4d0b80960c82683cd011a0e40bc6854d9797fa40bc6004d939b36361c6c9902f1b2d366e23f90971b163f6c6cd509788fe14fc3238d8f19d6421e26b8fb2a0eb350c6a386471a7d0c4e2408312a04f3eac3644f8b82b207927a9c48106a60c4e1b7831298f306a40334ae3849e20da03fc0f500fd29a607e80ff204d134e26986288f830a7c14a80ff01f612742518201019d18ae23b8c788653135c2638fd5099501fe2eb85ea800b00145f88005051a0a7c0f5807f0f82346c61180270652358c0d983410c5629a42968d7694d31fd40fe8a6919b518ae002828d053e07ac03f87c11a36009c611840706fa0ca46b18341036611a46258045213e190431f82651e66147c7cb86f51f423f5c6a78cdb0a5a35dc57184bb0b66360c2178f871a6e0c841e483ab1f7218ac3648c9495c712342478d7f1a6e0f4c1a68f6a8653346c2668329065e0cd433d8d36899b06bc67f43299a360ca465a847d18e22b8c320863f0c8a3ccc28f869b1ff235ec7a984cd1a6e3e2c66d81b70946057c0c5822f19fe3f9e125827f0b6613227c5c0ff01f6126c37290e8899b11f425085d506a2096c266806d036e336c0358cfe9ea7011c64a4329834a19ac33c82651ea6358c1948d3700960cd40324f53834a19ac33c82650682427c032852d189601246bb87f503fa336a194c1a50cd619e47ab82650652427c7ef8c4b20e2353a3e0c0270082437c65a8bf118e206943e08ae3992a1f0e02380608f8306943208f551c1a33fa2bcc28d01f20a6c4db8afd01c608fc57140af80de0212002c005015e0dae29a8be8815f0014146829f03d62f240ec840701f202bc180836b06fa26dc218841115fd02be03f80af000a2f2401387c317c204d42bc83531c8e2f9417b8f530ffa2f2c03787c09ea701545e94e6b83462f722bcc46f0af22f723e0cbcf0ce2189c06d8bd281eb11e48534005815e01fc013800501ea306425387c1183e11940d98f531cd619e47a78265065e00027a9c1b3004e03f407f8f5b1ea63e1e253909c9ea7305c1a08c1d1f16425c35f47c1800a03d460c8f5321dd03d600280af00fe3e1c6028533183e127483287c1066a305c07a85d718611f060138533183e012c03286410c7e3ccc7aa851f1fce1f040db8c1309363fd27f3cc0f08de39aa3e0c02701fa03fc7ad8c17181211b47cd8ff90f823f9c6155065835e30527c3c0270ffa307419c8ae69cd7437c7c88c0e95cf012c07f80fb019e07f460981898332052624d8808800b02bc03f8027000a0624573804b1cd614cc62487f503e207f466b8199093605ac404867f066a3d5468b8149008232c2735c04b004e14cc5808d17008232c40d281491607421c33c4b01866a3cea573cae70a6634ca573c4a71e9e0cbc1a38ae70ffa14cc6244ae79e76438a534c049092220221b4c32f068642bc6994309834a41d48514189800a14d42998d4a800b02bc03f8027031211bc0d290650cf209941848b01034a11bc832867904ca19d432781d9004e29a41978061000a0114042836915cd29a60d2846f20ca19e413286750c9e0764844909f000a02141b487c1188e34bc1a590ae86130624057807f1ea629a40d2846f20ca19e4132849d004e0c24580c04b00c10c2614685ef034a11bc83286791eae0764013829f03d634fc1848ae98bae351a184c40701ea0df4687836b06122c042a68b0294d3069423790650cf2099433a864f03b2009c5348085000a0182534c1a508de009c1b48a6915d20cbc1aa834b2112012c6974ae986c60f147354ae7988e42bc6974a6986d611bc24e87c114d2423c6954a69834a0cbc1a790890096343a0c4c0af093a076403f8027051a0a7c0f5840701fa03fc0c48a69031e06e47ad847d02a60df45738ae906d61f046778ccb0092018431f851f00d6349c2e38c7986b2131a574c18f093a0a345718ae91e6a423c1978c7918ba318c0248f8698f303e44db80e307d62bf2574c0f9136e2b8c57480e315fa0fac2ea8f8c95d32b8c14a829b18be1754580857304da14fc12f8ae895cf101c1be828d01f2) (ReplayFast.packedGroup 6 0x1ff41a98fa08ffb31b4658804b00523dd46b547f582be001414f828d052a11dc51b81e50ffa2f245fa8827214a2f9441481b7040230043fa832f21df175c26347f5a14e1fd45e5482986b2132a413ca69029e0d6441084ce8ffb0a3414f8a3703ca001423b815f052a1ff4102882906b2209c73484cb21d61284539819921c7304c66f8ccf214e30ea852c13b01fa03fc17d834f004a053c265482982be1ff4146829f146e0794002832f1cd243ac14a820501fe03f47ad84770536209c26584cf0942127c53485d704be05641798829035e29c4536826914dd20a6679833519dd209e002828d053e28dc0f2815f0ffa39a48758295040a04ec23b80fd01fe053c5348025098e01fc4148431081e209a851c2010fe9405e23b828d0996133c22685d50bae17ac27e4f85805200bc60b4a3782be0a7c14a8a3715e71ff41024a3786b228dc0959078946f3e143fa815f01f223c41d38a3715e62ca46c3c41113952bce10c80f9135a104456d4a37842603ec1068af3146e144405a8c4c91e334fc109820d11e134fe47582191211314669f8d870d7631427c2c359000a11dc2808503089a342a7a7c4931f5930c661886411eaa2b646954e779cc630546798cef194e012c23a90889cc706946b9c1af194d1c6e0cb8bdc8d070a3414d84a3036e132434185630485171e2e5862a82bf1c6c0af800509ae11dc27f849d0b8e0cbc685c4c700ff0a3403f4ae3805a00a460745c786b2001426b847700d213fc2e3813d093a0a342638ae30bd6182c28c4ae389fe0a3414a85e30aae0bcc23087ff0432210a2e3c49d051a0ffc14a85191cc6131c30585eb0b8e181256cc1a50cd5057e002871b18a6063460f8bed1a2e00a4807815f196219ac23a867904ca0cac844909f009231248798cd686570cbc19a8e471a65057e5f6900f09060cac0af848b094e12a473b8cd700ca18fc404859682bf135c24184ff00d2403c0af8ae315b201148798c4895b3120c034836309ae13fc8078c531a2e0ffc14a80650c8218fc7998f971f3610dc2388d6b0bc63e1c6998d0b0792146428e860502e214fc56c85ac95c7335c73180491c8e0194699863f0ffa126c2cbc51f0dca31220afc13b051a0a6c201859702be00442bf84610bd6405c2a3471b800a063414f828d03a20794241832b15c63d3c60f80ff01fa3d6c68b84831f0e34cc6b984a5095235bc66b8c6d03321c6c6484d739f0e34cc0148d731ade403c02580650c7e3e5c3648c909ae73e1c699804b0052135c56c900f1f0a0bb46b985f9085e188a807c1af19f53e16025802900ca3ff432181f10d1a087256cc28d0b9a17246b585eb19f611c427e81af06c62b627a7c005093a3d3c2e7862a9e9f127400284d707fe0a547a686050bae18aa7a6c49d0a31398e14f829501fe03ec1d2851d018e07fa571c18d000a0a3414f81e509060cac5f6849d090604ec26b82950536100c31583590b9e132c7348bfd17ba097c7ea8ae317b10cae07f80fd1eb60cbc723832b17da1274574c4c71043175c600432b865e0cac19a8d33093a2ba4263432b865e345c24e84c70bae34aa0c6c005053e03f414680ff031a20841958dfd1eb607946294dfd865e391c282834106763e12282cbe506662f82195c0051042135c0c6832f053e03f4146829b080603fc61582f909023d6c0f28dfd17922f5c5f481d50066069c85183370cea2f9432784a7215e0cac5e580d907a602bc399836308c20c44282855b0a8d37f607f80fd031a30ac7ad8821065e06cc1a1833b183a37f40768d2f214642bc33c8c4704ca07ea615cc2b06820d0c6894c2b97d20cf45f04821904206348718343206d26863e18c8e904306341978005053e0a344d081e521c60d0419d8821181e305c60c802d09020dbc188830918120f146028c2b008a3dd2410c1b3053e0a3414a829b005232fc18482050a5a32e468f81d5214612041b783110cf231d41e282651b0e091c4108d8f846e29724e6d0e7133526860c690e301fe03f47ad8341091b14b468f4309853e0a5407f80fb019e3d347b7418d800a03f407f8e6303660c240c68f5b134200a424689cd197e123c02580650c82099479986f50a5a347c7a78469060e12ec21885b31b1e04ac63a86250782178c6c34f4f9a3e11a47cd8363214a363a4e6c48d06120a7c07c829501fe03ec1a68f4f095e080406790eb08622cc420889cc997f14b469d448d861203fc07e818d1eb632fc7c28e63134200a400284830366403c7c3848d091612a46678049101201943738c44891b11a426b80290a3a40bc6a1848d21de19041328f330dea3e6c25d83630b6a13f42f18d3ea1df00a484f8065188a01240fe8ccea01f3e1c6a34f859f0e343a65fc00509ae398c184818d134200a407f80fd1eb6120c0d9848f00960194320863f0c8609943188f970d1a1bd468583c9197e3e142338d231a5603fc07d842f0ba6178c27f84fd0c4a07441b182ed015e08748078c429f0b123c25d85b31a563ee469385b919dd32fe7318309031a26840d98029009642a24d0c0ff01fa3d6c60b852d184e00bc7c389a1183106361848e63000a0a7c14681e50a5a06346078c27005a3e1c60c89a11977305c629c481197d268602581b321511f867998d80831b14b4146829f03ca0c2473181b309620014014818d1342123c02590b900ca)))) (q (q (q (ReplayFast.packedGroup 6 0xd8c0028477053e03f414680ff0a5e0e8468f8d2b09ae1274363851909fa0794305860d0276405443c8f448617038c014815f00c60d8c0c6862f0fea001414f80fd051a03fc7ad81e50d8e14bc1cf8cb91a7606940258fad086e4222071c06306c606340af862f0fea001414f80fd051a03fc5e4836717c23d6c0f286c71e8d018e002818d02be18bc3fa840701fa03fc03180e317ae3d6c1bc8f47093a04ec23b830b09ae146427e829b08060e6c60085e3205e18342a3886f08c10c2e36380ff01fa04ec43280251802053c2eb901481c7018c7a3828d053e050c0f28005031a057c31787f508ee135c24e86c709fe3e54413835701c306e4265407d88ee01f2031c005031a057c31787f508ee0a7c07e828d01fe018c1978339067e343c7ad81e50a5e34ec03ec4d7093a342c27f406382be063431787f500c63064832804b01fa03fc03e8c0f1eb63e1460b80650c823ccc7cd852f086e309c7d6838315ce301203ec04b000a11dc14f828d028600b40f280650c8218fc7998f972106305c2978c2709ae1b1c27f882718263df424d88091809018e0c6815f0c5e1fd40028407053e0a34014807d028606943fe81e500c60de468786c720fa347a031c15f00c601f40d2828d053e050c0f280e10c5e03e407189b711ea200457c80d9061a2bf42bc864318cd038e17c814301fa03fc0718025028f04f40dc40e3851a0a7c0a181e5034a00a40af862f01f20c2c18788f3136a2bec06c864318ce038c0008673028d190e0d2802901fe03ec025907d2112019421b86411eaa051c067880901c6317463a81712081038607e80ff0faa298c3eb8a61212e3e5203ec15f031a18bc3fa8005080e0a7c14683ff080603840f28caf1ae6012c014847720fa019465c863f09ae1b1c7cb84ff1f2a209c03e40e180c600a40af8005031a18bc3fa840701fa03fc7ad837901c21f8c0c781b7199e33cc02480650c8218fc32186310a3e1a34057832d0f811f8e07f80fd027603e41f78a63153e268c3f3802502b2319c54180e307d62ac21f7c1af19e50386014804b1f56012c203815f01fe03f47ad837900c600a40c6862f0fea001407081af00ca41f432086430c621a3405783ef0f8306dc09d80fd01fe1fcc26b849d0d8e14740a7814d03e20094418821d10a609dc262887087df101c0af8379000a063431787f508ee2a7c46d80d90f822abc1cd84c907de2ad2070c02901c21f8a3f9c407053e0ffc14a840301fe03ec10087f28fc7012c07f80fd1eb600a467787e30332331c8118f330c623e6c0578437187e0c7c7c483811a011f8e07f80fd1eb633bc09d80f900ca298c4d187e70c82009479981590606317c0718a8281c3012c0c781b7198e3df424d8809187d018e0af8005031a18bc3fa840701fa03fc0e881d500c6329c7ad83790d8e14bc680407d809643b4428406380c618fc7cb851f0c8207540e8802902be00140c6862f0fea11dc0d787e301c241f403e8cb909ae1b1c27f8f95104e21466518f7d0936202461c482785f2127407e828d0536100c07f813d1f6600941858827098d01f683e82f71e660744014840701fa03e41ff840301fe3d6c1bc86c71a3e3e6c21b843b1f5a0e0c6278c751012337c0db807c81c33ccc0ea81d1080e03f407c80ff195a3d6c1bc8d0f0d8e0bd47cd8d3b08760cb466781b718ce01f64d1807d01c11f8e31787e280c718bc03187e380961f8a031c02900c51fd620380fd01f203fc60f8bed1a9634cc014833905ee012c3fa8b4f03aa32c47ad837906b6345c500885100fa31b481180e19e6618b40708302969f307c5f68d4b1a661fd402583390052101c07e80f901fe439c658813b1eb60de41ad8d1714022be4429802502b231b45a780e300c61a7418150e78fea012c19c802901fe03ec0d2907d00ca42246b38641086e18c40578c491012033c0fe8cd68feb012c19c802901fa03fc1b38d171eb632c40d29089086e0e547d6462f82be063413e8d4b0c5e14bc6b3462f82be063413e8bed1a96307c07f80fd05f61fd409e8025004e0014203862f06f2345c1b387fd1962439c7c480d9201e236a873c4d70906053c28047fd867e1ff456c462f800a135c0c6827d183e03fc07e82fb0fea04f4012815f053e0a342408f5b03ca32c409a81d50a0231b45f68c1f004e03e41b1830b061e42bc06c8c4911f2227439a804500de02bc070862ea14b06dc2644fdf86f214027d0cbe91e8f14bc5fa4f2f833206bc6634af380ca3ec41964af199a60cfc6654a3780921be419648299aa60cfc68f47f584fa1fd2413c5570a8e172c2f547fd9e5e3f7a3fac31902be063414f80fd051a03fc60f8bed1a96335c0148199009214bc6b387f51a2e3d6c0f28cb1037a075446880d906d2422421b88088feb01240cc802906ce0cfc03286410c7e3ccc28f8f9b086e1b940b590e91891057e3fe818d0fea2fb460f815f1ace0a7c07e828d052a03fc1a68309040a31240fb882710523d6c0f28cb103aa439c52d4829831a1fd45f687fd053e057c14a834d061208144138c1f1892359c6368d1710523d1c66b482985ea01bc0228029026e0cb433f862d01b63242413c18f033241b466b47fd831a1fd40af829f052a34cc579818d0fea2fb40af8d67183e03fc07d87fd1a2e0cd48538af118911ff660f800501fa03fc2408f5b06de) (ReplayFast.packedGroup 6 0x36402e80811a6d1f5e66d819900f61f5c1c8840706f60ce41a1833f1a6e358c68d847b20de002400247d780de011466d8c950052427c31f81f308791c0e0fc8495070a1c0a21ec1370ca2147c0b58169016e10f407486268f830fc41ee83248f1707cc4864081870602021b4c33906d11d666a9832d19a51c6e51b8cce8d8f03c42c58c9a8ca73e0c325cf0905dd171e2828385070634ea2c7c05d20d9020645588f701022552282c40707fe100c6238c4f0702311221dc2ed02650dae19c907c848f336c64a8d3719fe353c24d83390df900c60318031179601645ec8bd317ba09345e4824717e20764146829f03d60a6c14a825d11de03541b58bf0848f091c03180311796016c02c8bd9053e0a5421d8bf5040207d4297850517d2300424f85c68877018c0188bcb00b22f6438d824700c600c421d8bca8a7740bc2f6443b89ae127423b8bd300b22f6414a829b17ba0974126851d017a23540dc843b03a205345e9805b17ca01645ec8bdd20321a04346824d05360a5412e80f901f607c405e821d0a32246c1768277180224cc30881328877006400b84d708c20024146829b080613fc3e08164865311dc00b80190536100c24e8328848f2fb484e806300622f2c5e4843b03e2091a21dcbcb00b22fb40e0843a8a0b2f4c5ec8be507fe0a5414d840317fa099c1ea83cb04a62c7a21dc05917b2066c021805b17ca126c0b586810d1a14cc5f8800901f203ec3eb821d0a6e0bb45f48c01048e02f421a8132848f03ec041c0d5019500c6031803117ca017414a80ad053e07fc5ec81f301062f4c5ec829505362f7412e8197049a29ba041c06300622f9402e8bd903e60a54056829f03fe2f2414680830942091c0f58bf103b223ac06c834f0a522fd4600851d088a43ba123c03117ca020c250806300ba0a54056829f03fe091c1a78ffd1f41091e041847700622f942508ae88207129c7fe408380c600c45f2805d038100ce84e8bec806302b403180fb0ffa2f4c018817700662fa406c8103070606dc462892b17da03c419b896307be252a019c0310ffa020c0fb8bf5095207c417b8bc900de018c004829f051a0a6c01981b717da091c2448f5306a6402c0f5824302c9091e18c8be10a0a1b1a019c06317a62f240218bd7179e00cc0ea8135031e036c31386711c1a2f72018c08317920a7c14680fb006207945eb81d51cd6060651480b514c9040e5e48bd703aa0a3414f81e5015a2fa406c838311ed00c63fe808303ee2fd40f88ef500c62f4c17b8bc900de02b4021810317da123c5e780db006206045f480d907060cdc3ac8e0483031ff404181f717ea07c477a810317da092c254806317a60c645e48019048e2f842828f3b17e2135c241851b1f6617c429d859f0b1e2ff2081c0630012006414f828d20aa1f8c0f540838206020c03187fd02e62f241238be1006a0602123cbc900c6002414f828d05363d4c1a9900b03d62fc45e78bf903b23cdc5eb82471cd6363a0c0c06317921ff45e9808302e60a7c0568295040a040c02186530302005c00480190c960e9421d464b97c210c41d5832f06b23cec5f68bf109ae192c33886b5216e2f5c24184fd02c62f3c2bf8ff917f1192e7cb86c91b2d10ee5f0806317920c643fe8bd3010605cc02187f305ee01bc004840706c60df440087d7015e192c313843b026a3e6c3c58bd68faf07443eb48018d6a1ae4313864f026a02145eb81d121851fce06d8bce8f1739a42828bec8ca710c414680f9052a03ec09982f317ba2f3c06d83b106b20d4c1ef83f517da2f847dc8db117f9040e03187fd010605f45e982f7179201bc056804301f62fa406c8383118a1d6449580b901d2194c3168031179d020e056808317d203643f9408380c61ff45e982f7179201bc0218431179e036c01881030c4e18b4325865301720e1c5fa84a90f16104420680828f170a7c146891302562ca47fe81eb04322b6a081c0f902061e2a3fec319015a1fd602f80628fe70e0c48747e389ae0a5414d8477202a3ecc2c982608faf07548618bd68f8315fc2a3902f0bd51b1e7fe8f3b17e1190e22b8449074a1402317c52d184d0c3e60f81d5196105260a48c16861b101c1ff840318320754657430b994607cc61c418d8c1617aa0afc29f052a428a0a4c1d51955033e1c181f31045018e14f829501fe03ec0af862f00c634bc0a48d53031a080466980cf03ea03646238387121d06360af806317d218bc697804b061a3074185818d01da075467b8c69160638320c6c15f031a18bc3fa84a3000a11dc0db818b061e15e62e784c8861f0a5414d82608293057c0318be902920c2e0d78cf682930c2c00284d7031a057c31787f5093a14740318be91a5e012c186829f052a0c3c0ff814919a50c3e002818d02be18bc3fa829f051a15e418781e48af3135c23b86c709fe209c7ca430f836e39a41fa90148617057c31780631a5e2fa40c687f5000a0a7c07e828d01fe0cbc19a807d1a263d6c0f241898332126c7d640e39a1e012c1c083831a3e310c26b849d0a3a07f40c48cca80c7018c071830d072a0c2a186c0fd01fe2b8c7ad8f848617038c317830b18320ce40af806306c600140c687f508ee0a34186848b0926126c24b8c27182630bc26b8ae7027a40bc27e80d90eba17b2186c04b20d50c2e0c6815f0c5e1fd403183670616)) (q (ReplayFast.packedGroup 6 0xc3e031805d0cba06f414a805b053e07fc021800907de02040818347061e335c6518c130dde332a1a3c34706250c3e0318043061e359c65c8c271a3e1bbe1a090b8861f2b8c7da806300860cb4342826500ca1bbc0fc8a5b02920d04187465d80c601740e0865c8fc7335c2968cde8e9b0d1c33b46ef98920d0462146bd9ffa020232ec063001202042418161052a016c14f805d03fe0fbc07c865d21d6266c35e841b14e91af627d841d14f919de1b78e608cbb0a54031805b053e01740ff810301010fbe04083ef0c660fbc0c7803117da0dec0d38bd68c6706cc80743ef831e11dc319813b06f6018c00c865d093e0fbc26b870720290fbe0c7863306f600c41f781af1a010fbe0c7863306f600c40318f2f00ba0fbc37780590d7a0e1c33b46ef865e39a235ec1af187d19de249818f0c660dec01890650052018c021906a8cbb063c319837b006219742518f2e8cbf0a7c14a8059040a061a32ec18f08ee18cc1bd80630012058c00c803102760a7c14a829b0806098435e8f2f00b2061c10284d708c215642a3437b807a0dea319ce631cd62f5a21fc6331f3d10f67f48bd686f7120c0f1816086e30dcc7e240e781fa03fc22b84590049033e252851c8103033c0408d4f01ce0d646b140e797e2033c0408d4f01ce0d3469b40e78366033c073804b1a3600bc19790a883f707c43fe40e9809600bc84940e78102353c1a980cf8102353c067800906f6346c07481fb19b60dc4625805b1a6e2fc464a833b1ac619dc23d900b18460c546388d7b087a00a41df80db196a0654239823701cd0dc61b88c94887b19dc14f828d053607ac1218f6c86e30dec68d80cf001202046a7837117e200b40148cb518461224377437186e2063c0fd8cdb06f6346c0678043001202046a78bf1087e308c03781f3087910fe33b86ef091206f21b8c37117e110f621e909086e302b40fd8cdb06f6346c06780090102353c14f828d052a07fc0cc81f311a6035c0f58f3721be296a0fdc0e906f6346c06780430102353c02e8d3717e20cec6b1867708f6128c8058c2318e235ec01484cb036e3dd465a40e986f6346c06780090102353c14f828d01f6197c5f881fb00b201746258d37192a0dc406b81eb184600a484f806f0c8218fc7cb843f02e603a45218a39041604ac524443f94c23cdc86f40e985ee010c0bb817301d218b421f865d103503a607480eb163602d418e4371819e07ec02e8d3705ee325402c8c4b17e2197c1bd8d1b008602046a780fb06e2308c014909f00de23043a688d90c8205dc31680e9124d07ee5f8837b1a36033c0408d4f0fc6312c06a805b06e23254611802903f51f8e3f18c948ffb147c0b547e399b62fc432f80cf008602046a787e301ae308c0f98029213e01bc21e863e8fc72fc432f837b1a36033c02180811a9e03ec1b88c230052427c037863f0dd610f232fcbf10366358c1bd8d1b019e00240408d4f0cee063c14f828d03d6069482a8cb486f70c040408d4f080e10c41d883ab01ae0df20fdccdb17e234dc0cc80430cbe33fa0b4c19903e609340fd8fb102d10dc601f83711f89033e00280811a9e035c83c408186f6312c5f88045019e32d401681a50ffa0194320863f19fe3d547cb907f1af6020469b83831f5a1aec18e84971aee0f246bf90011b0502060678cb517e200b40d2837b189601143fe80650c7e147c0408c23053e1f8c01f82f9052a1fcc66d81ff03723f5c0f98a730696358a3fec37b189601140678cb5005a020461187e3007e0cbc1a18d6308f60c5463883c51eea35ea3f9c0fd01fe04f402e80248fc7033c65a8d1b08ea2fc419f87e318e203cc67f47e3819e32d40d48cfe8af311d401d84cd9f5e3e421bdc0cf0102308c1c8829f051a079c068840701f203fc05380a1007e0dda067c081184603f407f813b007a0dec66d84cd0af23d6c0128d1b05f634dc02b849b019e2fc401781991011033e0408c2301fe00f407e85790276009417d8d3706f6336c14f8295189607fc06745798af20dec3f987e318951fce5f8837b19b615e469b849b008613340408c2301f60664000863f0a3e05ac0f880cb81a2032a3f1c0ad00bd15e602184cd06f6336c02d8bf1189632542bc8d1b005e07cc0cc80650c7e147c0b4824d19fd15e602d84cd06f615e429b8d628af332546258cdb053e0a5414d834b03fe33fc12e81f3049a2c6a266c37b19b60204611803d065e13340218bf106720d0c19f8d371ac6346c64a805b2016312c638802b0af2063c3e18e5b19fd15e623e828d0536090c0b144cd8102308c01e813b01fa03fc7ad84cd00490dee1bd8bf0899b0bec68d83311a6d0dee1bd80fd01fe0ce419f8d371a3601747ad437b86f6010c02c805d18962fc469b8383099a1f8c251847d18962fc469b838319fe06bc7e085791afd1f8e5f88d63036634dc6b1848f17e20e0c7d6802b18e11f5e0da8000899b063c0db8d63091e3efa1bdc081184600f409d839101fa03fc7ad802505f634dc1bd8c4b0706215426681b706b5133607f80fd02760204611803d004a0bec69b8c4b07061fa42668bf086f7020461180ff007a0e4420380fd1eb60ddc123c0d11f89020603d808118960dec5f8808118960e4403d80050092059c02d824686f7336c02c806281032fc40568391080e01ec1bd829f051a03e43eb806303d6) (ReplayFast.packedGroup 6 0x17c1f786bd21d619cc02280650b1f18fc28f90430fc500061b4805d0a6e0004634852d1f0e31d2000c3ef06d20bec3f9805f007a017429b8081000219047998f550dba3fe42c784d71f0e03b46ab86b308fe3f22034c6b308fe0744034458f80ba0bec3f9803d053e0a5435e82050386163a35ec0ad0ce714b420383ff0806313c0fd8d528cd7034407d8fc286d3017c1b4866b004e00bc016802b0a6e020407c80ff0c5e02a40f18c588cd714dc33583ef010219cc02580650c823ccc35e86dd86c603a431746bd87de012c03286411eaa3ccc04080f901fe02a40e881e30d6636040768f53195519ce1f7808101f203fc697837306e2034c0548c4503a2078c0228cad00ca19cc359467d808a19f40688c448cd7020426b83ef00121b74335836301221af479980e90a6e18ba36ec03d007e00241f781d1011e1af47998f550d66360465546bda03e19f607f80fb009601240228ccf188a07f4062466b807a00fc1f7866b0c820002335c3ef01023d543f08c63195611ac0a58501046e11fc69143a98d663e6418f436980be0ea465f83ef010203e407f804b00ca19047998f550a5a19ac6c08d1f06d20dd4359867783a202a2335c03f1b02347a32ec1e301d918be1b983751a250ea60408027005e00b429683688303101c07c83ff080603fc65781811a1d0da607c80ff1a3e060465c430f81f203fc6218181187107ee0698f2a83030dd4098c1e3015102de0248009004e2022042c6e700c9017e031805f00b202143f183ef00c6017c02c808501020c3c05b8131030200a4317418180c6010c1f780650c7e147c82181f500c6010c2488c970dfa3402098c0630086307c66b8d6700522bca05bc0630012060405b865d1a6502de19d8130810b0c3c03180090102021405b8181075204c469940b780be020426b806300b20c3c02183ef016e07ec60c8ccf191a00a4032863f0a3e410c7f881f1019e350a0fdc3ef00c6010c187805f00b2020426b8085016e002424781fb181a304c37e8c1483f70fbc07d802900ca190431f851f1f2e07ec641904303e2020a0fdc08109ae1b240fd904303e2033c8598f531a4d07ee28480811b36339c8178cea816f34cc60f8cd7192200a424d86cf00ca35bc31f81fb019d021604084d700c6017c02c830f07de021405b83691a66335c64886cf019e35ba1b4c30f00be02141f7867d07de0c3c02f8085016e020426b806300b2033c1b48ccf191a3fc46a1436980c6017c02c83ef0a6e334c64786cf1ab502de0318059008607c405b8d33199e19f482140b780c6010c05b8c1f19ae00a424d9072816f018c0218537183a334c0148fe1208502161b48d4b067634ba02fc30f016e017c0428d328c630ffc14a829b0806151c2f18604810b31141f78c19010204c484f863f0a3e3f5c66786410c6200a4037848300c6005c00480190536100c65f84d709523ecc28e851902e6058c0b081d1010a0d8c27e866b1a8d0c3637588d902e6242a098c3431a5e0cbc1a086771a1d017e05b830f00c6010c00483ef00be0cec24787f5026200a40328fad0c8218fc1328f330c623e5c37a86bd061a14b4626430d986e142429b830c8d7b018c0408483002e002400c829b080601bc1c18387061a325c26b84a91f66147428c817302c605840e8808506c613f464f866b8afe17e42a3430d8086005c364830d0cd6059c6cd848f07de02046898d531ab6135c36e8d571ff633da335c1671b3600240408f531a3e349c8178d2a861b059c6cd848f010200642348f9b060e0d8c1df8d071b360fbc0408ffb1b2504c6247833b0102301409886410c7e3ccc7cb831f070630747a98f851b02305a098c7d7182903a62348f9a80bf32446248c1f00c602dc187805f0102002432e90a71ace12a426b80430906005c00c80e903a20584075c1730a3903a604084d700de00a41f7828d00ca190431f86311f2e021436483631ade14ec27e40b7861e018c02183ef01020a7c14a80fb1f6a2b8c0c080650c8218fc7aa8f97061a0bdc09881f103fe05f41028173016e32c460f8c49192204d484481d500de18b421b8a2901d60c8205bc2f700c6010c1f78ae300ca18fc3288f971f6a123c19080e91872303c640806f016e03ac07887dd0c4d03a6031804308d60fbc04090b90a6e03a465d8c1c861b34cc18686b3195904c60318131037a05ec02183ef15c60204187818100ca18fc7cb866b0d7a200485c862e8cd7018c0de817b00860fbc5718081061e0604032863f1f2e19047aa80171962307c6248c910cd6422485386c91a2e11cc6b38d6f0ddf3ffc6b541819f6a018c0048181067619761d483391a9506066998343068234bc6878c53197d04c67da830f00c600241f7808101f6197409883a9061a31140c08a5a87530cec19a8f531a2d04c61f7830f15c604c420383ff0cba3ed403180430806019431f8f970dde0ea44138801195d0ea64698a7307521ff2413c06300862b8c03286411eaa144410686b31acd200661c86bb19711bbe532820d14ed05261c38fac82630c3c32e80811f6a314c1f786ef11a6296c186814904320cd45388a7302621ff61d28a79081a29d2377cfb50dde084c106812b14bd19761f780fb01b2237445c88d3016a312429b8c46861f018c1f7829f052a017402d81ff0cba3ed40de830f01b2234c377c20d11a1))) (q (q (ReplayFast.packedGroup 6 0xe0c28e8c3903e207f435b8ca281c7000424e808109ae020c025805f08ee0fbc14f80f9052a03fc186835500ca1904799851d0a0607fc7d983ad01521a0c1b1837301c6420c7cd8c3901da10dc1a340e385f2012c1f780650c7e3e5c040847709ae12741aa83191a26038c7d6831d10aa1fa424b83c9098a349c32d8d2a875b020402f8083075a07440f184fb01ae0be40008521187203b41c1886519860e8421988788a43012c1f780650c823d5418c80811f2215e421b8d1301c63eb2281c08100be03441d6c0f901fe028c27d80a086ab00647dd430d893a135c22d845d0a750c2e26b828d0a41020e03180810002017c04180eb00b2127426b804b07de019431f8f970a3e147428c81f10d6e320c3648ce70bf233aa075c49d09ae0a7c14a8f8f00c6005c23b849d0032135c230829b080603ac80a830b0a8e15642ab90ab1f6a13fa185c01708ee127400c84d70e0d061e037909a81d7127426b80eb00c5020e041804b07de0194322869b0c7e3e5c28f805f0102000423b829f052a0c2c10283ad09460c3421b8493184e422440081b72156061c1178fe71a010c3620383ff08063eb41868c4f07060d646a9430d87020e1c1ac8c468617012c032863f0a3e018c02c835506160e04196835919a50c2e02580650c7e018c02c830c81eb124c24d8cde8107012c1f780650c7e147c031800101020ca404180f500b21d64185830d8a3e337c64b849b02da340207ac31900c603ec06c83ad061a14144a5408381020004031832900960fbc032863f0a3e017c0a48083075a128c02580650c7e3e5c73488010c823d5418c8e7720fe03d462843ad8632438c87586b68107018c14f829501f60164041435583123eb42498cde86270ffc14a829b08061644302908f0a8d020e100808282bf10c41d5414986aa0c4a079c1e3037101fe1b1867680bf0024031803d007e009c00083ef0102017c0af80f300fe0eb4281804b0b2e052431580670b1e18fc7cb88008c57347c8338c428293009c63a81491869165e6808c3f0293124c0a4458f9f5e02da281cd0f18ce32b406f8cf2891b03447e1431f8c8218fc7aa8f97063e10dc2498f9119710eb6004866b00c50c2e1c08f4e80ff128c0048063007e0cbc13e862b06e601fc281808f075903ce000815f094600240318011010211dc26b80f31f65057e185805f0012018c00780110102000423b83ef0b1e0024031803f1996333c19a802719be057c249814918750c2e0b3805f0012018c00780110102000423b83ef06160c24246858f89ae127423080f381e6135c00780110a770a3428c85218a7618c2246c167004e00240af832b188a311c7ac8c4c865701240b380650c7e147c7cb832d0eb23df469d43098012018c01e837306b20c22185c00900c600f401f832f04fa0dcc184c1b9202d09f613e8335067e34ba13ecd0f0672344a0fdc32d02d612646c540f389fa027427f40df88ea03ca05bc47520c501a6004867a80bf0004004827c80030fbc040829f01f20a5402f8001065e38ec034833b06860d04615862f1a1e02dc0048027007a37f46318cab1a3e0c24102846b188601140fb89cd00c228dc320863f19963d548158f6b1cca052c1e4824b01be03dc64440b785f60fbc04080f901fe1fcc1b880a91996034c0e881e30922310c65586e5005a148435940698002017c040832f1c760fbc68b833f1a9601a4042c0d706e101a619a8d33005e0cbc14f829500120cac6368d6706123124102804500c228dc31f8cd720563dac73283c9049640a4648400180be0fbc00080691a2e00bc0fd8cd7061634cc042849b0092019405b85970c7d021600081fb19ae012402f8081010a32c40e0837a861700040fd8cd70092017c0348d17005e0fbc04080f901fe0c2c004805b010a31240328cb10c8218fc0f18f330a3e02a47fa847386c63fca185c2fb0002017c07e80ff061632c41b4c13b007a0092185c05f00020c2a0fdc00100be01a468b836905f61fcc01e81fb19610da60348d17005e0fbc04080f901fe34cc025830b1962078c01e80a901420d8c1b980651a9619047998f9b01a210dc624834787063eb2185c0691a2e07ee636847507de03cc67d408580d2345c23a802f07de03e407f80650af219040e88f33209e02a2034c3ef010203f407c80ff05f2120401f8375062e02a40e881e3196200b40348cd7027a1fcc0128d33008601640328c491922190431f8f551f2e3e4435d86c908e6359c6b78d9b0ddd01a6016804900ca19047aa8f9108e60f146b5400180be020407c80ff06d214dc0008027005e00b4015862f18c602a41a3865c800314dc1b4805f01020004042830b03f60214040862f05f60fbc3f990f3007e00f46218c631956011403286411eea3d540348d228617017c1b4800105f60c2c3f9803f09190c2e02f83690a6e000404283ef01020c2c1a390368617332c35e8049061601921a3c4811ddd0c2e875858e810b02041f780090086017402d8085068e019466586e71885000629b836900be0fbc040829f01f20a5407f80010ce60024021805b03fe02141b98103015207440f180650af20c2c2c74085810a334a339c0010a6e0da402f80810ce607ee0fd8cd300921b720fdc29f052a040c0fd81fe8dbb124436e4085810a311a36ec3ef01020a7c14a8103101207fa339c0010a6e) (ReplayFast.packedGroup 6 0x41f780e714d2342c27e837300072f945f48bf517c22f641988f588003020402f80450006000404184a3065e11dc1f7828d052a39a426584c71a16175c17980cb008601640b980e315c63ed447880d9029210f4618806081c70cbc71d827d01a70dcc0af40cb865e018c07384fd1c760dcc13e408381020004022832f08ee020c042c49d065201f426580f300c5020e040805f008a000c041832f07de021413e8e3b00c6010c069868504ca032c014802b1811034e19687590672333a065c9a106721f0c6464085808a000c040800100be052404183ef0196021419a871a810b28dc66540839a760cd419c8d1f1ea6354a001c045065e017c0008081053e0a5417d84a10fe6000c031804300b607fc0b4808301b20c9487583ff121e021439c873d07de0a5414d83d30c12099c48c890703f619fc340865501a6101c1ff8403184e313c64b8029030d034e286890e810b334c61d838519bd020e17d805f0fe6020400084a1008a0cbc23b84c70106175c675408387de000402282fb00be1fcc001806300b6020414a829f03fe05a4065847709420cbc26390eb00c6010c2e786f903f5000e022832f0002000c021867a8007000c037c05b0cd5000e04082fb00be1fcc000829f052a07fc0b482fb00be1fcc022832f010238ec000806f07de0204001802f0196332c6898c430e06347a037c2fb00be1fcc8758295053e07fc022832f010238ec14d806f15e220a4562826705020cfc6218c891a4e0e1403fc253163901be040805f0109011602f808100020fbc14f80fd052a03fc03780cb008a0bec3f9834f20e207fc08190eb103a00940218085052a0a7c0ff90eb1036207c14d80650c8218fc28f865100fe0cb46098c3b1906061c12e8b1a80ff101c1ff8403184e337c62790ad192d0116040800100be01bc0658149010611dc1f78d0f008a018c00c801700860194320863f1e66147c03f8059199e0cb469d84d7093a1464230851d061607c427e847302d501fe1ff8083080e100c040800100be01bc0a48d0f008a306406583ef00c6010c03286411eaa2b6465786450d3618fc28f847701d634ec1968ccf094606dc855865f099208bc12585b304fe33ca022c3ef010203e407f837306e2034c0548c4503c6011403f8cac80df020c0988d2f01c604c40418081000201bc0c080f5195a128c09e805f08ee0fbc26b81fd1a1e0be41ba8461061a13f20fec07f008619f20c0c083026201bc02f808107de03e407f8ccf009207f40a181e3030202a40178cf306c60194320863f1e66147c1818f9b00d60efc238907483fb04c40418ccf009201bc02f808100020fbc656802d00ca18fc28f832d1a76135c24e807f1a1e0dd412390e480ff00b403286411e6603e407f857900fe420a098c06f03fa19ac17d805f0fe604c40248045187504c614a82fb00be1fcc14f81ff01fe03f40fe80250276039c03780010102407425083ef0a3a04c20fec06f0002020480e82fb00be1fcc1f7829f01f20a5407f804300b607fc0b490eb0262078c0548363061e00bc03286410c7e3ccc28f83031f3607f41df8437202205ac675430f9912332c68f8cef092a1bf20fec02f1f3610dc238816b19c505a62508ffc826304c42978d130eb200bc7f0413181f203fc65c8d1f005a15e403281d10c8202a4799908480df01bc1f7805f0106018c18781fd0086005c00c8081000211dc60c802900ca18fc28f816900b2333c1968d3b09ae12740984169853e0a5462280d901d634ec2e38205203501be1f7805f0106018c18781fd00860064040800108ee0a7c14a87f300b641bc0ff80d91f0a0194320806f182630346028169182901be14d829504ba03ec1898ccb190630ec17a836700de1d4c461909912510c4e18f831319120c7461b431f99de30fc18ec3670f150c4e14a829b049a05a412e8c4306ce24a2187c043003234bc60e87f300b600a46698281991e311c0b48cf683fb3e5403180170032017c040800108ee0a7c14a81fd050212843f9805b03fe036448590eb09ae146c230831320190a0603180830002020419480e283fb3e5403180430106017c00083ef01020d2c60c802900ca18fc28f80e3093a03ac02c8ccf191a351c81782811a85038e2978d3a8107020c014802b18120204000805f0106032c016802f000611dc1f780e301da32ac17c83751f8a03441878fd107061b146518cb9027a128c26b81318a3213f4185846081c70204000805f010600bc1f780f901fe078c07a80a901420dd43178ccb1fa2034462140cb805a00bc07c80ff02923e1465583730261020e025805f00020fbc04080f901fe020c07180cb02920dcc1b880d3015207440f180650c7e3e5c400857918861aec68f40cb81c6020c025831900be00041f78081019603d40fe80650c7e3e5c400831d0a0a171c35d8d52863b012c1f780650c823ccc04080f901fe3eb418f849303a202a41b183752106347a0fec0fb00b2123207ac1b706f5032e14f829501f6080406580f506323eb428285c70656334a071c0830102000423b83ef09ae127407184fd09fe0d8c1b9837503a2078c04b831d01020dd41b9849d09ae012c1f7851d03e20d1c0fe85210af205cc6898c43070623721a3c08106ea0fbc02580650af218fc665851f0d6d0c7602580ed19560194320863f1e66147c7cd84371f5a)) (q (ReplayFast.packedGroup 6 0x1a5634a8710904312b42d6481f865217da40ec13f027a080240dc4210c11203e15e8753020d202e102820100b23f0a404c23f0e360582400c48309fd0c0e11185650ab20c0a3fec5df105d1fd62868a148fe7143458240a78446029a3f4c22301cd0dc62ee83708fc708140ff84a903151f8615f818d8ac60632318c0f9217a18c426b80aa8fbb158c3058f3e8f873cd427786308f170af486844d18a7e13442b8462b857a18aa3acc86b10de00923a9c71b211608fa2d2c7190b491ce617290be8e3708fc24382428e0f1c6407940e18b0e0382381c4ad0b5107ee11181fa8dfb109478a469b893a1a6a069c58701a51bbe14c823d03cd18c62ec80b70156109425286308dd70aec0f181068dcf17d40f3403f862e428401f81e48cbf0aec0ac865e8dcb114422b85188dbb183c17946c987c22e3a362c1af0366066473846bd9bde069c6dc46338c663d845f646bb8666376a33bc2d90ced1ade111825c8d672f7c0d88bee8d37127c30446999a1a35d40da8c028d0713247ce849f0c0519f624f85a8877b0ef420445c785b2060407885c68cf714445db46799cea370c0d48e408cef07240ff8f27015a1424780464785d2191a339c599016d19ae1738f0e8cbf02640f2465d8af6099a32dc2ab055226fa32ac149048919460a681e88c8f145c28a84068c8b05541224637857e3b22318cf150bd918be25682008c57054c11f45f58bc60912053c171014d0ca619487228b8f3bf408645a59b4603ca21bc141086d166e8628f4b021d165e2ef81cb0549164e07e82251e1d134e06184d28af3056412245218af21484566457984f609bc5bb4547813e2db229dc571048514861388a928a0b0a641004503888640b2269c0c10049125e14c828b048512561138546887f10fc0b544759016203c23044738832111e20e8a0c887b0aec083843983c6091221bc2250049101e15d8f0f1e36089c230432b8b460caa1d4c201075208121f7c2e90bb6168c2cf83ad9e3640c415243a980b2062a1b8c2270549042e078810a86df111c22185ac86d30a9478d81cb08c10d4601f8316869f0dcc1d740cf816e033c055434d8a120d2e21282eb0c110d1e28b84608657167c23043298c7a0bba18fc2cb021d0c76160809f03d50c4e28a835c86230b0404f8f18861f03c4086430d85760c2e04f8106861305540e1430388c20a040bf825e8503164c2cd846084ff088c81f427d829a070a123c1c903cd00ce2e9803283fb0cdc79640e3890a038a0fdc2e50b49071e01587c2830f0aec759404f809e3fd209cc139038d06061698dbc82e7015c35b416b80723fe20b4c2fb1589057e02a86c88293010479b413580ba3daa098c0411ed9040e16f8f111c22181207ac2e90a2e05d479340f385b217d2075c2bf0ada090a073c17103b5038e869831081c303c41e840d39ef60432065c2e10d3102de21282eb0c09029e171825c810b0a64144814d03cd01ce100820500e639ea041c2bb1c06090203fc4fb1e6901f62ca843880df0bac7f5406988fe421a030c02d08d61c3202fc0fd01fe0da2022c4d70077129c28c40338bc600c6217861c804f15842f5400386de13f2000c0030002009c1a683510065009e0008031010203e407f802717da00ec5eb803d03c602a403e83731f4100ee0008045006203440008081000601140138bed00be2fa45e9803105f60a7c14a829b179600ec03e8bf5040a0e140fb867b158a01745fe826700fe2f6201dcbd3009a020471d8be1007611d417d83ef03a2023c7c887f30ce22f6428f8ff5065a12645fa8bfd0652096a022c061000200c40408e3b000601145f680d31855011601882fb08ee128403487f3008a0382030c0010062000c040802717da01bc0348bcb0062034c5f482fb053e03f414a80ff0fe62f640ff81f3103a00941948bf5070a2cba013c001010200c4069909c8007000404080270062034c000909d000600045f6404581f203fc0f180a0804f0cbc001800107de02040188be517da009c1ad8be9008a00fc1ba8bd91f8a3f440304027891e0004018832f06a62f84013800100bf035c018402788d202041b983ef01f20dc40538027007a07445e78bd700be414433c8f5507823d5c3798bf9097611fc2d98c010bc6020a030c0d1179501165f68be5091e04f419783ef010203f407c80ff06b62fa417c803f06ea0094054804300b207440f18bcb179e2f5c1c180370751000e000804506ae0d6404083ef00c2000c26b849d21ca127404084d700020d5c5f08031065e0fbc07c80ff016e02140f1803d01a2028205bc03108ee175426481b903c63f6a030c001008a0d5c5f0835917d22f94018832f01020fbc07a882100c202147a3853f1802196c1ec8646810b2f745eb803b17f241fc33c8f571ff22f3a030c2f700022ff424b800106ae2f84040803101ea2f5c01d8475094604f4197847707de2f7441080611802178c04186bf0c6e02dc5e74083807611d4841830706c60efc7d4406197ba2ff45eb8135051a0a6c201824117f2151c2db853d046641fc41a867109a61182022c08108ee000402284a315d101160408477010a0114004804300020fbc04080f901fe00c45fa8bd91c760cb45f080030cfe0dcc7aa80a903a2078c5eb805f807611d47c8404587de000404080631c7601141848002808b02040318e3b08ee) (ReplayFast.packedGroup 6 0x10a41ec83b08be71044615840b115a0b4c459862f115e1604455889b0be516fe5fe86ae82bb104420588ad185622a40ae88b30ac21c5c44e82d30717086445242d38c322f920aec4110816057420888ab0716229461585bf0c1e22dc286840b115a22a415c8c3b0c5e17643928729114e12d46228d4b1daa033479182dd0e1e11841d684dd09ae0b4c1e283768e1f104461585bf0c1e22dc286862f096a3b5420588ad094e1c3c75e4c45914e14342d984c71f1a128475f870f86360f6c45745bf98560ae4208862f081622b439287291152431c2f584ef1f0216fc45384b51db2127424f8ee11eee144445b889f0db30ba430145bf8822102c0aec3eb115905160ae814501d90f462df83d10db21c3a1c5c411185622a41c58c4380fe30fe10c889c87170bb420888ab0b6610a431181330c5e104420588ad07b60fac215806f115e229c36f80ad06361b441c54a6989420c9244dcf73085518be208839b115517a614c88a918560d74144840b115a30ec14887250e5217a42a1862f08c10d76277835c8bd3102c4568c2b11520a443018f710696182c2108899116622bc2f4842a85a730ac45482890bde13bc20588ad18761ca439284610e2e22742848517210e129445b88ab073629a416988a316a2085c44d4a6985320a445348e1a987713d42b485ee8bd31b7c38c85e9116e207616c8eda8bd31b7c783830f114608ac14882890e4a1ca42f482cb114a183c2f58f350ad213bc1a3832b0c0517a636f8f07061e228c11188a10dd218f42f488a50c630a9c57845e985220a2436e41ad858a18c2030c1ad00c116be16185e882170b4408545138b8a16ba189c1cf062511ce207847285af0b5c289429f853e0004270828d03d501ce40e80728d470b4c3514715897e3f5202bc0570e2930e620784110f7530de1118243050e098261ac3c504851c2e165870a86eb12bc230435186ea0d42618c1b3035e3a0419a8e8880370afc2f7400d803600340524c2f844e0ed2611c13b184530ae207841111690ea614c82230751309e15e81069153104420688a88d671acc0d781b319f9308e09f81e696ff10342058b7e966710342058b328777138400040dd8776037260fc40d0816255a60ec47908fa09025c6c40f08162e3260cc2ab05522702504c411081a102c50446ef85761bba433c40d0816219a60bc2bf0afe17ba362c6c5182e066c0d88dba982f1b146df81971b950ef6112829d044e0ef20a3c13b028d037611280dc9433103c206895e86d30aec1b44481881e10442058a1886a312041a8459f85ca167c5e44c1586561822609c5db0446401a604cc09117d020e0ad84790105303e24182448d6f016435b4b85881e10345c2444f889e110c2b84c0d9fca0912604c8bb041622f2602c19b02e53006325810e974f103c206840b174d14ee121853f0e3614ea5fec6a1085516b622d84510b59166e38c8f0703920b842cd4b1d897e2c725fcc45b089215da3e1c2eb0f8505760a490c102ba0dfa5e9c17d04c52d565aa8bd316b52d562a78b548b1f00bc2c74a9382e23944065491b92362a4c543826915392c6e58d8b5a8017002c00480c697eb09d413c8b908bd313dc2af85e88f8703ec2ed8f1b0f852fc621090c897db054c0dc4be98442095e16882568acf159c1214a5b81e2296a185c2c10615169617085a496ab15345aa4be58572009a11dc2a704751506255854080ff0b0c03f425584420b1c4e690db04a92f8616185570bd52f7616182a497b3120c27e40c989e213dc1954015803600540644bd78c1e0b7c15a82f297a715445dd44f982a213e40f445458a8a0eec1164bcf921e17a25e5c41d134d2b8e5718b4d15ce2d22571cbcb15ce2b8a5e5cb9104da2d8a5e4c22b04bd2ede0b882e10ced2db60b882e11e4d207e166881e829f053c0dc4b4f88a6116428c4b439e0e1c642cd4b37854e2bca58ec17903812c6e1348b7895f704ec09e81ba8cf72bec33d8b42960f18641794afb8a1e143459b4af984520982579c2cd15e309dc1774ae98d4e1c6476d46938b061a4a573c26904e22d62571c27716ed19367838719106243140568ae2850b19341424ae38a120822349c2d304da08840798e350d461c7405681c50d263d9c0ff45f38a1a17ca56cc4f50abe179a562cf350bd613bc27a903a955f12842304a77882e2c1a339c60b0ce529d60b88f1e94e30b840b88a710cda1c8407990c50af614248654a71906202b4531ca63019514165a880e70bf21412534c0ad03fd29961008a638532039a530c22901cd297e05680ca94b70b4c2c58fcb030129260be81fe948708a41524a3988fa058a1dbc229076d169678387190b4a0a642cd4a37819a3a72514c4790992113c2b94a0188fa07a24e6c2c705dd166e16c859a861f0b4418749b78a9e3a7a4dac2d31dcd2686020904a84af03c412b8eff021924ae23c85729237246c5a4827516c5246e135826f1699246616e82f2921f07ac0f3803d20c117ee71e85fb11eb069c0d28dca8bf7068c71e43ef8bf63c541f748eb8ac621ba46ec03d047d21ae2b6886b10691c1e38386a691b70b3477343478a2a0d1a43cc4a90a3121c62c18df090df0afc121486b86f60912428c01f0022028241ac2bf0ada17ba418c2d9021d20be0cf8dc28d071a0c414c47d08f20912413c509015a080a388c47f09fd))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1a1c0b74053836e014c5f741b7827611f4557415f83ea29ba029c32f19fa000c2ee82970bb2176c14e8c9300a6336412e819d049a2a640328d7109320c9c0af85b30b6e16046b68a91090e0f6c2b8415f833a17640018a97152a1a5c1f6822f151e41842a98d6c80cb17742ed84ab097d014e38287850269000e0298065065e3fdc032800300a606dc5f38d3506860d04698815f1a21019602981b70006019469a86f71151019609d805306ea120c25785df0bb62dd40c78053036e1b2c41f84af05f600bc649804700ca19047998c2b18dd2dd6299852d0a3235e241fc83f0006014c0db813b1a2234641ba84830a66347241fc00300a606dc2ef85dd02760be42448fb306ea34f42968d348faf35b468c8d7118de10fe29e843e86eb177c2ee82fb06e9000e00186cb80a606dc5f785df0bb614b443c8bf68c0714dc5f7415f851e0a741a9860320ed000e18c8053036e0a3c14e800302be0cbc19c88a320ee3534301c3c5048631720afc053036e000c02585df0bba1f5c17c84891f6635a40af86cb0c92180c0148c212162314a0afc00300a606dc3eb8bfd095a35c40af8c928faf014c0db80030096346401786030c7e1f5c7cb8c9302be30546b847d7989a35d237bc5df0bb621e2001c053031e177c2ee848f06761bdc17c848917fa3ecc256883f0fae3fec00185b916ea3652001c5df0bb2400c29b852d1aaa000c6bc47d7907e0cec37a82650fad20fe02986f70bbe177424482f91f6614b468146f78dee063c41f8c8108d200bc38685b3189a3662640c469005e012c0c785dd0bb2121c2c6870d0c8216cc7998571077e319a41fc6f71a4a121c02985dd0bb614cc68e852d1a421b9484346f78676123c0c786f719e23fec80486f48def063c19d804b0dee20fa63ac5dd0bb631c241fc467091e3f4c7fd85b3107d31c625685a698db177c2ec85370a662fac0018bf298d312ac1e985a698cf11a41a0830498c7148c5f24c5d8262010602082a1051e317262fc46508ce35f46ac874d1a81148e2ef82a1052e176c25390af03fe148a62ed0b11ea607aa62ccbfd094e35a462c8c2103c614a46b24c5997fa129c6b482a1051e01ec0f5874d18a714bc6a64c518b023672623c5d718052abe2ef85dd05f62aba5bac4890bba17641e285710ba63672593c4a103812c7e2ec85b30b6a34141e2844e907f3134686483b8bb61b9237bc6f504ca1632376cc3520ed0c9e0048c6f064e1bb2348ccd5199a33443a68cdc8b63177c2ed803a8b1b0d0437b44bf87a616c2191c33b06823442029c29d052e09740c783fd08020704624858d091612fc24e84a107aa014c6268d9c80a7014c14b829d04ba20ec19182a1052e08042ed8cd11a7a093c58f432385420a5c10085db064632146708251079620fc2878b748647176c035824f0d0a1a441918c99163f07d441fcb23163e16045934323849e176c1e5832316ea1bb42868c7690770a8414b8201053a09746648c8719ea340c12983cb188d20de6a486cf9a5a0cd4601458d82760a7414b825d038211f462485df0bba0ff42008bfd08c20bec1ea86cf0baa175c262883718a2314c6a4883b066a322c6788d250796163241dcbdf17aa093c1e5883a8d9f0ff420082fb07aa0a7414b825d0d9e20dc628883f18a72ffc6a283351a5120fe2ed883f049e094c6434c5197b6334419a8ccc8d9f0bec14e829704ba063c19786cf189a33b41fe840105f60f542ed8d9d049e20fe420883b0b0220fa626c5d91897176c219861c8d9f33246438cf50d9e342241bc3fd08020bec1ea829d052e09742ed883710b2218c2c58d0919d2093464e4c498bba176c24f85cf0b51311e0fa8b1e988b34342dc8d9c988714b46aa4c2b8bbe177409d8bfd08c23464243816b1ad930562e68d7497fb177c2ee813b05f21224230494983e2148a459c5df0bb622cc296803b1a0522ce17d85df080a177415183fd027622cc2a084610916129c4a48be58a5a34824a4c4690a5a12ec2dc8d8c916f14b46bc48b38906121c45984910a663372459c5331ff635f2454c52d1a79228e69a8d19066a2fba450c46908ce349244dc1d71f211f0e23483331fa51c3e24e84a903790c8e02a83cb064510fe11a843e8c8f176c323468185c2305233cc271139913360eb81a50999013e02780af0c9e1a020c9c679033a064c6dc462f812a0dfa301c18f00cd17ce024819900c90ca6194908c8bd317a46da8dcd032637022f4c5e90352067471f45e99c96065473945e5874625222dfc09703d10fbe25b82730b850e2e2b1801a820710444548c2b081622b408188a5071622cc2b085f2871716cc2088103071630ac4548429114a188c621438b882230ac454838b0822040c4528c2b081622b42b088b30ada228413b82a70ad2156c1e882eb084a03ec31785d90e4a1ca42df89cd05de228c164889f068e02ac30485e90bca0fba2dfc62f0b7d0e2e38b889d02060e2a1e8c4110206229461588a907a217ce38b8c3e87a3104408188a511320b2c317840b115a30ac2b68561114222cc0aec2a704ee16fc17741038822102c45687250e5230ac45482b905a630ec459815d116e183c16f90c700fe1a942f587c309de227445085490ab622640818421115e17cc301857b0656228c078826d07a117ce3928729068e083444f415d8822102c45685f302ba) (ReplayFast.packedGroup 6 0x10400185df0bba17642ed813b060a35341b28ab90fce1f9455d8f9b09c6118435a85270916147c6b486291f66129466c8d710b122172182c53300ab00c419385df0bb201540fecbd91aa102be2b885d31ac101560278031064e0e1c0fe853700aa0c1423883c102c602bc6b2405580060d9c55883c100aa35b20fec5dd0bb2121c2b885b30ba617546ba81fd1b0a000c1bd8c32870f00c41938041000610041e3853707ae0e1c1f28a9f07d22ada1f2c00300820f5c1c383e30726104a1f1c3e315520f9455343e387d20f8c566441395820fa455043d787b20f5c54f8aa707262a821c3c0410006176c1c3841308ca2a941f18ac907262af2232c5db0b022ab41f18ad107262b0a209cabb0b022aca1c3c4870bbe176427e85db1aca3cc40364305800635f41bd8c2c815f010400180af06f62fcc025802f14d60c121a4cab90fce2ac4230854d097a2ada191c5d915462aac2a68aa90bae3582132c5331a99067e56384e91561058e2ef85d917b102be23e85df0bb213f461240559a0a000c3f385df0bba0a5c14e813b08fa1184251849f04be33946ca824f1519013e027803118d6058c1938041000610041e38487015e0154637416380060d941b38c7306f6302a057c5d50bb62a7c55b8abb07b22acc798858118f901562ef85d90a6213f4639404f80620c9c635804f0bba176402a85710ba631fa02ac03118d60c6402080030bbe177414785d9053a04ec63d8243070e058c008803d08c22f441ad8c0b06d6127463b404f80060a3c2ec829d0802120c243871b18e631ec1e3836515622ae42a98a82806706cc5f94031806600c40208055009e300c6868467091e3fec3798f33015d013e02a804f0d3102be1a48d2c80ab00c40198467015e010421780670b661734694805517fe1f0c3798f330691019e2ec85db0c39015668481b517fd00ce057804f1ae23054057804f1ae234642ee82970bb60a7401984430b4e16a41e48c9304ba2fbc02a8041005e1acc033863f1f2e0c8424986f71ad100ce057804f1ae200c467e8d190a92000c2ef85dd051e0a74200813b04860f1c6378163046a0f040088a8508c22fbc256819d19b100c6018804f064635b2018c5db006211a423280328063010401886f30dea3ccc132819f1a4a2fec1a4c02f08260c120cfc0af0082067c25d8c6517c6012c1a444bb890e01042ee85d9097615c41df830718ce00e45e844bb8ba617246ce4031891e01042ee85d909aa121c0cf84bb0b6600c42b883bf1a5a31fc01c83070d7e1924601804b0b19067e243848f015e01042ee85d9033e34246788c610b9200e42b883bf060e1ad47cb852318ea321c1e480550641148e66481a117bd067e0da819f17b6121c2ee85d917fe17242b883db18e913560208d05036212ec2d980311b310e1e5558aa30aa62a02057c387015e013c0208003085e176435984999556103c5534387815e0fd401840af870e013c6ba8d911a5a02bc2998d84815f11a402080030bbe17642ed837b090613f44008c3306c6074401a8f9b0d6a1ae428f864f015e315c7c480cd19da07c460243878a5a15ec02780411aea00c412985b30fae33f2191cd7504a7174c018c5d90bb600c2027c359009d07e60ce8fbc809f013c0fc800308fa3fb402082a1052e39a4100890b0bb6143c4a941f9809e000c23e8fed03f201040018e6919c2066446c404f81aa035c001847d1fda0a5c15082050082013c6148c0703ee0e1c597404f800611f47f68297054208140fc8041080a0a3c1fe8401009e07ac82a80090f1e094c6278d211e7635e2027c029000611f47f682970542081402085df080a0ff42ec8401097e132c4008e6906c6122c0e8825319c2313c0cc804e84a7429c61e819903ea29ca0fcc003188e0d642674041865e07e41298e610082126419186ce897f177c2ec84fc8933126419c83351a2912665f5833117c5010619782531cc201040fc8be71a220cfc69884919a920c8e217832284a707e4020832f04a641dc1938431106e0c8e2ec85db06450c9e001840506f20dec1bb43238bae1872129c1f9065e000c26781f90006100412989a11fb9094e147829d0acd07e60fc8041065e000c147829d11461bb44d041f980820cbc0018137134241dc09b828f053a30d209bc32317ce0ccc5f140539f4e2fac19d8d30808304dc02981b7008234640b7c1b7000631640a4404180a60cbc1a1816f008206cc0fc404184a62ff402085b9163d01061fe82fb0276177c20282a309121504001814900823572129c5b30bba176c1298c691a51094e2dc8cf083f30bec18c80030bbe101415183fd027607e424489a117fa41dc1ba8541045e129c1df82530a5a36341e28d890a7a155437f851f04cf3fc464c42538d22149467041f983f2333402e8e4717c907e60b38c6282df014c18c832f0bb611940b78d150067228468e80331a5905be83b83c518bd04de0298be317fa129c5fb832f036e2fbc2958beb0006052424482a1051e1d3484a81ea80a7014c1a0813b026e0dd45ed85dd0bbe0bec23084a707fa1014151854117fe000c14b829d17aa099c129815f97ee2f6c15082970402066c0af413780a60d0419784870906110c23482f5052e0a747b7905b008601745ea8bdb17e62fec5e684910a462fdc26a81f9026e2ffc12e8064826f04dc29e82530882)) (q (ReplayFast.packedGroup 6 0x99c28c850908561b8c37d84db096214e4270826705f2415c25f44db84ce0bec17c835b09b610443ce453d8a3214f40db8267074a12fa29ec5190256146406b80d5036e099c27184510892131c28482fb05f210ac37186fb0a82189426a853d096a3b1c7058eb11c0237bc58085388a8306dc28c847107551466394851908361d5a28cc6e50a3210743bc807f08ea183409945198a32183c03f44698006079a216c42d08d10f1e15f90ba87870bf417c82ff07860f1a09bc137114514f6430841d0f3914de13384e30bfa11bc312453185721b72297c2fd05f2027c1bc452d87361d72295c121075d0d961b28848852b182c2ed8f15052a0a3430285c90bd5138e271812107da149a1b2c3651085149e208840b0f5114961d187508a470e842f24519883a1de226dc2fb05f2136c754833309d30cec6e844e387c21d9c1fa842907621d741fa82fb0ea20e6c18d8ec30bae136e17d82f91d460c1475e447581f611d226ac7b5083a2252266c6df085512fe208840d0f4111d62ed86fc87cb02541bc42678ede099c09087b084cf1dbc1f2884d083a224422b84510892008c00c801108b6007c10c847508e2099a25ec22311d512ee16e82b905e5122e166848a895f0b140834493834a3882248c2f905fe15b41e3448b854e2ba45794489844209b42c3825688e30bf417c84fb012e0df2237c5d908db03e478a44698f4210643dd446584460b6c12e442d883a106c43a4413910610743d444099102176c442845108b621f42d38c50880b1cb43ae8f830e7d0f96095876e87c71e04090872c87af0e543ab43c181f205ba1c3c2190ffd0e0606b806286f713a4275880286d711bc44d436782de0ec21b2c31b108d0d5e43484e911110d4e3bc84eb0e6d0d261cd87a4864f218c42a87c707060e04781432386460bec17e82ff036e10cc21683311a8e3524204432385f210cc2168d2d1a563c52182c3410d750a8e16580d9015a043a133c41b0eb1099611182bb20a507f617e82f906f906de2188433085a357c6b08f14833f0b34177418987360e84432416f8bb6107c78a416b82560ec20b1c46f0999057e26b84db040903a6221844d0a0102be023802d18f1015e1e0816b046a3ce202ac047204d013e2b6903c808316ec26f403b9cc2025c0a44031883e0ec2017c02f159a12e45ce402f896e12d45534003800600bc4d0828f053a00c41a986ec806300c4020803b1ab10106018802f091217742ec83c5015d00ee017800313420a3c14e8e9a806b2ffc127815e806300c40178bfd0a6e05bc69a849d0a5e34f2018c035005e2ff401885df05f217742448fb309461acc29b8535000635946b4837b06d6308201ac02f00622ff42518602806300bc5fe8489006231b42978bef093a2fda018c535005e2ff402080030a6e14bc01d8d691af23384018849f06f600d46c680290312015c1cd835707c641da01dc02f17fa122c02080030bb612746b28cd906f630840148fe3007500d67ac8c2880672e645cd8b670b8e294a018c19919c100be018802f00ba12bc7a08ff6805f013c01881b7006600d402085311a323364017846d06ca07f47cd404f80aa00c40db8d650a6e00d2018c033006a0e4419380310082000c688804f1a6a0d6c0b18d3906f6306c1b380e882c700c4688804f1a6a00d41c8803306b60c9c020800306ca03a60d98a9e809f00c401a800308fa015469c85271a7a3e742eb8d48806700c401981b7006a0e44193853502c634e2019c033006234d401a803100aa14c469c4033809e00cc5f74055806a0e441938162809f00d42988bee806b01540278031006a34d40188490806b06dc02a85b11ad2013c294803480ab013c2998035806201546888d3917ce000c1bd8c1b006a067c69a80410bbe176c2968d3d02c621e41b18cd101d207f634e85f2833f120c02085df0bba176c09d84bf17ce067c66884a31cd211841d286e50eba1df42868d3c833f177c2ed8199009217cc31f851f065a3d3469e40558082000c2ef85dd02760bec0db80331a3235941bd848318420dd4230803519b2122c2538d6903ea2fbc01dc199009241ca019c5df0bb600ec09d805503360dd424180328337066c1824055808204ec02a88b709060dd445940558de2147c17d85df080a0a8c1fe813b0a5a35e424183750a8233841338d8c809f177c2ec832703fa00c469881b704c900c602a8031009e33e40d78bea80ab177c2ed80551e9a00c41938163033e14d46b2419f80aa067c183c5df05420a5c2ed8519019a12a40ff419f809e000c7c4819f060b06cc5ed419f8336013a02ac52f00620c9c0b185351af1013e02a804f0062067a02ac04f00620c9c2ef85d908fa015427e8d1c833f345429b8d1880ab11f4018804f1a2a177c2ee813b0a4e348424e883b08c1013e018832705ee010400185df0bba17642ed813b009e00e402a846d033e11f41828365153e2ae43f387e515763e6c23086b5091612f424e849f156e149c2718d8d0afa18a2182c19f08fa0154236804f007200c41938041000604ec1828323077e0c1c35f8649204a2faa191c5dd0bb217542b843058bbe17742ec8401078e356419183c1069213a4563419f80aa013c0188327000617642008305090e0f1c1c385311ab20f040cf43879a9a35b41b283c115610c1602a846d009e00e4018832705ee) (ReplayFast.packedGroup 6 0xcdc6e440a9800a120c8434081800a017c0314031800a167c1a3401f942a3c14512400586a600140db826708220f8a002c1b704ce007c1a98031000a0b2c040852d08561b7c783810f015a02a439b9069080902a610c8030810306dc1338411024206dc133803104321e2425f84711871007e040801f036e099c09082948103007c0db8348803f0f6c00f405585ae3bf47c1401f8102015414681b704ce0d4c018801f0f9e1f2c245840f0f8a1f4424883f6803f0204018828d036e099c054908d1c6a1c7439086d70d420bec208842b05fa0f341c1801f0f490bf614681b704ce00c484687210d420204292842a85f70bec3b340a981521d9c05482fb836e0d5c13340a980aa06dc133828d0b021dd420881210f6902060db8267081602a402a862306a60fac1ef85270812109c236405587ea01540db826707da102c42b405585f60fb41f081b704ce0c9c040842b0dbe0bf41ac8031051a0b340db826708561b7c38c85f711b601542cd883886b300c414681b704ce1c64846858b06af104409087ac85fb0bf4040c1b701010bf60188219006206dc13382fd05190c9e0db826706a6102c3e442fb87da0bea191c07f0ba61c5a17dc1b704ce0a562058762851b1df414683eb051a06dc14a8266851b06dc133828d07da102c442428d90c6225c43d803106a61f4c16581b704ce0e5c3be842b02421b7c37487bf1e0e18f41558f83021e201433c882d015a09ec4208a630fe106de14681b705f50a361f9843305190bee1f8832310c506de1f9845108b60f742d3835707e20d4c00282fb064606dc3e388590b0238d442a8327070a3b321abc3f307e20c8c42f435386a60d5c1f3826686af10441a98475022e03ec01887bf06ae1ed420787bb0bb23c5421187ad091612443c9435787da0d4e08b811d0693149c1334333855619e2146c3dd000a0a32018c349024202a4199803104cd0d26054874a866702a41f8832310850a3620f828c85fb133438c82fc85ff188c352402b8c4601fa00fc391003e00aa17ec8db100d0be620f8600852b219c29383a5003d067e155819e851b181c30082e50b5906b630c807e83130b6c83d416f85ba3c9a06fc09303c9031e3078f108153048c095812f0206099a04ac2b9160d02061d1826680db0a8423440558a1e143441140519c7206646d7402b805621941ce885480570e4c1cb885280470acc81c40119bb2031c6f0400585fa0be400283910022099c01183790a5a025420883488047004413381890009007e17e82f907c9004600283910dca004486a83bb02dd00460088004803303440314011825a0f5c3ae4005800a00ac01186e500220bf417c801f00320f040288081014202a41d3837680a305bc1468f3480330144011826700320154208878880ab0864018c4110f35006613386e509c6001401580230bb6112417e845b05f242f400c837d06ee11b404a85ff00620d641f585710eea01540368eed0b6e3a5a036c5b50b763a8202ace9f1dee16e47754019a17a06b42958edc800b00ac01186e50bfa176c00c8011003e3c5407c80550152001202ac0f90032004417e82f9003e0df41bb8381014100ae37285db09c200ac2fe80011e2900ae372802308ae112427f802b09c60a5420f826680571b940118457089213fc28085db05f600ac23682c5084217fc090810706e63b0c7188ee507961d9a015c4e10dca00ac133800102dd00ae372802308ea115c22484ff09c201442ed845105f6004417c84290266000478a84210bfe01b426383f70d4a059406f8e2d1d4e37647098eb1067600ac02a8eba81bf0bec17f8ec71d16378472f8e15034e0d0406f42ff86ca0e1c19a80c7866637ba036c2fb05f20cbc3218ee51c2e3ab47618e311bd200e402a405182561b94091806d0046014406381fd85be14c2063c8510892116c040826709c615c420984d506a6115c22484ff1de615343bc40818bb6107c22b844909fe0bf417c8f1506fa06b4040406d8dca008c09180510c2a183c309844908b615c422b84ff04ce17e4284812b06a601b421584d50dc61bec29c85b90b6a3a62028c1230dca008c2ed84570892006417e82f9018e014430a860f09fe07f478a8081035a0e041bb41fd8046115c22484ff04ce21440fe84be835b0dec40a84ed10e9014606386e50bb601441e183bb218d0146091802308ae112427f805110a207f421640518046115c22484ff0046031c37285db1e2a048c00c82fd05f20e041bb8050818f048c01186e508ae11241ff85fd07d6031c27f812b05fa0be4428837d00a1031e22b844905fa0be409590c710a20d9c7ef405188ae112428090c70859008e26d812309b6008c37283c102420c2c1d740238dca136c1e0853704ce138c2ed845708a206b428e82e905fe10842ff8ee500a20d5c07c82c103920a9429784570892008c00c845b09fa1a941168107091a024c0f180cb01da1cc40d18e9480a303e40e482fb1d860be4756852f08ae112400c845b003e0fdc197835709fa3cfc0908bf90d16031c37587e31c2e38240768e95031e37a4028858e86af0bec761852f217a3b741ab83cb1c610bfe22b84510dca136c28e852f058203e42ed844905fe11bc27e8518835b1b9426d83c10a6e14bc22f845708a211240d684fd0a3a1b9421282c101f2176c17f85198a8e3c6226dc53d036e))) (q (q (ReplayFast.packedGroup 6 0x9cc08840a9856607240f2815905ba028c82c848306e23c6c2c98059046e135c0548185032202f40c1849d053b0b7415982f320b21b140e48f170866238c17e829d0cee23a2181c35b07d60c5a17ec43309f60c2c30e82fb87da120216bc435075e0ec427d83f50c3901667e6805902dd0a868098f9d02dd016e02d805d03fd068e0d182a1036206bc6d942a1834639240d98dae8347068c47a429d945e103451840a385660a74001823e8027004c00480a2852f03c4136858705a21ac2086c64b02190a5627d831c85030a4414c8b42839f073c1ae42618ada10f441a425d9e123e0a12dc0470c09094e2d0859d0081093e77c819e849b13ec1884237839208da120c1c91e8608de0ff8f19015207920f0c41f0c0a011c30341df83be0784152423385862f842d78f3509e20102023c4a51e6a135c023423180b63d420fcc4d7094e0102076c37f026203b203bc4d900ee0d82002c0050d0107560028368837f001460b41bb800a10da064c005019106ae0028ac48353001418141a7800a0d1a0c8c00509a50616002864683070014203417b800a0eb20bbc005065501ce002807280fb001403e405f800a017a0b9c005210d01a6002806882db00141404163800a15fa043c005010d02be002871280a700147d94049800a3e02023c0050bd901060028460804b00140124035806a01042e680ae806b05b40b18049008e05dc0b98053215e00d41a18c42806b000c25881bb053a0a5c12f803517bd05de0b680d5208e01020b9ccd506862f6a0b6c0af0092011c0cd84b10082000c15082970bb20a742e685d304be06ec0ff817302da3104219817682db000c14e828f048205b40328a7e82e7000c14e828f048217646648ca519ca08cc219817282ef07cc53e840f14f105b6001824f1982365462a823303e629b20b1c0490962011c00181bf03360104147829d047e2a0403285d31899011e02484b10006070c359817702da0ff414b85db053a058c02c8115008d05de02080491fee12c400186b30386014c21780af00060a7414785d3048201942ec81739512103c543416d82da05cc7c4830682e70104219816d00923fdc25882a1052e176410286b302e60354029849882e7012425880411fee1acc0b6904700a623620b6c0490962000c0e14163a06609840c2414b886a356209bc2691399012602480410bae3132057c5d918960102035c5d1125501960018065195232f411a8c5a80cb3e8c119823718c101260208003196633f40d1828f053a2fbc0e1802d029609046b6823320fe2a04338851f009201947fb813680cb000c659806514ba075c0ea80ae80932fbc0018cb319fa068c2ef85db19b20124035832d1ae235a40b184a51a6a25240b9414b8006070c5f78cb319fa068c0a582531a9a05b47fb8cd902c60a546b8414b800632cc5f78cfd034634d40bb804b029634642c78c6e82ef052c09b416d867e052c68c416399b2000c659802d19fa06a42ee82970bb60a742558c9304ba09342d485b30b8a137c6b6414b8006177414785d9053a121411f85d30ae502be6108e3b1ac901b60d3819119b10186001806d00c232da036c1d703aa3092032c00305420a3c0f28e3b00d901860ec8c10808f28b45568a7300aa2a82021c191034a2f6a020cc030082011c0218d75015e01940018061198902be0018cc5008635d40208047180602bc7fb80611a9102be0218d9d1aea34340018cc5180633b40fc867f1eaa06ac63f40438082010c6248d9c8087001402080431a1a000c6628c03035200b42ef829d080202bc2ea8d9920fe19c428f81f919da04f42518715031502be68683270082011c001828f053a0bf41208b4b04a23282023cd0d0b66011c17d8d9d0b6e0bf46cc40478b66343400185dd051e17642ed829d1aea16ec6228d990b52110c16b40419806052c6ba816d027a02bc6a4837500063314686802d0352092c0208d99090a34b41a0847f1b0a32840238162829702bc6a48043052e0a7412d8260815f00140b6813d1a1a000c66285df05421774147829d015e35d4251846108f211ec23b8c1d1b321b3c6c281e70466075c57040af9a1a000c6628c03035200b419d846b194202bc3208f550462052a0b6c297053a0972021c297053a010c12e80431a1a000c6628c03035200b42ef85dd07fa0a5c2ed805902ee01740c1817d022a35241aa816d1aea0cec2478aad14e628b402a8fac82db34340018cc5180606a4147829d08f211ec60e8d990d9e08cc54040439a1a000c6628c030352177c2ee83fd0802010c02e8d49194205b46ce83d504a20f2c5488b6902f61b3c19d835508f635d20b6c05d1a92300c0018cc50bba176c25685a90b9e16cc0308d748087010c6ce816d00cb01946a4416d99da34340018cc5180606a424d83490d0a05b21a4cced0936010c6ce8d0d0006331460181a9005a3d5c1a48d9920fe19c428f816d82da32821a4c5d90bb61724268900b05f60efc6968c671ae9010e6868003198a300c0d4802d19da010c37c806a85fb000c2ee828f0bb20a7417e4327800633142ee85d9045e08cc6cc85d512550bf611f892a85f717742ed867c85af08fc7e74231800633141188c7e852b0a5c14e857b04be3e4a146c00505c207241118e230b2603fc14f88dd004a1adc524428b85be206a133c299051608fa0dbcdc71b96) (ReplayFast.packedGroup 6 0x2b3a09dc12d134d014e17085dd0bb63d0c2ef81c903fe3c84029412785c207240ff817d0bb20b0c093808701fa290a093c2c30bb20b840e4829f1ebe0902069c2a701a5044e00181de80c70b44031411181f619aa06fc33d0609035e2618308809f0afc027407786da01da069c26904a9031e15e8752818b0b840d440a385360ef2041c477010502862108f71039e094a04fc42104a6181204cc2b905be183c12d80c6810b182c013406d88563dcc40e406b8b4a1a9a030c40f11ce103c20881211351008630681e0803b0b0c27d8e6e801f031422c8453027a04fc0a0813b001e007415a8c2303ca138400080610042019428d82f100da01ac06880a080d701ac70781f31cf90086091802080c304fc0a085db05be0a92010c0210eee1edc09f813b056a079404b841b10e5008620e8060803b003c010801c80cb17645ee40218426086c0a387d8803b003c40c8211028e1f7a007c0c5027e04ec007801d0e8e034c3cb8065013e0082032c845027604fc069841b0f2d008620e884e803b031409e816f0146176c5a7400f818a086c042800f027604fc0698064802f0ba4152400f810a1074007809f08220262007c12d001e005c010801d083610443ac40d38582037a062c0430ff6051c10d87d480b7016c40240a98442296a051c2dd0151028600b801d0226031204cc0991119016e3538f070e32016a032c1470f05018e07880d280b720c441390c480a30bbc77885c080870144021828701450146032804305ba0b7c028805b102d0146021812b05b60b7c229845d0276018c2d487410e861dc4028873280c7048c095877705a6018c3af406d82561cea035c1f703ea381a032c40f013204ac3b54063882e0186095872480b7083441540518b060abc13686a303a63932021c051008604ac091844b0bb21164007801d014213fc030404380da112c22e80510bb2010c2b9845900b6366403184ff1afa14d40a5406380da112c22e80510bb2010c2b9805b0bb618746cc404380da0264028828f0bb20bcc021806315f61fbc20787ea8087176401a813d08ba050403585cb098a097c021821700ca1f6a021c13d02761fdc3ea87f904d6010c65440a3828204ec11f406d81460142031c13d0276066c0368cb280a304fc0a080510572018a028c111024e0144095873280a3051c15b800f003a035c0ec805102560282028c13d0276075c02881971bf5049e09f814100c70a9409580628223044409d813d08b2112c27f85e8822304f409d81b901af04ac3974063801e005c00e80f90142018a054c13f02820ad461183bb0549027e27d82c318450266097812d0e8e04b4042c21b028e1cba02fc6231e69016e40887f70a9e204a02cc26917d100fe0bb8f68807b0b840e4820501f20b041528229045608dc0458099004900ce1ca838c80530e8c1cd894a802704ac009829f01460b742c981c905660a6c46e807305e6090c11f814d08c6017c02d813b051a144c01e8633007e00a430988e111aa161c47240298a2603e41ff840301f600a40198a991596161c569841d0c322b5201fc3ff08060f52019c51301f600cc51585830ba628ca01ec0010a6635ba019c3ff08060f5447086c711a900a64d58981133a171c1ea89a4802700a40198013012e027c0814013825607240518e2300520b74787803f010a3bec01e8123002500fe16e82b305e600a40f1824503920dc423f8033085200ec01f80590236123201fc1e3048a11fc2f181850ba6187201dc20502e607fa019c02905ba0acc17980330076078c2fa403b85ba0acc01980a31e1e1bbc2f7403385ba028c78782b303920bcc0888efb010a056c01d82a10c3604ac019403b8392044477d815b0052028c16e8593007a01cc0c282b31e360bcc01d80a90c3a00cc04b80d7010e016c1ad83e9007d00ce091803281530b74159843305e5004e7e380130fc500ee0e481111df600a405182dd1e1e02140938e610076027c05441278392044477d802901460b742c9803d00e63c3c042812f024e0344857815e824f0b740e480a31c463c3c0148111010a04bc0ff87e300ba057c09380d7036e060c5e58ace836f2e7c20e8a04830730c40db81b11d5237741988dd282bf238c183894d076212e4754411180520b740e482b306e2028c2c982f303c6091423f8111012e02742798073030605cc24e870f0bf610cc47141118052078c122847f05ba028c0e4859309fa135c0af807301a20264054c12f006725e420e88b08053028c71181c91e2e0b7405487e3053a416415981e509060dc40b982f31e3610cc7878159037609cc2c98191017602b410f81070052184c145810302222322014c2b3039207940ac82dd01463c3c05481bb1e2e388c3f180bb05e63c6c1b89059090607e417e84330b26064414e8173015a08f416b803300520a04464897b1e0a2592140c42b0dbe3c1c18188c50502043c1688b728607143446786df1e0e043c1688934806710cc18184fb0c3a0f841fa830707460e6c01943038606148c183c94d07322592014cde51d7e37fc76f8ed51d1e00a423385bb03661c3214ec2dd0566072478b81e5015205640518f0f0376388c3f180bb1e36416424182fd0b2606440b7818505390bf60ac848305ba41340b784d7093a060a0fcc1f90e0a05ba139c2dd21c205bc25683a88223238c4bb893112de)) (q (ReplayFast.packedGroup 6 0x1544b1401392ea04a4009891f00e223ec1578219042e24fc04a88e080e3004c48f80ef00e2067c04d401381de004c0db88fa802703bc009893f043602e447041b78432048c49f412992e604a44ba41ab855a36a477c8678825303bc092840f12dd03be094893f027203bc48f812900e324fc038821b04d223845db892e81df04a449f80ef0273086447d40ef825224fc45780ef04362382094c139115d025616e8a71012a04a209cc4110271067e0e4829502e710344ac4139825e25ba094c9710d2624ba077c2bb029a04a4123407183e2086c10c88e111f62edc4978071123e053407782bb048e22bc094c41b083a256427d897281df086447d821b11c207c45db892f00e2247c05cc2c1029a091c0e4865f1e2e091411f8291044a089c23f867702e601ca038c2cb054e088440f8805021a142c28686a701de3c1c34f883100e202e432b8138823f0474463409b825225ba02dc11f0822016a042c0490bcd016e08f81e10136212c02d888b010a21b420b841d10fe223c2b08717037d021620d811e80b7078404d884b010a224c08f805b0fda09ec0d586a7033d06ae0f0809b1096021444982cd023e1c6476d84170356221a02dc1e1010a224c02d88250eda04643e6805510ed016e0f081b7107a1db40f0805b02321f3202dc17103c2026c42580851126047c15580e700b6088c12041b783c2026c42580851126047c1388583049e4232042c11f03c208cc0f081b7111e077c44582d31096094c04241df83c2081c0f081b7111e077c2a481f31096097c11b8887023e0b2c139825b107909ce0f081b7111e09cc027883284e7078443b81e1036e223c0ef854903e6212c12f811f05620b2c17786a71e0e3e0c08788250eda02b409381be84d717ac2f3828909ea13bc0a0803f076a052a0f9c2b90c1e17aa0efc1e103e6077c42541f383c206dc447825f03e620f416381e1046e221c08f825b040d07ce0f08877036e223c12f8237110e09cc13587cd023e0aac0f088050d5a1a240f983eb10b509ce0f081b7111e097c38482130b86209425884b721ba1fb2135c2f70da21b5403783cd015a15ec1a6838e84bf078413b82711066013c41e425b855603c40864207840e1f3212ac3b90929094e16181be840f0784103423783c2047c1ed8233882e21fa103c1190ed906de20e811e83570f6c43f409b83c2077a046c08d01360092023c5f9008d047e0d581b7023d077e095876c837f086440641ab823e102c0d581210ec106ae1ed81ab023e04843b241b783c206da0ddc625016d06de090876c823f07843d781bf036e1dfc0dd811e836f06fc16c81bf03c21ebc17b81b70bee1c7c31d87a307360e2208fc727023e1e620dfc1ab0f561ef421081bf0f3207843d7840f01321ee20dfc7bd040e1dfc16581e10f5e0bdc3d1839b03be10ac0df878d0dbe02b417486d1071208642848f430f0d081e08c8726835708dc39382f7040e0f3436d863d046608dc12981ab0f31081e11b81e10f5e102c3d3820707da1eca0ddc1bb0f45081e11b82530f321c9c0f087af081e1ee420587a70b0e1e54027879104ee081c119c1190efd081e0f082370f5e094c3cc840d08161e9c3cf840f0f7208cc40286af0d42081c2154253846e04ac39341ab846e07843d7840b0f4e10343cf840f0f7208cc0d582cb0f2a013c3c88af10f66158438b82190f0d08de0f081210eda08dc090840d0ea9090613b8832846f048409187490616086439a4233854e0aa43c882050f0d06ee1cd81ba840f0e6c3d141e1825e0784096874883ef12d42de41df85aa077a0f1c69b098d07861f881e3023a0784096872a83c304b40f0875a83e70bd417b84b507320d120f0c1e1025a0b2c17a82f703ee12d41cc877b037e0d140f980ad0d9a1b441c482190a1241a439a42058ada1c5a0f0c12d03c107e67bc83ce83ef0e640dd41f58c2e01fa0f0c11d0ee60fc417b872b0e9e0b2c3ad839903e606ec3bd841f0c221ce417490c90e8a081c28481e10ec906ee17b81ba83e71d6c0ef873c83c704b43a741e187123c2c18741df816a06fa0eec2e900410766286881e83a70e5470d41bf85ee3d2408741bb91b6143436941b78a1a1e8a0d5c2f701e20f3c36d866f061d00160a580048353051c08a41a7984e0af440781dd047d02960ee80a4833b3a5c6f7819d1cf1066e170817114c906560ca8eb1066a3b1a0cac34106763a9a0c9c2e1219906465aa8b591772154c5e1418385223c72060c2e91e4d003e00780c0824f003c0934053801e014a04cc00f0131027e007809e8143003c050403f801e00fa0bbc00f04a5011e007804682df003c1194021801e00820b6c00f051900c60078030800b003c0024163801e06fa064c00f0191057e00781aa818b003c062414b801e069a0a3c00f03210506007817680fb003c03e413f801e05b2089c00f02c5021e0078086815f003c0574049801e0122020c00f0081009600780248087044c0b0400f8086085c0074043828e010c3ef813f04321f52021c043027f0744007413d832639d472781951b9d04ee15d8c1280cb0b9c03240c382a2091a060c0c301822984012404d81b60134313405d80ba391a07ec2c50bdd014e07e8087053d00f617090d90392049c065803d00c204f201ec2e121b207240ff817d00a600f409380cb083a018409d413d825a) (ReplayFast.packedGroup 6 0xa6c0e7837b89ea058a1b1c2ed06c600ca084c10916762ec412ec25d06b90dde14883678532089c01d406b80d60bba019c033060a2eb40908446860b00cc182811914a90c160198b81060a2ebc0908a0d0556084c59a821915fe0d9c5b785c717520ddc134826f16a6037455a4377903e14345d0436785aa0d9a182c03306ee2e040908a0d06f600640b78b6f1756096c1828ba886f7084c59a437780662e0410c8afe860b105c1ed8ba280b70c1402d42a58426275a019c03305490dd65b1836d8b8e1b22152c12105490d2631c85c0806700cc20d834886cf049c0568f0504362afa064c21901910d2609083218436269a019c03306420d2420d82d5024204644c989eb0b8e287406e89e1054e09a43fa881e81bb037402d43498242106c1b643218242084c20d89d680e70b0c0e48f1905d2176c2c980730a2e14540b142d582e2298416a816c82af16645e98a9302e229840dc81dd032602ec0ab802486332fd413b8acc85ab02f405d814f0049016e0e4805a806700cc090841b05a90b6e10d8ace85ab11cc5114033824200cc152c41b13f1095e0318b8e840f105c2448b8907b62e3a019c41b0065067e20b8bbc8183084c522405b840e0b6a00cc1c905d20b0c09380d1017a006478c82af00b6067c0a5817f0181094e1ed8366822b1b4421083c9072a3dc428483890642170429c854b0b0a139c08a415b87b629da064c21b14cd00ce09081191326289450a803313ae056c1ba8253019205bc12b40c983920b0c174812701a202f400c82af1e32016c0a580c91ed1056e0908119132600cc4eb82e9072a0b2c2ec860b06ea0b0c0e4834913d6095c0ad89e1054a04dc3538f070da2043c05690690a120c6416a43498c1628841658349024e278405682a704ee30021bac12106d90dce1098ada86db08644df43698436084c53c4367882e2ce21b2cb21167e096c5224361961e28fc12d8aec8507105c5c442579326287451089eb04e203c42c382570506043212dc27104b50d7640282ef059229120c3c1870446072c31b43538d360d4c264435984f62a1a192c217153905660ac802483a714340e941f7903a160438e863903ed04fe1708171027e2f22118c231064901662c5805886af09a412d411589ca045218cc319071105ce2c1817286ab0b0c2f78835121d0d4e16184f708f217ba061c2c309ee030a118c231069b129c7fb8202864312cc25a832082af055c0a5418d857606321a4c5db00ad061e11182e5030e044c2d181791eb90d1e0e6831c868b106c452432d815a00f2195c619078d0c9e15482a711d90c761708fb681270b040498f1909fa0b040e48093055d0c5e05d8311817a0092184c2191361094e17484212192145404f86050b3a145c2ec81c90586056c0cf80c3179d061610c89ae82b70b0c17481c90b260614000829f09c2023c77d85ef00e6056c2ae814a830b0ba40e4818520b23bec047815b04a50c1e4388da885a3106c4f7425b85a2096a021c4830085077617081dc860b0aec84041a78532069a181c5b7087d0bf6120801282db0724065410d8596043202bc2bb02d900e601c805685ef0afc08985ea85eb0e6c4f942f187360e845be42df882210344e742db810e3c5a0ccc1230205065e0cb8e750332373a0cbc1af032d0b6660f82d314310b5e0d981a51cd90b5621085f907a90ade206840b17490ad623b8a0085172aa45568da9151507860a681e0837b40b47c641a19fee2c9c0cec28b038105460a881bc825306740948dcf034239d2152c4030549065e0cb8dc2855f07ac24181e4854b10042a282a4854315e40d4429d85763c4a0c2c42109e213dc0c281771ee10a6e0a580a0852b189473342418482040a149c3c5219d0a3e207841113f90a36208840b13e90a2e263828788fa06e2032c1c900c90a06143904884e70e6c1d0895484cf24247c1893a802f176c0e4801684bf0b2c318425989e2115407e4253830a01ca127c40d12c109061ed830b183d08de49e8415128908ce207840b12d504a6094819c845b158c38b40df9d52037c2748ea283530b9c0d441959d0a373c19a8e8a80230654008408b83923c5c103865f0115081e0a68292826f0a9c09b408b811600920f9c1c903c907b6160905283c3099c37341df893a080a0eec1711791009e161802680fb01f436c41bf8ac60e2c21c84ae81d3121c0f6400d82de0ba416280f90bb21f7430581bf1e7e42f42ab855f01d2052c0bd8575045a003425741bf858a182c79f8ad902be155c0df416f8c1616bc0b78be1037f052c2ca86d8836f182c0b741b588221034505419f89ee13c402041738e0e0cca09cc2590a862082094c1b5105d016e2ee8f5e809b016c026400780b6001a08fc05b0c69045602d844081df016c31640b9896a170200ac597022a0054116409b8822287a04ac1710a09008616180208067144405a8f831e1600ca009c09512de004c08f40958026231c038c1170205004e077896f00e2025404d8013033e2442009c013012a03bc4b780b90c1e084c49f40ef824a026a05cc09500e201fc0b9409b813624fc03880950586004c05c81dd0426244205cc6c1013701c40098bd7012b25cc04a896f024a10744574095881e25ca038c095024601c404ac139127d01c603888fb0026183c10684bb122101c6457841d12e5004e4ba80131222)))) (q (q (q (ReplayFast.packedGroup 6 0x2f605e83668513110c222837a850b36940d98e26850706c40d78dd31bd6367c1818dec83d315940f4814b015503163fe80c484d73bb476383cb1c65098616b86bc83d315942ac85c503d109763f182990485095e55584151545095620e8950825304a482a813c84a738c41e58ec28443102c208813f0855081e214820684231b140d1870502920d6a103cfef11b107a60a5834a83c30acc48c41df83920aec7c541d58c1e1a920e1c4c50385032606480990256004a0c3c20d1305026606481870182048c04c83db03950266210809907b612020c3c0c90282048c1ed8186839f103c51a40fd881e104407e41cb8822102c50d8055142507162078411132d061e208840b131d026e207809a819303040c380c90242084c0608411037d070610980c0837f27cc7c1839b0ccd061e0a080c1030e084c52741878182084c0ef80c88183029406081210822271a060c905014b0294060840f02560cac48b40cf881a2432060c40f014a0fb4060812102823d8c47880a5037e245a052c40f0149032617e88f0814b0294095812301910306208840b13a502960a080c1038a02945a28b2d167a033c4ed825b164a086c10c8a7d04ca2b7a067c121122d02960678121030e0b7c09081c109f6025c32881cb014a086c53d40a5812e1c5c2ae856b0852039c09085d9014a088c172829f20f6168c0ea40a5882202920e5c41113a907060908411033d061e06781211b0d033e0098909019e0b7c47882611665033e48a8429019e23c4073807f0382086c0c388d28383029412d8906814b018c4e4407584460afc07c84af182608fc46e80750149033e18688f0818305040e280c1019e048420889da819f09040e040c181820f6c59940c18852033c1ed80e711e2048414681cb08220302067c3db166607ec0e78121019e10444e840cf82420afc1cd842b0dd218f40678b2b1646276410c870b15ba09bc03f81e114f5033e1cd842b0dd218f409081df0436033c27d80970ca229bc199899a819f033c199819e83bf04840eec3db0519073e1208d3e8397086456e41c5917a0484208898483832cb410c8ade819f033c58c419f843226b2067c21915ad005607d8015019d05e610689b282cb161c49a415b8b02162c4994141823201c2060c5b305da10a4060840b05fe274a09fc39b14250426138830681fb082c4e140e789f6017a06cc3eb05250326208889e8183103c4ed408583223a7a029c5d9024e388c05e805280930da40428b28805713dc2b480fc8037006c0158323019100ae09580490be2006c01583048093012406080d880930124060801b0bc23cf403f80c88093032406080d90036025c27d82c31e3201fc3078b2901ce006c16184fb012e3c6403f860f165201245b182cf024227e438b854915c62d341588221003a07a40e281430509039e328808584222a72024c01b058613ec04b8f1900fe183c5948717024200740f481cb090e0504042821100922a740bc8e5081b304ac5ca40c982560c12060c11900360b0c0608121019213ec03f8f7f0c162ef420b8a2481830364064801b0586025c27d8f190182039c155801b0586025c27d8f1902122ddc5d98b3f04ba2b9c328852082130aac00d82c3012e13ec78c821316420d9413882530211039e00d82c3012e13ec78c81210549036608c80d901ce006c16180c909f601fc7bf860b033d036606c801b178a00641098b3e81b3039c064801b00fe16cc17686230032030400d807f0b660bb431180190e2e152427d809704260364328821b14f10366165809705562c5c13b835d0d4e1aac7838639021e170c05684b501b22cc2073c01b0242289400c82a481930bb4182409181222e52050c0bb21ad024602a8b86810b0a0c4fc401b8232006a019d0e1185e052a00dc0c9003604ac57b401b80360324073401b81220324042812b064a04ac01980c9003601f45ca84bd06e9006e095803301922e4400d8b950c46017c3f484ef16c60bdc2c181751c6a070405681de803704ac0bb801b04ae2d8a048c0c901ce0284042812b01920c94064803301222d8c03e836d172902460b890dd163a06e4260813102ca024409f81cf09ae13741be413f827e0102050c0c90142039e0958a508143021409580c9169a2e4409089f90142081c5b140a18142032419240a1806603240508b9501ce0a245c340a182e206e40e0847d0b3e02840a5831306b10216095808481b30e9406c408581920834594403f810a09ac27784f50ab6052c01f40c9823208640648aed03ba0d8c57f8121137e196c51f815b1626171c58687f3103e09c41f08b0e82b701f41b0815b1619032608c81dd043228fc12a8b1301922c1407382899e0a0a6452f425584320d8c57f81dd051203220eec21906e5017e15f838b00bd05de111886f057e0ba42b58384814313d41c190c103ba052c0c94085862609ac04285690a2e00fa00dc01b09de13d414d81770aba095200dc01b0626058c2b5851701410e162ae815f02963d740e7817f02250d660a081928513039c144835886330bb418c435982e22d440e081b908fa057e02381cf028101f6174860b15b201f40af828906b2052c0e7804086b3182c2ab83f880fb113428b807c86330c641ac8b58870713bc27a814087030ba421083810c12145c28a8163022613d412a829a87030b142ce85a1008e) (ReplayFast.packedGroup 6 0x2840908045009e002c05280c907921044051820b1362018c4e040a180d20114117800b01920294050820b0176018c4a140bb809e2492050c069045e002c06480a100c623fa050c04f11dd01a6208800b014a0114034812108160a3410589ba80d3011400580a500cf102c028820b1279014620588f8808b04ac0cc40338432260a005c06907da00cc0348141008a002c090841113060aa406f8121132a10a402783db1312264416382710b0e014405084b71301002e00582190089002e00580330282103c520400b801601140198069028215b435280eb048a125c0338155044e0a4417684290c46052c44c880b184d019e02282ed02823d92022c03302820114095812100bf10444c540458066050420888bf02462262019c06907da01a4019812101760114027805e808b02ec03380330242086402240bd87460e6c5014045882227044d889bd04e2011205dc0690066048409580bb009e0a3a05dc067006604840958411014727ec4f2806313ed017e10c805e804b088c0b88a61216a2fb401280bb039a032a050c12b0ada1a9441a80eb0492091424b86230522089c1128155029600ec050831080cf0f6c034403380d20fb4005803300d2019c03a80a3043201a4019800b00ce01d41ed8013081e2c540318aee8147048c1ed80131286103c0318b6480eb0af403a80032069019e005803300d210a405180670c4a0acc1ed801301c240d407f822314c242d405e40e1881e104414d806313d9028e0a08429014503661ed801281470784099403380d20fb4034800b01d615b424b80a30c8a309c1488123106a1a940a084290c4600cc40540a380d2050421480a305a604ca051c069028210a4014843b001601a42b68245092e03ac148822702aa0f6c009804f106a1b7c783830f014613bc02081750c9a24d40ea8924814701a41ed80130dbe3c1c187856d092e03ac148804f014607540f540a396860362014c42b07d600a203bc273085501d615e822314c203fc85a862b004901a6034807700ea05040908219117501de03a80690282048409188be80eb028c10c80690852050403a80770225031615e80f904460b84062903c814701a4214814100ea01dc0918b8c80ef1f7425788eb071601dc1f08427014501d603a821901c101d60898153021201a409080750026102c584806315d5038603481210292054c08480690242048c0098075081603845c54075824205dc03a415382a60864089810900d20e04205840d15f9054e0348153021201a4091838116fd054e090814980d2048c11b4109821201a410c8123024204a6205893c82130424089c40f08162c2a084c06908520484091800b0c463cfc2a4811312061fa42058b0902122baa089c0690246102c57a406980d20864208840b13ea04ac45640e3842e267a070c06316c1037e2078996817b054c0124081881e25aa034c411081626ea02fc40f0822270a022c30f01e219a408686d701c2306201cc0f10219002e01c8081028210a405e8123095e21ac06382910532089c06f862300be3cfc1a8856b0076202c005804500d204a2022c42910160d3c7ce804506b6081a06fc80b0a2e14540a58113181e058a05ec039028210a409982dd017a20d42b680eb048a125c11384832186002c01d40bd8852050409980bd1052404c7ce803902820b7415f820304020a64005880881b30b445b840bd817a0364214802907620a4a05ec081007210a40a0813301b207f41ef82dd057e084400981a3075e088414486df0dc2058438c86390012002c0c0825d0a9212dc1f780bd0b79036620588de8073050401c80d905ba10a4167861d05e503662ed803902460b742148141059e020407183db07d6004c26780610c661b1438280d9053204e41d88029035e0a1474383cb1d25036615883eb0852090c3a987fd0e2203641d9852301be0aba071c0390246120201cc081028210a4099803901c6203c1ed83eb0562133c0bf40e3885204cc31282cf02920f7c26780e302d2065c0d982610e0a06c40088283047a0a2a0b4c8d7043223420a4c4290c4a01840bd81971052404a01cc429028204cc312808105d21a0c0a48c27101e069c1ed83eb0562089c118880b007215bc0a54149885218943418169036605241ef83b1005206ba0a4c42907ee0cbc2148625032e1c1409982cf036609840a4835b075e041c3c580c703b608f41b7828282d310a40998625059e3e9421586df1e0e073c46a830f002610841ef8605099e05a40718256810305042148223216a0b84167808120b903fe07f83468517202422780090315081e103842b01be1b7c38c828a82ff16ac214861f046205fc13081b3047a0a0a118c2310021076e4048161181906c629d82270e0505fe5458aab15522a6c0d58aac81c7038c32a417b8852187c00985ab00c21b140d98705036209aa040c1db02fe40f481a871b0a7e000c040817a859f0af438042b1878a19520f4c55903d1095e1d8820701be095a0d9cdcf03663a5a01cc42900520ec474a8ead1c62385c77180db00710abe12a88a68537103c2088a26830325f40c08932852706bc6e481b31d1907ae1a28938835f06c40d78de2817b24cc2c0893480f3176c17485930576025c03c829f002d01e615d81c9012e01e40ef81eb055e02f401240899436171c4f44079839a02ec1af808900f1)) (q (ReplayFast.packedGroup 6 0x33c02f808f04260b64052405f833216cc04c8013007e0294019c40d00662582022c30d020500fe00c807100be002c01f85db00ee0ba42c980950032040c0058019061a022c139842b0016006417e86df1e0e0114187821b1171011600c821b11a900fe2ed807700be002c1748593012a011400c824103920aec214808901f610941b8803f014607a415040a38c4a06ec055836f015d00fe02f80770016072415d82e9011203ec1b885db0222045c2c98045003209040c680a309f60a2414e814b028e00fc1a54089808a006421480890265028e206841113e1025615d80ff044640d485a81588113017c00580450112017c00580770bb603e4711804500320c3417e818d081a292c5c1806316bd017e00c840f012a017c49140958032040c03b8095049a00a204ac05f011b103448e407780ee017c0e04077803205040228429200a01dc02f80c10282011404d81bf131501de0a0804505e20234215405f812a1044207822f00ee00a400c801500be22d200ac2eb0c1619cc161816f016e164400a409580320f4402fc019022e01dc1f68099002600a41858029174e025415380770c16003410988bd02c6017c4834095803202541f68076812b0114094408d8dbe3c1c04a40778032040c08b80bd01460324014808d058613ec38b8c3b0ab60bf41538077011a232c0b18933042624540e4814b16da0d52051c0770145032603b808e817b01147b1809b00ee0ada051c045128501de00c8103022e00641e8809b014601dc20688c280ef097c35786a100ed02ee0a5880a8147028c05d4031818600c205dc045014b103449c40a387a2026e185802881330904014409584ce22fa047c40d12b90236207802900321034081830b12bd02265c2830b051d01fe11481a880632db40b88030802b109400a403f807e060a039c4a304c501860b2897c80bf16642ba81b70952098a029c3531d1900765f88515013d0066208812b0242006414780190232262c014801d037e272a00ec1c9003a017a00cc40f0032014c10989da80a7014c0398019090201841ed809a80c3103c01482a702c627b416a80608033014c03980290032022403f821305bd01fe205807f017a0fac09f407f805201fc30580190596084c0ae89d88113102c206842901121c5c03f81ef0396274a00cc029081a0a9c0e4801d14120234508801913ce058c1ed81b4811b00a40e4801d081a281c0e4801d054e3c1428680ad103e049c13489e68113084c4e7407380e60464109898480e700a40e48119029200740e24053881a014c039840f13c501ce02981c10052072404a80971e2e018610d806080a701cc20680290112277c0e080290002014c50889e70b8e282c06e821b13450226161809709f63c640e040738232261c0398213014901ce06f8029039200740a440018bb60ba403e859300e60c5c27084f706ee0004787403f98ea00fa03ec08f03bd019e1e4809880cb03ec0324051845e032201fc299027100a60148123020604ac014c40d00a200a401f89388067038448e4029806600fc028840b005224f2019c051007e00cc1ed8128806700fc00986df1e0e019c0288033011222fc207830f128a2494162812918760edc257808d11e2057c5e940678112014401f8033085222fc4a380eb00ce250c3118f3f0a92102c49e83db002607dc1f5893680cf014401f83ed0251014610c803f00a2019c2154051807e08640288903011222ec165800b11da0c9c374863d026e18c417788ef11fe09d42cc826311a205c44784051843200fc00588ed00a20fb447f806989160362028c21900a200fe0908033882200cc0448f62806700cc02f8033007e26cc044898b00d227fc00582f5081e08344fe89cb017601f40b890dd01a203540dc8143026211f4076837900620e0c1fd8f7080fb01f40ee80a2817703540a24069815a3c144f94033882202247b18033007e02b4165810f0cda1c8478386a70016061415381370c62201413a8069022602ec10c89b102ae270205dc0690176032c8628509033502562078a0e807f104401f810902a900fe2088109007e017e20689f0807f04244d9805f02a603f420789fd07da0f6c051803f01c60ba404a40fd82120bd4084808901f9028614b86950141017e044810900bd0526208840d13190426208810904320524215839b137105164d9814513b9058e134803882931ba431e821b026e05220b0c2e91ee208242bd816701a505560bc89ca82a7054c1464145828a267a0a9c411081608644dd4033811200ca07ec42b0dbe1c6407e414980d2044c5318308822708644cc41098016061207ec9ff13e6417c4c540eb881e2512070c48b12b9022608b84110111032e10c89c4817726c410c89e4814309b42c380b88113046408d8c3f114901a6109819e80cf0e6c47b400b8816103c0338069001605040528089038a04844664089865602841f6808881430fb451e408984162932033c00b014a019c044840f024602ea044c06705f601a2033c06900160294044812302420fb4033408980d2002c05280a10822102c3f08089009e084c146408980d208bc00580c907da0222050c32b00d301a4005814101421044034800b0282061c05240a18242048c6044069808a01a400580a5081e028405dc1211202082c4a240a1808a01a400580a501fa0a3a034c22f00d2) (ReplayFast.packedGroup 6 0x368423b8335098e128470a401189c213ac05d809720ae16fc14080d5074a02c4109808d03923d0c0ff8e6900ba00420a2c41d016d043e090810f028a10541f680a8828b048420e810f8036044c20b83ed01f100f600d8213023e0b2c33186651e0e1c64354810f20be1c2c10c80ad00ee086c067803d00f2005a0a1c11900360214090841d01dd002e005867a8037002c00d414180160da209fc00b032100be005802e8273002c48d413180162b8a094c00b1261049e0058ada823f002c5a0411780162f0a08ac00b1759044e0058a228223002c4ad410d801627aa084c00b16d5041e0058b628207002c5bc40ff801625a207ec00b171103e60058bba81ef002c50e40f580162e3a077c00b132503b60058a5081d7002c46440e780162e4a072c00b16f5038e0058b9081c3002c57240df8016248206ec00b1699036e0058b5a81a3002c47e40cf80162c42065c00b15ed03260058b0e818f002c54340c58016299a060c00b153902f60058ace8177002c4df40b7801627e2059c00b144902c60058a04815f002c50640ab80162782054c00b142d02960058a208147002c45840a18016269a04dc00b159902660058bb4812b002c50a409180162592047c00b12ed023600589d68117002c594408980162cfa042c00b14b102060058b9e80ef002c5e3406d801625ea035c00b1739019e005894c80c3002c0968b9280b311f48524051833a133a026c00b128224c413489208007000c0f682250115012600588e2808f002c02289f90016006c0234029808a04640144047883a2e4a022c00b008a04b400d801f1446002c00d841707da2eea00fc00b025a013400f812d0232107400582ad143a264c0b189ea803f002c00f8045025a011c0ab841d0641011e0058045025a0a94109800b082e0fb459c401f801604b400d801f16b62f045e382a7059a046452c821300922d040358275159e086416a8b10803f002c0968119003e01440238b5c80a310740058a1d144a264c02c89ea803f002c028841d1326007c10d80ad043200f44df40518016084c20e89d68093002c5ad801701522de2023c00b16ae291c2e38b48808b08640058045008e002c0228049025a2884587811914ae0d5c1098b77167e0b5410d8acc808b002c0228051025a287420e8bc080a3002c0228051025a288c588811914b2096c5bc821316820b5416d4051809204b408c841d001626fc4c980510016018450283a508e5018600580a113d6084c10d89d705aa269a028c25f08e61a9c04b8f070545012600580450092002c096804d883a2782024c12d16b5011e0968bbe808b002c096801a8083002c28380848073002c18c8b91169a09e454e402b8016250401588fc806f002c490894104ee25da015c20b1225000e0918002802f002c58d400d801601444bc400780160122001c00300260f840928007001625e44a0802b00d9001e0058019001a09344908977054e09dc003800b12f607644b2400780162594490897704ee256c0018013075e0e5400383db12d215447484007801603e41608017043e045c464892112ee1da40e48003002604042a48421059609dc153825f021a1a9c35486ad0d563c1c34786fb0c72043c11d8239015a02cc05880db006e013400380ef023e19647ec86c301ca03dc08a804702c100a60058b2901222942006c00b128224844bb8277054e045c464891300160b2402240038246002c09289410082002c1858003024a01b2001c003024a018a001c00d0052000c06281250bc2045c0334003822e0034092803900c6000c0148061044601d440740038072003409282bd0052072408b800300c2018a01cc00d024a00a42ec8117095e006403b8039044601d406340398016049408b85d900ee23f4154803880ef0034092802901f2388c02f400d824a002c4908123003200ac006800b00db10644ad402b8016086418588fc801b002c4bc800d003200ac08b800b11920164498402b803201b4014800d0032093400582cd12b625940e980ad02da086c471400d801600ac4bc8029001600344bd402b8056002c4bb848b128100ae08b802a80e3002c5b18b9109122942015c00b12f225044bd802b00db002c020c21911f900ae0058941054e23240158163126100ae00589410052072407c82c5002e0ba41158041020e00ac05d4041801603e416280170456096410d88e301ea030c02040678016018c3ee88c91262171c4bd4063801625e2030c01900160ab401cc8c912ee24c4138803880bf002c464897700c624c2028c41512d101163298964807f056c030402980520494019c00b122500a61098123001604944a040199282002e00c800b0205000e07c903500060c72005c0190066002c1f6823280170fb4014800b049a307a019c0190066026c50c4033803200cc091800b007e10a4014824d183e0bfc04640338032048c0228033022e026c028808e806708bc01f894700660112028c48b117e24e41d0806c8067026c01940458052006417e400b82820064005840d00e2230a005c05f00a2002c03380770b8e1034022800b1432013c102892880ef019c01f8077081e25fa03bc00b007e08141274067845e019c02880890b8e10342058957125a01dc0404089807e102c4b64077801600fc214822d0e2e039c2ae846518e2062202fc05f00e300a4185810280bf))) (q (q (ReplayFast.packedGroup 6 0x7e20e800f801a000c03c80a700aa0aec00780b7003e010c0a681f30291010e021800680ab003405b8003015601fc02a827707c2029202ac00d0006006c00780ab00fe012407c8621016e01e4053821b01420b5451b400f801a000c00d800f0c4a015404680950006003405b801b02260ab4086807d01de003c16580a504e2194a02ac00d016e000c00d811300aa01e4053805b008a02041748bf10a2a007c04f84f908e5020600680b70006006c089810d001e02940d580b280ab0284006821b016d007e001801b022601e4053809701a9003e00680b70006006c08982ad021a01e4053801f001e1c8c31e89cd026e09bc055805b0141003e04a800f136a02ca00fc09500fa03bc00780b300aa0232007c00d016e000c00d8113012a01f40778079014e0f8407b801f0002023405a820f014205340e1800e80ff08bc0068045016d01f608c800280f3003410c80b680eb37a402c8ec280a305c486e8051093e12740c9407180e20372037c02b000601b6095862480d7002418a401980d6006420e80ae80d700ac08a400f81e2003c0fc810a8087088c15d829f039201f482c82e100860792010c341004101a61cc802080cf0cfc0104065867a0082031c33b0041017e19c802080bb0cdc0104059866a0082029c3310041013e1a18020809b12d4010404987c20a5201fc4a300b100ee10d80a8806f001c822808a80670e7c010402b8036000a00cc1210005003e18d8020800b00fc0094003801e006401b80050432086c0688003009100860138021009a0392013c12f0019008602e812d1e52017c01081d11e190086013805d004204b44a9402180ba0494174805d0056008409688f2805700ec01940278436017c46c802700c600cc029805f04aa019c02e80690d4e3c1c38c831f01e64314056857b0a1229d40158173009e07d4032406980ce017c02e82190e1623cc16181f509f62edc0e481e7029a2d1a033c05f1e51019602f8f0c804f009c0198063824a0172013c0270077107402f8950804f0174013803b00a7017c460811d00b900ee027805f007600ac7948bb700a500ee027805d02e600ea029c2e10fd205c403180530d4e1c6432680f305321972031c27704322b8202fc12d00bb019c00d8081024210740194053900a2cdc1548ae0809f253c096806a804f04940198617009e009c20d8417172d013e0968f0c809b04bc096893680770494019c0b1025a229a018d077047d00ae493812d02110056019841d02420232006c1230019003e0918004801b04ac002c0a3009a004c002800d0056037c02f8015001e008a015c01301460194006808f000a03ac2448129002a003c15c9038801f003c00ac0050265003e051800d000a003c09480310066005406f805d01d6023c015806d14e220742c080490e3a09e425b83488063028c015800501d601b402a8090802b028c00a802b8c1e019200ac0a3001e04a4006861d082e013c07f400f8146001407580650c1e01b42e3805c800b018c068803b05c6003408d802b01f6023c00a81c9001e1094037807f027600c40488005009204441d784b7072a014a007c03b0146046c00c82ab001a00ac036810f0af609fc00740158066046c00a405d802601361ed814a8077046c00680a30032023c094841701fe0ccc3558639005600ec05c83eb00cd00ee2c380d8801f01b406f811b00320034047806902a5003602e811b001e01d402e80a300320aac006806d007601340ec80908077006400a803300ca03ec17382bb03920dc42ec85630b2615e40a3803b0436012201dc1c905760534061803b048d00561098018801b00541f6800c802b063400a400f80f2006402e8075006e086c024816d02e2053c00740798236017203ac0d100ba018e08d82190031017602e81110836028a02ec0a3026601d4019841d00c606b402e40758266028c16e807505e60ae403240758c3201d202ec20d01a10006096807d0bb60ba42c98317000201e47a1851501260274239805c813b01f42ed82e90b260c5c00080791e86145404980af0832044a03fc0bf014602fc032c41d00c500160e48065058613ec38b816f045601fc1898005013a03a42bb415582aa03820abc4eb0191055627580da82a7028c0a5c41701fd03f605b841701f9001661d855b0009050e00580cd1dd1043e1668328819702a410d82170195021e04382b481cf039c082c213023d022e04581270426032a045c20d0432022a07cc0950a1a02ca05dc0cf00360342053c89d025a02ea03ac063083a048c0514037842600ca015c08f003200ac1388128805700dc00c8223011e09ec02480a703da01d401540a78032023c13d80490266029c019820b04ca0342062c01b0c4902a60608219018901ee0e3866114750106312813100810046008812100f602a406ac419015d02a620e807b8036044c02ec41b0229005e02d8016807b006c0a280e68023050c18081210256006c08786250022039c089811705560264109803d023e041420b807b01f201741f58081099e02a4270837f01aa06840ca827114c6040a054c01b013204ac3128081073238746d08e1708ee0cd406a84c7069a385202ec01b07d6020425a8e188023006c180812b021e18940908145083a0044054805c8293084c04640a987d61054054405d8242029400d812b0c4a02c425a8e191c3a) (ReplayFast.packedGroup 6 0x3c003801500060004002805b026a098c006801f0042015c00989330b720094758401384a2007c02b40058002005c00a80130006001c007802a80030054003800f001a005c00d80050032012c0004027801e005c0138a691c4a002a014ced31dca017c6fc402580ce01946f7400980123b5c6f6805f1d89008e00380248043008c0298021009e38a2012c02d004a00a402f8dee805b3b6476180631bd100ae135800904a600a602e8024804f005c00e801f803e3d44221806a801300246ef804f1d810096763804f1bc1008e6d58da700ca36b2008c4a10021000617c8000803f1f04000401d87ce000200bc3dd000100560968000801f0fc4000400d87e60002005c00b001a379c0328dec801b00840338ed680173abc6eb804f1d55002602e80631bcd001e2198000800710c4000c031000604ac000802b001e00f410c841d019d0006015803d0002084c00a4001801e002c004800700010026015841d022d0006001800b002e0004062813100123a5a003c017004a000c0058001007a011421080c505d218142bd801d001200ac25b801f0206036c05e80d302ce0542000c009000209f4003400b87c2000c095800d0006002c004804704fa022a006c00f001a00d2005c0030256002c01180010195008e0058033000601140a2400b801a001a000c00300020092004c0230946002c004802702e21324001812b0052020c06540298016000c0048023004e04ac0628171007e00e40178e4f034a373a008c4cf0022131a013c00302560024003808b0062009a005c009000604ac01880290016011c0038265011500a600480030256008c25182e102fa05c41fa84cb0b9e2be404380ca8013000c0958009005200c401a800e801300240454029805200440048025003a022a014c0cb0013000c0128023094600ac0148121000200dc0c58009147200b41f083db008100b609c807d000600b402280ed020e03d407884931b4900de00180290242003c0128011006a007600183e1018a0072014c031001e107402440238046003401880178076007c00b40278076000c13282d5001600a2011c00d000601340628023004a00ac01880270842010c00a83d9042603f2013c031009a0034013800d004600da026c00d0046000c1f08031006e011a024c02b01cd008e011800d004a0404024804d006a000c000800d018a0ba4210801d00b2035c23e813d015101360068003009203140808025004e0074008847d027a00ba013c07d000601140134049801a04041f08035883a00ce012802b000601840228001043202ea00ec2e9003900be04d8003018a00ac05e80c7007228a44db402d800601140604025802e000c090801e802f008c0018101004a00ac030804500ee002c00b40258056000c0308077002e00b405d820b023e009410a80bc805b00ac001806100ee005c03e802b010a026400181051e0a086c1964017855600ac04c800304321434082821b019e207c00b80bc804f01c407a40238062003a005c3df07c2009c005802302d601a2011c00b086a009a005c02d025a0f8400d83db0015006e26780110065002e016812b07c2002c017804d00a2038c1098088801700b400d83e1006a399c00581431dd64374011813e805b0f74001402787ba0f6c1f08049004e01f401881330036002c1e4824b00aa30dc12283d320ee00b202ac055027e063c70f8e3700f637da02ac03900a901261ee83e1009201a6062800280930f740064033803201cc2634031824200ca00cc4cf00223c92005c3dd00160f84001801b07b6141c0fd812b0c3d002e1ee8e6707c20f6c001801b0256141c01a8223004600940d0800b019a022c00c82bb006100b6024802c80870164267801105d23c94021860080b3078c00884ce802b005408f404b899e00447c64043893a06f2019c1250005006675b8ecf00b237d2008c011098210cc037401188fa06e400c801108f6130c7fb802d80ea3ab2008c47b08ee130c26082871fee10c4008806f00850046218800308ee11f426183ab0b7e0a1c7fb847b08f213040c78011005a00cc7528dd51caa012c034402d8006006c7428dc51c861894016836b0a52075c17686751d061a3428181f1043900ce260801b006611f423d85b700da033c0eb8e591cae14a430e85f91ca501b6260803308fa11e4275854f048a0382019c157022d0046218800308ee11f426183ab0b7e006c1438ff708f611e42608011011a075c040806d00f100462618431075611dc001847d0b7e006c1438ff708f200cc03f8011011b09140aa4011800608d400840818192153c05d407f9b5e016472240799bee3ae402c8ed080d300b4581836a8067397402c8db680330e4423d847700f201a400c862f00fe007a00cc4c30066006403fc12d00d3130c03c80690006049420e88aa80f3130c03480790006006c04c4079898601a4096847708f2259c21985e680ab01546e78e9500be013c74590211d2d016e7568de900423b6202bc05b00ae019c0328dca80b739fc6e480211d19015e6e2804f1d0101566e78e8500ce3a52029ce2f00ce38aa024c04900a6017c6ec40499bc2019c75340439be63b2c02c8eb48047008c0038057019500ee001803d0036010c02480450002009401d4043803600f40218049008a09940a04043807a010c10981268087086401ec03d0005)) (q (ReplayFast.packedGroup 1 0x15ec013800f000600340008019004500060018007001e003400e8017000200140088028800b000c005801f0011000600b800f003a001400f8017003a) (ReplayFast.packedGroup 0 0x30002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29368 : (runProg 6 (evenMask 217) (s29368,get4 s29368 0) p29368).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1_H4_R1.H2 := by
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
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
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
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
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
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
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
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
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
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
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
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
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
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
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
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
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
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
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
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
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
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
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
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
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
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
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
  have Z2628 := (m.sepC 51 (by decide))
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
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
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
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
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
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
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3008 := (m.upC 58 0 [59, 50, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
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
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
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
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3993 := (m.poolC true [7, 22] [16] 0 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4009 := (m.poolC true [7, 35] [16] 0 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4013 := (m.poolC true [7, 37] [16] 0 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4017 := (m.poolC true [7, 38] [16] 0 0 (by decide))
  have Z4019 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4029 := (m.poolC true [7, 47] [16] 0 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4133 := (m.poolC true [13, 22] [16] 0 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4265 := (m.poolC true [19, 26] [16] 0 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4273 := (m.poolC true [19, 35] [16] 0 0 (by decide))
  have Z4275 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4277 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4295 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4381 := (m.poolC true [22, 35] [16] 0 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4383 := (m.poolC true [22, 35] [32] 0 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4429 := (m.poolC true [25, 35] [16] 0 0 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4571 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4577 := (m.poolC true [35, 59] [16] 0 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4631 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4632 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4664 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4699 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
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
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 57] [12] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 63] [12] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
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
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 58] [12] 1 0 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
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
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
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
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 63] [12] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 63] [12] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 63] [12] 1 0 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [57, 58] [12] 1 0 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [57, 63] [12] 1 0 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 63] [12] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [39, 54, 57] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h8 h24 h46 h56 h64 h76 h80 h103 h108 h120
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u75 := (R u108 (R u80 (R u76 Z598 76) 80) 108)
  have u74 := (R u108 (R u80 (R u76 Z604 76) 80) 108)
  have u68 := (R u108 (R u80 (R u76 Z609 76) 80) 108)
  have u92 := (R u108 (R u80 (R u76 Z610 76) 80) 108)
  have u16 := (R u80 Z777 80)
  have u88 := (R u24 Z1201 24)
  have u29 := Z1466
  have u93 := Z1467
  have u44 := (R u108 Z2242 108)
  have u45 := Z2295
  have u109 := Z2296
  have u47 := (R u46 (R u45 Z2297 45) 46)
  have u41 := (R u46 (R u45 Z2298 45) 46)
  have u37 := (R u46 (R u45 Z2299 45) 46)
  have u61 := (R u46 (R u45 Z2300 45) 46)
  have u13 := (R u46 (R u45 Z2301 45) 46)
  have u110 := (R u46 Z2329 46)
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s29368 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4334,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z1196 u88 88),Z5148,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨(R u109 Z2323 109),(R (R Z6026 u64 64) u68 68),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3258,(R Z7026 u64 64),Z3258,Z3258⟩⟩,⟨⟨Z267,Z4664,Z267,Z267⟩,⟨(R Z1438 u12 12),Z5342,(R Z1438 u12 12),(R Z1438 u12 12)⟩,⟨(R u113 Z2554 113),(R Z6238 u75 75),(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3501,(R Z7691 u92 92),Z3501,Z3501⟩⟩,⟨⟨Z671,(R Z4811 u8 8),Z671,Z671⟩,⟨Z1712,Z5478,Z1712,Z1712⟩,⟨(R Z2783 u120 120),(R Z6518 u92 92),(R Z2783 u120 120),(R Z2783 u120 120)⟩,Z3848⟩,⟨⟨Z981,Z5057,Z981,Z981⟩,⟨Z1983,Z5720,Z1983,Z1983⟩,⟨Z3005,Z6684,Z3005,Z3005⟩,Z4124⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4388,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u29 Z1255 29),Z5184,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u109 Z2420 109),Z6080,(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨(R Z3314 u120 120),(R (R Z7309 u75 75) u92 92),(R Z3314 u120 120),(R Z3314 u120 120)⟩⟩,⟨⟨Z294,(R Z4755 u8 8),Z294,Z294⟩,⟨(R u93 Z1497 93),(R Z5374 u103 103),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u113 Z2604 113),(R (R Z6292 u64 64) u75 75),(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3593,(R (R Z7732 u64 64) u92 92),Z3593,Z3593⟩⟩,⟨⟨(R u80 (R u76 Z814 76) 80),(R Z4833 u8 8),(R u80 (R u76 Z814 76) 80),(R u80 (R u76 Z814 76) 80)⟩,⟨Z1789,Z5527,Z1789,Z1789⟩,⟨(R (R Z2838 u103 103) u120 120),Z6556,(R (R Z2838 u103 103) u120 120),(R (R Z2838 u103 103) u120 120)⟩,Z3885⟩,⟨⟨Z999,Z5078,Z999,Z999⟩,⟨(R u56 Z2044 56),(R Z5791 u103 103),(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨Z3042,(R (R (R Z6763 u64 64) u68 68) u74 74),Z3042,Z3042⟩,Z4156⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4512,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z1355 u92 92),Z5220,(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨(R u49 Z2505 49),(R Z6128 u92 92),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3352,(R Z7500 u64 64),Z3352,Z3352⟩⟩,⟨⟨Z340,(R Z4774 u8 8),Z340,Z340⟩,⟨(R u93 Z1534 93),(R Z5394 u103 103),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨Z2669,Z6396,Z2669,Z2669⟩,⟨Z3642,Z7774,Z3642,Z3642⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z4854 u8 8),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1834,Z5579,Z1834,Z1834⟩,⟨(R u113 Z2933 113),Z6592,(R u113 Z2933 113),(R u113 Z2933 113)⟩,(R Z3998 u8 8)⟩,⟨⟨(R (R (R Z1040 u68 68) u88 88) u92 92),Z5099,(R (R (R Z1040 u68 68) u88 88) u92 92),(R (R (R Z1040 u68 68) u88 88) u92 92)⟩,⟨Z2156,Z5855,Z2156,Z2156⟩,⟨(R (R Z3077 u44 44) u64 64),(R Z6813 u68 68),(R (R Z3077 u44 44) u64 64),(R (R Z3077 u44 44) u64 64)⟩,Z4194⟩⟩,⟨⟨⟨(R (R Z162 u8 8) u12 12),Z4584,(R (R Z162 u8 8) u12 12),(R (R Z162 u8 8) u12 12)⟩,⟨(R (R Z1409 u75 75) u92 92),Z5317,(R (R Z1409 u75 75) u92 92),(R (R Z1409 u75 75) u92 92)⟩,⟨(R u113 Z2521 113),(R (R Z6192 u74 74) u92 92),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3427,Z7540,Z3427,Z3427⟩⟩,⟨⟨Z466,(R Z4793 u8 8),Z466,Z466⟩,⟨(R u93 Z1590 93),Z5433,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨Z2734,Z6436,Z2734,Z2734⟩,⟨Z3760,(R Z7814 u64 64),Z3760,Z3760⟩⟩,⟨⟨Z932,(R Z4875 u8 8),Z932,Z932⟩,⟨(R Z1920 u103 103),Z5656,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨Z2984,(R Z6628 u64 64),Z2984,Z2984⟩,(R Z4023 u8 8)⟩,⟨⟨Z1139,Z5122,Z1139,Z1139⟩,⟨(R u108 (R u76 Z2278 76) 108),(R Z5990 u68 68),(R u108 (R u76 Z2278 76) 108),(R u108 (R u76 Z2278 76) 108)⟩,⟨Z3158,(R (R Z6855 u64 64) u68 68),Z3158,Z3158⟩,Z4273⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4346,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1200,Z5158,Z1200,Z1200⟩,⟨(R (R u109 Z2328 109) u110 110),(R Z6034 u74 74),(R (R u109 Z2328 109) u110 110),(R (R u109 Z2328 109) u110 110)⟩,⟨Z3263,(R Z7151 u64 64),Z3263,Z3263⟩⟩,⟨⟨Z277,Z4688,Z277,Z277⟩,⟨(R u93 Z1485 93),Z5350,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u113 Z2558 113),(R Z6254 u75 75),(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3524,(R Z7699 u92 92),Z3524,Z3524⟩⟩,⟨⟨Z724,(R Z4815 u8 8),Z724,Z724⟩,⟨Z1737,Z5491,Z1737,Z1737⟩,⟨Z2787,(R Z6528 u92 92),Z2787,Z2787⟩,Z3858⟩,⟨⟨Z985,Z5061,Z985,Z985⟩,⟨(R (R Z1998 u37 37) u47 47),Z5733,(R (R Z1998 u37 37) u47 47),(R (R Z1998 u37 37) u47 47)⟩,⟨Z3012,Z6692,Z3012,Z3012⟩,Z4132⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4416,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u93 Z1292 93),Z5193,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2435,Z6088,Z2435,Z2435⟩,⟨Z3318,(R Z7354 u75 75),Z3318,Z3318⟩⟩,⟨⟨Z298,(R Z4759 u8 8),Z298,Z298⟩,⟨(R u29 Z1502 29),Z5379,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u113 Z2614 113),(R Z6360 u92 92),(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3615,Z7742,Z3615,Z3615⟩⟩,⟨⟨(R u80 Z819 80),(R Z4840 u8 8),(R u80 Z819 80),(R u80 Z819 80)⟩,⟨(R Z1814 u103 103),Z5537,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u56 (R u24 Z2844 24) 56),Z6564,(R u56 (R u24 Z2844 24) 56),(R u56 (R u24 Z2844 24) 56)⟩,(R Z3980 u8 8)⟩,⟨⟨Z1003,Z5086,Z1003,Z1003⟩,⟨Z2074,Z5802,Z2074,Z2074⟩,⟨Z3047,(R (R Z6770 u68 68) u75 75),Z3047,Z3047⟩,Z4164⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4532,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R (R Z1359 u74 74) u92 92),Z5258,(R (R Z1359 u74 74) u92 92),(R (R Z1359 u74 74) u92 92)⟩,⟨(R u113 Z2509 113),Z6146,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3359,(R Z7516 u92 92),Z3359,Z3359⟩⟩,⟨⟨(R Z349 u103 103),(R Z4779 u8 8),(R Z349 u103 103),(R Z349 u103 103)⟩,⟨(R u29 Z1555 29),Z5403,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R Z2676 u120 120),(R Z6408 u92 92),(R Z2676 u120 120),(R Z2676 u120 120)⟩,⟨Z3649,Z7789,Z3649,Z3649⟩⟩,⟨⟨Z906,(R Z4859 u8 8),Z906,Z906⟩,⟨(R u108 Z1846 108),Z5593,(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨Z2946,(R Z6600 u64 64),Z2946,Z2946⟩,(R Z4007 u8 8)⟩,⟨⟨(R u93 Z1070 93),Z5103,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z2189,(R Z5954 u68 68),Z2189,Z2189⟩,⟨(R u108 Z3081 108),(R (R Z6831 u68 68) u92 92),(R u108 Z3081 108),(R u108 Z3081 108)⟩,Z4228⟩⟩,⟨⟨⟨(R (R Z166 u8 8) u12 12),Z4600,(R (R Z166 u8 8) u12 12),(R (R Z166 u8 8) u12 12)⟩,⟨Z1414,Z5324,Z1414,Z1414⟩,⟨(R u49 Z2525 49),(R Z6202 u74 74),(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3463,Z7544,Z3463,Z3463⟩⟩,⟨⟨Z524,(R Z4798 u8 8),Z524,Z524⟩,⟨(R u93 Z1594 93),Z5445,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u56 Z2748 56),Z6444,(R u56 Z2748 56),(R u56 Z2748 56)⟩,⟨Z3764,(R Z7839 u64 64),Z3764,Z3764⟩⟩,⟨⟨Z957,(R Z4884 u8 8),Z957,Z957⟩,⟨Z1940,Z5666,Z1940,Z1940⟩,⟨Z2989,Z6660,Z2989,Z2989⟩,(R Z4029 u8 8)⟩,⟨⟨(R Z1144 u88 88),Z5131,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R u108 Z2282 108),(R Z5998 u68 68),(R u108 Z2282 108),(R u108 Z2282 108)⟩,⟨Z3206,(R (R Z6862 u64 64) u68 68),Z3206,Z3206⟩,(R Z4284 u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4358,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u56 (R u24 Z1208 24) 56),Z5164,(R u56 (R u24 Z1208 24) 56),(R u56 (R u24 Z1208 24) 56)⟩,⟨(R u46 (R u45 Z2333 45) 46),Z6048,(R u46 (R u45 Z2333 45) 46),(R u46 (R u45 Z2333 45) 46)⟩,⟨Z3296,(R Z7207 u74 74),Z3296,Z3296⟩⟩,⟨⟨Z286,Z4704,Z286,Z286⟩,⟨(R u93 Z1489 93),Z5357,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u49 Z2579 49),(R Z6270 u75 75),(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3566,(R Z7709 u92 92),Z3566,Z3566⟩⟩,⟨⟨(R (R Z750 u13 13) u47 47),(R Z4820 u8 8),(R (R Z750 u13 13) u47 47),(R (R Z750 u13 13) u47 47)⟩,⟨Z1759,Z5501,Z1759,Z1759⟩,⟨(R u56 Z2797 56),Z6536,(R u56 Z2797 56),(R u56 Z2797 56)⟩,Z3864⟩,⟨⟨(R u24 Z990 24),Z5067,(R u24 Z990 24),(R u24 Z990 24)⟩,⟨Z2030,Z5744,Z2030,Z2030⟩,⟨Z3026,(R Z6700 u64 64),Z3026,Z3026⟩,Z4139⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4436,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1321,Z5203,Z1321,Z1321⟩,⟨(R u108 (R u80 Z2479 80) 108),(R Z6098 u64 64),(R u108 (R u80 Z2479 80) 108),(R u108 (R u80 Z2479 80) 108)⟩,⟨Z3323,(R (R Z7376 u64 64) u75 75),Z3323,Z3323⟩⟩,⟨⟨Z315,(R Z4763 u8 8),Z315,Z315⟩,⟨(R u29 Z1506 29),Z5383,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨Z2628,Z6378,Z2628,Z2628⟩,⟨Z3619,(R Z7758 u64 64),Z3619,Z3619⟩⟩,⟨⟨(R u80 Z823 80),(R Z4844 u8 8),(R u80 Z823 80),(R u80 Z823 80)⟩,⟨Z1819,Z5546,Z1819,Z1819⟩,⟨(R u56 Z2852 56),Z6572,(R u56 Z2852 56),(R u56 Z2852 56)⟩,(R Z3988 u8 8)⟩,⟨⟨(R u24 Z1007 24),Z5090,(R u24 Z1007 24),(R u24 Z1007 24)⟩,⟨(R (R Z2081 u103 103) u120 120),(R Z5823 u103 103),(R (R Z2081 u103 103) u120 120),(R (R Z2081 u103 103) u120 120)⟩,⟨Z3051,(R Z6798 u68 68),Z3051,Z3051⟩,Z4172⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4553,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1370,Z5263,Z1370,Z1370⟩,⟨(R u113 Z2513 113),Z6158,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3382,Z7523,Z3382,Z3382⟩⟩,⟨⟨(R u80 Z381 80),(R Z4784 u8 8),(R u80 Z381 80),(R u80 Z381 80)⟩,⟨(R u29 Z1565 29),Z5411,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R Z2680 u120 120),Z6416,(R Z2680 u120 120),(R Z2680 u120 120)⟩,⟨Z3680,(R Z7795 u64 64),Z3680,Z3680⟩⟩,⟨⟨Z922,(R Z4866 u8 8),Z922,Z922⟩,⟨(R u108 Z1852 108),Z5614,(R u108 Z1852 108),(R u108 Z1852 108)⟩,⟨Z2962,Z6612,Z2962,Z2962⟩,(R Z4012 u8 8)⟩,⟨⟨Z1095,(R Z5107 u103 103),Z1095,Z1095⟩,⟨(R (R (R Z2212 u41 41) u44 44) u47 47),(R (R Z5964 u68 68) u74 74),(R (R (R Z2212 u41 41) u44 44) u47 47),(R (R (R Z2212 u41 41) u44 44) u47 47)⟩,⟨Z3089,(R Z6840 u68 68),Z3089,Z3089⟩,Z4248⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4612,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1420,Z5329,Z1420,Z1420⟩,⟨(R u49 Z2530 49),(R Z6214 u74 74),(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3488,(R Z7582 u92 92),Z3488,Z3488⟩⟩,⟨⟨Z531,(R Z4802 u8 8),Z531,Z531⟩,⟨(R u80 Z1642 80),Z5455,(R u80 Z1642 80),(R u80 Z1642 80)⟩,⟨Z2769,(R Z6496 u92 92),Z2769,Z2769⟩,⟨Z3793,Z7846,Z3793,Z3793⟩⟩,⟨⟨Z967,(R Z4891 u8 8),Z967,Z967⟩,⟨Z1963,Z5679,Z1963,Z1963⟩,⟨Z2993,Z6668,Z2993,Z2993⟩,(R Z4038 u8 8)⟩,⟨⟨Z1148,Z5139,Z1148,Z1148⟩,⟨(R u108 (R u76 Z2286 76) 108),(R Z6010 u68 68),(R u108 (R u76 Z2286 76) 108),(R u108 (R u76 Z2286 76) 108)⟩,⟨Z3211,(R Z6876 u68 68),Z3211,Z3211⟩,Z4312⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4378,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u56 (R u24 Z1216 24) 56),Z5176,(R u56 (R u24 Z1216 24) 56),(R u56 (R u24 Z1216 24) 56)⟩,⟨(R u46 (R u45 Z2337 45) 46),Z6066,(R u46 (R u45 Z2337 45) 46),(R u46 (R u45 Z2337 45) 46)⟩,⟨Z3303,(R (R Z7282 u64 64) u74 74),Z3303,Z3303⟩⟩,⟨⟨Z290,(R Z4751 u8 8),Z290,Z290⟩,⟨(R u93 Z1493 93),Z5362,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u49 Z2590 49),(R Z6280 u75 75),(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3582,(R Z7724 u92 92),Z3582,Z3582⟩⟩,⟨⟨(R u80 (R u76 Z808 76) 80),(R Z4825 u8 8),(R u80 (R u76 Z808 76) 80),(R u80 (R u76 Z808 76) 80)⟩,⟨Z1765,Z5521,Z1765,Z1765⟩,⟨(R (R Z2834 u103 103) u120 120),Z6548,(R (R Z2834 u103 103) u120 120),(R (R Z2834 u103 103) u120 120)⟩,Z3880⟩,⟨⟨(R u24 Z995 24),Z5073,(R u24 Z995 24),(R u24 Z995 24)⟩,⟨(R u56 Z2036 56),(R Z5762 u103 103),(R u56 Z2036 56),(R u56 Z2036 56)⟩,⟨Z3032,(R Z6708 u64 64),Z3032,Z3032⟩,Z4147⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4484 u103 103),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1329,Z5212,Z1329,Z1329⟩,⟨(R u49 Z2493 49),Z6114,(R u49 Z2493 49),(R u49 Z2493 49)⟩,⟨Z3333,(R Z7490 u92 92),Z3333,Z3333⟩⟩,⟨⟨(R Z323 u8 8),(R Z4768 u8 8),(R Z323 u8 8),(R Z323 u8 8)⟩,⟨(R u93 Z1530 93),Z5388,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u56 Z2647 56),Z6386,(R u56 Z2647 56),(R u56 Z2647 56)⟩,⟨Z3635,(R Z7767 u64 64),Z3635,Z3635⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z4850 u8 8),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1825,Z5567,Z1825,Z1825⟩,⟨(R (R u56 Z2861 56) u64 64),Z6584,(R (R u56 Z2861 56) u64 64),(R (R u56 Z2861 56) u64 64)⟩,(R Z3993 u8 8)⟩,⟨⟨(R (R (R Z1036 u68 68) u88 88) u92 92),(R Z5094 u103 103),(R (R (R Z1036 u68 68) u88 88) u92 92),(R (R (R Z1036 u68 68) u88 88) u92 92)⟩,⟨(R u109 Z2121 109),Z5844,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z3061,(R (R Z6805 u64 64) u68 68),Z3061,Z3061⟩,Z4183⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4568,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1401,Z5305,Z1401,Z1401⟩,⟨(R u113 Z2517 113),(R Z6178 u74 74),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3412,(R Z7530 u64 64),Z3412,Z3412⟩⟩,⟨⟨(R (R Z402 u68 68) u88 88),(R Z4789 u8 8),(R (R Z402 u68 68) u88 88),(R (R Z402 u68 68) u88 88)⟩,⟨(R u29 Z1569 29),Z5422,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u113 Z2713 113),Z6428,(R u113 Z2713 113),(R u113 Z2713 113)⟩,⟨Z3722,(R Z7807 u64 64),Z3722,Z3722⟩⟩,⟨⟨Z926,(R Z4870 u8 8),Z926,Z926⟩,⟨(R u108 Z1861 108),Z5644,(R u108 Z1861 108),(R u108 Z1861 108)⟩,⟨Z2976,Z6620,Z2976,Z2976⟩,(R (R Z4017 u8 8) u103 103)⟩,⟨⟨(R u24 Z1111 24),Z5112,(R u24 Z1111 24),(R u24 Z1111 24)⟩,⟨(R u108 Z2270 108),(R Z5978 u68 68),(R u108 Z2270 108),(R u108 Z2270 108)⟩,⟨(R u109 (R u93 Z3141 93) 109),(R (R Z6847 u64 64) u68 68),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩,Z4258⟩⟩,⟨⟨⟨Z244,(R Z4632 u103 103),Z244,Z244⟩,⟨Z1428,Z5335,Z1428,Z1428⟩,⟨(R u113 Z2550 113),(R Z6222 u74 74),(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3495,(R Z7622 u64 64),Z3495,Z3495⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R Z4806 u8 8),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5464,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2779,(R Z6504 u92 92),Z2779,Z2779⟩,Z3823⟩,⟨⟨Z971,(R Z4896 u8 8),Z971,Z971⟩,⟨(R Z1972 u110 110),Z5700,(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨Z2998,Z6676,Z2998,Z2998⟩,(R Z4044 u8 8)⟩,⟨⟨Z1167,Z5143,Z1167,Z1167⟩,⟨(R u109 Z2318 109),(R Z6018 u68 68),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3242,(R (R Z6883 u64 64) u68 68),Z3242,Z3242⟩,Z4322⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z4336,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z1197 u88 88),(R Z5149 u103 103),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R u109 Z2324 109),(R (R Z6028 u64 64) u68 68),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3259,Z7029,Z3259,Z3259⟩⟩,⟨⟨(R Z269 u8 8),Z4668,(R Z269 u8 8),(R Z269 u8 8)⟩,⟨(R u29 Z1469 29),Z5343,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u113 Z2555 113),(R Z6242 u75 75),(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3503,(R Z7693 u92 92),Z3503,Z3503⟩⟩,⟨⟨(R u46 Z689 46),(R Z4812 u8 8),(R u46 Z689 46),(R u46 Z689 46)⟩,⟨Z1734,Z5479,Z1734,Z1734⟩,⟨(R Z2784 u120 120),(R Z6520 u92 92),(R Z2784 u120 120),(R Z2784 u120 120)⟩,Z3854⟩,⟨⟨Z982,Z5058,Z982,Z982⟩,⟨Z1984,Z5722,Z1984,Z1984⟩,⟨Z3006,(R Z6686 u64 64),Z3006,Z3006⟩,Z4126⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4392 u103 103),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u93 Z1281 93),Z5185,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u109 Z2421 109),Z6082,(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨(R Z3315 u120 120),(R Z7312 u75 75),(R Z3315 u120 120),(R Z3315 u120 120)⟩⟩,⟨⟨Z295,(R Z4756 u8 8),Z295,Z295⟩,⟨(R u93 Z1498 93),Z5375,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u113 Z2605 113),Z6350,(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3596,Z7733,Z3596,Z3596⟩⟩,⟨⟨(R u80 (R u76 Z815 76) 80),(R Z4836 u8 8),(R u80 (R u76 Z815 76) 80),(R u80 (R u76 Z815 76) 80)⟩,⟨Z1791,Z5529,Z1791,Z1791⟩,⟨(R Z2839 u103 103),Z6558,(R Z2839 u103 103),(R Z2839 u103 103)⟩,Z3886⟩,⟨⟨(R u24 Z1000 24),Z5079,(R u24 Z1000 24),(R u24 Z1000 24)⟩,⟨(R u56 Z2047 56),Z5797,(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨Z3043,(R (R Z6766 u68 68) u75 75),Z3043,Z3043⟩,(R Z4159 u103 103)⟩⟩,⟨⟨⟨Z88,Z4516,Z88,Z88⟩,⟨(R (R Z1356 u74 74) u92 92),Z5225,(R (R Z1356 u74 74) u92 92),(R (R Z1356 u74 74) u92 92)⟩,⟨(R u113 Z2506 113),Z6130,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3353,(R Z7512 u92 92),Z3353,Z3353⟩⟩,⟨⟨Z343,(R Z4775 u8 8),Z343,Z343⟩,⟨(R u93 Z1535 93),(R Z5396 u103 103),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨Z2670,(R Z6398 u64 64),Z2670,Z2670⟩,⟨Z3644,(R Z7775 u64 64),Z3644,Z3644⟩⟩,⟨⟨Z883,(R Z4856 u8 8),Z883,Z883⟩,⟨Z1837,Z5580,Z1837,Z1837⟩,⟨(R u113 Z2934 113),Z6594,(R u113 Z2934 113),(R u113 Z2934 113)⟩,(R Z4002 u8 8)⟩,⟨⟨(R (R (R Z1041 u68 68) u88 88) u92 92),Z5100,(R (R (R Z1041 u68 68) u88 88) u92 92),(R (R (R Z1041 u68 68) u88 88) u92 92)⟩,⟨(R u108 Z2165 108),Z5866,(R u108 Z2165 108),(R u108 Z2165 108)⟩,⟨(R (R Z3078 u44 44) u64 64),(R (R Z6817 u64 64) u68 68),(R (R Z3078 u44 44) u64 64),(R (R Z3078 u44 44) u64 64)⟩,Z4196⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u12 12),Z4588,(R (R Z163 u8 8) u12 12),(R (R Z163 u8 8) u12 12)⟩,⟨(R (R Z1410 u75 75) u92 92),Z5318,(R (R Z1410 u75 75) u92 92),(R (R Z1410 u75 75) u92 92)⟩,⟨Z2522,(R Z6194 u74 74),Z2522,Z2522⟩,⟨Z3451,Z7541,Z3451,Z3451⟩⟩,⟨⟨Z478,(R Z4794 u8 8),Z478,Z478⟩,⟨(R u93 Z1591 93),Z5434,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u56 Z2736 56),Z6438,(R u56 Z2736 56),(R u56 Z2736 56)⟩,⟨Z3761,(R Z7816 u64 64),Z3761,Z3761⟩⟩,⟨⟨Z933,(R (R Z4877 u8 8) u103 103),Z933,Z933⟩,⟨Z1924,Z5658,Z1924,Z1924⟩,⟨Z2985,Z6654,Z2985,Z2985⟩,(R Z4024 u8 8)⟩,⟨⟨Z1140,Z5125,Z1140,Z1140⟩,⟨(R u108 Z2279 108),(R Z5992 u68 68),(R u108 Z2279 108),(R u108 Z2279 108)⟩,⟨Z3195,(R Z6857 u68 68),Z3195,Z3195⟩,Z4275⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4350,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u24 Z1203 24),Z5159,(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨(R u46 (R u45 Z2330 45) 46),(R Z6036 u74 74),(R u46 (R u45 Z2330 45) 46),(R u46 (R u45 Z2330 45) 46)⟩,⟨Z3291,(R Z7162 u64 64),Z3291,Z3291⟩⟩,⟨⟨Z281,Z4699,Z281,Z281⟩,⟨(R u93 Z1486 93),Z5353,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨Z2575,(R Z6256 u75 75),Z2575,Z2575⟩,⟨Z3540,(R (R Z7704 u64 64) u92 92),Z3540,Z3540⟩⟩,⟨⟨(R (R Z745 u13 13) u16 16),(R Z4816 u8 8),(R (R Z745 u13 13) u16 16),(R (R Z745 u13 13) u16 16)⟩,⟨Z1751,Z5492,Z1751,Z1751⟩,⟨(R u56 Z2789 56),(R (R Z6530 u64 64) u92 92),(R u56 Z2789 56),(R u56 Z2789 56)⟩,Z3860⟩,⟨⟨Z986,Z5062,Z986,Z986⟩,⟨(R (R Z1999 u37 37) u47 47),Z5735,(R (R Z1999 u37 37) u47 47),(R (R Z1999 u37 37) u47 47)⟩,⟨Z3018,Z6694,Z3018,Z3018⟩,Z4133⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4418,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u93 Z1293 93),Z5196,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R (R (R (R Z2460 u16 16) u44 44) u47 47) u64 64),Z6090,(R (R (R (R Z2460 u16 16) u44 44) u47 47) u64 64),(R (R (R (R Z2460 u16 16) u44 44) u47 47) u64 64)⟩,⟨Z3319,(R Z7356 u75 75),Z3319,Z3319⟩⟩,⟨⟨Z299,(R (R Z4760 u8 8) u103 103),Z299,Z299⟩,⟨(R u29 Z1503 29),Z5380,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u113 Z2615 113),Z6362,(R u113 Z2615 113),(R u113 Z2615 113)⟩,⟨Z3616,Z7746,Z3616,Z3616⟩⟩,⟨⟨(R u80 (R u76 Z820 76) 80),(R (R Z4841 u8 8) u103 103),(R u80 (R u76 Z820 76) 80),(R u80 (R u76 Z820 76) 80)⟩,⟨Z1815,Z5539,Z1815,Z1815⟩,⟨(R u56 Z2846 56),(R Z6566 u64 64),(R u56 Z2846 56),(R u56 Z2846 56)⟩,(R Z3983 u8 8)⟩,⟨⟨Z1004,Z5087,Z1004,Z1004⟩,⟨(R (R Z2077 u103 103) u120 120),Z5808,(R (R Z2077 u103 103) u120 120),(R (R Z2077 u103 103) u120 120)⟩,⟨Z3048,(R (R Z6771 u68 68) u75 75),Z3048,Z3048⟩,Z4167⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4535,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1360,Z5259,Z1360,Z1360⟩,⟨(R u113 Z2510 113),Z6150,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3372,(R Z7517 u92 92),Z3372,Z3372⟩⟩,⟨⟨(R Z350 u103 103),(R Z4781 u8 8),(R Z350 u103 103),(R Z350 u103 103)⟩,⟨(R u29 Z1556 29),Z5407,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R Z2677 u120 120),Z6410,(R Z2677 u120 120),(R Z2677 u120 120)⟩,⟨Z3651,(R Z7790 u64 64),Z3651,Z3651⟩⟩,⟨⟨Z907,(R (R Z4860 u8 8) u103 103),Z907,Z907⟩,⟨Z1847,Z5595,Z1847,Z1847⟩,⟨Z2949,Z6606,Z2949,Z2949⟩,(R Z4008 u8 8)⟩,⟨⟨(R u93 Z1077 93),Z5104,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z2209,(R Z5958 u68 68),Z2209,Z2209⟩,⟨Z3083,(R (R Z6833 u68 68) u92 92),Z3083,Z3083⟩,Z4232⟩⟩,⟨⟨⟨(R (R Z167 u8 8) u12 12),Z4602,(R (R Z167 u8 8) u12 12),(R (R Z167 u8 8) u12 12)⟩,⟨Z1415,Z5325,Z1415,Z1415⟩,⟨(R u49 Z2526 49),(R Z6204 u74 74),(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3464,(R Z7545 u64 64),Z3464,Z3464⟩⟩,⟨⟨Z525,(R Z4799 u8 8),Z525,Z525⟩,⟨(R u93 Z1595 93),Z5447,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u56 Z2749 56),(R Z6446 u64 64),(R u56 Z2749 56),(R u56 Z2749 56)⟩,⟨Z3765,(R Z7841 u64 64),Z3765,Z3765⟩⟩,⟨⟨Z959,(R Z4887 u8 8),Z959,Z959⟩,⟨Z1943,Z5667,Z1943,Z1943⟩,⟨Z2990,Z6662,Z2990,Z2990⟩,(R Z4030 u8 8)⟩,⟨⟨(R Z1145 u88 88),Z5133,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R u108 (R u76 Z2283 76) 108),(R Z6000 u68 68),(R u108 (R u76 Z2283 76) 108),(R u108 (R u76 Z2283 76) 108)⟩,⟨(R Z3207 u110 110),(R Z6871 u68 68),(R Z3207 u110 110),(R Z3207 u110 110)⟩,Z4294⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4362,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u56 (R u24 Z1210 24) 56),(R Z5165 u103 103),(R u56 (R u24 Z1210 24) 56),(R u56 (R u24 Z1210 24) 56)⟩,⟨(R u46 (R u45 Z2334 45) 46),Z6050,(R u46 (R u45 Z2334 45) 46),(R u46 (R u45 Z2334 45) 46)⟩,⟨Z3297,(R (R Z7256 u64 64) u74 74),Z3297,Z3297⟩⟩,⟨⟨Z287,Z4707,Z287,Z287⟩,⟨(R u93 Z1490 93),Z5358,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u49 Z2587 49),(R Z6272 u75 75),(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3575,(R Z7710 u92 92),Z3575,Z3575⟩⟩,⟨⟨(R u80 Z758 80),(R Z4821 u8 8),(R u80 Z758 80),(R u80 Z758 80)⟩,⟨Z1761,Z5502,Z1761,Z1761⟩,⟨Z2807,Z6538,Z2807,Z2807⟩,Z3866⟩,⟨⟨Z991,Z5068,Z991,Z991⟩,⟨Z2032,Z5745,Z2032,Z2032⟩,⟨Z3029,Z6702,Z3029,Z3029⟩,Z4140⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4451,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1322,Z5205,Z1322,Z1322⟩,⟨(R u108 (R u80 Z2480 80) 108),(R Z6100 u64 64),(R u108 (R u80 Z2480 80) 108),(R u108 (R u80 Z2480 80) 108)⟩,⟨Z3326,(R (R Z7387 u64 64) u75 75),Z3326,Z3326⟩⟩,⟨⟨Z318,(R Z4765 u8 8),Z318,Z318⟩,⟨(R u93 Z1527 93),Z5384,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u56 Z2633 56),Z6380,(R u56 Z2633 56),(R u56 Z2633 56)⟩,⟨Z3620,Z7761,Z3620,Z3620⟩⟩,⟨⟨(R u80 Z827 80),(R Z4846 u8 8),(R u80 Z827 80),(R u80 Z827 80)⟩,⟨Z1821,Z5552,Z1821,Z1821⟩,⟨(R u56 (R u24 Z2853 24) 56),Z6578,(R u56 (R u24 Z2853 24) 56),(R u56 (R u24 Z2853 24) 56)⟩,(R Z3990 u8 8)⟩,⟨⟨(R u24 Z1008 24),Z5091,(R u24 Z1008 24),(R u24 Z1008 24)⟩,⟨(R Z2082 u120 120),(R Z5829 u103 103),(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨Z3052,(R Z6800 u68 68),Z3052,Z3052⟩,Z4179⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4556,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1380,(R Z5269 u103 103),Z1380,Z1380⟩,⟨(R u113 Z2514 113),Z6162,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3384,Z7527,Z3384,Z3384⟩⟩,⟨⟨Z383,(R Z4785 u8 8),Z383,Z383⟩,⟨(R u29 Z1566 29),Z5416,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨Z2681,Z6418,Z2681,Z2681⟩,⟨Z3684,(R Z7796 u64 64),Z3684,Z3684⟩⟩,⟨⟨Z923,(R Z4867 u8 8),Z923,Z923⟩,⟨(R u108 Z1855 108),Z5620,(R u108 Z1855 108),(R u108 Z1855 108)⟩,⟨Z2965,Z6614,Z2965,Z2965⟩,(R Z4013 u8 8)⟩,⟨⟨(R u24 Z1096 24),Z5108,(R u24 Z1096 24),(R u24 Z1096 24)⟩,⟨(R u108 Z2223 108),(R (R Z5966 u68 68) u75 75),(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨(R u108 Z3090 108),(R Z6842 u68 68),(R u108 Z3090 108),(R u108 Z3090 108)⟩,Z4252⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4614,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1422,Z5330,Z1422,Z1422⟩,⟨(R u49 Z2531 49),(R Z6216 u74 74),(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3489,(R Z7583 u92 92),Z3489,Z3489⟩⟩,⟨⟨(R Z533 u12 12),(R Z4803 u8 8),(R Z533 u12 12),(R Z533 u12 12)⟩,⟨(R (R Z1654 u88 88) u92 92),(R Z5456 u103 103),(R (R Z1654 u88 88) u92 92),(R (R Z1654 u88 88) u92 92)⟩,⟨Z2770,(R Z6498 u92 92),Z2770,Z2770⟩,⟨Z3794,(R Z7847 u64 64),Z3794,Z3794⟩⟩,⟨⟨Z968,(R Z4892 u8 8),Z968,Z968⟩,⟨Z1966,(R Z5686 u103 103),Z1966,Z1966⟩,⟨Z2994,(R Z6670 u64 64),Z2994,Z2994⟩,(R Z4039 u8 8)⟩,⟨⟨(R u24 Z1154 24),(R Z5140 u103 103),(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨(R u108 (R u76 Z2287 76) 108),(R Z6012 u68 68),(R u108 (R u76 Z2287 76) 108),(R u108 (R u76 Z2287 76) 108)⟩,⟨(R (R (R Z3232 u47 47) u61 61) u64 64),(R (R Z6877 u64 64) u68 68),(R (R (R Z3232 u47 47) u61 61) u64 64),(R (R (R Z3232 u47 47) u61 61) u64 64)⟩,Z4314⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4381,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u56 (R u24 Z1219 24) 56),Z5177,(R u56 (R u24 Z1219 24) 56),(R u56 (R u24 Z1219 24) 56)⟩,⟨(R u46 (R u45 Z2338 45) 46),Z6068,(R u46 (R u45 Z2338 45) 46),(R u46 (R u45 Z2338 45) 46)⟩,⟨Z3309,(R Z7285 u74 74),Z3309,Z3309⟩⟩,⟨⟨Z291,(R Z4752 u8 8),Z291,Z291⟩,⟨(R u93 Z1494 93),Z5363,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u49 Z2591 49),(R Z6286 u75 75),(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3585,(R Z7725 u92 92),Z3585,Z3585⟩⟩,⟨⟨(R u80 (R u76 Z809 76) 80),(R Z4826 u8 8),(R u80 (R u76 Z809 76) 80),(R u80 (R u76 Z809 76) 80)⟩,⟨Z1770,Z5522,Z1770,Z1770⟩,⟨(R Z2835 u120 120),Z6550,(R Z2835 u120 120),(R Z2835 u120 120)⟩,Z3881⟩,⟨⟨(R u24 Z996 24),Z5074,(R u24 Z996 24),(R u24 Z996 24)⟩,⟨(R u56 Z2038 56),(R Z5767 u103 103),(R u56 Z2038 56),(R u56 Z2038 56)⟩,⟨Z3034,(R Z6710 u64 64),Z3034,Z3034⟩,Z4148⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4492,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1330,Z5213,Z1330,Z1330⟩,⟨(R u49 Z2494 49),Z6118,(R u49 Z2494 49),(R u49 Z2494 49)⟩,⟨Z3335,Z7493,Z3335,Z3335⟩⟩,⟨⟨Z329,(R Z4769 u8 8),Z329,Z329⟩,⟨(R u93 Z1531 93),Z5389,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨Z2652,Z6390,Z2652,Z2652⟩,⟨Z3637,(R Z7768 u64 64),Z3637,Z3637⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z4851 u8 8) u103 103),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1828,Z5572,Z1828,Z1828⟩,⟨Z2893,Z6586,Z2893,Z2893⟩,(R Z3994 u8 8)⟩,⟨⟨(R (R Z1037 u88 88) u92 92),Z5095,(R (R Z1037 u88 88) u92 92),(R (R Z1037 u88 88) u92 92)⟩,⟨(R u109 Z2122 109),Z5845,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z3067,(R (R Z6807 u68 68) u92 92),Z3067,Z3067⟩,Z4184⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4571,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1404,Z5313,Z1404,Z1404⟩,⟨(R u113 Z2518 113),(R Z6180 u74 74),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3413,Z7531,Z3413,Z3413⟩⟩,⟨⟨(R u1 Z408 1),(R Z4790 u8 8),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u93 Z1580 93),Z5426,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u113 Z2714 113),Z6430,(R u113 Z2714 113),(R u113 Z2714 113)⟩,⟨Z3724,Z7810,Z3724,Z3724⟩⟩,⟨⟨Z927,(R Z4871 u8 8),Z927,Z927⟩,⟨(R Z1867 u68 68),Z5645,(R Z1867 u68 68),(R Z1867 u68 68)⟩,⟨Z2978,Z6622,Z2978,Z2978⟩,(R (R Z4019 u8 8) u103 103)⟩,⟨⟨Z1114,Z5113,Z1114,Z1114⟩,⟨(R u108 (R u76 Z2272 76) 108),(R Z5980 u68 68),(R u108 (R u76 Z2272 76) 108),(R u108 (R u76 Z2272 76) 108)⟩,⟨(R u109 (R u93 Z3147 93) 109),(R Z6848 u68 68),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩,Z4262⟩⟩,⟨⟨⟨Z247,(R Z4648 u103 103),Z247,Z247⟩,⟨Z1431,Z5337,Z1431,Z1431⟩,⟨(R u113 Z2551 113),(R Z6224 u74 74),(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3496,Z7625,Z3496,Z3496⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R Z4807 u8 8),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5466,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2780,(R Z6510 u92 92),Z2780,Z2780⟩,Z3829⟩,⟨⟨Z972,(R Z4897 u8 8),Z972,Z972⟩,⟨(R Z1974 u110 110),Z5712,(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨Z2999,Z6678,Z2999,Z2999⟩,(R Z4047 u8 8)⟩,⟨⟨Z1174,Z5145,Z1174,Z1174⟩,⟨(R u109 Z2319 109),(R Z6020 u68 68),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3243,Z6946,Z3243,Z3243⟩,Z4326⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z4338 u103 103),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R Z1198 u88 88),Z5152,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R u109 Z2325 109),Z6030,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3260,Z7087,Z3260,Z3260⟩⟩,⟨⟨(R Z270 u8 8),Z4672,(R Z270 u8 8),(R Z270 u8 8)⟩,⟨(R (R u29 (R Z1483 u13 13) 29) u61 61),Z5345,(R (R u29 (R Z1483 u13 13) 29) u61 61),(R (R u29 (R Z1483 u13 13) 29) u61 61)⟩,⟨(R u113 Z2556 113),(R Z6244 u75 75),(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3505,(R (R Z7696 u64 64) u92 92),Z3505,Z3505⟩⟩,⟨⟨(R (R Z692 u13 13) u16 16),(R Z4813 u8 8),(R (R Z692 u13 13) u16 16),(R (R Z692 u13 13) u16 16)⟩,⟨Z1735,(R Z5483 u103 103),Z1735,Z1735⟩,⟨Z2785,(R Z6524 u92 92),Z2785,Z2785⟩,Z3856⟩,⟨⟨Z983,Z5059,Z983,Z983⟩,⟨Z1987,Z5723,Z1987,Z1987⟩,⟨Z3008,(R Z6688 u64 64),Z3008,Z3008⟩,Z4130⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4403,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u93 Z1286 93),Z5186,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u109 Z2424 109),Z6084,(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨(R Z3316 u120 120),(R Z7323 u75 75),(R Z3316 u120 120),(R Z3316 u120 120)⟩⟩,⟨⟨Z296,(R Z4757 u8 8),Z296,Z296⟩,⟨(R u93 Z1499 93),Z5376,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u113 Z2612 113),Z6352,(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3613,Z7738,Z3613,Z3613⟩⟩,⟨⟨(R u80 (R u76 Z816 76) 80),(R Z4838 u8 8),(R u80 (R u76 Z816 76) 80),(R u80 (R u76 Z816 76) 80)⟩,⟨(R Z1812 u103 103),Z5530,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u56 Z2841 56),Z6560,(R u56 Z2841 56),(R u56 Z2841 56)⟩,(R Z3978 u8 8)⟩,⟨⟨(R u24 Z1001 24),Z5082,(R u24 Z1001 24),(R u24 Z1001 24)⟩,⟨Z2069,Z5799,Z2069,Z2069⟩,⟨Z3044,(R (R (R Z6768 u68 68) u75 75) u92 92),Z3044,Z3044⟩,(R Z4160 u103 103)⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4518,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R (R Z1357 u74 74) u92 92),Z5230,(R (R Z1357 u74 74) u92 92),(R (R Z1357 u74 74) u92 92)⟩,⟨(R u113 Z2507 113),Z6134,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3355,(R Z7513 u92 92),Z3355,Z3355⟩⟩,⟨⟨Z347,(R (R Z4776 u8 8) u103 103),Z347,Z347⟩,⟨(R u93 Z1536 93),Z5400,(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨Z2674,(R Z6400 u64 64),Z2674,Z2674⟩,⟨Z3645,Z7785,Z3645,Z3645⟩⟩,⟨⟨Z894,(R Z4857 u8 8),Z894,Z894⟩,⟨(R Z1839 u44 44),Z5584,(R Z1839 u44 44),(R Z1839 u44 44)⟩,⟨(R u113 Z2939 113),Z6596,(R u113 Z2939 113),(R u113 Z2939 113)⟩,(R Z4003 u8 8)⟩,⟨⟨Z1042,Z5101,Z1042,Z1042⟩,⟨(R u108 Z2176 108),Z5867,(R u108 Z2176 108),(R u108 Z2176 108)⟩,⟨Z3079,(R (R Z6829 u68 68) u92 92),Z3079,Z3079⟩,Z4204⟩⟩,⟨⟨⟨(R Z164 u8 8),(R Z4592 u103 103),(R Z164 u8 8),(R Z164 u8 8)⟩,⟨(R (R Z1411 u75 75) u92 92),(R Z5319 u103 103),(R (R Z1411 u75 75) u92 92),(R (R Z1411 u75 75) u92 92)⟩,⟨(R u49 Z2523 49),(R Z6196 u74 74),(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3452,Z7542,Z3452,Z3452⟩⟩,⟨⟨(R Z481 u12 12),(R Z4796 u8 8),(R Z481 u12 12),(R Z481 u12 12)⟩,⟨(R u93 Z1592 93),Z5438,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u56 Z2737 56),Z6440,(R u56 Z2737 56),(R u56 Z2737 56)⟩,⟨Z3762,(R Z7817 u64 64),Z3762,Z3762⟩⟩,⟨⟨Z934,(R (R Z4878 u8 8) u103 103),Z934,Z934⟩,⟨Z1936,Z5661,Z1936,Z1936⟩,⟨Z2987,Z6656,Z2987,Z2987⟩,(R Z4027 u8 8)⟩,⟨⟨(R Z1142 u88 88),Z5127,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R u108 Z2280 108),(R Z5994 u68 68),(R u108 Z2280 108),(R u108 Z2280 108)⟩,⟨Z3197,(R Z6859 u68 68),Z3197,Z3197⟩,Z4277⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4351,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u56 (R u24 Z1205 24) 56),Z5160,(R u56 (R u24 Z1205 24) 56),(R u56 (R u24 Z1205 24) 56)⟩,⟨(R u46 (R u45 Z2331 45) 46),(R Z6038 u75 75),(R u46 (R u45 Z2331 45) 46),(R u46 (R u45 Z2331 45) 46)⟩,⟨Z3293,Z7165,Z3293,Z3293⟩⟩,⟨⟨Z282,Z4702,Z282,Z282⟩,⟨(R u93 Z1487 93),Z5354,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u49 Z2577 49),(R Z6258 u75 75),(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨Z3547,(R Z7706 u92 92),Z3547,Z3547⟩⟩,⟨⟨(R (R (R Z747 u13 13) u16 16) u47 47),(R Z4817 u8 8),(R (R (R Z747 u13 13) u16 16) u47 47),(R (R (R Z747 u13 13) u16 16) u47 47)⟩,⟨Z1753,Z5494,Z1753,Z1753⟩,⟨(R u56 Z2795 56),(R (R Z6532 u64 64) u92 92),(R u56 Z2795 56),(R u56 Z2795 56)⟩,Z3861⟩,⟨⟨Z988,Z5064,Z988,Z988⟩,⟨(R (R Z2001 u37 37) u47 47),Z5736,(R (R Z2001 u37 37) u47 47),(R (R Z2001 u37 37) u47 47)⟩,⟨Z3023,Z6696,Z3023,Z3023⟩,Z4135⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4420,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1304,Z5198,Z1304,Z1304⟩,⟨(R u108 (R u80 Z2468 80) 108),Z6092,(R u108 (R u80 Z2468 80) 108),(R u108 (R u80 Z2468 80) 108)⟩,⟨Z3320,(R (R Z7361 u64 64) u75 75),Z3320,Z3320⟩⟩,⟨⟨Z300,(R Z4761 u8 8),Z300,Z300⟩,⟨(R u29 Z1504 29),Z5381,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u113 Z2616 113),Z6366,(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3617,(R Z7747 u64 64),Z3617,Z3617⟩⟩,⟨⟨(R u80 (R u76 Z821 76) 80),(R Z4842 u8 8),(R u80 (R u76 Z821 76) 80),(R u80 (R u76 Z821 76) 80)⟩,⟨(R Z1817 u103 103),Z5540,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u56 (R u24 Z2847 24) 56),(R Z6568 u64 64),(R u56 (R u24 Z2847 24) 56),(R u56 (R u24 Z2847 24) 56)⟩,(R Z3984 u8 8)⟩,⟨⟨Z1005,Z5088,Z1005,Z1005⟩,⟨(R Z2078 u103 103),Z5809,(R Z2078 u103 103),(R Z2078 u103 103)⟩,⟨Z3049,(R (R Z6773 u68 68) u75 75),Z3049,Z3049⟩,Z4168⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4536,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1368,Z5261,Z1368,Z1368⟩,⟨(R u113 Z2511 113),Z6154,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3373,(R Z7520 u92 92),Z3373,Z3373⟩⟩,⟨⟨(R Z351 u103 103),(R Z4782 u8 8),(R Z351 u103 103),(R Z351 u103 103)⟩,⟨(R u29 Z1557 29),Z5409,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨Z2678,Z6412,Z2678,Z2678⟩,⟨Z3652,Z7792,Z3652,Z3652⟩⟩,⟨⟨Z920,(R Z4863 u8 8),Z920,Z920⟩,⟨(R u108 Z1849 108),Z5603,(R u108 Z1849 108),(R u108 Z1849 108)⟩,⟨Z2958,Z6608,Z2958,Z2958⟩,(R Z4009 u8 8)⟩,⟨⟨(R u93 Z1082 93),Z5105,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R (R (R Z2210 u41 41) u44 44) u47 47),(R Z5960 u68 68),(R (R (R Z2210 u41 41) u44 44) u47 47),(R (R (R Z2210 u41 41) u44 44) u47 47)⟩,⟨(R u108 Z3084 108),(R (R Z6834 u68 68) u92 92),(R u108 Z3084 108),(R u108 Z3084 108)⟩,Z4235⟩⟩,⟨⟨⟨Z194,Z4603,Z194,Z194⟩,⟨Z1417,Z5327,Z1417,Z1417⟩,⟨(R u49 Z2528 49),(R Z6210 u74 74),(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3465,(R Z7556 u64 64),Z3465,Z3465⟩⟩,⟨⟨Z528,(R Z4800 u8 8),Z528,Z528⟩,⟨Z1606,Z5449,Z1606,Z1606⟩,⟨(R u56 Z2750 56),(R Z6448 u64 64),(R u56 Z2750 56),(R u56 Z2750 56)⟩,⟨Z3767,(R Z7842 u64 64),Z3767,Z3767⟩⟩,⟨⟨Z960,(R Z4888 u8 8),Z960,Z960⟩,⟨Z1960,Z5669,Z1960,Z1960⟩,⟨Z2991,Z6664,Z2991,Z2991⟩,(R Z4031 u8 8)⟩,⟨⟨Z1146,Z5136,Z1146,Z1146⟩,⟨(R u108 (R u76 Z2284 76) 108),(R Z6006 u68 68),(R u108 (R u76 Z2284 76) 108),(R u108 (R u76 Z2284 76) 108)⟩,⟨(R Z3208 u110 110),(R Z6872 u68 68),(R Z3208 u110 110),(R Z3208 u110 110)⟩,Z4295⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4364,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u24 Z1212 24),(R Z5167 u103 103),(R u24 Z1212 24),(R u24 Z1212 24)⟩,⟨(R u46 (R u45 Z2335 45) 46),(R Z6058 u92 92),(R u46 (R u45 Z2335 45) 46),(R u46 (R u45 Z2335 45) 46)⟩,⟨Z3300,(R (R Z7264 u64 64) u74 74),Z3300,Z3300⟩⟩,⟨⟨Z288,Z4724,Z288,Z288⟩,⟨(R u93 Z1491 93),Z5360,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u49 Z2588 49),(R Z6274 u75 75),(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3579,(R (R Z7711 u64 64) u92 92),Z3579,Z3579⟩⟩,⟨⟨(R Z776 u75 75),(R Z4823 u8 8),(R Z776 u75 75),(R Z776 u75 75)⟩,⟨Z1762,Z5506,Z1762,Z1762⟩,⟨Z2828,Z6540,Z2828,Z2828⟩,Z3868⟩,⟨⟨Z992,Z5070,Z992,Z992⟩,⟨(R u56 Z2033 56),Z5746,(R u56 Z2033 56),(R u56 Z2033 56)⟩,⟨Z3030,Z6704,Z3030,Z3030⟩,Z4143⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4460,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1323,Z5206,Z1323,Z1323⟩,⟨(R u80 Z2481 80),(R Z6102 u74 74),(R u80 Z2481 80),(R u80 Z2481 80)⟩,⟨Z3327,(R Z7390 u75 75),Z3327,Z3327⟩⟩,⟨⟨Z320,(R Z4766 u8 8),Z320,Z320⟩,⟨(R u93 Z1528 93),Z5385,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u56 Z2645 56),Z6382,(R u56 Z2645 56),(R u56 Z2645 56)⟩,⟨Z3632,(R Z7762 u64 64),Z3632,Z3632⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z4848 u8 8),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1822,Z5554,Z1822,Z1822⟩,⟨(R u56 (R u24 Z2856 24) 56),Z6580,(R u56 (R u24 Z2856 24) 56),(R u56 (R u24 Z2856 24) 56)⟩,(R Z3991 u8 8)⟩,⟨⟨Z1009,Z5092,Z1009,Z1009⟩,⟨(R u109 Z2115 109),(R Z5830 u103 103),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z3054,(R Z6801 u68 68),Z3054,Z3054⟩,Z4180⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z4560 u103 103),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1382,Z5280,Z1382,Z1382⟩,⟨(R u113 Z2515 113),Z6164,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3385,Z7528,Z3385,Z3385⟩⟩,⟨⟨(R u80 Z388 80),(R Z4787 u8 8),(R u80 Z388 80),(R u80 Z388 80)⟩,⟨(R u29 Z1567 29),Z5417,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u49 Z2682 49),Z6420,(R u49 Z2682 49),(R u49 Z2682 49)⟩,⟨Z3716,Z7804,Z3716,Z3716⟩⟩,⟨⟨Z924,(R (R Z4868 u8 8) u103 103),Z924,Z924⟩,⟨Z1856,Z5633,Z1856,Z1856⟩,⟨Z2970,Z6616,Z2970,Z2970⟩,(R Z4015 u8 8)⟩,⟨⟨(R u24 Z1107 24),Z5109,(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨(R Z2241 u75 75),(R (R Z5968 u68 68) u75 75),(R Z2241 u75 75),(R Z2241 u75 75)⟩,⟨(R u108 Z3092 108),(R Z6845 u68 68),(R u108 Z3092 108),(R u108 Z3092 108)⟩,Z4254⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4616,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1424,Z5331,Z1424,Z1424⟩,⟨(R u49 Z2532 49),(R Z6218 u74 74),(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3491,(R (R Z7587 u64 64) u92 92),Z3491,Z3491⟩⟩,⟨⟨(R Z534 u12 12),(R Z4804 u8 8),(R Z534 u12 12),(R Z534 u12 12)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5457,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2777,(R Z6500 u92 92),Z2777,Z2777⟩,⟨Z3799,(R Z7848 u64 64),Z3799,Z3799⟩⟩,⟨⟨Z969,(R Z4893 u8 8),Z969,Z969⟩,⟨Z1969,Z5697,Z1969,Z1969⟩,⟨Z2995,(R Z6672 u64 64),Z2995,Z2995⟩,(R Z4040 u8 8)⟩,⟨⟨(R u24 Z1155 24),Z5141,(R u24 Z1155 24),(R u24 Z1155 24)⟩,⟨(R u108 (R u76 Z2288 76) 108),(R Z6014 u68 68),(R u108 (R u76 Z2288 76) 108),(R u108 (R u76 Z2288 76) 108)⟩,⟨(R (R (R Z3234 u47 47) u61 61) u64 64),(R (R Z6880 u64 64) u68 68),(R (R (R Z3234 u47 47) u61 61) u64 64),(R (R (R Z3234 u47 47) u61 61) u64 64)⟩,Z4316⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4382,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u24 (R Z1222 u8 8) 24),Z5178,(R u24 (R Z1222 u8 8) 24),(R u24 (R Z1222 u8 8) 24)⟩,⟨(R u46 (R u45 Z2339 45) 46),Z6070,(R u46 (R u45 Z2339 45) 46),(R u46 (R u45 Z2339 45) 46)⟩,⟨(R Z3311 u120 120),(R (R Z7286 u64 64) u74 74),(R Z3311 u120 120),(R Z3311 u120 120)⟩⟩,⟨⟨Z292,(R Z4753 u8 8),Z292,Z292⟩,⟨(R u93 Z1495 93),Z5368,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u113 Z2602 113),(R Z6288 u75 75),(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3586,(R (R Z7729 u64 64) u92 92),Z3586,Z3586⟩⟩,⟨⟨(R u80 (R u76 Z810 76) 80),(R Z4829 u8 8),(R u80 (R u76 Z810 76) 80),(R u80 (R u76 Z810 76) 80)⟩,⟨Z1787,(R Z5524 u103 103),Z1787,Z1787⟩,⟨(R (R Z2836 u103 103) u120 120),Z6552,(R (R Z2836 u103 103) u120 120),(R (R Z2836 u103 103) u120 120)⟩,Z3883⟩,⟨⟨Z997,Z5076,Z997,Z997⟩,⟨Z2041,Z5780,Z2041,Z2041⟩,⟨Z3037,(R Z6712 u64 64),Z3037,Z3037⟩,Z4152⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4495,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1342,Z5215,Z1342,Z1342⟩,⟨(R u49 Z2497 49),Z6120,(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨Z3339,Z7495,Z3339,Z3339⟩⟩,⟨⟨Z332,(R Z4770 u8 8),Z332,Z332⟩,⟨(R u93 Z1532 93),(R Z5391 u103 103),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨Z2662,Z6392,Z2662,Z2662⟩,⟨Z3639,Z7770,Z3639,Z3639⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z4852 u8 8),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1830,Z5575,Z1830,Z1830⟩,⟨(R u49 Z2895 49),Z6588,(R u49 Z2895 49),(R u49 Z2895 49)⟩,(R Z3995 u8 8)⟩,⟨⟨(R (R Z1038 u68 68) u88 88),Z5096,(R (R Z1038 u68 68) u88 88),(R (R Z1038 u68 68) u88 88)⟩,⟨Z2133,Z5846,Z2133,Z2133⟩,⟨(R (R Z3073 u44 44) u64 64),(R Z6809 u68 68),(R (R Z3073 u44 44) u64 64),(R (R Z3073 u44 44) u64 64)⟩,Z4187⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4577,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R (R Z1407 u75 75) u92 92),Z5314,(R (R Z1407 u75 75) u92 92),(R (R Z1407 u75 75) u92 92)⟩,⟨(R u113 Z2519 113),(R Z6182 u74 74),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3417,Z7536,Z3417,Z3417⟩⟩,⟨⟨(R (R Z455 u74 74) u75 75),(R (R Z4791 u8 8) u103 103),(R (R Z455 u74 74) u75 75),(R (R Z455 u74 74) u75 75)⟩,⟨(R u93 Z1581 93),Z5428,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u113 Z2719 113),Z6432,(R u113 Z2719 113),(R u113 Z2719 113)⟩,⟨Z3756,(R Z7811 u64 64),Z3756,Z3756⟩⟩,⟨⟨Z930,(R Z4873 u8 8),Z930,Z930⟩,⟨(R u109 Z1905 109),Z5646,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2979,Z6624,Z2979,Z2979⟩,(R (R Z4020 u8 8) u103 103)⟩,⟨⟨Z1127,Z5116,Z1127,Z1127⟩,⟨(R u108 (R u76 Z2275 76) 108),(R (R Z5986 u68 68) u92 92),(R u108 (R u76 Z2275 76) 108),(R u108 (R u76 Z2275 76) 108)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R Z6850 u68 68),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩,Z4265⟩⟩,⟨⟨⟨Z255,Z4652,Z255,Z255⟩,⟨(R Z1434 u12 12),Z5338,(R Z1434 u12 12),(R Z1434 u12 12)⟩,⟨(R u113 Z2552 113),(R Z6228 u74 74),(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3498,(R Z7629 u64 64),Z3498,Z3498⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R Z4808 u8 8),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5474,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R Z2781 u120 120),(R Z6512 u92 92),(R Z2781 u120 120),(R Z2781 u120 120)⟩,Z3830⟩,⟨⟨Z979,(R Z4902 u8 8),Z979,Z979⟩,⟨(R Z1975 u110 110),(R Z5717 u103 103),(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨Z3000,Z6680,Z3000,Z3000⟩,(R Z4048 u8 8)⟩,⟨⟨Z1193,Z5146,Z1193,Z1193⟩,⟨(R u109 Z2320 109),(R Z6022 u68 68),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3245,Z6951,Z3245,Z3245⟩,Z4330⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R Z4340 u103 103),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z1199 u88 88),(R Z5157 u103 103),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R u109 Z2326 109),Z6032,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3261,(R Z7106 u64 64),Z3261,Z3261⟩⟩,⟨⟨Z276,Z4675,Z276,Z276⟩,⟨(R u93 Z1484 93),Z5347,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u113 Z2557 113),(R (R Z6252 u75 75) u92 92),(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3506,(R Z7697 u92 92),Z3506,Z3506⟩⟩,⟨⟨(R (R Z722 u74 74) u110 110),(R Z4814 u8 8),(R (R Z722 u74 74) u110 110),(R (R Z722 u74 74) u110 110)⟩,⟨Z1736,Z5489,Z1736,Z1736⟩,⟨(R Z2786 u120 120),(R Z6526 u92 92),(R Z2786 u120 120),(R Z2786 u120 120)⟩,Z3857⟩,⟨⟨Z984,Z5060,Z984,Z984⟩,⟨Z1996,(R Z5727 u103 103),Z1996,Z1996⟩,⟨Z3009,Z6690,Z3009,Z3009⟩,Z4131⟩⟩,⟨⟨⟨Z35,Z4404,Z35,Z35⟩,⟨(R u93 Z1287 93),Z5190,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R Z2433 u103 103),Z6086,(R Z2433 u103 103),(R Z2433 u103 103)⟩,⟨Z3317,(R (R Z7347 u75 75) u92 92),Z3317,Z3317⟩⟩,⟨⟨Z297,(R Z4758 u8 8),Z297,Z297⟩,⟨(R u29 Z1501 29),Z5377,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u113 Z2613 113),(R Z6358 u92 92),(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3614,(R Z7740 u64 64),Z3614,Z3614⟩⟩,⟨⟨(R u80 Z817 80),(R Z4839 u8 8),(R u80 Z817 80),(R u80 Z817 80)⟩,⟨(R Z1813 u103 103),Z5531,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u56 Z2843 56),Z6562,(R u56 Z2843 56),(R u56 Z2843 56)⟩,(R Z3979 u8 8)⟩,⟨⟨(R u24 Z1002 24),Z5083,(R u24 Z1002 24),(R u24 Z1002 24)⟩,⟨Z2071,Z5800,Z2071,Z2071⟩,⟨Z3046,(R (R Z6769 u68 68) u75 75),Z3046,Z3046⟩,Z4163⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z4524 u103 103),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R Z1358 u74 74),Z5242,(R Z1358 u74 74),(R Z1358 u74 74)⟩,⟨(R u113 Z2508 113),Z6138,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3357,(R Z7514 u92 92),Z3357,Z3357⟩⟩,⟨⟨(R Z348 u103 103),(R Z4778 u8 8),(R Z348 u103 103),(R Z348 u103 103)⟩,⟨(R u29 Z1554 29),Z5401,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R Z2675 u120 120),(R Z6406 u92 92),(R Z2675 u120 120),(R Z2675 u120 120)⟩,⟨Z3647,(R Z7786 u64 64),Z3647,Z3647⟩⟩,⟨⟨Z904,(R Z4858 u8 8),Z904,Z904⟩,⟨Z1845,Z5588,Z1845,Z1845⟩,⟨Z2942,(R Z6598 u64 64),Z2942,Z2942⟩,(R Z4006 u8 8)⟩,⟨⟨Z1065,Z5102,Z1065,Z1065⟩,⟨(R (R Z2187 u74 74) u110 110),Z5868,(R (R Z2187 u74 74) u110 110),(R (R Z2187 u74 74) u110 110)⟩,⟨Z3080,(R (R Z6830 u68 68) u92 92),Z3080,Z3080⟩,Z4216⟩⟩,⟨⟨⟨(R Z165 u12 12),Z4596,(R Z165 u12 12),(R Z165 u12 12)⟩,⟨(R Z1412 u75 75),Z5322,(R Z1412 u75 75),(R Z1412 u75 75)⟩,⟨(R u49 Z2524 49),(R Z6198 u74 74),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3460,Z7543,Z3460,Z3460⟩⟩,⟨⟨(R Z483 u12 12),(R Z4797 u8 8),(R Z483 u12 12),(R Z483 u12 12)⟩,⟨(R u93 Z1593 93),Z5441,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u56 Z2746 56),Z6442,(R u56 Z2746 56),(R u56 Z2746 56)⟩,⟨Z3763,Z7835,Z3763,Z3763⟩⟩,⟨⟨Z936,(R (R Z4881 u8 8) u103 103),Z936,Z936⟩,⟨Z1937,(R Z5664 u103 103),Z1937,Z1937⟩,⟨Z2988,Z6658,Z2988,Z2988⟩,(R Z4028 u8 8)⟩,⟨⟨(R Z1143 u88 88),Z5129,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R u108 (R u76 Z2281 76) 108),(R Z5996 u68 68),(R u108 (R u76 Z2281 76) 108),(R u108 (R u76 Z2281 76) 108)⟩,⟨(R Z3205 u110 110),(R Z6861 u68 68),(R Z3205 u110 110),(R Z3205 u110 110)⟩,Z4280⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4352,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u24 Z1206 24),Z5163,(R u24 Z1206 24),(R u24 Z1206 24)⟩,⟨(R u46 (R u45 Z2332 45) 46),Z6046,(R u46 (R u45 Z2332 45) 46),(R u46 (R u45 Z2332 45) 46)⟩,⟨Z3294,(R Z7169 u64 64),Z3294,Z3294⟩⟩,⟨⟨Z285,Z4703,Z285,Z285⟩,⟨(R u93 Z1488 93),Z5356,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u49 Z2578 49),(R Z6262 u75 75),(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3564,(R Z7708 u92 92),Z3564,Z3564⟩⟩,⟨⟨(R (R (R Z748 u13 13) u16 16) u47 47),(R (R Z4818 u8 8) u103 103),(R (R (R Z748 u13 13) u16 16) u47 47),(R (R (R Z748 u13 13) u16 16) u47 47)⟩,⟨Z1756,Z5500,Z1756,Z1756⟩,⟨(R u56 Z2796 56),Z6534,(R u56 Z2796 56),(R u56 Z2796 56)⟩,Z3863⟩,⟨⟨Z989,Z5066,Z989,Z989⟩,⟨(R (R Z2003 u37 37) u47 47),Z5738,(R (R Z2003 u37 37) u47 47),(R (R Z2003 u37 37) u47 47)⟩,⟨Z3025,(R Z6698 u64 64),Z3025,Z3025⟩,Z4136⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4429,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1307,Z5199,Z1307,Z1307⟩,⟨(R u108 Z2478 108),Z6094,(R u108 Z2478 108),(R u108 Z2478 108)⟩,⟨Z3321,(R Z7371 u75 75),Z3321,Z3321⟩⟩,⟨⟨Z314,(R Z4762 u8 8),Z314,Z314⟩,⟨(R u29 Z1505 29),(R Z5382 u103 103),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u113 Z2617 113),Z6368,(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3618,Z7757,Z3618,Z3618⟩⟩,⟨⟨(R u80 (R u76 Z822 76) 80),(R Z4843 u8 8),(R u80 (R u76 Z822 76) 80),(R u80 (R u76 Z822 76) 80)⟩,⟨Z1818,(R Z5543 u103 103),Z1818,Z1818⟩,⟨(R u56 (R u24 Z2850 24) 56),Z6570,(R u56 (R u24 Z2850 24) 56),(R u56 (R u24 Z2850 24) 56)⟩,(R Z3986 u8 8)⟩,⟨⟨(R u24 Z1006 24),Z5089,(R u24 Z1006 24),(R u24 Z1006 24)⟩,⟨(R (R Z2080 u103 103) u120 120),Z5810,(R (R Z2080 u103 103) u120 120),(R (R Z2080 u103 103) u120 120)⟩,⟨Z3050,(R (R Z6795 u68 68) u92 92),Z3050,Z3050⟩,Z4171⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4546,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1369,Z5262,Z1369,Z1369⟩,⟨(R u113 Z2512 113),Z6156,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3375,(R (R Z7521 u64 64) u92 92),Z3375,Z3375⟩⟩,⟨⟨(R Z352 u103 103),(R Z4783 u8 8),(R Z352 u103 103),(R Z352 u103 103)⟩,⟨(R u29 Z1564 29),Z5410,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R Z2679 u120 120),Z6414,(R Z2679 u120 120),(R Z2679 u120 120)⟩,⟨Z3656,(R Z7793 u64 64),Z3656,Z3656⟩⟩,⟨⟨Z921,(R Z4865 u8 8),Z921,Z921⟩,⟨Z1850,Z5608,Z1850,Z1850⟩,⟨Z2959,Z6610,Z2959,Z2959⟩,(R Z4011 u8 8)⟩,⟨⟨(R u93 Z1083 93),Z5106,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R (R (R Z2211 u41 41) u44 44) u47 47),(R (R Z5962 u68 68) u74 74),(R (R (R Z2211 u41 41) u44 44) u47 47),(R (R (R Z2211 u41 41) u44 44) u47 47)⟩,⟨(R u108 Z3086 108),(R (R (R Z6838 u64 64) u68 68) u92 92),(R u108 Z3086 108),(R u108 Z3086 108)⟩,Z4244⟩⟩,⟨⟨⟨(R u1 Z195 1),Z4604,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1418,Z5328,Z1418,Z1418⟩,⟨(R u49 Z2529 49),(R Z6212 u74 74),(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3467,Z7559,Z3467,Z3467⟩⟩,⟨⟨Z529,(R Z4801 u8 8),Z529,Z529⟩,⟨(R (R Z1629 u16 16) u64 64),Z5452,(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨Z2768,(R Z6494 u92 92),Z2768,Z2768⟩,⟨Z3774,Z7844,Z3774,Z3774⟩⟩,⟨⟨Z962,(R Z4889 u8 8),Z962,Z962⟩,⟨Z1962,Z5675,Z1962,Z1962⟩,⟨Z2992,Z6666,Z2992,Z2992⟩,(R Z4032 u8 8)⟩,⟨⟨(R Z1147 u88 88),Z5137,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R u108 Z2285 108),(R Z6008 u68 68),(R u108 Z2285 108),(R u108 Z2285 108)⟩,⟨(R Z3209 u110 110),(R (R Z6873 u64 64) u68 68),(R Z3209 u110 110),(R Z3209 u110 110)⟩,Z4306⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4366,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u56 (R u24 Z1214 24) 56),Z5173,(R u56 (R u24 Z1214 24) 56),(R u56 (R u24 Z1214 24) 56)⟩,⟨(R u46 (R u45 Z2336 45) 46),Z6062,(R u46 (R u45 Z2336 45) 46),(R u46 (R u45 Z2336 45) 46)⟩,⟨Z3302,(R (R Z7271 u64 64) u74 74),Z3302,Z3302⟩⟩,⟨⟨Z289,Z4728,Z289,Z289⟩,⟨(R u93 Z1492 93),Z5361,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u49 Z2589 49),(R Z6278 u75 75),(R u49 Z2589 49),(R u49 Z2589 49)⟩,⟨Z3581,(R (R Z7722 u64 64) u92 92),Z3581,Z3581⟩⟩,⟨⟨(R u80 (R u76 Z804 76) 80),(R Z4824 u8 8),(R u80 (R u76 Z804 76) 80),(R u80 (R u76 Z804 76) 80)⟩,⟨Z1763,Z5516,Z1763,Z1763⟩,⟨Z2831,Z6546,Z2831,Z2831⟩,Z3875⟩,⟨⟨(R u24 Z994 24),Z5071,(R u24 Z994 24),(R u24 Z994 24)⟩,⟨Z2035,Z5754,Z2035,Z2035⟩,⟨Z3031,(R Z6706 u64 64),Z3031,Z3031⟩,Z4146⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4476,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1327,Z5211,Z1327,Z1327⟩,⟨(R u49 Z2490 49),(R Z6106 u75 75),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3328,(R (R Z7396 u64 64) u75 75),Z3328,Z3328⟩⟩,⟨⟨(R Z321 u8 8),(R Z4767 u8 8),(R Z321 u8 8),(R Z321 u8 8)⟩,⟨(R u93 Z1529 93),Z5387,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u56 Z2646 56),Z6384,(R u56 Z2646 56),(R u56 Z2646 56)⟩,⟨Z3633,(R Z7765 u64 64),Z3633,Z3633⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z4849 u8 8),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1824,(R Z5561 u103 103),Z1824,Z1824⟩,⟨(R u56 (R u24 Z2859 24) 56),Z6582,(R u56 (R u24 Z2859 24) 56),(R u56 (R u24 Z2859 24) 56)⟩,(R Z3992 u8 8)⟩,⟨⟨Z1019,Z5093,Z1019,Z1019⟩,⟨(R u109 Z2116 109),(R Z5831 u103 103),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z3056,(R Z6803 u68 68),Z3056,Z3056⟩,Z4182⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4564,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1383,Z5304,Z1383,Z1383⟩,⟨(R u113 Z2516 113),(R Z6168 u64 64),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3388,Z7529,Z3388,Z3388⟩⟩,⟨⟨(R u80 Z394 80),(R Z4788 u8 8),(R u80 Z394 80),(R u80 Z394 80)⟩,⟨(R u29 Z1568 29),Z5419,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u113 Z2708 113),Z6426,(R u113 Z2708 113),(R u113 Z2708 113)⟩,⟨Z3719,Z7806,Z3719,Z3719⟩⟩,⟨⟨Z925,(R Z4869 u8 8),Z925,Z925⟩,⟨(R u108 Z1858 108),Z5638,(R u108 Z1858 108),(R u108 Z1858 108)⟩,⟨Z2973,Z6618,Z2973,Z2973⟩,(R Z4016 u8 8)⟩,⟨⟨(R u24 Z1108 24),Z5110,(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨(R u108 Z2269 108),(R Z5974 u68 68),(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨(R u108 Z3095 108),(R Z6846 u68 68),(R u108 Z3095 108),(R u108 Z3095 108)⟩,Z4256⟩⟩,⟨⟨⟨(R u65 Z227 65),(R Z4631 u103 103),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1426,(R Z5332 u103 103),Z1426,Z1426⟩,⟨(R u113 Z2549 113),(R Z6220 u74 74),(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3493,Z7599,Z3493,Z3493⟩⟩,⟨⟨(R Z536 u12 12),(R (R Z4805 u8 8) u103 103),(R Z536 u12 12),(R Z536 u12 12)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5459,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2778,(R Z6502 u92 92),Z2778,Z2778⟩,⟨Z3800,(R Z7852 u64 64),Z3800,Z3800⟩⟩,⟨⟨Z970,(R Z4895 u8 8),Z970,Z970⟩,⟨(R Z1971 u110 110),Z5699,(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨Z2996,Z6674,Z2996,Z2996⟩,(R Z4042 u8 8)⟩,⟨⟨(R u24 Z1158 24),Z5142,(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨(R u108 Z2289 108),(R Z6016 u68 68),(R u108 Z2289 108),(R u108 Z2289 108)⟩,⟨(R (R (R Z3235 u47 47) u61 61) u64 64),(R (R Z6882 u64 64) u68 68),(R (R (R Z3235 u47 47) u61 61) u64 64),(R (R (R Z3235 u47 47) u61 61) u64 64)⟩,Z4318⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4383,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1254,Z5181,Z1254,Z1254⟩,⟨(R u109 Z2411 109),Z6078,(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3313,(R (R Z7291 u64 64) u74 74),Z3313,Z3313⟩⟩,⟨⟨Z293,(R Z4754 u8 8),Z293,Z293⟩,⟨(R u93 Z1496 93),Z5373,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u113 Z2603 113),(R (R Z6290 u64 64) u75 75),(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3589,(R (R Z7731 u64 64) u92 92),Z3589,Z3589⟩⟩,⟨⟨(R u80 Z811 80),(R Z4832 u8 8),(R u80 Z811 80),(R u80 Z811 80)⟩,⟨Z1788,Z5526,Z1788,Z1788⟩,⟨(R (R Z2837 u103 103) u120 120),Z6554,(R (R Z2837 u103 103) u120 120),(R (R Z2837 u103 103) u120 120)⟩,Z3884⟩,⟨⟨Z998,Z5077,Z998,Z998⟩,⟨(R u56 Z2042 56),Z5781,(R u56 Z2042 56),(R u56 Z2042 56)⟩,⟨Z3038,(R (R Z6758 u68 68) u74 74),Z3038,Z3038⟩,Z4155⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4504,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R (R Z1354 u74 74) u92 92),Z5217,(R (R Z1354 u74 74) u92 92),(R (R Z1354 u74 74) u92 92)⟩,⟨(R u49 Z2498 49),(R Z6126 u92 92),(R u49 Z2498 49),(R u49 Z2498 49)⟩,⟨Z3351,Z7496,Z3351,Z3351⟩⟩,⟨⟨Z334,(R Z4773 u8 8),Z334,Z334⟩,⟨(R u93 Z1533 93),(R Z5392 u103 103),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨Z2663,Z6394,Z2663,Z2663⟩,⟨Z3641,Z7772,Z3641,Z3641⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z4853 u8 8),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1831,Z5578,Z1831,Z1831⟩,⟨(R u113 Z2921 113),Z6590,(R u113 Z2921 113),(R u113 Z2921 113)⟩,(R Z3996 u8 8)⟩,⟨⟨(R (R Z1039 u68 68) u92 92),Z5097,(R (R Z1039 u68 68) u92 92),(R (R Z1039 u68 68) u92 92)⟩,⟨Z2136,Z5854,Z2136,Z2136⟩,⟨(R (R Z3075 u44 44) u64 64),(R Z6812 u68 68),(R (R Z3075 u44 44) u64 64),(R (R Z3075 u44 44) u64 64)⟩,Z4188⟩⟩,⟨⟨⟨(R (R Z139 u68 68) u75 75),Z4580,(R (R Z139 u68 68) u75 75),(R (R Z139 u68 68) u75 75)⟩,⟨(R Z1408 u92 92),Z5316,(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R u113 Z2520 113),(R (R Z6190 u74 74) u92 92),(R u113 Z2520 113),(R u113 Z2520 113)⟩,⟨Z3422,(R Z7538 u64 64),Z3422,Z3422⟩⟩,⟨⟨Z465,(R Z4792 u8 8),Z465,Z465⟩,⟨(R u93 Z1583 93),Z5429,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨Z2731,Z6434,Z2731,Z2731⟩,⟨Z3758,Z7812,Z3758,Z3758⟩⟩,⟨⟨Z931,(R Z4874 u8 8),Z931,Z931⟩,⟨(R u109 Z1906 109),Z5654,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2983,(R Z6626 u64 64),Z2983,Z2983⟩,(R Z4022 u8 8)⟩,⟨⟨Z1128,Z5118,Z1128,Z1128⟩,⟨(R u108 (R u76 Z2277 76) 108),(R (R Z5988 u68 68) u92 92),(R u108 (R u76 Z2277 76) 108),(R u108 (R u76 Z2277 76) 108)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R Z6854 u68 68),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩,Z4270⟩⟩,⟨⟨⟨Z265,Z4655,Z265,Z265⟩,⟨(R Z1437 u12 12),Z5340,(R Z1437 u12 12),(R Z1437 u12 12)⟩,⟨(R u113 Z2553 113),(R (R Z6232 u64 64) u74 74),(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3500,(R Z7689 u92 92),Z3500,Z3500⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R Z4810 u8 8),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5476,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R Z2782 u120 120),(R Z6514 u92 92),(R Z2782 u120 120),(R Z2782 u120 120)⟩,Z3842⟩,⟨⟨Z980,(R Z4903 u8 8),Z980,Z980⟩,⟨(R Z1976 u110 110),Z5718,(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨Z3003,Z6682,Z3003,Z3003⟩,Z4123⟩,⟨⟨(R Z1195 u88 88),Z5147,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R u109 Z2321 109),(R Z6024 u68 68),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3254,Z7012,Z3254,Z3254⟩,Z4332⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29368 ok29368)
