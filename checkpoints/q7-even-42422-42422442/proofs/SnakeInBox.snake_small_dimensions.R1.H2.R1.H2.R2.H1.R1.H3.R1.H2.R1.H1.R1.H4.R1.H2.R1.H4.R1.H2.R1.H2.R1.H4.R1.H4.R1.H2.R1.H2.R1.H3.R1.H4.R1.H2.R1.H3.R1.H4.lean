import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H3_R1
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
private def s37703 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1040481) (lf 1098992668690514000) (lf 57349)) (node (lf 125905424130181) (lf 783720904101576748) (lf 1044926379994775590) (lf 125905424130181)) (node (lf 12953575599) (lf 7084360459103108497438) (lf 12953575599) (lf 12953575599)) (node (lf 6376054815) (lf 9298167936022699835476) (lf 6376054815) (lf 6376054815))) (node (node (lf 7305658333200028598407) (lf 3457327) (lf 9002947931467330224136) (lf 7305658333200028598407)) (node (lf 90673421238059478307602444) (lf 100060793167926) (lf 9076689904751377694788) (lf 90673421238059478307602444)) (node (lf 972891882010476680) (lf 864791195288076342) (lf 972891882010476680) (lf 972891882010476680)) (node (lf 16443547845) (lf 1044920335097200652) (lf 16443547845) (lf 16443547845))) (node (node (lf 1712265) (lf 3473755) (lf 7674737325460087685134) (lf 1712265)) (node (lf 93091568025198314593222676) (lf 1008922875703066708) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 16309215443) (lf 7822230230848925761582) (lf 16309215443) (lf 16309215443)) (node (lf 140203773485231) (lf 882790749182656534) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 1261056277933637652) (lf 1008913529384468508) (lf 1044917583901753366) (lf 1261056277933637652)) (node (lf 12953526453) (lf 7084360458003596869660) (lf 12953526453) (lf 12953526453)) (node (lf 6510288983) (lf 7527136373262611120182) (lf 6510288983) (lf 6510288983)) (node (lf 13798700558169410289718) (lf 138004547862576) (lf 13798700558169410289718) (lf 13798700558169410289718)))) (node (node (node (lf 1204363) (lf 3482023) (lf 1071984265065775208) (lf 1204363)) (node (lf 96218610196615) (lf 1135001675037114412) (lf 1062950674377408560) (lf 96218610196615)) (node (lf 581699) (lf 864777995108745246) (lf 581699) (lf 581699)) (node (lf 15101321433) (lf 698139315229851656) (lf 15101321433) (lf 15101321433))) (node (node (lf 7453250302387237781643) (lf 3473723) (lf 7674584201973245181964) (lf 7453250302387237781643)) (node (lf 61026184060967) (lf 918841539252813888) (lf 8781623070961850581072) (lf 61026184060967)) (node (lf 59928820162573) (lf 123156577386574) (lf 59928820162573) (lf 59928820162573)) (node (lf 15638257863) (lf 828747553117241358) (lf 15638257863) (lf 15638257863))) (node (node (lf 46732801187861) (lf 3277173) (lf 738671705970737172) (lf 46732801187861)) (node (lf 9002857885867424759956) (lf 1144031966183538774) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 102762089264516544363790356) (lf 9371810776238875213870) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 909361) (lf 1107970730551590934) (lf 909361) (lf 909361))) (node (node (lf 12684861589) (lf 864780749256523806) (lf 8707800033984021921814) (lf 12684861589)) (node (lf 1548459) (lf 7527136358968959959068) (lf 1548459) (lf 1548459)) (node (lf 1007709) (lf 9371900852629469298742) (lf 1007709) (lf 1007709)) (node (lf 135805189939383) (lf 1130531062167699512) (lf 135805189939383) (lf 135805189939383)))) (node (node (node (lf 4630814725) (lf 3375385) (lf 1130538762373087342) (lf 4630814725)) (node (lf 101716168335497) (lf 1008901980485607470) (lf 972891874627551280) (lf 101716168335497)) (node (lf 8412670172895966150788) (lf 9298113863140357341214) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1925349) (lf 1130517864806744072) (lf 1925349) (lf 1925349))) (node (node (lf 13758472325) (lf 3211591) (lf 9002947933666353479692) (lf 13758472325)) (node (lf 1071961176664260774) (lf 1144019869408149568) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 8707854109071898132676) (lf 7084360466799689891884) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1925227) (lf 1130494775867523092) (lf 1925227) (lf 1925227))) (node (node (lf 3691175955) (lf 3408255) (lf 8781478922788425629716) (lf 3691175955)) (node (lf 93696104730988573316399126) (lf 7526983236581629083676) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 8117540287063797563540) (lf 7084369478396991160372) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 16577880275) (lf 882796796832153638) (lf 16577880275) (lf 16577880275))) (node (node (lf 12819095695) (lf 1134993975838007326) (lf 7969741127546529169444) (lf 12819095695)) (node (lf 4362575917) (lf 8265096193911231774748) (lf 4362575917) (lf 4362575917)) (node (lf 2056395) (lf 1135012667535769664) (lf 2056395) (lf 2056395)) (node (lf 135255501242552) (lf 1044942876092203076) (lf 135255501242552) (lf 135255501242552)))) (node (node (node (lf 4764803079) (lf 3178789) (lf 882780298319101960) (lf 4764803079)) (node (lf 11611234443) (lf 963869287243235380) (lf 7674728341350577111096) (lf 11611234443)) (node (lf 14564335815) (lf 864786797241565230) (lf 14564335815) (lf 14564335815)) (node (lf 7852597349) (lf 666609718919331852) (lf 7852597349) (lf 7852597349))) (node (node (lf 10671480971) (lf 3375445) (lf 8560027918612425900046) (lf 10671480971)) (node (lf 12282388627) (lf 1144026463994478659) (lf 12282388627) (lf 12282388627)) (node (lf 100949364644899552838074382) (lf 9298023798844391161900) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 130307900154029) (lf 1044920335634071572) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 963870386419851410) (lf 819744752848519196) (lf 9003074038853966594068) (lf 963870386419851410)) (node (lf 9076653869361651925142) (lf 6420241642551826022428) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 119311441649815) (lf 8265060178308352278580) (lf 119311441649815) (lf 119311441649815)) (node (lf 16980549845) (lf 1130538757541249062) (lf 16980549845) (lf 16980549845))) (node (node (lf 417827) (lf 107215269986368) (lf 7674737337554715590692) (lf 417827)) (node (lf 12684992669) (lf 1144006674933071902) (lf 12684992669) (lf 12684992669)) (node (lf 16980386013) (lf 9371900864724097204300) (lf 16980386013) (lf 16980386013)) (node (lf 1139548161054703804) (lf 1062958374113345606) (lf 1139548161054703804) (lf 1139548161054703804))))) (node (node (node (node (lf 90119) (lf 1024065) (lf 1044953871208480856) (lf 90119)) (node (lf 6641602578041397330052) (lf 819749701120606252) (lf 7674728331454972461094) (lf 6641602578041397330052)) (node (lf 12819292319) (lf 7896017198347805163550) (lf 12819292319) (lf 12819292319)) (node (lf 15101321431) (lf 9372081014206750490710) (lf 15101321431) (lf 15101321431))) (node (node (lf 1122439) (lf 3309873) (lf 6051171644292049518604) (lf 1122439)) (node (lf 130304812884133) (lf 963870386754863158) (lf 8781623064364780814404) (lf 130304812884133)) (node (lf 1044953874766004360) (lf 1144014372185554998) (lf 1044953874766004360) (lf 1044953874766004360)) (node (lf 7449944167) (lf 1071941932861472780) (lf 7449944167) (lf 7449944167))) (node (node (lf 10134659219) (lf 3408225) (lf 9002947934765865107470) (lf 10134659219)) (node (lf 134702322573461) (lf 1135023662652096579) (lf 134702322573461) (lf 134702322573461)) (node (lf 1744981) (lf 9371756733043346669614) (lf 1744981) (lf 1744981)) (node (lf 131407344877742) (lf 936833944711200790) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 1286299) (lf 1144003926019784732) (lf 7674674279463350894614) (lf 1286299)) (node (lf 516157) (lf 7896017197248293535772) (lf 516157) (lf 516157)) (node (lf 14564384981) (lf 8265006136212335362102) (lf 14564384981) (lf 14564384981)) (node (lf 16577880247) (lf 138005084799024) (lf 16577880247) (lf 16577880247)))) (node (node (node (lf 1597587) (lf 3178761) (lf 1108013062084804712) (lf 1597587)) (node (lf 127004935774343) (lf 810743601377476654) (lf 891820483057057840) (lf 127004935774343)) (node (lf 1630403) (lf 9298023791147809767454) (lf 1630403) (lf 1630403)) (node (lf 15101272273) (lf 738675560167014408) (lf 15101272273) (lf 15101272273))) (node (node (lf 42333143932933) (lf 3375425) (lf 9076536751577721241612) (lf 42333143932933)) (node (lf 34637770711055) (lf 954868679756505152) (lf 9003056057440805912656) (lf 34637770711055)) (node (lf 100344827939109294114947084) (lf 1008922876038611028) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 16040911015) (lf 936833944174329870) (lf 16040911015) (lf 16040911015))) (node (node (lf 99516339626117) (lf 3277175) (lf 6789149498030877360148) (lf 99516339626117)) (node (lf 1499191) (lf 1144037461594194016) (lf 1499191) (lf 1499191)) (node (lf 102762974726248130400518164) (lf 954858784151945262) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 7315726385) (lf 882795697320525860) (lf 7315726385) (lf 7315726385))) (node (node (lf 121506572181645) (lf 86866653634590) (lf 8781623039076013375510) (lf 121506572181645)) (node (lf 1564843) (lf 8265006121918684200988) (lf 1564843) (lf 1564843)) (node (lf 1827037) (lf 9298167919530025418806) (lf 1827037) (lf 1827037)) (node (lf 16577896633) (lf 1130534360702631992) (lf 16577896633) (lf 16577896633)))) (node (node (node (lf 13221568645) (lf 3375389) (lf 666607514862911496) (lf 13221568645)) (node (lf 128105521160357) (lf 1144009973803499566) (lf 1098992666072973360) (lf 128105521160357)) (node (lf 12027664488512300269574) (lf 9371909846634584522782) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 1925351) (lf 1130531058946473992) (lf 1925351) (lf 1925351))) (node (node (lf 95118293049477) (lf 3342663) (lf 6789068429939049660430) (lf 95118293049477)) (node (lf 35737416622125) (lf 112155421147203) (lf 35737416622125) (lf 35737416622125)) (node (lf 8707854107422429315212) (lf 7896017206044386557996) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 16040943819) (lf 828743703551475732) (lf 16040943819) (lf 16040943819))) (node (node (lf 5838921751) (lf 13086867491) (lf 7674728321559367811092) (lf 5838921751)) (node (lf 105015777091735) (lf 8264852999531353325596) (lf 105015777091735) (lf 105015777091735)) (node (lf 9003002018649834291348) (lf 7896026217641687826484) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 68727329415253) (lf 936839992360697894) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 12953313437) (lf 1144021518340046878) (lf 891802890870849572) (lf 12953313437)) (node (lf 4094074909) (lf 9298122869240100470812) (lf 4094074909) (lf 4094074909)) (node (lf 6510321749) (lf 9298113881832055013440) (lf 6510321749) (lf 6510321749)) (node (lf 1040507) (lf 1071964473856475204) (lf 1040507) (lf 1040507)))) (node (node (node (lf 2617434119) (lf 3309861) (lf 1062924286098276360) (lf 2617434119)) (node (lf 15771984011) (lf 1008913530995081268) (lf 8560226100085774745656) (lf 15771984011)) (node (lf 15637995657) (lf 963865989043896366) (lf 15637995657) (lf 15637995657)) (node (lf 7315693637) (lf 738675560435449868) (lf 7315693637) (lf 7315693637))) (node (node (lf 11745353871) (lf 3539285) (lf 7674593210272011567118) (lf 11745353871)) (node (lf 1482805) (lf 117658683621454) (lf 1482805) (lf 1482805)) (node (lf 6510223439) (lf 963864884029276204) (lf 6510223439) (lf 6510223439)) (node (lf 139104127393965) (lf 1071941933398343700) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 1543675913) (lf 864776894858919964) (lf 6789140491931134230550) (lf 1543675913)) (node (lf 1515577) (lf 7527046286976412385308) (lf 1515577) (lf 1515577)) (node (lf 135804653068487) (lf 1008905279020580916) (lf 135804653068487) (lf 135804653068487)) (node (lf 16443416757) (lf 138001863180336) (lf 16443416757) (lf 16443416757))) (node (node (lf 1466531) (lf 11275624526) (lf 8707800041680603316260) (lf 1466531)) (node (lf 1564735) (lf 7895981169550786134046) (lf 1564735) (lf 1564735)) (node (lf 14832803997) (lf 9298167931624653324364) (lf 14832803997) (lf 14832803997)) (node (lf 2089087) (lf 1098987171132375110) (lf 2089087) (lf 2089087))))) (node (node (node (node (lf 1138821) (lf 3187075) (lf 1130533263338471512) (lf 1138821)) (node (lf 8412526040113556504708) (lf 918841537910636588) (lf 8781587019075087368230) (lf 8412526040113556504708)) (node (lf 17114325151) (lf 7084369466302363254814) (lf 17114325151) (lf 17114325151)) (node (lf 14967038111) (lf 90170356359204) (lf 14967038111) (lf 14967038111))) (node (node (lf 1384585) (lf 3506485) (lf 7674512144379207122956) (lf 1384585)) (node (lf 1062944631225090188) (lf 1008913531129298998) (lf 8707800060372300988486) (lf 1062944631225090188)) (node (lf 13758980235) (lf 1008911880922333248) (lf 13758980235) (lf 13758980235)) (node (lf 7986864231) (lf 1107970729880502284) (lf 7986864231) (lf 7986864231))) (node (node (lf 14161207443) (lf 3195235) (lf 675621311187435540) (lf 14161207443)) (node (lf 134702591025317) (lf 1144030866671910996) (lf 134702591025317) (lf 134702591025317)) (node (lf 64327135158341) (lf 9297978763947629002798) (lf 64327135158341) (lf 64327135158341)) (node (lf 7449976937) (lf 1130522263792844822) (lf 7449976937) (lf 7449976937))) (node (node (lf 1286173) (lf 107213659291678) (lf 8781478923887937257494) (lf 1286173)) (node (lf 516139) (lf 7084369465202851627036) (lf 516139) (lf 516139)) (node (lf 1777879) (lf 8265060179407863906358) (lf 1777879) (lf 1777879)) (node (lf 16577781975) (lf 1130511270958104632) (lf 16577781975) (lf 16577781975)))) (node (node (node (lf 1409359877) (lf 3326217) (lf 1099008061853302892) (lf 1409359877)) (node (lf 6715398561535624495238) (lf 864786790463569966) (lf 1062957271447273520) (lf 6715398561535624495238)) (node (lf 11953868503918561476612) (lf 8265060166213724373022) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 827459) (lf 137997836484616) (lf 827459) (lf 827459))) (node (node (lf 10537246859) (lf 3547567) (lf 1071933684510490636) (lf 10537246859)) (node (lf 91277957943850287122169870) (lf 963877535526600768) (lf 9076870055333542608976) (lf 91277957943850287122169870)) (node (lf 112713566560397) (lf 1144031964371599446) (lf 112713566560397) (lf 112713566560397)) (node (lf 9076870068535266164902) (lf 1062934733740933134) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 810733704834072708) (lf 3187075) (lf 936830091722620948) (lf 810733704834072708)) (node (lf 30239992635415) (lf 1144052852273938499) (lf 30239992635415) (lf 30239992635415)) (node (lf 134704738771141) (lf 8265096203806836424750) (lf 134704738771141) (lf 134704738771141)) (node (lf 860241) (lf 972867689868099620) (lf 860241) (lf 860241))) (node (node (lf 10551816850382935736334) (lf 954870333990141982) (lf 8781713111068560949270) (lf 10551816850382935736334)) (node (lf 1466523) (lf 7896125283639350624284) (lf 1466523) (lf 1466523)) (node (lf 1810587) (lf 7822338327135587500096) (lf 1810587) (lf 1810587)) (node (lf 16443580633) (lf 1130538758749208632) (lf 16443580633) (lf 16443580633)))) (node (node (node (lf 11074183301) (lf 3490077) (lf 675614714117668872) (lf 11074183301)) (node (lf 1044936279962468516) (lf 878307492533633076) (lf 1062977062656868400) (lf 1044936279962468516)) (node (lf 15503909063) (lf 783720904437121068) (lf 15503909063) (lf 15503909063)) (node (lf 1990891) (lf 1130534357481406472) (lf 1990891) (lf 1990891))) (node (node (lf 1171471) (lf 3457357) (lf 7231799294908138962958) (lf 1171471)) (node (lf 1369129474381430828) (lf 954875284275494988) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 44535523106831) (lf 7084369473998944649260) (lf 44535523106831) (lf 44535523106831)) (node (lf 8389501035) (lf 891797948303196180) (lf 8389501035) (lf 8389501035))) (node (node (lf 84023517546408279781031942) (lf 92369916755996) (lf 8707800032884510294036) (lf 84023517546408279781031942)) (node (lf 100617327796375) (lf 810740302372831260) (lf 100617327796375) (lf 100617327796375)) (node (lf 65426915254295) (lf 7527136372163099492404) (lf 65426915254295) (lf 65426915254295)) (node (lf 13724936101522781798452) (lf 1044926383417786406) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 15101075615) (lf 95668787241006) (lf 1062939679261065252) (lf 15101075615)) (node (lf 8389107741) (lf 9372080982320913285148) (lf 8389107741) (lf 8389107741)) (node (lf 6241820749) (lf 9371909865326282195008) (lf 6241820749) (lf 6241820749)) (node (lf 2089211) (lf 1107993270875504708) (lf 2089211) (lf 2089211)))) (node (node (node (lf 11208302727) (lf 3227943) (lf 7674728314962298044424) (lf 11208302727)) (node (lf 24741897609229) (lf 1144013272338382900) (lf 9076734934150581715000) (lf 24741897609229)) (node (lf 15638143173) (lf 819754099502661684) (lf 15638143173) (lf 15638143173)) (node (lf 6778560549) (lf 137998104920076) (lf 6778560549) (lf 6778560549))) (node (node (lf 1171597) (lf 3473751) (lf 1044913185855242254) (lf 1171597)) (node (lf 64325255864357) (lf 123158389325902) (lf 64325255864357) (lf 64325255864357)) (node (lf 1712333) (lf 8265105209906579554348) (lf 1712333) (lf 1712333)) (node (lf 1135037413930401964) (lf 738675561106538518) (lf 1135037413930401964) (lf 1135037413930401964))) (node (node (lf 5972877321) (lf 107212853329948) (lf 8560027923010472411158) (lf 5972877321)) (node (lf 4362543157) (lf 9371720694350722990108) (lf 4362543157) (lf 4362543157)) (node (lf 8191327264458147414166) (lf 9298113875234985246772) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 9298262528114529304756) (lf 138002668585008) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 10773348923200854310916) (lf 117660831776854) (lf 8560262117887677497380) (lf 10773348923200854310916)) (node (lf 8523358271) (lf 6641611579735509680158) (lf 8523358271) (lf 8523358271)) (node (lf 9298167940976408625308) (lf 1135023662652096590) (lf 9298167940976408625308) (lf 9298167940976408625308)) (node (lf 1148555360443678942) (lf 1130522267685158992) (lf 1148555360443678942) (lf 1148555360443678942))))) (node (node (node (node (lf 1138823) (lf 3318163) (lf 1108004265991782488) (lf 1138823)) (node (lf 10847144907794593103878) (lf 963864884029186092) (lf 882806686598234160) (lf 10847144907794593103878)) (node (lf 12953575609) (lf 8264961087021922041886) (lf 12953575609) (lf 12953575609)) (node (lf 6510338137) (lf 138005084799003) (lf 6510338137) (lf 6510338137))) (node (node (lf 11476770955) (lf 3424567) (lf 6125057699778824273932) (lf 11476770955)) (node (lf 26941189349415) (lf 1144014371850010678) (lf 8707836089169320017990) (lf 26941189349415)) (node (lf 44535388921925) (lf 1008918477992099916) (lf 44535388921925) (lf 44535388921925)) (node (lf 7986798631) (lf 1130493675953225742) (lf 7986798631) (lf 7986798631))) (node (node (lf 3556941843) (lf 3309929) (lf 7674521155976508391444) (lf 3556941843)) (node (lf 134702859460757) (lf 1135024762163740739) (lf 134702859460757) (lf 134702859460757)) (node (lf 64327403610133) (lf 7822284274044454305838) (lf 64327403610133) (lf 64327403610133)) (node (lf 909417) (lf 1062934734277804054) (lf 909417) (lf 909417))) (node (node (lf 10478164998020038606868) (lf 810737553727979550) (lf 7674737329858134196246) (lf 10478164998020038606868)) (node (lf 417819) (lf 7896026204447548293148) (lf 417819) (lf 417819)) (node (lf 1843417) (lf 1135007169977630774) (lf 1843417) (lf 1843417)) (node (lf 140204310421687) (lf 1130517868027969592) (lf 140204310421687) (lf 140204310421687)))) (node (node (node (lf 2483134469) (lf 3162383) (lf 1108015258960576620) (lf 2483134469)) (node (lf 8486322024707295297670) (lf 107214061289518) (lf 1044943972181000240) (lf 8486322024707295297670)) (node (lf 15369609413) (lf 1134993975838097438) (lf 15369609413) (lf 15369609413)) (node (lf 843811) (lf 1130511267736879112) (lf 843811) (lf 843811))) (node (node (lf 112710479093899) (lf 3260741) (lf 7674737324360576057356) (lf 112710479093899)) (node (lf 131404458746023) (lf 1008913531800387648) (lf 9076861061328427384936) (lf 131404458746023)) (node (lf 130306155323533) (lf 6715398563727063498796) (lf 130306155323533) (lf 130306155323533)) (node (lf 15638257833) (lf 675621316220600340) (lf 15638257833) (lf 15638257833))) (node (node (lf 7822230220957683957892) (lf 3441021) (lf 1071938082557001748) (lf 7822230220957683957892)) (node (lf 93696104730989123407855654) (lf 6420178592157042720796) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 121510330671253) (lf 9298122879135705120814) (lf 121510330671253) (lf 121510330671253)) (node (lf 7986913395) (lf 1098968479434702884) (lf 7986913395) (lf 7986913395))) (node (node (lf 86441664369572064459407374) (lf 1008895937332641822) (lf 747687701318516772) (lf 86441664369572064459407374)) (node (lf 2056347) (lf 963856087936253980) (lf 2056347) (lf 2056347)) (node (lf 1826971) (lf 9371864829330008408128) (lf 1826971) (lf 1826971)) (node (lf 135256306680024) (lf 936856485035114564) (lf 135256306680024) (lf 135256306680024)))) (node (node (node (lf 1105927) (lf 3440927) (lf 738665108900970504) (lf 1105927)) (node (lf 1400875) (lf 98961281540148) (lf 1099008059235991600) (lf 1400875)) (node (lf 14027382981) (lf 1008900885806055468) (lf 14027382981) (lf 14027382981)) (node (lf 1990819) (lf 1130538755527983112) (lf 1990819) (lf 1990819))) (node (node (lf 9961593097067773902854) (lf 3457359) (lf 7231862345302922264590) (lf 9961593097067773902854)) (node (lf 7717969971) (lf 1008918479804039244) (lf 7717969971) (lf 7717969971)) (node (lf 61028197523471) (lf 864785691690139692) (lf 61028197523471) (lf 61028197523471)) (node (lf 7315497005) (lf 1130517865612050452) (lf 7315497005) (lf 7315497005))) (node (node (lf 118209782210711) (lf 783715955829489692) (lf 8560262109091584475156) (lf 118209782210711)) (node (lf 135802505322663) (lf 954855490448949276) (lf 135802505322663) (lf 135802505322663)) (node (lf 103366625961301253300994070) (lf 8265006135112823734324) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 16443662517) (lf 1071947981182058534) (lf 16443662517) (lf 16443662517))) (node (node (lf 1843393) (lf 100066832859171) (lf 7674728330355460833316) (lf 1843393)) (node (lf 16980123837) (lf 864783498035593246) (lf 16980123837) (lf 16980123837)) (node (lf 6241755165) (lf 1008918473160114252) (lf 6241755165) (lf 6241755165)) (node (lf 8389566573) (lf 972886381565771846) (lf 8389566573) (lf 8389566573)))) (node (node (node (lf 13355835527) (lf 3391789) (lf 7969930263337716285448) (lf 13355835527)) (node (lf 59926403915789) (lf 864791188510081078) (lf 8781713129760258621496) (lf 59926403915789)) (node (lf 14564335753) (lf 963869287578779700) (lf 14564335753) (lf 14564335753)) (node (lf 15638241445) (lf 891797947766325260) (lf 15638241445) (lf 15638241445))) (node (node (lf 1712271) (lf 3277145) (lf 7674728318260832927758) (lf 1712271)) (node (lf 93089501971846011145191444) (lf 139651063988302) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 5839167571) (lf 9371954890327439704108) (lf 5839167571) (lf 5839167571)) (node (lf 8523735147) (lf 137998776008726) (lf 8523735147) (lf 8523735147))) (node (node (lf 5973155861) (lf 963859940924637212) (lf 882787994900496406) (lf 5973155861)) (node (lf 106115288719529) (lf 8264925057125391384604) (lf 106115288719529) (lf 106115288719529)) (node (lf 9076798001593970114710) (lf 9371909858729212428340) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 69826975031351) (lf 127553751547952) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 95119098552453) (lf 138549740724348) (lf 9076861023945032040484) (lf 95119098552453)) (node (lf 4228243487) (lf 8264925058224903012382) (lf 4228243487) (lf 4228243487)) (node (lf 8523620447) (lf 1144037459110920270) (lf 8523620447) (lf 8523620447)) (node (lf 9408965512754617893054) (lf 1062963869524000848) (lf 9408965512754617893054) (lf 9408965512754617893054)))))) (node (node (node (node (node (lf 90117) (lf 1040449) (lf 1130537660848177232) (lf 90117)) (node (lf 99517413499013) (lf 878297596391964716) (lf 1062940778772693030) (lf 99517413499013)) (node (lf 12953575583) (lf 7527082316872943042590) (lf 12953575583) (lf 12953575583)) (node (lf 8523604047) (lf 9371954912317672259668) (lf 8523604047) (lf 8523604047))) (node (node (lf 1122313) (lf 3506479) (lf 9076734907762302648328) (lf 1122313)) (node (lf 95119232770189) (lf 107214598160438) (lf 7969930296323065118788) (lf 95119232770189)) (node (lf 1044949476048404616) (lf 918834390816620598) (lf 1044949476048404616) (lf 1044949476048404616)) (node (lf 16443547813) (lf 1130531059214909452) (lf 16443547813) (lf 16443547813))) (node (node (lf 114358739894408) (lf 3539291) (lf 7969930266636251168782) (lf 114358739894408)) (node (lf 101716973740197) (lf 1008922871206674499) (lf 101716973740197) (lf 101716973740197)) (node (lf 14430134419) (lf 7896017207143898185774) (lf 14430134419) (lf 14430134419)) (node (lf 140203773452463) (lf 1130511268676403222) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 1269787) (lf 1134996726765027356) (lf 1062931982679670806) (lf 1269787)) (node (lf 12416622761) (lf 7527082315773431414812) (lf 12416622761) (lf 12416622761)) (node (lf 6510288981) (lf 864791189248278582) (lf 6510288981) (lf 6510288981)) (node (lf 13798732086115580952630) (lf 130852286480432) (lf 13798732086115580952630) (lf 13798732086115580952630)))) (node (node (node (lf 1335435) (lf 3514795) (lf 1130534363923857512) (lf 1335435)) (node (lf 127005338443943) (lf 1144008874291871788) (lf 1071957873766367280) (lf 127005338443943)) (node (lf 614467) (lf 7822284265248361283614) (lf 614467) (lf 614467)) (node (lf 15101321425) (lf 1130484879457419272) (lf 15101321425) (lf 15101321425))) (node (node (lf 1155085) (lf 3506491) (lf 7969732107153134878732) (lf 1155085)) (node (lf 61026184060943) (lf 105558351306816) (lf 9076770976141740277840) (lf 61026184060943)) (node (lf 59928551661581) (lf 138549740404814) (lf 59928551661581) (lf 59928551661581)) (node (lf 15638257831) (lf 882790748645785614) (lf 15638257831) (lf 15638257831))) (node (node (lf 99516339626131) (lf 3309941) (lf 7674584206371291693076) (lf 99516339626131)) (node (lf 9002839869819446395028) (lf 1135030262339436640) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 102762974726248130400632852) (lf 8265060175009817395246) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 7449747505) (lf 747687708499165220) (lf 7449747505) (lf 7449747505))) (node (node (lf 14832345237) (lf 864777994370547742) (lf 8781587010278994346006) (lf 14832345237)) (node (lf 1548443) (lf 864776895597117468) (lf 1548443) (lf 1548443)) (node (lf 1007711) (lf 8265105215404137693238) (lf 1007711) (lf 1007711)) (node (lf 9372058511608756486326) (lf 1062950677531951160) (lf 9372058511608756486326) (lf 9372058511608756486326)))) (node (node (node (lf 9463472261) (lf 3408153) (lf 8707493781512778776584) (lf 9463472261)) (node (lf 128105521160359) (lf 1008913530592428078) (lf 1044949469739221040) (lf 128105521160359)) (node (lf 1630279) (lf 9371900839435329765406) (lf 1630279) (lf 1630279)) (node (lf 1990885) (lf 972862740790706184) (lf 1990885) (lf 1990885))) (node (node (lf 11611119757) (lf 3227975) (lf 9076734909961325903884) (lf 11611119757)) (node (lf 1071952929991475342) (lf 1144019866924638272) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 8117504253868195217548) (lf 7527082324569524437036) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 16040960235) (lf 85222083657748) (lf 16040960235) (lf 16040960235))) (node (node (lf 2080563207) (lf 3441023) (lf 9002839851673342902292) (lf 2080563207)) (node (lf 101717107957927) (lf 711654508266242076) (lf 101717107957927) (lf 101717107957927)) (node (lf 9003002018649834406036) (lf 7527091336166825705524) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 16577880243) (lf 1130511269750145062) (lf 16577880243) (lf 16577880243))) (node (node (lf 105014031999119) (lf 1135014319085289502) (lf 8560036937906308562980) (lf 105014031999119)) (node (lf 4362575901) (lf 9298113862040845713436) (lf 4362575901) (lf 4362575901)) (node (lf 1663131) (lf 1144019866924728384) (lf 1663131) (lf 1663131)) (node (lf 134155989614776) (lf 1130531062973005892) (lf 134155989614776) (lf 134155989614776)))) (node (node (node (lf 1543626759) (lf 3195173) (lf 936823494652854280) (lf 1543626759)) (node (lf 15772000427) (lf 963869282075697204) (lf 8781532985775163473976) (lf 15772000427)) (node (lf 15638077639) (lf 918829992770109486) (lf 15638077639) (lf 15638077639)) (node (lf 7047258181) (lf 1130484879725854732) (lf 7047258181) (lf 7047258181))) (node (node (lf 11745222795) (lf 3391829) (lf 8781388847497343172622) (lf 11745222795)) (node (lf 16308953267) (lf 1144026468625399884) (lf 16308953267) (lf 16308953267)) (node (lf 1712209) (lf 9371810775139363586092) (lf 1712209) (lf 1712209)) (node (lf 139104127590605) (lf 1130531059751780372) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 963870385950048390) (lf 819740898585133084) (lf 9076861015148939018260) (lf 963870385950048390)) (node (lf 9076626847213796245654) (lf 6641602571436743295004) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 135804250415255) (lf 9298077846437966217268) (lf 135804250415255) (lf 135804250415255)) (node (lf 16980549813) (lf 101165472088112) (lf 16980549813) (lf 16980549813))) (node (node (lf 1351843) (lf 112161460944931) (lf 8560181053094384680996) (lf 1351843)) (node (lf 16980091053) (lf 6641602572536254922782) (lf 16980091053) (lf 16980091053)) (node (lf 15101304989) (lf 8265105227498765598796) (lf 15101304989) (lf 15101304989)) (node (lf 1139548161054572732) (lf 1130533262130511942) (lf 1139548161054572732) (lf 1139548161054572732))))) (node (node (node (node (lf 548871) (lf 8389402689) (lf 1130531064315183192) (lf 548871)) (node (lf 8412526040113757855906) (lf 864785697394393132) (lf 7674737338654227218470) (lf 8412526040113757855906)) (node (lf 17114325175) (lf 8264952079822667284510) (lf 17114325175) (lf 17114325175)) (node (lf 17114603743) (lf 9372081019704308629600) (lf 17114603743) (lf 17114603743))) (node (node (lf 11342520453) (lf 3375413) (lf 7674485122781442850828) (lf 11342520453)) (node (lf 130303739076749) (lf 963877534855512118) (lf 9076861041537218084932) (lf 130303739076749)) (node (lf 1663051) (lf 105564391194688) (lf 1663051) (lf 1663051)) (node (lf 7986815079) (lf 1130534357749841932) (lf 7986815079) (lf 7986815079))) (node (node (lf 12013707411) (lf 3440993) (lf 9076734911060837531662) (lf 12013707411)) (node (lf 103916265447589) (lf 1135023667417153620) (lf 103916265447589) (lf 103916265447589)) (node (lf 48933972369477) (lf 7084369475098456277038) (lf 48933972369477) (lf 48933972369477)) (node (lf 139654017663150) (lf 1130517865746268182) (lf 139654017663150) (lf 139654017663150))) (node (node (lf 1302683) (lf 1144000075715338268) (lf 7969822184643240591382) (lf 1302683)) (node (lf 499755) (lf 8264952078723155656732) (lf 499755) (lf 499755)) (node (lf 14564384981) (lf 9298023804341949300790) (lf 14564384981) (lf 14564384981)) (node (lf 17114783975) (lf 135250333057072) (lf 17114783975) (lf 17114783975)))) (node (node (node (lf 7158066364012550996100) (lf 3211529) (lf 1130538761970434152) (lf 7158066364012550996100)) (node (lf 100617059360903) (lf 819750800632234030) (lf 936856480001851440) (lf 100617059360903)) (node (lf 1663171) (lf 9371810767442782191646) (lf 1663171) (lf 1663171)) (node (lf 1013431976714764496) (lf 747682759421771784) (lf 1013431976714764496) (lf 1013431976714764496))) (node (node (lf 42334217805837) (lf 3408193) (lf 882782497342357516) (lf 42334217805837)) (node (lf 61026049777679) (lf 954870336271843392) (lf 9076843033735778336848) (lf 61026049777679)) (node (lf 100344827939107644646129676) (lf 1135023665605214292) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 16577781959) (lf 972862741193359374) (lf 16577781959) (lf 16577781959))) (node (node (lf 117108525670533) (lf 3309943) (lf 7674593213570546450452) (lf 117108525670533)) (node (lf 31339772698647) (lf 1144037459110920259) (lf 31339772698647) (lf 31339772698647)) (node (lf 134704470319301) (lf 963865983540903982) (lf 134704470319301) (lf 134704470319301)) (node (lf 893009) (lf 891802896575283236) (lf 893009) (lf 893009))) (node (node (lf 8117414155484147122316) (lf 107212987547678) (lf 8707908120375079010326) (lf 8117414155484147122316)) (node (lf 1564827) (lf 9298023790048298139676) (lf 1564827) (lf 1564827)) (node (lf 1810643) (lf 9371954895824997842998) (lf 1810643) (lf 1810643)) (node (lf 16577798361) (lf 1098979474550980664) (lf 16577798361) (lf 16577798361)))) (node (node (node (lf 10000375941) (lf 3391773) (lf 6789068426640514777096) (lf 10000375941)) (node (lf 128104447385737) (lf 819754099167117364) (lf 1107999865461932080) (lf 128104447385737)) (node (lf 12027736546106338197510) (lf 9298167906335885885470) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 1990887) (lf 1062934733338279944) (lf 1990887) (lf 1990887))) (node (node (lf 112711552835717) (lf 3375437) (lf 7231790287708884205582) (lf 112711552835717)) (node (lf 3288719405) (lf 112163272900684) (lf 3288719405) (lf 3288719405)) (node (lf 8707854109071898083468) (lf 8264952087519248678956) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 16040943787) (lf 1130504671472320532) (lf 16040943787) (lf 16040943787))) (node (node (lf 30238650327059) (lf 734173611149213724) (lf 7674737328758622568468) (lf 30238650327059)) (node (lf 101717107859607) (lf 9297870667660967264284) (lf 101717107859607) (lf 101717107859607)) (node (lf 1761367) (lf 8264961099116549947444) (lf 1761367) (lf 1761367)) (node (lf 68727329300565) (lf 1130517866820010022) (lf 68727329300565) (lf 68727329300565))) (node (node (lf 15100797085) (lf 94569275613228) (lf 936838887815643172) (lf 15100797085)) (node (lf 8389107765) (lf 9371909845535072895004) (lf 8389107765) (lf 8389107765)) (node (lf 6510321741) (lf 9371900858127027437632) (lf 6510321741) (lf 6510321741)) (node (lf 1007731) (lf 1130534361507938372) (lf 1007731) (lf 1007731)))) (node (node (node (lf 4764917767) (lf 3326245) (lf 7674674271766769500168) (lf 4764917767)) (node (lf 8633859947400709554314) (lf 1135006073083625524) (lf 8707800052675719594040) (lf 8633859947400709554314)) (node (lf 14564335813) (lf 1008901985317683246) (lf 14564335813) (lf 14564335813)) (node (lf 7315693605) (lf 747682759690207244) (lf 7315693605) (lf 7315693605))) (node (node (lf 96217938911371) (lf 3359063) (lf 8781397854696597929998) (lf 96217938911371)) (node (lf 64325255864371) (lf 117653516173379) (lf 64325255864371) (lf 64325255864371)) (node (lf 6510223437) (lf 1008900880974069804) (lf 6510223437) (lf 6510223437)) (node (lf 1135037413930598604) (lf 1130534358286712852) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 3825393685) (lf 878307490923020316) (lf 7231862349700968775702) (lf 3825393685)) (node (lf 35737953558581) (lf 7895981168451274506268) (lf 35737953558581) (lf 35737953558581)) (node (lf 122609976533143) (lf 1135006070466002996) (lf 122609976533143) (lf 122609976533143)) (node (lf 139104664461525) (lf 108862053597232) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 1351717) (lf 13087604814) (lf 8781587017975575740452) (lf 1351717)) (node (lf 4362592311) (lf 8264916051025648255006) (lf 4362592311) (lf 4362592311)) (node (lf 16980353229) (lf 9371954907919625748556) (lf 16980353229) (lf 16980353229)) (node (lf 8523800687) (lf 1130537660177088582) (lf 8523800687) (lf 8523800687))))) (node (node (node (node (lf 1204357) (lf 3195139) (lf 1071975468972752984) (lf 1204357)) (node (lf 1368103) (lf 94568939372588) (lf 9076734924254977064998) (lf 1368103)) (node (lf 1581121) (lf 7527091324072197799966) (lf 1581121) (lf 1581121)) (node (lf 17114587295) (lf 107762542403652) (lf 17114587295) (lf 17114587295))) (node (node (lf 1006739467) (lf 3522869) (lf 6051207673089068548108) (lf 1006739467)) (node (lf 1062952877763674252) (lf 1135007172595253302) (lf 8781587036667273412678) (lf 1062952877763674252)) (node (lf 15772246155) (lf 1135012670488936512) (lf 15772246155) (lf 15772246155)) (node (lf 7449927751) (lf 698139315632504846) (lf 7449927751) (lf 7449927751))) (node (node (lf 7748434236364146507923) (lf 3309923) (lf 6789077440436839301140) (lf 7748434236364146507923)) (node (lf 134702591025301) (lf 1008923970718318659) (lf 134702591025301) (lf 134702591025301)) (node (lf 46734814781461) (lf 9371765740242601426990) (lf 46734814781461) (lf 46734814781461)) (node (lf 909421) (lf 1044920335768289302) (lf 909421) (lf 909421))) (node (node (lf 51129237020685) (lf 774708756708950046) (lf 7305793441184017317910) (lf 51129237020685)) (node (lf 516123) (lf 7527091322972686172188) (lf 516123) (lf 516123)) (node (lf 15101272277) (lf 9298077847537477845046) (lf 15101272277) (lf 15101272277)) (node (lf 16577781943) (lf 891813891691561016) (lf 16577781943) (lf 16577781943)))) (node (node (node (lf 2483101701) (lf 3178765) (lf 1130537662727225452) (lf 2483101701)) (node (lf 8486322024707362447522) (lf 918829992434565166) (lf 1107993268392067120) (lf 8486322024707362447522)) (node (lf 11953940561512599404548) (lf 9371864810638310735902) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 827427) (lf 828747552714588168) (lf 827427) (lf 827427))) (node (node (lf 11610988683) (lf 3178821) (lf 7674674273965792755724) (lf 11610988683)) (node (lf 96218744414351) (lf 1008911876090232867) (lf 8781713147352444665944) (lf 96218744414351)) (node (lf 130305886871693) (lf 1135030262674980960) (lf 130305886871693) (lf 130305886871693)) (node (lf 1908841) (lf 1071941932995690510) (lf 1908841) (lf 1908841))) (node (node (lf 954848892909928580) (lf 3219847) (lf 972858889278455828) (lf 954848892909928580)) (node (lf 65424633258007) (lf 1144052856904466556) (lf 65424633258007) (lf 65424633258007)) (node (lf 119311307415701) (lf 9298113871936450363438) (lf 119311307415701) (lf 119311307415701)) (node (lf 860209) (lf 1044925283906158628) (lf 860209) (lf 860209))) (node (node (lf 10551960965571011592206) (lf 963859941058854942) (lf 9076861016248450646038) (lf 10551960965571011592206)) (node (lf 2056371) (lf 8265060165114212745244) (lf 2056371) (lf 2056371)) (node (lf 1827027) (lf 7896125303430559924288) (lf 1827027) (lf 1827027)) (node (lf 16443580601) (lf 891820488761327684) (lf 16443580601) (lf 16443580601)))) (node (node (node (lf 13221666949) (lf 3522845) (lf 6789077433839769534472) (lf 13221666949)) (node (lf 1044928033423917192) (lf 918833290969448500) (lf 1071984262045827120) (lf 1044928033423917192)) (node (lf 14430036103) (lf 918828893258481708) (lf 14430036103) (lf 14430036103)) (node (lf 1925315) (lf 1098963530357309448) (lf 1925315) (lf 1925315))) (node (node (lf 43432789794827) (lf 3539277) (lf 7674521152677973508110) (lf 43432789794827)) (node (lf 1466419) (lf 963882476215304259) (lf 1466419) (lf 1466419)) (node (lf 61028331806735) (lf 7822239236948668891180) (lf 61028331806735) (lf 61028331806735)) (node (lf 7315693645) (lf 1130512368053829652) (lf 7315693645) (lf 7315693645))) (node (node (lf 118208171532435) (lf 107213659275292) (lf 8781587009179482718228) (lf 118208171532435)) (node (lf 135801968418983) (lf 819747501627588636) (lf 135801968418983) (lf 135801968418983)) (node (lf 65426781003847) (lf 864790089736650804) (lf 65426781003847) (lf 65426781003847)) (node (lf 13724904574675183108148) (lf 1130531060959739942) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 1581213) (lf 107214062026798) (lf 1071946878650023972) (lf 1581213)) (node (lf 12953559221) (lf 774711505488019486) (lf 12953559221) (lf 12953559221)) (node (lf 8389369941) (lf 9298167925027583557696) (lf 8389369941) (lf 8389369941)) (node (lf 2056435) (lf 1130538759554515012) (lf 2056435) (lf 2056435)))) (node (node (node (lf 13355786375) (lf 3309863) (lf 8707745983091911983112) (lf 13355786375)) (node (lf 26941055082509) (lf 1144013269854871604) (lf 8707836081472738623544) (lf 26941055082509)) (node (lf 14564237449) (lf 864790095776448564) (lf 14564237449) (lf 14564237449)) (node (lf 15906709733) (lf 828747552983023628) (lf 15906709733) (lf 15906709733))) (node (node (lf 14026924173) (lf 3539287) (lf 1071934784022118414) (lf 14026924173)) (node (lf 64325255864341) (lf 138546787237955) (lf 64325255864341) (lf 64325255864341)) (node (lf 15101206733) (lf 9298122878036193493036) (lf 15101206733) (lf 15101206733)) (node (lf 9298226494919463764140) (lf 747682760361295894) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 5973155863) (lf 954852741669879836) (lf 6789149499130388987926) (lf 5973155863)) (node (lf 106115288719541) (lf 6715398554930970476572) (lf 106115288719541) (lf 106115288719541)) (node (lf 9076798002144061571222) (lf 9371900851529957670964) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 2023543) (lf 118757658394672) (lf 2023543) (lf 2023543))) (node (node (lf 10773348927598900822020) (lf 123156577935456) (lf 9076770951952484466724) (lf 10773348927598900822020)) (node (lf 4228309039) (lf 6715398556030482104350) (lf 4228309039) (lf 4228309039)) (node (lf 1826911) (lf 1008923970718318670) (lf 1826911) (lf 1826911)) (node (lf 1148555360443678910) (lf 1044949473161969744) (lf 1148555360443678910) (lf 1148555360443678910))))) (node (node (node (node (lf 1204359) (lf 3326211) (lf 1130538760896692312) (lf 1204359)) (node (lf 10847144912192639614982) (lf 1008900885470511148) (lf 936849882931986480) (lf 10847144912192639614982)) (node (lf 12953559225) (lf 9297978755151535980574) (lf 12953559225) (lf 12953559225)) (node (lf 6510321753) (lf 698134917183275016) (lf 6510321753) (lf 6510321753))) (node (node (lf 13624254603) (lf 3522871) (lf 738667307924226060) (lf 13624254603)) (node (lf 26941189349391) (lf 1144014369366499382) (lf 9076861042636729712710) (lf 26941189349391)) (node (lf 42336231399437) (lf 1135019267558703180) (lf 42336231399437) (lf 42336231399437)) (node (lf 6912794663) (lf 747682759824424974) (lf 6912794663) (lf 6912794663))) (node (node (lf 3557007381) (lf 3285391) (lf 7969669061156398088212) (lf 3557007381)) (node (lf 134702322458773) (lf 1135024766928781398) (lf 134702322458773) (lf 134702322458773)) (node (lf 51132995510293) (lf 7896071250339426730030) (lf 51132995510293) (lf 51132995510293)) (node (lf 7449944145) (lf 1130533258909286422) (lf 7449944145) (lf 7449944145))) (node (node (lf 10478164998020038606860) (lf 878300893987373086) (lf 8781541974282720559126) (lf 10478164998020038606860)) (node (lf 94905178124558540946620442) (lf 8264961085922410414108) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 778333) (lf 1144014369366589494) (lf 778333) (lf 778333)) (node (lf 135805995245751) (lf 972878684984377400) (lf 135805995245751) (lf 135805995245751)))) (node (node (node (lf 4630618117) (lf 3211535) (lf 1130538762238869612) (lf 4630618117)) (node (lf 101716168335525) (lf 954858789453594670) (lf 1062958370958917680) (lf 101716168335525)) (node (lf 13758931077) (lf 1144001175227056158) (lf 13758931077) (lf 13758931077)) (node (lf 942147) (lf 891797947497889800) (lf 942147) (lf 942147))) (node (node (lf 112711552835723) (lf 3293509) (lf 7969930265536739541004) (lf 112711552835723)) (node (lf 131403384938639) (lf 1135012670153392192) (lf 9076870070726705397868) (lf 131403384938639)) (node (lf 130306960629957) (lf 783720898397323308) (lf 130306960629957) (lf 130306960629957)) (node (lf 1908965) (lf 1130485979774369812) (lf 1908965) (lf 1908965))) (node (node (lf 954862087519248516) (lf 3539325) (lf 7674674278363839266836) (lf 954862087519248516)) (node (lf 93696104730989123407855638) (lf 6641539521041959993372) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 134705007206549) (lf 9298167915131978907694) (lf 134705007206549) (lf 134705007206549)) (node (lf 16577896691) (lf 91269867372582) (lf 16577896691) (lf 16577896691))) (node (node (lf 10671546511) (lf 1008893184392585246) (lf 7231871364596804927524) (lf 10671546511)) (node (lf 9224227824150015983770) (lf 1008892084881047580) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 1728715) (lf 954868679756595264) (lf 1728715) (lf 1728715)) (node (lf 135256306679992) (lf 1130517868833275972) (lf 135256306679992) (lf 135256306679992)))) (node (node (node (lf 1006706695) (lf 3473695) (lf 7674584199774221926408) (lf 1006706695)) (node (lf 3154485291) (lf 107214463942708) (lf 1108015258624950320) (lf 3154485291)) (node (lf 14564253893) (lf 1135001675372658732) (lf 14564253893) (lf 14564253893)) (node (lf 8929278100447367282850) (lf 698136016963354636) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 9961593105863866925062) (lf 3539279) (lf 7305649321597894688782) (lf 9961593105863866925062)) (node (lf 12282405043) (lf 1135019267223158860) (lf 12282405043) (lf 12282405043)) (node (lf 100949364644900102929465414) (lf 7822284272944942678060) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 68726792233005) (lf 972862741596012564) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 118209782145159) (lf 878297595318222876) (lf 8707836061681529323540) (lf 118209782145159)) (node (lf 135801968320663) (lf 1008898685977493532) (lf 135801968320663) (lf 135801968320663)) (node (lf 103367511432038939215151126) (lf 9298023803242437673012) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 139104664576213) (lf 1130534359494672422) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 123158188507292) (lf 100066833752118) (lf 7969876235535350530084) (lf 123158188507292)) (node (lf 12685058221) (lf 963862689837924382) (lf 12685058221) (lf 12685058221)) (node (lf 8389369885) (lf 1144026463994495052) (lf 8389369885) (lf 8389369885)) (node (lf 8389566525) (lf 1130522267014070342) (lf 8389566525) (lf 8389566525)))) (node (node (node (lf 11208417415) (lf 3457325) (lf 8560226073697495678984) (lf 11208417415)) (node (lf 90673421238059478307651620) (lf 878307492667850806) (lf 9076861034940148318264) (lf 90673421238059478307651620)) (node (lf 15638077577) (lf 1008905283852566580) (lf 15638077577) (lf 15638077577)) (node (lf 16443613413) (lf 936833944040112140) (lf 16443613413) (lf 16443613413))) (node (node (lf 1155209) (lf 3359067) (lf 8707745986390446866446) (lf 1155209)) (node (lf 93091568025198314593337380) (lf 963886879429279828) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 14430150867) (lf 9372080991117006307372) (lf 14430150867) (lf 14430150867)) (node (lf 8523735119) (lf 828747553654112278) (lf 8523735119) (lf 8523735119))) (node (node (lf 5973155849) (lf 963856087936163868) (lf 891795194289455126) (lf 5973155849)) (node (lf 12953526455) (lf 9297942725255005323292) (lf 12953526455) (lf 12953526455)) (node (lf 1777753) (lf 9298167918430513791028) (lf 1777753) (lf 1777753)) (node (lf 13798732086116386390102) (lf 127551604064304) (lf 13798732086116386390102) (lf 13798732086116386390102))) (node (node (lf 125905692598437) (lf 138551552704636) (lf 828753594659766310) (lf 125905692598437)) (node (lf 8523341871) (lf 9297942726354516951070) (lf 8523341871) (lf 8523341871)) (node (lf 6510338079) (lf 1144052852273938510) (lf 6510338079) (lf 6510338079)) (node (lf 1040509) (lf 1130533262801600592) (lf 1040509) (lf 1040509)))))) (node (node (node (node (node (lf 286725) (lf 8523620417) (lf 1107999867945271376) (lf 286725)) (node (lf 125906229502117) (lf 810742501865848876) (lf 7674674288259443916838) (lf 125906229502117)) (node (lf 17114341567) (lf 810734799580200990) (lf 17114341567) (lf 17114341567)) (node (lf 6375989279) (lf 9372081013107238862932) (lf 6375989279) (lf 6375989279))) (node (node (lf 145136138895364) (lf 3522863) (lf 8707908112678497615880) (lf 145136138895364)) (node (lf 130303739125925) (lf 954863187500105782) (lf 8560226106682844512324) (lf 130303739125925)) (node (lf 1044953874094915720) (lf 963870387090407478) (lf 1044953874094915720) (lf 1044953874094915720)) (node (lf 15369543845) (lf 1062934733606715404) (lf 15369543845) (lf 15369543845))) (node (node (lf 1204243) (lf 3318163) (lf 8560226076996030562318) (lf 1204243)) (node (lf 101716973740181) (lf 1008922877850550356) (lf 101716973740181) (lf 101716973740181)) (node (lf 16309182611) (lf 8264952088618760306734) (lf 16309182611) (lf 16309182611)) (node (lf 139654017663206) (lf 891797948437413910) (lf 139654017663206) (lf 139654017663206))) (node (node (lf 237595) (lf 1134992876326379548) (lf 1071939182068629526) (lf 237595)) (node (lf 12953526441) (lf 810733700068573212) (lf 12953526441) (lf 12953526441)) (node (lf 1549291054346977364) (lf 7822284278442500816950) (lf 1549291054346977364) (lf 1549291054346977364)) (node (lf 17114783987) (lf 138004682096688) (lf 17114783987) (lf 17114783987)))) (node (node (node (lf 1597579) (lf 3547567) (lf 1099005862830047336) (lf 1597579)) (node (lf 100616656707719) (lf 1144008871808360492) (lf 1098979471933243440) (lf 100616656707719)) (node (lf 680003) (lf 7896071241543333707806) (lf 680003) (lf 680003)) (node (lf 15101305049) (lf 698140414741495816) (lf 15101305049) (lf 15101305049))) (node (node (lf 24740957888523) (lf 3522875) (lf 8560027917512914272268) (lf 24740957888523)) (node (lf 25841409253391) (lf 107215269249088) (lf 8707908152260916215888) (lf 25841409253391)) (node (lf 100344827939109294114947140) (lf 139649252048974) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 16577847527) (lf 1130511268139532302) (lf 16577847527) (lf 16577847527))) (node (node (lf 117108525670547) (lf 3211639) (lf 8707601874500905631764) (lf 117108525670547)) (node (lf 9002857884217955877012) (lf 1135030259721961539) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 102762974708232082422267924) (lf 9298077843139431333934) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 893033) (lf 90170355744804) (lf 893033) (lf 893033))) (node (node (lf 12684861581) (lf 878307491057238046) (lf 9076734915458884042774) (lf 12684861581)) (node (lf 2056381) (lf 7822284264148849655836) (lf 2056381) (lf 2056381)) (node (lf 680011) (lf 9298122883533751631926) (lf 680011) (lf 680011)) (node (lf 16577896681) (lf 1130533261190987832) (lf 16577896681) (lf 16577896681)))) (node (node (node (lf 10000343173) (lf 3424537) (lf 7674485120582419595272) (lf 10000343173)) (node (lf 128104447402121) (lf 1135002774548742190) (lf 1062963868517138480) (lf 128104447402121)) (node (lf 56630687948871) (lf 8265105202209998159902) (lf 56630687948871) (lf 56630687948871)) (node (lf 1876163) (lf 1130522262853320712) (lf 1876163) (lf 1876163))) (node (node (lf 13758603405) (lf 3260743) (lf 9076861010750892507148) (lf 13758603405)) (node (lf 1071961176664260750) (lf 1144021520621748288) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 8707800064226900869260) (lf 810742496161595436) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 15906726091) (lf 137998641790996) (lf 15906726091) (lf 15906726091))) (node (node (lf 3691241495) (lf 3506559) (lf 9076626827968315326484) (lf 3691241495)) (node (lf 101717107957911) (lf 7822131141761518780444) (lf 101717107957911) (lf 101717107957911)) (node (lf 9002984002601856041108) (lf 819754093462863924) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 9224480056519836713138) (lf 891803996086911014) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 8191210140077751713934) (lf 1144003926154002462) (lf 828752495148138532) (lf 8191210140077751713934)) (node (lf 8389140541) (lf 9371900838335818137628) (lf 8389140541) (lf 8389140541)) (node (lf 9224371956932425629850) (lf 7896161332227578953792) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 2056315) (lf 1062957274601717828) (lf 2056315) (lf 2056315)))) (node (node (node (lf 2617368583) (lf 3227941) (lf 972852292208689160) (lf 2617368583)) (node (lf 11745452171) (lf 1008905283517022260) (lf 7674737348549831868472) (lf 11745452171)) (node (lf 14027382921) (lf 95668786544686) (lf 14027382921) (lf 14027382921)) (node (lf 7047258149) (lf 698140415009931276) (lf 7047258149) (lf 7047258149))) (node (node (lf 10671480967) (lf 3424597) (lf 9002749776382260445198) (lf 10671480967)) (node (lf 16308920467) (lf 116553870327875) (lf 16308920467) (lf 16308920467)) (node (lf 53331750412365) (lf 8265060173910305767468) (lf 53331750412365) (lf 53331750412365)) (node (lf 139104127590573) (lf 1062934734143586324) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 963870386419851398) (lf 878301993364799516) (lf 6125057705276382412822) (lf 963870386419851398)) (node (lf 9076653869361651826838) (lf 6715389547731715719196) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 135804116164807) (lf 9371864822732938641460) (lf 135804116164807) (lf 135804116164807)) (node (lf 16443547861) (lf 138001057775664) (lf 16443547861) (lf 16443547861))) (node (node (lf 1368227) (lf 112161461657676) (lf 7969930278730879074340) (lf 1368227)) (node (lf 16980091037) (lf 7084324430306089467934) (lf 16980091037) (lf 16980091037)) (node (lf 14832804045) (lf 9298122895628379537484) (lf 14832804045) (lf 14832804045)) (node (lf 1139548160517701820) (lf 1071965573368102982) (lf 1139548160517701820) (lf 1139548160517701820))))) (node (node (node (node (lf 77978150488493595035746308) (lf 794689) (lf 1062968269717995608) (lf 77978150488493595035746308)) (node (lf 8412490009117514285188) (lf 864785690951942188) (lf 7969930279830390702118) (lf 8412490009117514285188)) (node (lf 12819226783) (lf 9297969747952281223198) (lf 12819226783) (lf 12819226783)) (node (lf 15101321375) (lf 85221547401228) (lf 15101321375) (lf 15101321375))) (node (node (lf 1122437) (lf 3391797) (lf 6051198665889813790732) (lf 1122437)) (node (lf 846771849111306380) (lf 1008906383028650038) (lf 7969930297422576746566) (lf 846771849111306380)) (node (lf 5302231115) (lf 954868685393788992) (lf 5302231115) (lf 5302231115)) (node (lf 7047274567) (lf 1098963530625744908) (lf 7047274567) (lf 7047274567))) (node (node (lf 14161191059) (lf 3514795) (lf 9076861011850404134926) (lf 14161191059)) (node (lf 103916265447573) (lf 1144030864524427348) (lf 103916265447573) (lf 103916265447573)) (node (lf 64327403610195) (lf 819750794927980590) (lf 64327403610195) (lf 64327403610195)) (node (lf 139654017630382) (lf 972862741730230294) (lf 139654017630382) (lf 139654017630382))) (node (node (lf 1269907) (lf 1144021518205829148) (lf 8560117995003019984918) (lf 1269907)) (node (lf 1007677) (lf 9297969746852769595420) (lf 1007677) (lf 1007677)) (node (lf 15101272279) (lf 9371810780636921724982) (lf 15101272279) (lf 15101272279)) (node (lf 17114783959) (lf 138005219033136) (lf 17114783959) (lf 17114783959)))) (node (node (node (lf 1089541) (lf 3227913) (lf 1071986464089030764) (lf 1089541)) (node (lf 127005875364007) (lf 819750794189783086) (lf 972885277557686320) (lf 127005875364007)) (node (lf 1728707) (lf 918821190637289502) (lf 1728707) (lf 1728707)) (node (lf 843877) (lf 1130494775062216712) (lf 843877) (lf 843877))) (node (node (lf 9887797112474035109892) (lf 3440961) (lf 936825693676109836) (lf 9887797112474035109892)) (node (lf 91276186993368266130636814) (lf 963875884313002048) (lf 8781713142954398154832) (lf 91276186993368266130636814)) (node (lf 130306155323595) (lf 1008923975550238806) (lf 130306155323595) (lf 130306155323595)) (node (lf 16577781927) (lf 1044920335231418382) (lf 16577781927) (lf 16577781927))) (node (node (lf 117110136348821) (lf 3342711) (lf 828743699055116308) (lf 117110136348821)) (node (lf 65424767508519) (lf 1144037463741677664) (lf 65424767508519) (lf 65424767508519)) (node (lf 117112149942421) (lf 1008901980485697582) (lf 117112149942421) (lf 117112149942421)) (node (lf 892977) (lf 1130512369127571492) (lf 892977) (lf 892977))) (node (node (lf 1302559) (lf 954852741804097566) (lf 8781695096670051434518) (lf 1302559)) (node (lf 2056383) (lf 9371810766343270563868) (lf 2056383) (lf 2056383)) (node (lf 1810635) (lf 9372080996614564446262) (lf 1810635) (lf 1810635)) (node (lf 16577798329) (lf 1130537659237564472) (lf 16577798329) (lf 16577798329)))) (node (node (node (lf 11074117765) (lf 3440925) (lf 7674512142180183867400) (lf 11074117765)) (node (lf 128105521160329) (lf 878301994975412276) (lf 1062968266563715120) (lf 128105521160329)) (node (lf 12027736550504384708614) (lf 9371954882630858309662) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 1892547) (lf 1130533257969762312) (lf 1892547) (lf 1892547))) (node (node (lf 112711552966797) (lf 3391821) (lf 7674512145478718750734) (lf 112711552966797)) (node (lf 4362477615) (lf 954875282128011340) (lf 4362477615) (lf 4362477615)) (node (lf 44535523139655) (lf 9297969755648862617644) (lf 44535523139655) (lf 44535523139655)) (node (lf 9224444023324234301610) (lf 882790749048438804) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 47830836371475) (lf 711654507528044572) (lf 7969930269934786052116) (lf 47830836371475)) (node (lf 135802102669479) (lf 9371657643955939688476) (lf 135802102669479) (lf 135802102669479)) (node (lf 65426915254343) (lf 9297978767246163886132) (lf 65426915254343) (lf 65426915254343)) (node (lf 68727329169461) (lf 972868789379727398) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 1581215) (lf 107213927809068) (lf 972867685371478052) (lf 1581215)) (node (lf 4094009373) (lf 9298167905236374257692) (lf 4094009373) (lf 4094009373)) (node (lf 8389402717) (lf 8265105220901695832128) (lf 8389402717) (lf 8389402717)) (node (lf 1007723) (lf 1098986071620747332) (lf 1007723) (lf 1007723)))) (node (node (node (lf 4765048839) (lf 3162407) (lf 7969822176946659196936) (lf 4765048839)) (node (lf 1417261) (lf 1135006070465912884) (lf 8781587028970692018232) (lf 1417261)) (node (lf 15638077637) (lf 1135002774884286510) (lf 15638077637) (lf 15638077637)) (node (lf 7852564549) (lf 1130494775330652172) (lf 7852564549) (lf 7852564549))) (node (node (lf 96217938911367) (lf 3408215) (lf 882783596853985294) (lf 96217938911367)) (node (lf 64324987412517) (lf 117660831105102) (lf 64324987412517) (lf 64324987412517)) (node (lf 1513262256791076940) (lf 8265096202707324796972) (lf 1513262256791076940) (lf 1513262256791076940)) (node (lf 1135037413930598572) (lf 1130537656821645332) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 5972877333) (lf 918820090991370268) (lf 7305649325995941199894) (lf 5972877333)) (node (lf 3825655861) (lf 8264916049926136627228) (lf 3825655861) (lf 3825655861)) (node (lf 135804116066455) (lf 7896161325630509187124) (lf 135804116066455) (lf 135804116066455)) (node (lf 139104664461493) (lf 138001997414448) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 29140078338053) (lf 116561320149076) (lf 9002947946860493013028) (lf 29140078338053)) (node (lf 4362592303) (lf 9297933719155262193694) (lf 4362592303) (lf 4362592303)) (node (lf 14832738461) (lf 9372081008709192351820) (lf 14832738461) (lf 14832738461)) (node (lf 115457101795695841518534718) (lf 1107994370387132486) (lf 115457101795695841518534718) (lf 115457101795695841518534718))))) (node (node (node (node (lf 1335429) (lf 3219847) (lf 1130534362850115672) (lf 1335429)) (node (lf 10846928735012479320070) (lf 107213927071788) (lf 8707836071577133973542) (lf 10846928735012479320070)) (node (lf 4362543153) (lf 819741998834958366) (lf 4362543153) (lf 4362543153)) (node (lf 1144037465621446814) (lf 129752774959212) (lf 1144037465621446814) (lf 1144037465621446814))) (node (node (lf 2885804043) (lf 3359031) (lf 6789077436038792790028) (lf 2885804043)) (node (lf 1062952877763625100) (lf 1135007169977540662) (lf 9002947965552190685254) (lf 1062952877763625100)) (node (lf 1053954476615417994) (lf 1144019869743693888) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 7449927719) (lf 698140415144149006) (lf 7449927719) (lf 7449927719))) (node (node (lf 1220629) (lf 3178857) (lf 7231799298206673846292) (lf 1220629)) (node (lf 103915996881045) (lf 1008923977362178134) (lf 103915996881045) (lf 103915996881045)) (node (lf 64327403610181) (lf 7527136368864564609070) (lf 64327403610181) (lf 64327403610181)) (node (lf 7449976913) (lf 1044917585177280534) (lf 7449976913) (lf 7449976913))) (node (node (lf 10478020865789331144716) (lf 878296495940796446) (lf 7674728322658879438870) (lf 10478020865789331144716)) (node (lf 1007679) (lf 819740899323330588) (lf 1007679) (lf 1007679)) (node (lf 15101272277) (lf 9371864823832450269238) (lf 15101272277) (lf 15101272277)) (node (lf 16577650871) (lf 1130512370469748792) (lf 16577650871) (lf 16577650871)))) (node (node (node (lf 4630585349) (lf 3195149) (lf 1108015258624950299) (lf 4630585349)) (node (lf 8486285992611741450374) (lf 918841538044854318) (lf 936857579513495600) (lf 8486285992611741450374)) (node (lf 11953940565910645915652) (lf 963857187447881758) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 942183) (lf 1130504670667014152) (lf 942183) (lf 942183))) (node (node (lf 13758472331) (lf 3195205) (lf 7674728317161321299980) (lf 13758472331)) (node (lf 131403384971431) (lf 1008911880586788928) (lf 9076861052532334362712) (lf 131403384971431)) (node (lf 130306155323589) (lf 1144037461929738336) (lf 130306155323589) (lf 130306155323589)) (node (lf 197919140266084) (lf 1130534357884059662) (lf 197919140266084) (lf 197919140266084))) (node (node (lf 954862087519248530) (lf 3391869) (lf 1044916484390125588) (lf 954862087519248530)) (node (lf 65424633159703) (lf 756691609286066204) (lf 65424633159703) (lf 65424633159703)) (node (lf 134704738771093) (lf 9371900848231422787630) (lf 134704738771093) (lf 134704738771093)) (node (lf 7047094321) (lf 1062939682415673380) (lf 7047094321) (lf 7047094321))) (node (node (lf 10551960982613777399830) (lf 963857187447791646) (lf 9003083047152732979222) (lf 10551960982613777399830)) (node (lf 1400987) (lf 9298077833243826683932) (lf 1400987) (lf 1400987)) (node (lf 1827019) (lf 8265060184905422045248) (lf 1827019) (lf 1827019)) (node (lf 16443449529) (lf 891820486613844036) (lf 16443449529) (lf 16443449529)))) (node (node (node (lf 13221798021) (lf 3359007) (lf 7674521149379438624776) (lf 13221798021)) (node (lf 1044936279962468488) (lf 918841538447507508) (lf 1108013059601662000) (lf 1044936279962468488)) (node (lf 127008023044231) (lf 94569274916908) (lf 127008023044231) (lf 127008023044231)) (node (lf 1925283) (lf 1130537656016338952) (lf 1925283) (lf 1925283))) (node (node (lf 43433863667727) (lf 3359055) (lf 738668407435853838) (lf 43433863667727)) (node (lf 3691421747) (lf 1008918477656555596) (lf 3691421747) (lf 3691421747)) (node (lf 43435743043599) (lf 8264961094718503436332) (lf 43435743043599) (lf 43435743043599)) (node (lf 8389501005) (lf 936833944576983060) (lf 8389501005) (lf 8389501005))) (node (node (lf 118209782145171) (lf 774708756574732316) (lf 9002947938064399990804) (lf 118209782145171)) (node (lf 135801968418967) (lf 864783497901375516) (lf 135801968418967) (lf 135801968418967)) (node (lf 65426780905495) (lf 7822284277342989189172) (lf 65426780905495) (lf 65426780905495)) (node (lf 16980549875) (lf 1062940781927301158) (lf 16980549875) (lf 16980549875))) (node (node (lf 1843357) (lf 98967322124340) (lf 1098968476816900132) (lf 1843357)) (node (lf 12953559213) (lf 783718704742776862) (lf 12953559213) (lf 12953559213)) (node (lf 6241820701) (lf 9371954901322555981888) (lf 6241820701) (lf 6241820701)) (node (lf 2056427) (lf 936857584546742342) (lf 2056427) (lf 2056427)))) (node (node (node (lf 10134610055) (lf 3326247) (lf 7674737322161552801800) (lf 10134610055)) (node (lf 59926672416805) (lf 1144021519816441908) (lf 8707908139066776682552) (lf 59926672416805)) (node (lf 15637979273) (lf 918833291304992820) (lf 15637979273) (lf 15637979273)) (node (lf 16443580645) (lf 1130504670935449612) (lf 16443580645) (lf 16443580645))) (node (node (lf 1171593) (lf 3178841) (lf 7674674275065304383502) (lf 1171593)) (node (lf 33538661720085) (lf 138551552344142) (lf 33538661720085) (lf 33538661720085)) (node (lf 1843409) (lf 9371909854331165917228) (lf 1843409) (lf 1843409)) (node (lf 1135037413527748780) (lf 1130494776001740822) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 3825377289) (lf 954848888547205148) (lf 7674593214670058078230) (lf 3825377289)) (node (lf 101717107974313) (lf 7084333436405832597532) (lf 101717107974313) (lf 101717107974313)) (node (lf 9076770979996205891734) (lf 8265105214304626065460) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 69826975260759) (lf 118755510911024) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 88255274414894044026257412) (lf 123156577386563) (lf 8781695104366632828964) (lf 88255274414894044026257412)) (node (lf 4228309023) (lf 7084333437505344225310) (lf 4228309023) (lf 4228309023)) (node (lf 6510338135) (lf 1135024762163740750) (lf 6510338135) (lf 6510338135)) (node (lf 1148555360443547838) (lf 1130531063778312272) (lf 1148555360443547838) (lf 1148555360443547838))))) (node (node (node (node (lf 1335431) (lf 3350935) (lf 1062977065811017832) (lf 1335431)) (node (lf 88859811120685952352403462) (lf 1008900880973979692) (lf 972878680487821360) (lf 88859811120685952352403462)) (node (lf 106115624304824) (lf 9371765731446508404766) (lf 106115624304824) (lf 106115624304824)) (node (lf 6510288977) (lf 698136016694919176) (lf 6510288977) (lf 6510288977))) (node (node (lf 11476787339) (lf 3359035) (lf 6789140486433576091660) (lf 11476787339)) (node (lf 34637904994343) (lf 1144021519950659638) (lf 8560262142076933308496) (lf 34637904994343)) (node (lf 59928820162629) (lf 1144026466813460556) (lf 59928820162629) (lf 59928820162629)) (node (lf 16040927463) (lf 85221681004558) (lf 16040927463) (lf 16040927463))) (node (node (lf 5704491029) (lf 3482023) (lf 9002686729286012026900) (lf 5704491029)) (node (lf 6936804533563976614036) (lf 1144031964036055126) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 64327135043605) (lf 8265006131814288850990) (lf 64327135043605) (lf 64327135043605)) (node (lf 7449944113) (lf 1071941933532561430) (lf 7449944113) (lf 7449944113))) (node (node (lf 85837127663780156267462668) (lf 819744752982736926) (lf 7969930271034297679894) (lf 85837127663780156267462668)) (node (lf 1564861) (lf 9297978754052024352796) (lf 1564861) (lf 1564861)) (node (lf 761939) (lf 7896161326730020814902) (lf 761939) (lf 761939)) (node (lf 140204310323383) (lf 1130522266074546232) (lf 140204310323383) (lf 140204310323383)))) (node (node (node (lf 2483200005) (lf 3244303) (lf 1130537662861443182) (lf 2483200005)) (node (lf 92919941079177) (lf 963865988708352046) (lf 1071965570347876400) (lf 92919941079177)) (node (lf 14295801989) (lf 7896161313535881281566) (lf 14295801989) (lf 14295801989)) (node (lf 106994141370981130044981282) (lf 1130512367248523272) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 10537246853) (lf 3342661) (lf 8560226075896518934540) (lf 10537246853)) (node (lf 131404458745999) (lf 1135012667535679552) (lf 9076897092324469669996) (lf 131404458745999)) (node (lf 121509793800333) (lf 8264925065921484406828) (lf 121509793800333) (lf 121509793800333)) (node (lf 15638241449) (lf 738675560972320788) (lf 15638241449) (lf 15638241449))) (node (node (lf 1237015) (lf 3359103) (lf 7969822183543728963604) (lf 1237015)) (node (lf 93696104703966975552176150) (lf 6715326497336932417564) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 134704470204565) (lf 9371954891426951331886) (lf 134704470204565) (lf 134704470204565)) (node (lf 16443662547) (lf 137999849750566) (lf 16443662547) (lf 16443662547))) (node (node (lf 12819095703) (lf 1008913529518686238) (lf 7305658340891777351716) (lf 12819095703)) (node (lf 1548349) (lf 1134992876326469660) (lf 1548349) (lf 1548349)) (node (lf 2056403) (lf 963875879145553984) (lf 2056403) (lf 2056403)) (node (lf 135256306548920) (lf 972885282054144068) (lf 135256306548920) (lf 135256306548920)))) (node (node (node (lf 1543577607) (lf 3490079) (lf 7674593206973476683784) (lf 1543577607)) (node (lf 3020251147) (lf 954862087988478004) (lf 1099009158747635760) (lf 3020251147)) (node (lf 15637995717) (lf 810743601713020974) (lf 15637995717) (lf 15637995717)) (node (lf 1876069) (lf 1130481581190922252) (lf 1876069) (lf 1876069))) (node (node (lf 9961593105864873598986) (lf 3178833) (lf 7674584203072756809742) (lf 9961593105864873598986)) (node (lf 12148170899) (lf 1135019264605519939) (lf 12148170899) (lf 12148170899)) (node (lf 100948774286038799349235726) (lf 7896071249239915102252) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 139104127639757) (lf 972858891627593748) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 819742003734659206) (lf 810737553593761820) (lf 8781623037976501747732) (lf 819742003734659206)) (node (lf 7010591510958326464662) (lf 1134999475544096796) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 103367511432038389123694614) (lf 9371810779537410097204) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 139104664576181) (lf 1130537658029604902) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 303139) (lf 107214598897718) (lf 8560172045895129923620) (lf 303139)) (node (lf 12685058205) (lf 1008898686111711262) (lf 12685058205) (lf 12685058205)) (node (lf 15101305045) (lf 7896161338824648720460) (lf 15101305045) (lf 15101305045)) (node (lf 114852565098911132447113276) (lf 1044943975603830854) (lf 114852565098911132447113276) (lf 114852565098911132447113276)))) (node (node (node (lf 13355901063) (lf 3359023) (lf 8707800026287440527368) (lf 13355901063)) (node (lf 90673421184014633310388236) (lf 918834390481076278) (lf 7674737355146901635140) (lf 90673421184014633310388236)) (node (lf 15638143113) (lf 1135006073419169844) (lf 15638143113) (lf 15638143113)) (node (lf 15906676933) (lf 1130517865075179532) (lf 15906676933) (lf 15906676933))) (node (node (lf 14026907785) (lf 3391835) (lf 8781532962685419290638) (lf 14026907785)) (node (lf 93091568025198314593337364) (lf 963886874261880899) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 16309199059) (lf 7084360467899201519662) (lf 16309199059) (lf 16309199059)) (node (lf 8523735087) (lf 828744803063103510) (lf 8523735087) (lf 8523735087))) (node (node (lf 1261038683465875464) (lf 1008895937198424092) (lf 936831191234248726) (lf 1261038683465875464)) (node (lf 12416639145) (lf 9371729701549977747484) (lf 12416639145) (lf 12416639145)) (node (lf 53332287348821) (lf 9371954894725486215220) (lf 53332287348821) (lf 53332287348821)) (node (lf 13798732086116386390070) (lf 138004279394352) (lf 13798732086116386390070) (lf 13798732086116386390070))) (node (node (lf 99517145063557) (lf 139649252352126) (lf 882796790993518630) (lf 99517145063557)) (node (lf 8523341855) (lf 9371729702649489375262) (lf 8523341855) (lf 8523341855)) (node (lf 6376054863) (lf 9298122900026426048596) (lf 6376054863) (lf 6376054863)) (node (lf 8523849825) (lf 1071971070926241872) (lf 8523849825) (lf 8523849825)))))) (node (node (node (node (node (lf 548869) (lf 1024097) (lf 1130538760359821392) (lf 548869)) (node (lf 125905692565637) (lf 878300894926897196) (lf 7305793449980110340134) (lf 125905692565637)) (node (lf 12819292335) (lf 7822230222052832739358) (lf 12819292335) (lf 12819292335)) (node (lf 8523603999) (lf 9298167937122211463254) (lf 8523603999) (lf 8523603999))) (node (node (lf 11342520455) (lf 3244337) (lf 9076861008551869251592) (lf 11342520455)) (node (lf 103915460010125) (lf 954863182198366262) (lf 8781587035567761784900) (lf 103915460010125)) (node (lf 1044953874766020744) (lf 1008906383364194358) (lf 1044953874766020744) (lf 1044953874766020744)) (node (lf 1892455) (lf 1130533258238197772) (lf 1892455) (lf 1892455))) (node (node (lf 1543675923) (lf 3375457) (lf 8781587005880947834894) (lf 1543675923)) (node (lf 99517816152213) (lf 1135023665269669972) (lf 99517816152213) (lf 99517816152213)) (node (lf 8929188018558074372242) (lf 9297969756748374245422) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 1144045712696983726) (lf 1130512368188047382) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 253979) (lf 1135014318951071772) (lf 1107967979624464406) (lf 253979)) (node (lf 864792845495992488) (lf 7822230220953321111580) (lf 864792845495992488) (lf 864792845495992488)) (node (lf 123709622509781) (lf 7896071254737473241142) (lf 123709622509781) (lf 123709622509781)) (node (lf 16577880279) (lf 134150821412912) (lf 16577880279) (lf 16577880279)))) (node (node (node (lf 1335443) (lf 3383707) (lf 1130537662458789992) (lf 1335443)) (node (lf 127005875314855) (lf 1144021519279570988) (lf 1107986671322202160) (lf 127005875314855)) (node (lf 1614019) (lf 8265006123018195828766) (lf 1614019) (lf 1614019)) (node (lf 15101305041) (lf 1130485978969063432) (lf 15101305041) (lf 15101305041))) (node (node (lf 24740957888517) (lf 3350935) (lf 9002749775282748817420) (lf 24740957888517)) (node (lf 61026049810471) (lf 954868685058244672) (lf 8781695128555888640080) (lf 61026049810471)) (node (lf 100344237589254090412032012) (lf 963886879764824148) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 16040911047) (lf 891797947900542990) (lf 16040911047) (lf 16040911047))) (node (node (lf 117110136283283) (lf 3252619) (lf 9076536755975767752724) (lf 117110136283283)) (node (lf 9002857885867424645268) (lf 1135030264486920288) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 102762974726246480931749908) (lf 9371864819434403758126) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 7315726417) (lf 828752501791981604) (lf 7315726417) (lf 7315726417))) (node (node (lf 14832345229) (lf 918823944785068062) (lf 8707836062781040951318) (lf 14832345229)) (node (lf 1564851) (lf 7896071240443822080028) (lf 1564851) (lf 1564851)) (node (lf 104576584825608356753915930) (lf 9371909859828724056118) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 16577896665) (lf 1071957876786708536) (lf 16577896665) (lf 16577896665)))) (node (node (node (lf 11074084997) (lf 3490073) (lf 5534689829625983565832) (lf 11074084997)) (node (lf 101716168319113) (lf 1135014320159031342) (lf 1071971067906097200) (lf 101716168319113)) (node (lf 47834057990151) (lf 9298122870339612098590) (lf 47834057990151) (lf 47834057990151)) (node (lf 1876131) (lf 1044920334828765192) (lf 1876131) (lf 1876131))) (node (node (lf 13758734477) (lf 3293511) (lf 6051198666989325418510) (lf 13758734477)) (node (lf 1071961176664227982) (lf 112161125417036) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 8707854109071898132620) (lf 7822230229749414133804) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 15906726059) (lf 828747553519894548) (lf 15906726059) (lf 15906726059))) (node (node (lf 5838725143) (lf 3539327) (lf 7305793440084505690132) (lf 5838725143)) (node (lf 105015777091751) (lf 7895918118056491204636) (lf 105015777091751) (lf 105015777091751)) (node (lf 9003002017000365523092) (lf 7822239241346715402292) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 2007157) (lf 1130512369261789222) (lf 2007157) (lf 2007157))) (node (node (lf 1302685) (lf 1144001175226966046) (lf 882795691481890852) (lf 1302685)) (node (lf 4094074925) (lf 8265105201110486532124) (lf 4094074925) (lf 4094074925)) (node (lf 1810525) (lf 8265096213702441074752) (lf 1810525) (lf 1810525)) (node (lf 1024123) (lf 1130533261996294212) (lf 1024123) (lf 1024123)))) (node (node (node (lf 4764852231) (lf 3260709) (lf 1044909887320358920) (lf 4764852231)) (node (lf 15772016811) (lf 1008905279020490804) (lf 7969930289725995352120) (lf 15772016811)) (node (lf 15638143175) (lf 954858789789138990) (lf 15638143175) (lf 15638143175)) (node (lf 7852630117) (lf 1130485979237498892) (lf 7852630117) (lf 7852630117))) (node (node (lf 11745222791) (lf 3473749) (lf 9076536752677232869390) (lf 11745222791)) (node (lf 8929043885775664726162) (lf 116561319460942) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 5436465229) (lf 9371864818334892130348) (lf 5436465229) (lf 5436465229)) (node (lf 130307497500845) (lf 1130533258775068692) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 7896026205551422750854) (lf 864780749122306076) (lf 738672805482364950) (lf 7896026205551422750854)) (node (lf 9076653868811560468630) (lf 7084324429206577840156) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 118211661586583) (lf 963869282075787316) (lf 118211661586583) (lf 118211661586583)) (node (lf 16443547829) (lf 107762541953072) (lf 16443547829) (lf 16443547829))) (node (node (lf 1400995) (lf 112163273637964) (lf 8560226089090658467876) (lf 1400995)) (node (lf 9298023808193998979228) (lf 7822194193255813709854) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 16980353237) (lf 9371909871923351961676) (lf 16980353237) (lf 16980353237)) (node (lf 9335178535360133824700) (lf 1130534361642156102) (lf 9335178535360133824700) (lf 9335178535360133824700))))) (node (node (node (node (lf 1106053) (lf 3162371) (lf 1062968267570511960) (lf 1106053)) (node (lf 8412526037914533249156) (lf 918828892922937388) (lf 8560226090190170095654) (lf 8412526037914533249156)) (node (lf 17114325167) (lf 9371756724247253647390) (lf 17114325167) (lf 17114325167)) (node (lf 17114587351) (lf 137998641618964) (lf 17114587351) (lf 17114587351))) (node (node (lf 11342520453) (lf 3424565) (lf 666609713886167052) (lf 11342520453)) (node (lf 1062952877763674276) (lf 1008906378532118582) (lf 8560226107782356140102) (lf 1062952877763674276)) (node (lf 15772262603) (lf 963875884648546368) (lf 15772262603) (lf 15772262603)) (node (lf 7047274535) (lf 1130537656284774412) (lf 7047274535) (lf 7047274535))) (node (node (lf 12013723795) (lf 3162467) (lf 6124994653782087483412) (lf 12013723795)) (node (lf 101716973625493) (lf 1144030862041055299) (lf 101716973625493) (lf 101716973625493)) (node (lf 48933972369429) (lf 8264961095818015064110) (lf 48933972369429) (lf 48933972369429)) (node (lf 1144045712696983726) (lf 972859991139221526) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 1269899) (lf 92369916772382) (lf 8707691947592964833302) (lf 1269899)) (node (lf 516147) (lf 9371756723147742019612) (lf 516147) (lf 516147)) (node (lf 15101272279) (lf 7896125297933001785398) (lf 15101272279) (lf 15101272279)) (node (lf 17114783927) (lf 882806692436803640) (lf 17114783927) (lf 17114783927)))) (node (node (node (lf 872488965) (lf 3293449) (lf 1130534364192292972) (lf 872488965)) (node (lf 127005338427527) (lf 864786796906020910) (lf 1044942872669356080) (lf 127005338427527)) (node (lf 1613893) (lf 7896125284738862252062) (lf 1613893) (lf 1613893)) (node (lf 942181) (lf 85221278351368) (lf 942181) (lf 942181))) (node (node (lf 9887797121270128132100) (lf 3522881) (lf 1044912086343614476) (lf 9887797121270128132100)) (node (lf 91277957943850287122169894) (lf 963875879145463872) (lf 9076861048134287851600) (lf 91277957943850287122169894)) (node (lf 130305886871749) (lf 1135024765116842070) (lf 130305886871749) (lf 130305886871749)) (node (lf 15503777959) (lf 1130531059349127182) (lf 15503777959) (lf 15503777959))) (node (node (lf 117110136283269) (lf 3449251) (lf 882786895388868628) (lf 117110136283269)) (node (lf 65424767508503) (lf 1144052854756982908) (lf 65424767508503) (lf 65424767508503)) (node (lf 134704470319253) (lf 1135002771931119662) (lf 134704470319253) (lf 134704470319253)) (node (lf 7315529777) (lf 1130517866685792292) (lf 7315529777) (lf 7315529777))) (node (node (lf 34636696838159) (lf 954849988058832926) (lf 9003056025554968707094) (lf 34636696838159)) (node (lf 1466539) (lf 7822338307344378200092) (lf 1466539) (lf 1466539)) (node (lf 2056413) (lf 918839882334961728) (lf 2056413) (lf 2056413)) (node (lf 16577667257) (lf 1107986673805738040) (lf 16577667257) (lf 16577667257)))) (node (node (node (lf 13221601413) (lf 3473693) (lf 7969660047360073564168) (lf 13221601413)) (node (lf 828755251310133384) (lf 864790095440904244) (lf 1108004263508508720) (lf 828755251310133384)) (node (lf 98531217821735768159698950) (lf 9372080983420424912926) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1892515) (lf 1071941932593037320) (lf 1892515) (lf 1892515))) (node (node (lf 7527046286980775231620) (lf 3440973) (lf 6051207674188580175886) (lf 7527046286980775231620)) (node (lf 4362477613) (lf 954875276826345539) (lf 4362477613) (lf 4362477613)) (node (lf 61028331806791) (lf 9371756731943835041836) (lf 61028331806791) (lf 61028331806791)) (node (lf 1941613) (lf 1130511268542185492) (lf 1941613) (lf 1941613))) (node (node (lf 47832447049751) (lf 878288799225069596) (lf 8560226080294565445652) (lf 47832447049751)) (node (lf 135802102669463) (lf 783718704608559132) (lf 135802102669463) (lf 135802102669463)) (node (lf 48934106488855) (lf 9371765743541136310324) (lf 48934106488855) (lf 48934106488855)) (node (lf 13724936101522781798484) (lf 1130522264866586662) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 1843359) (lf 95668786282531) (lf 1044925280483147812) (lf 1843359)) (node (lf 8389107757) (lf 9371954881531346681884) (lf 8389107757) (lf 8389107757)) (node (lf 6510321693) (lf 9298122889031309770816) (lf 6510321693) (lf 6510321693)) (node (lf 2072827) (lf 1130537660042870852) (lf 2072827) (lf 2072827)))) (node (node (node (lf 10134560903) (lf 3211559) (lf 8560117987306438590472) (lf 10134560903)) (node (lf 26941055131685) (lf 1135014320561684532) (lf 9002947957855609290808) (lf 26941055131685)) (node (lf 14027366537) (lf 1144009974139043886) (lf 14027366537) (lf 14027366537)) (node (lf 7852564517) (lf 85221546786828) (lf 7852564517) (lf 7852564517))) (node (node (lf 783713206178758790) (lf 3424599) (lf 936826793187737614) (lf 783713206178758790)) (node (lf 31339638464533) (lf 123151745400899) (lf 31339638464533) (lf 31339638464533)) (node (lf 15101206733) (lf 9371900847131911159852) (lf 15101206733) (lf 15101206733)) (node (lf 1067481769849749676) (lf 1130538756333289492) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 3825393673) (lf 85767142006812) (lf 7674584207470803320854) (lf 3825393673)) (node (lf 4362543159) (lf 9297933718055750565916) (lf 4362543159) (lf 4362543159)) (node (lf 9076798002144061571270) (lf 8265096207105371308084) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 139104664330421) (lf 114359611818032) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 10773132750418740527108) (lf 117659019796566) (lf 9076734923155465437220) (lf 10773132750418740527108)) (node (lf 4362592287) (lf 9371720695450234617886) (lf 4362592287) (lf 4362592287)) (node (lf 16980353181) (lf 1008922871206674510) (lf 16980353181) (lf 16980353181)) (node (lf 140204310388959) (lf 972891879123910736) (lf 140204310388959) (lf 140204310388959))))) (node (node (node (node (lf 1597573) (lf 3293443) (lf 1098997066737025112) (lf 1597573)) (node (lf 10847144912193109418018) (lf 954857689941966892) (lf 9076861025044543668262) (lf 10847144912193109418018)) (node (lf 11806208975238779568176) (lf 7822239229252087496734) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 1843297) (lf 130852286586990) (lf 1843297) (lf 1843297))) (node (node (lf 9597722763) (lf 3408183) (lf 7674521151578461880332) (lf 9597722763)) (node (lf 1433647) (lf 1135014320695902262) (lf 9076734941847163109446) (lf 1433647)) (node (lf 1679437) (lf 954875282463555660) (lf 1679437) (lf 1679437)) (node (lf 7986798663) (lf 738675560569667598) (lf 7986798663) (lf 7986798663))) (node (node (lf 1946329107) (lf 3211625) (lf 7305586274501646270484) (lf 1946329107)) (node (lf 134702859460773) (lf 1135024764781297750) (lf 134702859460773) (lf 134702859460773)) (node (lf 48933972254741) (lf 864786791201767470) (lf 48933972254741) (lf 48933972254741)) (node (lf 7449976881) (lf 1130531059885998102) (lf 7449976881) (lf 7449976881))) (node (node (lf 10478164980977407000588) (lf 783715955963707422) (lf 8781532967083465801750) (lf 10478164980977407000588)) (node (lf 417835) (lf 7822239228152575868956) (lf 417835) (lf 417835)) (node (lf 1777877) (lf 1008906378532208694) (lf 1777877) (lf 1777877)) (node (lf 140204310421719) (lf 936849887965347896) (lf 140204310421719) (lf 140204310421719)))) (node (node (node (lf 1409392645) (lf 3244301) (lf 1108015261108060268) (lf 1409392645)) (node (lf 8486322021408760414342) (lf 95668451000366) (lf 972886377069330480) (lf 8486322021408760414342)) (node (lf 14295867589) (lf 1008893184392675358) (lf 14295867589) (lf 14295867589)) (node (lf 843843) (lf 882790748243132424) (lf 843843) (lf 843843))) (node (node (lf 95118293049483) (lf 3227973) (lf 8781532961585907662860) (lf 95118293049483)) (node (lf 105015105872015) (lf 1008911876090257472) (lf 8781713156148537688168) (lf 105015105872015)) (node (lf 114912724033677) (lf 1144052855092527228) (lf 114912724033677) (lf 114912724033677)) (node (lf 1908967) (lf 698140415546802196) (lf 1908967) (lf 1908967))) (node (node (lf 954862087049461892) (lf 3416479) (lf 1062930883168043028) (lf 954862087049461892)) (node (lf 93694038668630720082395158) (lf 6346391615862070296604) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 134705007206597) (lf 8265105211006091182126) (lf 134705007206597) (lf 134705007206597)) (node (lf 663601) (lf 1071946881670430756) (lf 663601) (lf 663601))) (node (node (lf 10551960982613777399822) (lf 963877533244899358) (lf 9076870023447705403414) (lf 10551960982613777399822)) (node (lf 2056363) (lf 9371864809538799108124) (lf 2056363) (lf 2056363)) (node (lf 2056415) (lf 9298077853035035983936) (lf 2056415) (lf 2056415)) (node (lf 15638143161) (lf 1130512371275055172) (lf 15638143161) (lf 15638143161)))) (node (node (node (lf 7231862348606289805445) (lf 3408159) (lf 7969669054559328321544) (lf 7231862348606289805445)) (node (lf 1044936279962452104) (lf 98966985883700) (lf 1071986461069115440) (lf 1044936279962452104)) (node (lf 1035945575395639430) (lf 963864889532268588) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1990851) (lf 1107970729612066824) (lf 1990851) (lf 1990851))) (node (node (lf 9961448981879698046982) (lf 3408207) (lf 6789140487533087719438) (lf 9961448981879698046982)) (node (lf 3691405331) (lf 1008918473160097859) (lf 3691405331) (lf 3691405331)) (node (lf 52232104501263) (lf 7527136367765052981292) (lf 52232104501263) (lf 52232104501263)) (node (lf 8389500973) (lf 936830094608564244) (lf 8389500973) (lf 8389500973))) (node (node (lf 118208171532423) (lf 878296495806578716) (lf 9076734914359372414996) (lf 118208171532423)) (node (lf 105015642742935) (lf 918826693429919772) (lf 105015642742935) (lf 105015642742935)) (node (lf 103367511432038939215151174) (lf 7896071253637961613364) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 16443662549) (lf 1130533259983028262) (lf 16443662549) (lf 16443662549))) (node (node (lf 15101075613) (lf 107214464679988) (lf 7674674287159932289060) (lf 15101075613)) (node (lf 12953559197) (lf 810740302507048990) (lf 12953559197) (lf 12953559197)) (node (lf 8389369933) (lf 9372081002112122585152) (lf 8389369933) (lf 8389369933)) (node (lf 2072701) (lf 1130517868967493702) (lf 2072701) (lf 2072701)))) (node (node (node (lf 11208351879) (lf 3375405) (lf 8707754990291166740488) (lf 11208351879)) (node (lf 59926672416781) (lf 864791194952532022) (lf 8781695115361749106744) (lf 59926672416781)) (node (lf 15638143185) (lf 954862088324022324) (lf 15638143185) (lf 15638143185)) (node (lf 15638241477) (lf 882790748511567884) (lf 15638241477) (lf 15638241477))) (node (node (lf 14026924169) (lf 3211609) (lf 7305793436785970806798) (lf 14026924169)) (node (lf 64324987297813) (lf 139646433083459) (lf 64324987297813) (lf 64324987297813)) (node (lf 1728595) (lf 9298167914032467279916) (lf 1728595) (lf 1728595)) (node (lf 1957999) (lf 85222217875478) (lf 1957999) (lf 1957999))) (node (node (lf 5972860937) (lf 954870333855924252) (lf 828744798566744086) (lf 5972860937)) (node (lf 12416639157) (lf 7822203199355556839452) (lf 12416639157) (lf 12416639157)) (node (lf 9076798002144061472918) (lf 9298122882434240004148) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 69826975260727) (lf 138003205521456) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 99517413531813) (lf 123158389915744) (lf 9076843009546522525732) (lf 99517413531813)) (node (lf 8523341879) (lf 783713201815928862) (lf 8523341879) (lf 8523341879)) (node (lf 6510338127) (lf 1135030259721961550) (lf 6510338127) (lf 6510338127)) (node (lf 1148555359906676926) (lf 1062963871671484496) (lf 1148555359906676926) (lf 1148555359906676926))))) (node (node (node (node (lf 1597575) (lf 3449251) (lf 1130533264412213352) (lf 1597575)) (node (lf 100617059377319) (lf 1008913530458210348) (lf 1044936275599491120) (lf 100617059377319)) (node (lf 565315) (lf 7527136360068471586846) (lf 565315) (lf 565315)) (node (lf 12986944728738600517712) (lf 1130481580922486792) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 13624270987) (lf 3391803) (lf 7231862344203410636812) (lf 13624270987)) (node (lf 26941189316623) (lf 918839882200670272) (lf 8707836094666878156880) (lf 26941189316623)) (node (lf 44535388872717) (lf 117659019165774) (lf 44535388872717) (lf 44535388872717)) (node (lf 16577798375) (lf 137998239137806) (lf 16577798375) (lf 16577798375))) (node (node (lf 5704687637) (lf 3195253) (lf 6125057704176870785044) (lf 5704687637)) (node (lf 9002857885867424759972) (lf 1144031961552699459) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 102762974726248130400632900) (lf 9298023799943902789678) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 909393) (lf 1130534358420930582) (lf 909393) (lf 909393))) (node (node (lf 10537312397) (lf 878301993499017246) (lf 8560226081394077073430) (lf 10537312397)) (node (lf 1548467) (lf 9371765730346996776988) (lf 1548467) (lf 1548467)) (node (lf 761931) (lf 8265096208204882935862) (lf 761931) (lf 761931)) (node (lf 140204310192311) (lf 1044936279022436408) (lf 140204310192311) (lf 140204310192311)))) (node (node (node (lf 4630683653) (lf 3277079) (lf 1108016360619688046) (lf 4630683653)) (node (lf 128104447402149) (lf 1008901984982138926) (lf 1107994367903711280) (lf 128104447402149)) (node (lf 117111747289221) (lf 8265096195010743402526) (lf 117111747289221) (lf 117111747289221)) (node (lf 1892581) (lf 936833943771676680) (lf 1892581) (lf 1892581))) (node (node (lf 11610988677) (lf 3162439) (lf 8781587004781436207116) (lf 11610988677)) (node (lf 855780147877691534) (lf 1135014321366990912) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 130305886822541) (lf 6715425585324827770924) (lf 130305886822541) (lf 130305886822541)) (node (lf 1908905) (lf 747682760227078164) (lf 1908905) (lf 1908905))) (node (node (lf 2080563219) (lf 3383707) (lf 8707691946493453205524) (lf 2080563219)) (node (lf 93696104730989123407757334) (lf 7084261378811794538524) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 9003002018649834406084) (lf 9372080992216517935150) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 16443662515) (lf 828753601303609382) (lf 16443662515) (lf 16443662515))) (node (node (lf 14966579351) (lf 1134996726899245086) (lf 7674593222366639472676) (lf 14966579351)) (node (lf 4362575925) (lf 7896161312436369653788) (lf 4362575925) (lf 4362575925)) (node (lf 1728667) (lf 1008911876090347584) (lf 1728667) (lf 1728667)) (node (lf 1108019664322756792) (lf 1130522266879852612) (lf 1108019664322756792) (lf 1108019664322756792)))) (node (node (node (lf 2617319431) (lf 3522847) (lf 828737101985349640) (lf 2617319431)) (node (lf 11745468587) (lf 954870335466537012) (lf 7305793459875714990136) (lf 11745468587)) (node (lf 13356277897) (lf 819750800967778350) (lf 13356277897) (lf 13356277897)) (node (lf 7315726437) (lf 698139315498287116) (lf 7315726437) (lf 7315726437))) (node (node (lf 9961593105864873598982) (lf 3244369) (lf 7969732108252646506510) (lf 9961593105864873598982)) (node (lf 16308936883) (lf 1144026466477916236) (lf 16308936883) (lf 16308936883)) (node (lf 100949364644900102929465358) (lf 8265006130714777223212) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 139104127639725) (lf 1130522263658627092) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 963857191810515078) (lf 810733699330375708) (lf 8707908119275567382548) (lf 963857191810515078)) (node (lf 9076653869361651925158) (lf 1144006674798854172) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 135804250415303) (lf 7822338320538517733428) (lf 135804250415303) (lf 135804250415303)) (node (lf 16980549861) (lf 1107976778201088038) (lf 16980549861) (lf 16980549861))) (node (node (lf 319523) (lf 105564391891008) (lf 9076680879959936892964) (lf 319523)) (node (lf 16980091061) (lf 1134999475678314526) (lf 16980091061) (lf 16980091061)) (node (lf 15101305037) (lf 8265096220299510841420) (lf 15101305037) (lf 15101305037)) (node (lf 1139548161054703836) (lf 1130531063107223622) (lf 1139548161054703836) (lf 1139548161054703836)))) (node (node (node (lf 13356032135) (lf 3408175) (lf 8781587002582412951560) (lf 13356032135)) (node (lf 90673421238059478307651596) (lf 100066497511478) (lf 7969885260326791331908) (lf 90673421238059478307651596)) (node (lf 1044953874766020804) (lf 1144013272673927220) (lf 1044953874766020804) (lf 1044953874766020804)) (node (lf 15906676901) (lf 972862741059141644) (lf 15906676901) (lf 15906676901))) (node (node (lf 1712269) (lf 3440987) (lf 9076680867865308987406) (lf 1712269)) (node (lf 93091568007182266614972436) (lf 963886881576763476) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 14295916691) (lf 810743595673223214) (lf 14295916691) (lf 14295916691)) (node (lf 7449731119) (lf 1130504671606538262) (lf 7449731119) (lf 7449731119))) (node (node (lf 1261056275651919880) (lf 1008892084880957468) (lf 972859988790083606) (lf 1261056275651919880)) (node (lf 106115288703145) (lf 6715425576528734748700) (lf 106115288703145) (lf 106115288703145)) (node (lf 5973401685) (lf 9372080995515052818484) (lf 5973401685) (lf 5973401685)) (node (lf 13798732086116386258998) (lf 129752774836272) (lf 13798732086116386258998) (lf 13798732086116386258998))) (node (node (lf 125906229469349) (lf 139651064332414) (lf 936839987327270950) (lf 125906229469349)) (node (lf 12953575607) (lf 6715425577628246376478) (lf 12953575607) (lf 12953575607)) (node (lf 8523604055) (lf 9371909876321398472788) (lf 8523604055) (lf 8523604055)) (node (lf 8523849793) (lf 1130534362313244752) (lf 8523849793) (lf 8523849793)))))))
set_option maxRecDepth 524288 in
private def p37703 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x20ac418882f0d2e1ce449988a7120a247c464892d11124f94226916f0a9650943be832904720a5c8e5841505a209b439091eb0d860ae438286ed0fea1f5c309875102ce0bcca0554258fd21fac99291eaa84710541685421a81a4792a0fc085006a5062a0ec56b0b89506e4258856a83311748ec538fa71e22d23c1c4670eff05ec8f246358f0618d43bf5417806a4fc2a07d40f23d150560ef869b0435504e3519356a82324dc484861ea81f1cb48e5540d806a11c48ec540b8212448a9f3c29f043114b614b80ee837f478434d81df23ca01848f793fd118e22fc482893110e620a410d808506520cd40bb802d006a4f9c8b7912323b2067c084931926e6058c0df852d0add502646393f70431501e9ab940582e245baa01d1e5280305ec8eb53ff833e012c9b953fd88421a5c2a6844ca7f714cc09953f9a60a23029fbc90510e54fd62da84c08cbf197c35a40078d4a1e8c328870e800b1ad49d093831229000603d91bf00fa478434d807521ba000c0008005000e0a7c9ef8219035a21d445388c9089a152c2a68161069e47ba9f9c2a104314fc620f866d27df145421a457783421bd22bac5750b6615da9f6c4fb0ae54fae39d86810cb54fa628b8434907f0cd441f53e7806600bc85053e58d2e155422653e3837e4f0a1b2c905105d0d8e1b183a706c94de60ee9378907f077c41f53e1852e1c2a9efc1df053e08649eec0d727b721c441ec92710794f66009800f02b94f5e007815e907f1a3c034821a864f246c41f4323864e0e7c191530380fe4c0a492c63d0ef624444998924a7ab4f544058805196d4f5665987ff196905962d785a908161fd20b0c165003605829e9c78f26a51bd608481308de31bd432086f090f7247443d53d18d1a1ad29e7c25b05614f363428210a79714b42e253c98d861c1a9e3c409081a08e29e2c40706b94f0e084815ea78349a4936871124d54efe33e92f083e3077401c827903e14ef60848136a777042404b802aa7734914923871124854ede0f293b58d5a08e24a3c4270bba177c22048a5928e0e6c45888a492870cec4a18899925e22629d9c4fd0e894ec60988542a75f2304499891ea75b0c1409853ab83ce0984015538b80c24e2a9d4c32d04354e9e14b8708a74b007432d53a38d364e86210844aa73f1084036844c90cf219c490c91b12414e7616d83baa7370e8c1da828ca733014c099539783ca1aa432d53958e1a20a29c9c2410d5201c411a5391810a218e431938f926620aa443c927110d4e36386891491bb4e0c46e538b8842112c9c4c085117e24c441449399272239649788e48e83196c3e987410b894e1e20f8432a70b21849c1c931117d4e062d885c309854dfe0ee81f0a6fb0afc384473d8fa61cf29bdc41f0cc610ca39ec73d0b894de61778665007a07ca9bbc6630d694dd63b787e2a6e7042409947f78c2610443fb53718bca10dc261536f8fa2183c3cf87f4a6db061c1fa814503694dae0c383f901aa06da9b4c7d10f0a1fd23b5c76b0eb6196a9b3c7d1080a1fda9b2c55b26c7207c42c5361a6c237543fd8dd2a6c3200c4048e0a8fcb17ac3f2535f8f9e1f8c3f2873b0cf6196a09ac135002604ea9aec1e3008e1a0c1888247041d2056006881510254d6e364849488af01f422b53598fa21e143fa85b30e892116497884488af10a42b686ab08ad4d5e0f2834b048608da9aac66503e14d4e20587f28a5714ac29b85c4a6a31a8c11b53358016000499a534f85c60eea9a6c7690f7d4d2e16d835ea693014c09b5347926224529a2c10902c51fe63e887f8a687109c0f180550055248e33e84bb0881206640c8922a6833ad475985c4a67f4cec48b533d920a22ea99dc93310c54ce608583baa66f0424435c051063604da40ec81d10d502860c780a0a66b198c35a92f3086923e648d88f8a6671a9c35782c0a66317ec3028ceaa65f00840b353178802107242ad31710a94cb626e932b9042216a994c67f0ddd4c9e3e887f6a64b1b0c3825323900e30a2990c7d104721aa435687f8a63f1ab411b531d83ca08e298dc10f02b94c66084815ca62f24fc483531584be0b12989c5e50a814c462148456a61f10a43578456a61b07943578238a617177c27784c291ab22dc41bc927106d224e49f88d4904b2094449530987be4c1e3e787e4a60b24cc45a53038d5e08da980c90711d724fc47548d990962422410c82111b121e649b8878903f207c47752ff9176241443452fd8bd6132297dc6bf091123de45a893311ed4be6447892f10994bde1c286bf0f811fce3e887f2a5eb002c000866308661ad4979c8b51266245a978c6c30dd94bbe447892f12714bb63528704a5d7097c16052e984be1b9c0fd828e8a5f14bc2e252e78c96194438252e58c7e190438252e383ce07a41dd52e184be0a4a487c3eb121d4b7e455884b926e212a96ec1f707b60a3296dc2fd1156223649b888ca5b310ac21685c4a5af13e42ad52d58dae09fa969c2db25a3097c1ed83baa59f06142ed8198a59b04540c052cb89ee1712413c82711d6156a487c2d506751c36498886c8e171c2c324870c915f20944574885904a2212408c811121e18f2440c91d110121f649f887ca593042401552c789f6150a49ac93712694b1645492c3927e215242ec90d10b924f649f893ca5830e7c1af52bf87b60a3a411c82310a1) (ReplayFast.packedGroup 6 0x24042d348a391f6169a450c8fd0b4d0e6e451839a913f22841cd480f913e0e6a006c80f0019205e40b800c9037206c00654158d3601b426893a09027019c409541380da50529e3c1e5278d4f360f193cca7671f4c9d941f18cd607c29d1c06d27454d6e215935a8fcb1f3c3f2536b8c0a4daa491c4271245044e0c681128e8b1f4c3a2426b83ce09aa3f8c7d10fe11fd63e887f4846b079411a423383ca08ca24ac42b092906ae0c481aa8423078c108420f83c6083a105c1e3041508360f1820c846307941184441884e1102366c7d50d991f8e3e787e28fc31f3c3f047df8f9e1f7a173c1e905cd141e21685068413078c10441c5831607123f3c7cf0fcd4c7e03d931ea82301eca09536f88164dba3fbc7d10fed4c3603f930c8aef0ebc1d4835e8a7713ec2b74319863215da0d1c1a30a764dcaa06c2e90de9502641c88b2852b09048f4421b8d1e077ca04821a85230a441d08294a797024c06d5393807e4f2a9a3c6c30dd5247e9fc93a0917f06f40ae451b8d1a146c9a393d090db077c346842127a22454498886d117e247c10d52d3880e4b4a428c851073624344514237848201c40f293930d520ad415c82368a27042428948b580e209048eb4875914e21d228dc1df084221b445f821b089a0ca42a581628a270d6c0b143438922131a11bc23706860eea225c6a50d86196a21ac03f26ee4bcc9e54433807e108443788751266229c45a88c9086610d4226844b0a36144c2fe848d11df169c477855aa8134e3435a531f83ca0d6c98f41a5834a033a9f4c1e5069a1ab4119413b861a068409d51d783ca475a471c93711c54f2e20f866327d14b7e96f8416a6071084981473d8e7a17140888506a39714e49e540018002472aa02c41f08694fce0ef821aa7cf077c40982ab28114ed603d81e506b64ed29d4c19f026147a60f291e8a6a3177431553038a9e11328f7c1df27e547b62d388ef91de24bc47f51e986964c0a8f3c68f2141479603c9310a3c3504447151d98cc24f428ebc6ad284d00063998000a37f00c4042516f806a437648c882f920a20bc042505b80fe4c3a495c829010915a697993d08acb15a42b2489d835a057a41cc93110711dfe0ef941504320ca414b815d0efb0084077432f8376057a0dfc93f113a0e6a000d1e7037e000403e807322de416c19787b70efd0cbe03e807320b6475c0b7916e800306fc02c91e723c20cbc000806f00e245bc8df869b0f6e1eb43d991e523de47b42a793fd0e720cd49d44001a3ce06fc19791e120b61df48df869b0f6e1eb43d991e523de47b4a15854d0e72231c482892b0f020cd48b791cb00ea437402c90a110da24c44148085281a00048f250a183be4f9a48fc14908991df682d807b22de1df43bfc17123c91df63db832fa3c2108402c91d7065e01bc038916f237e1a6c23e91e50a9e1df2197d1d723c2416c3bf832f00f650148df432fa3ae108402c916f0f561ec48f791ed0d2e155419793e50e724ea247ac6732851204e34984d9274109363288708837f06fc82d91e708d2093231ac1e5260518be9ed80da8a931e541b1424d837e416c8f391e10a9209343db87ad0f6647948f791ed0d2e153439c862f22de504c8df806d27fa230446388bf12662414498891f125623d43bd847523b219b428a874f0ffa1612317c697084201ac9f288c7120a24ac3c08329066a46fc0f293508a934784a1086bf0d6e11f423a91e523b218bc8df80fb0c6a42822a2c5450b56152231ac0f52396204c86e462f8842079411b832906b647bc34b854d01f6428401d80f521ba019c9fe88c1118e24cc48288b5125618d43c0862f0866128ca1291e8a3d701b48f5477d86561df2a10d16f08fa47940b991d6a83f0f5414654198a960582a03d3a12803036c9fbc83d11854f7e3208708a24716ec2da856e90271a6c03681df08420a7c049821927be21bc43a81ad1266229c40988c9089a152c9e1815f2246041401b800c8efb1df422653ef875e0afa9d4c8c727de1e022b1c563069e0582182c30d060a0eea8f5d3fd0cce077c9d44f2f862604d2444c64d0c9e00aa3c1c421066a4f943bed4150ccf4fdc4634631897a12c42e245658aca171211cc1bb02c106fe8f388890c6618b4a0091ef047246fc31891d70f6e1ecc0df91ed0cda5062318c05f065a086c4368931105202140bd9420847308e4a0391d6847308e43c191e084731dfc03086a303ca50048f7866723d21974318862f0c5a3cbca0687b1010a47b4418866d284a229c8ec88c9125a109c22693e50efa152c8b783290472472c39091eb0d860ae4382865b0fea4d64172941ea8031eaca0091e4a85b1c14a01c7850cb5199e33391ed0f621ecca01542b80c24ff21a9c35306b20eeaa0fc61302cd501e3db91e50d46501a488c933122218f29f7c905125522ee0f282369033206445d4889a3ce222423391e50f06475c3d991ed285646fc02f941f105624cc45a93eea8571a84a0353ef88ba476420f803527dd4ea634c93a8a8531b0c3775427869a08daa07c41f006a10d2444d1e723c222248df940523ca06fca00c7ad2801502e3618708a80b0184a0687ab0f6e02148f791d7105e0cb4482887328294d5e34e87089113503c8f386a31112475c3db9357280a4792444c77f0d4607948f08061084219cc797940d0f561ec404291ef23da)) (q (ReplayFast.packedGroup 6 0xec046878121ca05e486380df063214ba3c0c73927e21e0447f88b8925f037441ec83d0001230e23e883da1c21cd486a40dd81b224bc122807101f61a8c11a829708ea11a423e800122e2134403380dd213e20f48518093093e00eca13483d80e209143518235052e03ec268909f00ce4294a1f9093089223044619305107a036c00193f1213a429a852c06709a2024c01d80db22da20f42a788c30891427e033916b237a4fdc224509d82e61ecc84e40dda2e2019c00084d101b224bc122807101f61a8c11a829708ea11f4a08931f01ba428c8f980930d2e501a06ec06709a2427c85293c3035a0374a19883d0076230c9fe90a8a14b429484e81792119429603384d1012600ec06d90a5107a145c46193fd224d427e033909f23be024ca0093fc81bf01c40f2804502124f8c9e1818b038e0b1437a83a1076e099418f802b0856037a8b8c92f08d24724000516ba3b6153c8b550a58126127ca04509b87fe1072497c001125e426c23990a50e6e473a852c06709a21cd4a12509b925e019c00084d101b201c484d91f1239e024407d90a5012647148fa86a9046a22ec14b80db107a230c22493fd0a9e47dc1ad9170a38b019c40982a32801470e0849348a13724bc033800109a20364038868d2742230c41e91c30d52024407d8235052e036c04987352135470e00087350e36474a8e0c2e3276524be0009121125d46f68b5909f00c64f2a297c2b50775068e133865a81bf068c297873c81bb037c00480dc91bb23749d051bba7f2204a8dcc53d0881001634686630009459632486eaa2430364038930ea1331b2c48fc09904d5036606c80010e6e435206cc001237a13440339121237203648e0847d08e6470c34693a11182230c41a883d213103660009121237246f403384d101b245942a784491182230c41a883d123e11d484cc0fb2131447e3b4853ea13346ec84c9421012600ec05782cb01b5247e000912128da46e206cc06f01f6036423a946c81b3426403384d12376508401d942f035a4f0c88f851701b210c431c891ea24346f40338001282a232443a869b22420a7c10e84d1118620f406f8145237a019c0009415119221d434d9121053e1344461883d01b6024c8ee944aa24346f4000912126ea11f48e68475238e471407d941511824c1484d803b27e21ecc8ea51c5a2ce05cc8e25375a37a000496a91bd0002019c2689375239a11cca12c0fb28854dd68de8001239e110c89093750af611fc024854f282a231447c84d10e4e474433e861d28ca16149aac49728b94486a0a88c103be019c268842100de03eca12909b035a024c9e1815f224204149aa51dda8d2037a8dec00123ba46e48de846928db1cd48e154518cd2024c01d827711ab02bc46a9386a3bb00048ee91c98e6e47228eec46908be03ec039946d0e6a0a7c032945123ba4294049803b093e036c41d9305270e18b449f546d80e6473c38d945b23a551ae30b81daa8d306b4494821ca8cf12749bd5465a746237427654638a2e10c2a30c5df0c55517e2f087dea8bb1424220545b8d4e4c4244ec3130a7d036620f8093093e036444e54599146212244ec8b30861036641c800d01b2041444e54578bba150296ac06525a951560cf8134a8a71b0c486545189a64c4435391f4a813036ca048430a2db45b48b5909309a2019c049849f284f509c06d5443a39e471ca21909a824f049c089544f8cc21ad29edc03b27b551363369404a89703ec8494667a7e6199c2265375a2da13449ba49318d360a7c498493f853e24fa9bad16500ca45b49ba91669a1b34ac0a78d0ca89316cc315544785c2044aa22c62d270d510e01d93db0d1a247aa20c85f0b4d50fe849854f214550f6330821aa877184c0e254398c1618aaa1bc49101413cb67958f2d0b8950d640b8872a86713440339425285e4c7c3518235052e037c41d883d260a230c9d0862d0d2e477c8549431893e4e1aa17c06709a242648dd942101260364a13c83b107a4c1446193870c5a4e82a12c067282a230c41e80d901be024c14f909aa843426424f91baa7d71a349d051e780ca479a9f3c68f04314f969d1866728254b06960841ca7b7127c9bd53ad86de352a9bac69b053e24de49b93a2a6ab00dc40a5321816200aa96ad4150d360a7c49b51e38d3a4c9249fc0db27b6086249bc8c910ea0862499c6a9046924c6317821c925f472439a91e292530ca40b0473da5b21cf2493c69327cd24760f2932092370f3c96a451380f6144a489c05b23cd243e02f90a0921b109c9f5478380da1e0a482c42127c9240e08593ac920307749aa48b18f9e4dd20ccc185033106c60c381b0836f061c0db47dd8f8e1f720fac1dd03e907be0ee81ee83e707740f9419b830a066a0cec185033906560c28194832f06140cb4431883e10c2453c36b121d06e60c381b8836b061c0da41b3830e06ca10ec1df043908560ef8214889b1084226421983be086210bc1df042d1fb63e487ec88931084224444f8842113a44dc8b11135217e458885e90a722c44294847921a211a40dc8a7103520c64538830902f241440b48c7920a231a468c91d11a1223e497888e914324dc450480f926e203a466c9371199228e49f88a2912b24fc44a48ff923624a246fc92711bd20d64998834801b24c4006463d922618f22d3c9030b4d23f647f85a691f7) (q (ReplayFast.packedGroup 6 0x4384297813b242e017c0b4916300a2437a84fc8d5210e4384297813b242e017c007807900ea4a6c8d9909f2572429c86fc20f0cba21b284fc52f00ea46cc0078679214e083a09dc077027514be46a9087221a016c297928b006a0214414870d21be485ca36909f11aa421c886805b0a5e4a2c01a808510564cec98290e521be485c316868f280a4ae428493f923f207cc174813524b6436c0cf90c4a13f2354843910d00b614bc9458035010a20ac98290e521be485c957947f0c5a1a6c3479405270e4a6c95c850927fe431424f909ea8ff2354843910d00b614bc9458035010a20a438690df28da485aa10c68f26ed4abea3f927a8a5f437c90b88d5210e443402d90352072520495792b508e24ae429791f9279700cc04282a98cca00cc347805b105620a499d870d120207cc48993e727e60b541e382a5055206fc43b827e8a5f439495792b508e24ae42999481218a518c25b852ea55f4abca4090c521ca014c46a9087221a016c042817102f600cc8d9927b284247e2957d0df242e2354843910d10521c3495792b91226496a957c8292706437c90b910d08da4abca0a93ca849b192c1265481a1be485c46a9087221a520495c868f286220a4386890f24b5520688688d5210e00bc86f921708ba4a6c34d846d255e51ee268938aa1cb2354843916321ca51e2a38c031213951b6850925aa8970bbc0f750e5a2c6439495c944b24b551762b09310a897437c90b88d5210e00c4886805b23bf20bc8f350e591aa421c0bb90e4905f20bc43950df91aa421ca3692b921be49eca0891b323be50028fac86303e5477ea3692b921be49eca0893f923f2477c8fa928aa7f301449fb51f5a3662354843847128e1477ea3692b921be49ec9fc88d5210e443402d939128da4ae486f927b0f664af433793f911aa421c886925b00b6436c0f990c505d202140cf882b026a4c14a3d50df91aa421ca2588d5210e496c86f91f9006651b495c910d00b647d4415933b23be4af40bd8175256a458c238853525164ffc33890db2189437e46a908728da4ae481d9037047e51fca2e90dea8ff2354a25908688931344224547d847e083aa3dc50928091cfe39f82e6925f1a1402a892ea8f305d493d547782d246caa3ac07b069622eaa39c0510d060c6c107547182e24ad2a37c8ed0aad51b6399925aa8d315ac98854658cca436aa31c68500aa11029adc09b26b55176028817522c5512e0b791b2a8871b2c1355431805e4aee02d8084a1c3438495c9431257550fe11d91e8a86700bc04254318e3a496aa17c05d005e4372a13c497270d428e025819f27fe1bd428482e9214650128b8c8d5210e05a48b8542585564f9aa10c19f02124cfe1878130a1cf198ca0450e1a5764cfc94d925b28424a2c8709217064e11b495750e1a8424a2c95d933f25361a4c46a908721c240ec81b8077284a47e4236803321ce4abaa12c0551265508695d933f25361a4c46a908721c200d49c584cf01f24abaa04d405270e174427c94078952234447d51f78cde436a8f7c45d251524ce11f8932a37b1a548f750e1a4b64aec46a9087221a016c15190e1107246f406d8093218a03fc8fb540182d2458a870d0e124f64fe446a908700b624aa9fcc8d5210e00b4019803123f2458c9fbc2490cf24e56187820ea1c323548439395006a4a2c23890e0a797117494d539591aa421c95d805b23ea20a49c18813267e4a6a9bac695121d477e17891dea67f496c95d846323ef1c8c95751bd89a613648de92aea3eb23540429086a3e7125c8f8c671270d45ae34a802f22d5477e33781f2a3bb19c4a1851db8d2600bc87351d5891e1b328e9c2db06c1473e95e91cd8cda14748e4d405238f22f44188084a37b118c94d5171837646ca8b6c69500be45ae1559127810a4e5410c51218d26439e267938aa1cb1edc95a50e3a4f643860bd92b4a1bf01ec49950a791aa421c0b7816924f60c3c8b1509f88c64aba46ad09f11aa496c23e90a6a1b700e4139937ea1ab239447e5089808207cc99f93d091ab235423290d5211143662d48572a1af0f6c97050d588d22352867c24b008e01c449950c78ed24eca854c6790419235684f929b2152024404488d523f2011c92d903b206e138c23f8933242e4b5407a910ca153496c23a846f126e4ae246ad09f11aa496c23a90a78e6a4ae246ad28b008219c492d80f5020203ec88692af218a09cc24f809311a942960208671213a0bbc851c8bd103a07ca84fc101255d427628b9404a127142409b50898a5e4ae274cd2ff280924de39a92ae92671a8c33c892f917608d410792d3041923fe342820e91870ea4149483d8d0a0832297d2af0e6a496a265c8970675131626285ad09950c9e34d806d0542133c49b4319807e518a186c6630ad24f6a11bc2bb0d524c7209dc2bb1265037e035930281bb1d5432d40d981ba0364000912121b6037c867806b01220c6486f854f0a5e22d48738905118a0c9c47c813b21c61c8c86a413b9d323a5c03886a9046e22ec194816d218e011409d4151820a04c209dc30d083604ec0d0850902621614082861702a21e060d681da8a5f037406f90cf0632437c0b990d68633037423e883c81bf037489090db1d323a5c06c80710002024498f80fb21ce422434b88c321be153449786a308ea504411a88bb21b2435c194840706a2) (ReplayFast.packedGroup 6 0x280c43044df9eaa10a47f0806d0d36109c7e2803b0c8a063c0c5820d0422137c80e824b1c9602144148a038e1a235e850852d843214b475844df9eaa10a47f0806d0d36109c7e2803b1c2a0ed40c181890756198ca7294e7267a231ca02938727b64e8422685d1093613e42fe88a111ae137c068829f057e256c0558a02a9cf21cc8f387351d6203dc7fb54e5884e3f142148fe10d663d54036803b1c9609541878311010a3b94818882b260a1902a70c18d031e079401586450e5a3a14a708f35041a08fca71c733203953862138fc5007609cca6fd4df203a109c7e2867104e600ec2148fe1139a0914a6d8e4aa9bf10a47f08901139a21a404883651c9653760308084a9b7018449b54d98c8a109ca6c82771422128c794820d047e1ca47e054d99cd2083411f87291d01535e744871d1cdd53560c6818f1406280401554d384ea39a2a68c147036522c62f383df1161533e357807f125d5336188820aa99702ac0cd54b989ca172c055819b21ca52e2a64c8991159531e3ea86c90b8953160f381e5057d530e2e791eea98304bc3b48544a97f054c0ab802aa97b17e43e481850b9e2282a5dc265058952e62e5947e8ebb1d743b6865aa96f17d42fc8dd091e3122424086a126210e2e41088f0850316ec2da857284fb0a041c5827ca96b17a43b094b29273174c3a687dd127252c2a59c3e50fc552c627c857f0a4552062f79480a95f087c12754ad8d06084224cc5a509321482a55c40f058f1e3430787f485870b1c1d482c2a95313e445154a7843e0d8aa52c7730fe9528e2e89406a943087c2bb82c0a93f182ca4ec40f264d08ce3568232a9371d3417e54998a06044aa4bc3d9260d52562d585728563096c06a82b0a92719fc106488581aa0ac444284dea9230d2c03d931891ab1d0c46a4877837e21dc13d548f8ec60c7aa46d4870561522e3c787f4a913203c44b8336a90f217444154858d0619fc3f3548384b60b2c13f548187ca4c1aa3cc879111a51e217dc39704de0beaa3fc48d095151e613f839705f951de3b187e2a8db19eca14544d8ee60d8aa21c22b2789500605f9400a87b097c20782c4a80302cc01553f78b6a131a9d3c25f01dd209641288e8a60716ec26352ef87c617843f152c9891a129295ec89910b14ae63548232a56b01dc16252af8456039c15f529b90a623a2945c60501aa06e293dc67f041d496e0fb831ea42f123426f465180ee00aa321c6430ca147e699584de914b1f243bc82d5114947be08d8198a39f4bbc17e51cd87520a3a452c8a50fd946ce20082c4a2e30bb40df5163878e174405581210339443607482c4910b221446d4843908605f2872c8d1109d438e24a85c49087212c42150e1851a098c37546518ca21baa86fc0510411436e10f82bea18b19e410550a78ce2436a84fc679210f011c10641a9809604e40c481a90b8940ee03a92c8a073043401550358d36086249bd39121b514be2a5877c838714bc35f81c291ab042c173489fa8860eea11bc077046d1df60dd80750efa059a297d25b257214bc07c893690ff0f8409c477f8292504a365c03327225192219c05d0109070e0e1925a86170ac4440889e8387235484390e10a5e04ec90b805f038647e4019808510564cec219830b218a436ca32867123de4ae228dc4110c261fd2219d29b08664384297813b242e1a6c46a9087038647e4019805f01a21bdc81a9039010a20ac414933b0e1a4dfc0f9941304320f1c16a83f304b6203c43f82cb056110ce0e191f90cca4ae4338928b08e24ad4870852f0276485c34d88d5210e00cc02f808510521c349c19413089a4c0c194854b236608e4297430b81e214ba15ec60b0fe9070e84f90e103864a6c35393110b220af48b19473257a235484390e10a5e04ec90b81c3253610cc95c86610d1e014495a86b5122e4c14a0b928b0d0a083c187830a8867014446a908708ce4fdc871430b82f649ea15ed09f03864a6c87086a7262223548438177256a1584a3b41c3a13e4384297813b242e23548438433257219e428d916300621dfc0e182bd23661b2c188830b257a40ec10690a70c824a2c21393432756025c14950a791aa421c34d805f0a5e22cc386938328261134194854b22e2059a81dc8d5210e00c402f8055239a4a2a365c77f11aa421c28d9163006210cc95c867921c214bc09d921700be083c02a928b0f66473a15ec8d5210e146ca0041c38efe2354843851b22c610cc95c867921c21a74297909f03c640ec81b8013041e0c0c188830b28ee00a401081110e8a196c36583bb057a070c077477f91aa421c28d947922c5190628e944c8a3710cc95c90e1213e14bc09d921700a24fdc95781090d362354843805f0a5e06ec19793190a960ca43334433a13e235484390e10a5e04ec90b805f086649ec957817522c651cc0dd9319257a0ca4a1e4433a1c214bc09d92170d36427c46a908700be10cc853830f2366458c8b8877f11aa421c01890e10a5e04ec90b805f105d10ce29788d5210e437c8d9851b22c645c40bb92b508661ed495e4433a3664384297813b242e1a6c46a908700be40d481c86610c82083c02a93d925160ca421993f28c83198446a90870d36017c8709035207218fc3208685251610cc9d382188a37427c46a908721c214bc09d921700be0144084820f0cba146a86fc8d5210e)))) (q (q (ReplayFast.packedGroup 6 0x3d9c0fe8f73008a3b0c28b85bf0b6215047378f6f2702127c0458c9683fb07c40048e6f076a0e8c0fe804500a238bc146820b1f06119c23b8f6b23b63dba105c6730b8616c436186ef08ee130a0fec1f11ece00b400486731cde062476181fd0d86119c23b847d1ed63dbc9c08e2f00ae018424f86ef010a080c0fc882b18ea2d5c9828121086107f60f88f831d863d9c1d185b9075616c41d885bf0f621eac3db8f870a8e4c9c7c58f63064214743f582f31ae507c6238820a815306340c5815e801302a42968f7f1cde07f47b3820b00aa3c9413c80491c5e00b40f8886510d220dc1b2846b1ede128405780090109082e0248e2f00a62da476141fd8a5a39bc7bf80a907460ed414985c30b6210bc33484a3099207f413c8f25008e01447178ec304162da60bb8f7284170144761842f005a06242d885bf16d24e1c459870d1986082c3418f870a8e14746af811b175d330e0288ec3008e38bc0c6818b02d205d477b8f6327b2057c11d83290ac23ceca098f6a96d3014476180471c5e06340c4818b02d205d477b8f6327b2057c1b9858d03b507f62d885c3085e13242968e6f1efe128c05483a3076a0a4c758805116d2330c0fe8c5296d32da47614eb18a5a39bc7bf80a9005a3c94251866903e203de07b88688a5b02a4396852d011a392a296c72d07460ed414980a929a63f140168e851d623cd402894e31f8a3ac479a86791dca40b44158829260a1c34320903129e253bc7f0852d1eaa08fca6694dc8a5b063c0c5869b121e14b2a77c7b11dca3f148068319093e53baa78c06100be01747f08f551e321a8411f947529bb05d47d1502d82ee0214806806108ce3f82758d0a710d20d94758901d29e25372758d0a710d20d94a1880850e3a3ac402f902d29c20aec7aa54f1a14e21a499e91dd29df118c7fb54d3805a0154024805329a63cd47258ee529de05dc80681691e3253c480e890110c21c340c6818b02ea4f640af8fa3065215841a58fe128263d52a78c02d08ce5376a6e8fe0a9df3a14415933b26fe5194a25866f203a3e8c3d99030a9db024c05754eb8e5e38faa74c69b29b5539e9a1848296d3062408d8b68a38f471c9c354df831e062c15d80eea9b300b4042545189465142523c0f50589284e1a593d894233b440ba8f92932b017c8de495b81de4d024abc4a3270d1b4e351823481ef4cf49c340a987460ed4149818d031e03dc05481e32686137c523802b0da6255c13b87171d11255e2d885c309920ed40c483ab1d0a40b44ab82c11eaa0a8451a80ab12b5255e11f871d20391b4e1d183b5052602a40c7818d0b62170c9a184c9148e03dc1d58a0f0da63a148168fc5093e3fdc4ab94d501f20b124abc2a301f23ac2369c3a3076a0a4c2d885c3031e063405493430992078c0158a4703d603dc1d594d905822652054c0f707460ed4149818d0756063c50986d329a6283ca7382c50582079401584271422534c0c489571d0a3cd405494dea9cf534c0c6818f29aa539c4ca902d1e6a0a8401c8f5503ca537c0154995a9aa063c0c580ef031a063ca7281e50056109c4ca54e7a9aa063c0c58e89054603bc72d54d3a9ce534c74246d3942603dc1d183b50526170c0c683ab0b62063c26484270056079416094e129ca5354a7386d31d09539e13982771e695396a7282a3053e3d62a72c5c30b7216c42df8e9b05424d02a70c18f031603ba509c0f707460ed414985c3031a0eac2d8818f03163dfc7378f831e4a538413c84c9084e00ac0f282c11e76535415580ef1d3903de1d183b50526170c0c685b1031e062c07b8f7f1cde291c792827929c21324213802b03ca264c79d89cb1c2a07c47b588610d3601b43868219052e03bc50980d51d3953867928279031a063c50784a109463dbc7b3842700560794a724a479cde3dfc1d183b5052606340c781e32686137c0158f670852128c334803b1ed64e1c04888bd1c5e20c4a6e4a159e820a7c75146d39cd6396c734829f04ea535226fc18d031e285207bc4df07460ed414994e1031a063c369827504ee39a40f1802b01ee1cbc73d40f784ee10a473c818f031a09d473493431cee16c42e184c91cd60ed41d580f7057e396c523829f0db628d207bc06d0d3603dc70d803529b5291e73583b507460eac2d882bf1cb60a7c9838a46a9b7063c0c580ef052e449a50ac20d03c6191401546d387460ed414994e109be1b4c2d885c3099228545078a1181f2536a507c18d031e283c508802aa9b7536c250849d1ced536e73d84a31f7128561da818d0756063c0c582bf29aa26540158a131326536c507499583162854508899529b7035475184a31cb51b4e26f83a3076a0a4ca7085c3031a16c40c78427268600ac50994e5098e283c4e58e15012206244aa86d309ce39ec71f80011faa02a4a6d54e588da11bc12989ca91af03e415f44df87460ed414994e1031a063c74284df0056078c79a82731396235c7e28a1303c60e8c1da82930b8616c4a728a0f098e11b42378252a9cb078c048825308da139c7fb4e1588be117412948d787460ed41498f5503c63cd474282731396170c2d8842f214e13244308a0f0e1a127c7fb88d71fc2118c501c09104a5235e0c7818b0d3601b446b44df87460ed414994e11eaa3a1437b818f0316109c2148fc51fc200ec34d806d09be3cd4139867126fe) (ReplayFast.packedGroup 6 0x1441bb8320882b0024361841529e64bd2a7bc033005e39a2a7ad48b0e0953ce33986ed0d3a0e8c2dc83ab0b621c143f187a50fe94bd600484151d62330c02b8e811c8e3f0401792f51e66429c338886906ca24dca18805f1d5a537c7a852f58cfe13c4a1447978e1a243c756475d8eba1f8a20ac0091986015c1da83a3051a1054a798e8104da1b0c33f94f5031e06349a1802f03c64bd424286a508524c4432d87970e094bd680486c30b720eac81493891fba1a9c97a538980c24e24a1554f5805e11847ee806129ea1a1c10580511dc205a40428f13105202a49c1854b10c953d62308fdd29ea01840178085281620b414b888705a153d60c4818b082618a40ed54f3a9e600242dc869d0d860eac97a54f380121b0c1d183b5051a19fc2d887a50fc6394e27886ea882b015c66183a3076a0a340c7818d2686078c1d585b10b7e38dc723846308ee390c729802b00a207e41018e210a82145ca7987ad083a38cc20a8c8ca9e7390c71d81890b7216fc72b856f0a9a35b408d8bbe9ca7118c0c7818d268611dc7218e3b0b7216fc35f8e531cae15bc2a689f09ca7390c71b85b10b7e1e9429f8e530a2a27b2a78c71d202553be02d84611d55538e38e8fe4a9bb3ef42308fb2a9a739dc758c67d1d61533614b94e08327064c780549181f238fa9bcc09309b2471297ac7f50e0940b602986f49d6312d4a144cc38e66015a44ec89d0d521a947af489da07e1ab47ac486580c21132047c18d0312014409940698d864e5a02bc08f00d23d8c02b817b1c5d2076346937680af015c7bc808f00d239bc1da83a3113a078c0f2828d1e4a3cec12880390cca1a3c40e86b51396245c48a80ab260a21949c38f6b08be3d9a44ec057011e01a47b1889d0af606340c7802b084e10a44d8c10108fd22760248047008a3d9c79290a51d8520760c489508e77109c214848480d3023c02b8f79031a062c034815f02ba0ca41a5834f1e763e2c40e8e1504362da402f89171c5e4c1439d481d8b7e15ec2dc856f085206340c7802b03c63c94332821b00be019471780f51d3901a6047818d031e3bdc40e889d084e01a401581e51e7522762bd89b110db06340c485b10b7e04cc44e813080d33bdc03480571ef2023c0c6818f26863c9433281711c5e117c4368f6a903b023c77b881d008a26c60b68ec2903b3bdc0b88e2e8e7701240228f6727263b0a0c9c18d031615840af408f80ae3de40c98e15005a39bc2e181890b621cec0248047008a04047b38f251d863dbc26193db093e22f440e81f30236023c5ab473b80ae3de40c98e15005a3dcc7378e2f1362021439d8cc31ec5385633186651ece01547924cc399861ebc7c54cc386ca24645b4c68b0d692796101828c8e770d9448c882b26764c144f28f670cc64f6c7b786b50d1a1cea4f2c05500a63c949bc8ec2936306340c5806100be01747b58f3b1dee116c230856102ce0d6c7b38f6f1f16127c34592f48e7711847b54193831e06347b989e5005610a47b5873b00ae3de42358f67020238bc03086631cde00ec0c985092391064e7b9873b00ae3de42358f67031e06344f2802b1cde2da47c384291ed61a342148f6b1ee6040471780610076138c0c4818b0c52330c761851d0c8225dc4d88b05116622f40c985fb0c3e4e0c4188907089a50c496194d0998706340c4813293cb1cec02b8e6f076a0e8c0f1828d03c607940c4810104a6272c4a880ab09e227925b4c18d03121ed47b181011c5e05d40998ec28e773dbc02b87311ef1015e73780090b8606342d8818f00ae1cec01584271ece330c7b784c3093e38547b986530ce60e8c2d88b690dd538562bd8f6f0b7216c4315861d15b1330e0c7818d00ae1cec015847708f638bc7b98aff02f63d8a57fcf7308523dac2138f670b7216c42df87b30f5a3e1c29f8f8b0ade14542a68afe8e77002433983b5074616c40f18655051a1cec7b986ed16d31ec43f1492b89861bba39dce6f03c63c9401c83a3076a0a3432a81e5001219cc39d86ef092e2da49c08e1508ea3dac717806110ca24aa5b4c1e31e4a11b42318f671ed619c443288b3270d22263b087e28e771cec7178e6f03c60e8c1da828d0b8606242d889cb12a202ac23a847b09862792432c1e51e7601b434d818d03161c349c180df089a3bdc2a581670652504a39dce6f03c63c9401c81e51e760e8c1da828d0312020c02f89cb12a202ac4f284f102064e0422e94e91ed5082e0c6818f111107f64158829260a4e0ca0b942b1f0e1e947c541f1858203ba02bc1f1001219cc2e183b5074616c410586c300ae38bc023828d0dde11ec261405784161a740048673002a005c361865b03fa3dcc0f88f671cde015c2318f6b0e7605dc4328ec28e7701844158829260a4e0ca0b93fd1f0e1cec7c5405781063dcc7b38e6f0b6216fc7b79381093e2da43778ec300ae15040fc852d8a2e325a105c1fd1ee607c47b38e6f041638bc2968f6f08622da6016818b00a23c948ee88bd106202140bd817100be3d8c77b94911e7514b60f88f6703fa3dcc1058e2f1f0600b473781890b720eac29680511e4a19c4432882b260a4ceca0b938726fe3e1c05593270f4a3e2c3f586bf16bd21967b9818d0b7216fc0c594311d3a05ec0b884631ec63bdc1979319069e15ba296c1fd1ee6082c717843182ee3b0a105c47b03e2)) (q (ReplayFast.packedGroup 6 0xc6451bc18d031e109c024802a86330b4449581f10b8606342d8818f09860c64046802a941f0eac1da82bf125607c402b8e791cd6396c14f8429031a063c0468cc3005524ae16881f100ae0ed40c683ab031e24ac4e682bf141e39ac72d84d1053e319451b808b0055283e1d583b5139a0afc2e1892b074628d414682d103e2015c2d89343098632ec24f808d031a063c0158a0f1fde2b1a9a1c18d031e01240158091139627a47f7c27309a23a5a661c09113a132ee7948ea31e8209cc268829f197528e61da83ab29fd24ae32983a3076a28d414680090c8a170c2d88427125528d616881f100ae00242e183b5031a0eac2d8818f03c64d0c02384c3041600ac18c89cd057e330c51a940b29c928d651a8a39093e13447514cc39cd6396c268829f1471273607a81f0863310a40f880571cf23ecc24f80f508523d141da83ab057e3a9c14f8a3485a307c40c6818f05a23f54214831903c6011c01543199e9239ec0f88057076a0e8c1d5828d000209cc07a82bf1d520a7c628808b29a90b467a481f105a239ec0f8805706320022296c18d031e272c4e6802a86331a6c036818f031603bc7548093214224fc43784d926763ff436187090d3a082c7f9804728ca0002168c3b5075603d415f41f1876a0eac0c7818b05a253a40f882d129ce38fc18c8fd500c253cc02b8e7b198614b41da818d0746063c0f28fef051a0004a8282431f2e512c015842729f23ee2a25c0612895541600082731faa07940c685b90b7e063c4e6802b2a0a50448eb85791e1240142aa8c56aa0b00047ea80611f2e512e1398085126e20ac338933b1f72512ca824fef80ae0b4466183190a5a539c71f8fd529e61a8ca748ffd0d26018411f88bb010a20a49c188650a965434a87931f1e12037c3d58feeaa1f06341d583b10316057c1b0550da822475c7848905200953a600486c300ae330c16883190a5a1a7438494e71c7e3f5403094f3076a0eaca8682bf29d23d22a86c0090d86015c66182d1063214b434e87090576040aa85c69b2715540e7d98061099e13447e48ea30d861a7438482bb29d23d02a79c18d031e53dc9a194fc83e307c408154e78e6e015a4adc5c3076a16e41d585b10b7e063c0c582c112b5477679b8fa727f23ba2296c18d031e3a04296827323b914b67408e471fe63f740c6818f0a5a4776a738f328a5b14b4030802f031e062c8ed8085126e4084415862d106a53b475694db01de0aec7a8452d80c200bc0c6818f093e3f049a18f33126e18b4273938a8633330c18c852d1c8e47740c7818d0852079401580531dc2116ca8151dd80ae330c18c852d1d02391c1688ff31f82063c0c6842903ca00ac01691dd1e6601447708489261e15840b48f12a99b1d543a251e983ca3a32296c31905a216e42df845d0a5a090c8f487b723ae15cc478452d85a2119c1d183ab083a16c42dc862b0312062c0ed431985a20c6471f8e1b299a002433984290b8606342d885bf031e53cc361950b03c64d0c01584c31c6e0144377849f1c42119c0fc8e430a8214b2a85c009299a53cc36182d10ce6170c1da83a30b620a3422e892aa9e70c641688e3f00ae1c8c7274e8d8ce60ec42df86c30cb61ecc3d687448633015c16894cd0d42002433984290b860ed41d185b1063239ac02f94f3098653f473b8085105620a4982870d237a3a2436186ef0dd6119c1468e7f03c64fc432d87551d1954160298ed48633015c16894cd0d42002433984290b860ed41d185b129e6130c18c86c30dde1bac14681e30cb64bfe3aa87e2863300bc214818d031e4bfc0f1802b00a2541402f8085105620a4982870d237a3ff47e48ee9093e0c642339012aa0b4bfc0c7818d0852078c015805129f73afc0bb84671e994bfe01794fb1e923d0479191dda14e4bfc8ee54fb805e017c042882b10524cec38691bd1e6e429c7e454f388ba53361688cc300ae06340c78e811c8e3fcc7a8802f00be53347e093431e66040c49b862d29b5533602f802f093e02144158829260a1c349c3862d121e0864a668eac882b00bca8342d19986015c20a82d11d024084723802f29f65414a798f512a13017ca83c82f237953ce214818d031e0794015805300a23f0479990a710d20d94a1894f2aa0b53ec66182d11c8e3b84230950382ee4022a7dccc305a23f7466182d1082a4084740805726f253ce07c8eac98cf0a8489342d1882a015c1688c5d8e42393a168c47700ae03e41da841507560b140c7818d074653cc146934329fa170c2dc85b10b7e317434386a30d421a7ca72950105a21fe497a8c6f18ca1bec9a04c5d80ae03e41da841507560b140c7818d074653cc146934329fa078c0c485b10b7e118c168823529ca53ec015820300a21504a80805f169e31740428c67105204843868ee926ea3a4aa80ce6b1eb23d149bc8e9aa9f753944e942d1882a03e402b83b507560b140c7818d074653cc146934329fa078c13681f9047e0924a7d802b29ca20b444384f505a2203452154ff85825382a7ec02f006a39daa79c4f100120e8c2d886f129e61f8aa7dc08529f601847c954f381f253caa7dc08500c205ec7ec54f98ce224daa79c3b5082a0eac16280090ce61bbc324805707461afc11a94e50f66314420e82cf18c14bd602d882f121d431627886f089bf0e8c1d886a3047e431426f88bb0ec6) (q (ReplayFast.packedGroup 6 0x11ee0c6818f0ca619540154057820203ec02b42158e161fd40d4c6a50e11002672b8ff70012392c2328fe108f640747428fc51efe3cd433885691cae3fdc0048e4b08ca3f8423d901d08f240347428fc51efe3cd43388041031a0624a02909d0a123b94022813905d24222004ce851f8a3dfc79a86711cae3fdc0048fe103520d9448c821508ee4f4480e42159d0a3f140d4882b260a20a49c180091fc2020c8068485282e50ac81887a5206d06a60048fe100c23a147e28f7f1e6a010404240099d0a3f147bf8f35008200240428fa31dca3dfc79a8e851f8a19c402083b90b8606340c485b90b7e20ac982933b280a07cc28482e9027206a410a40099f463b94214805900be3d54790804b00113e8e72b8ff708c24cfa7bfce571fee3dfc80e847b08ee392c806934327f205ec7d153439efe407472b8ff708ee403423d93431c953dfe3998f7e9e33018401a8085271620ac41484d709aa4c149c1940910c93a1672b8ff71e3203fc7424f199cae3fdc2378e4b08d6403478c934382ee3b9278ccf191e6a015472b8ff708de392c235900d031a06240bd8131061e3e8a78cd3431dca014c72b8ff708de392c01793431dca11b480e866508b23f840c493572062476448b942f26763c64a0681f2a6af4d0c772818d031214f409953439cae3fdc2378e4b08d64cfe0bb900ca67b052c4144fef81fe023a790c18d031e079403f802a9caf1cdc7bf4e1b8ce20104674d39126fd330e2cb84869973504435185b90b7e01fc8eb931108ce15ca10ac00f0011052e0ef88390e1a086410a80d70c6e052c0064c5d81ce023a62bc607036d2fce03c94e096e73dbc7fe91bd1e91291e78e8171202528de1d59326946b3dbc2678f6a945b053c3bc8f20942b221c26984d11fc9283e2cc862a927f22ac20b48878b8616e42d885bf1d524d042678ea690e306340c493fa845f1ed43f140a7814e3874717822f01f253ac725422f9c5e3174117808f014e387434e86c301ce1c22117c0a7045d09de39a8e3e845f38747178e470e6a5242053ce2f011e0ed41d580d1045e38ec03f82bf141e38bc047822f1c7601fc03e83ab01a20ed415f8e2b053e029c4438e251c36003c1d18277127e3144438828c910f389471583ab076238cc1ae832b18bd21c63db93f91c8605b47104277814e38bc047822f1c7601fc715829f075603441da82bf1c360e8c1498e4b04ee3142053c0a7142a08bc71d8e2f011e01fc715829f00fa38941d580d1076a0afc02c83a310e238cc12487ad06fa0a3472b8335197121c614f8e250656085443888872845029e50a822f1c7638bc047807f1c560a7c0ef807d1c4a0eac06883b5057e386c049805903120ec40c582731c520924719835d065628b45f98b73042a029c439813f102d2856047822f1c7638bc03f83ab01a20ed415f8a0f9c8e1ca4725871d1c9e27ae353940a939b12d414942d18936228a117ce2f045e390c1688477139924fe13689ea85a30344081422f81a2040c04782d11c5601ec712854f0af616e42df84430ae2386c71783b50746062c11782970546393c11e82931c9609dc5f480d519d108f6354940a845f023c1688e2b00f638942bd85b90b7e110c2b8823d044208bc2a78e1b1c5e0ed41d182931c9609dc62b422f876a03441d582c5011e088403d8e1b1c5e0164007822f127e27ae13994931c5124fe7588e250a9e15ec221893f11ea1212117c3b501a20eac16286c3011e08bc110807b1c4a153c70d8059003a003c00f83a30b6209b4146867f041e24fc3aec75d0dd524fe24b84b51c6e00eca768833106e4e0c45b9445089908f6047807b1c4a153c2bd85b90b7e110c2b8823d1c9e1364695423d9c5e1aa411e8e4728161ca4725423d8d52386c11e8e2e85a30344047821307560ed415f8e2f0d36386c0498059214224fc43984d109b2231c71f8e4f27fa395c16889cd8e66391a168c6a5047909163c6856e847b11b471b940b28a2392a0f8c18d031200c4a7b933f1cbd03de032893e811f015c08081f080af07c400482d1139a1aa402b808f1fe60914507408f83e20b440f28a3700ae06340c786b301ee2854023802b085206340c4818b12a6264423f808f13da16240af89f1028e3c22047c509023a023c76a40f783e20b440f28a370012273436185c30b62130c1da818d0746063c11e828d011600ac32286ee80af07c416881e5146e015c4f58a35048a08f439a8fc11e66127c01d82730ce203dc9bf4a3580120b444e686a9141f22ec35486c30b720eaca7a49eb85a22734507813b03e2079472d818d031e023401584291cf213444f54a0f83e20b4402b82450e6a3a024e6c5c303e20b442d881e5146e130c4e683a3076a08f414680090116283a4e6c1f105a20ed41d58a15008e082c4e64a1583e20b442e185b103ca28dc2618009076a0e8c146808d141f06340c7802b0c8a194c37749cd948e08d249cc79506c114b608f893885a3273416843198b8616e42d885bf1cf209cc79642d187460ed451a828d05a207c402b800907560afc507831929ca24ac65d827319865194434933d0a5a4f6c50a452d809202442964cc39d5a0a7c7a84cbb9e460a7c74b492b8d864d5a18cc057141e0eac1da82bf12560e8c51a828d03e2062418c8a0112b209cc0558f2b1466117c9c04ac79e46479c799431983e2) (ReplayFast.packedGroup 6 0x21c479b44158312063c75188711d2d05360a680af001206240c78f6b1f061a3420a868909af00b448644159ed6079403b841509ae4e2a20ac18d031e00b401a802b084e3d9a0a6c0af001206240c7814d00be1a3c20a8f6b1f06249c74e845509ae4e2c486c03500663d9c7928871897e1b2e14580ce89af03cc51a445580be003c01694da882b053402f80af0146060c38e8e17082a003c016804d010a3cdc154895a882b1c7470b805f014600240c18189031e105425c80cf01e60a2c75993cb1e6d105638e8fe50b8616e42d885bf1ffa4b540789340829b31a479d40af811e02bc03b814d082a31b479d4415811e02bc03b814d08aa105426b802f29ad135e347808f00b20214414870d27ce135c1508f6b0dfe4e2a26bc08f00ea3f9478e8a470f0605bc81f87af1f4d105604780591ef23a047a884152041053605780f900121b0c04780af00ea01dc22a8c5d029a3f747a88f130f0606a4814414d88aa02bc047807500b2003c0a6887306ca231c04294fd005e00c473c8e651cbe21c434680df1cfd053622a80af18ba0024361808f00ea01dc0d4814d1e8a3c1441f8fec829b023c057807500ee01640a6802f010a20a49c183190e6a3d24784878320090c6677b89051f1505367328e6b0f063a42057c455015e05347ee4215874616c40f8d35f0b720eac3fa414d8e663daa057c14d08aa023c02c800f015e1a3410a807b03e200bc042938b10520d949c1891909ae3a7418c871d1d650c6603d8e951d3a1bdc39a831889af023c03d84d109b20c643998ef686331a3402c8213001219fc00e801f074616c448280df113a207436584d720263ef480c86c3096a0c62365c213113a00247dc8ffd200a1b0c48691d92001135e109889d003e00242358fc91fa21b0c3828785272d07c634681831c1a396c73281f1105620a498293832742113406f84d509ae134473f8e7b08d653f48738e7683e339940f8816f1ce50856346808f00b200241da83ab057e0854a7e802f1cde396c7358913124e4b544398e891cf6231c361846b089a06a473f854d1d210856041808f01021a3402c818b010a20a43869383089a152c10a86cb1d350856346808f00b202144149383089a152c38683ab076a0afc04180810316085479d86cb9252504a10ac0090b720eac8f395010d860852057c08f00b23de47408ead005e0214414870d015e3c4c03d8f510d36243a057cf791d5a3a04047814d08aa020c09e80810012003c9bc90210d521b0c02c867f003a007c057826d041a088438440af80121b0c049802f074616c4042882b105220d49c180af120a125c8148319a6be1baa0a6c455011e01641da83ab03164e6ca7b8085105620a499d9383063210845a78297057e08ac162807b04421b2c7bc8f331d023ab478981dd126e09cc04988150c5a2f4c0a6844c8d971084047805929ee0214414883927064e6c346844d0d963a5c7348ef10126035c0a6814f13b20032365c08f00b2021441493830d1a11342108839105607743658e9d1cde3bdc0498815029a035a365c6650d1a00240c186cb0e6a383472d8f1929a639ea18ccfdd1ed60c644808f2a969f023c5a7808304a608a402c94f708aa0214414938318c23e8c7bf86890d961c747444fa3a8160022630c08f0106094c114807b00b253dc004808510524e0c415933b003a3de47998e811d5a3c4c853893726f224147e0866f204240a462ad45320492d3e22a94f718c21a242e185b90106040c9cd808f00b206242d885bf010a20a49c18c55169e3e8c7bf8f2c969f2d3c62884f509e20f3463594b918c53e8e047805929ee0214415933b0d121bfc165890120413dfe74b88131e6d315662a82cb18c91a267b58e9d1ef23e0c3448eb189b24e2a630c083020653dc9cd808f00b200243618eb118c23de47b380850cc620ac98293870e12125c31f942898c3020c081800927363ac40c48f7f169e31441e682cf18c207642788c6b18c652e46324f7f811e016416587331e66386c7e04455811e01fc22a83ab00f20ed415f8059001227ac7bf8f511e463cec3658e6a9eff023c02c8f7f1f06408479b86cb1d113dfea7b808f00b220bc7aac695237a08641558e9c88ab0eac0478079076a01fc15f8059001e020c004845504aa27ac7aa8f831e763a748b58e6e9eab3d54759871d1d593d560f888290e1a31b44899375204131b67a88c698e3a3d62516c07902051d767548f091cf63d240f8802f01260a7c99e41f1810a50c40f8445588aa39bc04780791d3a01fc79d805922d63d547c14455811e003c004867f041a083c1d58079076a01fc15f807d010616e41d8818b1eaa53945ea81031efe3e8c63686df0eba11543558c6906ce1fe462f8a2d18dd3e8e4038c6b03b22024630475d803a007c00483a30b621d727bfc6e909e631b44038c6a9eab0eac0478079076a01fc15f89eb00113cd6361942c9d1b540479d4e8586ee058265cc4f109012bfe0268e84924b0ed41d593e9256a475a348c3ab0b722bfc9938f8328223bdc0ee86a303ca19cc1d885bf1f1632e43d986910fd63dac2bc8f870e8a10842aa87390cde249257fc6a303ca3a343db8afe924b249459086c10cb53b962138f3103ca06340c78053005601ec0b88ef09d0b19fc145820c9caf022402b4e4b9a1a2fda2b4c3a30b621bc4377867b0fc5))))) (q (q (q (ReplayFast.packedGroup 6 0x119c02f86a1009a012c027802d001e00240a687071d7a021470d882b105209b4982870d23e246f424b88f51dd11c1e02f804d005a0024042882b10524c1438691bd0e0e51c49c38f312026125c70d826d11e91c1e02680090c5a19c410c8f37052e005400b8673074616c4361870703e21dae37580cb0dd905360a68ecc855302bc15484670ed611540bb81751f3511562df800f0d42005c00485b908a91dae057800f011e0aa4004804b08ce1a8400b85b90b7e3b6c0bd8ec708ab090ca0891e9124a15cc98742a9815e003c047804b29f5064e0ae8572829b05dc7de8169032502be057814d1ef20aa47e080350f963d443e68fdd0ed61a6c02f808508aa1e5c414476b829a1f2c7a8805f015e3de41548fc1006a020c004876b010a3ccc415867f15fe0a2c108930504aa0c3c1888ee10c8240923e6c14d0f963d4402f80af1ef20aa47e08035001206240c787cd001e01e43b58ead010a3ccc415882905164c1438680cf214221a624b94448f9b10a40a680af031a063c3e68f3303c6013401547cd815e1f2c0a68f511ef2017c1548fc1006a0214415933b260a19c43b5940503e6012c08f8ee08f9705340578f7903161f342148f2100963b840ba87cb1f3e01745098f128f9705340578f7905523f043e684291e420134799867100961f2c77047cd85523f0401a80090312063c7ee80610f9a3ccc145804d019e125c25c80851fe620ac982938701e218b4a3d8eac8f9b01841548fc10ed6012c770867100c21f2e01a808502ea20ac7cf93050c82427481287b520111dae1548fc10ad319c401a8189031e021470d882b04da4c14a1380ce855300240c68189031e109c33e804f097e1104067826d05163ccc01982a91ea20794790802b1fba016403b807b010a3ab4789882b10524cec9c1937f1026241433790212052227462a42a98066020c02f8085105620a499d870d26fe18b4337890f0432409475682970a6203cc5f98486829b02bc04180090312063c0a684290f960aa40168035006600c479089130ed6033c22c892885531f2c0a680af001215a415487cd120210a42218f21009e012c7dc8ecd02ee53723e6c0af029a15a421487cd1e42013c7b3871d1f911f36057814d0f9615a43e684591ffa1c747b747cd9ece3d04434805f010a3d9ca7288708553002448980a3030606240c7800f00b201fc03c80cf121a0a2c22c8f29010a384c7a082a91d4515a63e5814d015e00241da81890756063c2b487cd001e016403c82bf121a12e44f580cf04da0a2c0428e1b1e4a32ec438490d9ede24347a447cd8ad21f2c0a680af00121f34480c95b1e92017c480495b876a0eac4f580f3057d24063478900921b477c754490180120ed41d589eb29b60afa3e6c5690f96053421480af0f9a3cec7b7805f1202012c76181771219240600484b9031a06240c7802b019e078c1368e1b1e491f3643494e50f9a016c042887190521c349f38c6c90d303443e6c71d0f9915a6057814d08523c84026804b00fe1f2c00488691d863af476a871d09723ba436194df1d26016c70d826d0ad121a60a684291e4202bc02687cb001221a4415930526762d3c320939310e21b0c4ad80012002240433d826d0ddd256e00484611e62405c480867b04da50a2438c8711ede24362308f7290e31c74a7884611ff921a603f808500b605dc43494df0f9a1c7407c8f6e90d3016ca778ea88f9b170c2dc85b10b7e4d040798ffc8f971cd405787cb0f9a013c026804b1e4a3d9c70a8ec301e23a7402d808510564c1499d9405023e07ca3e6c0af0f961f340a684291e4221c4004882b260a1cd452347cd829a10a479087cb015e06240c780cf04da1f34480886906ca21c6042805f00b603c474d47cd8012063c0c480cf05161cd479247cb815e002439a84d68ed73ca4766867f15fe0a2c108830f04a905360578009029a1b0c486876b005a00d4019803110e21cd40048189031e244c4ad80cf051600047948ebd0cfa1104235853d1dca3ce4563938d23b11dae39a87cd014600240c4818f13b20184042882b260a4cec5a780cf0ed609b414589010f96256a5a7c49726f6244a3b5c061010a20a4386882b26764c1400486c3014606242d885bf031e033c136828b12021f2c0008ac71e52079435484270cfa110423586eb1dca1dac2a149d9801206240c78fd5097203cc0678ea704da0a2c02d8f2b010a218c48047cd80121b0c05f80c1009a012c02780a303161f34415808500c2017c02e8ed11e8a3c140ba8a131f251f36004933b0f9a3b34794866503e61bbc17b867b1f991f3698287cb1da205d432093931f263fa43da8fd88f97198c20f818300c21a34042938b10524e0c22689d90f961f3470881dd102124360048f6b00c2135c042882b260a4cec4868569148f125c25f937b1ecd2436004826d0516240479244d78312063c26b468992024e149d0414d815e053448694e3014600240c18189031e0184346938b010a20ac414930526764e0c226871d1c2e291c4ec8fc90d1212fc480826d019d27662fe86630e6a27649c34a479c2e17f40518183009e01347e48f370cc647c439a89d9891a50224adc9130312063c20a80cf01e624a61458000922712e425f8fb8921b0024016803500661c7434448718b8606242dc85b10b7e063c79688711f651a260c4818f1f92) (ReplayFast.packedGroup 6 0x134401e8688829b03c405340af800611f4717847d08ee1cdc71f40a981f6093a016c18d031e27444e9802a800702bc0a68463001202bc016814d03fa11b400180a90ce63ecc0f8808f003e007402c8085105620a4982870d041601dc7a291bd1fca1b0c34e87050e12085414b86eb10d20862105c5b9000616c42e185bf001202bc016814d08da3ecc0f88e79015207f40478059010a20ac99d90a71e5a20a441c870d083e0ed41d58ea70416024c7f282c51eaa0a8c7a280d7047e01ec4e78f05027e20520f8c0090312063c25c80f3019e3a9c145805b0ad23caa0a6c0a90006053439b8fd4829b05340788429005a3c840f8805f00b63a6a0f8c3ab085200b479083b5057e02a40c7818d048600ac0f1847b029a02bc22e86a10e1207c2121c14d015e002422e8429005a3c8405483b50756016403e8079057e090c0f88aff0492105401a808510521c3439b8b72882b3c040b78f8e84871a84a0541f183e21c8c7dc8b73006a20ba0f8c189031e3cdc7e480331c360214136882b019e4c148f9414d805a02a4001808f029a016400f8fd51e4201f403c8f090eba05bc7cb414d811e020c516808f000602a40578009029a1c8c7f24003815e07c40178031000653f4a7b8e5f08e24fe473f817b1ce5000e00480af005a07c40fe8033006a000c0548673048600047948427097e03c420a92d509a247147918f3703ca1a8c3618705042a1baa121c009015e00b40f88035015206240c7828b0552033c25f89131e824b540788ea283fb00cc01a8189031e11b4a7e8f2909721b2a0f8c061005a02bc0048189031e07f40f8824308da12e407980cf04da0a2c042882927063dfc70d8ea310263f22121c1f103fa018422180a9005a02bc0048243055203c4042882927063dfc2188887142a204c7fe443180c202144159305001206240c7938b113a1a4c13680cf092e12fc8f88fc8855308fc57f424381e2090c221938b110e28541548f4883e307f400480af0ce61b0c0f886eb018e1bb20f8c0af0d3a002436181fd00c202a40168673076a06241d5818f03e20c64042882b260a1c2407882bf272e10c406784df092e12e426b91f1270e3a5c000862d28f5135e21387371f7110c600481fd04da0a2c07f8427015202bc2188737000110c6030808510564cec221800926fe386c3168fb92a064e2a18cc01f274907c634e86c30cae19640f842158d8608520fec08f001202bc01681fd041601d403b801d0ce61a7400f86c30cb60184042882927061c343848705052e40d477989050f0a3d7a105c69d0d860ed41d5937d011e0074339869d003e1b0c32d83b10b7e082c3a287590eaa51f49cd86ec84170074339869d003e3cd20fec061010a20a4386882b011e108405480af0b8616e42d885bf03fa082c03d83190c5a18e43498e8926823c7449b8093102a041c0b791dc8633018404288292706170c2dc85b10b7e4e2c226831926823c74268854f1ffa11dc8094319899e13647548e9508ee153c75541fd80c2021441493830e1a023c03b807503fa090c2268319099e46f47a48ef308ee153c7a6431980c202144149383011e01dc121844d00ea1c347ac877f1e39090e349869b1eb1082e2218e8d29ca40d20fed50b27161a4c7ac414d803a007c33986c30d3a196c38285b907564da2054c1fd1ede00b40a68f6b015e090c2388f67006a02a434f8319041502a605782430f5602bc12184711ece00d40fe814d1ed63e2c34b80a91f0628d49c540a9829a3dac0308009048607f47b780af08e23d9c01a831901523e2c34b86c32716134438482bb1d3902a67c58697031a062c79d87831dee02a42a5844d02ba2324194887528250c667c5869700c202149c5882909a24e0c74e80750631090e0fe8f6f001205347b58061015e19cc04183a30b623dcc24084270486023c737801d005e476c04293891f0620b47c586c30d3a237c9af861d0dd6125c27684d10e12039c74e4243801200b40a68f6b00c202bc0c4818f09ae12fc067826d05163c94042938910563e2c99d937f0cde1e947c341fd829a02bc2368f6708ee3dcc01a8f6b00c207f4042414d815e1c1c0a6807d04850536214802d015e00240c6818f011e00ac26b845d08ce3dcc0a6824382e23bda0a6cf731ece078c7928671011e05347b190a521463b0a0a6cf7310da10c2016c00f011e012c0a68ec3009a3c940278f67015e00243488f6b005a090c7b190a50e0f119c7b9402d829a1a447b5800f011e00b405780091e761c1c7c1916d01e23a72383c6a1001e1c1c0474691801e023c025814d1d8601347928009015e19cc03081751ec6090c3b58f3b1f0628e44938e9c8487090c8eb8690829b003c047804b005a02bc1da83ab029a1e5c35187cb10e20b1411a8243142224340ba800f011e012c0168ee912023a4a486cfa71d4224063498eb0913b20ac414933b27064e84316869326fe3cda438c00f0f9b03c404747cb815e1e5c351800f011e0024383c6730d861c1a3cbc797029a003c0478009015e19cc3b5800f1e8a00b47ac8a390d263ac474d4797829a003c05780090426017c3cb8a3929ca5364414870d237a086434d8fe48f2f003c04786730ed71b0c34e87078ed61b0c00a801703e30e8c2d881f10e090aa602f8213010a20a43869383237a2dcca0a8fe4829b003c04780af0552)) (q (ReplayFast.packedGroup 6 0x2164790c845030139ae2048e6a95ab2b5456c802a9e3b102ca454f19863a1a0c1904f1380fa058a49bc2db126d3c2612d8ecc8b7f18042bf85be9e0b175c36a87dc9e0321741cd4d0d863e19fc686417d90b221140be4ef7928a1fb2022c045026509fe70e827e9de7084c1af4ee58b164b1a770c61103893b6e426884502fd0566308815903893b3637f8c5c9d87084c1274e9590a63a5275ec18510a13ace2de85af0a8109f6427887b04f93ab62ea8eac9d6317541e18ead823a066248ec7cf0a361fdc30986a512393aae8e6841c9d530474a584ea78882518c027828c9d47193432987049d43005c01481328edb0f6c3b686e50fc13a761e892ce9a5314043c387591a5116fe27c85be9d370dfc20e4e9785b60d7274ac93b0fb93a4e037815c9d230ebc1464e8d8ff62cb2421c3d110864b3a183c30707753a2644a88489d0318146df4e7f8376028273dc2db0f1e0d7a73cc06f02c539de95c82330fe501c612b825100e24eda420c895108131862078c609ce71e3c28d4e6f8afe4b5a735c79502b20d82734c145067504b62f4812c9ccb181c9b6492585b6274c96987d31249393e08a8e4e9cbf0dbc643486790ce1d4a11bc613082208da72dc13d0369395e1e183c116d9393e0518194924b0b6c96984070faa2492725c7730dee1fb2723c1f705213186381870118c1390e3c781650fc538fe3b1875c9c771d9c0ff83229c6f4dac6fc491da5b24d7a11bc91d046e1fe2719c6bf0f8538be09e835c9c5707a463444a389464982714c13d06c138962d493f69c431f5413183ba93a70f6c1028767063d033606689d286731dcc28d42a7872e0a9c19c40ed831a0b7496840eb81da03aa70ec87b109d386e06883b0846b01ec11a4e17824604a40154e158c0a4db248ed3b5123a01dc1d84e138c7e4f7a11bc237123a01ec0e24e11875e0e841da81a29c1b0ebc1d0831e81d703ac0154d2b9b46051c60c4d2985be1d12686c31f064201441064cbb85be1d649ac44c9899211ac2634c6d8bae176c5d94c6985ba00aa630c3db25a24b8c16f865a98bb4dac1fc948c93a717b40d5479d8f3a274a62aca15001e0124988848696e70b045b982c483474b8c0d183ba97e70fbc1f58c18969f0fb45a74b7380ee22ea5a7c3eb1a1d2b1e16f83ba948f053c0d84a3987764b8c131865a946b4b1420b4a2d809e110250ac48908fe01cc988423180e208c2509c51b03521fda508c6f70ff3184c20887f8825b04b40d549d98e06196a4e9c7990cb5273e27e853e924f165c493495b9152105a49bc409077524c642f84b89253053c30081b4924f10dc2a249258cb61e4c116835e92230b6c44347498e9224423c9c7890f26196a2cfc06d126112662cf849892270f34a5c42fb878e0bea26bc5f509ad243e3308b68921b01849d0452d879614b2480c60129a122761e491ee910f0f6c92d432f80ea0cba438c05f284921b601f909c90d30194850483d879a1b2a23dc3df08f5118e1e88462907301048f8482d80da40d2320c03f0c811f2e35394688f2f01bc9e1438f80d62412184c67f071d086e184821a83e31a040f8477f88523c823b5c05510791d762f794b28497092c84f473f80aa4f32225c40526ce112c3fa4707881e1c0c11192ea8d971764a6546918bb24b7ca654689825606aa328c5d3023a0f440cc4639843e4f12316c60b08161fd22e1c7690a8516fe9b281b48ad30ea41ce828e89bf18040a381b489af15f496b44d3880e436a25cc48d0ba2169a23dc7630fc1119e16082c5012e1942231c5db0335115637487e4886318143fa87f107d21bdc8fc81b6882b1e2ca0143b1882250ea1c7c04d0516084219fc4af0976171219ec67b00d109de346866327a200d448b8915260a4e0ca02857f10c9090e19f838f067908f6302932d0365086e085873e842b017c9f341f180a646e20a6c6a70e0902be2c887c0814f10dc244403d8656086a004c4b50dd5000e00483b50756000c72b80af1c3a07c471f8215029a38ec350823d057e00f4269940b1c9d00f60018e571c5e02bc70e823d1c560a7c1d583b5057e053471d8429042a029c01e8009031a0ec40c7818b04ee090c0f18aff049200ac03e84531c4a0d747254243800600f472b814d1c76085422e83ab015e0ed411e82bf1c5e3874715829f04ee090c0c5841500fa114c7128bf7028e34aa20ac3ab076a0afc016886d049d090e71b8e430b6216fc12142779c5e3874715829f07560ed415f80a708ba38dc72185b10b7e012c121ce210a82145c694423d807a000c72b8e43042a029c004814d1c76117471b84291e420aa40258e291c42429422a8e32829b395c00181f11c7e02bc70e803d1c8638bc0538009031a16e42df818f0316110c26892d51c56079411e8e37084e013c015807b1c4a15c42a78c35193e0894110814d1a1908f6221842f090108560018e5703e238fc72387351c5d082e027848883e3395c0f8414d852e0a8c14f8e4f047a38aa057c0031cae053201ec0af007a01cc02b41fd818e1baa057c003007a119c7238e2f08c209da01ece57007901660368926807b02bc00180a71c5e38ec0f88e3f007a016471541f1800603fc0534059a5aa03c470e403d9c8e38ec34681e5001206340c4818f090638fc213867d009e12fc0158441019e016403b853304da0a2c70e8e211c52) (q (ReplayFast.packedGroup 6 0x2233cf4908cd052e031814aa8f30f1ca3c4691879a1a4288fc43d024e00aa172c18d05c940e63ca856e9f1f1da47c794c1223e40e42a254e1879a066aa6fc39d06c113fe1e684fe8033006400780cea9bb17e42fd85f51891536e3408440a9b30fbc26f54d78d5e196a516c4bf1459535698f856ea9a709a436654d1879a0662a65c3df0fcd53261d3839d063d52e60868132a91b078ca4654b38bde1f9aa4dc483084e10e432d44ff87a23382096c3dd0259049e27f8126a18f0b7c8634937831624daa49c15d0ae152461e1819aa91b079c147548b8b9617246d854838d9e000aa3ec5cd0b923722a3dc583178951c62c185811b8951b62c185811bf951a62c18dcaa8a70ffc200930ca897173c2e585c9175d51161fc8d12a8770f747158321063e078c70b51cd83c64732a1ac929155950c6060802a824f0b74093542f8b9a173c5ae50878cfe421aa16c5cd0b9e172c5da4a3987b628e2935c5cd0b9e17245e144a3894649aa8e6c1e5049d28b633e8a2c97a72f4c5ec479988161e648e6542790aa06d274bc3af07420c9203bc07500ee3a5a634d2c326d92f569718c6907752f4e5ea82c917a5509682f906502ea44caa11d17f20ca05a4899505fa43a417c0bb912ca82b17d42ab540d9f824f6ea0d89289f370fe40c393da8eaf1d5c7cd4d75882235d280ec5e7203909f605586d904fa20f2a04c3f107de3132365c0ab0db21b2aa01c1d317154fee20d9176a7ef0fe426f42e783160b9c0e253e98eba51b4a4053e78cf61bba7d1c2d50792046c7328fa305f13d161fe81451e894f7e3a387e29e8b3d1473253dba58622540df81b1054a0cda9e6c2d525f13d56339867b0f7534ae7aa8d2a9cd30fd473453cb86fa087c2bb84d2a78b1a0c3b853b78cfe0842173c2e70775227e01082e1113d38ee1c18e3aa74b17a42a04f2d882206243e883e51e590d562088e73058e058a173c35505cd3f261f58fc89e571b943af87e09aeb062c3e892e31e550b9e08782e68e8735bc2bf8d7485cf1d0c1734fa787ea3e9a9cdc185030e2d229c8c5e70a7d229612d88a4819b0f840665009828a40229c6c7470fbd1a262f483e101921a229c2c07b26354e060d5947305193cee1fb8f3aa6fb1d1c7cf51b9823646e29bcc61127d905f60be81b4a6eb1e540af536987b245ae1ff916aa6cb0b547cf535787b222229a1c3bf05f94d06028828ca39f473c975533fa67e371a280c7870a0215ba99fc11f05f94cf614c83368e831aac3a0530f823e52c2734c859113239a297fc3f507fa36aa97cc25b078e203a734c2d506da39a2975c3cb0fb94b5e1be86389de7211c17e42ed86da0bf2156c879101e0bb413d41f990ae216c407888105a63bcc15640cb83f2032a967c3e325fd4b161b58a34a5830f8c1dd52bd9012324295ac37d06bd3f261b58fc8a4b70a940df51f3851a1b0c8f8c67f0dd53e7e1e48f9f1f81247620887d103164b8c48e9306a1b71e3486d51efa83622728f4c36d0675247636f891ca3bf028c1464891879206144458891037e208c2d0889c90a30b5442851dd87923ece08d8fb31139032e065828ca3af101481f4fcd87923f0497c8fcca39b0b8c1af494387ee3cec3bc814912850b963e982e5077547161b682f8814f1afc2cb80a69e7717fc79d42a7854e1fb28dcc11f178111561f18454a2db078c0f28250a2d70dec20e48898bce22227cfc1211f3d439e37d8d2ca1b7162c9f650a58e1a20b2802c4212009428e1f583f11b5542860a38180a13f40d420a5089900637aa81ac5eb206940fe1c2841ca06f0f643f150358dc61d7c3ef40dd8bd61f943f186dd0dc60372818cc4d1006309a814c3ff06f21072812c6a10cb540861cf8360a03b1d843ef4e1d900635f20acc40902b11b2ea418e1d0d95406616a88510d95401603694351059392e1fe86070802087c1bc900510ba251420e839f07420d7c72582c0a02f1afc12a500586f20ff43038c57036a034409e900509a5404e1ff878f258140369b58ceaa0130fd444a92c3066e06c410980d1057d40161d786389e433c84426500186d636aa7fec803179d09be13781be914b0fcc37e85ff11493fde10f8577294e06ec2694ff38b2e1f0a423c84711213fb611582be9fd30d4415f4fe585c20eea7f0c679041d3f763ab93b29fb3046c4214fd18e8e1ef27e4cfc9114d3f36090949a8ecb1d943ab89d89f93532420b4fc58eca1f0a7e0c3c90baa04840cc492987ea24a27decd891f73200c6d548ff80aa23fa7d9c84d111e0be27d3c14f0c020cec95e81b49f47223c42c4f9fa5f20bf27cdc7650cb53a562ed83d11d2a118a7c9c60703693e3e21684270a7d3e2e026804b0639276638089d89f0f1aa43824f83a0c61cc48334f7f801e04ca7bcc32100a20c7a686cd0d0fc13dce30383fd03693dbe1ef876f0bce1f9a62bc3fd18ad3dae42988f29cbf397c6484f678b6607123ecce550fb239327b1c451090d02e613280b9286d3d7e1f584169eb319e433a83229eab05240a28c449ea310dc9894f4d8cf61bb27a4c1e703ca0b027a2d2bd066d3d0633f86ec9e771de43f64f3989f616242f284370a7d3cd679a807b057d3cde1e99316958f1f4c5634f35858a0afc799c6a911753cc61ef94769e5b4b8c2f781892902247436187f69e5717ac3f286dd12393ca628185c49e4b) (ReplayFast.packedGroup 6 0x142411c443388521f542e083b90b6e16bc0f184331ec21d0433f952a8867198c01a87d30f9e1a2c5b48435122e3b04982830f27464fc428493c51eb908e601a86411d8201441878137021210cc77a4217842a3cf400382171e8e54c43538238842f024410a90171e7a001c1248443042e121c10a80071e7a024471682171e9e110ca98852f005e00c47368ec1096e07c47ae91d9122a4e0ca158f610d4a03e4a93452f842a001c79e80911c5a085c7a7953127123d8435282398e3a3d6a10bc73508d63d2a10ac2150122001c3c189150e1a38c411c8e3d00da46f4728882d052e3e243528e59107e389c34791e71c3e085c19493830a5e4e7a7c4c7d50fa21c3a11cc2150122001c3c189150e1a1a3c3ea87d303c610a411c8e451f121a9ca9b95310cb60a5c71c868304324cd428a8e549f1308540488e511c621c740034239842a024480b8e31000e1e0c48a870d23ce387c347821706521ebc72c883f1c4e158411c4217842e504c14b82a11c7a54dc7284e9f8faa1f3c39a87291c8200247264783842a02443c18e390d0a38c4003868f0faa1f3c32f8e4d0e6a1bac25a8e408f0750840034215800e405c10a886f260a1e0c9dd80070f06548c00382150e1a24549e88fea8f07001c7f582150e1a245480b8e9f0f0647647c44783a02e001c10a887306ca1c3448a8feb1d3e017ca19872923b23a3c3c1830920653fae10a870d122a21bc9828007202e3fac96a93452a614fae39a8f889fd73fac96ad2d527771f4c3e783110d061dc428493a30e663da29d1c663281d3fae271951b1fd63a7e3998e9ea68b4d1439a9534a68b3dc47eb86a722df1c747ff4feb8cc2400c22c8fea842b001c10a873322dd4b56a91951aa2df1a3c02f8f692127198c8b786b490e3198c3e987cf06221a0c3b88509280a4bcca8d4215800e405ca98821510e21a9c77cc7191f0921c64388f6d23b23e2474fc6850fa61f3c18887710a7a14c476281771eed21c6a98868f00be4fcc1948915270621c47c286a70d4a3db47c693eb107e50ac77c8f772a963a7c268846b1ee121c643886b19d3e24641b2805f010a00bc0788e70842b017c00391bd0d62085439a8ffe8f071a143ea87cf062207dc8198e8f097e1bca10ac215000d1ac600391e700be46f4358891906ca50cc0798215842a0a5c3e8870a81e73ad40798e8a8d63017c8de95310d0a109c003901704921f542e083b90b6e16bc0f186b10d4a1d047f391d90f5240f2358d5310d621a9c3c146b1aa6211643584783aa62085414b87d10e161ac206fcf5300be3df481191bd10e60d94a198e83009a231c34a81e3084e11ac22c900b1fbe4e8c26c80df1d5e3c5ca838075005e00c474193bb1dc5001e80b82491ea6001c78b82490122392402f8f7d0faa1f4c0f190931f8600d4042882b10524c1438691bd20461e0c7ef84290d4e196c32e867f0d06503c9c3901f204e145424e900b08c23fd23c1c78302e240ac3d7900aa1273df4a9895471fbe1e0caa4902a800f405c1be838304923d4c0488e491efa4b547e18035000e543421480911c92017c3ea87d303c620ac41493050e1a46f481186a70cb654cc32e82011dc6503c0849092800f39247e180351ea63df47ef869b2a0e001c97a8eae800f1a6c01a805f0fa201d4a86882b10524c14386938304324e7c14b854b000e4d148158ee32856190480587b5204d541e7a9805f1efa541c81152d59efa54c496a95498d4a1c8481152d59ea6551c7ef953100be3df481586b12a923a0c0179389201611ac7fa943325aa20a4757954ba7064e7c2a58238aa93551c7ef95310d0e015421381e301fe017c7be87d11fea4b547578075012e00ac0848ee300620214414870d27c20862aa3d5310d4e408c7be84592a8b1c8c7fa50178122405a812c7d50fa610a48125543a1ba2072aa0c17b02ea3b7aa9fc7d11d4554f63ea953b8fa20532a9bc7d50fa254daa9ccf4b00da3f5aa9bc6a70e1d54d638d8f6d0d4e3e12a99c7d50fa6078ca98865b1f861a0c3209026aa631f543e981e3084e1a1432d552d88521f543e981e32a5a196c34386a726ee1c747e5552f8e3a40baa96c67f0d0654a4347952b8e523d5aa94c729289e40caa93d5250e3a3ad2a92d3830e1a479c7ad88131e8d548e33186611f9d4dfe277946284eb09d49bf552191a6214c41e551f87024c5aa8ec69d0d52094aa8dc68f0d6954661f783bf05aa105c7cd88a89fd30ebc7f45517823a3c847564f0981aa3c22630c7d118c151de1ef85e128ed545620287f4aa2705149b6836d1e4954464ed89df06d62752a87c0330109543602f8084a3db47b42ae539f8d364e7aa85c29710595416395921a83eb01040fa5503900635fa2d6c5bb0b5a14faa80c5dd289214faa7fc10101f613127bfc01b1efd3aae1ea8eaaa9fb031c14854fb880a53e61e9841ca9ef200465b4c5b8db2316aa7ac19729e7236430f54c987a6532420e53f589e6177c9fa862aa9e30f643f051e18b9217d48f094b0a58f17742c392c6a9df3a74a75d41b036953a644e941b09bd427e80e851b0dba427aa73c40f0fe5539635b847ea3ab1b748ea4ecd81aa3b32a71c3c90331530e1fe81b89cf70ddc73d44ff878613fa795c3e31e55291e1fa8a4698db173463654c18792530a3e5c07d0f950ed61da80030d9e0e8c1494f498066)))) (q (q (ReplayFast.packedGroup 6 0x4c149c1865f08f23eb470c8fcf047e1a3401a940f02de2194486938709f217f424685d111dd11e637c8319000e51cc3d38fb11dde05d423c8e588df30c6411486f920561ccc7c646f98f5e08a4805865f8e663dda320cc9519221ff46494319863208a4320900b20463df41148fc30cbe1cb480f465f800e1f543e78aff0cfe1bac7a08e83092e09b401d86f9270e22dc32f88371ea653b409d8eae8df3001c336902728e61ed47718fa108f205d4724465f80da001c57f8e83117a20c4a1984791c91190618c86410e663e12320c7d50fa21c2c38282970d52190448a873327a2198c7b446418e1a20b43998f3c86331c6418c453380a24e521c7d35d0f810c6611483190c7e1f543e787131ca6407a18cc0070faa1f4c3e881e30632196c3f589fe863319fc38982290e32407a11fc4791ca908a63ea87d10cf208fc23b84f104521adc382831920221c4c80a431983c61f4c3ea86790cb6009418c85af000e005c7f08f8f0fa21c1403085330c82197c34984210f9e0e3c37d86f927422bd4573894911821d2c3a4465f8f9e3f2c817851515a21b5458546418c8241043d2903c8c8319043d287132065190638981c28a67110c2db87d10b7a1dcc2a6856f0a662c8437d8aec8a67001c7e59015205e410401a86692856230498293f110da132681e94731dd50e3e00387cf0fa22b8c5998b110daa3f1c80885170a2a3b9ca399032847f19e411f824b89e208a211fc0fd047e393207ec24b076e0e9407e423f9c7219a411f8e551c7219e43ea87d30b5e1f3c2de81e3071e396434f87ab0cb614fc72287d90a2a2c2a1c7ce551c721ce41c78e2327f21322297c6b70cb513263b984770f790e3e72a86410a3a22e449087d90e9d08fe00394730f62388c72287b302f238d2114c7d50f9e1baa111c0070b8216bc2618aff098108562358ff481fb03f4149420183be40120ffc007076e0e94104820f0cfe0a4a07cd54700bb078c33c9024800f03e402e80071eda08fc7ef87d50fa21c747c38fe680bb078c00384330cfe1abc11f805d1efa3e043ea87d10e221c147c2405d83c6001c219867f0d5e1f543e8852f000e08fc11d82150446078c219867f0d0608a41c786af040207fc2648533006a409c78b805d010a20ac32ed305282e118480545339f3205bc78544c989923fd43948ffa8a634bcc32044c98faa16bc3e885bd08c214fc264852f8e521c74382902e89933e849de9540871f08a4111821501f2001c11d8fb71f763e440bd84611f7d08a6111821501f2001c11d81e30d0a10cc7ca8fd708d605ec7ed4223800e08fc0f182230d0610cc27180910906085400380f903c6088c341843304763e540b78f0702f605d47ed8ed30a624cda111c215000e08fc04881e30452088c35784332a6219741c787271f863c5c01a849d00ba471a1c7c07f0d5e51742718488844708a43678223042a03e4003823b047e3e547ef8f6d2a52245c982816f1e0e05ec0ba8fdb1da60e3c7db803528cd0e3e2e085af0a66518c9ff84c88453085407c800704760edc2e081e3071e109c02a86852a6210cc11382291f2a05bc783817b02ea3f6c769853326e6042498c93ff269239fca1d438f871e088c10a8007047614bc33f820103fe3e947e38f81206654a448b9305274619040b785091dce4ef478d452f871e03e400381e30866144e39a8f6c88671f543e9842929ad0e3e07c8007047e1f543e981e31fbe407c21486af0cfe196a111c007047e088c07c87d50b820ee42db85af03c60e3c39a868b1eda3e347c084290cfe1d021c7c0f9000e08fc3e98f7d1fbe407c39184290cfe01a481142238e5e1c9c7be421581f2001c11f80910faa1f4c0f18e491c6238f421486af042a196a07cc007047e024407c8e490e6638c210ac67f0e52393207cc007047e08547be823b1f421f543e980f9084e1a149cb902304460c6e0bd900a844711acaa240f9800e08fc10a80611f8600d404288292706088c811869310264e8475784cf01f23fd2111c7d50fa23e1a10ac0070faa1f4c3468215084e1a149cb822300131f543e7865f04ee0c6c38e8fff001240ba18dc7d50f9e3e040048f7084ef1cd438d8f84844709dc00382152a621ab4114822704461f543e98685084e4e5c3468915270621942a5891906ca0e3c0bd831a871f1a34030891527064e84432854b099e13440b78eb50efa3c7a18dc061010a00c418d8163021255042358ed886370c6c1c7901b08d6401a18dcf1108d63c2a13bc007042a1f543e98685084e4e5c11d82399eca1c747d44215800e08ec10a87331ec9085610a868d00c21f1411c803504ee0c6c70c81750a250c6e219831b04ee00d434680610f8a05d47078513903a001448b8915260a4e0c9d1937b10ca174427c8523091a17f486a44338d061f4c3e787710a12207497993a2847308547e7817b02ea05bc7df8ecf1e0614d499b42179f7e1e9c7e942158d1a0184003823b042a513c48a938310ca4e842a58f910faa1f440ba816f1d9e3c0c289807b02124f0c0b1832f1fee089c752870f09b23f2a10ac061006a43748ec40078122405c00382151e7a38b410b8f4308663d1c40e8917260a085400380911c5a085c7a190171e7a10cc7a382771e9e1ed47ae93a30a1224641b28238886710cc7a787b51eba1ebc7b0890f122e246498283652746) (q (ReplayFast.packedGroup 6 0x1c9c7e18f53006a19a424e830d270d085e18d800500ba407c05887351f010016002821681fb001407e805d042f3db405884e304461cbc3208fe281fb03f405880050a263f7a07ec0fd042e092c18d87d52a7640ba18dc0b109c6088c320424b8e3602c210bc0fd085202c42718223000e1f541db87d3075a078c80f8fc315fe19fc74184330cb63df424f8f530d4e408c16082a118c503f607e813b1f8603d475780fb1efa5144741413b8e4e02c207ec0b10e4e3922058c005016204ec3678479042e03f40808e4881fb017407e8e3c842f11e40588005042e3f7c35b800502761f543e88f6d0e2e1c147f3421780ba11e405882171f42118418d4217816211e402e8f7d2a7a408c7e182170496409c7a9805f237a1974437447981621c9409d4217800e1f4c3e7868328e6085a125c0070b6e16f4357863500fe50fc1a6931108c215ca09dc0050276092c7f1430da71e5432125c67f049504ee00387d50fa6078c214805d02763f0c80f8aff0cfe3a0c219865b1efa00ec7a986870d4e408c150814d08ca39220a6c05f224d04ee3ea87d1029a04ea114d3f125e64dda09dc13b1f961c747b4413b83c604ec77c952f0cfe10cca96413b80ba10a400387d50b820ee42db85af03c604ec7c08aff0cfe39c4219874100763cf423087b910e21f0209dc917260a001c38e902f15fe3a2c01d8461202a4e4c9f884c881631f543e78223016200147eb805d02763fd210bc7b508f100f63ea83b7075a1f44382870b0d520afa002c217000a088c3ea87cf007a47c47e3403d800a00f47e182170e4e3eea01ec679042e00147dd87d50fa6078c38a8fcb0d3a54fc32d4005842e088c00387d50fa6078c01e82290cf2001424e852e800b08a433c803d000a085c111800703c60c343d887b31fe205e47cc430d822a1f543e985af0f9e16f42a390030a3a14bc36a8caa845300f40028115042e088c00385af0f9e16f411486830a8e0c3439390030a3a32ac36a8c96861b3fd4813849d0a3a325a114c03d0cd2001401f82170446108400387d50fa61f3c3e881e304523fd424e8c9b13ce278c64e93870da2196c45987150d0e1c348118811272e1a947a9902b0eee504a114c03d0e4e00f410b813b8e523dc201ec21704461f543e7803d016347c47fd403d800a045410b82230886001c3ea87d303c600f475980b10d0604ec28b89ed0df104ee3ea87cf0dd64042058c005022a00f475982170446110c240847f0c8204ea01ec005042e088c2cb8229061a14c4058866d0a3a190480f813b007919063ea87cf23e114c608a8007074a16bc051849f0356325c08e8b56861b0014114830d103a14c405842298f6a083e00383a5075a1f3c3e8820e800b001c11494730b7a16bc00285970a7d02c6003903315fe3a3a01ec007007a2bfc7268061006a4722002c229042e00143208e4100c200d405895431fe902c69fc8007016114be4f3852e8c83001411482171ee2085c320800728e601441db83a50e1e3fd485480fb05251c3e7fd90030cda1a34a948917260a1c3c07d8e7c8e1f00ec4ab4641800e19fc29980b0841f10742cc864081630e942db83ad0b5e1f3c3e8841d141e1902002c007045251cc10b82230faa1f3c387849d093e001433c80b10dd604ee33c80070faa1f4c0f190331f0204ec32d86a30d3a3d5c193902e827727b423e8515202102c60288007215219e43ea87d303c600f457f8e4d006a4484817869d0cb600a40618132807b19e43ea87cf0dd63a1a002c49d093e1c44003947300a2085c2218483041e02c49b980fb1cea3a3c7418e670cda01ac01e871b000a39b409d8e8a800b3a0c72e84d1000902c624f800728e601440588645041a075406189f701ea3a0c72e84e500ce0012107c051000e083c33f80fb1d0d1c460038533061e19fc86f8e87018604d2387c70f042e088c3e88007193a1f3c64d85990ffa3262058c3b70b820224a1d80b101ea0282387c007042e088c4f384430faa1f4c0f1847f0cf214ba114c2170446110c0038ed90e221c3c1148c970e923b7c240851526ba3bb23a4c0070f9e326c3e887b51dda1d3463a859907021902387c2171db2088c2d785bd0a8e3acc34187b10e1e3b8a388c007093a127c7738aff1cc51c3e3ea87cf0e4e1bac7734229842e088c76c870f04523b7c38887b10e623b8a388c2171db2110c00387d50fa60e941d981e30642083c00b8047009a196c71184831cc6476c34e8eea8e1f001c1d285af0f9e0ecc2de867f0d063c647738eed0a8e127464b8c9b0e9a31d2114c2170886001c0f1857b045219e423f42298af6110c3ea87d30b6e16f4114856f1dde15344f886f9a9ca196a114c6f90a9e08a475d869b263e3b0237cc57b1d66110c3ea87d30b6e16f437c8571263e3b04387939f1dc6231c48c94208e1f1f543e9869f0cb627b43d285151dd91be64f8865b0d3e11fa114c7d30fa2152c2a78ebb263e3b04036822927424f94463832912321e8ca10869f1dc508a676c87d50fa2133c9768eea842f085c2bd82290886197e080848488f30c447598770842f08a437c821708f21d1c3e144798b321be423c4641a7aa190223cc007074a0eb43e787d127aa1074320431989ae08fe980861e842f0c6411482172016409c3d3902a842f0c6411f8663042e548a11fc6f906321f149e88917122a) (ReplayFast.packedGroup 6 0x11dc4c085c1023629a4356865d15711ab61e9837f01f310741d380f88cbb260408a85c1023629a4356849d90122c9a23bc9f70ea604543a78b05023e29a41ee87770dd227dc24e85ef034e194c32284770dd6391a23bcad90ca61914213865d0de6410c8429073093e11dc83e449d822a1d3c582811f14d20f743bb8ad90dd2194c32284270356074c06180ff1572287c37782cf09391dde2f680c503551d3e08a842d084e17a42a3874b0dd21da43a78a6906e21be60e98ab88dd327dc3a986e913ee1d4c0b48175023e29a4014801f0b221afc1c186f88ea710a421386bf09091d3e3d887b520dd1d2e213842d27491d2608a84270b82046c2a2876914d11d062f780ff0e230f940d5449da0c6418424e90688e1f0dcc84d46f9a31a071c0af46e98b2e2c12334c3d30cd11b6e2f58f308da31d8c358c3df06411ab6213842d0ede179c2a346838856109c37480c725f919ae3e781890bde4b62334c2db06e60c82330c3ff06b9197659386db143d19061c181f70645170608e8b04836703440d945b787aa0f4c5038a5514b61b6c4894513881639ea230c11d29e90c9e0488484849716dc00f842b084e10b412587cf0bc2144c23094770b7a082c2e28609064e07640ea86bf11e203ec98585c115c62c844e4898d158a2c4453a85d107de53a22e0c6410b82200c5584641900626922e0c3fd12a617045688a5f0c4f1764a7445c193ae1754a744327803e092c2f083270b7b16e47f7862a8a2717843e7842b085a144a193c7cf064d16262c484d9099e43a22c4d21109a243aa125c5c10fa2007c2de81d90b82182c31585df0bba10a401484270902024478e824b1cf227ec2e086271d42194c32286eb0b1219044048aa48c831b54273929f22a205b48d046278312178c10545c18b822ccc40481d9158917063fd880303b22afa2decfef064d16de2148427136212122d7c803131916264048aa08abf18242b745318bc250e2289c18b0a2505360a692368a5f18242b8451d8ffa2afa13ac66b04e91466304862a8a2718342e24433901a10ca264c145029226da25bc3691fa111863b0846088f30f5498b447386fe53ea238c46f1d1a2c9a237c801100e2cca235c801100e2ccc1258b1a88c3109c21693908867200456243b3960a2004588424b8c1e092a1d6caf910062a92193c42b085a0c9a1c7c429085a40e21b2c4e912e10c9e31386230b890c6e30881da861b0f548eb427787a6547a125c429085a091211cc8d10949088e1fc8217839a26f210ac84d11ca1482107c4e909d62b2a105c7d10c164b620ffc7470d9e028c74a40438086082a0a6d24f0aaa45fa09dd38f257503f636186c7058903ce31f86490ddd02c608f811b16b100f663b811d16a100be030803319d1002651681f10355001e02a80050efe533a002c7d30faa001421386852a6200bc01e80091fe2001c7cc8f7101e63fd4058939722dd02c6058845f02f63902058cf4b1fae47ac38e90070d4a3ffa003c03d005e00247f88007000a23fc17495310d0a0c4429990031db214647b880f31fea19848b786a70d521a947eb95390162401a079c0050d6e54c206fc7910add002600380050ed60edc1d2800928c612dc4e64009800e001447f8769007a001c00286850b5e16f400485330a86037a004c0050012037e2789462801300f40029531000e23fc174850908de11b422c80091c6a3e847ce8fad1f2a198403080b11f621a9411c4009800a54c407e86ad0d4a11b4237800901be3922004c00508de54c407e86ad0d4a116434386850276002448a870d01e63d1c7f389951ed903ce48a938301e63e1479e88130d6103ce48a806112320d94386803d2a4a0534a1980f2829b46f40bd8f4e827738c438e8e5081fb0014236800711fe4d3401ec20f005e001409d80fd007a1f5421387d30d0a4e5c38c8ffe827711ac00240fd800a54c401e86a3005e085201ec02f000a11ac01e87b71fe900f60178007000a11ac47f831120063d2c34285331db21984a8d891906ca11cc22d8e412a7246fa017c03d000a1a1421387d50fa600bc9cb8276805f00f413b8005005e11cc01e80fd0e6a3dda07ec0050d0a00bc23995310d4a00f4359800701fa053409d94730a661efa07ec005005e117c23995310d4a00f4359800711fe0ba41c780fc829b00140178473007a1acc28c838f27d504ee39a8ec481fb4fac33087351eda3cf47c6806d01631ce49fe93af0ea500f6017800508ea02c407a803c816302c47be40f98ed20c8202ec19103b500be01780052a62017407c8fdf1eda1a743918fe680bb00bc28980052a621a9c13b402f8faa001421387d30d0a00bc9cb95310d46017413b80b18e46408a017c0052a621a140178e311d3e1c8c724869d1ca100be05880052a62001c09d87350e460534811902f1eb61a7c57f80fd208200bc9c484712029053600295310d0e001c3e8869d203e3d4c57f8e83005e4f840a6413b80c202c40029531000e1f447c08f3d15fe39c4017813b1efa09dc04288290e1a542c385413b8d3a1c7c7c240fd9ce20c9c74540b1800a54c4393872f0e2a3df434e8f8480bb3e1438d8f7c800b001411180070c6a01fc357805d01fa020c05884e3075a0ecc09d9311091215842af85891e2e0d840b48ee300a20c3ca2a81fe827704ec10b4223842e001402e80fd0162))) (q (ReplayFast.packedGroup 6 0x201c4c38461161504ee2d48059885a109c21584c108d6125c264842901f603c4241805925264a1c923910720fe0b2c0338035010a20ac41493050e1a20e441680010552484202cc42700b20aa4000813b08e241c482291bb107111c6349800100c23d249c5808509b220ac87c9305107104ee214842724fa41d48808839008204ea02cc429084e016493e9075241648d488080350d2a019463340598992109c3d88471208a016482e4471806a11c23d8d20900b243e2238c0610d264e2c04286ff0b124294414446b8856109c261846b098910b621686530c8a1bbc48684c908e24ab438c92a488e32434216872509921c4c953442d83b211c40ec8025121a1ec435f801f0852194c32286ef099210b49ab949729e216a43d283b30ade27c42be929f0e264a82238c47100491ec60ec80250f6211c600f84708f63194c32286ef0f6253c2486c1d9041e0092477c7cf0fa2076423848d9818e130a24cc4f9023a126445148bd8c3e241c48492c310962364a6088bd12ed23664cd936d149922f6a60811f129e544c4b248b987021d8ca644871826e06aa436ca3529b11c3e1e9870e90cb160c230451d8a3a2ccc4058ac48a3b201428e44c99d4613241d142178856109c10b44c98b321322235c6530c8a11ac377485581a2028c081481d8bf6187a3f7c1150146065a365c3cd0d951cee2fc85fb1391195e1ec841c8c9b1b6448944c98496009400f8ea288d717ac37642178bda085a1d1c01f00490c660a4831880e305d488d401f80e2104416380711ce601c420886130ca61934014801f02c607143fb80e90e1101c600f8029103a057439d865700e2215423587d9101a29ec5588a51154a13241d1836d0b0213a43f7481d80e2194c3268029003e102c3c782c70fe6057c38487c5101a27823dac5cf0f691fbe42b88592586212c42289072982060430f896b022a172c1f2877715411f161be94a68e7710a4216860f0f1a15e2264c4c91516051c4cf465780e2185c23585f19c7e076a2dbc4e9135511ae403886487474db443683ef14f501c62028749080a074c39d841d07b201c4403898680e3005c01481d30262109c21680710746165c2a043a380e2173c202873b083a0f643ec85e5041e0e8c3da857b0b0211aa1d1c3d90b6e29ba038c4050e7610741ec86530c8a0f543768029003e0b1c0af877d03a6185c21380710be253fc3e28429084e15ec65c407180e2101439d841d07b2191432b877107460e843e88029003e0b1c0af877d0c9a4b643e2857b0f7a38cc3f78b728f8b201c3e2473b880a00a400f82c702be1df40e9838513e226444ee895313ae0fd42e794e880e31014329864d0852109c38487f300e21ebc3d689b10e7501c62028029003e0b1c0af877d03a6005c32686530e121fcc3a78645083a0f541ec8211103a1afc038486da6da137c5454865901a2afa42ac80d134920fe2e785c912ed20de20981da8a4700a400b8427085a179c3b0852290631044163481d932250bc4a989dd13e20fd4a7489d6902716a479848118f564daa3ecc5f70bf626aa3e2caf5152e29bc58589c30bee1ede08f95128f6b187c46c94c08f57215430f4783831217b496c477d88160dec3c7902122d51d4e1fc94e88e9f0f4c20286f88e930f4c37cc38108391bce2fd884925864db48b58a828dd3046c0c046ad8146538232ed36b091a035427291f88a6b14d40d54523916204c42a3449d911204da239cfc12536148a1c7d4d9028e3c921bfc25b01aa317210bc0c50985009610b898106fe0f940e98ab91c7e2224012437f842e260459388090df1088e273947e804b0f942f7838f0ca61914014801f002e009409b877703562b540618a1f0dde0b3c36c9136825b031409642178446085a193c8b10265085e0c8832706fe085c55c8809164e064419388b11d410c9e10b8ab910122c9c4018b2d0322085c55c838f0052007c19381db082239cc1aa82c71522444c0a48b14864f0dbc1b88a9114d20b6c3684223842e06444fb82230f5e0c9c24e8b2c864f085c4018ab8844710a421386bf064d085e32e8217164e0f642398a43044629a40c8838f0ca619340148017083a2bc438483ff0dfe04c4548836d2281085e578847314860e3c74e884925864dac10b447388e62cb45788401071e00a400f81cd137a1814356841d073e0f645938e9d10924b0c9b68a9126de057c31c89f68d5b0644111837f06d211cc5968af1080229a41c784290052007c163837b162a058c0e68a91029217f44de82d52a26445c2a68fa688e710040e689bd0c0e0ff4239865d870a27da239c22314d20e3c20e839f07b22c9c2ed94ef29d204f40a28b1512722a421bfc029002e04c2111c3d313ee0dfc98b8473165a27dc1bf83d303220e3c01480171486088c814841d152207341d389bd0c0e0514a778b27116204cc368447388e627da2e0c405058d11de0a29112871f0e3c23b449d8a36076a1c7c6f9071e17bc24e438f871e1acc08a8429084e1704582811f14d20f740d580ff01f6120a2e0c1d31572127408a842d084e1d842a3438f871e11de4c085c10b2e1d221c7c477022a1974582811f14d20f743bb8ad901f6074c0e381ab157226f42d485ef15e22c9c3e386ad162a10a4014801f085a16441c794928d5b18140c384f91262536232ec1150b2e1d2a23bc11513ee) (q (ReplayFast.packedGroup 6 0x79489483c9030a0b5400e82a708ee0a940ae9113028a052419a89c5139a26ca152c3e903ca44a4764840d0822070452490c9054a0a7c407893e88ef11dc2018411158111de00e802702ba444c0a289c5080a2682153c11b004e00544e481310656079c17b81e91d960eec1f48ec90792061416a864f0cb21fa440182a708ee3f3474e87fd1092213496181bf111e399417e874713b226b44dc8595258e1e8c3de49d983ca277489442a78656009c00a89c90262046c76481e52252079c17b81e91d960eec40183e90792061416a888913b21d1c3f185c70bc2227442492c3127a22540df8e65054e2776201840d038228bc15290c8854f0fa40f29129003a009c0ae89a11372444c20085f9066a0a9c4cb49d98792046c16a82fd1f3e222c55392c3080639944d64477803a009c55d840302ba11dc4df49d78c1e436a4e6c78d22890cae01389c905ee0074195815d06ba100c97187cf0fa20d741b68a7114d60eae0e887fd14c90d761b6836f149d0cae0138015139204c417b81e503ce07a41ae832b07760fa41b6836f149e100420184051452266453881450c0e3994887885d065a251488882a10fd90cae760832b1d750d760b5836d13920bdc4ae836f02f204744ea8a4f14ba0d749ab8a6b03ce07a478883bb080a1fec538435da6ae29ac2ca8a650ffa475c53842f7802a0074013818b03122724098835d02ba27341d582f7133225740a28efb1d6e05e408e8f0d0b2e297217bc027003a062c1ae815d03ca078c4eb8f3f1e4e3bec763833505ee3ebc7d587a522d9275e0f281e313ae0bbc778832b1e45275e75f832b1d6d0eae013835d002a06244e4813107562584525811b1d8e0dc420e8a76939b009c00a8189026225444ea89db02360db4763435d8756062c0f2801d004e07a41ae49c9802a009c0f481e3063e0c743b48132938707a40f1948f149526f60c487cf07ca4b8a4dbca05023625524d8c7ff13f926ae2fd86070c0a37e21aec35d134b4dd41af499f94d60dc455d499b85aa47a24cac5b726a526461b59364931b139c90b47cd843e4d2a0c7c18d031e00ac3e694c4930f0b1403482be930313043c9869d08fd16ee2ee84372616164c2dd854092ef1f1c2e988a092e3215c4258eb092d7099c8ea49658f161c0ca7344c989921fd24abd4b1122a137a107c25f041d254e12f9315041f0afc970820f0519253e2a1902d0a7d25262f794810eba1eac9f3493987de24c679281b4924b1774305892189ea18aa48bc3df0fc511ce2ea812108e516fe0a385be922b239442c490fa8220a5423f4231869608c2142c28505120eea486c5dd2a0218ac2d9902d0a8523be47787fb1006324a477ccb71012325245ec60b0e1520fe3f185a90b621fd49718414905b20b44068807192520b695e8cb28fb31d8c68647b18ed6421c26247ab87c64b3c79593070dbe1302264c6a5260e1b0c264479d8f1e18b23c9c6c30d4e13023c1c5f718751d9627c85f50ab114ee304853a8eaf17eca13861e809f013c51684410d021f9a3a5c6c50e77026c24a4017802e40ea379c017213d1a5600b911e8d27005c51c4683802e38aa335c01717a9196e00b8e168ca7005c3ab40dd802e0372322c01713b118a600b876481d7005c0754625802e31820d1c0170345188600b8e108c2b005c49245b7802e1e72233c01708cd105600b841480d3005c034433d802e0cf22d7c0170f25112e00b844a8a47005ca5f451d802e5002267c0172755132600b935e8983005c32d402b802e00aa235c60f0f1a1fc2230c109275110ce97c88aa885304740cb4077802e101c12f82db25a603b40c783b51f1600ac03b8fec875b0ebc1d0831c8747005c05a94308163005c05e9320807b02c401e424b849632a42c08ca68497160c2bf8cac80b351c402c420f802e19fc034420b80264f5a0d0c0e903b501666e3857f1b9900962c18cee803f23944674017802e007c0e781c708d60092014c0e9081a4c5200fc059003e009412586250c4200a202cc0170416162c00b8059049600940ed874b0342222428e420b802e016410785950415083e02c824b041700940ed86150cd61472014c4c90415005e26480170052092c3128621041728dc10540298746005e01480170866092c0ea86250c521884099820f075a16bc4018460875b016421484c1099e4b6476883ad1da9133e02c84291db23b4c1d6c4cf0759130626484c0841f00a400b813300b21324555896b041e0474260cee91dd64b62219c05908660092238c11d29a111be206910c88d7007c02c85230a39118608e8b1086cb182c3f8420f80b22b1437d8aa480b30764012801f00b2076401283650d06200410781cd0e762b8c4e4935726d2172c5888a9d0b061eac9b6420f80b20764012820f0d060d92213c3ff084d10b620286568767030c146405983b2009402c935706c901660ec8025003e016427883b288570f3475643b3839a194c32286ef03b200940e9883f00b2138c23783b308f6160c39d93691179109e1b991d286cb007c23742a987fa137a10bc3d9207d04ee20287f280b30764012801f00b2289c0ec880100490166216821700b210b423581d9004a13a405181cd06ca16dc2e783cd100e066c57a83d90de50166216846b014623bc0ec80250852109c09d878300b203ec0e685c70bca17ac24087d90af6) (ReplayFast.packedGroup 6 0x28ec5428acd04b64062137c187078e1f240f1826f145629f44b0825b22c602ac090884922e24232137c187078e1f240f182d5074a25645198fc1024202ac424908d04de423a1d2c2d5030e1f2497c82a790ae39920c7c02d07fe10142018a23140a264c5048a1712aa023e7e0805790924b0c732402d805a023c1c28057012a1f3c3e889f9030727f43fe89f2811f00b41d2841c80af00b41d286f8805b00540f3801d03d2008c01683d9137a0eec001808f0d9e1f94067402d830600b40f3801d03d2106c02b4183805a060c0f3801d03d2015e02b83ba830711b4153402d805a106c8e682a6805b00540f3801d03d20eec20e808f031e028c0c181890316005400e838506f60e044c7895113f2272c01689db13aa0f343e3846304b60fe442844ad81d20afa236c6bf22d90f5e89f916105e24492153c9f907ae25442ed83d313aa106c0e681d9131e27cc44e85fb10924b0c9b682a713b50cae0f381e907aa5234a4183ba85eb100c1ec92e28327195432787f503261fc2153c1e5003a009c0f483ff134a07940f4866083833d440cf93708327103c384409583aa0254153809503aa07640c9811b08d9064e0e082f4812b07540ec81cf012a07040c982f592e6259c4c185dd0b2a1ffc27a94391311064e0ea81d9039e0254013801502620704236819315762a9c4d08e9d10924b0c2ca82f506562ab43ce84df07fa2b020c9c1cf032620244df419387de0f240c98b070b2a0bd458b94d929d2215c2ec884b15b6065405185ba85eb177417a419387de073c3ff85db29d213d40c98b1d15f6182c23bc5dd0b2a18aa0c9c01d004e18242c7862b0b561774586879d0f1a064a236c1c1149e202453540958382009c00a8131012a259c1d5c8091305025604a8a4f13323ac442492c30756292c9b6860514ad0eae0e08a6b0f3a1ffc538409583820f247e088491096208c961889511560eac3a6899f157626fc1f78417012a1e7407bc803165d02564df83ef079206140f2801d004e0574549814505aa4db44538eb9221e06c41cd86050d32025407b43ab8c8e19640e085090ee2007401383ab02ba4474236814513222682236c1c114ee202454943ab8f3a0eac55d87fb15810eae1b8914306fa0bde4d889f8838316640e042a7823a047c4ae41c183aa070214cc1870c0a0bda0e0c1c1002a009c09883ab08ee11b415381d9154e11dc27a853105310a9e153857f07923ab442492c309ea178431585310be6182458e936d15122ba462b936b01a228f420394c4854f178400e85bd0f9e195401181d9095a182431582a709e61d1c24a92cb08e512b609081ad003a009c0af911b028e05145568a8906e244f41be89ee88db009c00a813108ee0eac0e0846d12e511de2f0847688db07644b383710bc2047c23689210be6182449c814712f111b62bf82f512f10eae1d581cf12950eae0138015026207040e783ab0bc2046c23689ad08ef1d842a182a7289111b62f082f5003a009c4d9815f0afe44f488d8149133a0df44c743ab839e0dc40ec89a0866313bc315432ba86a29da14cc8031619070614c81c103aa0da40f281e906621e541af8e6b06562662198c369149606f41ec835c86570a640e081d506d20e741f4833110924b0c1d581e50f3a1524538813d1f2507060e08a5d05320da40f2801d004e29840e78999065626f40eb83e902be0d742df944d14950cae4ae81c114ba0a641b4899906560cc442492c31252292c3ce82a914e10cc64ae81c114ba0a641b487cf03ce07a419883bb1d62293c1ff83ab837a292a198c5e1003a16f2195c39d077a0f6452783ef0656215c4258eac865718040f281e9125206d47178a4a83830a641b48015004e52d409881c085ef1234a0342998bc20054013832b0c5616cc14c8a5d0ec252d49d84299839e266417b8a61065614c453883fd053216fc3bc8a4b06fa2752195c1cf13320bdc53081470c02009c00e815f030e17843e780150cb2138c15386230ec2297409b850709f215fc787911b1e1a04742e2895d09160f94a4081ab0d9e12b405194a314a50bde2f082f58c122482153c5e10caa191c3ef92ef09e61bba152c7611dc90a6653085e1003a009c315860d1332057c2bf8147231507062f087610b2a15143e1854308da51220dec2f713920a641528a4f037a4b8c3e887cf05ea29c20dec2a7053227241528a4f12ba0cac01380150262104453887c9081a28a41f583c3030a07940de81c10756297408e8eb12252444c86488490662496a1d5c88905eb1ffc53542a793920a644ae82a50656009c00a813103ce00740f1815d133205148899169023a076c52e8595231605dc82980fb22ee0a3484a8273136d0a964e4829912ba0cac013801502620bdc0f3801d03d20a941dd8403080a05744cc8a71028a444c08e8a5d11121fec53542a5854a1f3c53587d1075629c2152c01d004e05744cc81451dfd0a661958027002a272409882f7054a0a9c4b3829925c61f443e7898913061ff40ec897c85330b540f2801d004e078c1f48403080210140ae894b12b226240c381451cca1f24889917322d2215c17a880f053245da153c2a50656009c17b81e7003a07a415383bb10062624208840f02ba252c4ac81451dfa0b34a8c42a78fa21f3c4c487ff13050a960f382f703d2009c00a89c902620cac08d8ecb0776)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1e4a195c01513010bde00a87aa85eb00544a44077802a01da058c01501610b2600a83a2802f005400b42a7802a1bca137c0150d2907f600a949a83d3005432d41e7802a194a06ec01501b9079600a864483c7005431440eb802a03aa0e8c0150c29072e00a85b6831f005420a4183802a16ba07bc015089502a600a8522812b005428e402b802a1302013c0150055008e142820c803b05b40bb9050802b009c00a826f03ce078c011801d051a0f8c1ae401d8046025401380f1003a0a9a04ac01504de079c0f183b2804f0bdc013402d8c124c42013c095002a09bc1ed81fc804700540f281e312c20e1405440158046277c07b8015004e060c4fc81cf038e0eac4a8818f07c60f7c739841913aa0e1c0168131023644b20c1c02313be03dc3eb880b039627ca011c0f700460bd41ea89f9031e07440c140f781ee1f3c0f489df065610140ec89fd100227ca0f4c1e90a9220344f941e9931e0fbc20980f703ce078c4de83b313960f040ea83ab081e102c4e88e3f0592544420b88a925864dac4f440f793f207a44ef80f7101607544f940f783d2277c4fc80f7101627ca0f4c9f903ce078c01183d5051e1b3c00181e903b2060a20cc9cb13be0b2420c89d092c3079c0f1941f0045152617b80f686ab1d8479c401d803a009c1aa81da89e70efc2a442a789e60a9c55a43ab875627ca1aec96106ba2ad21aac35507612586403880d1575072e0e580f692bb13ec2c385728d0710342dd46358c6a5352128c3d901b908ce95c82330fe1080e1018682808f0954023825092b30d5c1a883ba92ab0b84a4c486180fe2142299c6850a65052e0a588608f131e24171836092a716d42d993711c9e3d424a5c6bb1f8924fe2eb848d0b4d24ce1f294b28ceb19d433987de86a70a1c1418352925f004c00781629243063428e83b4923b2f7c4048bd8914f101c12f82bf04561f3c1f188a70a3a06347f248a787c61f3c203825f076a4d3c4a94765a27a05a483645bd8afa1d92142c005050910a62ea84288b6316c42de48a5874e3fa244fc2cb1e11214600289328557177415542a58bce0a9229dc5870a751186025846083eb19c40fa48238c0e530a1dbc3a9076d1d2e00290ce896712cc3a542ad878e0ab23e6c18d113d1e8e1e388a48e230f849c0466186da3e8a32cc3bf1f9118561bb86148cab54c4497464f87c62472310c37b20250ede1db86208c8f183c1ec84050991188e1718744899313249b3460d87ba1dda0f4c1e703d21f4420283ba8b771f3c9604595881e0eea1d9c3e1076507f632a864703ce078c14681fd29190cae19580228a930fbc96289288a8b0dac16a93428a270dac34844f3901a200456043ab900a27f217bd47701290bd60c587cf05e9064e1e185d9033103de0c983ab012a27241ce8809058e03da0c9c2f7075613cc04a8383136218240c944f389e60252283d4950c550bde1d5809507061e3417b43ab90120eac04a447189f211ca1d5cb1708e20eac0f2850707b6063c4df85450a92212496189290a262a4a2a4cadb0bb20f0c0f381e323be066a2a2c50707b6079c0f180c705190dd61ba87cc8a0f11c451082cf162e0074013879d02c62a4c1b7814922ee13ce1c189f888e3200c4048b2e88db182c50743a58bf64db21cdc2c9082d09be137846d03ca078c3d98a02831f062c0c742fb828a545a155c6090b0e18aa151c2ab054647fa137c46d00460e0c1be809505f6282c5278a77156a0f1c16a83a51342071c4b381852982208c20c8a2f04b60fcc1cd87c904de2b0220cc1e503ce103425643a5956a06b40ed875d100e2aea17dc02308da0e0c04a82fb03b61d74406835d90122c8a17dc46d07060254137880d054f200c594426f83ca007401381e306aa146c1d887ad01ea094a0dec7af0a35063e3e8841125c504e62f78710805b0d74525837114ed008e0118381027200b41ce83ff037904e6016802307fe101454c82e9073a0e044e18a930ffa2a340eb89c8804704e40168403031e10044cb8993004626641ff898f004e00740ae82cb08060ffc4ce836d03ca10648fd916d22ee489419a87a5244d063e0c7802d080a0ffc54c839d083206f60e981bc831f008c0168401031e28041ff8401145628a43e4818708060074013815d028a09bc42b8f7284df0ffc2008a2b06da0b541e383e9111a203c17d841922ed063e137884b0f92061c01683ff07d20a9c0c78a21279a29aa0c7c09510964d5c0e9818f14ca25f47e08b00831f212c3e48187005a0fa40c783a5279a29721d2c5c9074a11c44ae42a79526292c9ab8a851f82074c4b0426f805a0ffc42b936b054e29fa011c02d08020ffc202840307d2008c09c8a21165e29ac4df8a93074a291209cc139005a10041ff840507d21f1c13781870bf613cc5388a23153229241e5825b05aa203c42b936c89e71ff409c426f827200b420284030ffa271209cc095005a10041ff840508060fa450d8b2913722a3451f83a514c9015e2ed889c80471d1c3ae8015004600b41ce87e30bd6033c2e3802726ae04e420083ff080a100c1f4818f00ae29c454c89c514922b7c4c48b0d078e0b540c3825b22c602ac09088491cc206fa02bc027002a04e413789991496294c4ae80ab00ae5382137c7c9078e09bc4d389ad133a265c4a5916305aa096c75e426f878e1f240c3826f12e6) (ReplayFast.packedGroup 6 0x52043ae88890d9e1d1c00486950c6e002c589823915f918de24b86950382107c212842316562c3c11cc51f09d608e4473400b8eaa19ec31d841f001618dc210878d08d60d7419e928124fe481c3bd822f125a497c43a832d27e50e660e0897f07320e4c4bd88f30b82262a479c1c1100225fa44dc421084613a426d479390161ff44d1851b15851a560e086951606174456b46958b92172c56740e181ca03840134647901a2aa228cc41f084a108c2e487928727191c4998393028e052428c8975129a258c34a896926ae261473987fd13151a561c981470a3225340a4896312662014739898a8a33071c32389330726074c0a389a310161a544e044a796121ff458743939266191c1c981d30c8e24cc28c8393094e1a561f281c7111226ba253c979101625b21c9c51912ea0e4c1ccc80d12d10e4e4a6869512fa262c3098403084210942fa855911e6226c9ab8e732a2a26144b187730f8e129c1c9839913360cec4af836929f125f69ab87fd13091a562e689808a33108421285f50ab223cc42f81870d2a06d41ca85190b9a25f44ba898392d226069ab898492fb25f40e98aa892fb074ca5a8abc92ef13a45514933838225fc0e08933038e26ea499c1c10d2a2542476c27305f1013e1f285ef009e04e402981f1088219f4499464791da070432389bb12df071c4bf48ed900223b230ac3770c2925b60e389a291db191c4bb898b038225fc2e485f50c8e253420f84250842146c3b9941511da207c471890b0a42187c08f895f12fa26141ef8d7512da13944b7497d838225fc40581cd12d125de4bb8979038e07044dd880b03a6268a4bcc9c103822c940e4880d157925de4bb8979038e271a4bcc5c90bea107c212875d1e5a1d1c28f88e31212187c27489a892ef07045958f2d1375191e0e084250846061c34a8601028e191c479881f10be06d41ca88fd0b9225ce4bf895183a62ada00fc41f084a108c00f438b884a108421185fd09b60e2c2ab44a7884a10844a8401f8ba2129c00f852092e30fe40eb4967a6de29e24b0ce9d0bb6516228cc425084214624aec60912b925462d7946e9293181c4514793a1aa148234ac6010c8e4d8ca6c459d87860dc496f889c83af03542ce41c18d2a075c0e081cf1006271a34ac4f503ae07040e786950a621e4a34ac1c103aa25340eb857b0b261a544d74921829219623c9c809138111ce3a384728de717843154695883e109432dc5d5023a085475845198b5e23b42ac41d783b207040e789a2838314640eb81c10b3213d4298865a8a3307042cc85190bc713d4298459d8842108c302932d036d14661f784f503ae07042f085990b3a137c28c8b1e8b3b075c0ea898b078613d40e085e10b32215c4258eb1161e18ac458895314e62b8408d819283af13d42cc81c10bc218ac304860707fa07542ce81d70baa25ec26f857f0f25075e2cc81d903821784315860907fa075c42492c309be200c55741d783aa07640eb86950bc6200c4b4469590062a7a2f1c5990382178431581d908aa178c4a983c3079a28322f1c1d910062aa22cec59903aa07640e085e10c5618240eb860707fa1f240c384250846228c2d3884910be167422a85e309be2abc4bd8a1915fa0f044a945e38f92061c21284230c0e169c42f88a310920ff42f0862b0c12137c5578eb112f5167626f8ad283af07042f0859909ea18ac30488030382181c1fe84210846075c37d84e709b6236c42f81b5028e076455741d795d6181c1fe87c9028e229c2ec85d112de52d457241c189ea16742cc86951242075c2ee862b0b6616d430585e30bb6175c4c581c115c1178e34a89210b3216740eb85dd0c56182c58f81470be61f1c45383ef0cb5075e3e38187084a108c0eb85e315fa25ec2e986511092228c3028aea8bc71f1c0c38425084618040a385e3161e25d42ed88a3114e21241fa879d1291178e3008187084a108c2bf89770de5075e3e385e303ae18ac2f9860b161e2c7c56185d3028e0fbc45349218ff6167234ac5990c1218ac2f185c70b560aac304859d0f8e16640c384250846248434a88a30b4e212442f936d12921e542b9813d1ee62c3c328898a9293258c3288a86924318242ce87c70b321704163878d07d215cc09e88a70c0a202455148a7830e109421185a710cf217c0da459d8b32061c212859d1632182427a862b0556177c2f18b0915ba261408e81d9157a064c424885325862bcc30284b926da1f2454a936f16611eae30387ec8b3b1674598860b0b3213d40ec862b157a07542ee94d9130a25c4584459d828e18042cc81870c2e109421084230f920ff426f885710b6216442585af1042207c2e3855d0c8e1fac2bf8af309b62c24271859d0c5607544c283c30bb2254c56e479390b2207c32340a78122029a379c8ed0c8d0cc62ef83308d6325dc42b46958c0a181c57b465b83b22b0a329c4250842053c2ac88f310be24a2323c4250842051c2ac459d964a076455e452987a64e72292c5250b3a14a2322c3df0ec6390a314c19f268204da30ac2db0d6116de44e8e89133516be21184251141152620394a08a471b74015451d97561fec5d644c9880e0de4a504415880a0f642f584148983031c712425181d20b0a0f9c86703e5005600a8250889700544534419802a248220ac01509910eae00a8646874700544ca435d802a)) (q (ReplayFast.packedGroup 6 0x23941cc41c18f221e1c015404f822a0a92005c1c100162adc027880316550dce367901c83970dcc79b406f80120614212842312c1002e0e0804f1656002c3fd8b248017070400593571605002e00481c10baa013c59587c9001621240e689bb0c0e0ff432888a7164a05149b48a8e801707040278b2b0cbe002a027c1c103962c0c0378b130afe07040278b2507162adc20283d90df207042398a8f03962c0c0378b130012299c7e0940d15de212427089ba88e707040278b2507162adc1ec81cb1606002421286451c8611cc533438b83820e2c4dd83ef00de2c4c30081cb1606013c59280090a022a3c3228a6715de3f0442492c3095606d2280c1c100de2c4c1c589bb0c02072c581857f0ca50e2e0e0850115ae070457787f70dee146c273838a8a0307040278b251ce62a3c3fb851b03962c0c00485eb206a3cc40c78a670d864e344c8438b838201bc5898aef0ee6072c581857f07150e8e079940a839707040278b2526ae2adc44483e3143a0b3c1ce8761073e4d642f38f3114ce40740378b1300120e8c4dd83ef09e62a3c3c793d315de227c52081cb03ca2b5c7aa83690d210e8e0e0804f164a4d5c55b888907c6287416785e71e62299c00482a71ce62b5c54783eb0a25072e2f387e30fbe0e7c37186dd03960e8c9d981e489c317f421284210846224c4758559027a0ec42ab80d10ee62844270406f8f1a183c0e087f5073a103c520806f0382146c4dd804f164a1f8c2f58ad703822bbc273897080df07040378b0300121e3430787f5080a2adc9b78a8f009e2c943a389910ec6299a037c1c10f1a183c3fa839d009e2224592404f83822bbc03784110c261fd499387730f1a1bdc0278b1280df07044dd8aef038201bc55b83ef0012176c3e38185084a108c30288a1114e215c255d36b1482103c09e81c1058e2c4c0a78a8f0f1e1f144fa406f8012176c3eb87c7030a0704212842108461704589806f1376180445188fb11422124410885715de118c494936b01462a3c5208f1d0f1e0dec9e9816508f216d437b8a1d09b620f42718ad709864efc26342b18dfe0fe4158406f8382170458987f70a361bdc3b98aef009f00242ed87c7030a109421084230bfa23ec0278821027a386c270404f8012176c3e38185084a108421191ec801707344dd40098382002c004806f1606013c2bf8b12809f002c0e0804f164a12ac59587ff12e512ae0e0800b009e2c942e08500809f0704005806f160625fc004857b0bde0f94027857f16261ddc2788f3101ba1adc3c8845108fe470c2ba404f8382002c32389bb030e01bc581897f083e1094210842315ae1a540278741162618043bd8b2b0eba520425587550ebe4b0c4518fb506ba4f4c4948a8e8ef70704005806f1606191c4dd869515ae25fc32f84aa8e8301bc34a800b03822b5c32389bb160625fc25588930cbe2cac163846b081e2bbc37b8a410c0a03544c6465f830e109421187c9129112aea4086cf0eba1d1c20f84250846232c47084ab0a4e028c08a81388c8f0704005896e8c3b20942a2461b87c2030c0d5450190122ada037c1c1001625fc03789508727184405481c480df002c0e0806f10122c92037c1c1001652d44bf400b801600242bd85830b0225d44bd84fb00de262c2e089d712d20e4c40589848727179c3b08f31129d01be00580090b0625d440287fd1305002e00583930012074c40285831551002e1c980090016160c587400b8012002c1c9881d00de091425ac5830b022bf2195caeb0afa2b92122d48108a203fe1f2846b01ba1b0c17a406f87ca17bc2bd806f1e623cb4a40877b01fe013c25a8a2d01ba1adc09c878b0f82121c3cb93490b5e042c048838708164f4c354836681ff17ec0c3875d0e8e107c212842108463ed430d861d114649f447080ff0272045429385af0c8d01be122860f0af601bc02785010eba5204163846b0ebe103c361832b1256197a122c60f0af6140c122406f8bde183c1f2857b1e621e3479680dd1e3a15d435b815d27b201bc09b8741090d20765988b090afa20721c9c00b00120e4ca5a8b310b022076406863a8727002ca5a83928f2710dc27885ad09850e4e40283928b5f160c2c08b0f0b822bf20e4c4250846271c54d818728824db2005c7fd001216bc2c0800b138e26d42e0878d0f25002e0e487fd00160724004858108220b1c4058aae8b9b10441638aea8b5f202c2fd87c70b9a061c2d7885703a62b0c2c0936d12ce2aba3bdc9b50afa26ba31bcaaf0afa2aa21ccc41f084a172429040098012200400483990382074c4018ab68727074c55e42398dee226c551400987320e4c0e08009047218dc31d88071626170455b463b9632170455e4637901207044068b2484730e4c0e08b2b0732002459881d30017202c56140098012002c0e98ac2801707044068b2a80130704004800b101a2c4a005c75d29020f9444485ef1e621f3c0c4800b0c1e013c516833f0272140c9a4400987ca222400481c1103a08e42e4869516261dec55b423987ca222440e875d0e8e070420f84250a3e2384449823908d6170431b86f7156e17dc44d42398eba1d1c212841f07ca222440e851f11c6242479681c1162618ec11c481d959e2bf4554877b8c1e105231dc4e90c6e074c55746378b822a8a11cc81d136900261f285ef0382107c2128423092e) (q (ReplayFast.packedGroup 6 0x183c9b7878d058e0e74a359481048a38fc07f80f3018626d62c882e4936717dc2fd8c2090cb172c43249b1907a227466040df901a037c418896e8727104405f80b301e20e4a06fc1c701be20044188db881bf20c406f89af90023482432c0ab10c9037e41880df135b20045d640df906226b406f86cb1002338a4d6c8011b85037e1f188311112037c2c189639002372a06fc8310dfe0f8c44485f70b96187c48389091096037c400896281bf34a4798896d0b56224c24685f70c22136c221859101bd233e25588ce935304746aa49a78b221ee24d2c8011b71268e1f583ed1a2107a624994d280a307a409c404d842201440268138847f160c11f49a1809211024cfc67b064921c69b68d12889f1a6c22742e58aea15bc9ec84fb10e1032e12f80cb04be4ba411081e505ca02ea4cec07526351a7e0b7919c88a3114434f857492a30ebc08984ce8e13502c38443ad83ee0eb496e470992a21c222b8c79b0055114e9da85708103114c0404999852625d4375495582aa25524cbc2532a3a4c724cac7c308fe26442434993900e34924c8c04929b5263e40394f69317509482f817b02f241224c4c63f22c92616832817320a11ca69dc8717254a1c7495647178e2e1ca49534983831a4ce24c0d0e1052125fe0fb8e0d25b925f64038dac92f7201c4008e0492f3453483c8169233925de4008be0838307043e04975852619fc146497385ca1b9a457c8af082d0bb616a811b05d910c624680d5086125be4068801100e375a368c76312de1b424b8c47f0092121a4b7cf7926e525b6372847a92d313ec2b7807d27d9259e2e785c91749258e6e58d5d1f822eb24b0cd7f1c0a3f045e8468384be1a0a4afc7710f7124460c68f288177244405d802692b7121c24086770881254613182928b2b1f4412f859482b7056c0aa8026929b16ac86c46e78dce1b8401549119222009a4a5c3250f520c72349c9d30d2525263dc83130f810c1e002830690e316ac281887092671adc35d802a925b0dbc1b88d4e9223133ca1b40c98042140c87140b7816e032247dc5c90b963782479c80111cf201c62748cf9182113209bc01b001e04da453c18904be18a408585ba913720046ff48758e8e1512412c4ef086e164c240481da5860efc1b8895a90370f8c44448178bb2167240ac121057d203e795818e9017063ca7340c98192009a402c2e1004d1ff61f2875d206a03743aa87fc8fff3cac17b92cf0ffb07943c594e68f8b227c6de47879006379a3bdc78503c912761f28e3f09391d0608f81808df3044478946e58dca1b7c015465f901a197a34ac37d0ec6244232fc8011ba1194e37f898c8c8f252c0c7463d8876131230cc5fb0c3118ee25a84e08c6f20045e546198bee30d22e6c801196116be4018bca8aaf200c624451987e20fbc6244501900637fa004c00910350036004800c89c3002431e44b58012205a255c0091029129e302842488e70514a77446d87aa45aa22bc11b023a35b2213c5d30e9a4baa212c3f5028a0474a7744238bbe13bc236442183ae36f220fc37118f10e664008cf487172004624432b900e3822171d41b29810a963028df2847f05143ab423990ae216440788992679075e30281c881f30e0407c41c98dfe03549b5932b1319058e734936c8243043c03d816281ef1a94a05847a80df1aac22b401f8f2a109a005c7691e710026090801f01ee002c0eb84a704722cc411f87c70012002c2e789c70bf601bc0e48115023629cc3b48668847f0734090423981ee002c09087fd047e214c0058009298229b42128423297a215c3878a95039a39944e041d78012002c2e78185084a108c11c87c90bf2228c470858303ad08e607b801f00122cc411c88e910a6194211cc01f01ee2cc43e380090472047403742398016002430c81d681ef048400f80f7109a214c472823f26ae2c3c00585af047108fe004800b0b9e061421284230f9217e42d340f782424d5c00f800b01ee200458740f78242007c004800b0b9e107c2118fc101ee29cc23d83811e621d8c36785eb15c220f45128f2b0dbe13ac25288cf11ca08e42bd857d0f7a070458f42398012002c0ebc11d073103de00585830012002c2fc81850f9203da090c01f0716002c4008ac281ef047428c401f8716007c2e082c709560fa420784e11462075c551401f8016201c1c5800904721014090863b26ae2bf411f82a51e6211ec1c08763197616a42f580f70cfe2b4c795832309d6286408a80ab003d08fe1c5800b100e08e4090823f0c7504861c5800b100e1604090423fa6ae12d2090c239001608fc27584e915e64d5c5648ae50bd604847988a58847f08e428084730012002c2e78425084208fc30f8773120e04eca8a889311d61bdc2d985a9113615641958af3027a2a041719497206e0dec289c33d06c508e628084730012002c2e78aaf1346138428986530c3e29e448393d3112608e2289caaf0b02002a280c4730012002c2e7841f0846146c3b981cd155e2af4270823f0c6e179c80e82a70c9e1b3c54f8a0d2a421292270c977001508fe004800b0b9e1094210823f282911ce239800a8957170441889a288e717d42fd85f70b9a268c2e089b48657002c5518aeb13522bcc32993570655115e988845700f20ec2171c2e329990e2e406800a854b2bf45318121801600247e08121109a) (ReplayFast.packedGroup 6 0x17dc4f948e783ce26ca272c1870bea172c24684e50c3e1d5c48383951126239a502ca051679285e0a48147182126ce2cb87b8902326cc2e58c251b7a346c272881093e72e9c6ab89f31b791de63bc85be893323940c284988dcb1b945f6470f8b02172c6278bd11bf6051c272870e942321744a28f3a81f3187c3ab80f907ea2e7a507d36d288a137a506c7691fe51c3e3ab87b507fa0fd43878dac941722c45f34a09900e338222bc4571712047c5df43b98b96241c1dc92c3168e0e945cc4a0787b61f443b1847b1e561b7c41f4a0585a2305a501c14513890b460c284f91d5a10a408e82d094032f2444e8d7686470e0c19149fd926e0ddc36393291c1918563b1861485a314841c682d093df047c4e349d5893614823f7c58121410c8e0fb897f0fde0c8a07cc9091096227407c8c0e937b201c6d248e791ce136a4ddc8071be9239e2a988a2877324244ea88e680ef07441dc8076804b0dc44de401f901a007ca558025137626924dec36f1a8526ee0e6801f080200942e08801186619443a4935726d235946f089db1b29244e5d7858313dd15b641889cc804b009400f840d01d23b840ab8153038e15b430b94ab139a26ec4be8801101a1b646e18913175926ee98a809507c64b9c107456d839a00922b0c56d0ac21ee23a0c36d0e8117e62fb85f91b85081e3548ee102a6055c1f192e7040d25f6400880d19c52296400897c8367087ca53835f027a06cc4524025803e52ac4de80250c2e27f44db89cd0bf60f94444880d0b9626ea4fec025120e4b0c4db880d0bf64db44fe89ff900236324fec01f1002201464a49fb87c2030c97086eb13ef0f8412f80c312e904ae12f83b2824b04ac09288a781c6039c013480586fa087c80b45bb8b760f943e784070312030c96988a7027116ee203818904be112c2dd868901c6039c40249bd804a51aa4dbc80d136d26ee2758801137901de1bb8076886326ec5d6402583a6007c20088070b821d2421889f726ae00944008b4c804b200462184eb004927de4008c4e886310043a485c10bf610c44fa935726d22004a3d8b9f171e1edc5e249f590022f42218c5fb08021d242e085cb13ea4d5c9b4880108620fd46a78da109d6279a4fac5fb08021d242e088011afe13aca6087b5109215ec961936d1b5a1e5497b898e93e31edc5cf49dd96b2276e2fd89f093ab241c48492c310964db444e883d197d25b648389092586212c9b6889d1a9924fe44e883d199900962c1802491cf212c4384885828a0fd44734871913a20f45f1470f8e1e35fa3c1c14507ea271207cc90712124b0c425936d113a353a06fc2cb04b60fe424686ff1109007e06f85c1003e03e44008d2681f3007c06f8783100213ac9ab8d35127e160c2e581cd01f22ff23c1c01f054720044038d3e81f317ec30f87b5120e3424961870f10e1007e00f80df03a6278200fc0df0b82007c07c880101be277c9ab8de107f215bc15189dc8adf13a46ed42a38b0617ec3ab87b5028a35943878d94803f037c2e080f91002037c00f84eb0ade0734151456f832215bc2bc81cd13a915e679885a90b560e04694876326ae0f644b687490f220e9c3dd86d10d4215e22b7d3570ade160c0e68c428adf0734012cc0f0f061ed200fc0df01f24d5c40083f913ee38fc275802528f61d5c09e8145003e27d2012c9db1a524d5c2bd856f0d961e444b6802493b70fe42fd87570c3e04f40a2890725864dac00f89da93ef03e440080df13f613ac1fc935713ee1d5c0e9947a93ef05144fb49fba6ae0fe49b484318bf627ec2c18da1086235ca4fdc4eb0bf61d5c3da81451a9d27de9b489f583a62e7a473c11d126119464038dec81f3239c40080df0b8237b40e98bb713be0fe42fd86511b2a4db40a2885729de212c08d80f907a63592328c3ff0f2a0dec8b5870f073e27d46b240f9a982194474e8d651bc2045407c48e79002037c2e089f7039a239a4fbc0df100227da4fcc83d015609fa4fbc5c1100e075c6fd49f586c2046c09e94ee93e713943da465d8bf619724f8c5830f6d27be5c187b7172527b60fb88b893d321247e049e78b061ed24f0c9e12859278e2748c2c93c34d5ca2549df839a30ca4eec1d3176d276e4008d9a927f074c5be46e5907a2d2a151c1d3169900be332802e854324fc15190ef054243a211ac6a90469091e12380008adf1d8c1c087bc840f025437282930522098c26782070055114e229856e93b32fbc41e8b4c93ab1b2c5f749d197ee1bec5fe493fa48e484414f91068f2717943c947178f8e24fa011c67f00450d4e0028352862b1cbc38b42ed87920bb2183c315060d14a61ff8528939b25bc9b049cb86a24e12430c77f10c108c6120823086eb101c1ba49c986d654624e3c58123c101de1ed807681bf203406f49c5823653ba4e0c0091191037e06f80ff89d213ac6d740df901a03fc06f8d1517ea27044e1c8071a3d27062e589af26de342c1fa81450eae160c68c8889073a0b1a07fc80d01fd10c68f7936c81ff03fc4b780ff01be183c3c69323137210c44dfc8071b6d26e64038dc081ff03fc4dc88011b72075c6e149bda8d2187a4ddc83d19c526e607f83f926de0b1c1ce8889291626e46c0823f1b6126e63c6860f07f210c4163839d11124dbc4dc85831b7526e63ab81451b0503fe06f80ff136f200461540ff81be)))) (q (q (ReplayFast.packedGroup 6 0xe642d284eb0822146c3b9880d0b9e16046c081490ab635444588a071b62335c26b8f6b085519364068ba087333c742f985f70b021694322880d073235422fbc80d1b65169640689be8ab7227442688450c76086c6c044eb877251aa223c1470add0ee62ad8499080a03e400f81cd26ae27842e585a50bea160410b874f09d6129464184470c76300c1fa83b9126116965d88c2f1bba17ec2c183b90b49172e236893e8b4b30bc6c788851bb9156e0e68499080a1d2400f80f90ab61604a1685cb029217dc2d2863b86da15ba2e5c0f90b96201c6c945cb803e03e424c855b285a172c2fbc8071769172e2d2878f0b0217d444e87b51092278c9618753120203444c993cb100e326a2d2c8071ac515be50d889c8ab7201c6f244eb92262d02252c149028e304a223c11b023a357a222c445088e18ea24cc0f9100212644068db88933200407c801f1bce12646ca865113be4d5c47d81490b020fd42b78756893303e440093690ca110c67b7876f0d8e0c7c14293288737506c215438b8932212207cc80d01f10c8e1b883bf082d0c661b883bf115d0b461e083ed0735086e1b886e881f3086c0e380f88437086c07c801f06460c6440084eb0b960e2c28d877305a22d9c5d38e730db217d42c08b910c3e05244838909121623ac46688451cde156c5d285a509ee22c42f38761094a2e04217836d259a151a168c4eb0b9619342fa85810c3e241c484884b11c626c441e82d11162336a1c5c5cb071652dca79843086330c8c10d80f9003e13ac40083e30b9617dc5d68ba71ce6222428d85f50b022e445d28773063117de1f185cb0dde104432785e728e217dc2fa861f0f6a241c484884b11c60b44503870e8bef281c2fb46ef8b960e2ca5b865f0c3e22244838909141e372a1ccc0ff0f690c8e10d85cb003e1b942fa858109ca0c8c504883d109624241cc44e5900e2eaa191c0f90436185c4e6851b0ee6007c37285810bea39cc2e584eb100e187c5d58d8b120e24243da814911d6212c6ad8e6f1b921da4191882c8953212447584d6893323ac73742e390921264426421b839a03e617184e503a61d743a383e50b96007c07c8c2509d617d42c0861f1c7e22244848c011136308a07cc0f905c613940e994810eba19ec36783e503121f442e5801f0bf6204437786c70d8613ac4098581028e187c3ab890712120fa447588cd0fe60eec3b9855b0b4a12a4051813927a6086a409c3e51c7e22249e98d571b8a276c6c348118bf603e417184e503a61d743a385ef0b96007c275881b1c7e1ffca3888110c3e051c484875711c60fe468c930f19f9139617180f90b96007c0e986e5264617d42c0814709d6201c30f8757120e0fe41fa88eb1a3e362c3c793d31b821bdc380870309ca135c6e488e703c64704499439981fe187a171c0f90c2e0e6417181da8c9b33743268dbc8e1f206c6aa42e38b96007c38782e309d621c45a385f50b024d5c49f861f168a2cf4483890b09f2052447588450ab61d043b98b3b10265452438c4eb0b9625b42fa85810c3e241c484884b11c621c441e82d1141525b65f4864d18690b8e00f870f0b96061c2fd82e30b02051c275861f0eae241c4848389072a0fd44259357127e25b45cb8b9509f21234451496d907a3ab466943b986d210b2171c01f0e1e10142759357127e1d242fd85cb07720b8c30f8583177d24fe1ec8f1d1c864f4c2d4875f2852525a387c405085a0da4387893f09d6281c2c085cb0bea187c48588451212238c4258907103611b45028149030225b459d811f168925b62c085cb0bea187c48488e31096241c3da82d1180d24fe5a384eb140e206c6048c3d0c32279a387c42d06d210142e585fb0e1e16040a384eb0c3e1d5c485838907ea21143f7846d140e206c49f8b7f023e2e5a49fc7b52a2e351a387c4050b9613ac503881b08da0b8c5cc8b8913b62efa171c70f0b0636746b682e307491c3e2fd861f0f6a241c6a492c307490e6607c839928d51b964038dce87331c3c378801f073216042fa85cb127e26cc40386e4927f0e6427581470b0217d420285cb0c3e1d5c48483f51096201c4b68749127d25b65b78b9d0db21e3c9e981c3177a1bdc272470f803e0e642c085f50b9611b43a7870f12da26ce425890909d6187a4b6c807181a53045a5470f8b0217d42e5814709d61d5c30f83f907ea201c5ce896d04ee34421ccc405073226ec4038bc90c9a33ca1ccc8650b9611b43a4870f28360e62432c807188d1c3e2fd936d13790e664038a0081f3007c38780f90bde0f943ae8747073220040e988891e6213ac432489b91c64c3a432cdcb13de35721ccc1d30cbd03e600f870f0716537407c839909d6172c400861f1212212c21889d907b2051c4d94399a9ba197c1cc83d91112226c31b84eb10c903e600f870f071613ac07c4a1b82363c821c5c5810b06197c9ab889a81f353742e5838b01f226dc9ab8801169a310c30f89071212283e42588e305a103e62e581470c3e1d5c483890907120ff41fa92c31096286c6c680f904ee283a50dc3e3111211b46e58ead17590e2ea6e865f08da187c48392c314320e941c54a199002369a387c617139a074c00f832b29ba1c3a4f9c801100e37ea387c6170e1e27324d9c75707d245ac3a480f88e1f2004403870e81f31d5c1fe80f88657200419545f79b7a) (q (ReplayFast.packedGroup 6 0x63ca05848f0fbe1ea439e87a7076203d44c542d184362d3c16780511cae02f45d98d911a4606141b7802505a20b96455884b1d6222c46ef421b855a02f417285eb1e62014472b82ad017a0b94180833d0bd63ff4128821b06b6187210dc8ab10963ac4289876104360d6e1f88cb484a303a410f84d32796094413392ec8437387408d88ab109606540518eb10a2622b44228371030a0b3c12282d31006086c96b8cb4867b03a41d884091aea146c1d0835b057d0c0615680bd00a20b942f583010fce0fb430e88ab10963ff419e8eb11162144e4018e02867b0c0415680bd00a20b942f58e1d06e21f9c1f6861d1156212c454887d04b610241678e571ffa0614758811b048a0b4c4018df91c061bfc1578213206a407436e8183256a32d210dc13d043615ec3c943019ce60ab217ec3df1ae90b967399088854b046c16a8244804b2ecc6b080251b22046c19182d505490ab60288836854b091445542798b46302a138d0a3059e105c4018810848b22344258199032a0be417e85a104f209c415641ed81aa1bfc5239487279d078630082a4836f2de444f8bba828731ac44f8ca08173103c81a80b901ba0e7c0a181e512d600aa0a1c75526b102e63248703101502b6205878f1c861e249e98513260d0146028825d00a20f9405e8ce5038e2fac3bb8115018a02b4678860f266202e466a836f028a24e42bd8e3f0f1a091417240b980a202f467281c717d602b49b78cf0815b0fbc26f92c311521ff471f8cbd199601a6166832280a302f4034833d038e25b42f781c72812187445492c300a226ac9b68fb880a317bc1f281c72812187445588a925861ddc06289ab036e06d4068813d028604fc41f87e701720454167819129021d743678747015a387416d80510626510a056c371111a0f04442830128f207840f68093001a20cc056483f913e200c6fc47e7900634f230ec2cf0646200c7988d7c867b01a405e908880d30b3c1e083e5038e01a45f9833d0eee045430e8c1906de105c455888d1c7e1d7443a8c0a8c5f34ac62281810afe222461f461d87ca0cf43bb8115038e01a45f982cf07821ff471f875d0b461d1c44282d51a1e227c6cb433d838e01a45f982cf078202f46188d9106de105c45492c326da18146ec406984320cf49b783e50eee045420581c7059e0f043fe8e3f11121e3c7218bf929024f4c81a8c0b026e1d1c3aa83ed00d2187219ec3e504321ddc08a840b038e0b3c1e083ef0ffa38fc444878f26de390ca4093d30b4604dc3a38755067a18769e1888505a60d9a2d1cd05113e35a210cd3e927a502f605e821916da176412e8b6d1cae20dc73988310a363354678877307d60dbc0a485b7199622c467684338afe545a10cc0bd043209764018cf884330f9424b8e3f038e22243ae93e919962fac676874708d6047c1f785d112ae33c205ec61d017a086440190a3179e264c6d54219838e17bc30e80bd1e6210cc14b880321460b3c1e08c4d1b5635f44968187028a0c8c16a865911524b0c44a936d03620cdc2d186050d3201940df821904ba18ba219c2cf1006428c6268dab1afa34f40c38323086610c6454827d8b4631a205ec27d0812062c05e861d092e1f3c41f80e912960f7c16d89370ec60ddc4fe84310fce1b442d481c492970b3c36c83c110062f3c6be85d913f20e442ce483f90062f3c3658d3c84fb02f430e82cf107e0f7c16d876306ee0c7c0f5827d1ff920fea0482cf10062f3c40b8d7c817b071c30e94090bde0b3c24b94810eba4fa479880f30e8e19ec3aa82f50d8e02f441f896c817b0f940c482cf07821f3c20381a305a60b8405e8139022a3874442c37125b60c8a41fce1d064622a496188031c6e34f230ec2cf0782260430e88851062104428d87f70ee60b3c36c83c10f9e267c23d83df11621d8c361883f0cfe252c31289f907221a441b78d9692971dcc5e38b9b178205241f5836f0afe105c45488ad112a211419d818105a604544a5499f859e1b641e0899f0bb227e41c886910b3a4eb24cfcb8b178e24845cd499386de1a42442c3c1059e104c4c0861d03b5204e40988848e1f1c3c5cd461d892e38fc1f281c70eba4fa44448bf30e8e11ac4c98c451832302c61f85d1023e1874987499388ce4b0c454841706464eb2233c4df08cd260624b8e730c8a4dbc9e993e9130221c45a44981859e0fbc40e85d90c4a16746b4481d87de2e2c40e8bc692db200c62644679b4638546f940bd817a119a40ec81d09bd24fe9f78366809b0f942f794850099244e1d3890b875e0b7c4c34527a586403224dc5d9030a238c450849b0a42149c2bd8fd0809f3f04a71804f1b8d23ee3128dbe91cf3474466c1d71b7d22be429819c9137139c964488596f22db406f8bba8ca7035432947ff881e1ffc2d4949d0fea1c04407487197d6189461b46ef99d637cc3778d969027204c36586251a59204e67581d7197920468008d7c8edf0b345bc476d859a31aa348c2cf0d211c3e66a86cb1a1d1bbe9ed883c8bfb17f4a5440df89ce181406f46e98bba150a350ca11125119462cc87c088670fb41b582d508660b42312c5d90db202ac41e90e5044503de3fb851b03161db431280f68c9f1764a48464d86fa06ca2adc4890d421202275c981075e267a1b2c78d06c9135e07c85a50773074c1ccc49901f2007c1dc85f70c9a) (ReplayFast.packedGroup 6 0x2b6401805d80ba02b46ea8e73184d02b601283e300d22224739936f1c8630fc6188c0b17f231143a385d1059a0fb4987831911d101a66f58d7d1a7a31341f682cd038e06da02ec02507c601746ea8d1d1ab236d4444936f1c860fe46e38dcd03c236fc3a385d1028e035498789150371017601283e307de06fc444936f0286536442b92c3109622a4056805d07863ab46b780691a6102b63c78165004a030c0568138837f34f46fc81d71bd502b608a83e31112102c3c7936f1c863c7417b813727a6050c3a393e30d525364056836710ae0da4169888d071e4d0c3a141b7902e2f3a0abc1d71ad1050e6f981e11a6e07246f140df8bb20b342ce405d8ede2072027c0e32975013648882c8804b0094026804f039a337a027c04d039a013c36d8142809f01340e6804d004a356402780e9081a037c6da80b91baa01746c4836d05aa36fc37d89431b9a3b840ab81530592086c648405d804a013402780df1b6a02e41288c90809f00946ac83c7009a3474165825b00ba36d42f581c7175206140db8d8906da0b541f982a5112225041768747043237543e486fd0f4606fc6e68849009e10ac2cd8dc70fda162c27d8773129e4de210cc5eb0a3640d43ef86dd031d06de01281b706fa32420dbc025009a39cc6ea8d1d04ba1c2c7398dd5038e0fec3e48d591752046c0c2825b05960f1c9119139026a1d8492e82eb05e20dcc43b4143809a00946da80df838e086202ec6cb038e2ea2026c02500ba013466f8beb19f20f6406f9357070238fc6768b6d02863354732885710ba212c4a28429262e009466f814319aa051423d8f310bd603cc6728e3f16da4d5c676811d0ec60e0467c860707fa1f241ec8cbd27921bf462c82170fda22e41d3877328c61b4424d91970a2246d20a1c38107fe0b6c17240df804a337c0a1840101bd050e665802519be32f49ab8ced19d64dac42b81d310963f045b6404d809a06dc2008143042e2f720dbc14317f206dc71f8f31169217ac3658c30836f01740a18c4d17f21bf4165804d18164d5c61f811f0e16074c09a9138828701340a18277036d086e04884f1020506de0a1805d055a4bfc0269357070238fc23d8f310bd603cc9e481b70c0e0bf4732885710b621744258881128a0b445bc82cb04b61bf43f682af065a488a0dbcd3d179e1b2c6f54143855a01341ec805d028610040db9357042e074c20e836904e217ac3f187470436352c5c58d6f0736399210dcb5b190e4d9465441b787b236ac6be836d05aa06dc2f581d3179e4d5c701937d0fc506de6f581b7070a074c1228bce836f100432b4143855a013402e821b036e0e140a141b783a64d5c09a82790e1609740db811b228244e41b682cb1a1d0bf63878d9085cb0f6410b87d885a310ac41e8dde8437017410d42ada6d20132138cc99048a2d6a12ec6fd21cd086e69e889f1bf101362f8802500ba375461383fd1ab20f1c0268d8906da399442b884b04362ea408d82a50cc209cc0ca421b9cca215c44682d506da0f943ae88890e8e4cfa026c02500ba3754613821b03b600940268dbf113e34746488795043e0df49e580f5049d086e61381db1b9a0aa442c8845028e356430383fd07ca01346df889f1a3a22246e38059023e24c40bf8c9106d2020ca57405d804a017466f840501bf085c62c405d81be10143a4805c81bf017401280df1a3a086c05c8db48437009471f821991f62ea206fc025184e227c6df405d804a037c2f5805d19be2fac66581d3082a40dc5b685f30e8e086466a827126d908661ec902918b1017606f802500ba086c2f5821903a60f641d590370e8e09745a48c1902360db417688470c5d097620280b904b909c642b888d05d9097610b814284330864613421b817209e202ec0df043601741ec902917ba0f6481480b90285086e06f8025043609740e980b9036d0976012821b01be08666df889f0172347206fc02501be337c6728beb1996074c5b693310bb2227442492c326da172c66a40df804a037c138825d0432101415682d105ca0db46c842e582360f341688dd91b2218141fa82d526da215c425888d054a23b40ca42d18bb218943778d970c1e0fd40a294a50b6d0ab64388c3084e335843128d6884bb00942e58218848b1894650421991f636d206fc0250436091410c80df17522ecc5cd840510262eec30281630ee604ec3fa87010b52525c9f3903681bf009410d8219048a074c6da8d8927d236fc06f86051a3a058c3b994e6848b500c6ac421b984e074c5a44219804a08642e58ba8817b239c6da405187d60f0420b82a511550096012825d004a014405e80b919c90146012825d004a091466a8cbd059a0fb40288b6d017a339472b821b06de105c455884b1d620a9c676421b804a091466a8cbd059a014405e8ce51cae2fac36d8ccb07da0dac10d8416848b009465e82cd04ba32f41228645199509161f6832311524b0c8068e7317d5086e29388a8804b014472b80bd0436009484486db0bd6428c1678ffd0c3a0914455402584e2086c1678051017a02e401242a5830a0a92012ce57176636440c283eb06de0094172841684e3086c0288e57017a0ab484485eb1e622d3c167827111563ff4122c1851c3a0dc408d824505aa3ee2156c2d1055a0bf416885eb055a184c0c582cf00a21f3c41882a70a361fdc81a81350d4a))) (q (ReplayFast.packedGroup 6 0x4b440681470b020fe4a3e875709d226e2172c80d26450b460d486170be1002e168800b05ca0bcc3a7832a85e7074c177c45507310b960d482a500160b94103880719e6227c4dd42e585ca03e461742e58db621920e4c80713e9002e16882e5054a007c0e985c100161b6c40388010391002e00585fb0db627cc935936b2586241c274861e85d72ef444f8b6e85cf1bfc37e8c3a85cb0b440d4801f0db6170447942dba61a114a11fc5c9047d0b4615281a9101a0b443728c250db610842fb42d1803e201c406825d0db64dbc16393231b160fa40058dc928fa08fc2748dc0855b13a461042a5854a0ab44038d06855b0a9415681a917e24d5c68088011a1217046818cff04fb13e40a385830b9217ec0c384e90c3e1d5c4838909072a4b0c47588a104fa2402156c2a5101a33f2152c2a5040e1d3c15142a5901a0ab415242af859e2d82156c6db13850a9607c8d148353073415281a9101a0ab44038d5b038e20c47398d75054e2e046ab8d410a360ef46aa81490ee612a475642ad81f23542152c1cd0352203414ec8011ab909464038b8c849b20045c741c18b22070210cc06f28b61fe20d4c219101a071c1cc82511ce6073412681c70732184c0c586170ada139437287f70a36173c27f85f50b021dcc0d482a50bca531c27b88071b82362c2748149053a187a152c5f509ca201c6c58dc902920e2c75640e18762049c070429d904e241a14dc8071b1509f626a85bc84bb25bc2f5825c843308640e6896e84f303e46b14271823a34ca12ecf3112dd094606383db0a361fdc3528708849b0f7c3b187e10fee35d41d140e589e2039407082c90c7909160e38398839316042c181c91c11086636d8498840f1d8c798875d0bd60e620e4c00b1c0906c60c38145047206c414f829b2911071689b82ef05e64744a569258837f3d5497841b987de21b2023c21f080e0df43c787992796529c2a492b503ca038c073810f0d7a011c01341b79ce627320d0c2d507e64be4265416787f24a2a0abc3b70581050ea05863f25e104862cb843726e2123c2628f4d0f25004e009800f02cd03de62a94da817b01f40af40ad849a384c3b8405d811a02240134025804a115402e408f82124e62034c61b03b5017603481cd004a01a402e812101ee32444018cb4803b508c00e911102e24122034c02500d2074c05e805d116227b42bc874f0e920fa46438bdd196a32a43bc8cac80d3009402e806904be076c06185ef0eba4b743884069817a017401281210ec6206c3ae80692062023c72f92ff1f7a32447fe83c3082e22a445592c3109639947588e0280d31d8c3ae847b0dbe3cc42d48f2b1036397c503818f015a01a41f487f112561ee42bd8bdd028a050c08e951712620f0c74041439a62377c0eb8dee82430174012876307061904443897f05ba030c05f8326817b017401280bd0f9e112c96980e7083102f602e82db004a0f8c34a876306ee18547bc89d3103611ec3ae86d102661b7c00d81830f761b4c1b1408f8eda324202ec05d011e100410b8c7b011e017401281cd08f20da4200821726d24d5c12f81d3190e2d6c5ee82d5201227a4654408f804a01740e981cd26ae04d405e9369015a4d5c8dc81210e16050c0ab8b7917f2023c698415786da4e6c0ab83c903421bf48a0838517b906861fb82d506da1f240a286071cca058c11c87eb2271055e5cd8bb316922eec37e81450c0e03544c6932b1045050e69e8deb189a075c6fc4121a6ae46e49cd9369085a1704186840506d205846958e7700d23ae4888910f079202b416a81211a462fe469b85d907ea53a2090cd2b053a08e42338bdc815b343c0568c18821b24bc37a40df801e04c205ecd61017a3412034cbb316f22d240eb8bba80bb009402e825f00d235646da80df175217643ff8dd5021a112c6c4836d05aa0484237840d0dee0afc4a182071b9904865d48c2723de3992086cba901a203a461391ef18ad037e012825f038e030c09c85bb0766309c08a8d8903d60db416a87ff1baa399442b875d111a1d1c17f406980d2009402e87ff01be097c0ed818b08de03a42068683057e1aa41038121038a16a417b40df804a0684225406980ba00942dd806906de0dc46a54069804a1ffc2dd80691c3a00943ff83e301864b8436f825f076607ac09c81150bde071c0c487cf077e0b5417c888b2586206c3ae886b0042043424a85c50be64db44b640698ffe3ee202ec06900ba36246da8d1d0286347406f8dd51ab20db416a86fd128637343e48ba90bb2046c1e48185004a06644268853111e0bb42c8881b026a371c3858dbf22ba180c28684b881bf00940db80de8287071c06fc8cd184d01a602e80691ac2352c1b78d05169e009416680df17160f0c20b88ab10963ab440d8d6e81bf071c05ec157181501a605e805d169e00940a180df036e200c03440df81be2fe20dbc3e30f9e1044309851b101e1b7c13182e701e20a4a06fcb4901be30c20a1c781017b0efc02e8b4f004a071c0618139022a1d743a380bd17f2306416682d5110902f605e8d0f1a5a15143028c69111502f61b883bf015a0b542a28145111609f47cd40ad9b22075c6cb405d80ba02f40568d1d1ab236d461381c71752176408d81850dfa0fec3e494e3109224f44498dbf0c061234273898d09b61fb445180d10aa605646e640bd817a) (q (ReplayFast.packedGroup 6 0x6dc0608e7308da0dec9e98f1d0f1e16a42da829d26d20a9416885f504a20a9c0df85cf0b020e640a383f9036a1d5c42b84e30766212c35684c6853b079c0db936903ce06dc73980c10bea0a742e788070b021ed427483f10ea630e214ece7308da201c5bd82eb1695079e16880c1053a0a940d481e717fe2dfc2c083f9028e173c3ab84e91a89079e14e81a9036e101416880c106ba4d5c10b83fb073211540f383b3079a10241d2885710963ab463b440989d230121fdcb3b170e09f45c2435d853a0a941f981a905a206dc06082510b9e16041cc8149054e0e943ab885709c6212c1ae830d23ae0ef4756819b0146201c0908d7086bb201c63e42a7900e303214ec1b7080a030414e82a706ba201c688821718bd0d761ae9357026e2ce44ed8b7686bb201c09b8b7a854f0a740db8405018217d41539357042e0d745a985cf0b021d4c3da84e918290d7609b89dd16690a9e2a5829d02c206dc060835d061a475c1538807026e2d2c5b7814705960db49fd435d854e201c5ae81378b9e04da153c807173a0d7460d429d839a06de06085f5036e0b444068801054e0a746ae82078b02081c3da429d818206dc4068801054e0b441fd829d0bea0a9468b82ef8b020ab627487b4853b0bbc1568c01053a354a156c5810b9e17d43da875305590fee06081b7101a2004153854b055f146c3c587f7101a0b4430b8399055e502c2f58059026a068c3ef87a70f4a456c3929158854f0b445ba8bad170216041cc845516ce2e8c44f8b3f1ce6146c1538b910ee62e940a483f30e8221044cd41378b0204da1fbc57d08e10f7e6e181d7113e269422a897c878f0e7ca6f43ab85a638a40b341b781820d9c168880d100e16042e786171a3e097409b87531b1606dc172429b901a0a6a1b3c80d09c90d762e7875285eb024412b41e78b02173c2fa87b50c3e0a9448392c327ee2f5a0d1c9a902ff046c08f8ba4826f052431d406f80de146a060c1d3018103f64008c7e818305fc3ae874707ca03f406084991112071c3bb89b7022a0f7c07f880d12c503fe2e48956818305fc07f80fd101a52d41f28777022a115479682d10eba1d1c2fa854b0c2e016409b80c103ce068a060c3e50eee52d4a40875d0cf61d5422a87cf08164f4c3e6892b093a4d2406041e783ce354ca898d8283cf079ca89829d913e33020f3c89f19a104de61182ad138d03fe40680ff026e05fc796875d0e8e17bc07e85f50a96185ca5a948b00b2187c48392c303ce4f4c9f4861b022a271c6118db103ae34620f3c0f9142e307c0b38d1482ff03f426b80c503a616040f381c705ca051c403880d1a3e0fe426f8859108a0bd4066811502fe13c414e42f58756338214ec12f086e165c041855a83cf074c2a581c706ba0b920d1c2a52a26342a09bc0f91b5d03f609b81e7017252043ae867b07ca103c3e881891c7e25943ff875505ea068c9f494e727a6235409c80f101f9079e4068137038e074c9918965137203e42d280c5025e09f41da412f825e10dc2cb848f03ce16b212ec8071ab504de40681370932074c116c25d053904de0e9896f05d2203424c80c50b02071c0e985f50a960f9422a875d290204e44db897d0e8e1d843af86dd022a03741e381372a264f0c4ff8407030608b41b1836706d20b4c77987ee814f13c405343f189d234ba1f6c5d51d510f7e1f783de843302fc10c41e18bf60782173c2a51a090b4617482d080170ba400540f9892e03e2065c2bb019508e61f98238831b18a409a40c9831a03220f9c66f03e5070617389d0802b0f6400a90350fca1b7435b81c087bf0ff41fc8d20876b201c6e443b389d233121d7c1d719b10eae6e0889f1a3d0e2e25f810286eb071491043738aa245f219ed1a52546153c94b42af8fee284c361901c84ff0b3415740138026006499780ce84cb0edc366420789d2370a0d7c1af09aa1562096c40f140d039e3e8840f01da0f6c06380e7076a1652073c3db04be031c0718219052625d407380268053081c26b820700520ba4168826504fe0cf44b7812d29560d76403880d0dca372413e8dc0867b074c132427f83a60b92132c2e905a200a413b946a848b1e3c1ba423f879a09fca7041bd82c2049a071c26501c6124405a80a0825f13c49b840e781ce242a070c5f50c31030627880c1011a13141ae848280fb0fd411f402980fa0ba4168802905d20b4403e840d0932281c26b407d85d20b440e680e9048a22c43b4840d0c2e15b40db896f09ae04bc07087f71976079403e88b112de1aec19e81bd07150cf635d8a0c848b0914174833d05a101262da85a90182012219ec1c70db60734074840d0c2e06dc12e856d07621fdc65d837303ca24bc35d93731c7603a41d881c7125e4dcc03e840d1e6a0cf474b43a38daa088a1c5c43709e211fa097c5e5087e04bc4978f670a8d0dce3b381e50fed0d6e2d59302867b13c43b5848301f61ec2162cdbb0df6372a133c26705890cb68ce855525190c9e03d82528633201c5ae420f875e2052014c0e9081a062c12f83db0052031c563820e86034f7410e421984be0f6c4f2404982060124261407d80fa086217fc265286d0b4600582d103520a943a7820711e6074c0e489f3028e0fe42c085cf09d21d5a038c07120ad0bf61c1901685f30244179c6bf04ad0b4600582a503520b44a3582e509ae) (ReplayFast.packedGroup 6 0x82c31693730ee6453476e85bf05c60e240cc40fd9b82002c6eb86fb042e30a41fe8147030e17fc3e48dd309ea075426f8bab10ae216c42c885d10be212c4718821108a25143f6877301fa372411685dd1b6e0484315422d8bb2139c24684db0aa6169a090c5b509ea10dc4a9812109fd03f62bf83ed023a12dc0c040ab9b6e139c67084ff01fa1bc40558ff904464a7c14c88d30a1e22ba10bc00b039e374a103c673268d078e0e78c2883931fec61441c58ff6373a0d7c7d30faa00aa0d4c1cf03aa06a43ce86bb0256108c2cc84f503b250e42ee81af038a2fec4048bf4838b071468f8d111a5e34945bd82711346051430294eb0325071640481b79a16345c5ba84a71a3106ce1e192df1d6106be21186bf0f3a06a427a8599287217740ec81af123a18140eb8c8316ae326c2128c96835f1afc6458809194506a62cc85e2825704ac09b418d8bc20bda09bc40f057904be00584130d7e0094416412b8ef6527a092c39d118504862ef88d881ff002c64840fd99c21b646db40f9830e0f2c3e382d51e02291a070c00b1bf103761678cee81970f8497040c1881e1f442f680c1081e17b406283e10c361a24095825f25c2049493d82bf019650f2060c3e10c36097c4c1818c817313c4090401f86d6007a03ec70103c6191c3de4029a216440c2a69100803f0efc7af401592ca0994405400b801601f405c80c1070a007c01480e10016030405c801f070a005400580c103a607341c280b900fa23cc0e485fb2982212496183a5114a1e541ff902903660e7c151836107f2396a060c0b900fa002c060801f01ba00a4070c0150539037600580c100fa0e0407e40c1801603041ec916b039a074c03e80dd12ee173c08d94e310924b0c1d28801191103764008b5e818301f44c740b980fa002c060832b07b200a405c849903a617ac31b87e329821d1c426888f05da286481485cc817320046bc407d801603042e0840501f201f410b81cd01721b6c20a84550be6037466482a51812227c6b340dda6ae4da430b8ca704962f6c3db8c8480fb002c0e985c1018201f4014812f29822124961813701ba0734070886526da26f402380fe826f030400585c103a601f4a60884925860734432936b137504be4038d7681ff201c65740f98772002a06ec8071a7101f64038bc88017203400580dd035d002e06e80f9026e0304a55800b1aa60b1c1ce88891aaa20c4600936f1a8213a403e40dd826e03e407f849901ba26b42e794c1109624242fc88011b8613a430f858306aa372a06ec0ff0bf204dc24c80f9038e0f944db888901ba258c3c885c90b06276c4ff812f080e20046e184e90c3e241c961864d192904be40083df135d03fe17480f9026e52ac235936f1062183c3c682c7073a222400f85eb01ba1f8c35387470352259c0db81a329c6212442692c3111e0714097936b01fd07161768c10836f2cfc5c889db174906a606289b481f32034060865f026e03e405c84551a3636f466e86ff04b60b2c0d48ba7055e0dfc61241a99b7a02e468d8f2d1d9a309207cc0c101f104de0608617139a04dca5581a90016203412e41a9901a185c06081370ada0b942fd89cd058e0e749b7829b0f1a183c0d4936d13b6215c1da884b13ae162c4b494c126321ddc1b341a98c2e273406081372956270c2b682e508d61bdc2d2865d137104de40686e481f303e46d9412f9a16276c68c40ff9b06276c6dd40c1825e03fc060854b035210043a481cd100204dc126829d181e0f649ab93690b020e640a3841d026a35cc0b085eb023a08bc88d41379002201c07f81a9039a100409780c1036e4d5c0e481371b5a20144c741b790021d242fa8581036e173c0e283d926d210741b48137088e30720e2c3c90b9e20042c088070bea23cc4bd813712c21ed4a74844707ee36b4427872b0e6e0e44178846d10f609ec67d41b783922d345e2936913e106a6097880d035206be116849883530304097880d10022eb42fa8206825f04bc07f840f0182152c40381a9039a1d240d79357171a09e46068d6b0b02051c2e784e90eae0fd46a693d30c421df40f1822b2786249a0d7c1a901fe103c3a481cd025e03040db8807181a35c413e8d6a8353203409780ff018206dc014825c83370f443e38147030a13e408e8ead29de212496188eb0bfa06bc480412f81fe03040db80c101fe06a412881cd05d2152c097837b27a63c743c7846d22d61df40df85b30b520e7c09e820b0dea066c0f18fdd0f76151c33b81e483370ba440385cf0bea152ca3687b50ade1cac39b81c4825f03fc12881cd018206a440389650bea0e6415382ad025e0bbc6cc412f8792173c49488571096066c051812e855b17d42a5946d026e0ab46cc42a7826e306a128c1a901fe03040db880d0bea0bbc4dc41e7984218945f241a981fe030440381e7036e07345de8b4b04fa2f0c0d483990b0217d45ce951302c604543b9813b03c6249a0f3c367036f02e41cc41a9808e0c6207fc1e705a206dc060825107b24d5c15382a5035209344008d73181e0e6408e83f90bd64f7c07f42a7836e09449b481b704a24d5c0f388010b020f6406082eb073204dc2f582a71b410bae9ab8b9f178a276c5a68403042e2d7a153d3df08e109460f382d104a20a7640388011afd094606081e70392173c15181b70ea6073447941e783ce))))) (q (q (q (ReplayFast.packedGroup 6 0x4b0c49d8f73053a4dbc10593c30dae08249758747037e0f5a0f1c7fb063103f617887fb01f9068e0d18c5b1935068e36b86d518a5068620392ae82ff0ad42bb410d880e24fa07fc1a302fe2e02060c7c90f8e066205cc6e30a4501be2e9811f0995016608681cd00de092c07f82ed04b6030436b84e30016071c15385db0d9608fc1bf80a3139a15b43fb80b907be13c40a183fb00b2131427c811d085610bc10a419d839a002c2b6806f01820734272819d101239cc28d824b06aa0f7c20a87730f8e05241b681a1038e0614153419d839a03fc060880905d903fe0e680ff018204343fd81e2825f0f6c14884eb051903fe086812f00de03fc3fb800b092503fe06081cd025e0dfc2eb806f049607f405180c307260a9c1ef83d11ce6105407f83f306aa0b540a4811b06da0674424889506720cea07fc1cd03fa01bc11b80ff03ee03ec1c1824e83fb07340fe80c1039a0d541e5829103d604bc1bf85d71ce610541b682d5038e3ecc153412f80de03040e681c7018e043415383d109ca04bca7e81eb041e3a74426888f048607dc1aa84c31ce61052121c1cd021a03fa107c2a702360d541ed829304c6284a0fece4701fd04be272806f0dc2284a086c809018101be0e6800b139a03040e6800b038e20242b68e730a361fdc4b2806f04e20a9c3b987850e02176c499810d05da18941bf84f103fa024407f410d882a071c15380e9076204f4206825f041e12b41aa821306da22747448242818303040e6800b07120bf427281c708a603a41d8813d1ce6146c3fb84130ee61e1438083eb06de196449981b306560fc4506838308d9030600582fd09ca071c22980e9076204f420681cd07121044167841305e20abc1f5836f04be1c1c10784ad0656084c09782d502360cdc2b687330e5a225c28d810d22be212c3c286e701810bf60e6800b071213a400581cd09da002c2b68e730a361dcc11b84130772002c1c4892106560bf4236457d8c12163c379457990122d2a2b7c803189d15563fd8db88a934f042a492790e4e49da2a4d3c10a921c6c93a45498e2a4f0218fd18920d605c493341c183820c7c63286fd19490c7e06a86fb18dd0b7e1ed82df0eb20c7a2a3c599090d151626888dd0405149e40484128a2718340ed40b3801602cc10b450f90062f4225bd463064a19f425b450d828e2e9a24cc4a5028a30ba249ce13268d119e138880904f9098624c824b07f20e62059c27d08ce075c23740a184c202cc05084931331142e2f0891689ff1da496344e389c60bb416684708823002c2768047055d083e1d884110fa2062c12f92d11e6a4b741c9820e89db0e24166846e89d3200c0cc44e5839a002c4e644e385960b3c12544d787061f02218c00b05e10c8e2bf8322855b04dc59b81cf055904de09b84d716cd04de09b880316e104de156860b1e3a04dc5b28b6b29562d8413f801f16c651dc4048b6e803f051400f843113910c8e1b8811f071d04de156860b1e3a2d941fa860129b24b0c454880916de51dc5b1816306461dcc09b827e89af0764156407189ae01c40bd8179208d135e829918b02ee444a265c36d05aa1d348e744c385aa046c8e2446d801620b2101c4d108d902fe1ed83bb0cd6080c05f84a8897320241dc40c19d3a030225bc05308810c5618a87290e461cd495b44a9873e3a42060c19308cd009607380c08017002c01244a7801634aa24ec00b2735126e00592fe8933002c5f944918016368a238c00b197911be0058d3a88db002c2764467801637a2229c00b1799111e0058584887f002c5cd442d8016352a210c00b1b2110560058d888827002c6d44409801636aa201c00b187d0ffe0058d9e87f7002c6e343f7801634c21f8c00b1c010fb60058c4487cb002c5e343df801637321dcc00b1c0d0ed60058b488767002c60c43a58016302a1ccc00b184d0e460058ab28713002c6e9437f801636d21b5c00b19950d9e0058d6086bb002c6b7435580163562195c00b1af50c660058d7c85ef002c66a42f1801633da177c00b17d50bb60058cde85d7002c63d42e580163162171c00b17b90b460058c86855f002c65942ad80162db2153c00b17510a960058bce8547002c5c5429d801632d214dc00b16b509f60058df684f3002c6cb4271801636fa132c00b1a4509760058b7884a3002c69b424d801634b2125c00b1a3908b60058d68842f002c62541e3801637520e8c00b189906660058e0a8243002c69e40fd801633e2055c25f23e64b8203bc00b1ba607540058dd301fa13d4155800b1ba603f42c684f50c1251840058bab1b9204742ea81851ba603f42c684f51b6e01dc6e084e7091a453476b8ed5039e18946148ce10c0a075c68f825f015604f40908d8b27b24db442b88a10a1a142c8aa94db229104860058dd30f3a07446eb8d5b23de3dca055c00b1ba6073c61480fd0b1a13d48a69119028a05c46c5904d0f2a255407a80fb0502028402e40779b82002c6e98bab1b6e073c61481351b92175407e858d0c1213d4055860503ae347c10c9373297201dc2b98d8b0ee61e341fa936d1bae217437d8ef681fb002c6e985990016374c0f1800b1ba6373c07e860b09ea04849a88dc88243002c6e981d51b9e03f430584f50c56002c6e7857f1756051c6e985df1b6e04848ce84e71b81048608e85d50afe142430081ad02c2) (ReplayFast.packedGroup 6 0x181420e83a107aa10c4102805708260db416a81632a2640243b9857b109204ec7e0807d07e104863a780c081fb081421840e18182101402c80e101fa0f4c74d40fd80b2030407081d3001617041c2830d0242015c78e93d30c421df42f98143044a04f410593c3027205f423882ef01fa04da0bec05902721b5c1ba82cb04ba0934128852d0c4a0fdc053826482730e94116836b113e0b9a090c0590182038418685c103a604841d2822d05460dac21681e10c4a10941b380a706b9048606085c100b20384253838503a604841d983b506da0b542ed8fd923ba020c0f582f28243016406080e10b820584253830d070a074c00581e1024209e421f849105ee1b5c312852d0842029c1ff412186da058c8bb87730e5a06fc09d40e1880a074c171829b0b821d2407081e105d61e0c16840e180ae038207ec3f9138903869e98621046a1df2060c1d1030e002c06080e107aa45ac07e81e303a626ac09087fb055e104c229827d070a4c5c0a2836d05aa0f2437d870b08de3dcc11c92228243126c0cc840914060a9207ec0e100160e043a483a903a603f40cc829d054a07dc96e813903fe3aaa07ec38103a61d241d480e107aa45ac00581d10ff6181c157841308a64db496e813910ae028c3b4884b08520fc2070c00b03a203f4090874908020382090c00b03a2078c4d5817d0332074c09082a500ae046c24d8473081105f60e889ab03c6002c3fd83fd055e0e140e9812108a6015c08d8413028a0db416a866102fa3d140f580831d85074602c800b042e1fec0e841218016038610287fb01c2227c090420584fa227c23741e38016078c195418b82360474663404981c6012401341538b0e24920a4d309026904e60fb94c8825b15fc08e8edb1d5904ae0a4836f086503de2d5944881db182428340eb98fe0dc464a40e981ee2852073d45f001502a68c687352311010e0959411091204b402181af0d02039c2b0848680870d2ca08812b090e062c07385670ad6122403d812d11764c74076804301524f6498d931902ba07540ec802104760e0c07581030c62033c09c856901d24c5448892e5128d04e651684b30a564b1a075c57d056e03c415983bb07ce0a4419f867d0dd6251c36289108153073c021c34b282204ac243818b01ce159c2b5848900f604b498e80ed008610ec318813902a602a407582fe82730d2c0c5807b11764c7498d9319040a17b409c81ab08362732102c2050435062e0c593d90efd03a624a86c904cd010e07680430016074c4e64043a82204ac243812d069601ec98e8043020603a44ce820585660812021d4110256121c096834b00f64c740218059069601ec98d815d0042033c12f820583b6106ca2983ba825b04ac07394111ec504ae0739411069601ec45a82411e6651d431f812b0c6a16a4304861127b24c64487812d0702170c2898440825b002c324863f025a1bac0d0c729062a1cc43959250825b002c31f864b1ea2257a095c34b00f604440ae80e709f60904a3a863f04620a54a088971121e02a4071844081db039c1a588310c1e01ec0ae811129560b6a073c34b02c202fe0e7805881571764471884b1d5a04742bf84f9071a2754450407980f2516a050c3db0fa2086420780e704be04b407688a7262a0afc0508701017e27ec110812b16ba039c096840f04321f4407688a7262a1c044fd820f03b204ac0558809174102ae3e380e7025a103c10c87d101da229c98a870113f6097c15f83db014202fc10781d902560684305807b076202ac051935b0bae202459f86d509ce000c14c84f70b8a17745d284f929562e9a0d0cba310122ef2095c12b04321f4420780ed114e097c15f812d01ce0f6c05080bf0442328c095820f03b208643e8840f01da229c12f82bf025a039c1ed80a1017e01ec1d881a1262a02ac0518463109220249618c211b0624a4a558dbc825708643e8840f01da229c09680e707b64c5405580a30256176c1028463109e23441d1420581ce083c0ec825f0fa2103c09683db043203b445380a1017e068498a80ab0146085409588091b0218142318c69109104ae10c87d1081e03b4453825f057e04b407383db014202fc1108c9b025a083c0ec8077081e08643e880ed114e039c1ed93150156028c2ec864f109e2344096820f081e097c10c87d101da229c07383db262a02ac05182230d9e0a3c102812a842b083c0ec80e707b604b420782190fa203b4453825f057e028405f807b0762088448e420f84321f4420780ed114e097c15f812d01ce0f6c05080bf00f60ec40d08221262a02ac051870113f6084c37b827708ce0abc10788090731083e24e8c6d041e20241bf420f8f8e181436a84e7091a000c11194071012165446594ab082a0b4c449889507be0fd426d814f0aa60d0205fc419017d07961e283cf05d906fe0df918e82af103c0f281568413176ca7441cd8e4246b20e5c499094a363a02bc1d900ad05fe1ea8e2080af015c0e5817f0411015e3c7805683970de410f80570396100420e8479073e0e840e6863909a603d412a824f0cf208443ca820a8413002c157821f039a085c7258621033107f62f0800a80af0dec0ec800b00ae1324157813b02ff1fec14e4057880e074c0e5817f034210740e681d9073e0f641af8361043e04f423c82af05ca0a6c17582e30bb6015c08d884910a6)) (q (ReplayFast.packedGroup 6 0x1aac328406f8b322652023c06f008e486a037c7350e3a49b2034c0690e661cc490d4069a4d21cdc90f405fa4d21c7c93b405782d605cc0b7904e808f1c6c911402fa0f205cc82a401fa9020522001c00b00ae273400193d308d601640b084a701aa005600a8733039900568c287192301000e02b846d002a0da40058057139a01641c1837d0006017c00f87370e5a1afc023802f2956098427687c710120e641aa824b05aa0f2c0d8402f80160584253802f233e19ec05340478d7e007c39b80150016015c1be805f00060e0c4e68059008e1b0c0378161094e46bc8cf8f1500fa103c03487b90ee60294404839906aa0fd40f089c509e20a9c4fd86f0814b0054005837d00be0e0c02c8217065607840b140698016015c00a8369139a01642bd87af0fea16a40528077042e0ee41c782cf022a01a421840a580ae20241aa874d0b2e0fea03ec05f002a0da402b80590016098427688090fb60e641aa824b05aa06c2037c72d0016015c4e694ab0f1a13b43dc88090b160d541fd83cb00dd011e35f801f0e5a000c0058057002a0df44e68059005e1e344d3402f82c2129c8d5401f8006007c35f809120cd007e00a800b00ae0df402f8059003e20241cc814500060e0c4e68083008e1afc017918129564f6405293b70cfe0c249a384f10206076c03a93190199011e35f8046803f0054005805706fa017c1c189cd00b201dc10b832b09e6007c1dc94ab08dd011e00a800b00ae0df402f80030706273402c8f7b24a200bca5582c70f1a49540239201066a01f403b821706562724237407d80ae202436b86d505da0dfc063812480bf015c00585270829011e041837d04764c3405280c0805f058425391808007002c02b801506fa273402c87330e621c940238003005e4914059923b0f1a4c3423281c3240641a4345805f21261164918402f8016124c27889eb2469000e02387250e621ccc0058057002a0e0c1be89cd00b2000c017826d02861ccc3988725248a040483440038886000c35987d10016020c03e84f11c264d1c059878d0c1e16443dc8485224614ac05640b382c2129c8c1407d890e16440b084a722f900be01787310e66005403e824720c501f600587250e66040483490590d863d040fd80a6805f110c399800b00ae00541be89cd00b207ac017807d0f1a02cc060c5910ae902ce00a837d008e1acc04880a5864e265a03ec161094e024482840478e4a1cc4399800b00ae00541be89cd00b2103c4b294ab02c2129c8c1917d218a09b412f802522f6011c11d824122ce00bc828404784be1ccc0058057002a1cc41be8059139a52ac253816122fa103c46b4025a0b6479415f40158016015c4e6805900fa20241cc802505da1b5c0608047082a02cca5583df029e005438080d5014a1ccc06581612305032e06592f081ab1afc06040a581220bcc7a081612355005603e880900ae002c060802505da1b5c00a87330e6e1c8435f80a50de24ada052c6bf09e24a9a00ac00b00ae273405994e70f0a1dcc02c807d10120e64023841529560f7c0a7802505da1b5c060800303c209c44b2840f07ea07941c887d1002a032c1db86ed130e055c36080d10426291c42b885910f224d444c881f06820e5c16982d505ae0b6413d891b07760d5401c83dd054e176c05287dd03e619bc27c84450ab9032e35e867f05e90056a738785293a16d492b80150e321af492840b380ae016403e88090732011c20a83f5004a0bb400589cd09c6092c065846b01660f7a065c6f700ae01f4404802505da092c12d84e300b20e64023841507ea1b5c0f281870f8e002c4e682710286035415881ed0616220c1ef885d0f1a059c19981c2808f030402b807d004a079440482ed00b20e640c387c70016273420593d3008e1e3c13886f709c6092c1fc825b01aa0c2c0fc83aa8183015c23640b383da09c2012c057004a11b2053c4f1268d00960058057139a01f440480a7049601641cc94ab07be083c1aa8047082a0fd40128209054d009602b805900fa20241cc800b139a029c12594ab07be10540a7820f06aa030c4fb80cb004a4d1c1b6846b02c245dc3909190814f015c03e880900b2002c4e682970166030c1cc846d01c21054060835507c20fe4138860501aa03f423583df148e03e442b885b04b224d441082930ca61b3c1bf8427014e0fea07ec3e10e121a9435c87c10f7602b42f4853481c30f849b793d30f1e059438481ab044e1ae41b1879704a9030600589cd08da030c0c487d103ee0eb496e897f1c8e0b7c254812302520ea436384cf0ece1a4c0c780872a3a1fca059c05700b2076a03ec07d00b2002c10b8057139a01dc23680c10972051c059820f048a10c42098161059e0382059c00b00b2085c07e8057001613b423680b300f903861b791768167002c2378059042e09f40598ecd018e096496e40c180ae002c23689cd00ee01f402c821729564dbc16384ed08260e9c1ce83a906de05148bb80c103ee221c96e831d0ed24ffa060c00b00ae2734a55805901fa085a03ec0590016085c02b89cd00ee0cac03e94ab26de11bc276801f082501f602b805903b6002c19589cd00ee0dc41df82170972051c0dc87330e421cb420884ed059e0584218918d2322463c012820680af002c07082af070a016400580e1042e0304202812103a6114c195811b04fa) (q (ReplayFast.packedGroup 6 0x13d407693d9070e536c02cc09125f500860108002805b00bc18f40218f1a163c01081a9129100862c7860f06621e342e0858f29560b1c27f83a910620d94a3b879d00be00840d487b90f821d9c02c9347257e2f4c01681d504fe01f2010c78d0b1e008203ec077036e0b2c1d78cd680bf13fc16383a9073a0e9c2c794ab06ca51dc3ce860f0f1a017c192831d0ece1ecc1c1934704664afc03e8991034644dc0e1924d240649449188699086901f60d19137249a05dc834405f8b1e1e3402c81a90f81016618881a90f7100b63c681ad124a06a43dc831106260b1c1f494ab28ee0ddc1c183690c1e00b41e184f50c5603b42ef93d929b6122407d812f00b206cc20b88a910124b0c699936b1be1016616782cd18a100b61bb83690b8201642c7858b005a002c1e8838880b306b40c885c103b606b43c685c1124a06a43dc8311062651dc03b837706d213d421180ed027a4f64a6d8489010603ec421812f023a336c6dd86251b6100b62bd858f082a0bec1fd40218352135a00bc14d0a9e15348c34013a2f605342a8923e800f177c148937f098d001602a8685000a01fc357877f000e117c11d8459002e004c9868103005a1104010828306a6030c143809512b20b841b09453278e076c4ae9310804300b4010800500aa1dfc22c801708be040c009930d0e7e01640e9852904d2033a02cc0130e7e1a1402a802d002e001422084590efe117c081930d00fe416c27d815900b2009c058809b013e076c4a385c480b30554093402d800a01543bf8459002e1abc22f810300264c3403f8861018a031c16484bf0e7e068484c8529005a140c988402d8d5e01fc01686308043001402a877f08b2005c34286af08be040c009930d08b6001c03f802b0042016406280c7016a0b2425e873f04d614142e28529005b00b418d931080b308ec02a86850882016439f90c7123e4ed41ac808b00bd01663428055088213f4002828306a60a1c311895903e2017a010c459002e117c08184b10e75004e00b80550efe116422d80070476117c03f821f00fa025c00982b505720082009c68500aa001422c801700fa025c2208007043e08ec22f807f017e040c184828b1226027400981bd0161004e22c877f08be040c05f8441043e116c03f8013019e049c04c80592366027a04ec459020602fc3bf807f096602740678099009e46cc1ce809f239614ac190409f805a076a04ec0b1034e049c2b58910812f117c1c540218206022c02a802100bd022e02a8685000a0c1c0cf821102620a1c4c1407d802e116422f810301160014342805510c21dfc003823b00fa0ae415a845b08be01fc02f830704220a1c4c180b70261022e002805510c21dfc003821f00fa1f2c04580970c62159c37c4097802e116422f810281170154430877f000e005c10f807d05720ad422c845f00fe008600280bf02064c6c0ae83bb00420a1c0d2407d88b2068202cc0270592057404d84412396017a00bc05508b2218400b82bb03421abc8f2807d28c6005c15982b7000a01543bf86850d5e025c453805904220a244b9405985ba0c1ca4c4017813a01f4a31808b0d0a005c02c8007000a01543bf9463095e159411d8861015d027635791e481171a1403e9463002e016422c845b0d5e479498686af01e201c61ad8e25098e15cc247857080b34c3422d86af00fe177c25d91e5129a1e7c3cd802b0e1607a402c80ee802f4c34357801702aa479200bc0550efe01f49868071002e0d449da9463000a116422d8007047601fc4308027013a2564045873f062e1efa04bc5670ad60cfa045c097019a0a141ea83430bbe03940ed401780aa1a140028109002e02744ac830710fe084203ec00500aa1dfc22d800704762184056807d0a7a022c04f8016811701f402a877f08b2116c003823b0d0a117c43080c105760adc15983070422229c08582850a9200bc0458086818301fc00280550efe02b403e853d08b6001c11d8861013e03bc13781cf0339027e357807f2622027c2b287be80fb116c003823b08be017c003823b000a015422f845b086e06ec056845910c2262c06480c100f903263bf807f004e0cbc04f84fb283903063bf86af00fe229c15d9311022215ac06485c50d8a0c52056c00500aa1dfc22d80070476117c2ee85e90a7202b445382b7056602fc02f810f03b60eec1ea83d30e7d02b6003823b08be116c29c85dd0a6e17a42d580c100bf017c05640c1a61a01543bf86af0d0a06ec4e58071276a076c3a28669005605fc1084071856e0d5c986402d8d5e01fc016405f80ae01c2007c00f09ea002a023c04700bd02ce39b871f244502b603880a78eca05b40b8904a814b1d6c4e7408b8e5e1c8c8d881732565021e4c2817b02de45fa017c02f02f61a7a008c979002205b40bb905480fb008400d80ee80df07f41f187e28023453488c81712099003e0fe800b07c63cac40d92ef08aa4c1c0e7801129b628b44d0800f1d4d004600583e303fa004411780f7039e4bbc3d994771036075409a857d091203ec9ae806f051a0df4045808702c22542037c00b03aa206ca3b92ef026a0f8c0fe8011045e1ecc0ec8387039e14c431580f5089622f4037807d0e6e43340e0915280fb44c489a871b227101be00594771036075401e40118016206c22a818d0d6e01ba007c011001e4e9c081406f80de) (ReplayFast.packedGroup 6 0x12ac0ef8633241a427489541e390de230410e844d241a153490941e1815a03dc3d6811083ab1e5c092937280ab1204243867700aa050c12493f911fe1dac18885430982256a076c8b501da416a0e9c0670a8903ae067848900e611fa074c13901ee4c4a017d08320aa0cd482e4005815a00140178129031100be1b4802f00b3048c04886bf00b100be09088ef015a001409c80f7018604bc1b4876111621f0c29f815508ea00bc39b808680b302b40e9400583aa0da409080ad00b2048c07088ef01224bec35f800481c302b4091836902d605fc07480e080b30da4075800f015a048c03f82f90e7e0162075c1fd0fae075409080ad0246059c03f80bf018603ac6468c95191e2f6400b8b5483ab02b40c281d483b70e6c7b941d580420da4056812303aa016401081d9824223ba0eac121024604ec0c5946305f223ba0e9c489000b001424341a58a1a2cfa0cec1290315035684190790a9a41d2067c1230349032e50b80d4819349041b9924a802b030c09180ad05d206740658ba11b6636e408d82a90c02051c1fe94ef10ba53a46db89450b8e033c80e876101ee36bc02581550a7e1bec992801508ba1eac3b980c8833b02b40ae819c81971e1c06581c710060b3c0078ce683a3048c6068d5b01862e340e88d7729b2215c4258eb11ae204bc0b3950283a30084a8141cf8246059a0e5cf830e6e1ccc83d41c7824206a605680ab02ba00840cec17f017e072c0b9c16101f303e439b8733233d03a63e0878b01d1032e1b880ca82af48a42a79178825b04b438f873124a504b69218719248d01f670288091b9501160978475008a1502037c0ad0e5a1cdc0d49150807b370c6718bad0c4a36e2012c0ad0d3a048c35f86bb02fe04840b988f5017e030c0e387d703fa01fc0be818500de40743aa9307003e055c3d987a5076e0e741de8025007a01f407583c7191a04f4105895b01062d540968c8e807b030c0ce803c81d70dc420f8b5118ee03ac00b8bd6833b02b439695048327048405f80c107de064ca0d81b50c0a06720e6c07708c614720e4c48d0c0a136c43388da82e71a740b981c7824205fc35f88ee838b536470441c3825e170a0e0c44711ee50120dfc6711d3207d20bec12302f906c694e928f0a9e467a037c06f11ea039a0d6c1bf014906ae0d587310e5606b20d5c1b1035506fe0a380c0837b453c3999130829b04e40a641bb827604dc09341b7801e01da0d8c0ad0e4a1cb492141ad8e6e49420d5c0ad248a1ccc9524033806609d4431950e807b00f489f41a9835241a439b907c835306a4091817702d205d4030803124e6469c05f9411242a1a6c04288290e1a4e0ca09844d065250620d4d077024605dc94c4179a4e205e48ab41a7815a47dc95441a58276062a0acc08f02b24f0a0d1c69d0d86478c015812902a6062c321414181e63894093413f8296429a06bc0d7027e050418040d783be12d42558873107608740a280d6834306940d081a2834b06940d09250834b068439092b683471ccc38c925683431c4c396872524a5067e66d880319dd06760ce8809100637ea0cec0770ff6370a0ccc4ab032321bc10e40ab815620242aa400584aa001412b40a788a23d8a001c0a7000503860708002815f02bc00140b18162000a04fc09f0005063ea2b8002800f001c001418d8dd2000a0c5c331000503de07b800281db03b4001418988ee000a0c2c57d000505fe0d4800282fb1bcc0014173831a000a0b5c4230005059ea1c800282cb0af40014163a93e000a0aec79d0005056629d800282af22f40014155921a000a0a9c5310005053e2d88002829b54040014149a7ea000a0a1c947000504ee30480028273164c00141378b1a000a097c5dd000504a63058002824f18ac00140f38bbe000a025c04b01e50496155800282471664001412183b2000a088c55f00050116189853f0089030e0ea800280e701cca2d40c181860302087c2c100f20afa085c6650d6904264128002820319bc8fa40fd84a64c3424340f9a2fa1cc48c040ef8ff6336c0078dc881cb13e42bf865a815736dc4018dec814f13bc2ef847508fa18ac07d85b52615005e2bf85d5023a13e42ff818507fa0aa4a7485bf12ae215c3ba884b11c610a429080ab0cda00ec9c388190ea1004e00b801280fb01f4053404d897a0132070c5990f85037e036844e81ab30940a28d86819f36c42ea8ba0819b309466e87c51a35032e1df81b88193466c8d4854d236d03164048b3e818720242b740c1839230aa05bc18b0559026604c9102816b0cf419685510a9a4662058c1a90a8d029e640836d18e50266880854f21a5012e0078988804f04240258461004e026418280a7117d02be07b852e815b13d400140a786920c12052c0a510060712052ce0910123742028c403014a02c4201879d182e029c61180af17ce0b3c0568c07080607540288b44815b01fc05640b19006310a057c00f015b310405388091845029e0ec8402814b0764611409f928e50e204ed0b92176153c84b409b87b60a4a012d3330049025e2eb83a280af015c05340958bce0292005c50b0015022e0fe94ca80ff51dc005405186de014203ec37106de31c202fc05f07ca073c5a3405f838e07541f6401b8036037a010c00300be108c010405f82a6000a010c0030f1a163c0d487b9015e20c43ce80210b82)))) (q (q (ReplayFast.packedGroup 6 0x6140d4400d815a024404680f500060094004846908be030c05f80f7250a4a74882920f0076024c0ef8065006e467c0ea818f229e145c01c9405116600340828119022e3a4c1bb8b86807319c4336800126ba4aa201bc0ad241e0a7c04992850076030c0b6914f006e04fc0004029815a490c857849f245d009614a80ec80131cc40018469015a00140348003015a002407680ad0052009201bd473061e053409a4029801202b4001845f01f61a3c01480370e6648ac92090ad00761ea41149248806f03ec39980c3015a48ac92080c9215a198c01d81c10a12145409a8313249100a6056873322fa49040b691308013000c22f80ad01ea03ec06180bf011a075402180090052077c03287332456490485691310cc64e4c01d80930a2e22cc0e0800d0a96041405e4029815a009639991fe801302b439990ee800702b407a8003004a002487787332209002601280ad000611fc07a80bf011a022404880f7000a0024934802900021a1429988ff26ba050c2a181bb1d0a00fa014c003004a02b407d8009217a024c0029269251e490c06180bf011a00e4139802903aa010c8a7920f0d360a7c434820110de4cec08c81ee8053000c01280ad01f6002485e803901260014934928f248611fc046919f036200a43dc88b5241e069c14f814a805309cc01c8067253a1a043d492ab0d2e113446088c5106a23e4a769355088d002601280ad00121ccc9204009804a02b4004873324690026056800308fe023400481bb024a248c0d5400980ce00a401280ad000611fc07a80f70012010401b80450a9e03e2022c68d011a022404880ad089a231446388f91232111c284803f0216036201bc68d00ce024c05680c3017e023404481d502be0584082834f0e66492c8ff91310a9a077c01b88ce8083001405680688013000c05680910012010c98f87c080131a34033802901260094056800308fe02240a78091000a002490d80a90a9e113464f88c109b24cec93694650d52195400040098d1a0094056800308fe03d4061808d0112024407b88b5016a113446088c511924cec47c84470a1200fc06c81dd00725194004917d020a041c09981bc807f14cc47f876b0606518c08980ba8053009405680fb0e6642b2012c0ad000603d407d8025092e062c0948e25015a1cc439b812d247243c4992868703a50096056800308fe1cdc05681ab025a19f4361804b268e054c3824003815a03d404680910242000c014803f0082127c0d481fd0cea003c01281bb041a036441c871f0e6e22dc91e90f311be080a020c029000603ec39b871f004a42c201fc029000611d407d8041008a00fc8558723004a42da022c00524321c8c0129262808348b43918025251100fe04881e10052000c23a80ad01ea030c05f808d011203dc01f93f903aa03640228105009e0c4c020800b21da071c250872321f6081c87e404f818602b409a87b3029901060278040808b04cc0228130809f019c03191928083024c01c81dd0012232439b922902ae112201fc1e1015a030c05f80f7031e00fc020804f222a451c2a784d1193d013e0b6873722f10106865816d21a100fe0af816128220d3c082803f21ee432c87f854d015d00fe0498737245244bc8fe923300ce134401b81df0a9a270406f402988ea02b407a80fb017e02240028029250649f487c922b216a4984033809303c200fc8a4803702da46540af816128220d3c0828329241207a40ef829f0956078a01fc475015a03d487c92830006030c05f808d012207548ca854f193e13640129286805302b407d80c3000a00a485d90b300ba013c020803f00024fe4848405d8a12145c28a90911e5e4302027c091015a03ec00280292166078407a908b2172000c027809d193e136401290be809f02b407d80f52116001485990bb08ea030c05f808d012203dc0ea8161069e063c0b290c300a2034c2a68c9e805311d405680f5018602fc04680f7000a00ec02e804f220643d404c818f219a05b48698161069e00a4057ce8508ad026600280ad01ea013c87a9103011a00ec02e80c3017e4fe40ea80d9013202bc2848515026a0c4c88440af8ce20702027c091011a00ec02e8003015a03d406180bf0112001404981eb009e48d49469265015e4664031816d22964fe406c81dd0ce209cc06b9405037e22cc17481510019035e2848515026a0c4c94a40af815a057c0b09411069e0414194920b252e077c03286990331017605680c301ee00142a58125015e04440f0937324ce1e9489d926f0a2e19b40e0404f80ce024404480ad01ea11d400181eb012600ec06180bf011a0014027926700ba07540af816122760414194851701ae15340bc931f240a079434d819081af44ec07b818f193e115c6ee84d91eb2128c0d1926c80bb02b48c4854f193e1364012926c809f02b405f80910242013c0b0838700fe05fc3d680b50149013e0488089015a03d400181eb012600ec0a7832902ca035c3a586d3116a0d1c06c80b503ba009403380ad009e017408284ab1076230406d844d09b21a5c95840d7812600ec056802501ae48348ba85890a9e327a06bc067015a1a6c06b917d234613642cf41eb815a0a5c3698025054105961948067015a03d406180bf011a02240ea815f28220d241a7810502ca07940f481e3052e1c2c15041e98d361a5c90941e5a60a) (q (ReplayFast.packedGroup 6 0x2b40918022801b05ac00f80c3004e007c00680f3024202fc0568eb110924b0c4048803018206ec0e240279012143a00fc00d01e6003c00f80c3017e02b400288030376048c0b3851919ea2f2c16781b2803f00340798005100615fc0078509018602fc056812302ce01fc00480b7071e2fba006c00d003e003c012816b017e01440058121033d009600380ad027210dc04a80b90006156a00fc0ad004a004621b801f002100960798809015a200c0e78e04801b0034404807f01e602b40dd8dfd086e007e3b4814c801b0034008c437027203cc06180ad000606ec074801b11e1003607980ad100606ec0e78dfe800f048c0618149086e00340038011019e2efa008c00d018604840a48437000e2e9405f8b4501e602b400582ad001e2f0c3fd81671789001e0068149086e10bc06180bf0022174c0678025000e017c5a58009001e0ab2003c149085e10dc00680110ba6033c01280c3003e2f24191800b171a0ab4063800721ae026c5bd8259059a3b3200fc149085e10dc00680110ba6033c01280ad02a6030c007801f0559009609080c3017e02b459f8077174e054c2bf8bad0552215c47180e700fe1d1c07f85248023033c008401987060162008c011001a052421c843b0186009400c85ae804b009400880270c0a061ca6c84f90afe051c42b8859103e15642218001099a22847ba872f201d009e00680c3017e017c00482ad001e15e2012c00d018602fc5a18011001a030c00380250559001e0c3800d029210dc061800f018e001c5de8bb90916536427c86010d610096008800d029210e421d8019003f200c061800b17950066056809e8023003409080c31746030c090800d017e2cfc0c38149086e10bc0798605004a4b0c475936b26da2dd45c88019174e069427c857f0022137c480855911ca0e5426a88fc8033038c0a48439087602b400f815b01f603c40538018804b030c090800d029210dc21780f311c200440678ba6803306bc00c40118186048405684f90afe004428f80ff0e8e022c011c0770ff6059c5d6401f81e60d0c263815b00e21e84140400d815a00340a0401189f215fc290400d8022175408e800d024202fc05180c7032e2124961819d003e2f9467182a9019e337200fc149001a004408e819d01f610dc0798121004601dc0d5801f08ba0004037872b226d008e1e68121017e02b43eb80050ff606ec00ecdd1035a10ca008c19d024200340a484371b9603bc0068149086e048400880cf1b89006609d80fb09620134115808080230f340a48437017e014400681211b960ff426f8857109603cc06180ad024e389405181cd032a11ec07f400d829210dc21780f3015a0f0c00281bb024e04a471280c7001a004428081b910060372008c42f015a06ec0938129001a0fbc2f9800302420394758811d014a212442687df003e4b0c4728747036a149402b81710f66072a006c0bf00a203942ab400b859e0f0400281b88013030c05f857f0a120b3c1e0854b0012082c9b99133023a047c0019065131605d40dc8e8516750026167800900060072004c0030186142409a857f059e45fc0a380871012487418980c30a1204d47bf80bf0a9602b4478842f01ca002c5a54001801a000405680030031000609180ad0002000c24340018006048c0068009015a41e424086770046004482a805327f201ac2a7800103ba030c48180f7004a41743d986a30f5a420484187450cde1a5c48287390056231c36084e0804b02b482a806b042600943d6802e804b1a6c33340238246009c00480ad001a048c021905d00da1a6c194834f01aa199a00cc00520d50036012800d010600240568123090e120407b8677017e00a4194802d00860d241a783450222082c0a1812700463d2400c40238b7202b424382490046015200cc0ad003248349c49212805b0ca404180ad233a00449fc8f49271200648d2834d22e900a605680830246121c012800d0012009c8ce801127f23d249c487ad2349009e05680bf02c24f6409280cf12b500660308018804b00340418009015a009c2418481004a00148c44025827204dc05f80c3041605849b98329000a01840568f97227649840188085105620a4982870d2826481403d885100020094338811f2809009e0028059015a00348c481210106048c058926702ee009c89d843d01861bd403f88ee804f02b40bb913b0186023a006c083015a04f400681230059009601a80ad0002543c33891f4803320bca09400d827a020c056800d1e92048c24393f9002100360048061010a20a49c18905010602b40b8812325461eb42434009815a000c83a800901e2440402d800d229600648cc816f02e24994946813928aa0ba4189830f252a00047a481012a1d0066056800d2296000c83a800901e2440402d80c31fae48d47ea846127fe04e40848487251a05ec9328043004e0c3c905801900023d24a84800f00664a4c1039290801b02b400480f1220202fc0019075246a05dc0ba816900624a349329199026e158c0b0834b252e482c34c92f4801302b400181030246030c05f80ad000641d4946848102f605c40bb92652332452c03a9319069e0562001c123000a02b4001846900d20024001845f08d202b407d8121001a00a4096845f08d20092006c0ad01f6000c0048469001a1cdc85e400d8e6e0032012c0eb00e6) (ReplayFast.packedGroup 5 0x54c0e3401d8032004c090801d0c4a000c0108cdc8007139c0008443091a00240eb860502520484056800f00ee0034001801f1d3a2124427889311a2137442a8096803f0484061811d1a32028407f401d8032004c09080211b7900660098007024202b400e81bb024a171c0fe80770032071c1e88ead10a624ec42788d10012061c09087fb0daa3c146e1889b0c0a144438b401d800e04846d98dbd1ba218943fd81b719b9006609087fb1b95004e0098009015a061401081d900b200641be88090036200c6bf8dad023605140c9401b800e071a009c005002600241f783c3000e048405f80ad1012200c09180f70036029405581ad0bb210cc0c994e900fa04540e181d0803700241f78007001e01fc00d8de70d2233d200dc00907de001c0058ce70c4e333a009c15d025200340038121015a000c091817f01c2006c023848902c6004ca3180fd070d006e056800302fe02c42448079020628b40d54013800604a400380ad264e1fc41d3839d024605fc0708047091206843d484b6802304a4056817c801b02b40c440098012048405f80ad001a0304010815d02fe058406580f8801b001c05f81210022002609180bf001a0144056801b1012004c00781530aae00244018bee8027006c05f800d00a2004c1e18121188e04ac60d815d0181006e05f8121015a00840c280c0802702fc00680510242030c0568b3f00260ab4091800900be06142bc4013817e030c0078b4b02420312006c00d017e04e400380c3015a00740a9901d030a01fc0be87610096155c0aa85b300060634992801b2622000466180050e6e02cc3d68012803b02fc09080c1002f04e409780ad02cd004660f80c3167e003c0f3400d824202fc09c8007183e030c59f812f015a049c61081290c4a03040078be4800f0034090800700ee00443fd8016802302b40084017819e007c0068121000e01dc1e880bf000a005c0b5801c802f00340798121015a073c6e54007819e001c01286dd0dc6003c00f800d0242030c05f80ad0246054c00b8c2519ba37146e88023085604f406588492586315c068807f02fa060c06681350b660434a23822b0091005e0918025003e003409080c3017e02b400b8c23023a15fc03f813522661cdc8a64017815a048c0a98025001e003409080171b96336c6dd82c5113e1a8468c8d85100a323200bc147015a054c00787d7003e003409080170afe338c1e680052a2d008e012800f003e003409080bf184a33746e281db1ba1007e0068121018602fc00f8025019e2e9c0d28123018604845d2857f017e2cfc0568153175a0aa442c807f108a03fc0028180803f003409080f30186))) (q (ReplayFast.packedGroup 3 0xc0a380bf015a00140ae817f02e5001600480030186000400582ad001e009a001c8090002030c5e480110b5d00060018007001200642a580130242000400a8d5100fe02aa000c0130032000c00280070012051c2a581210186075c24684e70002110c82d823d01a2003401e8d2104be0b0c08786f707d20722006c4e70002110c00483fd0df60722002c009000e04846d78dc30bb20ff43fd94e900ee01fc6a940038032004c0908129002201dc0018005001a36ea002c3d10012051c00284328007004c0908019002201dc2ed80090c02005c00d86250006336c2bf819a8033007400c8013000e04840568db3026e) (q (ReplayFast.packedGroup 1 0x2fc056802102ba05fc0d28172800b000400380c30242000c5d080bf015a1fa428e8185034a00345d140038002030c05680030042061401340038012) (ReplayFast.packedGroup 0 0xc30002000c0908005175a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37703 : (runProg 6 (evenMask 217) (s37703,get4 s37703 0) p37703).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H3_R1.H4 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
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
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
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
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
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
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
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
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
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
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1153 := (m.upC 22 0 [23, 18, 30] (by decide))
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
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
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
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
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
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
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
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1478 := (m.upC 28 0 [24, 12] (by decide))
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
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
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
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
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
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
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
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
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
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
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
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2441 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2447 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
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
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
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
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2842 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2848 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2849 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2851 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2854 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2855 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2857 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2858 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2860 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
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
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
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
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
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
  have Z3105 := (m.sepC 60 (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3171 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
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
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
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
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3942 := (m.poolC true [38] [16, 32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4257 := (m.poolC true [19, 22] [16] 0 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4265 := (m.poolC true [19, 26] [16] 0 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4277 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4295 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4375 := (m.poolC true [22, 26] [32] 0 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4398 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4439 := (m.poolC true [25, 38] [32] 0 0 (by decide))
  have Z4440 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4472 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4483 := (m.poolC true [26, 38] [32] 0 0 (by decide))
  have Z4484 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4533 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4631 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4632 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4648 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [12, 60] 1 0 (by decide))
  have Z5886 := (m.poolC false [9] [12, 60] 0 1 (by decide))
  have Z5899 := (m.poolC false [17] [12, 60] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [12, 60] 1 0 (by decide))
  have Z5935 := (m.poolC false [53] [12, 60] 1 0 (by decide))
  have Z5939 := (m.poolC false [54] [12, 60] 1 0 (by decide))
  have Z5942 := (m.poolC false [57] [12, 60] 0 1 (by decide))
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
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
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
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6171 := (m.poolC false [9, 10] [60] 0 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6191 := (m.poolC false [9, 27] [60] 0 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6203 := (m.poolC false [9, 39] [60] 0 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6207 := (m.poolC false [9, 43] [60] 0 0 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6251 := (m.poolC false [10, 27] [60] 0 0 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6267 := (m.poolC false [10, 43] [60] 0 0 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6271 := (m.poolC false [10, 51] [60] 0 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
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
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6467 := (m.poolC false [23, 43] [60] 0 0 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6471 := (m.poolC false [23, 51] [60] 0 0 (by decide))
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
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [27, 57] [12] 1 0 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 58] [12] 1 0 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [60] 0 0 (by decide))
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
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6611 := (m.poolC false [39, 53] [60] 0 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6635 := (m.poolC false [43, 53] [60] 0 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6642 := (m.poolC false [43, 57] [12] 1 0 (by decide))
  have Z6646 := (m.poolC false [43, 58] [12] 1 0 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6681 := (m.poolC false [53, 58] [12] 0 0 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6683 := (m.poolC false [53, 58] [60] 0 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 58] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 27, 58] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 58] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 23, 53] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 27, 53] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [10, 51, 57] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [10, 53, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [10, 54, 57] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 39, 58] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 58] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 51, 58] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 54, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 54, 58] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  intro h12 h20 h56 h64 h72 h80 h88 h100 h103 h124
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u76 := (R u12 Z565 12)
  have u16 := (R u80 Z777 80)
  have u29 := Z1466
  have u93 := Z1467
  have u36 := (R u100 Z1818 100)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u120 := (R u56 Z2840 56)
  have u60 := (R u124 Z3052 124)
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s37703 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R u64 (R u56 Z3272 56) 64),Z6618,(R u1 Z3 1)⟩,⟨Z925,Z4314,(R Z7572 u88 88),Z925⟩,⟨(R u93 Z1581 93),Z5236,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u45 Z2395 45),Z5845,(R u45 Z2395 45),(R u45 Z2395 45)⟩⟩,⟨⟨Z139,Z3540,Z6860,Z139⟩,⟨Z1121,(R Z4483 u103 103),Z7739,Z1121⟩,⟨(R u100 Z1866 100),(R Z5352 u20 20),(R u100 Z1866 100),(R u100 Z1866 100)⟩,⟨(R u113 Z2556 113),Z6078,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R u80 (R u72 Z397 72) 80),Z3738,Z7137,(R u80 (R u72 Z397 72) 80)⟩,⟨Z1333,Z4654,Z1333,Z1333⟩,⟨(R u109 Z2121 109),Z5514,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2828,Z6254,Z2828,Z2828⟩⟩,⟨⟨(R (R u12 Z588 12) u16 16),Z4172,(R Z7337 u88 88),(R (R u12 Z588 12) u16 16)⟩,⟨(R u124 Z1452 124),Z5116,(R u124 Z1452 124),(R u124 Z1452 124)⟩,⟨(R u12 Z2249 12),Z5654,(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨(R Z3023 u60 60),(R Z6476 u88 88),(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3335,Z6658,(R u65 Z28 65)⟩,⟨Z968,Z4362,(R Z7638 u88 88),Z968⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5260 u103 103),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u80 Z2468 80),Z5962,(R u80 Z2468 80),(R u80 Z2468 80)⟩⟩,⟨⟨Z244,Z3594,Z6951,Z244⟩,⟨Z1155,Z4520,Z7799,Z1155⟩,⟨Z1940,(R (R Z5392 u20 20) u103 103),Z1940,Z1940⟩,⟨(R u113 Z2604 113),Z6126,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z478,Z3847,(R Z7203 u88 88),Z478⟩,⟨Z1356,Z4692,Z1356,Z1356⟩,⟨Z2158,Z5541,Z2158,Z2158⟩,⟨(R u64 (R u56 Z2849 56) 64),Z6286,(R u64 (R u56 Z2849 56) 64),(R u64 (R u56 Z2849 56) 64)⟩⟩,⟨⟨(R u80 Z709 80),Z4210,Z7372,(R u80 Z709 80)⟩,⟨(R u93 Z1486 93),Z5139,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u45 Z2300 45),Z5692,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z3045,Z6512,Z3045,Z3045⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3432,Z6696,(R u1 Z45 1)⟩,⟨Z1023,Z4403,(R Z7660 u88 88),Z1023⟩,⟨Z1763,Z5296,Z1763,Z1763⟩,⟨(R u113 Z2507 113),Z6000,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨(R u72 Z286 72),Z3644,Z7013,(R u72 Z286 72)⟩,⟨(R Z1196 u88 88),Z4550,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z1971,Z5432,Z1971,Z1971⟩,⟨Z2681,Z6184,Z2681,Z2681⟩⟩,⟨⟨(R u12 Z515 12),Z3882,Z7244,(R u12 Z515 12)⟩,⟨Z1386,Z5064,Z1386,Z1386⟩,⟨Z2184,Z5587,Z2184,Z2184⟩,⟨(R u113 Z2933 113),Z6410,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u80 Z758 80),Z4247,Z7494,(R u80 Z758 80)⟩,⟨(R u29 Z1502 29),Z5173,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 Z2325 109),(R Z5730 u103 103),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R (R u124 Z3103 124) u128 128),Z6546,(R (R u124 Z3103 124) u128 128),(R (R u124 Z3103 124) u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3488,(R Z6819 u88 88),(R u1 Z92 1)⟩,⟨(R u93 Z1076 93),Z4446,Z7689,(R u93 Z1076 93)⟩,⟨(R u100 Z1849 100),(R Z5329 u20 20),(R u100 Z1849 100),(R u100 Z1849 100)⟩,⟨(R u49 Z2524 49),Z6035,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R u72 Z328 72),Z3707,Z7089,(R u72 Z328 72)⟩,⟨(R u93 Z1292 93),Z4619,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2003,Z5462,Z2003,Z2003⟩,⟨Z2770,Z6210,Z2770,Z2770⟩⟩,⟨⟨(R Z561 u76 76),Z4142,Z7284,(R Z561 u76 76)⟩,⟨Z1409,Z5088,Z1409,Z1409⟩,⟨Z2224,Z5620,Z2224,Z2224⟩,⟨(R u124 Z2984 124),Z6444,(R u124 Z2984 124),(R u124 Z2984 124)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z4272 u20 20),Z7531,(R u49 (R u1 Z850 1) 49)⟩,⟨(R u93 Z1534 93),(R Z5207 u20 20),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u109 Z2358 109),Z5801,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨(R Z3206 u128 128),Z6582,(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),(R u64 (R u56 Z3279 56) 64),Z6630,(R u1 Z8 1)⟩,⟨Z930,Z4322,Z7589,Z930⟩,⟨(R u93 Z1591 93),Z5241,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u109 Z2409 109),Z5862,(R u109 Z2409 109),(R u109 Z2409 109)⟩⟩,⟨⟨(R u100 (R u72 Z174 72) 100),Z3550,Z6887,(R u100 (R u72 Z174 72) 100)⟩,⟨Z1139,Z4490,Z7750,Z1139⟩,⟨(R u100 Z1870 100),(R Z5362 u20 20),(R u100 Z1870 100),(R u100 Z1870 100)⟩,⟨(R u49 Z2576 49),Z6086,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R u65 Z434 65),Z3759,Z7149,(R u65 Z434 65)⟩,⟨Z1343,Z4667,Z1343,Z1343⟩,⟨Z2136,Z5520,Z2136,Z2136⟩,⟨(R (R Z2836 u103 103) u120 120),Z6262,(R (R Z2836 u103 103) u120 120),(R (R Z2836 u103 103) u120 120)⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z4186,Z7345,(R u109 (R u93 Z654 93) 109)⟩,⟨(R u29 Z1468 29),Z5121,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u100 Z2270 100),Z5658,(R u100 Z2270 100),(R u100 Z2270 100)⟩,⟨(R u124 Z3029 124),(R Z6484 u88 88),(R u124 Z3029 124),(R u124 Z3029 124)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3351,Z6666,(R u65 Z32 65)⟩,⟨Z972,Z4370,(R Z7643 u88 88),Z972⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5266,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u80 Z2479 80),Z5974,(R u80 Z2479 80),(R u80 Z2479 80)⟩⟩,⟨⟨Z265,Z3614,Z6957,Z265⟩,⟨Z1165,Z4527,Z7805,Z1165⟩,⟨Z1948,(R Z5398 u20 20),Z1948,Z1948⟩,⟨(R u113 Z2614 113),Z6138,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z502,Z3855,Z7216,Z502⟩,⟨Z1360,Z4706,Z1360,Z1360⟩,⟨Z2162,(R Z5559 u103 103),Z2162,Z2162⟩,⟨(R u56 Z2853 56),Z6362,(R u56 Z2853 56),(R u56 Z2853 56)⟩⟩,⟨⟨Z715,(R Z4223 u103 103),Z7379,Z715⟩,⟨(R u93 Z1490 93),Z5143,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2313 109),Z5700,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R u124 Z3082 124),Z6520,(R u124 Z3082 124),(R u124 Z3082 124)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3451,(R Z6752 u88 88),(R u65 Z65 65)⟩,⟨Z1030,Z4418,(R Z7664 u88 88),Z1030⟩,⟨(R Z1787 u36 36),Z5302,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u113 Z2511 113),Z6008,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z290,Z3651,Z7042,Z290⟩,⟨Z1203,(R Z4591 u103 103),Z1203,Z1203⟩,⟨Z1975,Z5437,Z1975,Z1975⟩,⟨(R u113 Z2719 113),Z6191,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u12 Z522 12),(R Z3942 u103 103),Z7249,(R u12 Z522 12)⟩,⟨Z1392,Z5068,Z1392,Z1392⟩,⟨Z2188,Z5592,Z2188,Z2188⟩,⟨Z2952,Z6418,Z2952,Z2952⟩⟩,⟨⟨(R u80 Z806 80),Z4252,(R Z7503 u88 88),(R u80 Z806 80)⟩,⟨(R u29 Z1506 29),Z5181,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u45 Z2330 45),Z5736,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R u45 (R u29 Z3121 29) 45),Z6554,(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3495,(R Z6824 u88 88),(R u1 Z102 1)⟩,⟨(R u93 Z1088 93),Z4452,Z7706,(R u93 Z1088 93)⟩,⟨(R u100 Z1854 100),(R Z5334 u20 20),(R u100 Z1854 100),(R u100 Z1854 100)⟩,⟨(R u49 Z2528 49),Z6046,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R u72 Z334 72),Z3715,Z7099,(R u72 Z334 72)⟩,⟨Z1307,(R Z4626 u103 103),Z1307,Z1307⟩,⟨(R u56 Z2038 56),(R Z5482 u103 103),(R u56 Z2038 56),(R u56 Z2038 56)⟩,⟨Z2780,Z6218,Z2780,Z2780⟩⟩,⟨⟨(R u12 Z567 12),Z4147,Z7309,(R u12 Z567 12)⟩,⟨Z1413,Z5093,Z1413,Z1413⟩,⟨Z2232,(R Z5627 u103 103),Z2232,Z2232⟩,⟨(R u124 Z2988 124),(R Z6456 u88 88),(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z4282 u20 20) u103 103),Z7541,(R u113 (R u65 Z876 65) 113)⟩,⟨Z1553,Z5216,Z1553,Z1553⟩,⟨(R u109 Z2362 109),Z5809,(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨Z3211,Z6590,Z3211,Z3211⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3318,Z6636,(R u65 Z20 65)⟩,⟨Z934,Z4336,Z7608,Z934⟩,⟨(R u93 Z1595 93),Z5247,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u109 Z2421 109),Z5899,(R u109 Z2421 109),(R u109 Z2421 109)⟩⟩,⟨⟨(R u100 (R u72 Z186 72) 100),Z3569,Z6909,(R u100 (R u72 Z186 72) 100)⟩,⟨(R Z1144 u88 88),Z4496,Z7771,(R Z1144 u88 88)⟩,⟨(R u109 Z1906 109),(R Z5368 u20 20),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u49 Z2586 49),Z6094,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨(R u65 Z447 65),Z3767,(R Z7176 u88 88),(R u65 Z447 65)⟩,⟨Z1348,Z4672,Z1348,Z1348⟩,⟨Z2144,Z5530,Z2144,Z2144⟩,⟨(R u56 Z2841 56),Z6268,(R u56 Z2841 56),(R u56 Z2841 56)⟩⟩,⟨⟨Z671,(R Z4192 u20 20),Z7349,Z671⟩,⟨(R u29 Z1474 29),Z5127,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u124 (R u100 Z2276 100) 124),Z5675,(R u124 (R u100 Z2276 100) 124),(R u124 (R u100 Z2276 100) 124)⟩,⟨(R u124 Z3033 124),Z6496,(R u124 Z3033 124),(R u124 Z3033 124)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3359,Z6678,(R u1 Z37 1)⟩,⟨Z983,Z4379,(R Z7647 u88 88),Z983⟩,⟨(R Z1734 u36 36),Z5280,(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨(R u49 Z2493 49),(R Z5984 u88 88),(R u49 Z2493 49),(R u49 Z2493 49)⟩⟩,⟨⟨(R u72 Z275 72),Z3620,(R Z6978 u88 88),(R u72 Z275 72)⟩,⟨Z1172,Z4532,Z7813,Z1172⟩,⟨Z1957,(R Z5407 u20 20),Z1957,Z1957⟩,⟨Z2626,Z6150,Z2626,Z2626⟩⟩,⟨⟨(R Z506 u76 76),Z3866,(R Z7230 u88 88),(R Z506 u76 76)⟩,⟨Z1374,Z4731,Z1374,Z1374⟩,⟨Z2176,Z5567,Z2176,Z2176⟩,⟨(R u64 (R u56 Z2857 56) 64),Z6374,(R u64 (R u56 Z2857 56) 64),(R u64 (R u56 Z2857 56) 64)⟩⟩,⟨⟨(R Z745 u16 16),Z4228,Z7388,(R Z745 u16 16)⟩,⟨(R u93 Z1494 93),Z5159,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2317 109),Z5718,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R u124 Z3092 124),Z6528,(R u124 Z3092 124),(R u124 Z3092 124)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3456,(R Z6767 u88 88),(R u65 Z69 65)⟩,⟨(R Z1037 u88 88),Z4428,(R Z7673 u88 88),(R Z1037 u88 88)⟩,⟨(R u100 Z1799 100),(R Z5313 u20 20),(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R u113 Z2515 113),Z6016,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z300,Z3675,Z7058,Z300⟩,⟨(R (R Z1222 u8 8) u20 20),Z4596,(R (R Z1222 u8 8) u20 20),(R (R Z1222 u8 8) u20 20)⟩,⟨Z1984,Z5443,Z1984,Z1984⟩,⟨(R u56 Z2736 56),Z6198,(R u56 Z2736 56),(R u56 Z2736 56)⟩⟩,⟨⟨Z538,(R Z4126 u20 20),Z7267,Z538⟩,⟨Z1400,(R Z5075 u20 20),Z1400,Z1400⟩,⟨Z2199,Z5599,Z2199,Z2199⟩,⟨(R Z2968 u60 60),Z6426,(R Z2968 u60 60),(R Z2968 u60 60)⟩⟩,⟨⟨(R u80 Z813 80),(R Z4258 u20 20),(R Z7507 u88 88),(R u80 Z813 80)⟩,⟨(R u29 Z1510 29),Z5192,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u45 Z2334 45),Z5742,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨(R u109 (R u93 Z3147 93) 109),Z6562,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3501,Z6840,(R u65 Z117 65)⟩,⟨Z1101,Z4466,Z7710,Z1101⟩,⟨(R u100 Z1858 100),(R Z5340 u20 20),(R u100 Z1858 100),(R u100 Z1858 100)⟩,⟨(R u49 Z2532 49),(R Z6056 u88 88),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R u80 (R u72 Z381 72) 80),Z3721,(R Z7112 u88 88),(R u80 (R u72 Z381 72) 80)⟩,⟨Z1322,(R Z4632 u103 103),Z1322,Z1322⟩,⟨(R u100 (R u72 Z2069 72) 100),Z5494,(R u100 (R u72 Z2069 72) 100),(R u100 (R u72 Z2069 72) 100)⟩,⟨(R Z2784 u120 120),Z6238,(R Z2784 u120 120),(R Z2784 u120 120)⟩⟩,⟨⟨(R u12 Z574 12),(R Z4160 u103 103),Z7314,(R u12 Z574 12)⟩,⟨(R u12 Z1425 12),Z5101,(R u12 Z1425 12),(R u12 Z1425 12)⟩,⟨Z2237,Z5636,Z2237,Z2237⟩,⟨Z2997,(R Z6464 u88 88),Z2997,Z2997⟩⟩,⟨⟨(R Z906 u20 20),(R Z4292 u20 20),Z7546,(R Z906 u20 20)⟩,⟨(R u29 Z1557 29),Z5222,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨Z2381,(R Z5821 u103 103),Z2381,Z2381⟩,⟨(R Z3258 u128 128),Z6604,(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3326,Z6646,(R u65 Z24 65)⟩,⟨(R Z959 u20 20),Z4347,(R Z7633 u88 88),(R Z959 u20 20)⟩,⟨(R u80 Z1638 80),Z5253,(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨(R u64 Z2441 64),Z5942,(R u64 Z2441 64),(R u64 Z2441 64)⟩⟩,⟨⟨(R u65 Z226 65),Z3575,Z6946,(R u65 Z226 65)⟩,⟨Z1149,Z4510,Z7777,Z1149⟩,⟨Z1925,(R Z5385 u20 20),Z1925,Z1925⟩,⟨(R u49 Z2590 49),Z6116,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R u12 Z462 12),Z3799,Z7180,(R u12 Z462 12)⟩,⟨Z1352,Z4687,Z1352,Z1352⟩,⟨Z2152,Z5535,Z2152,Z2152⟩,⟨(R u64 (R u56 Z2845 56) 64),Z6274,(R u64 (R u56 Z2845 56) 64),(R u64 (R u56 Z2845 56) 64)⟩⟩,⟨⟨(R Z694 u16 16),Z4202,Z7362,(R Z694 u16 16)⟩,⟨(R u29 Z1478 29),Z5132,(R u29 Z1478 29),(R u29 Z1478 29)⟩,⟨(R u124 (R u100 Z2285 100) 124),(R Z5685 u103 103),(R u124 (R u100 Z2285 100) 124),(R u124 (R u100 Z2285 100) 124)⟩,⟨Z3038,Z6504,Z3038,Z3038⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3382,Z6683,(R u1 Z41 1)⟩,⟨Z988,(R Z4392 u103 103),(R Z7654 u88 88),Z988⟩,⟨(R u100 Z1750 100),(R Z5290 u103 103),(R u100 Z1750 100),(R u100 Z1750 100)⟩,⟨(R u49 Z2498 49),Z5992,(R u49 Z2498 49),(R u49 Z2498 49)⟩⟩,⟨⟨Z282,Z3637,Z7001,Z282⟩,⟨Z1192,Z4536,Z7835,Z1192⟩,⟨Z1966,Z5419,Z1966,Z1966⟩,⟨(R u124 Z2663 124),Z6171,(R u124 Z2663 124),(R u124 Z2663 124)⟩⟩,⟨⟨Z510,Z3876,(R Z7234 u88 88),Z510⟩,⟨Z1382,Z5059,Z1382,Z1382⟩,⟨Z2180,Z5575,Z2180,Z2180⟩,⟨(R u49 Z2895 49),Z6390,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z750,Z4234,(R Z7489 u88 88),Z750⟩,⟨(R u93 Z1498 93),(R Z5166 u103 103),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u109 Z2321 109),Z5724,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R (R u124 Z3099 124) u128 128),Z6538,(R (R u124 Z3099 124) u128 128),(R (R u124 Z3099 124) u128 128)⟩⟩⟩,⟨⟨⟨Z88,Z3463,(R Z6794 u88 88),Z88⟩,⟨Z1042,(R Z4439 u103 103),(R Z7679 u88 88),Z1042⟩,⟨(R u100 Z1845 100),(R Z5322 u20 20),(R u100 Z1845 100),(R u100 Z1845 100)⟩,⟨(R u113 Z2519 113),Z6024,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R Z322 u8 8),Z3684,Z7085,(R Z322 u8 8)⟩,⟨(R u29 Z1267 29),Z4604,(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨Z1996,(R Z5456 u103 103),Z1996,Z1996⟩,⟨(R u56 Z2750 56),Z6204,(R u56 Z2750 56),(R u56 Z2750 56)⟩⟩,⟨⟨Z557,Z4134,Z7272,Z557⟩,⟨Z1404,(R Z5081 u20 20),Z1404,Z1404⟩,⟨Z2211,Z5603,Z2211,Z2211⟩,⟨(R u124 Z2976 124),Z6434,(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨(R u80 (R u72 Z823 72) 80),(R Z4265 u20 20),Z7523,(R u80 (R u72 Z823 72) 80)⟩,⟨(R u93 Z1530 93),(R Z5197 u20 20),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u45 Z2338 45),(R Z5791 u103 103),(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨(R u64 Z3169 64),Z6574,(R u64 Z3169 64),(R u64 Z3169 64)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3528,Z6856,(R u65 Z127 65)⟩,⟨Z1114,Z4471,Z7723,Z1114⟩,⟨(R u100 Z1862 100),(R Z5346 u20 20),(R u100 Z1862 100),(R u100 Z1862 100)⟩,⟨(R u113 Z2552 113),Z6066,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R u80 (R u72 Z388 72) 80),Z3729,Z7129,(R u80 (R u72 Z388 72) 80)⟩,⟨Z1328,(R Z4648 u103 103),Z1328,Z1328⟩,⟨(R u45 Z2084 45),Z5502,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u56 Z2789 56),(R Z6248 u88 88),(R u56 Z2789 56),(R u56 Z2789 56)⟩⟩,⟨⟨(R u12 Z581 12),Z4166,(R Z7333 u88 88),(R u12 Z581 12)⟩,⟨Z1444,Z5110,Z1444,Z1444⟩,⟨Z2241,Z5642,Z2241,Z2241⟩,⟨Z3018,(R Z6470 u88 88),Z3018,Z3018⟩⟩,⟨⟨Z921,(R Z4306 u20 20),Z7559,Z921⟩,⟨(R u29 Z1567 29),Z5230,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u45 Z2385 45),(R Z5831 u103 103),(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3263,Z6611,Z3263,Z3263⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R u64 (R u56 Z3273 56) 64),Z6620,(R u1 Z4 1)⟩,⟨Z926,Z4316,(R Z7573 u88 88),Z926⟩,⟨(R u93 Z1582 93),Z5238,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u45 Z2396 45),Z5846,(R u45 Z2396 45),(R u45 Z2396 45)⟩⟩,⟨⟨Z141,Z3542,Z6861,Z141⟩,⟨Z1127,(R Z4484 u103 103),Z7741,Z1127⟩,⟨(R u100 Z1867 100),(R Z5354 u20 20),(R u100 Z1867 100),(R u100 Z1867 100)⟩,⟨(R u113 Z2557 113),Z6080,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R (R u72 Z402 72) u88 88),Z3741,Z7145,(R (R u72 Z402 72) u88 88)⟩,⟨Z1335,Z4655,Z1335,Z1335⟩,⟨(R u109 Z2122 109),Z5515,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2831,Z6256,Z2831,Z2831⟩⟩,⟨⟨Z618,Z4182,(R Z7338 u88 88),Z618⟩,⟨(R u124 Z1454 124),Z5118,(R u124 Z1454 124),(R u124 Z1454 124)⟩,⟨(R u12 Z2255 12),(R Z5655 u103 103),(R u12 Z2255 12),(R u12 Z2255 12)⟩,⟨(R Z3024 u60 60),(R Z6478 u88 88),(R Z3024 u60 60),(R Z3024 u60 60)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3337,Z6660,(R u65 Z29 65)⟩,⟨Z969,Z4366,(R Z7639 u88 88),Z969⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5261,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u80 Z2470 80),Z5964,(R u80 Z2470 80),(R u80 Z2470 80)⟩⟩,⟨⟨Z247,Z3595,Z6952,Z247⟩,⟨Z1158,(R Z4523 u103 103),Z7801,Z1158⟩,⟨Z1943,(R (R Z5395 u20 20) u103 103),Z1943,Z1943⟩,⟨(R u113 Z2605 113),Z6130,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z491,Z3848,Z7207,Z491⟩,⟨Z1357,Z4702,Z1357,Z1357⟩,⟨Z2159,Z5554,Z2159,Z2159⟩,⟨(R u56 Z2850 56),Z6350,(R u56 Z2850 56),(R u56 Z2850 56)⟩⟩,⟨⟨(R u80 Z710 80),Z4211,Z7373,(R u80 Z710 80)⟩,⟨(R u93 Z1487 93),(R Z5140 u103 103),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u45 Z2304 45),Z5693,(R u45 Z2304 45),(R u45 Z2304 45)⟩,⟨Z3051,Z6514,Z3051,Z3051⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3433,Z6726,(R u65 Z62 65)⟩,⟨Z1024,Z4404,(R Z7661 u88 88),Z1024⟩,⟨Z1765,Z5297,Z1765,Z1765⟩,⟨(R u113 Z2508 113),Z6002,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨(R u72 Z287 72),Z3645,Z7014,(R u72 Z287 72)⟩,⟨(R Z1197 u88 88),Z4551,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z1972,Z5434,Z1972,Z1972⟩,⟨(R u113 Z2708 113),(R Z6186 u88 88),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u12 Z517 12),Z3883,Z7245,(R u12 Z517 12)⟩,⟨Z1388,(R Z5065 u103 103),Z1388,Z1388⟩,⟨Z2185,Z5589,Z2185,Z2185⟩,⟨(R u113 Z2934 113),Z6412,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z767,Z4248,Z7495,Z767⟩,⟨(R u29 Z1503 29),Z5176,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u109 Z2326 109),(R Z5731 u103 103),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R (R u124 Z3104 124) u128 128),Z6548,(R (R u124 Z3104 124) u128 128),(R (R u124 Z3104 124) u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3489,(R Z6821 u88 88),(R u1 Z99 1)⟩,⟨(R u93 Z1077 93),Z4447,Z7693,(R u93 Z1077 93)⟩,⟨(R u100 Z1850 100),(R Z5331 u20 20),(R u100 Z1850 100),(R u100 Z1850 100)⟩,⟨(R u49 Z2525 49),Z6036,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R u72 Z329 72),Z3708,Z7091,(R u72 Z329 72)⟩,⟨(R u93 Z1293 93),Z4620,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2030,Z5463,Z2030,Z2030⟩,⟨Z2777,Z6212,Z2777,Z2777⟩⟩,⟨⟨(R Z562 u76 76),Z4143,Z7285,(R Z562 u76 76)⟩,⟨Z1410,Z5089,Z1410,Z1410⟩,⟨Z2225,Z5623,Z2225,Z2225⟩,⟨(R u124 Z2985 124),(R Z6450 u88 88),(R u124 Z2985 124),(R u124 Z2985 124)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z4277 u20 20),Z7533,(R u113 (R u65 Z866 65) 113)⟩,⟨(R u93 Z1535 93),Z5209,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u109 Z2359 109),Z5802,(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨(R Z3207 u128 128),Z6584,(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R u64 Z3280 64),Z6632,(R u1 Z11 1)⟩,⟨Z931,Z4326,Z7597,Z931⟩,⟨(R u93 Z1592 93),Z5242,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u109 Z2411 109),Z5868,(R u109 Z2411 109),(R u109 Z2411 109)⟩⟩,⟨⟨(R u72 Z179 72),Z3563,Z6893,(R u72 Z179 72)⟩,⟨Z1140,Z4492,Z7761,Z1140⟩,⟨Z1871,(R (R Z5365 u20 20) u103 103),Z1871,Z1871⟩,⟨(R u49 Z2577 49),Z6088,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨(R u65 Z440 65),Z3760,Z7150,(R u65 Z440 65)⟩,⟨Z1344,Z4668,Z1344,Z1344⟩,⟨Z2138,Z5521,Z2138,Z2138⟩,⟨(R (R Z2837 u103 103) u120 120),Z6264,(R (R Z2837 u103 103) u120 120),(R (R Z2837 u103 103) u120 120)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4187,Z7346,(R u109 (R u93 Z660 93) 109)⟩,⟨(R u29 Z1470 29),Z5122,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u124 Z2271 124),Z5661,(R u124 Z2271 124),(R u124 Z2271 124)⟩,⟨(R u124 Z3030 124),(R Z6486 u88 88),(R u124 Z3030 124),(R u124 Z3030 124)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3352,Z6668,(R u65 Z34 65)⟩,⟨Z979,Z4374,(R Z7644 u88 88),Z979⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5267,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R Z2482 u128 128),Z5978,(R Z2482 u128 128),(R Z2482 u128 128)⟩⟩,⟨⟨Z267,Z3615,(R Z6972 u88 88),Z267⟩,⟨Z1167,Z4528,Z7806,Z1167⟩,⟨Z1949,(R Z5401 u20 20),Z1949,Z1949⟩,⟨(R u113 Z2615 113),Z6142,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z503,Z3856,Z7219,Z503⟩,⟨Z1368,Z4707,Z1368,Z1368⟩,⟨Z2170,(R Z5560 u103 103),Z2170,Z2170⟩,⟨(R u64 (R u56 Z2854 56) 64),Z6366,(R u64 (R u56 Z2854 56) 64),(R u64 (R u56 Z2854 56) 64)⟩⟩,⟨⟨Z722,(R Z4224 u103 103),Z7383,Z722⟩,⟨(R u93 Z1491 93),Z5146,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2314 109),Z5701,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R u124 Z3086 124),Z6522,(R u124 Z3086 124),(R u124 Z3086 124)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3452,Z6753,(R u65 Z66 65)⟩,⟨Z1031,Z4422,(R Z7665 u88 88),Z1031⟩,⟨(R Z1788 u36 36),Z5305,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u113 Z2512 113),Z6010,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z292,Z3671,Z7043,Z292⟩,⟨(R u56 Z1205 56),(R Z4592 u103 103),(R u56 Z1205 56),(R u56 Z1205 56)⟩,⟨Z1976,Z5438,Z1976,Z1976⟩,⟨(R u113 Z2720 113),Z6192,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z524,Z4122,Z7257,Z524⟩,⟨Z1394,Z5071,Z1394,Z1394⟩,⟨Z2189,Z5593,Z2189,Z2189⟩,⟨Z2963,Z6420,Z2963,Z2963⟩⟩,⟨⟨(R u80 Z807 80),(R Z4254 u20 20),(R Z7504 u88 88),(R u80 Z807 80)⟩,⟨(R u29 Z1507 29),Z5182,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u45 Z2331 45),Z5737,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R u45 (R u29 Z3124 29) 45),Z6556,(R u45 (R u29 Z3124 29) 45),(R u45 (R u29 Z3124 29) 45)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3496,Z6831,(R u1 Z103 1)⟩,⟨Z1091,Z4462,Z7707,Z1091⟩,⟨(R u100 Z1855 100),(R Z5335 u20 20),(R u100 Z1855 100),(R u100 Z1855 100)⟩,⟨(R u49 Z2529 49),Z6050,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z340,Z3716,Z7103,Z340⟩,⟨Z1311,(R Z4627 u103 103),Z1311,Z1311⟩,⟨(R u56 Z2044 56),(R Z5483 u103 103),(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨(R Z2781 u120 120),Z6220,(R Z2781 u120 120),(R Z2781 u120 120)⟩⟩,⟨⟨(R u12 Z568 12),Z4148,Z7310,(R u12 Z568 12)⟩,⟨Z1414,Z5096,Z1414,Z1414⟩,⟨Z2233,(R Z5630 u103 103),Z2233,Z2233⟩,⟨Z2989,(R Z6458 u88 88),Z2989,Z2989⟩⟩,⟨⟨Z883,(R (R Z4284 u20 20) u103 103),Z7542,Z883⟩,⟨(R u29 Z1554 29),Z5217,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u109 Z2363 109),Z5810,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨(R u64 Z3216 64),Z6592,(R u64 Z3216 64),(R u64 Z3216 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3319,Z6638,(R u65 Z21 65)⟩,⟨Z936,(R Z4338 u103 103),Z7610,Z936⟩,⟨Z1606,Z5249,Z1606,Z1606⟩,⟨(R u109 Z2424 109),Z5915,(R u109 Z2424 109),(R u109 Z2424 109)⟩⟩,⟨⟨(R u1 Z195 1),Z3570,Z6918,(R u1 Z195 1)⟩,⟨(R Z1145 u88 88),Z4506,Z7772,(R Z1145 u88 88)⟩,⟨(R u109 Z1917 109),(R Z5371 u20 20),(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R u49 Z2587 49),Z6102,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z455,Z3773,Z7177,Z455⟩,⟨Z1349,Z4675,Z1349,Z1349⟩,⟨Z2145,Z5531,Z2145,Z2145⟩,⟨(R u64 (R u56 Z2842 56) 64),Z6270,(R u64 (R u56 Z2842 56) 64),(R u64 (R u56 Z2842 56) 64)⟩⟩,⟨⟨Z689,Z4194,Z7353,Z689⟩,⟨(R u29 Z1475 29),Z5129,(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u100 Z2279 100),Z5678,(R u100 Z2279 100),(R u100 Z2279 100)⟩,⟨(R u124 Z3034 124),Z6498,(R u124 Z3034 124),(R u124 Z3034 124)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3372,Z6680,(R u1 Z38 1)⟩,⟨Z984,Z4386,(R Z7650 u88 88),Z984⟩,⟨(R Z1735 u36 36),Z5284,(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R u49 Z2494 49),Z5986,(R u49 Z2494 49),(R u49 Z2494 49)⟩⟩,⟨⟨(R u72 Z276 72),Z3632,Z6984,(R u72 Z276 72)⟩,⟨Z1186,Z4533,Z7823,Z1186⟩,⟨Z1960,(R Z5410 u20 20),Z1960,Z1960⟩,⟨Z2628,Z6154,Z2628,Z2628⟩⟩,⟨⟨(R Z507 u76 76),Z3868,(R Z7231 u88 88),(R Z507 u76 76)⟩,⟨Z1376,Z4732,Z1376,Z1376⟩,⟨Z2177,Z5570,Z2177,Z2177⟩,⟨(R u64 (R u56 Z2858 56) 64),Z6378,(R u64 (R u56 Z2858 56) 64),(R u64 (R u56 Z2858 56) 64)⟩⟩,⟨⟨(R Z746 u16 16),Z4230,Z7390,(R Z746 u16 16)⟩,⟨(R u93 Z1495 93),Z5160,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2318 109),Z5719,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨(R u124 Z3093 124),Z6534,(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3458,Z6768,(R u65 Z70 65)⟩,⟨(R Z1038 u88 88),Z4434,(R Z7674 u88 88),(R Z1038 u88 88)⟩,⟨(R u100 Z1800 100),(R Z5318 u20 20),(R u100 Z1800 100),(R u100 Z1800 100)⟩,⟨(R u113 Z2516 113),Z6018,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z315,Z3679,Z7060,Z315⟩,⟨Z1254,Z4599,Z1254,Z1254⟩,⟨Z1987,Z5447,Z1987,Z1987⟩,⟨(R u56 Z2746 56),Z6200,(R u56 Z2746 56),(R u56 Z2746 56)⟩⟩,⟨⟨Z551,(R Z4128 u20 20),Z7268,Z551⟩,⟨Z1401,(R Z5076 u20 20),Z1401,Z1401⟩,⟨Z2203,(R Z5600 u103 103),Z2203,Z2203⟩,⟨(R Z2970 u60 60),Z6428,(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨(R u80 (R u72 Z817 72) 80),(R Z4260 u20 20),(R Z7508 u88 88),(R u80 (R u72 Z817 72) 80)⟩,⟨(R u93 Z1527 93),(R Z5193 u20 20),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u45 Z2335 45),Z5745,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨(R u109 (R u93 Z3150 93) 109),Z6564,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3505,Z6843,(R u65 Z118 65)⟩,⟨Z1107,Z4467,Z7713,Z1107⟩,⟨(R u100 Z1859 100),(R Z5341 u20 20),(R u100 Z1859 100),(R u100 Z1859 100)⟩,⟨(R u113 Z2549 113),Z6058,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R u72 Z383 72),Z3724,(R Z7114 u88 88),(R u72 Z383 72)⟩,⟨Z1323,(R Z4643 u103 103),Z1323,Z1323⟩,⟨(R u72 Z2071 72),Z5497,(R u72 Z2071 72),(R u72 Z2071 72)⟩,⟨Z2785,Z6242,Z2785,Z2785⟩⟩,⟨⟨(R u12 Z575 12),Z4162,Z7321,(R u12 Z575 12)⟩,⟨Z1440,Z5103,Z1440,Z1440⟩,⟨Z2238,Z5637,Z2238,Z2238⟩,⟨Z2999,(R Z6466 u88 88),Z2999,Z2999⟩⟩,⟨⟨(R Z907 u20 20),(R Z4294 u20 20),Z7550,(R Z907 u20 20)⟩,⟨(R u29 Z1564 29),Z5223,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨Z2382,(R Z5823 u103 103),Z2382,Z2382⟩,⟨(R Z3259 u128 128),Z6606,(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3327,Z6648,(R u65 Z25 65)⟩,⟨(R Z960 u20 20),Z4350,(R Z7635 u88 88),(R Z960 u20 20)⟩,⟨(R u80 Z1644 80),Z5256,(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨(R u64 Z2447 64),Z5954,(R u64 Z2447 64),(R u64 Z2447 64)⟩⟩,⟨⟨(R u65 Z227 65),Z3579,(R Z6947 u88 88),(R u65 Z227 65)⟩,⟨Z1151,Z4511,Z7789,Z1151⟩,⟨Z1931,(R Z5388 u20 20),Z1931,Z1931⟩,⟨(R u49 Z2591 49),Z6118,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R u12 Z471 12),Z3823,Z7181,(R u12 Z471 12)⟩,⟨Z1353,Z4688,Z1353,Z1353⟩,⟨Z2154,Z5536,Z2154,Z2154⟩,⟨(R u56 Z2846 56),Z6276,(R u56 Z2846 56),(R u56 Z2846 56)⟩⟩,⟨⟨(R Z695 u16 16),Z4204,Z7366,(R Z695 u16 16)⟩,⟨(R u29 Z1483 29),Z5133,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u45 Z2297 45),(R Z5686 u103 103),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3041,Z6506,Z3041,Z3041⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3384,Z6684,(R u1 Z42 1)⟩,⟨Z1017,Z4394,(R Z7655 u88 88),Z1017⟩,⟨(R u100 Z1751 100),(R Z5291 u103 103),(R u100 Z1751 100),(R u100 Z1751 100)⟩,⟨(R u49 Z2502 49),Z5994,(R u49 Z2502 49),(R u49 Z2502 49)⟩⟩,⟨⟨Z283,Z3639,Z7009,Z283⟩,⟨Z1193,Z4546,Z7844,Z1193⟩,⟨Z1967,(R Z5423 u103 103),Z1967,Z1967⟩,⟨(R u124 (R u100 Z2668 100) 124),Z6172,(R u124 (R u100 Z2668 100) 124),(R u124 (R u100 Z2668 100) 124)⟩⟩,⟨⟨(R Z511 u76 76),Z3879,Z7240,(R Z511 u76 76)⟩,⟨Z1383,Z5060,Z1383,Z1383⟩,⟨Z2181,Z5579,Z2181,Z2181⟩,⟨(R u113 Z2921 113),(R Z6402 u88 88),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u80 Z755 80),Z4235,Z7491,(R u80 Z755 80)⟩,⟨(R u93 Z1499 93),(R Z5167 u103 103),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u109 Z2322 109),(R Z5725 u103 103),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R (R u124 Z3100 124) u128 128),Z6540,(R (R u124 Z3100 124) u128 128),(R (R u124 Z3100 124) u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3464,Z6798,(R u1 Z89 1)⟩,⟨(R u29 Z1044 29),(R Z4440 u103 103),(R Z7680 u88 88),(R u29 Z1044 29)⟩,⟨(R u100 Z1846 100),(R Z5325 u20 20),(R u100 Z1846 100),(R u100 Z1846 100)⟩,⟨(R u113 Z2521 113),Z6030,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R Z323 u8 8),Z3688,Z7086,(R Z323 u8 8)⟩,⟨(R u93 Z1281 93),Z4614,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z1998,Z5457,Z1998,Z1998⟩,⟨Z2754,Z6206,Z2754,Z2754⟩⟩,⟨⟨Z558,Z4136,Z7273,Z558⟩,⟨Z1406,(R Z5083 u20 20),Z1406,Z1406⟩,⟨Z2212,Z5606,Z2212,Z2212⟩,⟨Z2978,Z6436,Z2978,Z2978⟩⟩,⟨⟨(R u80 (R Z826 u76 76) 80),(R Z4266 u20 20),Z7524,(R u80 (R Z826 u76 76) 80)⟩,⟨(R u93 Z1531 93),(R Z5202 u20 20),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u45 Z2339 45),(R Z5795 u103 103),(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨(R u64 Z3171 64),Z6576,(R u64 Z3171 64),(R u64 Z3171 64)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3531,Z6857,(R u65 Z128 65)⟩,⟨Z1117,Z4472,Z7725,Z1117⟩,⟨(R u100 Z1863 100),(R Z5347 u20 20),(R u100 Z1863 100),(R u100 Z1863 100)⟩,⟨(R u113 Z2553 113),Z6070,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R u80 (R u72 Z390 72) 80),Z3733,Z7132,(R u80 (R u72 Z390 72) 80)⟩,⟨Z1329,Z4650,Z1329,Z1329⟩,⟨(R u109 Z2110 109),Z5508,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R u56 Z2795 56),Z6250,(R u56 Z2795 56),(R u56 Z2795 56)⟩⟩,⟨⟨(R u12 Z585 12),Z4167,(R Z7334 u88 88),(R u12 Z585 12)⟩,⟨(R u124 Z1446 124),Z5113,(R u124 Z1446 124),(R u124 Z1446 124)⟩,⟨Z2242,Z5645,Z2242,Z2242⟩,⟨(R Z3020 u60 60),(R Z6471 u88 88),(R Z3020 u60 60),(R Z3020 u60 60)⟩⟩,⟨⟨Z922,(R Z4308 u20 20),(R Z7567 u88 88),Z922⟩,⟨(R u29 Z1568 29),Z5233,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u45 Z2386 45),(R Z5837 u103 103),(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨(R u64 (R u56 Z3266 56) 64),Z6612,(R u64 (R u56 Z3266 56) 64),(R u64 (R u56 Z3266 56) 64)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R u64 Z3274 64),Z6622,(R u1 Z6 1)⟩,⟨Z927,Z4318,Z7580,Z927⟩,⟨(R u93 Z1583 93),(R Z5239 u103 103),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u45 Z2397 45),Z5852,(R u45 Z2397 45),(R u45 Z2397 45)⟩⟩,⟨⟨(R (R (R Z164 u8 8) u20 20) u36 36),Z3543,Z6869,(R (R (R Z164 u8 8) u20 20) u36 36)⟩,⟨Z1128,Z4486,Z7742,Z1128⟩,⟨(R u100 Z1868 100),(R Z5357 u20 20),(R u100 Z1868 100),(R u100 Z1868 100)⟩,⟨(R u113 Z2558 113),Z6082,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z406,Z3756,Z7146,Z406⟩,⟨Z1336,Z4656,Z1336,Z1336⟩,⟨(R u109 Z2128 109),Z5516,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R (R Z2834 u103 103) u120 120),Z6258,(R (R Z2834 u103 103) u120 120),(R (R Z2834 u103 103) u120 120)⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4183,(R Z7339 u88 88),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u124 Z1457 124),(R Z5119 u103 103),(R u124 Z1457 124),(R u124 Z1457 124)⟩,⟨(R (R Z2263 u36 36) u60 60),Z5656,(R (R Z2263 u36 36) u60 60),(R (R Z2263 u36 36) u60 60)⟩,⟨(R u124 Z3026 124),(R Z6480 u88 88),(R u124 Z3026 124),(R u124 Z3026 124)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3339,Z6662,(R u65 Z30 65)⟩,⟨Z970,Z4367,(R Z7640 u88 88),Z970⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5262,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u80 Z2474 80),Z5966,(R u80 Z2474 80),(R u80 Z2474 80)⟩⟩,⟨⟨Z255,Z3596,Z6953,Z255⟩,⟨Z1160,(R Z4524 u103 103),Z7803,Z1160⟩,⟨Z1945,(R (R Z5396 u20 20) u103 103),Z1945,Z1945⟩,⟨(R u113 Z2612 113),Z6132,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z492,Z3852,Z7210,Z492⟩,⟨Z1358,Z4703,Z1358,Z1358⟩,⟨Z2160,Z5557,Z2160,Z2160⟩,⟨(R u64 (R u56 Z2851 56) 64),(R Z6354 u88 88),(R u64 (R u56 Z2851 56) 64),(R u64 (R u56 Z2851 56) 64)⟩⟩,⟨⟨(R u80 Z711 80),Z4212,Z7375,(R u80 Z711 80)⟩,⟨(R u93 Z1488 93),Z5141,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u45 Z2306 45),Z5696,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R u124 Z3080 124),Z6516,(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3434,Z6740,(R u65 Z63 65)⟩,⟨Z1025,Z4414,(R Z7662 u88 88),Z1025⟩,⟨Z1782,Z5298,Z1782,Z1782⟩,⟨(R u113 Z2509 113),Z6004,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨(R u72 Z288 72),Z3647,Z7029,(R u72 Z288 72)⟩,⟨(R Z1198 u88 88),Z4552,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z1973,(R Z5435 u103 103),Z1973,Z1973⟩,⟨(R u113 Z2713 113),(R Z6188 u88 88),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u12 Z518 12),Z3885,Z7246,(R u12 Z518 12)⟩,⟨Z1389,Z5066,Z1389,Z1389⟩,⟨Z2186,(R Z5590 u103 103),Z2186,Z2186⟩,⟨Z2942,Z6414,Z2942,Z2942⟩⟩,⟨⟨Z776,Z4250,(R Z7501 u88 88),Z776⟩,⟨(R u29 Z1504 29),Z5177,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u109 Z2328 109),Z5732,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3105,Z6550,Z3105,Z3105⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3491,(R Z6822 u88 88),(R u1 Z100 1)⟩,⟨(R u93 Z1082 93),Z4450,Z7697,(R u93 Z1082 93)⟩,⟨(R u100 Z1851 100),(R (R Z5332 u20 20) u103 103),(R u100 Z1851 100),(R u100 Z1851 100)⟩,⟨(R u49 Z2526 49),Z6038,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R u72 Z331 72),Z3710,Z7092,(R u72 Z331 72)⟩,⟨(R u93 Z1299 93),(R Z4623 u103 103),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2032,Z5476,Z2032,Z2032⟩,⟨Z2778,Z6214,Z2778,Z2778⟩⟩,⟨⟨(R Z563 u76 76),Z4144,Z7307,(R Z563 u76 76)⟩,⟨Z1411,Z5090,Z1411,Z1411⟩,⟨Z2229,Z5624,Z2229,Z2229⟩,⟨(R u124 Z2986 124),(R Z6452 u88 88),(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z4278 u20 20),Z7539,(R u113 (R u65 Z872 65) 113)⟩,⟨(R u93 Z1536 93),Z5211,(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u109 Z2360 109),Z5805,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨(R Z3208 u128 128),Z6586,(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R u64 (R u56 Z3284 56) 64),Z6634,(R u1 Z18 1)⟩,⟨Z932,Z4327,Z7605,Z932⟩,⟨(R u93 Z1593 93),Z5245,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u109 Z2412 109),Z5879,(R u109 Z2412 109),(R u109 Z2412 109)⟩⟩,⟨⟨(R u100 (R u72 Z180 72) 100),Z3564,Z6903,(R u100 (R u72 Z180 72) 100)⟩,⟨(R Z1142 u88 88),Z4494,Z7769,(R Z1142 u88 88)⟩,⟨(R u45 Z1873 45),(R Z5366 u20 20),(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨(R u49 Z2578 49),Z6090,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R u65 Z441 65),Z3763,Z7165,(R u65 Z441 65)⟩,⟨Z1345,Z4670,Z1345,Z1345⟩,⟨Z2139,(R Z5524 u103 103),Z2139,Z2139⟩,⟨(R (R Z2838 u103 103) u120 120),Z6266,(R (R Z2838 u103 103) u120 120),(R (R Z2838 u103 103) u120 120)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4188,Z7347,(R u109 (R u93 Z663 93) 109)⟩,⟨(R u29 Z1472 29),Z5125,(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u100 Z2273 100),Z5662,(R u100 Z2273 100),(R u100 Z2273 100)⟩,⟨(R u124 Z3031 124),(R Z6488 u88 88),(R u124 Z3031 124),(R u124 Z3031 124)⟩⟩⟩,⟨⟨⟨Z35,Z3353,Z6674,Z35⟩,⟨Z980,Z4375,(R Z7645 u88 88),Z980⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5277 u103 103),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2490 49),Z5980,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨(R Z269 u8 8),Z3616,(R Z6974 u88 88),(R Z269 u8 8)⟩,⟨Z1169,Z4530,Z7808,Z1169⟩,⟨Z1953,(R Z5403 u20 20),Z1953,Z1953⟩,⟨(R u113 Z2616 113),Z6146,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z504,Z3857,(R Z7227 u88 88),Z504⟩,⟨Z1369,Z4708,Z1369,Z1369⟩,⟨Z2171,(R Z5561 u103 103),Z2171,Z2171⟩,⟨(R u64 (R u56 Z2855 56) 64),Z6368,(R u64 (R u56 Z2855 56) 64),(R u64 (R u56 Z2855 56) 64)⟩⟩,⟨⟨Z724,Z4226,Z7384,Z724⟩,⟨(R u93 Z1492 93),Z5147,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 Z2315 109),Z5707,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R u124 Z3087 124),Z6524,(R u124 Z3087 124),(R u124 Z3087 124)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3454,Z6756,(R u65 Z67 65)⟩,⟨Z1035,Z4424,(R Z7668 u88 88),Z1035⟩,⟨(R Z1789 u36 36),Z5306,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u113 Z2513 113),Z6012,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z293,Z3672,Z7045,Z293⟩,⟨(R u56 Z1210 56),Z4594,(R u56 Z1210 56),(R u56 Z1210 56)⟩,⟨Z1978,Z5441,Z1978,Z1978⟩,⟨Z2731,Z6194,Z2731,Z2731⟩⟩,⟨⟨Z525,Z4123,Z7265,Z525⟩,⟨Z1395,Z5072,Z1395,Z1395⟩,⟨Z2197,Z5596,Z2197,Z2197⟩,⟨Z2965,Z6422,Z2965,Z2965⟩⟩,⟨⟨(R u80 (R u72 Z811 72) 80),(R Z4256 u20 20),(R Z7505 u88 88),(R u80 (R u72 Z811 72) 80)⟩,⟨(R u29 Z1508 29),Z5185,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u45 Z2332 45),Z5738,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R u45 (R u29 Z3125 29) 45),Z6558,(R u45 (R u29 Z3125 29) 45),(R u45 (R u29 Z3125 29) 45)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3498,Z6832,(R u1 Z104 1)⟩,⟨Z1095,Z4463,Z7708,Z1095⟩,⟨(R u100 Z1856 100),(R Z5338 u20 20),(R u100 Z1856 100),(R u100 Z1856 100)⟩,⟨(R u49 Z2530 49),Z6052,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z343,Z3718,(R Z7108 u88 88),Z343⟩,⟨Z1316,(R Z4628 u103 103),Z1316,Z1316⟩,⟨(R (R Z2052 u8 8) u36 36),Z5489,(R (R Z2052 u8 8) u36 36),(R (R Z2052 u8 8) u36 36)⟩,⟨(R Z2782 u120 120),Z6224,(R Z2782 u120 120),(R Z2782 u120 120)⟩⟩,⟨⟨(R u12 Z569 12),Z4155,Z7311,(R u12 Z569 12)⟩,⟨(R u12 Z1416 12),Z5097,(R u12 Z1416 12),(R u12 Z1416 12)⟩,⟨Z2235,Z5632,Z2235,Z2235⟩,⟨Z2990,(R Z6460 u88 88),Z2990,Z2990⟩⟩,⟨⟨Z900,(R Z4288 u20 20),Z7543,Z900⟩,⟨(R u29 Z1555 29),Z5220,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u109 Z2364 109),Z5816,(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨Z3237,Z6594,Z3237,Z3237⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3320,Z6640,(R u65 Z22 65)⟩,⟨(R Z957 u20 20),(R Z4340 u103 103),Z7613,(R Z957 u20 20)⟩,⟨(R u64 Z1624 64),(R Z5250 u103 103),(R u64 Z1624 64),(R u64 Z1624 64)⟩,⟨(R Z2433 u103 103),Z5935,(R Z2433 u103 103),(R Z2433 u103 103)⟩⟩,⟨⟨(R u1 Z206 1),Z3572,Z6921,(R u1 Z206 1)⟩,⟨(R Z1147 u88 88),Z4507,Z7773,(R Z1147 u88 88)⟩,⟨(R Z1920 u103 103),(R Z5372 u20 20),(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R u49 Z2588 49),Z6106,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z459,Z3793,Z7178,Z459⟩,⟨Z1350,Z4676,Z1350,Z1350⟩,⟨Z2150,Z5533,Z2150,Z2150⟩,⟨(R u56 Z2843 56),Z6271,(R u56 Z2843 56),(R u56 Z2843 56)⟩⟩,⟨⟨(R Z692 u16 16),Z4196,Z7354,(R Z692 u16 16)⟩,⟨(R u29 Z1476 29),(R Z5130 u103 103),(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u124 Z2280 124),Z5679,(R u124 Z2280 124),(R u124 Z2280 124)⟩,⟨(R u124 Z3035 124),Z6500,(R u124 Z3035 124),(R u124 Z3035 124)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3373,Z6681,(R u1 Z39 1)⟩,⟨Z985,Z4388,(R Z7652 u88 88),Z985⟩,⟨(R Z1736 u36 36),(R Z5286 u103 103),(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u49 Z2496 49),Z5988,(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨(R u72 Z277 72),Z3633,Z6993,(R u72 Z277 72)⟩,⟨Z1187,Z4534,Z7825,Z1187⟩,⟨Z1962,(R Z5411 u20 20),Z1962,Z1962⟩,⟨(R (R (R Z2652 u20 20) u36 36) u60 60),Z6156,(R (R (R Z2652 u20 20) u36 36) u60 60),(R (R (R Z2652 u20 20) u36 36) u60 60)⟩⟩,⟨⟨(R Z508 u76 76),Z3874,(R Z7232 u88 88),(R Z508 u76 76)⟩,⟨Z1380,(R Z5057 u20 20),Z1380,Z1380⟩,⟨Z2178,Z5571,Z2178,Z2178⟩,⟨(R u56 Z2859 56),Z6382,(R u56 Z2859 56),(R u56 Z2859 56)⟩⟩,⟨⟨(R Z747 u16 16),Z4231,Z7392,(R Z747 u16 16)⟩,⟨(R u93 Z1496 93),Z5163,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 Z2319 109),Z5720,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R u124 Z3094 124),Z6535,(R u124 Z3094 124),(R u124 Z3094 124)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3460,Z6771,(R u65 Z71 65)⟩,⟨(R Z1040 u88 88),Z4436,(R Z7676 u88 88),(R Z1040 u88 88)⟩,⟨Z1811,(R (R Z5319 u20 20) u103 103),Z1811,Z1811⟩,⟨(R u113 Z2517 113),Z6020,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z320,Z3680,(R Z7083 u88 88),Z320⟩,⟨(R u29 Z1255 29),Z4602,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z1990,Z5449,Z1990,Z1990⟩,⟨(R u56 Z2748 56),Z6202,(R u56 Z2748 56),(R u56 Z2748 56)⟩⟩,⟨⟨Z554,Z4130,Z7269,Z554⟩,⟨Z1402,(R Z5077 u20 20),Z1402,Z1402⟩,⟨Z2209,Z5601,Z2209,Z2209⟩,⟨(R u124 Z2973 124),Z6430,(R u124 Z2973 124),(R u124 Z2973 124)⟩⟩,⟨⟨(R u80 (R u72 Z818 72) 80),(R Z4262 u20 20),(R Z7509 u88 88),(R u80 (R u72 Z818 72) 80)⟩,⟨(R u93 Z1528 93),(R Z5194 u20 20),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u45 Z2336 45),Z5746,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z6570,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3506,Z6848,(R u65 Z125 65)⟩,⟨Z1108,Z4468,Z7718,Z1108⟩,⟨(R u100 Z1860 100),(R Z5343 u20 20),(R u100 Z1860 100),(R u100 Z1860 100)⟩,⟨(R u113 Z2550 113),Z6060,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R u80 (R u72 Z384 72) 80),Z3725,Z7120,(R u80 (R u72 Z384 72) 80)⟩,⟨Z1324,(R Z4644 u103 103),Z1324,Z1324⟩,⟨(R u100 (R u72 Z2074 72) 100),Z5498,(R u100 (R u72 Z2074 72) 100),(R u100 (R u72 Z2074 72) 100)⟩,⟨(R Z2786 u120 120),Z6244,(R Z2786 u120 120),(R Z2786 u120 120)⟩⟩,⟨⟨(R u12 Z579 12),Z4163,Z7324,(R u12 Z579 12)⟩,⟨Z1441,Z5104,Z1441,Z1441⟩,⟨Z2239,Z5638,Z2239,Z2239⟩,⟨Z3011,(R Z6467 u88 88),Z3011,Z3011⟩⟩,⟨⟨Z908,(R Z4295 u20 20),Z7553,Z908⟩,⟨(R u29 Z1565 29),Z5224,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u45 Z2383 45),(R Z5826 u103 103),(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨(R Z3260 u128 128),Z6608,(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3328,Z6654,(R u65 Z26 65)⟩,⟨Z962,Z4351,(R Z7636 u88 88),Z962⟩,⟨(R (R Z1654 u88 88) u128 128),Z5257,(R (R Z1654 u88 88) u128 128),(R (R Z1654 u88 88) u128 128)⟩,⟨(R u64 Z2452 64),Z5958,(R u64 Z2452 64),(R u64 Z2452 64)⟩⟩,⟨⟨(R u65 Z232 65),Z3589,Z6948,(R u65 Z232 65)⟩,⟨Z1153,Z4512,Z7797,Z1153⟩,⟨Z1936,(R Z5389 u20 20),Z1936,Z1936⟩,⟨(R u113 Z2602 113),(R Z6122 u88 88),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u12 Z472 12),Z3830,Z7185,(R u12 Z472 12)⟩,⟨Z1354,Z4690,Z1354,Z1354⟩,⟨Z2156,Z5537,Z2156,Z2156⟩,⟨(R u56 Z2847 56),Z6278,(R u56 Z2847 56),(R u56 Z2847 56)⟩⟩,⟨⟨Z696,Z4206,Z7370,Z696⟩,⟨(R u93 Z1484 93),Z5136,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u45 Z2298 45),Z5687,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3043,Z6508,Z3043,Z3043⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3385,Z6692,(R u1 Z43 1)⟩,⟨Z1018,Z4398,(R Z7656 u88 88),Z1018⟩,⟨(R u100 Z1753 100),Z5292,(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨(R u49 Z2505 49),Z5996,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨(R u72 Z284 72),Z3641,Z7010,(R u72 Z284 72)⟩,⟨Z1194,Z4547,Z7846,Z1194⟩,⟨Z1968,Z5426,Z1968,Z1968⟩,⟨(R u124 Z2669 124),Z6178,(R u124 Z2669 124),(R u124 Z2669 124)⟩⟩,⟨⟨Z512,Z3880,Z7241,Z512⟩,⟨Z1384,Z5061,Z1384,Z1384⟩,⟨Z2182,Z5580,Z2182,Z2182⟩,⟨(R u113 Z2927 113),(R Z6404 u88 88),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u80 Z756 80),Z4236,Z7492,(R u80 Z756 80)⟩,⟨Z1500,(R Z5170 u103 103),Z1500,Z1500⟩,⟨(R u109 Z2323 109),(R Z5726 u103 103),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R (R u124 Z3101 124) u128 128),Z6542,(R (R u124 Z3101 124) u128 128),(R (R u124 Z3101 124) u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3465,Z6810,(R u1 Z90 1)⟩,⟨(R u29 Z1050 29),Z4442,(R Z7682 u88 88),(R u29 Z1050 29)⟩,⟨(R u100 Z1847 100),(R Z5327 u20 20),(R u100 Z1847 100),(R u100 Z1847 100)⟩,⟨Z2522,Z6032,Z2522,Z2522⟩⟩,⟨⟨(R Z324 u8 8),Z3689,Z7087,(R Z324 u8 8)⟩,⟨(R u93 Z1286 93),Z4615,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z1999,Z5458,Z1999,Z1999⟩,⟨Z2768,Z6207,Z2768,Z2768⟩⟩,⟨⟨(R Z559 u76 76),Z4138,Z7274,(R Z559 u76 76)⟩,⟨Z1407,(R Z5086 u20 20),Z1407,Z1407⟩,⟨Z2215,Z5607,Z2215,Z2215⟩,⟨Z2979,Z6440,Z2979,Z2979⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z4268 u20 20),Z7525,(R u49 (R u1 Z840 1) 49)⟩,⟨(R u93 Z1532 93),(R Z5203 u20 20),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u109 Z2356 109),Z5796,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3183,Z6578,Z3183,Z3183⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3536,Z6858,(R u65 Z129 65)⟩,⟨Z1118,Z4478,Z7733,Z1118⟩,⟨(R u100 Z1864 100),(R Z5350 u20 20),(R u100 Z1864 100),(R u100 Z1864 100)⟩,⟨(R u113 Z2554 113),Z6072,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R u72 Z392 72),Z3735,Z7133,(R u72 Z392 72)⟩,⟨Z1330,Z4651,Z1330,Z1330⟩,⟨(R u109 Z2115 109),Z5510,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R u56 Z2796 56),Z6251,(R u56 Z2796 56),(R u56 Z2796 56)⟩⟩,⟨⟨(R (R u12 Z586 12) u16 16),Z4170,(R Z7335 u88 88),(R (R u12 Z586 12) u16 16)⟩,⟨(R u124 Z1448 124),Z5114,(R u124 Z1448 124),(R u124 Z1448 124)⟩,⟨Z2243,Z5646,Z2243,Z2243⟩,⟨(R Z3021 u60 60),(R Z6472 u88 88),(R Z3021 u60 60),(R Z3021 u60 60)⟩⟩,⟨⟨Z923,(R Z4310 u20 20),(R Z7568 u88 88),Z923⟩,⟨(R u29 Z1569 29),Z5234,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u45 Z2393 45),Z5841,(R u45 Z2393 45),(R u45 Z2393 45)⟩,⟨(R u64 Z3267 64),Z6614,(R u64 Z3267 64),(R u64 Z3267 64)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R u64 (R u56 Z3278 56) 64),Z6624,(R u1 Z7 1)⟩,⟨Z928,Z4320,Z7588,Z928⟩,⟨(R u93 Z1590 93),Z5240,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u45 Z2398 45),Z5855,(R u45 Z2398 45),(R u45 Z2398 45)⟩⟩,⟨⟨(R u72 Z173 72),Z3547,Z6876,(R u72 Z173 72)⟩,⟨Z1138,Z4487,Z7744,Z1138⟩,⟨(R u100 Z1869 100),(R Z5358 u20 20),(R u100 Z1869 100),(R u100 Z1869 100)⟩,⟨Z2575,Z6084,Z2575,Z2575⟩⟩,⟨⟨(R u1 Z408 1),Z3758,Z7148,(R u1 Z408 1)⟩,⟨Z1341,Z4666,Z1341,Z1341⟩,⟨Z2133,Z5519,Z2133,Z2133⟩,⟨(R Z2835 u120 120),Z6260,(R Z2835 u120 120),(R Z2835 u120 120)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4184,(R Z7341 u88 88),(R u45 (R u29 Z634 29) 45)⟩,⟨(R Z1460 u76 76),Z5120,(R Z1460 u76 76),(R Z1460 u76 76)⟩,⟨Z2269,Z5657,Z2269,Z2269⟩,⟨(R u124 Z3028 124),(R Z6482 u88 88),(R u124 Z3028 124),(R u124 Z3028 124)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3341,Z6664,(R u65 Z31 65)⟩,⟨Z971,Z4368,(R Z7641 u88 88),Z971⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5263,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u80 Z2476 80),Z5968,(R u80 Z2476 80),(R u80 Z2476 80)⟩⟩,⟨⟨Z264,Z3613,Z6956,Z264⟩,⟨Z1161,Z4526,Z7804,Z1161⟩,⟨Z1946,(R Z5397 u20 20),Z1946,Z1946⟩,⟨(R u113 Z2613 113),Z6134,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z495,Z3854,Z7213,Z495⟩,⟨Z1359,Z4704,Z1359,Z1359⟩,⟨Z2161,Z5558,Z2161,Z2161⟩,⟨(R u56 Z2852 56),Z6358,(R u56 Z2852 56),(R u56 Z2852 56)⟩⟩,⟨⟨(R u80 Z712 80),Z4218,Z7378,(R u80 Z712 80)⟩,⟨(R u93 Z1489 93),Z5142,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u45 Z2312 45),Z5697,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R u124 Z3081 124),Z6518,(R u124 Z3081 124),(R u124 Z3081 124)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3437,Z6748,(R u65 Z64 65)⟩,⟨Z1029,Z4416,(R Z7663 u88 88),Z1029⟩,⟨Z1783,Z5301,Z1783,Z1783⟩,⟨(R u113 Z2510 113),Z6006,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨(R u72 Z289 72),Z3649,Z7039,(R u72 Z289 72)⟩,⟨(R Z1199 u88 88),(R Z4590 u103 103),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z1974,Z5436,Z1974,Z1974⟩,⟨(R u113 Z2714 113),Z6190,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u12 Z519 12),Z3886,Z7248,(R u12 Z519 12)⟩,⟨Z1391,Z5067,Z1391,Z1391⟩,⟨Z2187,Z5591,Z2187,Z2187⟩,⟨Z2946,Z6416,Z2946,Z2946⟩⟩,⟨⟨(R u80 (R u72 Z805 72) 80),Z4251,(R Z7502 u88 88),(R u80 (R u72 Z805 72) 80)⟩,⟨(R u29 Z1505 29),Z5178,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨Z2329,Z5733,Z2329,Z2329⟩,⟨(R u45 (R u29 Z3115 29) 45),Z6552,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3493,(R Z6823 u88 88),(R u1 Z101 1)⟩,⟨(R u93 Z1083 93),Z4451,Z7705,(R u93 Z1083 93)⟩,⟨(R u100 Z1852 100),(R Z5333 u20 20),(R u100 Z1852 100),(R u100 Z1852 100)⟩,⟨(R u49 Z2527 49),Z6040,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨(R u72 Z332 72),Z3712,Z7093,(R u72 Z332 72)⟩,⟨Z1304,(R Z4624 u103 103),Z1304,Z1304⟩,⟨(R u56 Z2033 56),Z5480,(R u56 Z2033 56),(R u56 Z2033 56)⟩,⟨Z2779,Z6216,Z2779,Z2779⟩⟩,⟨⟨Z564,Z4146,(R Z7308 u88 88),Z564⟩,⟨Z1412,Z5091,Z1412,Z1412⟩,⟨Z2230,(R Z5626 u103 103),Z2230,Z2230⟩,⟨(R u124 Z2987 124),(R Z6454 u88 88),(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z4280 u20 20),Z7540,(R u113 (R u65 Z875 65) 113)⟩,⟨Z1552,Z5215,Z1552,Z1552⟩,⟨(R u109 Z2361 109),Z5806,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3209,Z6588,Z3209,Z3209⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3317,Z6635,(R u65 Z19 65)⟩,⟨Z933,Z4334,Z7606,Z933⟩,⟨(R u93 Z1594 93),Z5246,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u109 Z2420 109),Z5886,(R u109 Z2420 109),(R u109 Z2420 109)⟩⟩,⟨⟨(R u100 Z183 100),Z3566,(R Z6905 u88 88),(R u100 Z183 100)⟩,⟨(R Z1143 u88 88),Z4495,Z7770,(R Z1143 u88 88)⟩,⟨(R u109 Z1905 109),(R Z5367 u20 20),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u49 Z2579 49),Z6092,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u65 Z446 65),Z3765,Z7175,(R u65 Z446 65)⟩,⟨Z1347,Z4671,Z1347,Z1347⟩,⟨Z2140,Z5527,Z2140,Z2140⟩,⟨(R Z2839 u103 103),Z6267,(R Z2839 u103 103),(R Z2839 u103 103)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R Z4190 u20 20),Z7348,(R u109 (R u93 Z664 93) 109)⟩,⟨(R u29 Z1473 29),Z5126,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u124 Z2274 124),Z5674,(R u124 Z2274 124),(R u124 Z2274 124)⟩,⟨(R u124 Z3032 124),Z6494,(R u124 Z3032 124),(R u124 Z3032 124)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3357,Z6676,(R u1 Z36 1)⟩,⟨Z981,Z4378,(R Z7646 u88 88),Z981⟩,⟨Z1712,Z5279,Z1712,Z1712⟩,⟨(R u49 Z2492 49),(R Z5982 u88 88),(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨(R Z270 u8 8),Z3619,(R Z6976 u88 88),(R Z270 u8 8)⟩,⟨Z1170,Z4531,Z7810,Z1170⟩,⟨Z1956,(R Z5406 u20 20),Z1956,Z1956⟩,⟨(R u113 Z2617 113),Z6148,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z505,Z3861,(R Z7228 u88 88),Z505⟩,⟨Z1370,Z4730,Z1370,Z1370⟩,⟨Z2172,(R Z5564 u103 103),Z2172,Z2172⟩,⟨(R u56 Z2856 56),Z6372,(R u56 Z2856 56),(R u56 Z2856 56)⟩⟩,⟨⟨Z741,Z4227,Z7385,Z741⟩,⟨(R u93 Z1493 93),Z5158,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2316 109),(R Z5717 u103 103),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R u124 Z3088 124),Z6526,(R u124 Z3088 124),(R u124 Z3088 124)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3455,Z6757,(R u65 Z68 65)⟩,⟨(R Z1036 u88 88),Z4426,(R Z7671 u88 88),(R Z1036 u88 88)⟩,⟨Z1791,Z5312,Z1791,Z1791⟩,⟨(R u113 Z2514 113),Z6014,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z298,Z3674,Z7054,Z298⟩,⟨(R u56 Z1216 56),Z4595,(R u56 Z1216 56),(R u56 Z1216 56)⟩,⟨Z1983,Z5442,Z1983,Z1983⟩,⟨Z2734,Z6196,Z2734,Z2734⟩⟩,⟨⟨Z531,Z4124,Z7266,Z531⟩,⟨Z1396,(R Z5074 u20 20),Z1396,Z1396⟩,⟨Z2198,Z5597,Z2198,Z2198⟩,⟨(R Z2967 u60 60),Z6424,(R Z2967 u60 60),(R Z2967 u60 60)⟩⟩,⟨⟨(R u80 (R u72 Z812 72) 80),(R Z4257 u20 20),(R Z7506 u88 88),(R u80 (R u72 Z812 72) 80)⟩,⟨(R u29 Z1509 29),Z5186,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u45 Z2333 45),Z5741,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨(R u109 (R u93 Z3141 93) 109),Z6560,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3500,Z6833,(R u65 Z116 65)⟩,⟨Z1096,Z4464,Z7709,Z1096⟩,⟨(R u100 Z1857 100),(R Z5339 u20 20),(R u100 Z1857 100),(R u100 Z1857 100)⟩,⟨(R u49 Z2531 49),(R Z6054 u88 88),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R Z352 u103 103),Z3719,(R Z7110 u88 88),(R Z352 u103 103)⟩,⟨Z1321,(R Z4631 u103 103),Z1321,Z1321⟩,⟨(R u100 Z2067 100),Z5493,(R u100 Z2067 100),(R u100 Z2067 100)⟩,⟨(R Z2783 u120 120),Z6228,(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨(R u12 Z573 12),(R Z4159 u103 103),Z7312,(R u12 Z573 12)⟩,⟨(R u12 Z1419 12),Z5100,(R u12 Z1419 12),(R u12 Z1419 12)⟩,⟨Z2236,Z5633,Z2236,Z2236⟩,⟨Z2991,(R Z6462 u88 88),Z2991,Z2991⟩⟩,⟨⟨(R Z904 u20 20),(R Z4290 u20 20),Z7544,(R Z904 u20 20)⟩,⟨(R u29 Z1556 29),Z5221,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u109 Z2365 109),(R Z5818 u103 103),(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨Z3254,Z6602,Z3254,Z3254⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3325,Z6642,(R u65 Z23 65)⟩,⟨(R Z958 u20 20),Z4342,Z7625,(R Z958 u20 20)⟩,⟨(R Z1627 u16 16),Z5251,(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨Z2435,Z5939,Z2435,Z2435⟩⟩,⟨⟨(R u65 Z221 65),Z3574,Z6924,(R u65 Z221 65)⟩,⟨Z1148,Z4508,Z7774,Z1148⟩,⟨Z1924,(R Z5383 u20 20),Z1924,Z1924⟩,⟨(R u49 Z2589 49),Z6114,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨(R u12 Z460 12),Z3794,Z7179,(R u12 Z460 12)⟩,⟨Z1351,Z4686,Z1351,Z1351⟩,⟨Z2151,(R Z5534 u103 103),Z2151,Z2151⟩,⟨(R u56 Z2844 56),Z6272,(R u56 Z2844 56),(R u56 Z2844 56)⟩⟩,⟨⟨(R Z693 u16 16),Z4198,Z7358,(R Z693 u16 16)⟩,⟨(R u29 Z1477 29),Z5131,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u124 (R u100 Z2282 100) 124),(R Z5682 u103 103),(R u124 (R u100 Z2282 100) 124),(R u124 (R u100 Z2282 100) 124)⟩,⟨Z3037,Z6502,Z3037,Z3037⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3375,Z6682,(R u1 Z40 1)⟩,⟨Z986,(R Z4390 u103 103),(R Z7653 u88 88),Z986⟩,⟨(R u100 Z1749 100),(R Z5287 u103 103),(R u100 Z1749 100),(R u100 Z1749 100)⟩,⟨(R u49 Z2497 49),Z5990,(R u49 Z2497 49),(R u49 Z2497 49)⟩⟩,⟨⟨Z281,Z3635,Z6997,Z281⟩,⟨Z1191,Z4535,Z7833,Z1191⟩,⟨Z1963,(R Z5417 u20 20),Z1963,Z1963⟩,⟨(R u124 (R u100 Z2662 100) 124),Z6170,(R u124 (R u100 Z2662 100) 124),(R u124 (R u100 Z2662 100) 124)⟩⟩,⟨⟨(R Z509 u76 76),Z3875,(R Z7233 u88 88),(R Z509 u76 76)⟩,⟨Z1381,Z5058,Z1381,Z1381⟩,⟨Z2179,Z5572,Z2179,Z2179⟩,⟨(R u64 (R u56 Z2860 56) 64),Z6386,(R u64 (R u56 Z2860 56) 64),(R u64 (R u56 Z2860 56) 64)⟩⟩,⟨⟨(R Z748 u16 16),Z4232,Z7393,(R Z748 u16 16)⟩,⟨(R u93 Z1497 93),Z5164,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 Z2320 109),Z5723,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R u124 Z3098 124),Z6536,(R u124 Z3098 124),(R u124 Z3098 124)⟩⟩⟩,⟨⟨⟨Z87,Z3462,Z6772,Z87⟩,⟨(R Z1041 u88 88),(R Z4438 u103 103),(R Z7678 u88 88),(R Z1041 u88 88)⟩,⟨(R Z1817 u103 103),(R Z5321 u20 20),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u113 Z2518 113),Z6022,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R Z321 u8 8),Z3682,Z7084,(R Z321 u8 8)⟩,⟨(R u29 Z1266 29),Z4603,(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨Z1995,Z5455,Z1995,Z1995⟩,⟨(R u56 Z2749 56),Z6203,(R u56 Z2749 56),(R u56 Z2749 56)⟩⟩,⟨⟨Z556,Z4132,Z7270,Z556⟩,⟨Z1403,(R Z5079 u20 20),Z1403,Z1403⟩,⟨Z2210,Z5602,Z2210,Z2210⟩,⟨(R u124 Z2975 124),Z6432,(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩,⟨⟨(R u80 Z819 80),(R Z4264 u20 20),Z7514,(R u80 Z819 80)⟩,⟨(R u93 Z1529 93),(R Z5195 u20 20),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u45 Z2337 45),Z5752,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3158,Z6572,Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3527,Z6851,(R u65 Z126 65)⟩,⟨Z1111,Z4470,Z7719,Z1111⟩,⟨(R u100 Z1861 100),(R Z5345 u20 20),(R u100 Z1861 100),(R u100 Z1861 100)⟩,⟨(R u113 Z2551 113),Z6062,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R u72 Z386 72),Z3726,Z7128,(R u72 Z386 72)⟩,⟨Z1327,(R Z4647 u103 103),Z1327,Z1327⟩,⟨Z2083,Z5501,Z2083,Z2083⟩,⟨Z2787,(R Z6246 u88 88),Z2787,Z2787⟩⟩,⟨⟨(R u12 Z580 12),Z4164,(R Z7332 u88 88),(R u12 Z580 12)⟩,⟨(R u124 Z1443 124),Z5108,(R u124 Z1443 124),(R u124 Z1443 124)⟩,⟨Z2240,Z5641,Z2240,Z2240⟩,⟨Z3012,(R Z6468 u88 88),Z3012,Z3012⟩⟩,⟨⟨Z920,(R Z4296 u20 20),Z7555,Z920⟩,⟨(R u29 Z1566 29),(R Z5227 u103 103),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u45 Z2384 45),(R Z5830 u103 103),(R u45 Z2384 45),(R u45 Z2384 45)⟩,⟨(R Z3261 u128 128),Z6610,(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3333,Z6656,(R u65 Z27 65)⟩,⟨Z967,Z4352,(R Z7637 u88 88),Z967⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5259,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R Z2457 u16 16),Z5960,(R Z2457 u16 16),(R Z2457 u16 16)⟩⟩,⟨⟨(R u65 Z233 65),Z3591,Z6949,(R u65 Z233 65)⟩,⟨Z1154,Z4519,Z7798,Z1154⟩,⟨Z1937,(R (R Z5391 u20 20) u103 103),Z1937,Z1937⟩,⟨(R u113 Z2603 113),(R Z6124 u88 88),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u12 Z475 12),Z3843,Z7202,(R u12 Z475 12)⟩,⟨Z1355,Z4691,Z1355,Z1355⟩,⟨Z2157,Z5540,Z2157,Z2157⟩,⟨(R u64 (R u56 Z2848 56) 64),Z6280,(R u64 (R u56 Z2848 56) 64),(R u64 (R u56 Z2848 56) 64)⟩⟩,⟨⟨(R u80 Z708 80),Z4208,Z7371,(R u80 Z708 80)⟩,⟨(R u93 Z1485 93),Z5137,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u45 Z2299 45),Z5688,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3044,Z6510,Z3044,Z3044⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3427,Z6694,(R u1 Z44 1)⟩,⟨Z1019,Z4402,(R Z7658 u88 88),Z1019⟩,⟨Z1756,Z5293,Z1756,Z1756⟩,⟨(R u113 Z2506 113),Z5998,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨(R u72 Z285 72),Z3642,Z7012,(R u72 Z285 72)⟩,⟨(R Z1195 u88 88),Z4548,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z1969,Z5431,Z1969,Z1969⟩,⟨(R u124 (R u100 Z2674 100) 124),Z6182,(R u124 (R u100 Z2674 100) 124),(R u124 (R u100 Z2674 100) 124)⟩⟩,⟨⟨(R u12 Z513 12),Z3881,Z7243,(R u12 Z513 12)⟩,⟨Z1385,Z5062,Z1385,Z1385⟩,⟨Z2183,Z5586,Z2183,Z2183⟩,⟨(R u113 Z2928 113),Z6406,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u80 Z757 80),Z4246,Z7493,(R u80 Z757 80)⟩,⟨(R u29 Z1501 29),Z5172,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 Z2324 109),(R Z5727 u103 103),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R u124 Z3102 124),Z6544,(R u124 Z3102 124),(R u124 Z3102 124)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3467,(R Z6818 u88 88),(R u1 Z91 1)⟩,⟨(R u93 Z1070 93),Z4444,Z7688,(R u93 Z1070 93)⟩,⟨(R u100 Z1848 100),(R Z5328 u20 20),(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R u49 Z2523 49),Z6034,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R Z325 u8 8),Z3691,Z7088,(R Z325 u8 8)⟩,⟨(R u93 Z1287 93),Z4618,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2001,Z5459,Z2001,Z2001⟩,⟨Z2769,Z6208,Z2769,Z2769⟩⟩,⟨⟨(R Z560 u76 76),Z4139,Z7278,(R Z560 u76 76)⟩,⟨Z1408,(R Z5087 u20 20),Z1408,Z1408⟩,⟨Z2223,Z5618,Z2223,Z2223⟩,⟨(R u124 Z2983 124),Z6442,(R u124 Z2983 124),(R u124 Z2983 124)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z4270 u20 20),Z7529,(R u49 (R u1 Z846 1) 49)⟩,⟨(R u93 Z1533 93),(R Z5206 u20 20),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u109 Z2357 109),Z5797,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨(R Z3205 u128 128),Z6580,(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3538,Z6859,(R u65 Z130 65)⟩,⟨Z1119,(R Z4482 u103 103),Z7734,Z1119⟩,⟨(R u100 Z1865 100),(R Z5351 u20 20),(R u100 Z1865 100),(R u100 Z1865 100)⟩,⟨(R u113 Z2555 113),Z6074,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R u80 (R u72 Z394 72) 80),Z3737,Z7135,(R u80 (R u72 Z394 72) 80)⟩,⟨Z1331,Z4652,Z1331,Z1331⟩,⟨(R u109 Z2116 109),(R Z5513 u103 103),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R u56 Z2797 56),Z6252,(R u56 Z2797 56),(R u56 Z2797 56)⟩⟩,⟨⟨(R (R u12 Z587 12) u16 16),Z4171,(R Z7336 u88 88),(R (R u12 Z587 12) u16 16)⟩,⟨Z1450,Z5115,Z1450,Z1450⟩,⟨(R u12 Z2246 12),Z5652,(R u12 Z2246 12),(R u12 Z2246 12)⟩,⟨(R Z3022 u60 60),(R Z6474 u88 88),(R Z3022 u60 60),(R Z3022 u60 60)⟩⟩,⟨⟨Z924,(R Z4312 u20 20),(R Z7570 u88 88),Z924⟩,⟨(R u93 Z1580 93),Z5235,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u45 Z2394 45),Z5842,(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨(R u64 Z3268 64),Z6616,(R u64 Z3268 64),(R u64 Z3268 64)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37703 ok37703)
