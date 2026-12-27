import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1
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
private def s38850 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 9445872513899808129212) (lf 1130538759554515012) (lf 57349)) (node (lf 15369347237) (lf 774708756708950046) (lf 9076734923155465437220) (lf 15369347237)) (node (lf 140750441922748) (lf 7822338305145354944536) (lf 140750441922748) (lf 140750441922748)) (node (lf 1925351) (lf 7822284278442500816950) (lf 1925351) (lf 1925351))) (node (node (lf 13356032135) (lf 3195149) (lf 1152996279987863560) (lf 13356032135)) (node (lf 130304812884133) (lf 819754092724666420) (lf 8707755016679445807160) (lf 130304812884133)) (node (lf 128106595131529) (lf 7822284265248361283614) (lf 128106595131529) (lf 128106595131529)) (node (lf 16175145189) (lf 9372026958916594040896) (lf 16175145189) (lf 16175145189))) (node (node (lf 14026907785) (lf 3375425) (lf 6789140487533087719438) (lf 14026907785)) (node (lf 6936804533563976614036) (lf 954875284275494988) (lf 9076870070726705397868) (lf 6936804533563976614036)) (node (lf 8929188018558074372242) (lf 9371810775139363586092) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 1144046262788341934) (lf 9372081013107238862932) (lf 1144046262788341934) (lf 1144046262788341934))) (node (node (lf 1677910037) (lf 3482023) (lf 828744798566744086) (lf 1677910037)) (node (lf 417835) (lf 8855148807692109463576) (lf 417835) (lf 417835)) (node (lf 1810643) (lf 8855355985369596788782) (lf 1810643) (lf 1810643)) (node (lf 16443547861) (lf 1130538756333289492) (lf 16443547861) (lf 16443547861)))) (node (node (node (lf 1204363) (lf 70927023841377) (lf 1130533264412213352) (lf 1204363)) (node (lf 15503581351) (lf 954849988058832926) (lf 8707755006783841157158) (lf 15503581351)) (node (lf 97926681079912863791333380) (lf 8855401009271242670104) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7315693637) (lf 9371864823832450269238) (lf 7315693637) (lf 7315693637))) (node (node (lf 13490135177) (lf 3244321) (lf 7674737322161552801800) (lf 13490135177)) (node (lf 91277957943850287122169894) (lf 900827140072210486) (lf 9002902928456405270596) (lf 91277957943850287122169894)) (node (lf 100344827939109294114947140) (lf 116558836432926) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 62129722712141) (lf 9298167929425630068808) (lf 62129722712141) (lf 62129722712141))) (node (node (lf 46732801155093) (lf 3375437) (lf 8707745986390446866446) (lf 46732801155093)) (node (lf 93696104730989123407855638) (lf 15033172035) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 14295802005) (lf 123156845821996) (lf 14295802005) (lf 14295802005)) (node (lf 62129722499121) (lf 1130504670667014152) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 10268876937) (lf 3416479) (lf 8560226081394077073430) (lf 10268876937)) (node (lf 8389140541) (lf 6715398552731947221016) (lf 8389140541) (lf 8389140541)) (node (lf 8389369933) (lf 9371909855430677545006) (lf 8389369933) (lf 8389369933)) (node (lf 16577880279) (lf 1130512369127571492) (lf 16577880279) (lf 16577880279)))) (node (node (node (lf 4630814725) (lf 141304358904033) (lf 1153059509289091182) (lf 4630814725)) (node (lf 15637880997) (lf 810742495423397932) (lf 891820483057057840) (lf 15637880997)) (node (lf 1035945575462789314) (lf 8264916051025648255006) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 1892455) (lf 109964048269376) (lf 1892455) (lf 1892455))) (node (node (lf 1155211) (lf 3457325) (lf 8781713103371979554824) (lf 1155211)) (node (lf 1369155863667154990) (lf 13087801408) (lf 9445795923012080205892) (lf 1369155863667154990)) (node (lf 130305886822541) (lf 9298167906335885885470) (lf 130305886822541) (lf 130305886822541)) (node (lf 132507057823949) (lf 8265105227498765598796) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 7822230218758660702340) (lf 3424599) (lf 7674584206371291693076) (lf 7822230218758660702340)) (node (lf 35737953558581) (lf 1135023667417153620) (lf 35737953558581) (lf 35737953558581)) (node (lf 16577650887) (lf 7084360467899201519662) (lf 16577650887) (lf 16577650887)) (node (lf 141303419314385) (lf 137998104920076) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 2080563215) (lf 878288798956634136) (lf 9002758795676143108132) (lf 2080563215)) (node (lf 4362592303) (lf 7822230218754297856024) (lf 4362592303) (lf 4362592303)) (node (lf 6376054815) (lf 8855301945472603127860) (lf 6376054815) (lf 6376054815)) (node (lf 2105591) (lf 1153059504457252902) (lf 2105591) (lf 2105591)))) (node (node (node (lf 4764803079) (lf 3195139) (lf 7231799291609604079624) (lf 4764803079)) (node (lf 15772000427) (lf 1080958479508570156) (lf 1071984262045827120) (lf 15772000427)) (node (lf 12101424440460528091144) (lf 7822230222052832739358) (lf 12101424440460528091144) (lf 12101424440460528091144)) (node (lf 16040911015) (lf 131954281152576) (lf 16040911015) (lf 16040911015))) (node (node (lf 25840603750407) (lf 3522869) (lf 8707745985290935238668) (lf 25840603750407)) (node (lf 64324987412517) (lf 1144019869408149568) (lf 9445795924111591833670) (lf 64324987412517)) (node (lf 12396716473473078755400) (lf 98967589650476) (lf 12396716473473078755400) (lf 12396716473473078755400)) (node (lf 69826572574823) (lf 138552827412566) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 118208171548823) (lf 3309923) (lf 8707908119275567382548) (lf 118208171548823)) (node (lf 1515703) (lf 1144046255204073539) (lf 1515703) (lf 1515703)) (node (lf 1843401) (lf 7379562416274619760686) (lf 1843401) (lf 1843401)) (node (lf 2007157) (lf 1062927584632987662) (lf 2007157) (lf 2007157))) (node (node (lf 1297089473536049176) (lf 10939990040) (lf 7305793448880598712356) (lf 1297089473536049176)) (node (lf 12819226783) (lf 7527136356769936703512) (lf 12819226783) (lf 12819226783)) (node (lf 17248821457) (lf 131953475846196) (lf 17248821457) (lf 17248821457)) (node (lf 1040507) (lf 1130531062167699512) (lf 1040507) (lf 1040507))))) (node (node (node (node (lf 548869) (lf 115457138711704186634747966) (lf 1130531063107223622) (lf 548869)) (node (lf 99517413499013) (lf 810734798842003486) (lf 9076843009546522525732) (lf 99517413499013)) (node (lf 581699) (lf 9371864807339775852568) (lf 581699) (lf 581699)) (node (lf 1990891) (lf 9298023804341949300790) (lf 1990891) (lf 1990891))) (node (node (lf 9740205143286557491204) (lf 3326223) (lf 8560117987306438590472) (lf 9740205143286557491204)) (node (lf 1062944631225090188) (lf 900818892459933748) (lf 8781587028970692018232) (lf 1062944631225090188)) (node (lf 8560226109437932765320) (lf 9298023791147809767454) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 1974505) (lf 8855355999663247949896) (lf 1974505) (lf 1974505))) (node (node (lf 13959807112) (lf 3547567) (lf 8560027918612425900046) (lf 13959807112)) (node (lf 9002857885867424645268) (lf 1008918479804039244) (lf 9445840980998586548332) (lf 9002857885867424645268)) (node (lf 12544200348022960848916) (lf 7896107278036934131756) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 70926084202605) (lf 9298239994716249522262) (lf 70926084202605) (lf 70926084202605))) (node (node (lf 3825410071) (lf 3342709) (lf 1071939182068629526) (lf 3825410071)) (node (lf 1548459) (lf 6641602569237720039448) (lf 1548459) (lf 1548459)) (node (lf 1827019) (lf 117659421818926) (lf 1827019) (lf 1827019)) (node (lf 139104664330421) (lf 1130504671606538262) (lf 139104664330421) (lf 139104664330421)))) (node (node (node (lf 1597587) (lf 70927023611969) (lf 1153059508886437992) (lf 1597587)) (node (lf 100617059360903) (lf 963877533244899358) (lf 9076861025044543668262) (lf 100617059360903)) (node (lf 8412670172896167502018) (lf 9371954879332323426328) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 6778560549) (lf 131953610063926) (lf 6778560549) (lf 6778560549))) (node (node (lf 9597722763) (lf 3227941) (lf 9002902895471056437256) (lf 9597722763)) (node (lf 131403384938639) (lf 954863182198366262) (lf 8707800059272789360708) (lf 131403384938639)) (node (lf 100344827939107644646129676) (lf 138549069316126) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 68727060930637) (lf 9372081006510169096264) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 10182981059645284720644) (lf 3490125) (lf 8707908115977032499214) (lf 10182981059645284720644)) (node (lf 135802505339063) (lf 16912449571) (lf 135802505339063) (lf 135802505339063)) (node (lf 9003002017000365523092) (lf 7896161321232462676012) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 70926083956785) (lf 1130512367248523272) (lf 70926083956785) (lf 70926083956785))) (node (node (lf 253979) (lf 3539325) (lf 8707908120375079010326) (lf 253979)) (node (lf 12953559221) (lf 95667712540696) (lf 12953559221) (lf 12953559221)) (node (lf 1843421) (lf 9298239972726016966702) (lf 1843421) (lf 1843421)) (node (lf 17114783927) (lf 1153059504323035172) (lf 17114783927) (lf 17114783927)))) (node (node (node (lf 11074084997) (lf 17249050849) (lf 6789032397843495747592) (lf 11074084997)) (node (lf 127555698213028) (lf 864785690951942188) (lf 1071964470836232240) (lf 127555698213028)) (node (lf 1035945575395639430) (lf 6715398556030482104350) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 7047274535) (lf 8855337980866691924032) (lf 7047274535) (lf 7047274535))) (node (node (lf 13758472331) (lf 3457327) (lf 9003083039456151584776) (lf 13758472331)) (node (lf 3691405331) (lf 963875884313002048) (lf 8707800060372300988486) (lf 3691405331)) (node (lf 8707854109071898132620) (lf 9372080983420424912926) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 132507057627309) (lf 9298167931624653324364) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 47832447000599) (lf 3440987) (lf 891794094777827348) (lf 47832447000599)) (node (lf 1405158271937331252) (lf 1135024762163740739) (lf 1405158271937331252) (lf 1405158271937331252)) (node (lf 9076798001593970114710) (lf 8264952088618760306734) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1153054011731837136) (lf 1130531059214909452) (lf 1153054011731837136) (lf 1153054011731837136))) (node (node (lf 104464276177038) (lf 783715955561054232) (lf 936838887815643172) (lf 104464276177038)) (node (lf 4228309023) (lf 9297969744653746339864) (lf 4228309023) (lf 4228309023)) (node (lf 15101321375) (lf 109963242962996) (lf 15101321375) (lf 15101321375)) (node (lf 17248985321) (lf 138002668585008) (lf 17248985321) (lf 17248985321)))) (node (node (node (lf 2617434119) (lf 3318163) (lf 8707538817509052563464) (lf 2617434119)) (node (lf 1417261) (lf 1135014320024813612) (lf 1108015258624950320) (lf 1417261)) (node (lf 110514274869385) (lf 9297969747952281223198) (lf 110514274869385) (lf 110514274869385)) (node (lf 9076870068535266164902) (lf 8265096213702441074752) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 1215997190170861574) (lf 3473719) (lf 9445777877827245113356) (lf 1215997190170861574)) (node (lf 64324987297813) (lf 13422362691) (lf 8781695128555888640080) (lf 64324987297813)) (node (lf 16174948557) (lf 9297969755648862617644) (lf 16174948557) (lf 16174948557)) (node (lf 13503584177088541573166) (lf 139653010145376) (lf 13503584177088541573166) (lf 13503584177088541573166))) (node (node (lf 118208171532435) (lf 3228009) (lf 9445831925420820168724) (lf 118208171532435)) (node (lf 12953526453) (lf 1144052856904466556) (lf 12953526453) (lf 12953526453)) (node (lf 778333) (lf 7896071250339426730030) (lf 778333) (lf 778333)) (node (lf 68727329169461) (lf 1153059502846640142) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 1351843) (lf 954846689523949592) (lf 9445615761434799013924) (lf 1351843)) (node (lf 1581121) (lf 8265006119719660945432) (lf 1581121) (lf 1581121)) (node (lf 827459) (lf 8855392017465150701620) (lf 827459) (lf 827459)) (node (lf 2056435) (lf 1130534360702631992) (lf 2056435) (lf 2056435))))) (node (node (node (node (lf 1138821) (lf 141304358953199) (lf 1130538759688732742) (lf 1138821)) (node (lf 30239724199943) (lf 878307491057238046) (lf 9445795905419894161444) (lf 30239724199943)) (node (lf 1630403) (lf 131951596797976) (lf 1630403) (lf 1630403)) (node (lf 1597603) (lf 7896107283534492270646) (lf 1597603) (lf 1597603))) (node (node (lf 1122439) (lf 3162391) (lf 7305793433487435923464) (lf 1122439)) (node (lf 1433647) (lf 918841538447507508) (lf 9076861034940148318264) (lf 1433647)) (node (lf 13758980235) (lf 7896107270340352737310) (lf 13758980235) (lf 13758980235)) (node (lf 109412288176133265261412394) (lf 123158724870216) (lf 109412288176133265261412394) (lf 109412288176133265261412394))) (node (node (lf 82814444134824463330082835) (lf 3293509) (lf 9445480641351349747726) (lf 82814444134824463330082835)) (node (lf 65424767508531) (lf 1135019267223158860) (lf 65424767508531) (lf 65424767508531)) (node (lf 12544308438262509764628) (lf 9371846803936382615596) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 62129856913489) (lf 9372026976508780085344) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 31337759285257) (lf 3277175) (lf 7674728322658879438870) (lf 31337759285257)) (node (lf 2056383) (lf 7527046284777389129752) (lf 2056383) (lf 2056383)) (node (lf 2056395) (lf 139649654702126) (lf 2056395) (lf 2056395)) (node (lf 65428660084791) (lf 1130531059885998102) (lf 65428660084791) (lf 65428660084791)))) (node (node (node (lf 1409359877) (lf 70926084087873) (lf 1108015258624950299) (lf 1409359877)) (node (lf 8486322024707295297670) (lf 1080950779504255006) (lf 891813885987192880) (lf 8486322024707295297670)) (node (lf 8412670172895966150788) (lf 6420241643651337650206) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 15638241445) (lf 8265096208204882935862) (lf 15638241445) (lf 15638241445))) (node (node (lf 13624270987) (lf 3211559) (lf 8781587002582412951560) (lf 13624270987)) (node (lf 1071961176664260750) (lf 1135007169977540662) (lf 9445669822222513602628) (lf 1071961176664260750)) (node (lf 130305886871749) (lf 8855392005370522796062) (lf 130305886871749) (lf 130305886871749)) (node (lf 110016824881924623630630988) (lf 131955086458956) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 12147925139) (lf 3375445) (lf 9445795893325266255886) (lf 12147925139)) (node (lf 135801968320663) (lf 17046683715) (lf 135801968320663) (lf 135801968320663)) (node (lf 12618104422856248672326) (lf 8265105209906579554348) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 132507192107241) (lf 1130534357481406472) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 14832279693) (lf 3441023) (lf 9445804904922567524374) (lf 14832279693)) (node (lf 12685058221) (lf 8855220865286147522584) (lf 12685058221) (lf 12685058221)) (node (lf 16980353229) (lf 8264961099116549947444) (lf 16980353229) (lf 16980353229)) (node (lf 140204310421687) (lf 1130511269750145062) (lf 140204310421687) (lf 140204310421687)))) (node (node (node (lf 13221601413) (lf 141304224555201) (lf 5534689829625983565832) (lf 13221601413)) (node (lf 127555698196616) (lf 918828887084392492) (lf 1062958370958917680) (lf 127555698196616)) (node (lf 40136939708425) (lf 8264925058224903012382) (lf 40136939708425) (lf 40136939708425)) (node (lf 7986798631) (lf 7896125303430559924288) (lf 7986798631) (lf 7986798631))) (node (node (lf 1417357) (lf 3244337) (lf 6789140486433576091660) (lf 1417357)) (node (lf 16308936883) (lf 1008911876090257472) (lf 9445669823322025230406) (lf 16308936883)) (node (lf 53331750395977) (lf 7895990184446622285868) (lf 53331750395977) (lf 53331750395977)) (node (lf 9298240007368016167116) (lf 9372081008709192351820) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 84022336846697872777953286) (lf 3375457) (lf 7305793440084505690132) (lf 84022336846697872777953286)) (node (lf 106115288719541) (lf 1080987068958376032) (lf 106115288719541) (lf 106115288719541)) (node (lf 1843415) (lf 7379517380278345973806) (lf 1843415) (lf 1843415)) (node (lf 7852679219) (lf 1153059502712422412) (lf 7852679219) (lf 7852679219))) (node (node (lf 999903581552427150) (lf 819744752580083736) (lf 1098968476816900132) (lf 999903581552427150)) (node (lf 8523341855) (lf 7527091320773662916632) (lf 8523341855) (lf 8523341855)) (node (lf 1144037465621446814) (lf 9371846808334429126708) (lf 1144037465621446814) (lf 1144037465621446814)) (node (lf 16443580601) (lf 138004682096688) (lf 16443580601) (lf 16443580601)))) (node (node (node (lf 10134560903) (lf 3547567) (lf 9445471630853560107016) (lf 10134560903)) (node (lf 59926672416805) (lf 918829986596020270) (lf 7305793459875714990136) (lf 59926672416805)) (node (lf 15638012103) (lf 7527091324072197799966) (lf 15638012103) (lf 15638012103)) (node (lf 13282160193960349040712) (lf 8265105220901695832128) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 11745222791) (lf 3211577) (lf 9445804899425009385484) (lf 11745222791)) (node (lf 93091568025196665124454420) (lf 1080973874818842696) (lf 9076861048134287851600) (lf 93091568025196665124454420)) (node (lf 1080987069898653896) (lf 7896026213243641315372) (lf 1080987069898653896) (lf 1080987069898653896)) (node (lf 132507192058031) (lf 8855401042256591503444) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 118209782210711) (lf 3359083) (lf 7231862349700968775702) (lf 118209782210711)) (node (lf 1581241) (lf 6715326495137909162008) (lf 1581241) (lf 1581241)) (node (lf 778323) (lf 109962840309806) (lf 778323) (lf 778323)) (node (lf 16980549875) (lf 1130504671472320532) (lf 16980549875) (lf 16980549875))) (node (node (lf 1351717) (lf 1080953530968047640) (lf 8781541981979301953572) (lf 1351717)) (node (lf 4362543153) (lf 109961363914776) (lf 4362543153) (lf 4362543153)) (node (lf 942187) (lf 9298167918430513791028) (lf 942187) (lf 942187)) (node (lf 114852675792889672658419804) (lf 891820483057057819) (lf 114852675792889672658419804) (lf 114852675792889672658419804))))) (node (node (node (node (lf 1138823) (lf 9445881521099197104318) (lf 1130534362313244752) (lf 1138823)) (node (lf 10847144907794593103878) (lf 918841536971112478) (lf 7305793449980110340134) (lf 10847144907794593103878)) (node (lf 46734412161093) (lf 8265096191712208519192) (lf 46734412161093) (lf 46734412161093)) (node (lf 7852597349) (lf 9371846809433940754486) (lf 7852597349) (lf 7852597349))) (node (node (lf 1122437) (lf 3359007) (lf 8781532959386884407304) (lf 1122437)) (node (lf 25841409253391) (lf 1008905283517022260) (lf 7674737355146901635140) (lf 25841409253391)) (node (lf 44535388921925) (lf 8265060166213724373022) (lf 44535388921925) (lf 44535388921925)) (node (lf 16040943819) (lf 8265096218100487585864) (lf 16040943819) (lf 16040943819))) (node (node (lf 12013723795) (lf 3260743) (lf 1152999578522746894) (lf 12013723795)) (node (lf 65424633258023) (lf 14227767363) (lf 65424633258023) (lf 65424633258023)) (node (lf 117112149942421) (lf 9298077842039919706156) (lf 117112149942421) (lf 117112149942421)) (node (lf 70926084186217) (lf 1130484879457419272) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 10268893333) (lf 3187075) (lf 7674737329858134196246) (lf 10268893333)) (node (lf 1126004373065187498) (lf 8264916047727113371672) (lf 1126004373065187498) (lf 1126004373065187498)) (node (lf 6510321741) (lf 9371900848231422787630) (lf 6510321741) (lf 6510321741)) (node (lf 13798732086116386390102) (lf 1153059503383511062) (lf 13798732086116386390102) (lf 13798732086116386390102)))) (node (node (node (lf 2483134469) (lf 141304359002305) (lf 1153051255569866860) (lf 2483134469)) (node (lf 12416508041) (lf 1135014319085289502) (lf 1071957873766367280) (lf 12416508041)) (node (lf 12027664485213765386246) (lf 7527046288075924013086) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 16443547845) (lf 8855446061760190873654) (lf 16443547845) (lf 16443547845))) (node (node (lf 42334217674757) (lf 3326247) (lf 8707908112678497615880) (lf 42334217674757)) (node (lf 62126769446959) (lf 918839882200670272) (lf 9076843027138708570180) (lf 62126769446959)) (node (lf 130306155323589) (lf 8855401012569777553438) (lf 130306155323589) (lf 130306155323589)) (node (lf 132507057873069) (lf 8265096220299510841420) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 14295441557) (lf 3490133) (lf 6125057704176870785044) (lf 14295441557)) (node (lf 9076626847213796245654) (lf 1008922871206674499) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 16577650899) (lf 9298167914032467279916) (lf 16577650899) (lf 16577650899)) (node (lf 132507192074449) (lf 1130481581190922252) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 14765490324) (lf 89620398759960) (lf 7231871364596804927524) (lf 14765490324)) (node (lf 16980091053) (lf 7084360455804573614104) (lf 16980091053) (lf 16980091053)) (node (lf 6510338135) (lf 105565196386356) (lf 6510338135) (lf 6510338135)) (node (lf 17249001717) (lf 1130533259983028262) (lf 17249001717) (lf 17249001717)))) (node (node (node (lf 1105927) (lf 141303419248833) (lf 7674512142180183867400) (lf 1105927)) (node (lf 7181017131) (lf 954857684640227372) (lf 1062963868517138480) (lf 7181017131)) (node (lf 57729796874309) (lf 6715425577628246376478) (lf 57729796874309) (lf 57729796874309)) (node (lf 15638257863) (lf 9371864829330008408128) (lf 15638257863) (lf 15638257863))) (node (node (lf 13758472325) (lf 3391797) (lf 1152998479011119116) (lf 13758472325)) (node (lf 8929043885775664726162) (lf 1080971125838446656) (lf 9076843028238220197958) (lf 8929043885775664726162)) (node (lf 1513262256791060552) (lf 9371729710346070769708) (lf 1513262256791060552) (lf 1513262256791060552)) (node (lf 9298226494919463764140) (lf 138552693194836) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 100615582834835) (lf 3490145) (lf 7674737328758622568468) (lf 100615582834835)) (node (lf 12953526455) (lf 1144037459110920259) (lf 12953526455) (lf 12953526455)) (node (lf 1843413) (lf 8264961095818015064110) (lf 1843413) (lf 1843413)) (node (lf 16443662515) (lf 1130511268139532302) (lf 16443662515) (lf 16443662515))) (node (node (lf 6510092313) (lf 878307490654584856) (lf 7305739405685070168100) (lf 6510092313)) (node (lf 17114341567) (lf 8855256894083166552088) (lf 17114341567) (lf 17114341567)) (node (lf 15101321425) (lf 9298077846437966217268) (lf 15101321425) (lf 15101321425)) (node (lf 2105529) (lf 140754333728816) (lf 2105529) (lf 2105529)))) (node (node (node (lf 11208351879) (lf 3260681) (lf 936823494652854280) (lf 11208351879)) (node (lf 90673421238059478307651596) (lf 1008901980485607470) (lf 9002893914660080746552) (lf 90673421238059478307651596)) (node (lf 128107132035269) (lf 9371765731446508404766) (lf 128107132035269) (lf 128107132035269)) (node (lf 16175145191) (lf 8855446067257749012544) (lf 16175145191) (lf 16175145191))) (node (node (lf 783713206178758790) (lf 3359035) (lf 675618012652552206) (lf 783713206178758790)) (node (lf 101716973625493) (lf 13690830915) (lf 9003074085033454960744) (lf 101716973625493)) (node (lf 14295916691) (lf 7822284272944942678060) (lf 14295916691) (lf 14295916691)) (node (lf 1144046262788374758) (lf 9298167936022699835476) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 7896026202252887867526) (lf 3285391) (lf 8707601875600417259542) (lf 7896026202252887867526)) (node (lf 499755) (lf 86871619387416) (lf 499755) (lf 499755)) (node (lf 679963) (lf 9298059828740921819182) (lf 679963) (lf 679963)) (node (lf 139104664576181) (lf 1130531059751780372) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 10773348923200854310916) (lf 1134990677303123992) (lf 8560226089090658467876) (lf 10773348923200854310916)) (node (lf 96718788228421268288241712) (lf 8855337958876459368472) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 1925349) (lf 9372080995515052818484) (lf 1925349) (lf 1925349)) (node (lf 114852565098911132447113276) (lf 1130531062973005892) (lf 114852565098911132447113276) (lf 114852565098911132447113276)))))) (node (node (node (node (node (lf 90117) (lf 9335178535360133824700) (lf 1153029265336860699) (lf 90117)) (node (lf 12148056197) (lf 774706001822973982) (lf 9445669804630327558180) (lf 12148056197)) (node (lf 140750441922744) (lf 7896125281440327368728) (lf 140750441922744) (lf 140750441922744)) (node (lf 1990887) (lf 7896071254737473241142) (lf 1990887) (lf 1990887))) (node (node (lf 1188963496369373188) (lf 3244301) (lf 7231952413996934955016) (lf 1188963496369373188)) (node (lf 130303739076749) (lf 864790095440904244) (lf 9445624779629170049080) (lf 130303739076749)) (node (lf 15638077641) (lf 7896071241543333707806) (lf 15638077641) (lf 15638077641)) (node (lf 16175145189) (lf 9372081002112122585152) (lf 16175145189) (lf 16175145189))) (node (node (lf 9530605704) (lf 3408193) (lf 7231862345302922264590) (lf 9530605704)) (node (lf 9002857885867424759972) (lf 963882476215304259) (lf 9445804952201567518828) (lf 9002857885867424759972)) (node (lf 1744981) (lf 7527172396562072010796) (lf 1744981) (lf 1744981)) (node (lf 1144045712696983726) (lf 8855446079352376918102) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 13745439023113) (lf 3195253) (lf 936831191234248726) (lf 13745439023113)) (node (lf 94905178124558540946620442) (lf 9297870665461944008728) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 1810635) (lf 9298077843139431333934) (lf 1810635) (lf 1810635)) (node (lf 16443547829) (lf 1153059503249293332) (lf 16443547829) (lf 16443547829)))) (node (node (node (lf 1335435) (lf 70927023841345) (lf 1130534363923857512) (lf 1335435)) (node (lf 12282290311) (lf 954870333990141982) (lf 8707800042780114944038) (lf 12282290311)) (node (lf 97926681115941660810297348) (lf 9298122867041077215256) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7315693605) (lf 116560447045686) (lf 7315693605) (lf 7315693605))) (node (node (lf 1646729) (lf 3277089) (lf 8560181037701221892104) (lf 1646729)) (node (lf 91277957943850287122169870) (lf 918834384642531382) (lf 9076689904751377694788) (lf 91277957943850287122169870)) (node (lf 100344237589254090412032012) (lf 117658348077086) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 68726792478797) (lf 9371954905720602493000) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 46732801122309) (lf 3391821) (lf 8560181040999756775438) (lf 46732801122309)) (node (lf 93696104730988573316399126) (lf 15033983072) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 16443416725) (lf 131952938975276) (lf 16443416725) (lf 16443416725)) (node (lf 70926084153425) (lf 882780298318929928) (lf 70926084153425) (lf 70926084153425))) (node (node (lf 12416393365) (lf 3441021) (lf 8707800033984021921814) (lf 12416393365)) (node (lf 4094074925) (lf 7084333434206809341976) (lf 4094074925) (lf 4094074925)) (node (lf 15101305045) (lf 8855446057362144362542) (lf 15101305045) (lf 15101305045)) (node (lf 16577880247) (lf 1130517866685792292) (lf 16577880247) (lf 16577880247)))) (node (node (node (lf 78582687194285503361908741) (lf 141304358904001) (lf 1130538762775740532) (lf 78582687194285503361908741)) (node (lf 15637717129) (lf 819749694678155308) (lf 936856480001851440) (lf 15637717129)) (node (lf 963880284776317062) (lf 8855211861385427648542) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 7449944167) (lf 7822320312737077985344) (lf 7449944167) (lf 7449944167))) (node (node (lf 11610988683) (lf 3506477) (lf 9003074032256896827400) (lf 11610988683)) (node (lf 1369155863667154988) (lf 954868685058244672) (lf 9445804930211334963268) (lf 1369155863667154988)) (node (lf 8707854109071898132676) (lf 9371954882630858309662) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 132507057823917) (lf 8855401037858544992332) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 1237015) (lf 3490135) (lf 8560027921910960783380) (lf 1237015)) (node (lf 31339772813337) (lf 1144030862041055299) (lf 31339772813337) (lf 31339772813337)) (node (lf 14430036119) (lf 7379508373079091216430) (lf 14430036119) (lf 14430036119)) (node (lf 9445818464107210014928) (lf 1130511268005314572) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 86441664369572064459407374) (lf 774708756306296856) (lf 828752495148138532) (lf 86441664369572064459407374)) (node (lf 4362592287) (lf 7896017195049270280216) (lf 4362592287) (lf 4362592287)) (node (lf 8523603999) (lf 9298023803242437673012) (lf 8523603999) (lf 8523603999)) (node (lf 17249001657) (lf 138001057775664) (lf 17249001657) (lf 17249001657)))) (node (node (node (lf 1543626759) (lf 3219847) (lf 7305586267904576503816) (lf 1543626759)) (node (lf 11745452171) (lf 1080958476085649452) (lf 1153049056546455600) (lf 11745452171)) (node (lf 114912455614661) (lf 7896017198347805163550) (lf 114912455614661) (lf 114912455614661)) (node (lf 16577781959) (lf 138551351017536) (lf 16577781959) (lf 16577781959))) (node (node (lf 9961448981879698046982) (lf 3359031) (lf 8707754992490189996044) (lf 9961448981879698046982)) (node (lf 31339638464533) (lf 1144019866924638272) (lf 9445804931310846591046) (lf 31339638464533)) (node (lf 14027432137) (lf 7896017206044386557996) (lf 14027432137) (lf 14027432137)) (node (lf 62129856897071) (lf 139652339056726) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 100615582834823) (lf 3342691) (lf 8781695095570539806740) (lf 100615582834823)) (node (lf 12416639129) (lf 1144046259834699888) (lf 12416639129) (lf 12416639129)) (node (lf 1843353) (lf 7527136368864564609070) (lf 1843353) (lf 1843353)) (node (lf 68727329415253) (lf 1130534357884059662) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 1335331) (lf 10201096216) (lf 7674728330355460833316) (lf 1335331)) (node (lf 17114325167) (lf 105563317338136) (lf 17114325167) (lf 17114325167)) (node (lf 1153045214564942032) (lf 138550545711156) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 1007723) (lf 1062950674377408539) (lf 1007723) (lf 1007723))))) (node (node (node (node (lf 548871) (lf 115457138711704186634616894) (lf 1130533262130511942) (lf 548871)) (node (lf 125906229502117) (lf 819741998096760862) (lf 9445777891021384646692) (lf 125906229502117)) (node (lf 614467) (lf 116558433779736) (lf 614467) (lf 614467)) (node (lf 1925315) (lf 9371810780636921724982) (lf 1925315) (lf 1925315))) (node (node (lf 1188989885655097350) (lf 3391763) (lf 8781478916191355863048) (lf 1188989885655097350)) (node (lf 1062952877763674252) (lf 900818886352986164) (lf 9445669815625443835960) (lf 1062952877763674252)) (node (lf 7181279307) (lf 9371810767442782191646) (lf 7181279307) (lf 7181279307)) (node (lf 1908937) (lf 9298077857433082495048) (lf 1908937) (lf 1908937))) (node (node (lf 13959790728) (lf 3178821) (lf 8781388847497343172622) (lf 13959790728)) (node (lf 1499191) (lf 1080976071694614604) (lf 1499191) (lf 1499191)) (node (lf 12544308438262509879316) (lf 8265042159511796252716) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 62129856946257) (lf 9372026971011221946454) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 31337759301641) (lf 3162487) (lf 1153003976569258006) (lf 31337759301641)) (node (lf 2056381) (lf 6715389545532692463640) (lf 2056381) (lf 2056381)) (node (lf 2056415) (lf 123156980039726) (lf 2056415) (lf 2056415)) (node (lf 9298262528114529304756) (lf 1130511268676403222) (lf 9298262528114529304756) (lf 9298262528114529304756)))) (node (node (node (lf 7158066364012550996100) (lf 70926889525345) (lf 1071986461069115419) (lf 7158066364012550996100)) (node (lf 127005875364007) (lf 1008895937332641822) (lf 9445795906519405789222) (lf 127005875364007)) (node (lf 7822338331541218279556) (lf 9298239960631389061144) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 15906709733) (lf 138550679928886) (lf 15906709733) (lf 15906709733))) (node (node (lf 11476770955) (lf 3260709) (lf 9445624753240890982408) (lf 11476770955)) (node (lf 855780147877691534) (lf 1008906383028650038) (lf 8781587035567761784900) (lf 855780147877691534)) (node (lf 100344827939109294114897932) (lf 139648580960286) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 68727060930605) (lf 116561923440716) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 10268876947) (lf 3178833) (lf 9445777878926756741134) (lf 10268876947)) (node (lf 135802102669479) (lf 16912769148) (lf 135802102669479) (lf 135802102669479)) (node (lf 1761367) (lf 8265096202707324796972) (lf 1761367) (lf 1761367)) (node (lf 111225898279995991999184944) (lf 1130517864806744072) (lf 111225898279995991999184944) (lf 111225898279995991999184944))) (node (node (lf 221203) (lf 3359103) (lf 9445777883324803252246) (lf 221203)) (node (lf 12953559213) (lf 7822203197156533583896) (lf 12953559213) (lf 12953559213)) (node (lf 14832804045) (lf 9372026949020989390894) (lf 14832804045) (lf 14832804045)) (node (lf 16577781975) (lf 91262686642203) (lf 16577781975) (lf 16577781975)))) (node (node (node (lf 13221568645) (lf 17249050817) (lf 639585917098639368) (lf 13221568645)) (node (lf 127554490237064) (lf 878307491996762156) (lf 1153029265336860720) (lf 127554490237064)) (node (lf 1646665) (lf 7527055295275178770462) (lf 1646665) (lf 1646665)) (node (lf 7449927751) (lf 9371846814931498893376) (lf 7449927751) (lf 7449927751))) (node (node (lf 1155205) (lf 3506479) (lf 9445804897225986129928) (lf 1155205)) (node (lf 7717969971) (lf 963875879145463872) (lf 8781587036667273412678) (lf 7717969971)) (node (lf 8707854107422429315212) (lf 6715398563727063498796) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 139104127590605) (lf 9371954907919625748556) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 47832446984211) (lf 3473755) (lf 936830091722620948) (lf 47832446984211)) (node (lf 1405154423445291032) (lf 1144031961552699459) (lf 1405154423445291032) (lf 1405154423445291032)) (node (lf 15101255893) (lf 8855247898978539700270) (lf 15101255893) (lf 15101255893)) (node (lf 1153054011731804368) (lf 1130534357749841932) (lf 1153054011731804368) (lf 1153054011731804368))) (node (node (lf 122056462221454) (lf 878297595049787416) (lf 1044925280483147812) (lf 122056462221454)) (node (lf 8523341879) (lf 9371756720948718764056) (lf 8523341879) (lf 8523341879)) (node (lf 17114587351) (lf 7896107282434980642868) (lf 17114587351) (lf 17114587351)) (node (lf 2105589) (lf 138004279394352) (lf 2105589) (lf 2105589)))) (node (node (node (lf 4764917767) (lf 3449251) (lf 9445408580458776805384) (lf 4764917767)) (node (lf 24741897609229) (lf 1144008871808360492) (lf 1153051255569743920) (lf 24741897609229)) (node (lf 14027399367) (lf 9371756724247253647390) (lf 14027399367) (lf 14027399367)) (node (lf 1908841) (lf 8855392024062220468288) (lf 1908841) (lf 1908841))) (node (node (lf 10671480971) (lf 3506487) (lf 8781713105571002810380) (lf 10671480971)) (node (lf 93089501971846011145191444) (lf 13423370312) (lf 9003056057440805912656) (lf 93089501971846011145191444)) (node (lf 15101206729) (lf 7084369473998944649260) (lf 15101206729) (lf 15101206729)) (node (lf 13503584177088541540398) (lf 138554572243056) (lf 13503584177088541540398) (lf 13503584177088541540398))) (node (node (lf 118209782145171) (lf 3260777) (lf 6125057705276382412822) (lf 118209782145171)) (node (lf 1515701) (lf 6346391613663047041048) (lf 1515701) (lf 1515701)) (node (lf 761939) (lf 8265006131814288850990) (lf 761939) (lf 761939)) (node (lf 13724936101522781798484) (lf 1130493676355878932) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 1368227) (lf 954870333587488792) (lf 7674737337554715590692) (lf 1368227)) (node (lf 4362592313) (lf 8855301930079440338968) (lf 4362592313) (lf 4362592313)) (node (lf 827427) (lf 8265105214304626065460) (lf 827427) (lf 827427)) (node (lf 2056427) (lf 1130537659237564472) (lf 2056427) (lf 2056427))))) (node (node (node (node (lf 1204357) (lf 9445881521099734106334) (lf 1153059506604736582) (lf 1204357)) (node (lf 56628540203047) (lf 918821190502735902) (lf 1062940778772693030) (lf 56628540203047)) (node (lf 1663171) (lf 138548666662936) (lf 1663171) (lf 1663171)) (node (lf 8929278100447367282850) (lf 8265042165009354391606) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 10268778631) (lf 3277079) (lf 7674728314962298044424) (lf 10268778631)) (node (lf 26941189316623) (lf 12080144436) (lf 9445795916415010439224) (lf 26941189316623)) (node (lf 15772246155) (lf 112160789856286) (lf 15772246155) (lf 15772246155)) (node (lf 16040960235) (lf 131954818023496) (lf 16040960235) (lf 16040960235))) (node (node (lf 10134659219) (lf 3342661) (lf 882783596853985294) (lf 10134659219)) (node (lf 31339772698647) (lf 1135019264605519939) (lf 31339772698647) (lf 31339772698647)) (node (lf 14295916741) (lf 112161729380396) (lf 14295916741) (lf 14295916741)) (node (lf 62129856913457) (lf 9372081019704308629600) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 3825410057) (lf 3309943) (lf 8560172038198548529174) (lf 3825410057)) (node (lf 1466539) (lf 94568200896536) (lf 1466539) (lf 1466539)) (node (lf 1126021967398977738) (lf 7896161322331974303790) (lf 1126021967398977738) (lf 1126021967398977738)) (node (lf 69826975162455) (lf 1130533258909286422) (lf 69826975162455) (lf 69826975162455)))) (node (node (node (lf 2483101701) (lf 17249067261) (lf 1108015258960576620) (lf 2483101701)) (node (lf 12416508069) (lf 1080971123556745246) (lf 936849882931986480) (lf 12416508069)) (node (lf 1630279) (lf 6641602572536254922782) (lf 1630279) (lf 1630279)) (node (lf 16443613413) (lf 9298113876334496874550) (lf 16443613413) (lf 16443613413))) (node (node (lf 909820592747806859) (lf 3227943) (lf 9002947931467330224136) (lf 909820592747806859)) (node (lf 1071961176664227982) (lf 1135014320695902262) (lf 8707908145663846449220) (lf 1071961176664227982)) (node (lf 112713566560397) (lf 9298113863140357341214) (lf 112713566560397) (lf 112713566560397)) (node (lf 110016382146554406048989228) (lf 138552156323916) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 14295408787) (lf 3391829) (lf 9445804900524521013262) (lf 14295408787)) (node (lf 7010591510958326464662) (lf 17047249022) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 12617996332616565440534) (lf 8855401020266358947884) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 141303419363565) (lf 1130537656016338952) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 14832607373) (lf 3473791) (lf 9445831926520331796502) (lf 14832607373)) (node (lf 1548469) (lf 9297942723055982067736) (lf 1548469) (lf 1548469)) (node (lf 1810637) (lf 8855256909476329340980) (lf 1810637) (lf 1810637)) (node (lf 140204310323383) (lf 1130512369261789222) (lf 140204310323383) (lf 140204310323383)))) (node (node (node (lf 11074183301) (lf 17248952545) (lf 6789068426640514777096) (lf 11074183301)) (node (lf 1400875) (lf 918841537910636588) (lf 1071965570347876400) (lf 1400875)) (node (lf 57729796874311) (lf 8855220868584682405918) (lf 57729796874311) (lf 57729796874311)) (node (lf 6912794663) (lf 8265060184905422045248) (lf 6912794663) (lf 6912794663))) (node (node (lf 1679501) (lf 3260721) (lf 7674584201973245181964) (lf 1679501)) (node (lf 12282388627) (lf 1008913531800387648) (lf 8707908146763358076998) (lf 12282388627)) (node (lf 62127843418185) (lf 8264925065921484406828) (lf 62127843418185) (lf 62127843418185)) (node (lf 9298240007368016167084) (lf 117661971955796) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 84023517546404981246148614) (lf 3408225) (lf 7674728321559367811092) (lf 84023517546404981246148614)) (node (lf 12416639157) (lf 1135030262339436640) (lf 12416639157) (lf 12416639157)) (node (lf 1761481) (lf 7527091332868290822190) (lf 1761481) (lf 1761481)) (node (lf 7986896947) (lf 1130485979371716622) (lf 7986896947) (lf 7986896947))) (node (node (lf 4362330137) (lf 878301993096364056) (lf 1107975676205858852) (lf 4362330137)) (node (lf 12953575607) (lf 100065759117336) (lf 12953575607) (lf 12953575607)) (node (lf 1843297) (lf 112162266251316) (lf 1843297) (lf 1843297)) (node (lf 2007225) (lf 134148203610139) (lf 2007225) (lf 2007225)))) (node (node (node (lf 11208302727) (lf 3178761) (lf 828737101985349640) (lf 11208302727)) (node (lf 59926672416781) (lf 11677491246) (lf 7674728341350577111096) (lf 59926672416781)) (node (lf 13490512009) (lf 8264961087021922041886) (lf 13490512009) (lf 13490512009)) (node (lf 1621353597059760200) (lf 8855401031261475225664) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 11745353871) (lf 3227961) (lf 6051198666989325418510) (lf 11745353871)) (node (lf 93091568025198314593222676) (lf 1135017070347386952) (lf 9445795929609149972560) (lf 93091568025198314593222676)) (node (lf 5839167571) (lf 8264961094718503436332) (lf 5839167571) (lf 5839167571)) (node (lf 140203907735727) (lf 9298122900026426048596) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 6715326495144419672198) (lf 3195245) (lf 7305649325995941199894) (lf 6715326495144419672198)) (node (lf 12953526425) (lf 7084261376612771282968) (lf 12953526425) (lf 12953526425)) (node (lf 778315) (lf 7822320302841473335342) (lf 778315) (lf 778315)) (node (lf 16443662549) (lf 1130511268542185492) (lf 16443662549) (lf 16443662549))) (node (node (lf 29140078338053) (lf 1080947480969371672) (lf 9002902910864219226148) (lf 29140078338053)) (node (lf 70922862534705) (lf 7822320290746845429784) (lf 70922862534705) (lf 70922862534705)) (node (lf 942147) (lf 9371954894725486215220) (lf 942147) (lf 942147)) (node (lf 114852675792889672658419772) (lf 891820486613844036) (lf 114852675792889672658419772) (lf 114852675792889672658419772))))) (node (node (node (node (lf 1204359) (lf 9408965512754617893054) (lf 1130537660848177232) (lf 1204359)) (node (lf 10847144912192639614982) (lf 10603749406) (lf 7674728331454972461094) (lf 10847144912192639614982)) (node (lf 55531042086981) (lf 8855392002071987912728) (lf 55531042086981) (lf 55531042086981)) (node (lf 7047258181) (lf 112162400469046) (lf 7047258181) (lf 7047258181))) (node (node (lf 13490004101) (lf 3490079) (lf 9002893888271801679880) (lf 13490004101)) (node (lf 34637770711055) (lf 1008905279020490804) (lf 8560181070686570725444) (lf 34637770711055)) (node (lf 59928820162629) (lf 8855355976573503766558) (lf 59928820162629) (lf 59928820162629)) (node (lf 16040943787) (lf 8855392028460266979400) (lf 16040943787) (lf 16040943787))) (node (node (lf 14161207443) (lf 3293511) (lf 8707691943194918322190) (lf 14161207443)) (node (lf 65424633159703) (lf 14228676692) (lf 65424633159703) (lf 65424633159703)) (node (lf 14832804037) (lf 9371864818334892130348) (lf 14832804037) (lf 14832804037)) (node (lf 62129722695761) (lf 1130485978969063432) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 101715094462601) (lf 3219847) (lf 8560181045397803286550) (lf 101715094462601)) (node (lf 1548349) (lf 8855211858086892765208) (lf 1548349) (lf 1548349)) (node (lf 8389402717) (lf 8265105211006091182126) (lf 8389402717) (lf 8389402717)) (node (lf 13798732086116386390070) (lf 90163174998043) (lf 13798732086116386390070) (lf 13798732086116386390070)))) (node (node (node (lf 4630618117) (lf 17249067249) (lf 1153059509154873452) (lf 4630618117)) (node (lf 15637880999) (lf 1144001175226966046) (lf 1098979471933243440) (lf 15637880999)) (node (lf 12027736542807803314182) (lf 94568603549726) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 16443547813) (lf 9298167919530025418806) (lf 16443547813) (lf 16443547813))) (node (node (lf 1206988890263601156) (lf 3375405) (lf 8781695088973470040072) (lf 1206988890263601156)) (node (lf 62126769446957) (lf 918841539252813888) (lf 9445777908613570691140) (lf 62126769446957)) (node (lf 114912724033677) (lf 9298122870339612098590) (lf 114912724033677) (lf 114912724033677)) (node (lf 139104127639725) (lf 8855392030659290234956) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 12147925125) (lf 3539285) (lf 738671705970737172) (lf 12147925125)) (node (lf 9076653869361651826838) (lf 1080980466318344259) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 14430134423) (lf 9371954890327439704108) (lf 14430134423) (lf 14430134423)) (node (lf 141303419363537) (lf 1130484879725854732) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 14765490316) (lf 123156241842243) (lf 7305658340891777351716) (lf 14765490316)) (node (lf 2072765) (lf 7379508360984463310872) (lf 2072765) (lf 2072765)) (node (lf 8523620447) (lf 7822284277342989189172) (lf 8523620447) (lf 8523620447)) (node (lf 16577896681) (lf 1130534359494672422) (lf 16577896681) (lf 16577896681)))) (node (node (node (lf 1006706695) (lf 9482770506746634698944) (lf 8559955857719852957704) (lf 1006706695)) (node (lf 7181033515) (lf 963864889196724268) (lf 1071971067906097200) (lf 7181033515)) (node (lf 44535120437257) (lf 7084360459103108497438) (lf 44535120437257) (lf 44535120437257)) (node (lf 15638257831) (lf 116561118134336) (lf 15638257831) (lf 15638257831))) (node (node (lf 13758734477) (lf 3424565) (lf 7305739392490930634764) (lf 13758734477)) (node (lf 1482805) (lf 1135012670153392192) (lf 9445777909713082318918) (lf 1482805)) (node (lf 1513271052884082760) (lf 7084360466799689891884) (lf 1513271052884082760) (lf 1513271052884082760)) (node (lf 9298240007367613317292) (lf 139652204838996) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 118207768879251) (lf 3514795) (lf 8560181044298291658772) (lf 118207768879251)) (node (lf 106115288719513) (lf 1135039058432458864) (lf 106115288719513) (lf 106115288719513)) (node (lf 1745097) (lf 8855256906177794457646) (lf 1745097) (lf 1745097)) (node (lf 16577880275) (lf 1130512367651176462) (lf 16577880275) (lf 16577880275))) (node (node (lf 158333969612824) (lf 918823944382414872) (lf 7674674287159932289060) (lf 158333969612824)) (node (lf 12819292335) (lf 9297978751853001097240) (lf 12819292335) (lf 12819292335)) (node (lf 17248821471) (lf 9371864822732938641460) (lf 17248821471) (lf 17248821471)) (node (lf 1908921) (lf 1130511270958104632) (lf 1908921) (lf 1908921)))) (node (node (node (lf 13355835527) (lf 3293449) (lf 1044909887320358920) (lf 13355835527)) (node (lf 90673421238057828838834188) (lf 1080959579020197934) (lf 9445615772429915291704) (lf 90673421238057828838834188)) (node (lf 114912455598217) (lf 7379562407478526738462) (lf 114912455598217) (lf 114912455598217)) (node (lf 132506789404873) (lf 9298167925027583557696) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 9597722761) (lf 3391803) (lf 8781325797102559870990) (lf 9597722761)) (node (lf 134702591025317) (lf 13691805772) (lf 9076861061328427384936) (lf 134702591025317)) (node (lf 16309215443) (lf 7896071249239915102252) (lf 16309215443) (lf 16309215443)) (node (lf 9372026984762366017710) (lf 9371954912317672259668) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 7896026205551489900678) (lf 3375473) (lf 9445471638550141501462) (lf 7896026205551489900678)) (node (lf 516147) (lf 7822131139562495524888) (lf 516147) (lf 516147)) (node (lf 614427) (lf 112161863598126) (lf 614427) (lf 614427)) (node (lf 16980549861) (lf 1130533258775068692) (lf 16980549861) (lf 16980549861))) (node (node (lf 10773348927598900822020) (lf 1135014318682636312) (lf 8707800041680603316260) (lf 10773348927598900822020)) (node (lf 106115624304824) (lf 9298059816646293913624) (lf 106115624304824) (lf 106115624304824)) (node (lf 1990885) (lf 7379562420672666271798) (lf 1990885) (lf 1990885)) (node (lf 9445872513900345131228) (lf 1130533261996294212) (lf 9445872513900345131228) (lf 9445872513900345131228)))))) (node (node (node (node (node (lf 155653) (lf 2089087) (lf 1153059506470518852) (lf 155653)) (node (lf 15369412773) (lf 878296495940796446) (lf 8707908128071660404772) (lf 15369412773)) (node (lf 140750441906360) (lf 8855355973274968883224) (lf 140750441906360) (lf 140750441906360)) (node (lf 1892547) (lf 8265006136212335362102) (lf 1892547) (lf 1892547))) (node (node (lf 9740205143286557491204) (lf 3162383) (lf 7305739390291907379208) (lf 9740205143286557491204)) (node (lf 846771849111306380) (lf 864790088998453300) (lf 8560226100085774745656) (lf 846771849111306380)) (node (lf 14027399305) (lf 8265006123018195828766) (lf 14027399305) (lf 14027399305)) (node (lf 1908965) (lf 112163608428616) (lf 1908965) (lf 1908965))) (node (node (lf 114358739894408) (lf 3473729) (lf 7305649321597894688782) (lf 114358739894408)) (node (lf 9002857885867424759956) (lf 1008918477656555596) (lf 9076897092324469669996) (lf 9002857885867424759956)) (node (lf 64327135043605) (lf 109962706092076) (lf 64327135043605) (lf 64327135043605)) (node (lf 1974385) (lf 9298167937122211463254) (lf 1974385) (lf 1974385))) (node (node (lf 31337759301653) (lf 3277173) (lf 1044917583901753366) (lf 31337759301653)) (node (lf 1564861) (lf 9371657641756916432920) (lf 1564861) (lf 1564861)) (node (lf 2056413) (lf 9371864819434403758126) (lf 2056413) (lf 2056413)) (node (lf 139104664461525) (lf 1130494776001740822) (lf 139104664461525) (lf 139104664461525)))) (node (node (node (lf 1597579) (lf 70927023743073) (lf 1130537662458789992) (lf 1597579)) (node (lf 15503646887) (lf 963859941058854942) (lf 8707908129171172032550) (lf 15503646887)) (node (lf 117111747322053) (lf 9371909843336049639448) (lf 117111747322053) (lf 117111747322053)) (node (lf 7852564549) (lf 117659958689846) (lf 7852564549) (lf 7852564549))) (node (node (lf 13490135177) (lf 3178789) (lf 8707754990291166740488) (lf 13490135177)) (node (lf 131403384971407) (lf 12214362166) (lf 9445624786226239815748) (lf 131403384971407)) (node (lf 100344827885064449117683724) (lf 123155906297886) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 68726792478765) (lf 9298239987019668127816) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 10182981059645284720658) (lf 3440973) (lf 8707754993589701623822) (lf 10182981059645284720658)) (node (lf 135802102669491) (lf 16107044931) (lf 135802102669491) (lf 135802102669491)) (node (lf 121510330671253) (lf 138550008840236) (lf 121510330671253) (lf 121510330671253)) (node (lf 70926084153393) (lf 1130511267736879112) (lf 70926084153393) (lf 70926084153393))) (node (node (lf 12416393353) (lf 3473789) (lf 8781587010278994346006) (lf 12416393353)) (node (lf 8389107765) (lf 7379481339386699038744) (lf 8389107765) (lf 8389107765)) (node (lf 15101305037) (lf 9298167915131978907694) (lf 15101305037) (lf 15101305037)) (node (lf 17114783975) (lf 1130531060825522212) (lf 17114783975) (lf 17114783975)))) (node (node (node (lf 9463472261) (lf 141304358772929) (lf 1153059509691744372) (lf 9463472261)) (node (lf 15637880969) (lf 864785690750451747) (lf 1044942872669356080) (lf 15637880969)) (node (lf 1035937878814244998) (lf 9297933719155262193694) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 7986815079) (lf 7896107289032050409536) (lf 7986815079) (lf 7986815079))) (node (node (lf 13758472331) (lf 3359023) (lf 9076861008551869251592) (lf 13758472331)) (node (lf 1466419) (lf 954868679756505152) (lf 9445831951809099235396) (lf 1466419)) (node (lf 8117504253868195217548) (lf 9298239963929923944478) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 139104396091597) (lf 9298122895628379537484) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 30238650343447) (lf 3359067) (lf 8707601874500905631764) (lf 30238650343447)) (node (lf 35737953558553) (lf 1008923970718318659) (lf 35737953558553) (lf 35737953558553)) (node (lf 16577650839) (lf 7527082325669036064814) (lf 16577650839) (lf 16577650839)) (node (lf 1153054011731837160) (lf 1130512367516958732) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 105014031999119) (lf 774702703288090648) (lf 882795691481890852) (lf 105014031999119)) (node (lf 8523358271) (lf 8264952076524132401176) (lf 8523358271) (lf 8523358271)) (node (lf 15101321431) (lf 9371810779537410097204) (lf 15101321431) (lf 15101321431)) (node (lf 2023657) (lf 138001863180336) (lf 2023657) (lf 2023657)))) (node (node (node (lf 2617368583) (lf 3285391) (lf 7674521149379438624776) (lf 2617368583)) (node (lf 15772016811) (lf 1080971124496269356) (lf 1071986461069115440) (lf 15772016811)) (node (lf 13490512069) (lf 8264952079822667284510) (lf 13490512069) (lf 13490512069)) (node (lf 16577781927) (lf 139650862661696) (lf 16577781927) (lf 16577781927))) (node (node (lf 1215988393071165446) (lf 3408183) (lf 8707800028486463782924) (lf 1215988393071165446)) (node (lf 64325255864357) (lf 1144021520621748288) (lf 9445831952908610863174) (lf 64325255864357)) (node (lf 132506252353741) (lf 8264952087519248678956) (lf 132506252353741) (lf 132506252353741)) (node (lf 69826572574767) (lf 131956428636256) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 118207768879239) (lf 3178857) (lf 9076861015148939018260) (lf 118207768879239)) (node (lf 12953526453) (lf 1144052854756982908) (lf 12953526453) (lf 12953526453)) (node (lf 1646745) (lf 105564793733166) (lf 1646745) (lf 1646745)) (node (lf 68727329415221) (lf 1130538755930636302) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 303139) (lf 13087473688) (lf 8560172045895129923620) (lf 303139)) (node (lf 17114325151) (lf 7822284261949826400280) (lf 17114325151) (lf 17114325151)) (node (lf 843877) (lf 139650057355316) (lf 843877) (lf 843877)) (node (lf 2072827) (lf 1062950675384467512) (lf 2072827) (lf 2072827))))) (node (node (node (node (lf 77978150488493595035746308) (lf 115457138711704186097745982) (lf 1130534361642156102) (lf 77978150488493595035746308)) (node (lf 8412526040113556504708) (lf 864780749256523806) (lf 8781713118765142343716) (lf 8412526040113556504708)) (node (lf 680003) (lf 117657945423896) (lf 680003) (lf 680003)) (node (lf 1925283) (lf 109963377180726) (lf 1925283) (lf 1925283))) (node (node (lf 1188989885655097348) (lf 3195157) (lf 9076626821371245559816) (lf 1188989885655097348)) (node (lf 8707709974640019669132) (lf 918833290969448500) (lf 8707908139066776682552) (lf 8707709974640019669132)) (node (lf 5167996939) (lf 7527172388865490616350) (lf 5167996939) (lf 5167996939)) (node (lf 1925227) (lf 9371864833728054919240) (lf 1925227) (lf 1925227))) (node (node (lf 1204243) (lf 3195205) (lf 9002749776382260445198) (lf 1204243)) (node (lf 31339772796967) (lf 1080976068271767619) (lf 31339772796967) (lf 31339772796967)) (node (lf 12544308434414017740820) (lf 8855337969871575646252) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 62129856946225) (lf 9372081014206750490710) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 1677893641) (lf 3211639) (lf 9445561710542689075222) (lf 1677893641)) (node (lf 1564851) (lf 7084324427007554584600) (lf 1564851) (lf 1564851)) (node (lf 1728715) (lf 131953073193006) (lf 1728715) (lf 1728715)) (node (lf 2023543) (lf 1130512368188047382) (lf 2023543) (lf 2023543)))) (node (node (node (lf 1089541) (lf 70926889525313) (lf 1130534364192292972) (lf 1089541)) (node (lf 127005338427527) (lf 1008893184392585246) (lf 9445804913718660546598) (lf 127005338427527)) (node (lf 8412634141899923931268) (lf 9372026936926361485336) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 16443580645) (lf 139650191573046) (lf 16443580645) (lf 16443580645))) (node (node (lf 13624254603) (lf 3309861) (lf 8560226073697495678984) (lf 13624254603)) (node (lf 1071961176664260774) (lf 1008906378532118582) (lf 9002947964452679057476) (lf 1071961176664260774)) (node (lf 114912724082885) (lf 7896161313535881281566) (lf 114912724082885) (lf 114912724082885)) (node (lf 62129722466349) (lf 117661435084876) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 99516071190675) (lf 3244369) (lf 8781713106670514438158) (lf 99516071190675)) (node (lf 135801968418967) (lf 16912449603) (lf 135801968418967) (lf 135801968418967)) (node (lf 65426781003847) (lf 8855392013067104190508) (lf 65426781003847) (lf 65426781003847)) (node (lf 111225898279995991998988336) (lf 1130531058946473992) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 221195) (lf 3383707) (lf 9076861016248450646038) (lf 221195)) (node (lf 1581245) (lf 7895990173451506008088) (lf 1581245) (lf 1581245)) (node (lf 16980353237) (lf 9372080992216517935150) (lf 16980353237) (lf 16980353237)) (node (lf 16577781943) (lf 137999849750566) (lf 16577781943) (lf 16577781943)))) (node (node (node (lf 10000375941) (lf 141304224686305) (lf 7231763262812585050120) (lf 10000375941)) (node (lf 1044936279761125512) (lf 900827139401121836) (lf 936857579513495600) (lf 1044936279761125512)) (node (lf 44535120453701) (lf 95668115193886) (lf 44535120453701) (lf 44535120453701)) (node (lf 7449927719) (lf 112163071557696) (lf 7449927719) (lf 7449927719))) (node (node (lf 11610988677) (lf 3178801) (lf 9445831918823750402056) (lf 11610988677)) (node (lf 12282405043) (lf 963877535526600768) (lf 9002947965552190685254) (lf 12282405043)) (node (lf 8707854109071898083468) (lf 7527055302971760164908) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 139104127590573) (lf 9298239989218691383372) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 47832447049751) (lf 3490139) (lf 1062930883168043028) (lf 47832447049751)) (node (lf 1405158271937331224) (lf 1144031966183538774) (lf 1405158271937331224) (lf 1405158271937331224)) (node (lf 1761493) (lf 9371756733043346669614) (lf 1761493) (lf 1761493)) (node (lf 1153054011597586640) (lf 1130537656284774412) (lf 1153054011597586640) (lf 1153054011597586640))) (node (node (lf 122058542669974) (lf 810737553325326360) (lf 1062939679261065252) (lf 122058542669974)) (node (lf 4228243487) (lf 7084369463003828371480) (lf 4228243487) (lf 4228243487)) (node (lf 14967038111) (lf 8265042163909842763828) (lf 14967038111) (lf 14967038111)) (node (lf 17248985273) (lf 129749620228123) (lf 17248985273) (lf 17248985273)))) (node (node (node (lf 4765048839) (lf 3457285) (lf 738665108900970504) (lf 4765048839)) (node (lf 59926403964965) (lf 864786796906020910) (lf 1153052355081388080) (lf 59926403964965)) (node (lf 128107132035271) (lf 7084369466302363254814) (lf 128107132035271) (lf 128107132035271)) (node (lf 13282160193960349040712) (lf 9298113881832055013440) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 11745222795) (lf 3522871) (lf 9076861010750892507148) (lf 11745222795)) (node (lf 93091568025198314593337380) (lf 1008916278633300040) (lf 9076843033735778336848) (lf 93091568025198314593337380)) (node (lf 16174948553) (lf 7379517379178834346028) (lf 16174948553) (lf 16174948553)) (node (lf 140203907735787) (lf 139654083887216) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 100615985488007) (lf 3309929) (lf 738672805482364950) (lf 100615985488007)) (node (lf 12416622745) (lf 6420178589958019465240) (lf 12416622745) (lf 12416622745)) (node (lf 761931) (lf 9371810776238875213870) (lf 761931) (lf 761931)) (node (lf 13724936101522781798452) (lf 1130494775867523092) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 1400995) (lf 963877532842246168) (lf 8560181053094384680996) (lf 1400995)) (node (lf 8657575999) (lf 9298023787849274884120) (lf 8657575999) (lf 8657575999)) (node (lf 876647) (lf 8855401024664405458996) (lf 876647) (lf 876647)) (node (lf 2072701) (lf 1130538758749208632) (lf 2072701) (lf 2072701))))) (node (node (node (node (lf 1335429) (lf 9445881521099734106302) (lf 1130531063778312272) (lf 1335429)) (node (lf 10846928735012479320070) (lf 918823944785068062) (lf 1153012772662280230) (lf 10846928735012479320070)) (node (lf 1728707) (lf 139648178307096) (lf 1728707) (lf 1728707)) (node (lf 1876069) (lf 8855337975369133785142) (lf 1876069) (lf 1876069))) (node (node (lf 110511187370119) (lf 3293463) (lf 8560172030501967134728) (lf 110511187370119)) (node (lf 61026184060967) (lf 954862087988478004) (lf 9003083065844430651448) (lf 61026184060967)) (node (lf 1053954476615417994) (lf 7822338308443889827870) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 15906726091) (lf 138551887888456) (lf 15906726091) (lf 15906726091))) (node (node (lf 12013707411) (lf 3162439) (lf 891790796242944014) (lf 12013707411)) (node (lf 65424767508519) (lf 1135019269370642508) (lf 65424767508519) (lf 65424767508519)) (node (lf 16443416787) (lf 7896125292435443646508) (lf 16443416787) (lf 16443416787)) (node (lf 70926084202545) (lf 9372081028500401651824) (lf 70926084202545) (lf 70926084202545))) (node (node (lf 84122774184073) (lf 3342711) (lf 8707745990788493377558) (lf 84122774184073)) (node (lf 2056371) (lf 7822194189957278826520) (lf 2056371) (lf 2056371)) (node (lf 1810525) (lf 8265096203806836424750) (lf 1810525) (lf 1810525)) (node (lf 69826975031351) (lf 1130534358420930582) (lf 69826975031351) (lf 69826975031351)))) (node (node (node (lf 4630585349) (lf 141304359002353) (lf 1130538762238869612) (lf 4630585349)) (node (lf 11208532105) (lf 1134996726899245086) (lf 1044936275599491120) (lf 11208532105)) (node (lf 47833655336967) (lf 6715389548831227346974) (lf 47833655336967) (lf 47833655336967)) (node (lf 15906676933) (lf 8265105215404137693238) (lf 15906676933) (lf 15906676933))) (node (node (lf 1155085) (lf 3260711) (lf 9076734907762302648328) (lf 1155085)) (node (lf 35737416622125) (lf 1144021519950659638) (lf 8781695121958818873412) (lf 35737416622125)) (node (lf 130305886871693) (lf 9371900839435329765406) (lf 130305886871693) (lf 130305886871693)) (node (lf 139104396091627) (lf 139651667968076) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 10268876933) (lf 3424597) (lf 6789077440436839301140) (lf 10268876933)) (node (lf 9076653869361651925158) (lf 963886874261880899) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 12618104422856248672278) (lf 9298122878036193493036) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 132507192107217) (lf 1130538755527983112) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 12617678988) (lf 3506559) (lf 747687701318516772) (lf 12617678988)) (node (lf 16980091061) (lf 9371729699350954491928) (lf 16980091061) (lf 16980091061)) (node (lf 2072797) (lf 9371765743541136310324) (lf 2072797) (lf 2072797)) (node (lf 140204310192311) (lf 1130517866820010022) (lf 140204310192311) (lf 140204310192311)))) (node (node (node (lf 13221666949) (lf 17248952513) (lf 7231790284410349322248) (lf 13221666949)) (node (lf 3154485291) (lf 11543273516) (lf 1153030364848504880) (lf 3154485291)) (node (lf 44535120453641) (lf 9297942726354516951070) (lf 44535120453641) (lf 44535120453641)) (node (lf 16040927463) (lf 8855355995265201438784) (lf 16040927463) (lf 16040927463))) (node (node (lf 13758734477) (lf 3309873) (lf 828739301008605196) (lf 13758734477)) (node (lf 16308953267) (lf 1080969474624847936) (lf 8781695123058330501190) (lf 16308953267)) (node (lf 62128917192781) (lf 8855220876281263800364) (lf 62128917192781) (lf 62128917192781)) (node (lf 8855504637150434525356) (lf 123159530176596) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 84023517546408279848181766) (lf 3440993) (lf 8560172037099036901396) (lf 84023517546408279848181766)) (node (lf 101717107974297) (lf 1135030259721961539) (lf 101717107974297) (lf 101717107974297)) (node (lf 14430052505) (lf 100067235512366) (lf 14430052505) (lf 14430052505)) (node (lf 16577896691) (lf 1130494775464869902) (lf 16577896691) (lf 16577896691))) (node (node (lf 6509813785) (lf 864780748853870616) (lf 1153011673150652452) (lf 6509813785)) (node (lf 12953575599) (lf 7896026202248525037592) (lf 12953575599) (lf 12953575599)) (node (lf 8657838161) (lf 8265060178308352278580) (lf 8657838161) (lf 8657838161)) (node (lf 2105577) (lf 138005084799024) (lf 2105577) (lf 2105577)))) (node (node (node (lf 13355786375) (lf 3211529) (lf 882780298319101960) (lf 13355786375)) (node (lf 59926403915789) (lf 13087653934) (lf 8560172056890246201400) (lf 59926403915789)) (node (lf 128106595147913) (lf 8855256897381701435422) (lf 128106595147913) (lf 128106595147913)) (node (lf 1621357445551800392) (lf 9298122889031309770816) (lf 1621357445551800392) (lf 1621357445551800392))) (node (node (lf 96217938911371) (lf 3277113) (lf 6051207674188580175886) (lf 96217938911371)) (node (lf 99517816152213) (lf 1144024264971190339) (lf 9445804936808404729936) (lf 99517816152213)) (node (lf 14430150867) (lf 7527136367765052981292) (lf 14430150867) (lf 14430150867)) (node (lf 140203773485231) (lf 9371909876321398472788) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 7895918115861830975622) (lf 3244397) (lf 7674584207470803320854) (lf 7895918115861830975622)) (node (lf 1515673) (lf 7379409281792660979736) (lf 1515673) (lf 1515673)) (node (lf 778267) (lf 8265042160611307880494) (lf 778267) (lf 778267)) (node (lf 16443662517) (lf 1130512368053829652) (lf 16443662517) (lf 16443662517))) (node (node (lf 10773132750418740527108) (lf 1080971123154092056) (lf 9076689887159191650340) (lf 10773132750418740527108)) (node (lf 8657575993) (lf 7896107267041817853976) (lf 8657575993) (lf 8657575993)) (node (lf 106994141370981130044981282) (lf 9298239976024551850036) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 114852675792889672658288700) (lf 1130512371275055172) (lf 114852675792889672658288700) (lf 114852675792889672658288700))))) (node (node (node (node (lf 1335431) (lf 2105473) (lf 1130538760359821392) (lf 1335431)) (node (lf 12282355879) (lf 13087522846) (lf 8707745999584586399782) (lf 12282355879)) (node (lf 46734412128261) (lf 9371900836136794882072) (lf 46734412128261) (lf 46734412128261)) (node (lf 7047258149) (lf 8265060179407863906358) (lf 7047258149) (lf 7047258149))) (node (node (lf 10268778629) (lf 3178785) (lf 9076680864566774104072) (lf 10268778629)) (node (lf 61026049777679) (lf 1080962877555081268) (lf 8707755023276515573828) (lf 61026049777679)) (node (lf 44535388872717) (lf 9298077834343338311710) (lf 44535388872717) (lf 44535388872717)) (node (lf 9224444023324234301610) (lf 9371900862525073948744) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 945853788350218387) (lf 3342663) (lf 7305793436785970806798) (lf 945853788350218387)) (node (lf 93694038668630720082395158) (lf 14362001475) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 14832803989) (lf 116559775957036) (lf 14832803989) (lf 14832803989)) (node (lf 62129722695729) (lf 1130494775062216712) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 10268893321) (lf 3375485) (lf 8707754997987748134934) (lf 10268893321)) (node (lf 4362575925) (lf 9297933715856727310360) (lf 4362575925) (lf 4362575925)) (node (lf 6241820749) (lf 8855401021365870575662) (lf 6241820749) (lf 6241820749)) (node (lf 13798700558169410289718) (lf 137999715532836) (lf 13798700558169410289718) (lf 13798700558169410289718)))) (node (node (node (lf 2483200005) (lf 17249067233) (lf 1130537662861443182) (lf 2483200005)) (node (lf 15637733513) (lf 783720904101576748) (lf 1107986671322202160) (lf 15637733513)) (node (lf 98531217821732469624815622) (lf 7822194193255813709854) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 15369543845) (lf 9371954895824997842998) (lf 15369543845) (lf 15369543845))) (node (node (lf 1207006482449645572) (lf 3391789) (lf 9076842994153359736840) (lf 1207006482449645572)) (node (lf 1369129474381430828) (lf 12886237248) (lf 8781713136357328388164) (lf 1369129474381430828)) (node (lf 130306155323533) (lf 9371909846634584522782) (lf 130306155323533) (lf 130306155323533)) (node (lf 130307900154029) (lf 9298113888429124780108) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 14295408773) (lf 3359063) (lf 7231862348601457147924) (lf 14295408773)) (node (lf 9076653868811560468630) (lf 1080980471888609364) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 14967038151) (lf 9372026947921477763116) (lf 14967038151) (lf 14967038151)) (node (lf 132507057856721) (lf 1130485979237498892) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 120958896734348) (lf 734173610880778264) (lf 7674593222366639472676) (lf 120958896734348)) (node (lf 1564735) (lf 7527082313574408159256) (lf 1564735) (lf 1564735)) (node (lf 6510338079) (lf 7896071253637961613364) (lf 6510338079) (lf 6510338079)) (node (lf 2023669) (lf 1130537658029604902) (lf 2023669) (lf 2023669)))) (node (node (node (lf 1543577607) (lf 3162371) (lf 8707529810309797806088) (lf 1543577607)) (node (lf 11745468587) (lf 1008900885470511148) (lf 1153035862406725680) (lf 11745468587)) (node (lf 57729259970569) (lf 7527082316872943042590) (lf 57729259970569) (lf 57729259970569)) (node (lf 16577847527) (lf 117660629778496) (lf 16577847527) (lf 16577847527))) (node (node (lf 1171471) (lf 3473717) (lf 8707691942095406694412) (lf 1171471)) (node (lf 31339638579237) (lf 1135012667535679552) (lf 8781713137456840015942) (lf 31339638579237)) (node (lf 1513271053890756684) (lf 7379508371979579588652) (lf 1513271053890756684) (lf 1513271053890756684)) (node (lf 1957999) (lf 123159664394326) (lf 1957999) (lf 1957999))) (node (node (lf 87421443301511) (lf 3539297) (lf 8707754996888236507156) (lf 87421443301511)) (node (lf 12953526455) (lf 1135039060579942512) (lf 12953526455) (lf 12953526455)) (node (lf 14295834777) (lf 9297978763947629002798) (lf 14295834777) (lf 14295834777)) (node (lf 16577880243) (lf 1130517865209397262) (lf 16577880243) (lf 16577880243))) (node (node (lf 158336117096472) (lf 918817891968114712) (lf 8560118002699601379364) (lf 158336117096472)) (node (lf 12819292319) (lf 9371765728147973521432) (lf 12819292319) (lf 12819292319)) (node (lf 15101305041) (lf 117659824472116) (lf 15101305041) (lf 15101305041)) (node (lf 1153056760913526968) (lf 1130512370469748792) (lf 1153056760913526968) (lf 1153056760913526968)))) (node (node (node (lf 11208417415) (lf 3326217) (lf 1062924286098276360) (lf 11208417415)) (node (lf 130303739125925) (lf 1144009971319988270) (lf 7674737348549831868472) (lf 130303739125925)) (node (lf 15638012101) (lf 7527136360068471586846) (lf 15638012101) (lf 15638012101)) (node (lf 16175145191) (lf 9371954901322555981888) (lf 16175145191) (lf 16175145191))) (node (node (lf 14026924173) (lf 3522875) (lf 6125057700878335901710) (lf 14026924173)) (node (lf 134702591025301) (lf 954875282128011340) (lf 9445795942803289505896) (lf 134702591025301)) (node (lf 14430134419) (lf 8265006130714777223212) (lf 14430134419) (lf 14430134419)) (node (lf 1080995317913796782) (lf 9298239993616737894484) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 7896026205551422750854) (lf 3408241) (lf 747680004737122326) (lf 7896026205551422750854)) (node (lf 516139) (lf 7895918115857467949080) (lf 516139) (lf 516139)) (node (lf 104576584825608356753915930) (lf 7822338317239982850094) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 16980549845) (lf 1130534358286712852) (lf 16980549845) (lf 16980549845))) (node (node (lf 12148121765) (lf 1143997876692082712) (lf 8781587017975575740452) (lf 12148121765)) (node (lf 1153027620231151800) (lf 9371846792941266337816) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1876163) (lf 7527136373262611120182) (lf 1876163) (lf 1876163)) (node (lf 9445872513900345131196) (lf 1130534361507938372) (lf 9445872513900345131196) (lf 9445872513900345131196)))))) (node (node (node (node (node (lf 286725) (lf 70927023792239) (lf 1130517868967493702) (lf 286725)) (node (lf 15369281669) (lf 810737553727979550) (lf 9003056033251550101540) (lf 15369281669)) (node (lf 565315) (lf 9298077831044803428376) (lf 565315) (lf 565315)) (node (lf 1892515) (lf 8855301946572114755638) (lf 1892515) (lf 1892515))) (node (node (lf 1188989884648439812) (lf 3244303) (lf 7674674271766769500168) (lf 1188989884648439812)) (node (lf 1062952877763674276) (lf 878307492533633076) (lf 8707800052675719594040) (lf 1062952877763674276)) (node (lf 15638012041) (lf 8855301933377975222302) (lf 15638012041) (lf 15638012041)) (node (lf 16175145161) (lf 8265060189303468556360) (lf 16175145161) (lf 16175145161))) (node (node (lf 13959807116) (lf 3522881) (lf 7674584203072756809742) (lf 13959807116)) (node (lf 9002839869819446395028) (lf 1008918473160097859) (lf 9445831973799331790956) (lf 9002839869819446395028)) (node (lf 12544308438262509879364) (lf 7822320301741961707564) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 62129856946281) (lf 9371954913417183887446) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 1677910025) (lf 3309941) (lf 1062931982679670806) (lf 1677910025)) (node (lf 1548467) (lf 6420241640352802766872) (lf 1548467) (lf 1548467)) (node (lf 1827027) (lf 116559910174766) (lf 1827027) (lf 1827027)) (node (lf 139104664461493) (lf 137998776008726) (lf 139104664461493) (lf 139104664461493)))) (node (node (node (lf 1335443) (lf 70927023743041) (lf 1130538761970434152) (lf 1335443)) (node (lf 15503515783) (lf 963857187447791646) (lf 8781713119864653971494) (lf 15503515783)) (node (lf 112713432342661) (lf 9298167903037351002136) (lf 112713432342661) (lf 112713432342661)) (node (lf 7852564517) (lf 123157516910646) (lf 7852564517) (lf 7852564517))) (node (node (lf 1006739467) (lf 3195173) (lf 8781541966586139164680) (lf 1006739467)) (node (lf 131404458746023) (lf 13087719478) (lf 8560226106682844512324) (lf 131404458746023)) (node (lf 100344827939109294114947084) (lf 131951999451166) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 68727060930661) (lf 9372026963314640552008) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 83418980840614172431630340) (lf 3457357) (lf 9445624756539425865742) (lf 83418980840614172431630340)) (node (lf 105015777091735) (lf 16107724912) (lf 105015777091735) (lf 105015777091735)) (node (lf 134704470204565) (lf 139649520484396) (lf 134704470204565) (lf 134704470204565)) (node (lf 62129454063665) (lf 891787497707888648) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 828746454143238280) (lf 3506557) (lf 9445669796933746163734) (lf 828746454143238280)) (node (lf 8389107757) (lf 7527055291976643887128) (lf 8389107757) (lf 8389107757)) (node (lf 16980386013) (lf 9371954891426951331886) (lf 16980386013) (lf 16980386013)) (node (lf 17114783959) (lf 1130537657895387172) (lf 17114783959) (lf 17114783959)))) (node (node (node (lf 10000343173) (lf 17249050865) (lf 1153059509825962102) (lf 10000343173)) (node (lf 101166211170440) (lf 864785697394393132) (lf 1062957271447273520) (lf 101166211170440)) (node (lf 8486466154191170060422) (lf 9371720695450234617886) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7047274567) (lf 8265042170506912530496) (lf 7047274567) (lf 7047274567))) (node (node (lf 11610988683) (lf 3408175) (lf 9445795890026731372552) (lf 11610988683)) (node (lf 3691421747) (lf 954870336271843392) (lf 8560226107782356140102) (lf 3691421747)) (node (lf 8707800064226900869260) (lf 9372026940224896368670) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 139104396091565) (lf 8855446073854818779212) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 47830836387863) (lf 3391835) (lf 882786895388868628) (lf 47830836387863)) (node (lf 35737953542169) (lf 1080981565829988419) (lf 35737953542169) (lf 35737953542169)) (node (lf 135804116066455) (lf 98967723868206) (lf 135804116066455) (lf 135804116066455)) (node (lf 1085498367919587536) (lf 1130517865075179532) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 122606218043535) (lf 878296495538143256) (lf 891802890870849572) (lf 122606218043535)) (node (lf 4228309039) (lf 8855247886883911794712) (lf 4228309039) (lf 4228309039)) (node (lf 17114603743) (lf 7527172400960118521908) (lf 17114603743) (lf 17114603743)) (node (lf 2023609) (lf 138001997414448) (lf 2023609) (lf 2023609)))) (node (node (node (lf 4764852231) (lf 3293443) (lf 8559964864919107715080) (lf 4764852231)) (node (lf 8633859947400709554314) (lf 1135001675037114412) (lf 1099008059235991600) (lf 8633859947400709554314)) (node (lf 128106595147973) (lf 8855247890182446678046) (lf 128106595147973) (lf 128106595147973)) (node (lf 15503777959) (lf 7896161332227578953792) (lf 15503777959) (lf 15503777959))) (node (node (lf 1215997189164187654) (lf 3424567) (lf 8707908114877520871436) (lf 1215997189164187654)) (node (lf 64325255864341) (lf 918844288233209928) (lf 8707908152260916215888) (lf 64325255864341)) (node (lf 15101206733) (lf 8855247897879028072492) (lf 15101206733) (lf 15101206733)) (node (lf 69826438324271) (lf 138553498501216) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 100615985488019) (lf 3211625) (lf 9445795896623801139220) (lf 100615985488019)) (node (lf 106115288703129) (lf 1144052852273938499) (lf 106115288703129) (lf 106115288703129)) (node (lf 1008923978503880856) (lf 7822284274044454305838) (lf 1008923978503880856) (lf 1008923978503880856)) (node (lf 68727329300533) (lf 1152999578522574862) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 319523) (lf 954852741401444376) (lf 8707745998485074772004) (lf 319523)) (node (lf 9371810785588483047582) (lf 7896071238244798824472) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 942181) (lf 8265096207105371308084) (lf 942181) (lf 942181)) (node (lf 2089211) (lf 1130533261190987832) (lf 2089211) (lf 2089211))))) (node (node (node (node (lf 1106053) (lf 115457101795695841518534718) (lf 1130537660177088582) (lf 1106053)) (node (lf 1368103) (lf 864777994370547742) (lf 9076861023945032040484) (lf 1368103)) (node (lf 1614019) (lf 123155503644696) (lf 1614019) (lf 1614019)) (node (lf 1990819) (lf 7822320307239519846454) (lf 1990819) (lf 1990819))) (node (node (lf 10268778631) (lf 3277077) (lf 9445561702846107680776) (lf 10268778631)) (node (lf 1062952877763625100) (lf 918833285130903604) (lf 8781713129760258621496) (lf 1062952877763625100)) (node (lf 15772262603) (lf 109961766567966) (lf 15772262603) (lf 15772262603)) (node (lf 7449976939) (lf 117661166649416) (lf 7449976939) (lf 7449976939))) (node (node (lf 1543675923) (lf 3227973) (lf 9076536752677232869390) (lf 1543675923)) (node (lf 31339772796951) (lf 1080976073842098252) (lf 31339772796951) (lf 31339772796951)) (node (lf 102762974726246480931749908) (lf 9298059827641410191404) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 70926084202601) (lf 9298240000213807661152) (lf 70926084202601) (lf 70926084202601))) (node (node (lf 3825410069) (lf 3252619) (lf 7305793441184017317910) (lf 3825410069)) (node (lf 1564843) (lf 7379472332187444281368) (lf 1564843) (lf 1564843)) (node (lf 2056403) (lf 138550143057966) (lf 2056403) (lf 2056403)) (node (lf 69826975260759) (lf 1130517865746268182) (lf 69826975260759) (lf 69826975260759)))) (node (node (node (lf 872488965) (lf 70926889394241) (lf 1130537662727225452) (lf 872488965)) (node (lf 127005875298439) (lf 1080950779503992862) (lf 882806686598234160) (lf 127005875298439)) (node (lf 8412670170696942895236) (lf 9372080980121890029592) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 15638241477) (lf 7896161326730020814902) (lf 15638241477) (lf 15638241477))) (node (node (lf 11476787339) (lf 3162407) (lf 8707800026287440527368) (lf 11476787339)) (node (lf 1071952929991475342) (lf 1080971125167358006) (lf 9076734940747651481668) (lf 1071952929991475342)) (node (lf 114912724082829) (lf 8265096195010743402526) (lf 114912724082829) (lf 114912724082829)) (node (lf 68726792233005) (lf 123158993305676) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 117108257235091) (lf 3342673) (lf 9076861011850404134926) (lf 117108257235091)) (node (lf 105015642742935) (lf 16913031292) (lf 105015642742935) (lf 105015642742935)) (node (lf 65426780905495) (lf 9371900847131911159852) (lf 65426780905495) (lf 65426780905495)) (node (lf 111225898279994892218925104) (lf 1130533257969762312) (lf 111225898279994892218925104) (lf 111225898279994892218925104))) (node (node (lf 12684796045) (lf 3408255) (lf 9445795897723312766998) (lf 12684796045)) (node (lf 16980123837) (lf 8264925054926368129048) (lf 16980123837) (lf 16980123837)) (node (lf 1810645) (lf 7379517383576880857140) (lf 1810645) (lf 1810645)) (node (lf 16577650871) (lf 1130504672680280102) (lf 16577650871) (lf 16577650871)))) (node (node (node (lf 11074117765) (lf 141304224686273) (lf 8559928836122088685576) (lf 11074117765)) (node (lf 127555698213000) (lf 918828892922937388) (lf 1044943972181000240) (lf 127555698213000)) (node (lf 57729259987013) (lf 7895990176750040891422) (lf 57729259987013) (lf 57729259987013)) (node (lf 7986798663) (lf 7822338327135587500096) (lf 7986798663) (lf 7986798663))) (node (node (lf 13758472325) (lf 3211569) (lf 738667307924226060) (lf 13758472325)) (node (lf 12148170899) (lf 1008911880586788928) (lf 9076734941847163109446) (lf 12148170899)) (node (lf 1712209) (lf 95669054717996) (lf 1712209) (lf 1712209)) (node (lf 130307497500845) (lf 9372026965513663807564) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 47832446984199) (lf 3318163) (lf 1153002877057630228) (lf 47832446984199)) (node (lf 1405158271937314840) (lf 1080987066810892384) (lf 1405158271937314840) (lf 1405158271937314840)) (node (lf 14430150809) (lf 7084369475098456277038) (lf 14430150809) (lf 14430150809)) (node (lf 7986913395) (lf 1130538755796418572) (lf 7986913395) (lf 7986913395))) (node (node (lf 122058542669966) (lf 878300893584719896) (lf 1071946878650023972) (lf 122058542669966)) (node (lf 8523341871) (lf 7379517368183718068248) (lf 8523341871) (lf 8523341871)) (node (lf 17114587295) (lf 8855337974269622157364) (lf 17114587295) (lf 17114587295)) (node (lf 2007273) (lf 138004547862576) (lf 2007273) (lf 2007273)))) (node (node (node (lf 9597689991) (lf 3482023) (lf 7674584199774221926408) (lf 9597689991)) (node (lf 26941055082509) (lf 900827139535339566) (lf 1153055653616320560) (lf 26941055082509)) (node (lf 114912455614601) (lf 7379517371482252951582) (lf 114912455614601) (lf 114912455614601)) (node (lf 1621357445551800420) (lf 9371900858127027437632) (lf 1621357445551800420) (lf 1621357445551800420))) (node (node (lf 10671480967) (lf 3178809) (lf 9445795892225754628108) (lf 10671480967)) (node (lf 93091568025198314593337364) (lf 1008916280780783688) (lf 8781713142954398154832) (lf 93091568025198314593337364)) (node (lf 16175079633) (lf 100067101294636) (lf 16175079633) (lf 16175079633)) (node (lf 140203907735783) (lf 139654889193596) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 118208171532423) (lf 3342697) (lf 6789140491931134230550) (lf 118208171532423)) (node (lf 12953526425) (lf 6641539518842936737816) (lf 12953526425) (lf 12953526425)) (node (lf 761883) (lf 7527172397661583638574) (lf 761883) (lf 761883)) (node (lf 13724904574675183108148) (lf 137998641790996) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 1466531) (lf 1008895936929988632) (lf 8707755005684329529380) (lf 1466531)) (node (lf 4362575929) (lf 9371810764144247308312) (lf 4362575929) (lf 4362575929)) (node (lf 843843) (lf 8855446060660679245876) (lf 843843) (lf 843843)) (node (lf 70926889558125) (lf 1153059505665212472) (lf 70926889558125) (lf 70926889558125))))) (node (node (node (node (lf 1597573) (lf 9445881521099733975230) (lf 1130533262801600592) (lf 1597573)) (node (lf 10847144912193109418018) (lf 918821190502998046) (lf 8707691956389057855526) (lf 10847144912193109418018)) (node (lf 1613893) (lf 7896161310237346398232) (lf 1613893) (lf 1613893)) (node (lf 7315726437) (lf 9298059833138968330294) (lf 7315726437) (lf 7315726437))) (node (node (lf 10268778629) (lf 3326231) (lf 8707745983091911983112) (lf 10268778629)) (node (lf 61026184060943) (lf 963869282075697204) (lf 9445804923614265196600) (lf 61026184060943)) (node (lf 1679437) (lf 7896125284738862252062) (lf 1679437) (lf 1679437)) (node (lf 15906726059) (lf 139651399532616) (lf 15906726059) (lf 15906726059))) (node (node (lf 14161191059) (lf 3227975) (lf 1044913185855242254) (lf 14161191059)) (node (lf 65424767508503) (lf 1144026463994478659) (lf 65424767508503) (lf 65424767508503)) (node (lf 14295916693) (lf 8265060173910305767468) (lf 14295916693) (lf 14295916693)) (node (lf 62129856716849) (lf 1130481580922486792) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 101715094462613) (lf 3449251) (lf 9445615753738217619478) (lf 101715094462613)) (node (lf 2056363) (lf 7895981166252251250712) (lf 2056363) (lf 2056363)) (node (lf 6510321749) (lf 8855392014166615818286) (lf 6510321749) (lf 6510321749)) (node (lf 65427854778423) (lf 1130538756467507222) (lf 65427854778423) (lf 65427854778423)))) (node (node (node (lf 1409392645) (lf 141304359002337) (lf 1153051255569743899) (lf 1409392645)) (node (lf 15637733541) (lf 1134993975838007326) (lf 1062950674377408560) (lf 15637733541)) (node (lf 12027736550504451858498) (lf 7084324430306089467934) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 15906676901) (lf 8855401025763917086774) (lf 15906676901) (lf 15906676901))) (node (node (lf 42334217674763) (lf 3309863) (lf 9445669789237164769288) (lf 42334217674763)) (node (lf 62125695688749) (lf 900827140743299136) (lf 9003056050843736145988) (lf 62125695688749)) (node (lf 121510062301381) (lf 8265105202209998159902) (lf 121510062301381) (lf 121510062301381)) (node (lf 132507057873101) (lf 7896161338824648720460) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 12147957909) (lf 3473749) (lf 8707538824106122330132) (lf 12147957909)) (node (lf 9076653869361651925142) (lf 1008922875703066708) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 14430134471) (lf 8855446056262632734764) (lf 14430134471) (lf 14430134471)) (node (lf 141303419363561) (lf 1153059502443986952) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 14765162636) (lf 3539327) (lf 6789149506826970382372) (lf 14765162636)) (node (lf 1548461) (lf 6715425574329711493144) (lf 1548461) (lf 1548461)) (node (lf 1826911) (lf 7527136372163099492404) (lf 1826911) (lf 1826911)) (node (lf 9372058511608756486326) (lf 1130531060959739942) (lf 9372058511608756486326) (lf 9372058511608756486326)))) (node (node (node (lf 13221798021) (lf 17248821441) (lf 7305577260705321746440) (lf 13221798021)) (node (lf 3020251147) (lf 954857689941966892) (lf 1044949469739221040) (lf 3020251147)) (node (lf 57729259986953) (lf 9371729702649489375262) (lf 57729259986953) (lf 57729259986953)) (node (lf 16577798375) (lf 9298077853035035983936) (lf 16577798375) (lf 16577798375))) (node (node (lf 11610988677) (lf 3375413) (lf 1044912086343614476) (lf 11610988677)) (node (lf 16308920467) (lf 1080969471201927232) (lf 9003056051943247773766) (lf 16308920467)) (node (lf 62128917192777) (lf 9297942734051098345516) (lf 62128917192777) (lf 62128917192777)) (node (lf 9298240007368015970476) (lf 131955623329876) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 87421443301523) (lf 3473761) (lf 8707745989688981749780) (lf 87421443301523)) (node (lf 12416639157) (lf 1144037461594194016) (lf 12416639157) (lf 12416639157)) (node (lf 1761433) (lf 7822239238048180518958) (lf 1761433) (lf 1761433)) (node (lf 16443662547) (lf 882783600545136654) (lf 16443662547) (lf 16443662547))) (node (node (lf 6510092319) (lf 864774695835664408) (lf 7231952429390097743908) (lf 6510092319)) (node (lf 12953575583) (lf 8264961083723387158552) (lf 12953575583) (lf 12953575583)) (node (lf 12987084341976450695248) (lf 8855355988668131672116) (lf 12987084341976450695248) (lf 12987084341976450695248)) (node (lf 17248886969) (lf 138005219033136) (lf 17248886969) (lf 17248886969)))) (node (node (node (lf 10134610055) (lf 3227913) (lf 891787497708060680) (lf 10134610055)) (node (lf 90673421238059478307651620) (lf 1008901984982138926) (lf 8707746009480191049784) (lf 90673421238059478307651620)) (node (lf 14027399365) (lf 9297978755151535980574) (lf 14027399365) (lf 14027399365)) (node (lf 1621357445551784008) (lf 9371909865326282195008) (lf 1621357445551784008) (lf 1621357445551784008))) (node (node (lf 96217938911367) (lf 3309881) (lf 6124994650483552600078) (lf 96217938911367)) (node (lf 134702322573461) (lf 1144024269602144328) (lf 8781713156148537688168) (lf 134702322573461)) (node (lf 16309199059) (lf 105564659515436) (lf 16309199059) (lf 16309199059)) (node (lf 140203773452463) (lf 8855446078252865290324) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 7896026205551489900690) (lf 3162479) (lf 8560027923010472411158) (lf 7896026205551489900690)) (node (lf 499763) (lf 7526983234382605828120) (lf 499763) (lf 499763)) (node (lf 680011) (lf 8855337970971087274030) (lf 680011) (lf 680011)) (node (lf 139104664576213) (lf 1130517865612050452) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 10773348927599370608674) (lf 1134996726496591896) (lf 9445624768634053771300) (lf 10773348927599370608674)) (node (lf 8657575985) (lf 8265042148516679974936) (lf 8657575985) (lf 8657575985)) (node (lf 1892581) (lf 9372026952319524274228) (lf 1892581) (lf 1892581)) (node (lf 114852675792889672121417788) (lf 1130517868833275972) (lf 114852675792889672121417788) (lf 114852675792889672121417788))))) (node (node (node (node (lf 1597575) (lf 70927023841393) (lf 1153059507275825232) (lf 1597575)) (node (lf 11745419399) (lf 954852741804097566) (lf 7674737338654227218470) (lf 11745419399)) (node (lf 97926681115943860034904130) (lf 8265105198911463276568) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 7852630117) (lf 8855355989767643299894) (lf 7852630117) (lf 7852630117))) (node (node (lf 1253513) (lf 3211553) (lf 9445615746041636225032) (lf 1253513)) (node (lf 91276186993368266130636814) (lf 864791194952532022) (lf 8781541999571487998020) (lf 91276186993368266130636814)) (node (lf 59928551661581) (lf 9371864810638310735902) (lf 59928551661581) (lf 59928551661581)) (node (lf 1941613) (lf 8855446071655795523656) (lf 1941613) (lf 1941613))) (node (node (lf 1220629) (lf 3424585) (lf 8560172033800502018062) (lf 1220629)) (node (lf 93696104730989123407855654) (lf 14362894422) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 16443416773) (lf 117659287601196) (lf 16443416773) (lf 16443416773)) (node (lf 70926084186161) (lf 137997836484616) (lf 70926084186161) (lf 70926084186161))) (node (node (lf 12416393367) (lf 3391869) (lf 9445624760937472376854) (lf 12416393367)) (node (lf 4362575917) (lf 9371720692151699734552) (lf 4362575917) (lf 4362575917)) (node (lf 8389369941) (lf 9298122879135705120814) (lf 8389369941) (lf 8389369941)) (node (lf 17114783987) (lf 1130504672546062372) (lf 17114783987) (lf 17114783987)))) (node (node (node (lf 4630683653) (lf 17249067201) (lf 1130538762373087342) (lf 4630683653)) (node (lf 12416491657) (lf 810742501865848876) (lf 1153022668266995760) (lf 12416491657)) (node (lf 12027736550504384708614) (lf 7895981169550786134046) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 9003074085041038983332) (lf 9372026953419035902006) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 9887797121270128132100) (lf 3440941) (lf 9445777875628221857800) (lf 9887797121270128132100)) (node (lf 1369155862660497452) (lf 12885450816) (lf 9076861041537218084932) (lf 1369155862660497452)) (node (lf 130306960629957) (lf 8855446048566051340318) (lf 130306960629957) (lf 130306960629957)) (node (lf 139104396091621) (lf 9371900864724097204300) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 14295670933) (lf 3408215) (lf 7305649324896429572116) (lf 14295670933)) (node (lf 1515577) (lf 1135023662652096579) (lf 1515577) (lf 1515577)) (node (lf 14967038103) (lf 9372080991117006307372) (lf 14967038103) (lf 14967038103)) (node (lf 141303419347153) (lf 1130494775330652172) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 1302559) (lf 711652308504789016) (lf 8560036937906308562980) (lf 1302559)) (node (lf 4362592311) (lf 98966247473176) (lf 4362592311) (lf 4362592311)) (node (lf 8523604055) (lf 8265006135112823734324) (lf 8523604055) (lf 8523604055)) (node (lf 17249001705) (lf 1130538757541249062) (lf 17249001705) (lf 17249001705)))) (node (node (node (lf 2617319431) (lf 3187075) (lf 6789077433839769534472) (lf 2617319431)) (node (lf 11611234443) (lf 1008900880973979692) (lf 1062977062656868400) (lf 11611234443)) (node (lf 57729796874249) (lf 98966650126366) (lf 57729796874249) (lf 57729796874249)) (node (lf 16040911047) (lf 123158187999296) (lf 16040911047) (lf 16040911047))) (node (node (lf 25840603750411) (lf 3506485) (lf 9445561705045130936332) (lf 25840603750411)) (node (lf 64325255864371) (lf 1135014321366990912) (lf 9076861042636729712710) (lf 64325255864371)) (node (lf 1513271053890756680) (lf 7527082324569524437036) (lf 1513271053890756680) (lf 1513271053890756680)) (node (lf 62129856929839) (lf 131955757547606) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 100615985504407) (lf 3195235) (lf 8560226080294565445652) (lf 100615985504407)) (node (lf 12416639129) (lf 1144046257687216240) (lf 12416639129) (lf 12416639129)) (node (lf 1745049) (lf 9371765740242601426990) (lf 1745049) (lf 1745049)) (node (lf 9224480056519836713138) (lf 1130531059349127182) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 158336117375006) (lf 918841536568459288) (lf 8707691955289546227748) (lf 158336117375006)) (node (lf 17114325175) (lf 7379562404179991855128) (lf 17114325175) (lf 17114325175)) (node (lf 17248821469) (lf 123157382692916) (lf 17248821469) (lf 17248821469)) (node (lf 1024123) (lf 1130517868027969592) (lf 1024123) (lf 1024123)))) (node (node (node (lf 13355901063) (lf 3178765) (lf 1071931485487235080) (lf 13355901063)) (node (lf 130303739125901) (lf 819754099167117364) (lf 8560181064089500958776) (lf 130303739125901)) (node (lf 13490495625) (lf 105563719991326) (lf 13490495625) (lf 13490495625)) (node (lf 1908967) (lf 9298239982621621616704) (lf 1908967) (lf 1908967))) (node (node (lf 14026924169) (lf 3350935) (lf 738668407435853838) (lf 14026924169)) (node (lf 134702322458773) (lf 954875276826345539) (lf 9445804950002544263272) (lf 134702322458773)) (node (lf 16309182611) (lf 8855301941074556616748) (lf 16309182611) (lf 16309182611)) (node (lf 1144046262788374702) (lf 9372026969911710318676) (lf 1144046262788374702) (lf 1144046262788374702))) (node (node (lf 1253401) (lf 3457393) (lf 8781397859094644441110) (lf 1253401)) (node (lf 516123) (lf 8264852997332330070040) (lf 516123) (lf 516123)) (node (lf 1827037) (lf 8265060175009817395246) (lf 1827037) (lf 1827037)) (node (lf 16980549813) (lf 1130537656821645332) (lf 16980549813) (lf 16980549813))) (node (node (lf 11611185285) (lf 1144021517937393688) (lf 9002947946860493013028) (lf 11611185285)) (node (lf 1153027620231151800) (lf 112160387203096) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1876131) (lf 105565330604086) (lf 1876131) (lf 1876131)) (node (lf 9445872513900345000124) (lf 1130537660042870852) (lf 9445872513900345000124) (lf 9445872513900345000124)))))))
set_option maxRecDepth 524288 in
private def p38850 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x51fe33993df12c951f614a8218a7db104423493eca8f702049c054798c72147c9f75325881e4c92a38c6450e9e1e74295852f23d610440408667088e112c232947108e6478c4b6906f129e017401a887b28ef061c04454758636517aa39c8ff12de19baa38c44b08ca19cc30d91e2a8df193c297843ca8db5164030896d011251ae4a7887a8677198c03a844686730ce41c6833aa7a707949e9545f83ce517aa34c2910dfd519e0f3831504364ffc33a40e383ce0a4c10c80e328cb22cc443c98f110d518e2a18446a8c3004c0078172a8bf1924034821a88831044220489392f2224a184c07b08890c1e1848387060d33a61d0839d073e33a20bdc5850afe0f7c40b417782f6006c0bb46db8f524ed2064c02101924cb236bc6db0bf21b5aa2ec38b070a20dc40c545b934a23064c088c0a8b3191c339545784aa0a8aa2ac63d0419146628c8592a8a70e14194c5c9039d0c961948325073151461ee83e10461513e5b98b6f06822dc2a26c3db0665512e0898174a8931024a24531f85461f8498f53a7a74e0d3aa1ec8ff12dd22f6a1e88bca89310ec33b54478ce651164b28999122a505a90fc6470c92487a0fcc1e5007209d40fc544382260502a20c8550e99496e92c925b0e0e495aa1fc2c727d30e0c9f4899ca87b26844d7533fa67e164aa16c133285950ee0f594398cca08c2a1bc371080550d61c4838f080150ce4db88fd8706242447e5431864250be4d888e7932e239aa16c5af037110ee4b293df087550ae1b883fa89ef13dc3af54299336260aa13c8110df150960f6825f0055508e03093f8a8430c5410d541f87aa0feaa0ec2910df9506e00e8612a833194ca0bc40908755056207842d00221252a09c40900da10f24c2c8ab12f22612a08c1eb0cc2184aa07c21b281b1c04439540b823614ec28054098a264fbaa03c087114f229ca02c99b10e9500e4c788d0a80319c410c93ff8e0225929fec99911994fee9ef892aa7f3102421d808727ef24544cc8872a7eb117c2298f289eff3fac1718f7ea7e7141c9f8c9a3126b265c49a53198fbe4c629f7c40f08fe4fb6025842ea7d7184c3f4875b0b254fa64d688f8a7cf0f041fc53e587421fca9f1c59b0fe110862038420a7c3102421b53df933224529eec1e503f11fce3ef87f2a26b06340c3819322691fc63ef87f0a7b71f7c1d287f28eaf1fa43ab53d9880e186c22c8420a7af220c45453d58dfa09741cc47578eae164a9e9c2e30c3a00f40fd53d1869622bc4cc88eea79f173c1f28818a64f0f7499344258b56109426247858fce172c3da88168eef1e143bb8612a78f0e9c35787f68adb171c9e344ab84ba0ac2252c4a50ada12aa9e6c5970bad4f2e3f285ad0efa200a9e4c5a10d524c629e3c7e7108a0f6440c53c5a78a39f473c881f1cf54f169e28f1110463c3a9e2c827105a3c4a400c5b1100110163f287ff10021d543198612880710141c2840290c701542154861801a218c43053c38d321252224c07f08914f063f3879f102e161c3af53bfa6262542224c4110a8e198c22453bd87c6206a9ddc62f08514ee638986430ce94ede30e81f8a72b10449ca53b587be2052432c6430e1e19d242fc8ef11ea217c432898b12d61e742f38672a71f002c000938ea7670b541cc53b1859a0cd29d7c05502814eb69ce88f0a75726644b253a9822605e240dc7e710354e9e4b593a592f223d29cdc41127354e8e20781e900ae00aa4c3c467272d12fe31a84bf086122364cd888c92ef26644bb486990d2261a9d0d39d12cd4e7e31e805708594e764cd88a6a737150c2358442a73311b49cbc65927154e562a1846b088d4e4e08a8398a723044c02982ff02814e3e30d867326b6108a9c6c41108854e2e2088444a70310449c0538983fe00aa9c3c6370da94e1634986f8a7071f9c11886610cca206a9c0c66708894dfe0f58230a6fb044c0b9537b876e4c2a9bcc13d026600aa985c5af26154dde2088448a6eb10443338448a6e707ac3338230a6e30eb42004883931e220a9b7c3af0801223e4bc888e92eb263c4ba48e18b4a1312438c87111c14db63f28800a6d7266c486536992a224f64d6893ca6cf268445e5365933e254a4a1c93d135a26724a0c95b128521ae4358940a6c7250c4ad88eaa6c316cc9afc3ad037522b6488894f11594c3e2d9930ea6b316d49ac48158fce20529aec00b0002186c210867326b724344cd8966a6b30eec0dd53578d261b4a4bdc97b0e594d5646d8997134526ae12e82ac92ff17dc2fc86f892f726ac4d6897a90df21bc4bf5353a62626729a8c3ab07f54d3e1b783faa69b0d9c988534b81b206ea9a4c1ed03de0e629a3c25d05154ca61df9328a68b4cc41fc534383fa0ec4142534187420e7c687533f8236073299ec90311b3268446c533b882610542c9533989e614d298bd3170e5d4cde3558278a66b0b34999c25d07620e62998c99f12054cbe1d9813703714cb60dd81b707660502995c2a307020c82994c2c706414c9e0af81cca64b18e42175323914a1c064cc88ae8dff1bfc3008700a64326dc1fc890790e2241a98fc80d136623264c088c8918b26b4462531d822600aa98dc20304994c6639687f7262f25f44cfc9a1133d22664d68898a62b26d444dc95b11354c4e4d689aa86cb0d94988c3a907f54c3e06d930d876e06ea985c1390371) (ReplayFast.packedGroup 6 0x2543ed91f892c722e42fa88ff12c55256225938aa8c701fca3149738a2e164a47bc41100fe151c22344458cb2077e2088444812b077c8fc8659012a112c20888f7088b01d422248f791ee46f48ed81df23f241bc4b9807f22ea0c4c0c594952402017ca1088af133223bc1a687d5296952563e291f8a7a3112c222497383be0254225939723f123de8fc81df0cb2104404a844b11ed246620888f78102111246ac3f3069922764a788f683bf47e446a81df113a41bc03991bd00e245d418991eb0ca6016420491f90f8a1f3c90091ff0a5e1d3c3ce899112f2246421f489d83be0164007801f23d6025422591f908a2478c3ed87c50f9e18bc47c842f23b648048ff9141060e157c2a6819105ce22745e191bd0a5e01f48ba489d83220b9c9e84791933625ca0efd1f90fb6476c8f591f90faa1f3c3c8906f239247e43e791ff0faa480c3e2920103be536c8de41df87e61d3c327806d062a508445888b9115e266c47f89991306265444e88ef0f361e741a4834d0a5614bc16d82e702fe45d48a08113008e5254a258141037e140c3b5882103bd536e11e91f8a9b31894282876e8f2347fc90191db012a47e403084510f22478c47c914105ce53648e453d1862a4f44a1054d983220fcc1a788f512f221e4041488581ce266444254c3a986071c2c953fda7fa0afaa61c65303ce524c10c830b052205cc01080f8a95b079ca6154ab915e266447794a691f318bc47c498991721dbc47f89888bd701b42f54841908252662e385e2a81b0fc416048f98a4252620cfc9ad11f20e0a04ad1f9033e02543ed807f00ea02048de906f23b6016403d910722ea062c18991c916eb079c149808b281a0852488cb7512222e92a4ac6150c4a17a62f493ef23c502568fc819f0fb602526e5c1e7292924461f081c8812b47ac488807100e602548de91db22ea0c4c24387c5295502560389175012a372a488d1eb20de244403e94ac9223476c204805922ea1f143e7920123fe193c297831728de1d3c4884439881210e2a6bc6090df952961899492833f067c83791f9294a11d6208865908ea1112a6ac79d132622e2a69c7af067152ae19c8189179d52960cf906f23f209148f591db0faa1f143e79203240247fc327874f0d1219fc11e91bd239201b418a9421117222bc47f8999132a2334a52879b23fa2014a5586ff23f60a443464bbba282476c8ff830705ce2eea6e5d1db0f8a1f3c2ab81a1240247fc18391410a5e0b9c6e554d1881e10baa67c18f228117aea499421061617ac90054cda82e039c4438916a99716bc0db54c98bf21bf2a63d1db23920fc45ef94c5875a0feaa61c21905824ff69fe88aea9830f541fd94bf87120aaa448c999112152ee189821a8c3f103c028861e9223246c488879c8bd3148429185e923c552963ea87c50f9e480c90091ff100e1d3c3cd542183ce5082a31c659082211c4a31549d88120c6ca379493290f521c48d461f898210b22f5c54502f1179e3259416833f47e40cf85eb0bca1f1490085e7237a187c46ac7db23b5187e02f8315043622bc4cc88730f22021a2f3d4a50cb6179ca4e91ea8bd318948ff45e780c2196c0f587c52402187c8fd86150bd2179c2f28fa30f221f543e78087240647fc43e887b0c4a52ac47f894f23c624744ca88d5081e10f4a37879b0a5645d418582310d120a448e483f305821c548fe8693054e1be4309881727820b5ca5d54bd8f3e184a30fc61f0f9e47faa5dc5cf02f9264e47f899492bf266c4af85f49223253c4c9486990d22442a5cc999131552de4c1876ca93f061c8ba419fa3f2527c0cf54b587ea480aa59c1e700be50863289420811b1a4c36a408b8116000404654b1880e00d4211419fa3f247ac0cf94ada95a46f2a57c6930df952b603087910f8a1f6c043920123b621ec18a894f116e524aa4bc1972751067e0cf91f9294a196c0f591eb00c210243158fa30f221f543e287cf010e480c90091ff10ea21f443d864f0e9e266c47f894f130624744ca88d528de10f48ba852b29561e6c18582310d120a448e483f3057a0b04134871523fa1a4c15386f90da6205c3f685cf0eda05f41739496a957201440391fd0e624e12a54c0b50215529e1f8834ca933103ca4c419fa3f2527c0cf54a58476476aa51c26507315016a02890ca943079c328831b0435527e32c949d882211c4222419fa3f647e40cf91eaa9330154a4c549383ce194c10d419f80c21e44043887b129e235443e88ff123a21d44cd89830812067c8de87c5240251bc8ba823b23b61f543e7920323fe1d3c3f7876b0eda140c16d82e72282044c0cc91c902820fcc38f804d29260b0aa4dc5030a42108c8f1468d8e3e0fcc160419f80c21e44043887b129e22dc43e88ff123a10240f386530f8a4804a37821b22ea0c2c18a868d033e476a3c8c02d006a00c4a4d468da402194c0f384091f4621d443e887b133623fc4a7895f123a22dc21e821b043214ac3c8829102ee17d4346868f23fa195437e87030e6e0f942e78816a93745048f18521081e18bca4cc47d085d503e0f3818b0626503c045549782264502a4ac2930431524e13990d2a9230f94a47c5cf03995236297874f0f39522e4b68672a8e751cc45c5489801e007c31c851f085d521e4a788b6a90b185c33954838cba1edca40c6090e0514fe29f853b0b25)) (q (ReplayFast.packedGroup 6 0x53bc04a864700e23e8c1858331065e05ac0b8821d2402531c07c885f031e02c41a491410a7e0b6c28e8140886b110c8f5815310f601b48de81eb112a01c404a844f23c625bc207852108564fbc31a906e838b21ec22191eb02a601b48de823923b653bc0339107112a01c4051843502f205dc08981c52282063c4b794c6886b110c8f5815310f60264051806d237a472411c91db112a53bc1f8800108120254185832f131610d4a639459031e259c4b59141133625e4089890d11ea526c8ff443590f62254a77844323d6054c03691bd0472476c0f5809500e2113c21a896f23c617a4606496fa28253bc22191db031e260a21bc647081251fc21b48b982ae00aa44bd06f0855110e44b841110f62254038854308852276075802a912f11cc43d421b8c92079c9ff821a912b21ec45c807322ea225403591eb0cce4e2c43d9175112a01ac23991ea912b21ec45c807302a6225c3339494851f07041f88155069a227444a428985120e2414748b9a2ea46f443d806902a6025432485eb24020c6c8e4945f117223fc4b7887b13160254337871323f647f244bc89722e947ee23990d380ea234632f938a915f01d49c0489790f6054c2f592011316025444b864527fe51d244bc87b02a611cc03a9381237917ae23984b18822150419d443b8d261b42217c647112e4eaca2c4153a39217ac3e392010fb2480c43d809523d64cd422791e30096103c225898b0876079c0a9817f0c8e3e8c392866f12ca25a44cc898f115e2344a3a821922ea0a4c038910701f6434c1fb82c304e647ec31a9409085e10b428d84b12985187e31a861ea66b262c04a94f323d526361ed93348bd7054c8f5809523b617ac225844f23c6533c43d804b081e476c290842f085617fc31a93bd274d17ae21d91db02a647ac2f594ce8877054c04a91eb10f646f40f580730876112c22791e30472476ca6785e990f6012c2078521085e10ac31a906f274d10ee4c69141012a47ac32384090bd210eaa1cc7330df14e9e0c49174a3ff0d244c9c2db028126368de93a702a6063c8ed498b90f6025430c861b23fe51e48f1491591fe22e244bc1e7081222bc48a821b087a0c2c25fc52b02f1054e25f91eb10f606844c9844b012a113c8f1840f0a42218c9f785ff0c6a4ef48ba91fb0bee51e48ff85e90c8e262c8de889723b61f643e3920324021fbc297831b0e9e054c3ce810d131a4ebc4cd82db296d225e04a86471326112c22791e3081e1484431887b28f247fc9f785ff0bee18d44c591bd03424ef48ba91fb0bd2011c18994bb117222bc47f899912de23bc337834b0e320b6c90181410f82043444b9200a77b011c038906e931747ec2f4887b008e0254039823923b6472438e866f12ca25a44b58999131e25e44c588d111ea41bc8ba93bd052208c41859471069a48041f994e0a77b025438e940ca0df044c01580d30b6612442644993932646f42f594f923b517ae2f4887b03420254323867312ca266445794bb22ea01c408985ea932721ec11c91c923b6264c8ba887b00e607ac2f480950c8e1024339896512d225ac4cc898f12f2245446888f528de480433287c120de480c1f9834d061650e414882c0932721ec03991c90bd2025432389930ce517a643d80950c2a186c2f44993812a044c43d81a10c8e10244b2896b133225e448a88f5087a14ac0bc830b294d054e3a7852f0636054a25fc09523d653ec22791e313264ef48de864710f6472404a947923fe1864025840f034a079c33587d906e2480c392866f12ca266445782190526441c07d83f717d61d34a6584bf036d50060f382950e265002a7dc99329f321ec8e481a501461f641b8920307ee2f7a9dec993274f08e443d4bbb8b964ef24c9d1db228202548f5864710f62eec22791e328f247fc1738983033a45d40878897240202548ed91eb0c8e21ec04a947923fe18649d391c8912f1d3c18b852f02a7054c3ce8993112d260e8a091db10f602548f5844f23c651e48ff82e7060e02548ed887b23d6113c8f1947923fe186432391c9130648049d3c7c124061c941f993a70cdd260e43d809523d6113c8f191c923b651e48ff86190cd61e343a787dd07e22ee41a7885511e22f1c4cd871d130647ec3b786350a064fbaa7bd42127ff4ffc33954f58c3653ce3239446887710ec3394bbba9de2eeaa78c1eb28a207225ddc87b0146476c8e483f117762f7c3e58402a9df027c43d40c98b660322499c9a112654dd603f9374a9db1d5c2c9811b0a01149604093748a33149428c487b90f64722211c407084553ae0f3821aa977079c32494baa9d3191ca0b54e78326022aa72c07d03d60cc4a1c54e38e4a19d2a3ec1e728f953863e09202a93f19246e55427815a164a9e8c61928b141be04a87050e3a1c9438991fb240647f4349942690f741bc04a866b049609443ec87c70fa60d841ba9203240247fc39286450c3219bc4b2896d1332253c48a887b29c247ac20880810cce4f440408667012a4804322861924061c94337896d129e21ec04594e30a86527aa71c41112ce266c48680950c32111c23291e3080e00d421185052282537402e93a922e9538604a86450812115c030843d28de14ac8ba807d02f2044c8a094df8062063404454dd806a536e4b6894f10f6021aa5ad35b28b150f643e943d0ce147e638e8670812b) (q (ReplayFast.packedGroup 6 0x245c9ef892d12ca136c338940b092e185421691d684634e34124920b23fa08c42e9837123c547f68e591b50c8e25bc9ef896523fa19d2905d1ed220a46ec8e391fb0c9201941498231277a075ca5651c980e24e3444b8095033a500411c938d012a041c8f2938d27924ffc8e4845300ce46fc3298293277a52b40df81d307ee075c0bb944b1752482c60783270556177c1c481b8a39347b48dd93cf28a219240328293092e22cc9de94ad125a24ae0eb84dc846308c4884910521fa1c9c9e1896e8463472426f892b0e024f7c11891ed12de46fa118d451237608c4a74545180ca527aa0cc649043147268fd8727237e194c9de91c92775502e30d8670a813197c2235401a3ba114c8ec53ffa212114c88253cfa3da46ec22c864900ca0a4c8f08219085a1c0430a91eb92ca19ba8f2d3c923f61c9c8f5844d0c3e47929e4d1c708a6472a9e3d10908b2440a9e1d3fb09bd4ef603282930432519407453bb92de521c83753b7a8ca08529d3c49d27b14e56229844d23c9481e0339328a407480c4b751ff8c3219da8f9c635085947c6323872723fd47ae39387212409450e34287c50f9e1d7c30948a3821a218244bc071012a228c11e8897013e041c8f593a7067e2fc40c7913b22860fc43938e41228a3a4a8f5c33f1d2247ac26a80d31d0947ae8f18e93227f2154201513d818200aa44bc8a3047a07ac0388095033a041c89f8453089a479420794790c3e44f42908896a27b481c19f913d228544fe038938d033a0cfc8e391ed07e211648f0947923e647c49d3913f060e063c17391eb228a2ee28f8d1f3067e159c290913f227b0c1c0c793aa91470cfc03882491146027c89e91f1274e4e540c78bf0a72b08c489d90f3265244e28f8c33f0faa100c8f1cbf11c820764748513da71a0cfc04a91c707e2234c9ca93a7227e063c9cd8bde91470cfc124809500e2027c08388a323e24e9c89e514590b2100a89ec231067e478c89e90f3031e4eea89ec44d067e4edc9dd818f227244f432982930c3e52b43909144a7774e6c5f153b7867e44ec8e2818f28f20c1c8e893ab85ce2efa8f8d1f1067e1f5420191e31cbd47c619f84d70faa1a2420191e31cc1228e19f8249271a471c8dd910507e20a4c03288d3272a4e9c89f818f23e21c1445153a78226512c0bc939f87ba0ca29cdc857080547c68e38c1117c61c5c3908403108a47c48f7865527094e568e387d50d12100c8fb87291cf1234e2ea87d523ed228e16088cd11a61c044518215239207829c1cbf11c8207641a38e911b924dce2d483b303754d2e2d481b6a66f171c41e85a50bc54cd6073946504314ca64b786530526480e48e89150431480639094aca3ff505c9ef89650ce947f687f91cb00ce1c6c3239417239a4f7c30f8965238a186ca2c51fba38e1c9c8f651f9a38e47b48fa83f108b219141a691e1274a187c4b591ef0c2e19ba8f5c33f238e47b489f872708b24784a3c830723e60b9c5e351e387ea0fc48edc7d523a947260df830b02ed46f63338446a2eb196422340df81be2182147c063051d26b699d94ec81c7019407149a18c92519a4cdc45728d926663ef93c8932f1924a0049918c2e47e24c7c64929c5260632494f692f307ac9c14971874e4cda0e2c40f0389258602d949e92b7017c6e5495980da52724a7c40928dd253603694a4929707949db49498fbe4f1a4a3c5b326951fe63ef87f883ef07940fb41f583ca07d20fdc1e503f5107e203841e92130d0499441c38352070a10ac1e7042910f6204843c8433079c10c421783ce085a404c7e11011203e3f0880e90171f8440547f58fbe1fd221fc409087d1fde3ef87f6901b1f8440648ed921223b2436c95b10d924e64ad89589253256c49c48ff92b624a2444c8ff111121f647f887c90cf253c433491b929e246a021c9810085249e4c08926923f265c48f48db932e236a42ec9a110b90e0e4d083828223268408849239342248a348c9ad0d21222e4d6888a91c726b4471494592f22642451c979114524b64c7892c9143263c450488193362202006c99900191a464b886908beb25842fa457d929215f247dc94b0af9222e4a2857c90db25342be485d928e15f21c1c8fb070504464458110808721b4021400d90ba0032433c8670019450630486d2a20f197c22045e780ce179a837c06d29250cee208833a861310441844fa383d651424c5c1e928a913de3f484f683f3188c0fc4983882a502a4b7c06d283124362e3945c91ef104c9e148018fca2002431c40f10c523d61ea9350912b01fc9cd487b881e4eea42fc07f27291d7e3f4875e84cf07b413348138fce204a40bc7e7102d20663f38818892b104c24a420d83d20832215c40f085510c620784308d3b1fac34e47ff8fca1ffa3fec7e50ff91fee3f287fa888f104422342d983de0b62280c4150a01200e3f28802885b103c2164429881e10a23c2c66311ed17a61ef878488871f9c9e7443581024dca197c40f273d08c6033806d21f9071625d842c82a70e4c1c78334812b07142a9887b088647ac0a9806d237a08e4a7781eb00ce441c44a8071013203ec21a8095065e044c9be80eb01e600ac3028230865f21ec22191eb02a601b48de823923b653bc8a0818f298e0e140da409590f6110c8f5815300da46f411c8099086a47248ed8067220e0fc40e2852b112a) (ReplayFast.packedGroup 6 0x22be45792bf28f24c1430c8001245201b432492690ce6086c4b2896906261c0445091ad28a208640ce8071085e44bc1488021022603e48b281bf07e2063c0ed48af800248a403686490c36113ca234001847a4bec000844b08e6121423f92df25e24afc8dc90ed29ea019c07d912e800308f497d91dd046a483c00082e505c64c148b29479008e068429192bf0282044c8d688af089e01aca7a5201926a15f2000c23d25f608d4907861d00e648040009164a40308d49079269047a4bec30e91dd00e64f4c455939d274a259c9c093c928024bc4393866f0c8e4802a00d20f24d20404876828904de063c5c453c98c8219843378713260147769e491dd27ff1f3c97d51dda79251e495f82db23ba08d49075381a4d205fc1f8834ea3bb186c03993bd23ba4e029e4c2db00e60cfc9828235241e0c1c313823d25f64774000c00127034e0496f400180e6483c934823d25f647740d08047206a4ef495f852127de10ac2fb800108a64bc408080ff09ce12b425b90ed051244bc2b3853f04de46b4a78818903822daa000c64728b2259c4b2939d27be00029dec041089e4ef40fd51dd889611cc23f92df257e516402091dd12cd4f1e0ad811ca787090c907466da73a19b29ded39d12ce51629ddc96d0ced4ede12292faa7574e941a7400183f60004a0b53a78a06050299ac06505261924a5653298e2647c2457c8af25bd482625d92f0a4074bc495f862f038948069c592dea3fb1c9c97851f987560fec8fac38f051547c64689300888b111496f51e591f24afa8f1c1fb007243b28eed39d03f511d603a8474911f223c45551d98a4605028ebc137076647262d981b8a383010421181fb0a06264a266c44b08ca11ac95f92f10e22502a263c4c70b0613328dfc65300da0a5490151bb8d921d1a8dcc61b296a31ea4b9c2a9113b19849bf489782262274a25451d912e31ea0c2c51d12e50546087818502a109fe1ad83fa815709fc34b80aaa36f044c9d751798e4e1c448e75177859a0c028b9c2650c2545c69ad86768cdb259c3364c6f98de505a8b7c527086145ae30086d081d31a6c055c0ab04cd018e03180e889331264445513987ae1002074c1c101d1443e24d93d889b325bc9fd84d8a21b0f7c1cc510b8b4e1fea884c6350da144161c481baa20301a4a5d50fd8cbe4dda87ac36102ed43ce9ef896e808b028c022492b87ca13762e781ce8463186c33940e78b4a130a022c231013e039c022892a846308c411e84dc98df4fec26d44dd812a011404f80e7046213746374c918c3219ca63dc03b274d31be03991bd22e6019c8bb492f8e4e19da118c0450462039c04f892b89ba43d2488c625084508c604f804501ce08c4122891123e224ac12291b703122fc2495c0672652519c8e14911848a47f48dd91c723b20a4c8b981c10312244226ecbf11d1e05240a38e0d28da323a118c23121fa092402280e72416441487a89590f8e443a19dc52129a10a3e3e391d28463482c073809f008a0254a388063020e07048ee8bf1046207249ca83d723c508c61248c9102924eec63791bf236a0d64323872718f6505c0ec93c281cf0254073823121fa01cc8de823d27fd08c602280e721ea025411887db01ce025404f804521ea08c48fe892b11f243cca3c910d22020c1c26e4231a7fe44249e38075067650243249479221e442c886831b0e221864a39945e81cf039c11e80e700e6027c0228239012a46f49e4940123ae08c408381c123ca187c49784530382062414792090cca1f04a78874d17010a3e0c483170a5e0a3a497c0950462187c8f293c907e2475c0c4892f0cca53c45c0944116e524be8f2818923ea47e2469c04b112718bc21644dd830a4eaa073c095008a482c4978245013e041c46980e7237646dc2268189237251e447c91c1060e4eac89c40e7925e0914905804509ba47648e191c901cd137604a8045241624bc122810711a602641898063038213744498293238e11348e24893a76e03a226ec1c103120c4c031862f11f2187c216849709ba194c4a693bd116a44ec449810f02a1234e8b9916f22e245ac8b680670ca6187c14983f1240245e226ec063238e234c8f781c105261c8426e51ed8b12178a497d20b012a24bc02291d7279247b40e093bca3db192432991ec925f46ec22991be91130a4c99a44dd81d21374444892ea8ff0eb40dc546f87ae07228f8c06728de45aa8bbd17723e245b2a38d16b00ca45cca37d32922d951b61ee81c8a8cf0c4c9dd5465859e0472a2ec7d5080547d618b91f4a8ab0b4c08e53cf8b6606da8b8d173089a45c2487c92d121d19de33b85e50ce94e562e481caa64b149c992520b80ea4e328fec07522e947ee2af94d083a3173c0e851e1892202ca8ebd17708a645ca8e4c1c122dd440e24e842092574414226910281cf194c9de4045925601c4073801302f205d41ee8045008e073c2bf81b69257025c0734897a6b6502a118d39523da11648f040e780e2025444b938d046208f412291c3236e44048ec865300ca0a4c10c9329277a22cc2268887125a475c073862f014e10b486884970982477c390892b295908c604a8897239208c408344b3815a12cc47b51dda3da44148dd91c723f61924a28870112ca19c4a05861723c2187c8f7423180e24e3404f8231047244048ee91d92386019c3938647282e)))) (q (q (ReplayFast.packedGroup 6 0x117c22b845d25e24b7c95f80510976480c197842b0c2a17dc31c920f0a06148442f9305006645948d682e90306043c09381fa930f0b0497d9103241e18749808643130e478c9fbd46b2915261e4c392df0002431402e805f235a48a49bac54326e9478e8f193d38002021c86253b7800206348625103a206459498082c125f600048629269031a022ca35896d2771440e02781e923c6261c96f841126020b0497d8643000243149db912f015201ec0158113235a0174043946b12da03f49788711281619c495f861922064c129dbc04f23c649a400090c500b64c0416092fb0c861c4c14b808710ee51aca01896d057e502c3388269257e18644c582ff26094c9614e9418a3c7261c96f8001218a00d495f8033241e18f490191e325e1480e23181c4a3c70b0497d802d00024314019920f006a4afc018916522064c1430c898725be4c0432187110ce225a449684db092e119419751038c7a149e29382ff086203541064987a6020b0497d86430002431403094172846245c0168033006a00c4496920f257e45944c3863d25e21c443e884db0c32125c8b7930498db14844314987800243140198035241e4afc47dc63d08ee07123e8c6430e22512223cc62f08f20712160d2692602000486282c125be018447d88b308a243b495f802f11f245944bb887510e64e74380864d245208dc907826f281207d431382e30fa125de47c916500024314876802f031a020a47dd30105824b7c93488fb237e48a247dd30105824b7c3258001218a08dc90780332845222602a9324838b01440e245ed806a508a233c4a7124e23ea160c001218a0b0402e91f085834c049348001218a0b048b280312406020c43987010c9a48a443a939d0bda119c95f87d700024314018862903f6500417487d088cf01ec4c342c18bda11b4978807b0002431423382c1006a261c95f44678002431422d91e4858349a498085ed08da4bc403d841100024314043887510e621dc9b587012806193491481eb08ce43b4054804d058200ac08991ac88cf4e5c23392bf22061f5e11b920e8583050c98092690c9a48a40f585ed00f6196420880a9009a0b049bf802b05a608ec19b8fa301f11bae29593768c9b1934a3e42c1a4d24c042f6846d25e21c5c14882c107e20fdc94887d7261117b693493010002431489785ed2522222438086eb047648a2444c5ed252225dc00090c524d2016c980887310fe021c04191e321da029c636916524064b7c325823b111248a2636d1e321da112c00090c5276e4afc2288c6d25bd4ede4bb862f00aa0904216920f092e09bc05f51e391664b7c00090c518db518c6364977800243140198241241d17b600090c50bda221601a8031257e1b8647c91648bdb22148768001218a49a4980829700b64f2443a8873273a1c049ef89770dd648a48f192df0dc217b438a82372612483c3e486e92609478e45985e68dd719344ad46e985ca4eda370d26926020a5c00090c500b64f2443988772806503423887010dc2372c8f192288bdb1ba42f686ea910b0004862926926020a5c02d802f014e22149e4c001218a021c041818b032246b48b2946311f24b7c22892bea78700049fc90c488db196423653b78c4e07ea881c62922051f4698287d125214eb60179422a7570b3419b488fa75a0d2a093c88f024d22ce00090c51166114402892be88db11b41845203800243140c191f1a8c646b2442c88510e5478e040939698db061c8d648b380024314225845508a2480a031d3f70109000663691e325be00049488473048a4bec9348239245203ec89794511166221c14980632791478e0009291276e31b4000929124d208e408080fb24524bc48978453240d31b60518001252208e4914926918da46b4034824525f6192411f920f21da00e4137894b114a1c046e5912f00de086414a9301273a259c8f888d125be477407f92f0a3bb1c9c229867098db43b4000929124d208fc1228239241e4bec914861d04de1924a0488a511524e74380940312ce514489780ff25e21c9c33882bf0896114c14a92df2602150c88348af912a4b7a222c1c118d900060009229115e4bec24391dd0ca611128eed1dd2756483a8eed1dd23c622bc97d926927864bc49e988b1273a502408090eca81300e413793dca7a722bc97d9269000248a48dc91ad28c64b7c0368dcb01fe44ba9e1d2690e521f5498451dda756483c313862923b94eae457824325f5478e45792fb000248a48f191ad237222c49ce93c3115e4bec9e992bf28f223e4982916505ce4eaa9e9c8af25f601040fd82e50f9e4c128f1c8af25f649a40009229033a518c96f806d23c644bc6e588b1273a4f4c95f8243241e5004020916503f6011c08982db05ca05042919304a80300fc17181faa7a722bc97d947911f24c148b2824305ce483c9d5c03d03f5478e45792fb28c64b7c93493d328f223e48f183f1260a459445582e7031e4eaa9e9d2bf090e03ec07f90ed098e4bc424e844d0d123a228f1c8af25f651e447c930522ca090c07d82e723c6483a21fc52b087d46e6034831329d522be93480012452192445792df00ea11cc99491f10cde259438091b900d24f268d693818a86482a8f8c61b0c32477695f9479260946e63248219052a47c2457c001245222bc22992f100da192493480ff020244bc87680a71111) (q (ReplayFast.packedGroup 6 0x1c041539229021e46b44a68313281e52ec96f864125f605fc0e0815508e214ac220410f8332037a05ec1270002431400192bf08ba4bec32a845125be112c220852b28c646b41539229225e016c05e88731122061c0e0815506261f6c94840bd80064afc00090c508a24b7c22e92fb28c646b401a912f00b6261a001c0df054e48a400090c5225e016c8189033017a43b447c852125f6000c9078033021e021c225845f2412218a087c61d0066192402d887510e64e74380894b03f62584a0c94eb058e0e8c14c829b01cb067c45d827880070a9c91480df00aa23e497d86490a4202f48768001218a44bc02d863d28ce0ceca68849709764b7c22592f112de245c48e942309b2221c43e800301ca075404540bd821e4bec06f80550fae0a9c91486490002431489780a70a4210ac24b80bd1162054205ec001218a00bc44080bc8faf112c3eb495b8c06535a3ebc2a724520004862912f021e4bec32491e310e61c040a8c95b24d1043e47c80df854e48a400090c5225e016c8b280310fae4a440c8808301be46b408782a72452000486287d725224594018912f00b6064404188730e02372c934410f8ca6192496f946325f5037e43988910e0221d40f391b90626043c2f7821501be05420fac2e303e947c68f892de8faf45943ed92fb0fae49a2992c63d264947062a193768faf0a9c9148001218a00c4897805b024e514445b946b0106021c0c1845f08ae46b497892df0cbe217a2f6c96f25bd0a9e2f692fb28be17b497d8001218a44bc934805b0fae483c01993c910ee228415391ad031651c2153c001218a064c15346e18c524702153c7d7241e44bc093866124d217b497d941505c64594089807d00024314019805b279221d49ce86e9260a21e49d286e10f924c2446a830b26fe4df40bc82a727ff17340e747d78bda08dc97d46e18bda4bec897926902fe4ffc95f823b25221f5ca0a82e30dc14ffe2f692fb00024314897805b27fe4c14a2f8001218a00d49e48875273a1ba43eb547183820fc40ed53ff8bda4ffaa2fc23b25211d663ac82d8a82b0004862803300b6020c43a939d0dd24c1443c93a50f924c241f9834e98df21e49d294a69233049c3308001123243122f6c1270cc217b496f8081287a00048628c6f257e00d409386610bda4b7c04094950c3644bc02d9269010e21d49b58421092e505481a92f10e4e127487693772716511c2aa85370a8646b4608818303624592a20c93f0a6131be2f692df00024314897926900b631ba994c051085531be09386610102525400090c518de021ca35896d0cee4ca4393846325e131be00090c5005a00cc018920f22ca18f419dc465067517b600090c524d244bc22b86470bda4afca208033005e483c876823328e24a4425d91fd18dd51063238001218a115ca1145ed8c8e000486284570bd9505600090c5225e016c382941528be510496f93f9241e08cc9488c6f8002431402d93f9241e015c31e864708ae51c424b947329a211dc63792f0a8e70004862851f0a424c148b28619006206444cd547180024314a33852122ca00c4a115441a8be1194a205401805e5002a36c61d2811519e31e80570861517e3828001218a4afc22e8035280151261e9934ca88f02b447b54418102049c330938aa87b11ac9c554158d124beaa06c18b2776022aa00c087277751ac9dd53f98c8e115c019861d115d4c061338398a2071a6c13349198896115c48c92de8a7b00d4044451b8b26045c28044cda6ee154c9c542c188ae5162093c4cd0a7a46b428d812721da4c0416092fb0c860004862896d28d6478c897807727f20004862812721da146c881466d8c3a190c389866d28111336980851b05824bec266920f0c3a190c33951e3805e016c04344cd8a364c0416092fb0c86478ca35896d099a08c495f53ad82260be40a044cda6020b0497d84cd0e224bc48f1946b12da146c321863d00ae11dca68851f19224c12266d1e328d625b428d812721da4c0416092fb0c860004862940b0ce24afc30a861900ae4c149d6851f25be1334a6851e38a7a46b428d812721da4c0416092fb0c86000486291e300b24fe602f806124524b7c9fc92f10e22147495f854308ca46f29fcc66710bd478e28d8001218a049c8768675805e021a29ec51b0002431409390ed005e0174a3b851b26020b0497d864328d625b429e92f10e2219d229ed46b12da14f490782c125f64c048f1851b26020b0497d86430ce2502c30a8619257e4c1423b851f264b015ca6851e38e2649a2881c02f29b522bea1e80868a7b0b0497d861d0002431402e851b024e43b4017808710ea4e74a0492688a370b0497d88af235a14f4907861d0a3514f600090c5115e46b402e812721da112c16092fb08be4bc422b92df08ba4afc01790350c7a0cbc02b84ad096e534429b852122ca060c041938d10e61c0429e48af85824bec00090c508be4bc422b88ae8a37049c8768001218a00bc02e851b130f061c041451b8002431416092fb08ba4afc22b92df08be4bc4225812721da00bc81a887510e64e7438081fb0a7a261c28d8537095a4e2c2fb86012829146e25b851b0852218c31c916505d24c1229ec2c125f64c04040807b0a79261e00090c505824bec22b92df08964e3229ed229264a44ba29bc53d0a6e164a093c2c125f6000486289870896) (ReplayFast.packedGroup 6 0x100c40e85c307a21b9440689af136a267c49c930f1b8e1a7c06891f89b8f100c4259473103a371c74584d528ef16642eb4dc787560fec1c68403103a166c9f187f70ec20e94a388dc709aa175aa39c3ab07f60e34201881d1d4251cc9878e86a8e7168435487f70fe20e943b08dcd28e304dc182546383fa0c0aa2fc373279150ce9e488b327920eac40e942306e6215475283fb071e0f4c98580d105160a1470a8e9b036a1a7c0f8811f026e373c16383a50ed250549ed542381a24d62a0ac9a311b60bc2a07c0d10369261e2778986a80f4f249fcc85711654f4e03c802a91d31b944bd48c9919223a29e4ce4717e14f0e363936ca76f21542005309934e24e42eb4e4783a607549848e46a63b0dc489f53118d920354145530991563a42982c81d286d391e96f85a91c8d4bee1ec883f080125ee4bd880ca5e30f4c1ae83faa5bf0edc39b52bf8b924c9a948d45b04ed40d63f08795058e40d2934c3d324530d741ff520f875e40ca4b9c3e112e548263318440930f16a44c351fd83e20a124c3c98707561cda8f8d35505dd47961c98286a3c7215c8d6498790ae261a8ecc13f0371261e4c391ad86d2100a8b2c6af1a4544be3bf87fea1e724d42834987930e0ebc42885a70ffe43b63e98402a18b1df43ff5035a866203a819c3d50801261e27389871d6140c62d4947e98df1e544054b75858e067a4c3cd2309d6133c7498de11dd60e8c2d086af0ab23b5c20c87690ff2269449384a512ef02d4259497381e60ca2459c36f080522ae42b9436911f25044da488591fe269a440c4950b251cde06881ba8dc30a142f6c2610da1149e1e98351262114661ae8402899b087415544b38b524d7a0f0c5a90375071e03f938c83630f4c1ad83fe82a318a4a044127832a512a06fc6e905ca223a016c113033201348ec40038362164a000c127000600b42f682a725be037c3299229047649a40e3800081bf25cc4428127000617b415392df02a24f0a000c003000243140a88973110a25dc06f91ad24d2133487680a903e200b40939291048e062c03c82a9011203e443b81bf01fa2284978852707e2078439b85d52611071e09380030bda0a9c96f88b310e61c044408875273a4dac4559165022601dc4bb897301be07c44428151005a00048629035099a43b4054804d01f2071c25992bf0dc2065c0af894b048d12ce026862f096614624bbc8ab22ca037c2f686290c4e4afc4449304916722cc4b9c8ab22ca049c00185ed054e4b7c0168001218a11448f248b3910a05449e948ab81be22140168001218a1f543ed87cf26124a4498282e303221ba445593a507ea0d3a06fc127000617b415392df02a200b400090c5241e0904948926912e645940c880df1166114495f897710f21f543e793a526124c141f982e7069d037e016920f024e000c2f682a725be08dc914888502a2037c9e94973824e000c2f682a725be00b411b92290ca60904948888502a200048628973257e11449e988730e024f7c837894d087a0c2c8d6852b00ee044c0cc817892e723e40164885805a000444290c4923301dc98e45198a325342448c113274522060a88003024e0a4415492290faf194c10c45ed8d1600b2293c2a912961bfc07c83df291d1336a03940882a300b400090c500ba01848f8402d8006049c00090c525f61334907802d00be018491492df04660aa448c8435252249a418587d718de022a016c02d25be4bec093865f000601eca4a8001218a149c8b280310bda51ac0a84527805a4b7c093865f000601eca4a8001218a149c876802f110251ac2f64881a5f600b496f81270cbe000c03d949502a30a9c4b6867702a249a2293c12700060a9c2938465257d149e266920f00a607a4208800300f602a40158113235a049c93492fb0cbe52541538001218a00d4448946b12da19dc0a8c7271101043e08a82d8805b4bec00090c50c8e115c0a8802d006a00c401792bf22ca43b429392fb0c8e0004862845702a200b401a92bf0062459401790ed12e610f44b2896d0e0251ac087808a92e7000486292fb08ae191c48d896d0a4f1334907863d25f63244293930492c3440c1cc494b80f225ca0a8d2fb0c8e000486284572785043e29584cd241e0004862894b12c246b4087823302a1043e0009229049e41bc1859497021d258600090c503160524948906f046648a24a5c00300f201dc91491ad029241ba266d2fb099a4b7c4a590ed00024314030845724d200cca03946c9297000486284cd25be018497d800324d203f48fe93f88bdb000c03d81270cbe4ddc44885ec922325cc154817101f1224600090c5110f0174043488188d64bc23ebc00300f6049c32f9377000243140c585ed8a8646b2266c003024e01ec32f84cc89b3171c40b42a780f6234214dc04f02150556282891082a3064c948410fa76e459206fd0f310e502f63248672800702f400090c5225e016c00192bf006a021ca35896d021e037c11892fa81bf1f6c06f410f81be0a9c91486490fb64bea06fd291017a0004862912f00b60a9c914819301be46b4189815081bf02f400090c5225e016c00192bf006a021c43993df054e48a42f6810f02aa037c089807f0a8605e20aac001218a4a440c980bd225e016c1539229061605465ba9268821f4a4405e8001218a44bc02d8003257e00d404388731122))) (q (ReplayFast.packedGroup 6 0x184aaaec847077616d4a9e936d0ee21e1aaadc5af016202a42c9838b037555669ac804d1d35555e0b4816f0055555617f9530aaa7098c15847878d7e1ad430947798ef21e1c309417187ba17340b881ccaaa316e42dd8e76aa9f0f740af81c8aa9b17340b081caaa9717340b081ccaa930f740b681c8aa8f18e444494d101b206f2856d2a7215a1144963408d8e6a02324e0c1d713815516226845b210954e62d788490efa54f2647c3b3016a0782178cc8f05e2074ca9c8bf090db1f7c416886caa87162426484c500aa3732aa0c59f0ed21fe49f8953aaa7f0244084553d87761ffa29cc5390b2554ee279850a85e30bc4720553985e2323c2b19538a9af16d4a6b54b7813e52da74dc5b51d3554e6a9c8e40aa5f0dd4a97553983ae3a42a94c39f056a54a26a1c389070a087c6a155378b6a0eec42387feaa6b027c08555338b6a0eec423936caa6318ec10653f98b6a4fe2a97c21f048d54b61f182b38f4e172c40b42af85660e3c157552b8272532aa88c3b32a2125262cc9309129154a612a8278aa4f1b142615525843a0ce2a91c6f32a1121b643687f6aa43127c93d551f87b608740a982acaa3b18c4106551b8b8e20f4a84c3e3103150fe2d4932ea86726c440553f9826e3a6a752c0d326b13a7e2d385c7106e178a74dc3bb037138561dd9359097a20026bbc0d3036d343607e82b0971f208ca0a47f18b4e5422178c2f1191e2e3c3f8836f1aee44fc6864d7786de35dc89f836f1b9e0ea44599433269935de9fc8d77103a22ca6bbc3ad06de35dca8b8ea707b20fea6bbce9f075a0dbc0d487e107a244fca8983a3286e35dc425930b04aa09fc7528e9b1c2a166ca1f9472aa3313f408e551790aa22ca74fc36f227e3a7aa8ac37310960ffaa89c3d5269d54361b994f6a9ff0ebc9b64bf98b860f443ca8bf8a9530ea41b383fea93b46a40e09128a8e352744d153158dca3a8e1e885c310193a2e16e819e9a0f0f6441c83fe8fe32e3c64782f12a1a1fc41b983ad283e35c23f8d437107e212c40e837326c20eb498583cd02fe027c13f83fb071a3a2c6858d111a1e341c68185bd0b361b94354880d135e267c3f894730ec251c466e4e8b8e0a4d8436b83cd29fe0fa40d482b704aa3a2c7518ea9262a38642cd923720fa022c43c93a5069e0e9ca1f87f69d17095415b83cd0b861b94745880d0d5626bc4749367099e52a44b85511826e06d2a87c4d512f53a2e7508e8b104a1ab426a88e8aa1b4fe45c7550b87aa4d32a84c85126d9541e1e983faaa0b16843fb549984aa039298acd1126c21ab47464d75822e1d6e3ad850091d30adc4744bfb8eba043a5fcc14d101e4c540e14bf7908a52625c7cc8f05e24c74a1b881d1096215c41f8b8f1d3e07545fc4ba5833e22ec13b4b8f875a35d45c78bfb17ee2ff41d3859b0d5616f41e883710fee267498983fb101a0f543728ba49aeb0eb40ea8d0b1d423a8c1d386ab07a2170c1b883fb07aa35d4372880d135e4d9c4cf94e30fee02d42ca81baaa070da41ff55018f52205aa7fc7e10fbe3aa28a2c37122894d569aa82eca9fb129c2b985d6a9f7047c0da54f9843a0ab2408c389070a0e1c10e82ad10220cd2a7bc3ad07fd53ce46094e2a9df18ec31b8802a6c3034c9b054ed8dfe4bfa2bcc2ef11ae237c0cf89290af2142aa71c255056e09e2a70c6af0b421fe2a6bc3bb26d9533e2d08948a98f0eec98554a7873e529c48183f906fa0dec13c82ef117f236c45f54a7a6ce2364a5354c390761bcc36d54bb87f20dec17754b786ea1a2412854b5823e14222e2c5c50bc5529e13c838105dd5296424912ea93f18cc046549d926a142aa4dc8670be9525636186b90c25524e1e2880aa91713c4085427f87a609faa43c4e7110151f642a91aca8e70e943b487f485e30bc4647545f911e14d2a19c38d0f9651c21adc84b08050bc61ad82f11c8147f606691fca80f1b9440651fd818600aa74cc1fd048d3a1e2c484c89c8f13146e6c63529a121b643689a685e3391c1ad94070e6e0bc2577d3450fe91d56438893a85e34c3c1db81d7078606a457780d117ee3a1c0dd9359036a4dec2bf85850b2a3a8408f8137026a04ac4318e990fbe0e846e687690eaa1fd44ce89a311324c4c46288db28be0fc41a08e13013e040c06e9433033e0bc412991fca8670edc1c082c528660e641ed83df1aea3a8c14f85c31016083c0e1878d02860ce2a2fc3a10fea268c46d8e9d05e60b1416381f11c260a14a19c38f284a058c91dc22306651d5674c8ea11b9a1da440e882307ea0fdc4168ea31d3e48ec91790d5093a127c91992370d861cd43c587551025501e723940703ae1cdc1ba8bf6a85f1aa4a0ac3f926621fdaa03c35b1c814f2644284a0a62f50bc4054e9d874a47c43fa4dc78b5206e26bcc6f307c60ab403c82b08e6f0edc39b4d7389f204726a1c0f105551cde2d4873695df2adc0eb8aee86b70eac9e4835b07b24d3a1adcd4327920d6c9fc8ea286b7508c75483ab0b364c2c0688e9d036a047c09b8dd1074a1da4459881d0fea268c46d835b07f60e3c1e982851c3207c416382f086b70cfc1ad82ef058e38626b7d3170fe1350e9e494072866517c47a83ab08060fec40e884b071e0f4c6e38d511aea35e42cd930b261e03446b98d6f036a0a14354811f026e07c46a182c7074a1da4a0a87f69b8f) (q (ReplayFast.packedGroup 6 0x39613c80e5118615ec47f84a6863318dc9ab4213879e231418c421184260844a4d5683907e596a151c3cf0dca0a8ab40c3d910860ff2b3fc6890e994d361eb934cacfb1bbc40a46578caa195a17ec2fd1d3559ee33287dc8cf719ec3a3564f8fca56fc22185cf0cba593ab3cc6050c161be2b3bc3d707fd59d633086faace713ec3d087752c2d428622790a0ace30b34199566f839a01dc0e7566d876204ec06b81b4acd72674b34d31318dd599e03881728cfb19f430946578cae206ab32c3930509598e2808592acc31a2c126565f80e205e2b2ec44b0ce52276039889ca47705b491d560d87c65832b2dc7a92b7d579e2df9406931b0b34b22898d0fd2579a4c2c16f03951dbe4c2876e89bb173c1f284dcacb30b3c0898300a657173c22195bf039a073c36e878d02860374995565787421fd2b2ac7b51035594e3bf9536abcf0b344c683db0fd6579ab06c6f70dea5832b28c69f04f156ce22186ed2b65593e99d8404ac9b080c18048018d8a2002094c41909490496344874a800b04a40028124ac9707bcb0856498de6110a743c57f1d0d591e3f58261073159161d8820b0f060c0ab21c8ff09490c6618c82a0ac830e341c283049173057445c563f8d5657c612a827681b7036caf8563d90761b6ab1dc1571ae558e634481fd049158de4cf87f6ac6b0b3c9995633903a533ab18c1f1060158be2e79326ac5b04c409d802aac570f7c166868710764f0436d87a92c1e17a437686ef2b7e0cd419b8565283650440148174ac530f041e18c50ac4f555c0e642f587620e4c17a828489bb25e403c84dca99317dca64562584c21bf2b11c393071245cab10c39307120c0ab0fc12d005558760e6933f02f1586e5eb8e35028e31cab0cc2cd2c29585e168875e90d321a401f5615843a0cd25a8cb4f16a2184ab09c6ab1a2d4f06168877527812eee3d38bbaac230b3c015560f8f061f72b06c3b126664d241688612abe316cc0de47b38f6657c2b05c21f01ee0abab04c131005545ce9a491730731581e1e183bf18e5580e1e09602ac0b1a1c41d874aac070efc6ac560185a20e62affc07d12f157f60288430abf700840bc55f9ab7e564422155f78b9e0f9440d55f58b3e1aac3fb55f38dee184aaf8c7b10c2557562d795d4abdf1bcc3a255ed87ba0e62af5c225049157a64609528a3b30ecc8ec55058d525412af3c6132bc208ac19a55e58ec6257aaf1c6ab24d557863d187ad0c25577e47f88c2abbb0b1418255db876606e2ae8c1fd04a123a61e788e892f7209c4bd55a588a65692ac2c6492b09244603e89108fa3114c3e853bd8c524ef28eec64723b953d622794f48193004406455478c72551aa03c3cf280d569e2dc9338aadf1864ab7558d8c4e569aaa0c0612b1954fe1d29540aa2b0ebca8a546381e254fa0c1c0310305372e1d8946283eb00f40fa47e380ca372a348c7e30d2104460d58110ab7b170cae84c6f879631baa39c3b52b791f5e03687d69a0f167ca394155875e341a01fc03f02a9049e0388126a9c30e9ca7051d98b5e476219dc0550675253e035894eab5f0f5c19453dba68a4f6aad4c3ad261554f631b95ae85ef0bdcad4516f8c7245ba3f8c3af0fe1234e2da953c8903120446951bd810246f24c5c057131557661eb954aabaf0f8c37b8221135557560dc81bb01524de2ae9c13d037957461e8880aa89b0874a264c6f8b7e31baae7c7a30f5a1adaae6c5c707be205aaa3c4290b66551aae5c21f0492091c398806f055d57260689510ab8f034ca9555b18d1256c2ae2c7a9066d202641d844286334c4c40688090aea0c640cf55c3871e0e1414355c187664c2a9b7c84f26dd13361ed84cc92f70f1437282b912f556fe2e783e5102d56f63bf87fcab770ebc1eb9514ab73073c17853d3855a0ac405493d2a3cb0ec41b581fd23ca518aa1dc079287556de2d981baab6b0f8c3798814a97b1e94a5e55b387ca173c22188170dde52f2ad8c0d1076e07f41b5934304a20e4c0488099060204c4a1241d187ca0742ad7c04f05060832ad6c6332ae956ae7d181cc933700cc30e899aab5304543ac541980be50628b7c05522dd06560388113032a05e2ad3c2e903f5569603687d0ab470c4c10d55a189721b42acec6492b39567e329959d814e0704071541d8ca601b4380941d0431566e020862927b9506e00f941aaae3186c210446388c655c2accc4632b2f12e4197559586ae0db40bb5593809a0412a6cc7d30fb21ffa434c86929b1564632e86fcab1f112c043558d88a2505aac5c18b0115562602f80868a3b116428e5587801e03e2487c90f0841561630b8670ab0701e407c490591822412ac0d46d119e0afa9fec29527fa1932abfc71315e122b60208629115a0542ab4c3f3156d11ee31a804b08f655a2200c84b080122b64568420aafb1ebc19b55418242550226dc71709b555ee3b887feaaf31dc43af53d7a7ae02faaaac0532aa9533603394ccaaef018421e55758d265042ab9c1e903d60922ab8c6352ad1018e031894eaadf1914339556d84120a12ab5c63508ee55a625c842c94ff0c5453f55678c021b62ab2c7070cdd229e4538082830701740c18082aac7029c05f55618cbe50f2457c0610e3a185c22b8647115d557e2f084f0a80b1084a028086919f4e7446753f7a7ee021a360c21d06be093a35bc6b70d82) (ReplayFast.packedGroup 6 0x16ae2d584caa4f349e493d87ef24ed5e664148df6af2f0eb4b9757959a5a1abc75d47fd875e1ff2b13c3d72c4d4f6e1ce82bb0d564f6abc9c84911a5214642887fead970b1cb6554ff909653fabbbc77f2eed5e0615d83f8ae23212cb88573f87c62052b8fc659088151c6683876928e15a46bc0845d08ae4902b27c3bb2c9d58ae1ab962aac730dacb1c568787725c7ab3bc3c92e7d0a961af82a4ac7716ecb43558d875a59da097c12f2c7500f601e958c885f01b421753d3ad224f4a436c3a110d9225e03b8896a28719fc8a1579195762b7cba98a4aaf0b150cbc2578f878a0f041df8d5eaf1b0754508578b83b226f2ba6c1d72e9958de1c28336888f0e84b1b42cf8aca155c223412d825a0b3a65ec5bb0b7a16e465e578987ce0e62bc3d16f2c415e1603f8446af07199c30955fd898257f2842d083089e4212bc0d24508a2493abbfd27508a249fabbec90307f15dee83d9075089e41dabbcc5f7088d5dde1da8802aeeb0e341c28302aedf07a4bb757738b6a200abb8d62d03715dbe0f68286aedb16642cb8e4e9683166c2cb8b40859f13f4167576b865e10a44318639060d5da6316863106055d8ebb1842aaecf18bca6853178b36165c736432387964c5c19157658b32165c5805763876604ec02881b4aec30eccb258305060607a4b1655ab8cca5394ad5575b83d25d6abafc0cf00554f1e2ff860d0db10b3e16793c6aacf17dcab3575d81460422b0fc04d2c3d5d6e0f58246aeb316e461f57578c6a10a2afec6352bf91ec61ef87b12db5340e24f8d02a21b1f9c166910caeab0b3c096811caea713444a457518b36166472b574f876658469a49611073156de06995b6ae9b07544ea574b805e22baba4ca19140a533c51c57478b3616642cb8ebcae8b16e429855fb803257eaba1c5af25bd5d061b1809f0cfe5a52b9fc5c1029a070a3c0c7730f0122f6a7188bd280d5afe04f81088b5b16b4b5f56ff8782170c41387e105760e7412a9407135e26dc9b396ff120e5a9416e83f8a93f234ca4f94d6ae7b16b43bb87feae77501c9a99504ae734d4c3fb5737858e5bfab9ac16304520ce2b99c62b0c661f72b4ac225049d586eb4a961aae6318ac9ab572f8b5e06eab96c361043a054c266572b8c6e083297dc3ad25f55ca64c5820d0c6e130ab93c32d07310ffe1d683d907fd258601082d312c15c9638d925cae470f943f383bb2692593ab90c0d7026a06d23aec3e52cb60acc0bc432d865a1d72b73c5cf07ca5b9ab8fc6cd2e3b1dec3fe475d82321d7416c422f845e0ce2b8dd0c52de55c662b282f0ae2f06d43b4811f1d3903662d9813501b10a960ac82a4a6434c84637571587420d046839331a6624f9ab56c2552069589e2e6962681b70edc06d55d38b5e0edc06b95d2901f0f2c407426b874609ac17282dd2d595c4e05a9358a4530ebc1e99228ae230ebc8625215853a4852b87c39d05dd036606c81b6adf30b4cb7c496383ce258c10b570d9a920d046ac570b87421fda8f8d1f12df95c1e3d09706ae131e843d59494ae0f1eac35b57058a8a1edab81c54d0f154fae33193eaae030484a9d56ff84aa0e8c1c15139875a44e2b7ec3a50ff15bee2fb8637094d52063019480adf30d84a2656f7802200840a056f58ba2164ab79ce9b2ab20502b78c99f0fe60b869b3838305c209dab77c56f0fed584e9ab86932d990ffe1b883fe9d8f3b1c7648d390d5a3c3a763cec70d52584a763cec71a6d5a56b4a8c0eaaf70ee4abd56ed84020a12b75c3b907315ba61008288adcf06740e6467d8d0619f2b72c3752dc71a2412756e18f52206a190c34306415b7e1d592fa96eb0f1c5ba56dd8682389ab6dc2d506690bb616382ecadb3208c66056d78f161f7216bc7e905ae0e62b6ac6070c1a1be2b69c7690b3e048474e435b86e20d6a407c5bf101d541e1b083ab2a0d5b461d2950496af2d5c5a95229909648a2862c5ad21895abe1c082c52d5d5b3e7748d8b0dca3b92b66c5f70df54d3e1eb934ead970524a1856c985a60cdab63c3bf078a38f2b62c36106691b2e2d886caad630924b58824e8d971b2cb61c77b0ff559561ef9654ad83196430956bf8efa1feab5ec68b049d5ae6b5c84ccad7720fc40b4843908650dab5cc39328995ade1ac913ead6b20ecb2d56b3868238f2152c2d3289902be15280aea06b0f1c37285bf20695ac60249530ad5f0cd410782a0a8630f2c3ca943118dd5ab647e89a90fe55aae3b087dcad530b4c1cc56a785aa13de3b984f68f031e04309512f876a44bab52c39f04ed57ce37a95f282db05b40e856a38cc21be2b50c61d03f55a7e1cf82788f130ed43c485ad10055a762d584cb0b1a14a2442c4a5110a533ab4dc3a9283d5a6679987ef1e5d3b1e3578ec684db09b43f95697904634eab4ac149028a32dab3dc6792cf55a4e03e82ae96af2b3c4118b56ad2307b40f582acad1f516c3f950d5a46e470c13a90d4ad1b18dc369568b84420aba407c795101d528e3f594a2ad131804369560182da059c01551038fd2580217ec2fd11a502be0579102ac9f16d4a6b964f0d26110ab26c77f1066234ab04c4fd0b252c261d9813b2c99251e8ec83b30b66475c4a380c92c12576a582cb05161200aaa80c3df2a015a1e2df8edcad0b01fc0bc523b87ba48eaaf6c2cd2bd9526e08f8e9a894f0924128807326fd))))) (q (q (q (ReplayFast.packedGroup 6 0x22dc48d843f032a3de43e087bd07fa40a4812830507e625361738d4091471fa43f3970488c73edc804906f116201c4036840903ce3f84024858b07220e5423183350f5a1ebc3758ff9089a40540ce80ff02023d7c0e78f4902ea029c01d88a288c73edc804906f116a4e947e583f1069a0d240bf818f05b63de40ca81130a9a0502118c243046a3edc10a9009047e3f847c8894d062622d49d28fcb1fc20fc40c4834c842b090c7e582351f6e0294225823f2702085414a829320460a9c7af42159f6e3f847c88313072a0e44199844b072e08c415382ad042908c67db8fe11f220c4c1ca839106660e5c15582159f963f841c5839107f60fc46a740a5847e08d41218391072a118c38080a51fc23edc7e582151f2208c480485eb08e6409c19a89a12f0908c6052824308c61c0411f8fe1046a3edc7e582151f224f7c3f3806d0fae41bca09864d05220c2c5ef852b2906408a10ac7eb0fce01a48dc83130c9a190410a8d512045029623193df0e0208fc11a8391072a47fc0528333046251443248d611f123d4c7f68f97062a41bc10b8f8d052a11cc1538f949fdb1f9c2f58f8d00da1f5ca09864d052214aca418f949ac319243f587e700d246e4a3a82190c9a3fa47f6829112c508c611a80a508c64f7c7c2823120863ecc0359416846302942c5839108e65e92052c235047e118c8ff823112ce4dac05286410c92358482140a5846a08fc23191ff0e021fa43f380a52f8253ac1858bdf2f86198c2a387b6af874f7c380864d29d60c2c10c82910fd21f9cbe187b70cba25bc80657c38fd61f9c295843d2f852f7e185846327be08fc1c5858517be4e047ee94130a5606540dc4bdf88c61c049ef823f07160e44a10938107f640441f894130a5606547c0818f17bd5f06052823508c64f7c9c094171f653d562a181c69ac30e541c88235047e17ac19a84110fd61fa40f486eb0c263ec431d8fbd007e3db42a18194814b5f0422497c1046a08fc23191ff0e021fac3f38d6100da3d5405282952f87258c80640a580da5efc1c58391042e0c2c1fd83f1014a063c7ba854503293d561cb87e907221f9c14882ad042e197418597049ac308d411f846323fe01240f48d611f66019c7aa97bf07160e441fd83f101460bc455b80eb2c0135867d980671eaa5efc1c5839107f60fc4be28bdf813e028c5ef40a59ac202945d157c1846a08fc23191ff046225ac9d28701009207a49c097c12f863ecc0338f54af8751440368f5aaf835efc1ca8391066a0e2c3f383fb07e25f0c7df97c12f8a39140528bef0f2a154c5f34e4585e2392c5ef879502c23912be2c07102fe063c7b6819526fa028c55b80eb2aad5f066fd834d031e5f047b657c380da404418a8dfb069a063c7ba97c18aa60652bdfcfdd00da3ebabdecfb500da401abddc65f0e0547fe3808fad1f8644047c391ff1fae0c548378fc7270311cc9c051ffa7be17ac4b78fc688c708d4121896508c63f2c7d6864919223f54339861b28f23f12346c7111f8e197c7e8446392ca08fc11a824307220e541188fe11f6e118c804806d0d1a1e344ac831528420cd47c888b7033a246ca09852b032a3de47f0838b07220fec4c9c3f1031e2f32485c7eb0fd207a437586131ff218ec01f90248d1b090c11a823f12ca08c47db84632012194c036804903d2409c8ff8219116e246ca09852b132619743758ff90d1a242a4c9cfb7237e408a485c7eb0fd20e443f383950f6e184c185833300523f8448588ef07160e443e087bd033a0ff4814902507e600fc55b83491ef2156c4c9468d848608d411f8965046247fc8138fe1119a18dc81087c10d1a40a28ffc243204e08d47db87eb0fce0a4414a902312c7197438146eb8fd61fa40f4840f0c7a184a231c24308c617ac8134463848608d411f84631ff2101c2088fb71fc21fac3f483910fce0e540f4878d0ca20c5419a89a10c26185431b863b204240943a7896320461bac6a8c2910e051bae7db83150ca201d410b88b5128a1bac3ce4963852a1a3c4b149a19f6e0c541cb83910cbe0ab4811829508e63542231c4111f6e3f843f583970b221fa42c583910b0a0e540f4863d08d24fac3099027066a197c18a82ad20460a546a8423180921fac3f481e913421044118863d0c26190432f89910cee4ee4393902d08c64062118c4110fd61fa40f491ff0c26190432f823127723ff28ffc6370c765ee43248fb91f7a1c748ff57b99322324481749a1af7226848218c912f763fd4807940b0e4a1f2c80957bb99225ea47ff86770e4a1f2c80250438c8e19247d94feb8cee1c1437f49a180921fac3f481e9081e18f430986410cba26844c88fb90cee11ec3938fb493435eec03689a11fda51e4ab78fea93432644648847f28f210b4817904309722684393901aaf773244a3c900eaf735ee49dc900caf73191c9dc8991205a5ea47fe847b125e4062bdbcfe708f63f7a487d0091ff2114479646218c3618647ff44e18936188448784e0ab37194c3f193232b3521461d78850af6b100c67b57b380920922bd8c27127b95ebe46782c2af5b0d844a557ab9052524abd4c61b089e5162bd3c3ad0369564e0239592ac1b1f9cb0657a5839a0bc2a52c3b50b4e5292b5dc3d92d755e8e2e483d703995e8606984c6a827194ca09579f905a207c732579d8832491abcdc3e50399) (ReplayFast.packedGroup 6 0x504c29586ff06d626241208bdf15ee2ad479c4bdf956a3cf257bc24100ee525c0438bdf156b54f43ec874c9567017c33a830b1eca40747a78727010e022c018817f1f020be4a9e80012b0a25949ef94130a5605247cb8077275126863f3946b12da3faa448c6eb0cba197ca288f5b2022401ca3a87271f1a4eec03b805f0cea021c7a28031015222447ba47e38432017c32687e312da51ac33a89a128320a444c4839707161f9c37f873511f62abe145836b1315268647d8f4a8fc7017c32686eb00ae08644c4824112161f8c32e956b20591f8e485805f0c9a1bac4d0865f0fc5268637586692b3240b2485c71d2b091f8e375941905221f9c7f586688ca31fac1cb83910fce197c15382ab0e0508664c482411f6e0294796839707160dac10c8f910fc619447fc8057131626848048455202a1e7647d956b051519462258f2d00be105c48787d90f8e1f4c8149027204a0c6c328874f29d622d44a2879d0f3614ac403910720451f8e1b5837504820294796805f1f961fac3f481e90fc63fe401a808710ea21cc9b587010c9a408c55790090822197c30986150c6e52c421090210a06126c80a95611216081c00d81411ef12abe4ac87c7204d1f8e02f8fcb0dd6262c4d08269201225645579026843326241b0836b06ea09047db80a51e5a3f2c10c8ff9006a1f8c5598ab52b1210440528f2d00be1fac3f481e910ea21cc9b587010c9a408c32f8613121618541038f792962044c9d34ab588b640542a1885f2d0a17dc009820c956702944c4824106c23cb41b582190fc610447db805f1f961fac3f481e904d20804309865f20464ff438a87d920511f8e7968ff9006a3edc7e59009121e194c5598f5f0fc622dca359588956700d403b958910ea21cc9b593df282614aca4b8f79007e1f4c81242199f6e017c7e586eb131609a410c8aaf8f86197481490230e2a4ff210ccfb71342402413486eb00ae017c7e58397071619a410c8f4905161f64ab59029202a1ca422a867510ee500c1fb82c28433268480486eb0c82015c20781e9050623ec02f8fcb0fce405422a92071ebe01dc054802b02263de4018808710e61f64380874d28d208624d0c2690dd6017c7e5865f204626847a4828320421c349fe49a18dd6197c811826900be3f2c1cb838b016a0a2c9fe95990e2e40524c4c0a51312093a4c9c17f288508c605280870106112c48781910461262633f81e90c6235444c489930fd61fa41c887e50fce0e54375861313423ecc3e2833520220c545598ab50d121f54557881f20252a861fe9569202526861c887e50fce0e546b084510f8a0cd44d086890d162bc45798af71542207c18a87d51f8126867df8fd7072e0e44344868b13420ab481f829514dd35866b087c5200135867d883910fca1f9c1ca878d062a0cd45598ab50d121f54557881f200926264c48993014a07a479686310cfe1fac3f486131ac21f1479a4d619e3a0e441ca878d062a0cd43f38ab50fca2acc34487d5155e207c79b4d518fd61fa420896c09a9f25b4a3594e69a8351146484bdf805e00c479d499393263f6c37589890cfe3f824c9c0a5049e029479089931fba11447d781e90c623f0c5ef86551a812f7e7e18faf0fd61fa43098bdf1a8346fc7f44bdf8d1226863f3967893271fac3f481e9082226247f086312d812626052866b049d25a602f94da929b117433943138cc60c4a29ec45d0a790c4e2a087b684634c942908f78842b185cab240dba00a114479b40a584620854052844b047e08d41c583910fca1f9c189904301b61eb44a68fdd1f8e3ecc7c68ff52202186c38089650cde1c1439290130bc20fec42d494d889e253206dc04907160e5431e9325085a51e4290830501b60832189c231042a029411f823507161614231831308b2253446681b886273e3c7e48fb506263f7a4a6cf8b1f623f6c7e28313a2020c4c0c494aa919b18f419d48a38c3219ba231c38b0b0a10fe08081ba846302942258f55046a08fc0528215089608c423193250a8a148421f446380e20e2c1c883950f5a06742a28463066a0fec9be88cd089e3f747e38fb32022228c7ba48cd87160e441fd8395066a40047d88fdb1f8a3dcc451c315132508c61c8839504620cd40ca819d02ee10fc23187ad8f5a114c22c8ff48f5b401c2278ff688c7162c1c880ff039d10fe821844b00920e5c1c583950c7a4c9421694790a060c14106931101aa0a2c34f847b08c6114c80e843f2f6e5ef47da8f7720360c543a794eb05ce2622231c38b072a0c141c883351fba3f1c7d990111eea403c803831505ce1c9c6d94231872e0e441188fdd1f8e3ecc231865d055a403414a8fc71fba0e2c1c883950f821ef43d683fd2026403c0ca83f31eea0c144a644638dd63fd43e084592026401c39283f301fe4cd47ad4231a086112c3f487e7089e114c11886eb0f6e3f147d8830b0f821ef48379005087e1c0439291ea84631eb432e85f700920e5c1c58395032a1f043de8305041a09a421f82311f8a3f2423d81c5051508c682182310cde25a4a0182c307e23ebc7f497bf27f910fe30b86190c42406c23d902e857f0afc46694030e0225a43eb866f0c323ef2118c7250e26410210ac0a5047e08d4121839707160e441ca8fe11f6e3f2c10a900900da194c118846306160c5481388a30cba0ab481182950c9a)) (q (ReplayFast.packedGroup 6 0xd3c18587690f6e155c5f642199f963f841c583910fce064c1fd83f1069a0c2c4a590230c9655dc2958217204e39143ca856517dd02260048237046608c47f0402d80121fac3f4864708ae00b4207863d2822015c3f587e5290a19dc382805f01124ee480c95a1205902263f587e51f9e56847e4405f8e4e1c447e8405788ae191c0309444805b115c0308009046600b47ed94dd2f5100b603094f500ae3ffc016817f0322062c7b98f8b0a464e42016c457005a247443e808a805b015c7ff863b00123f1422b864700c2017c7c582191e860b044b6946b011200c47b982ff00590b063f587e5132219dc7fd87050981086622b87e90fce00bc04588af28d63fec4b6867727721c147fe96792ae9085e3f487e70cca0cc43db405f929e1ef4800405788ae191c0308d40801302944c4821900123c7402b805f1f61060e02993ac80bf117401a87d31f7a1f1c7df956f12ce25b49b5946b0a7a00fc2818f6d00a60be40d181410226221c7c24057814a002478e898904320e5c1c5863d00ae3ecc02f8fb52b32480c557405f8b16103c0f4863d0b0a1fac2c893eb1f7e117c3e98465119a3ef47b6956f006225b4a358183010e3e1402c861680af02940048f1d13123eb410c863d00ae3ed423b81c52b2e3cfcba58fb880af1f4c7de861908ae018437580570fa247747dd896512da19749ef946b1f7e253c043808b1f0a00c40bf8f6d05f21484a214009801202941608f2500be259438089891e3e085c794806d0c9a3cc43eb829106d609043f386ff0fb20bec3a6953d02150b0600480a513123c7c10c805f12ca1c04a288f17042e3ca4036864d1e621f5c14886210cba3cd4a3a8f1b00ee0dd44b3936b0c36113c21781130fa63c641608f328c431fac3f38702842f188400480a513123c7c10c805f12ca1c04a288f1700f60dac1b88649042e0c2c4b3936b04821f4c3ec87c71e663cdc79a872528ea3c6c2a194971e3200fc79283f70dd61194197898b05f6392432f91ba8c4300240528f1f0432017c4b2870128a23c5c03d844b054e3cc432680691e36185e2a1938c8583113c01f4217842e41bc14882951e52224479840bd8fd61f9438287270e3a3cacad08f2e80bf0024052805f1e4a18f478f82190c921fac3f280bd290a19dc79787050e4e1b4425c8f2a817b0024052805f1e4a262478f82190c92112c05e866f0c321f4c79940bd8e4e1c7479595971e5d017e05280091e3e0864324861b2f5219cc3378f2908961c4c3288f30801326243e9821900be188410c80090e02259416080bc89830a0cb46405f843202f422b80090e0225944c487d300be4f447ea405f9312086400488b728d61c044b280bd08ae1f4c02f8675121608644c494590cee186439384c105f6406a29ec61b08ba52c205ec0090e02259445b946b043219244c487d30f3a1bac05e853d06d60bea05ec05f0c2e186405e900f205e117c33a84650c3e3d3229ec53d08be19c4393868c8a7b3f24803865f0a7a40623cec9890fa600243808965116e51ac10c86210f3a1f8c22f845d1fed1f8e32486710fc63f143938ff68f3b26243e980090e02259445b946b11624dac02f82190c921fac3f2879d089611ac7e38ff50cea242c01a95711e8a402c24b863710cb0a0c36c479d8c4225343108fc51fea19447fe853d8e2619ba004c05f04322624004844b08be117422b836b0a7a3f1417d8fc88a7b5144326853d05f63fd43288ffc85f70bec4c5453da032401c1538f5c85f7015c1cb838b0f3902f630b8619205e406cacc900e801308644c480090a7a02f43e682fb10ca263c80242fb806a0bea05ec219001202f44b6946b0fc6219602f89890432002429e896d28d625949ef864d28a21924a75830b28320a447fe8f5910ca51d47c5807711223fd4a09852b292e021c0188f7291231fac3f397ba90cb3ff43f587e712c640023f1c0352b1102f631080bc8a7b192402f8fc5006a186c17d8fd50ce6186c4b3896d26d651aca58803f0a7a140c7b7817f00a60be40a08113030e3e1a17dc61b0fd21f9417d863b0f16140c211935b0179002610c89890fd616442c5858503d2103c31e86eb0fc60024448865f27d63f447eb956f1faa1f344328fd8912300247e393d11faa18f43f487e505f6147c3c540098dd6017c4b293df00123f4432f94e91f8d00264488fc90e220022448c96d28d6017c043802f11f63d02004c96d28d6259c3c8863d081e017c32481e70fd616442c5858503d222444c58269010e002401780311e823dbca9e8fcf0c2e1a3c3e886b312be3f1c24b93eb22de3f5c3a78fd491230be4a6f8f6e8fc7017c10c86491312090432687e311224064393892f05f60be481e8f7d0c3200c44b4c9690ce124be02f864d28a23d8c31e840f0c9253ac3f585910b1616140f489a1207e4fac80693bb0cea022c7a5953d205a56144b293df282605247ca8077125d268602f864d28a23d8c375878d28ea19a47ca807b125e50047a5492f80be54f4054902d27465614089896d1efa51aca6f48918fc60864a2886eb28320a44324805f29d6262432e8891134219d45598ab5121655bc2608af72a7a24bc7a34af7925e405a260c63d0fd61f9417d81fd205e3d3426086d8956b08644c4864900be53aca2887e30dd6197444894190522268455994750cea0c2c3f3896527be) (q (ReplayFast.packedGroup 6 0x176c99d443d8fce171c99d4005831e001221cc73d051110de3498697056110862fb86010da9107e1f893348337066cb2f406380ba018a1f9c3ad20650d36b48977a869357f48b781bc86630e9c355859b0fed0c4e1d695d485ff127445641f78c4e0b941f897af03ed0bee26a8e8485f3188cbd842c189a2135c75842318d265b3436842258b4e214210cc6490e4e25a210bd47b0ca102f63308702814b3a5c3728e928113022422a84511fed0226795844d1e4901ae8048ff9089a405201fc68f0e0e1aca016c29719a900263f487e70625001e0048007089651ec003802d001208dc0528f292012117c22e900701123fd2003c02d001208cc11b8007007e3f7480480bd005a00fc0048fc7046e40243f587e70e0a1c4cb51900c807f07a400482170c6e199c0038233046e00fc7e58fc31f9e02f43f587e70e0a1c1c37c8fd0807f002411b8233000e00fc0f482170c6e199c04091c100d6162c1c8846b2f4902f66a7867680d740547ef90171f1e1c74a06403f800e00b40048233046e07a401f863b042e3f748048fc70e4e02f47fa806b0ced02f60f48009007e18ec10b802d017a402c11b90091f8e1c9c00387eb0fca086424b849d0db20a0c7a242198c3600d48b88420817b002411b802d03d200fc31d821720123f1c39384cf014a1fac2c887e90b0a1a7c05e84c309123fd424d8ae71d1250443a340bd800e002401681e9007e18ec10b8fc7046e40241198fdd0dd619044c8806b92da51acac5808b1f1a05fc0c88f750a3e4e4201fc007001208cc11b81e900d600fc10c8667042e1bac30a9375044a1c6c338896712da4daca3580bd1fb6562c7c542259ff23e4401a849b00ba501210cc03f0d3e01ac003802d001208cc11b8fdd20123f1c6a797b8817b00d4887403f80d6001c0168009046607a405e803f0c7a085c7ee900f1a9e324201fc0bd00d6001c0048233043218dc10382051fce3fec7e7902f2f72259c4b6936b28d614f401f958b0116140c7bd89931f25086605e806b000e00b400487eb0fca07a410b8fc7201e3fd43938c91006a14744b38f4526d64f6424b88652015085e3f587e908225e0a05ec02d001208dc3f587e903d2402481084110cce085a035c007005a002411982370fd61fa40f486410dd601ac05e90092042104410bc6370c2502f60048237046600b400386410dd602940f4806b017a133c3f587e907160e443228643042e086431b861308223f74244900d15e21ccc55042199fce000433b896d28d6562c1608f92842f00b43f585910b1616140f48216817b00b43f585910b1616140f480bd0e4e191410bcfc71fae3f3c208863727d502f60168009046e1fa47e5900920421c5c20886372aea408a035c06b0e421c6c7e5406b80d63f6c7fc8ff50c8a400433b896d28d6562c7c58547042d01ae32085e5006a126c210891326d621f44b386771fc24024040808b031647047c84007805a00241198237014a1fac2c887e90b0a07a47968f211e3e3ca4208866701021bac3098f250c2a18dc31d8201040a101c7978f330e3a19dc4b3879126d650a40358f312ac23cac261910f0936001c20f82190d6202f4b4c86451e6e1f0479a421987160e443f285f104321db476682cf276e301c1a38e5684331da43528cde817b1e44af286b080d73c7c7968f2f0e3a3c942c885850fca1b74a1e8f2b0e8e130c24d8dd71d9a1da420f402d8432002411b80a5005a3cb43238f1f017a3c9430d806b123625b464886711e661c943e58f3680d70024119838b07220fec0f487e90fd608c40528009046600b411b8f2d043202f4792806b1e360b0479a861b05f2089430997a912d64e9478f8f210fca1f9c1f88adf159a2adc57285610ab61594296879515a62b1c4ec83490b36208417d42259e4a5ea44b593a50c8e3c7c790838b07221f943f382250cc23cc41fd83f129d24f849c7935d0a5a167473288070f2a38241a6834905f7063ca3842f98a5610da160c545042d01ae10c8009046e02940168f2d00d653a2118c009046e02940168f2d017a3c9430d82190c8e3c7c1198f2108121fa41c583910fca1f9c2fb86370c76081c1028f2f1e665ee438e896726d600fc78c8231087a14ac1608f1b129e3cd43e087b707fa3cdc10e83f32d3218843a28e7e85834dac01f8f192852085c0cc81131e6a05043a785030ed6107c21186a3000e257a118c64700d64e3c78d85030332510a05ec219001208dc052802d1e5a191c78f82331e420e2c1c887e70c7a1bac05e82250cca3cd433b896527be4f841fd83f11bfe1e547324089801208cc1c5839508ee022210cc009046e02940168f2d086608cc1c583950896113c9fa8f251e56022610c9324805b10cc0048233046e02941c58395005a02242258455121e4c9480a82198a3e148418282fa8113002411b802d1f96018421987eb0fd20864207863d2822408c1188917123a24b443e8089005e00c47a48f7911f6148480a9467092e136a118c2190dd6190403094168433002411b802d1f9608cc7f0806108663fe401a808910ea21cc43c936b27be4e9411890230bce08647af423180c21fa43f38661282e10e4327852b204e085c3db87c11f220c2c814818b11a9086601a8fcb1fc21fa41c583910fca1f9c10c8f910316253c81386650f7a1f0481283fd205218941f988d50846) (ReplayFast.packedGroup 6 0x4b9c2278a332afe4962308c7fd14ca1a7c20a86110e3a496a308c7fd15de105434f86770e862b9c3088a6511562c8c1f485fd0822005c2078b0f16c62a4404a820d046a1e2490f8b3d08324aac94c921b00da0a54a564743909e1d0a33bc7fd146619da3fec69f082a1ff442a87488ffb1a7c33b884b0f9e1ff2532caef14661054974840f254e299492b4ae7949a2b9c3568af094cb19dc34f85fd002e1c345878af114ca10641388b3d012a1e241064aef8822103c34580a309112a46138871d14c92a1e35688e89467105430585fd0e961d1c42786d8943b0f5c07c49ed90aa44e24e0cae7149a1abc5794993800e02541388fc890b30e5c543455d88a6117c84840898112401c794845b1fe91056305860513821054591843d0aba216458d455d882a2c8c2d4855d1382226e27788530bc515765608415164610f459985b71136157436e8823078a20344d7899f13ca105459185c90bb2226c3f681d30e6e104cba4494f8b3e13cc09094709137157420a8b23138200a42ac89d3165d1a3e34783f507e24972347d28b07ee48ca2aec4150ac62c8a20ac9c111361574982881d082a00a455a83bb1325157657b868f129e15744e084150c16181438189c1139f21541f948d587ae4dba347c89b15ee27044a689cf0d1e15762ae8aef0b7623524e7c55d15de2bdc36e89ce93a7594cb7949cf8b760f1440689b512720764a3b89de8d1f253c4a6868e9137270420a860b0c0a1c0c44d82a91323027cb72489b96ba5afa312c625156d15765ae8af71382105430586050aba1c0c57580f3146615744f286050c16270420a870307c20764560885526e1157650e8a9109a20bc46a08aef13821b7475181d5135e267c44d855d10fa2534ba1899113f5226e6a08aef0dba3a8c4da889b135e267c0ea8a9109a20bc45ae89c115f621f44f5894d13f6533c68389c7139e0344293810713a60374b3b855313d92bee5488ad389a25c62548cd4115de2bdc4e086dd14322b4c75181d5135e277c4cf894d075a4c2c58a8b011a0e2a4442a8c9095d72bec2688aea9a832bbc4149305158132461b3840297bf4a14939844f24f92d8e208840f09a2495c921844f24992d764e08415166616ec5ae8af713821cec39a8bdf16c6133c46ac5d70dba254498988d497bf535c4a74b5d93821cec20a8b5c96c7270420a8b6315822da64148b3296c7270439d943696bb182c3028b1b87e61c0a57bc8fb138129a684f8a69215507de13881f68a7b03cc29e4aef938210545994ad9ae723a8a55acab516d220bc5724ab59052208456f48d5901a0f1456044138826103c46a473d89a61cf2559c83d0bc529a622790be8cef19dc5ae8a690d5a2c522d5c413081e16aa4e0d679087a2702557c8d30a463a6a543c007050d28ce05081089453182c2fe83bb28461b5440187cb26d923562d988d49383151c59146b181e624aa2a3c5471542151c20a860b0c0a1ac449545478a8e4bec43ec87d1382276243ec1d92f19151e5598415155e15942af855705e2258c569887d156a151c51981d715b121f630585fd106621f22a3c4d70b3220ac3548a871452288c50885b90a8e4f32543c5990b7a075c2eb8949158e254c525899f2b92341c5434ad39576075c50c4ab59472075c56f496387b2258a559c4151123034c9ac8890955f182c302892b0d622a8622187c12bed1846208840f0c2242b42278a5388ae424a4c4c7d50f8a56fa4b1c83f2a191846208840f2532147c96344159076258c30888fb082a15942af855712d6173cb2795bf2f361e340a18989105e2cba4c4caeb15f62c7c58d84d10b72569c9b493cc92af249c4ab4415882a26224d0c5cf0eba5e6a20ac83b0829262641d8029003e2624a80817913425e6c50e49a183ae258a4c4c5cf1311264eb29971a9323533c4e3498f905e595a443c3e3110d26264b1896b83ae2872200c3e505650ebe1d784008d1f166c2cc8adf0d1e2aea4b4c6c529ad258e4218ac0929f166c2cc8b14929b213c87688d2925f1dfc42588d2925b56dc43ed42310f924760688106922f106492549138d8e54ca487c6c52a65242e1dc93c28d1f13a42d8868e882b0acc1f284148fa31f44bbf9088882b1044014801f082a20ec2f485cb0f4e05cc2a448cf8052005c1db88ce91f7104c20785b309d2235606984c4919f0344466d743028206d2457c6d529fd224630585fd0826103c2d980d309964b7c36948878de60ac243ec6d529ad06f61dd81bc893741e483a849b20f921ce1f2954a90cb16cc6bb4851aa0a1aa44d2892709491f8e16683df2b891f46842845708ba49c23cec7c504991e461d08aee8edb0e949a28d068ed70b341a883d306651cf62b082f08dd71a1c3a646b38b765eaa358c0f30df91a8e9df85d68d1f104c20795268d1b090c14446418b4e1f9420984150c8110f62d4843c8cef19dc58786af14c919de35486ab14a519d61eb93fe857b09bc15e81508ce70e3c142465187ea0fdc91746418b92164a31ec3e12a95189655d8419158d188e2bf81b8857b233c15e4621a64651b22f3c5e715b220a45b145e79062179a30bc7bb102918561d496808be312f49ac45e7904a2b922efcb2710562cba2edc3af07b210022a3c44712a514f61f081ce8a5b09bcacd451f88ba428228ec83b0eb9136e0fe82888987249c25044c18bbe)))) (q (q (ReplayFast.packedGroup 6 0x1fac3f4866528361a144cd902880b3016482383fd0013002480943fd9f82194c02c90471fde001c7d4821b1e6e00cc3f487e70f7a411437488a50e021f5c8dc8f9900ee15147b487b7053a197482040599f8201647f780071f52086c79b8033284222c445b939d12361ba4822852300fe404c1fe896e8a473fbc0038fa904363cdc0198fc100b2508445b946b1f32062c04143fda912036a10dcfef07220e5410d852307fa1f1411e83348a47001c7d482e50f9e41121fec21b000e3fbc1c583950f9e0c0c00b87c5208e1fac1ca858f047a450c53f8fc08437005c0038fa91fde3f643f4838b0fce0e5481483fd0bd6404c32388af0a461ef444893bd0606407c802872708a6086c0258dcf15123f04b3d874d0f6e5c1c8f948af800e3ea417287bd2089148e00b902907fa17ac8098647000e3ea47ec838b072a1ef444893bd0606407c802872708a6012c6e78a890e9a573c8f943fda052001c7d48fef07160e441fe8395208e1f74a3c900510fa22bc19b8523277a404c33397848a4706740038fa905b60b8c7c180470a46510a457d479200a001c7d48fd9072e1fa41c587e5119e3e0c02381a10a4622bc16d878b028218cc089903b050e3e64138831719d60d1c5c548af800e22bc7d448cf800e3ea417188afa77a51ec8094891800e3ea430e8891273a259c33797a90e3a401423d903a9123001c7d4946d02023d4243ec0070491086e0038fa90c3a1fa43f385eb202601b4ad290410cba086cad1830b2e0a3e62326c7c5208d0a36802903b000e3ea41cb8591071616147a8828d099609d46814641822e4cfc1c281b88c4b005c145828701524e222fec39307120c022a3c26f2b0110f600b80c52ebd103e00b80cb22790bee89a90530302417a160c0172b2644f2044c0170c6e55d2012c2c105f63a2200fc49709a20bec749401781122c8c00b896b1439005e50e854716d2007c2ab8b1f004a007c2a3864d143a17f400b8b332f5631bc3c68aa707ba0d8c993954f02be15fc07993ab25be29d410694b7115d00964da8939004a159400f40258a8e1934207843d2eca00942eb460ba96a3a6a21ec8fb1121104e079954e882324d4492440f8abe007a044c563003d00a607983e109550096267841315d5007e01284110896007c59185470112159c207843d143a00a45a0887d03b213044ff89f5139616ec2f3c4d70b571a8ca034029811200a49ac96f30b6a508c06989c08983173429e443d803e2c8c044840f0822112c2a38025005223ec4e98aeb2e8e13045638ae5157618942dd85d7087a254c1db80d1119e248c49981b5023e142428885770ec2128434f91e48983007c3208b22881f151c01280290bce274c55a4089803e2c8c2a38025011220745578ab48113007c591854708221534548860b0bfa5d0c0448aaf081e034c2d588fb0da50226208854d2e8616bc00f8b230a8e2a4404488fb108e103e20781d9087b0094bc8440f93be13445784089804a216c9ac80d31451007e00f85c90822156401480170b524cb499d8391065203f407d8088803f009421e89d9082215445668a11028e00a400f81750ab2112c30585fd002e103c2d48737265a292c0698abb0c4a253436c91950d5e2b7a21ec4110ab2182c2fe8029002e103c2d48737265a034c4a686d913f610f44e381d3144628642608a04938f103c4ef89eb138e130620c86af1ff61304960443d8ab216a40148017265a034c4a689fb087a29324fdca3903a627ea526c823166527962e38812929b00a496f89c12de51046208894d1645270630585fd2eee594c36a464183b22792208c0250c1617f401480170ac2156455b82f112e6172432085a914de1cdc996933b149a034c15a89c10db23f3a044c411081e022250ec0251581253601289e503b22b02012c94d004a4c7430585fd01a24d8446794230da2136a4a6d31d004a182c2fe80d126c2508c368802506e647e2457d407164d1e261d5934e86a30f4c1a847438b76501a308d119242a49b2302c0d1050917c62768742882b2084a67435186a24eaa012c60b0bfa00944a685b5115e00942da94ff0c2217c4012d361004a215420a860b0bfa1b6457345df86d25a6a012d3611156184427883ad25e222ac59185470bbe1e245a086050c22133c014801f004a154c32685d715e205e44a9946f133e0754ba440258f120eb430286110052007c00b802501fa5e9c0a083692d3628741fd4789a6c22bbc2ad878895df182c9b085fd2e221b645774af193be271c4a489fa95df105442a8ae788061f6c3a24a918b7616e45a6460591660dbc04f85fd002e1814a85820d14cb1f54128460591661f541b7809f0c0a17f400f801704a2093c106944926fd28ce1ec88148ffb4c2419847898c2222ac27847438d0e1d2a33bc7d5286d19362dd8b328c23104c308427f875a09fa308c8ab16462bbc5758371081e18443a192a908224b2433b8aef0c9a08f48578451075a0fec1eb82f08c9b18443a1840f25521e2404a8629082a4bbc20892c9244601b43fe9259052a1934458939d2812439407d82af14e91ff61238789882a18443a192ef08224b2420792a90cee2bbc2fe8017041a090411b824324b20ea491190af052a1144a0f8a6e8e8719dc30585fd0d121b5233bc60b0bfa19dc51986d48cef184457784150822103c96492ef2552) (q (ReplayFast.packedGroup 6 0x5ca5e4259802e55d2126c0172b59089e00b95b08433005ca4a4215802e57820fcc0172aad07de00b955c8333005c3c3418b802e1ada0a8c0170ef102f600b9378814b005c8fe4087802e225a035c0172849018e00b877680bf005c2024059802e184a015c0170055015e01a845100c5012e2e587a7102501061ab93b0807f1914451402d8a4206648db400980ea157c16785f727d90016002818b0cd600fc43e4005831619ac01f800704a200141268150800b07e41138009007e062ca3d866b0fd616442c287e70f9600142f088530ab2021c035967527de015c02586350856017c26481f701f6114c0164005871600fc1c883fb000e0e541c5803f00121f2c18187c103f2062ca3d866b0b1616142c78005042a068412c843f00d500160fc8227001200fc0c584630cd651ec035804b00ae021c3f287e710b61c1400280bd0e8d0016335806b0f9602943e080070fca1f9c0208dcd0c3e0864281852100b219bc4b3888d273a51b47cf80051ed502f63f587e7017907e601f818b0cd607e20fbc0071fba3e8480781f720150afe279828d8b3e51c212cc521275e159c0898548844f00fc0c58227072e0e44158866b000e0944126c38b0b0a03ec0dd4227802e1fa43f581eb0442184c00487e72872062c335803f000e094400487cb0c7e012c113842b071656da113c38b0b0a14840dc421b809610aa10cc6450c8640fa10bc0172eb619f20c5c18b0faa002210ac007042a3e7c7d382e71ed508567bf82e505d23dc20c5c03f03f2085c0c58f79000e0e541c583011f963f841c883fb07e2063c04f8bb88317085c0fc800704920e2c2c2818b087e3fe47e58fe107e20e441c583fb000e3e941cb85910b0a405410a80fb1e920a14262826f093a33d210acfe10b160e441ca8f5f2b72073c03591bd0a82150c81383371f220c5c222418b9f963f841f8839107160fec0038fa5072a015c444830319b60854138818a842f001c7d28fe103f255cc124807305c63de41c5839107f606847e583f1000e3e941718f790b160e4410a80fb02023d7c0e782c102263e440c481c116e508561c58585037507e600382508323229c374418b8c3e40820a8c58b072256e206dc2590d4a5bbc0cf40a5800e187430c8fa680d71eb403540879f963f242298fc680b33d247a384531e8900b602c9019005a3d7202fc05f0e3a405a040c2a90e0501664c9901680af001c1cb838b050a187c42c40418e66584a01fc7d9001100f60528d708013021c00487c7007e404c01e8f3708ae001c7d4861d00ae516201ed0470012010411c803f20263f040368009000e3ea430e87eb072e0e2c7ec8059132e410401e9005044e407c0808f51050a0a3445681510e6a125c4528421283900f603881a5000e3ea430e9479208a55bc217896702264e7401e8f8280b33f0401f90130c8e001c7d4844f08a6401480f947908f6040481d8f5101fe09d438e8f6905260afa020d047007e404c0038fa9072e0e2c2c58391072a163c7cc85490a5e01047e0833d12b20c6c2278453200a407c23d8fd9050e40ec1388cf0808308e4004403f801200fc3ed9028807f01648238009000e3ea430e864501023e0c01e939d12ce00fc80f866f0e4e3f6201fc009008202047c1803d273a259c454897500b2411c10b904101b612ec01f8f5081b719140038fa90c3a1fac3f2866f042a1c14884903a807f001c7d4861d092e12e481d8275007d02060038fa900820cec29085f70c6a218c81d849701023d4401c827503f20c244548f691106558a040c0410a42218c19d85f701b612ec80f845f0101036e2c5839101b65e9201ec0071f5200f43e9904481b7010402c90470012001c7d497850bee1f4c19d90451f0655bc9d0803c8083064402080db112a3e6206dc58b0722050cbd240418082021e0c590288083036c79b901f1fb206440038fa9200a18a40208059208e191410c872728163f044b691bd28d6150c043805d1f31036e0c8900501b640a410d901f1fb2089e0038fa90b160e4417f8f5101f656e210dc0071f52434c08090411ea219b47ec4191a00a001c7d4818b2052117422c8f37203e434c82081011ea2077c3338fc11fb21c4c14a854683171f6c00440db848a0022040c1df1e6d01663e380099fde086c79b808101b640a402c8009000e3ea430e803308ae51644b3939d066501660038fa901b640a430e808100b23fbc10d8f37208e1914113947b2026115c4cd945902fe062c0c889651f323e0c9ef8113097e55da113c0db000e086c12640db8c9a005c7f780071f52086c79b80330fd60e542c787cf208a1ba4452870129663f040f591428103020406d9013237a199c1c883952f0a55f206dc017010207ac10d8fef000e3ea43f583970fd20e2c1ca82272052196c309862d0c5e18acbb4904501b640ec7ec828705ca09c466e4333915e07ea113c0071f52086c79b8fef0326266a040c30b1fde001c7d4821b1e6e00cc1c883951f820cd4199878507f901667f780071f52086c79b803307220e5402c830b0102089c7e0833300fe0ff6809906f11624e7437490450f7622bcb509028844f088c02c408187220e5419a807d066d01667f7821b1e6e1fac3f4858b0b1e0164040807d20263e640c583fd208e152418b852f1c22089c06d8457283618bc81443fd8102404c79b80071f52) (ReplayFast.packedGroup 6 0x1e060e581c90afe1e02511c013001e05e243ec82910422fb2114c3db04ba0aac11487e5077221f4b5480a490fb0ee43f283db04ba4ecc43e49c18dde1b6a4dcc9b913811ece00387b2804b0f54448401f803e009228fc4590a3d28761a196ca93e30adc4f84743904a1d0a34ec8350d39223639897308ef3251c3bc47e3802622323bbc3570fc5060e0cb8182867b0e3c19e466f907a1dda25ac4b50cdd11be23790d29433001c7ce433190560cc250ac3c726550b861d182e084d709d41354a07acde58721bdc37b2d5d084e3f0821293f706a4b7f49f787465ab2333c3b30ccd27d631596fa93e30e9cb1f433386ae0cca1cbd1d92ec50cf61cb833c867720ec19d475f85aa1d7a4f3c8332189277e1ec883f0565005ea4780171255017e41b805e9373277c1dc89b893bf07b40f7892d139927464ef9133052648b24e6c7e52dd527262d084471205271e1f183988c0b0edc30249c386d621424dec03927ae4f72496c92d070a18342ff85b5284656dc36a81ab100524b61c2892c93371834303899a925b18342ff892c93770d04163970e93731b1cbb7491b8e6a0aba440c82118dd21061a996188ecf07ac0f689eb2daa0ab23b2c4ef10810df61ba894c8423265c06d41e38fb228720d5c7c90f9a55ca06dc015003a008c06d836b2ae61f3c33240db938e16bc50c896b06fa281c0d581e301b627340ec8a9883c727dc0ec8b52835718342ff88d30776211c40195b70da9036e3f680db12d618342ff81e92ae61a2436981ab138627c448d89fb13e906ae30685ff0da607641a38a5d169e0aec440923681b71f7c0f581e303d20cfc1b089b903b2074c52e89bb155628ac1df82c71422285453b83f904aa2404481819f133e06ac0d68fd31f563e6c06d87670eca08424dcc7df03d6078c0f489d1138626e44f783bf058e075c2cd89bd1422272415a825527ce1e4448089030ece1d940cf899f035606b47d58f9b01b608460f98210938f25ac1be80272de6271c19f8361144627dc4e689d1138627bc4f383bf03ae1db44de82b514222722511c1d915322d4c59b8aab143f0b1cb6949c7804e5bcc00a8141143225ac1be860d0bfe007401195730d121a2c43286d329a228744e381d915322bb45a98b05166e0d1c20c9278943b1f54ab94a198fa61f3cab9498f8b36263a50aca5d056a29da508c1eb03da0f844e54a07873a0e7c51f4a058b762032500c7e104aa1b9410949ff905e20a45b241bd8b6a06f24fdc9d50576270a4fad267239a0b9491b49eb93d628f453682bb14f527ae4f58a47057229824f5c2b5056e2b524f0c731239d277e36e8611052e0a5488849db84aa4fa24ecc9d914ce29843548a4e93b327645ad86ad1621276635786ab1615272e07982aa92d70dc44b5496fa3be48dc13790dc92d75174ab9488196a61aac52e485191560df217dd13505f606240c7905086fb158c4b5860d002a009c3078023139616a455e81d30ab215440a0850103720e2c1be8a3510ca22021bec5a9002a009c2b18559028206e41db839b265a02d42b0855106fa25bc4ec8a0710a22a724ecc5a903720e2c30780270a021834011886513b222062e4888093b3287c50a8a250d5e54fa4b7ca611402214642985c912dd0df6416837d147e295c4a78a5a86fb219435582bb105a21441a3837d1a0e541457e437d934a26a446089072d3e0df41fc4851952a2a2454684d3083221424e5c56313c1271e4e189f7139a17fc00a80270c1e1e2c0a089e710ca1da44ed93c70d5e4c1a4b7c5a90aa2158c00a80270c1e15642f181410a0225bc1c581b892eb271c4ba8b2a938f2b6c56a881f15c1270630685ff261e0edc368976e93371ac437e8442932f0dd404f975a932720f4200498d8f2a0c824bac823105a2d7a4b5c5630ab225aa4b7c60d00461764a43496b804e5bca4acc95912d6456422d915092d7114422a915292b3415c82a844d20b125363449572928f1f941dd9348923727c435589f686430b1c190469d8d6a246c40c857f0b124db41c4869c92370e141c7936d0b061a7248cc2ff2769027604e81ff048d23ee60884d517fd096615882590555233e3ef859f10b915de25185770a1122e62e4867c916f0f8407981c8915f1e9437b973e915b171c55948a3856a4f9a00bc0eb002d22261d685a903c222240dc4897839e59bc174489186e25312446c02100361992444d7a30f0e56ba044c25d011121f612e84ab01130aac9a38089050921162e3884507b2205a42cc5cb10251fae2e48329002e07323ebc69f29fd017e2e385a7102e017c40c47b384fa0a041cc47ad8b8e1bfa3c3c0a9009a005a3c2c1cf0f030e140dd47798b4e17241dd81b903c2556419481cd0152005a35dc3b92af65a1c9b686bb00b1017e32e936d0d26017a3bbc7a92b991c0603d938c8d6f1a4c32f8058824b214c09246a589e616e4299467d8b4a139c2f1463980a257f42188639100519be34a80ad0929005e00b89188627005c189466d802e589a333c0172ee1199600b97608c9b005cb254629802e5842309c0172e9d164600b973c8a8f005cb0f4545802e58b2291c0170f0112fe00b960088c7005c45c4445802e5c2221fc0172be510be00b8946880b005cb0643fd802e45ca19ec0172c450cee00b95b28667005c4c642ff802e1eca174c0172ba90b3e00b93d28583))) (q (ReplayFast.packedGroup 6 0x27142878a3b03a627f2287c9c508c216a42878b610b92226a42ec85d2881271641e86b70b52171c3f385510a1e125ca80856313e6074c5188aa107ca247ea488a072bf623da39ec9f903a628da230c5510a1e156439e8461167621b6429886c88c31cf428784611372214c59244618e7a158c2ac89bf13c616a42ce85c90fc2125c2b08407081a102420584cf0bc2118449284a3016a4d2c0f0811f10c60e1428481cd12623d549528ff11046222c2df8b4888c3101c2068409123e24d4284811f02420634aed8461151526fe2d485c90ab2158c3f293591d36556442494a50282535c25a86408e7b15642b1873d0b3a1f84206840b137e24c450d81a90b86222a4dfc5a90b3a101c20685070a121d8408f97932bb606e41db89c5137e048450449c58fc2103420581a90b86074c44589f9138a267441194ce8e7b1cf4510496ba4021422436c4ef13711cf60e9856313d1143e28789ef0352170c4368b2d0e7a16740e9896b1d351cf64f781a90a1e170c4368b2d0fc2101c206840b1116248439e89ffae26128a39ec9ef037e1cf2436c40d081621b2287c9ff13d62cb428783bb13fe15842038409109254e4bc9877129ae551c3b086330d3e4a942a38a1113ca012c9044a1194222d0a287c81d29ae1a7c469876113fe101c206840b2a722c642ce84a1124a24d4a4d850e9423101c206840b0b3a1284208850693d7101c20589ea93fb158c4fe49ef93de4d6405a8a1b0ef20f841ee83e50ac21cdc2038a1115ea29f453584d30d5a0e7ca719643118528464138a73154a295415c82550dca1ab41cf94e3042622ea4f7cb2d0ac2101c20586a9105a16841d09505134a249c4f784a0941b28e421549ff8ac227be2698ae880bf0f8c02f49eb87421684354882d279254124ecc85d127e14ca4ebd4cf0d5e27564d289270951270e49f89330a1126e62e485a90bc526864eb94c71589233e2e081a9081a102c467893f0ad5266e3ef8407081a102c2d0888b1242267425494cf0d52298a4cbcabf13be2c72436c5a10d5221b24b5c96b13c525d609c8b3a92d704e458c494d9d4a2ae22bed0f30af915ae2068409028e14ca286c50d0ad61442341c2010d0609421a9c2cd06a62c2491d802a925b24b495d845125b524b622e8457254924662d780bd0a51225e363883529ad2176205840d10b9222603d917490a35dd4b3847eb881e441405947878256103a3b7c5c90ecf0bfc0e6476589725d5a35dc39f2f011ade2d487648c8319042c9466d8d3e2074a6b40c780560504063972e8ccf508c752842129ad189607982ae8c1f20f44f2460d88be022a303c76f03f503d6319869500b1005600a80f4845300541144017802a005a2ffc0150f0d164600a89188a8f005435b4545802a1aea291c0150fd5017e00a805e8a3b005444b44bf802a2222231c0150c49103e00a840e887b005421e4313802a0c4a222c0150cd910fe00a8666885f00542c8437d802a151a19dc0150a890cce00a852285ff005425f42e9802a118a160c0150889086600a843e842b00542174211802a0cea0fcc015066507de00a82fe83df005417441ed802a0b020f5c015043107a600a821483c700540fc41ab802a07da0ccc0150331062e00a818a82a300540a840bd802a02f2052c0150149021e00a808680c700540314059802a0162015c015005501a603494a0804706d40db8385003b15fc0e64015802a008c00e81e312d607b40f48605142227ac2e98997129a0cfc1b5836103de27fc1088adb13aa06ac57041e383da07a4302801d004600544b5899703c607ac4cd81ef8a3a52420f5c5d30c1a17fc4ff821115b6291c57081eb0da6578c56a41eb932e27544a6833f06d60d840d5ca83153e0b1c50e96d31592153456140db8f4e57da013c3cf263d00760118015003a07ac0f781e910a2270c1d983030f9e092200ec96b003a009c56781ab06fa036c40e89a113fd036e0f681e90c0a036a0d5c96b1372183c1084015802a008e53d892c802b008c0f681e90356181430686070bfe005400e87670b521d94369897509d6139c21689d92716491c92882f1089e29fc92f497583561d9c2d488ac8ecf265c4b589ee804706ac4cb896b13de07b40f486050fce25ac00a801d004616a43b28a5d13d506ae0d5837d12d628ac4f741ab92d607bc0f4892d0ece29d41d9836b03560c0a3b3c5ff0c1a26e449686d312d625d400e8027042228345238ad515b61aac93589eb0ece265c1ed89d502e62a7c0a291ae93df27bc53b494789c6042a496c92d128d29ee0138a29129a0dd44e94a2b938625324f7ca7b13de28aa53fc015003a008c42887cf0fb619924f7ca772e9a074c4f74a67876656da52ec3e314b9279e1dd89e685470954151460f8c1a181c2ff860f14ce2b3c5a9882d16a126f605389bc94f75d34bc54a77941a5d345674a7590a2216a537c3a7299e1abc9484a6d8d564c62533ca6715aa20ac56d4a67905e20c45ad49ff93fe2d5a28ec01d004e1472530c59b2612341a52ec61310a1296e3de830294af16e42eb4a4f934626a446d8907297527fe4ff8ae110422b6a526c74b0d261d32104c849221503de104864c81eb03dc07a802b097e5be2525c689147f5ecc12746238c46073251ec6090da928e6007938c910b1abc4424a35815a12bc47b4a298efa54da512c3bb2ee5) (q (ReplayFast.packedGroup 6 0x3a6c28180b50f0e0d4449084a30952135434f8975109e535a1a8c5c103521034204840b127a222c1a8853293370cdc112885d133626862cb859915fd266e112833710ba09fc0bf899b12622cb4203840d1d36047c28481d71341266e42e827f0b8206a42068409081624f4445853313364d644fe499b93363a6c4fe499b8f0e0d442818b2c86a3101c204835090bb09fc2e081a90362101c206840908162d5459c8b0726b23a6c281859d0f0e047c2848931127a222c29983519fe6070403d8f5684ff17040d481b1080e103420587df04fe4cbca8895c90b2a02d4445885d13b224844ce878d028605341a8857d03ae297c5158b068afb101c2058a4914562ae21a8c35111662a8cb198a4284ff1fb43ef85c10352101c206840b14225d1c4f7888b13b20eb4498814d04fe14242be811f15022a3c0da92692a2e02d4068881d133509fe13f8aa894bb5e543fb4a1183622ce42be8a9a866f08942d995c726c2034c99781bb26b2219406c8387070a04ac467856b023e284419b8a0f105e2772467c1bb070a28e40e4878502ba233c1744a3981de28e2528d54f06fe28e6075802a93bb1034510828d14110cde2dc811f080e10342048a37167e2b7400b85970a122d9c4ee89310fc20c4c49e878d0f2a14cc558814306c60cda508c5b913de27f60eb8adc93df06a40eb8ac50afa2a1244dc59f113515f63ef8407081a102c2cf87690af925ae203840d0816165c4b5497785d25242112c22513c51f5e1bf83dd0b5e07240e781670b12103c3f589c286ff03bcaa443138b721034204974510ba21ac1bf9432844b15ac3eb8225062625da4eec82f10522d9a189c3ad028e050c18981b90b5e1fc45104313828e0c4c50d476b93ba175a189c143028e27bc1d6814928de1dac18992f1155127be1d6813d009a28840dd83d7003927764ab84a28ed7050c00d807b00f201bc4ee81410ed62aa24eec187080e1024290909092ab2cfc4108b428faf15ac3eb89dd03aa286c4a6c81d22711f5e112856b03aa102420685b90a6621ac4aa893f133e248c203840b03b227f49ac80b50fae25342cc84a309aa27bc25447d7a6c2102420685b90a6621ac4d887d715fe285c9ac8e9b018202f425f80ef2a9228423ebd359016a16d4204840d0b7214cc49f8923080e102c2cc87d7095127f6203840b13fa288451b8a0f0b5e166c9b0974326be285c50180b514571abc25449fd8b7227f45628add23b2166cba18a850bae29241d284cf299e1fdc55c869f2b6e034c31c83851d0e073a4fec5b913fa175c5158b1893fb16642cd89fc945716bc9af947f075a0f5ca16852b099e103c07781c92a9206540844a11962e31bc55149c58c7224aa4e1c0bd2995233e2c487ea8c7303bc4e2451d875a0f5c28e4503877616d431c81bd00aa45bc2188635144908962b582250a0614ac0d884070812233c5088ff10ace11cc4e18f229423140c29581b10ace089446784091422270e2cb8407081a10240c3818d13861a92508c46508fe3c9a505c0752ef24fb2467c5970b7e1f84203840d14ba276449888ce93df1a7c56b80d12a6629243578adc8fe30f5c00e947e844b089450d87f1227227762b5897783b22afa3f8c56b0fe22cc2467c1810a111fc60ec883f157d15ae0d88b20897f52449ac8e9b0bfe24aa112c1d30b8215ac467893f126608940d8840703aa2d645688b551d3620e408f88d30ec21432112c8cf028e06a40d88a2b03aa16745aa8ea5160d06c60d8822516611186203840d08162842112c9ef08c221141ec87c729ed06c60d8936108c106c65318a390b7e27bc505846114a208943f889770b5212fc0d88a17119e27724bbca6308c22944203840d12ee249449a85a9296a51fa4bbca0b08c2101c205897709451fc6230840708162c4c25984bf016a28dc25181a914ba2482112ca391416118411287610fe21a7c2df8a51080e1034204840b0a0e24c449b893d14ba249c29981a90942050cbd18a1694c729442cf859d165a3a9457c4a0b88c2215c5288a0b0b3e2cb423082250ec2133c50585950bc61724528859d0ad21544203947f023e1434498893d1d4a2c0c50b856b14c5282e2308857099e11842d48bf71662133c2d48a6b147106c62308a51080e1034204947f075a047c0d88a0a94d7178c2e485b708c22944203840d081251fc1d6811f24d2282e2848931127a297429881a90f2a282a531c56313b92976206840b0fc216fc4454a518ab22c6242ec40d08122172523c5d90b5251fc25987e70ada28d40c24a398aa22c72515c7e10b7e2762508c59d0823128c208850893fb4d84589446188c22afa4f9caff2b5227724f7c46110ae2afa4ecc40d0812276241bce9f106e38524e2c0eb017a2192230c56308c11cf641e88b888c3278c2ac8b1908c2271439e81d3142d1cf64e285a913de158406988651d4a56dc39e83b313e6214caa1867c93e7167c0e98a31141220b444d49c5938a27bc2a88461137226fc40e88530fb227cc5a48b030b3e27e6adb889b07662a5a4f9c9ef137220744b985c90e6e16a42308561080e102429589f301a62194adb80c90f0a0e1429180ef00aa011c9c69271032642424f9cb0d14a22c5c5388b132bce167c3558447888e26ba4f7c46109ce2be24e2c4610b8e20f433e8af89137101c2068d070a1f1da49f9446188c2) (ReplayFast.packedGroup 6 0x291c6ba85928aab16a40f081b9009a0f743b780a90651151e1e9835929890bf617e8402898704642614531906a5c8a261c07d02f1112632e94af28e5074633181d08817102c02c41d1a6ee112403d81d089531f74340875f00b10cce19987dd0d025a9c02c44a385aa55e2230c7ab0f420162222c26305fd103651c81ce881713ecb0b44098dda1a720d8c3d70b9a06c433a44078eaa26ea189c40f26b1005e1f28016825f4c2ca958387070a032c060812e832f219406985b301b204ac46741618b9a13d42d781cb039e1e140f18391284d04e612a80268017065c005856b02722c740b0831286a30edca07416f8b9a28e40e5816f0f090c4e2ab89e282c32c740b081d50b36101c205936106265e9c05a80d101960d42189d3610b36101c2058313016a013406883518182111450b8a030d5e275420a4313a6be286c2d7857f10420f5c33a966f01d60cec1a841619042075458e880502c2226c0ec8a0f150a17341d9824d2b6e2ae418981bb036a160c09d84088627166c05a80d112ea29220b0c16103b22b120b0c54d163904e60cb8b1d0272002c2b58161165a08542dd87e11d36047c18981a903aa25acb8889e886274d6405a85bb0fc2101c2059361142e16642308313109e28c426a876a86274d6405a8e9b080e103420588d329ae45bc34f9003062511869ac80b51d36047c40e85d511a611843be8a2082c304e42b58abf03b2278a09cc00b0ad6065c58e8161094604e408f85bb0fc206a44b58b1889473a6c5964161804628dca638ea51442285c26184d10aaa0bc2011c1612a9655341c683850946008c0dc80cb0b02047451c44a3826a04ac51c440994721e040e781e3071e02ca1a4d4d70f96289210ac5cd0cea0f5c9ac8e9b036317fc0e6416f8182078a005c19700162cc44cb8b2d03622c840eb816f042a2c743d38a1b2b7e20ec592421589aa27aa0b7c1d7105e166c1a48a1b15f220bca4889c502de08541a8ca9311362c621a4cb03144e27144fc8b34866f533c15a9330849b13f40b4813128c9002e00588331661002e126800b1d4a2c5a005c1b12e460cdc25188d329ae0eec86285b5001657f49ac4337849a0cdc4ef8abe866f2b2c9b08b02849b0eec2da81b1080e10342058497066e12a429894d711a6431434f876106920d44204800b168a2cd41268b468a63212c4198ae289530cdc0d884a910662d645b08b4b09aa130c2a68b4289871664203840b13fe101c2068925126a182a254c337092e0eec2da81b129ae234c862869f0ec20d2420497230016128e51381d71689102624b83510362101c206840b16b22d0c5b0824d8a0e1354261893680171dc431985f3080e002c2f784090f4e012c2a3824d254648643cc94d9132a49c448a831529d50cde24b81b1080e10342059533145254dc0d588470d3e0d443b084a30a0e24dc49384a1066e2d1413f8b5889472cd413f8b42866f134458e827f0aa62bd213fc6ef009508961eb83ae832f0cdc11281b1032e56a4a63937b261654ac1c3838501960304097827f09462c4c2cc8b54894706c42cd85a1160d09fe05a81b1080e1034205827f16aa2c1c5168a5f0fbe06a42e086af0627222c49084a884ff02d4206840b0b7209fc0d489fd0fbe075c44589210af9058e0ac809f034d05660ac8163081d09fe42e8a36825f04bc51c82e90391065e112833704fe065c9ac8e9b2ab203040958351094614c451084bf147229441748b4328de2aa43f08ac50f2a20a418945319d36047c203840d08121424498893d2e8a286c74d812b2ab212fc5288b310f2a2a92251ce9b0256047caac81b1080e10342048b39145a142425f8a5112622d64556893d0b7e1e5429843518362268459c859d160d065e0d881970b2a15a42b79747265e28445aa41978362101c206840906a2047c09a812b032e28dc5aa8b3f14722944284892b156224c45b3893d0f2a5d120cbc351025604d408f8407081a102c3ef84a30a1224c449b893b127a249c4388197016a034449f8a171456280a49fc0d1018202d40d88a3905d251bc42e857d127e2c1a0cbc137025604d408f81b112aa28b454d8a510f02226c3b48aad032e20744dd958d15a1255609b812b026a047c20486a502861e044ee882f1042283c4b18a3a8f0328e43c044a383622ce45108a3914a224ac554895516861e5418943518362103420484a316722cfc5108aff0b720d44bd381b500462b141db8143105e29642998943299d0d4606580c106a22172251c1b109462d545838a2d13ae032c060893f06a22b424ebc1b1080e1034a8881b515360edc3b48a5f1337141c9f894e0927f06c4203840b016a032c06080d105d2297c45b86af14f212a4aef95288947128c59685b9081a102442e9511036a0edc4cd893f0a66050c0118a0f141220bc44d499b880e1034499899f0a0e1da45478a85148220bca67485d816a032c06080d110ba0ba4a488af914aa25d6203840b0d5e12a449389a5299e10544178ae290bb101c2058a0f1406285c41789d68947101c2068409081651fcbd3857f016a032c06080d106a228dc5018a170d5e12a44908927127a2694ba284150f1a5aec51d435185d21fc213fc225066e09fc2518b2d10ba2684203840d26b23a6c281811f0f0e14241a889308947266c19b822510ba268413f817f080e102c59f89f326b2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x5c410a8599049a282456b4b07960e2c2a47fc599127223fca7e4b0b83aa32aa57fc3ad01a25d0c9788aff06d25314584c38f26852c1e0b793050b76166450481d51606329a582c3a515052c0e98e816e960313442eb4aff999232d46358a1118f12bf657d8dad105636aa57dc821104a36a257ccecf10563b4257bc82510423baa57ad47b0a86534a579c4d117e11a1e276868695e30f3c3f0973695df173410a851d2e8d1bae34f86ea8d0f1a1c375956714f92bb6a2181b495d73324a678c4691230f5c4484ae98b7632aa0b9c07d02e52b9e5cd94cf18552b9635486ad17392b8e35486ad18892a061b48a8095c3134426a8ea695bf075462b4add9936135c6464acb906220bc7664a83903e5cea53dc06b14f529ce4168aca93d31c8454149e3906a29ca027c04f13d1276641989d8931b0f6c4f142a3856e0a8a1e5c3cb1319297e53193c494170f0c52f446988d2282a13fc83b04fd128e3d184a28bdf0ea42f7484187b6210250ac3e5142909ae3ef826a956720b49ed498d829226324e9ca2913a505be0b78ab315b7076455ec1d716f105be559816f03b22ffa0b7cab302de076455e4ad79c523bac6f08a111dad2af656b8599157a2ea256bc81d105220bc2008eee95ab13447204ad1a99e2e32559ce4d156613442a98e4082a30ed40a887fe959f398426a8e4c959b20a460a4acb8d525c2a564c2350511218620e841b10c12b1e2de8c7e958b16642cb8c0095870ad45cd4aab8d5a2aaa375c4ed0dd52b06356897a956b0b1cb8b4ab39566075c0ec8b79156607645d48ab303b22ffc55981d902de2ad453f8abd8b9a304c55e816101de03ac0f789c3070a032c55fc1e303992af61268171157a2f4c1a08bbe957b0cdc5e98bbf18162e4c3b482c7076e0344a7d8e9c956b2074414882f080230ba451c39f114513d62e684f502c2556c07780fd13850cde1d0833695672ac45598ab5103a2f8c2a68171049a2aea0b0c5af0b9a058406587849577398c72d8dff142236e255acab308022ad42008e650a9a09342dd8ab99cc6396c5308db8956b2acc507424d8b9a093455a80cb018228e40f181ca956f1f7c3b48343058e04842bc4ab58b9a093409d878103c628e451b4ab382de2ac65f18aad83aa31fa0b7c7e50b9a16d49ac955902de190425a834882770ecc09d81b495570adc3964aa98b9a1f94a6b85b526b2556425a864102dd2a9e0ea8c7c954b39544128e58954734f43548d3e947b1b947304a37839e0e3c51b878493a31f34b584783ace61e0c02c41bd841a014c02781bc8e6328f43ee461193a2184237dc6930caa1cc437d4285847e50d41424a9f86de093a37ed4af0df92a762e59654953730240ea8c9e9533519cbc34a979296093a529c25f01651bf652986fc952b0a2cb7686d095271964127446380d6118a548cbc703aa319a547c20104952a364108ecc951701e4037824e951317dc8b54a85a4b62a0c973871325dd2a0e386871d25d11b863708288950307f4b10934294ff166c2cc8c0694fb1d2c526870281af13d406b4a7b805602940594a798f82152253bd3552df929d672b88211cb1283e5078e6494e709fc204805894e320bc4148eee94c7298c4188829105e3c52535c831105e3baa534ce61104a3992531ca631042209473f4a639d0220ac7414a5f878a0efc63c4a59a64a0a2252ac83b0801294e130828a938f1f9c12e89c694930a2c144805300d5291e2fb85fb0bf20b649ea46998d3202c424a46cf8d9e1af402c47cb88c21522182c7cb0fb20c123e1c7b90f860c12521d0ad0a3e294c94c4a4194822f741a08bca94830d141a38db4946328c46f2492d925a29a251ec5f70f1528ee3728eb0946f160c0594165802205040de415b82ca056a06bc3b70b0213f498681b901ae0502518ce2d1db628447774a2d8b2e166464a4a2b8ed23252513c4d1279928863798bba82b7056c0154a1f943e331c4158cc8943f20844128cc48bdb0a14144862b0bd9286e2b8828c942f285c616882b185d285e4108825185528461a18a1e941f20847314a098e86280e26a86a293ff16ec3a184d7277e4f324fec2f7021e28942fd8a3c93f31bc43a549f3896a5bd20fbc1f72b6927be00d800f028127ae0108115260127a6a98953d1449278e10e835f2db5130e26182aa93bb20d434ec6f30d3a548c2bf95b50f4a1e7c4eb81992d852766b4381ec93af07b4b9f497592ea39cc4128e7693ab0b4c01549a190665a1c22189972b7d151641996870a8a55ec10c87a52e7d265e3cf8218932b20c476f4975906220a4785496babae1bcc1f18689107657bc40a879f03d5257e1ed94f88127087c04996e492ab07ac3a2462382ae04ac311493f8bf64502492c59f0b423ada331c3c50cc5109e21384c6922b0edcb9048cf98c61da4656489ba8b625c2013c6e5004d222e3a18867a6a6341a430c7990be9217635486ab1a29213e34487dc8fd31fa49d9400d904620b4785400b801600322fac00b0be9212e005895e8f33002c433477d801621823b7c59f0ed25bf23b5c3a72be91d7e994886326951d561d9855485c3267c3ef970b27ca15bc170466387823682305c82110563c2a2f9c821105e39da2f7c3d9107e540a16ad347050a022416a87b28b8320944108f088afb20fc89c456ba06212cc2d487e70b8e15b44228bf7146a) (ReplayFast.packedGroup 6 0x16644678acf088a175a467c2d5064a24ac075816f15d620e42e783e52cde52443f3880910761a6405795011446281c30985af157520e62be82d4864b2bac55882d50bde0b540aa816f05aa0c942dc81d510861b5c41c894d075a16e40ea8949198a1ab441f926902ee31dc0a491ae907316646228c33164a310a192c5ef03aa30fc4218cb90d5a13540aa8cbb299e268c4d38935127216642eb88ff0ae202d4bd39797023e32b4467850a82ab210c1d683d90fce20e4a6b8e9b26b2483c0aa8667295e02ac5198399064a2fea430c86112a5081e103821895d72c9c57582d52cda0ec40ea80d1036a005c63f4aeb964e07541db82d502de0344ba19423036a27bc598949115d6005c089804716662b3c72e85b915712cce524810b0d861ae439f87350b212cc662d8c831902253c6444b27adbe0b52592c4d515ff4c24b684aeda92224ac51180870369221e3f383e32c6a09741d888871af203b4052956d0c512bae06883b729225d0c5118aec95bf0eac41f926885ab076416a44cd8b6a1f941d984cc949703cc29e837f116e15fc2c481670fd610fa035c0d1076e59b498681b506fe1614098806b2bd91336b29877f099a5dda430c99f16611336af683570d2e4e1cb10444592a6267c593401586c208745258015099a1114b5c4687a8865b240a045ab8f2a517a16ac68705aa16ac7324111822221822d5c16f0b56151c59a8ee3004a16e47768adf26b202d469386ad1b2214741d1892f1bc92b7e26a8d2712923bba2d5c16f004a32f42cc8b3309aa175c4a9899f26ce2b7c0ea8aeb0b56311c9ac86ad04aa0adc05a8279074624bc6354aeba8462bfa2d5c1d515d50b56343859902de16ec2d582d51672135472e85d712a24c4c5924b399c5239cc6378795143a05244d88dc110d6476499c8e6a952359a44a842d58b5616ec3438599155a0dfc5678e610bae25444a99313133e1d0c6b280f3116e0b540b38313164d16ae2dd86870b3205bc0ea85470b560f5c54884d5166a2ce42eb8951262631bc6778949075e38aa59cc16f0a8e1a1c0128a9109aa16ec2cc86a30e86362259ac3d701a24b7cbd3857f298a59bca4b81cc952338a476f8c6f0f2a28740a489b110d6569c76b91d91bc116ae2dd859902de2a4426a85ab0bae25449898743166916ae0b78a910b56009462745ab89aa16ec2cc85aa952338a465c8c6f0f2a28740a489b1152221ac8ec95a719612cde0798b2e966b31bc0128c48966707546634687a63a39940b7931d1cba2ccc34380f30a7a22dc597857f14464b7c5918b368d0f05bc98e8e5d16661a1c59a96531bfe28746dc4b35966a2cde593966b1bfd2cd61db80d12e864b7c0da857f165603bc075833b15752cae0e58ad5832a040a343cb3307ba1a1c3f283bb0356508c595468796662cbc075837f02de4c7472e9551166a33dc731894915aa1a1c2ad8e5b129e36e41d982cd06760c1259acb2f01d60dfc1ee83b701a25d0c96f81b50afe0cec0e69443008e042c2678ab8965f0f740e781c90afe2cba599d31d15592cc668f94cf1dc12c8e1dd8b22965f0dfc3eb8167081e4cb40818047036d2cb61dd88472ca64314590d55916412cae4e98e9b0c0227aa593ce63299e33da592cc6f1bfd2c8e4239653218a2c86a218e9a963f16e47714b1d873e0e7466f4b1b8662344a58cd36506612c5e58b8831104a2fba58bcc2d10522faa58ac81d0802297a589c6ad1cfd080e101825095af16ec732416f95ae173429e816e962313b4577c0a302152b5e56b8aef16f12b5e0eb8aef15ae2f8a587c1d717c513ee27d9578961b2c3468088311a792c36414882519fd2c2e378968a960f310c3578cc483f30edc068934703f21b42116c22d055d2c0e71482bb186907e61db825d01a25bb2063c3db076e097406881f90c0a0b540da800700a603c49c980c695df07640ea8aee895703b4078802a85ab0f6c1db825d01a20b542554afb86c2087405196bc93ab03b407889d495f32be44148831198d2be6643882519152bde41488311dd92bbe63f8ad7804a05ba555c99f08292a0613286f894770eb4bcb942d081d28261c39614929b1354653421589aa25220b7c16f13be085233ac6ad0a3b135447f88c329c508560b7894d141219d45d381d51896085412689ed0b9a05c46c18d4515f614746a98a111af928264a6816f1812075464f8215049a27b42e681711da2376c57c851d1c42284475f4675941225340b786751042209410a89ed1d9919d6504816f0cea0f5c2e681cd02d228e4b3783cf0b76253457789ed081e28ecbd3880d008e26d4518c9390216133c2eb4a09941225345ff4a09929a0754649494d82de2c0c4a68a09176a36ac0ea8c57042a09342e681711b5a353428e8d5f105628446cc4a09929a2c0c0b78a091462173441284d50b76147412682151b1e361c5308d46946328c44a68ba8946307544a68c4c94132ec40ea8c530b9a08540b8851d049a2bec6d48d5b1b2e28446a5494d929a30544a68b03141220946084a09929a28c4a118a0909aa1d0c37289b310de2aac5c94a31929a282426a87430dca26cc4378aab172628244a6816f01a25d0c3a189af133e304c60586a91a0e4f8c5df8761150128264a68b03182125360b78b07129a05bc5818b071412173428e8171042a09345184a09842a2bdc2dd85cd0a3a)) (q (ReplayFast.packedGroup 6 0x1dc45d48115294e0ff41a083db17a508261048c12939b0eec02f42098776305402fc05f04110a461488bfe921b1ab41cf88bc85230a444868c2b17da2e745c181f715ca0e7c2e189fb117a323c5e4490d96f22434608882717c526864d08ac317d5268615c82b7171924364868b930d5a3042486cb9318224c544d7936717c65c4ca9449058d5a27ea307c90511450a4660a82911826082641e85c70c1e0e1448688170cba1ef4a5782088c1f169c41e936d0ffe10843de94af0c1d25d641d950092c3083c157491f82ee462a489c5cd157d23b60789463043e1cec15748cf912e3052465cba10f2a2eb244bcbd30f2a3032133c01104cd21ae1ed821d06c207a4b6d46818d021102092c6dd024921561d995db0262213620781ba908b13bc42688d303561f3c4fc47e99282232a3e1c76905d91d0e1268aea8d8f130c4e646818e0215b632f947b055d15ae3728c148a7321142e3856d0fce16a4259856b17ee28d429c45ab907a110c4c985a90b5519361db89c683ef07dc40f882717d907de5f58823185505462d08a7281d3535c35f88970b6a10241dd87e707be05440fb80e88b57173c1f287e7123d1646340805887a72b2c7264333903a596a0aac155066604fc16a816f077a0a8c19dc3b30fce0f942e78445292259bc49595fb14461934309833b015e110c3e195f6877b05542f7813e82ab04fc1de84bf077a04fc16a815505450ef6199813f0fce0b540b783d307ca173c49581d90afa0ef42d78a070d322a821e9c333027e0b540b7817703b2075464b8c7118ba327463e83d31422210c64a8c9b2e861b5c61c86ab107e46ba1e9c149028e31c2199c13f066604ec09f8333097e076416a816f03de5a0c1dece511cae36dc4a78e4e827752441bf892b02ce103c09d8a38854707645534151906a10240a885f705450cce16a81d903aa151c63e42a38dde1642112c83b066504fe16a8eb5077a0b540b785bb07a608942d582a303b239446fe8a1d08923a6c6db84f3027e393a151c2d5077a08942d583d30b7607640ea8e5518fa4d64aac83dd284607bc0608acf19ea5db417f85d7039222dc4a880dd1ac62314151460b85aa39322e0c1ef164222da2d5c829154908961e98225077a0b540b785c10c1616ac41281d5193516ae2dd82d503aa16aa305c1d5192d170691483d38b760ef416a816f07a607640ea85c11ca25d4463e8e570c1637f46378a1d02921e544d88db710d6476499c8e4e8c1739542dd81ef1c9e2b3c4a785d71b6e254452593130e86358a2e0c2d5077a0f4c2dd816f0b82151c3638ead1d662cd43058c6f1c351b1e7618e1f18de28740a487951362375c43591d926723aea305c9af133e2c6a2e0c1d505aa0ef41e985bb02de325c2a385ab98e231bc50e81490f2a26c462e886b23b24ce464a43d3904a2a321dec3d3077a165c16a8a291d550f4e1de859b07a5112663781490b550f4e16a8eb2877b0b541e985c107a60ef440e82d51da220bc72c81d52272327a1e9c3bd103a0b540b788291042075430585b507761ffc224890b0ec21b1c8978a2911aa36dc72787d72e020f4c6fe46c785aa0ef441481d5260a31f2305c81d14ea44e464e43d3879623b449d43bd85aa0ef41e985c183b2075472c88d5193d0f4e1de965302de0b540ec81d508920f4c48987d711aa37f450e8db687a707540ec82d518fa317450e936f07a631c2224cc9711aa39421dec1d905aa0ef472c885522720b5454d43bd85aa0ef4a3e8e4c877b0b540b781d5077a11242e089ed1b6d170650e85c113da37f22e0d6b71cae253c0f78e4e889305bc16a81d5077a31f462e83ad143a4bc463843bd9ca227b464b42d583b20b5440e859902de0ef459c88cf08925c8c2da83bb29ae234c4ba912f218a1a7c3b08e9b26b2556408f9443016a39844128dc51cde13cc2859423116e24dc6808d6d11820e8ca714449919e0b5429883bd119e3982196c9a107ca110cadf94910892564419696468a6320ac73143ff903a0ffa217cc87105632221e3c5c10c163c321dec3bd085e14c41de842f119e0b5440e95bf0f1a110cb2485cf07ca1f9c2cc816f12565244b3786990286596c3ae8a072bf6288c08c84450b5e02bc309839907360f1c36389311b72398c5768e5a8d8f24f4ad38e5a878f35a467d8e751b7a380c73383c704aa2ada217c3bd10862ab20b2c84318fd03a62c886ef12c210bc0cc87e901d2059413343338f5258f4b1583570dda1bbc1998566877b0b5459c89ed16760ef22bcc1490f2a4ce21deca330d8e2ce44f682d502de283c3f283bb035654dc5148e9b2ab2274c3008761023e2c8c45b89eb077a36e473287e10b322cf459383a31bfe396c2bc8d64964f2c9c9b18b30967b33ec7018e671ad20e8c2bcc3430af128ce3638b3914661f5e0d5860107761f941ee8b371d3627ac4e941ef86fe1f5c07581ef138602f41c380cb081e0bfc6b94b3baca6283a59cc8cf155915e616382550af12cc66758cf90f2a0524ad34b2799d60f2c66d4b2583d21f72576c7692e012bae1db80d100d604ec0da92df026215fc51c8b2a957717cc73a46c785aa207451986c729ad28ce16a9305141d233e98282d583b20b5241ccc53057630c20fbc409106a07dc35f936c888b0edc0688aec864b1bbc02c42d585aa0c9425f816f15d60c9441c8e5d0b72) (q (ReplayFast.packedGroup 6 0x3ba20f2c8b701e6055c0ae80a5122d027604e8ee481c31684a0a409d813a03841db95c903f219340688609021e06d204ec25b03ca0dd404e8ca4840f0f7cb70409d92565244b1784dd01de03ac0ab809c83cb081c0f282b91b4a16841528d592e860edcae480d11b2a5c3455a8d4883cb0dd491b83ef03ca54144d2886f054a027c96f83b7122a03442bf828b020606d4164838f0256195c545846283cb0794152c3df0f525d0496f83b701a215fc14596251035081e15283a12a0a268c46d82cb05720dd410389f50da209846ac83a12e8657243028d952e1a35240f887c285970e84a8289a510de16841e1809f282a0cfc10389f50da2180406882c98206042c267872f0cd6093c545937e854b369415c8375040e38ec4fa86d104c20edcae480d10c0a06d46f881f1023e0e741a082c705d64cf49f3420787be1ea4ba092df0afe52bc40d408b8dbe1b5c763808b1e22297c42d8d3b057649aa0bdc3f7040d02de05b926a81173b9442286df0dae3b1c045817a84b720b4773417b86ea05ec935820787ea48da0bdc2bb1a7220b405bc3f12525022e69088450dbe022c15d817b016d07ee047802a816f20743588ec70dae0dd491b81e50b425c2c4d289271c4e0d046ef95c12a22159405b8ed483cb0dd491b8e3b068237c4ae085651df25dacbce8ea082f7211404580e186c61ea4b9a809f2e5a08741528247131a547c07682070055022e6c5808b02f6580c42286df0dae3b1c07087df07421684416970b060a26944d4837511824a4c690903704aa538c47e80b506960c3c188830d235e0004a72922a81c31b7c773408b82f6580c42286df1d8e20740458cd31b4a0e7c2d0970b134a26a449389070d760cfcb86809f01c23144495949109ba03ac17487d5263503860df95c12a2215946ca80b7816a04a4178408b903a05ecb0188450dbe1b5c76383051dce02dc69082b9074220742d0970b1352241c9f389a51182538c4f880b903ba227c450939d10ee07ec374861d1ade134c045809f21861f2485c40b7903a1684b8589a5124e02dc67295c12a2234ac05a8129118d02de15c881d0b4206a41d0970b1352241c9f389a51182267412d88c50fbe0954a7189f1033e02d405c80b703ca0d2c18882c905960c3400082a1053e1efc3dc86e301c2002c3cc88a50bea1ba430e92f8869754446d8430585720e7418285a12e1626a448396dd27cd0c16b018e3b06820dd47f28fe3125905ee42286df07be1ea4b1783050db605ec36e8d8b194a3b9c416834b265e377a1a5cec70dae00041b1929320721caa182c6df1d8e1b5c40e87a900020c2c422856b0eee1684b85899d134a23043a9830507820cdc1a588f111de23cc9ce94b9114217940d481dc860b0c146a4475399ca0c1609b83b3059a0c122f2c7df07420954a9489f1033e02e40fd87530bca1e6a35dc6bb07f20ae466947779be254440ac87768ad72114b178ca5103a27246c583c303520e7440e82b913b23b9c69085a10ad65c2a395c2b9073a0d8c3958d390b424c6426988c78aca342a395c2b9078606a41ce82551466231c4be945705420dec396872b01c22e94269861d130128ce1ce936707060b74b5249d98fbe3b9a4e4c3c313b2334c6d289c90d7527661ce82b927ce240c4cf95051dcd24b61ce82b927ce240c4cf95051a725cdc71d456b84aa15aa36fd4230dbd027604e802a8a8b0f8c4198544865b20cc1dc832c922f027c08146df8dbe211445fc5b526b23a6c9978787009e205e047952e8dbf1b7c774412989a604a236fc8450dbe16d49ac8e9b265e02d408f883329ae234c6908d8b1bbe389c34f87612a5222fc4dd46df9066199ca6b86a1a95e1b6a2a2c5450afe542440b86f513b1128ea8087a90db60d8c2c3857f0dee1bd425180590ef65ccc3fd4691ad6637ca12dc48b0dbe1a8412d8690908b017c4558c0e80bf017c5f14125925a0bc202fcbff181e1cdc607805f10da0492307c6af0c1e533a092c5590ac20bc435b875f024a0fdc1fa8c15104616a42ac8c0b182610641dd94d9245d049635b8853182a245c42285a1074213bc5bc8b930d5e049456c48459752211460949178ab22e4c60582b5122d285649488c293f759aca6749f994de0b8c146460fabd226922b5ca6f1d16267202fc05f0e6e303a08ad3e7120223144718a1480bf30445f18bff181e017c30787ed0dae27e45c983a1105a54144d288c10d5225cc2d486ff17520f0419b856b205604524fccc0f0b5719bc2d5460f937e304a18ac60f29c50a4641e926a80bf017c5ff42098dca2b6202fcc1117c6017c3f68c0f04121b5c1488b790fda2b945c9882d0b4229cc4ce93132b7a1e341d08ad90dba0f142d489a9120e0aec35d833f1752547c5e9831506822efc42a821f24250a461048b93105a0e8415d8291099e266436e8ba92a363052148c5a9115a3052104c9a118222f8c2d083c1074220b453989a51352230448393e70fda2b942d48b7903522e4c08ad4e313e202d413581bb07662efa02fcc0f052208246028be117222e9c60382bb0fca0eec9ac8e9b00be02d408f8c09104e2124a5295392f26535c3338bbd2de61d843bd87710d3e0454a5383fd06820f6c5e84209982630446078be317260aec10486ad104e1f9414883bb26b23a6c05a811f10925294a9c97930cce2efcb7987610ef6) (ReplayFast.packedGroup 6 0x2ea2371c55702dd133626686e30dd3524449580eb05d2025cb1784dd06da262498d46e394ce05bc19d45b1906220bc615433b82760cea213c4e301de28e421e84268a3b16e460644cd8dc6508c9fc83e9099a2074b2985b1162d133626696531d4a05546048b9f185a0e7c3569359016a1472266d6530b761dfc752815502de133451293590d3e02d4374839f117a54a46108e292cd222ea374c5bb17222e6c26a897a8dc71d0c0ec86e3105220bc0458c2e8dc7022c0ec8c1503b2304c5c981d914ce0ecc8ec816f04aa0ad41cf859b0b762ffc6068c0b299e1abc19b8a6f09e626744d189a5067e07c44a49313126a23043598279112e1274a5a917681174cbca8880cb0182022a36fc205094d1b463ca8c6f111e569a365c7e92b4d1b2620a935311011b16aee819e8d7f4c2453945b18b6204fa35dc8291bc916c62d8912e8d6b13a4364967e8cdb08741ed83610f521ec4b9695252a3e5b1410c80ed01e204643428a3f005514363f383e5088656fc495850d29210c8e2e1814d0f2a0c8a32bc4e901a6041a0afc09f02be069c095813514a109b616383a3120609b446c82ec8c9b20ec379874a8c8313a4069953488c70cf4156426d8fbe2404481819f133e09b216ed4af0bee4d5a13bc3a50fbe5bc2135c2550d561f7c13b82dd04d6118a31ec63902c10b7e1ee876684ef1f7c5d282df2d1e09da2fac2e1120517c602f8ee68bcb429c85d844f21311706009800f02f915e6b4b8d388ad71f1c3ec95be8a1b02bcb9344c78022561a24dc10b020e024407c44098812223c407437d85de106446f89290a19085e02c82172d290a8615c82a081170ba42c0857f039a072c1c680ef14720df408e405fa846022cb29805e881316fc2bc43cb89da042202fc08b108e25a402f43138b62211c36287fb0ee220041c286cb081207b4b3e805880bf017c045951702fe0c4a17bc0ed2aa5099e12a819e80bf0d6c02f41998d6a1afc0cc846109f5017e263808b108e243ca9b8a2900be1d841338cfd19ca33cc68b8d2b073a0d1c16381210b3a0bbc46f89292e0234c455481d31881099e0458267035619e442386f10e964d6407e8b0a84cf022ca9b87612a661a7c487805f1452211c2da84c70fca099c25f8aa91d364d644e984b5023e02d432085b705ee36fc6a48dd51bce37aca94859d142a54ea17bc3bb05ee381473e8e710292126a17bc3a3068e0bdc2b589bb11ae0d2c47183cb1b3515ae6ac8e311c3a38d4a94859d142a5c0217bc3a31b4e0ee471e4267811654cc35a8a292a6e0eec26387e50ad60f9c74d82f713d60e6413381408ad706ac514884704fe1bbc281c5f10acd131e04581bd06c21a24af581aa8947262c26340e9906a03a224dc79507962874475881d1282431499c8e6888c70adca4c441388263ba2223c86b00b1022e1ad808a88271b946c5408b8116397a203c0a109c604120f4c1e91081101630086f713ad022e1dd95b71d5e3b946908413080a0aec356839f07d2125c04584071dd2209c23184c11c4e111c76e4463904e4d6405a8e271b160d1418a4447868a0b2a209c2bb0d5a0fa424b808b02fe1f941dd840707ba07bc26685c10a065bcc74d935902ce4e4c0e480ab01f603f424d8187230d101e1f484970116074c6524405880a20cc1f48497011659341dd84bf11a6527c86287610096074c65b8c7318ca32bc2ce8121080e5c02202c833092e527c36d4315873e0c520dec3bb0b6a53bc0de42d1871a09661c982d104b10f0e2da83bb03724d643c380f111da518c10f891b29ad08be04f86890d8105662da83bb03724d640d581590f0e17dc300822e86272114189884501160b6c027c04f26b10ee64dd834b84aa0ad446e88d91182240c13c866d11450c4e9fc8dde845f06ac1b181e9045d0c3e48488c928ad0b3e0f894b6850f24aca4884dd01d60ba404b96e484634d649fc804f809e52da109c6ff260507961d0834105c25df2045ceaf1cbe022c402821310b6297c42282cf04620a1c7878cbf0b4218f420981e51e0638e4763844718dd0a1e14381e519490a1e36b8ec724d60aec69042319dca022c402821310b6297c14386a91b16201415c825b046249aa143c805050e3692186c0d114721e040ae8a7a859f022c402821310b6297c42282cf060a1b5c7638375016d0c161db891501a206d448b812b09550bae09a81b6859f022c1098ee50b863b9c1d08a831b15084e1098e5e85970f149904213a8462114109808a854b0b24b5f4213917e508c10942878dfe096a109c2a526b23a6c9fc812b0626013c1438ee526b202d49fc83c5104e0b2c10980232c760b3c1ce83410d7624049898c6f1db9084e41383c518a2310463282b90dca0e7c12a83410426240435d42cb904e33cc6ac8c73073e1ab4011963b11790a963f28805037e0b2c40e93591d364fe41dd812b29ae234c15280ab0eb25e22165c1a9078a0b2c6d18d37073e0ad49fc8def054a38e457883412ef90b2e2e183c526b24fe405a82a505960b3c1ce83410d76240498993151b150b3e672890d1a910b2e6798d59120a36c2164c56509e10a969ac8e9b27f2013c3c3828786ea027c0ac82230f3a0ce212dc6e5057249b2045c08b1cbd082e1dc825d050e4d1c1f187e72c6a082c20282ce813b20cc251408b908a1b7c045809d1dca1aa4773409d813a)))) (q (q (ReplayFast.packedGroup 6 0x17bc0adc1d703aa0d545f191d906aa299c3fe81d702b6058c2ab81c319f2393c7368e010d92399a0e1c7fd06aa056c2ab816303ae397446e8dfe82b7544405a836d026e476453383b303ae16f40d48e831a02396473787df02c6155ca678e0b1cee26744d383c9029a13cc44c893d127219e40ad81c30d4a14d451382570c9e53321aac2db07520da446f87fd06d247641d485bd035206fc16d81372a2e475cbd380b52a16058c2b2832d025a0bc41cb83cd06aa1f842f38e2911ba3bf469686791d750d5605a83551e023bfc4008d2e86ab02d436b835504aa23ac3ef880102b63b3a475cf151da20adc356979c86ab0d5468d8d3d144e255c09448dfa83e1eca3fed64d03ae07540df82db06b6299c9fc91d90f662f845f7816f17ca07a43fe8bcd11bb053436848d792a2254c989899f11ae533c6388c9718de327a46bcc77199231bc65d48c99076548a463cd3310ba34d21aacaa31a35058e1aa8162917f559c3a248bd80ee5a4a452c5bd15d1226e7198c6f1e01200e3ff873f100503c63f383e32c6a0ec44e383b104ba0354076884105165bb4078802a912f03549a1488f905e304a3bfcc2510522f9a212cad117c1098e1318b852cd62dc21dacc031846533c5cb41e98efe28941da83db059a0d5c18194a30c6e07a2131cb771706533c5b540ed84c603b424880c501650966271842481e303c412c40af815e18a243ec13f162d21be5388a0e90d721f460a48618b762c7a359d3530d65211e07983e10c4a0aac32a8a808407026410146f1855e0aac32a833c8d772e2c6378b9e89871aec5f7422d8de208b21c9c109097a040a044c393098500a607983e104ba0ec401480d522060222420c25d076255b20e8c07f03a11ece09685e903622104a3e8841125e1ecc2f78a1710c221ac9b085b914fe211a435c5ef125e285c4a889532626267c43595e718de2b9ca838bd890d717bc60a4861a6c229fc50b85b918123014af389b51272211e47d85d690831ecc58787b30f6f2b6c5b946bf905e135435f47b38f6617bc9b0813e8f6707640ea8a6705aa31f23acc5fb0bee1eda371cb7118de2e122d8c5b9181208545cf442f99620cc461e43c78b622fac4158bec86cf1ecc418842e85eb2f843ac8bee825b1b8ca3e812d0dc617a40d8836707524d84a1180d1036a0bd41b4964503fa1b821b3cca303aa0f340d483a9181a0d9c1ad83c7108234cc78487df23ae04dca888ec3016a19e2420cca303aa30341ad83c723ae544405a884109aa4cbc2ca85bd10c2175a420cd1510023b121e3c81d29520f641e3467984aa056ea6783a70d5e09ea096c6e30cf20d9c09681372a220304065840f02b6023c0d34835943e331466489ff1965206e04b81fa858b0b14655467990361b8a0c5c7490e9619e40c5481ba6c205ba400c255056e226c19842c58dca329a13dc99d134a067c46082c52c6209ea3fecb3917cd1fa60aa8c028f8720bc77047b3885e20bc66247b19062398a371c6e30362328c0eb8e5c8f3b1354649479b8b36165c65946e394ce1b8a104c6ab074e08223ccc0d505111e260aa8be68dd31ba415c82b518851ba664382b7186d17a61968d46877b10740188508865b0ef40d895c90659135e0508946865b17a42f786e92a2e2bf462685bd0f12166c1b691d70aae058c2b282f10f320cb426b8cd52ea6360226bc59b09ae16b42eb8a9119950cb657e8dab1b0a2b84196479999a216b46ce47898dd217a42f7836d1b5a475c09b97a728fa57242ab81631b0602d46d48afd19ae367c6ae86ad09aa31bc47f89b48dd30d6c2f4cc4d03ae359210ac82b0429007e2b2801e82c704dc0b195108b971bb43c145ad8b360cc426b93088887172c4ba43bd9a8e110c98284431752299c1de44438362110c5d181d716d9110e0ec8d64844b20ec2f48224865b16e466c87fd1b5906c619681b11a8e16b46b241b183624bec3ce433b89d2110a0d8c33b1bca1e740d886e906761e643cd8789079e3784670872f1ba51e6641295bb0f311e6e0cb81b18f3a0cec37481b107560f5ca1541b18f364d841d681b1027e2ef447d851d17962f1c5438b88826707bc31c81330392597c08242d985b21eca3cec33b065a36e23cdcde1104a37923cccdf7104237d237bc249147e5caa374c32d067636e41b8833b065a44fc6dc433b8dee1ba419d41d183a243f4afb433b8dee093419d477789ae390237bc08b0ded1d9e412872f856e1cba37bc32d0b5a1bdc5f14759971a0f3c5f589a10e5d1bde533813e836305bc2d9947f036206ea365c33117b11aee6378bcc8cbb2e341988bea8b5b0f5c1b244cd9bfe05c472e432d899a0cb46a3444381a6219400b804702150cb626686f70d7658bc26e8991065a1d644398dd31bc2377425f830d09aa16e46f1894919c10cb626686f70d7658bc26e89912922050c49580dd10e60f0440e8831105e110cadf8ded1bea1b7432e878d065a52bc67385ad056a515c3658de88d771bdc26687590d761d9c6e98de507820c346708de1056a1cba3b3c8312f311aee26686bb0eb21bdc26687671d360c34a9b9555296d1d9e6e98de3061a338415a8255059e29ba186c35125be2454095858306191d660cb86f68ea71f64123472f8b761b94356950e8e572aac4d746f7899a07645df416d81de05b2266c4cd14ce022c371833b027e) (q (ReplayFast.packedGroup 6 0x1e6c08881fb099e32a420a89a7127232849e68571051a317a0fdd1e103f60412162c2c5189910560888414883b0444654841586621fd4217876918cd062e41d84e90de656d43cf818a8797027c36043bd804631fa18fc023192507ce0118c3a829f0444670414b8dd220e2092c0a10795048e0888dc31b8216b466d40b9858e0d04a1840238abe008a04bc39d08cd008e04b8023032e52440ab83e50b9e59bcb17892b10e612fc1758a39081e06c409a97a70172399c6948d931d6e3bcc7178341066d02e62dc8123004612fcb178197012e0bac0d8949102ae24ac51c813507ca173cb37840f2f4e02e476c95ff2e8e264472d86bf1c521afc1a083371a59048e0cb80971d5502e61758d87012f008c2be80b9036258bc43984bf012e362472e8ee11a3e04a47124097804652440ab892b1472025c1f285cf2cde103c2be80b9036258bc25f85b90296048c2cb85d714c225746928e2b1cc6241c092414b8b72008ca488157125628e404b83e50b9e59bc20780b90362065c25f814b1b1e298426885651ae1052e2dc8d8314c2048e267810a81731ac4011404386ea069a011c02300863474769831f008602e40af82eb0362065c1d181231db6052c2dd899c82970f3c0a5872f082a3bf4a8b8e6c82975d1c7278ebd2a2e0cc452e4123863e010cadd8e5a81730bac6c34043863e0bac0118861032e010c0d88cf707ae545ca8a8d131a4a348c26a8a6080870c7c17581b1004621840cb80430bce02e477181231a0e267498994071cba545c76f41239cea10fc76240b9804656ec72e4043863e057c2ef80431bfe0eb49a7404389e6165c17581b1004621840cb81bf02fe188c3278c6f0da226bc4d9814f029624cc4cf8af103b6341c0d6889f16523acc3be81f30246107405c83bd0085193e7328eb51dde545c10a8eec8c4713cc2cb802310c2065c74d95bb023e399463789af136a24cc49c850b0bae1d84a9b8ace8bbf057c1758d55063e0bac6b283ad07ae188c6c886d102861fc4a37813514710c7e2ef8d1d02be0bac0d8819700460c7c7178d931d6e0d0432783371de50c7e0af82eb0362065c18f86791c460ad41ce834108ce3c0419b8ebe8cf30bac0af81b11d364d6408f80b50696388a18fd78f073a36646ab8c6f0f2a119c163834113620aec4738d97063e083c4c845df8046177c68f815f05d606c46678cef0cf2349c692886718dd19e60af8cef05d606c408881bd073a349c23382b9296e348a2efc15f05d606c401185df0bce193c71282b52e2a3b82327c2eb02be06c40118e9b26b2047c05a834b1c49179e17580231b11177e0af82eb0362065c27985df056a09542f3864f1c3638ac4fc83368c9f0ad41ce84672e2a3bba2f3c59705d606c41ce815f032e3a6c9ac811f016a0d2c2f38e292a6e54cc3b0869f0a162854a9445e78cea386a1a5c255056a0e741a0834b114626ec481876126ce594451245df82be0bac0d881970bbe179c6c88d7b1aaa363c3958c6e8bcf13cc2cb815f05d606c474d9537023e1d84285893b10e226ec6aa415f86c6057a2efcd8d073a0aec6c884671aa90bae29e88b701e615fc2c4815d02ae103c3f582eb005516ee9898c6f1c4514ce15a846786820b2a21fcd9f1a6a0f3ca8b872f1e110ed674182bf1ced07a616389da82530ad4b8a41258682228a088c1110b2e16640928a6702aa47646004125822216549974111824a04a40888a6702aa1edc16d81250f6614f42bf80f3116e07a4533816f0ba60ecc8ec8a4b03720654084826389da159a0f4c12514ce05bc0aa82db0f6604441318b6b17022df45bb84d50b72175c4a4895117064c4c0f4964d0dc5098e09282db0f66292c16d81250f6622dc533816f2bf614f42bf815511f61474358843f00fa119c12bc5d702de05544a9899f076a098c12b446785b61ecc29e857f0d625ddc21093850c490dde06784e301360412092c08b23b24cbc0b1857f08ce049408891d92a22475c9fc81290dae15942ab82f1072e0ddc2998c9d1936325c29ac5b90b5914ce05a84d10a66533c35788ff134d14ce6628c8919661ab415d979c86ef5d641bb446788ce058c8eb93f9022215942ab82f1197a235c246c5d709171344649446782c6475c8ec8111188e30d461e8c390b7615942ab82f1187e2a445134377986e311461c86bf18850d5666284d5193904a616d81290bbe1eca131c95112a64c4c4cf86bb18de1b2c5ed4257985a30bc5cf8b1914ad070e0aa826282530ea416d81292a2606c2094d5170bde0b6ca85812d065a04a4088809f0386329c2dc83311002269c05a8a30838716e46218c470bce5c620adc3a714d904a616d81290bbe06c2094c5ef02220b6ca85835b2a2e157c19688352e3104460ea81d703862f8c0e181d70b7a06fc53391d904ae044467c8e4f299e15944d382f112722c02088c257265e15fc8ec81bf0386299c0ad81d70b7a04440b1856505e216b40928e550b7a2b3c4a4411184ae544405a932f0afe47640df81c314ce056c0eb82db148a33d40b1855719d633ec0888cff024b20ec46481248223053427987df0b7a06a426a86a90bae23fc233895112a6269c246848b113224f4491950527c659dcad38533025212941bb876310d21e5c033811084af070c3fe8256824b52dc04f89910d12159499284350249095e0eb8e628387) (ReplayFast.packedGroup 6 0x492c0d183f124f5076e00f830d2b92508c06883b7036a4decadb8323013e042c2768863099e4b7c0eb811f08ce20ec2bf95010916076c00f81d7061a4dec650448b98d232746598c7708320d040d1927a88cf317c65488a514c23282222c7d107e20d32191c01f0ba6111404f936101a20b2408542998dca0b1c0d4903506460a645fc4445803e119ca1180d12b920edc0da937b023e11146dc848b091a39ac73f82bf0aae39ca246c01f2846572496f8db91c9a13542de859515fe398a245c48b18fe111600f80d1076e06d408f937b2b92508c245846703ae12342228cc519620afc2ab8cb8888b007ca1180d12b924dec1db81b5023e075c246848f03ae11142ab8ca2888b075c2dc84451951123e64e8c95057e155c64b448d83ae317a168c3a1285d082e3f383e3077a58d410584ab0d9a0b44999448b861a007a233d30f003d048e2cf8122889316e4ba94209903e0822222c5a10d7d10fe41585ac883b05bc3c442a187820a8212dc82704b5106e2df8448882f154c57a40c7860a031a0a7c30d0889006600c814e882b05bc3f442258cde0892208c1fb15e5101647d8844877b03344204355958a2112196c7a109f50b6e53f884485ab17a46a4429f85b61eca096c2db0259085616d832c827f05fc09f415582fe05520fdc49705a907ce1d28ab682b3189c303414f80421faa047c59b0bad008e0e09184803f157c011801f1a39008e011801f1a46007c0f981fb0b7a053c0478373075a507c0ac9361042a34941d28a83199d085668c888b199907ee00f808f12c6349a0f9c01f03e5076e50d8a608047545c047401f8aae023ca8b808f12c6008c2de81fb003e1664047841103b60a7ca678949133a4c4c1aa8ef11dfe220410a4355a99e26743ef81a907460d542798f0b1b3a0f4412a819f058e151c71b429f83b6023c0ac80231e2a3c2477e88dd042b151c71441db804616f400f859909aa175c4a89313042a023c0ac84110a8e0a7c0ed889a853f023c21f8f0c83b7023c2de84110d5a135410a854703b623a477741db9aba23746d6402383f6056400f808f0046258c2cc83e902fe32f4208829f299e08544ce8cc7197228bc6588c53262613cc0ed83cf10162814203889f0f1e1e4c373841b109507ee04789630222008c00f815903f616f404784110bd20f3420283bd1bd110461d69512880b16f408883cd077a37b46fb88dd0a8e36ca1dec2150e5e37e21aad4cf133a1f7c24c8406853f125c6648355198a2a1c62a41fb98c616e4634821518cd007e047951702b207ec088808f053e4d84ba383ad003e3aec75e896306e63afca0f82091af9007e2de808f26c23acc00f8a60853f4d84ba38dd71bb20eb49b0896306e6376ca0f82090bd107ee0ac808f26c2008c0888c5d192a327464b85b9053e29820acc35b011f023c0fd8cf6811f023c2a781fb02b2396a047c41103f6008c0478565063e5d4c178431f8b7216f464141598822023ca6789a71272269449386af00461014b8c408f811e07ec731409d8d5e2c4a047c5571d364d6405a811f298e10440fd8023011e02740ac831f1c01027674d93590f0e047ca638111037a10440fd8023013a02d4735831f863e5c6204ec0b5102e105a047c111037a52dc1de8e9b26b21e1c05a808f298e04440de841103f61054732809d1cc2105e6dc83a30cea359220ace5d035223746dd8e6b13ee205c6b343bd83f60ef2208c1fb011e39320fdc1d703e6155c0fd44078a1e533a202c4d10b321064513857309410c7e2cc84d108320c7c4a985d70ae615c4208431f924624cc2bb41fb83ae07ea04ec5b510660eec3ff877b0ee21f9c4ee809d07c610141fe89fd1d3507ee0fd8023194507ee0fd8407063e16e40118ad3129232a2203c31f011e008c74d883326b2535c05a869f082a0f0c2b282f10916101a20ac83329ae1a7c2da83bb0ffe1dec3f38111129a527c36a86db0d2e27f41cc83e3080f23fc461952918990c7e047831e853f159456e428d8a025bd20fdc55f03f60a3404780230222075c65e8407053e5c62203c953133e32a4a67898f1456317214fca2d09190a3601185d303573a6c09593590b6a1f94a9981ab0ba212d4301966283f7157c0eb8023011e07ec516829f134e24e4146429f945a0e7c20e41fb83ae023c0118111037a28b40fd828d994e32f43ce85d683f732844a9893326ce3a6c9ac8787016a047c5168ca309e6142c3b08a250d3e54a440b8c4c811f190404741238ed2341c9f88510811f3a94ae3828d262e008c56388650256047c06c80d30b6604440fd8e631cb6048c6dc87691a0e268c49a829f0a22105cbd084c50922123c01586d3011e01ec315848907d71ddc730429fab8e0a3472d8d07134e24e40118ea5158e4c5c2eb4123899e138c1788a61024507ee1468023158e56dc1c488650256036475280d32b8e101c0fd82f1099e048c7318a611cb50a3632081d7004630ec01195c71d4a075c3cd95b707120e6c432812b023e03640698111051a12ac0a5842f082a32844d1893518be1da452783eb053e15c4285429f867e008cae380d910ca04ac2558ca10222317c3b495b707363a943cd8415134e24e44d18935133a231406e811f08ce165c17880a1189a144412a8417053e5e84107972b2cc1165e2d68ca688cf133c9e6442f83ae32a2146c02303ae))) (q (ReplayFast.packedGroup 6 0x8a418a82db003207540ec936114ce316a16dc01905b60c5618a8229129e006429581d503b24d8463f801926c213a400f8e5b026756dc1c2886501a604ca198c1d503b2322218ac229003207649b0890f1cc50bfe752801885eb007c5f14229803208a49b08019003e0bd45338b6f03ae2ee217ac01905b706c414cc0f30cad08a698e822884af007c56d4229803213a4082801f17c6007c55e420796f6075c5f24105803256dc1c4838510ca047c069852b003e055415f81e923c207240828195008e0bfa0f4c639181505567528c1282532fb40eb8b8280c72dac0eb8b8c8033018c97d825700c600642de801f02de05540948415184a308c98e8c21004a0a7c5d68b05178504a603180250252007c0aa825705b600642de829f03d22ef45e58bc70bd21354351931483d304a400f815504ae0b6c031801903d22e9c6048c07180a0e9410482991722541c5e841e98252095c0aa801f040e07a461685b1185d07a612b80190b7a06a40aa801f0fc20f4411483a505ea0c545418bd9173607a45734315970e27ec5d042f58a8e018a114cbb3173a1d9c61542078252095c031801902aa007ca83974301a2081cbd3811f045230bc15f8c1c8453055416d85bd0452280caf3425786b6018a114cbd911ba306a103cbb5174223745d54129a63a018e00f801903ae05545f140198032018c00f812913da15f400f83d7075e0554202816f0a3a0eb41aa92f1166a095a031c063003e04a60aa8b7880c7006400f816f00c61ac429e80f3116e15fc0a18b2f25be288c08894431d3604a42688228825305bc0aa8bc117862f2c3688bb680c7006400f816f02aa119c031892b292212fc0778129040e0554202816f0a3a0c5417a8c12840f12fc1a8814f0226081c0d9431582aa30045308c06840f103c1a883b70dfa2a2452441b38b9e081a094c01f02de0a7c0a5892b097e0f942e787e702aa5ad4404883b0d32143424c8a0703660c546008c0717c22f440948b90862b007c0b781550a3a304c17a801f099e2bbc208414b925603bca48835101a20edc0a794430226011c5994063803e05540b78c0d003e055423380630296007c0aa8bff003e05bc0aa851d06aa304c17a8ba91726302c5f1860f09e6127420342f594c225245ca414b803e05541a8811f182602ae15f8c0a80c7007c14f816f02aa5bcc9ac8e9b2ab2508c05a811f0a3a0c5420282f50156052c0318bad184230945608b9680c705540a5840500c61a7c1a440ab87761f941ee93930156535c51287cd0f721a1a18ac01f0fae0c52031c15500c50c560aa8ba917262f8c1a58bd282972e9c5f08bd106962e42031c8ff136a230c35d84c32a522ea200cc01f02aa018c0a5801916f21ac445b974323b25e5c51d80cb117a01f4038897f108e083412540198296018c00f815516f2055400f86b1116e050c00c974323b207bc5df82298dae174c42d816f02aa124411681c306621aac4ce926b26260aec20e41c398422fac61680b91c51006629e85890afe22dc07983e10d62007c0b78229022207bc00c83bb1d3627f405e94a3117a25fc36a93ca8297018c00f816f02aa119c0e18b7716fa2e045b685b902965c445c183a515064bec5c2414b803e05540e18b6d00c62e045bb846716e65d0c1e0839d02962dac3568767170a279c36b8b831f9a09ac19b41c3803e055423380631122007c0b781c30fce24ac2e783e501d603bc2d781ef1386281ca238aa08387007cba181ef062a122c2e9885b05ea055437f8c1502aa10944d0825b038510960aa848d174d0c5600f974305ea07bc0b7815526b23a6c05a811f062a2eb45cb834b17a90c569ac80b50776007cba182f503de0a7c0aa85b927961a7c2128c2d176a2e7c520831485eb055417a8ba2884b10145d489a112f6070e04b8bd880c74c74212801f02de055403186f30d622ddc5be974313ce2dac5c1844905e213b4b024063884a007c0b7815500c62ddc5be974316d628a45c181c308922bec1784063884a007c0b781550a7a0f8407988b70afe16240a1974323b207bc00c808900c613445e48bbd17962f0c5c489fb176d134600f815502de12442688c0318122f8405c8bd0883b130c20e44d1803e05540b7822d09f63034a67899d2626112426844fb89da5d72268cbcf18de2ff2248cbdb185e2fb405c8c22845b2e7c5cb8b8d01722e2a031c3bb1d36528c0ca80bd021208b403188028453097411486c6884b10944218490893305545d44491884a007c0aa816f2e86279c2478b7316ee2dac5be8b6d1706183c22480b516220bc2247c5af0fce52440f7892b0b9e0f94afd80ef140e270ca238808884b4c74ba1801f02aa119c5bc801f02aa0a7c0f78a29084a30245cf8bb517de30bc5208336884b007c245829f02aa10945d38b9117c22c742998bd0884b007c2458155091a123c24884c326a61092248c3a5003e2e4c2998bd2891f2e745ed8bed073e14ca246c16f02aa2e8c5d98b8711961acca67448b82de05545d68be7172e308c20a866317aa095435782b503c9119e14f81b116dd0c8e51e8e6483b728f46b2401f88ce16f40ed801f26f60344191809f0216133ca1195c9263a2ae2233c1db0646007c186931d18fd076e00f8323013e034408584cf03ae0edcadb937b036a13b443194232b920c3417884671076076c62e8c610832) (q (ReplayFast.packedGroup 6 0x37ec703853519d50a1e0ea80031cde0ed46e2425796f213046064215a72e1d1a099c63d0265081e73281d583aa000c533801883ab081c0ea86b103610756001801f040e07540eb81d916dd0756001801f040e4bec62d81d51771081e0018215003e00640ec88652b6e0e1410385cf138a5244014892b2cde005c0648113008e014c3ae8c0d01b624443a94207842a000c12b41298006007c09482bf0a6a081c2ad82f0842b000c00f8019042a153414394911256100406d8865019205a451c8911008e014c3a94287a5f608c6556827a842b000c00c801f0ba608542e783e5097e271429e9491125659bc987833b10ca044c0bc81b305ba109c2b342158006006400f92fb063e08c44f38287042a4c3c2ad82f107d6166c00185d712a6267c32e81d5190e10fc61b428780064bec18a8e5c84f7000c17a42318006006400f92fb0386219408f82150462075464182bf190108c60018207057e2f9a10ac33117d907ee1c491e083d3045c0a041c380060bfa0d5c35910224bc20ccc00326c200620c5c5210acd05be1b08b2482cb01c40ba404f88824824301873080074c140b2804f00062bda0b2c04f14d2000e001881d05660e140b295b702dd05962ab80038006013c4ca81aa825b0e8c0f4404f809e04b40b2816f103a25a443741658aae04b6001804f103a04b44b48003009e04fc3bf818b025b17cc55d88291e19013e40e804f000654b44ee8164809f000c40e804f03320c4c09681c303b2075c25f8b7c83872f9c0fd8e508333013c40e819902de0acc1c295b68333000c0b2412d84fe0acc1c68385065a0664b8e89e2809f000c09681c32846013a0e1c003038620bc2ab8ee08387155c0d5c0031cb905963e18e5c82b70e1cb1b41058dda1642076d38d038e01ec0e440e9a4164e34055c07b0205000e40e943701d203b400180ab1d4a21f2055c0ed1d4a03b44f380ab00060a7c074881d2846199c0b2400381d203b4a1180ab1d4a531c9fc881d0cce059458688d329ae1dc407a8e9b02564d643f2852b0a02000c08f80b50d3e1d842e985d10362057c0828831105238fc0ad8daa820b06c41d181052eda13cc730850b104a24dca798d6c82cb3a6c08f881d29ae4d6405a869f11a61d84b9186a102ca20c471481d718a6310c633834104290596bb68d651b72396c7308cf709e60adc12a83a30a16285413c40e9903a03b4a6b85b50fca14ac2e980e90bb6235417e935f28fe06acb8896f3022e27ca074c81d01da25a4074813f03862b340b241aba98e06aa0b2c0ed103a25a40e1816482b70d0410a8d2681d303b440e8969038603a40eb816481d303b440e89692e46070c0ad80ab053e03a42da890b11a61d845b78b7316d62db45b8944f042b0e749ac8e9b016a047c1dc41c381da062e40e85b5121608c2076c5d301da070c10a936114be0f1c13d89c506ce0a1c076821526c220bc0c5427b838603b410a9361078e174c52f80ab053e14ac40e827b03aa0d9a143c7b103a639fa13dd4912cb62194116ca23288508560e180ed042a04fc50b421581da070c1ff83d303f60f1a0e1c0ed103a070c4598a6283d31da43578a768387258c0768a6b031603b607681c326c221ba0e1c0ed027e070c98e886a8387545c076886e82ab1da44cd40ed838620bc0768155067632a40ea8c1283870554076833b10862ac20aac64101d9052e3d2967c81db210c076814b02b6223c076884302c9052e05580ed053e210c295881d0362123c40496b5292256fc495814b0dba050c3c680dd02ca20bc0aa41658c162f8a076c0ed105e10bc076882f015620740d888092d6a5244adf830d12561b740a1878d01ba05561f683f71b1e34941878e2a81db02ac07696b5050d03b60b281a910865d4405585d501da54448ec95c9076604dc2b2821506da02d417883cd1cc6393472d8cf70fbe106412a83a70d5e09ec3fc84a50ec21b1449040ed8aca0bc42af88432ea220747318db91c9a396c3b4841909e6141c49889351132268ca708cf7013e4b7c068857f0206540406e96771bfd02ae07680ab1d4a207434e94d711a618cc1dd83e30fce593445785450ee20ff4a4f973f0db62fec74d40ab82aa20bc055842e82ab20741f98155031714c47304155903a03b405583f302aa062c5f1815b83f60a8a0aac0ed103a548c2c4857f2b6a1e3437980ab07e60c1499781551cc636e463f8e4d19ee1abca618dff0abe053472d95a712861dba0aac0d309d2571c06c84d7098a37343a440ed815620741f9815501da075c57c40ed82b6055441480ed078630520aac15502b720741f9886e82ab03b40aa881d07e60f0c5f14155903a535c46983bb0b6a1f9407680ab07e614ac2e98b1726161dc43338e9b01ea04ac14641059cd6209473740ed83b220741f9810501da208473241059d4a04fa076c0ab103a0fcc19840ab903a0fcc2e982eb0d6222dc055813f10fa2cb443540ab8d6220741f982991d4a297a014c01f015606c45df801900520442055c019003e055407689c510ca047c05540ed8032007c9b08be302aa0064432811f057e007c0828c0b003203b4adb80d31a86270a082c1550032219408f82bf2b6e0e149879361045214ac00f810503d2133c27181c90286070c0ad8b9503de08b20adc59b0a6a0aec01e815a8387306c0f781c282ab006400f81548453) (ReplayFast.packedGroup 6 0x9c3378e0d02fe08c414682b9004e524449585c907ca59bc3f389730e0a0d1441e899311722064afc875d0d321a6c08c8a070732169c1cd8115105a3a52013c03d04620a3437280270d9a050c36489bf014a2f3c2a8855917ea2fcc40787950b7e13cca2f40a5814a1b2c01e882704620a34372802707820ae49a080dd07f22404989880d2bce15a409c8e171402343a09cd4150d56154468440dd814a1b2c9a0803d104e08c41468027068a0d1c6d78ced1c2e1aac2ac8e0f0b3e1fdc4ce824d2626579c70840a58e6e08c201ec2310e6e0294118828d1a22095401e80271c321b2c1e082b91d4a299c7548dd10d560792052cd11007a009c70c86cb04623a344df8ea90d9216841df8bfc807b08c4365882d137e3aa2013c2310d961b344b9870502ce00f474b823107ba0ca406e837f02e24afc14682b91156209c74785bf2bce009c09c89b706f2341448393e7014a4e0a366c6cb0d9a08c42e481cb01de07341ee8e97104e16a442a85511b92383404b8e8e8d9b08c414682b90d9708c44558e408d93158c11846c58a7a1aee2bf92de877f1aac1d383bf05760d14a0a44bfa17606348b1441baeae2962146c8910ab21aec146855112e63622146c4f3083615842e483e52cde25cc0df8d710d820a342ce84190b521cdc25f8855199e363c0aa8d468d83139c99b441b8d821b1441684f30ac625cc5d48d91129e106c6a387551aa91b164b981bf0d8a0a346c784e70d8d1b1636089731b22158c24b860709e6209c20d86c48d8f17242d388490bc51b164b98d8f1aaa0f743bc46c192e6359235fc4f308351aee4b98d8687fb017c1fe45ab8e7a16aa359c4ef19fd1a966f0841d0ed610ba319c63306051a8e3058ad88d43158c303469d8bee5a2202dc05b00c2449a348cae318721aac64e4679960e326a33ac147029231d2314c343058e1da48f8440ba29a063483e412d8b3e04b2102c205081503de31786350e9903361d883990c5203dc066865c8cc727a454287170e4e4bda1e1c3c30d520f1a32ec3872cc9193e1d0941486cf0d9c20c85308c7311048de8a928c4f1e7c3ba884e89c3116c2704003800658a2311c0030d21182e00196ce8827000c209405f8006017a303c0031089138600184e08be7000cb0d45f180063b1a2f4c0032d8d179e001970c8bbf000cb0345db8006580a2ebc0031c6917560018b7e8ba7000c5cc45d18006334a2dec00318a116ee0018bae8b73000c6d245b580063c3a2d8c0031d9116b60018eae89bf000c26f459b800635622ccc0031b61165e0018e1c8b23000c709457d800638122bcc0031c7515de0018e3c8ae3000c75c456f800632ba2a7c003183115160018e308a6b000c734453380063652298c0031df114860018efa8a3b000c698451180063b72287c003196d14360018ec08a0f000c73844d580063c0a268c0031e0913360018f0683bb000c0ee44c580063262261c00318e512760018c648933000c642449180062fa2247c0031cf512360018e528917000c73c446780063392224c0031ba910fe0018bc4885f000c6f34427800637aa212c0031b7d10760018df0882b000c6f944118006307a203c00317ad10160018c288803000c61343ff800633ca1fec0031a710fce0018c4087db000c68b43eb800633f21e9c0031a6d0f460018d2a878f000c6bf43c38006368a1ddc0031ad50ee60018ef6876b000c71c43af8006303a1bbc00319810d9e0018ea086b7000c73e435580063c421a5c0031d950d260018f128677000c6d34331800634ea196c36b2ba10c7e007801b11990c5636196e8862725ccafc430f9912207c64342ff9cea207c73942f5907a0bd417ec3e309b10bd64cb951a85b70e148fa42bf92de09c413990d08547000c772429f888a0bc214cc0030be10a366bd8973192501ee03d90fc8453000c1144287800615e20fdc5b3087a00ac0fd81ba84f751ec124426d8006339469c876d1a55095e25d93288463000c7484229adb2330a103c8230595076636e88bc83af1da455941d5877e0e941fc87910ade09b2027c4410cb2013a0e1d66b0fe906c60018dde8333000c76a41418006348209fc0031c4d04a60018ca4822320b44118cc6811f4c7400c40638d561aa467a402d80063b9a014c0031b15007e0018ee88033397c001c0290006006400f802d03b2075c533806308ce0a8c5b740638052007c01681d903ae095c0018019011e018c9878029003e00b40ec8ba9181a2e4c15a863d02e2302cb8a8bd2811f007c56d802c80c7070c00f802d03b2304a014c0030032007c01681d903ae0fa411480291702299c0e18865261e2dbc08f812900c500b60168025005a0754118827b027e0a6401682310982397400181d504f604fc98781111b720afc0ea827b027e4c3c0698231005a130429e858910ca047c04788b7022603cc001894f143a05040f78259051905060018111003e0afc7358cf9028214d41bb8e42811f000c08887ed03aa3a041438d010a6a0964725402d8332007c15f8003046206c400c827b005a08a427481331cb62844266402d840e08c400f829f057e359400180192b6e0e1443280d303620e942cd83cf147a28144d7899f0fee1a7c04784cf2f423a1c01681cc811f000c1e78a3d140a26d449c81d515ae023a00fc003003d0afe0cc81c31cc50a8e2608bc2851b))))) (q (q (q (ReplayFast.packedGroup 6 0x49f42289086826b0d141a3859881c310942478535142215f206dc0db07760f3c1ad40db878a0f0419d40bd8fc21f7c1a4408b874a1da4090837c810b0484314406b93f60d6a018c25900620a6453391d900d6167c2d0857080d700c404585bf05321c14035889102a204e441680bd078202141b983a100be0ffc0458a670b7e17c41f6834501c1021614c882d006201ac0a8889100be1c14533813b0be21b5c04240bd853220b4018806b02a2224402f87050ba21aac0458a670b761b5c1e385a1077e166c09d808590b6182c109403191220544035813900be1c140188b1501b604d42e985d107d6119c1e0834704da058431e80eb01de17c436b809b017a02148a641359122006409a82990d56036c448870500be00c458a815100d604e40b8815d0b320efc2cf85a1085e053c224415d82e2176c1d38347014250543b685a10a660f1c0a7c4f5026504d614c86ab01b62244382805f00622c540a8806b027212442dd843f02e20f0412a81e5080d036e018806b02a2224402f8873013502861e082550bea228a018c299026a1aac01880db11220544035813900be1c140cb88652922005c51181b305ba02841d741358062036c448815100d604e414c805f0ba20fac23383c1105a065c4e285d3068e09b206dc89102a201ac062c05f013500c6448815100d604e402f87050be21b5c018885b14be49aa018c70511220544035813900be17c436b8031014305fca488085229a005c0238a2320fa0ccc0c9926b0fb248da042c18f0ad648da018c05f00d61c1436b85f11122054409c81bf0c0e0314050844b20fa0774450887701360f942e7962f026a52440e8966f12f245349289213006201b4042409b8e0a216c52f860b0dfe0572035c30d06a24b7c068857f013601ac126966d02622cac04387808137026c06d85530391026e382889102a2036c1869743261e181c1a8805f14be216c04d81c90c161bfc05190cb030e08b48d8409ba5be15fc06883b706a20c34987805f0e0a0f7459785a7039a021c04d80530bda0d8412840dba61e017c38287e707ca05b4a48814f076e034421e8169049a1b8452380da82db0ba40b6949106a20edc0688167149110f621e835085d34c3c02f870503662a24a57815182a21b140a04259912200620a8c891003214f42c486b103920a6435583a704d2224402f870514be03cc15d815104b21fdc4d4890705d2553c04585e90c460fe2174c89100be1c143588a5f05322cdc17442598b3e1684290834b01a609620a8c53d0b6e162435881c909820a6435583a71122017c3828a5f01e614440a8899d2626524c637878d2e5a04fa0a8c1510fee16b42cf80d304b206622f7c20f139517160cc87690361170e00c855d83a604a228fc47324150b1616281d303b50f361e68a430a3e15722dac5c31505160e8d0919b089a464a26ad05520b2116482d44938afa0d6c20485348917393c6fe8e59081239421e9c11119890f3652183cd08b6113485143cda12a115494d43b98c1653b2191c5df07760f3424c41db83b60c8c6b643b58b0647b212fc5a50cfa3a1c2c48e468167097c06180b309262a521d4c17b016d0d560e98355075246b424543a987520ed40e989870aa239ca1d4c35503a60ed48d6848b1ce616a42e24355876a074c1aa8e7303a615442454355876a215c40e84d506d20d54a6280d116110d564ef835507520da4a0f8eb10b6a168402f85f107a60e9c35143b583a61a6440e8e610d9247641dc85ef06aa1afc2a383b48d93215c730469983a646b473045e5a87e16fe53386068b6b017c2da45a785320f5c0e480c5075e04ec0d881ef02e206644a78510827304e41f582b90ba115a607f892a887b014c00b43d780be00b441693050031072644881c88737119c19885d30a3a28741ff425b8b760adc2e941c980be009c3828a5f10b6072420986ff02ba4c3c12d41c98e0a017c42d8a5f01e60f8402f80c5004e13043628b2f0392045443280d315a90456382811486e70efc09f42e9880a0cc41ad83bf0aed0576936813902b9096e38284f101ba4bd20aec5d10662096c1f54139856e0aec1dd4119a4d65c9493140ed847a1bc2062c7050ac604e406286ff116e05740ab8118818b03149a6809f01d9031604f856302721c1406280ed0dfe03cc1b9810881db04e4382856301da104c1f080f3116e554c084810305d2033c27840ed8272158c382805f10b6297c01390cb01da4b0c22d845d08a24bd497f92e308da1964aa6844081db04e42b1870500be216c52f926d2196009c07692ff08be1c7497a9303097213c2076c1390ac61c1402f885b14be49b431780ed02160dce0cb84f081db187c0e293030e424bd2062c56302721c1401383d72bb203b406284f101ba042c08480f308261bfc96590b108a2115c95592e900a2224a062c3d706e6033c06a80c505d251bc0e680fd0afe1624b94843c86e71c1401385632bb20f5c0768139020603cc20986ff11661f541cd83730abe4c94128443d86e62994459439b8bca0e6c22b845125690e6e96a845d253d0de6030808282731c142b185cf07ca5244b73966f02ae065c207948a826b24ac075813512ed046607989172d7e10f427841158be21b5c27892f301bb134c2d64027846222ac0138e40807b139c4564027807a009c11886c9014b1b04303403d8462) (ReplayFast.packedGroup 6 0x10fc09a8118829f0454025883b0a9a0acc1c283af0362074c2b7859f024218a4adb86af0989037e09f81150006012c02f80290aae054c3ef8255056a1e9c1ef8a9d06c2110c0a782a304d21aac0b688bb133a27c44b893e500720b9406f81d3093905b636e8ce9118a0dec150819f041e3f3444686f682a7045402f837703a610020a7c4430052046613481150006277c10383f91206267c151805f00960464233854d0d49046602f804b04261534136411580622954151404b86d6012a02cc2b90051012e0a785510096155c08a404b80b220ec02582b3023259020a7c55106f901662a98058822b0a8c01883b3025203c6adb81d30c0d0166533805881bb4c9417840598aae154402c883b09e20a8c01387a7006204542a6886302a604c406e82f12cce03c206ec4f1004e0a8c06e805f28f605b474c86d70be24aa4973845d215d03c615180dd029e2f7c0788317027d05b60ef8a890cbe074208ac7d500b3154402582b3070a01640b68739022905b602587a705660e1402c85510fba046408ad5b709e101661598385071a54b402585512ce6277c3d380590fba583c08a811984fe172a08ac05f054609a40b693570272046202cc02700be1f3c32a976900b21bb415182691b9656dc08a437d93be0062134c3d70545072613484a303910dce2ac85dd0bb2146a1aec4b301a6181a1acc6910cf10a2e1db828a83a3198c54281d1150a1c4438d9264854f0bc4153874a869b0fc41fa926280570264048802a82eb01c4b2f939f02e90d1625582ae8667212402f4331896a12540588102817302e401340f98042006c07c432ba41618e2190c4d3004d0bae17587250e4648ca175d2850e5248d2166c4f90a51080e013820322ea2562165c58d09fa294c0154287870a19ca12bc0350c3611749fb421582ee17cc8c341d9869a009a0d6c63527dd069e0a6850682db07f41c6838f2b8659140d3414391a20852092c125271904ee42984ef01a621942b0810b008e097a092d0fd0cf64dda079c26f04e647ba05cc13b2a8a420c22a92708113101c1a0843e80ff03dca68401592e600c4151931d12e6006445b84c112e600c415180f3002a04940e38027013e040c08482cb00fe095c344844480ff157c00ac143002a0f84079897300620a8c45b84c10172022416581cf0b1615fc53383b32bb6476442a8399032a2a6403f88bd02121ce42768445004d050e00a80b907c203cc0e7857f098224ac45b89730922141c8ec885503b2124a00ac9730062005415140b992e600c4151801505d622dc0a184c101e624ac4b9829902da10fc2488405080e104441180b882db25cc00c84c112e600c414c82cb01e624ac151805f07c205b441186570d8a0d2c143881d04d21abc0bd84370db21d64b99416d92e604d40188299074205fc07984c112560a8c32b86c5073605b4079892b12e613040bf86c5073600c41518657026a0a642f483e1039e16dc45b814303590b2e1f080f3039e16dc45b8143098224ac4b9803105460cfc00a829905d60dac32b86c50c0e081c00c85e9059a0e6c0b681ad835a16642cb85d7129e533c2a2899d2626203436e960b056205e41c4942c835b06b42868427299e0b1c4ce931311c6203418e86dd12c106b650e89fb089105b6079892b12e617a414c805f017a22dc0a184c1037e1054266857706960b1c16586af299e2674471832106620c743cb819f041e06b431280e31ece05b47b042cd81e624ac4b9801906b20a6214dc4250a0e0a6c1ad4089859a0222178c489079a009a155d22f0463106401342138d560282013c21305e2009c7494213846221b4178420b89ba27d412785690e99080e26a820322a6117c8aa420388ba116c8af40f1842646848c8844f2331033627782988187167c2d085332b8e0f1a059c10b0212030cac140af877a1f9c1f1963509560974155820b01e20ec444380b3043e0332035c3b30e86093403587e7292224ac1f2832b1012288cafd80ae80d71d0c10385bf23b2299c126806b0afa165c1ff85450aee175c2f485a10d5e13cc41187f7282a268c19f818f126a1a24285850904061d8420c87e30b2228e427d406b8e86081c2df91d914ce0934199806b068a14d41ad84930d7e1b7440e8502840f0e841d383ea80d70934533874323b216fc199806b091a081c1a5406b849a299c3a191d90b7e0ccc035801906b3208c00f433184a60e0412a833b063a0f842f7406b859601ac1f542cb8b4217a4a0a82cb0d5e0cc2199c5070a1a147449284cd07420d142f486af171d0caea48807712550c0e11e82ae8603053426842e985b60aaa0e5c2190b9a072c0b4840f146e040c04c81e285bb1734ad584350a9108662e680ef1309069e44b843a826f04dc1d99511060217f40d380c101960e3403e8612840b0f8c10c846282a70ecc166910d0f6a2a740a986610d361e0c1028302853728742be42598ada077a116c0990535084e2c1845908a6463a0eec18720b906ae0d98466832f14640d58359043a065c29383d507f623d41c494f90f7e092451f820d263a25fa0e8d25f0e1649820cbc35d032d072615f90d4836710743558de0832f0f6c504941e82db1ccc36b41618d26559c381415da466063c8a5415184960944195943a829f053c0a892ed089a4ae20a8c453089e4aba0a7d2cf2546116496c413ba4e6)) (q (ReplayFast.packedGroup 6 0x3ac2156d3290436042a153c2a1211d0a7629a823109190a3e13482a30be21b5c09c926a84f74a14939828d24f90226044819b092109de146925082e759640b9410f8c12043cb23425da4964954150908084af42dc15092d083cf05b40bb41d58b4a178c1da8e8711c2015409a41b3982a02941d741a1870a52fa0cdc0890afa0d0c212414b902a052c3cf89548317246c12e82e8815b187c153406d86de01b454f402f815a00ba04ad0a904fe42ca03dc24f00db0944034d1bd01b900fe3f78e62806b00d472d4037847a0ab201ac2311c9900be2578494801307548e58009005e12148368477238a11ac8e380610c8e095a017c0090ac200240ea8037238e11cc128803f005e47140048037238e11cc836803503aa472c30d809500d2259c4b6936b28d631ec9ec837b219e125c036817f0c1901b6004847320da01b48b685ff22761f4c28291d080db061c3034069807e00dc8e381d5239600bc8e2861b012a002403491d30a8201ec8bc91cf0c860e02034c1d5239600bc8e2861b00121914b2e403f801200dc8e38473021100de01781d508660bc40518008805f00240ea847f04a2002423f906d08ca471c03081d52396191c04a855b0fa61f648e891d50c321c8c13483810e9a25b4afe946b219e00bcac7400983aa472c01b8069238a00fc04a82b304da471c004906c807f00dc2b18069238a00fc25c91cd09760a2401b81d5239601b48e3830b20da06940d09479036501b603491c5007e12b425b8a190a6e46f40ea824b00d2471401f84bb006e06849e74069806e155c0ea91cb004e41b4146851f238d00fe0ea91cb007e41b403491c5051a471c01b85570a3d01a601b803f20da157c10d403f806e07548e5830b004e471c8e2803f0aae283201fc55f006f00dc0ea824b03aa472c01b906d06160b8201bc277238600dc11c91b4806f00dc29581d52396192413b91c30f8e1f4c8e991d10e9e01a42a6855104f607548e58543238e0a348e2818b043500de0f3827b04ee470c0ea91cb0a3e471c146806d238a51e423d91d1239a0a3c8b6810101fe433c87f80a70f8e474c1b087d9032a066c8ea913b021a1c6401b800b12ca00fa147c1d52396147c8e3828d238a51e48e8864904ee470c14e906f116a2514a46828e853b09dc8e1831b051d09ee13b91c303aa472c04a8317056647148e39479047217ac8e891b523a61d3c28f81d523961924295854300d345b4034831b29a909de0ea91cb067e09dc13d809484ef0cfc0ea91cb05fe09dc14e847b09764734144818b22da06242e9805f09d2100435582a2831712dc25684bb143214fc0c593ce84ef07548e5860706fa471c14691c518da09da1bec1891eaa45b214ec33f03aa472c14e809509ce181c0c7913b18da0bfe8e28249051a0b86a3d91c6853b07548e5827b856609ec8e341d585c2471c0ea906d090e0a7404a827f238a23e44328480853b0a742f091d505fe1f6c8e1840307ea2f8c0ea906d0fb6470c17f829d0312063c8b6913b0226040407f81750a96037a17fc56305390b9e1fa801884ef063c89d41b3a38644ec8e8830705ce119c02f84e9036507560ea809505c2471c24182a1238a11e447c93cf299621ea0eac2e1238e0b942b0827705c2471c172847d238a1c140ea82ff239a192c4f042ff8e0a0b941be93fb2a810b8623a84710fb651ec123429d8faa4754344826884ef09a48ed4209a4161c0408441598c0e074c262403984aa1b9475189af133e4d9c0d483cf0fc20e9c104827713e225c41c187f30b3e00e43a88158852b017c1bb85d5261e5d0c48e84c5194213b409082310245022e0458295052e0a4c8bf4295a1ee0a5487d408ba2fa462414e90f8801b003417f882701150036786800d1ced04d62ac85611b9903de07b897e81431aac15d8827078a095405082e1026a26bc2ba9406869322ec4609313134a4c54a67834887a300c402f853107a215bc29083a70b6a4d842b843cd8a6a074c2b743bf8a42208c29a422983a608a21dec4c729a10e6ea11883713990e66159828d25590e06225867086fb112c26f437b8896108a013c45d004d0c7e22d8026862f1164013430b88ae009a172c455004d0ace229802685431144013428d889e009a13fc44d004d09b622f802682ab16740aa426b9076189a109c6b307d507e61db831e83e7508c0fc41e5a652106a0ebc5630b55075601a84e08267571c099419faa9e2cba0a5c83b029505b6455803082a70a34018414fa94a017a09ac3a704d504661d28a76822b167c0f940df8b524d2c023932c81170034784404b8aa20a640458bbb144254b440e86f5022a012c4ef80df0a9a155c151805f023204d498781f8826b022409a81b10bbe053c1ff81d70a89053e5088198826b022421f85d30a9e101c15d876903a9022609a80888233038424840df8cda022e02f802d0aae0df408a80030096046424e85d50b7a0d1c0458443054609a415c876d029d022e08a81190baa012c24e84c3011620740a9408b82320454261837d0baa012c24e83470742037c045826902a728440a7c54d0add022e08a804b093a0b1c2a686b50ade13142cf8121011618a437580268233037c1be81d3261e181a06fc9df003204542ab80df07e6074c2e940df8aae00a4025805f19d2045400182b504aa054c06f830b029e0a8c13486ab03ca) (q (ReplayFast.packedGroup 6 0x423c846880707ee3992079d08324e20c2c93a40e3a0ea41dc146907a817716bca16884c80e300c4151817105be011c131810a80cb15f441185768093012439c807104d20404121846f01fe1f6c11e806480e3012408080ff047a1f5439c80710dfe06840f040718f8a13641c281e080cb0afc3ea844324d50126051822108de03fc05d804900ca44a4146912480cb11bc03882390202019411f80e321ce4b4c296920481c70a34a2890e30c4247ba038c27724bd019607f819d031a11bc11c806500e20404149825b21ce4b4c94680a70ca60fc40c780e3295a0af48b081bf240a011ca2580f30aa207ea12dc29301fe06740c6846f02020a34871928107e2107c0c782bd0e4a45748f792e1008e178407981fa84734894146922083f71c1427840f389d2139c15180f329921bfc0fd91f907b20d9410641fba61e04e20c6c60709ce0eba079c1a12b6d01260ce8071020203fc923912121c24874959829328a222c49ce946d23ce012411f927707e2107c38287252582178427880f30b76530424840f3831e455c08981fa817708840ce810101fe08d411c818d0176491c89090e123ce49dc30e946d04de0fc445489bd2806125c16187050e4a557c96040bb846a11bc08080ff051a449492890e323de03cc01d80a728da22a444180ba831b0a2492f90e7031a48142f092fd07ee09bcbda422188de040407f822100e61984a7880a3052e096c8d4809f046a063421e818904724a3212dc28d04b50a5e03980ff29e20404923912121c246540e0809f046a479c144826f16d608e40c4927684b744948ce81c1013e438c9288235051203cc5b5818904724a02110c10101fe028c110825b051a449492890e3244256748ce425ba4be439c89492d3293a4894053865301c50196032828d00ce44a2032d12500ca4882110d2472242438494e91952b3e4872109c74703a20a8a0c6d20524be063407f810107d644a487382890062005413782a30ba20a4c14b922525ee1cec11c84030752084a0c6c18d054600c4110418da17213a43038401031a22548b092d318da0a849594221a4be48141eb860704961e6412d85d3044209bc22684bb21cd0f5e1eb92fd2172064c3ec928c889b42e495982a125a60c2442f8401293a17521f5d20524be03fc08090e7051209bc2e983f303a652741f580712f4e0eb4978937c8897112c22692d304fe4b9a226c317051a4b22225d2b3253a0acc9544449a5864b8c15090ca888b412415090da88671c3421943fb87f642c2219c4332485095e12b92b0888748ac89890ef24220a4c1f882bd25810afe90b928124ee477c91b911b057e566a0c8c033032110fe21f90cc8163412c88982a1222902a605880a9099510fe96282a125c910f6273860685f300cc45382f8878b0f1495443fb87f64aaa21bc2690c1649b2219d079054249321e2d2c9054242ba1cfd77506c90dee14887210e16492418f907e85230a4413f82e5212d0a4694e831f214903d6455803c814b0e9c2da403d807a3972042c03d26c2397201ec0a509ce3ab401e83c5010a209c05284e70b524b7c07a91d92a720a441bd8ee11bba168432783470737157c303437b8e0a0dea07ac0a509ce13ac04287050b524b7c3af80f50dae0a441bd843d248d03d605284eb010a00f441380050e0a3a6c42497930cce535c3b880f506e500f601e8ee2814b156405242918576347a052c3e9010a1c1401e85a925be0a44adb80d310ca3a9453381d5070a042c00680470ac61f043ec80c92886056c2918ee114161c1460680a5068e0e6c0e9876d14222c0a1cdcca103a6305a148c561010a00f42d492df0ebe0a447568705064208c41cd924310920aec36b88c725510a463828d291dea3adc15d88270d5a0c8492e925910921b5a042c0851dbe13bc42989b908660a421cdd2b107ee490a148cedf228a39720ebc231256102960e98c62810b158c61086070ab204ea01ec03d03ae0e7a01ec5390d6e0e6c0eb803d1cc632ec36081d30d4100f62d4803d0a7202940428e50814b075c2d492df10ba1adc1cd86d70ac6181c1488436810b16840eb843f0b524b7c42e85390ac602941d285590cde399c0428e02887f16a496f885d0d6e0e6c36b8539087e36f46718291905a0aec148443f8b524b7c68f85e50a7210fc72881d3192d10fe2d488ad26e602d48ec8539099e13ac72e882d110a10f61188ed2873f1adc65c839f1bc217945338354873f14e435b8e730b524b7c699839f07363c242ac88ad0cde158c77880a509ce38dc090859f1d621abc314443783a630fa219c1d3194510bebcf8e63104e3bba211d05b0566415a208c42308220c7c18b9088884749cc84380272509106e9ac86d68833074c6534411a10609b493a440986420b840e98c92880f0a8496d4405a3420c7c8c94401830e46a21fdc2a1063e4b2a1fcc5a910a90f960e98e6287c3209c66443cf846246520eac4e710ca034c0ea4383a23e413c15091228703464c8cd82a120cd0df61be827f05ca427a1bed0ab063e4a9204ac095259a42cc15092ac86f71ab4463436fa18e4b8415092c086373ac48b28eea812b025495082e52135025618f809485ff381c0ed8e6b1ce6102474042e9a182064c94742e18642393204ec11302e9018e7318063013a33fa0eec1dd031a060483441dd83ba44da04ec6ab013a) (ReplayFast.packedGroup 6 0x64197829e81c313bc27484ed0b5a036e11881988197081c06d87f7133a26944d49313124e241c09f84a1003e00a400c81410ae615ec405825511460c4447e40938aae13b41ba86890d02005403284ef01260a4c00c409381261a24276868109de038414c8065040e022c00a84e92a224cbc1b6976b0202032c06085950cca0a7c3b0835b0afa070c28340e1845e13bc2748015032e006406bc55d0c0d022e34484e907c61bcc17b808b04ca13bc032805f10761bcc1f1804f103220543a285870db21f1c3de86370c6a572c48c408b87c61bcc6bc82f709de013c68689c281034954146924a80cb019439a84ef0116027c4c886610abe013c0688103020a0202045c4ef01165d0c027408b89da13bc04580650e721cd406b80e1065a1cec277805f01e60804119854d01a2040c4a582a90f5e5204b6b40f380ca1cd4068828881c3040456440d780ca1cd439c873b09de017cb1c80e101ae03fc080818b062a0a24a40823f01e60416130828a81e711840b140d781c258e403287390e6a13b4127824b151e0d840ff80d1076e5d0c96f81b503f2035c16d810f0afe510c46887ca81c313b4277808bae86159a032c4ef09da019404f97430ace019404c80ff01220404165809f0d12022c1db82272e864b7c082857f2886152453c82c10e890196344931d011613bc1968065009e012cb1e880912d620ec0a583230e8a0e341c786c30d7207b427b855f03d602242f98669036204fc107805f04720b1c18e88e511b218140f882332d560bb2032c689065a4c7404584ef00be13a4276812301c220743a2869f0d861ae40af80f30532019408a8239058e0464ba183be8233167c3b4876f0232268c0f888db296e0bbc090860681e72074344836102de085c0798773053a0544411815a81c31a2419680e082bf079406895d3062a10b2070c4e909de13b4045931d024605a4303868900be067c07083612e860a740af80f281c303842a6829a833f1a2406883b72e864b7c0da81f903ca159c2c0819f0fb21f4c14c85c5087d067e1278251053e07fc00e801528860b720b4c689296e0dd419780f30abe05a414e41238d124c7404584ef09d213b419f815f05ce048c00c8169861a0a7a091c33f2ba2093c02f86070112063c00e8223053e0edc05d848f084a0a74091853482bf1a0c276832f038a10e412840f9a5060a9c93d408b89da51ec04596e30116057c276947b067e0dc434496e52c720d843a2824b151e07fca9e80f9009603a207cc7450d3e001c35c84ed2b2e13bc274860728f6017c07c801513560abc3408345071a0cc418486032e860a643c585432a3214dc08f859503620f340cf87690b2e019411892c481f31a7ca9e800703e21ae4277829909d2181c276805f02060c2438083310c0603e451c80eb0b9a05a448996090a9a0e342ca9519023e05c60b88065077e04540cfc2390c5105c607083a12e16268c46d819903621da41794115882a208c21240f987ce03e416c408b82be13a427684ef01fe040404583ab050a100a045c31503be180c90584b104b211d404f947b00be58e40b1823f06c20a6435d828710b2036c303805f039e150c2a6860504a60454045861100ca08a40a28498822b14cc16a81150b35058eb8187dc82bf13b427784e9103a1cfc0af809f01fe0404905860709b60a2416d823f27fe0b6c9a8805f0a9a105c07081d3052a12720afc74109da51ec3ec824e82b70d9c2d841518a4208c41a54105820206d200ec1ef003a00c415140718a6a10944a7848e803b0f740cf837f01d601c442a835302ce0072038c36106fe05c40af807102ce103c588856680e30dfc1ee81cd0b0e15fc03881b728aa103a038c15f02e201c4051856680e3057c344807102e2067c00a83dd020a093c00985250d0e05444c5826305e104161ee81cd0afe0dfc0cf8015081e28e40dd805302b61a240a84071833e03ac06892df06a215fc038404f80960a643f68211020a13a4276883b0556013c13b976b0c2a09ac00c8225013e058a135c04f04ee185400c826b02c6012c14c87ed0422041427484ed10760aac02782772ed6082c14b86f307c60bdca9195b50b0e1f14baa881b053d0aae22091072e3e22fa135c04f04ee058c08284ed09d25dac41d8211041606747aa826b044a0a5cada87c5053d0a5e0cc8141005216b415a82aa84d7013c13b8615003108961f883f504b9058e08284ed0096159a082c04f02c609dc41d826b0e921d34377810482c70a5c027816304490a5e13b804f04d620ec344864d0e9629344fa832484ef0dac027c843009e0062096d28307ee0552027c199009609dc41d856504220a643f6820b025a0d8c4ba87a92c7a270402785870dda12a43e78293813e52dc4c5829e82ab48c41fa9254825b15940aa851d0bae109c1a08641025905562798641028216b40d8823102a904b62eb84270a1a0b1c167812c8523074c1fb8ca10a1e253c24e42779086082c2e183ae8423012c105821112d60edc06881b5044e5bdc131849a8423084406892df013e15fc081883b04ee206440982db0f3e1e940f5427792962642108c6bb12e9082e41d80150b9e08444ba86890ad6082a137d2bb080e42fa12dc7d92462460429787c1247908e61ce83a5091d088618d8ed72a7e3baa0fdc5a907220e2c29181b8837f0a441e2418da116)))) (q (q (ReplayFast.packedGroup 6 0x8dc00482a300660de443a80cd273a01e493540cd87c6032e02f80c5911a020e3e2881480bb003c11b80090176015c1f180b30476028c11e817f011e09a4151805f0faa420491f918b00ba00cc041819101ba21d4937939d00f249ac05bc88d0c2d01e635386ab27b9015e00780a3047a196c04782a3086a4dfc09c807d00f2015a059c04b0175015e0bf808f04d2017c084810301a611e42f886d7248e494483e918724d6015c3df800081470c14007823d0cb6023c01bc01d26fe01e4059810309060354278400f806e003c121809b811e017c1db80d1261e17b201bc7d5286e00740078245013e03940708099011e0a8c02f80370196026a01bc01d001e091404f80e501c2026401b816b0f5e0314255972c806f03943ea800f013e023c00e805f024e05941698037070a0f6c8e4828e806f00740078245013e039407087d50cfe1a14121808f04d2017c19a80a30f76033406280ed067a03ec01b8865299622342f880b700e103863d483df0096038419c40e58faa003c04f867f048a1a1404782690546007433b80bb100a012c0d980690be605dc09c918d07c608149e0819a81c30cd41698164818b023c06282a281bb007402f8377060215e206dc7db0faa4632067c7d5235d0196047826901a62194085810308da138c47c825c801f1f6c067945d048e003c315808f0d1619fc06d828304fa0a040ff810b020612ac27886bd0d9e111c16b83e300c9036e047805f06325a3449f8697040a257c05d40cfa8ba091c007808f0546017c067868b01b60a0c04d40db8df6023c02f885b04d20a8c085810308da565c22480f9044a0eec372835a819f091c00780cf0506042c047868b261e13c2067d45d001e023c13482a300be1b5c09c83930d16012c44480cf021612e43ea825c819f023c13484bd0c3e0372007c00f048d02de0478269016d003e06d930f01b6299c06d863113160834029800f045a033c2719399011e09a402f945d0faa1f3c1b780f9087e5a740d582250a6a1da473140db8d160cbc345867f011e09a406d8109061203763ea804e81b71a2c04784f081af5d0c03840cd860e049c42840a38f465b6a048c01d0ab9023e051808f07d20242065d44d13aa5ae2038c05f092201c428340c9803a0562061c01d025102ee03280910147155c05140ad81a254d2032c29900320e84048801d00be0a8c134885b015a026c37f806508260ae419d85bd01862b6434f871d07861e641dc81fd0482179c94b40ad80be216c14c8091015a09a4151805f060a0504355926b0dae1a7406c95b710ca4e141c28389025612ac15840ad80320a8c15d8091060a0502051c017013e1a244c88031296d02461d7801d0b8501a600e85f3123d010e2d082a304d20b42018c55f0aca01a200ec043015a032c0518567003a02ec01882a30d12032400b801500be04ccba1809102c21f64b3f40918fb21d2a00ec0cb012200c41518689002e007400a805f26fe22743a381332e86559a05dc03105461a2405d91d92e861bda05dc03105461a2412480cb0146024400b967f019a041c8ec85af0cae247405d840f065e27440d782cc819b03ac065809101f6270a065c0ad00620a8c3448017003a0054085810901de033417880cb0ab6187cb3f82130fb22a5a066c689086a0494127824b06d654f2065c0310546005c084810b015a1a24021801d05e257f42b3967f04261f644a596bc815b00c41518689002e007400a854d0aa6032c056824f04a210d406e40cb8132072c0758913070a56dc2a980310546005c10c801501921a242e680990a9a072c07581e3147213f406581430d3e4e2c489838d023a047c1c7838501f64c74021801d0532017c303824d037602242ca956702e207c430240cb94f215243d58a7c808700c415180172d7e03bca9a809f081e1e1c0ab8042819300c410582a2817b007cbb340ad8d12005c084810b0fb202b4b3f401f8132007a049c17f03360d1c00e849c81175e9cbcb944280a7091c12780532a3901ae27380d30192126a032c6ff086d013e1be8256803f01440854017a63a13bc00c84ef002e007c0458028803f0334049882309de007a00bc0cd0126208c98e84ef09d213b41fb801723b20e5c02781510ca20db41ab860700d6170a00bc093019a208c277801f09de01940a084ef00ca024c27483f70782033498e8207099e095402787df0b5a06c42d086af017a04fc16380e5016a532ca95813d0c0e005c2ae40bd803a157c06b409389de017c01680db09de032c00c80e109de00a4079809309de13a405e860f016a54ac06b40f381c2032c04984ef09d200a42d6801d066e4764097808881c313a42778093019600542e1839a8197032c27788910251032e05e84ef01960a643ef809300ca06a41e491d9139e05041d394cf133a06c416382670051032e27796b7027d02f627784e90b59024e27784e90b5a024c4e78093112213bc065829900ca04fc049805f009e02f40a083a7299e267409481a9005209545ba947d0361032eb5b809389d2032c049860681b713bc0328140819713bc06580150b85032e27780cb003a170a065c4ef00ca017c027802d017a13a427684cf0b5a050406d80ca812713bc02f804f017a13a403284cf012600b407080f3028216b4065c5a10d5e032a079c09f0aae13bc27484ed06be00741958689296e) (q (ReplayFast.packedGroup 6 0xa061c8ad000502ee4dc8002816f279400140b38cde000a057c7ad000502b633e800281575e4c00140a99d3e000a052c1e10005028e19480028143261c001409d8e6e000a04dd3950005025e9cd800281274d2c0014091a8a6000a047c5d90005022e2d180028113171c001408790a6000a042c5c90005020e275800280f3139c0014075907a000a038c5e1000501be2ee800280db16a400140698b4a000a032c2e11cc1012e0258c1080c302040aa828d0ca1017e33580e30616009c920405d8842508c544405b8d2a0cc202cc003067e064c0c4815d20f2460c02380870139015e32c947b06120aba025c0030c0e219427380d30216011c0838029010e021403795b7070e299c75293610e6e07540d9881d00964e345c98be3177e304c15d80970142096c5e98ba9067e5132025c0030c0e139c0698aee8087156400140419156000a01bc037008242d418b90bc8083009c18f92ec806f4ae484e826d255d00c62b18002800f15840014005800617841c88031287e158400280372a0613bc001943f0b0a06e409885510086158400287e50fce003400787372b6e0fe40a386d7000e3e1c7c9871f06a9001e0018551000e0e441ca807d2b2a05dc52d80408087000c2c583910aaa0734b378178806f000c3f287e706ba181c60a84e503ed00c60018585037606e402685e107221f943f395b70182040427584ef26e231b40fd80050aa2003c2b18559001a181c4f79443028e4e3478d8f8d05423e2a016c593030a07a2014c551000500966e38002803b464c95c852f253500668c89199051a4682007c00f061e322a007c11107c20f4a001c08f001e009400c83ab00060f540cb80d126c20074bd340038052017c016800326c20062001c0190006003c018808f04d20a8c06185472e8600dc1d280430b6a15dc5088520808700c404782690b2e28442b84037804a06c200ec10f03e5000e012800f006205fc0478269003a00dc56f804b076e015cadb9743018e01c4001829101e20324049804280af003c01b8adf0062007402f83e506ed00e632f803380664e2a01bc00f2dbe00dc1f1800f004a023c1db80d1261e07cc08781b4806f012c04782a3006e01640478025001e00c40bf826901ad00de018817f004a066c00e81770be6023c13480690fb24602012c36b001e07f40688024806701d4055402594ce003c1d8808f00be0a2432e86330dc1003e00c8025001d00660198018801f00cc00c802900be023c9b086d70be2050413482a3056e49ac41f80c3001e16c401c834a801f030c047805f26c217c413486d70546050415b926b107e0eb4978800f0af202942bb400f811e017c9b085f104d21b5c1518141056e49ac41f83ad25e200c40bf800f003a0d240a2918728c2015c1b480370bee1b7a02bc08f05460adc12a803102fe017c04580b504f225c41d1841c806f023c02f93610be209a436b926b107e0074018817f075a4bc410a82a323b20f4421892470aa608c2019c09100630ebc01888650256034c98785b301b2475cae384d7001e007404f83750206094412784ab2b065cac99280a88063003c04782a30062017c01986d705920742019c08f059202b2018c00f011e00c418283b701a21bf404f81b50cc2068c127403180be023c36b85f10dba00cc00782690546015c935885b00960dd491b809f04a2093c01b81f10062133c396897d26ce016c73183fd0b720fbcaf8405b811e0a8c02f85f104d21cb44be9367040e26641f689f1078d015e0478033054604e41ba8037801e0f2c04f808f049e252c1524033a6c2181c2b2855726c256a4007808f013e13c4036400f8cee015c05d8033001e02240478269003a012c2f9817701b5003e01b805700b602ec0078237047600cc047801d00be0ecc53381730be21b5c02b8033011e09a400e804b0be6033a01bc05700b602ec007823d0cb6023c057803680b7003c11b823b08061f241cf4057801e087433b8057011e0a8c09c800f047a017c3ea8065051d015e0078237013500ce019800f043a015c0198363003a1a2c34287d50abe0ef42018557001e46f411b823d011e09a4151825d013604e202bc00f00660d8c02b809f0d16040c08484790aae023c13482a30a4a13c406a87d5080604e412e40578066087400740338faa22cc007823d011e09a400e80a3046e02cc02e805b0faa00cc292907122f647dc2e086850d160a848fd91e88067028c059805d00b602ec02b83e3001e08ec11e817f011e09a402f8525006641ac8c6919f00c2064417c91b3016e46ba02dc08f0546007402d82bb0932069c2be405b803a0fcc1ff814d0a3900ce007805d014608f404782690066016c86382710281016e05d805707c6028c0654033801e02cc05d80570a4a01741f1823b014605fc047826900be00cc941806105f203149494033803a003c02b821f016605f408980bb00ba0f8c051817f011e09a402f805b00c200cc0c882f922ce02dc8b4405b801e02cc05d80570a4a01741f180a302fe023c134807900b60aa4041407987c6023c134805f03220be497280b725c100ce171803302fe023c151837910ea21e49ce93a503ea0aec1a7405d801e015c10f80bb016608dc11d80a30fce08f40bf808f04d2007402f800900ba05f408987d5247e453c29282e324aa420403c8137083901e60478269001e) (ReplayFast.packedGroup 6 0xd3491a402f801a020c00b800100f23ac400d801300e200440168033034a00bc0254033802e00542b486fe805f00340098083002e000403c8eb1003601c4008802d009202840569423293d00b601787db005a0132017c22501f205ec328849f0889004e00b800d00f2027436b8105293d00460008083007100360148083001a01e40218010801b01e4006807c801f08c4328400d8106003c009800d004a006c01680ff011e01bc00087850036005c20c402d87ee0762009c02d00f2020c0008c6d01250046214842b0bf617e40098501002100b603c807d001e003401280710142000403c8017010600b404e810f26b2018c97e92e1051a4b02016c083001e0034012807100ae0132012c001010600ca006c083002e01e4000806f011e00b40068071001e00a4074804d01fe0174018804b0086535c3c280a100f2005c7588083022202b411892c0801b005c03c807100ba535c2fb860100e2016c00b80310096028403c805d008600a40078083005a00bc006808b0cd202440568075004a08ac1624091801e028400b8079005e01bc0418001011e00b473083f703b203fc3c2408b8106005c03c80a1005a01c43e38e6107ee0fd4030923480eb005c02580a100f23ac40418111015a05dc33a83ce80b707b405b402f8002020c01480e88023023c0378011092a0012016c5f7008610a2007c00f00ea1f1405b400f805a005c04180a100f23ac4000802f01fe027c11e8481009601c4014804300ae36343088111013a024c087935901da08c40318127001e051c8ca4057811e01bc07f80010f0900be05080171cc20004081846d014201e4041807100861f6c3e2887b044a03e4096865105420634839402d802e020c05080791d62005402b801b005a01c401880430fb6012c43d822501f219441188110805b03fc181401b802e006a000c08f00de000200dc0a11cc10006041801b005e180400080290881000600d8079288e040402d808b0106000401681d880fb00c4303402d8036020c080808b00e201e402d9447000200b4026c09125b64a9401390aa805b00b407180a1009900b608080790036016ca23800100e2022c041836f004a00b438a80a10202006c038807900b6022c041836f288e0004012802d0e2a01361fb80171cc100b602f925e804b4bdc96e828d25790006038808b0202005c04187cf008200a401880430fb61f143fd804b016e00941b7800107520ba44038e64804b022c08080fd00f2005c04180ad002a028c01283dd009a398c17f86a90915006e00280cb0036022c0808017010601c401480310fb61f143e7971f0096100c3fd812b0c06182427f80b10df200b40128449009a398c03e819321821fbc864407da51e1fbc94a404d889208941fb9238804b100c045810100f2005c04181db0752009404e831a805b03f4157821f081d00961d482250e1203e2011cfa30145006e0148071002e00c402580cb000a040407e8023023600b43fd804d003602b405183dd02f201f4012824f0496145c0c140ad80f2005c04dc09d00c5013620180a103ce0c9c9b8402d8b1e02b200dc10100e2032c045801b01060dbc00280230236005c018804b0b1e03f402680a307ba010c511875b135a1f7404d836b0059026e07e892b002e005437f810108160fdc73081db0e4a12fa026c071000a008c01881770b1e010c4c189ad0bf618240b74023803601c400b80310096032c002858f0116040407e80790106026c064836f03ba013428b94d7022e00b43ad8501018a02c4011800e8193020c080808b019203f404d8079002e038c050809d29ae018a071c71f0e3a09ba064c0e300be061c8c2401b800a020c220938d0c06006c0218500816302dc064895a804703cc1fb80b100be008a079c13103820e0402f812f0e4a03ca098c383016204bc392806b223904be02f828d06160fdc392904d20c20704643409181220a34185909e8257010c014858f01ba260c17d40cb813a01e40828005002e1b5c74d8aaf11a6045c3ab80290a0102b628a89ac811701e404181c5265217e4045802f011e144c002c59307160012048d0bf05424aea012c0bb0126009407e80908153465c13f91a6807f010c0bf812b007e039c044c2ad01520c84044925d015a32840e98e5a815b054c15c8e5a815302ec64981d31c99022619081d6807f05fc01f816d0a8e05da01fc17f0086071c01f842f029e2c8201fc705011202a405980ad02ee0ab4adf856b01962a844c487bd05d61a4c060844b07ea00fa095c16d0a3205da094c37b07f606fc1bd8432824b038451c8164808f049c0ca8047022b0f740b3840c81830454060831704fe4b5a060d2a105664ada010c0210182037a091d243248a0acc92040f581ea457a08fc2b3232504768329061062e419a08cd24d051a490a08ad2eb07324b32088cca103a639aa082c0870209043e04e841a820f0d8451141058666027436b40f5a2b20a348a9406386b2074c03140f380d6463a078c3f707e2548486f406b9cd608c4758400380d6000a077d10b000500f601e800281db03d400140eba6e6000a073c1d50005039609a800281bf037c00140e182ea000a06ec3730005036e09d800281b3238400140d781ce000a06ac6c70005034612f8002819f0ed400140cd85ea000a065c3130005032617e8002818f1d7c00140c5a3c6))) (q (ReplayFast.packedGroup 6 0x4400c80170132004c0898124802f00c4014851f012e2f8c0018007002e0072008c01101a6008c00880030062036406780870095008e00180070052147c0c4801c803f062420840118022001c0148043003e008a008c0330021007e00880290a3d0046008800d8faa025c0064019803200b401240118002001c001801d002200c430380970086062400c801f010e00bc1fa8035004b00ac8c7401f80ca005e1f88016802300040084013831e004a008c01f005200440938085008d00460018097000e0044012801c802300c43038003012e001c0148043002205740c783f10026454c3ea803f0d1201aa008c0310c0e000c04b80070052063c00980110faa0fc401f86891cc100963ea800d800e1a24006401f8062181c0018007005202e408581090bfe01dc0c78202801f003c8314015804a466c1369198800700040018085003e00541ee811503990056001800700864c9405e80210bee00542534003800e00c4021806d018e030c98780392ece53446e680e714ce036c00180d30f8225fc02581d12a3e38a46918de10686072201cc05100aa024a019c029000e5c7a017c0a9233d00b618b827f233500ae08f8018801f419c15990648013003c004915b05ca457a004c00f001209b48ac40058c3e014403f80048027004c07a4027823a1014013826d23210096172830b2341007600e827a802f000400b812304fe0c5c927401d803a09fc18b927e8047000403d40218002007ca68401da4ea0acc938401b88fe086a009c01305660c5c8a84013a2b609fc8aa4011a28e09fc8a4400f88464162006c00100520824008800f01ce004c3ed82f106d60032009c0110002004c3478e6080270044018804b0002019405d8418801f00440008043001e0ab2008c0e70062012c0148001007e082402182ad0022006c009801d0e2a1c9438f8021006a4a9a010c031009600043ed80230312468c8d2805d0041008e94492870caa008631594af019a4e1200ec0290062000402c80170fb648ca009c0010d1e0fdc3ed8012803700040218088802f0004009c11924ad0046018804b0052000401f8043064201942048089104e20b406a94911da1003e0008069018600a41048043003e0394a68800b01a100366f080290a3e00c402580010086027407380bb01da348c75882ad022213cc2ce82310242142449b8927001a02d407d82211642234c0de87cf0fa61ef40228123003a003c13884a4801f0acc03292a507ea49c2006d3590441002e069800b0ef603ba005c001000a03ec34280432652112c005863b001a1f4c124400d8bee01cc01180310136012a005c001000a03ec34280432652112c4bf863f0182002c11a82af0c223632005c7ef1dd500160008043019e25fc002862f0c5a1f6c094804f037e035c0778095012e3ac43f78efd001e39fa004c30b05664162002c00105e2010c06982ac8003010c018800b002e0024000807900da024c05280eb2dee23dc00680ff047a037c0d08117015e0012006c009000203ac049809d002e002c081800d0fb6014a006c94b055202cc37f4009805e01c4005808300f2004c214801b001249ac92387db080605ec01a4009803600340418079002610a400580090e1249243ed840324720fd401a4009803600440418079002610a4005800104ba492c86c849f013a090c68982750011006e0068011010601e400984290016000400d871f0e1a112487892c30fb609cc24f8403252e0fc43468cf4803700340418079002610a4005801b0e2a4b043ed8403075200d200dc011010601e400984290016000496e92bd21d60a8486080ff225a08f412192270a5a4832008c00b000211d4236810280170034012802f001601c40088021005a497a005c02f004a020c03c801308520034038801b0042002c07190b925660a849694021805a4bf438a92f6801703fc00d8071011e01bc0418079002610a40178025001a000402480330e3e43a495d92db225609cc24f803b00ce002c00288f7004246ac0e0809d1871002e000807121d203fc89580a7017e21fc03c858d007246ac0e08a131872002c529810d0055006e038808300f2004c214802f004a0034000926324be435c92281d90036127c07f8033222e015c01c804c80af009407f9117001a01c4931802f24be006c019800121ae020c03c80130852491424f808f00de001447b8021009b46140e08c92804306740104039833a14ec08d80e0805f000403c8017021d00960418079002610a40068017009a1a7c082805d00ae00e401280810e2600ba02bc079002e10eca11808c809b0034041805700b60124038801100be1c94026405b801a020c38c871d00e200440404057801a015c038802c80af0034038805726061c4c93540578e4a1c3c93240398e4a1c3c93287652492009c146907f03be494a017d2c3051a4b8a016c01b005a1c1c38e926c805b006c97f870d24c5006e384871f0e324982009c013071617e42fd800100f200c4014809301d60374b7b849480270004052400d802601e4041800d0086086a006c01b001a020c03c80010206004c197824b2f5a094200dc01300f2020c021887a8027004c00d800d014201e400b8eb10002020c0388011005a0124019802f0f9e027c51280ad009500be00680130106005c00080791d62006c0388011005a012401780f100c2) (q (ReplayFast.packedGroup 3 0x1a40618004801300240c0800c800b042c01082090009002e007800100061f6406787db000e00a40218469035a4fbc00d801300d21324061897f03a20104005400f80061f64018800f01ce181a007c00300021f6405d80030fa602ac0148041007a003c0018007002e00043e987db0a3e030400c814702920dac0218ca100060d8400a40178002000c3ed800700520824178401598ee1da462c4013835a1d32008c003005200c4083400f800600a401890f4801b0054007400380020034001800700220bc47aa8027003e001c0148003002200c40d9880505e246f490480370672233a008c0310052001c001851f003a) (ReplayFast.packedGroup 2 0x430062000c3ed87d90002003c00481b3100a00140d693ef002603dc0e88c10800b000400187d9006200240d988050052001c0218005001d0026007800100061f6c00380290086002c0068a0d0856218c0088008801b002c00780070002000c3ec80290086)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38850 : (runProg 6 (evenMask 217) (s38850,get4 s38850 0) p38850).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1.H2 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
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
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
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
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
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
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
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
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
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
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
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
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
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
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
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
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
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
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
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
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1488 := (m.upC 28 1 [29, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1492 := (m.upC 28 1 [30, 60] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1495 := (m.upC 28 1 [24, 60] (by decide))
  have Z1497 := (m.upC 28 1 [20, 60] (by decide))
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
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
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
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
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
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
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
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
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
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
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
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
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
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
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
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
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
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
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
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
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
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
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
  have Z2849 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2851 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2855 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2857 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2858 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2860 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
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
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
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
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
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
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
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
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3334 := (m.bitC 1 3 (by decide))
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
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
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
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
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
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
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
  have Z3899 := (m.poolC true [11] [16, 32] 1 0 (by decide))
  have Z3955 := (m.poolC true [47] [16, 32] 1 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4091 := (m.poolC true [11, 38] [32] 0 0 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4217 := (m.poolC true [14, 37] [16] 0 0 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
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
  have Z4237 := (m.poolC true [14, 55] [16] 0 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4323 := (m.poolC true [21, 26] [32] 0 0 (by decide))
  have Z4325 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4335 := (m.poolC true [21, 37] [32] 0 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4339 := (m.poolC true [21, 38] [32] 0 0 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4387 := (m.poolC true [22, 37] [32] 0 0 (by decide))
  have Z4391 := (m.poolC true [22, 38] [32] 0 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4423 := (m.poolC true [25, 26] [32] 0 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4431 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4439 := (m.poolC true [25, 38] [32] 0 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4479 := (m.poolC true [26, 37] [32] 0 0 (by decide))
  have Z4483 := (m.poolC true [26, 38] [32] 0 0 (by decide))
  have Z4484 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4631 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4632 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4635 := (m.poolC true [38, 55] [32] 0 0 (by decide))
  have Z4636 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4641 := (m.poolC true [38, 61] [16] 0 0 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4648 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5989 := (m.poolC false [3, 33] [12] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5993 := (m.poolC false [3, 34] [12] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6131 := (m.poolC false [6, 33] [60] 0 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6149 := (m.poolC false [6, 53] [12] 0 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6165 := (m.poolC false [6, 63] [12] 0 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6353 := (m.poolC false [17, 23] [12] 0 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6401 := (m.poolC false [18, 23] [12] 0 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6473 := (m.poolC false [23, 53] [12] 0 0 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6481 := (m.poolC false [23, 57] [12] 0 0 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6513 := (m.poolC false [27, 53] [12] 0 0 (by decide))
  have Z6515 := (m.poolC false [27, 53] [60] 0 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6533 := (m.poolC false [33, 34] [12] 0 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [60] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6565 := (m.poolC false [33, 63] [12] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6673 := (m.poolC false [53, 54] [12] 0 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6681 := (m.poolC false [53, 58] [12] 0 0 (by decide))
  have Z6683 := (m.poolC false [53, 58] [60] 0 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6685 := (m.poolC false [53, 63] [12] 0 0 (by decide))
  have Z6687 := (m.poolC false [53, 63] [60] 0 0 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 27, 53] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 23, 53] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 54, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  intro h16 h39 h72 h78 h80 h84 h88 h103 h108 h124
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u39 := negOk (f:=f) (i:=39) (fun eq => h39 ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u14 := (R u78 Z671 78)
  have u20 := (R u84 Z989 84)
  have u29 := Z1466
  have u93 := Z1467
  have u44 := (R u108 Z2242 108)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u77 := (R u109 (R u93 (R u78 Z654 78) 93) 109)
  have good : Claims4 f s38850 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3208,Z6564,(R u1 Z3 1)⟩,⟨(R u84 Z922 84),Z4194,Z7544,(R u84 Z922 84)⟩,⟨(R (R Z1656 u80 80) u88 88),Z5022,(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,⟨(R u113 Z2511 113),Z5656,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R u65 Z130 65),Z3373,(R Z6828 u88 88),(R u65 Z130 65)⟩,⟨Z1139,Z4423,Z7700,Z1139⟩,⟨Z1860,Z5261,Z1860,Z1860⟩,⟨(R u124 Z2665 124),Z5749,(R u124 Z2665 124),(R u124 Z2665 124)⟩⟩,⟨⟨(R u72 Z392 72),Z3614,Z7084,(R u72 Z392 72)⟩,⟨Z1354,Z4596,Z7844,Z1354⟩,⟨Z2133,Z5463,Z2133,Z2133⟩,⟨(R Z2838 u103 103),Z5852,(R Z2838 u103 103),(R Z2838 u103 103)⟩⟩,⟨⟨(R u16 Z566 16),Z3830,(R Z7332 u88 88),(R u16 Z566 16)⟩,⟨(R u29 Z1477 29),Z4933,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 Z2314 109),Z5555,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R u124 Z2986 124),Z6228,(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3267,Z6656,(R u65 Z28 65)⟩,⟨(R u84 Z969 84),Z4227,Z7600,(R u84 Z969 84)⟩,⟨Z1735,Z5043,Z1735,Z1735⟩,⟨(R u49 Z2528 49),Z5679,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R u72 Z185 72),Z3471,Z6848,(R u72 Z185 72)⟩,⟨Z1170,Z4476,Z7738,Z1170⟩,⟨Z1945,(R (R Z5285 u39 39) u103 103),Z1945,Z1945⟩,⟨Z2737,Z5781,Z2737,Z2737⟩⟩,⟨⟨Z475,Z3671,Z7132,Z475⟩,⟨Z1383,(R (R Z4631 u39 39) u103 103),Z1383,Z1383⟩,⟨(R u108 Z2177 108),(R (R Z5483 u39 39) u103 103),(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨Z2856,Z5988,Z2856,Z2856⟩⟩,⟨⟨(R u108 Z606 108),Z3875,Z7371,(R u108 Z606 108)⟩,⟨(R u29 Z1504 29),Z4967,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u45 Z2337 45),Z5576,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨(R u124 Z3028 124),Z6368,(R u124 Z3028 124),(R u124 Z3028 124)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3298,Z6700,(R u1 Z45 1)⟩,⟨(R u84 Z1030 84),Z4319,(R Z7643 u88 88),(R u84 Z1030 84)⟩,⟨(R Z1812 u103 103),Z5217,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨Z2575,(R (R Z5709 u39 39) u103 103),Z2575,Z2575⟩⟩,⟨⟨(R u78 (R u72 Z275 72) 78),Z3531,Z6874,(R u78 (R u72 Z275 72) 78)⟩,⟨(R (R Z1226 u8 8) u20 20),(R (R Z4524 u39 39) u103 103),Z7762,(R (R Z1226 u8 8) u20 20)⟩,⟨Z1969,Z5305,Z1969,Z1969⟩,⟨Z2772,Z5802,Z2772,Z2772⟩⟩,⟨⟨Z509,Z3719,Z7207,Z509⟩,⟨Z1414,Z4668,Z1414,Z1414⟩,⟨(R u108 Z2223 108),Z5510,(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨Z2883,(R Z6056 u88 88),Z2883,Z2883⟩⟩,⟨⟨(R u16 Z729 16),Z4056,Z7498,(R u16 Z729 16)⟩,⟨(R u29 Z1555 29),Z4984,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u45 Z2395 45),Z5604,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨(R u124 (R u108 Z3084 108) 124),Z6448,(R u124 (R u108 Z3084 108) 124),(R u124 (R u108 Z3084 108) 124)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3319,Z6769,(R u1 Z92 1)⟩,⟨(R u93 Z1077 93),Z4354,(R Z7674 u88 88),(R u93 Z1077 93)⟩,⟨(R Z1840 u44 44),Z5240,(R Z1840 u44 44),(R Z1840 u44 44)⟩,⟨(R u113 Z2614 113),(R (R Z5728 u39 39) u103 103),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z317,Z3570,Z6996,Z317⟩,⟨Z1316,Z4550,Z7790,Z1316⟩,⟨(R Z2056 u8 8),(R (R Z5435 u39 39) u103 103),(R Z2056 u8 8),(R Z2056 u8 8)⟩,⟨Z2792,(R (R Z5826 u39 39) u103 103),Z2792,Z2792⟩⟩,⟨⟨Z545,Z3773,Z7278,Z545⟩,⟨(R u124 (R u84 Z1448 84) 124),Z4719,(R u124 (R u84 Z1448 84) 124),(R u124 (R u84 Z1448 84) 124)⟩,⟨(R u124 (R u108 Z2285 108) 124),Z5532,(R u124 (R u108 Z2285 108) 124),(R u124 (R u108 Z2285 108) 124)⟩,⟨Z2946,Z6149,Z2946,Z2946⟩⟩,⟨⟨(R u16 (R Z802 u8 8) 16),(R (R Z4090 u39 39) u103 103),Z7522,(R u16 (R Z802 u8 8) 16)⟩,⟨(R u93 Z1593 93),Z5003,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u108 Z2478 108),(R (R Z5628 u39 39) u103 103),(R u108 Z2478 108),(R u108 Z2478 108)⟩,⟨(R u45 (R u29 Z3121 29) 45),Z6512,(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3233,Z6580,(R u1 Z7 1)⟩,⟨Z926,Z4203,Z7555,Z926⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5028,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2515 113),Z5661,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R Z165 u20 20),Z3390,Z6833,(R Z165 u20 20)⟩,⟨(R Z1144 u88 88),Z4430,Z7708,(R Z1144 u88 88)⟩,⟨Z1867,Z5266,Z1867,Z1867⟩,⟨(R u124 (R u84 Z2672 84) 124),Z5757,(R u124 (R u84 Z2672 84) 124),(R u124 (R u84 Z2672 84) 124)⟩⟩,⟨⟨(R (R (R u72 Z404 72) u80 80) u88 88),Z3620,Z7089,(R (R (R u72 Z404 72) u80 80) u88 88)⟩,⟨Z1359,Z4604,Z7848,Z1359⟩,⟨(R Z2158 u44 44),Z5467,(R Z2158 u44 44),(R Z2158 u44 44)⟩,⟨Z2842,Z5858,Z2842,Z2842⟩⟩,⟨⟨(R u16 Z571 16),Z3849,(R Z7339 u88 88),(R u16 Z571 16)⟩,⟨(R u93 Z1486 93),Z4953,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2319 109),(R (R Z5560 u39 39) u103 103),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z2991,Z6252,Z2991,Z2991⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3274,Z6672,(R u65 Z32 65)⟩,⟨Z979,Z4232,Z7625,Z979⟩,⟨Z1759,Z5050,Z1759,Z1759⟩,⟨(R u49 Z2532 49),(R (R Z5683 u39 39) u103 103),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R u65 Z221 65),Z3491,Z6853,(R u65 Z221 65)⟩,⟨Z1193,Z4487,Z7743,Z1193⟩,⟨Z1949,(R (R Z5290 u39 39) u103 103),Z1949,Z1949⟩,⟨Z2748,Z5788,Z2748,Z2748⟩⟩,⟨⟨(R Z485 u14 14),Z3677,Z7158,(R Z485 u14 14)⟩,⟨Z1393,(R (R Z4641 u39 39) u103 103),Z1393,Z1393⟩,⟨Z2187,Z5488,Z2187,Z2187⟩,⟨Z2860,Z5996,Z2860,Z2860⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z3879,Z7383,(R u45 (R u29 Z634 29) 45)⟩,⟨(R u93 Z1527 93),(R (R Z4971 u39 39) u103 103),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u109 (R u78 Z2359 78) 109),Z5582,(R u109 (R u78 Z2359 78) 109),(R u109 (R u78 Z2359 78) 109)⟩,⟨(R u124 Z3032 124),Z6400,(R u124 Z3032 124),(R u124 Z3032 124)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R u124 Z3302 124),Z6720,(R u65 Z64 65)⟩,⟨(R (R u84 Z1037 84) u88 88),Z4327,(R Z7648 u88 88),(R (R u84 Z1037 84) u88 88)⟩,⟨(R Z1817 u103 103),Z5223,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u49 Z2579 49),Z5713,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u78 Z282 78),Z3540,Z6878,(R u78 Z282 78)⟩,⟨(R u29 Z1266 29),Z4530,Z7771,(R u29 Z1266 29)⟩,⟨Z1974,Z5312,Z1974,Z1974⟩,⟨Z2776,Z5809,Z2776,Z2776⟩⟩,⟨⟨Z522,Z3737,(R Z7229 u88 88),Z522⟩,⟨(R (R Z1435 u20 20) u60 60),Z4687,(R (R Z1435 u20 20) u60 60),(R (R Z1435 u20 20) u60 60)⟩,⟨Z2241,Z5516,Z2241,Z2241⟩,⟨(R Z2890 u88 88),Z6080,(R Z2890 u88 88),(R Z2890 u88 88)⟩⟩,⟨⟨(R (R Z771 u77 77) u80 80),Z4066,(R Z7504 u88 88),(R (R Z771 u77 77) u80 80)⟩,⟨(R u29 Z1565 29),Z4989,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u109 Z2412 109),(R (R Z5609 u39 39) u103 103),(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨(R u124 Z3089 124),(R Z6464 u88 88),(R u124 Z3089 124),(R u124 Z3089 124)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3326,Z6774,(R u1 Z102 1)⟩,⟨Z1095,Z4364,(R Z7680 u88 88),Z1095⟩,⟨Z1848,Z5245,Z1848,Z1848⟩,⟨Z2626,Z5733,Z2626,Z2626⟩⟩,⟨⟨(R (R Z325 u8 8) u39 39),Z3577,Z7026,(R (R Z325 u8 8) u39 39)⟩,⟨Z1327,(R (R Z4559 u39 39) u103 103),Z7804,Z1327⟩,⟨(R u72 Z2072 72),Z5441,(R u72 Z2072 72),(R u72 Z2072 72)⟩,⟨(R Z2811 u39 39),(R (R Z5831 u39 39) u103 103),(R Z2811 u39 39),(R Z2811 u39 39)⟩⟩,⟨⟨Z551,Z3795,Z7291,Z551⟩,⟨(R u124 Z1452 124),Z4732,(R u124 Z1452 124),(R u124 Z1452 124)⟩,⟨(R u45 Z2297 45),Z5536,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z2965,Z6168,Z2965,Z2965⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4095,Z7530,(R u113 (R u65 Z866 65) 113)⟩,⟨Z1606,Z5007,Z1606,Z1606⟩,⟨(R u49 Z2493 49),Z5634,(R u49 Z2493 49),(R u49 Z2493 49)⟩,⟨(R u109 (R u93 Z3150 93) 109),Z6520,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3242,Z6596,(R u65 Z20 65)⟩,⟨Z953,Z4212,Z7560,Z953⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5032 u39 39) u103 103),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2520 113),Z5666,(R u113 Z2520 113),(R u113 Z2520 113)⟩⟩,⟨⟨(R u84 (R u72 Z173 72) 84),Z3422,Z6839,(R u84 (R u72 Z173 72) 84)⟩,⟨Z1148,Z4436,Z7725,Z1148⟩,⟨(R u109 Z1906 109),Z5271,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2705,(R (R Z5763 u39 39) u103 103),Z2705,Z2705⟩⟩,⟨⟨Z429,Z3639,Z7106,Z429⟩,⟨Z1364,Z4614,Z1364,Z1364⟩,⟨(R Z2162 u44 44),Z5472,(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨Z2846,Z5865,Z2846,Z2846⟩⟩,⟨⟨Z579,Z3855,Z7354,Z579⟩,⟨(R u93 Z1492 93),Z4957,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 Z2325 109),(R (R Z5565 u39 39) u103 103),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3015,Z6272,Z3015,Z3015⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3284,Z6681,(R u1 Z37 1)⟩,⟨Z988,Z4239,(R Z7634 u88 88),Z988⟩,⟨Z1763,Z5208,Z1763,Z1763⟩,⟨(R u113 Z2552 113),Z5688,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3500,Z6859,(R u65 Z233 65)⟩,⟨(R Z1198 u88 88),Z4507,Z7747,(R Z1198 u88 88)⟩,⟨Z1956,Z5294,Z1956,Z1956⟩,⟨Z2755,(R (R Z5792 u39 39) u103 103),Z2755,Z2755⟩⟩,⟨⟨(R u78 Z491 78),Z3707,Z7166,(R u78 Z491 78)⟩,⟨Z1406,(R (R Z4647 u39 39) u103 103),Z1406,Z1406⟩,⟨(R Z2210 u44 44),Z5494,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨Z2867,Z6016,Z2867,Z2867⟩⟩,⟨⟨(R u78 Z715 78),Z3883,Z7394,(R u78 Z715 78)⟩,⟨(R u93 Z1531 93),Z4975,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u109 Z2363 109),Z5593,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3038,Z6412,Z3038,Z3038⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3306,Z6748,(R u65 Z68 65)⟩,⟨(R (R u84 Z1041 84) u88 88),Z4335,(R Z7655 u88 88),(R (R u84 Z1041 84) u88 88)⟩,⟨Z1822,Z5230,Z1822,Z1822⟩,⟨(R u49 Z2590 49),Z5719,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R u78 (R u72 Z287 72) 78),Z3547,Z6948,(R u78 (R u72 Z287 72) 78)⟩,⟨(R u93 Z1287 93),Z4535,Z7775,(R u93 Z1287 93)⟩,⟨Z2041,Z5425,Z2041,Z2041⟩,⟨Z2781,Z5816,Z2781,Z2781⟩⟩,⟨⟨Z533,Z3758,Z7248,Z533⟩,⟨Z1440,Z4696,Z1440,Z1440⟩,⟨(R u124 (R u108 Z2274 108) 124),Z5522,(R u124 (R u108 Z2274 108) 124),(R u124 (R u108 Z2274 108) 124)⟩,⟨(R u49 Z2902 49),Z6100,(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R Z776 u77 77),Z4074,(R Z7509 u88 88),(R Z776 u77 77)⟩,⟨(R u29 Z1569 29),Z4993,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R Z2433 u103 103),Z5616,(R Z2433 u103 103),(R Z2433 u103 103)⟩,⟨(R u124 Z3093 124),(R Z6480 u88 88),(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3339,Z6805,(R u65 Z116 65)⟩,⟨Z1108,Z4387,Z7688,Z1108⟩,⟨(R u108 Z1852 108),Z5249,(R u108 Z1852 108),(R u108 Z1852 108)⟩,⟨(R Z2651 u20 20),Z5738,(R Z2651 u20 20),(R Z2651 u20 20)⟩⟩,⟨⟨(R u72 Z332 72),Z3582,Z7033,(R u72 Z332 72)⟩,⟨Z1332,Z4576,Z7810,Z1332⟩,⟨(R Z2077 u103 103),Z5448,(R Z2077 u103 103),(R Z2077 u103 103)⟩,⟨Z2820,Z5839,Z2820,Z2820⟩⟩,⟨⟨Z557,Z3801,Z7310,Z557⟩,⟨(R u124 (R u84 Z1457 84) 124),Z4925,(R u124 (R u84 Z1457 84) 124),(R u124 (R u84 Z1457 84) 124)⟩,⟨(R u45 Z2302 45),(R (R Z5543 u39 39) u103 103),(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨(R u124 Z2973 124),Z6192,(R u124 Z2973 124),(R u124 Z2973 124)⟩⟩,⟨⟨Z883,Z4106,Z7535,Z883⟩,⟨(R u16 Z1623 16),(R (R Z5013 u39 39) u103 103),(R u16 Z1623 16),(R u16 Z1623 16)⟩,⟨(R u49 Z2499 49),Z5645,(R u49 Z2499 49),(R u49 Z2499 49)⟩,⟨Z3179,Z6533,Z3179,Z3179⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3261,Z6616,(R u65 Z24 65)⟩,⟨(R Z959 u20 20),Z4220,Z7588,(R Z959 u20 20)⟩,⟨Z1723,Z5037,Z1723,Z1723⟩,⟨(R u49 Z2524 49),Z5671,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R u84 (R u72 Z179 72) 84),Z3460,Z6844,(R u84 (R u72 Z179 72) 84)⟩,⟨Z1160,Z4450,Z7733,Z1160⟩,⟨Z1925,Z5280,Z1925,Z1925⟩,⟨(R u113 Z2719 113),Z5769,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u65 Z446 65),Z3647,(R Z7117 u88 88),(R u65 Z446 65)⟩,⟨Z1375,(R (R Z4623 u39 39) u103 103),Z1375,Z1375⟩,⟨Z2171,Z5479,Z2171,Z2171⟩,⟨Z2851,Z5964,Z2851,Z2851⟩⟩,⟨⟨(R u108 Z595 108),Z3866,Z7362,(R u108 Z595 108)⟩,⟨(R u93 (R Z1499 u77 77) 93),Z4961,(R u93 (R Z1499 u77 77) 93),(R u93 (R Z1499 u77 77) 93)⟩,⟨(R u45 Z2331 45),Z5571,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R Z3020 u60 60),Z6292,(R Z3020 u60 60),(R Z3020 u60 60)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3294,Z6687,(R u1 Z41 1)⟩,⟨(R u84 Z1023 84),Z4248,(R Z7639 u88 88),(R u84 Z1023 84)⟩,⟨(R Z1787 u39 39),Z5213,(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u113 Z2556 113),Z5698,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z266,Z3506,Z6869,Z266⟩,⟨Z1210,Z4519,Z7757,Z1210⟩,⟨Z1962,Z5299,Z1962,Z1962⟩,⟨Z2764,Z5797,Z2764,Z2764⟩⟩,⟨⟨(R u78 Z498 78),Z3713,Z7202,(R u78 Z498 78)⟩,⟨Z1410,Z4655,Z1410,Z1410⟩,⟨(R u108 Z2218 108),Z5501,(R u108 Z2218 108),(R u108 Z2218 108)⟩,⟨Z2872,Z6032,Z2872,Z2872⟩⟩,⟨⟨(R (R u78 (R Z720 u77 77) 78) u80 80),Z3899,Z7491,(R (R u78 (R Z720 u77 77) 78) u80 80)⟩,⟨(R u93 Z1535 93),Z4980,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u45 Z2383 45),(R (R Z5600 u39 39) u103 103),(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨(R u124 Z3079 124),Z6432,(R u124 Z3079 124),(R u124 Z3079 124)⟩⟩⟩,⟨⟨⟨Z88,Z3310,Z6756,Z88⟩,⟨(R u29 Z1051 29),Z4343,(R Z7662 u88 88),(R u29 Z1051 29)⟩,⟨Z1830,Z5235,Z1830,Z1830⟩,⟨(R u113 Z2604 113),Z5724,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R u78 Z291 78),Z3564,(R Z6981 u88 88),(R u78 Z291 78)⟩,⟨Z1304,Z4540,Z7785,Z1304⟩,⟨(R (R Z2052 u8 8) u39 39),Z5430,(R (R Z2052 u8 8) u39 39),(R (R Z2052 u8 8) u39 39)⟩,⟨Z2785,(R (R Z5821 u39 39) u103 103),Z2785,Z2785⟩⟩,⟨⟨Z541,Z3762,Z7257,Z541⟩,⟨(R u84 Z1444 84),Z4707,(R u84 Z1444 84),(R u84 Z1444 84)⟩,⟨(R u124 (R u108 Z2280 108) 124),Z5527,(R u124 (R u108 Z2280 108) 124),(R u124 (R u108 Z2280 108) 124)⟩,⟨(R u113 Z2928 113),Z6132,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u16 Z796 16),Z4080,Z7513,(R u16 Z796 16)⟩,⟨(R u93 Z1583 93),Z4998,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u108 Z2466 108),Z5623,(R u108 Z2466 108),(R u108 Z2466 108)⟩,⟨(R u124 (R u108 Z3097 108) 124),(R Z6492 u88 88),(R u124 (R u108 Z3097 108) 124),(R u124 (R u108 Z3097 108) 124)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3355,(R Z6821 u88 88),(R u65 Z126 65)⟩,⟨Z1119,Z4403,Z7694,Z1119⟩,⟨Z1856,Z5257,Z1856,Z1856⟩,⟨(R u124 Z2659 124),Z5743,(R u124 Z2659 124),(R u124 Z2659 124)⟩⟩,⟨⟨(R Z352 u103 103),Z3589,(R Z7056 u88 88),(R Z352 u103 103)⟩,⟨Z1347,(R (R Z4591 u39 39) u103 103),Z7834,Z1347⟩,⟨(R u109 Z2116 109),Z5457,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R Z2834 u103 103),Z5845,(R Z2834 u103 103),(R Z2834 u103 103)⟩⟩,⟨⟨Z562,Z3823,Z7315,Z562⟩,⟨(R u29 Z1470 29),(R (R Z4929 u39 39) u103 103),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u45 Z2308 45),Z5549,(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨Z2979,Z6212,Z2979,Z2979⟩⟩,⟨⟨(R Z906 u20 20),Z4115,Z7540,(R Z906 u20 20)⟩,⟨Z1628,Z5017,Z1628,Z1628⟩,⟨(R u113 Z2507 113),Z5652,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3183,Z6548,Z3183,Z3183⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3209,Z6565,(R u1 Z4 1)⟩,⟨(R u84 Z923 84),Z4195,Z7545,(R u84 Z923 84)⟩,⟨(R (R Z1657 u80 80) u88 88),Z5023,(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,⟨(R u113 Z2512 113),Z5657,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R (R Z162 u8 8) u20 20),Z3375,Z6829,(R (R Z162 u8 8) u20 20)⟩,⟨Z1140,Z4426,Z7704,Z1140⟩,⟨(R u108 Z1861 108),Z5262,(R u108 Z1861 108),(R u108 Z1861 108)⟩,⟨(R u84 Z2667 84),Z5752,(R u84 Z2667 84),(R u84 Z2667 84)⟩⟩,⟨⟨(R (R (R u72 Z400 72) u80 80) u88 88),Z3615,Z7085,(R (R (R u72 Z400 72) u80 80) u88 88)⟩,⟨Z1355,Z4599,Z7845,Z1355⟩,⟨Z2136,Z5464,Z2136,Z2136⟩,⟨(R Z2839 u103 103),Z5853,(R Z2839 u103 103),(R Z2839 u103 103)⟩⟩,⟨⟨Z567,Z3843,(R Z7335 u88 88),Z567⟩,⟨(R u29 Z1483 29),Z4935,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u109 Z2315 109),Z5557,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R u124 Z2987 124),Z6232,(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3268,Z6660,(R u65 Z29 65)⟩,⟨(R u84 Z970 84),Z4228,Z7607,(R u84 Z970 84)⟩,⟨Z1736,Z5045,Z1736,Z1736⟩,⟨(R u49 Z2529 49),(R (R Z5680 u39 39) u103 103),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R u84 (R u72 Z186 72) 84),Z3472,Z6850,(R u84 (R u72 Z186 72) 84)⟩,⟨Z1172,Z4479,Z7739,Z1172⟩,⟨Z1946,(R (R Z5286 u39 39) u103 103),Z1946,Z1946⟩,⟨Z2742,Z5782,Z2742,Z2742⟩⟩,⟨⟨Z479,Z3672,Z7139,Z479⟩,⟨Z1386,(R (R Z4632 u39 39) u103 103),Z1386,Z1386⟩,⟨(R u108 Z2178 108),(R (R Z5484 u39 39) u103 103),(R u108 Z2178 108),(R u108 Z2178 108)⟩,⟨Z2857,Z5989,Z2857,Z2857⟩⟩,⟨⟨(R u108 Z607 108),Z3876,Z7372,(R u108 Z607 108)⟩,⟨(R u29 Z1505 29),Z4968,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 Z2356 109),Z5577,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨(R u124 Z3029 124),Z6372,(R u124 Z3029 124),(R u124 Z3029 124)⟩⟩⟩,⟨⟨⟨Z61,Z3299,Z6704,Z61⟩,⟨(R u84 Z1031 84),Z4323,(R Z7644 u88 88),(R u84 Z1031 84)⟩,⟨(R Z1813 u103 103),Z5218,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u49 Z2576 49),Z5710,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R u72 Z276 72),Z3533,Z6875,(R u72 Z276 72)⟩,⟨(R (R Z1227 u8 8) u20 20),Z4526,Z7765,(R (R Z1227 u8 8) u20 20)⟩,⟨Z1971,Z5306,Z1971,Z1971⟩,⟨Z2773,Z5803,Z2773,Z2773⟩⟩,⟨⟨Z512,Z3722,Z7209,Z512⟩,⟨Z1416,Z4671,Z1416,Z1416⟩,⟨(R u108 Z2224 108),Z5511,(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨Z2887,Z6064,Z2887,Z2887⟩⟩,⟨⟨Z750,Z4062,(R Z7501 u88 88),Z750⟩,⟨(R u29 Z1556 29),Z4985,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u45 Z2398 45),Z5606,(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨(R u124 Z3085 124),(R Z6452 u88 88),(R u124 Z3085 124),(R u124 Z3085 124)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3320,Z6770,(R u1 Z99 1)⟩,⟨(R u93 Z1082 93),Z4355,(R Z7677 u88 88),(R u93 Z1082 93)⟩,⟨Z1845,Z5241,Z1845,Z1845⟩,⟨(R u113 Z2615 113),(R (R Z5730 u39 39) u103 103),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R Z321 u8 8),Z3572,Z7004,(R Z321 u8 8)⟩,⟨Z1321,Z4551,Z7793,Z1321⟩,⟨(R u72 Z2069 72),Z5437,(R u72 Z2069 72),(R u72 Z2069 72)⟩,⟨Z2794,(R (R Z5827 u39 39) u103 103),Z2794,Z2794⟩⟩,⟨⟨Z546,Z3774,Z7279,Z546⟩,⟨(R u124 Z1449 124),Z4720,(R u124 Z1449 124),(R u124 Z1449 124)⟩,⟨(R u124 (R u108 Z2287 108) 124),Z5533,(R u124 (R u108 Z2287 108) 124),(R u124 (R u108 Z2287 108) 124)⟩,⟨Z2952,Z6156,Z2952,Z2952⟩⟩,⟨⟨Z830,(R (R Z4091 u39 39) u103 103),Z7523,Z830⟩,⟨(R u93 Z1594 93),(R (R Z5004 u39 39) u103 103),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R Z2485 u80 80),(R (R Z5630 u39 39) u103 103),(R Z2485 u80 80),(R Z2485 u80 80)⟩,⟨(R u45 (R u29 Z3125 29) 45),Z6513,(R u45 (R u29 Z3125 29) 45),(R u45 (R u29 Z3125 29) 45)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3234,Z6584,(R u1 Z11 1)⟩,⟨Z927,Z4207,Z7556,Z927⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5029 u39 39) u103 103),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2516 113),Z5662,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R (R Z166 u8 8) u20 20),Z3403,Z6835,(R (R Z166 u8 8) u20 20)⟩,⟨(R Z1145 u88 88),Z4431,Z7711,(R Z1145 u88 88)⟩,⟨(R u45 Z1879 45),Z5267,(R u45 Z1879 45),(R u45 Z1879 45)⟩,⟨(R u124 (R u84 Z2674 84) 124),Z5759,(R u124 (R u84 Z2674 84) 124),(R u124 (R u84 Z2674 84) 124)⟩⟩,⟨⟨(R (R (R u72 Z405 72) u80 80) u88 88),Z3632,Z7091,(R (R (R u72 Z405 72) u80 80) u88 88)⟩,⟨Z1360,Z4606,Z1360,Z1360⟩,⟨(R Z2159 u44 44),Z5468,(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨Z2843,Z5859,Z2843,Z2843⟩⟩,⟨⟨Z573,Z3850,(R Z7342 u88 88),Z573⟩,⟨(R u93 Z1488 93),Z4954,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2320 109),(R (R Z5561 u39 39) u103 103),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z2997,Z6256,Z2997,Z2997⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3278,Z6673,(R u65 Z34 65)⟩,⟨Z980,Z4234,Z7626,Z980⟩,⟨Z1760,Z5052,Z1760,Z1760⟩,⟨(R u113 Z2549 113),(R (R Z5685 u39 39) u103 103),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3493,Z6855,(R u65 Z226 65)⟩,⟨(R Z1195 u88 88),Z4494,Z7744,(R Z1195 u88 88)⟩,⟨Z1950,(R (R Z5291 u39 39) u103 103),Z1950,Z1950⟩,⟨Z2749,(R (R Z5789 u39 39) u103 103),Z2749,Z2749⟩⟩,⟨⟨(R u78 Z486 78),Z3689,Z7162,(R u78 Z486 78)⟩,⟨Z1395,(R (R Z4642 u39 39) u103 103),Z1395,Z1395⟩,⟨Z2189,Z5489,Z2189,Z2189⟩,⟨Z2862,Z6000,Z2862,Z2862⟩⟩,⟨⟨(R u45 (R u29 Z637 29) 45),Z3880,Z7387,(R u45 (R u29 Z637 29) 45)⟩,⟨(R u93 Z1528 93),Z4972,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u109 Z2360 109),Z5583,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨(R u124 Z3033 124),(R Z6401 u88 88),(R u124 Z3033 124),(R u124 Z3033 124)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R u124 Z3303 124),(R Z6736 u88 88),(R u65 Z65 65)⟩,⟨(R (R u84 Z1038 84) u88 88),Z4328,(R Z7651 u88 88),(R (R u84 Z1038 84) u88 88)⟩,⟨Z1818,Z5226,Z1818,Z1818⟩,⟨(R u49 Z2587 49),Z5716,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R u78 (R u72 Z284 72) 78),Z3542,Z6880,(R u78 (R u72 Z284 72) 78)⟩,⟨(R u29 Z1267 29),Z4531,Z7772,(R u29 Z1267 29)⟩,⟨Z1975,Z5419,Z1975,Z1975⟩,⟨Z2777,Z5810,Z2777,Z2777⟩⟩,⟨⟨Z528,Z3738,(R Z7230 u88 88),Z528⟩,⟨(R (R Z1437 u20 20) u60 60),Z4691,(R (R Z1437 u20 20) u60 60),(R (R Z1437 u20 20) u60 60)⟩,⟨(R u108 Z2269 108),Z5517,(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨(R Z2891 u88 88),Z6088,(R Z2891 u88 88),(R Z2891 u88 88)⟩⟩,⟨⟨(R (R Z772 u77 77) u80 80),Z4068,(R Z7506 u88 88),(R (R Z772 u77 77) u80 80)⟩,⟨(R u29 Z1566 29),Z4990,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u109 Z2420 109),Z5611,(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨(R u124 (R u108 Z3090 108) 124),(R Z6472 u88 88),(R u124 (R u108 Z3090 108) 124),(R u124 (R u108 Z3090 108) 124)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3333,Z6778,(R u1 Z103 1)⟩,⟨Z1101,Z4367,(R Z7681 u88 88),Z1101⟩,⟨(R u108 Z1849 108),Z5246,(R u108 Z1849 108),(R u108 Z1849 108)⟩,⟨Z2628,Z5734,Z2628,Z2628⟩⟩,⟨⟨(R u72 Z328 72),Z3578,Z7027,(R u72 Z328 72)⟩,⟨Z1328,(R (R Z4560 u39 39) u103 103),Z7805,Z1328⟩,⟨(R u72 Z2074 72),Z5443,(R u72 Z2074 72),(R u72 Z2074 72)⟩,⟨(R Z2812 u39 39),(R (R Z5833 u39 39) u103 103),(R Z2812 u39 39),(R Z2812 u39 39)⟩⟩,⟨⟨Z554,Z3797,Z7307,Z554⟩,⟨(R u124 (R u84 Z1454 84) 124),Z4922,(R u124 (R u84 Z1454 84) 124),(R u124 (R u84 Z1454 84) 124)⟩,⟨(R u45 Z2298 45),Z5537,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨(R Z2967 u60 60),Z6180,(R Z2967 u60 60),(R Z2967 u60 60)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4096,Z7531,(R u113 (R u65 Z872 65) 113)⟩,⟨(R u16 Z1612 16),Z5008,(R u16 Z1612 16),(R u16 Z1612 16)⟩,⟨(R u49 Z2494 49),Z5638,(R u49 Z2494 49),(R u49 Z2494 49)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z6524,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3258,Z6600,(R u65 Z21 65)⟩,⟨Z954,Z4217,(R Z7573 u88 88),Z954⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5034 u39 39) u103 103),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2521 113),Z5667,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R u84 Z175 84),Z3427,Z6840,(R u84 Z175 84)⟩,⟨Z1154,(R (R Z4439 u39 39) u103 103),Z7726,Z1154⟩,⟨(R u109 Z1917 109),(R (R Z5277 u39 39) u103 103),(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R u113 Z2708 113),(R (R Z5764 u39 39) u103 103),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u65 Z434 65),Z3641,(R Z7108 u88 88),(R u65 Z434 65)⟩,⟨Z1368,Z4615,Z1368,Z1368⟩,⟨(R u108 Z2164 108),(R (R Z5473 u39 39) u103 103),(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨Z2847,Z5868,Z2847,Z2847⟩⟩,⟨⟨(R u16 Z582 16),Z3856,Z7356,(R u16 Z582 16)⟩,⟨(R u93 Z1493 93),(R (R Z4958 u39 39) u103 103),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 (R Z2328 u77 77) 109),Z5566,(R u109 (R Z2328 u77 77) 109),(R u109 (R Z2328 u77 77) 109)⟩,⟨Z3016,Z6276,Z3016,Z3016⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u124 Z3291 124),Z6683,(R u1 Z38 1)⟩,⟨(R u84 Z1017 84),Z4240,(R Z7635 u88 88),(R u84 Z1017 84)⟩,⟨Z1765,Z5209,Z1765,Z1765⟩,⟨(R u113 Z2553 113),Z5691,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R Z244 u77 77),Z3501,Z6860,(R Z244 u77 77)⟩,⟨(R Z1199 u88 88),Z4508,Z7754,(R Z1199 u88 88)⟩,⟨Z1957,Z5296,Z1957,Z1957⟩,⟨Z2757,(R (R Z5794 u39 39) u103 103),Z2757,Z2757⟩⟩,⟨⟨(R u78 Z492 78),Z3708,Z7169,(R u78 Z492 78)⟩,⟨Z1407,(R (R Z4648 u39 39) u103 103),Z1407,Z1407⟩,⟨(R Z2211 u44 44),Z5495,(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨Z2868,Z6020,Z2868,Z2868⟩⟩,⟨⟨(R u78 Z717 78),Z3884,Z7396,(R u78 Z717 78)⟩,⟨(R u93 (R u78 Z1532 78) 93),Z4977,(R u93 (R u78 Z1532 78) 93),(R u93 (R u78 Z1532 78) 93)⟩,⟨(R u109 (R u78 Z2364 78) 109),Z5594,(R u109 (R u78 Z2364 78) 109),(R u109 (R u78 Z2364 78) 109)⟩,⟨Z3043,Z6416,Z3043,Z3043⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R u124 Z3307 124),Z6753,(R u65 Z69 65)⟩,⟨Z1042,Z4336,(R Z7656 u88 88),Z1042⟩,⟨Z1824,Z5231,Z1824,Z1824⟩,⟨(R u49 Z2591 49),Z5720,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R u78 (R u72 Z288 72) 78),Z3548,Z6951,(R u78 (R u72 Z288 72) 78)⟩,⟨(R u93 Z1292 93),Z4536,Z7782,(R u93 Z1292 93)⟩,⟨Z2042,Z5426,Z2042,Z2042⟩,⟨Z2782,(R (R Z5817 u39 39) u103 103),Z2782,Z2782⟩⟩,⟨⟨Z536,Z3759,Z7249,Z536⟩,⟨(R u84 Z1441 84),Z4702,(R u84 Z1441 84),(R u84 Z1441 84)⟩,⟨(R u124 (R u108 Z2276 108) 124),Z5523,(R u124 (R u108 Z2276 108) 124),(R u124 (R u108 Z2276 108) 124)⟩,⟨(R u49 Z2908 49),Z6108,(R u49 Z2908 49),(R u49 Z2908 49)⟩⟩,⟨⟨(R u16 Z783 16),Z4076,(R Z7510 u88 88),(R u16 Z783 16)⟩,⟨(R u93 Z1580 93),(R (R Z4994 u39 39) u103 103),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨Z2435,(R (R Z5617 u39 39) u103 103),Z2435,Z2435⟩,⟨(R u124 (R u108 Z3094 108) 124),(R Z6481 u88 88),(R u124 (R u108 Z3094 108) 124),(R u124 (R u108 Z3094 108) 124)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3351,(R Z6818 u88 88),(R u65 Z117 65)⟩,⟨Z1111,(R (R Z4391 u39 39) u103 103),Z7689,Z1111⟩,⟨(R u108 Z1853 108),Z5253,(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨(R (R Z2652 u20 20) u60 60),Z5739,(R (R Z2652 u20 20) u60 60),(R (R Z2652 u20 20) u60 60)⟩⟩,⟨⟨(R u72 Z334 72),Z3583,Z7039,(R u72 Z334 72)⟩,⟨Z1333,Z4584,Z7811,Z1333⟩,⟨(R u45 Z2084 45),Z5449,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2822,Z5841,Z2822,Z2822⟩⟩,⟨⟨Z559,Z3811,Z7311,Z559⟩,⟨(R u124 Z1458 124),Z4926,(R u124 Z1458 124),(R u124 Z1458 124)⟩,⟨(R u45 Z2303 45),Z5544,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨(R u124 Z2975 124),Z6196,(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩,⟨⟨Z900,Z4107,Z7536,Z900⟩,⟨Z1624,Z5014,Z1624,Z1624⟩,⟨(R u49 Z2502 49),Z5646,(R u49 Z2502 49),(R u49 Z2502 49)⟩,⟨Z3180,Z6535,Z3180,Z3180⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3263,Z6620,(R u65 Z25 65)⟩,⟨(R Z960 u20 20),(R (R Z4223 u39 39) u103 103),Z7589,(R Z960 u20 20)⟩,⟨Z1729,Z5038,Z1729,Z1729⟩,⟨(R u49 Z2525 49),(R (R Z5672 u39 39) u103 103),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R u72 Z180 72),Z3465,Z6845,(R u72 Z180 72)⟩,⟨Z1165,Z4451,Z7735,Z1165⟩,⟨Z1936,Z5281,Z1936,Z1936⟩,⟨(R u113 Z2720 113),Z5770,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u65 Z447 65),Z3649,Z7123,(R u65 Z447 65)⟩,⟨Z1380,(R (R Z4624 u39 39) u103 103),Z1380,Z1380⟩,⟨(R u108 Z2173 108),Z5480,(R u108 Z2173 108),(R u108 Z2173 108)⟩,⟨Z2852,Z5968,Z2852,Z2852⟩⟩,⟨⟨Z599,Z3868,Z7364,Z599⟩,⟨Z1500,Z4962,Z1500,Z1500⟩,⟨(R u45 Z2332 45),Z5572,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R Z3021 u60 60),(R Z6353 u88 88),(R Z3021 u60 60),(R Z3021 u60 60)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R u124 Z3295 124),Z6688,(R u1 Z42 1)⟩,⟨(R u84 Z1024 84),Z4251,(R Z7640 u88 88),(R u84 Z1024 84)⟩,⟨(R Z1788 u39 39),(R (R Z5214 u39 39) u103 103),(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u113 Z2557 113),Z5700,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R (R Z268 u8 8) u14 14),Z3527,Z6870,(R (R Z268 u8 8) u14 14)⟩,⟨Z1216,Z4520,Z7758,Z1216⟩,⟨Z1963,Z5301,Z1963,Z1963⟩,⟨Z2769,Z5798,Z2769,Z2769⟩⟩,⟨⟨(R u78 Z502 78),Z3715,(R Z7203 u88 88),(R u78 Z502 78)⟩,⟨Z1411,Z4659,Z1411,Z1411⟩,⟨(R u108 Z2219 108),Z5502,(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨Z2874,Z6036,Z2874,Z2874⟩⟩,⟨⟨(R (R u78 (R Z721 u77 77) 78) u80 80),Z3955,Z7492,(R (R u78 (R Z721 u77 77) 78) u80 80)⟩,⟨(R u93 (R u78 Z1536 78) 93),Z4981,(R u93 (R u78 Z1536 78) 93),(R u93 (R u78 Z1536 78) 93)⟩,⟨(R u45 Z2385 45),Z5601,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨(R u124 Z3080 124),Z6436,(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3314,Z6758,(R u1 Z89 1)⟩,⟨(R u29 Z1057 29),Z4346,(R Z7663 u88 88),(R u29 Z1057 29)⟩,⟨Z1831,Z5236,Z1831,Z1831⟩,⟨(R u113 Z2605 113),(R (R Z5725 u39 39) u103 103),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u78 Z293 78),Z3566,Z6983,(R u78 Z293 78)⟩,⟨Z1307,Z4546,Z7786,Z1307⟩,⟨(R (R Z2053 u8 8) u39 39),Z5432,(R (R Z2053 u8 8) u39 39),(R (R Z2053 u8 8) u39 39)⟩,⟨Z2786,(R (R Z5822 u39 39) u103 103),Z2786,Z2786⟩⟩,⟨⟨Z542,Z3763,Z7259,Z542⟩,⟨Z1445,Z4714,Z1445,Z1445⟩,⟨(R u124 (R u108 Z2282 108) 124),Z5528,(R u124 (R u108 Z2282 108) 124),(R u124 (R u108 Z2282 108) 124)⟩,⟨(R u113 Z2933 113),Z6136,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u16 (R (R Z798 u8 8) u14 14) 16),Z4086,Z7514,(R u16 (R (R Z798 u8 8) u14 14) 16)⟩,⟨(R u93 Z1590 93),Z5000,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u108 Z2467 108),Z5624,(R u108 Z2467 108),(R u108 Z2467 108)⟩,⟨(R u124 (R u108 Z3098 108) 124),Z6496,(R u124 (R u108 Z3098 108) 124),(R u124 (R u108 Z3098 108) 124)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3357,(R Z6823 u88 88),(R u65 Z127 65)⟩,⟨Z1120,Z4406,Z7696,Z1120⟩,⟨Z1857,Z5258,Z1857,Z1857⟩,⟨Z2660,Z5745,Z2660,Z2660⟩⟩,⟨⟨(R u72 Z380 72),Z3591,Z7064,(R u72 Z380 72)⟩,⟨Z1348,(R (R Z4592 u39 39) u103 103),Z7835,Z1348⟩,⟨(R u109 Z2121 109),Z5458,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2835,Z5846,Z2835,Z2835⟩⟩,⟨⟨Z563,Z3826,Z7319,Z563⟩,⟨(R u29 Z1473 29),Z4930,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u45 Z2310 45),(R (R Z5551 u39 39) u103 103),(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨(R u124 Z2983 124),Z6216,(R u124 Z2983 124),(R u124 Z2983 124)⟩⟩,⟨⟨(R Z907 u20 20),Z4116,Z7541,(R Z907 u20 20)⟩,⟨(R (R Z1653 u80 80) u88 88),Z5019,(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨(R u113 Z2508 113),Z5653,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3205,Z6552,Z3205,Z3205⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3211,Z6568,(R u1 Z5 1)⟩,⟨(R u84 Z924 84),Z4196,Z7552,(R u84 Z924 84)⟩,⟨(R (R Z1658 u80 80) u88 88),Z5025,(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,⟨(R u113 Z2513 113),Z5658,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R Z163 u8 8),Z3382,Z6830,(R Z163 u8 8)⟩,⟨(R Z1142 u88 88),Z4427,Z7706,(R Z1142 u88 88)⟩,⟨(R u108 Z1862 108),Z5263,(R u108 Z1862 108),(R u108 Z1862 108)⟩,⟨(R u124 (R u84 Z2669 84) 124),(R (R Z5753 u39 39) u103 103),(R u124 (R u84 Z2669 84) 124),(R u124 (R u84 Z2669 84) 124)⟩⟩,⟨⟨(R (R u72 Z401 72) u80 80),Z3617,Z7086,(R (R u72 Z401 72) u80 80)⟩,⟨Z1356,Z4602,Z7846,Z1356⟩,⟨Z2156,(R (R Z5465 u39 39) u103 103),Z2156,Z2156⟩,⟨Z2840,Z5855,Z2840,Z2840⟩⟩,⟨⟨Z568,Z3847,(R Z7337 u88 88),Z568⟩,⟨(R u93 Z1484 93),Z4936,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2316 109),Z5558,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z2989,Z6244,Z2989,Z2989⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3272,Z6664,(R u65 Z30 65)⟩,⟨(R u84 Z971 84),Z4230,Z7618,(R u84 Z971 84)⟩,⟨Z1749,Z5046,Z1749,Z1749⟩,⟨(R u49 Z2530 49),(R (R Z5681 u39 39) u103 103),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R u84 Z187 84),Z3488,Z6851,(R u84 Z187 84)⟩,⟨Z1190,(R (R Z4483 u39 39) u103 103),Z7740,Z1190⟩,⟨Z1947,(R (R Z5287 u39 39) u103 103),Z1947,Z1947⟩,⟨Z2743,Z5784,Z2743,Z2743⟩⟩,⟨⟨(R Z482 u14 14),Z3674,Z7140,(R Z482 u14 14)⟩,⟨Z1390,(R (R Z4635 u39 39) u103 103),Z1390,Z1390⟩,⟨Z2180,(R (R Z5486 u39 39) u103 103),Z2180,Z2180⟩,⟨Z2858,Z5992,Z2858,Z2858⟩⟩,⟨⟨(R u108 Z611 108),Z3877,Z7373,(R u108 Z611 108)⟩,⟨(R u29 Z1507 29),Z4969,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u109 Z2357 109),Z5579,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨(R u124 Z3030 124),Z6380,(R u124 Z3030 124),(R u124 Z3030 124)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3300,Z6708,(R u65 Z62 65)⟩,⟨(R u84 Z1035 84),Z4325,(R Z7646 u88 88),(R u84 Z1035 84)⟩,⟨(R Z1814 u103 103),Z5220,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u49 Z2577 49),Z5711,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨(R u72 Z277 72),Z3536,Z6876,(R u72 Z277 72)⟩,⟨Z1254,Z4527,Z7767,Z1254⟩,⟨Z1972,Z5308,Z1972,Z1972⟩,⟨Z2774,Z5805,Z2774,Z2774⟩⟩,⟨⟨Z518,Z3733,Z7210,Z518⟩,⟨Z1419,Z4675,Z1419,Z1419⟩,⟨(R u108 Z2225 108),Z5512,(R u108 Z2225 108),(R u108 Z2225 108)⟩,⟨(R Z2888 u88 88),Z6068,(R Z2888 u88 88),(R Z2888 u88 88)⟩⟩,⟨⟨Z767,Z4063,(R Z7502 u88 88),Z767⟩,⟨(R u29 Z1557 29),Z4986,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u109 Z2409 109),Z5607,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨(R u124 (R u108 Z3086 108) 124),(R Z6456 u88 88),(R u124 (R u108 Z3086 108) 124),(R u124 (R u108 Z3086 108) 124)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3324,Z6771,(R u1 Z100 1)⟩,⟨(R u93 Z1083 93),Z4356,(R Z7678 u88 88),(R u93 Z1083 93)⟩,⟨(R u108 Z1846 108),Z5242,(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨(R u113 Z2616 113),(R (R Z5731 u39 39) u103 103),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R (R Z322 u8 8) u39 39),Z3574,Z7011,(R (R Z322 u8 8) u39 39)⟩,⟨Z1322,Z4552,Z7795,Z1322⟩,⟨Z2070,Z5438,Z2070,Z2070⟩,⟨Z2796,(R (R Z5828 u39 39) u103 103),Z2796,Z2796⟩⟩,⟨⟨Z547,Z3793,Z7285,Z547⟩,⟨(R u84 Z1450 84),Z4730,(R u84 Z1450 84),(R u84 Z1450 84)⟩,⟨(R u124 (R u108 Z2288 108) 124),(R (R Z5534 u39 39) u103 103),(R u124 (R u108 Z2288 108) 124),(R u124 (R u108 Z2288 108) 124)⟩,⟨Z2953,Z6164,Z2953,Z2953⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z4092 u39 39) u103 103),Z7525,(R u49 (R u1 Z840 1) 49)⟩,⟨(R u93 Z1595 93),Z5005,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u49 Z2490 49),(R (R Z5631 u39 39) u103 103),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨(R u109 (R u93 Z3141 93) 109),Z6515,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3235,Z6588,(R u1 Z18 1)⟩,⟨Z934,Z4210,Z7557,Z934⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5030 u39 39) u103 103),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2517 113),(R (R Z5664 u39 39) u103 103),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R (R Z167 u8 8) u20 20),Z3413,Z6837,(R (R Z167 u8 8) u20 20)⟩,⟨Z1146,Z4434,Z7718,Z1146⟩,⟨(R u45 Z1880 45),Z5268,(R u45 Z1880 45),(R u45 Z1880 45)⟩,⟨Z2681,Z5760,Z2681,Z2681⟩⟩,⟨⟨Z406,Z3633,Z7092,Z406⟩,⟨Z1362,Z4607,Z1362,Z1362⟩,⟨(R Z2160 u44 44),Z5469,(R Z2160 u44 44),(R Z2160 u44 44)⟩,⟨Z2844,Z5862,Z2844,Z2844⟩⟩,⟨⟨(R u16 Z576 16),Z3852,Z7352,(R u16 Z576 16)⟩,⟨(R u93 Z1489 93),Z4955,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2322 109),(R (R Z5562 u39 39) u103 103),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z2999,Z6260,Z2999,Z2999⟩⟩⟩,⟨⟨⟨Z35,Z3279,Z6676,Z35⟩,⟨Z981,Z4235,Z7629,Z981⟩,⟨Z1761,Z5053,Z1761,Z1761⟩,⟨(R u113 Z2550 113),(R (R Z5686 u39 39) u103 103),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3495,Z6857,(R u65 Z227 65)⟩,⟨(R Z1196 u88 88),Z4495,Z7745,(R Z1196 u88 88)⟩,⟨Z1951,Z5292,Z1951,Z1951⟩,⟨Z2750,(R (R Z5790 u39 39) u103 103),Z2750,Z2750⟩⟩,⟨⟨Z488,Z3691,Z7163,Z488⟩,⟨Z1402,(R (R Z4643 u39 39) u103 103),Z1402,Z1402⟩,⟨Z2203,Z5490,Z2203,Z2203⟩,⟨Z2864,Z6008,Z2864,Z2864⟩⟩,⟨⟨(R u45 (R u29 Z638 29) 45),Z3881,Z7390,(R u45 (R u29 Z638 29) 45)⟩,⟨(R u93 (R u78 Z1529 78) 93),Z4973,(R u93 (R u78 Z1529 78) 93),(R u93 (R u78 Z1529 78) 93)⟩,⟨(R u109 Z2361 109),Z5586,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨(R u124 Z3034 124),(R Z6404 u88 88),(R u124 Z3034 124),(R u124 Z3034 124)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3304,Z6738,(R u65 Z66 65)⟩,⟨(R u84 Z1039 84),Z4332,(R Z7652 u88 88),(R u84 Z1039 84)⟩,⟨Z1819,(R (R Z5227 u39 39) u103 103),Z1819,Z1819⟩,⟨(R u49 Z2588 49),(R (R Z5717 u39 39) u103 103),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u72 Z285 72),Z3545,Z6882,(R u72 Z285 72)⟩,⟨(R u93 Z1281 93),Z4532,Z7773,(R u93 Z1281 93)⟩,⟨Z1976,Z5422,Z1976,Z1976⟩,⟨Z2778,Z5812,Z2778,Z2778⟩⟩,⟨⟨Z531,Z3739,(R Z7233 u88 88),Z531⟩,⟨(R (R Z1438 u20 20) u60 60),Z4692,(R (R Z1438 u20 20) u60 60),(R (R Z1438 u20 20) u60 60)⟩,⟨(R u124 (R u108 Z2271 108) 124),Z5520,(R u124 (R u108 Z2271 108) 124),(R u124 (R u108 Z2271 108) 124)⟩,⟨(R Z2892 u88 88),Z6092,(R Z2892 u88 88),(R Z2892 u88 88)⟩⟩,⟨⟨(R (R Z773 u77 77) u80 80),Z4070,(R Z7507 u88 88),(R (R Z773 u77 77) u80 80)⟩,⟨(R u29 Z1567 29),Z4991,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u109 Z2421 109),Z5612,(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨(R u124 Z3091 124),(R Z6473 u88 88),(R u124 Z3091 124),(R u124 Z3091 124)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3334,(R Z6794 u88 88),(R u1 Z104 1)⟩,⟨Z1102,Z4378,(R Z7684 u88 88),Z1102⟩,⟨Z1850,Z5247,Z1850,Z1850⟩,⟨(R Z2649 u60 60),Z5736,(R Z2649 u60 60),(R Z2649 u60 60)⟩⟩,⟨⟨(R u72 Z329 72),Z3579,Z7029,(R u72 Z329 72)⟩,⟨Z1329,Z4570,Z7806,Z1329⟩,⟨(R u72 Z2075 72),Z5444,(R u72 Z2075 72),(R u72 Z2075 72)⟩,⟨Z2815,(R (R Z5834 u39 39) u103 103),Z2815,Z2815⟩⟩,⟨⟨Z555,Z3799,(R Z7308 u88 88),Z555⟩,⟨(R u124 Z1455 124),Z4923,(R u124 Z1455 124),(R u124 Z1455 124)⟩,⟨(R u45 Z2299 45),Z5541,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R Z2968 u60 60),Z6184,(R Z2968 u60 60),(R Z2968 u60 60)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4100,Z7533,(R u113 (R u65 Z875 65) 113)⟩,⟨(R u16 Z1616 16),Z5010,(R u16 Z1616 16),(R u16 Z1616 16)⟩,⟨(R u49 Z2495 49),Z5639,(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3158,Z6528,Z3158,Z3158⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3259,Z6608,(R u65 Z22 65)⟩,⟨(R Z957 u20 20),Z4218,(R Z7577 u88 88),(R Z957 u20 20)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5035 u39 39) u103 103),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2522,Z5668,Z2522,Z2522⟩⟩,⟨⟨Z176,Z3428,Z6842,Z176⟩,⟨Z1155,Z4442,Z7727,Z1155⟩,⟨(R Z1920 u103 103),Z5278,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R u113 Z2713 113),(R (R Z5766 u39 39) u103 103),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u65 Z440 65),Z3642,(R Z7109 u88 88),(R u65 Z440 65)⟩,⟨Z1369,Z4616,Z1369,Z1369⟩,⟨(R u108 Z2165 108),Z5475,(R u108 Z2165 108),(R u108 Z2165 108)⟩,⟨Z2849,Z5871,Z2849,Z2849⟩⟩,⟨⟨Z593,Z3857,Z7357,Z593⟩,⟨(R u93 Z1495 93),Z4959,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨Z2329,Z5567,Z2329,Z2329⟩,⟨Z3018,Z6280,Z3018,Z3018⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3292,Z6684,(R u1 Z39 1)⟩,⟨(R u84 Z1018 84),Z4246,(R Z7637 u88 88),(R u84 Z1018 84)⟩,⟨Z1774,Z5210,Z1774,Z1774⟩,⟨(R u113 Z2554 113),Z5693,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z247,Z3503,Z6861,Z247⟩,⟨Z1203,Z4512,Z7755,Z1203⟩,⟨Z1960,Z5297,Z1960,Z1960⟩,⟨Z2762,(R (R Z5795 u39 39) u103 103),Z2762,Z2762⟩⟩,⟨⟨(R u78 Z496 78),Z3710,Z7177,(R u78 Z496 78)⟩,⟨Z1408,Z4651,Z1408,Z1408⟩,⟨(R Z2212 u44 44),Z5497,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z2869,Z6024,Z2869,Z2869⟩⟩,⟨⟨(R (R u78 (R Z718 u77 77) 78) u80 80),Z3885,(R Z7489 u88 88),(R (R u78 (R Z718 u77 77) 78) u80 80)⟩,⟨(R u93 Z1533 93),Z4978,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u109 (R u78 Z2365 78) 109),Z5597,(R u109 (R u78 Z2365 78) 109),(R u109 (R u78 Z2365 78) 109)⟩,⟨Z3044,Z6420,Z3044,Z3044⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R u124 Z3308 124),Z6754,(R u65 Z70 65)⟩,⟨(R u29 Z1044 29),(R (R Z4339 u39 39) u103 103),(R Z7659 u88 88),(R u29 Z1044 29)⟩,⟨Z1825,Z5233,Z1825,Z1825⟩,⟨(R u113 Z2602 113),Z5721,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u72 Z289 72),Z3550,(R Z6971 u88 88),(R u72 Z289 72)⟩,⟨(R u93 Z1293 93),Z4538,Z7783,(R u93 Z1293 93)⟩,⟨Z2044,Z5427,Z2044,Z2044⟩,⟨Z2783,(R (R Z5818 u39 39) u103 103),Z2783,Z2783⟩⟩,⟨⟨Z537,Z3760,Z7251,Z537⟩,⟨Z1442,Z4703,Z1442,Z1442⟩,⟨(R u108 Z2277 108),(R (R Z5524 u39 39) u103 103),(R u108 Z2277 108),(R u108 Z2277 108)⟩,⟨(R u113 Z2921 113),Z6120,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u16 Z784 16),Z4078,(R Z7511 u88 88),(R u16 Z784 16)⟩,⟨(R u93 Z1581 93),Z4996,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u16 Z2455 16),Z5620,(R u16 Z2455 16),(R u16 Z2455 16)⟩,⟨(R u124 (R u108 Z3095 108) 124),(R Z6484 u88 88),(R u124 (R u108 Z3095 108) 124),(R u124 (R u108 Z3095 108) 124)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3352,(R Z6819 u88 88),(R u65 Z118 65)⟩,⟨Z1114,(R (R Z4392 u39 39) u103 103),Z7691,Z1114⟩,⟨Z1854,Z5254,Z1854,Z1854⟩,⟨(R (R Z2653 u20 20) u60 60),Z5741,(R (R Z2653 u20 20) u60 60),(R (R Z2653 u20 20) u60 60)⟩⟩,⟨⟨Z340,Z3585,Z7054,Z340⟩,⟨Z1341,Z4587,Z7814,Z1341⟩,⟨(R u109 Z2110 109),Z5455,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2828,Z5842,Z2828,Z2828⟩⟩,⟨⟨Z560,Z3813,Z7312,Z560⟩,⟨(R u124 (R u84 Z1459 84) 124),Z4927,(R u124 (R u84 Z1459 84) 124),(R u124 (R u84 Z1459 84) 124)⟩,⟨(R u45 Z2305 45),Z5546,(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨(R u124 Z2976 124),Z6200,(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨(R Z904 u20 20),Z4108,Z7537,(R Z904 u20 20)⟩,⟨(R u16 Z1625 16),Z5015,(R u16 Z1625 16),(R u16 Z1625 16)⟩,⟨(R u49 Z2505 49),Z5648,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3181,Z6536,Z3181,Z3181⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3264,Z6624,(R u65 Z26 65)⟩,⟨(R u84 Z967 84),(R (R Z4224 u39 39) u103 103),Z7592,(R u84 Z967 84)⟩,⟨Z1730,Z5041,Z1730,Z1730⟩,⟨(R u49 Z2526 49),Z5675,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R u84 Z181 84),Z3469,Z6846,(R u84 Z181 84)⟩,⟨Z1167,Z4454,Z7736,Z1167⟩,⟨Z1937,Z5283,Z1937,Z1937⟩,⟨Z2731,Z5773,Z2731,Z2731⟩⟩,⟨⟨(R Z455 u77 77),Z3651,Z7128,(R Z455 u77 77)⟩,⟨Z1381,(R (R Z4627 u39 39) u103 103),Z1381,Z1381⟩,⟨(R u108 Z2175 108),(R (R Z5481 u39 39) u103 103),(R u108 Z2175 108),(R u108 Z2175 108)⟩,⟨Z2853,Z5980,Z2853,Z2853⟩⟩,⟨⟨(R u108 Z600 108),Z3873,Z7365,(R u108 Z600 108)⟩,⟨(R u29 Z1501 29),Z4964,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u45 Z2334 45),Z5573,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨(R Z3023 u60 60),(R Z6356 u88 88),(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u124 Z3296 124),Z6692,(R u1 Z43 1)⟩,⟨(R u84 Z1025 84),Z4314,(R Z7641 u88 88),(R u84 Z1025 84)⟩,⟨Z1789,Z5215,Z1789,Z1789⟩,⟨(R u113 Z2558 113),Z5701,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R (R Z269 u8 8) u14 14),Z3528,Z6872,(R (R Z269 u8 8) u14 14)⟩,⟨(R (R Z1222 u8 8) u20 20),(R (R Z4522 u39 39) u103 103),Z7759,(R (R Z1222 u8 8) u20 20)⟩,⟨Z1966,Z5302,Z1966,Z1966⟩,⟨Z2770,Z5800,Z2770,Z2770⟩⟩,⟨⟨(R u78 Z503 78),Z3716,Z7205,(R u78 Z503 78)⟩,⟨Z1412,Z4660,Z1412,Z1412⟩,⟨(R u108 Z2220 108),Z5505,(R u108 Z2220 108),(R u108 Z2220 108)⟩,⟨Z2878,Z6040,Z2878,Z2878⟩⟩,⟨⟨(R u78 (R Z722 u77 77) 78),Z4054,Z7493,(R u78 (R Z722 u77 77) 78)⟩,⟨Z1553,Z4982,Z1553,Z1553⟩,⟨(R u45 Z2386 45),Z5602,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨(R u124 (R u108 Z3081 108) 124),Z6440,(R u124 (R u108 Z3081 108) 124),(R u124 (R u108 Z3081 108) 124)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3317,Z6759,(R u1 Z90 1)⟩,⟨(R u93 Z1070 93),Z4350,(R Z7666 u88 88),(R u93 Z1070 93)⟩,⟨Z1834,Z5238,Z1834,Z1834⟩,⟨(R u113 Z2612 113),(R (R Z5726 u39 39) u103 103),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z300,Z3568,Z6987,Z300⟩,⟨Z1309,Z4547,Z7787,Z1309⟩,⟨(R (R Z2054 u8 8) u39 39),Z5433,(R (R Z2054 u8 8) u39 39),(R (R Z2054 u8 8) u39 39)⟩,⟨Z2787,(R (R Z5823 u39 39) u103 103),Z2787,Z2787⟩⟩,⟨⟨Z543,Z3764,Z7260,Z543⟩,⟨(R u124 Z1446 124),Z4716,(R u124 Z1446 124),(R u124 Z1446 124)⟩,⟨(R u108 Z2283 108),Z5530,(R u108 Z2283 108),(R u108 Z2283 108)⟩,⟨(R u113 Z2934 113),Z6140,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u16 (R (R Z799 u8 8) u14 14) 16),Z4087,Z7516,(R u16 (R (R Z799 u8 8) u14 14) 16)⟩,⟨(R u93 Z1591 93),Z5001,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u108 Z2472 108),(R (R Z5626 u39 39) u103 103),(R u108 Z2472 108),(R u108 Z2472 108)⟩,⟨(R u124 Z3100 124),Z6500,(R u124 Z3100 124),(R u124 Z3100 124)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3359,(R Z6824 u88 88),(R u65 Z128 65)⟩,⟨Z1128,Z4419,Z7697,Z1128⟩,⟨(R u108 Z1858 108),Z5259,(R u108 Z1858 108),(R u108 Z1858 108)⟩,⟨(R u84 Z2661 84),Z5746,(R u84 Z2661 84),(R u84 Z2661 84)⟩⟩,⟨⟨(R u72 Z383 72),Z3596,Z7082,(R u72 Z383 72)⟩,⟨Z1349,Z4594,Z7836,Z1349⟩,⟨(R u109 Z2122 109),Z5459,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R Z2836 u103 103),Z5848,(R Z2836 u103 103),(R Z2836 u103 103)⟩⟩,⟨⟨Z564,Z3827,(R Z7320 u88 88),Z564⟩,⟨(R u29 Z1474 29),Z4931,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u45 Z2312 45),Z5552,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R u124 Z2984 124),Z6220,(R u124 Z2984 124),(R u124 Z2984 124)⟩⟩,⟨⟨(R u84 Z920 84),Z4119,Z7542,(R u84 Z920 84)⟩,⟨(R Z1654 u88 88),Z5020,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u113 Z2509 113),Z5654,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3206,Z6556,Z3206,Z3206⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3216,Z6572,(R u1 Z6 1)⟩,⟨(R u84 Z925 84),Z4202,Z7554,(R u84 Z925 84)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5027,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2514 113),Z5659,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨(R (R Z164 u8 8) u20 20),Z3385,Z6831,(R (R Z164 u8 8) u20 20)⟩,⟨(R Z1143 u88 88),Z4428,Z7707,(R Z1143 u88 88)⟩,⟨(R u108 Z1864 108),Z5264,(R u108 Z1864 108),(R u108 Z1864 108)⟩,⟨(R u124 Z2671 124),Z5756,(R u124 Z2671 124),(R u124 Z2671 124)⟩⟩,⟨⟨(R (R (R u72 Z403 72) u80 80) u88 88),Z3619,Z7087,(R (R (R u72 Z403 72) u80 80) u88 88)⟩,⟨Z1357,Z4603,Z7847,Z1357⟩,⟨(R Z2157 u44 44),Z5466,(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨Z2841,Z5856,Z2841,Z2841⟩⟩,⟨⟨(R u16 Z570 16),Z3848,(R Z7338 u88 88),(R u16 Z570 16)⟩,⟨(R u93 Z1485 93),Z4952,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2318 109),(R (R Z5559 u39 39) u103 103),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z2990,(R Z6248 u88 88),Z2990,Z2990⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3273,Z6668,(R u65 Z31 65)⟩,⟨(R u84 Z972 84),Z4231,Z7623,(R u84 Z972 84)⟩,⟨Z1751,Z5049,Z1751,Z1751⟩,⟨(R u49 Z2531 49),(R (R Z5682 u39 39) u103 103),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R u1 Z195 1),Z3489,Z6852,(R u1 Z195 1)⟩,⟨Z1192,(R (R Z4484 u39 39) u103 103),Z7742,Z1192⟩,⟨Z1948,(R (R Z5288 u39 39) u103 103),Z1948,Z1948⟩,⟨Z2745,Z5785,Z2745,Z2745⟩⟩,⟨⟨Z483,Z3675,Z7144,Z483⟩,⟨Z1392,(R (R Z4636 u39 39) u103 103),Z1392,Z1392⟩,⟨Z2182,(R (R Z5487 u39 39) u103 103),Z2182,Z2182⟩,⟨Z2859,Z5993,Z2859,Z2859⟩⟩,⟨⟨(R Z612 u80 80),Z3878,Z7376,(R Z612 u80 80)⟩,⟨(R u29 Z1509 29),Z4970,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u109 Z2358 109),Z5580,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨(R u124 Z3031 124),Z6392,(R u124 Z3031 124),(R u124 Z3031 124)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u124 Z3301 124),Z6712,(R u65 Z63 65)⟩,⟨(R (R u84 Z1036 84) u88 88),Z4326,(R Z7647 u88 88),(R (R u84 Z1036 84) u88 88)⟩,⟨Z1815,Z5221,Z1815,Z1815⟩,⟨(R u49 Z2578 49),Z5712,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R u78 Z281 78),Z3538,Z6877,(R u78 Z281 78)⟩,⟨(R u29 Z1255 29),Z4528,Z7770,(R u29 Z1255 29)⟩,⟨Z1973,Z5309,Z1973,Z1973⟩,⟨Z2775,Z5807,Z2775,Z2775⟩⟩,⟨⟨Z519,Z3735,(R Z7228 u88 88),Z519⟩,⟨Z1425,Z4679,Z1425,Z1425⟩,⟨Z2235,(R (R Z5513 u39 39) u103 103),Z2235,Z2235⟩,⟨(R Z2889 u88 88),Z6072,(R Z2889 u88 88),(R Z2889 u88 88)⟩⟩,⟨⟨Z768,Z4064,(R Z7503 u88 88),Z768⟩,⟨(R u29 Z1564 29),Z4987,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u109 Z2411 109),Z5608,(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨(R u124 (R u108 Z3088 108) 124),(R Z6460 u88 88),(R u124 (R u108 Z3088 108) 124),(R u124 (R u108 Z3088 108) 124)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3325,Z6773,(R u1 Z101 1)⟩,⟨Z1091,Z4362,(R Z7679 u88 88),Z1091⟩,⟨Z1847,Z5243,Z1847,Z1847⟩,⟨(R u113 Z2617 113),Z5732,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R (R Z323 u8 8) u39 39),Z3575,Z7022,(R (R Z323 u8 8) u39 39)⟩,⟨Z1323,Z4556,Z7803,Z1323⟩,⟨(R u72 Z2071 72),Z5439,(R u72 Z2071 72),(R u72 Z2071 72)⟩,⟨Z2802,(R (R Z5830 u39 39) u103 103),Z2802,Z2802⟩⟩,⟨⟨Z550,Z3794,Z7286,Z550⟩,⟨Z1451,Z4731,Z1451,Z1451⟩,⟨(R u108 Z2290 108),Z5535,(R u108 Z2290 108),(R u108 Z2290 108)⟩,⟨Z2964,Z6165,Z2964,Z2964⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4094,Z7526,(R u49 (R u1 Z846 1) 49)⟩,⟨Z1604,Z5006,Z1604,Z1604⟩,⟨(R u49 Z2492 49),Z5633,(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨(R u109 (R u93 Z3147 93) 109),Z6516,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3237,Z6592,(R u65 Z19 65)⟩,⟨Z936,Z4211,Z7559,Z936⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5031 u39 39) u103 103),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2519 113),Z5665,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R u72 Z172 72),Z3417,Z6838,(R u72 Z172 72)⟩,⟨(R Z1147 u88 88),Z4435,Z7723,(R Z1147 u88 88)⟩,⟨(R u109 Z1905 109),(R (R Z5269 u39 39) u103 103),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u49 Z2682 49),(R (R Z5762 u39 39) u103 103),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u1 Z408 1),Z3635,Z7093,(R u1 Z408 1)⟩,⟨Z1363,Z4608,Z1363,Z1363⟩,⟨Z2161,Z5471,Z2161,Z2161⟩,⟨Z2845,Z5864,Z2845,Z2845⟩⟩,⟨⟨(R u16 Z577 16),Z3854,Z7353,(R u16 Z577 16)⟩,⟨(R u93 Z1490 93),Z4956,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2323 109),(R (R Z5564 u39 39) u103 103),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3011,Z6264,Z3011,Z3011⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3280,Z6680,(R u1 Z36 1)⟩,⟨Z982,Z4237,(R Z7633 u88 88),Z982⟩,⟨Z1762,Z5056,Z1762,Z1762⟩,⟨(R u113 Z2551 113),Z5687,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3498,Z6858,(R u65 Z232 65)⟩,⟨(R Z1197 u88 88),Z4500,Z7746,(R Z1197 u88 88)⟩,⟨Z1954,Z5293,Z1954,Z1954⟩,⟨Z2754,(R (R Z5791 u39 39) u103 103),Z2754,Z2754⟩⟩,⟨⟨Z489,Z3696,Z7165,Z489⟩,⟨Z1403,(R (R Z4644 u39 39) u103 103),Z1403,Z1403⟩,⟨Z2209,Z5493,Z2209,Z2209⟩,⟨Z2866,Z6012,Z2866,Z2866⟩⟩,⟨⟨(R u78 Z714 78),Z3882,Z7391,(R u78 Z714 78)⟩,⟨(R u93 Z1530 93),Z4974,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u109 (R u78 Z2362 78) 109),Z5588,(R u109 (R u78 Z2362 78) 109),(R u109 (R u78 Z2362 78) 109)⟩,⟨(R u124 Z3035 124),Z6408,(R u124 Z3035 124),(R u124 Z3035 124)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3305,Z6742,(R u65 Z67 65)⟩,⟨(R (R u84 Z1040 84) u88 88),Z4334,(R Z7654 u88 88),(R (R u84 Z1040 84) u88 88)⟩,⟨Z1821,Z5229,Z1821,Z1821⟩,⟨(R u49 Z2589 49),Z5718,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨(R u72 Z286 72),Z3546,(R Z6947 u88 88),(R u72 Z286 72)⟩,⟨(R u93 Z1286 93),Z4534,Z7774,(R u93 Z1286 93)⟩,⟨Z2030,(R (R Z5423 u39 39) u103 103),Z2030,Z2030⟩,⟨Z2779,Z5813,Z2779,Z2779⟩⟩,⟨⟨Z532,Z3756,(R Z7237 u88 88),Z532⟩,⟨(R (R Z1439 u20 20) u60 60),Z4694,(R (R Z1439 u20 20) u60 60),(R (R Z1439 u20 20) u60 60)⟩,⟨(R u108 Z2272 108),Z5521,(R u108 Z2272 108),(R u108 Z2272 108)⟩,⟨(R u49 Z2895 49),Z6096,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R (R Z774 u77 77) u80 80),Z4072,(R Z7508 u88 88),(R (R Z774 u77 77) u80 80)⟩,⟨(R u29 Z1568 29),Z4992,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u109 Z2424 109),Z5613,(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨(R u124 (R u108 Z3092 108) 124),(R Z6476 u88 88),(R u124 (R u108 Z3092 108) 124),(R u124 (R u108 Z3092 108) 124)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3335,Z6798,(R u65 Z115 65)⟩,⟨Z1107,Z4384,(R Z7686 u88 88),Z1107⟩,⟨Z1851,Z5248,Z1851,Z1851⟩,⟨(R (R Z2650 u20 20) u60 60),Z5737,(R (R Z2650 u20 20) u60 60),(R (R Z2650 u20 20) u60 60)⟩⟩,⟨⟨(R u72 Z331 72),Z3581,Z7030,(R u72 Z331 72)⟩,⟨Z1330,Z4572,Z7808,Z1330⟩,⟨(R u72 Z2076 72),(R (R Z5446 u39 39) u103 103),(R u72 Z2076 72),(R u72 Z2076 72)⟩,⟨Z2818,(R (R Z5837 u39 39) u103 103),Z2818,Z2818⟩⟩,⟨⟨Z556,Z3800,Z7309,Z556⟩,⟨(R u84 Z1456 84),Z4924,(R u84 Z1456 84),(R u84 Z1456 84)⟩,⟨(R u45 Z2301 45),Z5542,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R Z2970 u60 60),(R Z6188 u88 88),(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4102,Z7534,(R u113 (R u65 Z876 65) 113)⟩,⟨(R u16 Z1618 16),Z5011,(R u16 Z1618 16),(R u16 Z1618 16)⟩,⟨(R u49 Z2497 49),Z5643,(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨Z3169,Z6532,Z3169,Z3169⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3260,Z6612,(R u65 Z23 65)⟩,⟨(R Z958 u20 20),Z4219,Z7583,(R Z958 u20 20)⟩,⟨Z1712,Z5036,Z1712,Z1712⟩,⟨(R u49 Z2523 49),Z5670,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R u72 Z178 72),Z3430,Z6843,(R u72 Z178 72)⟩,⟨Z1158,Z4447,Z7729,Z1158⟩,⟨Z1924,Z5279,Z1924,Z1924⟩,⟨(R u113 Z2714 113),(R (R Z5767 u39 39) u103 103),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u65 Z441 65),Z3645,(R Z7112 u88 88),(R u65 Z441 65)⟩,⟨Z1370,Z4619,Z1370,Z1370⟩,⟨(R u108 Z2166 108),Z5476,(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨Z2850,Z5960,Z2850,Z2850⟩⟩,⟨⟨Z594,Z3861,Z7361,Z594⟩,⟨(R u93 Z1497 93),Z4960,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u45 Z2330 45),Z5568,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3019,Z6288,Z3019,Z3019⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3293,Z6685,(R u1 Z40 1)⟩,⟨(R u84 Z1019 84),Z4247,(R Z7638 u88 88),(R u84 Z1019 84)⟩,⟨(R Z1786 u39 39),Z5211,(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨(R u113 Z2555 113),Z5694,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z257,Z3505,Z6862,Z257⟩,⟨Z1205,Z4516,Z7756,Z1205⟩,⟨Z1961,Z5298,Z1961,Z1961⟩,⟨Z2763,Z5796,Z2763,Z2763⟩⟩,⟨⟨(R u78 Z497 78),Z3712,Z7183,(R u78 Z497 78)⟩,⟨Z1409,Z4654,Z1409,Z1409⟩,⟨(R u108 Z2217 108),Z5499,(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨Z2871,Z6028,Z2871,Z2871⟩⟩,⟨⟨(R (R u78 (R Z719 u77 77) 78) u80 80),Z3886,Z7490,(R (R u78 (R Z719 u77 77) 78) u80 80)⟩,⟨(R u93 (R u78 Z1534 78) 93),Z4979,(R u93 (R u78 Z1534 78) 93),(R u93 (R u78 Z1534 78) 93)⟩,⟨Z2382,Z5599,Z2382,Z2382⟩,⟨Z3051,Z6428,Z3051,Z3051⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R u124 Z3309 124),Z6755,(R u65 Z71 65)⟩,⟨(R u29 Z1050 29),Z4342,(R Z7661 u88 88),(R u29 Z1050 29)⟩,⟨Z1828,Z5234,Z1828,Z1828⟩,⟨(R u113 Z2603 113),Z5723,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u78 Z290 78),Z3563,(R Z6976 u88 88),(R u78 Z290 78)⟩,⟨(R u93 Z1299 93),Z4539,Z7784,(R u93 Z1299 93)⟩,⟨Z2047,Z5429,Z2047,Z2047⟩,⟨Z2784,(R (R Z5819 u39 39) u103 103),Z2784,Z2784⟩⟩,⟨⟨Z539,Z3761,Z7252,Z539⟩,⟨(R u124 Z1443 124),Z4706,(R u124 Z1443 124),(R u124 Z1443 124)⟩,⟨(R u124 (R u108 Z2278 108) 124),Z5525,(R u124 (R u108 Z2278 108) 124),(R u124 (R u108 Z2278 108) 124)⟩,⟨(R u113 Z2927 113),Z6131,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u16 Z787 16),Z4079,Z7512,(R u16 Z787 16)⟩,⟨(R u93 Z1582 93),Z4997,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R Z2456 u44 44),Z5621,(R Z2456 u44 44),(R Z2456 u44 44)⟩,⟨(R u124 Z3096 124),(R Z6488 u88 88),(R u124 Z3096 124),(R u124 Z3096 124)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3353,(R Z6820 u88 88),(R u65 Z125 65)⟩,⟨Z1117,Z4402,Z7692,Z1117⟩,⟨(R u108 Z1855 108),Z5256,(R u108 Z1855 108),(R u108 Z1855 108)⟩,⟨(R (R Z2654 u20 20) u60 60),Z5742,(R (R Z2654 u20 20) u60 60),(R (R Z2654 u20 20) u60 60)⟩⟩,⟨⟨Z343,Z3586,Z7055,Z343⟩,⟨Z1343,Z4588,Z7833,Z1343⟩,⟨(R u109 Z2115 109),(R (R Z5456 u39 39) u103 103),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2831,Z5843,Z2831,Z2831⟩⟩,⟨⟨Z561,Z3818,Z7314,Z561⟩,⟨(R u29 Z1469 29),Z4928,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u45 Z2306 45),Z5547,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z2978,Z6204,Z2978,Z2978⟩⟩,⟨⟨(R Z905 u20 20),Z4114,Z7538,(R Z905 u20 20)⟩,⟨(R u16 Z1626 16),Z5016,(R u16 Z1626 16),(R u16 Z1626 16)⟩,⟨(R u113 Z2506 113),Z5649,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3182,Z6540,Z3182,Z3182⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3266,Z6628,(R u65 Z27 65)⟩,⟨(R u84 Z968 84),Z4226,Z7597,(R u84 Z968 84)⟩,⟨Z1733,Z5042,Z1733,Z1733⟩,⟨(R u49 Z2527 49),Z5676,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨(R u84 (R u72 Z184 72) 84),Z3470,Z6847,(R u84 (R u72 Z184 72) 84)⟩,⟨Z1169,Z4470,Z7737,Z1169⟩,⟨Z1943,Z5284,Z1943,Z1943⟩,⟨Z2734,Z5779,Z2734,Z2734⟩⟩,⟨⟨Z459,Z3654,Z7131,Z459⟩,⟨Z1382,(R (R Z4628 u39 39) u103 103),Z1382,Z1382⟩,⟨(R u108 Z2176 108),(R (R Z5482 u39 39) u103 103),(R u108 Z2176 108),(R u108 Z2176 108)⟩,⟨Z2855,(R Z5984 u88 88),Z2855,Z2855⟩⟩,⟨⟨(R u108 Z601 108),Z3874,Z7369,(R u108 Z601 108)⟩,⟨(R u29 Z1502 29),Z4965,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u45 Z2335 45),Z5575,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨(R u124 Z3026 124),Z6360,(R u124 Z3026 124),(R u124 Z3026 124)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u124 Z3297 124),Z6696,(R u1 Z44 1)⟩,⟨(R u84 Z1029 84),Z4318,(R Z7642 u88 88),(R u84 Z1029 84)⟩,⟨(R Z1791 u39 39),Z5216,(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨Z2574,Z5704,Z2574,Z2574⟩⟩,⟨⟨(R Z270 u8 8),Z3530,Z6873,(R Z270 u8 8)⟩,⟨(R (R Z1224 u8 8) u20 20),(R (R Z4523 u39 39) u103 103),Z7761,(R (R Z1224 u8 8) u20 20)⟩,⟨Z1967,Z5303,Z1967,Z1967⟩,⟨Z2771,Z5801,Z2771,Z2771⟩⟩,⟨⟨(R u78 Z504 78),Z3718,Z7206,(R u78 Z504 78)⟩,⟨Z1413,Z4667,Z1413,Z1413⟩,⟨(R u108 Z2222 108),Z5508,(R u108 Z2222 108),(R u108 Z2222 108)⟩,⟨Z2880,Z6052,Z2880,Z2880⟩⟩,⟨⟨Z724,Z4055,Z7495,Z724⟩,⟨(R u29 Z1554 29),(R (R Z4983 u39 39) u103 103),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u45 Z2394 45),Z5603,(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨(R u124 Z3083 124),Z6444,(R u124 Z3083 124),(R u124 Z3083 124)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3318,Z6768,(R u1 Z91 1)⟩,⟨(R u93 Z1076 93),Z4351,(R Z7673 u88 88),(R u93 Z1076 93)⟩,⟨Z1837,(R (R Z5239 u39 39) u103 103),Z1837,Z1837⟩,⟨(R u113 Z2613 113),(R (R Z5727 u39 39) u103 103),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z314,Z3569,Z6991,Z314⟩,⟨Z1311,Z4548,Z7789,Z1311⟩,⟨(R (R Z2055 u8 8) u39 39),Z5434,(R (R Z2055 u8 8) u39 39),(R (R Z2055 u8 8) u39 39)⟩,⟨Z2791,(R (R Z5824 u39 39) u103 103),Z2791,Z2791⟩⟩,⟨⟨Z544,Z3767,Z7266,Z544⟩,⟨(R u84 Z1447 84),Z4718,(R u84 Z1447 84),(R u84 Z1447 84)⟩,⟨(R u124 (R u108 Z2284 108) 124),Z5531,(R u124 (R u108 Z2284 108) 124),(R u124 (R u108 Z2284 108) 124)⟩,⟨Z2942,Z6148,Z2942,Z2942⟩⟩,⟨⟨(R u16 (R (R Z801 u8 8) u14 14) 16),Z4088,Z7517,(R u16 (R (R Z801 u8 8) u14 14) 16)⟩,⟨(R u93 Z1592 93),Z5002,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u108 Z2473 108),(R (R Z5627 u39 39) u103 103),(R u108 Z2473 108),(R u108 Z2473 108)⟩,⟨(R u45 (R u29 Z3115 29) 45),Z6504,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3372,(R Z6825 u88 88),(R u65 Z129 65)⟩,⟨Z1131,Z4422,Z7699,Z1131⟩,⟨(R u108 Z1859 108),(R (R Z5260 u39 39) u103 103),(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨(R u124 (R u84 Z2663 84) 124),Z5748,(R u124 (R u84 Z2663 84) 124),(R u124 (R u84 Z2663 84) 124)⟩⟩,⟨⟨(R u72 Z386 72),Z3613,(R Z7083 u88 88),(R u72 Z386 72)⟩,⟨Z1353,Z4595,Z7839,Z1353⟩,⟨(R u109 Z2128 109),Z5460,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R Z2837 u103 103),Z5849,(R Z2837 u103 103),(R Z2837 u103 103)⟩⟩,⟨⟨Z565,Z3829,Z7328,Z565⟩,⟨(R u29 Z1475 29),Z4932,(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u109 Z2313 109),Z5554,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R u124 Z2985 124),Z6224,(R u124 Z2985 124),(R u124 Z2985 124)⟩⟩,⟨⟨(R u84 Z921 84),Z4120,Z7543,(R u84 Z921 84)⟩,⟨(R Z1655 u80 80),(R (R Z5021 u39 39) u103 103),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u113 Z2510 113),(R (R Z5655 u39 39) u103 103),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3207,Z6560,Z3207,Z3207⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38850 ok38850)
