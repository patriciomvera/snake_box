import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1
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
private def s30246 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1148555359906676926) (lf 57349) (lf 57349)) (node (lf 12684992653) (lf 138552156323916) (lf 12684992653) (lf 12684992653)) (node (lf 7969930299079227113608) (lf 972891879123910736) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 1892455) (lf 7305658333195195957270) (lf 1892455) (lf 1892455))) (node (node (lf 9597722763) (lf 3424565) (lf 9597722763) (lf 9597722763)) (node (lf 9002857885867424759956) (lf 109962840309806) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 16309215443) (lf 91268592222216) (lf 16309215443) (lf 16309215443)) (node (lf 68726792233005) (lf 8707908128071660404772) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 117108525670533) (lf 3375473) (lf 117108525670533) (lf 117108525670533)) (node (lf 1466523) (lf 136353133035596) (lf 1466523) (lf 1466523)) (node (lf 48934106603593) (lf 129751768203276) (lf 48934106603593) (lf 48934106603593)) (node (lf 16443662547) (lf 8707836094666878156880) (lf 16443662547) (lf 16443662547))) (node (node (lf 15033958558) (lf 109962706092076) (lf 15033958558) (lf 15033958558)) (node (lf 125908377247941) (lf 1130534358286712852) (lf 125908377247941) (lf 125908377247941)) (node (lf 16980353237) (lf 7969930266636251168782) (lf 16980353237) (lf 16980353237)) (lf 140204310323415))) (node (node (node (lf 1409392645) (lf 3178761) (lf 1409392645) (lf 1409392645)) (node (lf 16040452267) (lf 138552827412566) (lf 16040452267) (lf 16040452267)) (node (lf 51132458639373) (lf 14496784472) (lf 51132458639373) (lf 51132458639373)) (node (lf 16040911047) (lf 8560172038198548529174) (lf 16040911047) (lf 16040911047))) (node (node (lf 95118293049477) (lf 3178821) (lf 95118293049477) (lf 95118293049477)) (node (lf 135802102669491) (lf 109963242962996) (lf 135802102669491) (lf 135802102669491)) (node (lf 134704738771155) (lf 8560226073697495678984) (lf 134704738771155) (lf 134704738771155)) (node (lf 139104127590573) (lf 118758396592166) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 100615985488019) (lf 3424633) (lf 100615985488019) (lf 100615985488019)) (node (lf 12953559221) (lf 1130485978969063432) (lf 12953559221) (lf 12953559221)) (node (lf 123709622509769) (lf 8559964868217642598414) (lf 123709622509769) (lf 123709622509769)) (node (lf 112434676557187077582258228) (lf 134154915053656) (lf 112434676557187077582258228) (lf 112434676557187077582258228))) (node (node (lf 1324114369164140550) (lf 117659421818926) (lf 1324114369164140550) (lf 1324114369164140550)) (node (lf 127007083520135) (lf 16845553686) (lf 127007083520135) (lf 127007083520135)) (node (lf 14967038111) (lf 130851414065166) (lf 14967038111) (lf 14967038111)) (lf 66528440164409))) (node (node (node (lf 1006706695) (lf 3293461) (lf 1006706695) (lf 1006706695)) (node (lf 1974445) (lf 9298113862040845713436) (lf 1974445) (lf 1974445)) (node (lf 121509793800333) (lf 15972917358) (lf 121509793800333) (lf 121509793800333)) (node (lf 13282196226605860028488) (lf 118757322850326) (lf 13282196226605860028488) (lf 13282196226605860028488))) (node (node (lf 95667109314694) (lf 3391829) (lf 95667109314694) (lf 95667109314694)) (node (lf 9076653869361651826838) (lf 9150503894947532996662) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1761367) (lf 5460875833932270125068) (lf 1761367) (lf 1761367)) (node (lf 13503521126143666995246) (lf 135252279214136) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 1286299) (lf 86871887822876) (lf 1286299) (lf 1286299)) (node (lf 4228309023) (lf 10402988040) (lf 4228309023) (lf 4228309023)) (node (lf 1007711) (lf 6789149494732342476814) (lf 1007711) (lf 1007711)) (lf 139104664461493)) (node (node (lf 15637733513) (lf 109963377180726) (lf 15637733513) (lf 15637733513)) (node (lf 48933166964745) (lf 1130534359494672422) (lf 48933166964745) (lf 48933166964745)) (node (lf 942181) (lf 90169885884436) (lf 942181) (lf 942181)) (lf 136904835801273))) (node (node (node (lf 13355835527) (lf 3227941) (lf 13355835527) (lf 13355835527)) (node (lf 64325255864341) (lf 105564659515436) (lf 64325255864341) (lf 64325255864341)) (node (lf 7584096337) (lf 9002650693891923230728) (lf 7584096337) (lf 7584096337)) (node (lf 1925227) (lf 9076626836764408348708) (lf 1925227) (lf 1925227))) (node (node (lf 12013723795) (lf 3539297) (lf 12013723795) (lf 12013723795)) (node (lf 16711622837) (lf 139650862661696) (lf 16711622837) (lf 16711622837)) (node (lf 135804250415255) (lf 7674674273965792755724) (lf 135804250415255) (lf 135804250415255)) (node (lf 62129722695761) (lf 129755526299716) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 34636696838159) (lf 94568603549726) (lf 34636696838159) (lf 34636696838159)) (node (lf 1441187619047702584) (lf 891797947900542990) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1810525) (lf 9076626824669780443150) (lf 1810525) (lf 1810525)) (lf 69826975260727)) (node (node (lf 11745452171) (lf 138551351017536) (lf 11745452171) (lf 11745452171)) (node (lf 119311039013063) (lf 1130517868833275972) (lf 119311039013063) (lf 119311039013063)) (node (lf 7315693637) (lf 8707908119275567382548) (lf 7315693637) (lf 7315693637)) (lf 14020088513050675216444)))) (node (node (node (node (lf 1106053) (lf 3195139) (lf 1106053) (lf 1106053)) (node (lf 130304812884133) (lf 1835104) (lf 130304812884133) (lf 130304812884133)) (node (lf 8560262142083443753096) (lf 1130537660848177232) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 7047274535) (lf 8707610882799672016918) (lf 7047274535) (lf 7047274535))) (node (node (lf 13624270987) (lf 3277113) (lf 13624270987) (lf 13624270987)) (node (lf 1499191) (lf 136351119769646) (lf 1499191) (lf 1499191)) (node (lf 1744981) (lf 7305793433487435923464) (lf 1744981) (lf 1744981)) (node (lf 132507057873101) (lf 127554355527716) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 954848892909928580) (lf 3506545) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 9224227824150015983770) (lf 9150666036628746534988) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 66526426882121) (lf 7305577264003856629774) (lf 66526426882121) (lf 66526426882121)) (node (lf 16309182643) (lf 9076843033735778336848) (lf 16309182643) (lf 16309182643))) (node (node (lf 1315106069726666756) (lf 117659287601196) (lf 1315106069726666756) (lf 1315106069726666756)) (node (lf 954875284611965060) (lf 747682760361295894) (lf 954875284611965060) (lf 954875284611965060)) (node (lf 16980353181) (lf 9002947934765865107470) (lf 16980353181) (lf 16980353181)) (lf 9372063017957968363734))) (node (node (node (lf 4630683653) (lf 3326217) (lf 4630683653) (lf 4630683653)) (node (lf 12819226767) (lf 138555109113976) (lf 12819226767) (lf 12819226767)) (node (lf 100344827939109294114897932) (lf 1130534363923857512) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 15503777959) (lf 8560181045397803286550) (lf 15503777959) (lf 15503777959))) (node (node (lf 918820095354028164) (lf 3342661) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 135802102669479) (lf 136351522422836) (lf 135802102669479) (lf 135802102669479)) (node (lf 134704738771141) (lf 8560262102494514708488) (lf 134704738771141) (lf 134704738771141)) (node (lf 9298240007368016167084) (lf 134151559610406) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 118209782210711) (lf 3375485) (lf 118209782210711) (lf 118209782210711)) (node (lf 12685058205) (lf 1130512367248523272) (lf 12685058205) (lf 12685058205)) (node (lf 136904298930389) (lf 82472901722126) (lf 136904298930389) (lf 136904298930389)) (node (lf 136905641320661) (lf 130857453863016) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 12282290311) (lf 139649654702126) (lf 12282290311) (lf 12282290311)) (node (lf 126457260597382) (lf 1130512369127571492) (lf 126457260597382) (lf 126457260597382)) (node (lf 1585320401457348696) (lf 6124994653782087483412) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 66527500640313))) (node (node (node (lf 1543626759) (lf 3391773) (lf 1543626759) (lf 1543626759)) (node (lf 1466419) (lf 9150404802561591132190) (lf 1466419) (lf 1466419)) (node (lf 8707800064226900869260) (lf 16846323828) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 16712016103) (lf 130851950936086) (lf 16712016103) (lf 16712016103))) (node (node (lf 5435940877) (lf 3178841) (lf 5435940877) (lf 5435940877)) (node (lf 66524279136309) (lf 138550679928886) (lf 66524279136309) (lf 66524279136309)) (node (lf 65426915254295) (lf 9002650696090946486284) (lf 65426915254295) (lf 65426915254295)) (node (lf 140203907735727) (lf 108864805060676) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 1286173) (lf 100066027552796) (lf 1286173) (lf 1286173)) (node (lf 8523341855) (lf 1130494775330652172) (lf 8523341855) (lf 8523341855)) (node (lf 1810643) (lf 7969741115451901263886) (lf 1810643) (lf 1810643)) (lf 9298276040563618513076)) (node (node (lf 15637717129) (lf 131953610063926) (lf 15637717129) (lf 15637717129)) (node (lf 44535120437257) (lf 16845684774) (lf 44535120437257) (lf 44535120437257)) (node (lf 1925349) (lf 101165002326036) (lf 1925349) (lf 1925349)) (lf 9187586568371679461560))) (node (node (node (lf 7305658333200028598407) (lf 3162407) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 101716973740181) (lf 131952938975276) (lf 101716973740181) (lf 101716973740181)) (node (lf 132506252353741) (lf 81372987424776) (lf 132506252353741) (lf 132506252353741)) (node (lf 15906726059) (lf 8560172045895129923620) (lf 15906726059) (lf 15906726059))) (node (node (lf 1220629) (lf 3309923) (lf 1220629) (lf 1220629)) (node (lf 499739) (lf 131954818023496) (lf 499739) (lf 499739)) (node (lf 135804653068487) (lf 107761535320076) (lf 135804653068487) (lf 135804653068487)) (node (lf 132507192107241) (lf 7969930297422576746566) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 12819095703) (lf 112160789856286) (lf 12819095703) (lf 12819095703)) (node (lf 175926223011896) (lf 1130538755930636302) (lf 175926223011896) (lf 175926223011896)) (node (lf 6510321693) (lf 7969876223440722624526) (lf 6510321693) (lf 6510321693)) (lf 113038991888536552793096246)) (node (node (lf 59926403915789) (lf 116561655005256) (lf 59926403915789) (lf 59926403915789)) (node (lf 119310502125705) (lf 1130534361507938372) (lf 119310502125705) (lf 119310502125705)) (node (lf 6778560549) (lf 134150351650836) (lf 6778560549) (lf 6778560549)) (lf 1139548161054572732)))) (node (node (node (node (lf 1204359) (lf 3318163) (lf 1204359) (lf 1204359)) (node (lf 61026049777679) (lf 2080894) (lf 61026049777679) (lf 61026049777679)) (node (lf 15772246155) (lf 16846028880) (lf 15772246155) (lf 15772246155)) (node (lf 7986798663) (lf 91269531746326) (lf 7986798663) (lf 7986798663))) (node (node (lf 1946263557) (lf 3350935) (lf 1946263557) (lf 1946263557)) (node (lf 65424767508519) (lf 7379517383576880857140) (lf 65424767508519) (lf 65424767508519)) (node (lf 51133264076869) (lf 8707745983091911983112) (lf 51133264076869) (lf 51133264076869)) (node (lf 130307900154029) (lf 101166210285606) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 1237015) (lf 3277173) (lf 1237015) (lf 1237015)) (node (lf 4362575901) (lf 139652204838996) (lf 4362575901) (lf 4362575901)) (node (lf 66526963769417) (lf 81373390077966) (lf 66526963769417) (lf 66526963769417)) (node (lf 68727329415253) (lf 129756331606096) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 12148056197) (lf 139649520484396) (lf 12148056197) (lf 12148056197)) (node (lf 1630279) (lf 1130512368188047382) (lf 1630279) (lf 1630279)) (node (lf 6510338079) (lf 8707836058382994440206) (lf 6510338079) (lf 6510338079)) (lf 9372063017957162926262))) (node (node (node (lf 13221568645) (lf 3408145) (lf 13221568645) (lf 13221568645)) (node (lf 8781505959233624260750) (lf 100066027552796) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 130305886871749) (lf 16846225512) (lf 130305886871749) (lf 130305886871749)) (node (lf 62129454243913) (lf 108861718052886) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 1171471) (lf 3293511) (lf 1171471) (lf 1171471)) (node (lf 135801968418967) (lf 9150449851752004452406) (lf 135801968418967) (lf 135801968418967)) (node (lf 121510330671253) (lf 9076842994153359736840) (lf 121510330671253) (lf 121510330671253)) (node (lf 9298240007367613317292) (lf 8560226100085774745656) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 963870386419851410) (lf 3473789) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 16980091037) (lf 1130522262853320712) (lf 16980091037) (lf 16980091037)) (node (lf 1117015867454570708) (lf 7305649321597894688782) (lf 1117015867454570708) (lf 1117015867454570708)) (node (lf 134706483601589) (lf 135255768875116) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 127005875364007) (lf 112162266251316) (lf 127005875364007) (lf 127005875364007)) (node (lf 44535120453701) (lf 16845668388) (lf 44535120453701) (lf 44535120453701)) (node (lf 15101321433) (lf 8559964871516177481748) (lf 15101321433) (lf 15101321433)) (lf 136905775554777))) (node (node (node (lf 4764917767) (lf 3522845) (lf 4764917767) (lf 4764917767)) (node (lf 16308936883) (lf 136350046027806) (lf 16308936883) (lf 16308936883)) (node (lf 1712209) (lf 8707493781512778776584) (lf 1712209) (lf 1712209)) (node (lf 136904835899593) (lf 8560036937906308562980) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 149538950201352) (lf 3391835) (lf 149538950201352) (lf 149538950201352)) (node (lf 1405189058732695606) (lf 9298276005921082507318) (lf 1405189058732695606) (lf 1405189058732695606)) (node (lf 103367511432038939215151126) (lf 82472767504396) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 1080995317913796782) (lf 9076734940747651481668) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 85837127663780156267462668) (lf 1277980) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 12819292335) (lf 1130537656284774412) (lf 12819292335) (lf 12819292335)) (node (lf 1827027) (lf 9002758783581515202574) (lf 1827027) (lf 1827027)) (lf 9298276040562678857908)) (node (node (lf 15637880969) (lf 109964048269376) (lf 15637880969) (lf 15637880969)) (node (lf 57730333810761) (lf 1130522266074546232) (lf 57730333810761) (lf 57730333810761)) (node (lf 1990891) (lf 8560181044298291658772) (lf 1990891) (lf 1990891)) (lf 1040507))) (node (node (node (lf 1188989884648439812) (lf 3326247) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 134702322573461) (lf 9372026947921477763116) (lf 134702322573461) (lf 134702322573461)) (node (lf 131956429430988) (lf 82472499068936) (lf 131956429430988) (lf 131956429430988)) (node (lf 9224444023324234301610) (lf 8707755005684329529380) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 10182981059645553156114) (lf 3260777) (lf 10182981059645553156114) (lf 10182981059645553156114)) (node (lf 1548467) (lf 7896161336625625464904) (lf 1548467) (lf 1548467)) (node (lf 9076798002144061571270) (lf 9076734909961325903884) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 16175177961) (lf 8560262136579375169606) (lf 16175177961) (lf 16175177961))) (node (node (lf 122606218043535) (lf 131951999451166) (lf 122606218043535) (lf 122606218043535)) (node (lf 1613893) (lf 1130494775867523092) (lf 1613893) (lf 1613893)) (node (lf 8389369933) (lf 107761669537806) (lf 8389369933) (lf 8389369933)) (lf 140204444672231)) (node (node (lf 11068532865973856010252) (lf 136352864600136) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 114912455598217) (lf 1130522267014070342) (lf 114912455598217) (lf 114912455598217)) (node (lf 15638241445) (lf 7231862349700968775702) (lf 15638241445) (lf 15638241445)) (lf 14093884496544902529086)))) (node (node (node (node (lf 872488965) (lf 3482023) (lf 872488965) (lf 872488965)) (node (lf 11142328850567594852366) (lf 138552693194836) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 42336231399437) (lf 1130534362850115672) (lf 42336231399437) (lf 42336231399437)) (node (lf 16577798375) (lf 8560117995003019984918) (lf 16577798375) (lf 16577798375))) (node (node (lf 42334217805837) (lf 3473729) (lf 42334217805837) (lf 42334217805837)) (node (lf 65424633159703) (lf 7379562419573154644020) (lf 65424633159703) (lf 65424633159703)) (node (lf 64327135043605) (lf 7969885227341442498568) (lf 64327135043605) (lf 64327135043605)) (node (lf 139104396091597) (lf 7969930279830390702118) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 10256777031044682629126) (lf 3211639) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 8389107765) (lf 138555109113976) (lf 8389107765) (lf 8389107765)) (node (lf 12691900407449987481672) (lf 7231799294908138962958) (lf 12691900407449987481672) (lf 12691900407449987481672)) (node (lf 66528306044981) (lf 8707908156658962727000) (lf 66528306044981) (lf 66528306044981))) (node (node (lf 125906229502117) (lf 109962840309806) (lf 125906229502117) (lf 125906229502117)) (node (lf 12027736550504451858438) (lf 1130534358420930582) (lf 12027736550504451858438) (lf 12027736550504451858438)) (node (lf 15101321431) (lf 8707908115977032499214) (lf 15101321431) (lf 15101321431)) (lf 66528440393817))) (node (node (node (lf 11074183301) (lf 3358995) (lf 11074183301) (lf 11074183301)) (node (lf 1581231) (lf 131951865233436) (lf 1581231) (lf 1581231)) (node (lf 130306155323589) (lf 16846258284) (lf 130306155323589) (lf 130306155323589)) (node (lf 13282196226605860044900) (lf 114359276273686) (lf 13282196226605860044900) (lf 13282196226605860044900))) (node (node (lf 96217938911371) (lf 3490125) (lf 96217938911371) (lf 96217938911371)) (node (lf 7010591510958326464662) (lf 9150485880549023481910) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 9003002018649834406036) (lf 129751499767816) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 69826572574767) (lf 114361557975096) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 237595) (lf 3383707) (lf 237595) (lf 237595)) (node (lf 4362592303) (lf 1130534357481406472) (lf 4362592303) (lf 4362592303)) (node (lf 778333) (lf 8781388847497343172622) (lf 778333) (lf 778333)) (lf 136905641205973)) (node (node (lf 1368201) (lf 136351522422836) (lf 1368201) (lf 1368201)) (node (lf 48933703852103) (lf 1130517866820010022) (lf 48933703852103) (lf 48933703852103)) (node (lf 15101305041) (lf 6789140490831622602772) (lf 15101305041) (lf 15101305041)) (lf 136905775325369))) (node (node (node (lf 11208302727) (lf 3473695) (lf 11208302727) (lf 11208302727)) (node (lf 1089971177462849682) (lf 7822230229749414133804) (lf 1089971177462849682) (lf 1089971177462849682)) (node (lf 6510223437) (lf 6051171642093026263048) (lf 6510223437) (lf 6510223437)) (node (lf 16712081641) (lf 7969822192339821985828) (lf 16712081641) (lf 16712081641))) (node (node (lf 82814444134824463330082835) (lf 3408225) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 136901614297269) (lf 116561118134336) (lf 136901614297269) (lf 136901614297269)) (node (lf 122610110881991) (lf 9076536751577721241612) (lf 122610110881991) (lf 122610110881991)) (node (lf 1974385) (lf 118760409858116) (lf 1974385) (lf 1974385))) (node (node (lf 12684861581) (lf 131951865233436) (lf 12684861581) (lf 12684861581)) (node (lf 17114325167) (lf 1130484879860072462) (lf 17114325167) (lf 17114325167)) (node (lf 2056403) (lf 7305739393590442262542) (lf 2056403) (lf 2056403)) (lf 69827109511255)) (node (node (lf 7181017131) (lf 117660629778496) (lf 7181017131) (lf 7181017131)) (node (lf 114912455614661) (lf 1130537659237564472) (lf 114912455614661) (lf 114912455614661)) (node (lf 7852597349) (lf 114359142055956) (lf 7852597349) (lf 7852597349)) (lf 2056427))) (node (node (node (lf 1138699) (lf 3522861) (lf 1138699) (lf 1138699)) (node (lf 134702859460757) (lf 100067235512366) (lf 134702859460757) (lf 134702859460757)) (node (lf 5839167571) (lf 9002749773083725561864) (lf 5839167571) (lf 5839167571)) (node (lf 68727060930637) (lf 8560262117887677497380) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 99516339626131) (lf 3244397) (lf 99516339626131) (lf 99516339626131)) (node (lf 1564843) (lf 9372062992111659581512) (lf 1564843) (lf 1564843)) (node (lf 9076798002144061472918) (lf 118756651761676) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 7986913395) (lf 130855172161606) (lf 7986913395) (lf 7986913395))) (node (node (lf 15101075615) (lf 95669054717996) (lf 15101075615) (lf 15101075615)) (node (lf 11953940565911115702276) (lf 1130522263658627092) (lf 11953940565911115702276) (lf 11953940565911115702276)) (node (lf 15101305037) (lf 8707754993589701623822) (lf 15101305037) (lf 15101305037)) (lf 136905775440055)) (node (node (lf 130303739125925) (lf 116561923440716) (lf 130303739125925) (lf 130303739125925)) (node (lf 128107668971721) (lf 1130537660177088582) (lf 128107668971721) (lf 128107668971721)) (node (lf 16443547845) (lf 8707601875600417259542) (lf 16443547845) (lf 16443547845)) (lf 140204310388927))))) (node (node (node (node (node (lf 155653) (lf 9408965512754617893054) (lf 155653) (lf 155653)) (node (lf 15906349229) (lf 139651667968076) (lf 15906349229) (lf 15906349229)) (node (lf 8560226109437932765320) (lf 1044949473161969744) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 7449944167) (lf 7674593214670058078230) (lf 7449944167) (lf 7449944167))) (node (node (lf 11476770955) (lf 3424567) (lf 11476770955) (lf 11476770955)) (node (lf 9002839869819446395028) (lf 9298059828740921819182) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 14430134419) (lf 7674674271766769500168) (lf 14430134419) (lf 14430134419)) (node (lf 110016824881924623630630988) (lf 8781695104366632828964) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 117110136348821) (lf 3408241) (lf 117110136348821) (lf 117110136348821)) (node (lf 2056371) (lf 138552156323916) (lf 2056371) (lf 2056371)) (node (lf 66526426882133) (lf 130851279847436) (lf 66526426882133) (lf 66526426882133)) (node (lf 16443662515) (lf 9076770976141740277840) (lf 16443662515) (lf 16443662515))) (node (node (lf 15033958556) (lf 112161729380396) (lf 15033958556) (lf 15033958556)) (node (lf 117111747289221) (lf 1130537656821645332) (lf 117111747289221) (lf 117111747289221)) (node (lf 14832803997) (lf 8560226076996030562318) (lf 14832803997) (lf 14832803997)) (lf 140204310323383))) (node (node (node (lf 2483134469) (lf 3211529) (lf 2483134469) (lf 2483134469)) (node (lf 12819226791) (lf 136355548954736) (lf 12819226791) (lf 12819226791)) (node (lf 59928551661581) (lf 14496522328) (lf 59928551661581) (lf 59928551661581)) (node (lf 16040911015) (lf 9076680872263355498518) (lf 16040911015) (lf 16040911015))) (node (node (lf 112710479093893) (lf 3195205) (lf 112710479093893) (lf 112710479093893)) (node (lf 105015777091735) (lf 7896107282434980642868) (lf 105015777091735) (lf 105015777091735)) (node (lf 134704470319301) (lf 8707800026287440527368) (lf 134704470319301) (lf 134704470319301)) (node (lf 130307497500845) (lf 8707908129171172032550) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 118208171532435) (lf 3449251) (lf 118208171532435) (lf 118208171532435)) (node (lf 12953559197) (lf 1130494775062216712) (lf 12953559197) (lf 12953559197)) (node (lf 136904298930391) (lf 8707538820807587446798) (lf 136904298930391) (lf 136904298930391)) (node (lf 112434528969722038816768052) (lf 135254426697816) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 12282355879) (lf 131953073193006) (lf 12282355879) (lf 12282355879)) (node (lf 127008023044231) (lf 828752501791981604) (lf 127008023044231) (lf 127008023044231)) (node (lf 17114587295) (lf 134149948997646) (lf 17114587295) (lf 17114587295)) (lf 66528306077785))) (node (node (node (lf 1543577607) (lf 3162391) (lf 1543577607) (lf 1543577607)) (node (lf 16174817453) (lf 94568603549726) (lf 16174817453) (lf 16174817453)) (node (lf 130305886822541) (lf 16846274670) (lf 130305886822541) (lf 130305886822541)) (node (lf 136905372803303) (lf 8707908120375079010326) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 95668115988618) (lf 3539285) (lf 95668115988618) (lf 95668115988618)) (node (lf 9076653868811560468630) (lf 116560447045686) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 52232775721031) (lf 6051171644292049518604) (lf 52232775721031) (lf 52232775721031)) (node (lf 13503584176538450182190) (lf 7674737355146901635140) (lf 13503584176538450182190) (lf 13503584176538450182190))) (node (node (lf 1302683) (lf 94568469331996) (lf 1302683) (lf 1302683)) (node (lf 8523341879) (lf 9127813128) (lf 8523341879) (lf 8523341879)) (node (lf 778267) (lf 7231871352502177021966) (lf 778267) (lf 778267)) (lf 139104664330421)) (node (node (lf 1515685) (lf 112162400469046) (lf 1515685) (lf 1515685)) (node (lf 57729259986953) (lf 1130537658029604902) (lf 57729259986953) (lf 57729259986953)) (node (lf 942183) (lf 91269397528596) (lf 942183) (lf 942183)) (lf 1121531563521933528))) (node (node (node (lf 11208417415) (lf 3260709) (lf 11208417415) (lf 11208417415)) (node (lf 64324987297813) (lf 7527172396562072010796) (lf 64324987297813) (lf 64324987297813)) (node (lf 12396716473473078755400) (lf 9076437670186895654920) (lf 12396716473473078755400) (lf 12396716473473078755400)) (node (lf 7449976939) (lf 101166076067876) (lf 7449976939) (lf 7449976939))) (node (node (lf 14161207443) (lf 3162467) (lf 14161207443) (lf 14161207443)) (node (lf 1116998273120780468) (lf 8855355999663247949896) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 135804116164807) (lf 7969822179145682452492) (lf 135804116164807) (lf 135804116164807)) (node (lf 1657386792662171728) (lf 130855037943876) (lf 1657386792662171728) (lf 1657386792662171728))) (node (node (lf 10551960982613777399830) (lf 95668115193886) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 1441187619047702584) (lf 1130512367651176462) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 6510321749) (lf 101164599672846) (lf 6510321749) (lf 6510321749)) (lf 69826975162455)) (node (node (lf 15772016811) (lf 139650862661696) (lf 15772016811) (lf 15772016811)) (node (lf 128107132035271) (lf 1130522266879852612) (lf 128107132035271) (lf 128107132035271)) (node (lf 7315693605) (lf 9003056024455457079316) (lf 7315693605) (lf 7315693605)) (lf 14020088513050138345532)))) (node (node (node (node (lf 1138821) (lf 3219847) (lf 1138821) (lf 1138821)) (node (lf 8707709974640019669132) (lf 1966192) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1486246156249423882) (lf 13959299099) (lf 1486246156249423882) (lf 1486246156249423882)) (node (lf 7986864231) (lf 8781397859094644441110) (lf 7986864231) (lf 7986864231))) (node (node (lf 13624500363) (lf 3359035) (lf 13624500363) (lf 13624500363)) (node (lf 31339772796967) (lf 138550143057966) (lf 31339772796967) (lf 31339772796967)) (node (lf 48933972369477) (lf 7674728314962298044424) (lf 48933972369477) (lf 48933972369477)) (node (lf 132507057873069) (lf 9076861023945032040484) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 954862087519248530) (lf 3539313) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 1548349) (lf 131955623329876) (lf 1548349) (lf 1548349)) (node (lf 53332287332425) (lf 7674512145478718750734) (lf 53332287332425) (lf 53332287332425)) (node (lf 9224480056519836713138) (lf 127557308317776) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 1315106070263537668) (lf 131952938975276) (lf 1315106070263537668) (lf 1315106070263537668)) (node (lf 1026932878649892996) (lf 1130494776001740822) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 1826911) (lf 9076734911060837531662) (lf 1826911) (lf 1826911)) (lf 9372063017957968363702))) (node (node (node (lf 4630814725) (lf 3178765) (lf 4630814725) (lf 4630814725)) (node (lf 16040452239) (lf 139654620758136) (lf 16040452239) (lf 16040452239)) (node (lf 114912724082885) (lf 1130537662458789992) (lf 114912724082885) (lf 114912724082885)) (node (lf 9076870068535266164902) (lf 8707754997987748134934) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 918828891447050372) (lf 3162439) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 135802102669463) (lf 138550545711156) (lf 135802102669463) (lf 135802102669463)) (node (lf 119311307415701) (lf 8707836055084459556872) (lf 119311307415701) (lf 119311307415701)) (node (lf 8855504637150434525356) (lf 107764488110136) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 118209782145159) (lf 3391869) (lf 118209782145159) (lf 118209782145159)) (node (lf 16980091061) (lf 936833943771676680) (lf 16980091061) (lf 16980091061)) (node (lf 136903762026697) (lf 6125057700878335901710) (lf 136903762026697) (lf 136903762026697)) (node (lf 136905641320629) (lf 134155988795496) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 15503646887) (lf 100067638165556) (lf 15503646887) (lf 15503646887)) (node (lf 1035945575462789254) (lf 1044925283906158628) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 1585320401457348688) (lf 6789077440436839301140) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 13872496543863466033208))) (node (node (node (lf 2617368583) (lf 3440925) (lf 2617368583) (lf 2617368583)) (node (lf 3691421747) (lf 9297978755151535980574) (lf 3691421747) (lf 3691421747)) (node (lf 8707854109071898132620) (lf 16846340214) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 15638257865) (lf 134150485868566) (lf 15638257865) (lf 15638257865))) (node (node (lf 5435940873) (lf 3211609) (lf 5435940873) (lf 5435940873)) (node (lf 66524816023607) (lf 9150548930943806783542) (lf 66524816023607) (lf 66524816023607)) (node (lf 65426781003799) (lf 78074720927756) (lf 65426781003799) (lf 65426781003799)) (node (lf 140203773485231) (lf 7969930296323065118788) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 10478164980977407000588) (lf 105563585773596) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 12953575607) (lf 1130504670935449612) (lf 12953575607) (lf 12953575607)) (node (lf 1810635) (lf 8560036925811680657422) (lf 1810635) (lf 1810635)) (lf 9298276040563618382004)) (node (node (lf 1515657) (lf 136351656640566) (lf 1515657) (lf 1515657)) (node (lf 57730333745221) (lf 1130511270958104632) (lf 57730333745221) (lf 57730333745221)) (node (lf 1990885) (lf 7305793440084505690132) (lf 1990885) (lf 1990885)) (lf 1121531562716496056))) (node (node (node (lf 1122313) (lf 3211559) (lf 1122313) (lf 1122313)) (node (lf 134702591025331) (lf 136350985551916) (lf 134702591025331) (lf 134702591025331)) (node (lf 132506252353737) (lf 6124994647185017716744) (lf 132506252353737) (lf 132506252353737)) (node (lf 16040943819) (lf 107763145932836) (lf 16040943819) (lf 16040943819))) (node (node (lf 46732801187861) (lf 3342691) (lf 46732801187861) (lf 46732801187861)) (node (lf 516139) (lf 136352864600136) (lf 516139) (lf 516139)) (node (lf 122609976533143) (lf 108861046964236) (lf 122609976533143) (lf 122609976533143)) (node (lf 16175194349) (lf 8560226107782356140102) (lf 16175194349) (lf 16175194349))) (node (node (lf 14966579351) (lf 1294366) (lf 14966579351) (lf 14966579351)) (node (lf 1581247) (lf 10403037198) (lf 1581247) (lf 1581247)) (node (lf 6241820749) (lf 8560172033800502018062) (lf 6241820749) (lf 6241820749)) (lf 140204444672243)) (node (node (lf 11068316684945203691532) (lf 117661166649416) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 128106595147913) (lf 1130538759554515012) (lf 128106595147913) (lf 128106595147913)) (node (lf 15906709733) (lf 135249863294996) (lf 15906709733) (lf 15906709733)) (lf 1139548160517701820)))) (node (node (node (node (lf 1204363) (lf 3350935) (lf 1204363) (lf 1204363)) (node (lf 11142112669538808283150) (lf 117661971955796) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 128656552321162) (lf 1044953871208480856) (lf 128656552321162) (lf 128656552321162)) (node (lf 7986798631) (lf 7231952421693516349462) (lf 7986798631) (lf 7986798631))) (node (node (lf 3020136461) (lf 3375425) (lf 3020136461) (lf 3020136461)) (node (lf 65424767508503) (lf 100067638165556) (lf 65424767508503) (lf 65424767508503)) (node (lf 64327403610181) (lf 9076680864566774104072) (lf 64327403610181) (lf 64327403610181)) (node (lf 139104396091621) (lf 107763280150566) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 30238650327059) (lf 3309941) (lf 30238650327059) (lf 30238650327059)) (node (lf 8389140541) (lf 136355548954736) (lf 8389140541) (lf 8389140541)) (node (lf 12691900407449987498068) (lf 6051207674188580175886) (lf 12691900407449987498068) (lf 12691900407449987498068)) (node (lf 68727329415221) (lf 130855843250256) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 15369412773) (lf 98967723868206) (lf 15369412773) (lf 15369412773)) (node (lf 1468229559387750471) (lf 1130522263792844822) (lf 1468229559387750471) (lf 1468229559387750471)) (node (lf 8523604055) (lf 8781623034677966864398) (lf 8523604055) (lf 8523604055)) (lf 9372058511608756486326))) (node (node (node (lf 10000375941) (lf 3457297) (lf 10000375941) (lf 10000375941)) (node (lf 1433773) (lf 109961632350236) (lf 1433773) (lf 1433773)) (node (lf 112713566560397) (lf 1130534364192292972) (lf 112713566560397) (lf 112713566560397)) (node (lf 66528037642341) (lf 7969930271034297679894) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 3154239499) (lf 3342663) (lf 3154239499) (lf 3154239499)) (node (lf 105015642742935) (lf 109963377180726) (lf 105015642742935) (lf 105015642742935)) (node (lf 134704470204565) (lf 127552476479496) (lf 134704470204565) (lf 134704470204565)) (node (lf 1957999) (lf 8707800052675719594040) (lf 1957999) (lf 1957999))) (node (node (lf 963870385950048390) (lf 3506557) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 9298023808193998979228) (lf 1044920334828765192) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 1117012018962530504) (lf 7674584203072756809742) (lf 1117012018962530504) (lf 1117012018962530504)) (node (lf 139104933028069) (lf 135255903092846) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 1035927981531652230) (lf 1474612) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 48933166964805) (lf 1130504672680280102) (lf 48933166964805) (lf 48933166964805)) (node (lf 15101321425) (lf 8781325800401094754324) (lf 15101321425) (lf 15101321425)) (lf 136905775554745))) (node (node (node (lf 4765048839) (lf 3359007) (lf 4765048839) (lf 4765048839)) (node (lf 12282388627) (lf 138549069316126) (lf 12282388627) (lf 12282388627)) (node (lf 53331750395977) (lf 9076428662987640897544) (lf 53331750395977) (lf 53331750395977)) (node (lf 16712016101) (lf 91270471270436) (lf 16712016101) (lf 16712016101))) (node (node (lf 149538950184968) (lf 3473755) (lf 149538950184968) (lf 149538950184968)) (node (lf 1405189058732695604) (lf 109964048269376) (lf 1405189058732695604) (lf 1405189058732695604)) (node (lf 119311441748167) (lf 6125057699778824273932) (lf 119311441748167) (lf 119311441748167)) (node (lf 1144046262788374702) (lf 114362363281476) (lf 1144046262788374702) (lf 1144046262788374702))) (node (node (lf 10537312397) (lf 116558702215196) (lf 10537312397) (lf 10537312397)) (node (lf 12819292319) (lf 1130538755796418572) (lf 12819292319) (lf 12819292319)) (node (lf 1827019) (lf 9076545759876487626766) (lf 1827019) (lf 1827019)) (lf 2023543)) (node (node (lf 1044936279761125512) (lf 112163071557696) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 48933703852041) (lf 1130531062167699512) (lf 48933703852041) (lf 48933703852041)) (node (lf 133056612319460) (lf 108861583835156) (lf 133056612319460) (lf 133056612319460)) (lf 2072827))) (node (node (node (lf 13490004103) (lf 3375405) (lf 13490004103) (lf 13490004103)) (node (lf 103916265447573) (lf 7084360467899201519662) (lf 103916265447573) (lf 103916265447573)) (node (lf 131956429430984) (lf 6789140484234552836104) (lf 131956429430984) (lf 131956429430984)) (node (lf 1941613) (lf 9002902910864219226148) (lf 1941613) (lf 1941613))) (node (node (lf 10182981059645083369476) (lf 3309929) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 1548459) (lf 9150548940839411433544) (lf 1548459) (lf 1548459)) (node (lf 8191327264458147414166) (lf 114358605185036) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 16175177937) (lf 118760544075846) (lf 16175177937) (lf 16175177937))) (node (node (lf 8191210140077751713934) (lf 136350046027806) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 11953868503918762827780) (lf 1130504671472320532) (lf 11953868503918762827780) (lf 11953868503918762827780)) (node (lf 6241755165) (lf 7674737325460087685134) (lf 6241755165) (lf 6241755165)) (lf 140204444672215)) (node (node (lf 11611234469) (lf 138551887888456) (lf 11611234469) (lf 11611234469)) (node (lf 128107668906181) (lf 1130531063107223622) (lf 128107668906181) (lf 128107668906181)) (node (lf 16443613413) (lf 7305649325995941199894) (lf 16443613413) (lf 16443613413)) (lf 14093884496544902398014)))) (node (node (node (node (lf 1409359877) (lf 3514795) (lf 1409359877) (lf 1409359877)) (node (lf 11142328850567594819598) (lf 139652204838996) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 59928820162629) (lf 1130537661385048152) (lf 59928820162629) (lf 59928820162629)) (node (lf 15638257863) (lf 101165136543766) (lf 15638257863) (lf 15638257863))) (node (node (lf 81000834017453136196747268) (lf 3506497) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 93696104730989123407855654) (lf 105565196386356) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 102762974726248130400632900) (lf 8560181037701221892104) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 139104396091565) (lf 8707800042780114944038) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 10256777044239291965458) (lf 3252619) (lf 10256777044239291965458) (lf 10256777044239291965458)) (node (lf 4094009373) (lf 139654620758136) (lf 4094009373) (lf 4094009373)) (node (lf 123709622509781) (lf 7305586271203111387150) (lf 123709622509781) (lf 123709622509781)) (node (lf 66528305913909) (lf 127557845188696) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 1026919682631049348) (lf 112161863598126) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 1468229559387742214) (lf 1130537656955863062) (lf 1468229559387742214) (lf 1468229559387742214)) (node (lf 17114603743) (lf 9076842997451894620174) (lf 17114603743) (lf 17114603743)) (lf 66528440393785))) (node (node (node (lf 13221666949) (lf 3178773) (lf 13221666949) (lf 13221666949)) (node (lf 1974447) (lf 136349911810076) (lf 1974447) (lf 1974447)) (node (lf 114912724033677) (lf 1130537662861443182) (lf 114912724033677) (lf 114912724033677)) (node (lf 13282160193960349040712) (lf 8560262110191096102934) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 96217938911367) (lf 3539277) (lf 96217938911367) (lf 96217938911367)) (node (lf 9076653869361651925158) (lf 9298059833138968330294) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 9002984002601856041108) (lf 130851011411976) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 69826438324271) (lf 118759604551736) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 253979) (lf 3408255) (lf 253979) (lf 253979)) (node (lf 4362592287) (lf 1130537656016338952) (lf 4362592287) (lf 4362592287)) (node (lf 761939) (lf 9002749776382260445198) (lf 761939) (lf 761939)) (lf 136905641205941)) (node (node (lf 1908903) (lf 138550545711156) (lf 1908903) (lf 1908903)) (node (lf 57729796874311) (lf 1130522264866586662) (lf 57729796874311) (lf 57729796874311)) (node (lf 15101272273) (lf 7305649324896429572116) (lf 15101272273) (lf 15101272273)) (lf 136905641238745))) (node (node (node (lf 13355786375) (lf 3490079) (lf 13355786375) (lf 13355786375)) (node (lf 1482805) (lf 9297969755648862617644) (lf 1482805) (lf 1482805)) (node (lf 7583965261) (lf 6789041405042750504968) (lf 7583965261) (lf 7583965261)) (node (lf 16175145161) (lf 8560118002699601379364) (lf 16175145161) (lf 16175145161))) (node (node (lf 10134659219) (lf 3473761) (lf 10134659219) (lf 10134659219)) (node (lf 136902151184567) (lf 131954281152576) (lf 136902151184567) (lf 136902151184567)) (node (lf 122610110881943) (lf 90169349013516) (lf 122610110881943) (lf 122610110881943)) (node (lf 62129856946281) (lf 8707908145663846449220) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 14832345229) (lf 136349911810076) (lf 14832345229) (lf 14832345229)) (node (lf 17114325151) (lf 747682759824424974) (lf 17114325151) (lf 17114325151)) (node (lf 2056395) (lf 7674674275065304383502) (lf 2056395) (lf 2056395)) (lf 69827109511223)) (node (node (lf 11745468587) (lf 123158187999296) (lf 11745468587) (lf 11745468587)) (node (lf 119310502125765) (lf 1130538758749208632) (lf 119310502125765) (lf 119310502125765)) (node (lf 7047258181) (lf 8560262109091584475156) (lf 7047258181) (lf 7047258181)) (lf 2072701))) (node (node (node (lf 1006739467) (lf 3359023) (lf 1006739467) (lf 1006739467)) (node (lf 134702322458773) (lf 105564793733166) (lf 134702322458773) (lf 134702322458773)) (node (lf 14430150867) (lf 90169080578056) (lf 14430150867) (lf 14430150867)) (node (lf 68727060930605) (lf 8707836070477622345764) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 117108525670547) (lf 3162479) (lf 117108525670547) (lf 117108525670547)) (node (lf 1564827) (lf 9372081006510169096264) (lf 1564827) (lf 1564827)) (node (lf 9076798001593970114710) (lf 8707908114877520871436) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 7852679251) (lf 134153707094086) (lf 7852679251) (lf 7852679251))) (node (node (lf 15101075613) (lf 98967589650476) (lf 15101075613) (lf 15101075613)) (node (lf 117111747322053) (lf 1130531059751780372) (lf 117111747322053) (lf 117111747322053)) (node (lf 16980386013) (lf 8781541969884674048014) (lf 16980386013) (lf 16980386013)) (lf 136905775308983)) (node (node (lf 12684992677) (lf 117661435084876) (lf 12684992677) (lf 12684992677)) (node (lf 119311039013001) (lf 1130538759688732742) (lf 119311039013001) (lf 119311039013001)) (node (lf 16443547813) (lf 90170020102166) (lf 16443547813) (lf 16443547813)) (lf 1148555360443678942))))) (node (node (node (node (node (lf 155655) (lf 3162371) (lf 155655) (lf 155655)) (node (lf 15906218125) (lf 1736788) (lf 15906218125) (lf 15906218125)) (node (lf 8560262138234951729288) (lf 1130533262801600592) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 7986815079) (lf 7969741119849947774998) (lf 7986815079) (lf 7986815079))) (node (node (lf 13624254603) (lf 3178809) (lf 13624254603) (lf 13624254603)) (node (lf 9002857884217955877012) (lf 116559910174766) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 16309182611) (lf 7969822176946659196936) (lf 16309182611) (lf 16309182611)) (node (lf 110016382146554406048989228) (lf 9003056033251550101540) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 117110136283269) (lf 3457393) (lf 117110136283269) (lf 117110136283269)) (node (lf 2056363) (lf 139651667968076) (lf 2056363) (lf 2056363)) (node (lf 53332287348809) (lf 134149814779916) (lf 53332287348809) (lf 53332287348809)) (node (lf 16577880275) (lf 118761215164496) (lf 16577880275) (lf 16577880275))) (node (node (lf 1351717) (lf 1409068) (lf 1351717) (lf 1351717)) (node (lf 125907840311429) (lf 1130538756333289492) (lf 125907840311429) (lf 125907840311429)) (node (lf 16980353229) (lf 8707800029585975410702) (lf 16980353229) (lf 16980353229)) (lf 140204310192311))) (node (node (node (lf 4630618117) (lf 3260681) (lf 4630618117) (lf 4630618117)) (node (lf 11745419407) (lf 138554572243056) (lf 11745419407) (lf 11745419407)) (node (lf 100344827885064449117683724) (lf 16846094424) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 16577781959) (lf 107762206408726) (lf 16577781959) (lf 16577781959))) (node (node (lf 112711552966797) (lf 3260741) (lf 112711552966797) (lf 112711552966797)) (node (lf 135802505339063) (lf 9150485879449511854132) (lf 135802505339063) (lf 135802505339063)) (node (lf 117112149942421) (lf 9076734907762302648328) (lf 117112149942421) (lf 117112149942421)) (node (lf 139104127393965) (lf 127554489745446) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 100615985488007) (lf 3187075) (lf 100615985488007) (lf 100615985488007)) (node (lf 16980123837) (lf 1130504670667014152) (lf 16980123837) (lf 16980123837)) (node (lf 136903762043081) (lf 8781325797102559870990) (lf 136903762043081) (lf 136903762043081)) (node (lf 112434676557187076642734132) (lf 9003074085033454960744) (lf 112434676557187076642734132) (lf 112434676557187076642734132))) (node (node (lf 11745419399) (lf 136351119769646) (lf 11745419399) (lf 11745419399)) (node (lf 126458200129735) (lf 1130504672546062372) (lf 126458200129735) (lf 126458200129735)) (node (lf 1843297) (lf 135249460641806) (lf 1843297) (lf 1843297)) (lf 66528306077753))) (node (node (node (lf 2617319431) (lf 3277079) (lf 2617319431) (lf 2617319431)) (node (lf 1974465) (lf 6715398556030482104350) (lf 1974465) (lf 1974465)) (node (lf 8707854109071898132676) (lf 1130538762775740532) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 132506789404873) (lf 127553416003606) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 95668115988614) (lf 3359063) (lf 95668115988614) (lf 95668115988614)) (node (lf 1515577) (lf 131953610063926) (lf 1515577) (lf 1515577)) (node (lf 65426915254343) (lf 6789041407241773760524) (lf 65426915254343) (lf 65426915254343)) (node (lf 140203907735787) (lf 7969885260326791331908) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 1269907) (lf 95667980976156) (lf 1269907) (lf 1269907)) (node (lf 4228243487) (lf 16845438984) (lf 4228243487) (lf 4228243487)) (node (lf 104576584825608356753915930) (lf 7305658328797149446158) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 134705544077493)) (node (node (lf 1351817) (lf 1490998) (lf 1351817) (lf 1351817)) (node (lf 48933703852101) (lf 1130538757541249062) (lf 48933703852101) (lf 48933703852101)) (node (lf 1594336947366314084) (lf 7674674278363839266836) (lf 1594336947366314084) (lf 1594336947366314084)) (lf 1121531563521933496))) (node (node (node (lf 13355901063) (lf 3309861) (lf 13355901063) (lf 13355901063)) (node (lf 93091568025198314593337364) (lf 109962706092076) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 123709085556937) (lf 78074452492296) (lf 123709085556937) (lf 123709085556937)) (node (lf 16040960235) (lf 7305793448880598712356) (lf 16040960235) (lf 16040960235))) (node (node (lf 14161436819) (lf 3195235) (lf 14161436819) (lf 14161436819)) (node (lf 516157) (lf 9298077857433082495048) (lf 516157) (lf 516157)) (node (lf 118211661586583) (lf 101164465455116) (lf 118211661586583) (lf 118211661586583)) (node (lf 1657386792662138960) (lf 134153572876356) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 10551960982613777399822) (lf 100066161770526) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 175926223028284) (lf 936833944174329870) (lf 175926223028284) (lf 175926223028284)) (node (lf 6510321741) (lf 7305793436785970806798) (lf 6510321741) (lf 6510321741)) (lf 69826975162423)) (node (node (lf 1053937981860438154) (lf 112163608428616) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 114912455614601) (lf 1130531062973005892) (lf 114912455614601) (lf 114912455614601)) (node (lf 7852564549) (lf 127553281785876) (lf 7852564549) (lf 7852564549)) (lf 1139548161054703836)))) (node (node (node (node (lf 1204357) (lf 3285391) (lf 1204357) (lf 1204357)) (node (lf 1433647) (lf 2031736) (lf 1433647) (lf 1433647)) (node (lf 15772262603) (lf 13959913552) (lf 15772262603) (lf 15772262603)) (node (lf 7449927751) (lf 9002758787979561713686) (lf 7449927751) (lf 7449927751))) (node (node (lf 7453250302387237781643) (lf 3391803) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 34638441930791) (lf 139649654702126) (lf 34638441930791) (lf 34638441930791)) (node (lf 64327135158341) (lf 7969876220142187741192) (lf 64327135158341) (lf 64327135158341)) (node (lf 139104127639757) (lf 129753378816036) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 954862087049461892) (lf 3195253) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 4362575925) (lf 136353669906516) (lf 4362575925) (lf 4362575925)) (node (lf 66526963769429) (lf 7969660050658608447502) (lf 66526963769429) (lf 66526963769429)) (node (lf 2007157) (lf 8781713142954398154832) (lf 2007157) (lf 2007157))) (node (node (lf 10773348927599370608644) (lf 136350985551916) (lf 10773348927599370608644) (lf 10773348927599370608644)) (node (lf 1026937276696404100) (lf 1130504671606538262) (lf 1026937276696404100) (lf 1026937276696404100)) (node (lf 6510338135) (lf 114358739402766) (lf 6510338135) (lf 6510338135)) (lf 9372063017957968232630))) (node (node (node (lf 9463472261) (lf 3244301) (lf 9463472261) (lf 9463472261)) (node (lf 131403384971407) (lf 139654889193596) (lf 131403384971407) (lf 131403384971407)) (node (lf 130306155323595) (lf 1130538761970434152) (lf 130306155323595) (lf 130306155323595)) (node (lf 1908841) (lf 8781541974282720559126) (lf 1908841) (lf 1908841))) (node (node (lf 918828892453707914) (lf 3211591) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 100617327796375) (lf 7379562420672666271798) (lf 100617327796375) (lf 100617327796375)) (node (lf 134704738771093) (lf 118756383326216) (lf 134704738771093) (lf 134704738771093)) (node (lf 9298240007368015970476) (lf 108863999754296) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 819742003734659206) (lf 3416479) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 12684992669) (lf 1130517864806744072) (lf 12684992669) (lf 12684992669)) (node (lf 136904298930377) (lf 6789140487533087719438) (lf 136904298930377) (lf 136904298930377)) (node (lf 139104664576213) (lf 135255500439656) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 15503515783) (lf 105565196386356) (lf 15503515783) (lf 15503515783)) (node (lf 126458200121478) (lf 1130531060825522212) (lf 126458200121478) (lf 126458200121478)) (node (lf 1585320401457315920) (lf 7231799298206673846292) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 13872496543862660726840))) (node (node (node (lf 4764852231) (lf 3473693) (lf 4764852231) (lf 4764852231)) (node (lf 12282405043) (lf 105563719991326) (lf 12282405043) (lf 12282405043)) (node (lf 8707854107422429315212) (lf 6789032397843495747592) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 136905372803301) (lf 135249997512726) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 5435924489) (lf 3277145) (lf 5435924489) (lf 5435924489)) (node (lf 66524816023605) (lf 9298122883533751631926) (lf 66524816023605) (lf 66524816023605)) (node (lf 65426780905495) (lf 8781316788803793485836) (lf 65426780905495) (lf 65426780905495)) (node (lf 140203773452463) (lf 8560226106682844512324) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 10478164998020038606868) (lf 109961632350236) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 12953575583) (lf 1130512367516958732) (lf 12953575583) (lf 12953575583)) (node (lf 2056413) (lf 8707610878401625505806) (lf 2056413) (lf 2056413)) (lf 9150688575524852891828)) (node (node (lf 1908921) (lf 138550679928886) (lf 1908921) (lf 1908921)) (node (lf 48933166948361) (lf 1130512370469748792) (lf 48933166948361) (lf 48933166948361)) (node (lf 1925351) (lf 8560172037099036901396) (lf 1925351) (lf 1925351)) (lf 1121530463204868280))) (node (node (node (lf 4899020807) (lf 3260711) (lf 4899020807) (lf 4899020807)) (node (lf 99517816152213) (lf 138550008840236) (lf 99517816152213) (lf 99517816152213)) (node (lf 123159329734856) (lf 7305586267904576503816) (lf 123159329734856) (lf 123159329734856)) (node (lf 16040943787) (lf 7969885242734605287460) (lf 16040943787) (lf 16040943787))) (node (node (lf 10182836931262867980292) (lf 3178857) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 94905178124558540946620442) (lf 138551887888456) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 135804653068439) (lf 7969930265536739541004) (lf 135804653068439) (lf 135804653068439)) (node (lf 16175194345) (lf 9076734941847163109446) (lf 16175194345) (lf 16175194345))) (node (node (lf 12819095695) (lf 116558836432926) (lf 12819095695) (lf 12819095695)) (node (lf 1581245) (lf 16845488142) (lf 1581245) (lf 1581245)) (node (lf 8389369941) (lf 8781532962685419290638) (lf 8389369941) (lf 8389369941)) (lf 136905775538391)) (node (node (lf 11068532857727317475340) (lf 123158724870216) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 119311039013061) (lf 13154607172) (lf 119311039013061) (lf 119311039013061)) (node (lf 16443580645) (lf 6125057705276382412822) (lf 16443580645) (lf 16443580645)) (lf 9335178535360133824700)))) (node (node (node (node (lf 80273610948740) (lf 3416479) (lf 80273610948740) (lf 80273610948740)) (node (lf 11142328850567594852390) (lf 131955623329876) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 1679437) (lf 1130531064315183192) (lf 1679437) (lf 1679437)) (node (lf 6912794663) (lf 7305739397988488773654) (lf 6912794663) (lf 6912794663))) (node (node (lf 5167620109) (lf 3408193) (lf 5167620109) (lf 5167620109)) (node (lf 65424633258023) (lf 7896026217641687826484) (lf 65424633258023) (lf 65424633258023)) (node (lf 48933972254741) (lf 107761266884616) (lf 48933972254741) (lf 48933972254741)) (node (lf 132507057823949) (lf 7674737338654227218470) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 47832447049751) (lf 3342709) (lf 47832447049751) (lf 47832447049751)) (node (lf 4094074925) (lf 138554572243056) (lf 4094074925) (lf 4094074925)) (node (lf 12691900403601495457864) (lf 6124994650483552600078) (lf 12691900403601495457864) (lf 12691900403601495457864)) (node (lf 68727597867093) (lf 134154378182736) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 15369281669) (lf 100067235512366) (lf 15369281669) (lf 15369281669)) (node (lf 1468220762355195910) (lf 1130531059885998102) (lf 1468220762355195910) (lf 1468220762355195910)) (node (lf 6376054815) (lf 9076770939857856561166) (lf 6376054815) (lf 6376054815)) (lf 2039929))) (node (node (node (lf 11074117765) (lf 3490065) (lf 11074117765) (lf 11074117765)) (node (lf 12953444525) (lf 7822338307344378200092) (lf 12953444525) (lf 12953444525)) (node (lf 130305886871693) (lf 1130537662727225452) (lf 130305886871693) (lf 130305886871693)) (node (lf 66528037642313) (lf 8707800033984021921814) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 2080497671) (lf 3244363) (lf 2080497671) (lf 2080497671)) (node (lf 135802505322663) (lf 7896107283534492270646) (lf 135802505322663) (lf 135802505322663)) (node (lf 9003002018649834406084) (lf 8781713103371979554824) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 69826572574827) (lf 8781587028970692018232) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 963870386419851398) (lf 3539325) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 1564735) (lf 1130531058946473992) (lf 1564735) (lf 1564735)) (node (lf 1117015867454570696) (lf 7969732108252646506510) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 139104933028053) (lf 135256305746036) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 1368229) (lf 116560312827956) (lf 1368229) (lf 1368229)) (node (lf 57729259987013) (lf 1130511269750145062) (lf 57729259987013) (lf 57729259987013)) (node (lf 123709890961617) (lf 9076473705580984451092) (lf 123709890961617) (lf 123709890961617)) (lf 136905775456473))) (node (node (node (lf 9597689991) (lf 3408159) (lf 9597689991) (lf 9597689991)) (node (lf 16308953267) (lf 139648580960286) (lf 16308953267) (lf 16308953267)) (node (lf 62127843418185) (lf 76974940848136) (lf 62127843418185) (lf 62127843418185)) (node (lf 15638241481) (lf 7231952429390097743908) (lf 15638241481) (lf 15638241481))) (node (node (lf 1204243) (lf 3318163) (lf 1204243) (lf 1204243)) (node (lf 106115288719541) (lf 9150485886046581620800) (lf 106115288719541) (lf 106115288719541)) (node (lf 135804250415315) (lf 7305649320498383061004) (lf 135804250415315) (lf 135804250415315)) (node (lf 1144046262788341934) (lf 8560262135479863541828) (lf 1144046262788341934) (lf 1144046262788341934))) (node (node (lf 12684861589) (lf 117658213859356) (lf 12684861589) (lf 12684861589)) (node (lf 17114325175) (lf 10403020812) (lf 17114325175) (lf 17114325175)) (node (lf 2056415) (lf 91268994875406) (lf 2056415) (lf 2056415)) (lf 66528440377431)) (node (node (lf 3154485291) (lf 1572928) (lf 3154485291) (lf 3154485291)) (node (lf 57729796874249) (lf 1130533261190987832) (lf 57729796874249) (lf 57729796874249)) (node (lf 1876069) (lf 8560226080294565445652) (lf 1876069) (lf 1876069)) (lf 2089211))) (node (node (node (lf 13490004101) (lf 3391789) (lf 13490004101) (lf 13490004101)) (node (lf 134702591025301) (lf 7084369475098456277038) (lf 134702591025301) (lf 134702591025301)) (node (lf 1080987069898653896) (lf 7969732104954111623176) (lf 1080987069898653896) (lf 1080987069898653896)) (node (lf 68726792478765) (lf 108862657576996) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 83418980840616371454885892) (lf 3342697) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 2056381) (lf 9298122893429356281928) (lf 2056381) (lf 2056381)) (node (lf 9076798002144061571222) (lf 8707836057283482812428) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 1085498367919587536) (lf 127556637229126) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 12953313437) (lf 138549069316126) (lf 12953313437) (lf 12953313437)) (node (lf 11953940561512800755716) (lf 1130512368053829652) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 8389369885) (lf 7969885230639977381902) (lf 8389369885) (lf 8389369885)) (lf 140204444672183)) (node (node (lf 11611234445) (lf 139651399532616) (lf 11611234445) (lf 11611234445)) (node (lf 119310502109321) (lf 1130533262130511942) (lf 119310502109321) (lf 119310502109321)) (node (lf 15906676933) (lf 7969732112650693017622) (lf 15906676933) (lf 15906676933)) (lf 14093884496544365527102)))) (node (node (node (node (lf 2483101701) (lf 3547567) (lf 2483101701) (lf 2483101701)) (node (lf 11745452199) (lf 131955757547606) (lf 11745452199) (lf 11745452199)) (node (lf 44535388872717) (lf 1130538760896692312) (lf 44535388872717) (lf 44535388872717)) (node (lf 15638257831) (lf 7305793441184017317910) (lf 15638257831) (lf 15638257831))) (node (node (lf 95118293049483) (lf 3522881) (lf 95118293049483) (lf 95118293049483)) (node (lf 93696104730989123407855638) (lf 7822284277342989189172) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 102762974726248130400632852) (lf 108860778528776) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 132507057627309) (lf 114360350015526) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 10256777044238822162438) (lf 3277175) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 8389107757) (lf 139654889193596) (lf 8389107757) (lf 8389107757)) (node (lf 119311441764553) (lf 7674521152677973508110) (lf 119311441764553) (lf 119311441764553)) (node (lf 68727329300533) (lf 129756868477016) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 1324087980348203014) (lf 1425454) (lf 1324087980348203014) (lf 1324087980348203014)) (node (lf 127008023060679) (lf 1130538756467507222) (lf 127008023060679) (lf 127008023060679)) (node (lf 15101321375) (lf 127552879132686) (lf 15101321375) (lf 15101321375)) (lf 66528440295513))) (node (node (node (lf 13221798021) (lf 3195157) (lf 13221798021) (lf 13221798021)) (node (lf 16174817455) (lf 138548935098396) (lf 16174817455) (lf 16174817455)) (node (lf 130306155323533) (lf 1130538762373087342) (lf 130306155323533) (lf 130306155323533)) (node (lf 13282196222757368004680) (lf 8707836062781040951318) (lf 13282196222757368004680) (lf 13282196222757368004680))) (node (node (lf 783713206178758790) (lf 3178833) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 9076653869361651925142) (lf 9371846809433940754486) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 9003002017000365523092) (lf 134149546344456) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 69826438291503) (lf 127555697705016) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 221203) (lf 3506559) (lf 221203) (lf 221203)) (node (lf 8523358271) (lf 1130538755527983112) (lf 8523358271) (lf 8523358271)) (node (lf 761931) (lf 9076536752677232869390) (lf 761931) (lf 761931)) (lf 136905641074869)) (node (node (lf 12416508041) (lf 139650057355316) (lf 12416508041) (lf 12416508041)) (node (lf 44535120453641) (lf 1130531060959739942) (lf 44535120453641) (lf 44535120453641)) (node (lf 1013431976714764496) (lf 8560027921910960783380) (lf 1013431976714764496) (lf 1013431976714764496)) (lf 136905641238713))) (node (node (node (lf 10134610055) (lf 3178789) (lf 10134610055) (lf 10134610055)) (node (lf 31339638464533) (lf 7379517379178834346028) (lf 31339638464533) (lf 31339638464533)) (node (lf 6510223433) (lf 7969633025762309292040) (lf 6510223433) (lf 6510223433)) (node (lf 16712016073) (lf 8707691955289546227748) (lf 16712016073) (lf 16712016073))) (node (node (lf 12013707411) (lf 3490145) (lf 12013707411) (lf 12013707411)) (node (lf 16711622839) (lf 136352327729216) (lf 16711622839) (lf 16711622839)) (node (lf 135804250415303) (lf 9076545758776975998988) (lf 135804250415303) (lf 135804250415303)) (node (lf 62129856946257) (lf 9076843027138708570180) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 8117414155484147122316) (lf 138548935098396) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1581121) (lf 1130494775464869902) (lf 1581121) (lf 1581121)) (node (lf 1663131) (lf 7969822180245194080270) (lf 1663131) (lf 1663131)) (lf 66528440148023)) (node (node (lf 11611234443) (lf 131954281152576) (lf 11611234443) (lf 11611234443)) (node (lf 128106595147973) (lf 16845832248) (lf 128106595147973) (lf 128106595147973)) (node (lf 7047258149) (lf 8707836061681529323540) (lf 7047258149) (lf 7047258149)) (lf 14020088513050675347548))) (node (node (node (lf 2885787659) (lf 3457327) (lf 2885787659) (lf 2885787659)) (node (lf 6936804533563976614036) (lf 9150449847353957941294) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 16309199059) (lf 7305658325498614562824) (lf 16309199059) (lf 16309199059)) (node (lf 62129722466349) (lf 9076770951952484466724) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 117110136283283) (lf 3211631) (lf 117110136283283) (lf 117110136283283)) (node (lf 2056383) (lf 116561923440716) (lf 2056383) (lf 2056383)) (node (lf 1777753) (lf 9076842996352382992396) (lf 1777753) (lf 1777753)) (node (lf 7986896947) (lf 135253218738246) (lf 7986896947) (lf 7986896947))) (node (node (lf 12886196380) (lf 100067101294636) (lf 12886196380) (lf 12886196380)) (node (lf 125907840344261) (lf 1130533258775068692) (lf 125907840344261) (lf 125907840344261)) (node (lf 15101304989) (lf 9076689875064563744782) (lf 15101304989) (lf 15101304989)) (lf 140204310421719)) (node (node (lf 11611185293) (lf 131955086458956) (lf 11611185293) (lf 11611185293)) (node (lf 128107668906121) (lf 13288824902) (lf 128107668906121) (lf 128107668906121)) (node (lf 15369543845) (lf 6789149499130388987926) (lf 15369543845) (lf 15369543845)) (lf 1148555360443678910))))) (node (node (node (node (node (lf 1161938600137375748) (lf 3187075) (lf 1161938600137375748) (lf 1161938600137375748)) (node (lf 103915460010125) (lf 1753174) (lf 103915460010125) (lf 103915460010125)) (node (lf 8560262142083443769480) (lf 1130534362313244752) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 7047274567) (lf 8560036930209727168534) (lf 7047274567) (lf 7047274567))) (node (node (lf 11476787339) (lf 3211577) (lf 11476787339) (lf 11476787339)) (node (lf 9002857885867424645268) (lf 131953073193006) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1089988771796639890) (lf 101164197019656) (lf 1089988771796639890) (lf 1089988771796639890)) (node (lf 139104396091627) (lf 9076843009546522525732) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 810733704834072708) (lf 3482023) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 2056347) (lf 9298113888429124780108) (lf 2056347) (lf 2056347)) (node (lf 66526963769431) (lf 6051198666989325418510) (lf 66526963769431) (lf 66526963769431)) (node (lf 16577880243) (lf 8707908152260916215888) (lf 16577880243) (lf 16577880243))) (node (node (lf 1315079681447600132) (lf 116559775957036) (lf 1315079681447600132) (lf 1315079681447600132)) (node (lf 1026937276964864197) (lf 16845537300) (lf 1026937276964864197) (lf 1026937276964864197)) (node (lf 14832738461) (lf 8781587005880947834894) (lf 14832738461) (lf 14832738461)) (lf 135805189939383))) (node (node (node (lf 2483200005) (lf 3293449) (lf 2483200005) (lf 2483200005)) (node (lf 16040452263) (lf 139654083887216) (lf 16040452263) (lf 16040452263)) (node (lf 100344827939109294114947084) (lf 1130533264412213352) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 16577781927) (lf 7674737329858134196246) (lf 16577781927) (lf 16577781927))) (node (node (lf 774704907278172292) (lf 3293509) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 101717107859607) (lf 116560312827956) (lf 101717107859607) (lf 101717107859607)) (node (lf 134705007239381) (lf 114358336749576) (lf 134705007239381) (lf 134705007239381)) (node (lf 9298240007368016167116) (lf 130853024677926) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 118208171532423) (lf 3219847) (lf 118208171532423) (lf 118208171532423)) (node (lf 12685058221) (lf 1130511267736879112) (lf 12685058221) (lf 12685058221)) (node (lf 123709622493385) (lf 9076473702282449567758) (lf 123709622493385) (lf 123709622493385)) (node (lf 139104933028083) (lf 129757942218856) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 15503581351) (lf 138550143057966) (lf 15503581351) (lf 15503581351)) (node (lf 117661167575174) (lf 891802896575283236) (lf 117661167575174) (lf 117661167575174)) (node (lf 12986944728738600517712) (lf 6051207677487115059220) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 66528305946681))) (node (node (node (lf 4764803079) (lf 3375389) (lf 4764803079) (lf 4764803079)) (node (lf 131954281660588) (lf 100066161770526) (lf 131954281660588) (lf 131954281660588)) (node (lf 8117504253868195217548) (lf 16375832692) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 136904835915977) (lf 129752439291926) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 1006739465) (lf 3424599) (lf 1006739465) (lf 1006739465)) (node (lf 35737953558581) (lf 136351656640566) (lf 35737953558581) (lf 35737953558581)) (node (lf 48934106488855) (lf 7969633027961332547596) (lf 48934106488855) (lf 48934106488855)) (node (lf 140203907735783) (lf 8560181070686570725444) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 1269899) (lf 98966515908636) (lf 1269899) (lf 1269899)) (node (lf 8523341871) (lf 1130484879725854732) (lf 8523341871) (lf 8523341871)) (node (lf 1827037) (lf 7674593210272011567118) (lf 1827037) (lf 1827037)) (lf 9298276040563618513108)) (node (node (lf 1908901) (lf 116560447045686) (lf 1908901) (lf 1908901)) (node (lf 57729796874309) (lf 11141341222) (lf 57729796874309) (lf 57729796874309)) (node (lf 1892581) (lf 8560117993903508357140) (lf 1892581) (lf 1892581)) (lf 1121531563521802424))) (node (node (node (lf 13356032135) (lf 3326245) (lf 13356032135) (lf 13356032135)) (node (lf 101716973740197) (lf 116559775957036) (lf 101716973740197) (lf 101716973740197)) (node (lf 132505178579145) (lf 8707529810309797806088) (lf 132505178579145) (lf 132505178579145)) (node (lf 15906726091) (lf 7969876235535350530084) (lf 15906726091) (lf 15906726091))) (node (node (lf 7748434236364146507923) (lf 3228003) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 499755) (lf 116561655005256) (lf 499755) (lf 499755)) (node (lf 135804116164759) (lf 7969876222341210996748) (lf 135804116164759) (lf 135804116164759)) (node (lf 1657386792527921232) (lf 135253084520516) (lf 1657386792527921232) (lf 1657386792527921232))) (node (node (lf 10671546511) (lf 105563719991326) (lf 10671546511) (lf 10671546511)) (node (lf 175926223028280) (lf 1130517865209397262) (lf 175926223028280) (lf 175926223028280)) (node (lf 8389402717) (lf 7674728318260832927758) (lf 8389402717) (lf 8389402717)) (lf 69826975031351)) (node (node (lf 1417261) (lf 1638472) (lf 1417261) (lf 1417261)) (node (lf 128107668906183) (lf 1130533261996294212) (lf 128107668906183) (lf 128107668906183)) (node (lf 7852564517) (lf 129752305074196) (lf 7852564517) (lf 7852564517)) (lf 1139548161054703804)))) (node (node (node (node (lf 1138823) (lf 3293443) (lf 1138823) (lf 1138823)) (node (lf 25841409253391) (lf 2064508) (lf 25841409253391) (lf 25841409253391)) (node (lf 13758980235) (lf 13959651408) (lf 13758980235) (lf 13758980235)) (node (lf 7449927719) (lf 9076545764274534137878) (lf 7449927719) (lf 7449927719))) (node (node (lf 1155085) (lf 3506491) (lf 1155085) (lf 1155085)) (node (lf 31339772698647) (lf 7084369478396991160372) (lf 31339772698647) (lf 31339772698647)) (node (lf 46734814781461) (lf 8560172030501967134728) (lf 46734814781461) (lf 46734814781461)) (node (lf 139104127639725) (lf 130852890460196) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 954862087519248516) (lf 3228021) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 4362575917) (lf 138552693194836) (lf 4362575917) (lf 4362575917)) (node (lf 66526426865737) (lf 8559955861018387841038) (lf 66526426865737) (lf 66526426865737)) (node (lf 66528306159669) (lf 9003074071839315427408) (lf 66528306159669) (lf 66528306159669))) (node (node (lf 12148121765) (lf 138550008840236) (lf 12148121765) (lf 12148121765)) (node (lf 1026937276964839556) (lf 1130511268676403222) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 8523620447) (lf 8560262105793049591822) (lf 8523620447) (lf 8523620447)) (lf 9150697582724241866934))) (node (node (node (lf 10000343173) (lf 3293453) (lf 10000343173) (lf 10000343173)) (node (lf 131403384938639) (lf 94568469331996) (lf 131403384938639) (lf 131403384938639)) (node (lf 114912724082829) (lf 15570526312) (lf 114912724082829) (lf 114912724082829)) (node (lf 66528037642343) (lf 9076689879462610255894) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 918828892453707908) (lf 3260743) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 135801968418983) (lf 105565330604086) (lf 135801968418983) (lf 135801968418983)) (node (lf 134705007206597) (lf 8707908112678497615880) (lf 134705007206597) (lf 134705007206597)) (node (lf 9298226494919463764140) (lf 7969930289725995352120) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 963857191810515078) (lf 3441021) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 16980091053) (lf 972862740790706184) (lf 16980091053) (lf 16980091053)) (node (lf 1008925627905638600) (lf 7231862345302922264590) (lf 1008925627905638600) (lf 1008925627905638600)) (node (lf 139104664576181) (lf 130857722298476) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 100617059360903) (lf 109963242962996) (lf 100617059360903) (lf 100617059360903)) (node (lf 1646665) (lf 11007123492) (lf 1646665) (lf 1646665)) (node (lf 1585320401323098192) (lf 7969669061156398088212) (lf 1585320401323098192) (lf 1585320401323098192)) (lf 136905775554793))) (node (node (node (lf 2617434119) (lf 3490077) (lf 2617434119) (lf 2617434119)) (node (lf 12148170899) (lf 131951999451166) (lf 12148170899) (lf 12148170899)) (node (lf 8707854109071898083468) (lf 7674476113383164837896) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 16175145189) (lf 6789149506826970382372) (lf 16175145189) (lf 16175145189))) (node (node (lf 149538950201356) (lf 3359067) (lf 149538950201356) (lf 149538950201356)) (node (lf 1405189058262908980) (lf 9150666024534118629430) (lf 1405189058262908980) (lf 1405189058262908980)) (node (lf 103366625961301253300994070) (lf 9076464693983683182604) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 1144046262788374758) (lf 8707800059272789360708) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 10478164998020038606860) (lf 112160655638556) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 17114341567) (lf 1130533258238197772) (lf 17114341567) (lf 17114341567)) (node (lf 1810587) (lf 8781397854696597929998) (lf 1810587) (lf 1810587)) (lf 9298262528114529304756)) (node (node (lf 1908873) (lf 139650191573046) (lf 1908873) (lf 1908873)) (node (lf 57729259970569) (lf 1130517868027969592) (lf 57729259970569) (lf 57729259970569)) (node (lf 1990887) (lf 107762072190996) (lf 1990887) (lf 1990887)) (lf 1024123))) (node (node (node (lf 4899020805) (lf 3309863) (lf 4899020805) (lf 4899020805)) (node (lf 134702322573477) (lf 139649520484396) (lf 134702322573477) (lf 134702322573477)) (node (lf 131955422757064) (lf 8707538817509052563464) (lf 131955422757064) (lf 131955422757064)) (node (lf 15772246187) (lf 8560181053094384680996) (lf 15772246187) (lf 15772246187))) (node (node (lf 10182981046450943836164) (lf 3211625) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 1564861) (lf 139651399532616) (lf 1564861) (lf 1564861)) (node (lf 135804116066455) (lf 8560226075896518934540) (lf 135804116066455) (lf 135804116066455)) (node (lf 16175194321) (lf 114362497499206) (lf 16175194321) (lf 16175194321))) (node (node (lf 14966579343) (lf 117658348077086) (lf 14966579343) (lf 14966579343)) (node (lf 1581241) (lf 1130485979774369812) (lf 1581241) (lf 1581241)) (node (lf 6241820701) (lf 9076680867865308987406) (lf 6241820701) (lf 6241820701)) (lf 136905775538359)) (node (node (lf 11068532865973856059404) (lf 131954818023496) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 128107132035269) (lf 16845930564) (lf 128107132035269) (lf 128107132035269)) (node (lf 15638241477) (lf 6789140491931134230550) (lf 15638241477) (lf 15638241477)) (lf 2089087)))) (node (node (node (node (lf 1089541) (lf 3449251) (lf 1089541) (lf 1089541)) (node (lf 11142328842320922066958) (lf 136353669906516) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 59928551710789) (lf 1130533263338471512) (lf 59928551710789) (lf 59928551710789)) (node (lf 16040927463) (lf 7969822184643240591382) (lf 16040927463) (lf 16040927463))) (node (node (lf 5167751181) (lf 3440961) (lf 5167751181) (lf 5167751181)) (node (lf 65424633258007) (lf 9150404814656219037748) (lf 65424633258007) (lf 65424633258007)) (node (lf 64327403610133) (lf 7674737322161552801800) (lf 64327403610133) (lf 64327403610133)) (node (lf 132507057823917) (lf 108862791794726) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 10256632915856606773254) (lf 3162487) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 4094074909) (lf 139654083887216) (lf 4094074909) (lf 4094074909)) (node (lf 12691900407449987498056) (lf 6789077437138304417806) (lf 12691900407449987498056) (lf 12691900407449987498056)) (node (lf 68727597867061) (lf 135253889826896) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 99517413499013) (lf 105564793733166) (lf 99517413499013) (lf 99517413499013)) (node (lf 1468229558448218118) (lf 1130533258909286422) (lf 1468229558448218118) (lf 1468229558448218118)) (node (lf 8523603999) (lf 118756785979406) (lf 8523603999) (lf 8523603999)) (lf 66528440393833))) (node (node (node (lf 13221601413) (lf 3522833) (lf 13221601413) (lf 13221601413)) (node (lf 16174669997) (lf 9298077833243826683932) (lf 16174669997) (lf 16174669997)) (node (lf 121510062301381) (lf 15838961772) (lf 121510062301381) (lf 121510062301381)) (node (lf 108807751488355205487820872) (lf 9076734915458884042774) (lf 108807751488355205487820872) (lf 108807751488355205487820872))) (node (node (lf 3154370575) (lf 3391821) (lf 3154370575) (lf 3154370575)) (node (lf 135801968320663) (lf 8855337975369133785142) (lf 135801968320663) (lf 135801968320663)) (node (lf 8117540287063797563540) (lf 9003074032256896827400) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 62129856897071) (lf 9076734934150581715000) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 7896026205551422750854) (lf 3359103) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 4362592311) (lf 1130533257969762312) (lf 4362592311) (lf 4362592311)) (node (lf 1117015867454554312) (lf 8560027918612425900046) (lf 1117015867454554312) (lf 1117015867454554312)) (lf 139104933028021)) (node (node (lf 1515687) (lf 131953475846196) (lf 1515687) (lf 1515687)) (node (lf 40136939708425) (lf 1130512369261789222) (lf 40136939708425) (lf 40136939708425)) (node (lf 15101305049) (lf 82473304375316) (lf 15101305049) (lf 15101305049)) (lf 136905775456441))) (node (node (node (lf 10134560903) (lf 3440927) (lf 10134560903) (lf 10134560903)) (node (lf 16308920467) (lf 98967589650476) (lf 16308920467) (lf 16308920467)) (node (lf 62128917192781) (lf 5460875831733246869512) (lf 62128917192781) (lf 62128917192781)) (node (lf 136905372803273) (lf 7305739405685070168100) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 1543675923) (lf 3375457) (lf 1543675923) (lf 1543675923)) (node (lf 12416639157) (lf 112163071557696) (lf 12416639157) (lf 12416639157)) (node (lf 119311441748119) (lf 8560027917512914272268) (lf 119311441748119) (lf 119311441748119)) (node (lf 1144045712696983726) (lf 8707836088069808390212) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 14832345237) (lf 123155772080156) (lf 14832345237) (lf 14832345237)) (node (lf 12819226783) (lf 16845471756) (lf 12819226783) (lf 12819226783)) (node (lf 1728715) (lf 7231952417295469838350) (lf 1728715) (lf 1728715)) (lf 66528440377399)) (node (node (lf 3020251147) (lf 116561118134336) (lf 3020251147) (lf 3020251147)) (node (lf 57730333745161) (lf 1130534360702631992) (lf 57730333745161) (lf 57730333745161)) (node (lf 7315726437) (lf 8707800032884510294036) (lf 7315726437) (lf 7315726437)) (lf 2056435))) (node (node (node (lf 109960357789828) (lf 3457325) (lf 109960357789828) (lf 109960357789828)) (node (lf 134702859460773) (lf 7379517380278345973806) (lf 134702859460773) (lf 134702859460773)) (node (lf 1728595) (lf 8707601867903835865096) (lf 1728595) (lf 1728595)) (node (lf 62129722662989) (lf 114360215797796) (lf 62129722662989) (lf 62129722662989))) (node (node (lf 10182981059645553156100) (lf 3178861) (lf 10182981059645553156100) (lf 10182981059645553156100)) (node (lf 1564851) (lf 9298276015816687157320) (lf 1564851) (lf 1564851)) (node (lf 9076770979996205891734) (lf 9076770938758344933388) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 1990771) (lf 129755660517446) (lf 1990771) (lf 1990771))) (node (node (lf 15100797085) (lf 139648580960286) (lf 15100797085) (lf 15100797085)) (node (lf 11953940565910847266820) (lf 1130517865612050452) (lf 11953940565910847266820) (lf 11953940565910847266820)) (node (lf 15101305045) (lf 8560181040999756775438) (lf 15101305045) (lf 15101305045)) (lf 136905775440087)) (node (node (lf 15906218155) (lf 1671244) (lf 15906218155) (lf 15906218155)) (node (lf 128106595131529) (lf 1130534361642156102) (lf 128106595131529) (lf 128106595131529)) (node (lf 15906676901) (lf 8560027923010472411158) (lf 15906676901) (lf 15906676901)) (lf 140204310388959)))) (node (node (node (node (lf 4630585349) (lf 3383707) (lf 4630585349) (lf 4630585349)) (node (lf 11745452175) (lf 136353804124246) (lf 11745452175) (lf 11745452175)) (node (lf 59928820162573) (lf 14496235547) (lf 59928820162573) (lf 59928820162573)) (node (lf 16577847527) (lf 7969876227838769135638) (lf 16577847527) (lf 16577847527))) (node (node (lf 112710479093899) (lf 3547567) (lf 112710479093899) (lf 112710479093899)) (node (lf 101717107957911) (lf 9150449850652492824628) (lf 101717107957911) (lf 101717107957911)) (node (lf 102762974726246480931749908) (lf 7969930263337716285448) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 139104127590605) (lf 8707836071577133973542) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 10256777044239291965446) (lf 3342711) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 8389107741) (lf 1130484879457419272) (lf 8389107741) (lf 8389107741)) (node (lf 136903762043093) (lf 7969669057857863204878) (lf 136903762043093) (lf 136903762043093)) (node (lf 68727329169461) (lf 130856380121176) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 1324114368627269638) (lf 116559910174766) (lf 1324114368627269638) (lf 1324114368627269638)) (node (lf 118210990497927) (lf 10403102742) (lf 118210990497927) (lf 118210990497927)) (node (lf 17114587351) (lf 9076870019049658892302) (lf 17114587351) (lf 17114587351)) (lf 66528440295481))) (node (node (node (lf 1105927) (lf 3277077) (lf 1105927) (lf 1105927)) (node (lf 1581229) (lf 139648446742556) (lf 1581229) (lf 1581229)) (node (lf 130306960629957) (lf 15972810779) (lf 130306960629957) (lf 130306960629957)) (node (lf 13282196226605860044872) (lf 9076770944255903072278) (lf 13282196226605860044872) (lf 13282196226605860044872))) (node (node (lf 86871016292486) (lf 3211601) (lf 86871016292486) (lf 86871016292486)) (node (lf 9076626847213796245654) (lf 112162400469046) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 9003002018649834291348) (lf 135249057988616) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 110621361578709332567834670) (lf 134152767569976) (lf 110621361578709332567834670) (lf 110621361578709332567834670))) (node (node (lf 221195) (lf 3539327) (lf 221195) (lf 221195)) (node (lf 4228309039) (lf 9127026696) (lf 4228309039) (lf 4228309039)) (node (lf 778315) (lf 90169483231246) (lf 778315) (lf 778315)) (lf 139104664461525)) (node (node (lf 15637880999) (lf 105565330604086) (lf 15637880999) (lf 15637880999)) (node (lf 57730333745223) (lf 1130533259983028262) (lf 57730333745223) (lf 57730333745223)) (node (lf 843877) (lf 9076536755975767752724) (lf 843877) (lf 843877)) (lf 136905641107641))) (node (node (node (lf 11208351879) (lf 3195173) (lf 11208351879) (lf 11208351879)) (node (lf 64325255864357) (lf 100067101294636) (lf 64325255864357) (lf 64325255864357)) (node (lf 7583965257) (lf 8707502788712033533960) (lf 7583965257) (lf 7583965257)) (node (lf 9150666052579048063176) (lf 9002839860469435924516) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 14161191059) (lf 3514795) (lf 14161191059) (lf 14161191059)) (node (lf 136902151184565) (lf 138551351017536) (lf 136902151184565) (lf 136902151184565)) (node (lf 119311441649815) (lf 91268860657676) (lf 119311441649815) (lf 119311441649815)) (node (lf 62129856913489) (lf 127556503011396) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 1302559) (lf 139648446742556) (lf 1302559) (lf 1302559)) (node (lf 1441187619047702584) (lf 1130511268139532302) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 9224371956932425629850) (lf 8560117990604973473806) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 69826975260759)) (node (node (lf 15772000427) (lf 136352327729216) (lf 15772000427) (lf 15772000427)) (node (lf 110514274869385) (lf 1130512371275055172) (lf 110514274869385) (lf 110514274869385)) (node (lf 7852630117) (lf 118757188632596) (lf 7852630117) (lf 7852630117)) (lf 14020088513050675347516))) (node (node (node (lf 5033287691) (lf 3506479) (lf 5033287691) (lf 5033287691)) (node (lf 9002857885867424759972) (lf 9298023799943902789678) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 14295916691) (lf 8707610875103090622472) (lf 14295916691) (lf 14295916691)) (node (lf 68726792429613) (lf 118758262374436) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 99516339626117) (lf 3285391) (lf 99516339626117) (lf 99516339626117)) (node (lf 1466539) (lf 131955086458956) (lf 1466539) (lf 1466539)) (node (lf 53332287348821) (lf 127552744914956) (lf 53332287348821) (lf 53332287348821)) (node (lf 16577896691) (lf 8560262142076933308496) (lf 16577896691) (lf 16577896691))) (node (node (lf 15033680028) (lf 105564659515436) (lf 15033680028) (lf 15033680028)) (node (lf 112713432342661) (lf 1071941933398343700) (lf 112713432342661) (lf 112713432342661)) (node (lf 14832804045) (lf 108861181181966) (lf 14832804045) (lf 14832804045)) (lf 140204310421687)) (node (node (lf 15906218149) (lf 136353133035596) (lf 15906218149) (lf 15906218149)) (node (lf 8560262142083443769540) (lf 16845946950) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 9003074085041038983332) (lf 7231871356900223533078) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 1148555360443547838))))))
set_option maxRecDepth 524288 in
private def p30246 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x20fe1ec83a8907b17f401e838a8d7f182c2eb86db0cc618f4476880711c623ec2e287610d7d088e144806d00860114023803f04463fd47168371019a023c0218045008200fc7d88e031a2a0304044883d1c0a16ec1f0847308da0914379844d0b0e060a41ec045007e3ec402180cd1c063fbc70385db00da000441e8dfd06de20fc70586210dde1b4412386650386079c7048ded084634360c48f9306e9220646a88a6907b010c02280411a2a00fc0668e0301820224009800b018605bc7f78e0717162e2403687a9107a36a46868e0b0c421bbc1d686d10982199470484231f9a2204707848909c604240ab855e907b0114021803f019a380c7f78e070f5201b424a80ef107a13047058ffb8c420eb27fac223051201b40228047008200fc7fe8ffb1a8a06cc31386230c3a06d40db8d7d1af635dc6988ff51ab13ff60b3812d002602f27fdc289044600fc7ea8fb11fd53fe60ba82469c5b38040d986270c4618740da81b71c5e38b47148df31fea3852077c495000a00040774ff7924e217a7fac79f1fcd3eae0b380c29a1f03340368041044e08946c38d81037606d40db8d831a663fd46ad4223851208e4066806d008601140238041007e088c7ee8d0f1fde38347d58d151a42347c1138d25036a06dc6898ff51a2d3eae0218045045608947058e07107e3812706c5bb07c23f6a41fc06d0086011441f8da91a1a37f47068fe7038637b2706c7950f460b8c13a8e0c9a1b01b402180450f5220f47d58fe70926108c6f68e0d1c1200e42fb81ff04f6066a41fc6030bb601b40218045000a000424a883d06ee37f445188a510162034477883f0c7a03cc3ca825b05c5088e1448371019a0114023804100d600fc7ea82231ae6351c31483a9075a06ec26f8408844700fc1448fd5008a011c0208d0d1a8a089c6bd8ff70b763f6c1fc82231aee342406d81331ff23f5a111c289007e3f546868041008e01146a282231faf06dc6ac4223808e010401f82891faa343411c80451a8a089c6bd8ff707f235dc2dd8181030608741118b6316c23fe409980e106120cb4022804700823514036823b036a3fc47eb8d309ff3011402380411a8a01b42708d7d0f3e3f9c0da8d309fef011402380411a8a01b46ba81bb036a06dc6bb8d311ab23fd63d48fe69a1b00fc6868fd389be0f841d34d0d807e0a247ea823900da01046868fea9b271054211863d1a9a23c4379880d08e223342d285169a1b00fc7f782891faa089c3148d0d075a3f0c11d8233036a06dc2778ff11fea3f4c6c98d5d1b2a1e7c7d54ff59a6e357c7cb8ff3858e27527f8c415012a025c238817712853fbe1f18fed8c360ea27f5c04500823552686c03f1faa18a41d483ad07c608cc0db84ef1a1a025c4c24fe9807209ec0864fd582ce3f527f3c6030bb600047d58fe58c7a219e04b88f50312204e40988669fc7051c0464fd984460874184483d8002176c30187a9107934d62ed883d8c7a3e341bb40ef8a2a22044658927012a20f40774d0f9a3608947004d0d836a089c6878fd31aba34347eb8d349a1f3f646af8fd71a1d3f4e7e68d9f1fa635827f0c8ff11993f7e04480be9fbb34741128e029fb708ec2394fd9844a06d40dd8d369faf09747cb4fbf84de17ec381874e826f004c09b48539f7e214a40fc81f10a51f763e787dc9fab02fc009812c9fa71ea47d54fd19c2208946944fcf8cca1b3a7e6c79d0c0a3e3a7e5c2251a313f263ea81b30c46189c4014fc78c520ea27e2c0e102593f0e06d812c9f8305240c14fbf9272235a7dec10101f600527ddc5d10e913ee62bf84b69f6f18941d64fb59f3216aa7d9c62907593ec631481b29f5f228c49388869f5b15e42328446905b246c4164fab8c063e3a7d4c8ff107d23e648d88f89f4f1bfc3a34fa58af2111a7d1c57b1f430cac7cfc7d30fd53e7649388a2918b24e44624f9b9092236243ac92d10e9207e40f88d70b553e667a788d8918f205c4634f97800217a41ba8f9583163e4e45388d510c9220600083730a2a228c49388ca90972204491884a9f2319743e547fd8faa1ff27c7c0010bb60dd431e8f8d9146249c4774f8b8286051c05f4f898e2e0c643f04f878cca1aa2480c9010dc53e164408923125d3e0e30c865e9f03171c3c54f7f8b9e17443674f7d8b8e172436749379e7624ca482c61f0f15240649b89391201206640c89049ecb0c6c7b24f7b9e8624a27b7c3171edd3de638b89ae9eef0b0c7bac2ff04613dce207855e9ee31f4c19786a50fd93d763e78f5c9edf1f3c2ba87170fc10a7619b829c9edb2254424c92d109120d67af83609037206c41a4f6b885e157a7b4c47909a13d9e310806507513d962ba867b0fc53d8e0ed832706113d8609c857502993d7e7a78894853b092c14e4f5d8aea1f827adc5f907193d6642e8f57924a21a2369c6d30b9a1b52061c0c3001e031244ec93f06c2207640e889c9eab201c47185c490fb241c43e487b927221ea7a9c47b09713d460c881d292071b8c3f189031e9f24b44954f4d80aa02fa7a5c13b06760d940b28f4991263d1e49c88529e8b24f442dc8df10b53d0e49c89369e830d9479fc9371272224a79ec31102720d94049889b029e3cee40d884e9e7304e4049814f06d3033c424892d10610d9e1b482e506cd3cde09c8569062205322d7c40d088916b62d785390b59) (ReplayFast.packedGroup 6 0xa9e04682a7008a011c74b42a7811a011c020803f122e2d8c6bd82270c4606ec0d98d77054e0adc6ac8d7d0c0a1e7c69a4b63811a011c0208917007e34cc5b181bb1aee352415382b71a8535260dd8d770366189c0db8d439afa1e7c6ac4b63834634cc04680470082245c111806d037606d40db8239046635dc6988d59137e25f43d482cd012e35d47cb8b631ac934ce04680470082245c69981bb1aee180c69ac047008206ec6bb822300da00040da81b71a6235642ee863d11de23c4405880d10be22240c482d103ce07a41ae82470de635e2699c1a3011a011c0208917044601b44e589c10cba06d411d82331aee34c44e4897d1fce1b6c04b8d651af210e44e14917807e201e0b38225018913ae4428889100e203448b88f10ed2170431e408d819a011404684eb1d39233600980be8d7f06042be817c89d702340228041007e13ac35f87951a6623346a58d351a9216ec1f085349a6b1e543ce87a90f46354c6a08d510c4a1bfc155878e9a67137c2778d491aa61e843ce8d41039a352a5adc0011a691afe0468041008a13ac01f8d33119a352c5ad8b5d00da37b41d68d430b8e173430086211f1e353c20a84231fce353435f8d2a9a6713ac0228041011a13bc6a984df1a9213045ad8b5d00da00fc7f78ded1a96350c30285db1b263f32275c08d008a00fc0b38fab1f1602fc7ef8013025e13ac2728bc90abe16e45b2c2390301253612a8308919b0f8c36ac61b07550ab612682ba811b03340368041007e000431482ad011a0a9c15b8b65037606d446684df07560f6c36a8d5b1b16360c6998d670f3e357a36ac1670daa02f2466cb65036a06ec04682b7054e0ab4066806d008200044668fab1ab6362c6c18d330c0a177431e88ef1016217c0c5818904b6097c12e80971b12342c7c780db129a359a6abc03b0219343e189836496cb068c046494d807612cc08648cd919a3abc758879d1d6d23364668eff0f423c22466c7a90f3e3c0a433cff7110d02361568223019a01b40478041007e3ec41128227043a06ec0da81b7047608cc5b28d5b1b0e360c69989c1139225f436d80971b0a270c4338d6707b610c41bf8d81011a3fcc00a80db1a15219e156803f1f6218a468784df07591b56009812e86db249447642b3891220344668514855b01b402086d516c218a44a6803f1f620a9c0dd81b5055a0acc15b80011fa60ea41d683d909d613940948d5716be35ac6b48d6f1a5e1ea41b686050bba1f2c31e886713fd1b56314803f0daa0eb26afc5db0c0a3f947c74d098bd2000424a825d06ee3ebc1674b8981b604ca36ac4ef09be13ac4a6862900da010401f8fef16c23ec415382b3036a1f2c36a8a0d1712363c3cf8d5c97131e843ce8d5e86db11940c0817f06da08fc0a085870612157c337808b03c91b566cd8b691b2a34f46b087ff0f523f9c6cf86ef0da92d8611181a31389200e3ea8802929b08947d5483f91fe222235fc6f303fe1aaa111c289019a01b40218045008e010401f80010446253435f8e271a36387470082250366171c2e686010c4e18740da81b71c5e38a46f98e150bba1e7c31e88ef1016217c0c481e703d2342471546bf8512010c0228041007e1afc7018fdd1f611afe1448043008a010401f883f1bfe2e2468a8b8b07b20e9c6b683a90b8e18843128e0b1c1e37f470486bf018a03040b7800b01123f5235fc045008600fc7f78e0700da083435f879d1c1a381241fc043008200fc3148fb1107e3f2a4a6c289019a01140238041007e25345b08d731d2a08947fe4b61929a2d840228047008236a46a24fd78de611c27eac38d1f8b11ec2af4b61929a088c144806d008e010401f800116c206cc2e385cd0c02189c30e8fab1aca35f46bb81b5036e34c46ac85dd0f3e18f4477880b10be06240f381e91af2342621c86f30d552d864a68223011e011c0208da91aca010402382271af60a2401f8b631aea2d8409980db1a1206dc7fa8d5896c301040238b6305122d847eb4b6387da16ec7ed4b618082011c1138d7b043a2d8401f8d7516c6155c071808d002a00ec7fa8d0896c700fc023804116c22d8c7e28fd5037635da7e2c5b30b423f140c0836d1fb13f5602080471aea00fc7ea82271af62d8c5b0806d0abe10ac11d81b51fea11c46988d091a8e3f0c06d803b04b605dc0834ff580da011c02081bb036a35dc6988ff384ba351a7eac5b9086e08ec2384da9851200fc7ea4d478002180c3d485dd1b5125361118289019a0114020803f129a3ec47f98fab1a8d3fce1448fb11f56350c5ae8b5b1bdb0f641d483a70b8e173427584e51ada157c215841300160e2a6b6c5b9086e11b24a6c223051203340368045008200fc6b6894d1faa351a4a6c08f1faa350c5ae8b5b07b208ec1198ded13de26040498097129a279421c8d4d0cf607a44f98d2b066217f401e819b02ba09ec3f64e2d87ba3fb26fec4390de611ba6b6c223019a01b402086291ada089c11281bb036a06dc6c38d671ab6360c69985dd0c0608e4020803f00020ea41ed8d810f5237f26b6c289007e18a411180411faa06ec1d48d6d07b235aa6b6c289007e18a4020806d04463f540db81b50472089c0008e0d07520f646b48d6d1aae34bc3d486030bba37f631e88ef1016217c7f9818a922720444894ded8b7210dc23a4da98c7a062c471cff711dd)) (q (ReplayFast.packedGroup 6 0x40ae0238070a053059c6d65027808a01c2812c8a3124e208c038501588860e2a220c4410866157a6b7c5ef2029138e271855e854f18641f382a691f735bc47d5023810e0792810c76b0ba50ad60238610855f0abc15a8308923f224448f4913924e23942e248a79226229a80fc081018140760198153010607d4053501b82a6042280cc0451b53184c6d450178cca1aaa80ac3dd0cbd404e00f8376a0231994368500f8dd2185c368500d89820a240994fcf8dd23f3a7d7cfaf0d4d402e4248854a013078c1845007803e13e2802c61305320682800c03b2001400e30a81a0a0030fcc1c64fff91623f7c0cf46118c2213141cc4ffd81ae045a47ac8f510e13fd614787a504c2351c7114ff3801217e4254838c9fe3054c0048011095604227f3c20103ea0c227f2cf9d11593f7e46a886e9fbb154c2224fdb840a110c0554fd98bae18f27ebc61f0f26136e2e886d689af136c26b855e9fab3f1c31e4fcd8c7a3f2e1cb8fc79abe23b27d7c5d10e8d13e62f2849306ed05560aa874a89ef13dc2a884f89f57019c7e34f9788f613d27c7c6ff0bf2174a7c5c49506ed3ade2fc84a91ad93ad6021811d000601c2759c2991c4523d644888f50c713a561b7817c82330e6408c8845115d38fe30884cd073138ee707804711e601c4413c8d5104d0b06312805b07550afe15f82f7058138be14881a11afa18fa715c009025d38a60cf8d8700e1388e304804f0341388606b828f0342387e08e8e1d90da211647f88449c3301841d4428783220414141c28705e20a0a70bc4dd0749296e189830d061e296a09ac54d0a8e0d543ff4131826a004409847518eea088a3a5c0db020d1ac63a885cb0e951ab635885c90d5938562328579089d24c63e78571012e346434081ef126221de48388769c27282c22d89f690f3227c43c4e0f8c0e18f2706c1d50431382e2fe819a894b12942af4e098102029a703c6ff0e91381637f8e038bf21d22152c2a505420c226ffc5fd033603e40818015013e0e3a6fec351057137e606d812e9bef17d422186b09beb3ac475a86db1d6537ce44888f49be3008c0f481889bdf036c0864ded82060a026dac08101551e4638382588f1b1e342e787909b67189c0d94db181820774040820a924715dc2bc838e9107248c44149cf8eba1d644e74daf8f161e2415b84f288fb11f4385490d924e24326d6c081017d36ae0ee80149b530a440d04da78c2a0e5a6cfc0530731366e431891191fe24426cac24d0611364e31185d29b0f3d5c410485f90be249c4114d7d9eae23b26bdcd5f117935e64558d6f924a2082466c0111199240e3e789029adb0fd46b5c031071935a62e987d70e0a157a497c3f30cbd24ae16589cc92430ce41b048159256205446c85a88f5724bc3d58817902e24823efc3130fbd359e2b387dc9acb21746afc92511551f7e3e787de9aa3015c03b4d4f8c2e197a380c7d70e0135362ed83c706e91c06380855e9a9709742ee8027031535262ed83cb0c79351e1678869124a22126a1c7430fd134d606d8108815f168c1ad8800815b02b400580ae96c32d842d44d338afe0dec2234d1f8faa167c3c287fe9a1f0ce4687472d8e7e1cb42e94d19863a1a043f14d098626159c2c68b638b562d861b28b5b91ba237c44d47eb8faa0d3c2cd87ff0c3e0c942bd87eb0a7b199408744298b362222212c4250a7a10a248bc7d30b021cd43f648c78ae219e448148898faa0d3c400485789a2231c42b48418b0a1faa087c7d30fd21fac37f85f30ba5042e085800d021d202e01d83889013001c4058808902319ac20944af80ca12ba406c7d50ed61ffc2a8870a900f16ac3fa84eb9e86235a257c4ef1f6d0ace2f78386811b17740c4406d811a010c03680471c61088e1aa87fc80db0234066804300da38e2077c4ad0a610316408884080db0114036808d00863842036c08d008600fc314806d037606dc406406d856618a4046806d0086010401f88891f6206ec0628d251a421bbc48b83ad07521b443c283e107b219946938d1f1a32348c2118fcc818b00fc3148041008602341598889036e06d40dd8fb1044601b41d683a9018a030426083e107b205b40b7800b0026021c40384af09d636ac70980ef1c2d13ae25784eb1bee38ec7108d091b6113ae25784c116b637d471f84eb1b5d2d6e26082bd095e0bc45ad8df11c4636b4275c60509d609741674b5b811e03bc6d98db50dde3f347f886d10cca082a48bc6ef0da5222611282271a490ace314808d008600fc0dd81b7056620361d483e11c8a386c3d48e4085672d840db81b503760234111806d0086010400082b31a42344c68b86030bba18f447788f11016203442f888903120b440f381e906ba091c3798d22856700fc31481b7036a06ec046806d00860ea41ec82b31c2638647f38dee856700fc5b080c10026002c062816f02da18a41d483d907c20eb40db81b503763ec4046822300da010c1598df71c7638846848db1095e201e3bd8a0c895f0af427a824d08f60432159c4c1011a01b402182b31c3e3f9c6fa42b38c06201c2578df10bba351c31e825b11e20acc08644af8c062d6c257848902ee0422403c8071b5a3fcc6f8480781de3f9c6d344af8c063e3c7f3841508463f5c6fc42a789ba0eaa046c0cd008a011c020803f011a0a9c6b988071d29128e25184af0abd) (ReplayFast.packedGroup 6 0x1e8c1588e5f02aa40741844d2d9cb6182472c8e551b7242b444f907f0c4a22843ca87a31eae397c0d086ff05121e3a695ce891ca6012c6958e670bb624b42578e7c9a57182402587a91cd6176c66a907f125a0a2409980db095e36fa689c15b20e1341e73b80c919b533562ed87a920f103f607e80e699a717643d2863c8c8317941bb42c189560e32016c9e71cee33540168d2b00b236bc0e0909c805b00b466a8d131cee19041608f7719a640046838eb71a760744696828320590b0684e8d3720f6016c16090a10c123adc69e8d391a760a643cb86df0bb223d47114cd5839e3352714c5ef071533560e58cd499af182430a8e6e99ab39dc7ff909f0c8240d475b8cd7006201dc0648cd51fe20a0c8168e2e99af3a141dd8e7299ab335c1dd8cd48c8339dc32081cf1c511906320908f8062423a857c28f20d142b672a8db91cb63964730907ea153093c07350478c321ebc8234e3b896e155c22346d58bb624b2320ce3b00b61b548548e67078e39e231fc6410b7e18fa855c4b31eb53ffe02d83a69cc33ffc730879d1cb534663cf8d189eef016c36a4d4d8b4605ca698c40f1fc52e9e5d38ba90abd34be1a88f76805b073c0164cd39a620ec4697402d9aa200b40188017001a015c73b8133051242b46698d371a62330c6978d4d11423d5c80181b91a55334e8568e7700ae3544018802d001a04cc14490ab215e41a406481b919a542be0648cd4a15b015c1d350ab874e40d681a8e6f078e3992854c3d1078a39a2853c085086620424f5c50713d542963038396a147176c31d50a18c420eaa84fce5b0776395a84ecd37077634c283dcd37078e34ba834cda720b73f7c8014d4d883a3532820c7cd0dfe1f2a81ac3bb076239a2816c26113653ffe3d087a91d0d3e2e32987b50f761c2c2e94f89871612f27b2cf7f0f11353e7be8d4e9e733d3c4694e299c5239b41dd8e789c7738ec73683b11ccd38ee1e283b91cc938be6de83bb1b7538a61e883b91cdd36be31483aa9a87189c6d7411980a2046268cc6091c5d24e60228e2892630f0c71d48c78f9e231a497c31b1e7124b6304907a924b18347ff491d808a415a48dc31d1261241e1df906891ff011482d48eb809e40d2474c0532059239e029904091bf1f3c68c48dd8fa6350a3f5c7eb085123562f7892e829b04e40a64165827605920a7c139029d054609c8150829704e40a5429d858e0a720b1c13b02c51fc63e887f08fe71f443f948d38f9e3d92468c7cf1f111f863e787e08fc71f3c3f147f58fa21fd244fc3cb1f15214644f8850906f227c41b48b991be2372448c8df117120a64488828901f235440748b191aa22c2417c8d5105d20ce4838832900b24b440242ed925a0bb245bc92d116d20e649c883881b324e406c48cf91fe2472205c91b0815001e49280068b8b23ac2e248b591d21712446c8e70b89151646985449073233c2a2480591a21512205c8b508150bb644682ec81b320e406c4007900a001a407c80f000d426e2e886a8a13318841d25045809a4112801c05320050ad61e082b488fb1f5c23e4df18bc637c26d3c0531b4d21063e988409fa701947e940e7828a039a385c7d70e151fee3ea87fa8fff1f543ff48018faa20020aec14102b919c63ec86708fd31f4c3f447e78fa61f9a3f2c7d30fc905ce0a181728fdb1f4c3f64f5d863e3d72493c625124d347e1aa8d1e815f1f540574fb180ce3ec27b8c5851ee1425e21d838a9fab0bfc17c82ba8727181c7ea839284f311ec278415584f2055283fc3cb20fd425637f8792a0f3182483c81a0a1270f7c1d44e1d809e40c470e8e22a12318941d4508f80b601da846c05b07513e2e0148f8aa11718841d4500d8c0a41e4759488f87d21374160486982be06021b6c60710d20db470742738bea09ca427c84f05da237c44748ab84b60432438c89110e121a643488ab034240341cc5089805e3542843c40f0895421600580c0a10735f431d508186ba0b4a83fc0291a923e347c5507d90e222444598396a0f71e7c6d490799afa18f283bcfc70c75385e3128e16a0eb126c46c88c1925a23027c5c5db1f1541ce00f8070a0e33f9c053506f8e02157c6fbc0e3090d12c61028df6894b12c4252506d8422067a82ac7bf20a941ae30490149fff41141088ffe9b67018c15b8db2a0d317643d18e0ea0cf006c0385065898e0e62831c4ab0a65418603083aca0bf199c2af4fb380ce3eca6f9cdf31051138e27484e2924f019427783aa91cb1b042e288fd124e2392710c04f1c41201e2c78806a0bb142c50b49198ed2244c48c505b84c21e6c82b50598bca126439150578522351c6d44e1f808e035c14c84cd1c3e400a82ac4a90a6540062f79000a0a71be43cd905190e21c8c4488914a09f059c097504d806201da800c4ab2001222e49c888b05d935be30d8d6ea097125401480f2a093088418450478dfe1e22822c60d072d410e2e886d0a0830a3c801503f805e01da48fc61b07d60ea225fc769123e21c225dc4bb0a9212fa465c053119540f63bd84f6a077172436850398aae154c2785037805a01da421c925108504de09b80bca06b16fc80ac28f034109ce01b901484d309cc1348308919718447ef8da89147125c39145199146125449388cb0a3140ce3318684a063035c08e502f82a605f2816c2991c7e400c7efcfdf1161))) (q (q (ReplayFast.packedGroup 6 0x3e6c2d451318ad2449c7cd85aaa25f16b4896c0cf106f20dc47046458c8a0e741ff512b8bf23d941c6912981460572173c5570aa613d20f8c16510a616a20f6c1f105ce07b2893c31b0126053a892c473045d448e7668ca1076e3baa890c3c9078e32ca88fced3192a0f5476f511d8b061cd488dc3310fd14466408855ea1d716248755117861e43b288ac5fb0335444e1ac91118ee6167c3ff510d83460afa55cc6c922192a4655c8aa505962a4255cc2cd058e2ae2887c59b221b0d64400510b9e7e1fca884c57b1f3d06160c281eaa20f159c468510583aa246a881c54909e944060ea867d013207ba87fc6b921fb0d242cb87f4a18f03a486350fb8ae21f8a87cc705090d43de38390a090ff216c43f50f5884e14fc2d350f390f60862878c5630a1a169a877c5fb0bee1fb224ec0e9093942c62c790b0a1db07540f750eb86623e7a46fc57111bd405e39b87e8916b17cc80b41af835e37f2407c80f116943a634b868b0ba5433e2c990cea1cf0cf43f950e586321c7c3f050e38af60cbc2cd83551f3e1ffc400868f021d435619790d4a1c31ae43fa50df849a0a0286ec5530895436e2fa838ca1b306a415c436186c2435e7af87e29f0b0c647c287e0a1ab15ec86250d38bf20e2a087c61f021d43467a187f4a19f1d643f950cd831e09fa865c8190dc9432623d84f2a18f1c3414049018d722402463c45b118d431634d8f9ea18709d435850c180ca3f0a480c9010fe92e8e30f8ba2a17f141c2d650bd86921fcc7a28164a17718941d24f859f0a09920a8c08f02a142e62b687150fc142de38a8f5ca16b3dec3f044a18942157a859c7670fe542c63ad87f2a15b092c445456b862a15ac04c80eb02a142ae312908c9c03104c2af4c7d895a1ac2636c065074d31ae7008c6d00a601446354c6d9c0231f40278c6c9c03010c02280471c0135e602283c10c2a01c46bc83989eef0fac7bb48679d06097c43350a78c2a067a850c0dd04b1427e80a83088367017c0d9509d82ce04de02e8136a09f0174827406d80da01c284bc35b0b461ffa5d6c45b175941f62cd87fe8c83018484544998932190283dc28920fa0682745c5fd07da3a2a83bc25b031541c63778470a0d737cc31e50438b9e410a834c88b11260d925d6cbad06e93fe62fe8ff8915717a445550658e06096281ac03707110b061ed82c0a03f17f401e838e9023021440850158cda0792806c5d10b921d327fcc03d07193f36005841289b31364269855e9c9f393c0c54fcb844a407a6ffcdff014d3e4e1ec8e8a9cd3180c36f8e689eff17bc1f78e8a9ecb00ec8554e8b806e425a738c5ef1ce138b60338e2c9d07097c7414e8780ca3fb2742c5e906e939ce30d8e729d07179c0c54e7d881a19c273dc24d0579219e43382ce9c9f393c0794e798b7611ca739c3e31c3139c61ee838a9cdf421403b4e6d898216ec29a4e69a0ee0e5a733c3751f1a18ea732c02904ba062a730c04f2029397e01583b50316238c7074e5d8a8e13d272dc5c7075139662f481891f260dda48fc05b123d395e02d8fec9cab3fdc0c54e5180aa01da727cfa910c538be009810c9b7f08ac80f48ab80560ddc0c584891155113e304819e88930114833422f8892152c22741b3845e188c0d94dbb8c0e3f2a6dcc05120c934f639385d2900b16a440288d8805b06e4016425584aa11f269dc1e30ba534e626487689a6f12cc1c74d2d8c0e176c7e64d2b8cda344e04181e49a0f288c2838a1c99af187c7b24bad91422eae6af8da697530d541844ba782922e962d2817e97473dfc3c9489f8af61f92404c4c7140d1fde2fa86a68a33013c83541558a32227a059c5db201900b60e78e891a7e02cc0168e5303960554731860900920ebc835886f1eae22c44768da70fee39fc1f48e748fef1ea45d6415583960ebc1ef8e6300922e9483540b39a7e37ec0e5802d00e601d41d78d0702aa1fdc5d18e6f1ca239a40268da719ae41a445688b3051221c4099819f01aa036c6de8029016620225d1ce531cee335c5d18e571caa369c2ed9069115a357c1448f9d11da04cc851801301b61b846dc8e5d005208145d54ba380962e8c0998289174d2e8e0258013028a038406d8ba50342067c6d48289041a04c45d18ba91b4e357c4768bad8c7a176c7354ba9975239946dd85db005218f447781691f3a3f9c5d5c375082a02aa5d1ce751b4e357c4768ba3214639aa5d1c7951cee1b643708bab0f1a1f541ad8fe717452eae745820517473fe405347f782aa341c0e5802d00e601d41d783f517462eb45d58e6f1ca2396c73c804d1196369c4928cd720d23a1c4598e83051221c40998131033e004c07080e3041a3f5c853835b0fee344c2af4ba3839601cc03a83af1cee2e8c72b8e4f0c0e369c8348d5f051223b409980131fb634ac72e4ba39ca60fd40398075075e39dc66b8ba31cda369c8348d5f051223b409980131fb639ec695c5d70dc218ea5d1c073075e34ac1448ba3026534ae0258ba783422e9643788b11b4e39d25d1c7a900ea0ebc009814501c2038c7ed8ba3051204c45d28da71abe23b47ec8e8c974b2ea40b4816b1fce029c055815b08662e9a5d1c04b20f206842eb886f1ce222c46d341559a0e072c016807300ea0ebc1f483df1a56393c72d8ba3174a395472c804b0bb634b406d8df902660a241a990791cc2) (ReplayFast.packedGroup 6 0xaf28ffc58323fd49ee6cd87228367168c1ad81b2a4f3093c06d827ca4ef0c4c3f052758f0a200a939c737223549c634d91bca4df187c3c9526d818e321a935c73b03260a0a92bd117061e21d492b5269a47a46ca7e4c19104f906ce7e481b32401499e17c820aa4cb1a64420414f862246ca07bc56f029d03c632e87cc800703dc00180f0a4c74744930cf4502c5497e7fc925d8a92155c226525b8fc624dc8dd50dd8a8e437292cc7d903be0c2290ac32703321cec13f42958b2e485210ac2950429206e40d80d0a44302949105257912a0d9292ac2491115494e1a28164a4a315d418f924b029948c605d9230a49f1e1415e524d81fe44a28fac0b7068a47d2925c9371eb9492688b924790ee2132922c4670d3a1bd2921c1fd050546be05786c5235d44660ad80a5223149063a38280a1e7075487991e0a47f03e407f8014a47b3db41b2523b9e920d9291cc37b045d37b61948deca46f3d240b252358206060a7e4cdb31f92017c6a6503b8b8e40ea0d9c1b31f92018c0b95233834a01cc0e9523181720052917c0bb034a08c2916c2510e15229e4538498a4570cdc1b2522984a21cac4065227889a0fb42255225849e0052865d0cb1131488e2bf837b23d212d2879d0f3108d45c618e857522e24782910c58702b947ee3c191faa43f481c0048031075a101a40dc81b11354876206840f03c9486e69d8308a4330184202521784a20c2290ac0b702c9484e2e585c70f1d476e8ed8284a4230c240ef85d2a41f00dc1c7520d802604ca905c43d08e1482602a8d4ca40f10241ff805b075948161bd8444a407425c8c180aea3cf15fc8f352018b460d6c40151ff820605728fec6cd0ba5099e133820aa3f71dfc2e951f983be39f28eec52b23b947de19b8834a3eb16540b251f39e8e0cec0b2491b8626237c48d893505d647c640e8364a3df0d4c18451ed822a47ae2ca8162a3d3155c22251e7830647961938103014a057287dc67921f5478e295810323b947862ba9126a3bf0df42ff51dd86f612ea469c8d30aea24dc89341b18ba61dbc0d882baa3b70bfc105477984da082a3b7c76f0ef2174a480c34712012eb622f8baca3b30ec46dd4dff807a37fa403c7d1100d46661dd9198a2ef18248bb436186260d828cfc3c1205539a61dd8e689cbf17a472f41558796055266ac3cb19a934b61da8d2ca25717e489550e1868e43827b4c58d1ed146762ec919ea2fb179c8ce50cd808e45f285ec59721793f6e19390cc88930f5c2244e59805639624f5c0371fb504f628889ea81b304f406c51d7863615ca8e8c59723a142ce1a190b2a37b0cac8de51bb863e46ea7e5c05f1f953a160158e84a14f014c85350e58ada4392803c3cd200d12660148498858300ec1604e3f80a238fa8d4c271235134de2fc8d36a2130c94884511b8b12446a6d7c0671b5d382e01e8e0aa2a3159422b85aa8ae715cc8a851d58ae60d8c7b69150a3a704040ae51d186921fca863c31f0aea21247a7814d218e3d728e7c1a31bf942ce2c990b2a39b166c1aa87fea39715e423485bca3930c3c1af512b870e161c89551b38ae646ca8e3c58f0b5147162c685690b51215e36480ae8fe3215c0b142959e861fd43f88543052a222a8e1c5a9238313ac3f94f6989fe3da28dfcb5b0b5546f639b87e6a1730c4c85c51bb8aea053a8dcc03b094a436a8dbc6a5108146d62d28180a36702540a751b186b21b243fe50218ee240828d7c35b0b4602bc3ff86c7204135361ad8d4c84270a2c109443f886210fc2af51638be6458a8d6c16d06b2030a8d5c01d0bba24c28d4c0dd20c9113e022844e91573e747fb88aa9a6f00ec69b4e5787ee395a8d3c02b0bd20dda8d2c057171145be375916ea34719948d0c6210d9d3ebe2f98faea33f18143cb863ca33b098c0c5519b8a4a1f2a8ccc0531cd1465e7ce9186a32b00241d451939fe60ea28c8c1c30501420e841819ea31f0a3c83c518d8e6a1fa2686c5e900563432492c0531249462e01585e9031139962f48e6490bf217c0465189841a067a8c3c5db06e946161ec91849f6b3ed43f15185887220f282cc6eb2309229e4539058a30b188c1139010a06301248184e958282050c74a51838c3e1b428c0c02f0211393e2f382631c9d45a62fc9168a2ff3d640c4517d876e0e5a8bdc22b0185153e2ae81410a9e051c05680a7006e11128bcc59702c945de2eb863aa2eb15d418f87e2a2e70d7c43b8898a2e3214449a87e2a2df18848084d79898e35e28aec6151c410fc62fa803107e24572807c665201d45b6393870aa2d30fb48b4516b8282050c0bf4fbb9f761aa289fc039227d45a62548386a2cf1744357406d803201b28b2c0470731458e3328d92a2c318143ce863ca2bf17d41f6915d88720e2a8adc5cd0d5d45662628d78a2af108c1e7837483e316440f85155808640c28a9c33b06c523762c0832b11b9454604c814e8d131a2434a85d2a29f17d42f984b486c3159c1b0514d8b421dec09484f4a2970cc42c4911b1f3e1c9c89e514986c6220e4418896a28f1f64335855ea28b048c09380148c8b119c34c858508f614741bd8645096a16bc396514389ee13ec23d8536a28311ec28e84b6a27f09ec88a513d8d261a1c2e9513b8e5e1d042e951398b1e42c427585a8a26f173c2e3874ca26b15a489350b1868642c2899c569224e)) (q (ReplayFast.packedGroup 6 0x4a6e127929aa2cf172c8b3529b8606094494d53778652489491f8280888b161c22240fd849e03f28adc5c722b528de09880e68e630cec1b244a78ace15a42b28a3688fb1cc423e40bd8016002405e44a1894e1282908c327242129062b385690ac629029bacee91dfe0f0c64f53738bea0e1a907c5f5241d298e2118a62a6e30a3c4335237867648da50bca170a0e14345094ba98faa09345d4536fa4263e9a8edc5f90e8d287e19380370076476a50bca1f09fe285a9b6c5a503054dae1948141244a0c229b4c8b90b554d9e7af8366a3e30c4c8f89276906b42e4189883490a716ac4298164a6cb0d140f84b078ace15942b18b06a603057400a854901cd4b3e4eb850d13bd4ade4c68507131104f609e8a1f0a0a27c2920c2810dfe4b3c9204ce3917216b2642cd5d190a031c671520d801e4832394c7292601115622a92b69edb475c7b692d2a61f16049874573813219f42b9535782864d5c0b948b5a23622d487553638b021cb43f442658e360992176c24b05d94d862f58f869e970c4c7a5444f889e361c224535f8bf61d229aeceb919ca0334643535b9b2e358c3d38da2a6b3054c892535785620c2284fc01304a6427a935c2e124d54b4619892d0a6ab0d6c942911102651e469988790a69b0aac17142b185624d329a9c1e125b949b69368d62853b0cdc14e530d80164c3205fc00b001202fa9a8c6a10e661f9a9a7d23123054d360708790a69717cc3a753498c8e1012910c32d2441474e2c1832d0142474a14ac34705294d1e2d08f96a68b0c948c6533d84a64cf29a1c76d090213c29a0c76d0eee43a299fc6251ad10bb60ea831505d9136e2e784daa67b0b748e74e2f801638ba931c35103460d242cb91cf24c60aea8dbc77b0a3e1f1a441c32f236d0a6e12583372606220c14d533b865e1c9c3f453399e924c0a99bc32f06110a76163829ca65b15fc226932d089545262fc874c8e731ce48a44265862e09940a6500ba01647d299ac0890825043e0878f9ea6674194998c01300220302997c0611b614c863b99320a65b0dec239410f8d1e043a995c57f0abe10cc25e50ad867e42b2381c7030e914aee18f92ba913b0cf444e50958f9642543e653298fae095c184411f802602a208dc30d263d001608f8005023549a61889268a64f053449b90e4a64b19747f6518d8b024632132c0eb04c94c8e30481a0a643147c7cb531f867a4c761668362a6371a643f2531991263d0c8675317a4ea408298ac43f096949d62c29274a6271bfc3c552758d3e1ccc3f24d3d86aa49d238cc58510821fa4346869f1a791c3e38787190b894c4630d85d2a61f1cd43f2530d80120302985c0b1256b0d4c95a4573a1da491c2b95015834634ba7eacfbb1a993d8618f8f609f7708ac123422d861208b480a421d8be63eea10dc21d1fa9085e10d82eb042d48e62339238a6134ba42ab8d32a60f1c343e35149870217fa14ed14905394c1639c872923f9053618b856f01d60532981c33706c54aee957893721f547b61a091ec9ec321247a78f6104c23d72425c5ed0e910d7e18992bb06bd09964258264a6031ce42e94725806a00cc13e47218e4a170439052f599c2320c0638d5aa323464414251fd8d9647f2945d2f5251602aa97fc5dd03154bf618781eea5f7002408452f99b0233b40638c9ea5ef0a0401c827ea5eb003c00480aaa5e7165c1a48162a5e30cac3a185810fd945e61a491789d0b0ebc74252ef9eda4722824c1430faa412405741e183c2027c69852ed8ba217343c752eb8a3a11ec974c37b1f7106be09281aea5cf17cc35452e58c4e1e3a44ec89d0fe94b8e2fb86a88363093439d872b036140263ec9008a5c311ec28e857f06f612d296fc5cd0d514b76092812100290a5e1a1859723a20a5c0b152178fae485a96dc033006a0a0a96cc32b202d3f162bf8fc4a02b021c80a52d18b124b448755209a41201da926c5870652493296bc6ff1f021d1a927c35b0252493a96ac4830abd3f2619480ff1f914b4e18783649bdb1d0c6f6527f86a649fa964c73d0b064b22968c0af0cca043a967c27d0bf60a02837c16b20dd4b360328132a1b30d4c86c51ef849a47ba965c0c31ac54b2608192bea58f487418452c58b0a1a643f652c3a48e07ba10ac34710f60852960c33d06c94afe28f8f52a57b1e946ce52bb9ebe3d7295cc6590de949f6126927c84330d1c35c8218a56f18d437352b58b4204a40b9524b8c4a1e2a43ec6270f15216692591e08427215442c82ed10fa084a959c5590a9a12da62dc0cd18b54a8e30b92a28fe31d7423c85950fe103de18880f6a56301140d0410fa12e043c05752638ea6044493152af863e46ca956c31f1ec135066a082931a294aae240876d0e5648b2954c3b5192d4a9e12682b8a413015c9045293811e4a4a92dc31f0aea496a952c1150eba349a951c61910054a8638a8f20a3cb160c8f24b6b96d62d040638b54a53f0c242ad8fe2a4db49b4672529d8c321e2a94dc4870abd49862ca8349216604549304f45868a3d1294cc347219d4a5e1368308a52b154c0b952939e7646ea948c327032e03fc13e528f849a1dd415d5279a4f24a3602b8132a51700340995289875e18f2943c02f05053d1635c82951e8a43f286cc12521b14a163ba9096a3e347c449a52838b264382940c3571ec549fe3bd927d8252) (q (ReplayFast.packedGroup 6 0x1e5412f85e701b20e3424482cf02e3221c442890d1eae4fba09fce391c820f4c72b8c70826f103425240d9802e219a05ec6530c3202f2003c6530c32001c05ec7d70fb2174a003c0d9000e0ebc49385150f5e1e5405e8c47173e38b45e38137039e2d0209bc28f0032219c0e38bae817b0ebc00380bd000e0ebc30c919481b3001c7bf80d91c5a337a06ccf7f0a2a0ebc003892719a22d543d78d0516ae1e5414780bd002e00f44338cda817b01f432987af0c320e341c58437085612949fb407d89d242ea003c1cf0f6a1ebc28a8f7f27fe04dc2768019000e2d0c4354007826e1ed47bf84ed0f2a1ebc32985150cb206ec0b8804500fa001c1448775200606840ce860f041a1b4c77c407d803205c402293ff075e0e347fc803b27f6206c12f85e71d06219c431828f1222031c03e820d033e429c2e188a31de501f605e83c126e201f46bf40bd9c82365c03ec1670179001e09b87b51efe13b43ca87af0a2a19640dd8171041e10dc9ff84890b7e03a400c8045038e4fec12f85e71d06219c42e886305160a34147883f12220b4c39087230f9e0c4c37d836511260364003813f00fa222a2dfc48900321ed43d793ff0a2a1e5495f881b04c241a42df85c30e4624544098b3ea0d30114730819f041a41a41e08e31018e42746bf50699c82031c84e8d9696873fdc59fce83038e4fea40dcddf0782374a276ccf9078233aa107c3af08dd05c675083c11d2d04de3da87af27fe1e5432985150cb206ec7bf83af195a31546408c9d038e4fec12f85e70046351c0c5828905160a34147885d10c2218c6388f57105a20fc48890a705a611bc0118b43167e105421c8cb903d204dc03d820f01360c448344137885608345a08b4508a2319440d8c6900760e3425284ed02e204da40dc4970e42206c6874d479a8e400aa00c28920054ffe7908cbd07823bea9fed3fd27fe3bcc1de8f04a7ff0f041e98eeea7fb32b465383b919394fee63d8e7f078239d29fac25d04be37a29b8cefb1d2e4dc471853f19d920f3477953e9a7d2325465683c5194d4fa69f483d3079a3b4a9f4ced907923c129ead3d5195a0edc76c53d587660f0464a48afa7aa39fa28ac51527d21edc3da8ebb0ca6073c64383d307823ae47568f9327f514563db8515039e321a1cacd5f072914563db93e90f6a3aec9f88e1b27fa3ab426387af1d7e194c3ca81bb1d22367c4578fe10a2a19749fa53fd8f6e4fa430c83dd27f63dfc75c80cb1c32358a9fdc06b19ca49b40668e731d714fe63b685d2a7ef4afc1d253f58912125c1c6803b1b914fc69f487b727e23ab41ee8926a7e31edc0dd8e9127d21edc9f893f3975620829f8d3f11166369a9f8d3f11ac64fcc0658eb8a7e73dfc0638ce4a7e301744388167008e419c8018dc905123f0a9f4c7b71d561ed475d87af1d7e073c6439007115220a400f93e90376409c7484d9f8c2a367a9f4c7b71d561ed475d8619075e4fa29f7c7230b8639826cdcd9b03154fb63068f54a7d700ac0c6523d80b63fba79bd23d1e6d442e19e859322164e2a9b4c58f26d2439a9f4c3b3079a321c8468eaca7cf3a5c1d98e92a7cb11cc78253e38aae152c25a53e18b3243229efc5510b792b8e22e845915c54f764fe898b013225628e0c58f23814f6e2bf84b4a7b339dc78a825f1d714bee00892faa7af15e47ee85bca7ab39d41d98e6aa29f0c943f350f18afa05727a9c5770a363d4a133c32705fe099a82fd14f0d4e1f6482f47dd8b1e0c4c19e85ab11ae23644708f431e9e207487387e106c61d4c38682c50f911eae18991c7238623644708f4f103a49dc3cd836289371eac93b42e98a1a1c542b887cf08f2163487888d711b223047a7849b0fc21f74174841710714f4e189867b21ae4b4a9d3c737274d4f4637193cf9032236a98bd30f212e1a3498b53cd864a49929e5c7591e054f261ac87fca78f0d749b653c58c360e92275c4eb0b594f0e3468e7ca7830b2c9ced39d217d1cfe34f873f0fd94efe1a490cea63b0c3498e53bd8b1a141c2d453bb868e470a947c2d9251d48be1ab922ea3c71cf48f1519f803a467a9a8c32f26a145f6013917ca773007473b436d80a60db27c5c6491f153ed62b38fb494eb274428589d686870d0c53a5329828a4ca2868c58f21a216a21d5c4df07554ede9c6937520bb32341e38ca88a23144482e53b5863a1f829d9c01302114e462f79390a76312a41405365816e4d9249bc93711bd494e05b9252875701941d553af801e002405353ad8c52174a9d5c4b9096e1d1401b838aa41f110c9074a1f943e0e229c7d38d271d4ea61888b62a71f32349c78ca8a74f0cac3f65369a6d224f28e0d1c10b55434686888d6a74b163c87353a385ee0bbc13f53a18b1e0cf45b1539f8b5a4e765ad83668157004c00680aaa737037c08453998b121fb29cbc40306fa174a9cac33d100d47fe19491fe81fb11fc07e447d84a211f29c9c3cf1d9547be0a191eea72300dc1c6538da71a3b541db8ef0a71f0ed464c538d87860f3c762538b86264b0296dd2db1b694c06194923f244a4c028c3d0a31f1a461a9c4c459270f11744f253858ac644e29c1c5ef07194e060c8803b050527664eb84ff13b14dfe19e91f0a6fb286427f8a20a6f73e643f04a358ad215942b18a34943f00f450f51d5863647529bcc32b22761fb28e1c58f2385) (ReplayFast.packedGroup 6 0x176c31c86d90ba617dc59b86db0d9e2ce2451c1c706060bf415c81c50fae1f544518a77166a2c8c5908b3d0c1214643128f57167e1e4c3c588ed164e13743ca8d49166129de3ec855b0fae0c1c2aa854d0faa29dc5de8b8b178a010c312933f167e1e4c2fd8bb509ba2f0c5c18bbb16f6208a53bc04514ee18043128c2d173a14644378f57104e23b45c18beb158a0ebc1eb8ff9183a12ac2548acc97070f3c8394a77808a1f643eb87d5167e174c2ea85fb14ee2e0c5c9879309ba2e3a5c9cb9d188a1e948c74b8f8c1201143eb85550faa156427a878b0f2a463c31e8b8f17362e4c5bd88ee970729dc3eb87d5185a2f946158793003e01c426e8823182a2dee7ce900694ef1f5c3ea8a77185a2f943c983cd09ba305253bc7d70faa0f5c1e78beb17c6244626e87929147071c18182fd057207143eb87d514ee2cfc4518f631cae24445c18793122a13045bd83c3079e2f7a5bdc1c5163e2ca2451cc6b0fae1f544518b7b166a2c8c59e8b27051e1e2c2ed879520f12dee4518bf316f5228e3eb87d5172a2e745c88b8f122a1e4c3c584c10f2a0e647e388a297e70a3c61488e70a322fca614c7d70faa21b44378845104e3ad403884c1003e1e4c5f54b7b8fae1f545de8bb7178a2ed43c585db003e1e544984a77838a31ac0e3830305fa0ae43ea860114ee2ef45918b8b176e2f141e1861f17822dec41088271abe23cc1cc8db919a613045dd8bc30f621e325bdc3c300da01c45a4801f003607f45da8b71227e2f0c2ec8cd31cd223b45dc8d5f1d1636e45dd4a778c02071463581c714ee187c6168b3d173a2fec1e1851910de3d5c41388ed158b01b40388cd316a6006c62281fd227e2e1253bc1c518d6071c18182fd057218ac53b828f174129de30081c7038a15542ac81a110da21bc4228827116229dc26084f316f62fcc5c88b291c422dd475a83af079e2b145ef4b7b838a0e641d78b1f07862e544888e211ff212ac5bd4b1f875e071459a8b21076a38845938b1f158b12ac7fc4a778c0206847ab88ed10da20fc2e381c7038a1f643e987d50f1a1e545ff8a77041a08cc11d86a9158a414459a8b39166e2cb62eb86db0c712b1630081c5158a2cd47ec8b36958b171c3008939158a0b3a53bc7d50f1a1e5430081a11eae23b4437882710da20fc42285c7038e07145d08a770db209046149051166a228c1df83bb0c722c9c8348b2d0bae00f48af8b36a0a307141e182cf1222096c7054c29838a18fc59a82cf00e22b1612d8017033529de53b83af215d29de3ea878d0f2a1f4c53b8ac5167230a41e18eb505a22aec8858abc958b1f54562905115792b1635c8ac494ef414453b5069982a0f0c598505198620f0c5a2501797de0edc5a24f63967a2fec1db8bea9caf2c8c5db83b71769394e5d98b8d179a23a45ed4b8397062cc45f883b717c52e0e5c18b2707822f7a5c1c3b3079a2ca25b7c4ad0e8d2b365c28ff518892a5648a8acd17162edc5b88bc3052613341308a94959b1e7c1488acd17362dbc5c885d904c21be48289002959b1e7c28c886d119e2b342668bf91fea2dd2566c2910fa638845668a950ed21c4c5c14e2d8bfa0b02682cbdd0f3e312a66fc4df18d9311e3ce87a917b52d563ec87d516a92f1e29284f096ab188436b4b438c3e1b5a59fc7d90fae17f42e949158c0e18245db491197e62f941db8b34921b3fe4232901e91d70c943f445b58b6a1362457c5f91ea5229e22b86791f69228e2ed83b51c1d221e24985e50e45221613690a09037182431e481384c2229a3d5c60921051c8619e85670f551bee2868563238d16fe35c880689d3118405b84e889db0c7433d8fb489d316442b38852833b0cac2bd9016827f0d3c3ff40ed81ae00a407640bd864e3d8c92c86d0800f14543d787b50f2a0ebc32c8007017a04fc0ce81c903823a747498ea91d42394c2f2849327ce00ac7418f7710c621942608fe11102144c1bc85a5082a11d20cec7b5000e04fc0ce81bb1d420f3464042d3a7aa4fc464e428d9f5632020cec1bb1d2504fe3ca87b50f5e145400383af027e3b940e781c727aa32547358ec9003a249c433828f1c4904fe3ca87b50f5e1454003813f075e0f341d9819d124e073c64e419d851a071c0ce428d8f2a1ed43d78515000e02f409f83b3079a3bec78a923d197906763ca87b50f5e1454003813f0766124c0ce88af1c620a2e12f8170833b1e543da87af0a2a001c09f8493079a067412f8171039e31c20cec3af0c32423463d413f875e3b6479081cf27aa32b4779801f124e390409bc28f10ce03660e38e7e817b11440e793e8800f1ed400380bd026e03647504137826e0ee409f93fd03823a5a09fce5707a638b464041379d3a03660e08e2d27f902f600387b5017a073c9fe40bd800e1ebc3da819d01b202f46068c21175e0f4c0e48b40817b1ed43d78007017a067406c83af124e04fc28a86530c321e541458e7f1ff220f4244817104c204dc6ef428b8f6a1ebc00380bd033a03641d78927027e145432986190f2a0a2c1e98e771ff220f4244817104c204dc6ec428b817a395c3da87af000e067406c83af124e04fc28a86530c321e5463d8ff9107a12240b8826118d204de1d2876d09d204dc2e94171851e0b3c44281711eae23aa0cecf211e2a0f4c72b8cbc81b314543da8007075e249c09f828f0ca6))))) (q (q (q (ReplayFast.packedGroup 6 0x1e545ee87a518921f5c3e9935f04f617ec3a3848911462dc45da801b1197409480948a38786011c95986070f2a1f5468284e120f61e322fbcbdd0bee1eac4518acd11961ea43d28c1a91972f742fb87ab11462b3446583c311e22b1400c8b210bae176461a892d204d2c8600c8930959b232c2598b20958b2b1459f87d30bae17645a88c3503fa110c8ad4ac597ba17dc3d588a3119623c41e1881b175623b2478c3c3008e2cfc5dd88f100322d240fe8e0b227e2f0c2ec890711da357c15a8bc50c3e2f048228e6916ba2ee421d92da91e323c449881ff0bb244fc5e148cb8786011c4658bbb16e21ea400d906711e224b64138a7711e61b6431f48cb8786011c1c88b3f0c5a07145668407158a0f0c00d892d16f22ddc13988cb16fa2e142eb861f23322e02566c3c3167e00f4566801b125a2de40fe843b119636d45c28b590c3e24945c04b218786011c1c88b3f0c0217f401e862d038a1f5c3e9838f1ff21d1c3a7840708ce1e5412d818f04f610ec21c892d11e201c449c8825041a20fc840824691e32efc2eb893091472f243d585f7167e17f45ee82cf0fae1f4c451861f11e212a458fc7b10e8d23c617a830311e2464470581fd125a2b361e18047158b4fcc038492d8032006c5a348f187862cfc30085fd007a036c255838f1ff20fb44788c07181224942ec87a516ce01741b648f187862eac4768cd318761b7c066917716a2110c61a48a38bee1eac1c88b3f0c5a2f743158c4b0786011c3ea879f1a321b64369823315891eae0e28b448bef07145a28bff0f562f742fb85fd0fb2156c18385550a9a4cfc45188f103fe382c12d8d051792247462548f1977e3cc460b804507ae3462451c5550bfa15343ec855b060e4cfc17a83031c5a0f6c7fc84a92322382c0ff8bbf159a3cc23d5cbdd0bee0b3c5ff806511462cfc31085550bfa15343ec855b060e4cfc03285d70c021eac3cf88f10c722eec47983d7104e01b45a48f931772032c8148b5c8f57175c59f8601178a30f460e804507ae311c7ec87ab11e608444138b69089201b45c28b5303fa02046ff48f18f3e23d480c45f7967e0dc436c8a7711e22edc5fa80450bae1b6c5fb861f17f624b41d783d71ff217dc25584a916ea23fc5fc48f1967e17f43ec855b060e15542a6933f0c4223c461e86db1e6123c659f862106e223c46198bc10bae011449683af07ae3fe42fb8e2d09522e0447f8c3a91e317f41b886db0dbe23c460290191f260f644378b4f1ff2209c00c8a95182e38b42548acd96fa23fc61a4a9587ae409a451c4df07b60e9a167c1c505fa0c0c15c81c7059e2c945d98bd3171a01143048a9517b62b3458f8bcb1642176c3eb87d5214618f436c879514ee24144518bd4964323cc4138b82963f071459281c717a62b3402287d90ab60c1c2aa854d0bfa4cfc5e68dbb167e187c5eb85550a9a1f642ad83070bfa4cfc5e6803d038a2c940e38bd3159a18243eb87d316422f6458f818f03fe4d7c5ea87951fb12c8630485d9120e466431d8bd1179e1b6c8af8bd4963f382c2aa854d0fb2156c18385fd267e2f3417a87d3060644fc5b9801b1af22f443d884a924812b361e783c317962f343128b3e952b07141678b25176601145c681c717a60bd41818eb310de3d5c41388ed152a2b341d783d7079e0f0c5e88bcb179a38b470593b11ff12b368ce8bd9227e419c5b94a95838e0b3c5e98bb3171a3acc7ab88ed10d63e7430481c5164a09040ff81fd17aa2d2c3b48bcb159a0ebc1eb83c31ff22f445e684a9152a2f645eb879716592b362eb8bb3171a3acc7ab88ed0ea61824729863b152a228e36d8bd68ed300642eb91568b83108c1ba42cf838e30c4451830305fa0ae43b482cf14ee17045c58bbf05261b6c4e445c1859e29dc3cf86050b82011480c886f1eae209c4768b2d123a096c5668b8317cd2b3653b8e0b03fa2d3c03683af07aa0f5c6028e79182d0b3e3cf86050b821b6412082cf0c7e18e41ea83cf0786175c4788bef158b2c7c70548f197722ed45db9185177d0b3e3cf88ed11e223cc7ab883f104e40645c5804305260b3c5c1825b1c162ed23b4c8a30b820c0c17e82b9158a09045e48acd0f3e181402290191a323d5c1d783d7079e0f0c47685f70c7217543b48b1f84b624723b4c7d90fae1da470585d30c422fa2562cacd14ee2c7c2eb8b97158a2efa58fc79f0c0a18e44768f57163e40645908bc0963f2c7c022892c963f2e2c14989c8959b1e7c30286d914ee2b345df8b8b1782175c590863d11da357c71f8b1e96430f0c58fca95176d2b3636c8a770f3e18140228da91eae23b45628b99172e3f641e18a95172129de3ec87d314ed2b160228da91eae23b443788270f3e181448e825b158a24b4038806d1fb2175400b819b03fe07f45a74ac58f3e247412d80451b5221bc4138b83075e0f5c1e185f70ed22a545f48ff91c5a12a45c08ff518752a563ec87d523411da63a985550ab213ec5ef8ff9091212ac2548a948bef2fc45f18c190c422cfa2e0c1c7038a2cd45918b210c121e7c2fb85c1158a2ce43108b2911d2133458f83bf166117067598f5711da21b4467804f05221e7c30481c51a3218e41d785c10bb617643b48b27167613247fc84a916612b163ec87d30db21b6c59b8a7783fe4b8a2fbceb31eae23b430481c50fb21f5c3ea8b3f164e) (ReplayFast.packedGroup 6 0x212a615c79b05222a5a614c7d70faa4a7260ece07095a09f260dc2cf17621f4c12d825f04ba31245c387b118f930562f785d29813187c3eb87d5120a1e4c2608399077e001c618488f9812073c6188c15111e30941e5904d17dd223e60a81cf186206e45e48c0917ba0b3c5d882fd060640fc5c38d4b10ba3d5c28c8ba11aa200340188bef076a2ffc44784df057604ca60ac1cf186206e45e48c0917ba0b3c5d882f506060044004805b00ae2ffc5d083b5077e239c5f78c2510d63fcc7fb827f1a962e1c255810c9813302460a81cf186130565ee82cf176217743048c15184a1ea431e88ef11da3fdc7ab8d4b0a322e1c8448ba0982b18241678bb10bba2f743eb82f50fa61f541818c15170e09f46a5885d1fee3d5c477851919a6206c5d08c490f2a34142708e071833171c3c44c1597ba00bc81f8d5100b62e848578bfe981306e45e44a6397de30e41678bb1060a156c17a854d16ae082c22681e914c5301e23d851b096930160ae84b7097200dc2fc843307152fee6878f4905292fe62308b6293b70bfc179827c93b327644ed4bf7801a38aa5fac45308c22ba220fcbf5083e33b420d8ce6883f107c2118eca97eb3c0467a841d1dad2fce28391c2901f17a4015880e97e3159c9bf4beb88c24e7a5dfc33d0b1e2efa5f4c4610b592efe2b38bbe97cb166c3fd4b4b86222d2a5f1c35510010b562d18888855b0b541564be18b1e43825efc4610b7f0d1c2df4bdb8a1a44e25ecc58f16f12f5e2b393b497ab195c3e54bd3a4aa0c225e8c34f0ff9205640a87e2979f0eec1ea8c8896df2dbc13e4bcb992a2f2c64e4bcd86764b4a3cfc79f179a3cb43cd8ebc979b1e5c3d28ec08f3f3afc79a879f1e552f2e1da8cb2978b0ce41b24bc3a7a216b25e0d121223d15ce18d8572977f0c4c5b04bbd858e0c3499c91ec97770b748864bb988e23c1220bc41710092b8e2308ae2976f0f0c6454bb58f6a425a5adcb5b06c52ece1ad9110975715fc25e4b9d895a05725cdc69921d52e66197869b0fcd2e5e19790c4972b09641164b939ebe454a5c6c33d17192e4634d90ea971f0cc40ae4b8d861a4c6498f4b8b85c2063c1414b899f3616b25c2c33d23852e0646c8f4f21c92df622c8b6296f70d549474b7988b216aa5bbc75327492dd62bd8b738b3616f25b8cf7b21712da62cc84f296cf338c4994b5fa71a0f041eb83cd1d8d2d761d983bf191d2d661e58c9a96ab16cc2af4b539eb23a0a5a8c3cf25512d3e1e283b3192d24de49b91d689d30d142744b4d81d24ab25a5c33d06c52d26047925a968f187c3759010910f179c0158d9b110d2cf60218b3c967f177431d4b3d803a01c259dc01b2032361c8154b39863a19ec2b387e28b8317842e04b35896e434c25c4b318f4a219a594c59b08e52c9e0158376964b15ec4754b23898e2e82590cbdd0f5230c258fc3df1ffd2c2629385bc95ab11645844acd84562d52562c6210ba521463678c4289f313e47c68850955b013485245c1804a1702130c26113692a663eb87d50c4e0aa43c54a9598621e5c6244a9195de1ae457446858cc61b6c3424a79853229de1088a788d9f1f643ea86210dde1b3a488c7d70faa1894488492d80862e0a409c6f9102524563ec87d727591f762b387dc859f06d416748f18fae1f543138788859f070c16748a38fae1f543dc88a291531f5c3ea924a9147189426e878890a31e8c6a448298bb60f3c809414b90a2052a3d5c7d70faa1e243c584c1051217da3b4c8cd209d0b3e16781c7186118fe5488aad15320b2456a45f7a0b6367a2e1c7d90fae4c42167c7ab0bee2f7416788290b8618fc00f85db126118fe1e180470c0e2ed43b48beb1152228c31f48a98786011c30387d511da3d5c6af819f03420e64106828909823f5c5f48925213a2d7a3b4d0191afa22a22e1c8290bee2f7416785c3176a2f7c022876920323d5c47688a907aa0f5c5f08fd317c522a63048d1911473f6436c8a7717cd1da65ef87d70faa2fac49684ef0c4a249c2ea8793075e0a2483c45c390522f7416785db079e228c45485c31f3a23bc31e881b122a12bc5e245c3859e2f7441488a311520f3c2ed901309121da441388f30c7a206c2e18bc311e2204c5b8476997ba20a445183cf0ed22b145e1849916e11da62ed801f079e0dd420a901309120b3c5ee8829114622a43ec87d30072036c4788045152a41e4144810d0212064c0c786af159a2fd40a9876916992b363ec855b060e15542a692cd267e137c60e48f181b600e43ec855b060e15542a68bb7178a4cfc0c9810c91530f3c2ed82fd06061d4c30282bb0c7a23bc4768f9d1eae40645db8bc300ca401c24c8bbb16e2137c5c448a3879e176c00f87d90fae1f4c2fd88a30c0a18f447788ed11e63e747ab882720260dd480c8489082a1d3c0c8818f0d5e2efc3b48071169201046da8b5c914717ec1e785db0fb2156c3eb83070aaa153445185d3267e180431e88f3104e2b32451c3cf0bb6007c3eb87d3176e2fec40d88ef11e63e744139013152a122458f8bf0905317dc5ee82cf0fae1f4c3ea87950f3e1e9462485fb0e8e4d7c244827b256623c4451892d079e404c45088a91eae20a456684e10f1a1e2414486010c4a4ac45db4acd978a2b160228b82925b1f642ad83070aaa15345f5933f17bd23c62ed8bee91470f0c02382cf0bee)) (q (ReplayFast.packedGroup 6 0x7483b474b90ba3fdc7ab88ef1d6646745e48c490bf2245227cc2cf1762009c3eb87d3031645f412d8c490f7e380a1d5c2a7184a02cc0d48c4b02560b3c5d883ab09be171c82a82c118922e1c8ce88e322f9106e22881a9189618141538c25059e2ec41838b4508362e8402185bb003a1f4c3ea807113e627d44f68823104e163c7fb88f3011a13b459f441b854e3f4c61240b3854e30940d48c4b02562fbc27c8307168a02cc0e68c3108363f4c5d0441b925a18141678bb10bd200ac3e98823104e3e747fb88f3164e062c8ce863d0912096c62487950d6102ce6088307168a1d2c5ab8307168a13e41678bb117de17a401581a9189604ac0db81cd179230c430980b3082a032c7338b6d0dbe2b3462140b38352312c09581b71792184c0e68c3109f22fbc1538c250fb21f4c3d2841b187208148ad86af075617cc5d08a9501651e961678bb10bd200ac3e98d0d15ca399c0f386d90cf61ab461c474b819a304227ccbef02560aec61883cf05fb072c5a242bb839a04aa153c1a91896155417e83030ab213f41538bef05762e8427a84c91b5e2f241618299156a0f2c1e68c311eee2d1215dc2a70352312c15d8e8718610aee1678bb117de17a4015812b0fae1f4c302879d079613e483f8d4918922e1c477827501b63e744558b27006612249a58a62854f0a9c30d8c3105760f5c16845178062354215dc1a9054e18a430d82bb00ca2f2428b82d1860e2d1215dcc4b18621e745e484fd0aaa0bf41818559174213d416184c905322b2c70e82bb0f850a9e27e81a918960b3c5d885550ab20a9c61885dd05a245844768f570e962e8427a8eb31b5e2f223a5c1a9054e0b440958065060e2d1428b81b71791145e1678bb1189630c42ee916111de3fdc00e818b04b623cc41388ed1eae181427e812b008a11240d08b8705123d9401d874b1f861f0c0ba82e2860f072c09542d18352312c1538c310f3a181409583d707a22d14608805b21160fc470c8c4318722db459681bd11da2f247ab82110096067a153c7d90fae30520d4c12b058a06a4618851518520a9c09587d70fa60b5c4258c4913e63de44f842a7825606a461888a3184a189484887d90fae016c2e98b450bde0f345f741a98c4a06a48468b448353249c5d0812b114630941678bb1003a010c1eb807110423d5c0d48795153222a45e48289264506a609588a3184a249c5d082cf176200741eb804300e2209c47985dd10363eac5e4412b859e2ec41538c31025606a44478b4505a23eac8d58bfe85a30a9c167888f03a50aee7b28b86854f04ac0d48bdd059e2ec44478b4505ea0c0c1538c250576312c1688c4904fe1f1c12f86f9154a247444383c117922fbc5ff85ef12290b4615d8c4b111e2d141538c25059e2ec400e87d90fae17b42e985c30c3a2ffc8ac8bc8857704ac3ec87d70c3230a415ac6530ba50a9e09582a718961ed461442a78fb20c0c2ac8f8b17ba30b409581a9111e0b3c3ec87d705ea0c0c5b7827f154a2a5c148829317922e8430e83ab0ba62ffc2f7901683532f743ca81a91852312c3cd87a118922dbc61241a98f2a2f7416787d705ea1f4c3ea830318622c843d28d05184a31243c592d70b8e3072095c1a9056a2ffc6d7812b18620a9c5908d0509ba3092153c88f168a04ac61881a9056a2ffc48a82cf17622f7400e8289166231242fc8bef079e36bc260862905fa1f4c3ea8303054e2e8415e8b3d09ba1dec4128c2515f22bdc41f8fe105a22fc428b42a7924e0eac3e589f0825706a415a8bff122a18a40958bdd059e2ec44478b45003a0bf418185ed0bde31245f78e8310ca22048038c25054e0eac15e42b583520ad40dd8c30856b0e440d48bdd059e2ec44478b45003a1f5c2aa82fd0faa0c0c2ac83c30bba0ad45d082bd167a46ac41187951fee350c60d818a856b0b3c5d8888f168a06a415b8d05235506a61448bdd059e2ec44478b45003a0bf43ea830317920aec15c892717fe400c435886f1fee209c741919f1892309460d84e10316411c2ee8c3082572f741678bb1111e2d1400e82fd0faa0c0c15a8289060e06a45e482b9025601945ff900310d621bc7fb88271d06467c6248c25208e306c97f8c30835306a415a430785fa0c0c15d806305790ad65ee888f168a1f643eb85550ab20ad4033806317fe2e841838c4b09f60a4c2668ab5035a405c1e185d30bde30c2183c06717fe2d141678bb10fb21f5c3ea86270ba61e2c3298795235630c215ac03f17ba1f642ad83070aaa15345e482b5189620a45ff8065122222a499f8ba1184a194c3e685f9051e30c466a8bee90530ad46258bc917ba1f643ea8615105221bc8538e61041a2e8402e8b6d04222d0c62148299792185415a8c4b17ba0b3c5d8888f168a00743eb87d5104e22048cf8c2510523124741885d1eae429c7308ba100ba13845b687930422187c62148298fa61f543d892d71fe630a42448bef105230c215acbc9007e2f741678bb1111e2d1400e8da910d621bc7fb88b11d06312453b806517fe0ad46d34a7797ba0b3c5d8888f168a00745e4803f1b5221ac7fb8e83189221bc458882705220c1417e8ba1167a0ad45ff806116da032c60886cf188608c453b42b5968a0ad480b8ff318492dbe16787d705ea1f4c1818b6e985b0b3c5d887d70fa6096c12f8c490f76212a5b7c5ed16de) (ReplayFast.packedGroup 6 0xcc49cc48cb803e232a604c00d001204ca603c31d26ce1f8a5f8c31116c10a6e186829a83630b640d849078afe241a13cc7d704f107e616781f88fe30d043f84bdd82864a025aec3c116b91a162eb868496a30f1c5a84a778aee29da5d8c6e926c109de28d82768eaf16843ab46c986b21b223aac00d0ea90ab61a582ac972715dc6034aad87762ab239fc5850e7d2e3e2f493ea85cb10d41724b878d2247e219fc2cf1761084e19f8212842b1f4410a4b6f828244625b6c145213d0a6e163829a96b7483494541b186a206c25a7c33924ad287e9b98a1e968b0c0494d429d861a0a725a1c35b2091043e197810e965b167c5964b3f8b3e2cc6192834f092b12544444b2d8e961ffa593c34f22212c8e5ad85a896431f4c99b4afb8b1e240257cc3111e6d2bde162836695eb0c3c2b193a08ddb1bb44004af3862e46ca578c27505c5214605b885095cb159c3084acd82524d1a565d1030b791bce379820a958b402c8f04abda40208ac6a64ab5850a1efc13e47b98f721ec41414aa5866e4bbc8f04aa38b36472a47ec59b15711b0647e86c095330c4c8fb87e0893715b438a850309352a5e18982cd1726234254acf9927792a462b392768fe304543f84a818b0a4c6a17ac50d05e929de2cc851b0b79298e2b385a893e3163c3fa49ed8f72425a496c32921e124762b391f0922b0ce45b049118b122e3a483c467240923ce3fa86dd0b55238e1e38e6691630b1c1b348ab82be05f2454d2e902a634ca451c5770a5216f2447c4650b79221e2cf932090df159c9de4851a46e0d9a425c2ef057120fe343883f1002151c2a98f9f05e619c241fc2ef05f23e7c2a58670906f47ec11148038f020822364c6c9100520a630d9060904b1184534482388c2282a410ca0b08ae27da068c0d1106e16aa40dcb5f276e2d3c40acb5d191102a6007800901511fc628187f08fef0cec91d925283c7078c9e147b58a0a11742d647ab8d0218423d2c83701a1125624a87fe8f13163417a47578906048c27a4755802600449bb474b8f021df42e946cfa51a00346a846a98b22494a31ec093258644d2308c31321ae0d92080c3310b12040489442098b3e1fea0d0c59b0af61ffc24a8800803b0074022917f034107e60fc820906110dde3f4854720421ffa012c02506ed17de1dd84631af642922e2c5db008a2e0c6f9881a8a7b0cbc99d93511f3e13e634785d2892b187c29e8f9e89231dd48e6442380c20e9a20dc66515890eae29686570f850bd62b185a884f30c0c3e982f5059e09f43a742778b3209e2103c035040e09dc88a407180e237cc8ce4393a0a640621b6c5db0c061b6c2118e66860f1e3c5d4878885fb00dc907838f0bf21fb2172c667010a104a168c3a90b9a104a15dc59f0ee61fea154c05b21250a9e30a8053175a476459f41bd8956355a0d4c5670b1e470c2d482e526f506262b3858f102904ae018838881b70a3c6a340b395222a0202ec05d057630c202ec0b317fe0b3c5d885dd031230941df805d189613143ce839280bb0a9c62180b317fe062461283bf02561f5402e8a9917921eac2e380db0f1a0a241558b230bed036e0598bff054e310c0c48c25077e0b3c5d88607025613046cf81cb035200745a2405d877e181c1678bb10bba1e543d9863d189223bc4768ff71abe45f46dc9045170e2e845b680db055601741b68133179213040de916516890a9e0598bff031230941df860702561f5c2aa87d50ab20a9c5e4862305a2350c15481bd0f661e4c5a28c49098245947e3890685a31f5c3ec80b317fe062461282a71792364c31183bf0c5a04ac16285550fa6156462584f1098a1e7457a8af30f861cec38687290bf22a8c5788bef092212547c2824b05ba2ad2153c3bf059e2ec42ee8053054e312c8b08fc70c210a9e02982cf17620efc30385dd0c3e1eac3ca881b20f223b41448d5f18110626168812b03121ee454c8bc901662ffc30382cf1762177400e83c30f56171c30f8c43233230440d48e6d22c906a61678bb10fb21f4c45688b11fee23cc0468b3f03ce1b6436d86a9187106260598bff060e2d141e182cf1762007462586070bba18b43e987d503522f2417e8e0f167e1e5454a81890db20a2415390030bee30e443588710eb21d547fb85c515f619d404642fd8786011c6dd418981662ffc1e182cf1762007430385dd0faa0bf420d875d075645946b28188883717dc3ac8abc8757079c3168a950f2a0f0c1678bb1003a181c2ee87d30eba1d5c8b288ad11623fdc48988f3031619d459f825b18721b6410e42fd8fa61f5457d875b15750a9e1678bb10fb21f5c3e985f325ce1d1c0f38489095239645f741a9836e04aa059c7d90fae02cc0d48c310c3630520d4c12b075606a460883d505f906a609582a7184a02cc1678bb10bba106c5c384f91fee23bc43088f90352312c3678c430f4a10ec3a58b568f4b18141678bb10bba18b43ec87d322d22a5431c8b2d0db21fdc61c474b859e2ec42ee8415087230e40f4868488370b3c5d885dd01660a9c612855b0a9a0b0425585f5101630e420a841b16ae112c0f48df110c223e43428850883702cc1538c250956202c1d5843b18220f545a2805b206d0eae1678bb10bba02cc1538c250352312c095855b0a9a106c1d58ba10e9613e45c382c1095617d4405844b1fe240dc0a98b450216))) (q (q (ReplayFast.packedGroup 6 0x1d4c5c2474da23640342c487d30b4205043a69119802644562418e008e9b446c2c485a1028243ac350868f0e9a1c0420982e52207002c0868910a1c32b748588aae95272a4c55488b1158d2a4e19e931d21622a4a361c09d0d85437e8728adea1b328ac2868a1aa1af28342868a0497b711644fb4a9f960e28644e68bdb14512a761898567067a163c5be89f6951f2a7c54e9385151d42d64d890b51375434e18993a0987b30f44cf50af91c2207461e938b134d30f66878a0e95fb2c1c57e8c3d140242bc4e150c7960e431a57ecc3d15f9431e4fb8c3d861a30f256bc45915ad431622c8b00a16b0c4c61e50af858e1c7c54c50a9a3f646c2852c01100120432851d097235e1ec4349889e854f00ac2f482a6a13f11941bd8527080103de42480f6a13b0814488509b8e024522822d35120412e0e81093c891f7094c16146c381420052317c62f0d8623ec5c148bba6a202bc29f909690f315a479e453f8ed647f2213c47f20890bae18784610aca025c33e909b22a214fc21388bb103a21e4175509b861e23644708875103a0bae0f782eb25a507be04b867d03dd37de3828df689f31a8427c467785ae063c126867723dd2ea6186905293b7050c16b818f049a2ea433bc9db21b24a440ee80f9002918ce31986770dcd40ce3138792855f0abc38392e49f37177c8194bd9a55e3e6c5ec4b798d523d1c46b85910aca2de2849c5cb2135420e2168b44a067420c8194f998ace16ac7cc88dea123117489841fb83e607ec184481f8b22207c354494d8fae2532442c141065a02949108309110a082a841c8f911193db67b6838c918f0c4c2b88679118e18443598335100142069d79036a0ff15e4232852d16e50da61b491baa0f70ffc3129206a0f316ec65650778b763b626dcc37b0a5636e2839c52b244541a634e80a5247106be9268329049a0b6486f81af0eaa48fc833d23103c10c1e90b8306914f0c64453490f85c21f32391d033121e1c8a729ce530fc1201e18e83490ace16ac40388d711b23d0c7a791d1276a1f8c37c860b0bbe19d44724c3b862630ea82dc24d218d084e18e81d5042541563b88be49edb003424340999eda19f404c91d705d6491c97e5053867a3d0487050518d4247f2031c0e100c5413619c8b6280c7018c09943639126235c494836314c61e9c548429786921f4409d8f471e860a5c4455049849a0b5c93148698b4a21a2822c0fb25d123ce479938a85931894164502b8bf20e1a814c5810e5a1f92164c3ad095e01846a642658eee4fe2125c24b0592099241fc6c5107d1906900847b0b46353432084f48d931e143645027867249a2812c7990fc140662d0914502e53f4e3a58b2d04120d6431086d09f8f0cc47e9912b1f8e244280bd2d10301404e04f80a30029402e2f685eb1829401e9f18446a00b353471f8061011248c40604c078cf6301a7f8c39f1c7d12e62c1847b09713f669e681809fa700ec7b290db18293e3623d85831f1a1d0c978810323fe09cc25e4fc7a41e3052343d0eb22361a1c3968f958d8e200a7c9c59f08f60d6c8a2920102e64d1c320c4fb0a3a19027c6c58908f61d0c08184b98a3a12e27c5c35b0f0a49f27c2c1270c421ca42078c329ef7120c09180f921511cd63e9847b0e6a245c28f93149ef31b1c15d4a958ace2a544684b318b022cc27bbc5a309290bf6198858905fa244401d8d37071e17d460a4f758f7e1fa270ec2991c393dbe951865e986b166461a4f63806e3d6a7afc3a5074e171c004838a9ebb0e2c5c94eb5874a42ec75a4f498c4a386272dc389070e002472d4f37a2563b6275ac6c717c938be2be81410b32446c87585f30d0e1d2c5f286c7227a44ec38082e5082638bc4884eb386b20682745cf6f059a4d9a73cc57b0b7939b60948785268d399e0e681cb08113986126927e9bff15442a988a896930dec6ff870d24464f8c3398b491a65395e16588349ca71c343f186732445223e2bc888e9c9f19e48ba4e3f8b4243226cac3211b29086e0d182dd06a2086c1184a87950e02dc527401d8532007271dd23102e538b60ba89d4830b06141424aed88ba2bb2041d1ff0206093419482d71f9209f416791ef010638ac96e80fc9c57093416b8fc921b20052707ce0f1dbe0edc77a4e0f879e0f0c7644e038b063ef425e4af39af23e6c5794bd98ae22f626ffc57f24a23d740748933252638ea6ddc68d0ba536e632b8467081136d616582c91359369e4dc82c713bd366e9d192a6823f00cc08f81089b0f10e49b94d05805634126bdc33d06261c842b383630f421e9c85a93a49af315945ec4d4b861e4e8224ac34f064a161424a4d479d420a647204d4385ee3dd2479c89b1172224c7a1833d0b1e159c4798ae49a331184898426384c6346269cc6f90f3234e268cd27b031534168d385e91f29339e0279004920f241c2ab92e899c7125c60dc0271835335618693a099a716641d64c7d8ee64802635c6f121d5312e195874c989320749c5421983aa0862623c0992492475a5e0d11f17823c2c1e78ca6988b166429191ca988719ec4814b09a6aa3532235c57708d62c2261ec459274130ee2c887f6987311842764c3588f6146c27a4c338b063ef495f4c2d864a1c623f6c5850fd930a605d80b9002a4b7499e4c1d9aca0e62487c8f9121d306e06b8e4e800f1f1c00387cc982b) (ReplayFast.packedGroup 6 0x2e1c277848309f60f841ce83db0bf608ba277c4ad0b1e16a446b8f4324420294196810d0072082c33984ef21c10f6695a875707b112ae86b91c287b30b8c3589221014a0cb4086802f007249b41058a731275037616980e7244206a42d28883014a161c0c080dd0a4a12ac1ec86a1846618fa1ecc52509fa16842d28173066a0d5c25691c321a21d4c1ec84fa8957155c2418d5724ba111c34e847287b3429481f83a91fda171c160824108e62f0405940dd85a6039c91081a9214a169444180a50302168419684ab02da18fc0ed80dd021a00e41ec820a81bb488485280a50b420cb40a080dd06120f64167820a8c7f429499890848957488485280a50b0e163c2d0832d028205cc17c8335095a0f6410586a1007207143a98777021a1fcc241893d0f3e13cc45c8265075216ac329837d08a210221ecc6a30d22099427a84f709021d3c1ec42d38b4a06042d080e7110606a4094816902ce4884091810d1aae0b4c27e858f095a16a4470881d15222752169d221007200bc85280a50b1e12ac35882e324da24ec11984ad14fa0b4c31f840108a216ac470881d152129f67d881d31fde08bc539c67309dd24ee9678a8f1e42234612f8e7e89df0cf45488ae511362c6458788b90df512ae05285870282169425584ef09ce1db43bb879f0ba61a8c329822f080a1d361208472895702942c385a5095613c481c934324ba111c34e86a30d2211cc9a485d2895748848528587028213943cf83d909560ea42e785c70e9d12ae91091a9014a161c0a0839d0956113438085fb8d46174a255d221214a029419681410ab60c240ed8fb103ee08bc2288fef03a60b1425589d4895b159c2b18b0e8957163c3ee8b0f06ce158c8df43d9a64a1f0a0d4c5a501ce220c91080a50b0e06042d0814108f6474c07d872d0bf613f428f851d095a12ac02e855f081e3ef43a6875309ba0f6419a833d068e05cc9188a7d14fe29cc38b81a887b3163c1ec87f30ace24f445c8aed0b591d360a085a10b0e1e7c05284fb074601840b982f70e16174c3518241224917ee0a085a5030216842c3847b0f3e02948e9922101f61cb4441832d268e38fc312874d11a2381c98986a30bf64ad4918932e91a3189423d85a125c24f6c02e83a9215612942158061256a0b8c936863f08ba1f5e6538d8d018e33ca3cfd147170d1d3623d872904ca0e049ed472d824e059c8a28dab1a611a862d0875709ea355c92e42a99ee21f4c91085870b42050423d91d3095a157c207840d228a3ef439683a31c7d039e07385650ace28042d281810fae039c2b2856714021d3423d85a50302168419686a10b4a06042d090b502e64ad40a0874d0b0611ec3e9855f01ce1594196911b05524c4c2e68625082638fc04e8b9c85530cd49a384fd0a3a4e1c2d688e1103a274c506931d1361039e3a691d30b0611ec2d281810b420cb40a080e70252048c093816902ce45146d5809d1fc605742ad93570612096483285cf0552147c27884b51ce21f0a154c47b05c6234426f84b5055239c4936879f218a2aa46d38cd51561234623d85a509e2234428e938891a311ec278851d1aa212ac236926d194e3b4c77783b70c7d1f5e091812902821d348e981271b5605a41968167228a02747f1855b0612419488d43d988f6168471f84fb09fa1d4c8e140e78b4a06042d080e702e60cd43a6847b0b1e0f6428f84f50ea61c0e3eb87f287b31d342d281810b42039c95a858f0e0611ec1ec84f50ea64e943ebc93d1172447a350c51f122e13d4350868f04c91c0e56b85ab11ae3d0c87043d98b1e13f42d488d711c23d0c40e8a9281cf16940c0816d0e9a11ec2c785a1216a039c1818e3f09f6445427e8753153616a49dd88d914fe3d3c468851f14f90c0e2c1847b065a050403080c10112157c3eb82cf00ba36c428e839d21d2417a073d1d30b0611ec2d0832d0282076c05d80b924623ef4994815d01ce0c0c129855f213a0b942e485cd0e06147c6198e3f09ea12dc602870d0ea60f6411b893b15ae3c444e989dd0cf2278249dd3a5127624f47a788b924ee35e458147038282160c23d83030abe3ef43c5870309f612e416850b58b4a06043a6858308f616840a087d30abe0224209868f21d51d363a68bc78ac615944fc4afd824e048c6d5881a955702848a249198ab22f1c02e481b82460cb48a2810d013a05742a58fe28e9b13043a6879510362462548c33d27160d941868aaa9233447c46c8f4f11ae3d0c2c790b5218e0cf49d28afd15561fd4305828906261f8c54885df0cc61be448c511f9af227da88ac4fb223e13ca84ec5a101724454918481b8b4a06043a689d5213a4ad45c882fd0b121f4c2d081410b4a11c48948123024e05a486f800b014244fc48882331036305434781f708262c842af84812141206e5c885890fa60cb40a087270e66419492c85d3082619242af84d709ca102440d9138a25316945c8847105fa16242d0817306ae1b4c29e87770c924484894913f21be01dc2928756a27f02840178910a2530cf45e09129073a44e657180b3272944a627b840309fa02cc8685121874606b431550df821a005404e8910a13b08cc99890eb213a4294842d085021942d654d90df15b11d363a689d48573094c15c474d8e9a448257ecafd21691c2e240870aa243431c85a474d8b4a1d340c0511f89fa)) (q (ReplayFast.packedGroup 6 0x44ba059c17305ee07f455a402181ba05a400285a503023dec04e80a1002a16842fd802100c213dc81e80b280430cb406e8169000a054c2d281810b4205cc17b818f004102ce3a9819680430b8413e400584660012003c7a50b5900163ab8005000e2444196815d0a9a15242d28169030203742d084c1016614dc012930d00420f8427d81570b4a11c4196815d0a9a244437982ff050a19dc96b402192220b9c196815d0a9a37642d282e71c72035c67984fd0b5a23647a788d70a6e096c196814903ce008473b815783e647bc53e40218042303c60583af160e063476985e9171e218c4328fa9110203d41ba84990b82123c20c8d671072163c58e40b38b4213cc27a8753004a01840cb80c103ba47ba012d2b514f9001e3ab85a5000a001c29b81810b4205a406e8f7b01fe055c1968141016605b41a1802508e212ac17f830503be07746d5841300be157c26a82c314f9009627e82e70b5a23647a788d70b4a14dc1d785a11ef603fc2fd825b03ce130471c8cf3031e39dc011802508ea3bbc028818d1da62e3c1ca885c831b0e3c0c685c70b921b5c78940258da63c4c6078c0b160e0ebc011818d1da617a45c7886511020dd401285c108323c447d78f15091a20e42c78ae1163a42e458d418d875e0e3c1f983db07ea17547858eef194e06343018d6522c90d0e0c0816d02ae05043e982fd223629cc138872f0e8248441a18b9708e10d0e02a80610c96100a059c5a5030200143ab92b514fa16940c085a102d205cc17c8757000a001c29b83af01ba3dec07f85fb065a0bf488d8fe90e5e082c34d84f908e21b4c1ce864b080606e441080b281db116457f40b39b1a3c4c77789251d39001e2d2818102d203747bd80ff000a1d5c196800702da02cc173834301d912ae20886f288eb03fc196814100c20e746d59217082243a410543438b4a090423842e788b22b5c86286a121ae1c8458140ed960e304478292cf21b20cf432384ab23de1d4c6d5806109ed02ce0a087d3223629cc1388fe90e5e1d0413a806100aa017c90884f70c32074a003c5a5030200143ab92b514fa16940c085a102d205cc17c80dd1ef603fc2fd8757065a0bf488d8fe90e5e082c34d84f90b4a11c40038ae308ea02cc5dc8ed3039e0f2c7854007873a192c1ff400582d21d5c2d2818101ba130400382e70a4a08cc076815f0292169423693891bb2001471c40b38da602cc78940ed865a44ac50f4005a7121694236825b1da60b8475c80ed1076210c00282890526065a173c32d000e05742a485a5030205a42d0914d09ea1d4c119819794220d0c3814007800e13f429280dd02d216940c092730b423dec07f85fb142227549c490af0b59001e2d281810b4205a406e92ab02820b9c0b6867100c213dc27987770ab2001c17f81972421001e2d280dd030205a493982e702da19c403084f70b423dec07f85fb065a0504208820b2682001a338c5a5030203747bd80ff05ce05b42d081690bf649cc19681411b5610446d880070de24d04078c7c304ea1f2a003c5a508e21b4c1708671000e03c405993891e2519c619681410e7609c492c86a688230b3c94b42e781ba03fc0b485a5030216840b982f90a161044980833525560b9c508858f223e1c0c46b87531e8613dc3fa83a3073e016c35985d308ea43a433842e78b4205cc19a82e70ea62844381c58f0e0510467f182e708220992285c2f7032f0b8490a41698eae16940c080dd1ef604a409381691276065c5398a7c832f142c26f85a5030224ec0b380dd1ef6096c19687950a4a2a0c0ae854b14f2065c2d2846d271239dc6c68cf31dde031c6538031039e3b4c72f8f0a950716940c085a10a16137c27089190a4a24ec0b38169024e04a406e8f7b065a050407f903f1b5609a4184826d2352082c23a86f10f8929fe8918b51176e3b0a285c5a501ba06047bd812702d224ec539850b02521d5c53eca1114eb2754323ca9d153d0d0e19e83428a17169419680dd030224ec7bd812702d2059c539864702ba152c53c81290eae16841198a11223e235c7a1858f0b4a142c56b83430fe61d4c53e846d14ea3c121a1c347068529f6196815d0a9229f4278450ba23e238440e88d71e86163c196815d0a92169419e8c3d21ce1fd43a984f11f6229f423693891d0e363474e8f050fba08442858a8294fb0cb40ae854d255605041ce8a7d0e7648441358f9094fb065c170828294f3049c8a28dab1fc5191e9558f7b024e24ec094832d028203fc91f8dab1fc6156c2088269061246a432382650ca61f32323d0390f92191c7f64a738282244407f911b1b5609c4590493b813a2aaa3abc5a5030203747bd85a1028211ec2c191d3010648d496491ff013a451400a85fb0e16147402e87570abd1e7e2b3856514011d5e2d2881108da4e242098f131c7217442e6878b22863c5c0308fab1b1a29e474e470b88f63fc49d5465188ba2bba23ac5a508ea2b8c3eb46478c8e19442e946a188b22c122fdc3571c7513be24084f481bb03745084123865a0504091812702d2059c8a282b11b56027494f43d98b121f4c19681411642082c12c868f09023802169c2d10abd06a67558c87076e3ab2073ce0f1795037607392210b4a060444181a905a6037435086b1014a16842d292b502e60bdc17c8335095a12ac3a9870b07b213f429b90d10d66) (q (ReplayFast.packedGroup 6 0x6020abc1f702ad056e0d6816d000a065c27e859f02821f5423d85830abe474c0f9808902ce3e4c71f90050f0201841d4842702b5065e19680050b3e06b41ad816d02821f5423d85830abe474c0cb81a903e602247c984130f0a172492c8e0721ee12e47c441f39a9a048c84b41a9800a07cc1ad81ad02da05043ea859f08f6160c2af91d3014a4884207923901f63ef48a28f932032482480281bd00c21e1411784510b5a238440e81a903ee0d9a0d4c2e30352055e0ab89be835306a44e841978b3e1f540a08197015e425c8a3812322324d3c6a6416d800a474c2d291e523fe0604047809d06b640640b680b109fa14749c4912e84db460c40041ada1ae06b2132c46115a9082e22c90c505962afa0fbc15704c906b62d2818113aa06b410581f684cb272c16689aa841700140ab82410b3e065c68f820b04c909ae38b8715136907de0028d1f13aa06b4135800505c6425c0fb8bdb273d07de3c0877d06b61f540529221046e07dc31f81dd1a9a4064270802f190909ae00285a51a3e0b8c0cb847117b63ae20cbd0970f021df468f835b0faa065c0ed81f6835b06b400281f904cf275450682cb138909965608acf118e2b42105c2cb139a272446389c283f30cb44ed41ad93aa2fac120800506b61f540a080af212e347c3be8781017a0bfc0fb80ed035907de046888483e70d6c3458697165906b6002835b0b3e1f540a085a508e202bc84b8f051d721e0426a80bd16de099c1199010833313ec27b91430aae489a0cbc35b0faa02bc84b8d1f0efa1e048c1808d03be22120c7c6c31221063627e8bbe830f0b64730416d8b063dec91a91ff12761c2c36141698a9239720adc5a100c2059c8e985830a3a0c0c7cb80b90bf63ef47bd91411c0a12e20abcdb51b4d037617f8778811b1a8c34885d280f3103c7de4025a44203e4926832d028201e2010c5dd2331001619685a50302168406e8f7b000a029491091e5249a1cb4012802102e60be4698923f0166023402d83a3073e063c2d28537082a079c105869d0d46436c86b865f08e639fc76c8bc11a1902ce3528f711fd2082a046c0052442037405280210b4a06042d08f7b249a1cb40b982f91a6248fc01291e5065a063c0c085a102e60be410586a30d22023403480730396450c7d393a2811b06b40db85d32746120437f84fa80430374002924d0b4a06047bd85a1065a05040b6802100f301840ab8dab242d00862d2818101ba3dec002924d02da02c401285a1014a1cb42fd91e52442161c20a825b065a05040a481e70982008491f8a731b5601e42079217082236c434e86a30d22174c30090d7011a0ebc059408d83f2001c8978019013620ac4178d5f10ca45940c38e748043001444185a503020374002816d24420cb40a0802103e61042010c5a5004a017c02a803f030203747bd8005249a05b405885a1014a1cb42fd91e504b60cb40a081e7098200841d7808d0b9e17442408251242e1b5c27984fb09fa1bfc13f81f7048207340ad83ed03f23bbc74e86150331056e1d78403032e1144003912f003205a4456818d1b3e1834753408d8b4a06042d0800501ba479492680a51ef61cb4012803f00aa017c01083af001e05b405885fb2442161c12d814103ce1304715808d09ee1e2c30090d71de639fc67c8399004635940c3408d875e00fc12d81e7098213f40ad878b120a180430c924503a6023413481f7032e0fb40cc81f988c22c5c58a8bbf15b50666003912f1cee3bbc00c8c1d030d065e1d7840308a2001c897801902d222b48b2818d9dea3bdc764836d1df105a67ce8ff7030e3a342e08e6a811b0cfc5ab8bc917fe30c40118d9f1aca02320adc4fb0aae489c34e86a30d221b4c2e9864b0c55008691080a50b0e05042d2805d0a6e13cc2ab874d00410096002922101ba029401285a5030216847bd924d0e5a05cc17c8d31247e0cb42fd850b2556063c105869d0d221b4c13285d30c924482012c0dd000a4aac2d281811ef616840b6802502af493491080a50b0e0cb40a08061247e36ac207841104161a7435186910ba60e74059c05d08e60082012c5a5030203747bd8005249a05b495585a1014a1cb42fd9221065a050405980251b5636c4351869105c209942e98e7b1232192418491a90f8902ce8f29221014a0cb40a0819904da07e492c826509ee13ec292925e804b16940c080dd1ef6001492692ab0b42029439685fb00be0154170824103a61b4c3298649170e174a010c4472372112a002c5a503021d5c01080b302d203747bd80050142055c012809d002a054c0fe911b0e5e0cb40ad83a309f243aa0adc1810b4205cc17b827d0e5e4ad427b887d039601a20abc0b3004216940c080dd1ef6001404e80a1002a16840b4814102da018402a805f09ee13cc2ac848102ae446c3a0815b03fa1e2c30c814103a609ac7f3415b849a1e1c90841578b4a06042d08169016603747bd8005013a028400a806109e615640588021011e1d5c0ab832d03ea47ba0abc2e714ea436489740b3804216940c080dd1ef6001404e80a1002a16840b481530eae0cb429b839f016605cc17b81fd04fa01cc0db8068816702cc00280b109fa056c047912f08c211645cb8afe816700140588757004213f404782e7225d00862d2818101ba00142d0816902a6023c196802109fa14949c480b30162) (ReplayFast.packedGroup 6 0x1a2c0c04481890245b2345c239000919de11e80048ce349cc0bf466f964e06022d3d3cf0b4d14962b288b9112243d2288c5250a21191e09c884f224d13e63a98bd485db0d1c3e882ec894f13e4253453788c22d9c59c4005800a27da288c77b08d913e69a28a34800b1164002446d85b62f52009c17512e900164ce8013000a11b40ba82a90aca207c521910514a511b61548013130a254449b8a0e832f237c4c241098212104a009c459000a004c0ba899d0aca207c4b540138552004c0028245032d092e6798095812a025c5174197815a15942d286d308e23c4c67981970b1e16ac46c824b109213e20cbc1971519114e0f6880f0849092e46c88490aca16fc51c91d714d1065e0cb809714e1065e35c8119947e15cc53741098cde0c22009c109000a2cfc2c4859f069e1ffc444861f1662347c593801308a62fd45758ae714662acc2ac824b1541004e0028b3f164e167c59885a5021214dc2c4846d1e0a05fc2888012821304240028b3f0b122e92084c3af0027001459f85890b3e0d3c3ff88890c3e2cc468f8b270026115c5058951141a15640cb89b2802700142cf8b31164e435c0028d1f0366167c59f858911122cc42d2907102be167c1a787ff09823a7478284e109ba004c6a68e391dde4c3430a81090232035c6ec432d865a19da06ec32701b9190627f878886970d2c6ca463f8f36204a31ec2a9140d17a61ef908e8b8b176c47145c1863618f22acc83f0656147489d85490fce1a4c89e874b245900164fb84590009153646f897e828b051415d451d865644ec3f441459ef21b140a24005933a0014279c56513ed00164ea84f312d616442d588e1103a13ec00289848a1b49cc4d9450b91c2207427d44f393ee267400289d509e60ce44c28a0f0d022b92279c9f70a16159400284f313aa26a46a589788a17159400284f313aa28442c785ab11c220744c284fb86724b4a27cc97923ae2512279d2d126d912e619587410fcd12ae16590b11e7e12661878920891f15944188833116e236c87a448d8ace434a23ad0170305107e4e98997220a27820cdcd4b142100e6955873b0ba500d60cd8039006a2442208c3cf0b890f6628e8f968747186c278439f80620e3a00ec61300390dfe03a837f08050e7649c8e9c85370a6c544439b8c2a0e6a1ccc9c5141a42c450843958a8e3f721bac59f1a790db62e58f80805f11ec017836d00ed00be018802f096d0db602b805b219109fe0ba827f12210d0e52a80b71519004e009800d26624062182cbd914490c0e02a8e6e85fb02dc4b542e78a9205a486084f0855308fc002429b816e2942142c3d70796322a0a2c729028909fe8528fc284a711745694127824e2932105c59f157108262a491e883f31cec32687cc83ef189430c8406828b147c3b987c30cae05120f9c337132906b630d84f68353118457d41998e2a47c20cbc9c5049628120c7d0b70a1a2d9a0adc59f0d91051628f847b0b3e1dcc44382091ece13c2093c0b714f5048e78586db1e2103b678a8eb91d3a3c5c6ec88ff194d02ce65680c719f102860a292d4800b00149b6409d8b22214a02fc0b71509001e6788ca5018e362a002c5a50302001c5d98004804b118422e8ae8800f16940c0800502b60d6c00382a902821f542cf858908f6157c7c691d317220cb42d284711042017c27e8e6d02ae0b8c012809d1276054c5b782e51f2640648028e3f096e30146e2875326620f7c738820d190637d475889dd139226dc227829a804b39b41ad82a902821f542cf858908f6157c7c691d3065a244467080fb004a401480c8d5b0246077406384f11642320c8d4920907be12d202fc00502b62e4400382a910421694238835b23a6049c15481410faa167c2c4847b0abe3e348e9832d1222009495a815705c633847578d5b0a3a031c9048c82804b0d6c2cf8167011205b432084131a7a43dc92c40078b4a060486b800506b6056c00380b3172216242cf87d502820094410911900be076c0508d4d256a206c49d800b122200e41ec40a1817602840c740b38d1e403460a40a182ce05041ad81db1642167c1158abd1a7a43da02fc5ad11c22074002815b000e27541b382c502ae493c3c292b502520afc129930d00be437a012cb91014a48841198f710c7e44dc8068d4d256a1b4457e815705c6480489f84e11909001e2d28181000a056c01290d7000d00967bd859f004a028449d85fa804b0cb40a0835b03b6485c3ea8bdd0b12244405980dd20a24802003c5a5000a056c012835b000e023c04e80a1203202c40768461225d03b65c880ed01420d6c093c09d203202c4047912e800f275400281f90b4a056c5c8802508e23dec1ad8589065a050448880ff016648043598007024e36ac59080dd0ce6065c1b3820b178627241658a22832f226c45c8e130b59001e0a0832d0b120d6c48880b324021acc17e81f91a9a06642308bc3000e065c339841f138506660fc8b91139203b40cbcd4d02820cb42c4835b122202cc0fc81b3000e3a6478182991c65001e17e85a50a6e0504196858906b6244405992010b3e1f54058816d09b2157c24080070806402c807861701ba4842003c06b000d05b6335933481671df43c084f926f2037492c40259ef60d6c2c4859f065a029491086a51ee2493439680b30e8235340ef80250e9606620adc5a502b6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x8ec504806d13ee26744ea8119012e02d4089899117f61b2204bc41d02ee261408c896b012e283c8758673222e21cc7a38295142104664fb814f0232265c48d8978823304644ea40b5816a1a046238950823304640a7c9d5133a053c05786c70d8a05dc37780b503b2283c8518b7483b30764507857b0a39076619c8951136647541668a0c829f053c0be81d72296283a0ebc6c720a9053e0a7898f12c226340be85e703b225f45038bbd0fe21a8c4bd414f82fa053c0eb8a07141e07663438e2e83af47d47a388930932099c2f38a0e829f0c3c19c897512e6179c875809712ca19cc1659173222d04664c281138ae21842036ca09029e01b45058113046a1fac3698113046a1fac0bc80c3133a0bf429e8da08227282c8848b250be61aac33486650fd60c943e98113033a4d1411c817b021604644c1899b1406253c4d889f903aa1ae41a387d102720c6c0a680eb108e2dfc1b58bd2823306749a2810b0fd602b404a811912f226444a1897b130e1ae40758ccc823326742b989508227442433987eb02f608e408c89831336280c4ff894f068e0c6c0898873012643b208cc2390fd6442459285f30d5619940bd80ad03ae04644d441d7812a340c04cc6b9133901b60a7806d0132282a089c87b1e86075435c8215219e43fc10c89c313f64c2c4b440b5a04e250a04cc24713aa27dc04c80b506623acc50890eb22361ccc35586610ce605dc4c2833d061e4b4c449889510ea22dc4b58f431e8e4bcc8e881110ea6116c0898bbb1389044e7a191d121fa182c7a392f322f201243b08113052e075c04b8452816b130c28189f702ee08340f68991145625dc33e830f179a116c04b8895113221d445b8833103207bc21280cf01a61b9c37181d9016a18ba0f6c17712d626140f6833d25a6224c7a38f4325e645e487e91d1022202c435987530eb640544e241ed8d3626344498895113219f422d80971e8e3d0c43a88b71066206437381ed084a034c97991d10c0a17741e7906b1679140e04c89f6898727dc759833101311076813895080db282c03689f68833278c813895e83ff0e2c005800905a1043e7668eff079a3282036c14f021e01b4197857b1f3e19cc3f481e7046608140ff89111a6e106420e899c883316ec20c448b8a7a267220cc419133910869c78b5f10290fbe4a589d701d626b2036c14f021e08cc281842100da140c369853d08b63c4a036c32f0af63e7c0ff820503ce0fc423783af07de1b4c29e8d031d1e32ec794802310be01b2210c503065e15ec7cf820508421076369853d1dc63c4c20e8d028843140c197857b1f3e07fc102867303ce16ec20cc4510da611bc1d7853d187e31047718f1f1a063a3c37184191cb2462c21088190916217443285451abe209c0368cbb03720f947538ef90986367a281c99713520cf4281453d8d722842281c99724d22512087c14f065e15ec7cf868f0fd217cc759859b040a07fc35689111a6e043c0ce918d0a7a4cec8108649214a189c3fd916f0a063dd40e58b75080a11ba281c7cb03a614b481f410f865e15ec3f489111a6e3e7c34786730be6043c75990e303ce2bc44ce870302ae398c6728eab083a3ae42dd8ebb0a06242c40e836712ce02dc9654503a3163fdc47786e30dce1acc35b83cb1a922f9472c85030e96281a381c9d50af6438c087896b065e1fa47cf868f227619cc50689c505960d9c6728eab1126226420e8f47103247b43718a070d66200a313d1630c4e2f92356c57b021e05f20a7ca09029e283c11f86ad13fa260c33d91710e051ab60a7823f0d5a283c385898b126e05ec4ac470b8cf205ec0568d01012e4aec4a1470382f6253a0a7ca0f1412053c4ea461186721eaa0a7c9f714160c4c87d8933126a3cec40e8d0f0c221c0c1198963029e05dc4a24703862643ec4998f3b029e246c4a186c982ee2582308c6790ae20cec30846c38ee62f92349ca2d24c227322f3d0eb0d262e442c4883f066205043ea83550d4e1b0c36441e5a12e07943c742638bce098a353c83f0a3a171c35344b98efe47ec89e84b88d4f1b1c41b40bd8eea48045bd8623049a050c1aa87d501790b6616c905a869b02bc84b861f0b460c943e9834d02864a141bb9045117640440ef9259229e4ccc9ab41e5815e1b1442b909706b6050c3ea86ff0e0e2e6418481e520461a9a379d23f02b91b2641b86c716da4d8c89e894d1a56440c0f2414b8296230a361c83f21521a4c7cf46a7a41a3532156d1830da2188c15646a5849a0b5c6f64377864e1cdc8de93510d1e0dda345c61f060d0776126835302862c840ee832724b21a2a348c24d05ae3f2496e91ce8d170b6439b921525ee1dbc96e8e7a8cef1bac8754363a166291494c8a48841719643e5419b86260cf42c787211af60d8c44a8f431e9e40949d2418d8ace4f4a002c00513ed056e4c19131129d001622c80050d22056c1758a0a82b71a442d2800508e20aa434589d5012e05d40568cf2800b001410585650cee066c33b815b055215944be89911af24da446c88e10eb6212440e898d029e22c44a1897b0cb249cc4c7818d0fb919de33b89d482b71594002815b0d4a066c34846a58d164ad4058800502b60aa433b89e312fe35e404b912c8d4723744c3409993aa2614505809912a11a8633386aa8d37277c5e6898c8d230aa44c2468b8b4a) (ReplayFast.packedGroup 6 0x27c40f587530c161bf435d85e31eaa23dc34188590f32275450689e705be2f52124c4fd0a0a13fc5078a0513ce119c5a441f3868e1b642b490d127761aec35e82490c7a163c2b485a911b23d3c4248149226607cc18f87e10df20b62124c569068e434435e86bb27761d643af87670b1e15a42d488d90db244cc12482d90ab3090c56f42d98b1e15a42d488d91e9e434418f81891f361f82124c849029207cc1248a6114be0c8416c45458ad228442a1c8230b7e282a285d2d9142d13ee2308b89226912ae4f08243131d0b2e27f8a1a826b0b2c09a4475885a3f121bbd22b13290cbe507883514090cb62d386e2855314ac729418597c2282a05ec0bd133904d63ae849a817b02f44d941138eb2470a05ec1350552044c3e980bd06ba4f1c12088831042061450b85ad11c20cb440e826706cd0c2e2d288dd0a62285c7824185a5e208148ff4135817a044c9e38339030a04d408980bd278e0c2c197882321ae261428585ac826b044c05e93c706160cbc09a83770833158c5024377930a13ec44d88b921ae471c508432f86561d0c9788f8d010647fc9628673140e023c5a78825273a0b2c4be430b861629ac27d889b11720cbc2b18b0c865f435c5f491c7162604d458d430ba5e247fc339808f169e29aa0c2c005140e16341858185178e00141ae8a070a0e16349de8b6111ae0c3c7a190cf132204d41234185a5e2020c8ff8673011e2d3c4c1818512f90c2e4c689ff061e15945be424994d6478451d41f394da44d451e4113817a4f1c089863d0b1a0aa419c8a0f0ace0c4c6848bf916c211646838507142e04f48348b00830b11649e041138672044c503858d141e159c1898d0915ca24745b0845108b219cc38684fd0a0e285c09e92231601044e089832906720d740a185a5000a16842c38a0f0f9e159c1898d0f15ca24744498895113619cc3868875117207cc86b8a630b5a150c228824903322c440c28a668493161c1948143163629ac0c2c7d506b60754445824906124874225808f02a606120f9c47b246a47fc975805d2655044e19c81f30c7a0aa408991e506ed044e3cf84191452044c5f941f386720cbc50381f306160dda0f9c79f083228040f9898e883334240cd90c486170ce4041830b0ace0c4c6878d09177e225422884fd027a3d3c729432f800a0cbc1bbd0d7177e283a197c5a106720d740a185a508f648d404191ff25d60174995870d123a0c2e58c8ac9095629b20f9c4591a9506a60ea85c0830f0cf42b38bbf091a13fc22c83130b1a0d948f88ae511263d0c2ef910b0fea1d7c39140bd933a07cc05e818706b60ddc4d94187817a07cc1978187061626f45ef81a90ac619cc48b89b4861728445ef81a90ac219cc7d041f3817a061c1ae85a508ea07cc18589bc83e71cdc0f984190a7b1634503441986560d7429e867325e21fb460a8a3517be1064501453d867206a44c8830f03aa2d3c2e08bf9011e257c2b191ff143507ce39b832b000a2ecc3f686730352284205ec1870db2118429e89a7132623cc4d4854512f218f405e81f31a11151647989a90ace4f4c61c8c07066e163416289951f16281a29ec33908c214f431e8d09141d14f64c284fb112a3d3c59c8a0e861711842c78bdf1202414c2b1867306160c3c48b8a58830f061c29e89b71346289419c81f913fa001422c856524d2281c4ac858d25a22d8c513830f26d2262c3b381dd139114f6507853d13260ce42a280051362281c2b2845924d216345b18947061e2e444bd454591062e6c4bd8879128d14f61ae851d8b4a49cc0c145038ad22fc20fcc58525b1061e0fc83130ace140c4db89a3030e343c19c8a071a12225444d858d08a2116422e8f4f11722d844fe89ef0c8213f47298a148a074a1428189931352061c503851d1892238228ec58f0ace35e48e385ab0c82266c27e850508a2267c4cc808316922512281c3391a1e224c44a889b1e863d3c45c89b315ca19cc94283130ace061c503858d0c8234242d4845108ba116427e85030fea1acc95c4503943627d47298a0283f3282c4e289b30626159c19b8503235e2ecc503858d0a3a0b140fc84fd16c11476503858d0e76193419b83130ace2c8c27e890e8a07140c4ce43618b1e0cdc189856706c24c0c54c889d0bbe224c3318f43274a1be43b288e48a070cdc28182c5142224745df870d09fa343c32c88930f923d0c5bb4503866e0c4c2b38361260619cc449889b1e8622e4508858f0fea16ac35984512571135680885c71f0d0a5e142829689870ccc18444b98dd602ba142c4b9050a043a25cc3c507a20f4c647449d99424dd41df8c96852f417464f41e580760e2a083c009020d04d609a832b015e0a5c36381e489331a6441f926520520bbc36387fd0c321bd222dc2f11095114e89b82ef083b43741178f8f0ffd106e18d910086d7168439a42fd90fe38320f1c35924ea0bf438c82f106d647f40f185d286d71c9c40642fd8b9a1b345c14035866216248778034852f3e542ac4135907e1a9c09a878309710a5627b816908363e7a10cc2fd133908564a08115129107be3b389ca83db0c6418f894683b30cf45b890ce83431c5423c849c829f20043ff90430c3e460c3c784d5228d046619581a0812f27143b38a0680db025c122806c822728a43ac8a20812f01b41208096816b47ec8e6409780da)) (q (ReplayFast.packedGroup 6 0xdcc7494071996631a465c8c95194e1b8421b404180823ae40658d62808304cc688804100e237aa099c01b10460e72038cdcf1b861b546f2406384b6122426085a50a6a0ebc1bd833f0222040c8ff88dd011e08cc2c383290b1a11441b1842f24160fe42d6855f0942235c470847708fe4644462881d09a2133c0998063007e01c41b382d880e301c46348c950c7e32f2038c2ad1676006c75480711d490ab66f38de91b9e370c2f083928167078492684c102be16942988a171b2e3c8c0598e4105ea01247d98ea11a8e339c4368845055a054c7fe8dde855b33e498080c700b632b2059cc2503c21a442c383290166054c247842f0559123e0b58b4505be4642059c32902ba4694059445584b6023c212c5a50472060a059c0b31b2d107e0d2807300d10cfe19f8d0517dd0dd62d283af08ba4f921b1c587234a4a340ae80e31ed50bd626085a50a62285c17a434b8c9619542e942f59c823bcc2668f2285bf050c837409588e20252156c8231e09033e86b80ce850f0a1c12d8239011d0a1e12d808f0b4a281c002818303e30d5c7bd924d2462078480c417f8b96171c3c9408f817a2674068828702fe023a0d0c4ff13f105fe12285a505be1634260867102fe06843548f4711ae190417484fd03e21cf408183750f9907c69be84e9142906862d286710b1a25c44ba8c39047e2582069d1ff0206490a047c28701a2267405e80d3011e09140d082f511ae190415681f106961a94256434b92be3d144ac431f8b524ef4683915113fd0ba62d485ad0ace0ba217acf4723e9034e05e899d01a2023c2d282f511ae24a40bf84c10b1a034c18f84a708a20d2c34985670b524ef4862813d09fa159c8f292b7063a394a1a5c97310de25d217acf471e861aa41b1897681a7130446e80d285d3118451242ad8b1a13042b491c50b56118468341a192e225cc4bb84610a0e13ac941408f850e091404740d3818616942988a170559023e05e80d109820a1c17a899d03420ba413288d711b23d1c7a786a912e225d44b480d31c9e023c8ff894084cb1e7c25393bd04c9034e17484890f3e16344b8897312ea25a4230841f0a0e19e4292848f01a644bc46c89090082115445b863311961092174c31f11ae3d1c354897112e625d44b6896908c20ba217ac5a511ba285c1a5817e83430a1c06884c1133a02f42d282f502fe06843548f4711ae12b641184a78b1a42fc2d5856714510c7e320858d0982285c2d48567143106862c6897112e625d423085070ace30e42d6896111b2479491088c1034225b217ac5a511ba1614285831e831b275c3f889be830b286450a818d130d05964e192611405034650380d1094d053e0c28a1081a30a1c4ce80bd048a03442d2817f029e4b242568823103d053e06180050b4a059408192eb004a11cc05b8d8c81a316940bf8f8d000a07e4068814f0ac607c65858f451621053e86b936481a300142d2817f01a2161c8b5859f164e0d3c3ea81f108f63f148ff81030866053c7dc41f1800a167c24a8b2702cb05942b3834509d22a1c86b81f082cb0d142c880b702ca3d1c46b8b0f05ea28a2255ce7d0ba5129e05e896a886f00a48c34039a5561dcc7bc82bb0d8a00e42e9864d0f85107e23085aa8823118440f4375838e0a0a1a5c589063d03460a087d501a20dd218fcb3f0a62030c156c2191b2d0a1e05e91b4842f0cac93240bd817a267209fc569027d07763848258831f117455040bd817a26ca09fc461125d033e067898f12ba13ec51240cf819e04fc0ee8715031e216441241dd930e234c50a413f928614dc4ac40cf94462634469895a817b077405e813f000a033c190835b028602bc84b861f060e19b41229182827f168c24a8175019e1f540a180af212e09140689183104619ac9768fc5141e28344a8818f14090346156866d0695033e11f85a5164e168c09f80af168e46f4503858d02ea033c253824508e2208404ac0ad19e616ac9ee809511b2253c4c18f391401033e2d28b270b4604fc057835b168e46f4164875305be05d419087d5028609148c1866d0cd60c2412780cf0e7a4cb414393af1c122c22067c0af0d661e542d18b45063e02c45208a070b1a208c2d580d111ae236c43d88331032085c0678019082213fc5024411883e2f0c37285d71262104477784371d91107e4ac913313150c7e5208a071a9a04442c688230b56235c4628f6914090c6e28389de817b02f44ea42d995b62b7c61c8a608227141c0894197832e27da0eec1dd017a0b62182c16701f90b664ea817512a10aa615489ee8493156c96341f3a16626fa0f5c1930bfd077605e81eb000a15a44fb853d1422281c22c83470a86077489891c1130a1d649388a0c83bb07740028a07068e163c0f984fd0a0e1414124841f226a44c442384591e8627fc4f287f305be13e2124c4ab17b2260c12189d283e71b641a3858f0ad243449dd85a922661aec35e875f11b221240f985590b1e15a42d488d9109244cc95782d883e7263c957898283bb0d1c2c780050ad22f7c4fe8a1d03e6116489891c113161d9c3ac89c903ba288a0f9c30513f907ae2b480bd0a8a28442c781eb0d324f340fc92f115ba4b3c89993bb14c21d6431e41eb942210540f982490c7a26140ea831b09fa0d1c2c787d10db215a489a80932262191c423884d08ba17047a188770fe6) (ReplayFast.packedGroup 6 0x93647989c88497275c0c289e084930c34826416b9342255450e8a1302d6262211ec7591419087e912827c81db13fc07641fb800a25ba0fcc0051439069647881a483e700144fd41f189fa0a120f7c2cf03f507765ed806c83632f1c03641af8eda1202047c25b011d034612d80d081cb03940ee41a78a8e0b9a0ccc56d0331069617f82ae804f009c13141978cfa115c19641918be61d220c4c5911872207c403418794ae43945334185970219020b7c71f26fd05ae2b592470835059698280ae82bb38dc78184c71dd9056e0018a5b122904f68218b9482670c7462141178e1a488a03fc1890cfe01fa07fc55d049103e639580fe81db158c320847920e9034e2a689d280ff04ec2d488d71e8e0d2486891c322f24bcc331860b0ebe132c446880500fe102a05dc5a51fb102e6002816513f5020e2c68005063d010619d8341137d00962d28b6480071694001825b16ca023a001c003004a096c0478041010618f42c68237104208d42d280b9058a060c2c191ff040a4e9c3cf85ab11c220741b389d48173000c02080250e7a034c012825b011e08d49b6408384b6023c0128235008216948f3402581760092031d38f08422d7c5ae8b58804b03e4012800510421e7c503858d00c5009600180410e7a096c04785a508aa0ca408180832592478c9268473004a0b848c880b905060bfc0d281c5038e48bc08b8ba301d903e602080030656463207ac58102860daa020c041000a14f4001879504b6023c5ed813d0db2215c11e823701f204cc503879f01ea352c4ea413d84b6023c119813c81ff1cec07f413d808216942388bdb000a14f4001813d0f3e018e2d588d91e9e018a09ed273015a092c0ad41339322280c7cc8a2c81ff47f405740f984b6023c11e851c81eb263c4bf8187132103ce7828e39098e3bba071c3bd1de1010602080bb84b608ec04740b98eaa419c9bb4095a7fa279a020c0030082096c0478357245202bc8fe86530e762ecc2d185a505c208e40c9926b0f9a060c07f80f90a5e17ec91993548083096c047800300821094126835702860ca40d79009036101c63dd82828083000c170825b011e08cc00181f904b6023c2d28455065207c4926804100e2197432486530a5e0e343e3879304a2424c9ac828080e3096c0478455249a01043aa923103c24ddc0d2800303f208e40f88a07026616342c3832906ae16943e687c50a5e1d4c5d1823105fe0a0480e80f302220ba412d808f047204cc2c688d7118a13447b4853b05b22e1450d4041800607e412d808f047211540f88a07026616342c3832906ae050c39d872b0082197432487af0f7601742e9921b081a093c13882df02ba404c0d280e28083000c39d81f904b6023c11c845503e2281c099924d06ae010405c80bb043e48fc13c936a80831cac0f883290f2a01043e58f1b1b2e1e4c9378625034e3c7c7798ea100a6249469683af1e6d01060f0872b0e7649340f8832903f216943d8852f00e2069c020407186520d5c0a18d3b0ba61f64804936b04de48ca020c5a50a5e10541ab85cd25ce010407a83fb07ea0252020c601075e0d5c0a1820d03a60b3c7df827b0612088431583db07c2010403841338b4a276416584ff067a061208bc35702860884113921703a6064c8fe410583e6278a079c35702e6107c2a983e107b6111a067c4ff0a0a27a2059c191250d000e12d808f0476000a04ac39502e5018e0cb8a0e809f273c0f78a2a802f38cc2668ee880070a1c260825b011e08342d280030456089404a847110423c4c74e860f02ce38e40278063091203f49188017020a376406b80f310763d5c0cf409584b6023c00180bb012a11548ff83052025025612d808f0006087c05d80b9050e13041ab85a50a62285c6128095249a4daa04ac003050e13040b785a50a62285c612825b011e087c1ab814303060c8411a8309019e208c2c2884121060c2a00dc5071419000e00d85a508e20a1c260801b0166237404a826511c220744108083020647fc0ba8149091216340af825b011e36346ec80031076210c11982d916b60d9c6a68e390f1a012406b811705263c5a04ac01b0166208414385a511ba1e7c2c6825b011e060c11a80948167006c14384c100c716942988a170b4a20845dc401b850e130412d808f06ae050c2d2801b015e425c11086cd060e0ca4190818280370a1c2c684c104b6023c1ab85a508aa161c0f082330d221e3405988dd23fe040c23e801b02e603f42a89013034a018c974813d01c7009479183751a8e297455b84ed1575018e1ab81730aa214d420f837b07c20e8425e83950e8a3e1c69d922e8037096c047828708aa05d426081e10d221e3405988dd0036141c18d882314521234515401b850e130422a832904b6023c0f0869101ea1e3405991ff0b4a006c6568d9706ea018c0658f0480c71224239843b084e3b649668d0501b2101200dc28709821154194825b011e05d40f0869101ea05ac3c680b308fa040c24484150286169429a83af06f60cfc03180e308063ecc00d40e3839a071c1a58283081a128200dc3290d2203d408188dd091208cc0a483570286083412d8403259a019412780e3075a380c804860125ce006a07ac1c5039649e200dc3af08064b3406a80710082070c07a8feb003503d66e78d051b81006e00d80f510763ea47ab88a5033e))) (q (q (ReplayFast.packedGroup 6 0x9403f40d182ea25c2067c23300fd02f611c807e8177000c12589ac811f0c344bd407f933a00d42c7807f017a02ec04789510ad22bcc5ef89f714164f345079327140a0344067898481a306a489991312122216433984fd08a2045c4f340cf97be090c505408f817600d41a3858f00fe02f412d89d512a2023c2b48af31e7a140c9d48af913ee261427e845d01d206bc34e890713cd02ee03f8175006a0d1c2c7807f017a096c05d89d5061a023c0758893112a3d0c7a787f30ea6033c50280d1141e159c3f087e3091a066c386867308a21174506907313cd034603f80bd0286006c2d287d3223a28341cc8b8d140e16847e28645256a04a420780c100c2450a067d0e51736283a05dc0350b1e01fc05e89d503ba27dc2b28248817305bc502408f94162ea44d9407f92d62e944ce80bb011e164409d80e700fe034431e8a07000a1aa442a8f471e9e235c05c8079019e283c2b38c3b103e1174129818f14ca0bb45eb8ab30e1a0dbc8db40cf803619442d58567145902e635488551e9e02ec50689b3220e283a03fc0bb011e039c06780ef0d5202dc7a388d70f6a03b485e8753017201e405b90bd0ea649843548f4711ae1ed44498b7900060d144d78981138227cc18a92d300fe274427e82db041502e635488551e9e2de400d80b913ca28042958c3b08da034a076c01b01da01e44fa40ef800602ec354885b127a03bc9df8265137103be001801b04c5033e0738243236902ee5d2899d01ce16945bc80bb1fb207ca05dc0e7011e02ec354885b127a2de488e9299236a4f344ff40bb81ce16947ec80ec811f267407380bb006a04ec35488551e9e023c07780cf0c7a281c587856718764d9440f90d708ba2b640c38ae7154e0bb42888ac2819f02dc85e87530d52216c49e84c121662c3c2b38c3b26ca275c27e8a17019e11b44e340ef8d5221547a78a0f21ca26ca05dc0ef0176039a077c99d16f207cc0d88b7903424d92076c01b14062de44d440e781ce25aa075c30d1789039e4ce86a910b624f400d814e806b284400dc01b006902764bd82eb1361020e2b289b08037020c075809d01da2ecc503801b25a246bc50781850ace16343268271140a04f403c869507021ce40ca920901ce279a076c09d0b46050407587d50266160c0768a070ee6001423d8fc5110e147c63e91471f0a13c2076c133013a04bc00d80ef0ace03ac968830d0b4a163409c898b123627f409f89a302ca208c68485ab066e23644e48f4f0eea02bc12a87e323fa19cc1c080ec827f262c48d89fd0b1a159c687833902b6225468485051e9e1144154413982660274097801b01de159c18680eb08c2229c61c8bf9209a260c19b8979027225f2099c09d025e03bc075813f140e31f435989851416159c2308132827f16340c289871872285209cc1650b4a1dd405782550d6647f41c080ed0ce617ac3718bc3121613f440e8af70f9104be04e80eb25a20d6c00d814104b618f42c6812f027246bc94285cb0c9a1a5c5078567027a488439c90a103dd04f642b830d03ba16ac470881d178a267209cc63d0b1a006c18680ef0ace208c2d588e1103a2f14119899c825f18f40778185140903be04e92d1141d03b60b281ab02a62eac8ee855708e61112075c083013a4b445068a0f220e24d440e826f0037006c4ea409d803646d2041c01b26d900d600189b2803708e400d8035013a1434041401b806a02f400d4083806a02f45d2403581d6027401a85a316623ddc9688a3505aa1acc0418245164e0d344a7895912aa254c4a1858d09fe065a075c09d006a168c5988f7725a228d416a86b3010609142d280051c26253c4ac895b12aa254c2988a170b1a11e438d80ed183e308c20b8bc2806b096c12285a5003600d441080ea806b02749a28325048a16944418c2d0b0a21045d285cf0ee223ac0618823043200d45e88da51b1a04bc8b1862108e610f413f8d551afe0ebc4748d288037091400d80ef03e6159409c40ef813a12542cf8a06803709142d2801b1c2603ae23880c30432363200dc4c1013a0c9412285a50b0a21045d288eb0186208c10c8d8d087a2444077801b1b2d020e12d809d064a09141a78083174e4a141a6813c810702745d38f770b462cc40a48245010600140f9863d02d5020e12d814902160c5c2b485a50982285c29880831bbe23640758849236627e209cc00503f207ec20889a0813b08fc04e8175048a04fc09c89a3128a234c4bc4139930a027405e813f0272234c4a84139800607b4122898b12b204e40ea87cf048a216489a8717108e288c8569285139104fe04e80bd048a28944c789a712ba04e40ea8315027e346489a80b10a8216344238d4d144242b409489cc813b09144b5899d068a283c2b3882304320272149ca8b016e294a143d2b90ed61a220d2c1a51a850a1630e82be80f3195c2338db906f614ac21383ff00b6404c6998079261109ee3c8935683574cb4892852b27c504f605790970b46050c3ea92030cda4d5c998813c825f43ac1918b27069e1f5416d87510eea2db482c88b5201e06ac0e9805780ae04ba0d7c0eb140905a688882f7035e0bbc3b982bb052a05a439987e883570af415f82f103561c6213cd1ed138909c6164909684df0b341b3407f8ace1f3c2c6807e84cb283454a8a0e84c726f45168a951455093e4db88f31375) (ReplayFast.packedGroup 6 0x83c2de414597662c9c0be413d8142444417d91130d86167c3b981450aee09dc23d903b0279069e1e289e681432ecc3374039804a167c3b984910a462ecc11a8039034e16f201cc7730a4608d401c808f0d86444417782f72226167c3ea852308de15e481d92ab05c2040432487c7201e174c39e8f650cd6113405087252035062612481891a4e0a3c6b0418985220622124cd411aa5090e8658d0e846b444417782f70a461dcc1708101038e09f2117cf9f18961f92109c76d09dd0426084855e80cf18a40338cd284170dec03641eda5ea07b462d8cc4840f44dc1d441fb95121ae458d4035806a10244f341f9859e20f47fc842b1f89000605d8003117e00048cb41f38b3a00920f8c177004907be290802483db032c0648c4c83bf05e401240e3880e038c4f341dd80ca3fea0edc1430abe02240b94129880604a44f3406380c6279a0ead20903a506c619486f283570e0c8a241a983563cac0d48f34835706ac3cb87a31e4506ae79687991e3506a63ce8f208343165c1a48f471e864bcc3f993bf02221d4c61a8a06830715249ef41698b322b2a05ec1f7243d00de0b490eb006e01b49e680bd0dea11a40c140bd8c86193401b8a8124ca1c9c17984aa806f02f40b486ef0af600dc2de859d21d644240be4037806e1ba43dd889e806f00dc540806c806f14a429686ef033a1ccc39387bf0af61bac86a81a11c163adc7ad8387006e112c3358d9303a506862bd86eb1f3e19dc86a806d0b5e08bc6c98207275e40dc0e941698d3201b2096c6ef0575037e2be8b7302ee0504248859b0faa067488d911d21d61c9c237842d087a157c48880df214a121c096816881cb0394261419b871622bc1c441979be207a443088f90d09054647a851881d31f3c10940dd862249dc8ba870d0ce62e2c7ed80e902a203720cac57506220d948f888950e1a21245a68b8a831f01847fd40bd80da063c5cd80bc831f01b49e68fc083130a6468b408b81160c220aac27b0611053e96e82b9002904fe2c2806c81c704fc0a780e302aa32620c3c5cb183105d60ba8f5c830b183c83641818f8607343e34175972600ec7a9412399721b6c65d4117822e048c36e86df1e4d05be0598f5082d71a7c6dd416598f21c34074828318ea31cc24b826082b7416431186d10cd6112a0aac14f077632a20a7c13f01c60f441dc8c9a81c70f541e980e2827f12749ba83d707823baa09ed1471fa504e66af8aac82670fa47ff412f85de499a094c12914fe2d445e7412994fe04a41e483b1193504a664783bd1d8d045e7978f290dc23c4a04ec575067a2d2c1af88950e1a3d3c04e41138b360be40ed81df04da41f2087c3a5217618845f2409d813a1f32082ce731a9a249c032908b2401040617087ca81f7067488e810c81eb14b42328e7881df08e44ce40ed8b8e4b7a075c345016e0bf48fa4087828248fc043826881cf08bc03640d387ee35aa001c0030bed03460018154819f000c28940bd8006255a05dc00308c502e602a9218813b1454983927680db000c036407f80fe020a047c00320fe01b2041c35920f901fe29f910e80f310ec81a4035852e07c401a810f07923b5201ac3d5272500960018a08803716543fb40138d722c52002cffb07fd000e05e936d000626cc00986d9006a0014012801b00fe08344e282c706c1001601a80250036159c0cd8cd508ba00145038a0d0ef601e44b585a10252279c1ec80b880f30d744344005806a020c012801b0ace335422e845900261b640028185011e0994502807913cd023e2b3833d0b1e01fc106898325a64dfc572910b11261c7438986750ec63d0c48986c10fe9020e03f82370027001401a807f041a020c009808f013a0b1c05d83611449027612689cc8027033c4118005144a004c4c580350b1e027416c40cf802600d42c7801b1872261200dc005141d004e04180130c7a020c01a89dd1392498406840138c7a00d42c7807f0036118400985670b56235c11a8f430209004e31e8005003627843498012817700d400288f3141d023e001824e8107208c0418035000a12345074083904600d42c7800501060b640478a25131602762b3818901a1023e01a858f000a020c4c28c39141d020e001807f046a26b404e9221014a18f403f8351000a00d42c785a5017627844ee818123a603ec18c846124623ed40f0867325ba4a549964005800a2e6c41180cf004a00d403f80050466020c1ae83310b4a034c0478a0701ea0602047c003067a023c4498f4321662712069c0cf004a00d42c78003067a01fc0028233011e224c7a190e701060d743e9814100360b8c0ab804f236a43ac75c8a070b4211d2041c0051736020a047d2d3011e0d92041c07f000a020c19880cf122e1a3439f876f020200941ae85a501a60602067c823004a01fc11980350006033c4bd8af51369033e012803508323352041c0031366208c0128035067a0c341b2889b1172020c2c788931e86439c3a9835d236a16b427e80cf159a281a067c025006a2e345064083806a020c2308a230df62852041c0350b1e10642d54005806a00940028a0701060274001807f019e08dc88e81b103ba352c66a897a819f01fc4ff856508b2352c11b898c81070cf40018b8d0106044a04ece13006a009400180cf013a13cc66a409d813a26da069c2dd18524d4c88640259c5a)) (q (ReplayFast.packedGroup 6 0x193c2148239207508b630982f48443014c1cd4217842e3b2c64582691d85085e10b82af04a63ba210bcc97049a327a10ac4e32175020e5f280832075078e32781e3141507ae14a8cb883c7195414b41d7859a454c54b88930a7247ca0eac1e5094a05ae2e3816b001e0ea20d9cc01046a304a038c7c100e1065610b849924ca2a0434c883f08a505ee85d909918da34ba0bcc1790496098c64a4179993a0a54764417799723bdc1298ee082df05bc76b82491db505be15682af1e31022e045855e82d717241c0841282ab0b2c3ff410f9e3608d478240f981f23b647828295195903e607c8ed304fe325207cc1a7055e329a077c1c9050503964a88e8b13650246183809104d209b478d40b79da6329c1298eee816709140128179016e26140bd80b2816f00940bd8951141602dc50887eb11a6283a05bca0b004a05e44b58f4501dd02361198a1105d21b4c061803984323682006ca11001a0094046807f0ca601b483f810f11fa00e42488a0714160a5c09880e51c72391471885bb04ca3902046c06d011a220c01c8a07043202dc0bd8a0f12d627542ca8f4a81cb25ac08a89c4816f0234059c23f02f9023601c8a07092204c404687eb02f610a412289850186086426a896b042a348c505867b141d023601c8a07092202344be897912c225fc2ca80b7177a25ec0968f4b131d023601c8a07092202344b18997132a010408a8bbd23d6264c7a3812d112602cc4d3408d848e00e4503806d011a1acc075896a811b075c234828717c90036508808d04660032048cc9d1dde3bd42dd82491de50236012806d001a220c2d1835b028600e42bc849120fe02bc0bb907d0d661d4c3b5877102f202340488d4d02220394901903b228e05bc09e84510b7603e40aa862d1416283c4ea89c504860cdc0ca894482ab03e439e890e81f326cc4e2829d13a90396120800c812300341208039015e01b483f9099060602c41ad907d0ee200343b5808d02f21acc0bb85791106168c0a18795240640ec8a3816f08a216ec50789d5141625444ce83130aea0da41218903012218b42eb8307049224c477940b38626343c1bb400d86b600e4036802520fe02bc83e800d031e249c6a6400d8166009403685790b46050c3ea800d01ca10ac2af8a0f06b641f43b5907f00724c5c93a8f6c81cb0094036800d08d20d6c83e87710ed602bc2dd817702f203e4332816b25ce40445d887cd05c2039207cc02501660d6c83e80f90f5e227c50740f9804a01b4006846902f205dc057824703c601fc07c80e4801b0d6c012907d0ee21dac036907f0af22dcc5da87b102aa00340b5889e82ab009403685790b46228c059835b20fa1dac01c80af20fe050c0aa90211eda451a0aac06d24ea283a059c025007201b41ad907d015e41fc2bc85a30fb605540d9807f2132194c0598b7302ee228c0bc87b1001a0e142fe8fbb1a9a34d43dc833305622d0a059c025015e01b40d9807f0fb605541ad907d0af2168c0a187d501660e04215855f027a05e47ea40b3804a02cc0d9807f0ca602bc3ed817901f205dc07240f981f207aa072c35b20fa168c3ea8333045608849ab40b386b606cc03f8653007202bc036907f21321b2c3ed8155092215e42d181430faa17d4973800d085a157c0bc81770b761f3411082e101c900361ad907d0ed602bc248814300721f545b9817702f204a44f692090d9e00340598d4d04b20ccc11641b380da1f6c0aa8179048d05be2bc88a31eda16ba0aac35b20fa1dc43b580af20fe12442bc85a30faa23f42348179239646bc362868902ee06cc17389ed176a1ec40aa816f032607520aac1430666055218fc09714210c762bf90068633128c8ed415d8632360200bc15d002e13242628e268637029403643199ae6131c68e431799da313c1248cee862b32541268c9c861b32cc1548c9486170c2c1868d8304aa35da186c20f04ca35ca185cd811aea09846c74307995a32cc1328c9c810b02141834309816a1b145f14307885e104a182c60f028a198c43588710e1e3952180cf5902890bfe13a90a485fb16647e242fb83062da217cc46700d90bde6f982ba85eb339c14c84be85e3054c97d42ed80120e32175c1a111250ba604c8a0a842b045410a89cd132a2b144be42e7a43a344c22542df8192033462c42db82f6009216cc52d111d0b5614b819d0dcd0b3e0ce8efe85971a2c40042c980620e24163c57716690af61d7863685770ebc31d42b9875e0e5a05dc3af01750abe1e689e6855b0f3c4f342a98796279a037c06f13cd0a9e28789e6852f117c4f342958792279a148c3c713cd09fe1e989e684f714244f3426f8a02279a136c3c313cd09a61e089e684cb0efc4f34263877a279a130c3bb13cd09561dc89e684a70edc4f3424f876a279a126c3b313cd092e1d889e684930f5c4f3423587aa279a107c3d113cd069631889e6833b18d44f3418586020692000c3bb000105463048150829f0d4c0a7401380262c720c0c3bb054d043e01c810e828b012c0c2410587c6041209ec4e71bed034e2f780d282330464012412d833a0092083cfff278a00d206fc5ef03c90286008810680731dcc01c80a10a461b0c8898145025a2a8c83f813d208640ec06f874f030104b610780a10b3e148c0a2857d025a16f2107c0a1041e023c4f3420f8142167c29181450afa) (q (ReplayFast.packedGroup 6 0x3bd411a8c9c81fb04c407e82e285d33d241dd42c785fa108a143c6f904590a1630b82ea84a70a141438f1b055a3b620f2ce25049638e20d3c0351ebe038a0bcc17905d23fb20bcc12b1ebe017423d837906da05e42af816b0716079400482c682570acc1c3812b0712171c8ca80e2805f0de41b6802e8103069c04042398de20e8210bc21704a6085c11c8c8d04963262158c3d70c32073c15843d78c323c8a11cc21704c60a54762407f86d201fc11c404b8096415a169c54b06bd069e0d3820f05a5069e1eb8255034e3b1a1ebc3d71d990f861548ef4849b093c1268f1a87b3099476f43d7849a3baa169c08104ca0aa476141938326004c0e9414b8ade052c24f42c786da0b1c0bc800b05a5051e1a681471ee50e8e1bc82eb03660e8a0d6c2eb036606b21eaccc91b12033463043d386f2128a040c0811d963b141308ed481030204774824f1dfd020612582911de1009604080248237046c0124083810600921e8cfa300490f3e44f802480df01bc01242d985b200921e6d3e100490bee17d802486130c2401242c7858e0092164c2c900490246048802485fb0bf4012406780ce00920d0c1a100490f2e622802487933e9401240b5816a00921e3c88f0049060e0c180248337066c012417582ea00920b4c16900490f16451802481f703ec01240f581ea0092089c1130049023e0478024878739e4012407f80fe00921e0cbe500490efe75a8024877b3acc01243bb986a00921dcc46b00490ede83e8024876b24b401243b391fa00921d8caa300490ebe53b802487570eac012427784ee00921d0d3d700490e764868024873743c40124399a39600921cbd1cd00490e5686a80248727248c01243859c2a00921c1cfad00490de62cc802486ef146c01243758a5200921b9c52700490dbe291802486db15dc012436b8a5a00921b4c59b00490d8e234802486c31194012435f8b7a00921acc5b900490d5e2db802486a716cc012434f8afa00921a6c57900490a261448024869716c4012434786220d163ac81e2868324ac514423986b208e219fc0250af2185c80785af0da10cae195833f194a0a44658433f855a0a54784432d8b8e0e32195cedd192608d47684325a4c2271205cc0b91b590c8e8858a0e8643016c7fd43158b760092031c40500c50c366be9288860b00942be8141085a2d52181c02501c611440484301a13e0092166c2cd00490bd670d84c71d590bae009865e85d3002471442e799723c441318ef685971dec8cd42b19dfa09a465f40ef8496098c1308eab190e3af475b900101dd06163f7800c8213335c0c2408986960422040c08901023eb20fdc1fb16250a767908efb04ca3caa144c285050e41dc1568f1a850f09241578ede850b0c34656425983660a1432f425384fe09540d38c888367004c7c1417982f206cc6018249165506ce13f820f166505e60d98b2e816f05e405b42439c62132477e423f866e395a08dc2eb023508e60098f6e82330d6c08c405f80be0a6a0f1c593067a3d04873419f92a602cc4ae894b03b2256a0bbc2b11db2090c65641098252074c9cb901e820b0c0c9048c091a99022e0458108810b10ac01d84a52705020e2bc90868057234475d401383c6004c2f78655004a00ac0e08fab016d00ae00981cd03c6193c32a86530be239dc2f785ed0b8e17547698e9d27b200ac0c5885d1eae02140418105207608348538eef211a385c07c4105a21e02bc78980c3028a3632042cf570bda3c542f58f110b8e17546a78f130c1e198c0a28f551b1a1be470c8f171dde50041b6406f85620962022ccbd055e3b92009c5ef0c9e195400981cf08e601147d582b1050d01166408e93055e16ec75040138b8e19540428e190ca6193c0828d4f08e617ac2f6889f08de10540e685f10bde1754022806f039e05dc6438cbb192a31ec64e866300563a0c42e88651eae4fb44408013214d01be0e78cbc808b01ac0378177008a3b941298efa808b01142ea819f1d5639ac7648e8310ba3d5c6d490031dce0a241b6419f808a094c77c8ead1cea183c3318e8310ba21947ab8f551102067c009c3790e22004a042c6530caa193c0828d4f08e617ac2f681cd0be217bc2ea81cf00ba08fc0428c651ac635c469f8da3008a0abc129825f1b2e35fc82b8238810b17c42f785ed053a01bc06382cb0be217bc0428eab1cd63b8c1808e82810b012c2f885c9055e094c16680851d06097c433885d20ae0a247ab836d028a3cca042cbaf1cea336c73f93c5010a16d2166c5bb1d750a766438cbb197a325463d814500562d4a11fc23f053a32ec65e8cb9192a31ec0158304853b01bc14e82cb9dca16ec1578f20853b16ec14e87a7055e3aaa14ece7f1e3e0c1478e423f98ca358c9ad8d711b46094c3cd8d7f0473385c6d2416197ee3542082c1050c9e073432a81cf08e616ec2f7816080bf0a4c093883500be25b20b0ceab190e0abc75d4105839e08fc327865508e616ec11c85eb0bda227c0e685ef0ca60a749e28e87020a2e4c68f82cb02c20a3c7204161958e4d6c16681611c810b3652592a112d9058656181611592066455742cb88e62e4c165828f158e0a9c56142cb9c4a0abc638429d8c9e19540e785ef053a0ac618a8269055e3b2214ec473050f16ec12cd07920ee090e1298ef2847f193c32a8b29235a2004115903a8473) (ReplayFast.packedGroup 6 0x5f40a183570115023e0e581ef048a0da41dc800705f20d5c0be8e95212e09c490981291ad23f341c74037876201b2003c08f048a001c4ea80370cae0b741658a0700e21f2c3a983230019040603383ad00ca0b0a04bc6bf06bd009e05981f302f9001e11d8657006e01c417c80270756049c2fc8007012e0f2c1d781010e9e090426d91670de904060388100800f0be40388127004e0eac2fc802102d2001a010c0c3261a008204bcc09026200861c981f306bd001e01081c305c200dc038865705f2008401381270396038c7d883ab0bf21b640368db90e9e173c26d83ad0dea42949078007012e0032093c2f900e2399c0104027804e02f61e5806c804f195c03882f902fe41ec01381f307320f141cf80bd071d009e7eb82f90cae1bd4122807120f605fc01b8a0700421ecc3a987950262030c09381cb01c607dc3c983ad0ba21bdc007801113d60f540a88db905c2070c6ab80271b02347473b8ce31a15009e0ae802705be330a013c027092e31740668cc682bb315c0668cc082a3090435740218cae00dc038879505f21b643e590410ea6093c0bd835f140e42547eb903303e607dc31282450dea04c406181c5005a09048ad8415024e0574010829305a235dc6a285dd02a10b4602884c70006363a149cd5d098e3562010cd1b1a4a34840108d14824f049c149424f869a01b2093c127068509361268ef307c23b22126c24d049d0b061b682b2824f442c09342b584f64f2a14dc1ff0129093e1ec8ed8800f093c00380c9019a318a127ccdd18a633f46678cd919ee182422485dd05ed092e77e8f1704c632fa10ac36906c64994540819505de3d8c3768128842701c41e141ff80da17a4038803103fe0e640f98e510cb20c2c108c23b043107fe0ff8207852e282a0ffc03100e2354417d807101e6281a0f5c6050c7235f4673413383e605ca038c31500e21f041b5836f06ea04cc0f581ff1e16329c15682ed1da507fe10382ed03fd081e14a8291196507fe64a82351dbd04ce18a80710f820dac0e5818a80e30c541b7836b02664f1403881cf016d04ce038836b026604a466f836b06de01c4099800d0fde04a46d790bb06560afc18f413386de04cc1b5807102e907ae1b78132830b38e41488e4480e30c540f5836b06ea01c40ff818b1ada171c2e485f504761bd40c286d683ff01c41ba81ff1ada17d418a800d14161fbc7be811683ff01c418a81eb06d6062a038c31506d60dd47fc87bb200201c432c8a0b13660a5c9ec41fb8c2e3f3a0f5c36f06ea0dac17641e583ca38c20eac377006a0d841bb8252837b0a6c0fd8da082f70de40f7835e82eb05d40bd824b05223bd20baced302ea3c2a0cdc36902a9062e0cd83890316098c659419b9e163bbc1368ca6831709841c4417b9da63b241308ede82eb093c777416d8faa2f8c2af914702da02d40b7c37d0709010e02182e7023b0c540218cb91dee09a478e40df86a6021604280de8087010c65c816f055e04720b7c1eb1e21047618a8f1c808701b4021816f023a3b840ba8fab1d4630dc0bd8cdf1c2e390c798829919ce21ac4368ff7108a066c260837909a60ddc8aa84411ff2378467d8e81058200642ea85c703160ea412d90a4833705ec18a8f070846032c6cc417b9f563a8c1a68c371e3209fc783842b037a3cc40bd8c6d140e1324721417b8c2630dc26083790abe1394721829919ce21b442288cf22aa34e46f08f651e4905d6770806d008605bc61b93c51fda00249c182fd08560eba06ac36f06f2084c20682b480173d7c1bc80d50336002c00483a905a2171c1c384a302e905be6138be70bde170a08ec043192232bc2f7861b023a46541c5411d869a17bc59b8c37278a3fb41bc8009071a0ddc17e842b06bd010e61b804319222cdc08e8cab041e328c0b78cb71eca319c0ea834d085606f47d58f3118fe05ec26083790abe139470e8c6e83ab17e4815838b001600247af82d107a505be08e8cab041e328c59b8c3702de3cc403ec07d037a189485d80d5075200240cd41bd869a10ac10a416f823a32ac1078ca3166e30dc37c816f069a10ac7d58c7f02f613041bc855f09ca05ac637417b940e31b42648c6e82df047465587a3166e30dc41e8c771cb612240138c671ebe0de406a411d823a0ddc72d811d06ee3fe463b85dd09be31bc26e8f3109a60dbc1bc84c1166e30dc2208c511f56008c63f8ce710d63fdc0c5825b02d632dc7f9820682d71e5c143411d9b5e31fc1768375095232dc2118c5f19be385c84c8c6f1e6205ec65a4043808605ba06ac1d51015010e11a824900863c0406a8f5f084610ec6c880c719e90356124823500863c0460b8c3706f203541b6847b0abe10ac0b581fe81ab396c7d58e9f00f233d41bc84c1182e30dc1a6842b0abe138c2728f311c7a0a64673886d108a45540638ddd1b2200ec1968e18808708d418a821109820ddc26e84df1ff23cc471a8e7727723eac02185dd1d360a64673886b10da3fdc422818b22aa047412d8dd701aa06f2108c3151b5e3a6c176837509523c3c2118cdf1c2e42646c28e351e623c340bdc21105321e5c4d2817b13950bb61d383a50b8e0bb20b7c2350c5a05bc18a8ece84bf0e440e781c5039636f46ea8dc704aa0eec6ed8eb70506378c12f89b287af09846ec43bb877609841488dca877737441258dcc8713))))) (q (q (q (ReplayFast.packedGroup 6 0x17147fd82e5022d042663881090492045618a8e4082130d840364107899a131472041058bea07cc0a1855f087e1a8207fc0651bf103be38085f90abe128c7b640eba0063f7c11040e99d7203bc75640bd847a284205ac34d06bd02b615f8dfd08b60422012c0251e9902ae0be81f3078d023e1b0834d02f502062008216806f13240b5402784863bca007c1b3050a0f02005c61b05d5001e12289d500da003c01b83690016001c3ca80a5004e347c18483bf0a660e040098174804f003c1d9806d006e002c27e80070f2a029413389c506ce224c44b8f47102e020404783af140e1d748f687ad12d618b4013408f8766267419c8037000e1e540528a05106a283c5cd8395032a420410a4081800e1e54133800f0766267419c80370016029470b83bf212e0f041d7817d0cee0cba013c1050315003e5088027001e001c052895103be27541888081075e0d145034081804e077c4ea833d000e003c4a887ef140a02ac2b783951e7a2612013c135001f01b45cd8a0f000e0b6c0f8896b069227545fd899d046e2614969889303320684502400b814a002c013834f001d009e013806c801f05ec503806d014a0d3c1af855305b6002c01b8183000e2e6c45480b48017002c1bc839900d9002e052800b001e08e4036400f8016029400781f306be0e64160400f801602cc0078a07278a029400386bf06be0da404a80ad01a5003e05283c303e631ac0be400b8166002c0f980a5000e1e540be80811ffe426408383a7074a42ec0d386f5001e173c0d489eb17360bb48ff8190810302940038a0704f63c1477982611e35002e052835f07320db404f812b1ffe0202003ca0d0016052405e80eb000e01c4052808f0256009e0138398811f28340058149014a009c1e2400b941a01c40528951069e0d7c0478a0d000e01c405284c101d20294506807112a203fc260834f06be162c2aa81f10282039c0038115278a3ecc84c84232176002c37a87cb0f86110c16284b307360bbc179823113aa25ac428899c822b001c03880a5053503fe26080a500e2001c07581ff05da0252075c00700e20294074c1070cb20202073c2db12a102d64ea8a05141e076450840ad93aa25ac5078a1124c2046c5fd89c5136641244ce40ab940a283c508856d0e2a4dfa054c46f014b0d8c036402f86ee00ba04fc03502f2038a047c379140d022e9e2817681070e8c0ea405f9d0e05da020d20f06e609ca01bc05f0972196c01b81ef0166017c339836907720ecc003806d0d2a1a7434c8309140e030c4b5821904f204ec42a8f471e9e224c0208083257a06343ef8340810726344e589a501d228a2020c041010626348e489de810701040b6808323920632041c15d131d017e32d83b305f200dc045805f0106030c04781ed07ea039a047c2f90dea0ecc04180c300be00dc0f78a07048a1b1c36286b3000e01b410c896b069a112c0b7817d016a174c098815704a20ca412080ff015628343fc92a48107017c01b824506d20ee41d980070286425c041812704ce0d6c1b4808302e60be41d9803706ae1f5484b81ef07724cc487c81db0182015402f808b26b9020e1208167212e0da41dc803703de07c4003808300e60494047936f013d020e0369097006e0d6c17c83b31b661bd40f7827100be022c36386c5000e020c0ca8385083a0dfc0a783f5013f027c02f82f901471f5c06480cb18a9027e02f808b05f20f5404f92bd1ac5027e17c8245076607c437a86b3000e283c4ad898d1396277c4d2833721e5017e01b81ef05f21bd41b483b90faa029402f8135275e02b484b82711b7e0dfc6a680a7027a051a02fc2f9048a0ecc05286f50a9e022c01b81ef0d8e1b1435983690772001c1a790eb03e2030c817815900be027c05185cb016a04c40548251248209f40da8219031202ae503896b132a03ac4be40a98186055c10c8d62814701cc1d980c3000e0be42e993971f6601940e9819326be08646b18d291b4634446ce8ff51aa9027e051809f02b207c48758ffb202602a42e9939706fa07142ff821f0d6102a62e5848504ae02d451b405f8766030c1b487d5102202ac2af90f9090e0e5c1db87010e120cd4140815700be358a052c31b048a05f417c81f5040207f41ca803703de1bd436386c506d20ee43ea80070286425c1ad8fe703361c1c35893570ba636fc8ef80a8811700dc0f782f90dea1b1c36283690faa022c052814303e2425c1388241015a072c9cb81290e0a1102052c0a521d604d2052c2f90dea0ecc061808b058a00dc0f78a07048a0da41dc800700da08644b5817d1d2a05640528d2b02a20b8c09881550ff228340b68d27022a05a44e6416d8eba27120a8c7d5054a0e5a09ac24502f9049e1aa81ef06d205cc1ab933121f205b2045c2f9006e091437a86c50766001c0db81cb011607c4061806d03e20d3c0f78083070a0f6c1be80b505c604c403481b081170be40e58241058a00dc0f78a07048a1bd436283690772001c047808b070a05f41be9097016a1d4c50781351476049c4ef4135941e05740b4815112a604d44a54169937e126c4e3415d92fe126c4c34151954a2752093c98d154a272a047c03703de0be412286f50d8e1b141e7817d212e09c47c7812881170be4120803703de091437a86c70d8a0da41dc83b30faa023c1aa839705ae0a841998b6d21f2) (ReplayFast.packedGroup 6 0x2d0465d8c81197e0a4436f8c95008232f42ec879703d501062e385cf00e212a489b87470a660e1c09f83d10862136201bc0371966001403880010082011600382ea8083187430d8619190232741258299099a03aa01bc0050002007c7858037200237640208eef008a3c5c023861d1c3e3a72023c071000e2352022c071007b001c0d94037800a02dc0388025800e002a00fc007040d00160028009812a03e4004801f004a3c2c13f8cb2804b09241078ca6803f025407c8009021e32b2004d3c506f20ebc1af834d0565001602e8001000a094c0048c21195a3c6c1368ef3003e3c8c054842b087210ec7d5811d19f23a84673886b1fee37c40638e7f1b2e0b1c1ce401f995a09b47798c21003d00260028009004a0c1c12482691de9009600c8253003f017403e401d9e563a246718de480332d041248c2e801300141298001003e1324503837909ee3e5c1ce8d8700f2047400c8f5b00123eac845801d1966320409185d70f3a07aa00ec2491d1233fc75285e303d2007200cc01f099206a400c401f997e092479640199f5600641248ea5050e3caa00cccb3197a00dc6404005800a0e440bb8f7f0002029400f8025140e041c79181b30f5e14543ca8f2101b232b467c801910ce0a3c02340259842029402e8379035a13dc1e680850f6e1ebc28a93831bbe3c849c0902c803f00141c88177014a01740008269098e2d045038379035a13dc1e687b70f5e32f40428c6903f2338c0b24005814a0004002801f004a05dc01d803d1ba639d40258a07004e01140d9404b800206b427b80458f5e338c77d4025800a00247f7401f800a00247f78ef2800b001477993c50002029400580250f2a39cc6cb84c106f2007c3de87af1d763c8c27a8f9709063eac750804b0c26096c710810d1bbd007e26080a500163c840228f230a2a007c023c1bb1d41007e6568ed9003e02940058795026d011679080a500161e5437c8fab045a3a82002c047000a0abc0458379098205dc7398c65014a002c00080450f7a1ebc27a8f9709060a3465f8c870f2a012c309825b1c4204346344045855e022c0528177001613045a087950c36017400080450926033c4648f5708de3eac1a680d51902138c6738cbe808f0294023800b035a06cc0138a06808f4e0c244805d00021e540128bfd079a281c01387af0a2a3bec0dd81c706a63a5c73a808527ea05c2012ce29270610ac7bf805d1ce64f145b582fc800b029423780a502ee002c3ca8e731ae2000464a861b17da01741a68fab278a3a4c260837901aa138c2af8ee708ee339c14c822d10da1be44228fe1008a40c406780c70f7a373c674814b057e054c518400197422e7c0008e39014a01b41b080051c8a0094718861b1fde002c48f93c5001201c4638837901aa3f1472082af27063892012c0011c7201b41b0802518e209a408a4025800a073c7224005800238e408a80011c7201b41b082a904ca09247128e310bd231c2000c06d0002389400280250bde011c718825504c6390463880712002070475b8db71c22392c00381d1039206cc70d82591bf60a0c726825d1855011e01280050002389422880419fda4f1400483af2705009600280011c4a391411a826118e2423c7184005882a00047128041011e0dec1e381f3000a391422880011c4a01040128e49008e31c408d80e2808f00047128b1f1c6245ec69480c9009a3344001920f0211009672280011c4a010402380251a51011e36f80011c4a032c63880bb163e22f409c8e30804b391436f80011c4a030c112820d1c2200946388b1f1c62014c00140259c8a3904228806b019a113c0718cd101e236da002c0011c4a01041e381f306f6034c1ee8c711c62011c0028e490c1a032c06682b91a5233444598fcb018621c4708820d214d00160008e2506f6034c6388041078e07cc065917b1a510006002800106e2114414a81e5123e31c2002c00518e2000401283e71c620154724804700da1054000837108a2001c19f80671bf63a144508d5f0572032c30a8fd080cf071c000405580da1054000860d219a22b47ce81c71d0a37ea012c00518e201b4047800106e211440408829019634a2002c06d082a00041b8845107fa0fac1e383a11c620da40f981fb004a07247248d291bf618340268e851fca0ae2000c06d08a206147228371000233441e480cd0192154c2078c711a520f1c0e283e900aa03046fd8e31044a0604708400188a206140478e450bb60dc400086e10dbe391c7248205000a36dc01490591c222eb4718818f064234a40658c708067023c01a832107fd00162288153275e00cc1b98004806700cc9d980a6800311440c28e4506e201b420a808f000231c4094801f019634a40c78e490c061712000c451030a01b40478e450bb60dc40008e41078e0ffc83d920703e6019c1908e4d0c0202e47088e490f3a34a40a28d7d0579000603684151c8a11440c283e9000238c208dc0cb031e34a2020c3f518e20f6c718804707da38e41f98e4500da10540668cd10082391c370800282131b8472340f18212046c0a9862d006a39046388e39046a01b4047837b08864bec0858fb71c8e3fec0788e4d0dc21bd43ce8a22823731c471c823503de046c7d98e10823738e411a83db1c4a007c1b981ef006618b45cf8ba10c120d5c1a5815305e2047c9cd84150abe)) (q (ReplayFast.packedGroup 6 0x483c488827505fe44dc1d6400b839a038a004c00306f2281c1b490eb1422283c4ea8313017a078a000c1f302fa154c2a8800106960d4c454806c80030d4c000834b06f23ffc50381d103e60584010400186960d4c0008035001201b41bd802a80030d4c0048379140e002c414800106f2002c4148081000e000c2f780168017000c1bc83690a8e15440058187208e12d4003801784163e0a005c00900060de40f9800b01fa0b8c0df801d000e000c6b78016803b000c2a38551096a2bc425b401783e605f4034806d202647fa005c00906f2281c003806d0016005c18082068017000c1bc85510016186c1d692e905ae37fc050400980da07cc1bc813105460a7c155801d004e0d2c004402786f2186c080400986020d4c004401d86f201b41a5802706f631b400e402786f207cc2a38551096e03fc031401d86a6038a000c001004e131c0838f2280070d4c00381f300e20de4503801d0006233482780530043038c01080f2800700740388379140e00e400180538cba004201cc01d03e625ac01c865d06f207cc038805182c2002201cc1f306f204c41b48a1100e200e4071805705ba0384931401d86d207cc046817d00da0de4029801d00720144098405386f207cc46680bf00c236b483090dd01da03ec488401d83e601c40be806d00a600e40f08369142225ac1a4858b13aa007402a86b323461fd4875893f1892283a02ac071006a282c08b89eb009900e65058369142207cc36980990071014e1bc865d2789014625781dd0435000e071800301e5013602680a30fae0334632404d8146332a020c1f3028e06aa00cc1cd003201c402081cb01c5010603881cd00320104025c24d0a2e0042020c4510032073403880908033006463680108033006402580410bd2016c81b83c900d9012e1bc801900e20b4a024c9e10cf625fa023ca0f0cf6261200cc1cb039a01c4052801908dd01060e680710082011c00cc379069a0d7c02e801105121394215855f00323082023c46f013d010603880a5001100fe0088e8700dd00de144805f0021005603a8073002900ce198911b21d600cc1398f65073500ce1bc813f00660d7c87583310fa611bc0088305087a13941cd908900dd00ce88d90eb0be60cc40a08011027e1f4c1bb84df09ae3f1c33386ab085a10d405b9089073500c61a888fa8043007417d8001039600840208033037200c2010c011003a000c0e583ff00023c6c7798ebb00a200dc0108f1c806f1b842eb801d1de6181c0008011057623b40dc8f570a323a82010c5f5038a008473f822b0bba39a478f4003803a00441ff82fb000200dc01f8049008e3bcc0368415000603243708cf908863c72023c01d05f600dc0dc803103960102018c01100021ea450384c71d2e00c42ee81c51ce9010617d82f5140d00fe0238a06806f00740008f1b0067202477a401d80220074016c08f00d9007600883e507be0fac00080b3140e00b4264803300da0f1c055907b0aa600741c181531dce03446f54033805a281c00084c900220f941ef83eb006641ec7964033805a281c00084c900220f941ef83eb0f5241ec0e58ec0805b00441f283df07d641ec01640318c120a3c1868e22805b00441f58f1b07be3b642ed83e51e0a281c0008f2300da00cc78f83c11f661b7c5088ea10eb207aa00ecf1b09923cb2008c02b0082008c00880370002007475e8edf062a093478d805b038a40fc7448de501ae097482580c510ca399200ec023062a00dc01180110082093401580a521561f2c00e8a0a8057072c01b4023802201040ba806d069a00dc020801100b640dc1e4855306be01c40038a0b040e3c2c00ec19d1419004601b81cb006e00c403b80590bd200740008011004613041d780d31eb600ac016825f1d4a457475e402d800209841eb8eb922ba3a72015cdd31d5a3a5c77d8ff51de9008e008803700623944015801d000200b401180711d6e14cc244801f1bb2306c78a4023802200dc0188e510bd20074000818305920d341af81f3140e03cc0238211040d00467b28037006201dc02c80110bd200ac00e800700460ebc17d9181021a01c416d8d9b04ce03a2011c0370bd20074503802300e2418a015c1c5006d008e10380f2803b01b401b803100ee016401f80111ca217a418a83f1014a000420a843b008200ac1e6839d071a3d6c505804b004600746ce402384ca06946758e971cea3bdc6f8819710ba3be47ab91892075007667f8f271d12007403d80231be207a48c08861029220b404d404b9e3a3bcc7508cf91cfe37c442e81cb1eae239c75d402b8166000418a80370bd200c472883f106b2281c023843b008210ac1a9807700b20044052805d141607140e5804b0bf605f40a080ef053a01347798ea11e363aec015819d01b50136000826f04f6131c17a8e97051639d2025c247043204bc09940479b2e131c6bf4041839e00de0028315000a000401b862d031601040258ca705223254316818b00e2011c29984c109ba32fc7d583a919023fcc0b58cbc8097000415682351da6385c78b804b23263c52025c235008e01c429984c11f5605ac74e4047875e0e92020c0370c5a062c002805d0002180431086290c4a0f0402382ad046a3b4c6068f131d3a3c5c0208f1519ce28442ec86f90f2e21ac0f586b51225011e316818b0c4a18a4310805d194e) (ReplayFast.packedGroup 5 0x6c8178103063a01ac1c2401b86e60dec1b080270976082438686730fbd005e00c89510006001c0af82db13aa01b419d8313033228148f28233136608640eb4007941e001c03688831309001e0f38043141e006c0168007002d006e503801912a2000c19889d5061e0d1400d8a11077a2672021c01901cd01060178a048067000c14b82ce801f003403c800e8033052400bc15f00c100363ca8002801700844a589e112fe01248b84003800600cc0ef89d48007283401981f100da0034010895106224b0444a88491e9e005c50788d3130a000c00589b2800721249568f61035e010400c8002802f003401083112582226440c8895109201b4038812d00fe01dc4d9805308a2005c0a6862d140a1b9c339930e807f0c9c1ad834d0286425c033807503361384026400f801e0152019ca0d00da0184038802100c6014c038835d011601f402e814100e2005c0e7803f0872037c87580432442011a00bc01900e2012c49380168003000484d4007800e00ca045c001012d021e0038104810b00040a34083800e0a1203fc0010425003e003800e80fb000416c407b80020c6203cc001078d0026003800880ef000407a4075800e044a039c0071f7501be0008d6880d7001c10e40698002157a033c00106bd01966598d9d018e33fa031c06105b62752030c0b302f9015602a804a80bf1d6c075405b862a3c2a02cc00708f600bc0414057800202d202ac053095e019484583c08097012c181405380020f1c0084051800e02bc84b8dc91f764d346a6404f868a2842020c37300810136047801080170b840054009869a0022020c361169100ee23d80408073011c010401d85d2007201ac13f045d00c630d82b080570ecc03f402786e64ba2011c007149d00860038a0a803b0ddc1e6401780e21f2a005c57501b90026113815a800701c404e40018166001c000800b00120de41928a068003005c0138021003a002400583490002000c2c591d1127a216c0b181110346008a013c1f30431005e010801680470de41b480ac8043002c1bc8a070eb2000c506401d83e6030c112801d00020de40f98769057e02c4004800b0006281c1b4804f217900763a980b1002f002c85e800880170da4508400983e625aa000c1f302fa00040018379001214cc1a9837903e60144011400986d2001c001800b06a60d2c004800106f2072c0e681b71cce038c25891a3002e0074171802107360bbc1798203048e03b4830823080430de40f98369007637bc852810d1f6e233401881a9037900760f98555076a0134061822900c2021a00bd0c3076a1ac2005c35306960024000800306f2446c0e5800b1cce))) (q (q (ReplayFast.packedGroup 4 0xdcc4c280b312a2024c4ea833d06220d9444a80f71409002e05980030042002c00f823f1292234c4be401f8042254c4698986803b02cc01a81f1000e25444ea831100ae00d400181ef140e425c0274019828600d2009cf1b007a3c8a003c003001a0064012803d003a281c13b8007054e2812003c00d0006007400c8083007a001c90080131422007c022861d004a3c0c774805f1d31007600680030032020c01e80072402004c508801f0569001e0068003000e0064041803d004a004c011801d04ee281c13d8f030eb21d7452a8223148d007600c81cf001a001c001896d054e00640118025002602049c19391017e4be200cc0b30032004c04540198006004c0108033054e28140018013003e0084019827b140e0674036814300ba006401782fd086600ec6508317003a031c6c14013805a0034003803d0106004c900896a80270034009808300420a5c2458f128027003400180450c3a004c01e802500420a5c0158a111dde3c5c74e875900bd00d6003896a805b008427e80168047001c14b8022804f0b3475c401b801a0f3c37f8034803300341bb8058802f000c14b819d00b63c6a003c01901ce008403689d5000622ac00b800702be0cec18987310332225444c8f4f1032281400187db003600e416a401b801a1f6c1b0837b06e6) (ReplayFast.packedGroup 3 0x3941f74015806a0034059800b03e2001c02b81ef140e0dcc508819f13aa0d1c001400b9106002600a8019016600d4006801d003e002c057861f00ae001c1b98023069a046408581ef04e21f5427e80210b9617443bf86ff0e0a006c037815705c610d404380511d7e3ab47558027001200a42f28bad1d21005600680350166007400f80af0c3e0d6c003805703de1e3c00a80730265002e01a80b3003e0d6c0058015026601cc0574015806a006400e877f0f06001c02b81ef04e21f541b9834d027a048415582b7010a01a420680150111002e5078023000e015c1b9800a804707c401a401f806a07c400380571422)) (q (ReplayFast.packedGroup 2 0x52004c003000e0d840048011002b09ec1538041140d0046003836100120084005c1cf002d002601a8019001a000c00383610022059c010819d062a017401b843b0856019402281cd0b9e00c4936807b0f421e6c7904007806a0034059800300160054507800903e2001c02b8373007e042c358826b1bd2) (q (ReplayFast.packedGroup 1 0x3400383610025000601a8019001a002c004800706c201741a68037000a10e4215803b079e0f44000400b80420044003836100150046001800706c2) (ReplayFast.packedGroup 0 0x1b400383150002003c50840018006001c1b08021033a0004503827b0eb2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30246 : (runProg 6 (evenMask 217) (s30246,get4 s30246 0) p30246).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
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
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z535 := (m.lowC 10 0 [11, 8, 14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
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
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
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
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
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
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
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
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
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
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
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
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1488 := (m.upC 28 1 [29, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1491 := (m.upC 28 1 [30, 12] (by decide))
  have Z1492 := (m.upC 28 1 [30, 60] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1494 := (m.upC 28 1 [24, 12] (by decide))
  have Z1495 := (m.upC 28 1 [24, 60] (by decide))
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
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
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
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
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
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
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
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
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
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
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
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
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
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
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
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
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
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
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
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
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
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2634 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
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
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2901 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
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
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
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
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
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
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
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
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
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
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4089 := (m.poolC true [11, 38] [16] 0 0 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4091 := (m.poolC true [11, 38] [32] 0 0 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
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
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6025 := (m.poolC false [3, 63] [12] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 63] [60] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [6, 9] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 63] [12] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 63] [12] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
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
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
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
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6625 := (m.poolC false [39, 63] [12] 0 0 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6627 := (m.poolC false [39, 63] [60] 0 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6649 := (m.poolC false [43, 63] [12] 0 0 (by decide))
  have Z6650 := (m.poolC false [43, 63] [12] 1 0 (by decide))
  have Z6651 := (m.poolC false [43, 63] [60] 0 0 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 63] [12] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 63] [12] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6697 := (m.poolC false [54, 63] [12] 0 0 (by decide))
  have Z6699 := (m.poolC false [54, 63] [60] 0 0 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [57, 63] [12] 1 0 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 58] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 10, 53] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 27, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 27, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 63] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h12 h39 h64 h72 h76 h80 h84 h88 h103 h128
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := negOk (f:=f) (i:=39) (fun eq => h39 ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u20 := (R u84 Z989 84)
  have u24 := (R u88 Z1201 88)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u17 := (R (R (R (R Z4089 u12 12) u39 39) u76 76) u103 103)
  have u81 := (R (R (R (R Z4090 u12 12) u39 39) u76 76) u103 103)
  have u33 := (R (R (R (R Z4091 u12 12) u39 39) u76 76) u103 103)
  have u97 := (R (R (R (R Z4092 u12 12) u39 39) u76 76) u103 103)
  have u8 := (R (R (R (R (R Z4743 u12 12) u39 39) u72 72) u76 76) u103 103)
  have good : Claims4 f s30246 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z3261 u128 128),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u88 Z1135 88),(R (R Z5027 u12 12) u76 76),(R u88 Z1135 88),(R u88 Z1135 88)⟩,⟨Z1866,Z6602,Z1866,Z1866⟩,⟨Z2575,Z7323,Z2575,Z2575⟩⟩,⟨⟨(R u65 Z221 65),Z3566,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1356,(R (R Z5543 u39 39) u103 103),Z1356,Z1356⟩,⟨(R u109 Z2121 109),(R (R Z6817 u64 64) u128 128),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2754,Z7552,Z2754,Z2754⟩⟩,⟨⟨Z503,Z3826,Z503,Z503⟩,⟨(R u93 Z1494 93),(R (R Z5793 u39 39) u103 103),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨Z2244,(R (R Z7030 u64 64) u128 128),Z2244,Z2244⟩,⟨(R u113 Z2927 113),Z7798,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u80 (R (R Z828 u72 72) u76 76) 80),(R (R Z4956 u12 12) u76 76),(R u80 (R (R Z828 u72 72) u76 76) 80),(R u80 (R (R Z828 u72 72) u76 76) 80)⟩,⟨Z1755,Z6220,Z1755,Z1755⟩,⟨(R u109 Z2361 109),Z7145,(R u109 Z2361 109),(R u109 Z2361 109)⟩,Z3042⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3351,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u88 Z1178 88),(R (R Z5045 u12 12) u76 76),(R u88 Z1178 88),(R u88 Z1178 88)⟩,⟨Z1942,(R (R Z6650 u64 64) u128 128),Z1942,Z1942⟩,⟨(R u113 Z2613 113),Z7356,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z290,Z3632,Z290,Z290⟩,⟨Z1390,(R (R Z5609 u39 39) u103 103),Z1390,Z1390⟩,⟨Z2165,Z6857,Z2165,Z2165⟩,⟨Z2778,(R (R Z7617 u64 64) u128 128),Z2778,Z2778⟩⟩,⟨⟨Z550,Z3860,Z550,Z550⟩,⟨(R u93 Z1527 93),Z5968,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨Z2273,Z7062,Z2273,Z2273⟩,⟨Z2969,(R (R Z7831 u64 64) u128 128),Z2969,Z2969⟩⟩,⟨⟨(R (R Z960 u17 17) u20 20),(R (R Z4973 u12 12) u76 76),(R (R Z960 u17 17) u20 20),(R (R Z960 u17 17) u20 20)⟩,⟨Z1801,(R (R Z6292 u64 64) u128 128),Z1801,Z1801⟩,⟨(R u109 Z2421 109),(R (R Z7169 u64 64) u128 128),(R u109 Z2421 109),(R u109 Z2421 109)⟩,Z3062⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3418,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u88 (R u84 Z1240 84) 88),Z5176,(R u88 (R u84 Z1240 84) 88),(R u88 (R u84 Z1240 84) 88)⟩,⟨Z1968,(R (R Z6699 u64 64) u128 128),Z1968,Z1968⟩,⟨(R Z2654 u20 20),(R (R Z7382 u64 64) u128 128),(R Z2654 u20 20),(R Z2654 u20 20)⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z3708,(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨Z1411,Z5677,Z1411,Z1411⟩,⟨Z2189,Z6884,Z2189,Z2189⟩,⟨(R Z2810 u39 39),(R (R Z7732 u64 64) u128 128),(R Z2810 u39 39),(R Z2810 u39 39)⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R (R Z4904 u12 12) u76 76),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u29 Z1565 29),(R (R Z6026 u64 64) u128 128),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u45 Z2304 45),Z7096,(R u45 Z2304 45),(R u45 Z2304 45)⟩,Z2990⟩,⟨⟨(R u84 Z1025 84),(R (R Z4992 u12 12) u76 76),(R u84 Z1025 84),(R u84 Z1025 84)⟩,⟨Z1827,Z6436,Z1827,Z1827⟩,⟨(R u49 Z2492 49),(R (R Z7214 u64 64) u128 128),(R u49 Z2492 49),(R u49 Z2492 49)⟩,Z3098⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3491,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1323,(R (R Z5456 u39 39) u103 103),Z1323,Z1323⟩,⟨(R u8 Z2050 8),Z6745,(R u8 Z2050 8),(R u8 Z2050 8)⟩,⟨Z2681,Z7520,Z2681,Z2681⟩⟩,⟨⟨(R u65 Z446 65),Z3764,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u84 Z1454 84),(R (R Z5731 u39 39) u103 103),(R u84 Z1454 84),(R u84 Z1454 84)⟩,⟨Z2225,Z6984,Z2225,Z2225⟩,⟨Z2852,(R (R Z7762 u64 64) u128 128),Z2852,Z2852⟩⟩,⟨⟨Z741,(R (R Z4922 u12 12) u76 76),Z741,Z741⟩,⟨(R (R Z1628 u24 24) u64 64),Z6134,(R (R Z1628 u24 24) u64 64),(R (R Z1628 u24 24) u64 64)⟩,⟨Z2329,Z7126,Z2329,Z2329⟩,Z3012⟩,⟨⟨(R u93 Z1082 93),(R (R Z5010 u12 12) u76 76),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1849,Z6540,Z1849,Z1849⟩,⟨(R u49 Z2528 49),Z7278,(R u49 Z2528 49),(R u49 Z2528 49)⟩,(R Z3181 u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3319,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1139,(R (R (R (R Z5031 u12 12) u39 39) u76 76) u103 103),Z1139,Z1139⟩,⟨Z1870,Z6620,Z1870,Z1870⟩,⟨(R u49 Z2579 49),Z7327,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u65 Z233 65),Z3585,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1360,(R (R Z5563 u39 39) u103 103),Z1360,Z1360⟩,⟨Z2136,Z6839,Z2136,Z2136⟩,⟨Z2763,(R (R Z7556 u64 64) u128 128),Z2763,Z2763⟩⟩,⟨⟨(R Z507 u76 76),Z3831,(R Z507 u76 76),(R Z507 u76 76)⟩,⟨(R u93 Z1499 93),Z5811,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨Z2250,Z7044,Z2250,Z2250⟩,⟨(R u113 Z2939 113),Z7806,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R (R Z906 u17 17) u20 20),(R (R Z4960 u12 12) u76 76),(R (R Z906 u17 17) u20 20),(R (R Z906 u17 17) u20 20)⟩,⟨(R Z1760 u97 97),Z6242,(R Z1760 u97 97),(R Z1760 u97 97)⟩,⟨(R u109 Z2365 109),Z7149,(R u109 Z2365 109),(R u109 Z2365 109)⟩,Z3046⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3359,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u88 Z1182 88),(R (R Z5054 u12 12) u76 76),(R u88 Z1182 88),(R u88 Z1182 88)⟩,⟨Z1950,Z6660,Z1950,Z1950⟩,⟨(R u113 Z2617 113),Z7364,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R Z295 u72 72),Z3641,(R Z295 u72 72),(R Z295 u72 72)⟩,⟨Z1395,(R (R Z5629 u39 39) u103 103),Z1395,Z1395⟩,⟨Z2176,Z6863,Z2176,Z2176⟩,⟨Z2782,(R (R Z7631 u64 64) u128 128),Z2782,Z2782⟩⟩,⟨⟨Z557,Z3873,Z557,Z557⟩,⟨(R u93 Z1532 93),Z5996,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨Z2280,(R (R Z7067 u64 64) u128 128),Z2280,Z2280⟩,⟨Z2975,(R (R Z7839 u64 64) u128 128),Z2975,Z2975⟩⟩,⟨⟨(R u84 Z970 84),(R (R Z4978 u12 12) u76 76),(R u84 Z970 84),(R u84 Z970 84)⟩,⟨(R (R Z1814 u97 97) u103 103),Z6368,(R (R Z1814 u97 97) u103 103),(R (R Z1814 u97 97) u103 103)⟩,⟨(R (R Z2458 u16 16) u64 64),Z7175,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,Z3072⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3452,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1254,Z5255,Z1254,Z1254⟩,⟨Z1973,(R (R Z6708 u64 64) u128 128),Z1973,Z1973⟩,⟨(R u84 Z2663 84),(R (R Z7394 u64 64) u128 128),(R u84 Z2663 84),(R u84 Z2663 84)⟩⟩,⟨⟨(R u8 Z357 8),Z3725,(R u8 Z357 8),(R u8 Z357 8)⟩,⟨Z1417,(R (R Z5685 u39 39) u103 103),Z1417,Z1417⟩,⟨Z2199,Z6898,Z2199,Z2199⟩,⟨Z2822,(R (R Z7740 u64 64) u128 128),Z2822,Z2822⟩⟩,⟨⟨Z671,(R (R Z4909 u12 12) u76 76),Z671,Z671⟩,⟨(R u29 Z1569 29),Z6052,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u109 Z2314 109),Z7100,(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z2994⟩,⟨⟨(R u84 Z1031 84),(R (R Z4998 u12 12) u76 76),(R u84 Z1031 84),(R u84 Z1031 84)⟩,⟨Z1831,(R (R Z6448 u64 64) u128 128),Z1831,Z1831⟩,⟨(R u113 Z2507 113),(R (R Z7247 u64 64) u128 128),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3102⟩⟩,⟨⟨⟨Z139,Z3498,Z139,Z139⟩,⟨Z1336,(R (R Z5484 u39 39) u103 103),Z1336,Z1336⟩,⟨Z2070,(R (R Z6763 u64 64) u128 128),Z2070,Z2070⟩,⟨(R u113 Z2714 113),Z7525,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z459,Z3773,Z459,Z459⟩,⟨(R u29 Z1471 29),(R (R Z5764 u39 39) u103 103),(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨Z2232,(R (R Z7000 u64 64) u128 128),Z2232,Z2232⟩,⟨Z2867,Z7769,Z2867,Z2867⟩⟩,⟨⟨(R u80 Z756 80),(R (R Z4928 u12 12) u76 76),(R u80 Z756 80),(R u80 Z756 80)⟩,⟨(R (R (R Z1632 u16 16) u24 24) u64 64),Z6164,(R (R (R Z1632 u16 16) u24 24) u64 64),(R (R (R Z1632 u16 16) u24 24) u64 64)⟩,⟨(R u45 Z2333 45),Z7130,(R u45 Z2333 45),(R u45 Z2333 45)⟩,Z3023⟩,⟨⟨Z1114,(R (R Z5014 u12 12) u76 76),Z1114,Z1114⟩,⟨Z1853,Z6556,Z1853,Z1853⟩,⟨(R u49 Z2532 49),(R (R Z7291 u64 64) u128 128),(R u49 Z2532 49),(R u49 Z2532 49)⟩,(R Z3207 u128 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3326,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1167,(R (R (R (R Z5035 u12 12) u39 39) u76 76) u103 103),Z1167,Z1167⟩,⟨(R u109 Z1917 109),(R (R Z6628 u64 64) u128 128),(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R u49 Z2589 49),(R (R Z7331 u64 64) u128 128),(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨(R u8 Z258 8),Z3613,(R u8 Z258 8),(R u8 Z258 8)⟩,⟨Z1369,Z5588,Z1369,Z1369⟩,⟨Z2147,Z6843,Z2147,Z2147⟩,⟨Z2770,(R (R Z7587 u64 64) u128 128),Z2770,Z2770⟩⟩,⟨⟨Z512,Z3847,Z512,Z512⟩,⟨(R u29 Z1503 29),(R (R Z5822 u39 39) u103 103),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨Z2259,(R (R Z7052 u64 64) u128 128),Z2259,Z2259⟩,⟨Z2952,(R (R Z7811 u64 64) u128 128),Z2952,Z2952⟩⟩,⟨⟨(R u84 Z923 84),(R (R Z4965 u12 12) u76 76),(R u84 Z923 84),(R u84 Z923 84)⟩,⟨Z1765,Z6260,Z1765,Z1765⟩,⟨(R u45 Z2386 45),Z7153,(R u45 Z2386 45),(R u45 Z2386 45)⟩,Z3050⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3393,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1200,(R (R Z5130 u39 39) u103 103),Z1200,Z1200⟩,⟨Z1956,(R (R Z6672 u64 64) u128 128),Z1956,Z1956⟩,⟨Z2634,(R (R Z7369 u64 64) u128 128),Z2634,Z2634⟩⟩,⟨⟨Z300,Z3649,Z300,Z300⟩,⟨Z1402,Z5660,Z1402,Z1402⟩,⟨Z2180,Z6872,Z2180,Z2180⟩,⟨Z2786,Z7706,Z2786,Z2786⟩⟩,⟨⟨(R Z561 u76 76),Z3877,(R Z561 u76 76),(R Z561 u76 76)⟩,⟨(R u93 Z1536 93),Z6004,(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R Z2291 u76 76),Z7086,(R Z2291 u76 76),(R Z2291 u76 76)⟩,⟨Z2982,(R (R Z7848 u64 64) u128 128),Z2982,Z2982⟩⟩,⟨⟨Z980,(R (R Z4982 u12 12) u76 76),Z980,Z980⟩,⟨Z1819,(R (R Z6400 u64 64) u128 128),Z1819,Z1819⟩,⟨(R u80 Z2468 80),Z7182,(R u80 Z2468 80),(R u80 Z2468 80)⟩,Z3081⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3458,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u93 Z1287 93),(R (R Z5289 u39 39) u103 103),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2030,Z6726,Z2030,Z2030⟩,⟨Z2668,Z7495,Z2668,Z2668⟩⟩,⟨⟨(R (R (R u8 Z378 8) u16 16) u24 24),Z3735,(R (R (R u8 Z378 8) u16 16) u24 24),(R (R (R u8 Z378 8) u16 16) u24 24)⟩,⟨(R (R Z1438 u12 12) u20 20),Z5705,(R (R Z1438 u12 12) u20 20),(R (R Z1438 u12 12) u20 20)⟩,⟨Z2212,(R (R Z6931 u64 64) u128 128),Z2212,Z2212⟩,⟨(R Z2836 u103 103),Z7746,(R Z2836 u103 103),(R Z2836 u103 103)⟩⟩,⟨⟨Z696,(R (R (R (R Z4913 u12 12) u39 39) u76 76) u103 103),Z696,Z696⟩,⟨(R u93 Z1590 93),Z6092,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u109 Z2318 109),Z7104,(R u109 Z2318 109),(R u109 Z2318 109)⟩,Z2998⟩,⟨⟨(R u84 Z1035 84),(R (R Z5002 u12 12) u76 76),(R u84 Z1035 84),(R u84 Z1035 84)⟩,⟨Z1835,Z6508,Z1835,Z1835⟩,⟨(R u113 Z2515 113),Z7259,(R u113 Z2515 113),(R u113 Z2515 113)⟩,(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u20 20),Z3506,(R (R Z165 u12 12) u20 20),(R (R Z165 u12 12) u20 20)⟩,⟨Z1343,Z5505,Z1343,Z1343⟩,⟨(R (R Z2080 u72 72) u103 103),(R (R Z6778 u64 64) u128 128),(R (R Z2080 u72 72) u103 103),(R (R Z2080 u72 72) u103 103)⟩,⟨Z2731,Z7534,Z2731,Z2731⟩⟩,⟨⟨(R Z482 u12 12),Z3797,(R Z482 u12 12),(R Z482 u12 12)⟩,⟨(R u93 Z1485 93),Z5768,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨Z2236,Z7014,Z2236,Z2236⟩,⟨(R u88 Z2879 88),Z7776,(R u88 Z2879 88),(R u88 Z2879 88)⟩⟩,⟨⟨Z768,(R (R Z4933 u12 12) u76 76),Z768,Z768⟩,⟨Z1712,Z6184,Z1712,Z1712⟩,⟨(R u45 Z2337 45),(R (R Z7136 u64 64) u128 128),(R u45 Z2337 45),(R u45 Z2337 45)⟩,Z3030⟩,⟨⟨(R Z1121 u24 24),(R (R Z5018 u12 12) u76 76),(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨Z1857,Z6576,Z1857,Z1857⟩,⟨(R u113 Z2552 113),Z7310,(R u113 Z2552 113),(R u113 Z2552 113)⟩,(R Z3233 u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3335,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z1172 u24 24),(R (R Z5040 u12 12) u76 76),(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨Z1931,Z6640,Z1931,Z1931⟩,⟨(R u113 Z2603 113),Z7347,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z267,Z3617,Z267,Z267⟩,⟨Z1380,Z5598,Z1380,Z1380⟩,⟨Z2156,Z6849,Z2156,Z2156⟩,⟨Z2774,Z7605,Z2774,Z2774⟩⟩,⟨⟨(R Z534 u12 12),Z3852,(R Z534 u12 12),(R Z534 u12 12)⟩,⟨(R u29 Z1507 29),(R (R Z5835 u39 39) u103 103),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R Z2268 u12 12),Z7058,(R Z2268 u12 12),(R Z2268 u12 12)⟩,⟨Z2961,Z7818,Z2961,Z2961⟩⟩,⟨⟨Z927,(R (R Z4969 u12 12) u76 76),Z927,Z927⟩,⟨(R Z1789 u33 33),Z6280,(R Z1789 u33 33),(R Z1789 u33 33)⟩,⟨(R u109 Z2409 109),Z7158,(R u109 Z2409 109),(R u109 Z2409 109)⟩,Z3055⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3401,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u88 (R u84 Z1232 84) 88),(R (R Z5168 u39 39) u103 103),(R u88 (R u84 Z1232 84) 88),(R u88 (R u84 Z1232 84) 88)⟩,⟨Z1962,(R (R Z6688 u64 64) u128 128),Z1962,Z1962⟩,⟨(R Z2650 u20 20),(R (R Z7376 u64 64) u128 128),(R Z2650 u20 20),(R Z2650 u20 20)⟩⟩,⟨⟨Z340,Z3677,Z340,Z340⟩,⟨Z1407,Z5669,Z1407,Z1407⟩,⟨Z2185,(R (R Z6877 u64 64) u128 128),Z2185,Z2185⟩,⟨Z2796,(R (R Z7711 u64 64) u128 128),Z2796,Z2796⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z3881,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u29 Z1555 29),Z6016,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u45 Z2297 45),Z7091,(R u45 Z2297 45),(R u45 Z2297 45)⟩,Z2986⟩,⟨⟨(R u88 (R u84 Z1021 84) 88),(R (R Z4988 u12 12) u76 76),(R u88 (R u84 Z1021 84) 88),(R u88 (R u84 Z1021 84) 88)⟩,⟨Z1823,Z6420,Z1823,Z1823⟩,⟨(R u80 Z2476 80),Z7204,(R u80 Z2476 80),(R u80 Z2476 80)⟩,Z3088⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3464,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R Z1304 u81 81),Z5436,(R Z1304 u81 81),(R Z1304 u81 81)⟩,⟨(R u8 Z2045 8),Z6734,(R u8 Z2045 8),(R u8 Z2045 8)⟩,⟨(R u84 Z2672 84),Z7515,(R u84 Z2672 84),(R u84 Z2672 84)⟩⟩,⟨⟨Z429,Z3759,Z429,Z429⟩,⟨Z1443,(R (R Z5725 u39 39) u103 103),Z1443,Z1443⟩,⟨Z2220,Z6957,Z2220,Z2220⟩,⟨Z2840,(R (R Z7753 u64 64) u128 128),Z2840,Z2840⟩⟩,⟨⟨(R u80 Z711 80),(R (R Z4917 u12 12) u76 76),(R u80 Z711 80),(R u80 Z711 80)⟩,⟨(R u93 Z1594 93),Z6104,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u109 Z2323 109),Z7119,(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3005⟩,⟨⟨(R u29 Z1051 29),(R (R Z5006 u12 12) u76 76),(R u29 Z1051 29),(R u29 Z1051 29)⟩,⟨Z1845,Z6524,Z1845,Z1845⟩,⟨(R u49 Z2524 49),(R (R Z7271 u64 64) u128 128),(R u49 Z2524 49),(R u49 Z2524 49)⟩,(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨⟨Z194,Z3534,Z194,Z194⟩,⟨Z1352,(R (R Z5524 u39 39) u103 103),Z1352,Z1352⟩,⟨(R u45 Z2084 45),Z6803,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2748,Z7546,Z2748,Z2748⟩⟩,⟨⟨Z491,Z3813,Z491,Z491⟩,⟨(R u93 Z1490 93),Z5787,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨Z2240,(R (R Z7021 u64 64) u128 128),Z2240,Z2240⟩,⟨(R u49 Z2895 49),(R (R Z7793 u64 64) u128 128),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u80 Z813 80),(R (R Z4952 u12 12) u76 76),(R u80 Z813 80),(R u80 Z813 80)⟩,⟨(R Z1737 u33 33),Z6208,(R Z1737 u33 33),(R Z1737 u33 33)⟩,⟨(R u109 Z2357 109),Z7140,(R u109 Z2357 109),(R u109 Z2357 109)⟩,Z3034⟩,⟨⟨Z1128,(R (R Z5022 u12 12) u76 76),Z1128,Z1128⟩,⟨Z1861,Z6592,Z1861,Z1861⟩,⟨(R u113 Z2556 113),Z7315,(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3255⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3263,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u88 Z1136 88),(R (R Z5028 u12 12) u76 76),(R u88 Z1136 88),(R u88 Z1136 88)⟩,⟨Z1867,Z6606,Z1867,Z1867⟩,⟨(R u49 Z2576 49),Z7324,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R u65 Z226 65),Z3575,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1357,Z5549,Z1357,Z1357⟩,⟨(R u109 Z2122 109),Z6831,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2755,Z7553,Z2755,Z2755⟩⟩,⟨⟨Z504,Z3827,Z504,Z504⟩,⟨(R u93 Z1495 93),(R (R Z5794 u39 39) u103 103),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨Z2245,(R (R Z7033 u64 64) u128 128),Z2245,Z2245⟩,⟨(R u113 Z2928 113),Z7801,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u80 (R (R Z829 u72 72) u76 76) 80),(R (R Z4957 u12 12) u76 76),(R u80 (R (R Z829 u72 72) u76 76) 80),(R u80 (R (R Z829 u72 72) u76 76) 80)⟩,⟨Z1756,Z6224,Z1756,Z1756⟩,⟨(R u109 Z2362 109),Z7146,(R u109 Z2362 109),(R u109 Z2362 109)⟩,Z3043⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3352,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u88 Z1179 88),(R (R Z5051 u12 12) u76 76),(R u88 Z1179 88),(R u88 Z1179 88)⟩,⟨Z1943,(R (R Z6651 u64 64) u128 128),Z1943,Z1943⟩,⟨(R u113 Z2614 113),Z7360,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z291,Z3633,Z291,Z291⟩,⟨Z1392,Z5611,Z1392,Z1392⟩,⟨Z2170,Z6858,Z2170,Z2170⟩,⟨Z2779,Z7618,Z2779,Z2779⟩⟩,⟨⟨Z551,Z3861,Z551,Z551⟩,⟨(R u93 Z1529 93),Z5980,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨Z2274,Z7063,Z2274,Z2274⟩,⟨Z2970,(R (R Z7832 u64 64) u128 128),Z2970,Z2970⟩⟩,⟨⟨(R u84 Z967 84),(R (R Z4975 u12 12) u76 76),(R u84 Z967 84),(R u84 Z967 84)⟩,⟨Z1811,Z6358,Z1811,Z1811⟩,⟨(R u109 Z2424 109),(R (R Z7171 u64 64) u128 128),(R u109 Z2424 109),(R u109 Z2424 109)⟩,Z3066⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3422,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u88 Z1242 88),(R (R Z5214 u39 39) u103 103),(R u88 Z1242 88),(R u88 Z1242 88)⟩,⟨Z1969,(R (R Z6700 u64 64) u128 128),Z1969,Z1969⟩,⟨Z2659,Z7383,Z2659,Z2659⟩⟩,⟨⟨(R (R Z350 u72 72) u103 103),Z3715,(R (R Z350 u72 72) u103 103),(R (R Z350 u72 72) u103 103)⟩,⟨Z1412,(R (R Z5680 u39 39) u103 103),Z1412,Z1412⟩,⟨Z2194,Z6887,Z2194,Z2194⟩,⟨(R Z2813 u39 39),Z7733,(R Z2813 u39 39),(R Z2813 u39 39)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R (R Z4906 u12 12) u76 76),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u29 Z1566 29),(R (R Z6027 u64 64) u128 128),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u45 Z2305 45),Z7097,(R u45 Z2305 45),(R u45 Z2305 45)⟩,Z2991⟩,⟨⟨(R u88 (R u84 Z1026 84) 88),(R (R Z4993 u12 12) u76 76),(R u88 (R u84 Z1026 84) 88),(R u88 (R u84 Z1026 84) 88)⟩,⟨Z1828,Z6440,Z1828,Z1828⟩,⟨(R u49 Z2496 49),(R (R Z7226 u64 64) u128 128),(R u49 Z2496 49),(R u49 Z2496 49)⟩,(R Z3099 u128 128)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3493,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1327,Z5464,Z1327,Z1327⟩,⟨(R Z2051 u39 39),Z6746,(R Z2051 u39 39),(R Z2051 u39 39)⟩,⟨(R u49 Z2682 49),(R (R Z7521 u64 64) u128 128),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u65 Z447 65),Z3765,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R Z1462 u76 76),Z5757,(R Z1462 u76 76),(R Z1462 u76 76)⟩,⟨Z2229,Z6985,Z2229,Z2229⟩,⟨(R (R Z2864 u24 24) u64 64),(R (R Z7765 u64 64) u128 128),(R (R Z2864 u24 24) u64 64),(R (R Z2864 u24 24) u64 64)⟩⟩,⟨⟨(R Z747 u16 16),(R (R Z4923 u12 12) u76 76),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R (R Z1629 u16 16) u64 64),Z6136,(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u45 Z2330 45),(R (R Z7127 u64 64) u128 128),(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3016⟩,⟨⟨(R u93 Z1083 93),(R (R Z5011 u12 12) u76 76),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1850,Z6544,Z1850,Z1850⟩,⟨(R u49 Z2529 49),Z7280,(R u49 Z2529 49),(R u49 Z2529 49)⟩,(R Z3182 u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3320,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1146,(R (R (R (R Z5032 u12 12) u39 39) u76 76) u103 103),Z1146,Z1146⟩,⟨(R (R Z1894 u33 33) u39 39),(R (R Z6625 u64 64) u128 128),(R (R Z1894 u33 33) u39 39),(R (R Z1894 u33 33) u39 39)⟩,⟨(R u49 Z2586 49),Z7328,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨(R u65 Z239 65),Z3589,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1362,(R (R Z5564 u39 39) u103 103),Z1362,Z1362⟩,⟨Z2138,Z6840,Z2138,Z2138⟩,⟨Z2764,Z7559,Z2764,Z2764⟩⟩,⟨⟨(R Z508 u76 76),Z3832,(R Z508 u76 76),(R Z508 u76 76)⟩,⟨Z1500,(R (R Z5819 u39 39) u103 103),Z1500,Z1500⟩,⟨Z2253,Z7045,Z2253,Z2253⟩,⟨Z2942,(R (R Z7807 u64 64) u128 128),Z2942,Z2942⟩⟩,⟨⟨(R (R Z907 u17 17) u20 20),(R (R Z4962 u12 12) u76 76),(R (R Z907 u17 17) u20 20),(R (R Z907 u17 17) u20 20)⟩,⟨(R Z1761 u97 97),Z6244,(R Z1761 u97 97),(R Z1761 u97 97)⟩,⟨Z2382,Z7150,Z2382,Z2382⟩,Z3047⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3372,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u88 Z1184 88),(R (R Z5055 u12 12) u76 76),(R u88 Z1184 88),(R u88 Z1184 88)⟩,⟨Z1951,Z6664,Z1951,Z1951⟩,⟨Z2626,Z7365,Z2626,Z2626⟩⟩,⟨⟨(R Z296 u72 72),Z3642,(R Z296 u72 72),(R Z296 u72 72)⟩,⟨Z1396,(R (R Z5630 u39 39) u103 103),Z1396,Z1396⟩,⟨Z2177,Z6864,Z2177,Z2177⟩,⟨Z2783,(R (R Z7696 u64 64) u128 128),Z2783,Z2783⟩⟩,⟨⟨Z558,Z3874,Z558,Z558⟩,⟨(R u93 Z1533 93),Z5998,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨Z2282,Z7082,Z2282,Z2282⟩,⟨Z2976,(R (R Z7841 u64 64) u128 128),Z2976,Z2976⟩⟩,⟨⟨(R u84 Z971 84),(R (R Z4979 u12 12) u76 76),(R u84 Z971 84),(R u84 Z971 84)⟩,⟨(R Z1815 u97 97),Z6378,(R Z1815 u97 97),(R Z1815 u97 97)⟩,⟨(R (R Z2459 u16 16) u64 64),Z7177,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,(R Z3075 u64 64)⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3454,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u29 Z1255 29),Z5256,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z1974,(R (R Z6712 u64 64) u128 128),Z1974,Z1974⟩,⟨(R u84 Z2664 84),(R (R Z7396 u64 64) u128 128),(R u84 Z2664 84),(R u84 Z2664 84)⟩⟩,⟨⟨(R u8 Z360 8),Z3726,(R u8 Z360 8),(R u8 Z360 8)⟩,⟨Z1420,Z5695,Z1420,Z1420⟩,⟨Z2205,(R (R Z6900 u64 64) u128 128),Z2205,Z2205⟩,⟨Z2828,Z7741,Z2828,Z2828⟩⟩,⟨⟨(R Z693 u16 16),(R (R Z4910 u12 12) u76 76),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u93 Z1580 93),Z6060,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u109 Z2315 109),Z7101,(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z2995⟩,⟨⟨(R u88 (R u84 Z1032 84) 88),(R (R Z4999 u12 12) u76 76),(R u88 (R u84 Z1032 84) 88),(R u88 (R u84 Z1032 84) 88)⟩,⟨Z1832,Z6496,Z1832,Z1832⟩,⟨(R u113 Z2508 113),Z7248,(R u113 Z2508 113),(R u113 Z2508 113)⟩,(R Z3103 u128 128)⟩⟩,⟨⟨⟨Z141,Z3500,Z141,Z141⟩,⟨Z1337,(R (R Z5485 u39 39) u103 103),Z1337,Z1337⟩,⟨Z2073,Z6766,Z2073,Z2073⟩,⟨(R u113 Z2719 113),(R (R Z7530 u64 64) u128 128),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z478,Z3774,Z478,Z478⟩,⟨(R u29 Z1474 29),(R (R Z5765 u39 39) u103 103),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨Z2233,(R (R Z7008 u64 64) u128 128),Z2233,Z2233⟩,⟨(R u88 Z2870 88),Z7770,(R u88 Z2870 88),(R u88 Z2870 88)⟩⟩,⟨⟨(R u80 Z757 80),(R (R (R (R Z4929 u12 12) u39 39) u76 76) u103 103),(R u80 Z757 80),(R u80 Z757 80)⟩,⟨(R u88 (R u80 Z1640 80) 88),(R (R Z6166 u64 64) u128 128),(R u88 (R u80 Z1640 80) 88),(R u88 (R u80 Z1640 80) 88)⟩,⟨(R u45 Z2334 45),Z7131,(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3026⟩,⟨⟨(R Z1116 u24 24),(R (R Z5015 u12 12) u76 76),(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨Z1854,Z6564,Z1854,Z1854⟩,⟨(R u113 Z2549 113),(R (R Z7292 u64 64) u128 128),(R u113 Z2549 113),(R u113 Z2549 113)⟩,(R Z3208 u128 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3328,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z1169 u24 24),(R (R Z5036 u12 12) u76 76),(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨(R (R Z1920 u97 97) u103 103),Z6630,(R (R Z1920 u97 97) u103 103),(R (R Z1920 u97 97) u103 103)⟩,⟨(R u49 Z2590 49),Z7343,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R u8 Z261 8),Z3614,(R u8 Z261 8),(R u8 Z261 8)⟩,⟨Z1370,(R (R Z5590 u39 39) u103 103),Z1370,Z1370⟩,⟨Z2150,Z6846,Z2150,Z2150⟩,⟨Z2771,(R (R Z7596 u64 64) u128 128),Z2771,Z2771⟩⟩,⟨⟨Z524,Z3848,Z524,Z524⟩,⟨(R u29 Z1504 29),(R (R Z5832 u39 39) u103 103),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R Z2265 u12 12),Z7054,(R Z2265 u12 12),(R Z2265 u12 12)⟩,⟨Z2953,(R (R Z7814 u64 64) u128 128),Z2953,Z2953⟩⟩,⟨⟨(R u84 Z924 84),(R (R Z4966 u12 12) u76 76),(R u84 Z924 84),(R u84 Z924 84)⟩,⟨(R (R Z1786 u33 33) u39 39),Z6268,(R (R Z1786 u33 33) u39 39),(R (R Z1786 u33 33) u39 39)⟩,⟨(R u45 Z2394 45),Z7154,(R u45 Z2394 45),(R u45 Z2394 45)⟩,Z3051⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3395,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u88 (R u84 Z1228 84) 88),(R (R Z5149 u39 39) u103 103),(R u88 (R u84 Z1228 84) 88),(R u88 (R u84 Z1228 84) 88)⟩,⟨Z1957,Z6676,Z1957,Z1957⟩,⟨Z2639,Z7370,Z2639,Z2639⟩⟩,⟨⟨(R u8 Z303 8),Z3651,(R u8 Z303 8),(R u8 Z303 8)⟩,⟨Z1403,(R (R Z5664 u39 39) u103 103),Z1403,Z1403⟩,⟨Z2182,(R (R Z6873 u64 64) u128 128),Z2182,Z2182⟩,⟨Z2787,Z7707,Z2787,Z2787⟩⟩,⟨⟨(R Z562 u76 76),Z3878,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨Z1552,Z6006,Z1552,Z1552⟩,⟨(R Z2292 u76 76),Z7087,(R Z2292 u76 76),(R Z2292 u76 76)⟩,⟨Z2983,(R (R Z7851 u64 64) u128 128),Z2983,Z2983⟩⟩,⟨⟨(R Z988 u81 81),(R (R (R (R Z4983 u12 12) u39 39) u76 76) u103 103),(R Z988 u81 81),(R Z988 u81 81)⟩,⟨Z1820,Z6408,Z1820,Z1820⟩,⟨(R u80 Z2470 80),Z7184,(R u80 Z2470 80),(R u80 Z2470 80)⟩,Z3082⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3460,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u93 Z1292 93),(R (R Z5290 u39 39) u103 103),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2041,Z6729,Z2041,Z2041⟩,⟨(R u84 Z2669 84),(R (R Z7500 u64 64) u128 128),(R u84 Z2669 84),(R u84 Z2669 84)⟩⟩,⟨⟨(R (R (R u8 Z379 8) u16 16) u24 24),Z3738,(R (R (R u8 Z379 8) u16 16) u24 24),(R (R (R u8 Z379 8) u16 16) u24 24)⟩,⟨(R (R Z1439 u12 12) u20 20),(R (R Z5709 u39 39) u103 103),(R (R Z1439 u12 12) u20 20),(R (R Z1439 u12 12) u20 20)⟩,⟨Z2217,Z6946,Z2217,Z2217⟩,⟨(R Z2837 u103 103),(R (R Z7747 u64 64) u128 128),(R Z2837 u103 103),(R Z2837 u103 103)⟩⟩,⟨⟨(R u80 Z708 80),(R (R Z4914 u12 12) u76 76),(R u80 Z708 80),(R u80 Z708 80)⟩,⟨(R u93 Z1591 93),Z6096,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u109 Z2319 109),Z7105,(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z2999⟩,⟨⟨(R u84 Z1039 84),(R (R Z5003 u12 12) u76 76),(R u84 Z1039 84),(R u84 Z1039 84)⟩,⟨Z1836,Z6512,Z1836,Z1836⟩,⟨(R u113 (R (R Z2521 u81 81) u97 97) 113),(R (R Z7264 u64 64) u128 128),(R u113 (R (R Z2521 u81 81) u97 97) 113),(R u113 (R (R Z2521 u81 81) u97 97) 113)⟩,(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨⟨(R u84 Z177 84),Z3527,(R u84 Z177 84),(R u84 Z177 84)⟩,⟨Z1345,Z5510,Z1345,Z1345⟩,⟨(R (R Z2081 u72 72) u103 103),Z6795,(R (R Z2081 u72 72) u103 103),(R (R Z2081 u72 72) u103 103)⟩,⟨Z2734,Z7536,Z2734,Z2734⟩⟩,⟨⟨(R Z483 u12 12),Z3799,(R Z483 u12 12),(R Z483 u12 12)⟩,⟨(R u93 Z1486 93),Z5776,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨Z2237,(R (R Z7015 u64 64) u128 128),Z2237,Z2237⟩,⟨(R u88 Z2882 88),(R (R Z7781 u64 64) u128 128),(R u88 Z2882 88),(R u88 Z2882 88)⟩⟩,⟨⟨Z776,(R (R Z4934 u12 12) u76 76),Z776,Z776⟩,⟨(R Z1734 u33 33),Z6192,(R Z1734 u33 33),(R Z1734 u33 33)⟩,⟨(R u45 Z2338 45),Z7137,(R u45 Z2338 45),(R u45 Z2338 45)⟩,Z3031⟩,⟨⟨(R u88 Z1122 88),(R (R Z5019 u12 12) u76 76),(R u88 Z1122 88),(R u88 Z1122 88)⟩,⟨Z1858,Z6580,Z1858,Z1858⟩,⟨(R u113 Z2553 113),Z7311,(R u113 Z2553 113),(R u113 Z2553 113)⟩,(R Z3234 u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3337,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z1173 u24 24),(R (R Z5041 u12 12) u76 76),(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨Z1936,Z6644,Z1936,Z1936⟩,⟨(R u113 Z2604 113),(R (R Z7352 u64 64) u128 128),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z272,Z3618,Z272,Z272⟩,⟨Z1382,(R (R Z5600 u39 39) u103 103),Z1382,Z1382⟩,⟨Z2157,Z6850,Z2157,Z2157⟩,⟨Z2775,Z7607,Z2775,Z2775⟩⟩,⟨⟨(R Z535 u12 12),Z3854,(R Z535 u12 12),(R Z535 u12 12)⟩,⟨(R u29 Z1508 29),(R (R Z5836 u39 39) u103 103),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨Z2269,Z7059,Z2269,Z2269⟩,⟨Z2962,(R (R Z7822 u64 64) u128 128),Z2962,Z2962⟩⟩,⟨⟨(R Z934 u81 81),(R (R Z4970 u12 12) u76 76),(R Z934 u81 81),(R Z934 u81 81)⟩,⟨(R (R Z1791 u33 33) u39 39),Z6284,(R (R Z1791 u33 33) u39 39),(R (R Z1791 u33 33) u39 39)⟩,⟨(R u109 Z2411 109),Z7161,(R u109 Z2411 109),(R u109 Z2411 109)⟩,Z3056⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3412,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u88 (R u84 Z1234 84) 88),(R (R Z5169 u39 39) u103 103),(R u88 (R u84 Z1234 84) 88),(R u88 (R u84 Z1234 84) 88)⟩,⟨Z1963,Z6692,Z1963,Z1963⟩,⟨(R Z2651 u20 20),Z7377,(R Z2651 u20 20),(R Z2651 u20 20)⟩⟩,⟨⟨Z343,Z3679,Z343,Z343⟩,⟨Z1408,Z5670,Z1408,Z1408⟩,⟨Z2186,(R (R Z6880 u64 64) u128 128),Z2186,Z2186⟩,⟨Z2802,(R (R Z7717 u64 64) u128 128),Z2802,Z2802⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z3882,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u29 Z1556 29),Z6020,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u45 Z2298 45),Z7092,(R u45 Z2298 45),(R u45 Z2298 45)⟩,Z2987⟩,⟨⟨(R u88 (R u84 Z1022 84) 88),(R (R Z4989 u12 12) u76 76),(R u88 (R u84 Z1022 84) 88),(R u88 (R u84 Z1022 84) 88)⟩,⟨Z1824,Z6424,Z1824,Z1824⟩,⟨(R u80 Z2479 80),Z7206,(R u80 Z2479 80),(R u80 Z2479 80)⟩,Z3092⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3465,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1307,Z5441,Z1307,Z1307⟩,⟨(R u8 Z2046 8),Z6737,(R u8 Z2046 8),(R u8 Z2046 8)⟩,⟨(R u84 Z2673 84),Z7516,(R u84 Z2673 84),(R u84 Z2673 84)⟩⟩,⟨⟨(R u65 Z434 65),Z3761,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1446,(R (R Z5728 u39 39) u103 103),Z1446,Z1446⟩,⟨Z2222,(R (R Z6958 u64 64) u128 128),Z2222,Z2222⟩,⟨Z2841,Z7754,Z2841,Z2841⟩⟩,⟨⟨(R u80 Z712 80),(R (R Z4918 u12 12) u76 76),(R u80 Z712 80),(R u80 Z712 80)⟩,⟨(R u93 Z1595 93),Z6118,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u109 Z2325 109),Z7120,(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3006⟩,⟨⟨(R u93 Z1070 93),(R (R Z5007 u12 12) u76 76),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1846,Z6528,Z1846,Z1846⟩,⟨(R u49 Z2525 49),Z7272,(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3158⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3536,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1353,(R (R Z5534 u39 39) u103 103),Z1353,Z1353⟩,⟨(R u109 Z2110 109),(R (R Z6805 u64 64) u128 128),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2749,Z7547,Z2749,Z2749⟩⟩,⟨⟨Z492,Z3818,Z492,Z492⟩,⟨(R u93 Z1491 93),Z5788,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨Z2241,Z7022,Z2241,Z2241⟩,⟨(R u49 Z2901 49),(R (R Z7795 u64 64) u128 128),(R u49 Z2901 49),(R u49 Z2901 49)⟩⟩,⟨⟨(R u80 Z819 80),(R (R Z4953 u12 12) u76 76),(R u80 Z819 80),(R u80 Z819 80)⟩,⟨Z1749,Z6212,Z1749,Z1749⟩,⟨(R u109 Z2358 109),Z7141,(R u109 Z2358 109),(R u109 Z2358 109)⟩,Z3035⟩,⟨⟨(R u88 Z1132 88),(R (R Z5023 u12 12) u76 76),(R u88 Z1132 88),(R u88 Z1132 88)⟩,⟨Z1862,Z6596,Z1862,Z1862⟩,⟨(R u113 Z2557 113),(R (R Z7319 u64 64) u128 128),(R u113 Z2557 113),(R u113 Z2557 113)⟩,(R Z3258 u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3317,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u88 Z1137 88),(R (R (R (R Z5029 u12 12) u39 39) u76 76) u103 103),(R u88 Z1137 88),(R u88 Z1137 88)⟩,⟨Z1868,Z6612,Z1868,Z1868⟩,⟨(R u49 Z2577 49),Z7325,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨(R u65 Z227 65),Z3581,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1358,(R (R Z5559 u39 39) u103 103),Z1358,Z1358⟩,⟨(R u109 Z2128 109),Z6832,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z2757,Z7554,Z2757,Z2757⟩⟩,⟨⟨Z505,Z3829,Z505,Z505⟩,⟨(R u93 Z1497 93),(R (R Z5795 u39 39) u103 103),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨Z2247,(R (R Z7035 u64 64) u128 128),Z2247,Z2247⟩,⟨(R u113 Z2933 113),(R (R Z7802 u64 64) u128 128),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z883,(R (R (R (R Z4958 u12 12) u39 39) u76 76) u103 103),Z883,Z883⟩,⟨Z1757,Z6228,Z1757,Z1757⟩,⟨(R u109 Z2363 109),Z7147,(R u109 Z2363 109),(R u109 Z2363 109)⟩,Z3044⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3355,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u88 Z1180 88),(R (R Z5052 u12 12) u76 76),(R u88 Z1180 88),(R u88 Z1180 88)⟩,⟨Z1947,(R (R Z6652 u64 64) u128 128),Z1947,Z1947⟩,⟨(R u113 Z2615 113),(R (R Z7361 u64 64) u128 128),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z293,Z3637,Z293,Z293⟩,⟨Z1393,Z5614,Z1393,Z1393⟩,⟨Z2171,Z6861,Z2171,Z2171⟩,⟨Z2780,(R (R Z7622 u64 64) u128 128),Z2780,Z2780⟩⟩,⟨⟨Z555,Z3866,Z555,Z555⟩,⟨(R u93 Z1530 93),Z5988,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨Z2276,Z7064,Z2276,Z2276⟩,⟨Z2972,Z7834,Z2972,Z2972⟩⟩,⟨⟨(R u84 Z968 84),(R (R Z4976 u12 12) u76 76),(R u84 Z968 84),(R u84 Z968 84)⟩,⟨(R (R Z1812 u97 97) u103 103),Z6360,(R (R Z1812 u97 97) u103 103),(R (R Z1812 u97 97) u103 103)⟩,⟨Z2435,(R (R Z7172 u64 64) u128 128),Z2435,Z2435⟩,Z3067⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3427,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u88 (R u84 Z1245 84) 88),Z5223,(R u88 (R u84 Z1245 84) 88),(R u88 (R u84 Z1245 84) 88)⟩,⟨Z1971,Z6704,Z1971,Z1971⟩,⟨Z2660,(R (R Z7387 u64 64) u128 128),Z2660,Z2660⟩⟩,⟨⟨(R (R Z351 u72 72) u103 103),Z3716,(R (R Z351 u72 72) u103 103),(R (R Z351 u72 72) u103 103)⟩,⟨Z1413,(R (R Z5683 u39 39) u103 103),Z1413,Z1413⟩,⟨Z2197,Z6890,Z2197,Z2197⟩,⟨Z2815,Z7734,Z2815,Z2815⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R Z4907 u12 12) u76 76),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u29 Z1567 29),(R (R Z6028 u64 64) u128 128),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u45 Z2312 45),Z7098,(R u45 Z2312 45),(R u45 Z2312 45)⟩,Z2992⟩,⟨⟨(R u88 (R u84 Z1027 84) 88),(R (R (R (R Z4994 u12 12) u39 39) u76 76) u103 103),(R u88 (R u84 Z1027 84) 88),(R u88 (R u84 Z1027 84) 88)⟩,⟨Z1829,Z6444,Z1829,Z1829⟩,⟨(R u49 (R (R Z2505 u17 17) u33 33) 49),Z7240,(R u49 (R (R Z2505 u17 17) u33 33) 49),(R u49 (R (R Z2505 u17 17) u33 33) 49)⟩,(R Z3100 u128 128)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3495,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1330,(R (R Z5465 u39 39) u103 103),Z1330,Z1330⟩,⟨Z2067,(R (R Z6747 u64 64) u128 128),Z2067,Z2067⟩,⟨(R u113 Z2708 113),Z7522,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u65 Z452 65),Z3767,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u29 Z1468 29),Z5759,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨Z2230,(R (R Z6991 u64 64) u128 128),Z2230,Z2230⟩,⟨(R (R Z2865 u24 24) u64 64),(R (R Z7767 u64 64) u128 128),(R (R Z2865 u24 24) u64 64),(R (R Z2865 u24 24) u64 64)⟩⟩,⟨⟨(R Z748 u16 16),(R (R Z4925 u12 12) u76 76),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R (R (R Z1630 u16 16) u24 24) u64 64),Z6138,(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R (R Z1630 u16 16) u24 24) u64 64)⟩,⟨(R u45 Z2331 45),Z7128,(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3017⟩,⟨⟨(R Z1091 u81 81),(R (R Z5012 u12 12) u76 76),(R Z1091 u81 81),(R Z1091 u81 81)⟩,⟨Z1851,Z6548,Z1851,Z1851⟩,⟨(R u49 Z2530 49),(R (R Z7282 u64 64) u128 128),(R u49 Z2530 49),(R u49 Z2530 49)⟩,(R Z3205 u128 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3324,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1148,(R (R (R (R Z5033 u12 12) u39 39) u76 76) u103 103),Z1148,Z1148⟩,⟨(R u109 Z1905 109),(R (R Z6626 u64 64) u128 128),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u49 Z2587 49),Z7329,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z244,Z3591,Z244,Z244⟩,⟨Z1365,(R (R Z5565 u39 39) u103 103),Z1365,Z1365⟩,⟨Z2144,Z6841,Z2144,Z2144⟩,⟨Z2768,(R (R Z7560 u64 64) u128 128),Z2768,Z2768⟩⟩,⟨⟨(R Z509 u76 76),Z3843,(R Z509 u76 76),(R Z509 u76 76)⟩,⟨(R u29 Z1501 29),(R (R Z5820 u39 39) u103 103),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨Z2254,Z7046,Z2254,Z2254⟩,⟨Z2946,Z7808,Z2946,Z2946⟩⟩,⟨⟨(R Z908 u17 17),(R (R Z4963 u12 12) u76 76),(R Z908 u17 17),(R Z908 u17 17)⟩,⟨(R Z1762 u97 97),Z6252,(R Z1762 u97 97),(R Z1762 u97 97)⟩,⟨(R u45 Z2383 45),(R (R Z7151 u64 64) u128 128),(R u45 Z2383 45),(R u45 Z2383 45)⟩,Z3048⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3375,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1190,(R (R Z5056 u12 12) u76 76),Z1190,Z1190⟩,⟨Z1953,Z6668,Z1953,Z1953⟩,⟨Z2628,Z7366,Z2628,Z2628⟩⟩,⟨⟨(R Z297 u72 72),Z3644,(R Z297 u72 72),(R Z297 u72 72)⟩,⟨Z1400,Z5653,Z1400,Z1400⟩,⟨Z2178,(R (R Z6868 u64 64) u128 128),Z2178,Z2178⟩,⟨Z2784,(R (R Z7704 u64 64) u128 128),Z2784,Z2784⟩⟩,⟨⟨(R Z559 u76 76),Z3875,(R Z559 u76 76),(R Z559 u76 76)⟩,⟨(R u93 Z1534 93),Z6000,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨Z2285,Z7084,Z2285,Z2285⟩,⟨Z2978,(R (R Z7842 u64 64) u128 128),Z2978,Z2978⟩⟩,⟨⟨(R u84 Z972 84),(R (R Z4980 u12 12) u76 76),(R u84 Z972 84),(R u84 Z972 84)⟩,⟨(R (R Z1817 u97 97) u103 103),Z6380,(R (R Z1817 u97 97) u103 103),(R (R Z1817 u97 97) u103 103)⟩,⟨(R (R Z2460 u16 16) u64 64),Z7178,(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,(R Z3077 u64 64)⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3455,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u93 Z1281 93),(R (R Z5260 u39 39) u103 103),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z1975,Z6720,Z1975,Z1975⟩,⟨Z2665,(R (R Z7397 u64 64) u128 128),Z2665,Z2665⟩⟩,⟨⟨(R u8 Z366 8),Z3729,(R u8 Z366 8),(R u8 Z366 8)⟩,⟨Z1426,Z5696,Z1426,Z1426⟩,⟨Z2209,Z6913,Z2209,Z2209⟩,⟨Z2831,Z7742,Z2831,Z2831⟩⟩,⟨⟨(R Z694 u16 16),(R (R Z4911 u12 12) u76 76),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u93 Z1582 93),Z6068,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u109 Z2316 109),Z7102,(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z2996⟩,⟨⟨(R u88 (R u84 Z1033 84) 88),(R (R Z5000 u12 12) u76 76),(R u88 (R u84 Z1033 84) 88),(R u88 (R u84 Z1033 84) 88)⟩,⟨Z1833,Z6500,Z1833,Z1833⟩,⟨(R u113 Z2511 113),Z7251,(R u113 Z2511 113),(R u113 Z2511 113)⟩,(R Z3104 u128 128)⟩⟩,⟨⟨⟨(R u8 Z148 8),Z3503,(R u8 Z148 8),(R u8 Z148 8)⟩,⟨Z1341,(R (R Z5486 u39 39) u103 103),Z1341,Z1341⟩,⟨(R (R Z2078 u72 72) u103 103),Z6770,(R (R Z2078 u72 72) u103 103),(R (R Z2078 u72 72) u103 103)⟩,⟨(R u113 Z2720 113),Z7532,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R Z480 u12 12),Z3793,(R Z480 u12 12),(R Z480 u12 12)⟩,⟨(R u29 Z1483 29),(R (R Z5766 u39 39) u103 103),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨Z2234,Z7009,Z2234,Z2234⟩,⟨(R u88 Z2873 88),Z7774,(R u88 Z2873 88),(R u88 Z2873 88)⟩⟩,⟨⟨(R u80 Z758 80),(R (R Z4930 u12 12) u76 76),(R u80 Z758 80),(R u80 Z758 80)⟩,⟨(R u88 (R u80 Z1646 80) 88),(R (R Z6168 u64 64) u128 128),(R u88 (R u80 Z1646 80) 88),(R u88 (R u80 Z1646 80) 88)⟩,⟨(R u45 Z2335 45),Z7133,(R u45 Z2335 45),(R u45 Z2335 45)⟩,Z3028⟩,⟨⟨(R Z1118 u24 24),(R (R Z5016 u12 12) u76 76),(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨Z1855,(R (R Z6566 u64 64) u128 128),Z1855,Z1855⟩,⟨(R u113 Z2550 113),Z7307,(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3209⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),Z3331,(R (R (R u65 Z34 65) u81 81) u97 97),(R (R (R u65 Z34 65) u81 81) u97 97)⟩,⟨(R Z1170 u24 24),(R (R Z5038 u12 12) u76 76),(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨Z1924,Z6632,Z1924,Z1924⟩,⟨(R u49 Z2591 49),Z7344,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R u8 Z262 8),Z3615,(R u8 Z262 8),(R u8 Z262 8)⟩,⟨Z1375,Z5592,Z1375,Z1375⟩,⟨Z2151,(R (R Z6847 u64 64) u128 128),Z2151,Z2151⟩,⟨Z2772,Z7597,Z2772,Z2772⟩⟩,⟨⟨Z531,Z3849,Z531,Z531⟩,⟨(R u29 Z1505 29),(R (R Z5833 u39 39) u103 103),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R Z2266 u12 12),Z7055,(R Z2266 u12 12),(R Z2266 u12 12)⟩,⟨Z2958,(R (R Z7816 u64 64) u128 128),Z2958,Z2958⟩⟩,⟨⟨(R u84 Z925 84),(R (R Z4967 u12 12) u76 76),(R u84 Z925 84),(R u84 Z925 84)⟩,⟨(R (R Z1787 u33 33) u39 39),Z6272,(R (R Z1787 u33 33) u39 39),(R (R Z1787 u33 33) u39 39)⟩,⟨(R u45 Z2395 45),Z7156,(R u45 Z2395 45),(R u45 Z2395 45)⟩,Z3052⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3397,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u88 Z1229 88),Z5158,(R u88 Z1229 88),(R u88 Z1229 88)⟩,⟨Z1960,Z6680,Z1960,Z1960⟩,⟨Z2645,Z7372,Z2645,Z2645⟩⟩,⟨⟨(R u8 Z305 8),Z3665,(R u8 Z305 8),(R u8 Z305 8)⟩,⟨Z1404,Z5666,Z1404,Z1404⟩,⟨Z2183,Z6874,Z2183,Z2183⟩,⟨Z2789,Z7708,Z2789,Z2789⟩⟩,⟨⟨(R Z563 u76 76),Z3879,(R Z563 u76 76),(R Z563 u76 76)⟩,⟨Z1553,Z6008,Z1553,Z1553⟩,⟨(R Z2293 u76 76),Z7088,(R Z2293 u76 76),(R Z2293 u76 76)⟩,⟨Z2984,(R (R Z7852 u64 64) u128 128),Z2984,Z2984⟩⟩,⟨⟨(R u88 (R u84 Z1016 84) 88),(R (R Z4984 u12 12) u76 76),(R u88 (R u84 Z1016 84) 88),(R u88 (R u84 Z1016 84) 88)⟩,⟨Z1821,Z6412,Z1821,Z1821⟩,⟨Z2472,Z7186,Z2472,Z2472⟩,Z3086⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3462,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u93 Z1293 93),(R (R Z5291 u39 39) u103 103),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2042,(R (R Z6730 u64 64) u128 128),Z2042,Z2042⟩,⟨(R u84 Z2670 84),Z7512,(R u84 Z2670 84),(R u84 Z2670 84)⟩⟩,⟨⟨Z406,Z3756,Z406,Z406⟩,⟨Z1440,Z5714,Z1440,Z1440⟩,⟨Z2218,Z6950,Z2218,Z2218⟩,⟨(R Z2838 u103 103),Z7748,(R Z2838 u103 103),(R Z2838 u103 103)⟩⟩,⟨⟨(R u80 Z709 80),(R (R Z4915 u12 12) u76 76),(R u80 Z709 80),(R u80 Z709 80)⟩,⟨(R u93 Z1592 93),(R (R Z6098 u64 64) u128 128),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u109 Z2320 109),(R (R Z7106 u64 64) u128 128),(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z3002⟩,⟨⟨(R u29 Z1044 29),(R (R (R (R Z5004 u12 12) u39 39) u76 76) u103 103),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1837,Z6516,Z1837,Z1837⟩,⟨Z2522,Z7266,Z2522,Z2522⟩,(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨⟨(R u84 Z183 84),Z3528,(R u84 Z183 84),(R u84 Z183 84)⟩,⟨Z1349,Z5521,Z1349,Z1349⟩,⟨(R Z2082 u72 72),Z6799,(R Z2082 u72 72),(R Z2082 u72 72)⟩,⟨Z2743,(R (R Z7538 u64 64) u128 128),Z2743,Z2743⟩⟩,⟨⟨Z484,Z3800,Z484,Z484⟩,⟨(R u93 Z1488 93),Z5777,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨Z2238,Z7017,Z2238,Z2238⟩,⟨(R Z2887 u128 128),(R (R Z7786 u64 64) u128 128),(R Z2887 u128 128),(R Z2887 u128 128)⟩⟩,⟨⟨(R u80 Z806 80),(R (R Z4935 u12 12) u76 76),(R u80 Z806 80),(R u80 Z806 80)⟩,⟨(R Z1735 u33 33),Z6200,(R Z1735 u33 33),(R Z1735 u33 33)⟩,⟨(R u45 Z2339 45),Z7138,(R u45 Z2339 45),(R u45 Z2339 45)⟩,Z3032⟩,⟨⟨(R u88 Z1124 88),(R (R Z5020 u12 12) u76 76),(R u88 Z1124 88),(R u88 Z1124 88)⟩,⟨Z1859,Z6584,Z1859,Z1859⟩,⟨(R u113 Z2554 113),Z7313,(R u113 Z2554 113),(R u113 Z2554 113)⟩,(R Z3235 u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3339,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u88 Z1175 88),(R (R Z5043 u12 12) u76 76),(R u88 Z1175 88),(R u88 Z1175 88)⟩,⟨Z1937,Z6648,Z1937,Z1937⟩,⟨(R u113 Z2605 113),Z7353,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z281,Z3619,Z281,Z281⟩,⟨Z1383,Z5601,Z1383,Z1383⟩,⟨Z2159,(R (R Z6855 u64 64) u128 128),Z2159,Z2159⟩,⟨Z2776,(R (R Z7611 u64 64) u128 128),Z2776,Z2776⟩⟩,⟨⟨(R Z536 u12 12),Z3855,(R Z536 u12 12),(R Z536 u12 12)⟩,⟨(R u29 Z1509 29),(R (R Z5837 u39 39) u103 103),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨Z2270,Z7060,Z2270,Z2270⟩,⟨Z2964,(R (R Z7826 u64 64) u128 128),Z2964,Z2964⟩⟩,⟨⟨(R (R Z957 u17 17) u20 20),(R (R (R (R Z4971 u12 12) u39 39) u76 76) u103 103),(R (R Z957 u17 17) u20 20),(R (R Z957 u17 17) u20 20)⟩,⟨Z1799,Z6288,Z1799,Z1799⟩,⟨(R u109 Z2412 109),(R (R Z7162 u64 64) u128 128),(R u109 Z2412 109),(R u109 Z2412 109)⟩,Z3060⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3413,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u88 Z1236 88),(R (R Z5170 u39 39) u103 103),(R u88 Z1236 88),(R u88 Z1236 88)⟩,⟨Z1966,Z6696,Z1966,Z1966⟩,⟨(R Z2652 u20 20),Z7378,(R Z2652 u20 20),(R Z2652 u20 20)⟩⟩,⟨⟨(R Z347 u72 72),Z3689,(R Z347 u72 72),(R Z347 u72 72)⟩,⟨Z1409,Z5671,Z1409,Z1409⟩,⟨Z2187,(R (R Z6882 u64 64) u128 128),Z2187,Z2187⟩,⟨Z2805,(R (R Z7722 u64 64) u128 128),Z2805,Z2805⟩⟩,⟨⟨(R u45 (R u29 Z637 29) 45),Z3885,(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨(R u29 Z1557 29),Z6024,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u45 Z2299 45),Z7093,(R u45 Z2299 45),(R u45 Z2299 45)⟩,Z2988⟩,⟨⟨(R u84 Z1023 84),(R (R Z4990 u12 12) u76 76),(R u84 Z1023 84),(R u84 Z1023 84)⟩,⟨Z1825,Z6428,Z1825,Z1825⟩,⟨(R Z2482 u128 128),Z7209,(R Z2482 u128 128),(R Z2482 u128 128)⟩,Z3093⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3488,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1321,Z5444,Z1321,Z1321⟩,⟨(R u8 Z2048 8),Z6741,(R u8 Z2048 8),(R u8 Z2048 8)⟩,⟨(R u84 Z2674 84),Z7517,(R u84 Z2674 84),(R u84 Z2674 84)⟩⟩,⟨⟨(R u65 Z440 65),Z3762,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u84 Z1448 84),(R (R Z5729 u39 39) u103 103),(R u84 Z1448 84),(R u84 Z1448 84)⟩,⟨Z2223,Z6969,Z2223,Z2223⟩,⟨Z2843,Z7757,Z2843,Z2843⟩⟩,⟨⟨Z722,(R (R Z4919 u12 12) u76 76),Z722,Z722⟩,⟨Z1606,Z6120,Z1606,Z1606⟩,⟨(R u109 Z2326 109),Z7121,(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3009⟩,⟨⟨(R u93 Z1076 93),(R (R Z5008 u12 12) u76 76),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1847,(R (R Z6532 u64 64) u128 128),Z1847,Z1847⟩,⟨(R u49 Z2526 49),Z7273,(R u49 Z2526 49),(R u49 Z2526 49)⟩,(R Z3179 u64 64)⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3540,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1354,Z5539,Z1354,Z1354⟩,⟨(R u109 Z2115 109),Z6809,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2750,Z7550,Z2750,Z2750⟩⟩,⟨⟨Z495,Z3820,Z495,Z495⟩,⟨(R u93 Z1492 93),(R (R Z5789 u39 39) u103 103),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨Z2242,Z7025,Z2242,Z2242⟩,⟨(R u49 Z2908 49),(R (R Z7796 u64 64) u128 128),(R u49 Z2908 49),(R u49 Z2908 49)⟩⟩,⟨⟨(R u80 (R (R Z824 u72 72) u76 76) 80),(R (R Z4954 u12 12) u76 76),(R u80 (R (R Z824 u72 72) u76 76) 80),(R u80 (R (R Z824 u72 72) u76 76) 80)⟩,⟨Z1750,Z6216,Z1750,Z1750⟩,⟨(R u109 Z2359 109),Z7143,(R u109 Z2359 109),(R u109 Z2359 109)⟩,Z3037⟩,⟨⟨(R u88 Z1133 88),(R (R Z5025 u12 12) u76 76),(R u88 Z1133 88),(R u88 Z1133 88)⟩,⟨Z1864,(R (R Z6598 u64 64) u128 128),Z1864,Z1864⟩,⟨(R u113 Z2558 113),Z7321,(R u113 Z2558 113),(R u113 Z2558 113)⟩,(R Z3259 u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),Z3318,(R (R (R u1 Z18 1) u17 17) u33 33),(R (R (R u1 Z18 1) u17 17) u33 33)⟩,⟨Z1138,(R (R (R (R Z5030 u12 12) u39 39) u76 76) u103 103),Z1138,Z1138⟩,⟨Z1869,Z6616,Z1869,Z1869⟩,⟨(R u49 Z2578 49),Z7326,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R u65 Z232 65),Z3582,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1359,(R (R Z5562 u39 39) u103 103),Z1359,Z1359⟩,⟨(R Z2133 u97 97),(R (R Z6838 u64 64) u128 128),(R Z2133 u97 97),(R Z2133 u97 97)⟩,⟨Z2762,Z7555,Z2762,Z2762⟩⟩,⟨⟨(R Z506 u76 76),Z3830,(R Z506 u76 76),(R Z506 u76 76)⟩,⟨(R u93 Z1498 93),Z5800,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨Z2248,Z7039,Z2248,Z2248⟩,⟨(R u113 Z2934 113),Z7803,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R (R Z904 u17 17) u20 20),(R (R Z4959 u12 12) u76 76),(R (R Z904 u17 17) u20 20),(R (R Z904 u17 17) u20 20)⟩,⟨(R Z1759 u97 97),(R (R Z6232 u64 64) u128 128),(R Z1759 u97 97),(R Z1759 u97 97)⟩,⟨(R u109 Z2364 109),Z7148,(R u109 Z2364 109),(R u109 Z2364 109)⟩,Z3045⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3357,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u88 Z1181 88),(R (R Z5053 u12 12) u76 76),(R u88 Z1181 88),(R u88 Z1181 88)⟩,⟨Z1948,Z6656,Z1948,Z1948⟩,⟨(R u113 Z2616 113),Z7362,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R Z294 u72 72),Z3639,(R Z294 u72 72),(R Z294 u72 72)⟩,⟨Z1394,(R (R Z5625 u39 39) u103 103),Z1394,Z1394⟩,⟨Z2174,(R (R Z6862 u64 64) u128 128),Z2174,Z2174⟩,⟨Z2781,(R (R Z7629 u64 64) u128 128),Z2781,Z2781⟩⟩,⟨⟨Z556,Z3868,Z556,Z556⟩,⟨(R u93 Z1531 93),Z5992,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨Z2279,Z7066,Z2279,Z2279⟩,⟨Z2973,(R (R Z7836 u64 64) u128 128),Z2973,Z2973⟩⟩,⟨⟨(R u84 Z969 84),(R (R Z4977 u12 12) u76 76),(R u84 Z969 84),(R u84 Z969 84)⟩,⟨(R (R Z1813 u97 97) u103 103),Z6366,(R (R Z1813 u97 97) u103 103),(R (R Z1813 u97 97) u103 103)⟩,⟨(R Z2456 u64 64),Z7174,(R Z2456 u64 64),(R Z2456 u64 64)⟩,Z3068⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3451,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u88 (R Z1251 u72 72) 88),(R (R Z5250 u39 39) u103 103),(R u88 (R Z1251 u72 72) 88),(R u88 (R Z1251 u72 72) 88)⟩,⟨Z1972,(R (R Z6706 u64 64) u128 128),Z1972,Z1972⟩,⟨Z2662,(R (R Z7391 u64 64) u128 128),Z2662,Z2662⟩⟩,⟨⟨(R u8 Z354 8),Z3719,(R u8 Z354 8),(R u8 Z354 8)⟩,⟨Z1414,(R (R Z5684 u39 39) u103 103),Z1414,Z1414⟩,⟨Z2198,Z6894,Z2198,Z2198⟩,⟨Z2818,Z7735,Z2818,Z2818⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R Z4908 u12 12) u76 76),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u29 Z1568 29),Z6036,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u109 Z2313 109),Z7099,(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z2993⟩,⟨⟨(R u88 (R u84 Z1028 84) 88),(R (R Z4995 u12 12) u76 76),(R u88 (R u84 Z1028 84) 88),(R u88 (R u84 Z1028 84) 88)⟩,⟨Z1830,(R (R Z6446 u64 64) u128 128),Z1830,Z1830⟩,⟨(R u113 Z2506 113),Z7242,(R u113 Z2506 113),(R u113 Z2506 113)⟩,(R Z3101 u128 128)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3496,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1335,(R (R Z5481 u39 39) u103 103),Z1335,Z1335⟩,⟨Z2068,Z6759,Z2068,Z2068⟩,⟨(R u113 Z2713 113),Z7524,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z455,Z3769,Z455,Z455⟩,⟨(R u29 Z1470 29),(R (R Z5761 u39 39) u103 103),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨Z2231,Z6994,Z2231,Z2231⟩,⟨(R (R Z2866 u24 24) u64 64),(R (R Z7768 u64 64) u128 128),(R (R Z2866 u24 24) u64 64),(R (R Z2866 u24 24) u64 64)⟩⟩,⟨⟨(R u80 Z755 80),(R (R Z4926 u12 12) u76 76),(R u80 Z755 80),(R u80 Z755 80)⟩,⟨(R (R (R Z1631 u16 16) u24 24) u64 64),Z6140,(R (R (R Z1631 u16 16) u24 24) u64 64),(R (R (R Z1631 u16 16) u24 24) u64 64)⟩,⟨(R u45 Z2332 45),Z7129,(R u45 Z2332 45),(R u45 Z2332 45)⟩,Z3018⟩,⟨⟨Z1095,(R (R (R (R Z5013 u12 12) u39 39) u76 76) u103 103),Z1095,Z1095⟩,⟨Z1852,Z6552,Z1852,Z1852⟩,⟨(R u49 Z2531 49),(R (R Z7286 u64 64) u128 128),(R u49 Z2531 49),(R u49 Z2531 49)⟩,(R Z3206 u128 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3325,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1160,(R (R (R (R Z5034 u12 12) u39 39) u76 76) u103 103),Z1160,Z1160⟩,⟨(R u109 Z1906 109),(R (R Z6627 u64 64) u128 128),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u49 Z2588 49),Z7330,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z247,Z3595,Z247,Z247⟩,⟨Z1368,Z5587,Z1368,Z1368⟩,⟨Z2145,Z6842,Z2145,Z2145⟩,⟨Z2769,(R (R Z7563 u64 64) u128 128),Z2769,Z2769⟩⟩,⟨⟨(R Z511 u76 76),Z3845,(R Z511 u76 76),(R Z511 u76 76)⟩,⟨(R u29 Z1502 29),(R (R Z5821 u39 39) u103 103),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨Z2256,Z7047,Z2256,Z2256⟩,⟨Z2950,Z7809,Z2950,Z2950⟩⟩,⟨⟨(R u84 Z920 84),(R (R Z4964 u12 12) u76 76),(R u84 Z920 84),(R u84 Z920 84)⟩,⟨(R Z1763 u97 97),Z6256,(R Z1763 u97 97),(R Z1763 u97 97)⟩,⟨(R u45 Z2385 45),Z7152,(R u45 Z2385 45),(R u45 Z2385 45)⟩,Z3049⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3378,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1193,(R (R Z5094 u39 39) u103 103),Z1193,Z1193⟩,⟨Z1954,(R (R Z6670 u64 64) u128 128),Z1954,Z1954⟩,⟨Z2633,Z7368,Z2633,Z2633⟩⟩,⟨⟨(R Z299 u72 72),Z3647,(R Z299 u72 72),(R Z299 u72 72)⟩,⟨Z1401,(R (R Z5655 u39 39) u103 103),Z1401,Z1401⟩,⟨Z2179,Z6869,Z2179,Z2179⟩,⟨Z2785,Z7705,Z2785,Z2785⟩⟩,⟨⟨(R Z560 u76 76),Z3876,(R Z560 u76 76),(R Z560 u76 76)⟩,⟨(R u93 Z1535 93),Z6002,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R Z2290 u76 76),Z7085,(R Z2290 u76 76),(R Z2290 u76 76)⟩,⟨Z2979,(R (R Z7845 u64 64) u128 128),Z2979,Z2979⟩⟩,⟨⟨Z979,(R (R Z4981 u12 12) u76 76),Z979,Z979⟩,⟨Z1818,(R (R Z6398 u64 64) u128 128),Z1818,Z1818⟩,⟨(R (R Z2461 u16 16) u64 64),Z7181,(R (R Z2461 u16 16) u64 64),(R (R Z2461 u16 16) u64 64)⟩,Z3080⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3456,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u93 Z1286 93),(R (R Z5288 u39 39) u103 103),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z1976,Z6723,Z1976,Z1976⟩,⟨(R u84 Z2667 84),Z7490,(R u84 Z2667 84),(R u84 Z2667 84)⟩⟩,⟨⟨(R (R (R u8 Z377 8) u16 16) u24 24),Z3733,(R (R (R u8 Z377 8) u16 16) u24 24),(R (R (R u8 Z377 8) u16 16) u24 24)⟩,⟨(R (R Z1437 u12 12) u20 20),Z5702,(R (R Z1437 u12 12) u20 20),(R (R Z1437 u12 12) u20 20)⟩,⟨Z2211,Z6915,Z2211,Z2211⟩,⟨(R Z2834 u103 103),Z7743,(R Z2834 u103 103),(R Z2834 u103 103)⟩⟩,⟨⟨(R Z695 u16 16),(R (R Z4912 u12 12) u76 76),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u93 Z1583 93),Z6084,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u109 Z2317 109),Z7103,(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z2997⟩,⟨⟨(R u88 (R u84 Z1034 84) 88),(R (R Z5001 u12 12) u76 76),(R u88 (R u84 Z1034 84) 88),(R u88 (R u84 Z1034 84) 88)⟩,⟨Z1834,Z6504,Z1834,Z1834⟩,⟨(R u113 Z2512 113),(R (R Z7256 u64 64) u128 128),(R u113 Z2512 113),(R u113 Z2512 113)⟩,(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨⟨(R u8 Z154 8),Z3505,(R u8 Z154 8),(R u8 Z154 8)⟩,⟨Z1342,(R (R Z5487 u39 39) u103 103),Z1342,Z1342⟩,⟨(R (R Z2079 u72 72) u103 103),Z6774,(R (R Z2079 u72 72) u103 103),(R (R Z2079 u72 72) u103 103)⟩,⟨(R u113 Z2726 113),Z7533,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R Z481 u12 12),Z3794,(R Z481 u12 12),(R Z481 u12 12)⟩,⟨(R u93 Z1484 93),(R (R Z5767 u39 39) u103 103),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨Z2235,Z7010,Z2235,Z2235⟩,⟨(R u88 Z2876 88),(R (R Z7775 u64 64) u128 128),(R u88 Z2876 88),(R u88 Z2876 88)⟩⟩,⟨⟨(R u80 Z759 80),(R (R Z4931 u12 12) u76 76),(R u80 Z759 80),(R u80 Z759 80)⟩,⟨(R u88 (R u80 Z1649 80) 88),Z6172,(R u88 (R u80 Z1649 80) 88),(R u88 (R u80 Z1649 80) 88)⟩,⟨(R u45 Z2336 45),Z7135,(R u45 Z2336 45),(R u45 Z2336 45)⟩,Z3029⟩,⟨⟨(R Z1119 u24 24),(R (R Z5017 u12 12) u76 76),(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨Z1856,(R (R Z6568 u64 64) u128 128),Z1856,Z1856⟩,⟨(R u113 Z2551 113),Z7309,(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3211⟩⟩⟩,⟨⟨⟨⟨Z35,Z3333,Z35,Z35⟩,⟨(R Z1171 u24 24),(R (R Z5039 u12 12) u76 76),(R Z1171 u24 24),(R Z1171 u24 24)⟩,⟨Z1930,Z6636,Z1930,Z1930⟩,⟨(R u113 Z2602 113),Z7346,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u8 Z263 8),Z3616,(R u8 Z263 8),(R u8 Z263 8)⟩,⟨Z1376,Z5595,Z1376,Z1376⟩,⟨Z2152,Z6848,Z2152,Z2152⟩,⟨Z2773,(R (R Z7604 u64 64) u128 128),Z2773,Z2773⟩⟩,⟨⟨(R Z533 u12 12),Z3850,(R Z533 u12 12),(R Z533 u12 12)⟩,⟨(R u29 Z1506 29),(R (R Z5834 u39 39) u103 103),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R Z2267 u12 12),Z7057,(R Z2267 u12 12),(R Z2267 u12 12)⟩,⟨Z2959,(R (R Z7817 u64 64) u128 128),Z2959,Z2959⟩⟩,⟨⟨Z926,(R (R Z4968 u12 12) u76 76),Z926,Z926⟩,⟨(R (R Z1788 u33 33) u39 39),Z6276,(R (R Z1788 u33 33) u39 39),(R (R Z1788 u33 33) u39 39)⟩,⟨(R u45 Z2398 45),(R (R Z7157 u64 64) u128 128),(R u45 Z2398 45),(R u45 Z2398 45)⟩,Z3054⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3399,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u88 Z1231 88),Z5163,(R u88 Z1231 88),(R u88 Z1231 88)⟩,⟨Z1961,(R (R Z6686 u64 64) u128 128),Z1961,Z1961⟩,⟨Z2649,Z7375,Z2649,Z2649⟩⟩,⟨⟨(R u8 Z308 8),Z3672,(R u8 Z308 8),(R u8 Z308 8)⟩,⟨Z1406,Z5668,Z1406,Z1406⟩,⟨Z2184,Z6875,Z2184,Z2184⟩,⟨Z2794,Z7710,Z2794,Z2794⟩⟩,⟨⟨Z564,Z3880,Z564,Z564⟩,⟨(R u29 Z1554 29),Z6012,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R Z2294 u76 76),Z7089,(R Z2294 u76 76),(R Z2294 u76 76)⟩,Z2985⟩,⟨⟨(R u88 (R u84 Z1020 84) 88),(R (R Z4987 u12 12) u76 76),(R u88 (R u84 Z1020 84) 88),(R u88 (R u84 Z1020 84) 88)⟩,⟨Z1822,Z6416,Z1822,Z1822⟩,⟨(R u80 Z2474 80),(R (R Z7187 u64 64) u128 128),(R u80 Z2474 80),(R u80 Z2474 80)⟩,Z3087⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3463,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u93 Z1299 93),(R (R Z5435 u39 39) u103 103),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2044,Z6731,Z2044,Z2044⟩,⟨Z2671,Z7513,Z2671,Z2671⟩⟩,⟨⟨(R u1 Z408 1),Z3758,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u84 Z1441 84),(R (R Z5717 u39 39) u103 103),(R u84 Z1441 84),(R u84 Z1441 84)⟩,⟨Z2219,Z6953,Z2219,Z2219⟩,⟨(R Z2839 u103 103),Z7749,(R Z2839 u103 103),(R Z2839 u103 103)⟩⟩,⟨⟨(R u80 Z710 80),(R (R Z4916 u12 12) u76 76),(R u80 Z710 80),(R u80 Z710 80)⟩,⟨(R u93 Z1593 93),(R (R Z6100 u64 64) u128 128),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u109 Z2322 109),Z7118,(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3003⟩,⟨⟨(R u29 Z1050 29),(R (R Z5005 u12 12) u76 76),(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨Z1838,Z6520,Z1838,Z1838⟩,⟨(R u49 Z2523 49),Z7267,(R u49 Z2523 49),(R u49 Z2523 49)⟩,(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨⟨(R (R Z189 u72 72) u76 76),Z3531,(R (R Z189 u72 72) u76 76),(R (R Z189 u72 72) u76 76)⟩,⟨Z1351,Z5522,Z1351,Z1351⟩,⟨Z2083,Z6801,Z2083,Z2083⟩,⟨Z2746,(R (R Z7545 u64 64) u128 128),Z2746,Z2746⟩⟩,⟨⟨(R Z485 u12 12),Z3810,(R Z485 u12 12),(R Z485 u12 12)⟩,⟨(R u93 Z1489 93),Z5786,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨Z2239,Z7020,Z2239,Z2239⟩,⟨Z2893,(R (R Z7790 u64 64) u128 128),Z2893,Z2893⟩⟩,⟨⟨(R u80 Z807 80),(R (R Z4936 u12 12) u76 76),(R u80 Z807 80),(R u80 Z807 80)⟩,⟨(R Z1736 u33 33),Z6204,(R Z1736 u33 33),(R Z1736 u33 33)⟩,⟨(R u109 Z2356 109),Z7139,(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3033⟩,⟨⟨(R u88 Z1125 88),(R (R (R (R Z5021 u12 12) u39 39) u76 76) u103 103),(R u88 Z1125 88),(R u88 Z1125 88)⟩,⟨Z1860,Z6588,Z1860,Z1860⟩,⟨(R u113 Z2555 113),Z7314,(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3254⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3341,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u88 Z1177 88),(R (R Z5044 u12 12) u76 76),(R u88 Z1177 88),(R u88 Z1177 88)⟩,⟨Z1940,(R (R Z6649 u64 64) u128 128),Z1940,Z1940⟩,⟨(R u113 Z2612 113),Z7355,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z282,Z3620,Z282,Z282⟩,⟨Z1389,Z5605,Z1389,Z1389⟩,⟨Z2161,Z6856,Z2161,Z2161⟩,⟨Z2777,Z7613,Z2777,Z2777⟩⟩,⟨⟨(R Z537 u12 12),Z3857,(R Z537 u12 12),(R Z537 u12 12)⟩,⟨(R u29 Z1510 29),Z5964,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨Z2271,Z7061,Z2271,Z2271⟩,⟨Z2965,(R (R Z7829 u64 64) u128 128),Z2965,Z2965⟩⟩,⟨⟨(R (R Z959 u17 17) u20 20),(R (R Z4972 u12 12) u76 76),(R (R Z959 u17 17) u20 20),(R (R Z959 u17 17) u20 20)⟩,⟨Z1800,(R (R Z6290 u64 64) u128 128),Z1800,Z1800⟩,⟨(R u109 Z2420 109),Z7168,(R u109 Z2420 109),(R u109 Z2420 109)⟩,Z3061⟩⟩,⟨⟨⟨Z88,Z3417,Z88,Z88⟩,⟨(R u88 (R u84 Z1238 84) 88),(R (R Z5171 u39 39) u103 103),(R u88 (R u84 Z1238 84) 88),(R u88 (R u84 Z1238 84) 88)⟩,⟨Z1967,(R (R Z6697 u64 64) u128 128),Z1967,Z1967⟩,⟨(R Z2653 u20 20),Z7381,(R Z2653 u20 20),(R Z2653 u20 20)⟩⟩,⟨⟨(R (R Z348 u72 72) u103 103),Z3690,(R (R Z348 u72 72) u103 103),(R (R Z348 u72 72) u103 103)⟩,⟨Z1410,(R (R Z5672 u39 39) u103 103),Z1410,Z1410⟩,⟨Z2188,(R (R Z6883 u64 64) u128 128),Z2188,Z2188⟩,⟨Z2809,(R (R Z7731 u64 64) u128 128),Z2809,Z2809⟩⟩,⟨⟨(R u45 (R u29 Z638 29) 45),Z3886,(R u45 (R u29 Z638 29) 45),(R u45 (R u29 Z638 29) 45)⟩,⟨(R u29 Z1564 29),(R (R Z6025 u64 64) u128 128),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u45 Z2303 45),(R (R Z7094 u64 64) u128 128),(R u45 Z2303 45),(R u45 Z2303 45)⟩,Z2989⟩,⟨⟨(R u84 Z1024 84),(R (R Z4991 u12 12) u76 76),(R u84 Z1024 84),(R u84 Z1024 84)⟩,⟨Z1826,Z6432,Z1826,Z1826⟩,⟨(R u49 Z2490 49),Z7213,(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3094⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3489,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1322,(R (R Z5446 u39 39) u103 103),Z1322,Z1322⟩,⟨(R u8 Z2049 8),Z6743,(R u8 Z2049 8),(R u8 Z2049 8)⟩,⟨Z2675,Z7519,Z2675,Z2675⟩⟩,⟨⟨(R u65 Z441 65),Z3763,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1452,(R (R Z5730 u39 39) u103 103),Z1452,Z1452⟩,⟨Z2224,(R (R Z6970 u64 64) u128 128),Z2224,Z2224⟩,⟨Z2846,(R (R Z7758 u64 64) u128 128),Z2846,Z2846⟩⟩,⟨⟨Z724,(R (R Z4920 u12 12) u76 76),Z724,Z724⟩,⟨(R (R Z1627 u16 16) u24 24),Z6132,(R (R Z1627 u16 16) u24 24),(R (R Z1627 u16 16) u24 24)⟩,⟨(R u109 Z2328 109),Z7122,(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3011⟩,⟨⟨(R u93 Z1077 93),(R (R Z5009 u12 12) u76 76),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1848,Z6536,Z1848,Z1848⟩,⟨(R u49 Z2527 49),(R (R Z7277 u64 64) u128 128),(R u49 Z2527 49),(R u49 Z2527 49)⟩,(R Z3180 u64 64)⟩⟩,⟨⟨⟨(R u1 Z207 1),Z3542,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨Z1355,Z5540,Z1355,Z1355⟩,⟨(R u109 Z2116 109),Z6813,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2752,(R (R Z7551 u64 64) u128 128),Z2752,Z2752⟩⟩,⟨⟨Z502,Z3823,Z502,Z502⟩,⟨(R u93 Z1493 93),(R (R Z5792 u39 39) u103 103),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨Z2243,(R (R Z7026 u64 64) u128 128),Z2243,Z2243⟩,⟨(R u113 Z2921 113),Z7797,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u80 (R (R Z825 u72 72) u76 76) 80),(R (R Z4955 u12 12) u76 76),(R u80 (R (R Z825 u72 72) u76 76) 80),(R u80 (R (R Z825 u72 72) u76 76) 80)⟩,⟨Z1751,Z6218,Z1751,Z1751⟩,⟨(R u109 Z2360 109),(R (R Z7144 u64 64) u128 128),(R u109 Z2360 109),(R u109 Z2360 109)⟩,Z3038⟩,⟨⟨(R u88 Z1134 88),(R (R Z5026 u12 12) u76 76),(R u88 Z1134 88),(R u88 Z1134 88)⟩,⟨Z1865,(R (R Z6600 u64 64) u128 128),Z1865,Z1865⟩,⟨Z2574,Z7322,Z2574,Z2574⟩,(R Z3260 u128 128)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30246 ok30246)
