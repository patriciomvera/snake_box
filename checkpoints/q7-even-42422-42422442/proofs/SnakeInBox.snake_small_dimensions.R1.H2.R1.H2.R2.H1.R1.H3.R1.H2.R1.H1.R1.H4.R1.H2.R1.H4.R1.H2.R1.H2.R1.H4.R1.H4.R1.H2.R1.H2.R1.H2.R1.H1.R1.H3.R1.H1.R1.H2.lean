import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1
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
private def s26271 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3277089) (lf 57349) (lf 57349)) (node (lf 3288653861) (lf 1736788) (lf 3288653861) (lf 3288653861)) (node (lf 15503909063) (lf 118757658394672) (lf 15503909063) (lf 15503909063)) (node (lf 6778560549) (lf 882796790993518630) (lf 6778560549) (lf 6778560549))) (node (node (lf 109960827576452) (lf 3162467) (lf 109960827576452) (lf 109960827576452)) (node (lf 105015105872015) (lf 116561118134336) (lf 105015105872015) (lf 105015105872015)) (node (lf 16040681671) (lf 135250333057104) (lf 16040681671) (lf 16040681671)) (lf 139104396091597)) (node (node (lf 26939175854093) (lf 1179664) (lf 26939175854093) (lf 26939175854093)) (node (lf 93696104730989123407855654) (lf 698136016963354636) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 52232775720983) (lf 8560027917512914272268) (lf 52232775720983) (lf 52232775720983)) (lf 13724904574675183108148)) (node (node (lf 118208171532423) (lf 98966650126366) (lf 118208171532423) (lf 118208171532423)) (node (lf 16980091061) (lf 1130537656955863062) (lf 16980091061) (lf 16980091061)) (node (lf 6241755165) (lf 1107967979624726550) (lf 6241755165) (lf 6241755165)) (lf 70927023841393))) (node (node (node (lf 2483101701) (lf 3424565) (lf 2483101701) (lf 2483101701)) (node (lf 3825606665) (lf 139654889193596) (lf 3825606665) (lf 3825606665)) (node (lf 57729796874309) (lf 1130511270958104632) (lf 57729796874309) (lf 57729796874309)) (node (lf 7047274535) (lf 972886377069330480) (lf 7047274535) (lf 7047274535))) (node (node (lf 81000833945388945089052676) (lf 3211631) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 62126769446959) (lf 9298113888429124780108) (lf 62126769446959) (lf 62126769446959)) (node (lf 53331750395921) (lf 1153049058358591592) (lf 53331750395921) (lf 53331750395921)) (lf 140203907735787)) (node (node (lf 5436219409) (lf 7527046280379342618640) (lf 5436219409) (lf 5436219409)) (node (lf 1515577) (lf 1130522263121756172) (lf 1515577) (lf 1515577)) (node (lf 9076798002144061571222) (lf 7969732108252646506510) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 13798732086116386390102)) (node (node (lf 103914386137229) (lf 112161729380396) (lf 103914386137229) (lf 103914386137229)) (node (lf 12953575583) (lf 137999715794980) (lf 12953575583) (lf 12953575583)) (node (lf 6376054815) (lf 882795691481890852) (lf 6376054815) (lf 6376054815)) (lf 141304224686305))) (node (node (node (lf 7231862348606289805445) (lf 3342661) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 59926672416805) (lf 139648446742556) (lf 59926672416805) (lf 59926672416805)) (node (lf 128106595131529) (lf 138001863278660) (lf 128106595131529) (lf 128106595131529)) (node (lf 9076870068535266164902) (lf 1044942872669454404) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 112711552835717) (lf 3309943) (lf 112711552835717) (lf 112711552835717)) (node (lf 16308920467) (lf 1130480481410842632) (lf 16308920467) (lf 16308920467)) (node (lf 16309182611) (lf 6125057697579801018376) (lf 16309182611) (lf 16309182611)) (lf 70926084202601)) (node (node (lf 14161436819) (lf 7822338300747308433424) (lf 14161436819) (lf 14161436819)) (node (lf 1548467) (lf 1044920335231418382) (lf 1548467) (lf 1548467)) (node (lf 123159866687700) (lf 1107963581578215438) (lf 123159866687700) (lf 123159866687700)) (lf 1040507)) (node (node (lf 2080612369) (lf 105565196386356) (lf 2080612369) (lf 2080612369)) (node (lf 1153027620231151800) (lf 1107975676541976612) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 6510288977) (lf 882795692287361060) (lf 6510288977) (lf 6510288977)) (lf 3350935))) (node (node (node (lf 10134610055) (lf 3424597) (lf 10134610055) (lf 10134610055)) (node (lf 1062952877763674252) (lf 8855355984270085161004) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 44535388872717) (lf 1044943975603830854) (lf 44535388872717) (lf 44535388872717)) (node (lf 9224444023324234301610) (lf 9076870070726705397868) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 96216999387275) (lf 3473791) (lf 96216999387275) (lf 96216999387275)) (node (lf 101716973625493) (lf 1130512367248523272) (lf 101716973625493) (lf 101716973625493)) (node (lf 121510599237829) (lf 8560117987306438590472) (lf 121510599237829) (lf 121510599237829)) (lf 141303419363561)) (node (node (lf 954848892909928580) (lf 94568469331996) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 4362575925) (lf 1044920335634071572) (lf 4362575925) (lf 4362575925)) (node (lf 2056415) (lf 6789140491931134230550) (lf 2056415) (lf 2056415)) (lf 9445872513899808129212)) (node (node (lf 99517413499013) (lf 131954281152576) (lf 99517413499013) (lf 99517413499013)) (node (lf 125908377247941) (lf 1130531060959739942) (lf 125908377247941) (lf 125908377247941)) (node (lf 1594336947366314084) (lf 1098968476817162276) (lf 1594336947366314084) (lf 1594336947366314084)) (lf 3260687)))) (node (node (node (node (lf 155659) (lf 3227943) (lf 155659) (lf 155659)) (node (lf 3825606695) (lf 131955757547606) (lf 3825606695) (lf 3825606695)) (node (lf 1646665) (lf 129749620228123) (lf 1646665) (lf 1646665)) (node (lf 15638241445) (lf 8560118003799113007142) (lf 15638241445) (lf 15638241445))) (node (node (lf 9597722763) (lf 3178857) (lf 9597722763) (lf 9597722763)) (node (lf 1071961176664260774) (lf 123158187999296) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 16040648847) (lf 1044953871208480856) (lf 16040648847) (lf 16040648847)) (lf 9298240007368016167116)) (node (node (lf 3288473615) (lf 6346382602065745772560) (lf 3288473615) (lf 3288473615)) (node (lf 105015777091751) (lf 1130493675819008012) (lf 105015777091751) (lf 105015777091751)) (node (lf 65426780905495) (lf 1071933684510490636) (lf 65426780905495) (lf 65426780905495)) (lf 139104664461525)) (node (node (lf 963870386419851410) (lf 116558836432926) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 1564735) (lf 1130494776941264932) (lf 1564735) (lf 1564735)) (node (lf 15101304989) (lf 9076861016248450646038) (lf 15101304989) (lf 15101304989)) (lf 70927023743041))) (node (node (node (lf 4630683653) (lf 3506491) (lf 4630683653) (lf 4630683653)) (node (lf 1400875) (lf 7527046286976412385308) (lf 1400875) (lf 1400875)) (node (lf 57729259970569) (lf 972878684984377400) (lf 57729259970569) (lf 57729259970569)) (node (lf 7986798663) (lf 1044953867785797680) (lf 7986798663) (lf 7986798663))) (node (node (lf 112709673787531) (lf 3342703) (lf 112709673787531) (lf 112709673787531)) (node (lf 7583703085) (lf 9298239989218691383372) (lf 7583703085) (lf 7583703085)) (node (lf 12396644407632368042000) (lf 1108015261108060268) (lf 12396644407632368042000) (lf 12396644407632368042000)) (lf 16175194343)) (node (node (lf 79724123619464) (lf 9297933711458680799248) (lf 79724123619464) (lf 79724123619464)) (node (lf 4362543157) (lf 1130533258238197772) (lf 4362543157) (lf 4362543157)) (node (lf 1777753) (lf 9076536752677232869390) (lf 1777753) (lf 1777753)) (lf 113039213249465437307715638)) (node (node (lf 990895282651873428) (lf 1409068) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 17114325175) (lf 1130522264732368932) (lf 17114325175) (lf 17114325175)) (node (lf 17114603743) (lf 1044925280483147812) (lf 17114603743) (lf 17114603743)) (lf 1157564759124345056))) (node (node (node (lf 2617319431) (lf 3260743) (lf 2617319431) (lf 2617319431)) (node (lf 90673421184014633310388236) (lf 8265042151815214858270) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 1044945627757707400) (lf 1130531062973005892) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 132506789388489) (lf 9076861041537218084932) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 7527046280383705464964) (lf 3219847) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 31339638464533) (lf 698140414741495816) (lf 31339638464533) (lf 31339638464533)) (node (lf 46734814781461) (lf 7969732104954111623176) (lf 46734814781461) (lf 46734814781461)) (lf 62129722695761)) (node (node (lf 46732801187861) (lf 9298077826646756917264) (lf 46732801187861) (lf 46732801187861)) (node (lf 1564851) (lf 1130537656418992142) (lf 1564851) (lf 1564851)) (node (lf 778333) (lf 6125057704176870785044) (lf 778333) (lf 778333)) (lf 2056427)) (node (node (lf 6509813777) (lf 139650057355316) (lf 6509813777) (lf 6509813777)) (node (lf 1613893) (lf 91269867372582) (lf 1613893) (lf 1613893)) (node (lf 1153045214564942040) (lf 9076680879959936892964) (lf 1153045214564942040) (lf 1153045214564942040)) (lf 3178761))) (node (node (node (lf 13355901063) (lf 3178841) (lf 13355901063) (lf 13355901063)) (node (lf 61026184060967) (lf 7822320302841473335342) (lf 61026184060967) (lf 61026184060967)) (node (lf 100344827939109294114947084) (lf 1130537660177088582) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 68727060930605)) (node (node (lf 9731956871) (lf 86871082516496) (lf 9731956871) (lf 9731956871)) (node (lf 134702322458773) (lf 1130522262853320712) (lf 134702322458773) (lf 134702322458773)) (node (lf 119311307415701) (lf 8560172030501967134728) (lf 119311307415701) (lf 119311307415701)) (lf 140753663541484)) (node (node (lf 954862087519248516) (lf 105563585773596) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 4094074925) (lf 1107970730417373204) (lf 4094074925) (lf 4094074925)) (node (lf 1728667) (lf 7969732112650693017622) (lf 1728667) (lf 1728667)) (lf 115457138711704186634747998)) (node (node (lf 125356406571173) (lf 116561655005256) (lf 125356406571173) (lf 125356406571173)) (node (lf 1026932878649892996) (lf 1098969578946330662) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 1925351) (lf 8707836070477622345764) (lf 1925351) (lf 1925351)) (lf 3277077)))) (node (node (node (node (lf 1204357) (lf 3375405) (lf 1204357) (lf 1204357)) (node (lf 7046897703) (lf 131956428636256) (lf 7046897703) (lf 7046897703)) (node (lf 40136939708425) (lf 138004682096688) (lf 40136939708425) (lf 40136939708425)) (node (lf 16443547845) (lf 1153012772662542374) (lf 16443547845) (lf 16443547845))) (node (node (lf 13624270987) (lf 3309929) (lf 13624270987) (lf 13624270987)) (node (lf 3288719405) (lf 9372081002112122585152) (lf 3288719405) (lf 3288719405)) (node (lf 130855441318030) (lf 1130537661385048152) (lf 130855441318030) (lf 130855441318030)) (lf 9298226494919463764140)) (node (node (lf 26939175837705) (lf 6420178585559972954128) (lf 26939175837705) (lf 26939175837705)) (node (lf 100617327796375) (lf 137998104920076) (lf 100617327796375) (lf 100617327796375)) (node (lf 122610110881991) (lf 6051198666989325418510) (lf 122610110881991) (lf 122610110881991)) (lf 1135041812513980628)) (node (node (lf 253979) (lf 1294366) (lf 253979) (lf 253979)) (node (lf 4228309039) (lf 137999715532836) (lf 4228309039) (lf 4228309039)) (node (lf 16980353229) (lf 6789149506826970382372) (lf 16980353229) (lf 16980353229)) (lf 70926889394241))) (node (node (node (lf 11074084997) (lf 3408193) (lf 11074084997) (lf 11074084997)) (node (lf 15772000427) (lf 105563585773596) (lf 15772000427) (lf 15772000427)) (node (lf 119310502125765) (lf 1062950677531951160) (lf 119310502125765) (lf 119310502125765)) (node (lf 15638257863) (lf 1108015258624950320) (lf 15638257863) (lf 15638257863))) (node (node (lf 86321394720901) (lf 3482023) (lf 86321394720901) (lf 86321394720901)) (node (lf 7583834161) (lf 138552693194836) (lf 7583834161) (lf 7583834161)) (node (lf 101553901350691461164236816) (lf 1153059509691744372) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (lf 17114718439)) (node (node (lf 9731932296) (lf 7527091316375616405520) (lf 9731932296) (lf 9731932296)) (node (lf 12416630964) (lf 1153006726154289164) (lf 12416630964) (lf 12416630964)) (node (lf 12691792317210438565960) (lf 78070694674446) (lf 12691792317210438565960) (lf 12691792317210438565960)) (lf 140204310323383)) (node (node (lf 2080563215) (lf 109962840309806) (lf 2080563215) (lf 2080563215)) (node (lf 1581121) (lf 1130531060825522212) (lf 1581121) (lf 1581121)) (node (lf 14967038111) (lf 1107975676205858852) (lf 14967038111) (lf 14967038111)) (lf 1157563658807279808))) (node (node (node (lf 4764852231) (lf 3457357) (lf 4764852231) (lf 4764852231)) (node (lf 130303739125925) (lf 138549069316126) (lf 130303739125925) (lf 130303739125925)) (node (lf 1663051) (lf 1130534361507938372) (lf 1663051) (lf 1663051)) (node (lf 128108541542600) (lf 8707908146763358076998) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 1171471) (lf 3441021) (lf 1171471) (lf 1171471)) (node (lf 93091568025198314593337364) (lf 1130494775062216712) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 64327135043605) (lf 747672310303211528) (lf 64327135043605) (lf 64327135043605)) (lf 70926084153393)) (node (node (lf 99516339626131) (lf 117657408552976) (lf 99516339626131) (lf 99516339626131)) (node (lf 1466539) (lf 1130494775867523092) (lf 1466539) (lf 1466539)) (node (lf 104576584825608356753915930) (lf 738671708118220820) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 114852675792889672658288700)) (node (node (lf 6510092317) (lf 131953610063926) (lf 6510092317) (lf 6510092317)) (node (lf 11953940561512800755716) (lf 882796796832153638) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 140752589668568) (lf 8560181053094384680996) (lf 140752589668568) (lf 140752589668568)) (lf 3178765))) (node (node (node (lf 9740205138888510980100) (lf 3342681) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 91277957943850287122169894) (lf 7527172400960118521908) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 130305886822541) (lf 138003205521488) (lf 130305886822541) (lf 130305886822541)) (lf 110016824881924623227781164)) (node (node (lf 10671480971) (lf 100065222246416) (lf 10671480971) (lf 10671480971)) (node (lf 9002839869819446395028) (lf 1130533257969762312) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 134704470204565) (lf 972852292208951304) (lf 134704470204565) (lf 134704470204565)) (lf 16577896691)) (node (node (lf 10256777031044682629126) (lf 117658213859356) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 8389107757) (lf 85222217875478) (lf 8389107757) (lf 8389107757)) (node (lf 6510321749) (lf 9076536757075279380502) (lf 6510321749) (lf 6510321749)) (lf 115457101795695841518534718)) (node (node (lf 3691372583) (lf 116561923440716) (lf 3691372583) (lf 3691372583)) (node (lf 1468229559387750471) (lf 101165472088112) (lf 1468229559387750471) (lf 1468229559387750471)) (node (lf 1876069) (lf 9445705833427346587684) (lf 1876069) (lf 1876069)) (lf 3326231)))) (node (node (node (node (lf 80273610948740) (lf 3359023) (lf 80273610948740) (lf 80273610948740)) (node (lf 7046832165) (lf 138554572243056) (lf 7046832165) (lf 7046832165)) (node (lf 57730333745223) (lf 138005219033136) (lf 57730333745223) (lf 57730333745223)) (node (lf 1892455) (lf 972878680487821360) (lf 1892455) (lf 1892455))) (node (node (lf 24740957921293) (lf 3244397) (lf 24740957921293) (lf 24740957921293)) (node (lf 4362477615) (lf 7896161336625625464904) (lf 4362477615) (lf 4362477615)) (node (lf 53331750395977) (lf 1071984265065775208) (lf 53331750395977) (lf 53331750395977)) (lf 69826572574767)) (node (node (lf 44533509398541) (lf 86871082516496) (lf 44533509398541) (lf 44533509398541)) (node (lf 7010591510958326464662) (lf 1130512367516958732) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 135804250415255) (lf 6789140487533087719438) (lf 135804250415255) (lf 135804250415255)) (lf 1135041811574325428)) (node (node (lf 1269899) (lf 98967589650476) (lf 1269899) (lf 1269899)) (node (lf 8523341871) (lf 1130511269615927332) (lf 8523341871) (lf 8523341871)) (node (lf 6510338135) (lf 7969741127546529169444) (lf 6510338135) (lf 6510338135)) (lf 141304359002305))) (node (node (node (lf 13221601413) (lf 3195205) (lf 13221601413) (lf 13221601413)) (node (lf 1053937981860438154) (lf 7896161312436369653788) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 119310502125705) (lf 1153022670079524920) (lf 119310502125705) (lf 119310502125705)) (node (lf 16040911015) (lf 9076861034940148318264) (lf 16040911015) (lf 16040911015))) (node (node (lf 112710479126669) (lf 3211639) (lf 112710479126669) (lf 112710479126669)) (node (lf 12282405043) (lf 138554572243056) (lf 12282405043) (lf 12282405043)) (node (lf 16309199059) (lf 6124958618387998687240) (lf 16309199059) (lf 16309199059)) (lf 1974385)) (node (node (lf 12013707411) (lf 9371810759746200797200) (lf 12013707411) (lf 12013707411)) (node (lf 499755) (lf 137998239137806) (lf 499755) (lf 499755)) (node (lf 123709622509781) (lf 8560181040999756775438) (lf 123709622509781) (lf 123709622509781)) (lf 1144050111280234678)) (node (node (lf 999886538786652302) (lf 123156980039726) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 141300197744825) (lf 1130534359360454692) (lf 141300197744825) (lf 141300197744825)) (node (lf 1843297) (lf 828752496758816804) (lf 1843297) (lf 1843297)) (lf 3219847))) (node (node (node (lf 9597689991) (lf 3244369) (lf 9597689991) (lf 9597689991)) (node (lf 130304812884109) (lf 98967589650476) (lf 130304812884109) (lf 130304812884109)) (node (lf 1663115) (lf 1153029267149291588) (lf 1663115) (lf 1663115)) (node (lf 7449976939) (lf 9076897081329353392216) (lf 7449976939) (lf 7449976939))) (node (node (lf 9961448974183116652550) (lf 3359103) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 134702322573477) (lf 1130504670667014152) (lf 134702322573477) (lf 134702322573477)) (node (lf 119311307530437) (lf 74772159791112) (lf 119311307530437) (lf 119311307530437)) (lf 111225344864161882050265136)) (node (node (lf 117108525670533) (lf 9298239956233342550032) (lf 117108525670533) (lf 117108525670533)) (node (lf 2056363) (lf 1130504671472320532) (lf 2056363) (lf 2056363)) (node (lf 2056413) (lf 81369229557780) (lf 2056413) (lf 2056413)) (lf 141304224719037)) (node (node (lf 1297089473536032784) (lf 109964048269376) (lf 1297089473536032784) (lf 1297089473536032784)) (node (lf 125907840344261) (lf 137999850012710) (lf 125907840344261) (lf 125907840344261)) (node (lf 942181) (lf 972867685371740196) (lf 942181) (lf 942181)) (lf 3326221))) (node (node (node (lf 900799099506311300) (lf 3375457) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 91277957943849737030778894) (lf 112162400469046) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 1062962225558880396) (lf 138004547862608) (lf 1062962225558880396) (lf 1062962225558880396)) (lf 130307900154029)) (node (node (lf 11745353871) (lf 116557896908816) (lf 11745353871) (lf 11745353871)) (node (lf 31339772698647) (lf 1107970729612066824) (lf 31339772698647) (lf 31339772698647)) (node (lf 9002984002601856041108) (lf 9076861008551869251592) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 9224480056519836713138)) (node (node (lf 100615985488019) (lf 138548935098396) (lf 100615985488019) (lf 100615985488019)) (node (lf 12953559197) (lf 85222218137622) (lf 12953559197) (lf 12953559197)) (node (lf 6241820749) (lf 7969885235038023893014) (lf 6241820749) (lf 6241820749)) (lf 9445881521099733975230)) (node (node (lf 126456052433063) (lf 138552156323916) (lf 126456052433063) (lf 126456052433063)) (node (lf 1468229559387742214) (lf 108862053597232) (lf 1468229559387742214) (lf 1468229559387742214)) (node (lf 7852630117) (lf 9076843009546522525732) (lf 7852630117) (lf 7852630117)) (lf 3522845))))) (node (node (node (node (node (lf 90117) (lf 3326245) (lf 90117) (lf 90117)) (node (lf 3825524773) (lf 138552693194836) (lf 3825524773) (lf 3825524773)) (node (lf 14430036103) (lf 138003205521456) (lf 14430036103) (lf 14430036103)) (node (lf 15906709733) (lf 91264834207782) (lf 15906709733) (lf 15906709733))) (node (node (lf 1006739467) (lf 3195235) (lf 1006739467) (lf 1006739467)) (node (lf 131404458746023) (lf 117660629778496) (lf 131404458746023) (lf 131404458746023)) (node (lf 13624729743) (lf 138005219033168) (lf 13624729743) (lf 13624729743)) (lf 139104396091565)) (node (node (lf 44531361898509) (lf 138548129792016) (lf 44531361898509) (lf 44531361898509)) (node (lf 93696104730989123407855638) (lf 1130481581190922252) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 65426915254343) (lf 76971183046668) (lf 65426915254343) (lf 65426915254343)) (lf 139104664576213)) (node (node (lf 118209782210711) (lf 105563719991326) (lf 118209782210711) (lf 118209782210711)) (node (lf 12684992669) (lf 1107970730551590934) (lf 12684992669) (lf 12684992669)) (node (lf 15101305045) (lf 8560262110191096102934) (lf 15101305045) (lf 15101305045)) (lf 70927023841377))) (node (node (node (lf 4630585349) (lf 3424567) (lf 4630585349) (lf 4630585349)) (node (lf 7046897713) (lf 7084261378811794538524) (lf 7046897713) (lf 7046897713)) (node (lf 44535120437257) (lf 1130512370469748792) (lf 44535120437257) (lf 44535120437257)) (node (lf 7986864231) (lf 118753162035248) (lf 7986864231) (lf 7986864231))) (node (node (lf 81000834017446539126980612) (lf 3244399) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 62125695688721) (lf 9371900864724097204300) (lf 62125695688721) (lf 62125695688721)) (node (lf 62127843418129) (lf 1153059508886437992) (lf 62127843418129) (lf 62127843418129)) (lf 16175194347)) (node (node (lf 82209907429028706310520840) (lf 7822194185559232315408) (lf 82209907429028706310520840) (lf 82209907429028706310520840)) (node (lf 35737953558581) (lf 1044920335097200652) (lf 35737953558581) (lf 35737953558581)) (node (lf 9076770979996205891734) (lf 8560027918612425900046) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 13798732086116386258998)) (node (node (lf 121506572181645) (lf 116559775957036) (lf 121506572181645) (lf 121506572181645)) (node (lf 17114341567) (lf 972867685371379739) (lf 17114341567) (lf 17114341567)) (node (lf 8523603999) (lf 891802890870849572) (lf 8523603999) (lf 8523603999)) (lf 141304224686273))) (node (node (node (lf 1105927) (lf 3162439) (lf 1105927) (lf 1105927)) (node (lf 59926672416781) (lf 9372080982320913285148) (lf 59926672416781) (lf 59926672416781)) (node (lf 128107668906121) (lf 972885282054144068) (lf 128107668906121) (lf 128107668906121)) (node (lf 1908841) (lf 1062957271447371844) (lf 1908841) (lf 1908841))) (node (node (lf 112711552966797) (lf 3342711) (lf 112711552966797) (lf 112711552966797)) (node (lf 1482805) (lf 698136016694919176) (lf 1482805) (lf 1482805)) (node (lf 1089988771796639890) (lf 738665108900970504) (lf 1089988771796639890) (lf 1089988771796639890)) (lf 62129856913489)) (node (node (lf 7748434236364146507923) (lf 7896125277042280857616) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1548459) (lf 1130531059349127182) (lf 1548459) (lf 1548459)) (node (lf 119311374647496) (lf 8560262105793049591822) (lf 119311374647496) (lf 119311374647496)) (lf 2072827)) (node (node (lf 4362330141) (lf 112162266251316) (lf 4362330141) (lf 4362330141)) (node (lf 140750441922748) (lf 1130538757407031332) (lf 140750441922748) (lf 140750441922748)) (node (lf 8657838169) (lf 7969876235535350530084) (lf 8657838169) (lf 8657838169)) (lf 3449251))) (node (node (node (lf 11208351879) (lf 3359063) (lf 11208351879) (lf 11208351879)) (node (lf 1062952877763625100) (lf 112161729380396) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 59928820162573) (lf 1130531063107223622) (lf 59928820162573) (lf 59928820162573)) (node (lf 1941613) (lf 9076897092324469669996) (lf 1941613) (lf 1941613))) (node (node (lf 9731956875) (lf 3506559) (lf 9731956875) (lf 9731956875)) (node (lf 134702591025317) (lf 85221278613512) (lf 134702591025317) (lf 134702591025317)) (node (lf 134705007239381) (lf 7305793433487435923464) (lf 134705007239381) (lf 134705007239381)) (lf 141303419347177)) (node (node (lf 954862087519248530) (lf 95667980976156) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 4362575917) (lf 1130531059751780372) (lf 4362575917) (lf 4362575917)) (node (lf 1826971) (lf 7231862349700968775702) (lf 1826971) (lf 1826971)) (lf 9335178535360133824700)) (node (node (lf 125906229502117) (lf 1572928) (lf 125906229502117) (lf 125906229502117)) (node (lf 117111747289221) (lf 1062940781927301158) (lf 117111747289221) (lf 117111747289221)) (node (lf 1892581) (lf 1107975676206120996) (lf 1892581) (lf 1892581)) (lf 3326223)))) (node (node (node (node (lf 1161938600137375748) (lf 3260711) (lf 1161938600137375748) (lf 1161938600137375748)) (node (lf 3288653833) (lf 1753174) (lf 3288653833) (lf 3288653833)) (node (lf 44535120453701) (lf 129752774836272) (lf 44535120453701) (lf 44535120453701)) (node (lf 16443613413) (lf 8560172046994641551398) (lf 16443613413) (lf 16443613413))) (node (node (lf 11476770955) (lf 3211625) (lf 11476770955) (lf 11476770955)) (node (lf 1071952929991475342) (lf 131954281152576) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 16040845455) (lf 1130531064315183192) (lf 16040845455) (lf 16040845455)) (lf 9298240007368016167084)) (node (node (lf 5435957263) (lf 7084252365015470014480) (lf 5435957263) (lf 5435957263)) (node (lf 101717107859607) (lf 747682759690207244) (lf 101717107859607) (lf 101717107859607)) (node (lf 103367511432038939215151126) (lf 8707691942095406694412) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 139104664461493)) (node (node (lf 963870385950048390) (lf 117658348077086) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 4362592311) (lf 90163174998043) (lf 4362592311) (lf 4362592311)) (node (lf 14832804045) (lf 9076870023447705403414) (lf 14832804045) (lf 14832804045)) (lf 70927023611969))) (node (node (node (lf 4630814725) (lf 3522875) (lf 4630814725) (lf 4630814725)) (node (lf 3154485291) (lf 7895981168451274506268) (lf 3154485291) (lf 3154485291)) (node (lf 57730333810761) (lf 1130522266074546232) (lf 57730333810761) (lf 57730333810761)) (node (lf 6912794663) (lf 1062968266563715120) (lf 6912794663) (lf 6912794663))) (node (node (lf 95118293049483) (lf 3375473) (lf 95118293049483) (lf 95118293049483)) (node (lf 62126769446957) (lf 8265105231896812109908) (lf 62126769446957) (lf 62126769446957)) (node (lf 12396716465226405969936) (lf 1130538762238869612) (lf 12396716465226405969936) (lf 12396716465226405969936)) (lf 17114734831)) (node (node (lf 79724123619464) (lf 7084333429808762830864) (lf 79724123619464) (lf 79724123619464)) (node (lf 1405158271937331252) (lf 1071941932861472780) (lf 1405158271937331252) (lf 1405158271937331252)) (node (lf 53332287348821) (lf 747675606690611214) (lf 53332287348821) (lf 53332287348821)) (lf 140204310421719)) (node (node (lf 990895282651873420) (lf 138550008840236) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 12819226783) (lf 1044925280483049499) (lf 12819226783) (lf 12819226783)) (node (lf 15101321375) (lf 1062939679261065252) (lf 15101321375) (lf 15101321375)) (lf 1157564759124345024))) (node (node (node (lf 4764803079) (lf 3293511) (lf 4764803079) (lf 4764803079)) (node (lf 90673421238059478307651596) (lf 8265060166213724373022) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 8560262138234951729288) (lf 1062957274601717828) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 1080992019110461640) (lf 1044943972181082182) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 7527046286980976582794) (lf 3375485) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 64325255864357) (lf 738675560167014408) (lf 64325255864357) (lf 64325255864357)) (node (lf 64327403610181) (lf 8560027915313891016712) (lf 64327403610181) (lf 64327403610181)) (lf 62129722695729)) (node (node (lf 10182981046450943836164) (lf 9371864802941729341456) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 1564843) (lf 738675560972320788) (lf 1564843) (lf 1564843)) (node (lf 761931) (lf 738671705970737172) (lf 761931) (lf 761931)) (lf 2072701)) (node (node (lf 6510092319) (lf 105565330604086) (lf 6510092319) (lf 6510092319)) (node (lf 46734412161093) (lf 137999849750566) (lf 46734412161093) (lf 46734412161093)) (node (lf 123709958095064) (lf 9445615761434799013924) (lf 123709958095064) (lf 123709958095064)) (lf 3211529))) (node (node (node (lf 13356032135) (lf 3211609) (lf 13356032135) (lf 13356032135)) (node (lf 61026184060943) (lf 7822338317239982850094) (lf 61026184060943) (lf 61026184060943)) (node (lf 100344827939109294114897932) (lf 1130538759688732742) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (lf 62129722466349)) (node (node (lf 96217938927759) (lf 94567664025616) (lf 96217938927759) (lf 96217938927759)) (node (lf 6936804533563976614036) (lf 1044920334828765192) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 134704738771093) (lf 891787498379329544) (lf 134704738771093) (lf 134704738771093)) (lf 140753663541480)) (node (node (lf 1237015) (lf 109961632350236) (lf 1237015) (lf 1237015)) (node (lf 4094074909) (lf 1153059503249293332) (lf 4094074909) (lf 4094074909)) (node (lf 2056395) (lf 8560027923010472411158) (lf 2056395) (lf 2056395)) (lf 115457138711704186634747966)) (node (node (lf 125355869642884) (lf 117661166649416) (lf 125355869642884) (lf 125355869642884)) (node (lf 1026937276696404100) (lf 1130537658029604902) (lf 1026937276696404100) (lf 1026937276696404100)) (node (lf 1990887) (lf 8781623046772594769956) (lf 1990887) (lf 1990887)) (lf 3326229)))) (node (node (node (node (lf 1138823) (lf 3391789) (lf 1138823) (lf 1138823)) (node (lf 7046750217) (lf 1835104) (lf 7046750217) (lf 7046750217)) (node (lf 48933703852103) (lf 134150821412912) (lf 48933703852103) (lf 48933703852103)) (node (lf 16443547813) (lf 8560262118987189125158) (lf 16443547813) (lf 16443547813))) (node (node (lf 7453250302387237781643) (lf 3342697) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 35737416622125) (lf 7822338331533634011208) (lf 35737416622125) (lf 35737416622125)) (node (lf 130856783528078) (lf 1153059507812696152) (lf 130856783528078) (lf 130856783528078)) (lf 9298240007367613317292)) (node (node (lf 44531361882121) (lf 6715326490739862650896) (lf 44531361882121) (lf 44531361882121)) (node (lf 135801968418983) (lf 828747552983023628) (lf 135801968418983) (lf 135801968418983)) (node (lf 122610110881943) (lf 6051207674188580175886) (lf 122610110881943) (lf 122610110881943)) (lf 1135041812513980596)) (node (node (lf 1286299) (lf 138549069316126) (lf 1286299) (lf 1286299)) (node (lf 4228309023) (lf 828752501791981604) (lf 4228309023) (lf 4228309023)) (node (lf 14832738461) (lf 7231871364596804927524) (lf 14832738461) (lf 14832738461)) (lf 70926084087873))) (node (node (node (lf 13221568645) (lf 3522881) (lf 13221568645) (lf 13221568645)) (node (lf 11745452171) (lf 9298023790048298139676) (lf 11745452171) (lf 11745452171)) (node (lf 128106595147973) (lf 1130533261190987832) (lf 128106595147973) (lf 128106595147973)) (node (lf 15638257831) (lf 1071957873766563896) (lf 15638257831) (lf 15638257831))) (node (node (lf 95117487743109) (lf 3195253) (lf 95117487743109) (lf 95117487743109)) (node (lf 62126769446929) (lf 139652339056726) (lf 62126769446929) (lf 62126769446929)) (node (lf 1728595) (lf 1153059509825962102) (lf 1728595) (lf 1728595)) (lf 16040911023)) (node (node (lf 1204243) (lf 7822239221555506102288) (lf 1204243) (lf 1204243)) (node (lf 12886417590) (lf 738675560569667598) (lf 12886417590) (lf 12886417590)) (node (lf 1549287205854937160) (lf 1044913185855242254) (lf 1549287205854937160) (lf 1549287205854937160)) (lf 140204310192311)) (node (node (lf 4228112399) (lf 112161863598126) (lf 4228112399) (lf 4228112399)) (node (lf 4362543153) (lf 1062939682415673380) (lf 4362543153) (lf 4362543153)) (node (lf 2089183) (lf 1153011673150652452) (lf 2089183) (lf 2089183)) (lf 3162371))) (node (node (node (lf 2617434119) (lf 3490125) (lf 2617434119) (lf 2617434119)) (node (lf 130303739125901) (lf 139648580960286) (lf 130303739125901) (lf 130303739125901)) (node (lf 1679563) (lf 1130537660042870852) (lf 1679563) (lf 1679563)) (node (lf 131957033582792) (lf 9076861042636729712710) (lf 131957033582792) (lf 131957033582792))) (node (node (lf 25840603766799) (lf 3473789) (lf 25840603766799) (lf 25840603766799)) (node (lf 101716973740197) (lf 85221278351368) (lf 101716973740197) (lf 101716973740197)) (node (lf 102762974726248130400632900) (lf 7969741112153366380552) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 62129454063665)) (node (node (lf 117108525670547) (lf 9371909838938003128336) (lf 117108525670547) (lf 117108525670547)) (node (lf 1466523) (lf 85222083657748) (lf 1466523) (lf 1466523)) (node (lf 1827037) (lf 7969732111551181389844) (lf 1827037) (lf 1827037)) (lf 114852675792889672121417788)) (node (node (lf 6510092305) (lf 1490998) (lf 6510092305) (lf 6510092305)) (node (lf 11953940565910847266820) (lf 1130511269750145062) (lf 11953940565910847266820) (lf 11953940565910847266820)) (node (lf 140752589652184) (lf 8707755005684329529380) (lf 140752589652184) (lf 140752589652184)) (lf 3195149))) (node (node (node (lf 110510650499207) (lf 3359067) (lf 110510650499207) (lf 110510650499207)) (node (lf 91277957880799342247591950) (lf 8855355988668131672116) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 130306960629901) (lf 127553751547984) (lf 130306960629901) (lf 130306960629901)) (lf 139104396091627)) (node (node (lf 11745222795) (lf 105562780467216) (lf 11745222795) (lf 11745222795)) (node (lf 9002857884217955877012) (lf 1071941932593037320) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 9003002018649834406084) (lf 1044909887320621064) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 16443662547)) (node (node (lf 10256777044238822162438) (lf 123155772080156) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 8389107741) (lf 137998776008726) (lf 8389107741) (lf 8389107741)) (node (lf 6510321741) (lf 972859988790083606) (lf 6510321741) (lf 6510321741)) (lf 141304358953199)) (node (node (lf 10847144912193109417990) (lf 117661435084876) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 1468220762355195910) (lf 138001057775664) (lf 1468220762355195910) (lf 1468220762355195910)) (node (lf 7315726437) (lf 8707908128071660404772) (lf 7315726437) (lf 7315726437)) (lf 3375389)))) (node (node (node (node (lf 1089541) (lf 3457327) (lf 1089541) (lf 1089541)) (node (lf 3825508361) (lf 139654083887216) (lf 3825508361) (lf 3825508361)) (node (lf 48933166964745) (lf 140747891277872) (lf 48933166964745) (lf 48933166964745)) (node (lf 7449944167) (lf 1044936275599491120) (lf 7449944167) (lf 7449944167))) (node (node (lf 42333143965709) (lf 3309933) (lf 42333143965709) (lf 42333143965709)) (node (lf 3288719377) (lf 8265096220299510841420) (lf 3288719377) (lf 3288719377)) (node (lf 62127843418185) (lf 1130534363923857512) (lf 62127843418185) (lf 62127843418185)) (lf 110621361578709332567834670)) (node (node (lf 3288473609) (lf 6420241635954756255760) (lf 3288473609) (lf 3288473609)) (node (lf 9076653869361651925158) (lf 85221547048972) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 135804116066455) (lf 7231862345302922264590) (lf 135804116066455) (lf 135804116066455)) (lf 2023543)) (node (node (lf 1286173) (lf 100067101294636) (lf 1286173) (lf 1286173)) (node (lf 8523341855) (lf 891802896575283236) (lf 8523341855) (lf 8523341855)) (node (lf 8523620447) (lf 8560036937906308562980) (lf 8523620447) (lf 8523620447)) (lf 141304358904033))) (node (node (node (lf 11074183301) (lf 3227973) (lf 11074183301) (lf 11074183301)) (node (lf 1417261) (lf 131951865233436) (lf 1417261) (lf 1417261)) (node (lf 128106595147913) (lf 1153059505665212472) (lf 128106595147913) (lf 128106595147913)) (node (lf 16577781959) (lf 891820483728162884) (lf 16577781959) (lf 16577781959))) (node (node (lf 112711552868493) (lf 3228023) (lf 112711552868493) (lf 112711552868493)) (node (lf 12148170899) (lf 139654083887216) (lf 12148170899) (lf 12148170899)) (node (lf 14295916691) (lf 639585917098639368) (lf 14295916691) (lf 14295916691)) (lf 62129856946281)) (node (node (lf 14161191059) (lf 7527172381168909221904) (lf 14161191059) (lf 14161191059)) (node (lf 516139) (lf 828747553117241358) (lf 516139) (lf 516139)) (node (lf 119311441764553) (lf 972855590743834638) (lf 119311441764553) (lf 119311441764553)) (lf 1112522164304265398)) (node (node (lf 999903581552459926) (lf 131953073193006) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 141300197728441) (lf 1130537657895387172) (lf 141300197728441) (lf 141300197728441)) (node (lf 6510338129) (lf 7969822192339821985828) (lf 6510338129) (lf 6510338129)) (lf 3227907))) (node (node (node (lf 10134560903) (lf 3260753) (lf 10134560903) (lf 10134560903)) (node (lf 846771849111306380) (lf 7527172396562072010796) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 1679437) (lf 1153059506470518852) (lf 1679437) (lf 1679437)) (node (lf 16040960235) (lf 9445831962804215513176) (lf 16040960235) (lf 16040960235))) (node (node (lf 9961448981879765196810) (lf 3383707) (lf 9961448981879765196810) (lf 9961448981879765196810)) (node (lf 103916265447589) (lf 882790748243132424) (lf 103916265447589) (lf 103916265447589)) (node (lf 134704738771155) (lf 972852292208689160) (lf 134704738771155) (lf 134704738771155)) (lf 111225898279995991998988336)) (node (node (lf 117110136348821) (lf 138548129792016) (lf 117110136348821) (lf 117110136348821)) (node (lf 2056347) (lf 882790749048438804) (lf 2056347) (lf 2056347)) (node (lf 1810587) (lf 9076861015148939018260) (lf 1810587) (lf 1810587)) (lf 141304224653501)) (node (node (lf 1351717) (lf 112163071557696) (lf 1351717) (lf 1351717)) (node (lf 112713432342661) (lf 972868789379727398) (lf 112713432342661) (lf 112713432342661)) (node (lf 876647) (lf 1044925280483409956) (lf 876647) (lf 876647)) (lf 3162383))) (node (node (node (lf 900799099506311300) (lf 3408225) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 96218744414351) (lf 138550679928886) (lf 96218744414351) (lf 96218744414351)) (node (lf 1062970472097464460) (lf 130852286480464) (lf 1062970472097464460) (lf 1062970472097464460)) (lf 139104396091621)) (node (node (lf 6420178585566483398790) (lf 117657408552976) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 65424767508519) (lf 1130538755527983112) (lf 65424767508519) (lf 65424767508519)) (node (lf 9003002017000365523092) (lf 7231862344203410636812) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 2007157)) (node (node (lf 118208171532435) (lf 139648446742556) (lf 118208171532435) (lf 118208171532435)) (node (lf 16980123837) (lf 137998776270870) (lf 16980123837) (lf 16980123837)) (node (lf 8389369941) (lf 8560181045397803286550) (lf 8389369941) (lf 8389369941)) (lf 9445881521099197104318)) (node (node (lf 126455515504774) (lf 139651667968076) (lf 126455515504774) (lf 126455515504774)) (node (lf 14430052551) (lf 138001997414448) (lf 14430052551) (lf 14430052551)) (node (lf 7315693637) (lf 9445777891021384646692) (lf 7315693637) (lf 7315693637)) (lf 3359007))))) (node (node (node (node (node (lf 155653) (lf 3162407) (lf 155653) (lf 155653)) (node (lf 2617548809) (lf 139652204838996) (lf 2617548809) (lf 2617548809)) (node (lf 15503777927) (lf 127553751547952) (lf 15503777927) (lf 15503777927)) (node (lf 16443580645) (lf 972868784883105830) (lf 16443580645) (lf 16443580645))) (node (node (lf 2885804043) (lf 3309923) (lf 2885804043) (lf 2885804043)) (node (lf 131403384938639) (lf 9371909865326282195008) (lf 131403384938639) (lf 131403384938639)) (node (lf 16040681615) (lf 140747891277904) (lf 16040681615) (lf 16040681615)) (lf 132507057627309)) (node (node (lf 1140973577) (lf 139647641436176) (lf 1140973577) (lf 1140973577)) (node (lf 101717107957927) (lf 698140415009931276) (lf 101717107957927) (lf 101717107957927)) (node (lf 48934106488855) (lf 972854491231944716) (lf 48934106488855) (lf 48934106488855)) (lf 139104664576181)) (node (node (lf 819742003734659206) (lf 109961766567966) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 16980091053) (lf 1153059503383511062) (lf 16980091053) (lf 16980091053)) (node (lf 15101305037) (lf 8707836062781040951318) (lf 15101305037) (lf 15101305037)) (lf 70927023841345))) (node (node (node (lf 1409392645) (lf 3277113) (lf 1409392645) (lf 1409392645)) (node (lf 7046832137) (lf 8855148809891132719132) (lf 7046832137) (lf 7046832137)) (node (lf 57730333745221) (lf 101165472284728) (lf 57730333745221) (lf 57730333745221)) (node (lf 7449927751) (lf 129749620490288) (lf 7449927751) (lf 7449927751))) (node (node (lf 86321394720907) (lf 3285391) (lf 86321394720907) (lf 86321394720907)) (node (lf 4362477613) (lf 123158993305676) (lf 4362477613) (lf 4362477613)) (node (lf 62128917192777) (lf 1130534364192292972) (lf 62128917192777) (lf 62128917192777)) (lf 132507192090799)) (node (node (lf 79724190736521) (lf 7895981161854204739600) (lf 79724190736521) (lf 79724190736521)) (node (lf 3825655861) (lf 1130531059214909452) (lf 3825655861) (lf 3825655861)) (node (lf 9076798002144061472918) (lf 8707601871202370748430) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 13798700558169410289718)) (node (node (lf 846763051944411276) (lf 117659287601196) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 12819292335) (lf 972867689868099620) (lf 12819292335) (lf 12819292335)) (node (lf 15101321431) (lf 90165322580004) (lf 15101321431) (lf 15101321431)) (lf 141304224555201))) (node (node (node (lf 1006706695) (lf 3211591) (lf 1006706695) (lf 1006706695)) (node (lf 59926403915789) (lf 8855301933377975222302) (lf 59926403915789) (lf 59926403915789)) (node (lf 1044953874296258756) (lf 1130522266879852612) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 13282160193960349040712) (lf 8560262135479863541828) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 6346382602072256233604) (lf 3449251) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 31339638579237) (lf 1130481580922486792) (lf 31339638579237) (lf 31339638579237)) (node (lf 1744981) (lf 6789140484234552836104) (lf 1744981) (lf 1744981)) (lf 62129856913457)) (node (node (lf 1220629) (lf 8855355968876922372112) (lf 1220629) (lf 1220629)) (node (lf 1548443) (lf 1062934733740933134) (lf 1548443) (lf 1548443)) (node (lf 123159866687688) (lf 9076770939857856561166) (lf 123159866687688) (lf 123159866687688)) (lf 2089211)) (node (node (lf 6509813789) (lf 116560312827956) (lf 6509813789) (lf 6509813789)) (node (lf 140750441922744) (lf 1153011674963247140) (lf 140750441922744) (lf 140750441922744)) (node (lf 8657838161) (lf 8560172045895129923620) (lf 8657838161) (lf 8657838161)) (lf 3482023))) (node (node (node (lf 13355835527) (lf 3424599) (lf 13355835527) (lf 13355835527)) (node (lf 1433647) (lf 123156845821996) (lf 1433647) (lf 1433647)) (node (lf 59928551661581) (lf 1130533262130511942) (lf 59928551661581) (lf 59928551661581)) (node (lf 68726792478797) (lf 9445840980998586548332) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 87420906365063) (lf 3539327) (lf 87420906365063) (lf 87420906365063)) (node (lf 134702591025301) (lf 137997836746760) (lf 134702591025301) (lf 134702591025301)) (node (lf 121510599237781) (lf 882780299124572168) (lf 121510599237781) (lf 121510599237781)) (lf 1153054011731837160)) (node (node (lf 954862087049461892) (lf 98966515908636) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 4362575901) (lf 1071941933398343700) (lf 4362575901) (lf 4362575901)) (node (lf 1728715) (lf 7305649325995941199894) (lf 1728715) (lf 1728715)) (lf 2089087)) (node (node (lf 125906229436549) (lf 138551351017536) (lf 125906229436549) (lf 125906229436549)) (node (lf 1026937276964864197) (lf 1130533259983028262) (lf 1026937276964864197) (lf 1026937276964864197)) (node (lf 1925349) (lf 1153011673150914596) (lf 1925349) (lf 1925349)) (lf 3457297)))) (node (node (node (node (lf 1106053) (lf 3309863) (lf 1106053) (lf 1106053)) (node (lf 7046832167) (lf 138552827412566) (lf 7046832167) (lf 7046832167)) (node (lf 48933166964805) (lf 138004547862576) (lf 48933166964805) (lf 48933166964805)) (node (lf 15906676933) (lf 972868784883367974) (lf 15906676933) (lf 15906676933))) (node (node (lf 13624254603) (lf 3228009) (lf 13624254603) (lf 13624254603)) (node (lf 1071961176664260750) (lf 138551351017536) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 130856783528134) (lf 1130533263338471512) (lf 130856783528134) (lf 130856783528134)) (lf 8855504637150434525356)) (node (node (lf 44533509398543) (lf 7526974222785304559632) (lf 44533509398543) (lf 44533509398543)) (node (lf 135802102669479) (lf 1130494775330652172) (lf 135802102669479) (lf 135802102669479)) (node (lf 119311441748167) (lf 9076861010750892507148) (lf 119311441748167) (lf 119311441748167)) (lf 139104664330421)) (node (node (lf 963870386419851398) (lf 123155906297886) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 4362592303) (lf 90170355744804) (lf 4362592303) (lf 4362592303)) (node (lf 16980353237) (lf 9445840933719586553878) (lf 16980353237) (lf 16980353237)) (lf 70926889525345))) (node (node (node (lf 9463472261) (lf 3350935) (lf 9463472261) (lf 9463472261)) (node (lf 11745468587) (lf 94568469331996) (lf 11745468587) (lf 11745468587)) (node (lf 48933703852041) (lf 1044936279022436408) (lf 48933703852041) (lf 48933703852041)) (node (lf 16040927463) (lf 1071975465952673840) (lf 16040927463) (lf 16040927463))) (node (node (lf 112710479093899) (lf 3408241) (lf 112710479093899) (lf 112710479093899)) (node (lf 62125695672337) (lf 8855401042256591503444) (lf 62125695672337) (lf 62125695672337)) (node (lf 12396716473473078755344) (lf 1130537662861443182) (lf 12396716473473078755344) (lf 12396716473473078755344)) (lf 140203907735727)) (node (node (lf 9731948684) (lf 7527055287578597376016) (lf 9731948684) (lf 9731948684)) (node (lf 106115288719541) (lf 1130537656284774412) (lf 106115288719541) (lf 106115288719541)) (node (lf 53332287348809) (lf 747675608838094862) (lf 53332287348809) (lf 53332287348809)) (lf 140204310421687)) (node (node (lf 8117414155484147122316) (lf 139649520484396) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 17114325167) (lf 1044925283906158628) (lf 17114325167) (lf 17114325167)) (node (lf 1827031) (lf 1071946878650023972) (lf 1827031) (lf 1827031)) (lf 1157564759124213952))) (node (node (node (lf 1543626759) (lf 3342663) (lf 1543626759) (lf 1543626759)) (node (lf 90673421238059478307602444) (lf 117658348077086) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 1044953874296258696) (lf 1130533261996294212) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 131957033582820) (lf 1062958370958999622) (lf 131957033582820) (lf 131957033582820))) (node (node (lf 7527046286980775231620) (lf 3391869) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 64325255864341) (lf 1130493675550572552) (lf 64325255864341) (lf 64325255864341)) (node (lf 48933972254741) (lf 747672308155727880) (lf 48933972254741) (lf 48933972254741)) (lf 62129722499121)) (node (node (lf 10182981059645083369476) (lf 116557896908816) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 1564827) (lf 1130493676355878932) (lf 1564827) (lf 1564827)) (node (lf 778315) (lf 6789140490831622602772) (lf 778315) (lf 778315)) (lf 70926889558125)) (node (node (lf 4362313745) (lf 109963377180726) (lf 4362313745) (lf 4362313745)) (node (lf 11953940565911115726917) (lf 828753601303609382) (lf 11953940565911115726917) (lf 11953940565911115726917)) (node (lf 1153045214564942040) (lf 891802891542118436) (lf 1153045214564942040) (lf 1153045214564942040)) (lf 3227913))) (node (node (node (lf 1122313) (lf 3277145) (lf 1122313) (lf 1122313)) (node (lf 61026049777679) (lf 8855355985369596788782) (lf 61026049777679) (lf 61026049777679)) (node (lf 130305886871749) (lf 1153059506604736582) (lf 130305886871749) (lf 130305886871749)) (lf 68726792233005)) (node (node (lf 10671497359) (lf 95667175669776) (lf 10671497359) (lf 10671497359)) (node (lf 9002857885867424759972) (lf 1130531058946473992) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 121510330671253) (lf 7969885227341442498568) (lf 121510330671253) (lf 121510330671253)) (lf 140753663525096)) (node (node (lf 47832447049751) (lf 112160655638556) (lf 47832447049751) (lf 47832447049751)) (node (lf 8389107765) (lf 738675561106538518) (lf 8389107765) (lf 8389107765)) (node (lf 1663131) (lf 8707601875600417259542) (lf 1663131) (lf 1663131)) (lf 115457138711704186634616894)) (node (node (lf 125356406513796) (lf 131954818023496) (lf 125356406513796) (lf 125356406513796)) (node (lf 1026937276964839556) (lf 1130538757541249062) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 1990891) (lf 9002983975657512042532) (lf 1990891) (lf 1990891)) (lf 3162391)))) (node (node (node (node (lf 1204359) (lf 3440941) (lf 1204359) (lf 1204359)) (node (lf 3825606693) (lf 138553498501216) (lf 3825606693) (lf 3825606693)) (node (lf 57729796874311) (lf 138005084799024) (lf 57729796874311) (lf 57729796874311)) (node (lf 15369543845) (lf 9076770953051996094502) (lf 15369543845) (lf 15369543845))) (node (node (lf 1155085) (lf 3178861) (lf 1155085) (lf 1155085)) (node (lf 26941189365777) (lf 8855355999663247949896) (lf 26941189365777) (lf 26941189365777)) (node (lf 130856783495310) (lf 1062977065811017832) (lf 130856783495310) (lf 130856783495310)) (lf 1957999)) (node (node (lf 3288473613) (lf 7084261372214724771856) (lf 3288473613) (lf 3288473613)) (node (lf 135802505322663) (lf 882790748511567884) (lf 135802505322663) (lf 135802505322663)) (node (lf 135804250415303) (lf 6125057700878335901710) (lf 135804250415303) (lf 135804250415303)) (lf 1135041812513849524)) (node (node (lf 1302683) (lf 139648580960286) (lf 1302683) (lf 1302683)) (node (lf 8523341879) (lf 1130504672546062372) (lf 8523341879) (lf 8523341879)) (node (lf 16980353181) (lf 7305658340891777351716) (lf 16980353181) (lf 16980353181)) (lf 141304359002353))) (node (node (node (lf 10000375941) (lf 3547567) (lf 10000375941) (lf 10000375941)) (node (lf 15772016811) (lf 7527172387765978988572) (lf 15772016811) (lf 15772016811)) (node (lf 110514274869385) (lf 1071957876786708536) (lf 110514274869385) (lf 110514274869385)) (node (lf 16577847527) (lf 8560262128882793775160) (lf 16577847527) (lf 16577847527))) (node (node (lf 112709673787525) (lf 3309941) (lf 112709673787525) (lf 112709673787525)) (node (lf 91882494649641645491191824) (lf 131956428636256) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 5839167571) (lf 630578717843881992) (lf 5839167571) (lf 5839167571)) (lf 17114718383)) (node (node (lf 1543675923) (lf 7527136352371890192400) (lf 1543675923) (lf 1543675923)) (node (lf 12886417588) (lf 1130494775464869902) (lf 12886417588) (lf 12886417588)) (node (lf 1549291054346977352) (lf 891790796914212878) (lf 1549291054346977352) (lf 1549291054346977352)) (lf 1144050111280365782)) (node (node (lf 86441664369572064459407374) (lf 116559910174766) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 70922862534705) (lf 1130533259848810532) (lf 70922862534705) (lf 70922862534705)) (node (lf 1826975) (lf 7231952429390097743908) (lf 1826975) (lf 1826975)) (lf 3187075))) (node (node (node (lf 4764917767) (lf 3178833) (lf 4764917767) (lf 4764917767)) (node (lf 103915460010125) (lf 7084333445201925619756) (lf 103915460010125) (lf 103915460010125)) (node (lf 13758980235) (lf 1107993270875504708) (lf 13758980235) (lf 13758980235)) (node (lf 131957033566408) (lf 1108015258624950352) (lf 131957033566408) (lf 131957033566408))) (node (node (lf 81604190059559036492267526) (lf 3506557) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 101716973740181) (lf 137997836484616) (lf 101716973740181) (lf 101716973740181)) (node (lf 102762089264516544363790356) (lf 8560036922513145774088) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 70926083956785)) (node (node (lf 117110136283283) (lf 123154966773776) (lf 117110136283283) (lf 117110136283283)) (node (lf 2056371) (lf 137998641790996) (lf 2056371) (lf 2056371)) (node (lf 1810643) (lf 8560027921910960783380) (lf 1810643) (lf 1810643)) (lf 114852565098911132447113276)) (node (node (lf 1297089471254331408) (lf 138550679928886) (lf 1297089471254331408) (lf 1297089471254331408)) (node (lf 11953940565911115702276) (lf 1130512369261789222) (lf 11953940565911115702276) (lf 11953940565911115702276)) (node (lf 843877) (lf 8781541981979301953572) (lf 843877) (lf 843877)) (lf 3244301))) (node (node (node (lf 110510650499205) (lf 3490139) (lf 110510650499205) (lf 110510650499205)) (node (lf 91277957943850287122169870) (lf 116560312827956) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 1062970472097464516) (lf 138004279394384) (lf 1062970472097464516) (lf 1062970472097464516)) (lf 132507057873101)) (node (node (lf 10671480967) (lf 109960827043856) (lf 10671480967) (lf 10671480967)) (node (lf 9002857885867424645268) (lf 1130534357481406472) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 8117540287063797563540) (lf 1107960283043332104) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 16577880243)) (node (node (lf 10256777044239291965446) (lf 131951865233436) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 12953559221) (lf 882790749182656534) (lf 12953559221) (lf 12953559221)) (node (lf 8389402717) (lf 1107967979624464406) (lf 8389402717) (lf 8389402717)) (lf 9445881521099734106334)) (node (node (lf 100617059360903) (lf 131955086458956) (lf 100617059360903) (lf 100617059360903)) (node (lf 1468229558448218118) (lf 107762541953072) (lf 1468229558448218118) (lf 1468229558448218118)) (node (lf 7852597349) (lf 8781695104366632828964) (lf 7852597349) (lf 7852597349)) (lf 3391773)))) (node (node (node (node (lf 872488965) (lf 3309873) (lf 872488965) (lf 872488965)) (node (lf 7046897701) (lf 2064508) (lf 7046897701) (lf 7046897701)) (node (lf 57729259986953) (lf 140754333728816) (lf 57729259986953) (lf 57729259986953)) (node (lf 7986815079) (lf 107757508788272) (lf 7986815079) (lf 7986815079))) (node (node (lf 42334217707533) (lf 3342701) (lf 42334217707533) (lf 42334217707533)) (node (lf 7583703087) (lf 8855392030659290234956) (lf 7583703087) (lf 7583703087)) (node (lf 44535388905489) (lf 1130537662458789992) (lf 44535388905489) (lf 44535388905489)) (lf 13503521126143666995246)) (node (node (lf 5435957257) (lf 7084324422609508073488) (lf 5435957257) (lf 5435957257)) (node (lf 9076653869361651925142) (lf 137998105182220) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 9076798002144061571270) (lf 7305649321597894688782) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 69826975260727)) (node (node (lf 1946329101) (lf 105564659515436) (lf 1946329101) (lf 1946329101)) (node (lf 12953575607) (lf 1130512369127571492) (lf 12953575607) (lf 12953575607)) (node (lf 6510338079) (lf 8707610890496253411364) (lf 6510338079) (lf 6510338079)) (lf 141304358904001))) (node (node (node (lf 13221666949) (lf 3260741) (lf 13221666949) (lf 13221666949)) (node (lf 24741897609229) (lf 9372026939125384740892) (lf 24741897609229) (lf 24741897609229)) (node (lf 128107668906181) (lf 1130512371275055172) (lf 128107668906181) (lf 128107668906181)) (node (lf 16577781927) (lf 7969885260326791331908) (lf 16577781927) (lf 16577781927))) (node (node (lf 95118293049477) (lf 3252619) (lf 95118293049477) (lf 95118293049477)) (node (lf 16308936883) (lf 139654889193596) (lf 16308936883) (lf 16308936883)) (node (lf 16309215443) (lf 8559928836122088685576) (lf 16309215443) (lf 16309215443)) (lf 62129856946257)) (node (node (lf 12013723795) (lf 8855337954478412857360) (lf 12013723795) (lf 12013723795)) (node (lf 94905178124558540946620442) (lf 1130511268139532302) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 123709622509769) (lf 1044913185855504398) (lf 123709622509769) (lf 123709622509769)) (lf 1144050110474928310)) (node (node (lf 999903581552459918) (lf 1425454) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 106115624304824) (lf 1107975676205760539) (lf 106115624304824) (lf 106115624304824)) (node (lf 6510321745) (lf 8560118002699601379364) (lf 6510321745) (lf 6510321745)) (lf 3285391))) (node (node (node (lf 11208302727) (lf 3342673) (lf 11208302727) (lf 11208302727)) (node (lf 1062952877763674276) (lf 7822338316140471222316) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 44535388921925) (lf 138001997496390) (lf 44535388921925) (lf 44535388921925)) (node (lf 15906726059) (lf 9445840970003470270552) (lf 15906726059) (lf 15906726059))) (node (node (lf 9961448981879765196806) (lf 3408255) (lf 9961448981879765196806) (lf 9961448981879765196806)) (node (lf 103916265447573) (lf 1130511267736879112) (lf 103916265447573) (lf 103916265447573)) (node (lf 119311307530389) (lf 1044909887320358920) (lf 119311307530389) (lf 119311307530389)) (lf 132507192107241)) (node (node (lf 117110136283269) (lf 139647641436176) (lf 117110136283269) (lf 117110136283269)) (node (lf 9224227824150015983770) (lf 137998642053140) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 1827027) (lf 6125057705276382412822) (lf 1827027) (lf 1827027)) (lf 9445872513900345131196)) (node (node (lf 3557138469) (lf 117660629778496) (lf 3557138469) (lf 3557138469)) (node (lf 125908377215173) (lf 1130522264866586662) (lf 125908377215173) (lf 125908377215173)) (node (lf 942183) (lf 1062939679261327396) (lf 942183) (lf 942183)) (lf 3211535))) (node (node (node (lf 109960357789828) (lf 3490145) (lf 109960357789828) (lf 109960357789828)) (node (lf 131403384971431) (lf 112163071557696) (lf 131403384971431) (lf 131403384971431)) (node (lf 8707854107422429315212) (lf 138004682096720) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 132507057823949)) (node (node (lf 1187857) (lf 123154966773776) (lf 1187857) (lf 1187857)) (node (lf 65424633258023) (lf 1153006725885853704) (lf 65424633258023) (lf 65424633258023)) (node (lf 9003002018649834291348) (lf 7305649320498383061004) (lf 9003002018649834291348) (lf 9003002018649834291348)) (lf 68727329169461)) (node (node (lf 118209782145171) (lf 94568603549726) (lf 118209782145171) (lf 118209782145171)) (node (lf 12685058221) (lf 1044920335768289302) (lf 12685058221) (lf 12685058221)) (node (lf 6241820701) (lf 972859988790345750) (lf 6241820701) (lf 6241820701)) (lf 9408965512754617893054)) (node (node (lf 126456052375686) (lf 123159530176596) (lf 126456052375686) (lf 126456052375686)) (node (lf 15503794375) (lf 10402529328) (lf 15503794375) (lf 15503794375)) (node (lf 7852564549) (lf 9076861023945032040484) (lf 7852564549) (lf 7852564549)) (lf 3490079))))) (node (node (node (node (node (lf 90119) (lf 3211559) (lf 90119) (lf 90119)) (node (lf 7046750245) (lf 123159664394326) (lf 7046750245) (lf 7046750245)) (node (lf 1035945575462789254) (lf 138004279394352) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 15638241477) (lf 1044926379994775590) (lf 15638241477) (lf 15638241477))) (node (node (lf 5033287691) (lf 3342691) (lf 5033287691) (lf 5033287691)) (node (lf 855780147877691534) (lf 8855446067257749012544) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 14966907023) (lf 140754333728848) (lf 14966907023) (lf 14966907023)) (lf 130307497500845)) (node (node (lf 26939175854089) (lf 5829873768000938803216) (lf 26939175854089) (lf 26939175854089)) (node (lf 101717107957911) (lf 738675560435449868) (lf 101717107957911) (lf 101717107957911)) (node (lf 65426915254295) (lf 1062926485121531916) (lf 65426915254295) (lf 65426915254295)) (lf 134706483601589)) (node (node (lf 963857191810515078) (lf 112160789856286) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 16980091037) (lf 747687708499165220) (lf 16980091037) (lf 16980091037)) (node (lf 16980386013) (lf 9076770944255903072278) (lf 16980386013) (lf 16980386013)) (lf 70927023743073))) (node (node (node (lf 4630618117) (lf 3359035) (lf 4630618117) (lf 4630618117)) (node (lf 7046897673) (lf 86871887822876) (lf 7046897673) (lf 7046897673)) (node (lf 48933166948361) (lf 138001057972280) (lf 48933166948361) (lf 48933166948361)) (node (lf 7449927719) (lf 140746078945328) (lf 7449927719) (lf 7449927719))) (node (node (lf 95117487743115) (lf 3309935) (lf 95117487743115) (lf 95117487743115)) (node (lf 3288702993) (lf 131955086458956) (lf 3288702993) (lf 3288702993)) (node (lf 62128917192721) (lf 1130537662727225452) (lf 62128917192721) (lf 62128917192721)) (lf 140203907735783)) (node (node (lf 79724123619464) (lf 8855211853688846254096) (lf 79724123619464) (lf 79724123619464)) (node (lf 4362543159) (lf 1062934733606715404) (lf 4362543159) (lf 4362543159)) (node (lf 9076798001593970114710) (lf 8781388847497343172622) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 13798732086115580952630)) (node (node (lf 990878240020267148) (lf 131952938975276) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 12819292319) (lf 972867687720615972) (lf 12819292319) (lf 12819292319)) (node (lf 1843423) (lf 972867685371478052) (lf 1843423) (lf 1843423)) (lf 141303419248833))) (node (node (node (lf 1543577607) (lf 3227975) (lf 1543577607) (lf 1543577607)) (node (lf 90673421238059478307651620) (lf 105563719991326) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 972888033719779464) (lf 1044942876092203076) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 132506789404873) (lf 8707836088069808390212) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 7526974222789667537028) (lf 3187075) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 31339638579221) (lf 698139315229851656) (lf 31339638579221) (lf 31339638579221)) (node (lf 48933972369477) (lf 738665111048454152) (lf 48933972369477) (lf 48933972369477)) (lf 62129856716849)) (node (node (lf 46731190509587) (lf 112159850332176) (lf 46731190509587) (lf 46731190509587)) (node (lf 2056381) (lf 1130533258372415502) (lf 2056381) (lf 2056381)) (node (lf 123159866671304) (lf 9076861011850404134926) (lf 123159866671304) (lf 123159866671304)) (lf 2056435)) (node (node (lf 4362330129) (lf 1474612) (lf 4362330129) (lf 4362330129)) (node (lf 140750441906360) (lf 1153059504323035172) (lf 140750441906360) (lf 140750441906360)) (node (lf 106390194929471084095537232) (lf 8781532974780047196196) (lf 106390194929471084095537232) (lf 106390194929471084095537232)) (lf 3547567))) (node (node (node (lf 11208417415) (lf 3490135) (lf 11208417415) (lf 11208417415)) (node (lf 26941189316623) (lf 9371765740242601426990) (lf 26941189316623) (lf 26941189316623)) (node (lf 100344827885064449117683724) (lf 1130534361642156102) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (lf 68727060930637)) (node (node (lf 96216999387271) (lf 85771570872336) (lf 96216999387271) (lf 96216999387271)) (node (lf 134702859460757) (lf 972862740790706184) (lf 134702859460757) (lf 134702859460757)) (node (lf 134704738771141) (lf 7969876220142187741192) (lf 134704738771141) (lf 134704738771141)) (lf 132507124990184)) (node (node (lf 7822230220957683957892) (lf 100066027552796) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 8389140541) (lf 1130537656821645332) (lf 8389140541) (lf 8389140541)) (node (lf 2056403) (lf 738672807629848598) (lf 2056403) (lf 2056403)) (lf 70927023792239)) (node (node (lf 98967590576260) (lf 139650862661696) (lf 98967590576260) (lf 98967590576260)) (node (lf 954875284611965060) (lf 1130534359494672422) (lf 954875284611965060) (lf 954875284611965060)) (node (lf 1990885) (lf 8560262117887677497380) (lf 1990885) (lf 1990885)) (lf 3195157)))) (node (node (node (node (lf 1138821) (lf 3326247) (lf 1138821) (lf 1138821)) (node (lf 3825524745) (lf 139652339056726) (lf 3825524745) (lf 3825524745)) (node (lf 57729259987013) (lf 130852286480432) (lf 57729259987013) (lf 57729259987013)) (node (lf 15906676901) (lf 1062940778772955174) (lf 15906676901) (lf 15906676901))) (node (node (lf 11476787339) (lf 3260777) (lf 11476787339) (lf 11476787339)) (node (lf 1071961176664227982) (lf 139650862661696) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 122059348295822) (lf 1130534362850115672) (lf 122059348295822) (lf 122059348295822)) (lf 9298240007368015970476)) (node (node (lf 1140957193) (lf 85771570872336) (lf 1140957193) (lf 1140957193)) (node (lf 135802102669463) (lf 85221546786828) (lf 135802102669463) (lf 135802102669463)) (node (lf 119311441748119) (lf 9445795892225754628108) (lf 119311441748119) (lf 119311441748119)) (lf 134705544077493)) (node (node (lf 237595) (lf 131951999451166) (lf 237595) (lf 237595)) (node (lf 8523358271) (lf 90168208261156) (lf 8523358271) (lf 8523358271)) (node (lf 14832803997) (lf 747687701318516772) (lf 14832803997) (lf 14832803997)) (lf 70926889525313))) (node (node (node (lf 10000343173) (lf 3375425) (lf 10000343173) (lf 10000343173)) (node (lf 11611234443) (lf 95667980976156) (lf 11611234443) (lf 11611234443)) (node (lf 57729796874249) (lf 1130531062167699512) (lf 57729796874249) (lf 57729796874249)) (node (lf 16577798375) (lf 1108004263508508720) (lf 16577798375) (lf 16577798375))) (node (node (lf 112711552835723) (lf 3457393) (lf 112711552835723) (lf 112711552835723)) (node (lf 4362477585) (lf 131955623329876) (lf 4362477585) (lf 4362477585)) (node (lf 12396716473473078722576) (lf 1108016360619688046) (lf 12396716473473078722576) (lf 12396716473473078722576)) (lf 16175194287)) (node (node (lf 9731948680) (lf 7822203192758487072784) (lf 9731948680) (lf 9731948680)) (node (lf 105565532897460) (lf 1107970729880502284) (lf 105565532897460) (lf 105565532897460)) (node (lf 53332287332425) (lf 8560036925811680657422) (lf 53332287332425) (lf 53332287332425)) (lf 140204310323415)) (node (node (lf 1302559) (lf 105564793733166) (lf 1302559) (lf 1302559)) (node (lf 17114325151) (lf 1044925281758674980) (lf 17114325151) (lf 17114325151)) (node (lf 17114587351) (lf 1098968476816900132) (lf 17114587351) (lf 17114587351)) (lf 1157564758318907584))) (node (node (node (lf 2617368583) (lf 3391821) (lf 2617368583) (lf 2617368583)) (node (lf 95119232770189) (lf 131951999451166) (lf 95119232770189) (lf 95119232770189)) (node (lf 1044953874296242312) (lf 1071964473856475204) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 1080992019110461640) (lf 8560262136579375169606) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 7527046286980976582788) (lf 3416479) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 64324987297813) (lf 747682759421771784) (lf 64324987297813) (lf 64324987297813)) (node (lf 64327403610133) (lf 6789149491433807593480) (lf 64327403610133) (lf 64327403610133)) (lf 70926084153425)) (node (node (lf 10182981059645553156100) (lf 8855401004873196158992) (lf 10182981059645553156100) (lf 10182981059645553156100)) (node (lf 2056383) (lf 747682760227078164) (lf 2056383) (lf 2056383)) (node (lf 778267) (lf 7305649324896429572116) (lf 778267) (lf 778267)) (lf 114852675792889672658419772)) (node (node (lf 6509797393) (lf 112162400469046) (lf 6509797393) (lf 6509797393)) (node (lf 11953868503918762827780) (lf 1130504672680280102) (lf 11953868503918762827780) (lf 11953868503918762827780)) (node (lf 140752589668572) (lf 7969885242734605287460) (lf 140752589668572) (lf 140752589668572)) (lf 3326217))) (node (node (node (lf 4899086345) (lf 3293529) (lf 4899086345) (lf 4899086345)) (node (lf 91276186993368266130636814) (lf 8855392014166615818286) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 130306960629957) (lf 118757658394704) (lf 130306960629957) (lf 130306960629957)) (lf 110016382146554406048989228)) (node (node (lf 11745239183) (lf 98965710602256) (lf 11745239183) (lf 11745239183)) (node (lf 9002857885867424759956) (lf 1062934733338279944) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 134705007206549) (lf 8560181037701221892104) (lf 134705007206549) (lf 134705007206549)) (lf 7986913395)) (node (node (lf 10256632915856606773254) (lf 116558702215196) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 4094009373) (lf 1130493676490096662) (lf 4094009373) (lf 4094009373)) (node (lf 9224371956932425629850) (lf 8781388851895389683734) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 115457138711704186097745982)) (node (node (lf 1026919682631049348) (lf 1638472) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 1630279) (lf 1153059504457252902) (lf 1630279) (lf 1630279)) (node (lf 133056612319460) (lf 9076770951952484466724) (lf 133056612319460) (lf 133056612319460)) (lf 3277079)))) (node (node (node (node (lf 1204363) (lf 3457325) (lf 1204363) (lf 1204363)) (node (lf 3288637449) (lf 1966192) (lf 3288637449) (lf 3288637449)) (node (lf 44535120453641) (lf 135250333057072) (lf 44535120453641) (lf 44535120453641)) (node (lf 9003074085041038983332) (lf 9076861025044543668262) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 24740957888523) (lf 3195245) (lf 24740957888523) (lf 24740957888523)) (node (lf 62125695688749) (lf 9371864833728054919240) (lf 62125695688749) (lf 62125695688749)) (node (lf 1071978770662473870) (lf 1130533264412213352) (lf 1071978770662473870) (lf 1071978770662473870)) (lf 69826572574827)) (node (node (lf 5435957261) (lf 8264852992934283558928) (lf 5435957261) (lf 5435957261)) (node (lf 135801968320663) (lf 1130511268005314572) (lf 135801968320663) (lf 135801968320663)) (node (lf 119311441649815) (lf 738668407435853838) (lf 119311441649815) (lf 119311441649815)) (lf 1103514964915290292)) (node (node (lf 1269907) (lf 95669054717996) (lf 1269907) (lf 1269907)) (node (lf 4228243487) (lf 882795697320525860) (lf 4228243487) (lf 4228243487)) (node (lf 9298167940976408625308) (lf 747687703466000420) (lf 9298167940976408625308) (lf 9298167940976408625308)) (lf 141304359002337))) (node (node (node (lf 11074117765) (lf 3178821) (lf 11074117765) (lf 11074117765)) (node (lf 15771984011) (lf 7822338307344378200092) (lf 15771984011) (lf 15771984011)) (node (lf 128107668906183) (lf 1130537659237564472) (lf 128107668906183) (lf 128107668906183)) (node (lf 16040911047) (lf 9076770962947600744504) (lf 16040911047) (lf 16040911047))) (node (node (lf 95118293082253) (lf 3162487) (lf 95118293082253) (lf 95118293082253)) (node (lf 3691421747) (lf 139653010145376) (lf 3691421747) (lf 3691421747)) (node (lf 14430150867) (lf 630578719991365640) (lf 14430150867) (lf 14430150867)) (lf 9372026984762366017710)) (node (node (lf 10134659219) (lf 105562780467216) (lf 10134659219) (lf 10134659219)) (node (lf 516157) (lf 85221681004558) (lf 516157) (lf 516157)) (node (lf 1549291054346960968) (lf 7969885230639977381902) (lf 1549291054346960968) (lf 1549291054346960968)) (lf 1144050111280365750)) (node (node (lf 855771350710796430) (lf 117659421818926) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 96718788228421268288241712) (lf 1071946881670430756) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 17114587295) (lf 7305739405685070168100) (lf 17114587295) (lf 17114587295)) (lf 3195139))) (node (node (node (lf 4765048839) (lf 3211601) (lf 4765048839) (lf 4765048839)) (node (lf 130303739076749) (lf 7527055302971760164908) (lf 130303739076749) (lf 130303739076749)) (node (lf 1925323) (lf 1130538759554515012) (lf 1925323) (lf 1925323)) (node (lf 1925227) (lf 9076861052532334362712) (lf 1925227) (lf 1925227))) (node (node (lf 9961376916589078724614) (lf 3539325) (lf 9961376916589078724614) (lf 9961376916589078724614)) (node (lf 134702591025331) (lf 828747552714588168) (lf 134702591025331) (lf 134702591025331)) (node (lf 102762974726248130400632852) (lf 828737101985349640) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 111225898279995991999184944)) (node (node (lf 99516339626117) (lf 131951059927056) (lf 99516339626117) (lf 99516339626117)) (node (lf 1400987) (lf 828747553519894548) (lf 1400987) (lf 1400987)) (node (lf 1810635) (lf 8781388850795878055956) (lf 1810635) (lf 1810635)) (lf 141304224719085)) (node (node (lf 1297089473536049168) (lf 139650191573046) (lf 1297089473536049168) (lf 1297089473536049168)) (node (lf 117111747322053) (lf 91269867634726) (lf 117111747322053) (lf 117111747322053)) (node (lf 876645) (lf 9076689887159191650340) (lf 876645) (lf 876645)) (lf 3260685))) (node (node (node (lf 79174032212100) (lf 3318163) (lf 79174032212100) (lf 79174032212100)) (node (lf 91277957943850287122137102) (lf 138550545711156) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 990904631520952460) (lf 129752774836304) (lf 990904631520952460) (lf 990904631520952460)) (lf 132507057873069)) (node (node (lf 11745222791) (lf 112159850332176) (lf 11745222791) (lf 11745222791)) (node (lf 1499191) (lf 1130537656016338952) (lf 1499191) (lf 1499191)) (node (lf 9003002018649834406036) (lf 8560262102494514708488) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 16309182643)) (node (node (lf 84023517546408279781031942) (lf 1277980) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 12953559213) (lf 1130511268676403222) (lf 12953559213) (lf 12953559213)) (node (lf 6510321693) (lf 891795194960723990) (lf 6510321693) (lf 6510321693)) (lf 9445881521099734106302)) (node (node (lf 100067236438150) (lf 1671244) (lf 100067236438150) (lf 100067236438150)) (node (lf 12027736550504451858438) (lf 138001863180336) (lf 12027736550504451858438) (lf 12027736550504451858438)) (node (lf 7047258181) (lf 9003056033251550101540) (lf 7047258181) (lf 7047258181)) (lf 3473693)))) (node (node (node (node (lf 1409359877) (lf 3391797) (lf 1409359877) (lf 1409359877)) (node (lf 7046733833) (lf 2080894) (lf 7046733833) (lf 7046733833)) (node (lf 48933703852101) (lf 882806692436803640) (lf 48933703852101) (lf 48933703852101)) (node (lf 7047274567) (lf 972885277557686320) (lf 7047274567) (lf 7047274567))) (node (node (lf 42334217805837) (lf 3162479) (lf 42334217805837) (lf 42334217805837)) (node (lf 35737416622097) (lf 116561923440716) (lf 35737416622097) (lf 35737416622097)) (node (lf 62128917192781) (lf 1130538761970434152) (lf 62128917192781) (lf 62128917192781)) (lf 13503584177088541540398)) (node (node (lf 44533509398537) (lf 7379472327789397770256) (lf 44533509398537) (lf 44533509398537)) (node (lf 9076653868811560468630) (lf 972862741059141644) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 8191327264458147414166) (lf 738668409583337486) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 69826975031351)) (node (node (lf 85837127663780156267462668) (lf 109962706092076) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 12953575599) (lf 90170356006948) (lf 12953575599) (lf 12953575599)) (node (lf 8523604055) (lf 8781397866791225835556) (lf 8523604055) (lf 8523604055)) (lf 141304358772929))) (node (node (node (lf 13221798021) (lf 3293509) (lf 13221798021) (lf 13221798021)) (node (lf 26941055082509) (lf 138548935098396) (lf 26941055082509) (lf 26941055082509)) (node (lf 119310502109321) (lf 107762542051396) (lf 119310502109321) (lf 119310502109321)) (node (lf 15503777959) (lf 8560181070686570725444) (lf 15503777959) (lf 15503777959))) (node (node (lf 112710479093893) (lf 3277175) (lf 112710479093893) (lf 112710479093893)) (node (lf 16308953267) (lf 698134917183275016) (lf 16308953267) (lf 16308953267)) (node (lf 14430134419) (lf 9076437670186895654920) (lf 14430134419) (lf 14430134419)) (lf 62129856946225)) (node (node (lf 14161207443) (lf 109960827043856) (lf 14161207443) (lf 14161207443)) (node (lf 1564861) (lf 1130522263255973902) (lf 1564861) (lf 1564861)) (node (lf 123709622493385) (lf 1062927584633421838) (lf 123709622493385) (lf 123709622493385)) (lf 1024123)) (node (node (lf 8191210140077751713934) (lf 138550143057966) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 1153027620231151800) (lf 1107975678689460260) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 70925010280529) (lf 7305793448880598712356) (lf 70925010280529) (lf 70925010280529)) (lf 3318163))) (node (node (node (lf 13355786375) (lf 3391829) (lf 13355786375) (lf 13355786375)) (node (lf 1062944631225090188) (lf 7896125292435443646508) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 59928820162629) (lf 1130522267014070342) (lf 59928820162629) (lf 59928820162629)) (node (lf 16040943787) (lf 9076861061328427384936) (lf 16040943787) (lf 16040943787))) (node (node (lf 87420906365067) (lf 3441023) (lf 87420906365067) (lf 87420906365067)) (node (lf 134702859493557) (lf 891797947497889800) (lf 134702859493557) (lf 134702859493557)) (node (lf 117112149942421) (lf 7969822176946659196936) (lf 117112149942421) (lf 117112149942421)) (lf 141303419363565)) (node (node (lf 810733704834072708) (lf 86871887822876) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 1548349) (lf 1130522263658627092) (lf 1548349) (lf 1548349)) (node (lf 1827019) (lf 738672805482364950) (lf 1827019) (lf 1827019)) (lf 9445872513900345000124)) (node (node (lf 10773348927599370608644) (lf 123158187999296) (lf 10773348927599370608644) (lf 10773348927599370608644)) (node (lf 117111478853765) (lf 1044926383417786406) (lf 117111478853765) (lf 117111478853765)) (node (lf 942187) (lf 1071946878650286116) (lf 942187) (lf 942187)) (lf 3244303))) (node (node (node (lf 109960827576454) (lf 3514795) (lf 109960827576454) (lf 109960827576454)) (node (lf 131403384971407) (lf 9371864829330008408128) (lf 131403384971407) (lf 131403384971407)) (node (lf 1062970472097415308) (lf 138005084799056) (lf 1062970472097415308) (lf 1062970472097415308)) (lf 132507057823917)) (node (node (lf 1140973581) (lf 131951059927056) (lf 1140973581) (lf 1140973581)) (node (lf 65424633159703) (lf 1153059502443986952) (lf 65424633159703) (lf 65424633159703)) (node (lf 1761367) (lf 738667310071709708) (lf 1761367) (lf 1761367)) (lf 13724936101522781798484)) (node (node (lf 100615985488007) (lf 95668115193886) (lf 100615985488007) (lf 100615985488007)) (node (lf 12685058205) (lf 1130533258909286422) (lf 12685058205) (lf 12685058205)) (node (lf 8389369933) (lf 1044917583902015510) (lf 8389369933) (lf 8389369933)) (lf 2105473)) (node (node (lf 1035927981531652230) (lf 131955623329876) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 13490512007) (lf 16844980272) (lf 13490512007) (lf 13490512007)) (node (lf 7852564517) (lf 828753594659766310) (lf 7852564517) (lf 7852564517)) (lf 3178785))))))
set_option maxRecDepth 524288 in
private def p26271 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x3f464258fd10c893f562f686b69fa7144c287c50f0add3f4643b88909f9f3ca44444fcd823636927e5c5ed0e213cc62fe84cb07a5149621a8f308a47148c2ae85249f93002406b4fc7899a0f4a7e2c54707f615027e1c61109ce3cca0b8c3f702e23ea442449eb8a0a27aa7e0c6291f7f14241fb4fbd80b601f27ddc63b00be101a7dcc02d024a3dca7dbc6050ca13ed6026808300153ece38882bd0e293ec645e87de9f5f145c2034fad802200340c24fab801a061a405c17310163ea645287ee85eb110c03f42f185ea0d041784fa78b5a0fec28e4fa58b0616942e54eab80d63aaa7d1c5a70b9d22e62f087211106232445c4fa18b661aac3ba4ebb875a3aea0c6c5590aa60ea43bc4189831a00540c44f9f8652271a7cec03703cd3e6e192832913953e66229848e9d0704dc0af47198b0614fc2e547158e32179c38a4693802e02b4741468f8d2617943474f978b0e1e842e74f958e7e15fc04e8f030cda092c7c9c8d3102f22c440b4f91892a123404880fa9f1f08ac13a44df89be15ba7c6c65b0d6d3e2e04480c49f130d1419f85ab03793e1e07880189f0b0e9c1d581fe9f070e9418c4f819322071c4f14f7f826e061a7bec5e30bca1ada7b6c561091d3a0613a87411d013c3e0ca8f0f0375204e7b688129ef7183474e4f79826e05927bbc08901f53dd62d6856e9ee702240644f7183a6278a7b7c7450e861eb239ec6f10e2d1ce639c85eb0e793cb619e8f2d11953db646788dc9d1f0654747856e9ec3054c7b04a11942207244c74f6b8b0a3c5a7b4c39f1d853d9e4bb81c11321174e2a98557091906ee2da81ba8ba3174c2a985d0918b2394415c33d106a20aa181c3031047237c46288229ecb18441f6858f09e206a27b1c1cf12ed3d862c781a8845f0974131822f018d3af61d58ebc9ebf26440e48a129ebb25dc0e689e28357064c0d54f5b8b56172a7accf59038e07344af4f5992d207044c147618ec2074c0e78a309eaf3bfc5094f558112031a25cc4b90df13d4e42288b3919222ca7a8c22f003123f647488e7038a23f27a7c39f07793d3631583f49e97158c2474f4980ae0fda7a3c6390bdd1efe40687bf10960fe27a2c13f0a1e130a7a1c19d11cd3d0631c805d03f53cfe03e807f00b204b279ec8c90f953cee79488549e73210c46387c89e6f10bc20a8ae096cf08b414342c9986e0b245b34f3580b2123a269c4d311a2218646288609cef1cfc73b4f33887e3cc601983ea9e5f18b43264f2d91b6209a795c38d076d3ca646388429e4f156c2b684768e9f1cfc3a74d03821e047408d8d029e4b23a40e188f29e470164790c05f091d23ee47d88f102da23a278fc0631e3b01ac2474f158e8e3c5278dc2d706b93c662fb842107a127f626689fc9e2f169c2e54f158de615ba789c22d011e03ea788c70d0ebd3c3e09b8160819f16dc1d7877a8197032c00780ce9e1b162c1eb84769e171d142d787330ef13c2638487030bdd3c0e1b8866d0ea5152e0ca81ba88d716a4781446788ce152c2354f078ae214bc2e34f058afe199c73b4f038e8a1e7c780c3a30ef53bfe0e781c912bd28565088a150f1e277a3b0c973039a277a1e3c5910ec105a63a1875f0ec21bc430585ee82c7058c0088168878b00c430982e303d902061e3833f078901fe040800d00fd3bf602d807e9df700f41f347b980161ee43db4ef99ce621e276bc0011dad3bde1d6877c9deb181c1f24ef3861607f23bbc3a90eed3bc628a84069ddf023c13d80fa9ddb162c23d486d85720c6a3dec7bd10da14ca775c13703151df63a2877c904b22944124ee9807e0062773c60d08de0fb2772c58b0add3b8e46487e6913f231c44f48b58f7e22d2770c615007e0fa276fc877107d3b76378873a9db713344f4480382720d723e0c7c110051fae438814b0f821faa76cc19901253b5e2998ea307a53b56452886c9da718dc31f82889da31614767c45308ed3b363a281ff0c7218f43be4ecb8c7a07f2764c13d03093b1e09b81849cd716247354ec582b2054c00c4ec3845a0a32760c58b09e93afe35a84929d7b16d40ca80f903793aa60c98ea89d771d142d986b50ef53ae631f81fe9d6f0de41e14eb590761f5645e87d49d670dec1e14eb183263a9a44cc8bd11313abe3a187609d5b232441c4eab8c7e07f2431c8db10c5219e467881290cb21fc43347c38f86219274fc1931d3d3aa62c98ea786f206aa752c3771d213a8e41c88c910d539b62c98e6c9d3f165474f47778e8a1dda750c8391192222a74fc38703553a7632d868a91b3236436d4821904223144684e9b845a0a2232ac5e30e6d194e32985e30ca93a6631a873691b3236446d88aa915f05741f184fc8f8b1f144574e979ce6232a74ac37707793a4e05f81aa9d2308b413047f5919e1fd2747c13f0375207e467881e9d1b12d42854e8b8cd2092a744c2b9045a0df41ae4e87919a20c2742c4b30add3a0e0d581a706fe0592440c61107d520164638804906723941db87c78f8e20ca3dac7b511021782740c76f11c2206e458881a9cff09d4455881991b6206273ec137003139ee0ca81bc9cf312dc27b4e778db61d4c45688cd919e23323fdc8db0ff539d647187fd90fe1ff2739c8db11b139c61ba83bc9cdf178444488c7110139b60c980c31cd70e0c0d541a9832606a2734c66106ae15ba733c4570919) (q (ReplayFast.packedGroup 6 0x376c0b38cc71b9a024c15f84411b82110c6ec853102be36947f38d970c56015c67f8027025a13bc198833305860dd40a782e51fde37841fb8fd91e61053e315805719fe009c5cf8d51034a13340ce814f12ce1fa40f888a512c6212407583f709fe0622277c057061e3f5c6f182691fbe140c6ef884510862324463883910d23cc42e18de11bca18143708f2e82bf376c0b38cc71b9a024c15f84411b8214c467f802700ea110c6ec8b9f1ace0154282881d0c560fdc42288491192229441c87e70fde3cc46f089e91aa20b94198833505ee05cc099816502be13bc75349e9804e04d4266819d029520766e68dd91ace14146ed8d970c6607f41868523141514c66e68093057e11046e084431bb22e7c0928da51a3e014440e8d970c56099c0b88d6713d23f5c1988333058614c46a881371d8e062c2d883a1037914c60288029099a3cc46f08ffb07ee211442188471192231c45e87e710d21f7c0a6814f0a6200240e280d49ff713fc2818de30c5e3b727ebc62b05ee0c3c0f98de3101e3f5c7ef49e99a3e01447fd417180a214140d883f702e2211c00488bd0fbe035240ecd1f1bb237345cf86331de607f46b3830d061214140d88523036e262a15fd01300fa00cc0178dc11aa233fc5cf82bf033a37644b584cd034e163c4f442bf9aa233fc5cf819d12d6069c2c785890a8d024e6dc80930be20afc2208dc10bf6377440e901c9fdb03647c1cfb1108d20766dc86330c9a1b8c7f6808113c50afe6dc86510c664072049cdb920320afc0498d66856b163c0d34093856a024c80e417d8c5e1932049c4431bb237345cf863303fa07ec18b8de30a06240403a8a0b02fa0064070823301261a962b2855f0a390ad680e82b519fd0afe15f83139b2e406c6dc42e79f060e941a88286857f406467f8db90c6607f40fd82b51b9a40446e082f700aa110c6ec85051f9a35440178cff004e0e940b58b9f202e0bdc02a85051f9a35441d2816b17422e7c13d82851bbe189415f83f70626211442488c9114a20e43f783d31e6205cc2628de102660b9c0b242358c9a17bc11a86a505190ad68088dc1004e18cc0fd82650ca6194435c86031bba11941e8883f10ee20746d2824307660ad280ccdb9203240766cb901b841236927fcc8391192015c7fc50199b9a00b431981fd03f6404c2218dd92032359c18b8de30a0601dc1d2802d1b7204945058da502fa0ecc00c89e30116029c040828d13521b841548a16a033373480984431bb218cc0fd81fd074a0bdc8088dc1005a05ac02a85051f9a354480c89512036022400c85ad0276147a80dc16b173e347c0db81b1123140660b58b9f024a405e68f81b7202b06c44c85013805a01f27f0cfe11bbd4046319900f888206827e6c029099a04d41e98173106e1fb646387ec82cf3f340b348b5807222d22eec4e909d617746e0500d85ba402616a835ca00f114c2494ff790721334464886b0a6d3fa632c866e9f5f0b940b141bb83763dda778c13502e50afe6b38de30a0e0bdc18e82b9057e3ebc41f883910ee2324460886b0e4a14cc3778ef09f5f3cc41e98ef19bc213147f448c38c6210dc7d748b7897e148245ac47107d1229e2688de08d3718bc21b8ef08bbf18941fa41679bb6059c2ef8ffe8b87170c29a45df8be217542eb863303f607f4326865104ca0bdc35c85df1bc63fd46dc8ef31ace011c4538dc10bf6008c6ee86dd0dc6377c6f287670d36228c03888bd0f99229e21e84331bb200146e645df8c66401a2eec5fd1bc10c560258fde86270c4c18a835c82cf059c6ed40058c5200120b3c1670c0622d46f185df0c621f2432686511b821b7437184370046377c6f28da51bb21d9c110820b1b72365c77981fd1ace0bdc023850700e217743e7882d1185177e0b38dcd0bbe1ca63198ffe8bbf22d46f186290096180c32686b90dba1b8c6ef8de51b4a1d9c110820b1b72365c77981fd03f6359c17b82651f8214244258877114e230434d85df0e5122d63178da50442082c6dc8ff31b2d228645a883e8e7b231c45b41679ffe3fdc450873d1bc61f246e08dd90c6237740fe81fb1fea0bdc1d28db91de60c146b3850702cd1cf63e48dc1004637648048d970092083c6dc90030e79402e3e58070a01318c4803d00703f91f2631884330343181c3284167808e2e845cf802300e21f2c3e488c9118e20e43f68f3107a20f4c0b98de108ca1314266813319fe354401a82e50032059c04581a106b9401e18690059fea36e2801c72300e122867fb86311bba10dc20386531f6e14546f08de30dde22840fd8ffe91431ae413286af1bbe1964311869d1142400646488830bc13fde6e68ff51b723fdc7ffcd971ffb082c6d240058096141400283f69ff720e44648ff9908a3d327fbc04b0c663bcc0fe8d6705ee0c346f18fc10a1200164218849118e22943e487ef00e200140b94ff5844236927f9c30d03f93fc601183d29fdf13fc2828eeb1acd3fb63718de5076a36927f5cfcb0d111cf601183d31e62133439e8de105ca354279ec0ef025d1c9e11a835c8e473cf441c45dd8e4e1774391473d80460f4c79884c51bc2181439e4fe98c0a1c5a7f1c03d1fc53f9e3198ef29fcb006c011801f1aa2370427486071fc710f41f54fe18dc237927efc6290a060fda7eec3af1fb716dc2a54fd99d5a21127ebc82d1099) (ReplayFast.packedGroup 6 0x3f044258877112219146d2817100ba00145d08b9f053a1b1436882b1137a377c6f289e30c720a0c13e83bb110707f4182835c85cf05c400285f10bee0b9a421c19d01411fbe229847a8a67001429987218bb2365a38ec5ad1f3107060e089008d8300cc21f8fbc8d2f00142ecc20d1b4914ce7f18d51000a373430f817100ba21c46f186971bb210642818fdf1096210c4248877118e229444888c110d21fbc29984c5099e13346f08dc10c22176417b830b1de2359a2ecc17100ba21c46f1800503fa17ac31c8ddf0bb2379438883330f461d5c6ee8a168bb31b043b386450bb21c8234bc17100ba373400286970812103c4d846979fc635446e6817100ba21c46f180050c3e3bdc6b381350a123f04422884b1092232443b88a51106224446087ef02e60bdc0fb81fd0c72377c34b8ddf1bc61c747f28a0a9def05c402e88711bc6001430f830b03ee07f431c8ddf1fda13fc28983f71dee211442588c910ee220c44888c10e3a1a5e6f085f50dde191439086970bc11c760b880050c3e3f0c4e98a1f1b821c742fb85e10d2e19127f6c26502e206240c581af002201dc07e80eb1a3e177c4238fb101b93f962d78ef69bbb1aec6ee4fe39b723f860028fd984463692765c3171d953e167c281b69faf1fb44444fc98aca149a753c5ad0a41376e1868cc78c7a07e2517c45309191a4e2c9869290bf233c42f44ed8bee3f1a26fc4ed09bd068630581a082e305c46d249e98c3e0fd24e6c0f30031230e28283f6917718dc20348a989d2150a451c30b1d55225e046856e90e318f47f9417182e2331a3efcddf1bc600143218ba11bca1bac3ba8767157506863ab868882eb1ad477b4171844a00166d28005081205c466381a100be376c4538d510f923704318817510e201f20b8cffd02e11d3603488c28ce313742b7451b890e15ba189c0690a36101a0b8cd9702e2376c0d08631000a10247db8de100d607f41868de30dde0bdc0fd8265080e13fc32986510d721abc3018ddf1bba188c32c869d114622f445d872485f3162c27b4171834205c402f831282e305c40d0806b05f10c4e6ed80050812068431886510c0a37846dc88a70626354224ac52f1401068633880431b9a376c0d08cc700b6017402c8d671b2e347c315874d0c5a18bc6ef8de304da142417f84948e9b36940d08cc7112e376c0028dcd201e37042068dd905ea03f420486510c0637747db8de10bce194c33880591a3e01746cb805b1ace010c5d082670e52377c3708de50e9a1f7c17b833106660dd43ae88a905fe378a454c2f70e6e1ab44df47df84ce03f431581f3101222f43ef88268e53099c3158729114622a445e882d108e20243f183f903e605b406e48978342331c6dc8da50ce201741048d968e53196435f869c8343376c39481a11b991efe4648896892b1efc0f944918922157c24a49c38bfa134438046719b9a001420482f90ce2376420d840d198e26c66e0880b806601f23edc8c70fb5201e45e88a28ce300142048ddb173e36944d882f50ca6229c03e86b91aa20044019802d1b8233fc0ba86190c6618b43178d971bbe378c134867100ae359c096819d101607cc403880f119220b444b88a9107e37743718de50ece1a7a41fc2430bf611947f4480b85ee0cc4199818506ea03ac0d28a2e8ce3015409a82ff0a12202c0f94175800a10246ed86530d7219447db85f10c0637846ee824308ca05d441f8877113619bc33886590e9a3f824d8cda51bb6331c4d886330416365a4d8ccc7034300142088dc11bb610240d048a7805e01f23f3c6070fcd0c4e17882cd138d0be617c831282eb181c6e085f102ea00a41ea4871805a33fa437c79b107316a42e748278362037240ec00902dd20360fd87f181de01fa17ccddb0c6636e40028409200a331c80886511f6e37043018de11bba01f4017802d1aa20bc467f8175059a11944e282f913851fa620486508fcf13a47f145dd91b6209c19e42f98b1611fa049c40900f90016049800500be331c0358ffe82e3331c6cb820f1b7100160498ddb1b9a001402e8d9700b2347c6d282670c56016c6b3810905f205c46ec42f99b4a347c6b381b104ce2e7c22182f889f30e8c3ce83c285f3261417c89b085cf17747998dc0800b376c04980051b2e36941058cc682eb181c30288a71b81001666380671ace1f9c6ec80631a3e05d43198dcd008604142828ba1173e13e417380031aa20014198833303f20b5416e839f04ca0d7413e8ddf1fda177a002c2f7061a00146f147e782ea3f940318d1f00ce359c3198dcd0086041427ccba1173e01c43e7882d109a3f042ef8de31bbe0c34198833303f20dd41cf827d06ba0b5415e8d510e7613fc17342f9875606da173c01f09f201c20bacdcd0fce01746cb862b1b72016c6b382f900b2347c02187e91bb2141417383f700e6212c4248877114a20343f781f302ea034c48047e980ba016402d844305cf365c6dc8d6705f2347c4e68da504ce0b9c4d847e79b723fd466345c38c06196c36e868c8a630f4c27ec5d507e913e63e7882d109a0fca277cfc902dd059e2fe84d107a5024e0498167198e03f403b802d19fe04546d2409382ce331c6ed8093087627ba15fc4f90aaa13f20afc4cd005214cc435886f119221dc41c88c107a61764392414f826a13340b985330fe220b443840939202))) (q (q (ReplayFast.packedGroup 6 0x3ec47a64dc99bf210846e44dc79bea10846e34da590163fd2464c0051b4a23247658d211fca104c68e4da59b4a230601988c09ba718bc32848c9800a39a481088c900fe03f46d280330c0e0fa422d8fd7200a04b44418dd3082636646f487291bd618b43284dd3836201340028d951fce374c13386cd01ba12b43f1885ca0470eac0db50219b4a407e019805f00f940761bc81a8a0370e840db50199aba35ac1068d5ea02f0e9c0db50118576050a802cda70826368a7ffc4d115253ff66b2840b1ac53fee7d8800a9feb35ac2108d629e87216441d4a49836217045244da59b4a017c45e8f431b8610846f34ff38b5606e27f7c1b10b8235a27f6c60d0fdd3f9e2e08dce910313c44404fe580be22f27f1c62d09213f86248862d201d3f662db81be9faf35a42098d649f9b35ac20a8d649f6b06c46b54fa58b6a06e27d0c1b11ab913f627e83d09f2b34742058d1a9cd3016c7de8011119d36de7348db69f0b37446ca820d1b453d3640481f29d2b3a546e884211b7d33ee680842119f53d0e215841f1b893c4676b87de9e1736f420a8db69e0b348c20a8d1c9e07368c20a8da89e03348c2108d1a9dfb366c2108d929def187c3698eef87ea3b5e79d84ae9d9734842158d229d931b4c3638df49d73118478c4e95882a102c6e24e938c1a0fa2745c6d30d9a37ca744c137119d39ae2ae8565091d39a66d182231ba1378e1118da69bbf029400c4dd9826e3dfc0c583a71b9b16ac73d47d78106067401280a103b220043eb48c99192373c20a8de69b8337046d482091b35370610882231b1d36e631c81fa9b4b36946e7840b1b85369620f84131b7d365e2c18fa29acf169c7cc4d5185ee062268fc5b5075e39ea4efcd55082a353a4b9c9df131a070c4b949eb92ea07444f048db916a284a467c18703160e9c2da8e7a919310ac2098dd0918f18fc20348bf8216048468b48bd8c62101a45acf170b4e22d219ac06706691ca6027872891631cfc78248af832a3e1220dc41b13d522961b88f94910f1d24734488586e23a2a41fc6bf107d21fe39f8f0290fb1d0c78848778b1622ba41ac5931d251d5639f8754833f063c0cf41b5832206d23b5c7410ed51dc63a087708edb1d043b647698e821da23a8c73f0ea11d4e39f87528edf1d043b744ed884a13b23fcc8350ff11eee43f87ba90a721fc43e482d90fe214a3f1c82d0fc51f6641687d88f9f20b43e7484b90ee212a428c8b110a11f9645887e4909f233c427455191b6154243ac8a5117d2006452880090b322f442c47d391921f4a3d9c8c70f65178644385e090e722142f0455190e615423ddc8750aa1002e3dd800a8f671ecc0054cff8bda1a2a15ac1930569177e02885de974316247ad4b9f8a723e9218ac41b062912e63a384b8901b1d147d047df80ae3d321e3c743078d1ede1cf8e948ef71d14780477980c63bba3bac1931cd5050e0cb81428df31d1c37c47638e8a1dd23afc7450ef11d763a2877a834b064c0d241a78326069a0d6c193035919863a486608a271d0c3af43138e861d720dcc195037106fe0ca81be836f06540db42818e861d8a13dc0671d9505d62d9817484c718ec18941bd80ce3f9a0b8c3a91e15033e3a280ce81c301ac75c4005974200140b88b9f01c2016c1318dcd037a014402b8d1f1b2e144c6d282231b720c2c0fb80eb050209ec764869706b9144e3db82631b9a06f402b8d9702e2038402d8ecb00a2347c0028643173e3bf403b800f006600bc01684451aa233fc289880d050a377c6d286c504461f7c6dc830b06660eec0d281151e8520360fb818301f51ede1318dcd037a015c6cb80511a3e05c4070805b000a20343db8334901b098c6e681bd00ae365c0b880e100b6001403b801103161ede1858e888d2f0cc41ba8332866b062407581f685cf1f6c41b42dd81be0062131c6971b2e001407088a31d11097e12f834304c5053e2ab849281c33f8c0b882e700ba359c0708dd9029e06f431f843903f6229c03e807f04ca1fc46a8801b005a03f468f813519fe020c06c87dd11921edc7da414f82e203846ec82e700ba359c02a804d1b9a347c31f8439101903860028d6701c2013468f82e702e2017402a8dcd0c7e07ec5d08b9f1d560c14184827b06ba0bdc2ec8de30a0e1fc42048435029e37046a885f71dae0b74262816306f20cd20a7c0050c3a05c4204843502be3702070cd6702e20b9c2ec8de30a0e06f475582f700ba18fc0fd80051dee102421a8dc1029e354401780770c3a17dc0708d1f173e06c47c2899081c305c4173805d1ace001414280e11b4a377c00c86c5026619147eb8172901f1aec322433d8aa20cf440788749def06f477b817100be0014453807d1aa200cc6e085f7084a3f3277bc17109fe141c7dd8de29d8f09641ae4e899fb236e2276c02909d9379600b80c49bc310e44f74ddd887214547dd49b18aa622d62ab848e9107183445a4829874a3a22407c87f10511c8602e8f410c7209f414188828bb301744384533905a203a158c7730e7106f600285d91b9a0ac46ec81710a6600bc5cf8d9700ba3f846dc887100ee378c2818a0b0a460c2c09b8eeb1d8e07dc00c85b101be0eac0de42b182e214cc01780051b9a0ac4204872102e2230602e807c85630ac4173c6971b2d0ac61738171000a187c02e8fe11b7221c477b8de31ace) (ReplayFast.packedGroup 6 0x215c42a88591d5a1f6c44682230aa217dc40484ed0c8a18742ea88a30bb235c45de8bc1009a13ba2eacd4d0a6e3a246b045519b6a14dc4518d628a6f0134413445d88ba37442218dce88bb10e421d8de681b7036c6d184ad0872369a06dc005095a05bc02e8409171e2e2c6d1843b086a18fc7558da91b4207ec17b8ebd1e861f640178f7f00ee357c096804d012a13ba050c05d081210ec21a863f1a0237140fd8083004e11841328ebd0952028442a819d0fb6355406d8f7f1f690fce30d86c3095e215442c889f111a1a742eb864482ef11742a8416f800a22fc0b78d15095a0fcc6908d17088605da29ac3a3078514c61d083c287e70014256840902de345468b83f31a3a14c42e08f108a631b4c36686c71a46349479d8d2687e7345c21d8177841a348a0b7c16f00a200142568409021605dc6c785351b36110c2208d991b26170429b84af10ae215475687db1e520fd41f985d50a0a357402d8d9900a214c40d780d700060f4c2668e891a9114c66cc8f7f0a62352229bc0050d9a1b1c6ce8f3b1b3d14d602884090c3e1b4c1fa8845108e3ab47d88859095e16e42e08d99087e364c2fb8541098a0f4c001802901ae35240d785351f4105de002810b02de014425684090c561f7c423884d1f6214cc0bb8443088214dc13380dd0ee620140d88d68900b01443ef884d0a6618ac13388471f621dcc06e8859130a1b34363880503623cec6b64805836235ba29bc7df109a14cc4238fb10216369c6d085c11cd2117c6d585371abe14140d88ea28a6f18ac028877304da3cec6d64177895a10240b780050fbe213429988471f6218ac085805102ee099c06e8773041a3ed20bbc4ad081205bc00285371b4e10fc0bb8da08ee7354406e41779b5217dc3ef8f29111221247d488471f622114756862b0216191442e86b90d861b3c6d58dad1b66196c0d08d4b02ee406402d8e8882ef1b0c6d680510362037406b826503e200240bb85091b6218d43b941a180520f441e9845b09a206846d745379b5212b4204816f000a1f7c4248ed5108e216408583ef0a5217042228e69095e00cc22d86c91b5618341f684c50a6d1f762fd8083004e090c0518eb507a11f4e133810d009e020c013846101b21f743ed87d310aa028c15484aa82df12b42048005021605bc6c78d951d72170421d805f086a366c6c986d3095e215c42a885b1d5a1f6c40084ed1a923a246ae8fa1009a037414c81d6898f00147f384c71bb23dfc75e89b8898f36fc6e780051fce353c45a8f0513f905be256816f088610ec6d18267000a3f9c2638d65036220147f98990900b263481189b8898f12b40b784430876368c13380051fce042c02d843b088236fc2218dcf0812131c7448d4e898f013c402416f895a05bc78c84391f0905be25684091f0a017c21a8869009e0014085886b028a00bc03b812d012a05bc133820d17562ebc6b58fb51b8a22a4263416f809e2e3c5c58d5f02de3682454c7db01b921ae2e0804f02163d0c133820d1f6a37146aa80dd099a22a2434c005095a102402d84351d121704027810b1e86099c1068dc51aaa201626680290a6e21ac4348ead0fb620141e980dd0baa35460d78d5103e53d0e6d08da90fb2352a79dc62d0c061b743264f199b4e3c2e1068de69e0b26c473584f4922f3e9445a89169e07117c78c4f018b8a12ba77ecf191d973d0c2554eb99b2a10e46cc49df9d7210e44ef4eb99b9e10d46e14ea39f4a262a74ac5371d460f3a734c7df1e7612a2298c029099a14dc43588691d5a3ca42984dc98052042c0418461108513be0d8810b098e1f6c3f684ee9b8f14a46b281b11f4a22d44c64dc1868606aa6d2c5f50c8921762f986c90c89160630683ec8a6b016c7bf4501860e062a0b7c1b1098e1f6c3f680d701ba00240f8816e898f17043ff885510d2075c0ea84a90a6e14d41b28581033e117426385011b491f662e08cfc814312a405087d910b91fae3f585369b4b15443f94cfd9fee13b267dc5051415277e21f8dbe8ee71ae436786b70ee636ca4c2c5c1095d23262db8e7a91531f8476a853685cf036417383ce912701f4016812c9013009c75c44ad895a27ba3f1cfa513091a7e3f18892895b001434f84ad1a2a0174463880b1f2912b6734869f1a262324002805310123f9468e8f950c56181c1f4845b00fe03f46e985450ca634a42dc86b90a120fe479d84ac90133c1480f8f008d3f1a7c02e807d005a04b403f47299ff6036234fc07f01fa1ca467d88c91cd200142a285b91fe622a4205869f10123f846c94809800a102c32981b11fc23684133880887d300cc30383e88d3f014432986b91ffa35740198607201e18ac1f48dd30c5a116c6b88d6f095a09b442a88051e52227c0f983f90e3e1a7a454c8c90e5215147348ff319f635946ca8da304ce06c4329880992fe1abc248472999f6001473488c91b823c2c7e681b100fe03f46d28dc7009a3a547e188a919fa220c7818f8504ce083406e8df31f621ca442388091bea0fe40f9850905ee37246fc48a98362013474a808301ae1f844008545115216e44ef819d03a9372631a8697066222a439d86f505e5371e310862b1ba136966ca84151b3533f6680841519f933ee734800500be3eec45e88bb080e18646d2804d00fa01fc019802d01fa3bf467d80831b8e09b46e480d905fe)) (q (ReplayFast.packedGroup 6 0x45448f44e58952351c02c80951c6213942788e53086a10ec7248e5f1caa0c443698461128a1b9c10681d71c2d13c672b8d890952351c272840907de0154282852309e2397c30f84ef1f9e0fda278c0950882392472a831108c2250a277c0591c62088c10682191c72385c6fe81d7078a398473186c51b49139608a8e30899318cc30481fd03f607b441481ea895f18540f644ad88c223da254ce310202240223fc377077a0d2c130400b8faa002a23cc61503d51176085898487e7016c03b43bb8b82042c0d8816b0a520fbc48b43b3899a3fe41e9435f8b6a152a19ec41f1ca90cae0928076862f0834718431188f2155c23f42e78c7e03bc0fd42c792a22554295894c850b1a14373427b850a18e40ff41d7850a36e20d9c01902f203ea0b7c4e50ce1002600488bf0009057e02a88c2801300240d98d1d02be344c0b78cfb1a4105be00284ad02de00240d98d1d02be344c02a8409088610fc6918d1b0c3e17dc0eb8d190bb234a47e08f291112345c369864484b31c8424841d7801212b42218d230446345a0afc009036634740b7805d095a00140af8d210886348c12c81b30921057e13d8d290c52017420485c10a06075c6918633088207f468d82f7140e057c6ec8d1083af09ec69485030b8218a402e81d704b318e40fe8d170616088c68c41d79a4e1b0c76b83f0836705bc02e863f001212b421a8d1b0876348c21c8d21081200142e082591a2607ec13281d70d5e345c36981b31411096602e8d211d1233f468841b38a0e088c0d98d2883af001469085c107e6349a0d9c8711a310686041802708c20b9a06ec39d077d035e0138461014312ac42b88551d5a3ca427e40878c8a1c9443a888e810b15742b2849280130014085816f0012176422e80a100a201742568409010a110c31981bd1bde07ec6b4826501b902160b780090bb211740508051000a01742568409010a10fc04380d70c723d040fe82650616068477b8df901ba35aa0d0c0511b62357c06ec5371f063f0206bc05101ae0c5c764861f1ddd035e6d48da11b5a187c2fb86c31fa2177a043c4ad087e00240508051000a0fbc0b784090b8a021c6fd8dcb1b66187c2fb86d31fa20fd2043c5b909223d0435a86af0f521ebc3a183bb0e42158c2b6848e810b014400283ef081211146f3861f07ea211c7948859111221746f4860d010a37c43678f00810b001430f805107ea3ca4444885d1bd2211c40388591b4e1b4c32284ab0bae17d422d8ded0eae02146f5865b0dbe1a22042c26b0d390026002810b08ba028400283ef02de0174256840901ae110c3198dbb03f600246d383b3092202146f885d101021b543578a86810b18cc0fd827d03fa0e941328ba9174a014437080871bde18a41fa88471f62216429b84af095235a4366845b062237a4042835c810f18cc13d85511ad10216301865b0eb61a22004c16f00ba035c31981fd05ee07ec1d2826508ba12b422184411b8636ec5d48ba7174a2e8c0508051000a0fbc20485bb0b7a369c1d9849104fa0684422884710923b8c7d888250a6e037406c8d69035e06cc0e280030012021c04283111efe0cac1ae8d5306be052c16384c906790686319805107ea18a46f7827b115e3fbc4c840db805a01da06bc45d01420144002816f00ba12b420481a11bce2ec45d68dbd087e371406b8da90766036c03b812d062e18e40fd81fd04ca0e9413e81d704f60c446fc835d0c520fd44238859095e12a435c8e8b0daa116c12c8dfb0eb61a3a0ebcd6b1f6a14dc0eb88010fc10c5e6fa8ec91dae177a06dc02d005e34046aa84610fad035e22e8de7014201440b7805d095a10246d480d707ea186431481fd1bf20c5c7da88af1321035e1d980050b8a37ec256843f1b8a2eb45d8805102de0174422884710923b8c7d8882501b61a5431c80d703f607f413283a504fa0bdc29b80dd01b235ac0d781c500120c447bf832b06ba355416182cd029637dc26287590e29068622e80a100a200140b7805d095a102430f83f5108a211c7948ead1f62222442e84ef0bee191435c86d30d861b3c6d58db31b5a18e432d81fb034209946a5853701ba357c0d78f7e81af0174001802901b2035c13281af036207ec31c8d6f1efe355a277c4f1087e13ba278cdb504463682277cde31b75131e27883ec88bb02841f780050a52170446d40db87de1242050c4ad0142277c22e80db098e001436985f7021a05bc02e840909de17646eb861d0c8a22243ed87ed092218e47a081fd04ca0bdc1858d65009a06c406ac81d01a913be3218db68117197c0458238898f00140b784ad0c7e10e436985f7021a017420482231b76228c2ec8d6903f637bc132861d0a6e1a7c32240a182de017427780db000a17040508dd10c66131c6b28551915e4052263c0db09de001425685c1014205bc6e8863300ba07ec13284410a52131a050c005021a05bc02e84ad087610d431f8dc51d5607ec1d28ebd014200b420480050aa23ed44c84551975a2ec41888f7f119e355400b8133099a00a43f58e950336116c22f80cd1be6094c76344ef895a05bc00280db021a190c36984ef00ba10246db85d91bae187400285291fce12bc6e3885510b20c2c44f888d03fa07dc322863904ca175c34e8dd489df001406d86d3021a05bc02e84ad081210d431f8eab03f60bdc13285c1095e) (ReplayFast.packedGroup 6 0x16943eb47e386d215e404f87e18292067a3ecc0eb1b991f5e29c85cc8fa7219447147d1905a23523e6cd430362360a3e5c0b703551ece12d877384621a223adc4f3007a3a4a3acc39d065a39c2390c03b03cd1b5630481e88d9f1624758427b8b1206aa0edc43b1fc9010e0308e7c804b018c13d40218042010c0eb80251c2d075e03181d6804b00940ed8cf88ce317b438b4511942e28743c08a1e803f007c2138fc6862f185428840219c62008470b8025041633e2010c02519f2010c7188021062e397c10b86711bf913f601d84fc8d3f16c473d46718c123cba2efc0671de5132601d861305d207b2141c93d07f6253a13ec03907cd053630a803f07d9008635c802519f2351c71880430c7219c472f86e11caa399434f8e39004207ec356814d042e37f20a6ccab1952010c31c81fd060a07ec141827d06ba39540128cf91a8e38c408386090992177c16d80371c920c440f48d0d02560ddc1c28461129625243c2893480431a7c71c81bd1b1200840128cf9020e0114006806b1ca6105c10b8dfd0c1213f40f680711ab60b0c17187cb0f9a04d47318ee310b2053425584c509a2116c1f68e488d3f00941108cf88ce300941128cf88cbf08e41ae464f8cbe08e22f2c5ed0bca1c5a288c03f07d51436288850d0add1896127835c8bbf00fc26445d5807a220228dc4830a35154642c87cc8043009467c801b0042007c6fe8d5b09fb1824278c2e103d913be30083d089cb0ae418e4445826e152a1f4c60704ab10f432840d58c6210cc7db40439cc2009467c8043062e397c12a83e91a1a00dc06a43e9862e397c00d802519f238c41058221042e044470b8e391bfa06f401f8d891c92011c03887cd10b239540128cf902221b1c23084aa877718c421b865087671ae4326433d8c66194212ac2551ca6009467c87c91c92108c72a4317804a33e41128e30861318fc0fd42598c4a012c00e8113009a0fd212ac02519f2105c72a4043804a33e402180d59bfa085c7184043804a33e406a8e390086385c0edc20b1c6103560128cf9044238c2021ce611c6239540128cf9195632a408f82251cbe182426481ed008601ac03182e11ca6351c6ad8417003e177c026cf3900e100966558ca91c62009406a8e39009a00b40ed84390886397c10c820d1bfa385c02e8077024a096416d84e483b701340168e3100fa017c02e80591c2e08041068dfd1cbe18247f18650809b3954012804d006610fc79f404d9c62343408c81db1b123924013846104aa0c246a38083009a0c5c02f805d1ca6385c20587d2862f076c6c48d0d1c62229c03e8d5b006204d46fe823f0f661f44051430980b201f401885d51bf909560128e31081210e42218e531cbe015436980a083b734340128e310d8239240ed84090886395472f811908c220243698eca83b738c47de803109fa37f20d0c12500f1035671880d50412385a0a5c61303d9035671880d5042a37f206ace31195232ac0ed82231cbd009671883b31cbe0eec01283e9086a392472b80d51bfa00c4655814b1952068470b8eab00be18fc0fd882903d6184c73184cb05c20afc50041a187660c5c72f414b804a0fa421a8e491cae03546fe803103da184c73184cb0766397c2f181e71c62395419e814b00be03f46558ca90446083471c8e1711463aac0fd82e71b120c141848265045a351c026835d04aa068468643e9804a017c06a8dfd07a700c403e43b3804a03546fe8609087618c4328414b804a017c06a8dfd012700c404940259cae394c012814b1ca6395c2a88e55195232ac06a8dfd03b6385c30480251ca60cf407e8e571c62170478886b90d8e193c3168e6083b700c402e84c883ab18240f5414b9cbe10644f740259ca6009419e807301aa37f40188e31195632a422284c90c12385c0f6814b041238e20a5c0251c92102406a8dfd1cae0f141708e631ab617f401483b2804b0cf407e8e571caa00946a380510b820f4a012c4411cbe187c7188e550da603546fe8031067a18540f581ed06fa01cc20480fd1cae049468682611ea213bc09985c1111622244468ee31e5221640af84b11b12116c09b83ed1ab613140ce80250295035671880d503aa110427841d59cae0cf41f480d5024a076c12f8e311a1a08fc0ea43e99c620fa427e8d888a6f12dc7ba43e99a8e0354019833d01fa395c0b5804d1caa17041e985371cbe181c1f483eb0b1619c42098e531fca12dc753467182d63e9478b8a488a6f0cf407e80d51a8e013472a8e570b820f4c0d8816b08561f8a1e9ce31081210d42208e531dee397a0eace55133e10ac2098e5f1ca6181c1f485250b161fba06ac5371b12392471882011c2e017410c8e5f0c6607f417b81fb04ca085471c802b0c020cf472a80d51a8e04942ea40d59cae170420f833d01fa06c406a87ff106e07547e383d31e62066c6ad84c51f5e398a06ac04d0fb61fb406a45d78aba172a2eace4903b638c4686825f0622171611f85bd88c2268229bc4fd1c610cf629b833c8aa3104c72a45379c6213f46fe803107e513f610c8201042a397c70b81bd1c7113c610c8e5e8777088c71c433d8776394c19e8d0d00be036a272c25503cd0eee2728e571b12351c1dd8e5489cb0cf4686802d00b201da254c02d00f10cf672b84a91a8e139402c80951c6201ec01980311c9237f412f823f067a)))) (q (q (ReplayFast.packedGroup 6 0x368c27d820b17a22d3c5f4846509a2297234ec20b17990bd611080d50c5a0444121834506ae09841a681d703f61a7430482f50fd317b411a47dd88ca1f7234ec1d700da0d141ab82610ada156c23d812b000a118c49042f583ae18b40cb81991dd218247a381df1676307c23287e90fb9077e1a9856910e20bd206ac34506ae09842b68563069a156c1a98569110e295c14481df042e089411087c101aa2edc64c869d18691f061a98569160e2c8c589869d8c1218cc438869c81ab156c2b68dab0ac615a44438357069a295c14481df042e089411080d508fa0a341a28261022236c412180ef12411afe44d8edf07a11a762f782f59b461be206ac3530ad200fc5838bad172618cc30388710bde1be47db80d508122e6c12c800483bf0d5c1a68a570512156c2b1856d0ad2221c6d5835303be0bd41e48dcb043208545758ad70c66181c43885ef0df2035424642f583be2afc121834506ae09841a68a57051a15b42ad847d15b611940778dcf1241077e1ab834d14ae0a340778dab006236942ad856d006611f41a2835704c20d3452b828916ca064c2b1856903be372c58a8219042a311c60f85d9037a0bd462a8b75188614842838a2b14be026c49241df86ae0d3452b8dab006236942ad856d006611f4017828904ca006c1a2826103be2c1c2328921023200120efc6bf042a36c42fd8659032628a433788951136227444f8edf0f821a741ea81df0c32188c0a481fd16ae0c345b44b658ada064c2ad8b2b15e6090c019802f08fa313c5b284651b7d373e55f811915c5372e6e5803f00662b2a6e5cadb00622e5a6e3c11f02222c6a6e1c30b1f5936de6e18c4e970f2c542118b1a94af36dc52b8b87068a0d5c1308da50ada156c23d80051b73118c4d04a5794ae36dc6d78217043207ec3198aea970f295c6db8b07042e2afa52bcdb714ae2c1c10c8201164636ec5854a578ab615b46d5803308fa0d141ab82611b6e371c6d280330d7e372c5cb846514ae29841348db9170d372e0198219040226842328c471b762f426e3cda5165615b42ad8dc7007a2d9423d8c7b08c6064c6df4dc7965615b42ad847d189e371623289a09b87108c63d4db79b560d141ab82610ada065c0c9855b03323ba401d847d1b6e313c5958b6508ca090c6dfc19d145136ee31981fa9b6f156c2b68199032e3ba423e8dab0062006c1a2835704c236dc55f820b161607ec3198225164536de35f82431b6e11942fd883f14ae298444d82691dbe0f446dc8acf08462f5a6dcc1fb0c661b9a6dbcadb04162f440fd8633044a311a6dac42f187d36ce28a831c9b4b36cc6d28b269b6708fc1218bb29b6336c4231845f162936c658d8465187d36be6d78201042e2b3a6d7cb8704162b2a6d6cdad043208345c34dad975a08045ef4dab832e066400c4da584822c1a43ec58d070221f2511c1d31445368e17181e89b4314bc49f4d9f8cea19f42f74d9d9d3e00d46a54d9587b6113a6c4c1d111cd360e0bd8181003135c62918527096e151a119c233051935be33d86730bdd35b6382870b0bdd35ae1d385b10306152a542c5990b362a1238bc5eb0bc61c5a6b4ce9f0b2a0e1c0d4803507da3d9433d82809acb0e9c0bf81b68bab114c23a86110baa0fac126c0bf035909261268339049124562d68fc9092d242e48581c51229288e0e781c9144533ce7208cf30822392a6b1c0e9080612426b0c50d091d357e1c38512995716546554d4b8b2a352a6abc3630526355a6aec61303dd0a3e35a828b851e0d2c1454d5b81de1abc146487f8ae6220443f4d578456092a6aac1b10a15354e78a84c29aa303440944d4f81723a7a6a6c5870b521e5c2e74d4b870e06a25d3c587174d069e05c81a69a43161c69048a584560a544524d4988063e626a3c37b0f4a0f0a689c5a307361c7c6894d4380c607da694ceab092123465d188d09a4f1a64692c39b0b461dba691c2c50bb921d622c8ed88ff3127c43a47e38c1e07aa3aac36f0fc61bf43fc88d70ea919c630586710d1934863d28eae9a3b17ac7ea4d1b8afe1d4a68cc5891071345e14b88a89a2b161c3d28fa29a2705b43b88e75036920e63cf88389a23019c0fb4d0d8b123e8a3ebc5830fad1536234854d0b8d3406309860f050133f605c8ea899f7127c2e34cf984560a5c12547558cda15fc3aa4cab870e3aba654c57f10fd2f062298474977b1bf44104baf8d5e2eae0778492880b10142484ba78f423e8a5d1c86109ad2e3e0b5850a933f11644cf4b8b8cfe19dc2f74a87871e1db2524c36d0dfa1d42435c8750db6153443588ac940f1a64458491f870a247a4fec5850b9526e605989b893bf1a643b749b9814e00624cfc0e31db1263630683ea930b1e6c2e849558b521e5c2e6482186da20843a8491f8b0e247a4a8c63903f1253e031828c922f0e0c48b493d8976050a49ac2051c0d247e3d0888e922f16243e548db8c1e07b246cc3771049230e1bb8804917f02dc74f430183e20c02457c063003122a634c887490d31624434488f8d063aba440c8d510a6171a43ac8d90edd21ae427846890d31e9c7d148659f26091a42dc37b10091f661d587d8908f3c5438b482190420b42414c2f3104f0d4412e482587461e7c1e1481d82b606a2403c76718b120161cf83c289b7136c2b748018b1240723f6c71f0ed91fae15b85dc8faf) (q (ReplayFast.packedGroup 6 0x106c31f82350812112c20d87c9046a158c2b6847d0ab611dc00f8345069a1d741df81ff15c62bcc56d8ad715fa107c23083b515ce29fc34d844283ff0d342b1875d0ada124c31f8dc71b6e10b434d831d03fe03bc2828423184a321427e8c808a0b307c62c8c5509fb0ed43b38938885b10b4621842318dd10b6213842d187d11f65c38abe846b1f2400f800713de10dc23e84fd0dc614142b6855b08ee08842ad85630b92309460f8c391852118411a450584422c4a27ec41b0c7e001c301864c88fb15b42ad87c908ee001c00f8abf15c62bcc56d86c708c211f455344ed84b61a3a23ecad7068a0d343718afd077e0ed453e431d869a0d4c34d874d0639112e371864a88871d9c57c441b88862b3c5718abf0836001c301801f0ada0d5c0cb834d0ab615a40cc82091b5e2b5c77484fd077611dc56d8ac709ea2b9c23084cd1e760a24579826914d5110e003841b0c06007c2b681970ab615a40cc8dc7041608846d78b0b17ae2f3477484fd077611dc5e884f5169e2f6c23084cd0262250220dc0d5003e2bac1058bde867b088461642f5842e08845c940d581aa065c0cc82f51dd20cf42148db4867b2b8c2108ada85eb007c112807481ab007c112833d15e6007c36280d515b62afc17a8ae2876715b42b1848c867b001c19e86df01aa2b6c55f8643003e15b42ad8ae308ee1b4c2308119152a2514224848902550cf655f80d515b6007c57e8ae30da20bd6404846102323b2a06ac01f032e0664774807584322b2a026c65b1e8d007e00f8c05009a2fc403a822715a501d600f8c05009a2fc40cb8199003200c410e8b8c809b013400f8c05032e065403a8187030a0c3c2b4852901aa3e9c4f7407580ea36aa06ac42b17f901d6026801f180a2c3c03a8bc9040e084c5c6803115a501d65b88c0501aa00cc01785d900ea2fd45a98c17107a109426685070f79035606a8bf9180a14a42b1856915a60bd44388521089e231a17ac03f02bf087c5c640d580362dc42948c050326158c2b483ef0c3e1064282815f00aa147c422884d1d5a1f3c03a8ad3083625c4038844b07b6026c4f94075806600bc5fa84ed16a5013600f8c05161e06546d5807517f2187c0268ad3006600c45fa8b8d081e08741038bf117922ff42ec88091b86305c41b8b711e5201547df404d844e10741098bf1179221c460b804b003606540878dc316e201347e040759b56006c00f8c05161e01d417a8ad280eb01d46d58c01003e3014003856d06ae0d142b1834d0ab600cc018843904b62e341038bc90c7e01fc0fd87f11ab6035424942f5832e066410f8227171a2fc4774804917ea10a45fe88090226400a12ac197032a145c0c340759b56007c60280070c1a183c30580748093012c024804717f22f244518b7080eb2e345fa8c13068a156c1a98569043e2b4c0178b5309f60bcc26882cf1389007e0cb81990032007c5fa8075000e2c3c5fe8f2708c20794301864d17fa30042b1855b0dc6306c2e482358b7e2a9203ac07515a6007c5fa8b0f000e15b42b18bfd0226108c11a843717f2012c12a862d0919095630183b301ad08d6003860303ca19420f4c767152d07962b685630c5a18c42464075800e007c03a8c0108862fd43018bfd07762fe420589ee813317a4348407597ea00c40178b53068a0d5c12d8b0f0326156c2b48529099a13d45fe8f2708c2107c11a8a371526026403a894081ab196c23b868c803f001c301803f006600f45c68ad316a6158c2b4821b040a2fc45e48871037a18cc0fe8c1716e20bdc0238255180214842838ef11f52212418a8bf9086622f2003c357068a09846d580d518162c3c0038bf5007e00cc5c68ad3003e087c1028c051792181c21e833c803f00cc5698c01007e2e3412285630ad2087c10d8205180a2fc45e48871037a305c2908b710a0e2692003c0d5161e302c6d5801b068a0d5c130856d0326156c2b483c90bf6119423e82f5048a2e34018803b15a62d4c0038c0109ea109c00f84cd108228dc3e7809900e225040258049008a2fe45e482e7166d001e01d8b5300622b4c1e4801b0326156c2b481e50b7a0f4441d88410faa1f3c0f48613182613ec2688a370132001a2dec42317f907960188ad303ca16f42148411180a0eec5fc45bd80762d4c0188ad300360f4441d88410faa1f3c087800780e2001c42142f58ab615b41e4847d01aa2c3c6058465068a0d5c1308a62846b064c514802f033a2d4a0efc11908c2248206ac0d5068a0d5c1308dab05ea312c0ef8aef006236942ad856d08fa2c9c2de8c7683bf03541a2835704c2077c1128c9483bf085c5d986090ada0d5c1a6820b04422f8c618863303f6077c2f7866103ae08d217ac03f00662ecc088c21715dd028e0418101014503561a2835704c236ac06a8111048615b42ad82f508f62b8c231811911390bd60888243032600cc01782f516b606744b042f58ab615b4019847d04863712088c56d0ab62afc019803108fa369434e40d58222035417a8225164618b4591834506ae09841a6820b042e08845858b070f8207ec30487e885eb082c0eb8b0a822315b42ad847b05ea0444121806d068a0d5c130889b113b04c4490489b88c6089463942f5842e0bd234ecdb114c50bd617a806d1b5e090c6d5834506ae09842b681970ab615a40cc8ee90076182423e82210d3a) (ReplayFast.packedGroup 6 0xece57c8ac90ac615a429084fd15cd0bd60cc8505085a2e3417a863303fe2f140de8b6d0c06158c1a685691e7611f45db875d177e0ecc1dd852109fa2e920ffc60303fd10b631986030436085c5f88f3b08fa07fc216447d86ae0d346ed894f10e110b61a685631e761d7460d8c0f037a2dc4319860306a615a460b842d0aa2188c3b38bf918261be428486ef0bfe22e432b85ee885b306c1a685630ebe154460b81bd16e2180c2ad856900d60eec216800b1802148401c803517fa11f428385bf0b9213cc5554551982e06f45b886330c06158c2b4864d1f6e1b7460783b3086e300429084fd8a0e13f2282cdaf17922e341028ad289fb1d9c559444b9142270a0ccc199089512b6307825703d511f65a984cd17e9116e092800a8897002c0168daa88773d6421d44438c060eea21dcf2511cd106e0ca8193063b3d5c47e41998ada158c791411186ae0d140c98199018e032c01b825c800f15b42b18111091e0c740038b27083600e40cb819900be006218ec111063a001c5938357068a097409783b4885b065c0cc806b0031106e18e855b0ada11d40888007164e106c0978357068a064c0cc802d04ba033220dc31d000e2c9c1ab8345079f09741da411198160c745d98007164e0d5c1a2825d076a049408843b58ada064c2ad81990196031401c8474863b001c5938197033200dc00c83b50ada158c2478c0b00b22bbc18e820b17c50efe068848e876b017c57783b5063b15b42b18f1f000e2c9c184c0371b55001e04a8007168a0efc184831d15dd0efe5f1806300150c260038b45012a0c22003c3bf15de03442b680950ac6123c02f8006877f03442b680950ac60ed478e800a876b2f8c18ec20b18150c2602c80068507105c4f7410f8c8a3a8440440d5821e035400580650765099e602841d17f108d60358308828f21c4290410f812e035606a86dd001615b42b1810f003e3c74051410f8ada158c79040d58dba002c0318059003e028e0518bc9044a2f7a051c20b0426301204bc56d0ac6124a00fcad3068a0d5c00f8261157e2bbc121856d0ab62b8c23d8db8803f025c005801f1586019405140978016007c5618063008f2b3c569820d15d5007e005804715be01a45648ad300d62b3c133834d01a20d5c143801e808f034411a401f81a2006c0ca81270362244200dc00b00362c3c08780ff15a6016459b401b823604540848abf00b22c02005c0070036011c0058f3b18e5002e00581970332025c02381df003d011e00f8283000e011c00582e700363cec0eb8147032e066400c8031005e0354404883b0faa08645998dc91695035601880d48507001c2b6855b00160b9c23b801b1e76007c0a38357032e0d140cc8c4708c20064018825b175a08fc53141478036001c0a3801f0016065c0cc809704322c1a00dc31d0016007c0cb8199003631cc00c803103bf0864002401b8016065c0cc8097003e002c023831d003615b42ad82e708ee0d5c1a2834d04b60ecc184828d077e035407781de81ab311c10c8b96803703541da82e70506006c2108b23047e2eb200dc2e70506065c0cc801900360efc08c823f08c22eb47648efc877f2c1c10c8b22863b15b40058047000e158c3018633063a12321dacb1b047e0012141c283162907fe371864c808f07fc00f8dad008e001c00f800b03fe36b40f2860307660c7621d865085cf065c0cc82e6808f001c1a2835703fe096c02342e780660062141c23f172d08d62b683ef1e9507fe06a800a828f3cec591412b86ae0d340cc819501f6122414440d5806236aa04bc0310031011e30180968017007c06a800b008e001c051c56d0ac63cec24640978dba170c793862d032e066400c83db0c95011e2b681970326156c0cc8b2315d631cc630801d1b8e105c0258047014608fc5d68ee908ee11246238a35012e006401d8b6120163ab43dc8147079d028e5918aeb18e631846e380470096105c00e856d032e064c2ad8199042e2eb477484770892311c51a8a5b003200ec0f08b6114e205240388723079d011e0cb819908c2011c623400b81aa007c0cb819903fe2bac00580479dd2011610b8bac8017007c06a81ff18e6002c64c86c715d6371c5918199032e106c00c801b188e108c2308045008e2df2022c8a30679002e00f80d503fe2bac6e38c73164606640cb841b003215b40c9855b001611dc6238461042e2eb401d8b6103ae04ac0ce890c8017001c32d80d503fe2c8c0cc81970836006431f801f06ae0d142ad860d1dd23d1c12d8bad047e002c34686910dbe05a46508c730ac6156c1a985690df23c241f28431191217242df8a64801700f45b08aeb1b8e2c8c00d819308b60f8c244812b1682248c48480450106028c0a3800a83ff001c79d80070c0606640cb841b0032006c31f801f0ada0d5c2b1834d0ab615a43e4847703fe228c18483bb10e20a343be8521117a0b9c11a8dc7050631ec6378b791902141c4a987670c9a1b8c64242838812158c2b48521069a1df418e8c4f188631545ba86c70a0e0a0c4a986e3100d0c762b185690a420c742568b1e863b10241a685630efa0c745978caf170611843638047808e12ac2a88070863b10244a3846116562c1436385070506254c3718767166108d62b185690a4215b42ad8477157e2b8c56d8ac91b9e2b9c57c84610a0e250a0ffc0070c06))) (q (q (ReplayFast.packedGroup 6 0x1dc638f87708e4f1d24393468b8bd21a2a5bcc17f02f2006244ec74711390bc601a803705e12dd62ab8b7188b222e258dcb1b0b85193e047864e961716546558b0b0cb6033a126c59306fe093232ac6f10caa1c425b6c4b709f613dc29d888296d312fc2b74a5f8b6a297a491c65706fe064c2c985dd0d26248a5b2c2ef16b62d8678a87109247248c3dc4b5b85d6184c1774a658b6a29925abc06903152c9e22984930d462c9a3f4c2b90fd12d4e176860f12812d3e2c8868105012d2e3bf83ba966f2cdc3a942fd8732206417e418580c2061258fc3a3163d2d163f78475156f00e47c54a89956e2a22277c45f09dd09d61cc869904e92d061d08e7a9677162c23a4b378a921dba599c70f0e0e1ef2598c3a11ce12cbe2b5809108ae197a595cccf1982087466a4b2789261aa42f78d9f0c2211d2591c5670ab213d258fc79d14512ade52e8ab696370b946a5486b89460a8c1cc869910d52c1e2ca8d4b05ca0a0249acb071b5224d466e4b07960e084c10f8d8e962b191c3734b1391322232587c05900ba0a1a16cc35105b20972585c42d019e18d40b4425784ae06b22adc74306fa209c12e855b05c60a02128c37d05a60942583ccc3040e3332582c0ab1db12c0611082250416382257eca2b1f492be61fe849092732e2c49c85ee95e7114c5644aef881e33aa575c4a308d12b9e14d81f119990946128835c95c716d456fc54b00c239ea56dc37d02ae02f40d240db80ee036c01781a495af2b4c56c822315d92b4e56a8bf3044e301a567c05b03092b2e7898f7704c12b261fd8ac78b5a1232561c71105e524362d6890c957f18bc39b4ab5801e03ea559c4c30add2aae02d818a954f00440c54aa587420ef248ac59f0e51201e2c7880680cf019c48a40c38186164c3f74a979cd6147a291ccc701c207dc0338522919316dc1d788c894ff0d441794a7d86ce1d42538c7330ef929961a482bb14bf28ac73d4a5d8f122ad2202c6b300322734202490d921a147a52bc3fb088d29263e4831094531aac51443c78d020f1a51bc3fb09211ab635680ce946b1d24118835c85fb0bf413842478cd208ac1234a2b81ea3e1a514c5b30eb9273607b89cc849b055c12649df83c23d524e2cf77001a3dca4e1ce67092203c411c41678dde059a26fc4df05dd07ee03381fa931b1c44177495582a2055c00c483d8b1620f24a9cd830a95253e04a8d5691933b3403188c8928f152c747818a88970af437c41678896059a4a0c2ed05de00ec0f5493988ae1982492c2bb00311fb639887ec9247054400c490d8aca12321dac55b0ada0ed423d48b9835222e40d54909806e3e2a47ec06310e1231e03181fc917300d406448af86fe22860d581a9006a3dca44fceeb05e5227615e835c9137179c2f1873a909b0af4179484586ba08c42f7482786fa209a421c03907d9210600b818a907b0f5c23a4835811e08e2413c25d103b0b4c1ae480f8b6e0ebc3be480782b606b23f6c72d0bdd15462c785508f8319b43e047e9874e0d7232bc37f0cad1f762b284748fab199c68d47cf88f207ac018844e8f970ffc24847c1813a092a3dec6a30d5217ba3dcc37f03511ec62d684928ed70e6468b40d78816035a3b3c4271db51a4e00786928e530e644ef44c788a6131a21bc599086d04d630d81348a03074c6c4410182021f7212cc41704b100a60148fc6827b04f4280454f8b46153a27ec39509f91c8e2d390068da316143f744ef805613ba34ec57b1491059e01481668cef0e0c3e546578b1e2072326c58712a9192e02a8fc08bff0e846e645dd832620d20dfc5b5037d0666307819882bf18440af4479807e11e22e4c37b1a41170e2ca8d5e8b7f01ac46345bd9dc2220c12d4569835636740644551835206ac0448ec48a9f0e6c3b644fd8b3e1fb20dfc3ab01f206fa263cfed08ed12b63d88eba88fb2c8458f856e8307060c80b42fd9ce61dbc3b5854f05fa1772237c7a31d6511b62da845b81da39ea21bc52b1d1910b62db83af0ebd0eee35580ce87670a241468089115d0d4e1be882705d90cf61a5833f0d0a098212ac25509250bd601e84df1319099e2c981aa84ab3ddc032848c83cb0ebc7ec4199806e095c0f7417d88da11bc2b7415f807a131a09ac5f3101d04ae02d8eea820f041c0958225042634aa095cd33041634ba083ccb91976083465e40d58c163faa041c06904a901d602c845a80e3149c2e7854480970194095404983a2072c4af4045838a25a200fc68901821a2a00ec00701aa007c0518045069a002c03580d5003e01141a6800b0146018c00e4045808a057c6024045844a011200ec01f0ada158c00e8496803f03540cc801f15a62bac1a68074803b196c06a83530ad2028c31c817d0bbe0124112821718c22d045be8bad0096041c307834d00162c8c006801d01063d1c0f682e105c62d8437c81351bb60994394404981aa05f41338bf9180a012410f861f171a0fd41a6884d00362c3c3e7801d00e105f60be8227044a2fc20bec33d180903560f2860305ea0d3406a817c83cb07941d983530ad20bd41a6800b001a075430181ed0332193432886770d0a17bc37c8707029a0ffc22343b38c0615b42b18f3b0ca210dc246434d806e12b217ac603033215b42b1834d0a0a18cc17a8ad31596085456b81bd03fe2bf479d8af308fa1d741d983bb0919) (ReplayFast.packedGroup 6 0x2b242da8541187e2b9c3ac88c71295156e025855b14ff3d8c48048fb8702221e6b682808ab7174c0ab87b888ff3bfc15742bb86fe055c01c81a4822b04546818117024232d2157c919038a243a0ddcb01037608341118cce83772c0466a820919c105860f0855b046235b4414404b83760fec1fe84870906310c2dc8c8506ea1e8c3ac8fc51d56012c157847f0dc6113c3068ee707da0aec14281eb1902058409d8a7f0e8e367a23fc7591d56012c3d1837500ca1b9c32487c908fe0ef41a483a1073e1f8456584c182c22df223fc7590e7230fc1ba85b9077211fc23a83110ab202247c5824f129911fe7aa859711f6075415d8c8102c204ec17284c1110e17ba15dc2bb08fd23ee1308359128e3c4a157cc850eb23aac02585b91f8a1e8c1ba81bb07f60ff42438483055e1b8c5b2844f1b2a183401e803f0b2e2d8417942af990a1d641fd801116ae3aac02585b91f8a1e8c1ba81bb090e120c3738649055e0ee42a585b91eae30fc6608cbd11f635f2660c8fb1ae532160dd850098c313042f74b6580220af423f8d9f0b2d2ace33d868107d90abe00882af1492165c23f8b650076321223fc355057a2aca0ddc5b91f8a330c1bf81bb0dce113c773860d07da11c40d541bb99860dfc1fd8065090e120c62185b90dc630fc6628cc1037611fc3db83bd01120e8407d41bb8eb23aac0c980650772333474d81bb1dd61ee42ac8827049f093c4a5c93118c1250e090811b19e124c64988cd304023322498c21704163662496c94b1262250c496871f03e23852660c7591d5630fc0ea8cc0999b0ee40474ccb8b2611d2047c37f032601940d281ab05aa15641ae808f12a933161bf87ad197616540a887b8998716e47e2824d02ae0dfc66186e7089e210c0d24cc382ae00441bf83fb090e120c62185b90dc630fc65d8759034a3aac01b8cc198c232f4002821719e132f609089009977064c3d68cb90b2a354c1404cb983261eb47b785950add32de2c58b3b08f60f8c7c540b5816a006264ac45316761f2424640998bc602620aec6310f92194438782bf02ba3252657c189028532863838b8a98ab0b8462a4c998e0e12e264ac15500310f5e22783d707ba1a42271c00f001a03ea26dc4e309b532262ab856509ea05744b7c155145521161be88448a5f14bc4b74a4994921b9a642cb6105d932061798f15158531ee6148c7690530df441440498092260a63bc049008b011452343e58c1a0f92421c60d1085207602f803100f50b6e16d881c965711e4411844e8407080c63d8c77040e087c5954c7b8406089c1088b2a98ef33141098d90840731dc63d820304362caa63dce09040a338263bcdbd1b36083c6654c7398e631dc103821f19a531de66482131b3131ce6f38cf7040a384a61fca0b0a562802280c501187d31be6378dff1c0e089c6664c6f98de33741088cd698df084c1078e1a95032a045414c619c0a336c1028da694ff012c28d4a23845e097c12e803514fd242e7108e2d1c46341412c8cda920f288c48581d10396241a178c49910fd0a9615282f098ab3b8417182be9887310c3ce8bc998aa278a52ac37f03262536492835c92570b1c1fd891d9b422532163c5b9058d0bc648e8a55054e24aa157cbc905e23ecc30586050dcd0a9615782a498b30ffc201898c84cf02e41334c5583962642627ce2319b6108c70f4c4b86fe064c2f688351139311e2ba85730ae22a82540c52b15012b9e2dc8f5f15cd2d6e0d680190aaa050a561c1eb15852b9e47481cb11e5125e2b2849680df01bc573498d941614b44f7491b96b62632152c299054a246a420c0131081310e6148c350f3a30a461fcf71126d247614d8291123930e61bf818b154e05440d24c3583a62402618c58f0ced204e67c88130e5130b61d3846c985303b468f48db84c200ec46d4c258662020260fc58d1e12144a60dc7291d2e1f5222dc5b50742116a60bce970ea51c867ce87210349304e1ae8305050d14d61bc8534961716540b447138c261c4a55ac58f0355299602c8ab500f106163f08184913f0e1c585430f861e360c5328edd113d04566818cb7022a3362411c03100ed1f8600b801501f51dc619f8512872b05ac0da4301872a1c7c3b88823060115f61b5857d0fc120ce41984fc981f0d9c191869d12a73a1c795453186ee14c21b4c5b112a50cee1d0835e858b0e543b8423d86d208f416582c506750b461b082d098170d9c3a94c0580723dca600c56702852ff62da84531e2a1ef25fcc3790a612fd61c3853097e33a7432d8bde97d304fc2b747eb8c1e1a2237cc3910fd5053e2a9814e8983130437c42c18e8e0b041ae47718b3e1dc25f1c36d0fa92f7e2f186b697b70ddc1e14bd78e6605d2538c3a914e12d1631885ee90571644340845316891d3e3ca83ba8c9f1bc438b873684ff09fc3274303872a1c7c18184fc867720ac46b874e84ef18240f6427384ee0cec13944af807e12ba5e8c6050e252f36008801500ed052e01b814a979300dc01a82ea978b0e0458d83c0977f1e6475d4bad873e11ba553cbad154e03225dbc36304952ece1c08b5305012eb6009800d01912e961c0870d0b1a0a025cdc64707fa11223e8c4670fa232a25cbc4531d7d2a5e1fd85ad152d2e4e694828a971b17b42f4873a970f0f5c7604b8388ae14da3bec5af0ef92df61758b5b03d5)) (q (ReplayFast.packedGroup 6 0x4f416981e107ad0b4e1fe8640857f16e4621804b008202443d6832d01f2350c2da83b90a96195c3738c9505a60576480806f839e259c4b1806f12d5031e2da85b91886012c02080910f5a0ee42a5832d06fa195c078819502ba1b8c34283df0b02031c01a888304a62c8c78d82be87bf19fc1be80f5089a0ff41fd81e11dd604f41ebcca105e505761be85b501ea03c43738c9505a6057462a848d04be08bc01c8c8885a70df40ca86470c92078412f822f04ba00d41a8835910521c1c42241e186fa03c40ca81e105a60b8c6c18a2b146a1ce463040418b6a012c32b80f501e203e40ca85b909c60dd43d183b9065a152c1eb87e907be151428b89c3091a399c2b58453165e1a444a682db01960b54306804087bf16d42a5865701ea065429d818b0ef23bac09e801109063e2c3f18f0d05e61c3c26d87490d210f5e271832d01f2350c2da83b90a961e8c1ba80f501e2065402587e90dc60f5c1ef867d0cea20d441582e505c60b5c1ae8b2307c631cc6c1898c905703d40788877124a07ac4b782f287bf195c312411b823624021ebc44f07ae0f7c3a4865d12991fa602586570b6a1b9c64a86258196160608a890089c7012c32b8500822706543f440918d062e92047cad704420894617404b811e0df4025882b0226160404880f709c51606142868508a616d407880f50742152c24688bd01822922271c2850d0a114c2718acb0b0201942e944c19322072448e42c786fa0b4c17087b9034a156431241138096044c048806100ca0b1c294890d13190b1e0898091009600341f3806301e716e42a389ef189e250c47e849911ed0246047882b0eb20df42dc809101e60e7c74d8eab0ba62d8407dc955035102460478f1310561d641be804b0b722b2c7bb80fb0dc6350c08a800b04b6024416381bb077209442a38ae9055e300a089c08f10561d641be804b0b6a03e407880f507420ef42a58d430226263448e8d8315b61302089c5b90a8e065408986e3054e31cc1578ae904a1044e2dc85470b6a152c62186e71dea242c08980c703c2252a089c11504be044c0f181e11b06374c463892d093223d2485c5b50a962b6c45e85d3121325543dc48bd9b0622f20ddc1bb18dd23f662788c79c1a082c678460b8c1639142088e4e90572b9c2dc8c430f5a03c407a850112aa352a3b3c40f19d9182e20e84291c7917ae70c8cdb0436369a2eac60f0d21156e18b8ccb12120c42297c37f12aa24945ad42c792562b1c16344c1839e14bc4b5447388e608841118cf688e7337c1128e34849b300c57482251915080e1c0859110562d3c34085d4811f023c62185b90406093441587ad06ea0ef41a483a1073e138c3f084c0849b080c04785b90096310c12687a30a0109363d6837508e5080e04785b90096310c1bf855b049a114c2c9858103561b9c1a686810f5a1d641de839f1a86080a2adc37f08e6121e2ca8e9f011215a2239c7ad077a0d2423986e716a6182c7e5869088e70aec32889410bd61c4215dc6050c120bb2089ce231c3e313c66d8d0508c2044c49d42af84160894709408f88e616b42ad83b90b72012c2a3808f057612342b2856d0ad6114c28e80cb11fa045448e82af01f2270c48582db12610aee04784730ab60cb4025840105763d8c49542bb9d5616e42a38487054e250c48042a799b638a41098e0482370a6c1538996811f11cc2d6855b06ea023c246845316e9023e239855b065a0ee40258065011e10047558089118e170449589550f72164c15d8f73006e00143b3811b040233423b3cd5919b21d9c70e48c79d5616e42a388c70dce0d3463948c79d56121e328860912950aee15d83e688e7012c2ad832d07721e8c1ba85b908e6121c5b08779832a16d407c80f50a96123409e8b2e890f16e42438065080e17ac2f187790a962d823bcc13d1dd6062c0088ac288e7156c1968c430e72012c1dc87a306ea064c23985d303561ee404482e505aa055c45c8453091a15742b085b508960d743bc85810dce19046cf45818dc611d430383ea88e7064c241848700ca22f4203808f0dce178c04c808908e60d344aa824d124a32022adc5b918861eb428083811d3e36746a58f7305ca2d3a223ca030a56283216cc39d073e0382025c04b0ab6231c16c84490dce0a142c042d985b2231c2ad804b0b7219245ab844716c33d5c1574447832a16d407883a10a9612342b584530ac60fb40bd8541088d2d5e32486e305b2231c2ad804b0ba616e40c980c307da111c2a08ac90ad611643dc81510ac62c064808af38b723d7a2b1c37d01ea0e847a8894c85b3231c1be855b0096174c62185b90f5a1a0c140870b05b211241f68453018612342da890685b316e462187ad06fa1a0c2e982810e0a1c2c7b7864705b22bcc2b18b0101122f040634b0186fa09841a583571089158e1f68453091a158c422834b12712bce1be85d305020b64382870b03261ee4174825d0696211216cc37d05b1231e2ad804b0b72231c224844d1602183457983ec96031b9c463c55b118e3e2c02585d318861b8c32386490fde0fb4223811516020dd42dc8541159215b422c82af01f203d41d08925165d2c062e985b90f5a0e041408705120e16d473385ee918f156c02585d30b720dfc463844d03563dcc579caf30a81231e1bf855b0096174c2dc864703aa06ac7b98453091a) (ReplayFast.packedGroup 6 0x10403786e3029e025c1968b931d56032623f87b905c2046c49a40c787f60ffc5958c3f18e5025e0488ae680df01bc04880410dce053c573832d1d561f2404b855f0b5a11d44c680f2812f0dd40a78493012e15b416a80c880df024406382e500de154c04bc7b908fd01be06382d705be1b9c0208097188616e42498557019201bc3d640c988b2115c2b583b9065a0d745c98238818f1b9c219864900822be41fd8091188616e4063855d0aa6157c23a81e10f5a0dd41968739089611fc2f788b9046e1982063c3ff188616e4249855708b207843d6837501f611fa048c0c70b6a010462185b9012205742dc8c430082032436f86a30d5216d45a087ad11f63f144d840c982aa057406386df0d461aa42da8041188616e45a087ad019223ec6b685550b2a26c411781e30f7a089c225415582ba031c1be86df0d461aa437085b5032a010462185b9089e1134240815502c20f743de8747057a1c1c26f416182ba1b842dc8c430082031c36f86a90d46113c0aa837d154a1eb447d8d6d0b220d4a0aac37d0b6a2d043d6818502aa058207ac47301e908c62f782311271095e1be82e104ad0246048826282bb01042da8b4102b90a9630582a482bb01040ae8490854b339c3b38cf6837f0abc67b820d19a5057606385b918861eb434180410b6a124c2ab845703c21a0c37386311ad9031e0208c430b72031c0ae86df174a16d4131415d808206fc0ae85b9092216d42a2851703710a0e2f18406837f01042da80c702ba06fc62185b904c72d043d641bf974a1c342c686810dbe124c2b2875b037d05760638041188616e40ae41bf8aca155c27b415d8b6a2d040aac5b50f5a2e94386858d0dbe124c248856507f60ffc0aa84f7086213ea0aac155119e3e92063c0410b72031c1318547037e2cc40df80c70dc605720dfc0410b6a2d0406386df0b72310c249845908ae15ac24887ad07020a0c14588a3037d0a0e11c81130665098e36f85b50926115c80386e315f2098c22786df1f8a1242131c60d0d221d5c1c08ab3029a00f44268d6e844f098c0dc41e187020a020c1c349067e0bb20aec0411d7a0a9407a8c3f0376060c29140f59c5238641138cda818f031c598815d0d461aa435786e1018e010462180f5136208d40dd41a38f5a0e040c2415d818e16d4020849309221b9c2ab8457166218c462180f58b7223ec3d640c98d461aa42c888fa818f01042da8b410a0216d40208c430b720dfc73d8b0707421eb2061c01700220322037c4930922115c31888fa8083030c15f806f06fa136c1d083bd09b60e8407a80f1032a030c02086df00de0df424586a9090a310c196854b02ba162c59d83e117fa0f8c3de8925018e0c3c25c415d8082122c26d83a10a960cb4621806f0dbe0df4061865701ea06543548489090a1b841ec835903460784599815c83471134224853b09c2251a0aecc55045d030e03780410d461aa435786e10dbe310c26d87a309c6030c2458489090a0ee4196802508fe0cb42dc854b034605740788195089a1124141854107b61d1c0bd85628347152c07a81950b720f642cb8359128e3f4c226815c8187138c0618c4703260df42458489090a1a54068877f0b720ee419682c715b6009412e825f04520d642c083df105205140d1856f09660f2477d85470c2e17bc25e855a879311342248529079224d426a80050402085c66844d5824216ec48285eb11ba238442f881b09aa24bc499839903e209e22f5cd250ede24441c889128b0316e41728f650caa1ee422485550a8e14742adc98d18e50d4e0a6835289b7010426d86e109c7075c0dd43df95b6064c163882902a2297a1ecc37d04ba277c130422f86fa288a0b0c37d02c235b45a7416186fa053412e822f069600f40b04185830a1eb2101c595050101be02086e10dbe310c0378203174a0f642dc87ac840701bc02086e104060f663ac80250375080e037804109161a8c3548489090a1abc37086df188616e41ec87e1120e1eb41c08487197232ec10184bd05050f662dc87ad07023dbc13f83de850711241ec85ee830b1654443406f80821b7c03786570c4a121465b406f80de010413f848b0d461aa424484850d5e1b7c62184e306ea0ee419681850ab60ed444e85ef1d3211fc2dc8593199606a41ec82d50a8e35c41ae898d18e22ba41418c5e8ab7271423f8193115e06942ac900889c701bc02086df049b310c2dc87ad07022c1c483406f81ea03c40ca804104fe122c24484850d5e1b8436f8c430b72136c1ba87a307720cb42a5889d004a3a6412684e30b02151c2ad806f123a31ca2c0c44907b60f6478789251585138e2c980fa849b16e427180cb022a16040a682db0892151c48e824c8b0324d4476829111d5138e45c8c390aaa156428e835d0a8e0b542248c050349136e02086df188616e43d68381160e1402241c93505b6301c56a82131795023e0478ad281f315842b5848c80970dd47a740418096195c23f80411662012c07c8041188616e43d68f6f07022e9404886730dc620d41efc1131a8606ea1ebc37f100d0b4e49885ea8083012c02082bf8cae11fa0f0c0c704be08bc12e803506b2136c41440c783c60782020c0f90b6a012c62185b9008202443d683b9065a152c6a180c7057e1b8c16985450a2e14643208b8b057a3262169c67f06fa03d429d87391dd6))))) (q (q (q (ReplayFast.packedGroup 6 0x17ec028810d0956028442b885500061efc7568f290fb6000406c85db052219ba232c55d004e0fc61f7856b0ac2123c1dfc1d7021e0efc5e5822502322b421dfc213041a2b5408cc05907e1043e588820d1619040e1f7856b0ac20efa013c6b90aba0c3c1f780930ad61584013860b0206325c5f085fb1ff21192081c30f0126040a06bc09506b20d1c1308103192e090c5314027861e1ae406b80270aba024c30786df0206301c6518119021e2d0c0eb8be0821f0c3c2ad80930ab21d0c3a28567041608245768c2f078a10442c08c9d09f62d8c1e884d110762a8c55088590f0612c2081c61f0bee043a06bc0510206035a31dcb431672083459a46258ad6158430546178e921d0c3f541678586059a187c55d061e312430483f38e921d1c2b143f1824a208a19ac56b1ed90c3e62080930c3e0cd459e8617109622445fb8093044608943698c2115ba0f141878644866b187c620809317ee088c112820d0da6308456e8bd3006201641e28871061e315c32288891e520fc432584ff16ee0fcc18583348c2f01444f4460b83ae123a2fec60907de17e63a487470bde17ae31680f88bc31b8407c45bb991a0d3423e45979e8e03e22c0c5f70bfa32722b6c16302ca02dc5e64465804e11922b1c62d0bdd15761f780f889e3140c5f644c18392240a25cc7470e8a18f41868736879b17dc377864511163ab445984b9079a1bfc2608af089173f443254457911604d2208c03b09e1024e204809309163b8422b855d082e1044620455d95ca102c56e4457812610242458ee108ae2b8461e842318b9122e24584090ac2156c23c8353062e18b432986851929156e2b5855908ee0d3423a448b8ab6024c22b848b15d9156e04984570a473cdc572841d18b9024e04980590ac2115c2b5848e89cf318c624840b18e90f6662f83d91915079e1ac834703ce07b4307826088af102422b84df09cd115e22b84710a46312429cc4710c2a031c299cbe10416301a291c457085e084c6208615018e2f6228fc6c517fd140632c86bb0cdd139e22b8add0c2a13860638ad108e2138457644e395a213861068ad488af115c21084290812137c57241f38dde0bfc2f0853303e5115e238845715da102426fc05f07a511c6304847089b73aac6d985be89ab008c78140c78e921d1c06344c18cca400225ec7470e8a18ec28a8734897317dc2148ff0892f1d1c3a182e30e25122e631841718e911ce28c873488e31d243a38b44889f18543a38743089d03d607a831688cb11941e84457884631d2227c4e70e2110ce3a487470bdd103e1a3834f0e861d141de87aa880f1d1c3a28abe87eb30ac20c8c2287cf13ac38843e198ee25ca1efc3df084a10ac62043df988a108463843dd87ba10542108c3c87bb31742078c4087b3105463843c997b2015c62e43b98b963dba1a9c7490e8e18542f743338bf2132c22f83cc861f17dc2fa8c5280f7017403d42e98f162a1a16fc2df12b219b44a242df8cd619a44a442d986f20692000c40b08be17ec1fa800107a10b5e2c28fa285ab16ac1d0854a85a7114c772414b85c6052a163c05b114d0b0602c8078857f18ac7a442bd88ca009c35f883e85770de455a42af93ea269c04f8974854f160c29c8e78854b0aac1db426386f61e8c1e3425786460eda128c1dd0009093634e86fd11a1018e0318dba82bb05742484237832609442ac8256845f1e2c52e422783261a4a0fcc357003a198c1a2826083c316b46b040a1881602820d9c061036507560cb82c0837703b409741838a2e03220b0c38f071a0e2c533410b8b6a03b4803410999fa041e22d8105932202460e2897680df08ac462401380260034066404180de010462185b901221b840b081050cae1eb47e28547020e35a4224410582c2024435486af0dc201bc02085b9020a195c083cfc50e3a1502082c5b9020a0cb432b81f91f8a151c224814d020e24d40848900820b16e41bf8657077a3f142a389b108921ee40a6815f030503d627382ee81e704740858cbe812f33d40828d40812301bc04880410b72124415f8fc480df03cc04b8759009601bc37086a903f206ea037c0f3012e01bc0258759012211fc32b81bb01ea148c61f406f80de0df40798097077a0d24048804101f60aec318865103aa11fa0d1c5610ad6124a079c0f302c3024423f40f3808203cc32b806f15b639b40b083e7012203ec0b084c1054a27ba0b0c44d01f71b8424840f380de05840488c430b721eb407d86e101e505861be8683160d03ee32b8193065a0ee475582c702c231ca079c65700de2b6c736804103aa0f9c1be86e30c62068c0a780ab01f601ac62c80f283ab0df41ff814f03561ee40558954837f16b428f41a384be078c32841858aba125a064c069080d0316009800d0189031e31f85ee80df01bc04882be80df024406384c101921b8403780f4823716546a582e903c1031e06486a30d521abc37086df089a046c3ac80e1018d032606480410122058424840c980de032407a415d8f62101a0aac47110850326020814f092201bc0488ae706ea0ef416c847f0f7206ac01a81d505a501be04882bf0122010403786e10d5e05744d88155065a2544064415d80de1abc370809102ba0cb44a88161037e0a9a0b0caf31255057603781558dbe0244126411b8b72310c04881a3120d01be02084910122) (q (ReplayFast.packedGroup 6 0x466000810f018e17c4755800308e201ac036802701261b2408c84d51d5a222c112808f061a306430e8644823301ac1128bf6821f01ac00084710a66084c1128bca80a3082c5f0400380060004238806b180e3034109860f018e2f2a001c00108e201ac2ad8747044a082c64b8be10c2e014431f8b8a800301ac000800318c6040e1128bfa800701ac0008c3d0046009c0498609000631942fd845f07a220ec44c81030476043c1f98c66821f1af47f44103800230f4013800318ca117c0358023012617ec1e888370c121d243a386d50bde18cc0818bd518d2083c1718c2280d701ac043c60908e217e2001c00108e230f430480270ab6024c3a487470e8a0d3430b800316321b8c633846118da17bc317864703d231aa035c06b010d035e2b585611e69021e0008c6317f6035c043410180b20caa06bc62501f1021e1068bd480d701ac04380d715e2183c06384e281b3083456840d78e921d1c02f810f0232035c08080d9191a329431b85ef0c26329c2658147181a08345f28235044630cc2ec88a3026a00845bf85070d5e2ab20a3c0270da6303206cc7490e8e183c06385ef0c6e036208cc7490e8e3134628860f022f18dc2f7410f821e313430780c7022d043e30d80270d86024c2fb80d70c8a222c7568809021e15ac2b085590ace16ea087c0930c36009c36185f70c8a222c7568809111a216402f803102320d3430780c7021d0466594832b08ba2d1a080c5590ace2c8c26484f281af024c6f0408780d6009c2ad874906b21d1c1a78c9718920d343078b25018e17bc603846117c218dc64d828904d226ca035c0270ab6024c3a487470ab2159c06b806b010e312464d845f0c6e17bc3098c9d1bc2322c27984cb191615842ac85cb0b822a6a043c093020231446f08087022f2f4c1068bf6810f1d1c3a486370bde184c6228c53004e1b242f9805f01263aac17b8117114621c45bb8c570c3a1bbc2838086822f2fdc1118c20820300c4080810d80be045a080c10d018e184c013845f0202305465681d7018e184c5a48c91004e156c2b0834f0ab2172c73d85c11496088c0d88c3711462e02080c10d018e184c2b3855909e6009c22f86c90cc6156c08086e70232323a080c031012615ac2b085590ace075c0b384d109962d7c6018b3f020211f40a382e10ada3e720b3c2350d5e2a720a3cc03044630aa09ac5610ace228c0a3410d804e117c018855b01261d243a385590ace036431b85ef0c2604345f5813503ce2f7209acbeb00be15642b38439114e2d4427d8ffe821b017c310820d182a04346018117887201f2086c265066503665f3820d182101ae06b802701262bb457a8add0d92117c035885d111a216427181d715aa2b1408684aa80d72bb4310861d15a22bec0358871011d035e06c8ad5004e036456e845f15da186c2f986bd0d2a198c2ad809306b20d3c3a183550ace035c15e86e714da2b04554830f051200dc0478065114621c41d9849702862bec57b82e1079a1bf453940d9804e1af434a86630ab6024c018805f022e17cc0b386e703d6117c15e8a9508720c3c19581351642184c06c8b2c861f1a541ac834f051a08d4536826b0c7507ae02f86bd0d2a0d641a781eb06560a3411a820d17a507ae3318359068e098458b8463048629820b3c0270ab6024c0f5861302cd036606c833284cb3ab413241678d7a1a5433185590ace2fdc3738c1508be2a5421c8167180507ae01386bd0d2a198c2ad80930e921d1c2f78bf70dce117c1fe8a94826b00c40f5823b0be6009c049830f162e118c09a8b130a010c3e01881eb0476186c2f980270126117c28087bf04cb222c42e4117804e1af43318c4908be045c60341e789e6132c54f411798921a542ad80930ab2159c3738a950872322c08b8613193a059e279811989962a7208bc0930ab62a5434a834f018e1f3c5f08e9b04d229b2081c6190c5a18bc6338c6b0cb21bbc3da40d99d5a115a06bc26504d208d45684027800231742388c75004e31e430780c701432ffc1068bd8804f000462e847118ea009c0008c5d08e231d406b8c7f188217dc04980d917b23aac03588a305ee0c345bd8c830dde18740508c7d17fe1b2c32288890e7a1c9427f8507117631c421c822515c9028630e86ef0bee196405040d9800231742388c75041a2ffa06bc00118ba11c463a8613018e125c5ec8211184d01463a487430ba9009e613822317fd000618780010bfa31d40138c7f00a2024c1a6860f17fe0894111820d15ca309c5ec80310bb210440f38c8302ce2d72028c00118f217f463a805118fa1964187802718fe17dc30f809317fe0894111820d15ca309c5ec85d919061bbc050ce6f026901460008c79061e17f463a85f70c3e024c5ff8225044608343658ae5184e2f642ec86391906177c2458b7a804f2ffc112822315ca0f1461340018e921d1c2ae80010c12158a001c7490e861b743444001861e000422f84610006325c1a68b2480071574187800108c20fc2000c30f0ab60fbc04980010c2e000c64b8335180e1b3454a844900b2208c09280d71649000e2ad80010c2e157418783ef01260cd40eb83bf101220dc41d8f2910b2045c3ef84ab0d922f92000c55d004e00041a68b2502060efc5814001804e1ae42ae830f0126119464b8c07164a00045a181d717c2082c08c8aec8003) (ReplayFast.packedGroup 6 0x81457f86c100e101561798c6d078a328c18d86071ba632cc314821f16d600045e387490e8e324c28183bf00aa21242f78fa90c662fbc102805715fe00cc7de8b8505fe3bc21dfcc9305e60efc63643c98e8e1d143178734878f15842b383c680ab0afc1fb8bef00aa06f45c243c7837a12e429343c593de0bcc1e38c6c85e700045e382f31946086460e42f3843e2dac0008bc7068e15641aa85670c623edc65882f3059e0f1462d84fb09a229d21e2c7490e8e0f1218dcc3b00022f1c10a8c1c86331d1c1a7874506aa0c6c18c862f08e5083e0008747068e1d0c1aa8605041e2f421e3c415190d0f1630385ee877f104c643421f80022f1c3a48747077e2bfc10f820519462fbc31985ef0c0e316c643842313dd0efe2b585611e46229a1dcc13b1d1e0cfc0d443b3832a16245d0850f0a950bd623d82f51d9d0d6e1d1877c86a71d0c3a287aa816b077412440a9815202d2199c0b11bbd0136307804c86130c24005432b80223eaa18bc0eb07563b0a187c509196502862d880a0861b15642b085ce85f3304410b8af485df0a8c1cc88a885d70cb443642e98b361ca2171c0b704b50a163cc877a84cb1e0c65442598cd61daa11dc00117522e642658bba846f0004002824117fd07a61ac81e8844710542178ce280ef14ac2e3404180ee0102108c3a108dd083e1f382ea81bb0dd406e40a181d60282104cc171a4907ae2e184eb1a9507a6000825c83cf00041ac834704b9075e1bc83bc835b0e8c3cc8eb2834f1074672419d988628a20b3c32d0781051e2ca838719560f1c0a3414d870a1a0c189414b870a223a0a3c6830ad104d61c381ac81bb0cb406e411f8b26069a08ec7d50cce234c42884668233233434e410f8b360ba2081cef90b8d040610c82011c2503e61d0869e81eb0e7c5b340a1875639ea049c5a70add023e2148aee810f13441ea407f8cb61974146406b8bc617a4346405180ba229a01fc3791009009e1b886690aea1d4a011c023004e00fc2158d7b036234e201fcd79036234da013c413082a1f32011c023036234f469d84191a69008e6bf8d77083235f2001c65b17be1a22000c0030002309c5ff8087044631d2000c023000631c400084af05860d4c30a8479012615642b382e3082231fc27b8b5d029a133c0438c750bea00fc142802717fd00fe31b86390c6a31741e481011905009e55786c5041a31f431c8bd88047008c001802718e9008e0118001095e0d1c1aa843d0fce03d2013c003007e009c63f403f889e0002013c643004600042578615068e0d5437d82ef09d23ccc0474023800600041a98619095e185404987490e8e0b8c0138f47004631fc63e85f5007e147c322403f8006000425782e318fe008c1a980270c7a320c2fa86ef0c2a0b0c44588b30e0213147998ae5044a2ffa011c00106a6009c3198022804f000c0008353004e047463a402780060282011cc750007000423c803f00a2000c21f8ee100fa01fc02c80bb0259000e000806b00460d4c013800301b1009e011806b00020d4c31c80d88047008c02880010c2a15642b383c5004d008e02880010c2a1d243a385250b2e000430a80510a4a03e4000861500a23ccc0358023180608345ee4023800218540358023021e046420880d9823e04d2011c5610002185402885251e66159c1a986350a3a053403580230c3212bc161847901261d1c08183c5026a1ef406c410f8002185403587470e86133c388810e826b2fcc1088bca823f08341118bce82332d541068b50821f30541068bea8207040c6538c150d0a0362081c5f502061b4c06c86450d0a22246328be500423ca402b8fde82072fec5e58c1900ae04063778fdf1ea61c0206cc6d3155a08342788bd480d70144011800106a612bc30a84790ac20d3c2ac856700d60364220843f192e318c645834d164a04041e28411046e327427b8b63029a133c3428103021e18d464f851d0a06067451c410f97c2301c1ac834f0512326c363826914dd040e3a487470b2d0406028800101b21104603806b0c2a1d243a38c2f0412165c5f040d980020144035803f0ad6158479a807c80d7000421a84de80a3000402880d900d614e4000835318c618cc5fd820b17a901ae06c80510206000430a80c70c8601ac06cc00100a218542708ae080a30fbc3a480010e8e18542cb802300020d4c06c810100a23034603834d0c5a2c4412c8c1080a300041a980d90202043c3168050821f008c1058be517ce0d3412c8b0c82030fbc2f58aec80d701ac25740d98c860004257806b09c5008e00083530c2a15ac2b08023010e04045768ad5021e123431c80d8821f2b5457680c701b1040600084790cc60d641a38261021e000401f856b0ac20404247410f800211e421a881d01763b82036c5610ab20ee2011c02300da198c0008353021e14e42f5844d0231047623885ea821f008c03686630c86043c08cc0010c2a15ac2ac85671dc20c5c23d808f0296104417c410f8c86008c036800106a60ff42264027882213da011c00106a6009c31c8023087a12bc035800106a6009c31c8023087a14ca035c06d06b20d6c1a7808f044a120a013c001004610c407c4023800215ac3318ee108f2156423d80bb0126047449f40038c7e03e2000c001021e031c2f8800308e201ac013809302323124603802308be0f4408f86cd1d95))) (q (q (ReplayFast.packedGroup 6 0x1d8a079c5ab1b9a0366021854a818f022401a8042813339ec04bc33f0355021e2c385ab070e06a413d8d9d1b9a152c044804280f718d4757865b02d100e632d8116805703cc04b402987b602fc23b4009807205541f686110501000e001800901b227bc0018009005201ec321802b1182026203dc003001200a4015852280db12d402ac57b049900ae31f8355069e060c26d402993de00241ef8003001201b403d86fb00020d541a382ed00562ea40148087018e18346468c0300aa0432043c64307b100ae20c842b18ba10ac03d86fb00020d541a382ed018e183404380050056015452c410d8482296203dc07b18560fd461b8425018e1844610407b80f61064000810d043a2e72086c07b0856031c63f861107bd01ee64883df0c86184406383d880db000c06c8008805700a4215806c805330ac1658c908013000c0048029005501b661382cb18fd00ae0008bf31722086c56a4029800200a456c8215159900a6000821704422e52004c02b000600a40008347069e0d541de800905da083c0364009801200aa031c7490e86180c3444009869e1d0c3a3802917a2000c1a383bd0e8a1eb403d80090c0e00cc1f582a706a61b842b5856103b61232004c029000600241a78347077a0d4c37185590ad611d43708561091a00041ac834700520d4c371825d0dc215ac318805f02ba3ee4031899880f70d3c1a383bd06a61b843a187450f5a15ac2ac802f0bc218c402f81db00f22e7c0ae8163024a06aa004c34f068e0ef400083590e8e15843a187450ace0b0c5e8807b021a04843f3805106a61eb418c86e3080e09740d081a300be016429382bf0011068e453807a834300bc02d813703162e7c0b24121869e0d1c1de806c821b00045f98b910596305203dc00100f62e545dd82cd169901ee16482cb059e2d62031c00100c62e445888245181900ae0018001176230bc10a8c06800700ac00189ef00f6301c5ff842117ed02661ee84e680f7301c5ff807b085e10ac56a8c030066043203dcc0717fe10545fd400380f615ac2b08f230006202c03dc02b0002026410c807a81332ec41128acc810f08dc63c40638002018c0438bb480c7090411f8b2880ab00041ac834704b6220c0f44003805600040318bb10006015403dc21715d901561ac83470002096c5d8807b04022f82001c02b00c6312463a800117620154014856b0ac20d3c2ac87430e8a27bc2058423083e318c5768c8b00be000c06b81a30132060c2a58a65024a2c9423b85c4813315ac2ac87430132048423b40d78dbe2fc2001c359069e1fc414686df0005018e000806303bd000e001800106b215ac1a385590e8611dc276400381ae0d642b0834f0ace00b40018121066a0a1c2df85d9114604342904121805a0682001c7430e8a000c5f840d780be035a031c063084227ba03dc02d06aa159c028805d00f63ef40a189b8800700b43a485610e861d1435b80030c6e3e6405d82c080ab00ac02a8c4900c7000410c8b9880ab00ac02a85590ad611d4031800106b20d1c12e802b1762087c63a40638ab215ac23a800106b20d1c12e80630842077a031c0010432001422f8a5b04862c24112820d159a2e2402e901280ab00045da8219192d00ae01480010e920d643a3834700aa18cc25c85ef0ca607fc7db85f10c0e1b8412e81bd00c600ac4f785590ad611d40908c41189a08147dc81f308c62c5a102c0011732085c56e41218ab215ac23a87470e9217bc2f884b9024231e463f8c830dde31f400080050cb2188c3da8895107e2c7410b8fb915c9048621181210fe22bc2090c0010ad6158422f81f3159a09045d78121124107ce0008fb914c60904043c243161100ae0008bff172230446068bf7182a3064015865908be188c37788731dbe13bc043842316aa014456a41bd8052194c37081a280ab00a43a48359069e1d1402a81bd0c62122437082870d6d06f6318856b0ab2159c0f987c903fe3edc2798475037a300c5ff8c0d17ee305422f841f09962a4a0dec359069e0a2431886510be200041a3825d0ab215ac3e48475037a017c0ae8fb9040a08ec002820117b108ee000823b177208045f3423b8ace15642798001057a09a4100823b176a2e6422f8a6a857b2f945e98b0d083e0af2102c001175208045ee41bd86b20d3c14481bd040a0bcc17c8c7108462ba217cc427083e2b92179c0710ace15642798001171208ec1348a68840b000417c8bb883e712f43a6863100020d641a387c903fe3edc328825d0be2081415f8bb917122ed45e18b6f177609a4313865900a607ca15fc5590ad611d41008bd917ca2f4c10fc24108be298a102c5590ad611d41aa834f063e2f2c5ff8c0d18322fdc5b9845f05fe29e20decbd304162b7202ac055005101c6100821715a1015e0008bcb1722081456a40558bc2194a014c001178e0bcc63683c51946087c5b5805518b618040388c93081a00a441b8f29037a2fbc02b82bf1fbe13fc1e48cb2837b0c6c1798c6d078a328c0388c93043e2dac0008bc700aa316c300840d005220dc794831515fe13342b3855909ea06f41e385d9170a0c3c54c431580022f1c102831517de12e46594071878a328c18d8055043e0bcc0008bc70ab2159c60e820117de18cc1e38fb709f6150a02ac3c519460bcc0008bc70ac215642b386071ba601541f4863317de) (ReplayFast.packedGroup 6 0x139e2d684e7108d00e67be80388223007408881f88a0309a470842358a8e16b47e28f9109a62b2451b85d300c2159424b406780ce16b411a8ddb0616149a27bc749170513d677085bd04b913ce50f8787142d13c650e8783143d13be527878714a513b637586e90922180c1fd84010ca113ae32d862d0dba1ada1fcc62b07f113a650b878d14390446331811084d709ac12d44e78e86139a164c7330591139e2c6853689c716bc53844e1874235ac19883bc89bf0fec4d844db88fa2872080c1011b4e38141038e2889731d1c25c81e680ff0e7c11683771d4a098403f868889ab065c401425f8f66097a0fbc5750ae627e2070c6a91715019e0708d4312a207dc663806684c30984307825a89a715ac564800286d70db41b58a3289a324dc3c98956899b13343c9879115710436358810c899b2a2c3c68a8c89972a3c3c38a8a899315543ee4237894e08da166c0c105991206240850c898b065c5b444bf8de6149a203cf09080d12f62f2820287730ee44e944b98d0e19e42f741a799e6023c0d38e3a896302ac25844b793ae0c8c4e441bf945612fc28d81be896302f46c144ab8aae3b6224bc51b0a4d0d6e4a88cc706b50056480801515e5123624c8f06891729443c68a4e891325743c1895a8853294c3c18a5085370a6c4f743e984b6097c3018772802b10a453f83e90029121e2438a1b0f1a2882243c7830f0e286200aca7f08520fdc50e8a7f085239b42d8803d07ee311c1d0854b02f603e46b58015007a0e8451580bd09070b640a289c708fa274c15b88210642075a23ec6fd140111e61d081d688533dc448043ef85ba2b6c57e8a2b0302360c7a88428802b0b741f7400d802a00340b24017802e04e432f41999aba066410144458b6a111452f4475956e2f02239c7051ada1ef45cd8af907fa3ee402c848d026a11644aa447188a63c5459344658bce33fa231c6f7098511867c9888488bb1ea475b440d881a3aa222bc7830942199c11b444f8aa622820dec589037911366f2818688831364169443d81822732217c37510090ce63338aea866f1e7c16b42958d32199c25182a311621b6c19c83371cfd09b614a822b04d910ae3cd8a2888531164582442795c6248a212c09f1a150d0e2c4827b035200d41d3834301123732210cb1b0101107e21c85be883b1e543b88a288833114c7864415813e33e2102c6a10409104e2c9819308a616b40f480290ade038c07484bf0031031e1d085b1018e03e2206c0ad017e00620d0c3af03410a6e3b6876f0e361a5414d43f58b6212dc2c78193037239ec04c8d83069e225a021c0f100850fce0c985371ac6116476243d78b620fca0adc4b70b1e0fd43868ba502b60f5c44184fa880f04d42ca8b6d04050fde2d880f907423a7c6a580c7818e152a1fac595096e1c340ad853b09ed0fce2ca80ed037202646ce80a51b05090e2ca824287e30e8c3ce8eb687df2b6c515435399520a4c4a942dd897e05ec0a89010848716cc1214097812e039607282dc836f0fb41d3858f036e39ec0bc855f06660d4c15a43ed81ca35921ecc3d905a50fa63bf8bf887b312ec51542b59d8a0ad20afc0e507b100f61bc83a102d100261c38595001204d401e815f07da1834101428380be0a0c29243e780be22ea1efcfdd1d3e352c0638d1e87bb160c41c43d981be3b1408f41bd87061dd405581a9017a06f21e8c58707a10f5637e84d287a31e842e643cd8f563432174c58905d10f2629e80ed07f622d21e3c58907061dd406381a8878b0a7c79543bf8f4e2f6a1ddc5ab072316242e7429b87f61a94564420f8f221e2c55e41018202083a137c39103e20a6c13743b9938e0c8c4f143558b0e0a021a9c3331b823b621a1c5ab16f2152a152c3630549010e2da84530b2628ac19a834f068e152c02181a8866b064c1dc856e86370e1c243407b87460dec2c8807a86330e0c0d54315856e2ef2187c8ab115a39cc4668b3685ff169c51742fd8ba23e8c21c89b085f30e6474042f38b563e5a176c37f04cd09d6115827485d702e42c985b505d303b404c42e386e232a4336886485bf15d4440869c81ab1d5c06a42db8cda1f42168cd4b042a13ac3264203870e080a04bc1b9036e154c04b4011802200340c542cf832e26e40fc42cd84be12bc18840298b2600a2047c421011d091e14b824685971e1c17442058f2a0812164c39d05d50b060008b88857f000456642bd80022f0a122c0011721009e3c68026847b091411e42a795be251a146c3a518250a263a082fc850b210455342318f7a08c2136c3710f81091e1b8824684d7000416d424d8b5e090e1bd83a300f71e6403d828483433f6c0d08d1e84830e0c171423f8cc61ebc655423b86460adc16842378b360bba112c53d1e2d088626c8f44843f1e6c1dd421b84da09ac70142178b361dba10ac7970b8504d62ca8134841f3c2c6cc42058ce608143ae85530abe3abc1a18660840b0cfc1a58eaf0aae1982100c7ed0eed0436397810c83ff018403489b083e70b7c49089270cce24a20f4c5ad07f63e620efc0ed1f49076e1d580eb036d06f61d580f283470a4c795407b80f61d7a0d0c0df008505561bc858904f605540d441838b6a05a673d8adf0aa10576397872b0bdd055616a80c70bfd04861fd81be809b08b41438e91009a096a08bc5a90f3e0e8c3af410d8b5e)) (q (ReplayFast.packedGroup 6 0x99400642cb9ada2eca135c00d0932127c13589ec84f329dc6548a58845f16e4265822f0f262aea135c6b504bd09a65d78101825a04bc22c810083a703bc0e9426581de1abc097812d04be358c809415b873e075c0ad8330840708b411a820284bf03bc51b424d86f20aec7b08332846b02dc1354233873e075c32b833083f703bc35784ec83df0cb402541ed893e21fa0e9c233036b04b40978101805a0332006c9f7137a074c006810114fe2c7c134801509d209e2080c1d308b626f400681d3020209342ca8104820326440e9800d020a0fc41d18745036a07b41ad81010d1e26a450b89d30cd6127c0f88e0e82032b6c0eb8193016e0b6480681511ea20de417083e90cae16e450b8101053a24d4039849483db074c0068105036a0e5c0c883f1074628742748a1703da1cfc4d4829b04560dc4796802683db15cc05b8c31090506d61f8873309c607ec2748a1d0d2a285c333849f0ae6271c1b6829d1ced040632b8379032602dc56d81d705b24034170815107d23d4414e8101126a01cc2a34133852e0be208cc8f70392261a006c00d13ed03e647681c912fd00364de800d03a608d408c83f701f2121c06881b51442116c00a8132836b0fdc22d8015036a0b2c470881b04ea23ac14a89aa836b286447f88a5134d046650f800d09e6166c00681ed002a04640da85b9142223fa0f6c23503da22fc132849f05961a6447087c50a1907b6132849f05961a6447087c503de26a42b9859b04ca127c16588e310a6171c11a800d03a630c424a83fb06f219dc05b813109be174c16c8073005e038c7be895503da097a132c00d142d09662b98853105a153211ac1d3020a08d4006810509e6166c12c8015028e06d44ba81cf11fd096622d81d2846b25ec0e7845b120908361b98472836b127c12c41858f0e28ea006c00d1379046647581c912f900360e9800d042204620a5c1cf1201051e47581cf12c104660e9800d0f4616e408c847f002a106c18d81470b2a32ac2e18e9f011a19ec33987430b5a139c78a856f0a1e1ef420081848233074c00687a30b72052c082400d83a6003408c84f108b609e208cc00d09e2046411a847e8233287c4c881d3023200340828eb707120d3c0c984f1036a232c50e8265135106d62cd87fb1ce634942a786950a021c6c178849913dd046600681d30efe04640da820d04f32874114c901114a26a20dac119001a074c13c8a1f143a26441cc859b03261dfc4d48ca911961fec7398d250a9e1a5438d84d3036a08a4178c5ad07f62b2451b85d307290a6e4e982b7138d09e608c877f001a08d61208235120a07244ca42418982264a11ac399046a25f445288e8846b166c0e98379032616e40e488eb1952232c46a8e7310a634942a786950e36090447c8235091a0a6a120c58f114213da114c49505e227ba106c37909c106d62c783f3203905ce115829103ba0b8a08cc77f001a074c082845b02320482099c9ad114a2412090c979039e240a08cc901039e22944b04053838a2642006c1d306ee00540068bdb01020d2c02980b704820b64130841080a714c4082400d802a074c1bb8497001a138400a80b705b2147c00a80b705b20514618877f0ae628744e989c708fa0adc1928820801b005405b82d90cee155c2aa8c310efe0ddc27f82f7073a35ac3ac83bd040604b4114835101a2019c098800d005e102456483fb1ef2059434a86e10dbe0c7c09081330e3614a421f8a1f0b360e643b7805311ba26244c981191301014e1cb859d0ae61dbc28e82f911c2238c40d87fd04f206d402981731f5221243ef820d1c7e117c7284497802a041c0e943958aca03441ca849689c304d4270451f95b60544098812d159e0164071852e8a3b166c0818768801b0b64098800d114d080e1bc80b70482236c16c414b8b8616542d68eb70296080c80e839d010236742a382e502ca3de432788b68a373adc1ce8c248a27027404d8a2c84d31654126408b8116403210dc21b1a6209a469641fb874607ea286c1ef135113964d38ca914310b26333866b135507ee164832d09ca1ac40fd45018d2a1bac6b18e271b7614020a5c7a30b2a40741018d9d029513de5b887b0897f127c25088fe88e71e0460d42958f020a5219cc57f067106663c7850c8073347401c4037806e066213ac29704e908de3c38236886b133450a436b86c20daa141c435050509ae3db822d073e07e41bb826a847b1cfc11e43b38b4a0eca203c1e7104d0e1606882f885030e1434182808627127c50b415d8f2a08141c0850f1ada1554189867b1ade0574225414b87f616b41c385c31956052c38b85e51ade3de458584be84070e1c2ca819309ee080c1c38d630aa2101a0a5ccab0ce619ec2ca814b0b8616b40ad800908e5143e1c08d6d0a2514363338c0a84071aa460f8f090dbe080a203c1930b2a13dc3a1849107e610042034495892a27ba284c293134d0fd61c0870b062507be33581ee83a7278c0e589910a06278c0e9890101da11b40ef833f069605ec0c0833310ea06941fa8d828a07278c255c1d112ed068e1b181a286a70d9c1a943f5805e04a216ec9b9025902662c785b107ea02c404c41358b620b7409a80b1014a03946c181b8826b16c416e8157012e360c072813482af0dfc0ab81a483df0a5c36d41359cf60d2c2558098807707bc01d80370269) (ReplayFast.packedGroup 6 0x25417482ae819b284c05287d900d61d2c06689db133a26bc1b882751852279c11c8473140e167c24d89dd07922762066ca13014a1f6403583670f1e03344d089b3055619a41c6822b185227ec34c8101061e273c36b8289102220bc123821d0345033650980a500d630a44d483670f1e1f5446b87c70fb21d2c3d58c2d08da077c0768fa31b2e17440b08349067e053c4d881ff054a347428b832107723bac48d406b942e27dc066806b0592240c2518198838f3af44df4199819a2794159809d8d1e3892035c06b133a23cc335809d1a9a279c75e89af0822021e25182ee80d73af44d48199137a19ac159808701960a3c18c8d070d3201ac7c68d08810f161c3a18195010e0e1c18d8e9f1fe60e9c45c8285011a3f4c5d041998f2e227c19240cd819a27da080c7d9136635ac1d389f31b9a167c1c240cd880228744d487d90b0e30b40ef80ed033208542d58d4d1e2e071c3a18195143e03340808fd2819b1ce442080110a8600840668ba507fe0ee41978424842b089414a41c780d63e34249849108b2145c064843900220334094419983be30b41eb8d4b025606ea052c1c713ee278c052817584922642052c0a5142606642c4874b1a1a3c5c3d589bd01de05d435a84911bba04ba0ccc275142e278c2bf819911a6205c1b3874b05920854124824b92fa10544af4249838625da10ac99103221d2c16489a90b121e3c1b3857f0332235c3e38f2b11a6205c1c68cf9048e025411e81ab06fe271a052c9f7014a071e4f180d3932202d60e38900814b284c16e8765014a27944c981c3079a25e2052ca171426278c4c889a9038625dc16e80d3137a3a7c05280951a9636741c381930b0e169c78b80b506423e7c0a88405064e274c15c83a50e4e0b2a05ac0ef05560d8c3c4838f076e20bc4188e7310ce349434a80b5138e195c199835b1ac6150a05ac66b055602d2069c9f7049210ec125831b1d3e085404a876501a6263c4c1897d11d20c4c1b1834081a709d416889e111e6128c0698d3085a3168c0e388ff11d61e2433583631025092e4f28993038e240a10ac43b0b12064c13a8743070e3a7c6a588b9012a05140468399131e260c4be899506c608ac33585a9042a0b44326824b0ade1bec4c48529102a12cc2bc8ba287333a7c2c483871172023413a83991a9a279a1ccc7430b12064c0e388ff120a23ac2d48e85045619ac6a581451d3e02540e38bb7120a205410a82d10c9a218437d88f90a5215e426b424985ba09244c8427584ea14244f0427585420a5c4ce42498812285c2088d2711ba2384433881b0f8a26a434c839904560a5c13a82710dae03440968095040e0922208c765059e285a204ca17080319ac4d442dd943e353450e418183be03b40bdc17b03020b7214ac841036903fe2bf8667052a03fc43543ff92ce1c7c4b843d393aa1c7c50642618f4e14c202ccb1f143d00c612d8131025a09844cf803100b20f4c20880190a7a32ba17ec8d9143d003e09681b5025e004c00782fd00f90fde37486eb0886174a1fac32712cd0fce27e8a0a87d3247c50e43e587ca3bd4376433386fe1ee40a8833303550e563c28a1e87130a4c4d440e5826a03921a0c09d0cd60d04409435b8926124422c83ff12a90d4607386b50f950bbe17783418a9221aa191c32312cd0ace15582b311d50c964f1831f92ee0734480431993ce25ec0e6890484d709ac4f1431393061e244ca42f18936128c47a42cf93c61e2450f42b59a32287a147c51311ce027c47541e383c60cc2146c79f143d0a1e22d898684ff116c4c8426b854226f20b4c38302d1097e1bf88ee847308e44f38a1b0f1e288211cc2390f021e244f2423993c21e1450c414d885a053439d41db83b608e2100c795040a143c2f1820084b31cb43f68d6f07e90806353820083cb0e840ad41b78f46146a0c2c7a317e9059e1ba816682af0614520414d819e1a84356842d075e06543a286f10dea05341ae8239106a0792093c0ed03be053c24888410f7201a44aa40b187da06dc06f8551056a3b141a080b106662de449e4113947e1e0c52040e5870602dc0898157034a19dc0a8855301ca049a119c3870b2a1e54355841d1d5e20343788d6f0c5e1baa0f2c84103c9076e13f81da83eb002454141db971a203a0ebc377045a0a1c14681f5059d044e05b838315b60c640d283ed0ab205447a88112837313540b2415b9b3a11146a54137873a22fc22e40178e863a7c6ce8017014a2de40ed4127837204ac09340738e3e361a00bce9f014a352c1c3859503260e9c1f683331d8a242400b8673097900de0748072801300244fb400d8f26285a004c00d1d7a26440e582f10012278c00684e9177e13ca004c1cb001a002401b8bbf13c500de006800905e216e425681c91202002400683ad05e216742dc826b0122080c0eb868f142e0b240778bd702ea1ad4147823304be17644d489ef092a151c093887f04fa280c1e58e468013072c4f181c912020c7c0488a1f05e20c4c00680ef1d3e02546a582f1064a00dc0ad8009142e19ac09b8259140104de2948495152e295c09b8ace84b316742b985c704b221ec471884f1a4a119c34a83cb04be27ba01bc3251d3e22fc3ac803704a2271a192c8bf13510c7e0e589e3001a0e7c17885b908ba0242178c1c905e2240217bc1cb13c501ce039812e85e3)))) (q (q (ReplayFast.packedGroup 6 0x1c9c03186890bc61cd460c8c9f0da6320a010ca0b143e00d434780c302ca00841648a1680431d6439c802100631c7c4e9400f9ece2402003c06b1426001c007845b00b21e9c2e8853d13de27dc3d387d70ba214f41f2804f0f4e17443eb853d0b4a173c1df834b073a0d2446183770eca1554040803100ce0fdc354805d1402274c4de83cb03e20144700405d84ba1bb40f1865080a313ac1a68e0b0432364a027c7a70b4a173c2aa87d70ba214f41f28f97010207ec50e805101ba019c50089d3135226f41e5804e80a3162405e404f83e20a44700400f80d6116c0278a1300d6001c68a876500a2003c4fb40518f4e17446cb8543006e3e8c2aa886901020ddc1df834906960e7401881890e7226e40a1816305ca0b84225825d01c20fda007c7a71b2e3e8c43485d100a203741fb800f0d2a03444c88a0b1a26274a028c0bd1439013e0358059000f001c50b40138b0e1e942e7400780d6116c4fb809d00d6284c68a8007122e017400986671439004e50e89bd0afe03344c8869904120dcc4bb4007813a01ac5098d1500fe03342d280fd0d1e0b2404f80ef025a04bc0168007036a004c046848f07f601f2003c00709fe0ec40cd85891002076478b822500a21ffc4f7800305163ca424d84811a7e383c726804f07f1027e16480cd014a027c05387d51196234c7398817137a349c12540a786e60dc44b0409f859226ac4c98979137e0dbc04f85a3102502965cf85890d9e089413e89ef0936390c1e58989134626d42d1876a813b01fc0358a13143e1e7c0b888250d2e020203fc06b14260274052845b13ee017405a8a1680bb34542d38917073e1edc0778f6900fe03d409786b30166029c02e85df03fa006403e875903ae0c1438c8163180102d668a80cd122e287405a86670afe1a544bb89bd06e60824239859f131503363c08a1c816b2874066895f131602d44bf40cd8eca168c06680f30eb2062439c89d302da1c7c6c08d8b0d8e35d2079c5a301a611cc4de40d386da0dcc4b240cd92e208344db40a580d6116c4fb8a1300d634542d3809d014a28742bf80cd1b2e1c643bf89ef142e282c4d489910592126c2cf83710ed608244de8695073e074a066c06b013a284c68a80a5143a15fc2d38741142e282c4d4899112ee280416487810b3e027c6548371032212d446a881304121eec4de869508a22eaa05ec9a912ee28043aa89c6814b34542d381930b121b3c4008d0d1e2e02543bf8a1d014a27bc2a180030cae13742b78451142e15fc164849b08d221444698be304f1029668a8d0d0efe162478b8529143a20040a2853f014a00dc19940a59416280403689c6813b01ac50982fd00d6116c509806b13ee0ad404e8a1f1a2a11ac08b879f1d761a5438d8d970ba214a450b8a0b135226444bb89bd14020b2425a8371052e16841cb809f19f2204440c88631aaa3e3a04ecd15143901ae4f1806b142602744fb831f019a0d9c3a580a501a616ac10f86570236240450f80bd135205a40de83a7137a274c1dc83c5105e39cc5cf83f2819b029406980f3174e0332079c5ab143a1e840f583d0814b0c7c080874b01a6087c08d8a1f140224040528a0b1ad6274c05e89a9037a26f414f8c0f07de271a05ec8a502c102964808a010b12167c25a80a50eea0e0c05e81bd068606a44de89d3053e303c38f84fd138e237c78b81510f8614a45c78afc814b08a40b0409d93ee284c03580a5013a247c0a78a1300d6029404e891f01e6160c4378a1d0afe16ac38c8b9f0b0611b40ef80ed185a06ec19f834b00b604ac46784f5027e13ec37d8a7d119639cc5058a1f09fa274a079ca1300d6029404e83e9030215fc1b3891701e6282c5008977096a167c0ef80ed185a05ac09689d3012a1c7c27e88dd11be1fd446687c3033e1d44267850a81e7087c50f40a580d6284c05287d9137a029417980f3029f087c08dc395143903ce1798a1d01da053a052c5a701e6046c05280ef04d1046e07985891e2e26f435780ef04ca0a2c097841f092103ce079877f1a1a05d2079c17501e6287c2c4810102f603a419983890e82046c4e3417b8202053e4d4866d1952234c40b894f0259046e1b3838d135226441158353195206441718d23119504065d38a1c81e72e9c3cd886f130a10ac355880d029e0ea42e980e90a2a1a6c5c6889b0d221b92035c9f700d6278a05ac3730b3e11ca035ca1300d604040bd8a17016a0b3c4808a1f039a25dc2c481bd0eea0e0c0d489bd012a02ac05e8343028a03fc34c808701e6274c50e8663069606fc1aa8a0b0df60b1446e881f0476271c08d825c837f35ac2d581950b121dd41f784b1017a0ee41978ff30a962bf41a78335037e121429e82f11c6505ee50b8a1300d602d40ef8c2d01da040416789170fb2287c4bb89bd04d6274c1b281c302f6282a0e1c91511ca1f1c1938f2a8203284c03580b51a3e3f741e383af08da0c92066c979039a240a05ac9e3132202d404e89e2814b25fc0e18962813b245c0ba406b942602940668a1700d604044ce88f3055a276c25186670e9602720cccebd135d04064fb806b0e961a3c4d4810102c33af44de41018f1e0d9c3ea88d3102e199c159838d114a0d4c6ab8247012a0a3c604827b047a097a066ca13014a01ac3a585ab0fb203344fa89e1134e26ec3368c290472139446988171aae) (q (ReplayFast.packedGroup 6 0x280a086c39b0726275a085ca3b0f1a28fa081c0ef03d10406229883c81ff15dc2b9896c81c716d47cc40cb8196279a05ec78b143d00c60188a1e80d712fc05e88f6809b03ac1d58195045a0df418b80bb113a0132022c045137a003c03540738b32129c081891480d704140358bc909fe16e432b8541187e264450f875903121ce44e9816d00e502b61b7881280d72f241ba84f917921d644c881c509fe06244bb84ff0cae285c4e9816d053a02b200cc58b08a603a407180a900d60062006c00d13c502b62dc8c3f0a8235ca045ca4f0f26291a03dc98b038a25c2022ca0b01ea011403d81c5001233f44bb407b801216740228375137a003c2dc801500f6098c0e4831d1d52106c47589030b2602b411581a91212022c48287830b5a114c20182551f321a54068829105f101ee00a80090b3a16e403d81c9063a23fc47589050b26195c113829704561e1c34c890905f20344072407b802a00242dc85af00f6072418e88ff11d6240c754809501e503d6007899081170dd43a283a30f3a16bc3bd808b078103ce115829708c2009a078ca470f222942061c2ed15cd011600780c3008a072c526804503a2072c0708a26808b2a0c070804481cb16b46a440e185da002206ec78d03d9036e2ba8027094a220206ac16d1b0d033e17683e081872b9c007c00f1379026634c822b0265003e00789c680a316d41bc85dd00862d02007c00f1852003c067805114fe347c07883af0b6e2b7c7ee801506ea1d142dc865715b6255406d8541187e29545bc82d91192093a028c00f019e06b453f8d1f01e20ebc2db8adf06ea03344aa8479065a0142020c787052e0262007c00f013e030c00780410efe033c278897707422f12067c00f13c501064f1804103ca25da020c9e3143e25dc0678901074228744fb85b508ae229456f8a17135214c456d8040819f0e8421340cd8012031e2c9901d018e06aa065c4fd1395030e0a5800f013f116c4f1409b8d2a042a017c0b9023e06840178130801f003c4e340998b361a6433587f8801f003c4de40518b6e0ebc56f8fdd0022249468f837f0cae312c04c891a801f30d46148c350136003c45f84aa802f1e2c0e88a40801f003c3c9878b00a1003e50f83b10b72005c0e887af10fa25dc6a78135001e282c61f854113a61ce438f8e5c802f0e042dc81d1013e00244d4897714160a4c00b865713a61ce461f85410e3e38ba04fc591169e065407685b508e1026e0e8809b013e30d2052caab0251027e0728976809f013c4b3409b986a083c50f81d1013602944b081350cae26944d18c2d03be027c4cd40a58186032c32b8009185a077c0b580a50d2a049a052c00904560a4c1b1838d042e237446f88e111ca23343e1881b0f8e32a41388f2b139e27cc05289f0819700240e8896d1952232c739810f185a0ffa061c22b05260d8c0e882eb01da16d48038c2d0d2a259c144882f07ea3caa04dc979026a195c5018a0d185a077c4ea83d302d6026a05ec4a7094227d205ac02d1f15014650b8051143d02ce25089f681571e4451f40a585f610da04fc16b013b1c7c04dc4fd0fa610da027c299064e013a04cc745032a04f40ed835c811b02e4096408786f21c8202ec59300b902060af809880ff01a40c340598b1a1c0c14040518f2a01441c080cf00b21a9c0a6407d9a9636747bc81de80cf02a4033402184560a5c010406b87c611da033c31108f60f8c22a801880c716cc0778b9680bb16b405c819308a6104c17a400f8b2a02c41f68333001d00ee1c385951a0200ea02cc795021a0572028c2050f2a08040c6873104b1013e1c788328043204c17c80951aa1003e65586710b85001e509806b000e27dc0078155009e098401085ff01a20e843d387d7174e287402e8900809f27dc010800f00a23af402c8901142e0334027405185aa014450f40598b4a004a028c1170f3e14642e8400f801e21a400789f700422e7c15a85890042089448080510b4a0e42028c9ef093a2004367809503261dfc3d28003143a285c500804f07960e7c16d811d13520db43db822d201a271a010c0210f4e365c4fb802100a221a4031805880bb017421780bc80c73af448082610bfe03441d087a700bb26f44d480bd04da08ac1ba881107822064196826f13a501660108869001d0146080802193ee285c0108d1500b2017450e87811416003c02880ff02c101462cf8ebd00a1017668a802100b228740aa89910d9e195c480880102b20de47b089c70b4e1e04333857f012a0db45f1820911a61a544288339009e11444e6849280b30f7450f405191ce0834476402b92be05b44b34021942e3454010802b00b2033402888c30d1e032c14782c91a1d0146066805080b33454010800f0bfe3af40688a1d0cce240450f8a0112ee26f404d846b0d2a01642be89c706ea209202cc2a309461fcc3fb88190fca1f14139812304261b62015ca170efe0a340078ebd00a100862c48fa3142e345436788011a32008401a8379032600ac0f38059073e1edc11684070371016668c877f143e0146480804f943a03fc4de402b8d9e34542c488011a3200840558a0b0efe287c01a809506f2064c33180d504a6240404389bd073e013c0f7815112121ce44e989cd161e1c7c015404f940212d450e81451ef205944e384d5009e11f402a85071701013e09c81d509aa) (ReplayFast.packedGroup 6 0x282c09980db11f2106447a404d88b60482024c45b11d900fe58f8a1680772c7c082803101f200340188241007625f44c788e901e6229404a8ea9023100ee0068031048215d42ce81c911d623fc01380f311aa02544298ea9057601dc0874031801a33f4002400d8b7200ec006813d007e1dfc018837b001a00ec1e183a1039213ba01fc4e9001b00ec01f800d007600c40e484f1002f06144c8400d8076005c7b1800d009a07141088048801b00ec0068489039e044a026c00d121d012600689188083016c0c3403b80761dfc2dc8041086a0124027889f039e0132027c03b0082022c0e48048809b28ec3c98a30809300342684041807606b42744031920200360268041006200340ab845b00910136020800d006230a40d6810b038a122a024c1c509dd0106018800d13c61e4c3c581d10396030c6148a3c806300c40208211001a0412020c03b001a044c02081c50851010622d803080772c7c018c031007d005e00b89e2806300c40e58031038a00345184031806200343a78048806300340558b4b038a03c2006c0310076003412184f2801b003401dc77f006200ec21081b6807700ec01fc0bd13c500ee11980318062121c3bf8535099a00c627883f1023500be002804d009500ae6a780048047008c22d80050b7200ac067898103962702015c005001e03ac046812d019602ec0254023800a04240028503004600bc5e440238a06008c2dc87ad000a047c05c84ff143a00ac0ac815305ee2644058815f014a025a015c2c30b721c5461f854108fa396a011c0051a9e140a002c009141601bc01d8005138e008c02c400593ee01bc02c803b00620014027859d001200fc0158a171352037461f898d06a20932015c03f06da00ac09c8059009e16740048c31016e30fc23e82d90ea2051446a806d10a633ec4ff403f80562872018c009141616e401580050f5201640278091007e01144e3804f0b7200ac3d48059007e27dc4de8397006204dc0204005800a01f2011c2350095001602c803b00de080c02589c700b200ec037820300960de47a78331009e00ac02c803b00de080c02589f7027216740c880090b72021c50e89a903ba00142e0812900462802037c07b13ed00c6018804f021a00ac0228191001202746188a1f143a26f44d4829b0e82153c1b6806e813b00c439c85b90e2a30fc2a0809d08fa396203dc045138e00ec03d802b143a26f40b989a880470e7475b824d0b1e40740748037025e27bc2a282c700be03ec011407b808a00ac02c8c31016e0b640a289c7143a01b4500403b8122013a015c04f0056024445f804b007627dc0258a17093e271c12889a88083287c50b8041135100ae02c8bad008a013c0d78009005606dc03d402b809e06bc004805908de0e740c48bad008a06b40e287a300621ce46c681b7005501f60048a0a80b30bdc027c27f13223af402780f500b230a403e40d593e2048c4fc407d81ea01f402280090b7230fc2a087ad0e2a136c72d407d808a01f202ccc29001203b402285b901aa17046168541065e0ee401887391c6d013e0278ebd1321013e4c880f5009e116c614800900b203844f5849f01a903fe4ce81d112c103b64ee81d112e103864b681d113b5013e4c88ebd009d032e4b281d11381013e0278b1f009e31ec07a8c31019630a44c1898712fa25fc4c9832906a5032e1ef8990809f09fc02780cb1322002402c40cb801231dc0768c2d052a077a02cc58f0162077c23681bb067e04ac0d4404f81ea032c13f8c31001231dc02c8c2d03be0dac0b5804f03a2279c0fa89cb056e3e6c181404f92f625c44b1804f12d1035663b80d503a2279c0fa89af01da30b40ef89cb1a220adc10d8f9b06010356004897b12e2258c4b48361185a013a065cc31019603544f78499050d035606a81d113b612644ec40d592da12644b540cb986209fc07f800918ee03840e889d903ea2a1406a85c710f239cc61680ca81c331dc07f800912f625c44b589690b3614b42e388791ce630b407040598d06163402c82810e1208c43de8b1480cf162c03341438af60c52055c0ab146104de48b8136826b16d409a412786c2049a035c06b000d03361bc80cc827b08bc54440c786f2031a072c0e901c904e60fb8006808b0b0c0224135832a0f6206dc59901b502765588abd013a29ea094c4b51952232c39f81770251008634c802082670524036412987aa32a2093c38b04ad021604280391cd5036e29680da80db14ac03641238a560b7a087c989039223e2070c1d101c2043c4bd40e183a20ffc4bd40d58a5a2772061ca2503a22912025c2c3008a3af44c882c3035e16740e281cb01c2012c06a8045133a25a44f283ad0186195c00489db150203740ce89e081ab012c07081c9035e16e41ba80910cae13e4480875919fa1a3c0048c3f0a82062450e89a901aa27444fa8a090cda05b46c240d58cd20aa4715404b85ee0384025809080ef002403580771415012e32b81c9035e0b0c2dc80450096240467e8009187e150406a8a0a80970e7c196804b02cd03860e580e113c60b0c3cc885b008902760b6809c81c30bdc0d782c30b72011404885950cae048c3ac80e10666062439c8c3f0a82039c50580311b0e06c46a2412383922402025c04b0f59035639c8189006203544e9411d8062282a08dc9e30f22287208bc5750ae2))) (q (q (ReplayFast.packedGroup 6 0x285c50580350b3e00442ff802f0cc6035c00d82ff019210c47688095002e25e44d5801f815a26fa00bc59f014e26f440989a88023161402986d100aa00c417f87e100fd00060088035000a005c2c2883905ae1dfc78b800300d2001416b877f000600041ac83770b0a20e40f384b904b60ff4060808905fe06cc158802509d604745f682bd040e327a00bc005073e08b4008805d0971004600284530b4e1614008818907420a9a008c0050b0a20e42d38f17004600d4003839d0eb2007c19580170e32240408a805306ee02bc1de830b002200a40d98068802f007c2c28f1708a6169c2a180171dda3b44331801d0881005e2a18759073a014c1bb83bd0ca60c1c0158441095e005a015cbc10072094c041835c803f0e7416b877f0b4e004c2c28f17107206542ff81791d7a297c023801f0a8611040288ed10182035c015401f8b4e161438c83db09863b445e085e70bda007a011c035000a161402d80330046011c09f818b030e0e747ad8a5f087e00b4768403380b601e425480331da100d6002845b066e06241ce8d470a2200d400180370082065c02440378b0a04bc09880610152169c229819717d100d6003845b03121d6401a804d000a0cdc2c2803d05ae3c5c032803700d202ec054803f032e04fc023840f0616013c0388056805300a4023814108c501a62d385851f3200c42188bc080cb3b3c2638f330261018e00184c480bb1acc76982fe80b33dac002405597e21fba029c32b018a1132021c3370b0a1c8c6b38f1705ae011c24087a7010a01440218bc0807f049405a403d8a7e00fc5c3403586563a0a014c22d06ee0e7c1ae400780a61ae415a80051002051400385890b4e004c02a82d70efe169c00984531ed639b436780b9100200d42c483791a32064c001804702de04ec2a1840d03c200a407b8bf11efa00f45e04055844a1c64505800505ae1dfc7b585291cda28744d48991140215ec1b88669096a082402a8695138e1c8c17f80651245014e4348a168073112401c89ee80a31364264402784ce0d1c013400f87761dfc0018ba10b4e16240c9805108a6003c00a405188a60ecc00a404f8582091410582be809b0134004404b809625e2026c005007703bc0268f6b1ace3cf401d8722809733f40024049827e011e2c28453012501165cf8008808710c42a1403f8aaa175a01ecb9f044a0faa01cc039034e023c111403b80be10e445d4039834e00e4211840b19dd00e667484171c7d00c622985a71ace00e4249402f8b0a11d4368402b8b4e160c38c82ff0192006c02740299142103403282fe8037178c345400b832e006c073800b0152001200dc1970036044421e81f88037008c00e8663068a064c062841b0b9200a400d801d0cc60ed40f940298f4e2012011c00b0612005e1ab8345003a198c1e740118a0a09dc0518046800f001c0638004800f116c00b833b1082008c008837900a216d414280070349008e73680048023005c22d83a106f200442ee901b089e152a00bc3a106be05e40bf840d0009001e1d080d9168100160028006801b14f4006401587761dfc5d085ab0b12064c22980150006150c220816f1d9e06a405f81351f11005622985890052010c7f98f8901c601a474481a8801f0cd40f0833f0bba28aa006c5a513f900265098005801a00240e881cb00620014007838f002a257c00b882f1ce6026c10b40178012074400a81cb12be00c401189710142258c01789651ad60c8c4b3800d000a0ec40d1812701fe0a8400b8974802b0034018800505d600c4006800504ce0d1c08f80230012072c015400f8046003401880050012072c0e8800f12f62654507801505da047c0408d6b144227240a28a0513ae12dc0a14023801a00c400481cb00462642018cc350011005e05d8685067a04b416680df06d1002600b809f00a6002200bc14b0013002400b810714fd005e51880098012278c75e803e8013278c00b800900a200fa004c031008a2c0401d80b3074200245058379007a060c5004045808a03d40e488ee802f012c0248017147e012c02480170b721d841088efe802f28740e4801713c5012602580fd0092016409080fd13ca090450c81c701fa090406683a106f2014407e8a0b0482003409c80730306111a02cc04b1ec6016402581e515e501660258049146203f4573819913c2003c2dc823f046d012e0258976809b03bc79e810301ca224a025c04b009a00c4481404d93ca012e00a89008093012c02481c9001e0132024c00f0092017402c8048805f0034017804480bb2a440188a4280b3003c00a897a809b01344ca404f978204041f1800302690136007804d0742056c510404d801e279a025c00f14810126007895c807b16640068122805701744c5402780ba047a00ac00d0055003e00a800f039630a44c84015986a003e4f1800d001e00540318004802b003c75e8b00801f06b4024845b0092003c2db8027163e003400a8a0b0b3229fc736803d00d604e461f80d50b8e21ec4668a1717c62872024c105007f00c4580403b80622402013cb1f001a00ec2db800f004e00c4066803d1416045c61f8599143a0db423e875111aa214c2e3805100d5009e01d802712c6073c02440278076116c01d800f009a00fc02580d3028e03cc1478f6301e6025401388cb04561cfc00688e711ee063c37c88f11ad6) (ReplayFast.packedGroup 4 0x2e007890080030004192400980160022006c00d0011004e2c2800880233dac004400f801200142c2800f04ce02e41a3813100223b3c00b8f6a8023009c002400f801200140088131001e004400081bb0025004600a8005002210fc21c80090b0a3b3c0928d66802b00240028585002200545cf800f00c9005600280150022000c00bc0090b0a169c00b8d67024a01d42208064802f00242d3805f05060b9c2204015801200142c280150b4e3b3c229812509260f9c7cc4015800a00242c2800f1d9d004e0ba89e28023016400440038012000c3bf830c800f001c004400f8b0a3e8c3bf84530b4e039411280630151002e2c2800f044a0052000c009000a0b5c00285850efe1e9c3cf80111e2e002c2a18001007601a2000c0050f3e287c00885851e2e1dfc00580650176025400085a30f4e285c3d2800701a2049407789a9002619a404c89be8027168c009801f0095004e2d180a7004226f2005c5a70e32000c0058197003a0064331812f1ace017c033400b809a169c169804309760062000c7a70002002a008c7a700020b544c881c1000e25da005c2d5132100060048007000a16142d38f17002600040088ebd009a014c3688ed1098e119400d8f7b044210cc803800b02f9004600080050b0a20e450f82d70efe169c0098f17000e)) (q (ReplayFast.packedGroup 1 0x240ca800306763d740054013801e0114000c007000100267b3800a800f001c00280091321001e00581af000e3e02001c00d0006004c2298fd30021) (ReplayFast.packedGroup 0 0x5001e000c00680008007004400380130a86))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26271 : (runProg 6 (evenMask 217) (s26271,get4 s26271 0) p26271).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1.H2 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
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
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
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
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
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
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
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
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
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
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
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
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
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
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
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
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1436 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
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
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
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
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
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
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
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
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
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
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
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
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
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
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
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
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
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
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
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
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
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
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2857 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2858 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2860 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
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
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3022 := (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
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
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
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
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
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
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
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
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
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
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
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
  have Z4109 := (m.poolC true [11, 59] [16] 0 0 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4111 := (m.poolC true [11, 59] [32] 0 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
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
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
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
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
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
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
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
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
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
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 58] [12] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6353 := (m.poolC false [17, 23] [12] 0 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6355 := (m.poolC false [17, 23] [60] 0 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6373 := (m.poolC false [17, 43] [12] 0 0 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6375 := (m.poolC false [17, 43] [60] 0 0 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6377 := (m.poolC false [17, 51] [12] 0 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6379 := (m.poolC false [17, 51] [60] 0 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6393 := (m.poolC false [17, 58] [12] 0 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6395 := (m.poolC false [17, 58] [60] 0 0 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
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
  have Z6473 := (m.poolC false [23, 53] [12] 0 0 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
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
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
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
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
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
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 63] [12] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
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
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 58] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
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
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 43, 58] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  intro h12 h16 h20 h60 h76 h80 h88 h103 h104 h124
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u84 := (R u20 Z989 20)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u17 := (R (R (R (R Z4109 u12 12) u60 60) u76 76) u124 124)
  have u81 := (R (R (R (R Z4110 u12 12) u60 60) u76 76) u124 124)
  have u33 := (R (R (R (R Z4111 u12 12) u60 60) u76 76) u124 124)
  have u97 := (R (R (R (R Z4112 u12 12) u60 60) u76 76) u124 124)
  have good : Claims4 f s26271 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3472,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u20 Z990 20),(R (R (R (R Z5039 u12 12) u60 60) u76 76) u124 124),(R u20 Z990 20),(R u20 Z990 20)⟩,⟨(R u103 Z1808 103),(R Z6466 u88 88),(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u49 Z2532 49),(R Z7568 u88 88),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R (R Z193 u76 76) u84 84),Z3765,(R (R Z193 u76 76) u84 84),(R (R Z193 u76 76) u84 84)⟩,⟨Z1191,(R (R Z5735 u60 60) u124 124),Z1191,Z1191⟩,⟨(R u103 Z2015 103),(R Z6622 u104 104),(R u103 Z2015 103),(R u103 Z2015 103)⟩,Z2774⟩,⟨⟨Z356,(R (R (R (R Z4748 u12 12) u60 60) u76 76) u124 124),Z356,Z356⟩,⟨Z1382,Z6030,Z1382,Z1382⟩,⟨Z2196,Z6953,Z2196,Z2196⟩,(R Z2970 u60 60)⟩,⟨⟨Z556,(R (R Z4924 u12 12) u76 76),Z556,Z556⟩,⟨(R u93 Z1533 93),Z6284,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u45 Z2338 45),(R Z7375 u104 104),(R u45 Z2338 45),(R u45 Z2338 45)⟩,Z3266⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3566,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u20 Z1006 20),(R (R Z5056 u12 12) u76 76),(R u20 Z1006 20),(R u20 Z1006 20)⟩,⟨Z1830,Z6496,Z1830,Z1830⟩,⟨(R u49 Z2579 49),(R Z7653 u88 88),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z269,Z3820,Z269,Z269⟩,⟨Z1210,Z5800,Z1210,Z1210⟩,⟨Z2045,Z6670,Z2045,Z2045⟩,Z2815⟩,⟨⟨(R u16 Z373 16),Z4804,(R u16 Z373 16),(R u16 Z373 16)⟩,⟨Z1413,Z6076,Z1413,Z1413⟩,⟨Z2238,Z7088,Z2238,Z2238⟩,(R Z3020 u60 60)⟩,⟨⟨Z714,(R (R Z4957 u12 12) u76 76),Z714,Z714⟩,⟨(R u93 Z1582 93),(R Z6372 u104 104),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u45 Z2395 45),(R Z7502 u88 88),(R u45 Z2395 45),(R u45 Z2395 45)⟩,Z3304⟩⟩,⟨⟨⟨Z87,Z3641,Z87,Z87⟩,⟨Z1108,(R (R Z5191 u60 60) u124 124),Z1108,Z1108⟩,⟨Z1860,(R Z6540 u104 104),Z1860,Z1860⟩,⟨Z2626,(R Z7742 u104 104),Z2626,Z2626⟩⟩,⟨⟨Z292,Z3856,Z292,Z292⟩,⟨(R u93 Z1299 93),Z5956,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u109 Z2128 109),Z6793,(R u109 Z2128 109),(R u109 Z2128 109)⟩,Z2845⟩,⟨⟨(R u65 Z452 65),Z4869,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u93 Z1485 93),Z6146,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R (R Z2291 u76 76) u124 124),(R Z7150 u104 104),(R (R Z2291 u76 76) u124 124),(R (R Z2291 u76 76) u124 124)⟩,(R u45 (R u29 Z3121 29) 45)⟩,⟨⟨(R u16 Z779 16),(R (R Z4980 u12 12) u76 76),(R u16 Z779 16),(R u16 Z779 16)⟩,⟨(R Z1655 u80 80),Z6395,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u16 Z2453 16),(R Z7523 u104 104),(R u16 Z2453 16),(R u16 Z2453 16)⟩,Z3328⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3710,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R Z1145 u88 88),Z5477,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z1937,Z6578,Z1937,Z1937⟩,⟨Z2731,Z7844,Z2731,Z2731⟩⟩,⟨⟨Z329,Z3884,Z329,Z329⟩,⟨Z1347,Z5996,Z1347,Z1347⟩,⟨Z2173,Z6833,Z2173,Z2173⟩,Z2871⟩,⟨⟨(R Z507 u76 76),(R (R Z4906 u12 12) u76 76),(R Z507 u76 76),(R Z507 u76 76)⟩,⟨(R u29 Z1501 29),Z6210,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 Z2320 109),Z7309,(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z3208⟩,⟨⟨Z926,(R (R Z5008 u12 12) u76 76),Z926,Z926⟩,⟨Z1755,Z6428,Z1755,Z1755⟩,⟨(R u49 (R (R Z2505 u17 17) u33 33) 49),(R Z7543 u104 104),(R u49 (R (R Z2505 u17 17) u33 33) 49),(R u49 (R (R Z2505 u17 17) u33 33) 49)⟩,Z3386⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3501,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u20 Z994 20),(R (R Z5043 u12 12) u76 76),(R u20 Z994 20),(R u20 Z994 20)⟩,⟨Z1818,(R Z6473 u88 88),Z1818,Z1818⟩,⟨(R u113 Z2552 113),Z7582,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3793,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R Z1196 u88 88),(R (R Z5744 u60 60) u124 124),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨(R u103 Z2022 103),Z6630,(R u103 Z2022 103),(R u103 Z2022 103)⟩,Z2781⟩,⟨⟨(R u16 Z361 16),Z4753,(R u16 Z361 16),(R u16 Z361 16)⟩,⟨Z1391,Z6048,Z1391,Z1391⟩,⟨Z2209,(R Z6978 u88 88),Z2209,Z2209⟩,Z2989⟩,⟨⟨(R Z561 u76 76),(R (R Z4930 u12 12) u76 76),(R Z561 u76 76),(R Z561 u76 76)⟩,⟨Z1553,Z6352,Z1553,Z1553⟩,⟨(R u109 Z2359 109),Z7390,(R u109 Z2359 109),(R u109 Z2359 109)⟩,Z3273⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3595,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1042,Z5093,Z1042,Z1042⟩,⟨Z1834,Z6506,Z1834,Z1834⟩,⟨(R u49 Z2589 49),(R Z7667 u88 88),(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z277,Z3825,Z277,Z277⟩,⟨(R u20 Z1214 20),Z5812,(R u20 Z1214 20),(R u20 Z1214 20)⟩,⟨(R Z2052 u39 39),Z6682,(R Z2052 u39 39),(R Z2052 u39 39)⟩,(R u103 Z2819 103)⟩,⟨⟨(R (R Z401 u80 80) u104 104),Z4811,(R (R Z401 u80 80) u104 104),(R (R Z401 u80 80) u104 104)⟩,⟨(R u20 Z1424 20),Z6084,(R u20 Z1424 20),(R u20 Z1424 20)⟩,⟨Z2242,Z7093,Z2242,Z2242⟩,Z3025⟩,⟨⟨(R Z720 u80 80),(R (R (R (R Z4963 u12 12) u60 60) u76 76) u124 124),(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u93 Z1592 93),Z6376,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u109 Z2411 109),(R Z7506 u88 88),(R u109 Z2411 109),(R u109 Z2411 109)⟩,(R Z3311 u124 124)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3647,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1118,Z5272,Z1118,Z1118⟩,⟨(R Z1867 u104 104),Z6548,(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨Z2666,Z7761,Z2666,Z2666⟩⟩,⟨⟨Z296,Z3868,Z296,Z296⟩,⟨Z1321,Z5966,Z1321,Z1321⟩,⟨Z2145,Z6799,Z2145,Z2145⟩,Z2852⟩,⟨⟨Z478,Z4874,Z478,Z478⟩,⟨(R u93 Z1489 93),Z6160,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u45 Z2297 45),Z7202,(R u45 Z2297 45),(R u45 Z2297 45)⟩,(R u109 (R u93 Z3151 93) 109)⟩,⟨⟨(R u16 Z786 16),(R (R Z4990 u12 12) u76 76),(R u16 Z786 16),(R u16 Z786 16)⟩,⟨Z1712,(R Z6402 u88 88),Z1712,Z1712⟩,⟨(R Z2482 u104 104),Z7529,(R Z2482 u104 104),(R Z2482 u104 104)⟩,Z3351⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3725,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1155,Z5544,Z1155,Z1155⟩,⟨Z1948,Z6592,Z1948,Z1948⟩,Z2749⟩,⟨⟨(R u103 Z333 103),(R (R Z4734 u12 12) u76 76),(R u103 Z333 103),(R u103 Z333 103)⟩,⟨Z1353,Z6004,Z1353,Z1353⟩,⟨Z2177,Z6842,Z2177,Z2177⟩,(R (R Z2890 u88 88) u104 104)⟩,⟨⟨(R Z511 u76 76),(R (R Z4910 u12 12) u76 76),(R Z511 u76 76),(R Z511 u76 76)⟩,⟨(R u29 Z1505 29),Z6226,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 Z2324 109),Z7313,(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3232⟩,⟨⟨(R (R Z931 u81 81) u84 84),(R (R Z5014 u12 12) u76 76),(R (R Z931 u81 81) u84 84),(R (R Z931 u81 81) u84 84)⟩,⟨(R Z1761 u97 97),Z6438,(R Z1761 u97 97),(R Z1761 u97 97)⟩,⟨(R u113 Z2511 113),Z7547,(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3417⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3527,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u20 Z998 20),(R (R Z5047 u12 12) u76 76),(R u20 Z998 20),(R u20 Z998 20)⟩,⟨Z1822,(R Z6480 u88 88),Z1822,Z1822⟩,⟨(R u113 Z2556 113),(R Z7611 u104 104),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3799,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u20 Z1202 20),Z5752,(R u20 Z1202 20),(R u20 Z1202 20)⟩,⟨(R (R u103 Z2026 103) u104 104),Z6644,(R (R u103 Z2026 103) u104 104),(R (R u103 Z2026 103) u104 104)⟩,Z2785⟩,⟨⟨Z365,Z4770,Z365,Z365⟩,⟨Z1400,(R Z6056 u88 88),Z1400,Z1400⟩,⟨Z2220,Z7039,Z2220,Z2220⟩,(R Z2993 u124 124)⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R (R (R (R Z4934 u12 12) u60 60) u76 76) u124 124),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u29 Z1564 29),(R Z6356 u88 88),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u109 Z2363 109),Z7490,(R u109 Z2363 109),(R u109 Z2363 109)⟩,Z3280⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3615,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u93 Z1077 93),(R (R Z5145 u60 60) u124 124),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1846,Z6514,Z1846,Z1846⟩,⟨(R u113 Z2604 113),(R Z7680 u88 88),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z284,Z3830,Z284,Z284⟩,⟨(R u20 Z1219 20),(R (R Z5850 u60 60) u124 124),(R u20 Z1219 20),(R u20 Z1219 20)⟩,⟨Z2056,Z6708,Z2056,Z2056⟩,(R u103 Z2830 103)⟩,⟨⟨(R (R (R Z405 u80 80) u88 88) u104 104),Z4840,(R (R (R Z405 u80 80) u88 88) u104 104),(R (R (R Z405 u80 80) u88 88) u104 104)⟩,⟨(R (R (R Z1463 u76 76) u84 84) u124 124),Z6098,(R (R (R Z1463 u76 76) u84 84) u124 124),(R (R (R Z1463 u76 76) u84 84) u124 124)⟩,⟨(R Z2264 u12 12),(R (R Z7110 u88 88) u104 104),(R Z2264 u12 12),(R Z2264 u12 12)⟩,Z3043⟩,⟨⟨(R u16 Z729 16),(R (R Z4969 u12 12) u76 76),(R u16 Z729 16),(R u16 Z729 16)⟩,⟨Z1606,Z6380,Z1606,Z1606⟩,⟨(R u109 Z2421 109),(R Z7510 u88 88),(R u109 Z2421 109),(R u109 Z2421 109)⟩,(R Z3316 u124 124)⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3675,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1128,(R (R Z5310 u60 60) u124 124),Z1128,Z1128⟩,⟨Z1871,Z6556,Z1871,Z1871⟩,⟨(R (R Z2678 u84 84) u124 124),Z7782,(R (R Z2678 u84 84) u124 124),(R (R Z2678 u84 84) u124 124)⟩⟩,⟨⟨Z300,Z3876,Z300,Z300⟩,⟨Z1330,Z5980,Z1330,Z1330⟩,⟨Z2156,(R Z6810 u104 104),Z2156,Z2156⟩,Z2858⟩,⟨⟨Z491,(R (R Z4891 u60 60) u124 124),Z491,Z491⟩,⟨(R u93 Z1493 93),Z6184,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 Z2312 45),(R Z7207 u104 104),(R u45 Z2312 45),(R u45 Z2312 45)⟩,Z3181⟩,⟨⟨(R u16 Z793 16),(R (R Z4998 u12 12) u76 76),(R u16 Z793 16),(R u16 Z793 16)⟩,⟨(R Z1735 u33 33),Z6410,(R Z1735 u33 33),(R Z1735 u33 33)⟩,⟨(R (R Z2486 u80 80) u104 104),Z7533,(R (R Z2486 u80 80) u104 104),(R (R Z2486 u80 80) u104 104)⟩,Z3372⟩⟩,⟨⟨⟨(R Z163 u12 12),Z3732,(R Z163 u12 12),(R Z163 u12 12)⟩,⟨Z1170,Z5608,Z1170,Z1170⟩,⟨Z1969,(R Z6604 u104 104),Z1969,Z1969⟩,Z2760⟩,⟨⟨(R u103 Z341 103),(R (R Z4739 u12 12) u76 76),(R u103 Z341 103),(R u103 Z341 103)⟩,⟨Z1357,Z6012,Z1357,Z1357⟩,⟨Z2182,(R Z6856 u104 104),Z2182,Z2182⟩,(R u113 Z2921 113)⟩,⟨⟨(R Z534 u12 12),(R (R Z4915 u12 12) u76 76),(R Z534 u12 12),(R Z534 u12 12)⟩,⟨(R u29 Z1509 29),(R Z6246 u88 88),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u45 Z2330 45),Z7318,(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3237⟩,⟨⟨(R u20 Z941 20),(R (R Z5022 u12 12) u76 76),(R u20 Z941 20),(R u20 Z941 20)⟩,⟨(R (R Z1786 u33 33) u39 39),(R Z6450 u88 88),(R (R Z1786 u33 33) u39 39),(R (R Z1786 u33 33) u39 39)⟩,⟨Z2522,Z7551,Z2522,Z2522⟩,Z3430⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),Z3536,(R (R (R u65 Z34 65) u81 81) u97 97),(R (R (R u65 Z34 65) u81 81) u97 97)⟩,⟨(R u20 Z1002 20),(R (R Z5052 u12 12) u76 76),(R u20 Z1002 20),(R u20 Z1002 20)⟩,⟨Z1826,(R Z6488 u88 88),Z1826,Z1826⟩,⟨Z2575,(R Z7636 u88 88),Z2575,Z2575⟩⟩,⟨⟨Z261,Z3813,Z261,Z261⟩,⟨(R u20 Z1206 20),Z5768,(R u20 Z1206 20),(R u20 Z1206 20)⟩,⟨Z2041,Z6658,Z2041,Z2041⟩,Z2796⟩,⟨⟨Z369,(R (R Z4781 u60 60) u124 124),Z369,Z369⟩,⟨Z1407,Z6068,Z1407,Z1407⟩,⟨Z2225,Z7084,Z2225,Z2225⟩,(R Z2998 u124 124)⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R Z4953 u12 12) u76 76),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u29 Z1568 29),Z6364,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u45 Z2383 45),Z7494,(R u45 Z2383 45),(R u45 Z2383 45)⟩,Z3294⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3633,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z1091 u81 81),Z5172,(R Z1091 u81 81),(R Z1091 u81 81)⟩,⟨Z1853,Z6530,Z1853,Z1853⟩,⟨(R u113 Z2614 113),Z7725,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z288,Z3852,Z288,Z288⟩,⟨(R u93 Z1281 93),(R (R Z5869 u60 60) u124 124),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u109 Z2115 109),Z6735,(R u109 Z2115 109),(R u109 Z2115 109)⟩,Z2840⟩,⟨⟨(R u65 Z440 65),Z4858,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u29 Z1470 29),(R Z6124 u88 88),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨Z2269,Z7139,Z2269,Z2269⟩,(R Z3048 u124 124)⟩,⟨⟨(R Z772 u80 80),(R (R Z4974 u12 12) u76 76),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨Z1639,Z6388,Z1639,Z1639⟩,⟨Z2435,(R Z7514 u104 104),Z2435,Z2435⟩,Z3320⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3691,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1141,(R (R Z5440 u60 60) u124 124),Z1141,Z1141⟩,⟨(R u109 (R u103 Z1912 103) 109),Z6566,(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨(R u49 Z2682 49),Z7830,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R Z323 u39 39),Z3880,(R Z323 u39 39),(R Z323 u39 39)⟩,⟨Z1342,Z5988,Z1342,Z1342⟩,⟨Z2164,(R (R Z6821 u88 88) u104 104),Z2164,Z2164⟩,Z2863⟩,⟨⟨Z503,Z4899,Z503,Z503⟩,⟨(R u93 Z1497 93),Z6192,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 Z2316 109),(R (R Z7230 u88 88) u104 104),(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3197⟩,⟨⟨(R u16 (R Z803 u12 12) 16),(R (R Z5002 u12 12) u76 76),(R u16 (R Z803 u12 12) 16),(R u16 (R Z803 u12 12) 16)⟩,⟨Z1750,(R Z6420 u104 104),Z1750,Z1750⟩,⟨(R u49 Z2492 49),(R Z7539 u104 104),(R u49 Z2492 49),(R u49 Z2492 49)⟩,Z3380⟩⟩,⟨⟨⟨(R Z189 u76 76),Z3758,(R Z189 u76 76),(R Z189 u76 76)⟩,⟨Z1174,(R (R Z5677 u60 60) u124 124),Z1174,Z1174⟩,⟨(R Z1973 u104 104),(R Z6612 u104 104),(R Z1973 u104 104),(R Z1973 u104 104)⟩,Z2770⟩,⟨⟨(R u103 Z346 103),(R (R Z4744 u12 12) u76 76),(R u103 Z346 103),(R u103 Z346 103)⟩,⟨Z1368,Z6022,Z1368,Z1368⟩,⟨Z2186,Z6876,Z2186,Z2186⟩,Z2942⟩,⟨⟨Z550,(R (R Z4919 u12 12) u76 76),Z550,Z550⟩,⟨(R u93 Z1529 93),(R Z6262 u104 104),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u45 Z2334 45),Z7363,(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3260⟩,⟨⟨(R (R Z984 u81 81) u84 84),(R (R Z5027 u12 12) u76 76),(R (R Z984 u81 81) u84 84),(R (R Z984 u81 81) u84 84)⟩,⟨(R (R Z1791 u33 33) u39 39),(R Z6458 u88 88),(R (R Z1791 u33 33) u39 39),(R (R Z1791 u33 33) u39 39)⟩,⟨(R u49 Z2527 49),Z7555,(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3458⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3496,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u20 Z991 20),(R (R Z5040 u12 12) u76 76),(R u20 Z991 20),(R u20 Z991 20)⟩,⟨(R u103 Z1809 103),(R Z6468 u88 88),(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R u113 Z2549 113),(R (R Z7570 u88 88) u104 104),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R u1 Z195 1),Z3767,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1192,(R (R Z5740 u60 60) u124 124),Z1192,Z1192⟩,⟨(R u103 Z2016 103),(R Z6624 u104 104),(R u103 Z2016 103),(R u103 Z2016 103)⟩,Z2775⟩,⟨⟨Z357,(R (R Z4749 u12 12) u76 76),Z357,Z357⟩,⟨Z1383,Z6032,Z1383,Z1383⟩,⟨Z2197,(R (R Z6974 u88 88) u104 104),Z2197,Z2197⟩,Z2978⟩,⟨⟨Z557,(R (R Z4926 u12 12) u76 76),Z557,Z557⟩,⟨(R u93 Z1534 93),Z6286,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u109 Z2356 109),Z7377,(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3267⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3575,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u20 Z1007 20),Z5062,(R u20 Z1007 20),(R u20 Z1007 20)⟩,⟨Z1831,Z6500,Z1831,Z1831⟩,⟨(R u49 Z2586 49),(R (R Z7660 u88 88) u104 104),(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨Z270,Z3821,Z270,Z270⟩,⟨Z1211,Z5801,Z1211,Z1211⟩,⟨Z2046,Z6672,Z2046,Z2046⟩,(R u103 Z2816 103)⟩,⟨⟨Z376,Z4806,Z376,Z376⟩,⟨Z1414,Z6078,Z1414,Z1414⟩,⟨Z2239,Z7089,Z2239,Z2239⟩,(R Z3022 u60 60)⟩,⟨⟨Z715,(R (R Z4959 u12 12) u76 76),Z715,Z715⟩,⟨(R u93 Z1583 93),Z6373,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u45 Z2398 45),(R Z7503 u88 88),(R u45 Z2398 45),(R u45 Z2398 45)⟩,Z3305⟩⟩,⟨⟨⟨Z88,Z3642,Z88,Z88⟩,⟨Z1111,Z5192,Z1111,Z1111⟩,⟨Z1864,Z6542,Z1864,Z1864⟩,⟨Z2628,(R Z7743 u104 104),Z2628,Z2628⟩⟩,⟨⟨Z293,Z3857,Z293,Z293⟩,⟨Z1307,Z5958,Z1307,Z1307⟩,⟨(R Z2133 u97 97),(R Z6794 u88 88),(R Z2133 u97 97),(R Z2133 u97 97)⟩,Z2846⟩,⟨⟨Z455,Z4870,Z455,Z455⟩,⟨(R u93 Z1486 93),Z6148,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R (R Z2292 u76 76) u124 124),Z7152,(R (R Z2292 u76 76) u124 124),(R (R Z2292 u76 76) u124 124)⟩,(R u109 (R u93 Z3141 93) 109)⟩,⟨⟨(R u16 Z780 16),(R (R Z4982 u12 12) u76 76),(R u16 Z780 16),(R u16 Z780 16)⟩,⟨(R (R Z1656 u80 80) u88 88),Z6396,(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,⟨(R u16 Z2454 16),Z7524,(R u16 Z2454 16),(R u16 Z2454 16)⟩,Z3333⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3716,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z1147 u88 88),(R (R Z5478 u60 60) u124 124),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z1940,Z6580,Z1940,Z1940⟩,⟨Z2734,Z7846,Z2734,Z2734⟩⟩,⟨⟨(R u103 Z330 103),Z3885,(R u103 Z330 103),(R u103 Z330 103)⟩,⟨Z1348,(R Z5998 u104 104),Z1348,Z1348⟩,⟨Z2174,Z6839,Z2174,Z2174⟩,Z2877⟩,⟨⟨(R Z508 u76 76),(R (R Z4907 u12 12) u76 76),(R Z508 u76 76),(R Z508 u76 76)⟩,⟨(R u29 Z1502 29),Z6212,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 Z2321 109),Z7310,(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3209⟩,⟨⟨Z927,(R (R (R (R Z5009 u12 12) u60 60) u76 76) u124 124),Z927,Z927⟩,⟨Z1756,Z6430,Z1756,Z1756⟩,⟨(R u113 Z2506 113),(R Z7544 u104 104),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3390⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),Z3503,(R (R (R u1 Z18 1) u17 17) u33 33),(R (R (R u1 Z18 1) u17 17) u33 33)⟩,⟨(R u20 Z995 20),(R (R (R (R Z5044 u12 12) u60 60) u76 76) u124 124),(R u20 Z995 20),(R u20 Z995 20)⟩,⟨Z1819,(R Z6474 u88 88),Z1819,Z1819⟩,⟨(R u113 Z2553 113),Z7591,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3794,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R Z1197 u88 88),(R (R Z5747 u60 60) u124 124),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R u103 Z2023 103),Z6632,(R u103 Z2023 103),(R u103 Z2023 103)⟩,Z2782⟩,⟨⟨(R u16 Z362 16),Z4757,(R u16 Z362 16),(R u16 Z362 16)⟩,⟨Z1394,Z6050,Z1394,Z1394⟩,⟨Z2212,Z6987,Z2212,Z2212⟩,Z2990⟩,⟨⟨(R Z562 u76 76),(R (R Z4931 u12 12) u76 76),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u29 Z1554 29),(R Z6353 u88 88),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u109 Z2360 109),Z7393,(R u109 Z2360 109),(R u109 Z2360 109)⟩,Z3274⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3596,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u29 Z1044 29),Z5096,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1835,Z6508,Z1835,Z1835⟩,⟨(R u49 Z2591 49),(R Z7668 u88 88),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z281,Z3826,Z281,Z281⟩,⟨Z1216,Z5838,Z1216,Z1216⟩,⟨(R Z2053 u39 39),Z6684,(R Z2053 u39 39),(R Z2053 u39 39)⟩,(R u103 Z2821 103)⟩,⟨⟨(R (R Z402 u88 88) u104 104),Z4815,(R (R Z402 u88 88) u104 104),(R (R Z402 u88 88) u104 104)⟩,⟨(R (R Z1436 u12 12) u60 60),Z6086,(R (R Z1436 u12 12) u60 60),(R (R Z1436 u12 12) u60 60)⟩,⟨Z2243,(R Z7095 u88 88),Z2243,Z2243⟩,Z3037⟩,⟨⟨(R Z721 u80 80),(R (R Z4964 u12 12) u76 76),(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u93 Z1593 93),Z6377,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u109 Z2412 109),(R Z7507 u88 88),(R u109 Z2412 109),(R u109 Z2412 109)⟩,(R Z3312 u124 124)⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3649,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1119,Z5280,Z1119,Z1119⟩,⟨Z1868,Z6550,Z1868,Z1868⟩,⟨(R Z2675 u124 124),(R Z7770 u104 104),(R Z2675 u124 124),(R Z2675 u124 124)⟩⟩,⟨⟨Z297,Z3873,Z297,Z297⟩,⟨Z1322,Z5974,Z1322,Z1322⟩,⟨Z2150,Z6800,Z2150,Z2150⟩,Z2853⟩,⟨⟨(R Z481 u12 12),Z4875,(R Z481 u12 12),(R Z481 u12 12)⟩,⟨(R u93 Z1490 93),Z6178,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u45 Z2299 45),(R Z7203 u88 88),(R u45 Z2299 45),(R u45 Z2299 45)⟩,Z3158⟩,⟨⟨(R u16 Z787 16),(R (R Z4991 u12 12) u76 76),(R u16 Z787 16),(R u16 Z787 16)⟩,⟨Z1723,(R Z6404 u88 88),Z1723,Z1723⟩,⟨(R (R Z2483 u80 80) u104 104),Z7530,(R (R Z2483 u80 80) u104 104),(R (R Z2483 u80 80) u104 104)⟩,Z3352⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3726,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1158,Z5552,Z1158,Z1158⟩,⟨Z1950,Z6596,Z1950,Z1950⟩,Z2750⟩,⟨⟨Z334,(R (R Z4736 u12 12) u76 76),Z334,Z334⟩,⟨Z1354,Z6006,Z1354,Z1354⟩,⟨Z2178,(R Z6848 u104 104),Z2178,Z2178⟩,(R (R Z2891 u88 88) u104 104)⟩,⟨⟨Z512,(R (R Z4911 u12 12) u76 76),Z512,Z512⟩,⟨(R u29 Z1506 29),Z6232,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u109 Z2325 109),Z7314,(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3233⟩,⟨⟨(R (R Z932 u81 81) u84 84),(R (R Z5015 u12 12) u76 76),(R (R Z932 u81 81) u84 84),(R (R Z932 u81 81) u84 84)⟩,⟨(R Z1762 u97 97),Z6440,(R Z1762 u97 97),(R Z1762 u97 97)⟩,⟨(R u113 Z2512 113),Z7548,(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3420⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3528,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u20 Z999 20),(R (R (R (R Z5048 u12 12) u60 60) u76 76) u124 124),(R u20 Z999 20),(R u20 Z999 20)⟩,⟨Z1823,(R Z6482 u88 88),Z1823,Z1823⟩,⟨(R u113 Z2557 113),Z7612,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z244,Z3800,Z244,Z244⟩,⟨Z1203,Z5754,Z1203,Z1203⟩,⟨(R (R u103 Z2027 103) u104 104),Z6652,(R (R u103 Z2027 103) u104 104),(R (R u103 Z2027 103) u104 104)⟩,Z2786⟩,⟨⟨Z366,Z4772,Z366,Z366⟩,⟨Z1401,Z6058,Z1401,Z1401⟩,⟨Z2222,Z7054,Z2222,Z2222⟩,(R Z2994 u124 124)⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R (R Z4935 u12 12) u76 76),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u29 Z1565 29),Z6358,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u109 Z2364 109),Z7491,(R u109 Z2364 109),(R u109 Z2364 109)⟩,Z3284⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3619,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u93 Z1082 93),Z5146,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1847,Z6516,Z1847,Z1847⟩,⟨(R u113 Z2605 113),(R Z7708 u104 104),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z285,Z3843,Z285,Z285⟩,⟨Z1221,(R (R Z5861 u60 60) u124 124),Z1221,Z1221⟩,⟨Z2083,Z6712,Z2083,Z2083⟩,(R u103 Z2832 103)⟩,⟨⟨Z406,Z4842,Z406,Z406⟩,⟨(R (R (R Z1464 u76 76) u84 84) u124 124),Z6114,(R (R (R Z1464 u76 76) u84 84) u124 124),(R (R (R Z1464 u76 76) u84 84) u124 124)⟩,⟨(R (R Z2266 u12 12) u60 60),(R Z7112 u88 88),(R (R Z2266 u12 12) u60 60),(R (R Z2266 u12 12) u60 60)⟩,Z3044⟩,⟨⟨(R u16 Z732 16),(R (R Z4970 u12 12) u76 76),(R u16 Z732 16),(R u16 Z732 16)⟩,⟨(R u16 Z1623 16),Z6382,(R u16 Z1623 16),(R u16 Z1623 16)⟩,⟨(R u109 (R u103 Z2422 103) 109),(R Z7511 u88 88),(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩,Z3317⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3677,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1131,(R (R Z5311 u60 60) u124 124),Z1131,Z1131⟩,⟨(R u109 (R u103 Z1899 103) 109),Z6560,(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨(R (R Z2679 u84 84) u124 124),Z7789,(R (R Z2679 u84 84) u124 124),(R (R Z2679 u84 84) u124 124)⟩⟩,⟨⟨Z308,Z3877,Z308,Z308⟩,⟨Z1335,(R Z5982 u88 88),Z1335,Z1335⟩,⟨Z2157,Z6811,Z2157,Z2157⟩,Z2859⟩,⟨⟨Z492,Z4893,Z492,Z492⟩,⟨(R u93 Z1494 93),(R Z6186 u88 88),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2313 109),Z7208,(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3182⟩,⟨⟨(R u16 Z797 16),(R (R (R (R Z4999 u12 12) u60 60) u76 76) u124 124),(R u16 Z797 16),(R u16 Z797 16)⟩,⟨(R Z1736 u33 33),Z6412,(R Z1736 u33 33),(R Z1736 u33 33)⟩,⟨(R (R Z2487 u80 80) u104 104),Z7534,(R (R Z2487 u80 80) u104 104),(R (R Z2487 u80 80) u104 104)⟩,Z3373⟩⟩,⟨⟨⟨Z174,Z3733,Z174,Z174⟩,⟨Z1171,Z5621,Z1171,Z1171⟩,⟨Z1970,(R Z6606 u104 104),Z1970,Z1970⟩,Z2762⟩,⟨⟨(R u103 Z342 103),(R (R Z4740 u12 12) u76 76),(R u103 Z342 103),(R u103 Z342 103)⟩,⟨Z1358,Z6014,Z1358,Z1358⟩,⟨Z2183,(R Z6857 u104 104),Z2183,Z2183⟩,(R u113 Z2927 113)⟩,⟨⟨(R Z536 u12 12),(R (R Z4916 u12 12) u76 76),(R Z536 u12 12),(R Z536 u12 12)⟩,⟨(R u29 Z1510 29),(R Z6248 u88 88),(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u45 Z2331 45),(R Z7336 u88 88),(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3242⟩,⟨⟨(R Z962 u17 17),(R (R Z5023 u12 12) u76 76),(R Z962 u17 17),(R Z962 u17 17)⟩,⟨(R (R Z1787 u33 33) u39 39),(R Z6452 u88 88),(R (R Z1787 u33 33) u39 39),(R (R Z1787 u33 33) u39 39)⟩,⟨(R u49 Z2523 49),Z7552,(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3451⟩⟩⟩,⟨⟨⟨⟨Z35,Z3540,Z35,Z35⟩,⟨(R u20 Z1003 20),(R (R Z5053 u12 12) u76 76),(R u20 Z1003 20),(R u20 Z1003 20)⟩,⟨Z1827,(R Z6490 u88 88),Z1827,Z1827⟩,⟨(R u49 Z2576 49),(R Z7637 u88 88),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z262,Z3816,Z262,Z262⟩,⟨(R u20 Z1207 20),Z5797,(R u20 Z1207 20),(R u20 Z1207 20)⟩,⟨Z2042,Z6660,Z2042,Z2042⟩,Z2809⟩,⟨⟨(R u16 Z370 16),Z4799,(R u16 Z370 16),(R u16 Z370 16)⟩,⟨Z1408,(R Z6070 u104 104),Z1408,Z1408⟩,⟨Z2235,Z7085,Z2235,Z2235⟩,Z2999⟩,⟨⟨Z671,(R (R Z4954 u12 12) u76 76),Z671,Z671⟩,⟨(R u29 Z1569 29),Z6366,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u45 Z2385 45),Z7495,(R u45 Z2385 45),(R u45 Z2385 45)⟩,Z3298⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3635,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1095,(R (R Z5187 u60 60) u124 124),Z1095,Z1095⟩,⟨Z1854,Z6532,Z1854,Z1854⟩,⟨(R u113 Z2615 113),(R Z7733 u104 104),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z289,Z3853,Z289,Z289⟩,⟨(R u93 Z1286 93),(R (R Z5870 u60 60) u124 124),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u109 Z2116 109),(R Z6736 u88 88),(R u109 Z2116 109),(R u109 Z2116 109)⟩,Z2841⟩,⟨⟨(R u65 Z441 65),Z4859,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u29 Z1474 29),Z6126,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨Z2270,(R Z7145 u104 104),Z2270,Z2270⟩,(R Z3049 u124 124)⟩,⟨⟨(R Z773 u80 80),(R (R Z4975 u12 12) u76 76),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z1645,Z6392,Z1645,Z1645⟩,⟨(R u16 Z2444 16),Z7515,(R u16 Z2444 16),(R u16 Z2444 16)⟩,Z3321⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3692,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R Z1142 u88 88),Z5464,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z1924,Z6568,Z1924,Z1924⟩,⟨(R u113 Z2708 113),Z7831,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R Z324 u39 39),Z3881,(R Z324 u39 39),(R Z324 u39 39)⟩,⟨Z1344,Z5990,Z1344,Z1344⟩,⟨Z2165,(R Z6822 u88 88),Z2165,Z2165⟩,Z2864⟩,⟨⟨Z504,(R (R Z4901 u60 60) u124 124),Z504,Z504⟩,⟨(R u93 Z1498 93),Z6194,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u109 Z2317 109),Z7285,(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3199⟩,⟨⟨Z883,(R (R Z5003 u12 12) u76 76),Z883,Z883⟩,⟨Z1751,Z6422,Z1751,Z1751⟩,⟨(R u49 Z2495 49),(R Z7540 u104 104),(R u49 Z2495 49),(R u49 Z2495 49)⟩,Z3382⟩⟩,⟨⟨⟨(R Z190 u84 84),Z3759,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z1186,(R (R Z5705 u60 60) u124 124),Z1186,Z1186⟩,⟨(R Z1974 u104 104),(R Z6614 u104 104),(R Z1974 u104 104),(R Z1974 u104 104)⟩,Z2771⟩,⟨⟨Z347,(R (R Z4745 u12 12) u76 76),Z347,Z347⟩,⟨Z1369,Z6024,Z1369,Z1369⟩,⟨Z2187,Z6949,Z2187,Z2187⟩,Z2946⟩,⟨⟨Z551,(R (R Z4920 u12 12) u76 76),Z551,Z551⟩,⟨(R u93 Z1530 93),(R Z6264 u104 104),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u45 Z2335 45),Z7364,(R u45 Z2335 45),(R u45 Z2335 45)⟩,Z3261⟩,⟨⟨(R (R Z985 u81 81) u84 84),(R (R Z5028 u12 12) u76 76),(R (R Z985 u81 81) u84 84),(R (R Z985 u81 81) u84 84)⟩,⟨(R u103 Z1796 103),(R Z6460 u88 88),(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R u49 Z2528 49),Z7556,(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3460⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3498,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u20 Z992 20),(R (R Z5041 u12 12) u76 76),(R u20 Z992 20),(R u20 Z992 20)⟩,⟨(R u103 Z1810 103),(R Z6470 u88 88),(R u103 Z1810 103),(R u103 Z1810 103)⟩,⟨(R u113 Z2550 113),(R Z7571 u88 88),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R u1 Z206 1),Z3773,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1193,Z5742,Z1193,Z1193⟩,⟨(R u103 Z2019 103),(R Z6626 u104 104),(R u103 Z2019 103),(R u103 Z2019 103)⟩,Z2776⟩,⟨⟨(R u16 Z358 16),(R (R Z4750 u12 12) u76 76),(R u16 Z358 16),(R u16 Z358 16)⟩,⟨Z1388,Z6038,Z1388,Z1388⟩,⟨Z2198,(R Z6975 u88 88),Z2198,Z2198⟩,Z2979⟩,⟨⟨(R Z559 u76 76),(R (R Z4927 u12 12) u76 76),(R Z559 u76 76),(R Z559 u76 76)⟩,⟨(R u93 Z1535 93),Z6292,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u109 Z2357 109),Z7378,(R u109 Z2357 109),(R u109 Z2357 109)⟩,Z3268⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3585,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u20 Z1008 20),Z5069,(R u20 Z1008 20),(R u20 Z1008 20)⟩,⟨Z1832,(R Z6502 u104 104),Z1832,Z1832⟩,⟨(R u49 Z2587 49),(R (R Z7662 u88 88) u104 104),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z275,Z3823,Z275,Z275⟩,⟨(R u20 Z1212 20),(R (R Z5808 u60 60) u124 124),(R u20 Z1212 20),(R u20 Z1212 20)⟩,⟨Z2047,Z6676,Z2047,Z2047⟩,Z2817⟩,⟨⟨Z380,Z4807,Z380,Z380⟩,⟨(R u20 Z1415 20),Z6080,(R u20 Z1415 20),(R u20 Z1415 20)⟩,⟨Z2240,Z7090,Z2240,Z2240⟩,(R Z3023 u60 60)⟩,⟨⟨(R Z718 u80 80),(R (R Z4960 u12 12) u76 76),(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u93 Z1590 93),Z6374,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u109 Z2409 109),(R (R Z7504 u88 88) u104 104),(R u109 Z2409 109),(R u109 Z2409 109)⟩,Z3306⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3644,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1114,Z5264,Z1114,Z1114⟩,⟨(R Z1865 u104 104),Z6544,(R Z1865 u104 104),(R Z1865 u104 104)⟩,⟨(R Z2649 u60 60),Z7748,(R Z2649 u60 60),(R Z2649 u60 60)⟩⟩,⟨⟨Z294,Z3861,Z294,Z294⟩,⟨Z1309,Z5960,Z1309,Z1309⟩,⟨Z2136,Z6795,Z2136,Z2136⟩,Z2847⟩,⟨⟨Z459,Z4872,Z459,Z459⟩,⟨(R u93 Z1487 93),Z6150,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R (R Z2293 u76 76) u124 124),Z7156,(R (R Z2293 u76 76) u124 124),(R (R Z2293 u76 76) u124 124)⟩,(R u109 (R u93 Z3147 93) 109)⟩,⟨⟨(R u16 Z781 16),(R (R Z4984 u12 12) u76 76),(R u16 Z781 16),(R u16 Z781 16)⟩,⟨(R (R Z1657 u80 80) u88 88),Z6398,(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,⟨(R u16 Z2455 16),Z7525,(R u16 Z2455 16),(R u16 Z2455 16)⟩,Z3335⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3719,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1148,(R (R Z5500 u60 60) u124 124),Z1148,Z1148⟩,⟨Z1943,Z6584,Z1943,Z1943⟩,⟨Z2742,Z7848,Z2742,Z2742⟩⟩,⟨⟨Z331,Z3886,Z331,Z331⟩,⟨Z1349,(R Z6000 u104 104),Z1349,Z1349⟩,⟨Z2175,(R Z6840 u104 104),Z2175,Z2175⟩,(R Z2887 u104 104)⟩,⟨⟨(R Z509 u76 76),(R (R Z4908 u12 12) u76 76),(R Z509 u76 76),(R Z509 u76 76)⟩,⟨(R u29 Z1503 29),Z6218,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u109 Z2322 109),Z7311,(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3211⟩,⟨⟨Z929,(R (R Z5010 u12 12) u76 76),Z929,Z929⟩,⟨(R Z1759 u97 97),Z6432,(R Z1759 u97 97),(R Z1759 u97 97)⟩,⟨(R u113 Z2507 113),(R Z7545 u104 104),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3395⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3505,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u20 Z996 20),(R (R Z5045 u12 12) u76 76),(R u20 Z996 20),(R u20 Z996 20)⟩,⟨Z1820,(R Z6476 u88 88),Z1820,Z1820⟩,⟨(R u113 Z2554 113),(R Z7605 u104 104),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3795,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R Z1198 u88 88),(R (R Z5750 u60 60) u124 124),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R (R u103 Z2024 103) u104 104),Z6636,(R (R u103 Z2024 103) u104 104),(R (R u103 Z2024 103) u104 104)⟩,Z2783⟩,⟨⟨Z363,Z4759,Z363,Z363⟩,⟨Z1395,Z6052,Z1395,Z1395⟩,⟨Z2217,Z7029,Z2217,Z2217⟩,Z2991⟩,⟨⟨(R Z563 u76 76),(R (R Z4932 u12 12) u76 76),(R Z563 u76 76),(R Z563 u76 76)⟩,⟨(R u29 Z1555 29),(R Z6354 u88 88),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u109 Z2361 109),Z7397,(R u109 Z2361 109),(R u109 Z2361 109)⟩,Z3278⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3613,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u93 Z1070 93),(R (R Z5099 u60 60) u124 124),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1836,Z6510,Z1836,Z1836⟩,⟨(R u113 Z2602 113),(R Z7669 u88 88),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z282,Z3827,Z282,Z282⟩,⟨Z1217,Z5839,Z1217,Z1217⟩,⟨(R Z2054 u39 39),Z6692,(R Z2054 u39 39),(R Z2054 u39 39)⟩,Z2822⟩,⟨⟨(R (R (R Z403 u80 80) u88 88) u104 104),Z4817,(R (R (R Z403 u80 80) u88 88) u104 104),(R (R (R Z403 u80 80) u88 88) u104 104)⟩,⟨Z1440,Z6092,Z1440,Z1440⟩,⟨Z2247,(R Z7099 u104 104),Z2247,Z2247⟩,Z3038⟩,⟨⟨Z722,(R (R Z4965 u12 12) u76 76),Z722,Z722⟩,⟨(R u93 Z1594 93),Z6378,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u109 (R u103 Z2419 103) 109),(R Z7508 u88 88),(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,(R Z3313 u124 124)⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3651,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1121,(R (R Z5300 u60 60) u124 124),Z1121,Z1121⟩,⟨(R Z1869 u104 104),Z6552,(R Z1869 u104 104),(R Z1869 u104 104)⟩,⟨(R (R Z2676 u84 84) u124 124),(R Z7771 u104 104),(R (R Z2676 u84 84) u124 124),(R (R Z2676 u84 84) u124 124)⟩⟩,⟨⟨Z298,Z3874,Z298,Z298⟩,⟨Z1323,Z5976,Z1323,Z1323⟩,⟨Z2151,(R Z6806 u88 88),Z2151,Z2151⟩,Z2856⟩,⟨⟨(R Z483 u12 12),(R (R Z4886 u60 60) u124 124),(R Z483 u12 12),(R Z483 u12 12)⟩,⟨(R u93 Z1491 93),Z6180,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u45 Z2303 45),Z7204,(R u45 Z2303 45),(R u45 Z2303 45)⟩,Z3169⟩,⟨⟨(R u16 Z791 16),(R (R Z4992 u12 12) u76 76),(R u16 Z791 16),(R u16 Z791 16)⟩,⟨(R Z1733 u33 33),Z6406,(R Z1733 u33 33),(R Z1733 u33 33)⟩,⟨(R Z2484 u80 80),(R Z7531 u104 104),(R Z2484 u80 80),(R Z2484 u80 80)⟩,Z3353⟩⟩,⟨⟨⟨Z141,Z3729,Z141,Z141⟩,⟨Z1167,Z5555,Z1167,Z1167⟩,⟨Z1956,Z6600,Z1956,Z1956⟩,Z2754⟩,⟨⟨(R u103 Z335 103),(R (R Z4737 u12 12) u76 76),(R u103 Z335 103),(R u103 Z335 103)⟩,⟨Z1355,Z6008,Z1355,Z1355⟩,⟨Z2180,Z6849,Z2180,Z2180⟩,(R (R Z2892 u88 88) u104 104)⟩,⟨⟨Z531,(R (R Z4912 u12 12) u76 76),Z531,Z531⟩,⟨(R u29 Z1507 29),Z6238,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u109 Z2326 109),Z7315,(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3234⟩,⟨⟨(R (R Z933 u81 81) u84 84),(R (R Z5017 u12 12) u76 76),(R (R Z933 u81 81) u84 84),(R (R Z933 u81 81) u84 84)⟩,⟨(R Z1763 u97 97),Z6444,(R Z1763 u97 97),(R Z1763 u97 97)⟩,⟨(R u113 Z2515 113),Z7549,(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3422⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3530,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u20 Z1000 20),(R (R Z5049 u12 12) u76 76),(R u20 Z1000 20),(R u20 Z1000 20)⟩,⟨Z1824,(R Z6484 u88 88),Z1824,Z1824⟩,⟨(R u113 Z2558 113),Z7616,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z247,Z3810,Z247,Z247⟩,⟨Z1204,Z5757,Z1204,Z1204⟩,⟨(R (R u103 Z2028 103) u104 104),Z6654,(R (R u103 Z2028 103) u104 104),(R (R u103 Z2028 103) u104 104)⟩,Z2787⟩,⟨⟨(R u16 Z367 16),Z4773,(R u16 Z367 16),(R u16 Z367 16)⟩,⟨Z1404,Z6062,Z1404,Z1404⟩,⟨Z2223,Z7082,Z2223,Z2223⟩,(R Z2995 u124 124)⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R (R Z4936 u12 12) u76 76),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u29 Z1566 29),Z6360,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u109 Z2365 109),Z7492,(R u109 Z2365 109),(R u109 Z2365 109)⟩,Z3292⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3620,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u93 Z1083 93),Z5148,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1848,Z6518,Z1848,Z1848⟩,⟨(R u113 Z2612 113),Z7712,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z286,Z3848,Z286,Z286⟩,⟨Z1225,(R (R Z5863 u60 60) u124 124),Z1225,Z1225⟩,⟨(R u45 Z2084 45),(R Z6719 u88 88),(R u45 Z2084 45),(R u45 Z2084 45)⟩,(R u103 Z2833 103)⟩,⟨⟨(R u1 Z408 1),Z4850,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R (R (R Z1465 u76 76) u84 84) u124 124),Z6120,(R (R (R Z1465 u76 76) u84 84) u124 124),(R (R (R Z1465 u76 76) u84 84) u124 124)⟩,⟨(R (R Z2267 u12 12) u60 60),(R Z7137 u104 104),(R (R Z2267 u12 12) u60 60),(R (R Z2267 u12 12) u60 60)⟩,(R Z3046 u124 124)⟩,⟨⟨Z750,(R (R Z4972 u12 12) u76 76),Z750,Z750⟩,⟨Z1624,Z6384,Z1624,Z1624⟩,⟨(R u109 (R u103 Z2423 103) 109),Z7512,(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩,Z3318⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3689,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1138,Z5420,Z1138,Z1138⟩,⟨(R u109 Z1906 109),Z6562,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R (R Z2680 u84 84) u124 124),(R Z7810 u104 104),(R (R Z2680 u84 84) u124 124),(R (R Z2680 u84 84) u124 124)⟩⟩,⟨⟨Z321,Z3878,Z321,Z321⟩,⟨Z1336,(R Z5984 u88 88),Z1336,Z1336⟩,⟨Z2158,Z6812,Z2158,Z2158⟩,Z2860⟩,⟨⟨Z495,(R (R Z4895 u60 60) u124 124),Z495,Z495⟩,⟨(R u93 Z1495 93),(R Z6188 u88 88),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2314 109),Z7209,(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3183⟩,⟨⟨(R u16 (R Z799 u12 12) 16),(R (R Z5000 u12 12) u76 76),(R u16 (R Z799 u12 12) 16),(R u16 (R Z799 u12 12) 16)⟩,⟨(R Z1737 u33 33),Z6416,(R Z1737 u33 33),(R Z1737 u33 33)⟩,⟨(R u49 Z2490 49),Z7535,(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3375⟩⟩,⟨⟨⟨Z180,Z3739,Z180,Z180⟩,⟨Z1172,(R (R Z5635 u60 60) u124 124),Z1172,Z1172⟩,⟨(R Z1971 u104 104),(R Z6608 u104 104),(R Z1971 u104 104),(R Z1971 u104 104)⟩,Z2763⟩,⟨⟨(R u103 Z344 103),(R (R Z4741 u12 12) u76 76),(R u103 Z344 103),(R u103 Z344 103)⟩,⟨Z1359,Z6016,Z1359,Z1359⟩,⟨Z2184,(R Z6861 u104 104),Z2184,Z2184⟩,(R u113 Z2934 113)⟩,⟨⟨(R Z537 u12 12),(R (R Z4917 u12 12) u76 76),(R Z537 u12 12),(R Z537 u12 12)⟩,⟨(R u93 Z1527 93),Z6254,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u45 Z2332 45),(R Z7341 u88 88),(R u45 Z2332 45),(R u45 Z2332 45)⟩,Z3258⟩,⟨⟨Z979,(R (R Z5025 u12 12) u76 76),Z979,Z979⟩,⟨(R (R Z1788 u33 33) u39 39),(R Z6454 u88 88),(R (R Z1788 u33 33) u39 39),(R (R Z1788 u33 33) u39 39)⟩,⟨(R u49 Z2524 49),Z7553,(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3452⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3550,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u20 Z1004 20),(R (R (R (R Z5054 u12 12) u60 60) u76 76) u124 124),(R u20 Z1004 20),(R u20 Z1004 20)⟩,⟨Z1828,(R Z6492 u88 88),Z1828,Z1828⟩,⟨(R u49 Z2577 49),(R (R Z7644 u88 88) u104 104),(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨Z263,Z3817,Z263,Z263⟩,⟨(R u20 Z1208 20),Z5798,(R u20 Z1208 20),(R u20 Z1208 20)⟩,⟨Z2043,Z6664,Z2043,Z2043⟩,(R Z2810 u39 39)⟩,⟨⟨(R u16 Z371 16),Z4802,(R u16 Z371 16),(R u16 Z371 16)⟩,⟨Z1409,(R Z6072 u104 104),Z1409,Z1409⟩,⟨Z2236,Z7086,Z2236,Z2236⟩,Z3012⟩,⟨⟨(R u16 Z682 16),(R (R Z4955 u12 12) u76 76),(R u16 Z682 16),(R u16 Z682 16)⟩,⟨(R u93 Z1580 93),Z6368,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u45 Z2386 45),Z7496,(R u45 Z2386 45),(R u45 Z2386 45)⟩,Z3299⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3637,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1101,Z5189,Z1101,Z1101⟩,⟨Z1858,Z6536,Z1858,Z1858⟩,⟨(R u113 Z2616 113),Z7734,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z290,Z3854,Z290,Z290⟩,⟨(R u93 Z1287 93),(R (R Z5872 u60 60) u124 124),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u109 Z2121 109),Z6742,(R u109 Z2121 109),(R u109 Z2121 109)⟩,Z2843⟩,⟨⟨(R u65 Z446 65),Z4864,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u29 Z1483 29),Z6132,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨Z2273,(R Z7146 u104 104),Z2273,Z2273⟩,(R Z3050 u124 124)⟩,⟨⟨(R Z774 u80 80),(R (R (R (R Z4976 u12 12) u60 60) u76 76) u124 124),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R (R Z1653 u80 80) u88 88),Z6393,(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨(R u16 Z2450 16),Z7516,(R u16 Z2450 16),(R u16 Z2450 16)⟩,Z3324⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3696,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R Z1143 u88 88),Z5474,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z1925,(R Z6572 u104 104),Z1925,Z1925⟩,⟨(R u113 Z2714 113),Z7832,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R Z325 u39 39),Z3882,(R Z325 u39 39),(R Z325 u39 39)⟩,⟨Z1345,Z5992,Z1345,Z1345⟩,⟨Z2166,(R Z6823 u88 88),Z2166,Z2166⟩,Z2867⟩,⟨⟨Z505,(R (R Z4902 u60 60) u124 124),Z505,Z505⟩,⟨(R u93 Z1499 93),(R Z6204 u104 104),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u109 Z2318 109),Z7307,(R u109 Z2318 109),(R u109 Z2318 109)⟩,Z3206⟩,⟨⟨(R u20 Z894 20),(R (R Z5006 u12 12) u76 76),(R u20 Z894 20),(R u20 Z894 20)⟩,⟨Z1752,Z6424,Z1752,Z1752⟩,⟨(R u49 Z2496 49),(R Z7541 u104 104),(R u49 Z2496 49),(R u49 Z2496 49)⟩,Z3384⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u84 84),Z3762,(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,⟨Z1187,(R (R Z5722 u60 60) u124 124),Z1187,Z1187⟩,⟨Z1975,(R Z6616 u104 104),Z1975,Z1975⟩,Z2772⟩,⟨⟨Z353,(R (R Z4746 u12 12) u76 76),Z353,Z353⟩,⟨Z1375,Z6026,Z1375,Z1375⟩,⟨Z2188,Z6950,Z2188,Z2188⟩,Z2965⟩,⟨⟨Z554,(R (R Z4922 u12 12) u76 76),Z554,Z554⟩,⟨(R u93 Z1531 93),Z6270,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u45 Z2336 45),(R Z7370 u104 104),(R u45 Z2336 45),(R u45 Z2336 45)⟩,Z3263⟩,⟨⟨(R (R Z986 u81 81) u84 84),(R (R Z5037 u12 12) u76 76),(R (R Z986 u81 81) u84 84),(R (R Z986 u81 81) u84 84)⟩,⟨(R u103 Z1797 103),(R (R Z6462 u88 88) u104 104),(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨(R u49 Z2530 49),Z7559,(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3465⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3500,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u20 Z993 20),(R (R Z5042 u12 12) u76 76),(R u20 Z993 20),(R u20 Z993 20)⟩,⟨(R Z1815 u97 97),(R Z6472 u88 88),(R Z1815 u97 97),(R Z1815 u97 97)⟩,⟨(R u113 Z2551 113),(R Z7572 u88 88),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R u1 Z207 1),Z3774,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R Z1195 u88 88),Z5743,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R u103 Z2021 103),(R Z6628 u104 104),(R u103 Z2021 103),(R u103 Z2021 103)⟩,Z2779⟩,⟨⟨Z359,Z4751,Z359,Z359⟩,⟨Z1389,Z6046,Z1389,Z1389⟩,⟨Z2199,(R Z6977 u88 88),Z2199,Z2199⟩,Z2982⟩,⟨⟨(R Z560 u76 76),(R (R Z4928 u12 12) u76 76),(R Z560 u76 76),(R Z560 u76 76)⟩,⟨(R u93 Z1536 93),Z6350,(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u109 Z2358 109),Z7381,(R u109 Z2358 109),(R u109 Z2358 109)⟩,Z3272⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3589,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u20 Z1009 20),(R (R Z5070 u60 60) u124 124),(R u20 Z1009 20),(R u20 Z1009 20)⟩,⟨Z1833,(R Z6504 u104 104),Z1833,Z1833⟩,⟨(R u49 Z2588 49),(R (R Z7666 u88 88) u104 104),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z276,Z3824,Z276,Z276⟩,⟨(R u20 Z1213 20),(R (R Z5811 u60 60) u124 124),(R u20 Z1213 20),(R u20 Z1213 20)⟩,⟨Z2050,Z6680,Z2050,Z2050⟩,Z2818⟩,⟨⟨(R (R Z400 u80 80) u88 88),Z4809,(R (R Z400 u80 80) u88 88),(R (R Z400 u80 80) u88 88)⟩,⟨(R u20 Z1418 20),Z6082,(R u20 Z1418 20),(R u20 Z1418 20)⟩,⟨Z2241,Z7091,Z2241,Z2241⟩,(R Z3024 u60 60)⟩,⟨⟨(R Z719 u80 80),(R (R Z4962 u12 12) u76 76),(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u93 Z1591 93),Z6375,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u109 (R u103 Z2410 103) 109),(R Z7505 u88 88),(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,Z3310⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3645,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1117,(R (R Z5265 u60 60) u124 124),Z1117,Z1117⟩,⟨(R Z1866 u104 104),Z6546,(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨Z2660,Z7749,Z2660,Z2660⟩⟩,⟨⟨Z295,Z3866,Z295,Z295⟩,⟨Z1310,Z5962,Z1310,Z1310⟩,⟨Z2138,(R Z6798 u104 104),Z2138,Z2138⟩,Z2850⟩,⟨⟨Z466,(R (R Z4873 u60 60) u124 124),Z466,Z466⟩,⟨(R u93 Z1488 93),Z6152,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R (R Z2294 u76 76) u124 124),Z7165,(R (R Z2294 u76 76) u124 124),(R (R Z2294 u76 76) u124 124)⟩,(R u109 (R u93 Z3150 93) 109)⟩,⟨⟨(R u16 Z785 16),(R (R (R (R Z4988 u12 12) u60 60) u76 76) u124 124),(R u16 Z785 16),(R u16 Z785 16)⟩,⟨(R (R Z1658 u80 80) u88 88),Z6400,(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,⟨Z2456,Z7527,Z2456,Z2456⟩,Z3339⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3722,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1154,Z5531,Z1154,Z1154⟩,⟨Z1947,Z6588,Z1947,Z1947⟩,Z2748⟩,⟨⟨Z332,(R (R Z4733 u12 12) u76 76),Z332,Z332⟩,⟨Z1352,Z6002,Z1352,Z1352⟩,⟨Z2176,Z6841,Z2176,Z2176⟩,(R (R Z2889 u88 88) u104 104)⟩,⟨⟨Z510,(R (R Z4909 u12 12) u76 76),Z510,Z510⟩,⟨(R u29 Z1504 29),Z6224,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u109 Z2323 109),(R Z7312 u104 104),(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3216⟩,⟨⟨(R (R Z930 u81 81) u84 84),(R (R Z5011 u12 12) u76 76),(R (R Z930 u81 81) u84 84),(R (R Z930 u81 81) u84 84)⟩,⟨(R Z1760 u97 97),Z6436,(R Z1760 u97 97),(R Z1760 u97 97)⟩,⟨(R u113 Z2508 113),Z7546,(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3413⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3506,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u20 Z997 20),(R (R Z5046 u12 12) u76 76),(R u20 Z997 20),(R u20 Z997 20)⟩,⟨Z1821,(R Z6478 u88 88),Z1821,Z1821⟩,⟨(R u113 Z2555 113),(R Z7607 u104 104),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3797,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R Z1199 u88 88),(R (R Z5751 u60 60) u124 124),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R (R u103 Z2025 103) u104 104),Z6640,(R (R u103 Z2025 103) u104 104),(R (R u103 Z2025 103) u104 104)⟩,Z2784⟩,⟨⟨(R u16 Z364 16),(R (R Z4765 u60 60) u124 124),(R u16 Z364 16),(R u16 Z364 16)⟩,⟨Z1396,(R Z6054 u88 88),Z1396,Z1396⟩,⟨Z2219,Z7030,Z2219,Z2219⟩,Z2992⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R (R Z4933 u12 12) u76 76),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u29 Z1557 29),(R Z6355 u88 88),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u109 Z2362 109),(R Z7489 u88 88),(R u109 Z2362 109),(R u109 Z2362 109)⟩,Z3279⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3614,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u93 Z1076 93),(R (R Z5112 u60 60) u124 124),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1837,Z6512,Z1837,Z1837⟩,⟨(R u113 Z2603 113),(R Z7671 u88 88),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z283,Z3829,Z283,Z283⟩,⟨(R u20 Z1218 20),(R (R Z5847 u60 60) u124 124),(R u20 Z1218 20),(R u20 Z1218 20)⟩,⟨(R Z2055 u39 39),Z6694,(R Z2055 u39 39),(R Z2055 u39 39)⟩,(R u103 Z2823 103)⟩,⟨⟨(R (R (R Z404 u80 80) u88 88) u104 104),Z4819,(R (R (R Z404 u80 80) u88 88) u104 104),(R (R (R Z404 u80 80) u88 88) u104 104)⟩,⟨(R (R Z1462 u76 76) u124 124),Z6094,(R (R Z1462 u76 76) u124 124),(R (R Z1462 u76 76) u124 124)⟩,⟨Z2253,Z7101,Z2253,Z2253⟩,Z3042⟩,⟨⟨Z724,(R (R Z4968 u12 12) u76 76),Z724,Z724⟩,⟨(R u93 Z1595 93),Z6379,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u109 Z2420 109),(R Z7509 u88 88),(R u109 Z2420 109),(R u109 Z2420 109)⟩,(R Z3315 u124 124)⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3672,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1127,(R (R Z5307 u60 60) u124 124),Z1127,Z1127⟩,⟨(R Z1870 u104 104),Z6554,(R Z1870 u104 104),(R Z1870 u104 104)⟩,⟨(R Z2677 u84 84),Z7776,(R Z2677 u84 84),(R Z2677 u84 84)⟩⟩,⟨⟨Z299,Z3875,Z299,Z299⟩,⟨Z1327,Z5978,Z1327,Z1327⟩,⟨Z2152,Z6807,Z2152,Z2152⟩,Z2857⟩,⟨⟨(R Z485 u12 12),Z4890,(R Z485 u12 12),(R Z485 u12 12)⟩,⟨(R u93 Z1492 93),Z6182,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u45 Z2305 45),Z7206,(R u45 Z2305 45),(R u45 Z2305 45)⟩,Z3180⟩,⟨⟨(R u16 Z792 16),(R (R Z4993 u12 12) u76 76),(R u16 Z792 16),(R u16 Z792 16)⟩,⟨(R Z1734 u33 33),Z6408,(R Z1734 u33 33),(R Z1734 u33 33)⟩,⟨(R (R Z2485 u80 80) u104 104),Z7532,(R (R Z2485 u80 80) u104 104),(R (R Z2485 u80 80) u104 104)⟩,Z3359⟩⟩,⟨⟨⟨(R u20 Z160 20),Z3730,(R u20 Z160 20),(R u20 Z160 20)⟩,⟨Z1169,Z5568,Z1169,Z1169⟩,⟨Z1967,(R Z6602 u104 104),Z1967,Z1967⟩,Z2757⟩,⟨⟨(R u103 Z336 103),(R (R Z4738 u12 12) u76 76),(R u103 Z336 103),(R u103 Z336 103)⟩,⟨Z1356,Z6010,Z1356,Z1356⟩,⟨Z2181,Z6850,Z2181,Z2181⟩,(R u49 Z2895 49)⟩,⟨⟨(R Z533 u12 12),(R (R Z4914 u12 12) u76 76),(R Z533 u12 12),(R Z533 u12 12)⟩,⟨(R u29 Z1508 29),Z6240,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u109 Z2328 109),Z7316,(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3235⟩,⟨⟨(R Z934 u81 81),(R (R (R (R Z5018 u12 12) u60 60) u76 76) u124 124),(R Z934 u81 81),(R Z934 u81 81)⟩,⟨Z1765,Z6448,Z1765,Z1765⟩,⟨(R u113 (R (R Z2521 u81 81) u97 97) 113),Z7550,(R u113 (R (R Z2521 u81 81) u97 97) 113),(R u113 (R (R Z2521 u81 81) u97 97) 113)⟩,Z3427⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3531,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u20 Z1001 20),(R (R (R (R Z5051 u12 12) u60 60) u76 76) u124 124),(R u20 Z1001 20),(R u20 Z1001 20)⟩,⟨Z1825,(R Z6486 u88 88),Z1825,Z1825⟩,⟨Z2574,Z7625,Z2574,Z2574⟩⟩,⟨⟨Z255,Z3811,Z255,Z255⟩,⟨Z1205,Z5760,Z1205,Z1205⟩,⟨(R u103 Z2029 103),Z6656,(R u103 Z2029 103),(R u103 Z2029 103)⟩,Z2789⟩,⟨⟨(R u16 Z368 16),Z4779,(R u16 Z368 16),(R u16 Z368 16)⟩,⟨Z1406,Z6064,Z1406,Z1406⟩,⟨Z2224,(R Z7083 u88 88),Z2224,Z2224⟩,(R Z2996 u124 124)⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R Z4952 u12 12) u76 76),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u29 Z1567 29),Z6362,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨Z2381,(R Z7493 u104 104),Z2381,Z2381⟩,Z3293⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3632,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u93 Z1088 93),Z5158,(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨Z1852,Z6524,Z1852,Z1852⟩,⟨(R u113 Z2613 113),Z7716,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z287,Z3850,Z287,Z287⟩,⟨(R u29 Z1255 29),(R (R Z5867 u60 60) u124 124),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u109 Z2110 109),(R Z6723 u104 104),(R u109 Z2110 109),(R u109 Z2110 109)⟩,Z2835⟩,⟨⟨(R u65 Z434 65),(R (R Z4856 u60 60) u124 124),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u29 Z1468 29),(R Z6122 u88 88),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R (R Z2268 u12 12) u60 60),Z7138,(R (R Z2268 u12 12) u60 60),(R (R Z2268 u12 12) u60 60)⟩,(R Z3047 u124 124)⟩,⟨⟨(R Z771 u80 80),(R (R Z4973 u12 12) u76 76),(R Z771 u80 80),(R Z771 u80 80)⟩,⟨Z1628,Z6386,Z1628,Z1628⟩,⟨(R u109 Z2424 109),Z7513,(R u109 Z2424 109),(R u109 Z2424 109)⟩,Z3319⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3690,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1140,Z5422,Z1140,Z1140⟩,⟨(R u109 (R u103 Z1911 103) 109),Z6564,(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨Z2681,Z7825,Z2681,Z2681⟩⟩,⟨⟨(R Z322 u39 39),Z3879,(R Z322 u39 39),(R Z322 u39 39)⟩,⟨Z1337,Z5986,Z1337,Z1337⟩,⟨Z2159,(R Z6818 u88 88),Z2159,Z2159⟩,Z2862⟩,⟨⟨Z502,(R (R Z4898 u60 60) u124 124),Z502,Z502⟩,⟨(R u93 Z1496 93),Z6190,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 Z2315 109),Z7211,(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3195⟩,⟨⟨(R u16 (R Z802 u12 12) 16),(R (R Z5001 u12 12) u76 76),(R u16 (R Z802 u12 12) 16),(R u16 (R Z802 u12 12) 16)⟩,⟨Z1749,(R Z6418 u104 104),Z1749,Z1749⟩,⟨(R u49 Z2491 49),Z7537,(R u49 Z2491 49),(R u49 Z2491 49)⟩,Z3376⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),Z3756,(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨Z1173,(R (R Z5650 u60 60) u124 124),Z1173,Z1173⟩,⟨(R Z1972 u104 104),(R Z6610 u104 104),(R Z1972 u104 104),(R Z1972 u104 104)⟩,Z2764⟩,⟨⟨(R u103 Z345 103),(R (R Z4742 u12 12) u76 76),(R u103 Z345 103),(R u103 Z345 103)⟩,⟨Z1360,Z6020,Z1360,Z1360⟩,⟨Z2185,Z6863,Z2185,Z2185⟩,(R u113 Z2939 113)⟩,⟨⟨Z538,(R (R (R (R Z4918 u12 12) u60 60) u76 76) u124 124),Z538,Z538⟩,⟨(R u93 Z1528 93),Z6256,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u45 Z2333 45),(R Z7362 u104 104),(R u45 Z2333 45),(R u45 Z2333 45)⟩,Z3259⟩,⟨⟨(R (R Z983 u81 81) u84 84),(R (R (R (R Z5026 u12 12) u60 60) u76 76) u124 124),(R (R Z983 u81 81) u84 84),(R (R Z983 u81 81) u84 84)⟩,⟨(R Z1789 u33 33),(R Z6456 u88 88),(R Z1789 u33 33),(R Z1789 u33 33)⟩,⟨(R u49 Z2525 49),Z7554,(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3455⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3564,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u20 Z1005 20),(R (R (R (R Z5055 u12 12) u60 60) u76 76) u124 124),(R u20 Z1005 20),(R u20 Z1005 20)⟩,⟨Z1829,Z6494,Z1829,Z1829⟩,⟨(R u49 Z2578 49),(R Z7645 u88 88),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z267,Z3818,Z267,Z267⟩,⟨Z1209,(R (R Z5799 u60 60) u124 124),Z1209,Z1209⟩,⟨Z2044,Z6668,Z2044,Z2044⟩,(R Z2812 u39 39)⟩,⟨⟨Z372,Z4803,Z372,Z372⟩,⟨Z1412,Z6074,Z1412,Z1412⟩,⟨Z2237,(R Z7087 u104 104),Z2237,Z2237⟩,Z3018⟩,⟨⟨Z696,(R (R Z4956 u12 12) u76 76),Z696,Z696⟩,⟨(R u93 Z1581 93),(R Z6370 u104 104),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u45 Z2394 45),Z7497,(R u45 Z2394 45),(R u45 Z2394 45)⟩,Z3300⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3639,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1107,(R (R Z5190 u60 60) u124 124),Z1107,Z1107⟩,⟨Z1859,(R Z6538 u104 104),Z1859,Z1859⟩,⟨(R u113 Z2617 113),Z7735,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z291,Z3855,Z291,Z291⟩,⟨(R u93 Z1293 93),Z5954,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u109 Z2122 109),Z6746,(R u109 Z2122 109),(R u109 Z2122 109)⟩,Z2844⟩,⟨⟨(R u65 Z447 65),(R (R Z4865 u60 60) u124 124),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u93 Z1484 93),Z6144,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨Z2279,(R Z7147 u104 104),Z2279,Z2279⟩,(R u45 (R u29 Z3115 29) 45)⟩,⟨⟨Z776,(R (R Z4977 u12 12) u76 76),Z776,Z776⟩,⟨(R Z1654 u88 88),Z6394,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨Z2452,Z7522,Z2452,Z2452⟩,Z3326⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3708,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R Z1144 u88 88),Z5475,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z1936,Z6576,Z1936,Z1936⟩,⟨(R u113 Z2720 113),Z7835,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z328,Z3883,Z328,Z328⟩,⟨Z1346,Z5994,Z1346,Z1346⟩,⟨Z2171,Z6832,Z2171,Z2171⟩,Z2868⟩,⟨⟨(R Z506 u76 76),(R (R Z4904 u12 12) u76 76),(R Z506 u76 76),(R Z506 u76 76)⟩,⟨Z1500,Z6208,Z1500,Z1500⟩,⟨(R u109 Z2319 109),(R Z7308 u88 88),(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3207⟩,⟨⟨(R Z908 u17 17),(R (R Z5007 u12 12) u76 76),(R Z908 u17 17),(R Z908 u17 17)⟩,⟨Z1753,Z6426,Z1753,Z1753⟩,⟨(R u49 Z2499 49),(R Z7542 u104 104),(R u49 Z2499 49),(R u49 Z2499 49)⟩,Z3385⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u84 84),Z3763,(R (R Z192 u76 76) u84 84),(R (R Z192 u76 76) u84 84)⟩,⟨Z1190,Z5724,Z1190,Z1190⟩,⟨(R Z1976 u104 104),(R Z6620 u104 104),(R Z1976 u104 104),(R Z1976 u104 104)⟩,Z2773⟩,⟨⟨(R u16 Z355 16),(R (R Z4747 u12 12) u76 76),(R u16 Z355 16),(R u16 Z355 16)⟩,⟨Z1380,Z6028,Z1380,Z1380⟩,⟨Z2189,(R Z6951 u104 104),Z2189,Z2189⟩,(R Z2967 u60 60)⟩,⟨⟨Z555,(R (R Z4923 u12 12) u76 76),Z555,Z555⟩,⟨(R u93 Z1532 93),Z6276,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u45 Z2337 45),(R Z7371 u104 104),(R u45 Z2337 45),(R u45 Z2337 45)⟩,Z3264⟩,⟨⟨(R Z988 u81 81),(R (R Z5038 u12 12) u76 76),(R Z988 u81 81),(R Z988 u81 81)⟩,⟨(R u103 Z1798 103),(R (R Z6464 u88 88) u104 104),(R u103 Z1798 103),(R u103 Z1798 103)⟩,⟨(R u49 Z2531 49),(R Z7567 u88 88),(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3469⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26271 ok26271)
