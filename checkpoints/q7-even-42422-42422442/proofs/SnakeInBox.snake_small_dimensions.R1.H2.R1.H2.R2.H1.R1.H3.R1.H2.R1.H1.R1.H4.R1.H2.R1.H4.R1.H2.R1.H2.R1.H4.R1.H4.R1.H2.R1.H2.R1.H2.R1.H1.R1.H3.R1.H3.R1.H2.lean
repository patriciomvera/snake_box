import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1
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
private def s37636 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 70926889558125) (lf 57349) (lf 57349)) (node (lf 29140078370853) (lf 138548935098396) (lf 29140078370853) (lf 29140078370853)) (node (lf 9224227824150015983770) (lf 131955757547606) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 8389402717) (lf 9076842994153359736840) (lf 8389402717) (lf 8389402717))) (node (node (lf 92919001325703) (lf 3449251) (lf 92919001325703) (lf 92919001325703)) (node (lf 8560118005452542083208) (lf 116561118134336) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 112713432342661) (lf 1130504671472320532) (lf 112713432342661) (lf 112713432342661)) (node (lf 15906709733) (lf 8560172037099036901396) (lf 15906709733) (lf 15906709733))) (node (node (lf 7748434236364146507923) (lf 3506491) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 16174653609) (lf 131951865233436) (lf 16174653609) (lf 16174653609)) (node (lf 59928551661581) (lf 1130533261190987832) (lf 59928551661581) (lf 59928551661581)) (node (lf 62129722712141) (lf 1044925280483409956) (lf 62129722712141) (lf 62129722712141))) (node (node (lf 1253401) (lf 3285391) (lf 1253401) (lf 1253401)) (node (lf 135802102669463) (lf 9372080988917983051816) (lf 135802102669463) (lf 135802102669463)) (node (lf 14295802005) (lf 630578719991365640) (lf 14295802005) (lf 14295802005)) (node (lf 141303419347177) (lf 8781695121958818873412) (lf 141303419347177) (lf 141303419347177)))) (node (node (node (lf 4630585349) (lf 70927023792239) (lf 4630585349) (lf 4630585349)) (node (lf 1026919682362613892) (lf 98967321215016) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 12685058205) (lf 738675560167014408) (lf 12685058205) (lf 12685058205)) (node (lf 14832738461) (lf 9076545758776975998988) (lf 14832738461) (lf 14832738461))) (node (node (lf 11476770955) (lf 3293461) (lf 11476770955) (lf 11476770955)) (node (lf 90673421238057828838834188) (lf 1736788) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 1468229559387742214) (lf 1130512368188047382) (lf 1468229559387742214) (lf 1468229559387742214)) (node (lf 7449927751) (lf 9076536757075279380502) (lf 7449927751) (lf 7449927751))) (node (node (lf 99516339658901) (lf 3227975) (lf 99516339658901) (lf 99516339658901)) (node (lf 16308920467) (lf 8855355976573503766558) (lf 16308920467) (lf 16308920467)) (node (lf 1062970472097415308) (lf 138001997496390) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 132507057823949) (lf 1044926379995037734) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 10268893321) (lf 3309943) (lf 10268893321) (lf 10268893321)) (node (lf 31339772813337) (lf 138550143057966) (lf 31339772813337) (lf 31339772813337)) (node (lf 14967038151) (lf 7305586267904576503816) (lf 14967038151) (lf 14967038151)) (node (lf 68727329415221) (lf 9445777909713082318918) (lf 68727329415221) (lf 68727329415221)))) (node (node (node (lf 13221798021) (lf 70927023841345) (lf 13221798021) (lf 13221798021)) (node (lf 1035927981531660455) (lf 116559775957036) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 8523341855) (lf 1107970729612066824) (lf 8523341855) (lf 8523341855)) (node (lf 2089183) (lf 9003083041655174840332) (lf 2089183) (lf 2089183))) (node (node (lf 112710479093893) (lf 3195173) (lf 112710479093893) (lf 112710479093893)) (node (lf 130303739076749) (lf 6198817661073102192664) (lf 130303739076749) (lf 130303739076749)) (node (lf 44535120437257) (lf 90165322481691) (lf 44535120437257) (lf 44535120437257)) (node (lf 1908841) (lf 9445615753738217619478) (lf 1908841) (lf 1908841))) (node (node (lf 30238650343447) (lf 3375445) (lf 30238650343447) (lf 30238650343447)) (node (lf 134702322573461) (lf 98967321215016) (lf 134702322573461) (lf 134702322573461)) (node (lf 62128917192781) (lf 138005219033168) (lf 62128917192781) (lf 62128917192781)) (node (lf 13503584177088541573222) (lf 891813886658396216) (lf 13503584177088541573222) (lf 13503584177088541573222))) (node (node (lf 1946329101) (lf 3473791) (lf 1946329101) (lf 1946329101)) (node (lf 106115288719513) (lf 109963377180726) (lf 106115288719513) (lf 106115288719513)) (node (lf 15101239449) (lf 8560036922513145774088) (lf 15101239449) (lf 15101239449)) (node (lf 1135041811574325428) (lf 9003074085033454960744) (lf 1135041811574325428) (lf 1135041811574325428)))) (node (node (node (lf 13355786375) (lf 141304224555201) (lf 13355786375) (lf 13355786375)) (node (lf 11342766245) (lf 105565196386356) (lf 11342766245) (lf 11342766245)) (node (lf 17248559295) (lf 1130537656284774412) (lf 17248559295) (lf 17248559295)) (node (lf 1990885) (lf 6789077440436839301140) (lf 1990885) (lf 1990885))) (node (node (lf 10671480971) (lf 3506477) (lf 10671480971) (lf 10671480971)) (node (lf 16040452263) (lf 116558433779736) (lf 16040452263) (lf 16040452263)) (node (lf 1663051) (lf 1130531060959739942) (lf 1663051) (lf 1663051)) (node (lf 1080992019110461640) (lf 9076870023447705403414) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 118208171548823) (lf 3514795) (lf 118208171548823) (lf 118208171548823)) (node (lf 31339772698647) (lf 8855355982071061905448) (lf 31339772698647) (lf 31339772698647)) (node (lf 1744981) (lf 1108015258624950299) (lf 1744981) (lf 1744981)) (node (lf 62129856946281) (lf 9003074058645175894072) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 999903581552459918) (lf 1245208) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 94905178124558540946620442) (lf 131954281152576) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 1810635) (lf 9076680864566774104072) (lf 1810635) (lf 1810635)) (lf 140204310323383)))) (node (node (node (node (lf 1161938600137375748) (lf 114852675792889672121417788) (lf 1161938600137375748) (lf 1161938600137375748)) (node (lf 10773348927599370608644) (lf 95668115193886) (lf 10773348927599370608644) (lf 10773348927599370608644)) (node (lf 8389140541) (lf 9372081019704308629600) (lf 8389140541) (lf 8389140541)) (node (lf 6241820701) (lf 9076861008551869251592) (lf 6241820701) (lf 6241820701))) (node (node (lf 110511187370117) (lf 3211529) (lf 110511187370117) (lf 110511187370117)) (node (lf 11611234443) (lf 138551351017536) (lf 11611234443) (lf 11611234443)) (node (lf 125907840311429) (lf 1044920335634071572) (lf 125907840311429) (lf 125907840311429)) (node (lf 16443613413) (lf 9076689878363098628116) (lf 16443613413) (lf 16443613413))) (node (node (lf 46731190542357) (lf 3408193) (lf 46731190542357) (lf 46731190542357)) (node (lf 1080969475363537064) (lf 8264898036627138740254) (lf 1080969475363537064) (lf 1080969475363537064)) (node (lf 100344827939109294114947084) (lf 1153059505665212472) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 68727060930637) (lf 1107975676206120996) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 1677910025) (lf 3408241) (lf 1677910025) (lf 1677910025)) (node (lf 105015642742935) (lf 105564659515436) (lf 105015642742935) (lf 105015642742935)) (node (lf 134704470204565) (lf 9445372551661757775880) (lf 134704470204565) (lf 134704470204565)) (node (lf 1153054011731837160) (lf 9076861041537218084932) (lf 1153054011731837160) (lf 1153054011731837160)))) (node (node (node (lf 2483200005) (lf 115457138711704186097745982) (lf 2483200005) (lf 2483200005)) (node (lf 10846928735012546469894) (lf 112161460944936) (lf 10846928735012546469894) (lf 10846928735012546469894)) (node (lf 16980091037) (lf 828747552714588168) (lf 16980091037) (lf 16980091037)) (node (lf 8523620447) (lf 8707691942095406694412) (lf 8523620447) (lf 8523620447))) (node (node (lf 13624500363) (lf 3277079) (lf 13624500363) (lf 13624500363)) (node (lf 15906218155) (lf 1835104) (lf 15906218155) (lf 15906218155)) (node (lf 15503909063) (lf 1130533258909286422) (lf 15503909063) (lf 15503909063)) (node (lf 6912794663) (lf 9445480645749396258838) (lf 6912794663) (lf 6912794663))) (node (node (lf 117110136316053) (lf 3375433) (lf 117110136316053) (lf 117110136316053)) (node (lf 64325255864371) (lf 117658348077086) (lf 64325255864371) (lf 64325255864371)) (node (lf 16040845511) (lf 1130533262130511942) (lf 16040845511) (lf 16040845511)) (node (lf 132507057627309) (lf 1153012772662542374) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 12416393365) (lf 3219847) (lf 12416393365) (lf 12416393365)) (node (lf 35737953542185) (lf 100067638165556) (lf 35737953542185) (lf 35737953542185)) (node (lf 16577650839) (lf 9076473698983914684424) (lf 16577650839) (lf 16577650839)) (node (lf 13724904574675183108148) (lf 1062977062656868432) (lf 13724904574675183108148) (lf 13724904574675183108148)))) (node (node (node (lf 1543577607) (lf 70926889525345) (lf 1543577607) (lf 1543577607)) (node (lf 1384489) (lf 138550008840236) (lf 1384489) (lf 1384489)) (node (lf 17114341567) (lf 1130481581190922252) (lf 17114341567) (lf 17114341567)) (node (lf 12987084341976450695248) (lf 828740402130911246) (lf 12987084341976450695248) (lf 12987084341976450695248))) (node (node (lf 918820095354028164) (lf 3326245) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 34637770711055) (lf 7084306412609045069848) (lf 34637770711055) (lf 34637770711055)) (node (lf 12101532530700077023240) (lf 1044925283906158628) (lf 12101532530700077023240) (lf 12101532530700077023240)) (node (lf 13282160193960349040712) (lf 9445624760937472376854) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 47830836371475) (lf 3408215) (lf 47830836371475) (lf 47830836371475)) (node (lf 101716973625493) (lf 7896026211044618059816) (lf 101716973625493) (lf 101716973625493)) (node (lf 1513271052884082760) (lf 1130533264412213352) (lf 1513271052884082760) (lf 1513271052884082760)) (node (lf 16175194347) (lf 9445624779629170049080) (lf 16175194347) (lf 16175194347))) (node (node (lf 846763051944411276) (lf 86871619387416) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 101716973658265) (lf 123157516910646) (lf 101716973658265) (lf 101716973658265)) (node (lf 1008923978503880856) (lf 7231952413996934955016) (lf 1008923978503880856) (lf 1008923978503880856)) (node (lf 65428660084791) (lf 9076870070726705397868) (lf 65428660084791) (lf 65428660084791)))) (node (node (node (lf 11208417415) (lf 1157564759124213952) (lf 11208417415) (lf 11208417415)) (node (lf 101716168335497) (lf 1474612) (lf 101716168335497) (lf 101716168335497)) (node (lf 17248559289) (lf 1130504671069667342) (lf 17248559289) (lf 17248559289)) (node (lf 133056612319460) (lf 9076473705580984451092) (lf 133056612319460) (lf 133056612319460))) (node (node (lf 11745353871) (lf 3359031) (lf 11745353871) (lf 11745353871)) (node (lf 96218744414351) (lf 139648178307096) (lf 96218744414351) (lf 96218744414351)) (node (lf 15772262603) (lf 1130537658029604902) (lf 15772262603) (lf 15772262603)) (node (lf 1080992019110232232) (lf 6789149506826970382372) (lf 1080992019110232232) (lf 1080992019110232232))) (node (node (lf 118208171532435) (lf 3309923) (lf 118208171532435) (lf 118208171532435)) (node (lf 93694038668630720082395158) (lf 8855392010868080934952) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 12544200348022960848916) (lf 1153051257381847148) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 70926084202577) (lf 8560181070686570725444) (lf 70926084202577) (lf 70926084202577))) (node (node (lf 6509813789) (lf 92369446043676) (lf 6509813789) (lf 6509813789)) (node (lf 1548443) (lf 8855355999663247949896) (lf 1548443) (lf 1548443)) (node (lf 1827019) (lf 8707754990291166740488) (lf 1827019) (lf 1827019)) (lf 1144050111280234678)))) (node (node (node (node (lf 1138823) (lf 141304224653501) (lf 1138823) (lf 1138823)) (node (lf 125906229469349) (lf 112160789856286) (lf 125906229469349) (lf 125906229469349)) (node (lf 4094009373) (lf 129752774959212) (lf 4094009373) (lf 4094009373)) (node (lf 15101305045) (lf 9445840926023005159432) (lf 15101305045) (lf 15101305045))) (node (node (lf 900803497552822404) (lf 3326217) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 1053937981860438154) (lf 1638472) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 1026937276696404100) (lf 1130534358286712852) (lf 1026937276696404100) (lf 1026937276696404100)) (node (lf 16443547813) (lf 1107966880113098772) (lf 16443547813) (lf 16443547813))) (node (node (lf 83417800140907063963435012) (lf 3178821) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 131954281644200) (lf 8855211861385427648542) (lf 131954281644200) (lf 131954281644200)) (node (lf 130306960629957) (lf 1044942876092203076) (lf 130306960629957) (lf 130306960629957)) (node (lf 110016824881924623630630988) (lf 9076861023945032040484) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 3825410069) (lf 3277173) (lf 3825410069) (lf 3825410069)) (node (lf 9076653869361651925158) (lf 112161729380396) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 65426781003799) (lf 666607517010395144) (lf 65426781003799) (lf 65426781003799)) (node (lf 16443662547) (lf 1062958370958999622) (lf 16443662547) (lf 16443662547)))) (node (node (node (lf 10000343173) (lf 9445881521099734106334) (lf 10000343173) (lf 10000343173)) (node (lf 10847144912193109417990) (lf 138549740404776) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 4362592303) (lf 85221278613512) (lf 4362592303) (lf 4362592303)) (node (lf 8523603999) (lf 8560181039900245147660) (lf 8523603999) (lf 8523603999))) (node (node (lf 42334217805837) (lf 3408153) (lf 42334217805837) (lf 42334217805837)) (node (lf 12684992677) (lf 139654083887216) (lf 12684992677) (lf 12684992677)) (node (lf 1646665) (lf 1130538756467507222) (lf 1646665) (lf 1646665)) (node (lf 15638257831) (lf 8781478923887937257494) (lf 15638257831) (lf 15638257831))) (node (node (lf 117110136283269) (lf 3440973) (lf 117110136283269) (lf 117110136283269)) (node (lf 64325255864341) (lf 139648580960286) (lf 64325255864341) (lf 64325255864341)) (node (lf 130856783528134) (lf 1153059506604736582) (lf 130856783528134) (lf 130856783528134)) (node (lf 9298240007368016167084) (lf 9076861025044543668262) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 237595) (lf 3441021) (lf 237595) (lf 237595)) (node (lf 94298575369917379513745432) (lf 109963242962996) (lf 94298575369917379513745432) (lf 94298575369917379513745432)) (node (lf 9076798001593970114710) (lf 738665111048454152) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 139104664461493) (lf 1071986461069115472) (lf 139104664461493) (lf 139104664461493)))) (node (node (node (lf 2617368583) (lf 141304359002353) (lf 2617368583) (lf 2617368583)) (node (lf 31338833174537) (lf 105564793733166) (lf 31338833174537) (lf 31338833174537)) (node (lf 12819226783) (lf 1130504670935449612) (lf 12819226783) (lf 12819226783)) (node (lf 843877) (lf 891790796914212878) (lf 843877) (lf 843877))) (node (node (lf 1171471) (lf 3260711) (lf 1171471) (lf 1171471)) (node (lf 11142328842320922066958) (lf 6715425574329711493144) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 15638012103) (lf 1130538757407031332) (lf 15638012103) (lf 15638012103)) (node (lf 13282160193960348811304) (lf 1107967979624726550) (lf 13282160193960348811304) (lf 13282160193960348811304))) (node (node (lf 84023517438318590189256710) (lf 3359067) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 134702322458773) (lf 7822320299542938452008) (lf 134702322458773) (lf 134702322458773)) (node (lf 12470512451469814947858) (lf 1108013062084804712) (lf 12470512451469814947858) (lf 12470512451469814947858)) (node (lf 16175194287) (lf 1098979471933440056) (lf 16175194287) (lf 16175194287))) (node (node (lf 8117414155484147122316) (lf 98966247473176) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 833265998702641304) (lf 109964048269376) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 123159531028632) (lf 8707691939896383438856) (lf 123159531028632) (lf 123159531028632)) (lf 13798732086116386390070))) (node (node (node (lf 22541666164741) (lf 3162371) (lf 22541666164741) (lf 22541666164741)) (node (lf 11342749833) (lf 116560447045686) (lf 11342749833) (lf 11342749833)) (node (lf 55531042054213) (lf 1062934733740933134) (lf 55531042054213) (lf 55531042054213)) (node (lf 7047258181) (lf 7305739396888977145876) (lf 7047258181) (lf 7047258181))) (node (node (lf 5570224147) (lf 3178809) (lf 5570224147) (lf 5570224147)) (node (lf 8781505959233624260750) (lf 7527028272577902870556) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1679437) (lf 1130511270958104632) (lf 1679437) (lf 1679437)) (node (lf 7449960523) (lf 9002758795676143108132) (lf 7449960523) (lf 7449960523))) (node (node (lf 118209782210711) (lf 3228009) (lf 118209782210711) (lf 118209782210711)) (node (lf 101717107957927) (lf 9371909852132142661672) (lf 101717107957927) (lf 101717107957927)) (node (lf 14295916693) (lf 1153059509289091182) (lf 14295916693) (lf 14295916693)) (node (lf 70926084153425) (lf 9445624786226239815748) (lf 70926084153425) (lf 70926084153425))) (node (node (lf 4362313753) (lf 100066027552796) (lf 4362313753) (lf 4362313753)) (node (lf 1564827) (lf 139651399532616) (lf 1564827) (lf 1564827)) (node (lf 2056403) (lf 1044909887320621064) (lf 2056403) (lf 2056403)) (lf 2056315)))) (node (node (node (node (lf 1089541) (lf 9445872513900345000124) (lf 1089541) (lf 1089541)) (node (lf 125906229436549) (lf 1294366) (lf 125906229436549) (lf 125906229436549)) (node (lf 12953559213) (lf 698139315229851656) (lf 12953559213) (lf 12953559213)) (node (lf 14832804045) (lf 9445408582657800060940) (lf 14832804045) (lf 14832804045))) (node (node (lf 900812294652502148) (lf 3244303) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 11068316684945203691532) (lf 1671244) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 1468229559387750471) (lf 1130494776001740822) (lf 1468229559387750471) (lf 1468229559387750471)) (node (lf 7986815079) (lf 9445777882225291624468) (lf 7986815079) (lf 7986815079))) (node (node (lf 99516339626131) (lf 3293509) (lf 99516339626131) (lf 99516339626131)) (node (lf 12148170899) (lf 7379517371482252951582) (lf 12148170899) (lf 12148170899)) (node (lf 990904631520952460) (lf 1130534361507938372) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 132507057873101) (lf 8560118003799113007142) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 84122774184073) (lf 3211639) (lf 84122774184073) (lf 84122774184073)) (node (lf 9076653868811560468630) (lf 8264961095818015064110) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 12618104422856248672278) (lf 9445399573259522048008) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 16309182643) (lf 1153030364848586822) (lf 16309182643) (lf 16309182643)))) (node (node (node (lf 11074117765) (lf 9408965512754617893054) (lf 11074117765) (lf 11074117765)) (node (lf 127004935774343) (lf 100067101294636) (lf 127004935774343) (lf 127004935774343)) (node (lf 4228309023) (lf 1062934733338279944) (lf 4228309023) (lf 4228309023)) (node (lf 15101321375) (lf 8707908114877520871436) (lf 15101321375) (lf 15101321375))) (node (node (lf 9887797121271134789636) (lf 3359007) (lf 9887797121271134789636) (lf 9887797121271134789636)) (node (lf 15906349229) (lf 6198808653873847435288) (lf 15906349229) (lf 15906349229)) (node (lf 57729796874311) (lf 1130494776941264932) (lf 57729796874311) (lf 57729796874311)) (node (lf 16577781959) (lf 882787995705966614) (lf 16577781959) (lf 16577781959))) (node (node (lf 7822230218758660702340) (lf 3211601) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 93091568025198314593337364) (lf 6715425583125804515368) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 130856783495310) (lf 138004547862608) (lf 130856783495310) (lf 130856783495310)) (node (lf 9298240007367613317292) (lf 8707746009480191049784) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 1302683) (lf 3359103) (lf 1302683) (lf 1302683)) (node (lf 106115288719541) (lf 131953475846196) (lf 106115288719541) (lf 106115288719541)) (node (lf 15101255881) (lf 9445471630853560107016) (lf 15101255881) (lf 15101255881)) (node (lf 1135041812513980596) (lf 1108019656671526992) (lf 1135041812513980596) (lf 1135041812513980596)))) (node (node (node (lf 4765048839) (lf 141304358904001) (lf 4765048839) (lf 4765048839)) (node (lf 57728185999397) (lf 1425454) (lf 57728185999397) (lf 57728185999397)) (node (lf 1581121) (lf 1044920335097200652) (lf 1581121) (lf 1581121)) (node (lf 942187) (lf 8707908115977032499214) (lf 942187) (lf 942187))) (node (node (lf 1215997189164187654) (lf 3375405) (lf 1215997189164187654) (lf 1215997189164187654)) (node (lf 11745452175) (lf 100065759117336) (lf 11745452175) (lf 11745452175)) (node (lf 13490495625) (lf 1130511269750145062) (lf 13490495625) (lf 13490495625)) (node (lf 132506789388489) (lf 9076843001849941131286) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 100615582834835) (lf 3318163) (lf 100615582834835) (lf 100615582834835)) (node (lf 9002839869819446395028) (lf 109962437656616) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 16309215443) (lf 1071986464089030764) (lf 16309215443) (lf 16309215443)) (node (lf 16040911023) (lf 8781695115361749106744) (lf 16040911023) (lf 16040911023))) (node (node (lf 105014031999119) (lf 116558433779736) (lf 105014031999119) (lf 105014031999119)) (node (lf 499755) (lf 9371909865326282195008) (lf 499755) (lf 499755)) (node (lf 680011) (lf 882780299124572168) (lf 680011) (lf 680011)) (lf 113039213249465437307715638))) (node (node (node (lf 9740205152082650513412) (lf 3227907) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 12416524425) (lf 138550679928886) (lf 12416524425) (lf 12416524425)) (node (lf 11953940561512800755716) (lf 1130485979774369812) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 7315693605) (lf 8781478922788425629716) (lf 7315693605) (lf 7315693605))) (node (node (lf 14161191059) (lf 3359035) (lf 14161191059) (lf 14161191059)) (node (lf 12953444521) (lf 8855247889082935050268) (lf 12953444521) (lf 12953444521)) (node (lf 59928820162629) (lf 138001057972280) (lf 59928820162629) (lf 59928820162629)) (node (lf 16040943787) (lf 9002839860469435924516) (lf 16040943787) (lf 16040943787))) (node (node (lf 7896026205551489900690) (lf 3195245) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 105015777091735) (lf 9298239969427482083368) (lf 105015777091735) (lf 105015777091735)) (node (lf 14832804037) (lf 5460866824533992112136) (lf 14832804037) (lf 14832804037)) (node (lf 16175194349) (lf 1098986069003206724) (lf 16175194349) (lf 16175194349))) (node (node (lf 1297071879068287000) (lf 116558702215196) (lf 1297071879068287000) (lf 1297071879068287000)) (node (lf 2056371) (lf 138552156323916) (lf 2056371) (lf 2056371)) (node (lf 9224371956932425629850) (lf 1107960283043332104) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 2089211))))) (node (node (node (node (node (lf 90117) (lf 114852675792889672658419804) (lf 90117) (lf 90117)) (node (lf 10773132750418941878276) (lf 139648446742556) (lf 10773132750418941878276) (lf 10773132750418941878276)) (node (lf 4362575925) (lf 131956428636256) (lf 4362575925) (lf 4362575925)) (node (lf 6510321693) (lf 9445777875628221857800) (lf 6510321693) (lf 6510321693))) (node (node (lf 110511187370119) (lf 3514795) (lf 110511187370119) (lf 110511187370119)) (node (lf 1400875) (lf 123158187999296) (lf 1400875) (lf 1400875)) (node (lf 125907571875973) (lf 1130511268542185492) (lf 125907571875973) (lf 125907571875973)) (node (lf 16443580645) (lf 891794095449096212) (lf 16443580645) (lf 16443580645))) (node (node (lf 1220629) (lf 3522875) (lf 1220629) (lf 1220629)) (node (lf 16174817453) (lf 139648446742556) (lf 16174817453) (lf 16174817453)) (node (lf 100344827939109294114947140) (lf 1130534360702631992) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 68726792478797) (lf 1062939679261327396) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 1677910037) (lf 3309935) (lf 1677910037) (lf 1677910037)) (node (lf 100617327796375) (lf 8264925065921484406828) (lf 100617327796375) (lf 100617327796375)) (node (lf 16443416725) (lf 8559919828922833928200) (lf 16443416725) (lf 16443416725)) (node (lf 16175177961) (lf 9076843027138708570180) (lf 16175177961) (lf 16175177961)))) (node (node (node (lf 1409392645) (lf 69826975227999) (lf 1409392645) (lf 1409392645)) (node (lf 1026919682631049348) (lf 100066832859176) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 16980091061) (lf 1130493675550572552) (lf 16980091061) (lf 16980091061)) (node (lf 16980353181) (lf 7231952416195958210572) (lf 16980353181) (lf 16980353181))) (node (node (lf 13624254603) (lf 3326229) (lf 13624254603) (lf 13624254603)) (node (lf 11068532865973856010252) (lf 138552693194836) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 14430052551) (lf 137998776270870) (lf 14430052551) (lf 14430052551)) (node (lf 7449927719) (lf 9445471638550141501462) (lf 7449927719) (lf 7449927719))) (node (node (lf 117108525703317) (lf 3260743) (lf 117108525703317) (lf 117108525703317)) (node (lf 1089971177462849682) (lf 112160789856286) (lf 1089971177462849682) (lf 1089971177462849682)) (node (lf 16040681671) (lf 1044943975603830854) (lf 16040681671) (lf 16040681671)) (node (lf 132507057823917) (lf 1062940778772955174) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 12416393367) (lf 3342711) (lf 12416393367) (lf 12416393367)) (node (lf 35737953558569) (lf 139649654702126) (lf 35737953558569) (lf 35737953558569)) (node (lf 14967038103) (lf 675614716265152520) (lf 14967038103) (lf 14967038103)) (node (lf 68727329169461) (lf 9076861042636729712710) (lf 68727329169461) (lf 68727329169461)))) (node (node (node (lf 7231862348606289805445) (lf 70927023743073) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 1035923583082487942) (lf 123156845821996) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 12953575607) (lf 1130538755527983112) (lf 12953575607) (lf 12953575607)) (node (lf 1826975) (lf 675618014800035854) (lf 1826975) (lf 1826975))) (node (node (lf 112711552835717) (lf 3227941) (lf 112711552835717) (lf 112711552835717)) (node (lf 8707709974640019669132) (lf 6715326495137909162008) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 57729259970569) (lf 90170356006948) (lf 57729259970569) (lf 57729259970569)) (node (lf 62129454227529) (lf 891795194960723990) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 47830836387863) (lf 3391829) (lf 47830836387863) (lf 47830836387863)) (node (lf 103916265447589) (lf 9371756729744811786280) (lf 103916265447589) (lf 103916265447589)) (node (lf 62128917192777) (lf 140747891277904) (lf 62128917192777) (lf 62128917192777)) (node (lf 13503521126143666995246) (lf 8560181064089500958776) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 4093878285) (lf 3506559) (lf 4093878285) (lf 4093878285)) (node (lf 101717107875993) (lf 116560447045686) (lf 101717107875993) (lf 101717107875993)) (node (lf 14295834777) (lf 8707610875103090622472) (lf 14295834777) (lf 14295834777)) (node (lf 2023543) (lf 9076861061328427384936) (lf 2023543) (lf 2023543)))) (node (node (node (lf 10134610055) (lf 141303419248833) (lf 10134610055) (lf 10134610055)) (node (lf 12416524455) (lf 112162266251316) (lf 12416524455) (lf 12416524455)) (node (lf 12953559225) (lf 1153059502712422412) (lf 12953559225) (lf 12953559225)) (node (lf 1925351) (lf 675621313334919188) (lf 1925351) (lf 1925351))) (node (node (lf 11745222795) (lf 3359023) (lf 11745222795) (lf 11745222795)) (node (lf 12819226767) (lf 117657945423896) (lf 12819226767) (lf 12819226767)) (node (lf 7181279307) (lf 1062940781927301158) (lf 7181279307) (lf 7181279307)) (node (lf 1080992019110461608) (lf 9445804904922567524374) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 100615582834823) (lf 3162467) (lf 100615582834823) (lf 100615582834823)) (node (lf 65424767508519) (lf 112161460944936) (lf 65424767508519) (lf 65424767508519)) (node (lf 64327135158341) (lf 1108015261108060268) (lf 64327135158341) (lf 64327135158341)) (node (lf 62129856946257) (lf 9076861034940148318264) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 8191210140077751713934) (lf 138548666662936) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 1564861) (lf 138551351017536) (lf 1564861) (lf 1564861)) (node (lf 2056413) (lf 9445615746041636225032) (lf 2056413) (lf 2056413)) (lf 140204310192311)))) (node (node (node (node (lf 1106053) (lf 114852565098911132447113276) (lf 1106053) (lf 1106053)) (node (lf 99517413531813) (lf 98966650126366) (lf 99517413531813) (lf 99517413531813)) (node (lf 4094074925) (lf 138554572243056) (lf 4094074925) (lf 4094074925)) (node (lf 8389369933) (lf 9445795890026731372552) (lf 8389369933) (lf 8389369933))) (node (node (lf 110512261111941) (lf 3227913) (lf 110512261111941) (lf 110512261111941)) (node (lf 15772000427) (lf 139650862661696) (lf 15772000427) (lf 15772000427)) (node (lf 1026937276964864197) (lf 1130531059751780372) (lf 1026937276964864197) (lf 1026937276964864197)) (node (lf 15906676933) (lf 1044916484390387732) (lf 15906676933) (lf 15906676933))) (node (node (lf 46732801155093) (lf 3473729) (lf 46732801155093) (lf 46732801155093)) (node (lf 131953073684648) (lf 92369580261406) (lf 131953073684648) (lf 131953073684648)) (node (lf 100344827939109294114897932) (lf 891820488761327684) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 68727060930605) (lf 1153011673150914596) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 3825410071) (lf 3482023) (lf 3825410071) (lf 3825410071)) (node (lf 135802505322663) (lf 9298023798844391161900) (lf 135802505322663) (lf 135802505322663)) (node (lf 9003002017000365523092) (lf 6789068426640514777096) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 1990771) (lf 9076897070334237114436) (lf 1990771) (lf 1990771)))) (node (node (node (lf 4630683653) (lf 115457101795695841518534718) (lf 4630683653) (lf 4630683653)) (node (lf 10847144912193109426215) (lf 116559507521576) (lf 10847144912193109426215) (lf 10847144912193109426215)) (node (lf 9298023808193998979228) (lf 1130504670667014152) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 6510338079) (lf 9002839847275296391180) (lf 6510338079) (lf 6510338079))) (node (node (lf 7453250302387237781643) (lf 3293463) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 95119232770189) (lf 138553498501216) (lf 95119232770189) (lf 95119232770189)) (node (lf 14430036103) (lf 1130534358420930582) (lf 14430036103) (lf 14430036103)) (node (lf 16040927463) (lf 7231952421693516349462) (lf 16040927463) (lf 16040927463))) (node (node (lf 99516339626117) (lf 3408201) (lf 99516339626117) (lf 99516339626117)) (node (lf 29140480991253) (lf 131951999451166) (lf 29140480991253) (lf 29140480991253)) (node (lf 14966907023) (lf 1130534361642156102) (lf 14966907023) (lf 14966907023)) (node (lf 139104127590573) (lf 8707908129171172032550) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 12416393353) (lf 3375485) (lf 12416393353) (lf 12416393353)) (node (lf 35737953542169) (lf 9297978767246163886132) (lf 35737953542169) (lf 35737953542169)) (node (lf 135804116164807) (lf 9445408580458776805384) (lf 135804116164807) (lf 135804116164807)) (node (lf 13724936101521842143284) (lf 1099005860212703312) (lf 13724936101521842143284) (lf 13724936101521842143284)))) (node (node (node (lf 2617319431) (lf 70926889525313) (lf 2617319431) (lf 2617319431)) (node (lf 31338833174565) (lf 139649520484396) (lf 31338833174565) (lf 31338833174565)) (node (lf 12819292335) (lf 1130484879725854732) (lf 12819292335) (lf 12819292335)) (node (lf 17248821471) (lf 882783597659455502) (lf 17248821471) (lf 17248821471))) (node (node (lf 918828891447050372) (lf 3162407) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 61026049777679) (lf 92369177608216) (lf 61026049777679) (lf 61026049777679)) (node (lf 13490512069) (lf 1130531060825522212) (lf 13490512069) (lf 13490512069)) (node (lf 13282160193960349040680) (lf 1044917583902015510) (lf 13282160193960349040680) (lf 13282160193960349040680))) (node (node (lf 47832446984211) (lf 3424599) (lf 47832446984211) (lf 47832446984211)) (node (lf 134702591025317) (lf 100066832859176) (lf 134702591025317) (lf 134702591025317)) (node (lf 1513271053890756680) (lf 1130534363923857512) (lf 1513271053890756680) (lf 1513271053890756680)) (node (lf 16175194343) (lf 1044936275599687736) (lf 16175194343) (lf 16175194343))) (node (node (lf 990878240020267148) (lf 92369177608216) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 106115288604825) (lf 131953610063926) (lf 106115288604825) (lf 106115288604825)) (node (lf 123159665344664) (lf 7305739390291907379208) (lf 123159665344664) (lf 123159665344664)) (node (lf 69826975162455) (lf 9076897092324469669996) (lf 69826975162455) (lf 69826975162455)))) (node (node (node (lf 13355901063) (lf 9482770506746634698944) (lf 13355901063) (lf 13355901063)) (node (lf 128105521160359) (lf 139650057355316) (lf 128105521160359) (lf 128105521160359)) (node (lf 1153027620231151800) (lf 1130511268139532302) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1876069) (lf 9445408587055846572052) (lf 1876069) (lf 1876069))) (node (node (lf 783713206178758790) (lf 3408183) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 131403384971431) (lf 6198817663272125448220) (lf 131403384971431) (lf 131403384971431)) (node (lf 13758980235) (lf 1130538757541249062) (lf 13758980235) (lf 13758980235)) (node (lf 1080992018976014504) (lf 747687703466000420) (lf 1080992018976014504) (lf 1080992018976014504))) (node (node (lf 118209782145171) (lf 3342691) (lf 118209782145171) (lf 118209782145171)) (node (lf 93696104730989123407855654) (lf 116559507521576) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 12544308438262509879316) (lf 1153059509154873452) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 70926084186217) (lf 8707755023276515573828) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 4362330137) (lf 94568469331996) (lf 4362330137) (lf 4362330137)) (node (lf 2056381) (lf 9298077857433082495048) (lf 2056381) (lf 2056381)) (node (lf 2056415) (lf 9002902895471056437256) (lf 2056415) (lf 2056415)) (lf 1112522164304265398)))) (node (node (node (node (lf 1204359) (lf 139104664527037) (lf 1204359) (lf 1204359)) (node (lf 99517413499013) (lf 116558836432926) (lf 99517413499013) (lf 99517413499013)) (node (lf 8389107757) (lf 140754333728795) (lf 8389107757) (lf 8389107757)) (node (lf 15101305037) (lf 8559928838321111941132) (lf 15101305037) (lf 15101305037))) (node (node (lf 900812293645844612) (lf 3195149) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 1417261) (lf 116561923440716) (lf 1417261) (lf 1417261)) (node (lf 1026937276964839556) (lf 1130537656821645332) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 15369543845) (lf 1153002877057892372) (lf 15369543845) (lf 15369543845))) (node (node (lf 83418980840614172431630340) (lf 3195205) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 1466419) (lf 94568603549726) (lf 1466419) (lf 1466419)) (node (lf 121509793800333) (lf 1130531062973005892) (lf 121509793800333) (lf 121509793800333)) (node (lf 110016824881924623630630956) (lf 9003083054849314373668) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 31337759285257) (lf 3309941) (lf 31337759285257) (lf 31337759285257)) (node (lf 9076653869361651925142) (lf 123156845821996) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 52232641372183) (lf 8559955857719852957704) (lf 52232641372183) (lf 52232641372183)) (node (lf 16443662515) (lf 1071965570347958342) (lf 16443662515) (lf 16443662515)))) (node (node (node (lf 11074084997) (lf 9445881521099734106302) (lf 11074084997) (lf 11074084997)) (node (lf 100617059377319) (lf 139649252048936) (lf 100617059377319) (lf 100617059377319)) (node (lf 4362592287) (lf 137997836746760) (lf 4362592287) (lf 4362592287)) (node (lf 15101321431) (lf 1044912086343876620) (lf 15101321431) (lf 15101321431))) (node (node (lf 9887652997285959254020) (lf 3391773) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 11611185293) (lf 2064508) (lf 11611185293) (lf 11611185293)) (node (lf 44535120453701) (lf 1153059503383511062) (lf 44535120453701) (lf 44535120453701)) (node (lf 16577847527) (lf 9002839852772854530070) (lf 16577847527) (lf 16577847527))) (node (node (lf 6641530511650192507012) (lf 3457357) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 64324987297813) (lf 7379472340983537303592) (lf 64324987297813) (lf 64324987297813)) (node (lf 122059348295822) (lf 127553751547984) (lf 122059348295822) (lf 122059348295822)) (node (lf 8855504637150434525356) (lf 7305793459875714990136) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 253979) (lf 3473789) (lf 253979) (lf 253979)) (node (lf 11511025036863824265240) (lf 7822338320538517733428) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 15101255893) (lf 8560027915313891016712) (lf 15101255893) (lf 15101255893)) (node (lf 139104664330421) (lf 1099008059235991632) (lf 139104664330421) (lf 139104664330421)))) (node (node (node (lf 4764852231) (lf 141304359002337) (lf 4764852231) (lf 4764852231)) (node (lf 57728185999399) (lf 112161863598126) (lf 57728185999399) (lf 57728185999399)) (node (lf 17114325167) (lf 1130511268005314572) (lf 17114325167) (lf 17114325167)) (node (lf 876645) (lf 1044913185855504398) (lf 876645) (lf 876645))) (node (node (lf 25840603750411) (lf 3309863) (lf 25840603750411) (lf 25840603750411)) (node (lf 11142328850567594852366) (lf 7379508360984463310872) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 13490512009) (lf 1153059504323035172) (lf 13490512009) (lf 13490512009)) (node (lf 13282160193960214593576) (lf 1153003976569520150) (lf 13282160193960214593576) (lf 13282160193960214593576))) (node (node (lf 84023517546404981246148614) (lf 3391835) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 6936804533563976614036) (lf 7896107275837910876200) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 14430150867) (lf 1130538761970434152) (lf 14430150867) (lf 14430150867)) (node (lf 17114718443) (lf 1107986671322398776) (lf 17114718443) (lf 17114718443))) (node (node (lf 1302559) (lf 100065759117336) (lf 1302559) (lf 1302559)) (node (lf 864792845495894168) (lf 112163071557696) (lf 864792845495894168) (lf 864792845495894168)) (node (lf 761931) (lf 9076626821371245559816) (lf 761931) (lf 761931)) (lf 13798732086116386258998))) (node (node (node (lf 40134926082057) (lf 3187075) (lf 40134926082057) (lf 40134926082057)) (node (lf 15637749925) (lf 123157516910646) (lf 15637749925) (lf 15637749925)) (node (lf 55531042086981) (lf 1130533258372415502) (lf 55531042086981) (lf 55531042086981)) (node (lf 7047258149) (lf 828743700665794580) (lf 7047258149) (lf 7047258149))) (node (node (lf 82814444134824463330082835) (lf 3211577) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 11745468585) (lf 6715425576528734748700) (lf 11745468585) (lf 11745468585)) (node (lf 44535388921925) (lf 891813891691561016) (lf 44535388921925) (lf 44535388921925)) (node (lf 16040960235) (lf 828752496758816804) (lf 16040960235) (lf 16040960235))) (node (node (lf 118209782145159) (lf 3260777) (lf 118209782145159) (lf 118209782145159)) (node (lf 101717107957911) (lf 8855446054063609479208) (lf 101717107957911) (lf 101717107957911)) (node (lf 134704470319301) (lf 1130538762775740532) (lf 134704470319301) (lf 134704470319301)) (node (lf 13577380161132323242064) (lf 1044942872669454404) (lf 13577380161132323242064) (lf 13577380161132323242064))) (node (node (lf 6509797401) (lf 105563585773596) (lf 6509797401) (lf 6509797401)) (node (lf 2056383) (lf 116561923440716) (lf 2056383) (lf 2056383)) (node (lf 1728667) (lf 1062924286098538504) (lf 1728667) (lf 1728667)) (lf 1024123)))) (node (node (node (node (lf 872488965) (lf 9445872513899808129212) (lf 872488965) (lf 872488965)) (node (lf 810742502202318980) (lf 138549069316126) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 12953559197) (lf 1130484879457419272) (lf 12953559197) (lf 12953559197)) (node (lf 16980353237) (lf 738667310071709708) (lf 16980353237) (lf 16980353237))) (node (node (lf 1138699) (lf 3260687) (lf 1138699) (lf 1138699)) (node (lf 11068532865973856059428) (lf 138552156323916) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 1468220762355195910) (lf 828747553654112278) (lf 1468220762355195910) (lf 1468220762355195910)) (node (lf 7047274567) (lf 9076861015148939018260) (lf 7047274567) (lf 7047274567))) (node (node (lf 117108525670547) (lf 3342661) (lf 117108525670547) (lf 117108525670547)) (node (lf 16308936883) (lf 8264961087021922041886) (lf 16308936883) (lf 16308936883)) (node (lf 1062962225558880396) (lf 1130537660042870852) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 132507057873069) (lf 8707691956389057855526) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 101715094462613) (lf 3228023) (lf 101715094462613) (lf 101715094462613)) (node (lf 1515577) (lf 100067235512366) (lf 1515577) (lf 1515577)) (node (lf 14430134471) (lf 6124994647185017716744) (lf 14430134471) (lf 14430134471)) (node (lf 9224480056519836713138) (lf 8707908146763358076998) (lf 9224480056519836713138) (lf 9224480056519836713138)))) (node (node (node (lf 13221601413) (lf 2105473) (lf 13221601413) (lf 13221601413)) (node (lf 100617059360903) (lf 105564659515436) (lf 100617059360903) (lf 100617059360903)) (node (lf 8523341879) (lf 1130533257969762312) (lf 8523341879) (lf 8523341879)) (node (lf 1827031) (lf 8781695091172493295628) (lf 1827031) (lf 1827031))) (node (node (lf 95118293049483) (lf 3211553) (lf 95118293049483) (lf 95118293049483)) (node (lf 15906218125) (lf 6420169582758764707864) (lf 15906218125) (lf 15906218125)) (node (lf 44535120453641) (lf 828752501791981604) (lf 44535120453641) (lf 44535120453641)) (node (lf 16577781927) (lf 8560172038198548529174) (lf 16577781927) (lf 16577781927))) (node (node (lf 7822230220957683957892) (lf 3244369) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 101716973740197) (lf 7379508369780556333096) (lf 101716973740197) (lf 101716973740197)) (node (lf 1071978770662473870) (lf 138004682096720) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 1957999) (lf 9002893914660080746552) (lf 1957999) (lf 1957999))) (node (node (lf 1269907) (lf 3383707) (lf 1269907) (lf 1269907)) (node (lf 101717107974313) (lf 138550545711156) (lf 101717107974313) (lf 101717107974313)) (node (lf 15101255833) (lf 6789149491433807593480) (lf 15101255833) (lf 15101255833)) (node (lf 1135041812513849524) (lf 1153055653616320592) (lf 1135041812513849524) (lf 1135041812513849524)))) (node (node (node (lf 9597689991) (lf 141304358772929) (lf 9597689991) (lf 9597689991)) (node (lf 57727112224777) (lf 138550143057966) (lf 57727112224777) (lf 57727112224777)) (node (lf 8657575993) (lf 1130531059214909452) (lf 8657575993) (lf 8657575993)) (node (lf 1594336947366314084) (lf 9003074035555431710734) (lf 1594336947366314084) (lf 1594336947366314084))) (node (node (lf 1215997190170861574) (lf 3391789) (lf 1215997190170861574) (lf 1215997190170861574)) (node (lf 16040452267) (lf 9371765728147973521432) (lf 16040452267) (lf 16040452267)) (node (lf 128106595131529) (lf 1130512369261789222) (lf 128106595131529) (lf 128106595131529)) (node (lf 132506789388457) (lf 9445777883324803252246) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 118207768879251) (lf 3375457) (lf 118207768879251) (lf 118207768879251)) (node (lf 9002857884217955877012) (lf 9298059825442386935848) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 14430134419) (lf 1130534364192292972) (lf 14430134419) (lf 14430134419)) (node (lf 17114718383) (lf 9076843020541638803512) (lf 17114718383) (lf 17114718383))) (node (node (lf 855771350710796430) (lf 117657945423896) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 516147) (lf 123158187999296) (lf 516147) (lf 516147)) (node (lf 104576584825608356753915930) (lf 8560172030501967134728) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 140204310421719))) (node (node (node (lf 79791760605869319544422404) (lf 3293443) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 15637881001) (lf 139650191573046) (lf 15637881001) (lf 15637881001)) (node (lf 11953940565910847266820) (lf 1130493676355878932) (lf 11953940565910847266820) (lf 11953940565910847266820)) (node (lf 7852564549) (lf 9002839851673342902292) (lf 7852564549) (lf 7852564549))) (node (node (lf 12013723795) (lf 3391803) (lf 12013723795) (lf 12013723795)) (node (lf 16174669993) (lf 100066027552796) (lf 16174669993) (lf 16174669993)) (node (lf 44535388872717) (lf 1044936279022436408) (lf 44535388872717) (lf 44535388872717)) (node (lf 9224444023324234301610) (lf 882795692287361060) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 7896026202252887867526) (lf 3244397) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 135802505339063) (lf 9372026945722454507560) (lf 135802505339063) (lf 135802505339063)) (node (lf 16443482325) (lf 6789032397843495747592) (lf 16443482325) (lf 16443482325)) (node (lf 141303419363561) (lf 1107993268392165444) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 1297089471254331416) (lf 123155772080156) (lf 1297089471254331416) (lf 1297089471254331416)) (node (lf 1400987) (lf 131955623329876) (lf 1400987) (lf 1400987)) (node (lf 1810525) (lf 1152996279988125704) (lf 1810525) (lf 1810525)) (lf 2056435))))) (node (node (node (node (node (lf 155653) (lf 114852675792889672658419772) (lf 155653) (lf 155653)) (node (lf 10773348923201055662084) (lf 92369580261406) (lf 10773348923201055662084) (lf 10773348923201055662084)) (node (lf 4362575917) (lf 138553498501216) (lf 4362575917) (lf 4362575917)) (node (lf 6241820749) (lf 8781713103371979554824) (lf 6241820749) (lf 6241820749))) (node (node (lf 110512261111943) (lf 3547567) (lf 110512261111943) (lf 110512261111943)) (node (lf 3154485291) (lf 131954281152576) (lf 3154485291) (lf 3154485291)) (node (lf 125908377247941) (lf 1130512368053829652) (lf 125908377247941) (lf 125908377247941)) (node (lf 15638241477) (lf 8560181044298291658772) (lf 15638241477) (lf 15638241477))) (node (node (lf 46732801122323) (lf 3350935) (lf 46732801122323) (lf 46732801122323)) (node (lf 16174817449) (lf 7084306415907579953182) (lf 16174817449) (lf 16174817449)) (node (lf 100344237589254090412032012) (lf 1130537659237564472) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 68726792478765) (lf 1071946878650286116) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 13745439023113) (lf 3342703) (lf 13745439023113) (lf 13745439023113)) (node (lf 135801968418983) (lf 98967589650476) (lf 135801968418983) (lf 135801968418983)) (node (lf 134705007206597) (lf 8707493781512778776584) (lf 134705007206597) (lf 134705007206597)) (node (lf 17248952557) (lf 9445777908613570691140) (lf 17248952557) (lf 17248952557)))) (node (node (node (lf 2483134469) (lf 115457138711704186634747966) (lf 2483134469) (lf 2483134469)) (node (lf 1368103) (lf 105564391079976) (lf 1368103) (lf 1368103)) (node (lf 12684992669) (lf 747682759421771784) (lf 12684992669) (lf 12684992669)) (node (lf 9298167940976408625308) (lf 828739302619283468) (lf 9298167940976408625308) (lf 9298167940976408625308))) (node (node (lf 11476787339) (lf 3162391) (lf 11476787339) (lf 11476787339)) (node (lf 11611234469) (lf 139652204838996) (lf 11611234469) (lf 11611234469)) (node (lf 15503794375) (lf 1130531059885998102) (lf 15503794375) (lf 15503794375)) (node (lf 7986798663) (lf 7305658333195195957270) (lf 7986798663) (lf 7986798663))) (node (node (lf 99516071190661) (lf 3293511) (lf 99516071190661) (lf 99516071190661)) (node (lf 1482805) (lf 9298077834343338311710) (lf 1482805) (lf 1482805)) (node (lf 13624729743) (lf 1130531063107223622) (lf 13624729743) (lf 13624729743)) (node (lf 139104396091597) (lf 1098969576328790054) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 101715094446217) (lf 3449251) (lf 101715094446217) (lf 101715094446217)) (node (lf 35737953558553) (lf 7896026217641687826484) (lf 35737953558553) (lf 35737953558553)) (node (lf 16577650887) (lf 8559964864919107715080) (lf 16577650887) (lf 16577650887)) (node (lf 13724936101522781798452) (lf 9076897071433748742214) (lf 13724936101522781798452) (lf 13724936101522781798452)))) (node (node (node (lf 1105927) (lf 70927023743041) (lf 1105927) (lf 1105927)) (node (lf 1035927981128999046) (lf 131952938975276) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 12953575599) (lf 1153006725885853704) (lf 12953575599) (lf 12953575599)) (node (lf 17114587295) (lf 9076473702282449567758) (lf 17114587295) (lf 17114587295))) (node (node (lf 112711552966797) (lf 3260709) (lf 112711552966797) (lf 112711552966797)) (node (lf 1433647) (lf 86871619387416) (lf 1433647) (lf 1433647)) (node (lf 57729796874249) (lf 90168208523300) (lf 57729796874249) (lf 57729796874249)) (node (lf 57731139051561) (lf 8560181045397803286550) (lf 57731139051561) (lf 57731139051561))) (node (node (lf 47832447000599) (lf 3424597) (lf 47832447000599) (lf 47832447000599)) (node (lf 103916265447573) (lf 7379517376979811090472) (lf 103916265447573) (lf 103916265447573)) (node (lf 12396716473473078755400) (lf 140754333728848) (lf 12396716473473078755400) (lf 12396716473473078755400)) (node (lf 13503584176538450182190) (lf 9002902921859335503928) (lf 13503584176538450182190) (lf 13503584176538450182190))) (node (node (lf 85837127663780156267462668) (lf 3539327) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 106115288703145) (lf 117659958689846) (lf 106115288703145) (lf 106115288703145)) (node (lf 15101141145) (lf 9002758780282980319240) (lf 15101141145) (lf 15101141145)) (node (lf 69826975260759) (lf 9076897090125446414440) (lf 69826975260759) (lf 69826975260759)))) (node (node (node (lf 11208351879) (lf 1157564759124345056) (lf 11208351879) (lf 11208351879)) (node (lf 11342766217) (lf 116560312827956) (lf 11342766217) (lf 11342766217)) (node (lf 141300197728441) (lf 1130494775464869902) (lf 141300197728441) (lf 141300197728441)) (node (lf 1990887) (lf 8559964871516177481748) (lf 1990887) (lf 1990887))) (node (node (lf 10671480967) (lf 3457327) (lf 10671480967) (lf 10671480967)) (node (lf 16040583343) (lf 131951596797976) (lf 16040583343) (lf 16040583343)) (node (lf 5167996939) (lf 1130533259983028262) (lf 5167996939) (lf 5167996939)) (node (lf 8855486620552901755048) (lf 9445831926520331796502) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 118207768879239) (lf 3195235) (lf 118207768879239) (lf 118207768879239)) (node (lf 65424767508503) (lf 9298077839840896450600) (lf 65424767508503) (lf 65424767508503)) (node (lf 64327135043605) (lf 1108015258960576620) (lf 64327135043605) (lf 64327135043605)) (node (lf 70926084202601) (lf 9003083065844430651448) (lf 70926084202601) (lf 70926084202601))) (node (node (lf 2080612377) (lf 139648178307096) (lf 2080612377) (lf 2080612377)) (node (lf 1548467) (lf 139650862661696) (lf 1548467) (lf 1548467)) (node (lf 1810587) (lf 891787498379329544) (lf 1810587) (lf 1810587)) (lf 1144050111280365782)))) (node (node (node (node (lf 1138821) (lf 141304224719085) (lf 1138821) (lf 1138821)) (node (lf 125905692598437) (lf 100066161770526) (lf 125905692598437) (lf 125905692598437)) (node (lf 4094074909) (lf 139654083887216) (lf 4094074909) (lf 4094074909)) (node (lf 6241755165) (lf 9445804897225986129928) (lf 6241755165) (lf 6241755165))) (node (node (lf 110512261243017) (lf 3260681) (lf 110512261243017) (lf 110512261243017)) (node (lf 11745452171) (lf 112163608428616) (lf 11745452171) (lf 11745452171)) (node (lf 954875284611965060) (lf 1062934734143586324) (lf 954875284611965060) (lf 954875284611965060)) (node (lf 15906676901) (lf 1062930883168305172) (lf 15906676901) (lf 15906676901))) (node (node (lf 46732801187861) (lf 3522881) (lf 46732801187861) (lf 46732801187861)) (node (lf 131954281660588) (lf 7527046288075924013086) (lf 131954281660588) (lf 131954281660588)) (node (lf 130305886871749) (lf 1130512371275055172) (lf 130305886871749) (lf 130305886871749)) (node (lf 62129722466349) (lf 8707908128071660404772) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 31337759301641) (lf 3178869) (lf 31337759301641) (lf 31337759301641)) (node (lf 135801968320663) (lf 7527172396562072010796) (lf 135801968320663) (lf 135801968320663)) (node (lf 1761367) (lf 7231790284410349322248) (lf 1761367) (lf 1761367)) (node (lf 7986913395) (lf 9445831951809099235396) (lf 7986913395) (lf 7986913395)))) (node (node (node (lf 4630814725) (lf 141304358953199) (lf 4630814725) (lf 4630814725)) (node (lf 10847144907794660253702) (lf 123156577386536) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 1564735) (lf 1130511267736879112) (lf 1564735) (lf 1564735)) (node (lf 8523604055) (lf 9076626823570268815372) (lf 8523604055) (lf 8523604055))) (node (node (lf 1155085) (lf 3326231) (lf 1155085) (lf 1155085)) (node (lf 130303739125925) (lf 1966192) (lf 130303739125925) (lf 130303739125925)) (node (lf 15503777927) (lf 1130537656955863062) (lf 15503777927) (lf 15503777927)) (node (lf 16577798375) (lf 828744800177422358) (lf 16577798375) (lf 16577798375))) (node (node (lf 117108525670533) (lf 3490121) (lf 117108525670533) (lf 117108525670533)) (node (lf 31339638464533) (lf 9298239963929923944478) (lf 31339638464533) (lf 31339638464533)) (node (lf 16040648847) (lf 1130537660177088582) (lf 16040648847) (lf 16040648847)) (node (lf 139104127393965) (lf 9003056034351061729318) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 828746454143238280) (lf 3391869) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 31339638497305) (lf 9371765743541136310324) (lf 31339638497305) (lf 31339638497305)) (node (lf 135804116164759) (lf 6125057697579801018376) (lf 135804116164759) (lf 135804116164759)) (node (lf 139104664576181) (lf 1108013059601662032) (lf 139104664576181) (lf 139104664576181)))) (node (node (node (lf 4764803079) (lf 70926889394241) (lf 4764803079) (lf 4764803079)) (node (lf 22542605918217) (lf 98967723868206) (lf 22542605918217) (lf 22542605918217)) (node (lf 12819292319) (lf 1130494775330652172) (lf 12819292319) (lf 12819292319)) (node (lf 17248821469) (lf 8560172033800502018062) (lf 17248821469) (lf 17248821469))) (node (node (lf 918828892453707914) (lf 3211559) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 11142112669538808283150) (lf 7379481339386699038744) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 128106595147973) (lf 1062939682415673380) (lf 128106595147973) (lf 128106595147973)) (node (lf 108807456308923179341512744) (lf 1062931982679932950) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 47832447049751) (lf 3490135) (lf 47832447049751) (lf 47832447049751)) (node (lf 134702591025301) (lf 105564391079976) (lf 134702591025301) (lf 134702591025301)) (node (lf 1728595) (lf 1099005862830047336) (lf 1728595) (lf 1728595)) (node (lf 17114734831) (lf 1062950674377605176) (lf 17114734831) (lf 17114734831))) (node (node (lf 990895282651873428) (lf 94568200896536) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 864792845495992488) (lf 138550679928886) (lf 864792845495992488) (lf 864792845495992488)) (node (lf 117661972889752) (lf 828737103596027912) (lf 117661972889752) (lf 117661972889752)) (node (lf 69826975031351) (lf 9445831973799331790956) (lf 69826975031351) (lf 69826975031351)))) (node (node (node (lf 13356032135) (lf 1157564758318907584) (lf 13356032135) (lf 13356032135)) (node (lf 128104447402121) (lf 105565330604086) (lf 128104447402121) (lf 128104447402121)) (node (lf 1613893) (lf 137998239399950) (lf 1613893) (lf 1613893)) (node (lf 7315726437) (lf 6789140490831622602772) (lf 7315726437) (lf 7315726437))) (node (node (lf 1204243) (lf 3424567) (lf 1204243) (lf 1204243)) (node (lf 131403384971407) (lf 86871887822876) (lf 131403384971407) (lf 131403384971407)) (node (lf 1925323) (lf 1153059504457252902) (lf 1925323) (lf 1925323)) (node (lf 1925227) (lf 8560036937906308562980) (lf 1925227) (lf 1925227))) (node (node (lf 100615985488007) (lf 3178857) (lf 100615985488007) (lf 100615985488007)) (node (lf 93696104730989123407855638) (lf 9298113868637915480104) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 14295916741) (lf 1130537662861443182) (lf 14295916741) (lf 14295916741)) (node (lf 62129722695761) (lf 9002902928456405270596) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 6509813785) (lf 95667980976156) (lf 6509813785) (lf 6509813785)) (node (lf 1564851) (lf 9371864833728054919240) (lf 1564851) (lf 1564851)) (node (lf 1826971) (lf 9076689871766028861448) (lf 1826971) (lf 1826971)) (lf 1144050110474928310)))) (node (node (node (node (lf 1204363) (lf 9445872513900345131228) (lf 1204363) (lf 1204363)) (node (lf 125906229502117) (lf 123155906297886) (lf 125906229502117) (lf 125906229502117)) (node (lf 8389107741) (lf 1130480481410842632) (lf 8389107741) (lf 8389107741)) (node (lf 16980386013) (lf 9002650696090946486284) (lf 16980386013) (lf 16980386013))) (node (node (lf 7379454317793297612932) (lf 3244301) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 24741897609229) (lf 123158993305676) (lf 24741897609229) (lf 24741897609229)) (node (lf 1630279) (lf 1130538756333289492) (lf 1630279) (lf 1630279)) (node (lf 1892455) (lf 8707908119275567382548) (lf 1892455) (lf 1892455))) (node (node (lf 86321931657363) (lf 3227973) (lf 86321931657363) (lf 86321931657363)) (node (lf 3691421747) (lf 9297933719155262193694) (lf 3691421747) (lf 3691421747)) (node (lf 130305886822541) (lf 1062957274601717828) (lf 130305886822541) (lf 130305886822541)) (node (lf 110016382146554406048989228) (lf 9445831934216913190948) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 3825410057) (lf 3342709) (lf 3825410057) (lf 3825410057)) (node (lf 9076626847213796245654) (lf 131952938975276) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 65426780905495) (lf 8707529810309797806088) (lf 65426780905495) (lf 65426780905495)) (node (lf 16577880275) (lf 1098987168514834502) (lf 16577880275) (lf 16577880275)))) (node (node (node (lf 13221568645) (lf 9445881521099733975230) (lf 13221568645) (lf 13221568645)) (node (lf 96218610196615) (lf 95669054717996) (lf 96218610196615) (lf 96218610196615)) (node (lf 8523358271) (lf 1044920334828765192) (lf 8523358271) (lf 8523358271)) (node (lf 1843423) (lf 1062926485121794060) (lf 1843423) (lf 1843423))) (node (node (lf 9887797112474035109892) (lf 3490077) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 15906218149) (lf 2080894) (lf 15906218149) (lf 15906218149)) (node (lf 57729259987013) (lf 747687708499165220) (lf 57729259987013) (lf 57729259987013)) (node (lf 16040911047) (lf 9076626829067826954262) (lf 16040911047) (lf 16040911047))) (node (node (lf 7822122132367603810436) (lf 3490125) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 93089501971846011145191444) (lf 7527046293573482151976) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 130855441318030) (lf 138004279394384) (lf 130855441318030) (lf 130855441318030)) (node (lf 9298240007368015970476) (lf 882806687403638840) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 221203) (lf 3506557) (lf 221203) (lf 221203)) (node (lf 11511056563710617518104) (lf 112162266251316) (lf 11511056563710617518104) (lf 11511056563710617518104)) (node (lf 14430150857) (lf 8707601867903835865096) (lf 14430150857) (lf 14430150857)) (node (lf 134705544077493) (lf 1108015258624950352) (lf 134705544077493) (lf 134705544077493)))) (node (node (node (lf 2617434119) (lf 141304359002305) (lf 2617434119) (lf 2617434119)) (node (lf 57727112241161) (lf 116559910174766) (lf 57727112241161) (lf 57727112241161)) (node (lf 17114325151) (lf 1130512367516958732) (lf 17114325151) (lf 17114325151)) (node (lf 942181) (lf 1062927584633421838) (lf 942181) (lf 942181))) (node (node (lf 9961448981879698046982) (lf 3326247) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 11142328850567594819598) (lf 98966247473176) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 128106595147913) (lf 828753601303609382) (lf 128106595147913) (lf 128106595147913)) (node (lf 132506789404873) (lf 8707908120375079010326) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 84023517546408279848181766) (lf 3473755) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 9002857885867424759972) (lf 8265042157312772997160) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 16309199059) (lf 1153049058358591592) (lf 16309199059) (lf 16309199059)) (node (lf 16040943791) (lf 1153022668267192376) (lf 16040943791) (lf 16040943791))) (node (node (lf 2080563215) (lf 105563317338136) (lf 2080563215) (lf 2080563215)) (node (lf 864792845361676440) (lf 116561118134336) (lf 864792845361676440) (lf 864792845361676440)) (node (lf 778323) (lf 9445561702846107680776) (lf 778323) (lf 778323)) (lf 13798700558169410289718))) (node (node (node (lf 9740061028098481635332) (lf 3195139) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 101716168319113) (lf 131953610063926) (lf 101716168319113) (lf 101716168319113)) (node (lf 46734412128261) (lf 1153059502846640142) (lf 46734412128261) (lf 46734412128261)) (node (lf 7852630117) (lf 8560117993903508357140) (lf 7852630117) (lf 7852630117))) (node (node (lf 10134659219) (lf 3277113) (lf 10134659219) (lf 10134659219)) (node (lf 12953444525) (lf 7527082315773431414812) (lf 12953444525) (lf 12953444525)) (node (lf 59928551710789) (lf 1130512370469748792) (lf 59928551710789) (lf 59928551710789)) (node (lf 15906726091) (lf 8560118002699601379364) (lf 15906726091) (lf 15906726091))) (node (node (lf 6715326495144419672198) (lf 3309929) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 135802102669491) (lf 123156577386536) (lf 135802102669491) (lf 135802102669491)) (node (lf 117112149942421) (lf 1153059509691744372) (lf 117112149942421) (lf 117112149942421)) (node (lf 132507192107241) (lf 1062957271447371844) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 6510092317) (lf 109961632350236) (lf 6510092317) (lf 6510092317)) (node (lf 1466539) (lf 9298113888429124780108) (lf 1466539) (lf 1466539)) (node (lf 2056395) (lf 1071931485487497224) (lf 2056395) (lf 2056395)) (lf 1040507)))) (node (node (node (node (lf 1409359877) (lf 9335178535360133824700) (lf 1409359877) (lf 1409359877)) (node (lf 1026919682631073957) (lf 139648580960286) (lf 1026919682631073957) (lf 1026919682631073957)) (node (lf 16980123837) (lf 698140414741495816) (lf 16980123837) (lf 16980123837)) (node (lf 14832803997) (lf 8560027917512914272268) (lf 14832803997) (lf 14832803997))) (node (node (lf 1006739467) (lf 3391763) (lf 1006739467) (lf 1006739467)) (node (lf 11068532857727317475340) (lf 139651667968076) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 1468229558448218118) (lf 1130504671606538262) (lf 1468229558448218118) (lf 1468229558448218118)) (node (lf 7047274535) (lf 9445831925420820168724) (lf 7047274535) (lf 7047274535))) (node (node (lf 117110136283283) (lf 3162439) (lf 117110136283283) (lf 117110136283283)) (node (lf 12282388627) (lf 100066161770526) (lf 12282388627) (lf 12282388627)) (node (lf 1062970472097464460) (lf 1130538759554515012) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 130307900154029) (lf 882796791798988838) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 10268893333) (lf 3252619) (lf 10268893333) (lf 10268893333)) (node (lf 35737953558581) (lf 9371765740242601426990) (lf 35737953558581) (lf 35737953558581)) (node (lf 16577650899) (lf 6789077433839769534472) (lf 16577650899) (lf 16577650899)) (node (lf 2007157) (lf 9003056051943247773766) (lf 2007157) (lf 2007157)))) (node (node (node (lf 11074183301) (lf 70927023841393) (lf 11074183301) (lf 11074183301)) (node (lf 127005875298439) (lf 109962706092076) (lf 127005875298439) (lf 127005875298439)) (node (lf 4228243487) (lf 1130534357481406472) (lf 4228243487) (lf 4228243487)) (node (lf 17114587351) (lf 9003074034455920082956) (lf 17114587351) (lf 17114587351))) (node (node (lf 112710479093899) (lf 3244321) (lf 112710479093899) (lf 112710479093899)) (node (lf 103915460010125) (lf 85772107743256) (lf 103915460010125) (lf 103915460010125)) (node (lf 57729259986953) (lf 1130504672546062372) (lf 57729259986953) (lf 57729259986953)) (node (lf 15503777959) (lf 8707745990788493377558) (lf 15503777959) (lf 15503777959))) (node (node (lf 7822230220957885309060) (lf 3293521) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 101716973740181) (lf 7822230227550390878248) (lf 101716973740181) (lf 101716973740181)) (node (lf 53331750395977) (lf 138005084799056) (lf 53331750395977) (lf 53331750395977)) (node (lf 62129856929839) (lf 9076680890955053170744) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 1269899) (lf 3408255) (lf 1269899) (lf 1269899)) (node (lf 101717107974297) (lf 105565330604086) (lf 101717107974297) (lf 101717107974297)) (node (lf 14430052505) (lf 7305658325498614562824) (lf 14430052505) (lf 14430052505)) (node (lf 1103514964915290292) (lf 1153056753127964752) (lf 1103514964915290292) (lf 1103514964915290292)))) (node (node (node (lf 10134560903) (lf 141304224686305) (lf 10134560903) (lf 10134560903)) (node (lf 57728185999369) (lf 139649654702126) (lf 57728185999369) (lf 57728185999369)) (node (lf 11806492703664705601592) (lf 1062934733606715404) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 1892581) (lf 9076861011850404134926) (lf 1892581) (lf 1892581))) (node (node (lf 9961448981879698046982) (lf 3440941) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 12819226791) (lf 105563317338136) (lf 12819226791) (lf 12819226791)) (node (lf 15638012041) (lf 137999850012710) (lf 15638012041) (lf 15638012041)) (node (lf 128108474212521) (lf 9076861016248450646038) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 87421443301511) (lf 3408225) (lf 87421443301511) (lf 87421443301511)) (node (lf 9002857885867424645268) (lf 9371846801737359360040) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 16309182611) (lf 1099008061853302892) (lf 16309182611) (lf 16309182611)) (node (lf 9372026984762366017710) (lf 9445777902016500924472) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 999886538786652302) (lf 123155503644696) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 516139) (lf 9298167925027583557696) (lf 516139) (lf 516139)) (node (lf 1827037) (lf 8707745983091911983112) (lf 1827037) (lf 1827037)) (lf 140204310421687))) (node (node (node (lf 9740205152083657170950) (lf 3318163) (lf 9740205152083657170950) (lf 9740205152083657170950)) (node (lf 15637749897) (lf 109964048269376) (lf 15637749897) (lf 15637749897)) (node (lf 117111747322053) (lf 1130494775867523092) (lf 117111747322053) (lf 117111747322053)) (node (lf 7852564517) (lf 7305793440084505690132) (lf 7852564517) (lf 7852564517))) (node (node (lf 14161207443) (lf 3440955) (lf 14161207443) (lf 14161207443)) (node (lf 16174817455) (lf 105563585773596) (lf 16174817455) (lf 16174817455)) (node (lf 59929625501773) (lf 1130531062167699512) (lf 59929625501773) (lf 59929625501773)) (node (lf 1941613) (lf 8560172045895129923620) (lf 1941613) (lf 1941613))) (node (node (lf 7896026205551489900678) (lf 3211631) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 101717107859607) (lf 138549740404776) (lf 101717107859607) (lf 101717107859607)) (node (lf 14832803989) (lf 7231754255613330292744) (lf 14832803989) (lf 14832803989)) (node (lf 16175194345) (lf 1153029265336959044) (lf 16175194345) (lf 16175194345))) (node (node (lf 10625756967207314882584) (lf 131951865233436) (lf 10625756967207314882584) (lf 10625756967207314882584)) (node (lf 2056363) (lf 138552693194836) (lf 2056363) (lf 2056363)) (node (lf 6510321749) (lf 8707908112678497615880) (lf 6510321749) (lf 6510321749)) (lf 2056427))))) (node (node (node (node (node (lf 155659) (lf 114852675792889672658288700) (lf 155659) (lf 155659)) (node (lf 10773348927599102173188) (lf 94568603549726) (lf 10773348927599102173188) (lf 10773348927599102173188)) (node (lf 4362575901) (lf 139653010145376) (lf 4362575901) (lf 4362575901)) (node (lf 8389369941) (lf 9003074032256896827400) (lf 8389369941) (lf 8389369941))) (node (node (lf 92919001325701) (lf 3178761) (lf 92919001325701) (lf 92919001325701)) (node (lf 11745468587) (lf 1572928) (lf 11745468587) (lf 11745468587)) (node (lf 117111747289221) (lf 137998642053140) (lf 117111747289221) (lf 117111747289221)) (node (lf 15638241445) (lf 8707754996888236507156) (lf 15638241445) (lf 15638241445))) (node (node (lf 29139004497941) (lf 3375425) (lf 29139004497941) (lf 29139004497941)) (node (lf 105564794618024) (lf 7527028273677414498334) (lf 105564794618024) (lf 105564794618024)) (node (lf 100344827885064449117683724) (lf 1130538758749208632) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 59930564993069) (lf 1098968476817162276) (lf 59930564993069) (lf 59930564993069))) (node (node (lf 31337759301653) (lf 3375473) (lf 31337759301653) (lf 31337759301653)) (node (lf 135801968418967) (lf 100067101294636) (lf 135801968418967) (lf 135801968418967)) (node (lf 121510330671253) (lf 8707502788712033533960) (lf 121510330671253) (lf 121510330671253)) (node (lf 17248952553) (lf 9003074065242245660740) (lf 17248952553) (lf 17248952553)))) (node (node (node (lf 4630618117) (lf 115457138711704186634616894) (lf 4630618117) (lf 4630618117)) (node (lf 30239724216359) (lf 109962437656616) (lf 30239724216359) (lf 30239724216359)) (node (lf 16980091053) (lf 1130494775062216712) (lf 16980091053) (lf 16980091053)) (node (lf 6510338135) (lf 8560117989505461846028) (lf 6510338135) (lf 6510338135))) (node (node (lf 13624270987) (lf 3211543) (lf 13624270987) (lf 13624270987)) (node (lf 11611234445) (lf 1753174) (lf 11611234445) (lf 11611234445)) (node (lf 13490512007) (lf 1062934734277804054) (lf 13490512007) (lf 13490512007)) (node (lf 7986798631) (lf 9076545764274534137878) (lf 7986798631) (lf 7986798631))) (node (node (lf 117108257235077) (lf 3342663) (lf 117108257235077) (lf 117108257235077)) (node (lf 31339638579237) (lf 116558836432926) (lf 31339638579237) (lf 31339638579237)) (node (lf 16040681615) (lf 1062958374113345606) (lf 16040681615) (lf 16040681615)) (node (lf 139104396091565) (lf 1107976775717748774) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 10268876937) (lf 3187075) (lf 10268876937) (lf 10268876937)) (node (lf 31339772715033) (lf 8855256909476329340980) (lf 31339772715033) (lf 31339772715033)) (node (lf 14430036119) (lf 8707538817509052563464) (lf 14430036119) (lf 14430036119)) (node (lf 13724936101522781667380) (lf 9445840960107865620550) (lf 13724936101522781667380) (lf 13724936101522781667380)))) (node (node (node (lf 1006706695) (lf 70927023611969) (lf 1006706695) (lf 1006706695)) (node (lf 1035927981531652230) (lf 1409068) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 12953575583) (lf 1153059502443986952) (lf 12953575583) (lf 12953575583)) (node (lf 1843297) (lf 738668409583337486) (lf 1843297) (lf 1843297))) (node (node (lf 774704907278172292) (lf 3309861) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 25841409253391) (lf 6715371531134182948888) (lf 25841409253391) (lf 25841409253391)) (node (lf 12101532526851584983048) (lf 137999715794980) (lf 12101532526851584983048) (lf 12101532526851584983048)) (node (lf 62129453998121) (lf 9076689879462610255894) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 30238650327059) (lf 3359063) (lf 30238650327059) (lf 30238650327059)) (node (lf 134702859493557) (lf 7527091329569755938856) (lf 134702859493557) (lf 134702859493557)) (node (lf 1513262256791060552) (lf 1062977065811017832) (lf 1513262256791060552) (lf 1513262256791060552)) (node (lf 140203907735787) (lf 9076689898154307928120) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 121506572181645) (lf 85772107743256) (lf 121506572181645) (lf 121506572181645)) (node (lf 106115288703129) (lf 9298122883533751631926) (lf 106115288703129) (lf 106115288703129)) (node (lf 123159665344712) (lf 9445480638052814864392) (lf 123159665344712) (lf 123159665344712)) (node (lf 69826975260727) (lf 9003083094431732973676) (lf 69826975260727) (lf 69826975260727)))) (node (node (node (lf 13355835527) (lf 1157564759124345024) (lf 13355835527) (lf 13355835527)) (node (lf 15637749927) (lf 131953475846196) (lf 15637749927) (lf 15637749927)) (node (lf 17248559293) (lf 828747553117241358) (lf 17248559293) (lf 17248559293)) (node (lf 1990891) (lf 8707538824106122330132) (lf 1990891) (lf 1990891))) (node (node (lf 11745222791) (lf 3424565) (lf 11745222791) (lf 11745222791)) (node (lf 16040452239) (lf 138548666662936) (lf 16040452239) (lf 16040452239)) (node (lf 1679563) (lf 1130534359494672422) (lf 1679563) (lf 1679563)) (node (lf 1049465172316979368) (lf 9445840933719586553878) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 100615985488019) (lf 3228003) (lf 100615985488019) (lf 100615985488019)) (node (lf 65424633159703) (lf 9371864816135868874792) (lf 65424633159703) (lf 65424633159703)) (node (lf 12544308438262509879364) (lf 1130538762238869612) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 62129856913489) (lf 891820483728162884) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 4362330141) (lf 86871887822876) (lf 4362330141) (lf 4362330141)) (node (lf 1548459) (lf 9372081002112122585152) (lf 1548459) (lf 1548459)) (node (lf 1827027) (lf 8560181037701221892104) (lf 1827027) (lf 1827027)) (lf 1144050111280365750)))) (node (node (node (node (lf 1204357) (lf 141304224719069) (lf 1204357) (lf 1204357)) (node (lf 99517145063557) (lf 105563719991326) (lf 99517145063557) (lf 99517145063557)) (node (lf 8389107765) (lf 139654889193596) (lf 8389107765) (lf 8389107765)) (node (lf 8389369885) (lf 9445831918823750402056) (lf 8389369885) (lf 8389369885))) (node (node (lf 756688309476966532) (lf 3293449) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 15772016811) (lf 131954818023496) (lf 15772016811) (lf 15772016811)) (node (lf 1026932878649892996) (lf 1130533258775068692) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 16443547845) (lf 1098959680724140052) (lf 16443547845) (lf 16443547845))) (node (node (lf 46732801122309) (lf 3547567) (lf 46732801122309) (lf 46732801122309)) (node (lf 131954281660584) (lf 8264916051025648255006) (lf 131954281660584) (lf 131954281660584)) (node (lf 112713566560397) (lf 138001863278660) (lf 112713566560397) (lf 112713566560397)) (node (lf 68726792233005) (lf 9003056033251550101540) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 1677893641) (lf 3195253) (lf 1677893641) (lf 1677893641)) (node (lf 7010591510958326464662) (lf 7822338316140471222316) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 47834326425623) (lf 7305577260705321746440) (lf 47834326425623) (lf 47834326425623)) (node (lf 16577896691) (lf 1044943972181082182) (lf 16577896691) (lf 16577896691)))) (node (node (node (lf 9463472261) (lf 141304358887615) (lf 9463472261) (lf 9463472261)) (node (lf 10847144912192706764806) (lf 1376296) (lf 10847144912192706764806) (lf 10847144912192706764806)) (node (lf 4362592311) (lf 1130512367248523272) (lf 4362592311) (lf 4362592311)) (node (lf 6376054815) (lf 8560172032700990390284) (lf 6376054815) (lf 6376054815))) (node (node (lf 42333143932939) (lf 3375385) (lf 42333143932939) (lf 42333143932939)) (node (lf 130303739125901) (lf 138554572243056) (lf 130303739125901) (lf 130303739125901)) (node (lf 1035945575462789254) (lf 1107970730551590934) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 15638257863) (lf 8707691947592964833302) (lf 15638257863) (lf 15638257863))) (node (node (lf 117110136348821) (lf 3391821) (lf 117110136348821) (lf 117110136348821)) (node (lf 64325255864357) (lf 138549069316126) (lf 64325255864357) (lf 64325255864357)) (node (lf 16040845455) (lf 1130538759688732742) (lf 16040845455) (lf 16040845455)) (node (lf 9298240007368016167116) (lf 9003074048749571244070) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 1269787) (lf 3416479) (lf 1269787) (lf 1269787)) (node (lf 35737953443865) (lf 105565196386356) (lf 35737953443865) (lf 35737953443865)) (node (lf 135804116066455) (lf 6789140484234552836104) (lf 135804116066455) (lf 135804116066455)) (node (lf 134706483601589) (lf 1153049056546455632) (lf 134706483601589) (lf 134706483601589)))) (node (node (node (lf 1543626759) (lf 70926084087873) (lf 1543626759) (lf 1543626759)) (node (lf 57727112241189) (lf 100067235512366) (lf 57727112241189) (lf 57727112241189)) (node (lf 17114325175) (lf 828747552983023628) (lf 17114325175) (lf 17114325175)) (node (lf 140752589668572) (lf 8707745986390446866446) (lf 140752589668572) (lf 140752589668572))) (node (node (lf 918828892453707908) (lf 3227943) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 11142328850567594852390) (lf 95667712540696) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 110514274869385) (lf 1130537657895387172) (lf 110514274869385) (lf 110514274869385)) (node (lf 13282128667113555558440) (lf 1098960780235767830) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 84022336846697872777953286) (lf 3539287) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 103915996881045) (lf 7527172394363048755240) (lf 103915996881045) (lf 103915996881045)) (node (lf 5839167571) (lf 1130537662458789992) (lf 5839167571) (lf 5839167571)) (node (lf 140203907735727) (lf 1071957873766563896) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 990895282651873420) (lf 95667712540696) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 864792845495992472) (lf 139650191573046) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 123159665246360) (lf 8560117987306438590472) (lf 123159665246360) (lf 123159665246360)) (node (lf 65427854778423) (lf 9445840980998586548332) (lf 65427854778423) (lf 65427854778423)))) (node (node (node (lf 1122313) (lf 1157563658807279808) (lf 1122313) (lf 1122313)) (node (lf 12416524453) (lf 112162400469046) (lf 12416524453) (lf 12416524453)) (node (lf 46734412161093) (lf 1130531059349127182) (lf 46734412161093) (lf 46734412161093)) (node (lf 7852597349) (lf 738671708118220820) (lf 7852597349) (lf 7852597349))) (node (node (lf 1543675923) (lf 3522871) (lf 1543675923) (lf 1543675923)) (node (lf 131403384938639) (lf 7084306414808068325404) (lf 131403384938639) (lf 131403384938639)) (node (lf 1663115) (lf 882806692436803640) (lf 1663115) (lf 1663115)) (node (lf 7449976939) (lf 8707610890496253411364) (lf 7449976939) (lf 7449976939))) (node (node (lf 118208171532423) (lf 3211625) (lf 118208171532423) (lf 118208171532423)) (node (lf 93696104730988573316399126) (lf 117659019165736) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 16443416787) (lf 1130538762373087342) (lf 16443416787) (lf 16443416787)) (node (lf 70926084186193) (lf 9076689904751377694788) (lf 70926084186193) (lf 70926084186193))) (node (node (lf 6510092319) (lf 98966515908636) (lf 6510092319) (lf 6510092319)) (node (lf 1564843) (lf 138551887888456) (lf 1564843) (lf 1564843)) (node (lf 1728715) (lf 9445624753240890982408) (lf 1728715) (lf 1728715)) (lf 9372058511608756486326)))) (node (node (node (node (lf 80273610948740) (lf 9445872513900345131196) (lf 80273610948740) (lf 80273610948740)) (node (lf 125905692565637) (lf 131951999451166) (lf 125905692565637) (lf 125905692565637)) (node (lf 12953559221) (lf 1130481580922486792) (lf 12953559221) (lf 12953559221)) (node (lf 15101304989) (lf 9076473701182937939980) (lf 15101304989) (lf 15101304989))) (node (node (lf 900812294652502150) (lf 3162383) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 59926403915789) (lf 131955086458956) (lf 59926403915789) (lf 59926403915789)) (node (lf 56630687899719) (lf 1153059503249293332) (lf 56630687899719) (lf 56630687899719)) (node (lf 7449944167) (lf 9076843000750429503508) (lf 7449944167) (lf 7449944167))) (node (node (lf 99516071190675) (lf 3260741) (lf 99516071190675) (lf 99516071190675)) (node (lf 12282405043) (lf 6715425577628246376478) (lf 12282405043) (lf 12282405043)) (node (lf 1062970472097464516) (lf 1130533261996294212) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 139104396091627) (lf 828753596270444582) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 10330428896601853558792) (lf 3162487) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 9076653869361651826838) (lf 7084369475098456277038) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 12617996332616565440534) (lf 9076464691784659927048) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 16577880243) (lf 1107994367903793222) (lf 16577880243) (lf 16577880243)))) (node (node (node (lf 10000375941) (lf 9445881521099197104318) (lf 10000375941) (lf 10000375941)) (node (lf 100616656707719) (lf 98967589650476) (lf 100616656707719) (lf 100616656707719)) (node (lf 4228309039) (lf 1130531058946473992) (lf 4228309039) (lf 4228309039)) (node (lf 17114603743) (lf 1098955282677628940) (lf 17114603743) (lf 17114603743))) (node (node (lf 9887797121270128132100) (lf 3522845) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 12684992653) (lf 139654889193596) (lf 12684992653) (lf 12684992653)) (node (lf 40136939708425) (lf 747687706351681572) (lf 40136939708425) (lf 40136939708425)) (node (lf 16040911015) (lf 7305793441184017317910) (lf 16040911015) (lf 16040911015))) (node (node (lf 7822230220957885309074) (lf 3178833) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 93091568025198314593337380) (lf 8264925063722461151272) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 130856783528078) (lf 129752774836304) (lf 130856783528078) (lf 130856783528078)) (node (lf 9298226494919463764140) (lf 8560172056890246201400) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 1286299) (lf 3539325) (lf 1286299) (lf 1286299)) (node (lf 11511056563710483300376) (lf 116560312827956) (lf 11511056563710483300376) (lf 11511056563710483300376)) (node (lf 14430150809) (lf 9002749773083725561864) (lf 14430150809) (lf 14430150809)) (node (lf 1135041812513980628) (lf 1153051255569743952) (lf 1135041812513980628) (lf 1135041812513980628)))) (node (node (node (lf 4764917767) (lf 141304358904033) (lf 4764917767) (lf 4764917767)) (node (lf 31338833158153) (lf 131953073193006) (lf 31338833158153) (lf 31338833158153)) (node (lf 9371810785588483047582) (lf 137998105182220) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 942183) (lf 1098956382189256718) (lf 942183) (lf 942183))) (node (node (lf 1215988393071165446) (lf 3506473) (lf 1215988393071165446) (lf 1215988393071165446)) (node (lf 11745452199) (lf 7379517368183718068248) (lf 11745452199) (lf 11745452199)) (node (lf 15638012101) (lf 1130504672680280102) (lf 15638012101) (lf 15638012101)) (node (lf 128108608430249) (lf 9003056025554968707094) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 87421443301523) (lf 3490139) (lf 87421443301523) (lf 87421443301523)) (node (lf 9002857885867424759956) (lf 8855337967672552390696) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 14295916691) (lf 1153059508886437992) (lf 14295916691) (lf 14295916691)) (node (lf 17114718439) (lf 8707908139066776682552) (lf 17114718439) (lf 17114718439))) (node (node (lf 86441664369572064459407374) (lf 109961363914776) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 499763) (lf 117660629778496) (lf 499763) (lf 499763)) (node (lf 778315) (lf 7305793433487435923464) (lf 778315) (lf 778315)) (lf 13798732086115580952630))) (node (node (node (lf 9740205143286557491204) (lf 3219847) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 128105521160357) (lf 1490998) (lf 128105521160357) (lf 128105521160357)) (node (lf 11953940565911115726917) (lf 698140415546802196) (lf 11953940565911115726917) (lf 11953940565911115726917)) (node (lf 7315693637) (lf 8707691946493453205524) (lf 7315693637) (lf 7315693637))) (node (node (lf 12013707411) (lf 3309881) (lf 12013707411) (lf 12013707411)) (node (lf 16174669997) (lf 7822230220953321111580) (lf 16174669997) (lf 16174669997)) (node (lf 51132727140421) (lf 101165472284728) (lf 51132727140421) (lf 51132727140421)) (node (lf 15906726059) (lf 8707691955289546227748) (lf 15906726059) (lf 15906726059))) (node (node (lf 7895918115861830975622) (lf 3342697) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 105015777091751) (lf 131952670539816) (lf 105015777091751) (lf 105015777091751)) (node (lf 134704470319253) (lf 1153059509825962102) (lf 134704470319253) (lf 134704470319253)) (node (lf 141303419363565) (lf 1071964470836330564) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 6510092313) (lf 112160655638556) (lf 6510092313) (lf 6510092313)) (node (lf 1466523) (lf 131955086458956) (lf 1466523) (lf 1466523)) (node (lf 1663131) (lf 1098953083654373384) (lf 1663131) (lf 1663131)) (lf 2072827)))) (node (node (node (node (lf 2483101701) (lf 2089087) (lf 2483101701) (lf 2483101701)) (node (lf 1026915284316102788) (lf 94569274638376) (lf 1026915284316102788) (lf 1026915284316102788)) (node (lf 12685058221) (lf 1130485978969063432) (lf 12685058221) (lf 12685058221)) (node (lf 16980353229) (lf 9002758782482003574796) (lf 16980353229) (lf 16980353229))) (node (node (lf 9597722763) (lf 3277077) (lf 9597722763) (lf 9597722763)) (node (lf 11068532865973856059404) (lf 131955623329876) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 12027736550504451858438) (lf 1130511268676403222) (lf 12027736550504451858438) (lf 12027736550504451858438)) (node (lf 7986864231) (lf 738672807629848598) (lf 7986864231) (lf 7986864231))) (node (node (lf 86321931657349) (lf 3211591) (lf 86321931657349) (lf 86321931657349)) (node (lf 16308953267) (lf 105563719991326) (lf 16308953267) (lf 16308953267)) (node (lf 8707854107422429315212) (lf 1153059506470518852) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 139104396091621) (lf 891803991053746214) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 101715094462601) (lf 3277175) (lf 101715094462601) (lf 101715094462601)) (node (lf 31339772813353) (lf 116559910174766) (lf 31339772813353) (lf 31339772813353)) (node (lf 14430134423) (lf 7231799291609604079624) (lf 14430134423) (lf 14430134423)) (node (lf 68727329415253) (lf 9076843028238220197958) (lf 68727329415253) (lf 68727329415253)))) (node (node (node (lf 13221666949) (lf 70927023841377) (lf 13221666949) (lf 13221666949)) (node (lf 819750800968704134) (lf 112161729380396) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 8523341871) (lf 1130537656016338952) (lf 8523341871) (lf 8523341871)) (node (lf 14967038111) (lf 9076861010750892507148) (lf 14967038111) (lf 14967038111))) (node (node (lf 95118293049477) (lf 3178789) (lf 95118293049477) (lf 95118293049477)) (node (lf 130304812884133) (lf 9371648634557661675544) (lf 130304812884133) (lf 130304812884133)) (node (lf 57729796874309) (lf 1130511269615927332) (lf 57729796874309) (lf 57729796874309)) (node (lf 9076870068535266164902) (lf 9076680872263355498518) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 1237015) (lf 3162451) (lf 1237015) (lf 1237015)) (node (lf 99517816152213) (lf 7896017203845363302440) (lf 99517816152213) (lf 99517816152213)) (node (lf 62127843418185) (lf 135250333057104) (lf 62127843418185) (lf 62127843418185)) (node (lf 69826572574767) (lf 9445615772429915291704) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 1286173) (lf 3441023) (lf 1286173) (lf 1286173)) (node (lf 106115288719529) (lf 7896107283534492270646) (lf 106115288719529) (lf 106115288719529)) (node (lf 15101239497) (lf 747672310303211528) (lf 15101239497) (lf 15101239497)) (node (lf 9298262528114529304756) (lf 8781713156148537688168) (lf 9298262528114529304756) (lf 9298262528114529304756)))) (node (node (node (lf 11208302727) (lf 141304224686273) (lf 11208302727) (lf 11208302727)) (node (lf 10920940896786378424328) (lf 100067638165556) (lf 10920940896786378424328) (lf 10920940896786378424328)) (node (lf 12953575609) (lf 1130533258238197772) (lf 12953575609) (lf 12953575609)) (node (lf 1925349) (lf 9445795893325266255886) (lf 1925349) (lf 1925349))) (node (node (lf 96217938911371) (lf 3457325) (lf 96217938911371) (lf 96217938911371)) (node (lf 11745419407) (lf 7896107267041817853976) (lf 11745419407) (lf 11745419407)) (node (lf 1044945627757707400) (lf 1044926383417786406) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 132506789159081) (lf 9445795897723312766998) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 100615985504407) (lf 3490145) (lf 100615985504407) (lf 100615985504407)) (node (lf 1499191) (lf 7822338313941447966760) (lf 1499191) (lf 1499191)) (node (lf 1089988771796639890) (lf 1130537662727225452) (lf 1089988771796639890) (lf 1089988771796639890)) (node (lf 1974385) (lf 8781713129760258621496) (lf 1974385) (lf 1974385))) (node (node (lf 999903581552459926) (lf 131951596797976) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 417835) (lf 9371954901322555981888) (lf 417835) (lf 417835)) (node (lf 1810643) (lf 9002893888271801679880) (lf 1810643) (lf 1810643)) (lf 140204310323415))) (node (node (node (lf 9740205152083657170948) (lf 3350935) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 128105521160329) (lf 112163071557696) (lf 128105521160329) (lf 128105521160329)) (node (lf 125907840344261) (lf 828747553519894548) (lf 125907840344261) (lf 125907840344261)) (node (lf 6778560549) (lf 882786896194338836) (lf 6778560549) (lf 6778560549))) (node (node (lf 14161436819) (lf 3473723) (lf 14161436819) (lf 14161436819)) (node (lf 12953428137) (lf 109961632350236) (lf 12953428137) (lf 12953428137)) (node (lf 59928820162573) (lf 1062950677531951160) (lf 59928820162573) (lf 59928820162573)) (node (lf 68727060930667) (lf 891802891542118436) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 7896026205551422750854) (lf 3244399) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 135802102669479) (lf 139649252048936) (lf 135802102669479) (lf 135802102669479)) (node (lf 16443416773) (lf 7305541231908302716936) (lf 16443416773) (lf 16443416773)) (node (lf 17248952559) (lf 8707908145663846449220) (lf 17248952559) (lf 17248952559))) (node (node (lf 1351717) (lf 1277980) (lf 1351717) (lf 1351717)) (node (lf 2056347) (lf 139652204838996) (lf 2056347) (lf 2056347)) (node (lf 6510321741) (lf 9003056017858387312648) (lf 6510321741) (lf 6510321741)) (lf 2072701))))))
set_option maxRecDepth 524288 in
private def p37636 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x274004515f8f6e0c6c3dd515d82f6003c048515b86c6094c11790c10da145664679157933a22628aac66522a7169c2575151801e002c0ba514f801605da8a6c69d00aa08ba8a5c0ef030e0d841178153229323448a3c9811151451613f835d89ba02621acc35d07ca0d62816c06d2059450e31a864ea28319043a68830a06f114c81b417d805e023c00880ca82f305f40098178a27f0ea489d513d8072086a89dcad5075e2eba89cc4e70a651f0607a81328f771f0433087ba8e73005405e8ff68e6b1ce432f8734a26f185442e864ea26b26cc46fc98b11bd44ce29c8531014e03aa898c69b0d9d44be14282d2a25b1a4c11145758aea17e2895c6f30eb944a604f80c6a24f1e3c3dc512587d20f8c31c81e0a247038400b512182ce03ec88fc35b079d44762268451048d446e225838ea23303d40bb51178cba197c3ae4f4f9e963d3c3b08f4ca22b17ac2994fe985a61fd47f45107920a25da46dd10711b5444e43986cea223009414b8204a21f03d409c510d813e03aa885c63b0bf1442604f80ca8fdb1fe43fb88688fd31fa433287eca20f26bc4de500b8372402c2fc51058d76091a881c5dd2203178429850ff8c86077a87ec9c512070f84487890286db0db487dc9bf11db269447650f98d6620b43f3503988a240e2439c87312d943de0db81cea1eb027c06450f3837a06dc06450f19352263a877c289002d43b64e489c703d22772875c82d10d942fe02690bea1d30d8c11750e790e6221a417c6a909390b96172882f0eb94396173830ea1c7016424f50e1918a26464c08990a1bf0c5c20050dd86b60f5286dc1a12105436601f8134a1af1adc334487d91a621f449284a0a1ab06241b3807521a708bc868cfeb110d433e07e859f0abd43360e0818f138d432e31a8532a19309a435b805f048521ce43990c7923a1272862c07911832304861c9a9111143067f5896c927b256449e4937a14624da85fc49d00f2247485ec9a7110d42ee26284b9185d42e6682832d192542de2b390b5936225164d28944a1671364858c035092142be33487fb0f2a17e2502c1e7140942b626b86e0a1571aac37150a98b7e21ba853c43108b942963008802a147269c48e50a186c62d12402c7f31009398602e809098ef07044f44c1d831e06240ca8e6093b7016c030853290071fcc40149d393b6274c0a689c8983331dc60e8183183131de0c7818918ed427e3f9840f100942760368532a12f1fec84b509b8ce212fc23c50998552100284bc7910bf1425619686730052081a849c3b31196269c4785091850e0294075508f81ea04d2067c64508aa20da066c0cd001a033a7f8c44d1fe142363fc863d0fc620d2845c4130e1e2022844c1b903bd206e3fc84490c6e216c41a86b3083a185440d85d38de604f2285c6372111141e28385d30a1542263fc885b210f112441b50858c3e206a09ec7f71032206c3c786890cd104de09b800f027909d60198691069609d411040998132002c04b508380ba025a840c03f091921de004887710e941fe7f0895aa0fb114c830507b8d0a122a83cc37d04d6091283bc673040941d622790229143231c088887d114116162d284ae8ae715cc2c285f8a0e71ac41338242a0e30e3446442e9814a0ba4075506f8faa1954367506d8f1e0e043f545798af217e2835c31f080141a618b8390a0cf00fc09c48f3a09e23ca832c9a712d9418e07a817aa0c31fe441c48f5930223d282fc821179d41760208016a0b71a2c288848aa0b318642fc5057a0aa1b3a4c9c87d13254156827896ea0a71a4c020848ea0a3256448c504f93522302464c78f0fd521fe43f88c8815706f4055504d85ba0b5c200504ba04211ea824c613208f139c28c50458ff2091c35b86bb1071410e35d8244a08303ec0ba503f81ea05d27edc6171fb540f621281cc825b04b408d8016839b18740e6503b8eb614da81cc643037203a40f05029836e40a281bc7f90c821d6c41b50358d7a091a44ac99d1129409e0db9026913f260444f497b933a25ea819c78f0f6d40c63fb881aa05f26a4489502d8d7a0912815c97b133a24524a3c9bb128d25364d788da929725844a648819102252a80fc1b7203d40a631090278836073a812c91912b2231a7eec6211fb93f7e32d8fdf1221407e311901ea0471fe44195021922626a44b7501f8852073a80ec6f30e61261e4c38772a037239c4d289b0a0331ab437046eb8cba1f9a374c6e90cba1baa4dcc6b30fcd261e4dc89bb130d405e7f089aa85e30fd417850158182073a809c0d105e1404627585f8a01f1fdc213872d10393fce3f98ff29feb10bc7fa48b3935e22ca806c90908b9402e07e81dea013153c2cc50078186084c16150058e160a7a801c31720030a1c20f8400921326b44844fff8abe17e27fec4211ff704847ea4ff993ae07c44fa4ff7839e072c21081389feb0c541b64ff38c1e201a7f8c1b902be077a7f7c68f09213fb645f8feb934e232a486c9c508ba2216442890c92c721cc4b1865a9fd320a44e088e593162392471c9bb11c53f9e07a80169fcb06e40f04fe3841e0a024d6c9af135922e64dd88b89fc326ec4dc4fdf934e258a7eec1b7018a3f6e21281ce9107220c45a4fd9948e02c454c41cd836e048c0e64fd78cce198c0dc81df02c2057c3f54fd5836e07327e9c6fb07f617e27e8c4ed0a61) (ReplayFast.packedGroup 6 0x9447798f051e12331c352870706ce3a7c0d183d308d2117c785871390661c4a383cf051e12331c383818107a611a422f8f0b1066417a352c7830dd2135c77d91d71e121a940268681198e330c1af87070fa20b142258231119a23544d489051226249c23c917109e23a7c3998373057242623e8c35f1e0a3c2435291d31e1641d441091e31e0e1e343e88ba3181a266439e91ef9352259432d51e3809a47f46638cc308f211ec27885610e5e1ccc3de881305520c5c1a684011cde0de40c28e9e93431cbc399881321311f6635291710b2a24943ec89591341474e0c08cc7198611a418483d505720aa418b840106f247c2854c80d21521eda8e3c6810492477283cc68104921ab48ee4993932624625cac9a7132d263e35784cd13071a14373471390422ad2038c0710d5e092466384d1095e1ba42d28f090f0e1df48f142e592b2260a038ceff009a09248e98ef320f23bac17286ab0d5a1c1c038871303023c247828f03198e0f441e9846308d2117c7858833031e2084737834d1e0e205c4008c0e8e273c0c3558f050dde1ab4784865d0cca1aa41af882f123e24944d4895912f2259448988d30cb608c43c682c51e0e0d1c77d847b0ac2471c3db83b90ffe0c3c183875f05261c4a1a3c78d1e0e331c26b857f0dd2471c3db907b0f0e0d1c8424707809a1c068eb91e485cb092478190791dd61aa402691ef03020b941e883d3064a11a47858189031e3a7c737834d01ea3c1c0bd88010b1a16a424f8f09123e1e344d4898f0f490b968f7818123ae41e4775804d23e647e432f86850d063bec8fe8f091e0e1e3477586a91e0611e423d85010aca386c73782e50cb647ec4b242e59e06331c66186ef0e021c1c3818f050efa0b946058b95084e205a172c03705ca11a41ea8317068a0e6420080f50142005a8fcd0791dd601348fc91fd922647ee4d491f4a3f33c0c371877d1e0a1bbc83c8eeb23de47cc78486e709ae3bec8eb86a9009a11ec2b091f51352259432d878d238e3c1c1a691f7831e39ba8fac91f105d47ce1c091f183123a7a8f7d1d720f23bac02691e5a39a01da83cc04d0d6241e41228e9f06fe3c248b8891d134e221c02691d7031201da8e9ceff009a09241288eeb0d62090c8e282df058a3c1472386a1093a247449089a7133a221c44c80d90006065403b41559e0205548f291d2a3db012c874c6a721d101fe379873280fb01f4000807ea3d7133437051e986fe09128f3c02108f5479635784d1095e16947848681198e1b843ba878123c745047828f0b10422fc28e9cf0123c6474c77550638336418a8e9d1d31dfd478e780815523c31ac434091df84ce47763c186e2a3b71aa485f44f5a3221cba0aacf0102aa13d2861c5af1d3d1f5e86189128fa71f5c32b87d282ab1abc26884af0b4e169474f8f09009247644448891111e221c4d4890512b2269c48989a311a623dc45281551dd647563538367045d055635784d1095e169478485a71d3e05541af8365205a09ac779415589a2055477991c984d62d620aac6af09a212bc2d38e9f00921694784858d23ae06341d9815502a60c940778e6f16ea471c3ea869f1e0a14b40ea8e46a38f1e2c3c68f070d061ef227acf031e0213d477f4cc5a3ae42fa660c03f23a9164e354822e8b1f1ac483c44f5809a475c03c8891120a249c8e98eeb09ea3c248b88e9f0b1e1ac483c8ef3009a475c03c888f12b223dc0ca859296eb15842c0847b1df5164e1af83b504ce2d6456585c502be2dd40f78b0a8b1f474c8e38eea89eb474c77584f50d42471478244f5809a475c03c888f12b223dc448890523a63bac8e48e9f124e471c1bf8ef3031a0d7c1da88891352244c6628cc1093e164c2c7826716b22b2c26b85c30b8a3bec5b58b7508f217f427a85db12a626bc4ae845b0c91471e35891c6a3931ac48e451d3809a474c8ebc019004200748eb51d980fa01e40c280190042475e7378efb0b021a148eac4d70921434e0c6836121a601f28e9d1cd00f1474649291a90459473e03e91cd9122472e4828927105d47261c691c784ce09128e2c2e120e5470e1708242a3834604783805f1dd6017474f800b00260d840c591b9229a39bc46581a70b02269c09c88f1064a0eca8dfc1ab04f202628dec4550c8a422288fc44d223d46ee4ba86cea2f345e446a51b986c20cc4849914ca36f002c34791b58afe12428d9c58102690ade15b82a7080146c6817891ea31f08c48c788d4a35f002c00991ad8b060d3409c514983160d84129814f229208ba8d5c7e90fd61acc28551a992b2234a8d3c925232f465c36451a5924a2564469897504621b24162875f061d468e359882d21f24686333875ca33f19b4367519d8b46466e2cf85f8a3334654367519792b225d28cad0a312d9464e39891918cce1eda8c7c905124e12728c6c331022542c626790b0a3171a6412e87d507661e2c19287bca3131e3c8c3c68f0cd1461600380d6a2e745c48b98152a307174425185caa3031a3c2bf90b2a2ff01240a9800500f545f60c4807aa2f70d9c8a65179920a25dc36551778962132c36786711df545d600f801b1c3545ce8a38922a2e31a942ca849ea2df44c4026897500f645b64ac888ea2d7068402e8094a2d31ae41cbc061095d0e561ca83ed072d459e0179108a2cb013c0ea8150a2c71a0c3735161809e)) (q (ReplayFast.packedGroup 6 0x1abc66384d104f61ba437387870efa19847858f0506f63c241b38821178241d45f8437b8b4a1fac3f2864106f620da380c06b00c201b46d880451dd63bcc74f81fb0d4e1a8c7848f050efa1c02389c6af10651c063578cc709a2169437086610d061a043f287eb1e0e3c0c227882d071e3c2c1f28801102e2fba0fdc25121a5073e0388f0103f6073c376c1ab22890bae17290b31df5073e780807103f636c41758eeb1dfe1c048e7827b230a018c022800b002600446638cc323ae47340c78e6f235e3c1c0e783d107a60cf41a2845f08d21004376804500f224647848f0b198e0b6c3898f04923329dc1138a58914b198c37146ed8b5205e43f4864503c1073e6d891d70d52331c661835f06f20e041b98f090f1a463c1dc8463027204cc200857d05ca22940e78919056e25644b488d30cb608c437682c50521463e13d86a9231e391c16282cb1e0a1df418751cf9b623a7c0c491859b62475c1758eff1dd601148f247d18f1e1f92380ceff05d63bac6d8804503021c021dbc6850d061f4477d42eb9b6207ec0228069076e0baa5bad21902a90bae0348e9f031207ec8eb80691d3e09ac3588eff008a331c661807711222414493917102aa3c24782837f07a20f4c1208417088a0bac200833d063639bc3f5858d15990ede74f8db1076e3bfa566c01d159a01da1dbc18104d61ac48eb807711222b34482858d0b2a249c784815506fe3c143f587e9048219843a786e283f707ec1db84dd15ff09f404c43b781062a420fdceff1b622bfc0fd4235864a0eda0fdcef3008a07ec0348eeb23ae065412891f883f7475c77980451d3e08d40fd8eea846b063491541fb9de63a7c0c691d7008a002c00980651c8e075403b88891122222c11a89a9120a26744898927117a22948b88155026a3c2478281bf03f207ec22c845b0c8e3c2c3be90ea914b0b945ba42358d6201144448891110e26a448289a7122621d449388a522e23c2411a84d71df62b342c6922d0ac211ec328849c959b22444828927093508d673780ef00ca391c3588045242a00248b1878f046e08d43f58acd0b1a034c0a84aff9dfe011457f80691dd63bcc6d882510302473a8b9c59506ca45ca57fceff008a3bcc6d88e9f24523bac0328e470d622bfc0c091d700ee221c4d38897114a075491980651c8e01141af9185029d48ce12082c501b548b6737922d1e0e48c633d922f8aca11ea916c6830f1e1ef43db87eb062e108c1a9522b84a201ec8689226a453094435490d295ff092474f81811b623bcc02291d700f6223c4ac88d315fe489e1b08592a44b069c911c0310121472e02c91cb0b251c1e874878d0faa1c1c46a4ad783162b5a910c031011d487e02c90e92397472c46a52159cde3bcc783835906622b4a038cf0100e248546d8521d8062486e0c88e6e8fb3164c874835f0fb23c2290cc0d922ae248290bc61d0395485626e8a90a417482c124921389ba024a8fac913135201648fa5211827e330c72381db241f075450c520d83b60754562520b84fa28ba8ffc9a71149477e357866b04ce477c4c791fea4131944903c361045d481628a8492a13300ec84c42e58b02160c1728efaa4070d141ea52018b061ef28ffcf030cee3bea8fec345067a10028fdc04d23f3473403d51f389ce14da861c36306c2430c78451f18dde1c527efc6ef1fbd0dd61ba837b056d47ae3cb8400a3c716343f450ffa1fe44328eec6af09a2454a8ecc2df20e5471e1b98400a3530d9c8b88593215346a449250998a2a123a56dc5130a1e17e2419c68523d51f662d4817a8fa3159478345858d5a13442c246539e0a0556350849c80e33c040388155049219ac32986af131e1b8c77d87830cee3c0a329c7d102aa194c77582491dfe42648e386650cc61aac782824904a23bcc84c87830dd23c24025866b0caa331c26b8efb0cf63c1c8548f0b104247643ec83671d3e068c1e883d3069a117c7378833031e27923eccf051e123c2c4108cc70fb23a7c0d183d107a60d3422f8e6f1066063c56d51d98caa19441af87d91d3e0dcc1bc91d9231d474e16c91d2a3b3331c66182c50596391c8e984010572118c18451d3855242b60528290a15311a485450998cd6331c78186750cee3c1c77d905f0cca41e20cdc19b07a141e626b857f0dd21ef483d87b70f0e108c842505f89ae1b9a3e8c155049219ac35690790dce3c0c33b84d71df5194e0aa82490cd61ac437384d71df619dc8e38f0285cb19ec78341558cd61944329815505ca1f42662c79308010e161c2838b08010b9635784d1095e1b842d285a70ebe1dd43c08f091d3e3c14785804923b2208444782e50e811f4677f8651198905563358f030cea19dc7838efb02aa1abc26687d1095d2bfe1338eea8fa31634266898f0afe33042d385a5092241ec7378e9f1e1200ec273804923b20614077851d110e187c30989a70f76174445283c902a60d9477941559e0619dc77d86751e0e19ac6618eff02aa199426b857f1982124483d87b70f7a39bc01d861f0846386c0e881c115fd055678186771df619d4783866b0ca201348eb84d7215a15fc03c849120f6224401d8905124e127c2c685c70c2614742f487870c9d01c6780807102a91a9626686e480e301c434082490d4a1abc8ee4707920a268a352c07120f23bfc8e386650cc61ac43558eeb0492) (q (ReplayFast.packedGroup 6 0x171422d90eb1e15474e78191758dee474a496ceff23d236c40269205124a25644ba892d22ea01e2902cdb1009a4792496c071125a44c478386711df615fc01d9204a3d347a477f523584c60df41e952339e0e48b63379112a4570b8488251f7a0c647da8e8c15505964742914c2e10a69486641687e4a20b01a41c691048ca70b84329520580e21a6c898919f0cd6481478151e99b6201344488905124e479603891df8d361272837c977134641ba8eec891115a45fa8e7c03f002d463e0718016a29701ac25751078c2612bc00984e7218718d47ff50bd8b0206a42e6509380e201b48db8eeb23723c1a780c04b00923bac74f8bbb86fa40b24cdc0a30bf124b6337913091af1aec8f448978dea17e2383ce6f003a1a7e0c7807a899342f444b437ba04244c212fc69922ed08c644891070d99025e3ad907c80e308c4038870706f6025c1cd8495099224b44b088d704bd08c6780809706f636c4030823123ba3a7a118c69f00aa3c0403884b1012e1abc383837b1b6209fc37386811e06198433591631e0e1ba40308bbb0b0a08c21dbc1a5239d0dee34f87071e02025c35780710962331c4cd824922c61ba43738f070ebe19ac33086810efa1e1c7818f051e161a8c377837b1e121e3441083b693373c0404b899b13323a7a4cdc99b0d3e0d9c784899b06be1c1c78080970d5e01c425885a50fd6198413d86e693371a7c0258f01012e1abc03884b11336458c37486e71e0e19ac33086811e062eee34f87071e02025c3578cc70efa1e1c782837b0d461bbc784822f0f1a235432d890512d5266e383827b1e01266603591dc930b15c42fc497f8a5617e23a2c06b0b5e12ba34fceeb0e0e3c0404b86af00e212c413591631e0e01b4122837f1e121e341af8243058a12bc2c686e90dce1d7c3a886811e0a3c0c34f86ef0e8625fc4ce899b0fa91d0602a914a868f09f41a3470793323bac78080970e0e01848ee8e9f00aa161478486a71de61abc03884b1095e430c2c687411e0e1e343ea899f130223448748249131e2eea3a0cf01012e1c1c3578071096209f48b1470793323bac7798db104a2012c04b8f010e0e01ac0338e9f0e821a1477d80210e8a3c2435390d48e8b3c043408f030d063c1c3308ef31d3e266477583611c8e094402580970d5e331c66185a50fd61f9440f8641089e0e3c0f183e50e8a3c144168f0b102e20040ea8b2e8e8b1a8c16586ef045e463c3a247419de636c404b870700d63a7c4cc8eeb06c2019c723825100963c04357807109621b843af877d0f063c1478186a305961bbc8d7822e8e0f26647758ef31b623c0404b86af00e212c4257858d21861d04783909304a2012c35387068e83025c03884b11e021abc2578ef313323bac8618db104a2012c34186e10ebe1df43c387831e0a3c2c78186a30dde08bc46a8905130a1d0441090938b0a3c225ddcefb1e0201c425880970d5e1b9c3418f07095e3bcc8ee91d71d3e39bc1ac8331030e159456a85b7176d2666780809700da3bcc3578071096212bc2c6858523ba3c2474f836523be099c8e286e922c63c143c18f071e061e3434f86ef0faa47bc4cc43478efa1b9204bcf01068e36c4376809684630d9c7844097812e0d1c6d8805f1dd6017474f8ef306c23bfc04b83471b62017c77586a900b6391c022807109623c0413e86e90ebe1df43c18f051e060b2c37791af04610d1e04b80451dfe01c42588f01096e3bec8db88a31e0e39bc5dd86b10d5a3bac7849079068e3bca83cc193066224625ddceff00e212dc77d8f010d0a12c43708347177525e64d489789777025c0058f011dfe01c425b8efb0d0a12c4248848f0c32228c73791b71e0e331c779835906621e0c3c38f03102a3c2c4008bba8a73139c2fc45358a6a17a429c49678cf615943d4491984a223e61b1909321d1025e77f809700e212c41a38efb096e46fc6d8478b81b219d64d38896868f3c0403884b104f61ba43be8f050f063c0c37786a10f0e3c2c3af8cc70d0a1b9c33286ad20f23c247838821068e19d41dbc65b12ce1d044ce897e812f3bfc47c8ef300e212c47808cc70f1636c413e86e90f0e1df43c18f0b1e06025c35686e722c63c1c40091d71cde0d641db8331176e24645dd51d7834e473e0188094812f473c0d08096a39f3c2c7828f0910423bcc7758363198e3a7c1ca8595179e2f1431e88308f173bfc0388f01096e3bec451878aa39b15fc2e651af8e86463e46a89051309228e34288a28f173bfc47c8eeb1e023bcc12891d700b239bc0c9878b0d5a3c248c6d18521d12596783835906622b523c5ceff11f23bac8c68e9f1e0201c425b8efb0d0a3bcc12891d700b212c4370877d0f063c1478186ef00ea1aa402c8889111e26a44ac896511a643a42c98f0906be16a43f5878b0f1e196c33a8f06a31b3c04779825123ae0164913818d230b232c4d3888700e94516874878d132b23543d489051329434e785864d0ba11f6602c87d8a0eb215c660c6370c9d2fc60ea80da800f001c0a748f99e021ac477980710962099c37391630d0a3c1c77d84b71b6248947378359066229a2451c581198120ce4dd88f907c11c0645489811119073e1b2857f039e3c1c451878d120a268c3ea41cf8ac216042bf8e6f1e0e03bc8c640719e0201c40e7870100d63a7c03688331dd5246630d88149067) (ReplayFast.packedGroup 6 0x22a42778981002e226c01d80d9013a386a172cdb100e2073c12e8ef304920954775800517763a7c03686bd04860b7c723902d06be03bc00e81d5029e1c0403b40db858a0362002c5c91cde01c477f869b1b6212f4172858d093e24844ce8899039e0954775825d1de609240d480051d3e0df4034903f047e074c16282df01b6391a002cdb1031201c477f869b1b6212f4172858d093e248c4c088a9123a269c44381cf04aa3bac19e80651c8e01dc0029164867b01c477f869b1b6212f4172858d093e248c4c088a91242267444c81cf04aa3bac124833d000600140a9835f047e0b1416f80d91c8d17266d8801d031e0cf677f80710d3636c425e82e50b1a097c24f42e580e236c477f84bd039e0954775825d1de60924172837d00d2418c11f8e6f0ca6007448e8921134e26744438899067a060403b433d80e236c40e782551dd60924034825d1de60df411f82df1c8e0b140bc81d301b50b966d88e9f031201c474f89971cde36c40e7825d1de60b940d480131dfe09547758249198e330c2e4858120ce0cf41a2904d220e3c242ca8ae2a20f0dfc56fc6bb048117266d88071039e09747798e9f132e39bc0d48eff097a1b0477d84df00422b7c2e485951e110b9674f8db103120b92849c64320df139c2984acd848a090c1b8904c85cb36c403881cf04ba3bcc4cb8e6f03523bfc25e824904aa3bac46b8f0922e2248c4c088a90b2a1b046618adf09be160401f82e5048608fc32e835f0926054c0768017026a1ce6310873885cb01c46d881cf04aa0b9477549979b623bfc00e8185132e1724784499780e236c40c284bd0b2a2b322e4c0711b6212f40e782551dd60974779824906fe1aec120865304bf24744d3888700ed073e6d8807104be12c425e8eff039e011402580491dd63a7c2bcc6bd22a5073e6d8807104be130c77d84bd1dfe12c46638cc3039e15e40d48581007e4204248866b0cc21974345868f1e063c1c2e4858d0b4a169c7848e9f0d3241bc3c687d5133e26044688973229a1b2c775876104c601b48e18f048b93441c2e44579839e36c4038825f09863bec25e8eff0962330c73785790346169c035892d095e3bac34a865d0d6a3c144cb88d5120a25dc8e68f070cde1b2c3b08f032132386c2e692172199265e03584af0d6a3c1432e8695198e08bc116835f059605ec0bc8e47001e190c0ec8525091e124430c900a8af336c4737801d039e01c412f84bd1dfe3a7c07781850af216342d28f0920de054c4548981111a01d22bcc0711b62097c25e8eff09863bec25885791e12424c0368996a12701c46d8825f097a3bfc25884c31df615e478484af0d7a265e775918522f515e68c280710d7212bc0368eeb0d3a019c723800b198e330c117822d06be0b2c3f487eb1e0a190433087950a4615e424841cf9b6201c412f84c31df612f477f84b1039e160401f84910cba265c74f8ac78b4e452a4cbcdb100e2097c2618efb039e1604258803f09221a3c7839081097a3bfc7798cc719860634563858d0b4216942cd8f090d320d943c687d5132e268c4d3890511e222b427383b302a617e419280ed0c4204ea563cdb11de60634038825f09863bec0e78581096200fc248865d097a3bfc257806700da391c775869d159e232c4d3888703aa01d40029148839f097c2588db100e212f477f8ef31cde00740c981cf0b4e01ac25786b90d7a3c248c68eea839f3bcc6d88e6f0326007412f807109863bec25e8eff1d3e03bc563858d0b4a3c2434c8365039e054c45688ab120a25644d188f70faa1e34783868f23152b1e12f84b100e236c425e8eff1de639bc0c984c31df63a7c84986c1095e1ae435e8f09072a0a041b281ad158d250e4d78942a1d720343dc492d84c62eea447c959111e01f2383d0970bf2161e07e855e8aeb46843f2438b8b0e15d2172c2df2451097e6d88071125a097c2c685a50b4e3c2474f838b1de641bc1728905112222b4383506f86be0d9c775826320591c1e0c4917e87170d940c682e5120a4772172c69920dd097e4968db10716097c0258f0104c63baa12fc38b125a36c403892051d3e097c8758f090d320b943835177859608b2172c06b034601c4831835f06fa3bac11788d5120a25dc367917705ca1732875c25f125a481474f806b071636c41c091f721d5097e49692051d3e01ac1c581a300e22244447825f120a2564775897711a61a74117835f02f6003c36791770cd619bc3388f07236a3bea902cdb1240a06248755205925a01c4448888f120a25644bb88d304be3bac34e917b229a3c241af86b911923c1c882c66f0d9d097e448890512ee0e2c496807100da1af413184af205a0dfc12f438b9de60e2c6d8819521d701f46d8438b925a36c4038889107162414022804b0092011c4bb8eeb1d3e391c35e82df095e441412f438b925a01c4448888f120a25644bb88d3071601ac8758f090d3243a48bb8eeb23d31af425750eb80e21ae43a291770d2e1a74782922b1dd50e2e447895911a622444828977125a01c474f8acf1dd601b435e838b095e097e12f8f08959f1a74903438b925a1ae474f8db1031a223c4ac88f7112224144bb8889135201c4661806d095e132c8bb8efb0ca21a5c01086d31e0a0b842968529206a391c1af838b076a078c3af887521d62b3c5628ae30292034c00450eb88b2)))) (q (q (ReplayFast.packedGroup 6 0x54c45388ad115626a4482895910ea268c47b87d50f1a3c1c8c08efb0056002404d81df002e00bc0438e1b0486027416f8e4683bf04041f6831d03be40b45e48b1d049207bc1da500384ca400602f809284d3001443982690356400448e81cea00300140d5887304d23a7c02b8eff123b134c04c48739d3e3bac48e8872932f1d84364491d80aa00140e784d3237d21ce74f8eeb1de60d8402a81cf000a1f641ca8a76800f001c06e42dd9d3e0b7400281ab039e1f6478484d3159e01c4439891304920262489c6990ca645ea439c0050356073c2698eeb04d2026216ec071000a073c3ec8f090d32134c5678e9f00c23bcc40983651dd61af4257858d0b4209948eb902d048639bc17082dd05be061c07785370726391c0a984ef063a229c00b89a9003200bc43a91611c351f6626985a522d11dae1f683e3223d0d162ee85e10a650bae34d82eb20ca44c20e7c005039e12c48df87d883c31a2c84c41cf868a39bc00290011d3e1f6413c8abb1df600ac02e8acf039e06040388eff0d36330c047802f1c36070448e86c903c2163424f891f1352244c23d810b13fe29a421081c883c31d7c002827900ba023c017800f00e2331c661817b02ee0de41b981e110e611a42318f0b08021dac8e9487390e60f520f0ce6f1c36070466181e10bba072c4ff491d805606044b7896d1352269c489891d08f6127c2b0858d0b96265c4ff5001868a39bc0c181ce90e70c3c8008310868b001401881cf03021f641a2903f1d3d0d16002887300b63bfc3ec8279159e073c0c080710d360d144d3896d0d921d7c908845f07a6112c187434580e20d1477f49018896400a439c7d9000a09e401881cf0302023a3ecc1cf1de61f64258921b000a3bcc0c090c722391f664398ef3039e3bfc3ec921a90e7073c0388eff000a3bac02f8873096212d477d8005030200d404848b5916a0f844b0890090e73bac439915288cb11949015153800a39bc018805f039e0604860511d83163a7a864c325027121ce77581cf00e23bfc34d911d10e624944ac89751dd606040388acf0d9243247858469246a060c74f50c9800a01c43b28f0505c24322439c00511ae3c24134805f039e06040388eff0d36127c8b8858d1d3e0df4439511d839e06447794acf800a01c433786711e0e460477d48d780be09a446b48a9920a23522cec253159d0bae465891d045e127c1af858d02f5073e00281cf1dfe069c17584b10b3a026413c80048b3b00140e78031034e3bfc17584b100e212d477d85810ba2447477585cd0c6616348408613218e3a7c6638cc31de6094c1b08acf15b223441ca89810b3a22a48e085f902a613ac0768016a23b0014889c05f220f099404a50c7806239824b2c4eb0a390bae1758005034e00c4038869b218e3bac3ec8ef312ca09e4047805b220e0f4c1af91a523c9441e7238e9f1986117c9064965800a069c018805d12ca023a863c00500be069c01890c184ca023a3ecc2eb000a069c038869b04a61b3c4b689a711962b3c74f805d01ea1f62175c00500e219ac33882eaa08703ac183910d061e0294820c785058540fe02e8f0184f2023a6d8c4e70a392b8e3599218957f430436641cf800a073c0d589e0957700d426c916a93431bcc7e849978c2e072a4b2c24900e21a6c9198005049201c434d91811df6248e338911290e700140bd800f011d20e634d8872868b1a6c86341cf9de639bc0388eff000a073c25884b51df64604783834503423a7c41c8eeb1137094c8dc4839800a00d402f80930b47099400243459cde3bcc00280711dfe12d477d918112c9073e77980711dfe1a6c00281cf1d3e06841a28efb0ce2168c77582532225204e12990e90ca7430436745a39cde00140e78e9f03420d1477d802b00e219c402e8eff0d36331c661889b1072391c3298997123e24942d189a912b2244c449897508f211ec36484f10aca1d7c78388130ebe001402e8071198e330c122823f0cba198c35b82dd1e0a07843b0904113423c0a41cc00500ba248c73780711dfe1a6c6638cc305be023c121823f001a00bc35b838901d6386c78291030c8607040e5849d10722aec4928abf0e7e465a4cbc02b00e219c4002805d0d36331c6618653123e24944d489591226224c4ba847908f61b2427885650ebe3c1c4cb881387120e0c5718e1b0382027428080b31e060a4c34489a10e6a1bdc409840095c70adc0be49978ebe001402e8071198e330c122823f02f6197433186b705ba03ec78289a10ec23c0a491c38d2085194e329815504861adc782489b80e21726338869b0492444a1a2c0052302136490a41cf9de639bc77f800501de45cc78481cf1dd6017c1a285c8839f01c412981ce8b933bfc35d824504860d7c16f86531c8e248c0ea89811152053a1a2ce6f1de63bfc0028249039e0994775433da23a076a172d1950d99073e0388005159e46e446a8f07120a46044bb8efb0ce244c2002c0711b62073c124825d1de600140268f011dfd00166d88071039e0974779824904aa3bac0028bbb1d3e06240388db1039e09547758249000a01b435e825d1de6330c6638acd08c60b941a281a907a90b960388db1039e09547758249000a01b435e824305be391c17082c504ba3bcc816837106be2eec74f8cc31cde03bc17284b1098612bc77d858d0b42166c0a985370202) (ReplayFast.packedGroup 6 0x47964b786c8a3bb17b42fb8532a3b3162424951d38cc61cba8e8c6f9238702841484bf1809e2fc28e0c4f311fd46e62238cc2a36b1aac34087750dc546c627c909aa0f341e42a451ad905e24dc2a351a98efa42aa8d2c6810dc546662a08aaca32f113c200519588d21dfc187519388d20c42289c5130925463630a8814a31719b43b686c8a30b0dcc0bd517380aa16728b7c02f011d244e3388912a18f1a6c863414981ae052443b5169893a1d9c1725165857603328b0c96d22bb428c417515b80a6248e34d8922a2ab19147f251538ce21b3a8a4c66d0eda1b328a0c6130a2d44fe8d88f07804e3c1a890c5810921002600480d8a23f00d488ec685091d44462f4864ea20f1ab437350eb86c2094c8e550d588363f52869c44703b5431e24e91950da542a622681daa1330d848e550958a6e139c846c0a30191422e18c8100a10f1dec370500184da40023e8c6ad0fa142160ea80d70013455c004508384ca017c775507992762452369c6d30ca21b42832c63903b9412e2c48feea07f1e1c374503580c22f2280ac64503c513ae27580aaa01f190c0ee500589f611e27fbd0211fa53fd67e986710056412a7f9c6350b9d3f6e2778536927b24f44ba4fd38ce21b32785c6b5095d3c2685485929e0f13ec84d4f058d16123a781c0f5198d3c063cd86689dff18e47f24efb8c2e072a779c77b0dd13bae1708e9f8d6e090a737c6112285391e31a91389c37190c22a8fe4998f05dc0bd844d1987190c7f24bc98d5e12ba069c0d310ed2b3e07a9120959b012486a4abd84c62b324ddc69d229126be031915c93531a748ad49a7897a45ba4d2c1b71fed204e34e88128aeb1acc2ba499f8d42474248cc04b123126763fe8fd29317104c80242dd80ca0b724c0c02f1e0125ae02d8f0092d306a48d643478d560d1a4b0c04b20f1257e02a920892b301648d4495780b2489a4aac459227d206e3f9908a8a17206c28549538c424052405c7f3101507160d881c4921f0e747fa41d78366075a412c7f5104920ae3fa882a904f1fd441348078fe6201a404c7f3101120a63fa882891df243c47748b7921e22da47ec96111f924d64b0895e920b258449a4891920a224243dc95910f524964ac89249267262c49948e7934a239a47dc9af11f521e64d7887881e726bc079492f935e24ba47fc9bb11fd23a64dd88e892a326044cf493b933a24ea45ec99d1179224e4d488928aa3269c2a84871934e21c232dc96b0cb524fe4b4865a8bb725542ed48ff92a2176a47ec9570bb523ee4a985da8aa324fc2a843e191fa0f8244ec8ff07c121e647d83e081e72274079400990f20022438c871001121ee43d800892ef2034344919291e306dc90b415580a6055246ac06b22a9164e02c8592919f19e488848cb8ff24502417c059105d22b63fb90849157096484a48a78ff2421a174c06505d122660db8fda820306ec080479b8ff61e6a418c7f9106120d63fc8834906f1fe441b41c9836e07220e5c1b7039507460db81d08df71ff437d48198fee206240bc7f7102d20563fb881483bb06e40ee41e38372078a0edc1b903b520763fb881c90eb10547f940978c82025a3a2c6b90e89163e034858e8ca701948ec45a3889e4232067c7f9019d12660369034839f187c80741538596037611688cf133a226406c407187ea0fbc1c840058932037477f81cf00b23bac002815300ba01c4124865300a6391c047800d05be168a439c1c113fd168e11f817101d5126606e8eff039e0164775800502a6017403882490ca6014c7238cc3011e003c018802f02f639bc70d837d1de606440e081df0d6e440c0e58abc80e3194c002815300ba168c047807110e612c406e8eff10ea163400280351df619c424c48758b46194c06e8eff039e0164775800502a60174047800f006205ec737837d1de606444e545a381ba3bfc0e780590b463baa24cc69b23321262439c15301ba3bfc0e780591dd6194c00287d384ca420a329c0050342054a2bcc157002d0b76132809281bb001426980dd1de646fc00240dd81ba0604002815300ba487404840dd82a60b74002805d0af2054c2d380dc845709e404a40dd85ba001406e91bf1de50376002815303420b7402e84af0d6a3c1432e866522d23c240388eeb0d3a330c1cd825306c60374723915d0ca608ac1629225012239bc006802f01d6386c22681c107220f940e48abc8ca72b3c002815300ba01c446a88cb120a269c4bb88f10d960ecc3b28761064a3c2c78192251cde0cc48758f0681bb01c4129800502a6017402882cb21d2233c4ce88990122003c01781771c36074c04e80dc85bb134c00242698d3a194c11741539d3e09a4779818b000a21cc74f815300ae013c77f8e470d7a077e02f826505be090a0a9c00510e6017c16e84b103be22ac002887300be0b742588153067b09948eb415380e209a47798005039e1f647848e9f06ca1a6443986bd00be0b7425884af0b36077c31d858d198639bc077802b02a6229c45689a9120a21d44d187d50fa61e340048f0701362f2472391611c3600bc00b833d0202075418e8ac2979300143ec8f091986331c292852d0bf23c142bd882121a523de2f0853691573bec01a910683bf073c43986bd000a017c13482dd096212bc31d858d1de63a7c66180710fb2166c0d385bb1e1239bc34c836501de)) (q (ReplayFast.packedGroup 6 0x421c788824d1e62096c7e186531cba011c12b8f630b1e3b7400f82491f92001c3428f89031248cc1628fb509822fc42648076800f008c70486531cba011c2c78edd0d623f240c481d524660b14913824506be001c443807709621b9a919c58f1dba008c70481890ca641cc0368fa31cba008c70480471f6a12ec90a52298046062470452279f92194c72e806d1f46008c704858f1dba0b147da84bb02aa24848ab8bf0a10f09240118e0924523d8c9138f3104aa421a914c2490046382412e90879f860acc84352278492359c6b182bd857a0acc10f913d0cba197c19d8abd209a0044120829106ee100290ac25f02a90af61a182bca4170684730520789f62d3a172c2e50939456e23c90210d9943ae015832d040d439602a9206a18343944b7419f82b6040204ac05d033e0252843c687043d42164ba86d2809f154c8854007809e19d48ff8006a0af13ec7da42bd857a086a63bc6ab210d24063588687048a090c1108901043d2286349822081371a4c10f40238046228404d92151e61008e04d8f3104ca017c0118e3f010b00bc26980928047228472e809b1e62021474d8023013a017c26991e90b4e3b7402780ef21092b5e159821e88b701740cf808e820b38fc74d81c918ed026e22d88a11cba01440428e9b15ae136426984dd1f123e8c7da8fc3005619c4417891f205e413c84d8f0708f613c471f802f20ae032c04d8877218204140be824904e2081c78850c1835606847b190eb1db9415e14982b31e22093c83b4ad788b608944508e5d237e3d8c56b809903423b741ca81d506c22c668078b1895af46fc7b1845b010a3a6c124827d04e23f0c788869d115619cc82b445b88b63ed22e4c63b23e5116e2588225010a3a6c4508e5d0b922b5c7e1903f1f9e1bb404c8f6303423b741ca845b03aa0d8453690d314192b5e25884b9097e3e8c7c48061006a460455d80951f963b740c081ab11363d8a2e4c4b104fa09e47e18f63097212fc7d18f8900c248a2042c0851f4601842699224810b069c01885c91e6202149128099237e017413e8f63072a3b747e18ad709723ed256bc36115ad172602f90c0810b13647c484dd1f863ed44508e5d00a61a6c258849d123e40bc7838e3f124e22a401885c9010a017476e859d1ec6456c1278f1105660d2410d45c989b23e2426e8fc31142397402984b1034e00c42e4808ea1cb413c10348a180b62284124920b1142092402d90e51ec6489c0d5808ea44f489c7989233114200cc788824f09ba3f0a913d0e51ec62284124805b05be08fc1be83770356023c00680eb227f190c84450e5a46612c4450824900b6359c6b192351e2200cc91e8fc321ca489c1298e3f1e62077c16f865d0d7a08fc10f82211f460c5c15882a508020e2476e8057093a44fc7da523d89ba48ca91ac25904963f0c3298f30a467016c4508249012600cc7888099246a3f0c3298f31049648ca91ac259246706ac7b148a1914209f47e192351f1248cc25f8fb4a4771d0476e5233a46a3e2491988a0a46b228413e8fc3244e0994798923b0962133c7d19161246948ee45082791ec609f47e1805b04ca3cc4914c0352479228602d88a124173e2401a84d9012522869058019006600c40178f111d3638fc33f88a10962134c26e8fa31f863ed434d9228914302648df818103423d8c76e832d038203bc4508206a46f227c462520b80b6024c258920aa43b00d426d8092a417016c90e920b1f85487690e92278d2a1a740ef8f30a43b439471f8fb5243a489a919c27d04ca3f0c79890e50d3a38fc91a896f205e3c1c7da521d9e0e40bc4b79234a1cb00bc7da90e5243a48cc132827904e23cc4788869d24763e2425f9236a4773d8c02d923b096248f604881810342069c8c08edd1d36226c7e5523b8ce61a747b1805b0d9a25bc4b68973209e457447a88ab1f463a6c267904b01223f2c0c08199065e0ecc1b08edca46700bc02d8093246613647c45233a4763c4402d802f012612c490e8fb521ca48cc91b8f310d2a077a91dc05b005e024c258921d1f6a027c15980cb043e197423f81df1f1248cc798521d813e00bc02d8249243a023c78882b3227a032c0639239824210843108fd4a43b016c0178249011e358c12c824f1ec63cc40cf82df243948de01686730d9a25bc817904f08f20814278829322cd43963b387711f923f3c17390831e624394124825321ff46547b150e580b61d9c7e482e721063cc42968fa3097220bc49289750d3a44343b88fcf0ebe027c0178d63246a023c87284610af243fa91ac2711e2219cc36752338d3a48a49138093011e48d49198fd2a46b25b48ae84d31f4548ce3af87670ee23f247e782e721ca4434297846124570684844522788da489a914c033006200bc7888e9b1c7e3c1c7fb891b0ece1dc443f8fc91f9e22ac1738f6304f24652913ce3f2433146c27d8a28a19300b423d82070ac243220d2c1a5011d3a7e1be8499243240b2290c69d04aa08b228dc51b0bc214821bdc67106f63c1a177c2ef1d3d487611f910d089a43fa90dc01702ce03aa90cc23301d205e27fbcff71e0d26162ae8797020115f62be8984829f03bc0c3814ea42f15841928136a0e31aec8385215a10614d2908c401055f0abc906c6f72385419e07a9066a4130c5c1a952058d76090a901c5e70bde14da8fbc101002d) (q (ReplayFast.packedGroup 6 0x3f0c0118e0901b2044e2628fb481fb044c10340d98046382434f8fa301b201240258edd1e6224b47b180231c1203640238e5d013e012c79880491dba01140a98fc301fa3c44339869f1f463f2434b800705be126490d803b006e3ed47c48e9b0ece3f4c82a90ea81b3227c0a98fc301fa3c4433980d91f921a5c00380231c123a7c03d489f82a63f0c07e8f110ce63f2434b8007157a227c74fd16d23752af60c0869f1f46008c70480490096011c76e8f311cba06547b185a71d3d227e06c8007004601e470440fd81b2001c0118e0901fa39740238abc8223008c0c78e0881fb00e434f8fa300ce027c00b80ed1f9e3a6c06c8007004638246b38d630a4a0acc8849129037e188428b897f225a03f41928edd0092061403d8111113e22327e7c0231c1200e434f8fa31f9e3974033809f002e03d476e804901b2001c03c888b127603e434f8fa302a63f0c7e48d671ac625fc7da81c70ece152427890f49f9f008c704804701b2001c55ec07900463824023803902a63f0c7e4888722da3fac4ba92531e62144e165852081b31a7c7d181531f863f240118e091ace358c00080190006007c010801d1e223e2474d86930a2639741598abd04c23cc416580d922b21482289c693013e019c82e80f90a4a14ac4bf838b0a251a7e0118e09009a3f240a98fc30d2e001c9278019007600e401b8f891e223a6c338869f05c91d960c2807a8d3f001c0118e09009a1d948b6869e8ecb054c7e18fc90eca3f3c3af8671000e008c70488d3118e43ac83b8f63052611a4188830d04c60b142908f30a4a73f240a98fc30d2e001c1598261043e19ac36752518b024202927cfb5004638240268fc902a63f0c34b80070ece45a4927849d0cd619c4337801d12423e247e58e9b127616242a484f10925493e0118e09009a3f240a98fc30d2e001c8b4849d0cd619cc4938f1111220acc03d821f249709bc8268f62a2d31a5c8b44933807e412a2edc5091266176a4bfc52512fd48ee49d888aa46f09dc343922f869208825bac32f2495289e34186e082a7001c7e4923716ea38fc513827b04ce3d8c79886a3245e48ec72e809d02a548ee25880231c12421c7d18067179216347da84c11f12228c4cc923b1d35493633f8478a49719f410352198cfe4012513cfb5144e3e245ba8e3f000e4862513c13316ea38fc0038fc90046382451384cd1f464926350801b217d13a627486faa48f1abc3725243862e0e4a91ec4b10dd123ce47983b2a46f008c704804b008e3cc43298e5c822748dc089523381ea42225bac0071f92008c7048fb516ea09cc13d82671e223d8c798801f0d4648bc25884c109763e247d1803b0d0a228c24889991d36158476e819301de0cb48728113113e2342917cfc916ea099c79886a30046382402582731e22007c13d8f63000e413403d88871fd6439476e915d20e726647d1504d804606547044bf18d0a417a5ddc36116892dd60038a2e957b008c7048019003e087c78844c9a2da01e21bec06d15790de63428f8882ab1a8c02582cb00f2434411640079f92008c7048249000e00641bc8fc317e2055471f803b007200dc7c48f111d36093412b867f1e623d8c35886530b1e397476e8047245201dc26488891f4640bc23d85651f9613448b1415586f23f0c00c800b0492008c70481551e6209347888041007a1a1c7c48e9b06fa3e8c0c7825e86fb1e2c0118e0900960df403b478b804638240c289991db90df6357888b12763ed427d85490ebe1b8a0aac0231c12194c8398e5d058a011c04e8b751f46055403b878b110d05560118e09133205521bcc019001609240118e0904aa097412d8f311ec63c44020803d00723e2474d8e3f09860de47d1804d17763b741be823f058a0b7c72e809d16e92eee0118e09030a097a1bcc67100463824261825b1e2209747b182551e6209246b38d63247a2eec35e8e5d1dba2af4023818505620d0c03b821d11121a4481780b3a45e3f2a003c2491f92008c7048d671ac6001c71f80b306f23c445f88fc304aa097425e8f311ec6491c7d14bf1849204ca480cbf11f450de60118e090492096c7e18133a10e3e8c0118e09131e036e7c484c11f6902ce0118e0901b602cc7e181331e22093412b8f311ec6163c0aac1891db904ce12480231c12359c6b186870442087c20f81331dba0de479882511ec60a940aa437980d224020aac1331dba06046b38d630676100422f837907a504ce0118e09031a06147b183491d3502ce0118e0901b6060400d82491ace358c12a825d04b63cc47b18f11209a004c036806900ca3e8c76e8e5d030a02740aa8e9b123e0d24449821b02660a4c0df80b2a09b415c55e865d0442087c19d82a5209a10041bb823e81b7008c704801b0492359c6b192331f46490c72e804700ee222444388930cea036c7e1825504ba096c7988f631e22491e03686bd157a415e15883430435036e0118e09013a011c82b8f11049a3cc403680db20e5415e0118e0900360924343821f052602dc278924520ae3e22922c4cd091d490e0118e09049248f47e186531e620934788868724831abc91fc4d10dcd48f603382490046382412a8f3105be48d635e8242a467008c12f8e08a44f088410f8343242b0a94200425f8d42013400d825f0939421e0118e0917e312ec7da44c9808e4852003c0231c12) (ReplayFast.packedGroup 6 0x413c7f59077040e1484117831508160b1c16480d79066236414f400382a63cc4059803f029e228c7e1869d0b02008c7048e5d008e1a4c1bc86f9092213c47d184b11f6a20bc4908927217e46b48ab88910006035c0f6807c829f02cc0a98f3100463824126825104aa3c447b192371f8502d60a78fc3016600fc11a904b1f9619bc0a98f310046382412a8e5d013a006c02385810922123434984f11e2202d44448112816b008c704801b1126413c05a8b75040e06fc7b18325035204da11ac1531e62008c704814f1f861a7472e8255096203644438feb008e08bc8b689750e2608d47b1471382a63cc434e80231c120954059803f06c23b7436780f50cd619cc3378f111f960d442c4822306f23f7409d423582a63cc40118e091cba053c7e1869d04aa03648b689751f9d053e45180b282671df438941058072087a059ce9b004638240998f630326054c7988251003a3974023892d020a3ed403a8889110e45b48178feb12ea053c11682c521920c2c74f8fc3050208d47c48f07016638fa74fc0231c120074023819300ea45b44ba90c9110e428c444904f000e1aac1398f11065a081c3358e9e829f39740118e09008e054c7988e9b003a04cc7b18251032601d40698edd0d521a747d189991f85034e44391ff1fd622241b080ef0452034c0a742358046382474d801d02a63cc40998f6304a23974023819300ea223447a8889209e0414496845911563c440208235225902ce444904f205e008c704801d20e619ac34380b309863f0a839c039111a23d422c80231c12064c11a82228407118420041059d36008c704801d02663d8c0a98f3104a20a4c72e8047032601d4444904f04063c44496841905fe0acc082492d9d36008c70481331ec6064c0a98f3104a2007472e8047125a19447da80751112221c8b6904f1fd625d411682c521920c34149907304063c42864c007004638243af877d1f86131436950738046382474d801d02a63cc40998f6304a23974023819300ea221c851888911260a4c1598e3f013a02dc27884fb1f12414c258882f09963e8a101c32d040524b67da8e9b004638240998f630326054c7988251003a3974023800700ea45b44ba892d0ebe1df47e1869d098a1b32496c92d1f86008c7048e9b003a054c79881331ec6094472e8047032601d44438feb1112413c82a82c5045a08a41b08edd0d5241ca82ac30f061a09cc14982051e2124b60118e091d3600740a98f3102663d8c1288e5d008e064c03a916d12ea1a7426286ce82673a6c0998fc302a63cc434e80231c12095400e8e5d008e24b403c916d12ea454c7c48fcf8d9e19ac339866f1e223f2c02090548f171a4c7e74113822601e2099c0231c1204cc3c58fa302a63cc48648f11049a007472e804704f6421c87f80788267054c79880231c124324788824d003a3974023912100f609ec099512184f643fe003877d247a001c3be88872146054c79890ff105e3e8a87fc4d10dd14326003868704ee46a2855c03d246d421633f90c8a0af18fc7f247938f260c8a74fc67f1f121b840118e09008e13342588e9e816702cc8758f10816719ac349869101663e2244fc03d0d220d44110480f8076123237cc4cb2241126e337801d0326269a1bcc6930082124a1bbc07922da42121b8c69b097a007c118c67304610af6148840082a7001c35b80231c12359c6b182e102a6092412182410022002c15e877d1f86097412d8f631e220ddc1b8905708020a94184c6f905210af600382e10d6e092412080231c120af432f875d0c82113c41a83091f861a1c788825721fd0c2600382e10d6e0924121800b0482008c7048d671ac6097412d8f631e220dc42349057242a0c2215ec00705c21adc1248243001609040118e091ace358c15e8fc304ba096c7b18f1106ee0dc491342bd849242ac003414980ee222444390a30cea052424d4153800e0b8435b8e5d02a63f0c8e282670efa01b41208fa306f20af4444904f21561b46003877d00463824335865f0d0e1a0c3ae8f111f961904227801f040a081c197883505263d8c234830886f3008c70484b1096e0de437241539cba008c704815302260af60118e09008e036471f82bd1e22007c03c42bd800e0b8435b80231c12359c6b18261056600e4121821f057a01a43498f631dba3e240c68529804201ea0a9c00705c21adc0118e091cba011c44390a302a63c4413086d082a7008c704811322da25d40a9875f0da5054e00382e10046382472e80470d6e19cc00f8889209e081c192889f1ec62dd47e588ab1d36054c7d184991ace358c294852322b21d74227880f10693f2622c830c901f160c3dd880f0bf21a7c84b8fc8a2b3199c32f92009f9303e42af4153910e428c01181531c11227e0118e09110e428c00382e10d6e098c368c24300da3e8c0a9c4bd23bd036600d804700f1001e36891591dba227c06c8e3f1f92054c7e18697000e008c704917d008a012c0268f311f463ed43b38ff71f1246ee2d384cb23d145f644f80231c12036471f801b000e01e28acc89f0046382406c8e3f0036001c024917d0da3227c7e481531f861a5c003916d12ea3ed43b386d0a0ab09bc1a582209f9f01042484e9f893a3e8a55ec01b0d2e1d9c118c23100f124b601181131c11227e0118e0902a6044c7e1469f8b42166c2fc40d982a6))))) (q (q (q (ReplayFast.packedGroup 6 0x24063e6882691e70c5441948bd88161814058888d821a0712445c94b13851f0648289b48e271a4410e46d1807e3c12352c6670e5d19ee2c187ba8b3b00f410d45778d0e0872297c617204d0e2e30b90f685df110c1e0846a858f0b1c177805900ae366a177c2c71b7a01546d042c78092012c0268ea4838f135481a41538d0a1a92088cb75065e23ca06dc6830d0a3e1a011c5df0aee1c1a00cc037027606dc0e385f8800f018c7f3400385de0b1c0018007004638246b38d630a5e149c06d8019003e008400e8f111f123a6c343838b0921036e0888007000614b47d180231c123ed425d815301b601e2088c007000614b47d180231c123ed425d82c70cf60442177c2c7022212c417784cd1f46167433dc887214620bc1338f308b3b12c40a980db0046382403c82c70222008c704801f04e63c421dac6a904590bbe25880231c123e2401082c7022209ec7b180030ca63cc40a980db000e008c704852d1f4620bc4938891209a01ea0a9c0070006008c0a98e08858f000c00380231c120b1c0a9c04d02a50b1e001800702a63f0c34d80231c1212f4177801900423e2400e8e9b003638fc24e80231c123f0c25e869b124a25d41638f110d263f0c06d91051f960d4415982228763088c062813685df008c7048fc3097a1a6c1638f1121ce036c0118e0900f6492c08841758ce6007c4448887209e3fac83b82070a42102c1428174858f008c7048fc305de3e8c25e869b058d0bbe001852d000d0b2631f908882eb1a74025852102ea08ba088c003000e14b40884175862a10dc16988e5113904467d181111e22001c001814f1e621aa40ba80231c120b1e00f80db217d05d600180070a5a421c7d141118006001c0118e09022214b44804111800e000c08881538a5a3e8a088c11102a63f0a088c0231c12036c088817505923a6c01e889f06923f2c110866f058d0b2608880070006053c79880231c12012c06d82ee82eb04440038003029e3cc40118e090096036c0ba83b10592036c00180231c12227c07a8fcb0cde269c010801b1f1238fc04f905c8223008c7048111032a3d8a088c0231c1204441a4818f1d3504460c092291dba0ed40888e9a876b0b240118e09000e000c0a78f310096036c01e80f5044219ac17542c98046382400180631dba0624001806300ce3e8c0118e0902a63f0c25e8175000e053c79882c90046382425e80db00960d241d8ce9b05df00748fc42c98046382400180671f46054c7e1800b01b6088433582c78d263e2401089a682eb001c001814f1e623b7406d90991ec5054e34391a9000d036e001800700463824124814f1e62093406d8f10829f019417740db8492001c0118e0904aa3f0c059c6872351000e0118e0902a63cc40598003049a053c01e8f10800702cc06d81a9000502d634e86ce800702d40118e091cba011c0018f89004201e48b6897502ea0b1c8a98fc2858f054c79880231c12397402380b500063e240108079110e3fac0ba822f06be036c444904f016642ac13d8f1107a219fc192820682eb036c05a80231c12397402380031f12008403c8889209e02cc0a98f310ca21a747e190ab1e22081c192817504f60f420bac0231c12000c7c48021016a397402380791112413c06d81531e621a747e18695110e3fac003835f04520b143be827b0da21b8a06dc0b50046382472e804700063e240108079110e3fac444904f02a63cc400380db02ea0d7c11782290ca21a741d84175858e0b241da81751fca190c0ba43b58166067416443b1858a3f0c3be905485933d8c05a80231c12397402380031f12008403c88871fd6054c79882c91db90b1e7b180231c1239740a98f31058e06541d883b51dba0d840ea900f15850ed605a80231c12000c7c4802102a63cc41da91db1f450ed616383b1016603d403585a702f50ec60118e09058e02d472e804700063e240108079110e3fac05981531e62001c1af8395089a112c227822f0b2603d434a869d1f463f0c035877d02ee1d74251865f0dc10b1e7b180b50046382472e804700063e240108079110e3fac0a98f31058e3b741ca82c992ae0d842ce8fa31f8607542688b18858f067405941f98cce1ef206dcf63016a008c7048e5d008e000c7c4802100f2222c45e80b308b206541638443088e036c0df81f903aa3b740ce8175816603d405a80231c12397402380031f12008403c88872146054c798817502f201ac2c68fa30d52127a06dc0231c12065422c80b51cba011c0018f89004201e444688f50166054c79880db033a3b741b083b4858f008c7048f63032a02d472e804700063e240108079110e428c05981531e620b1c07a82c913ae20bc7d184a70946331a164c0b3033a0b1e7b181531e62397476e839503b60d840ea8a0c81b702d40118e091cba011c0018f89004201e4444904f205e02cc06d803d1e2219fc23d9217040d036e05a80231c12397402380031f12008403c888d11ea2224827902f0166054c79880db064a044c76e80f5211e42142b08f1108f60d4433d8fca822706341b083b081b702d40118e091cba011c0018f89004201e44438feb111240bc05981531e6204dc3e085611dba257c23d40b58046382406d80038166054c79880231c1239740238d611aca00fc05a814f11463f0c0018f11003e044c11ac673003e1a740238889110e) (ReplayFast.packedGroup 6 0x1794056851d001230e42f680d10a66036468a84fb00c214dc0dd83e9036e0fdc2f981bd002e00c40198c8d199a05246a383470d0635741ad858b066615945d94149897e28a206cc061256103560e08c8c801303442fb85ed0a6e035467f8009003602740dd81b701b60524124826104ce03646668d47111219cc817904f040e48645ba88ab064a34546ae8c8d007e162409d414985c2011c77592c100d2349c653818d0291035600480d10bee17b429b826301a217dc2f682e1258214ca004c01b008e02746718651194e035412892cf049a33fc66690ab0d0e323411480ef001103566718047013a03746ac80db01b2434406a40db897613142608d271a8e04cc68a40d5813a011c67180dd1ab21944653801b0bee1794056851d07e20fdc06c8889110e40bc82790a301aa20bc69386b5046245346a388770efa03bc33a8c8d19fe0e3c06d8ccd04e6054c5a384fb1a29036e2fb85e5015a147490c8b751a2a036c01f924484630b1400d85f70bca02b428e835f06c20d9c67f80030cea351c7838d1510e23334118875f0ee2468c6b448718996414a33ac6b50efa09ec0a986e31a2a19ac802465199c6006c0238675235203644448887205e428c4178d270ca23fac117835f10e11946328869d0d4e351c6b18745099a401468a51a98976131469389991a8d21c644390a3037606e44178d2700d64a7c0bf40dd85961a8c06e467599c603442fb85ed04924b3c1268ccd0d0e46a429b422984920b2c0a3d1a91ab1035633a8feb045203540a3887084630934262869d04614b3e67182551a8d4b360de81b900b603aa965c66d04aa1b32964c5f70bda4b0429852c78d92408478352bd8f0a17942f6864f256b06dc0dc92bd036e06e495a4a15942a07944fd52c5956a211c54352c38c1e105440452c180da48d2485c8df12154afe7ec89fea57b4af44f381ef13f54af60fa81e714294aee0f38a24a36706ec0db91b2a57317dc2f68536a49312ec92441fb99c6329c6938cff1a6e1aa425d81faa56f079c4ff46e58d021b9295ad2731505342e25c84bf1a154ace08590b4a56306ec0de8035002d28f62598d1094532a344fa80b11479287e4f48a290162287a957c033002d4ab68da8530a5571ac437152a9838227da569c193065a2b4a953c6810e66198c37052a59fda08b2930c03d24c14a8e333873686e301341b852a18bee17b4298529f89462a4294ec6990d9d4a6e03c916d12ea441294cc1bb037a005a5f6c82117d94a5e331873690fb21f42c9529586c62ce2949c1bb07e20fdc0dc817702fe068c1c852918ec21b2a947d07908f14a3628084c308f14a2e2d28392a513413c4b786caa50f28640f289fe843b0d2c10e52858e321c843345283a03e00dc925528183ea07dc4e3527f82d205bc00b48fb8c521fd40d8860311f549861a89260a4fb1c7c38b8668a4f71eb43d88668a4f3113431f817121112f66313862917b149de332865d0f7949d631f816103b90f6631f816121110a8e06081d0853b0a8c1ec829ca4e727cc0f48a0e9f1f3dcc6f884b71f1d49c625984c11b953a6e3f9884b1d3542d630387a3101642d4935526f8d3e14ca936c429103149ae2a7856aa04f188c813524b8c46492a934d15f06a5499e202904aa4cb36d478682551ddd498e03385b0a4c31a4411152538c46494a92fc63b095614ea091c12311e145f6210917ca4bb019c257481b8bfe2b0c40d525b8abe1e541ca525790ae1d3c92b4e9b9d36202292cc83b2285495e2298836a4ab185c7fe52538242492a927c6150c6e214c327524b88523f527e1c6151f8548f60818efaa46f112442d91fea2af18548ab42cd91c60b32914c55b0201489e222830aa42f12ac89c5215883a21841775201883a40c28ffc417078e11aa8e2c065047d46b6142870d01620a7a7dacfb51361239e220863110510cde4738336a343112442a846aa2fb04840e449878a82261a81ac68d043d22de20888bd0f4622dc4db9034a2b3218440c903103f31a240fc8732a2af218481851538cca4682890c60b1011035e14280d6a1ff1e542af50e78c2e3302864c69f0b9942660ea8ede9983216c66048d99066236414d48dd80d208fa19ac40b062a0e7c100833511ba0a8a195c68d0439071619581c4a10f185c8a150858c2641d2284c5090bae192283bc41b08d541ce47088830389415646f904aa09b1a44346881ca0970a1414f50358e1e182c4055027885240c280dc60b10353f9e27385169f9f10a40e648dd91ce23727e5c6330c9d01fe344807e9f8721748a14fb5928a15aa391c23b22351c6e391871b0cd13e8e21a88269f130ea48534f87881e1e8c40345999116166258cc42716313d8e1d4845c9e631cfc4144f118bd2147276ec8ff128a3a9627985669d3f1a2c2484e9b91fa26d272ed00d100d38fe11b838e9c1343ec4134dbd8c2e22647ea80370176045400b4339881e0ce44034b198c2a2c62120c24109321d5c29a4d9b8d6e090258cc85d1631359e20c88551acb407c31182bb20613586254866886d7089c1b54c018e7e261a352c6610d49283630b8a0c96331c9c8184ac3936a24d43244987930e20a2506c8632285275e31c8ff0913b0c54113889d11ca0b3a496c7f50f9a0c54496495f8f9a300219cd01b0671252e0978fd4925b43f441549278ade17e2490c61721a9)) (q (ReplayFast.packedGroup 6 0x8c61188c35184a094c61441478bee1b9412480fd001617b40a346e5905e04cc12485f70bda1b940a48893185208a44388c3491270924099882f0dca05242fb85ed112621c42c44893849204cc41786e5029217dc2f6815310e306bc26885328dcb1b946108c25049630a2417c133049217dc2f6889310e21a044174893849217dc1f485e5037a06e434680fd056a00e410e800b0082146443b88190e6a1de495e82fd01d64ae243bc785232521c612485f70bda0d1c0a481470bda17dc84e834683f71e0c45281fa905f490495644cd807e46ca1a3c4cd068e30d2376c99312cd0fee0e08af8846308c41fd46e58dca095c1288cb48dcb33541268cba8b1333ec12d8cba82a709740a944cd899a337c1268cc8899b095412d8cb487f733ec12a8cd4868f30941278c20846309741288cde8453096412e8c2082a730d412b8cc8826709240a983470b122a44099805f256206bc11486bd046108a61248133210617dc2f681df045214ea118c23104b2342c0024231846234ca114c05f045106be3c186b10dc904ce2c483470492054c09983fb035e13322c4c3470492054c099858907f613742664235810608d22c4c4d30b1119460de81b905be03aa2c4d08325410d1e09982490bee17b41a390830ca2162454884d30a61162602f92b104521622328d0830bee17b426ac6530a6d0d1e1248153026617dc1f485ed07e206f40dc83fb19f61e0c1a38c6700b603ac1738651062211ac81f84d50a61194602d81b9037a03ac3c182bb05ea313c02d9213006231fc0e0921d036e4ad482486511936060c4e380890dd1194602d921d19de19440e08c7f006219d60cc808e8ca306dc4fb84fb19ed0d1e099824902a60fec67d80d10bee17b429b86810bee17b41a384d50a65162667d8cf3096a33ba160c68d0582087a266ccc90496337a1fdc3fb04b2094c65a43fb9976093c66a4133835604ca11ac089002d08c651e8d228453420c2fb85ed246a0b7c29b4153806603f2099c1330492054c04c41fb8f061a0439941af8f061ba20bac7830d02491a0a9c00b0bee17b426980d90a65052e0dc81b721d904ce124808f00c225ac8ee40fd856a40d2004c0091a6d036e33e833301f903560c683610221034e3538acc815f28dc0588a62801317dc2f680d50a66036c0048c5d007602bc0de81bb00c2005a057c00918ba036c01d80d518e202bc6668c11035e30e400f804703f6052c0ba8ce301a601e40aa82351ab204cc6a340d382a633fc06d800918ba00ec0fd817519c630e40a580d518e2011c0578ccd003e13148d48d47194e1a1437c818d191a034c03a415383f630e406d8153098a351c357868504f6417a0a9c0db0012317401d81fb02ea338c61c814b01aa31c402380af199a007c60881af00f2055411a8d591a8e1ad43be827b02a507ee06a91dc82eb06ec0de806d002d052e12480d5015e33342fb85ed049a338c036814681b717942fb85171a2a035463880af199a002462e85ed017243cc149800b005e30e4260804701b609241268ce3028f3bac29b40db8cfe00b4862820481ab02bc666800918ba17dc2f281bd037202e414980db00ce03540758d150a2e0b1417382df005a19fc8798d5919c600bc3518c39049a012c952820481b702bc66680d900b630e40328ce3049a349c06c805b187212ec0578ccd003e476a06cc5f70bda06f40dc80eb05ce14c206ac00918ba00ec0dd81bd00ce005a05cc5f7036e17940de80cd018e00ec28b40af8012317401c81b7037a0acc063407781a214ca004c00918e2036c057807719c609840a440af81b6036461c85f70bca02b428e84b10982414c68a407781b230e4025822501b6002463880af049209449678cff0d0e42ac646807700ce018c6938ca7030a097c0a3407781b642ac646868701b230e400d81bb037a417468a84fb0382063c03b8889205e224c91880b91aba0a4c10e40af81b6036461c800918e217dc2f280ad0a3a06ec0db81bd02ea351c057905d04e6345427d8af1002e00f406a40af8036012c03c888721463fac44482250bee1794056851d036e06e403380631a4e329c0fd86a90b26127c13b814d02962c1c57580af10ed05d606c8c390036012c03c888721463fac444902f01b6002463885f70bca02b428e81bb037a06e434e8f07045e345482e905306f2019c0318d27194e127c2e1814d028a2b1206dc0d91872006c0048c11035e333406d8d47098a096c339822919c6012c55e817500f108a666680d91872036c6a3825b098a002463881bb037a01940a4826319fe065403e8889205e413c78388ab1a2a473c646414985be019477592c881b7002463880db0ca6338a06dcccd0292345406d80d91872093411440db8d0a036461c85f70bca02b428e85ed07ee17cc25884bb01b6123c83d8d27133a002c35785850afe3c02114c0d91872012c00d8079110e428c54884cd105e349a0a4c0d91872006c0048c710982486448d86531122338c025824d00f103660048c710bee1794056851d07f60fa40db85ed00b64b3417382df1ab2338c29880d91a2a05241618ccd0452351c13e8a1f04961bb467f42298d461d9c25f824f1fed05260dd81bd255d00260048c3901a217dc05683fb03760fa42f681bd0a6601841148149002e00cc16142298bee002461c85ed01a2134c29941498bee) (q (ReplayFast.packedGroup 6 0x4cfa405c413053e44d440550d1862e43429afc3550d1a4872906d20d08014d7630f872510394b5e09292d6a6b70474957533d88924cf29acc28505314d5e84480e124fd4d566d8851726a700ec8945351889221648ff534fa11219143a684e722421d1429842d3887e1cfc169534d888e3f929a5c6190a2d4d2632191f2a68f1ae43f353458c863fc29a1c6bb0fcd4d0685684009b7717d405384ed057936b66dd8dad04b2370299fc5370e9619a4942868f0a2d13a63a384e8a67b216495653138d564c4a1a6c34d24954cee0ae900ea673188c80f82bb10394cde15983528e47058c39153359842033c359813ca667111c23553318d6e1d72997c011047d4cb605d80aaa6574abc8075329894a14d238dc71b243219a2993c4e726214c962f1905ca64712d46f25321862e0e3a98fc643263b42240318fe4a637107c09580bf03914c66047916f0062072298bc9ab262b3f844805309883e4c22989c6ad20c14c46251863b0a614c3e0178090a61b1edc1ad530b8dde25ec38a5309842a1a0c1aa53079a12355c12c8cd2a60b26f4480530380b64bf404753018d5a1f9a97ec00d01d5304695783190801057e18b815f25fa304297fc64321124b6c7f252fd87261aec121806503b54bee20f821302560d4a97cc05d02f54bde35991530fcd4bd6224846aa5e7003c0bd52f180be4812977c05f04894ba63168f30a23f187488f47e38c76113c3f192e29b37366c97452ed801608fa975c0c50c4236c2974c499238a14d2870d0e10f514b9e322845520894b9618c80f506a54b8e3a69060a5c30fb418c92dfa55e3f9238cc845180513a638c84e8a5bb04a41ac509d883e42741a952db82ae4aba96cc81d24f60a3e1479218a5af083c1ac52d587de0b0a956c74d25594b4e0928352915b1c9445652d18c821d3458352cf83464222965c4a30a69491e23785068e9f1d3c92352c98e9e033a95ec16106814ae62808f349e23177478852b58ffa0a2c200457982ba15e2959c05b0125477606291dca56300e406552af81ca448a956c641106d31768f984e701ca31728c7c0e7231d4a96109812506b10a8e09582a2a54307fc1a951559822057c8aa824284834714120529fa21a002c884529d80d2090a936c6451fe1499e3db8356a05740ac38a524d823204ac00b5247836e1904273862120fa14c223ec61908f949162b28ff4a2ab019457c5045a08a01948aa524187ea0f9c1aa5235a112402c0bd523186361e6a376c6ed1a2948761aa8357007a087a90cc4ed0df5484e18c8016a3d3139c58351dd8c42074288dc7e12235476e08c8016a3b31ae43f5507d8ff241f42fc86b90f2a16ac3f540b98bca17dc05c851ca39f3f5487b91bb806e032a8d9d0f71faa00dc88451a9863610028d0c6610cba1faa8c9d09d06b5230e4bd88c2a30b1d343c451718076124a8b4c01502f5455e7f68206a29b1e54334512d8c8220c223ec47d0a2d0cee19d8400a243191422a9060a23f04bc0e8511b8fba19a264dc61d193543b614584e8a1d70e0484450d1889a1002862c8df24cd2b5e01c8ad6a15710844a550a98bde145a84fc709224142761fa82c2867f0cfc16150718f3e47ba82fc7490e9619a282ec4211fa9409631d8536a02b10fc60043b1806e0ec2011c5ef004532ee65a8cba947b12e451e40dd80a20372802c69d2595044e128811286fb1af41be437b89720dea7fbc4bf1fed248e25a8922937701544dd4739801a1ce2798c43f1e613e1e3139008932f1a5c4cb4f018cde4a7255fc67d157d36f620792b29acb109c6b2425f8976097a1b8c25b06e1144e02585129ad3009490c41b581f64612079c1b501e5226e0c3889a991b18c46464901887624026b1c63523e535763098db09ab3191c95a4d47805a49320d7c267035d0ed602c83b4843b1a4410e4d378c0e3e1a693c41d234134560159230929718744a54d0b8b5241c237cc03f0df133fe03591ba80af015c8b84cfb888e3bfa679d00d213d254e0db895299df106c0e643418c86319a07bc34101ed2bc63478af08137010404d4ce3883a455a66fc62324d9335626d911e999b01b48f44cc9808244b265dc645019e30847f886b30fd532d622383d8994f43dc94180ca99373f5487b809f02593236220882698ff08cc88d49018c5a2402638c637089e20d2633c45101d2078a62ec5310bf2313e35c85ab095d30e62128dbc985305c48544c258c72218c3274c218c8a115441a4c1182be11341c74bb38e9a033a583cb070a6d2cf639688ac960f4434033853095f3115480a49a7806609c407e45118a1a14442fc4793803e19cc4d340f781ee1e4a290c04b0a412bc601f91d8932f19b44cb4acd8286051458e44f58d1213d2562c1e503da27ea4cfc06b0e8a267a55fc333040d2af619287ba947b01648b442c1a05e0b0251bc56506662cf2514c26f06ad287e035899f8b4e4a4a4cecabf0459264e1b0826892cf018c0bf482f8cfe00b441748a580b2267a449c02d0cfe0812438c5b10c9e173a417c479204a0812372c72f01861cc2328c67f21d516262c489d1021227ba2c4c10d0216271a160c67108f108c601c82c0845300f407e41fb808203f20a9c133001105260328650828f051c0a98588828f30a41148c34826704cc12485f70bca20bc372868d01fa0ad401c80410a3207ec1188149028d) (ReplayFast.packedGroup 6 0x1154323851b225200e404585cb259e4dd41408d0b211120b607484550c822164183934f03721fe422a841f0a4a1d3489087850c82216498890fb08fe120441692af077a476418c878f054a4dcc1aa50fb8a3643ec06193ec8b5714940dc86470c4a25fc2d587952016157a9fac74d0c821f8c22784af0fc241829f9c3f507ce0d6a9b9c35b022e0f4a986d281150d28964ff81f514494bee25786650abd16ae2d5897ea4e7018c0329320929749cc0fa81ef13cd0296210894b25f621643a68641014a14dc2f08ffd13a9476683091a923b14b4621081b7242610028f4c1ad0b4e171a7fdc6650cba1eda151c72925d5029605292fb10b20bdc4ea84211ff61784968917c814b029422992fb27b24c3491c82a30c4247a44d2530d814a114c97d885926194ac60f78a188e9f12bc29840a58e9a19048308421014a4dcc3a780e701c64ac4320874d014a41849b9874f01c610848e785e10a621ae42d287eaa5630c6c3c7924d06b64ac40e45373a5f621649b9530da53e4c329b9c4210e9a4dcc986d17d13a90ef698891d90a610dae21b836a86eb18042ff85fd17e90296210894b0e9a190422781b708421fe418b80a523e60dd429b85e1239e0adc87b437589de4fd2052c8510e9a19042279061077a4fcc3ee84210ff206dc18b8401014a0b649868119002e018c03380651fa214c41c790ad0bc20dd44d2530d862e10840db93ef07764c341ba81c8a61b0a4432f930c93ab4fdc4ea43bd862e108409083bd27dd4fde0f681f7141d4c3610f930ca7e704ac9f993f50bc241729fac74d0c8214da9f9c44f08421fe40db831708024bec005800d05b203aa4eac9c903de27529f8c3af074a288a9f7c3570f1e499e9b29266a7db0c649575363a036291a8b4c01122d14bee22a885125f64fb40fb89e122fa4bfc05f84210ff211549e18e1b01c2473c32090890e9a448481c81b726c54fb642c8a86a6c705847eb91a1052246a433486b922054bee22a86412112386c070931d20721d3489084210ff206dc18b87dd0702059c200936305224bec9575363a156197c9b1921aa7d707dc4f053e98026002c09d53e78c5e05340eb48dba096236c798407f99be01fc81353e59e62405c84f53e3a02e20229f0c31510f14f7e0b1823b072904f6311813ca7bb1a443dc52fd80b64bf404853db870e10024b3d3d912cd4cd62149334911b02fc08f81c8870f0e1c446419b9842106c99984550c8a42241c08e1b019e06dc3fc888d08020bb417f82b7033607229ecc015002603aa8a6d14d0bf143ee27385170a36179415b488d81f61d663cb83228c1310ec3e6875921f60daa206c40d0c1222329e7c621023e4f3a496c159125924364868900a7af10241ce8d371213242485353d5a0720c32402c28510094f4e0a6836ca3bb10948ee53d1888e44fa913c24f1be10b5e913846a852b102c14a832f064e0b5a9e7c0c103954f3615d830ca797102440453c98cfa08129e3c03b22114cee957933b002d42be35c90ae90f30a142058878a41b492c9418138877f409c66f84290fee06dc2239333203e492c1df80f705f20bfc90653c588860efc235501da03a1bcc9d553c38c8618844a984e720164b7a59ec42716794f062138400a77f1a3c3de53bd80b2248a9ddc68d0e5d20b641690ed22354ee6320866922361d5c83053b7863e0e4247bc5dd11ed4ed62ae879aa7670f643f453b1802a003c06453af802a032219cc7a30c0e042c19c47598c5a1d621efc40f213d0b3e1ef8313059d4eb601780c8a75719743ae53a9828a0db218ec31d07254e9e3928814866f0cdc1f053a589ce0b8429b53a38d5e19a29aac61f0e4a139c9aa53a190a22eca9cfc64307c63f9263fc78f24ee1f9a496c31d18fd240e173830c8613155c2aa832285db0bb41844805886e1cfc316892c859f0e4411282ce85330f7c193829886db10ec3e6836d12010b5e48189b710090b5616b807085a30b541ee82d091430104450539d8d061ee29cdc0f7080141f60078013011d1eae01c803706a50d36211834d08d51e9e3ad907c8cab1eac32a87a6945328a41ad51578cfe455a979d39125e6032a9ccc673040d4e5e202829ea72b002c09a539386ae00f41aa53918022002c06552d3841e4b4a30dc4230f66186c40e5003805e400a9c7c6d5094a137a9c6d38d1c35147e30c851f0bde162a9c6c2e7019d04162108104a6c71edc9b1538ba6fa00cc1a94105824204148be47c18a0e1f0480d53898ea247ca81dc64501d2139c81d44eb851a02f427553878d0e1a0c1ac53858cce198c3f553838d121cc29c0c6bb0fd54dfe89a8804a6fb0d4c9b2821ea6f744d415053798d1a1cc23acc7cd10551d563aa87590cd14dde331873082db05b40b38016a0fb41f429d51a98ff646a29bac03700720d629b9c64123d22c1c2f0937189de473a9b7c61f0e4a36c21a6c34d19bd0c260528308a66b188c81393350de6033a151c62108420a8a62ed1210c8a1fe462e536d8f1e1bac3db536b8ab617e296fc64325bd476e8558421036e188491c89530e72476a9b4c35726ca425c3db51dba3b641726b0c5370a6a13b46b053678c5a1f34480854f028a1662082d365020a0d4a9b2c3530d220d5a8f4c6410e9a47a2970c64325c14d8e210812b06b200e40e4536180d605ea99fc4ef01951d2627385370e92)))) (q (q (ReplayFast.packedGroup 6 0x171c65a91969c130f1c7fe812123d2440a685c2190c8e17425ecd053091642043478358958b188c80f809f194d1c6e34491910e6d120e341868706a90a3e314881a851712ec54842258d0a124210cc2190602086436f828b09be440c182808b1076191c4348423051e0f242de92530906252c01f92d31fc6190c7f881ad0626089409f857b17b22a2c536882d08761c6a416c7cd17ad1c6e704836e8af707d44ff4483a252120a147c64704320c14045886908461e141459103103a1ec436f84df0b964c442738493051e4c32295cfd916050a2e10c82fb060a1b7c045864710d2460c1e49253051612647f1894b130a4b6c0d6428ba4a614ac1454461808220b210cc46106060862251ca19158a07a44e34241943a07b44f2421988c2107c12082192206022c32388690e4e20743d8878709be124c27392eb0a62190c4a544618f0a191c04582192206090423091290f0e137c2418869082e026c6d8846909261a3c1aa92e1232d120e211857b103a36c43d8849288c3090410c91030c8e108487b8ffd22124c9c2e542418432191c0058241083e084c3c384df007600fc82083f507de42441a98643259e172c234927907a50b8e4ff82d983e62782120c219051e1e1c26f8483007e010495c841710be11a412042a7884649ec40e428fa20604ac82e4219a4561e1c3c28647043211a417e8461051e460c97f9196851f217c9608417094614ac2928647124e06e484491830996067414786252546146a147c4e926d10866323808b0a4a14ac03384a509461e1491588690846086487583072306132c2e790f5051e410c16192db07de4222147c647011621a42118785042a0a9438d87ad103a177c91887e905173fc44a542198846129429585250c8e0a2c2e79183024a0b8c17b82d9051e4b6406685e51a1646a410c8668824b04942118307124e084c02182a7243249ec952835b07da4b3a145c04105164ae687583068517108c01d882d05860a2c93d522b88421e1425285252456217c311881d24f64b6437d828b060d48ae3c3808b0c8e21a423482fd06064b04915923922fa4424951c039182228ba934c363169548ae3239182a32f28648aac1e913fd43ee8d487b6a1d703a44a545cf8c3e145a274c31909d116ae33092a28af71c7c392849289d30fe418d8ffe848349a41ac40eb943202960f689e0811702942748241011602943c2830101d6139c30c8131a6961474243912881d7090417d808b0e9a19043fc864721f604c402d92cd04e209e42d58129010e0d648cb80eb014e15ea2d5c6410b564bf2098c241014a0c0406686410e9a0bec04588590b9e4c341e48129035a018c09891972265173e87d86410e9a090417d808b00ce4fd48aa90eb079204a40d685b712cd16ae22a9121245616aa098c3c9026215fc96b45ab8b56173a94bd05306b14766548853d1531465e22a92fe826304c41078042a327139c9a5898f0a61067e18c819ea313197494b4241814a2164120894aa2e318042ff8a9a8f5f1ebc90e4927801a002c075457b8af6249a120c4550c823f94320845521f60904915809884831d3442c80a5011643ec8b880e501d2090489084550c8246224faca7d03ea27d28c4d08901d2191c2d485cf03460c1c97f8213182228928c3c64122ab448422a9154a2e31904890845526261b9c3da868522aa14c42f785e10b1604c49ad51558e8a422287dc08b0b8643ae42c80a52619411695c8f4c848319041209205089e418278cc1f515d93bd6345848a9ddb1a2c8b84ee987da0f8c1ad4daf86320d6a6d6c44f0fba4eda685c12500851f8e03087e18066024a045c08b014a13a642c8e1b1295022e05288590116252a1dec03325650cee1a1833a869f1fe418b919681171e1c3c286410e9a029442888590c8e115407483bd0a6217bc04584e906020d3c3f09045261a0f2414080870fc6066484447e381c24abc2bc908a8fc3191c3f185c6869f17bc07484550372083c95783191b760d3c87d810089d31fe4320874d08aa03a418387e1083e4484274930d259e26141ac93ef22be0f648d04c11982236bc685824f04b636b26d7cc1104ba094c6d64d0b9b5e09547744c119822342c12582571b59342e78c824d1b9d304677a8eed04a236ca4c2c125022e4aba3f0c1b9083e0a941098c1089d311543a691210c820c5c87587e122aa4c32045c74d0c8214c42738fd101ca0384074912108aa13a46859187208a022c24993572341022e0458fe3079226128c3c37908aa19043ee90eb0fc246248c38358a313039407080e9007e486c8444d0b89be02344c2c5cb0b5716a484444e98e9a190429884e71fa24484183841f09d20de42d589850f1e1a3c3db498586f2107c41680c909260b0c8d092410b7a0f4a416c41f007600fc8c945ab88aa0c5c87587e123120d52274c4550e9a190429884e709be4eb427485ab25fe023a2d5c213006202241e9909c89d31d3489084550c821f8c18b90eb0fc245542e543bd8e9a448422a87870f0a029442888590c821fe42d5882d269e0c043fc86410e9a115489085ab0d7214949888d0b099e11fc240903306021d34988912101ca038407484550372190427483bd208a4e1485692af2352261414083c9261926161a7898521f7055c98644e988aa1f7487590fb248213a433450fb84c2486c9904d0ba242) (q (ReplayFast.packedGroup 6 0xfe41f9838f04e209243fd87f90e82221c9a38c42910f1fec3fc8887268e33aa443c04b110e1ae46a98cb122e60634469916d0a52347403e84b10f1616042bf89508a53130c294488780961ff43fd87f927ee19a4335888f195a221c4c98cb0995b1fec3fc8cac911f1fec3fc888f195b221c6a9488f8ff61fe42618d1d110f16943f7474184e60fe41f9838f04e209243fd87f90e824fdc443940926024fb43f793f50b1a223c468c4bd09863432447c271281e30ba443c2c70ff61fe444387e71885221e468888f110d23463fd87f90fce32c2447c361031a223c4ab91731a49223e3fd87f911a2234c8a3916d22fe01ec2c680210fde3472443c7fb0ff24fea3a0c271058e09cc1fc83f3071e09243fc86950e8233846138c9919b633ac25e888f110e428c8f1849e911f063425e807c8e8309c413982490e821acc6a98c43196234bc25e9173031a223c469474184e20b1c13983f907e60e3c12487f90d7e1d041b08c1f194a32b43f44c798326160463c4cad994212f432e86950ff61fdc2c6849f123e24948178975220a32b43db857f0ac2327c33891e68e831a541398271049208bc46888d3228e45b449294010b1a504c6928ca1185e1d040c68c8522fe12c4261940d1a19504e1388249093e12c4a0784bd194a4fb43a094118f161604645540f896209c41248c37183e12d43a08c2d183650362c0878aa52319b4948540b9a3e12dc6234bcf8fee1fe45de8bcd10822f3aa04cc431a5e12dc68e540786c60d9c64e5301984e336c25b8cd89927335c64e8cf512b2341a5e3c36119612e963fd87f9260126562c187b692a3325444d8d728f434fd43d08c9919b631f467483650b2a0cc45d247a186c61e846568c79194219bc198878d132a164a3d0d17311a225443d085951a5a226c64247a186c61fdc3a08bc7174a1f543d08c9281bb027406e54058d261be295bd2b7150d500ea0184b9097e3432a01cd21096a343aa00c7f90fd14ffe3378d3ca7fb1a443db53fb8fce33aa9fcc6b90b5e1fba4d7c4d30b4e06844d753f78ffa1fec3498668a7eb1a6c34e8cdaa7db349468984b7186d4f9e338866f1a354b3620e92cca76b4ed4557870f152d4ed6386870b15354ea633884b522614e5620d81c8a6fb1d8c37782970e29267634e899ca6eb184c8a153738c72111c844505989ce41629b4c3f707e20e3a9aec32d065e3a729adcfed12ad4d3e02d8090a6970acc04d50e38d52438a99cd0a309414c9e1998e72a64b00b410452fd87c60f943a28ccd071d4bae999841906152a3e547853d152d4b6e2a18a8ca5b3004c9ca45cf882e173c23552d7883a205a679c4030e1633ca966c86110314ae618a93a88c07180c4ff52a3883a217c4565297873a1172937c7570c8214c287ec7f5050a43f47984fb59a6e1e8c7da522b8882075a3c9c42726711c6642387188e73096c3c94407836e1ce2098c407026110e621c93e6925b0f0c496521b87924b5a90cc41b26652afe0148abe86430c849da51e9803e0012175c05905d5227621b889ca2b318548ac4e9b88123a6a8c8c63b24dd447e031921a959f055c567433b836e0d24992833aa0831084926921306b52e5e21d8b969b7707cc5764b9d886a10c42178b9c833f0d544998352826310440984117822e067a276c7b10921047608e877f11ee14d42768647208236ea87ac57f06ad4346314862b143936ee6dd9182a0833ff48cb4fe3a03628ea7ecc5eb0bea14da776c0110016031a719c6bd0cd1388628a8eec9b7742ac2514d6184b609347904b8b88c21232276c11d0c864d347f184ec944b4a5c2c547b18cba12ba276c78509d91eb681c830689db0474321934d0efe14dc27685e10116191c43489f50f621eb493d8d612652171a4fac4231039173e1f683e306a9005600a800f019504763bf811c851f188c40e4125a6ea43d208ec11d0c8e04942e7808b144904a62f585f50a610476092808b0c8e04743c282fd208104763c28125023a27d404586470c3621a41828417124e42ac25181290b6e06b49be831712cd04c620a8b8a823b04940458647023a3f6430c84e721561e14098411d824a190c4fa808b1076434420b885f088e42241828303023a47641478a988f5f3a2c0e08e32851f2acc523828f15690c661138e20823b047407285c30b6a1ebc0bd411d801e0c6408e937c8f5f03a432181b9062e36ec29892c1094a0e443f286610f5d43ae0f989fea1a304947f1c08b0c8e3f8a848c421223d410630d88688947191c25149f5824a022c32389f5078e3f8e43487850c353f662e78a25860621a24fac469024a42ac9864701837243422e7c7270c3504963808303024908669268fd4824b1c0420f82190116191c4348727024a139c30f935d0b9e14743d8803b09210496323808b10d204947f189d4824b1c0417b83010f0e191c04588690e4e107c10c864301c217442e38ff124a60f648e283ef21224104064803b024a12a44fa8a251fb200147c7824f04b636fa7ecc53d1fb1424607280e1042626140cf80169c131a3439b4d0ba6ea4422380cd0b1c120864323909110be494c4a583c9130a06b40b085c6833f156c0cf41518e020542848c647011621a41828e08a08717fc2fe8a929c13342c704885f060e03a47f1d25312953f664fb81f514fd382668582190116191c43486471c12) (ReplayFast.packedGroup 6 0x12f4026869304921fec3fb80410936264c674449ba7ee1a54916404187f60ddc9fb869305ca01f43fd87f709921acc4c993f70d2a09241f583f9008228a466482b309362f3c63c81930a2a49246254c79897a47ea5e7c01b003a312a24dcd6d0936324228ac4bd179e34f2020c4bd27ee1a54349804101ea06742c084930a2a34ec69e88a50cde31b403182ea8a2b12f48ae896d220a35b43b39249200a318428a8d5e89930ddc1fd84bd27ee1a541728249099225646b98bcfa2c244124acc6930ff61fdc4c944c9897a092490f43fb86ee1a4c13882e50ff61fdc613899300b24fdc349804104e209241f583f9187e19bc264878b091e15842c08c1b14520cc466483010566477460a83fb228a310a1fdc6b3187a25441fd44c980b212c44098c33188628f43598c3c86ef4fdc349827105ca1ff42fa83ff0bd60fcc2f183f906ee309c61790af0d6a0e446218c3d06c6254413883eb07f250142658c1b0f1615fc61f8a29066233241808ba686ef4fdc17282490fee25645e784c919b634a402582b5231214546908c55098a006c1bb44c9979e13241724c1f86c629da264c5eb0d26178c3fe85f507fe42bc1f583f9280a132c3c5857f1452332415a8ce50992000a5e7c2e512b21a4c3fe85f507fe0fac2f583f30bc60fe45e790af07225014265878b0afe28a4664830105fe2ee45f0839d17952f3e336824905ca25649fb869500fa336c02589b91a5e2f3c4b68feb045e0d7c3fc85a90fd12f3e9fb86950cda26e469786b3252234aa4dcd17923d925669fb875f111e256466d8d29009619b43b08d2b0d6634bc40984b10f1616042bf8c8512c234b24acd3f70d261ff42fa83ff0bd6178c85786b512b235bc3b0800292b34fdc35a89591ab6339c336804b102612c43c594050afe32444b08d6c92b31d843b38d388993323c4b08d5e85cb09c41248c2b05ca33c49fb84c919ea1abc35a8cfd1a0626e44ac897112764fdc3578cfd0d260104265848f09e233e4262854892b34fdc3578cfd0da6131467c44c9899209cc67e44c985ca33c49fb82711856335c0258249097a13248634887803601e2264c6950ebe223c6808839233d0b9666b84c919ea09cc67e867104e230ac25b86a900960924172875f111e34043b68cf889931ff43fd84c919fa1a1c9d144c999ae01f41388c2b110e341c35382490986256435a8d0309923f4c4dcc75f0ec2223c68044c98986008402584c912e925661388c2b004209243fe87fb0cd21a341088d01179e25bc81791b119f1221e3fd87f90ecb16bc24fc6b90fc901f613882490ff60fcc3fc83f9071e09cc03e8c2b19ae33f464e869d0eca341c4ac8c1f19e2221c24f934719e9221e3fd87f91fa61d7c44789b9110e340224fc69d009625b44ba8feb214645b42c9849f028a14a260fd3f70d66340c2f585e30ffa17d41ff8693215e33d41398cfd04921fec3fb8c791a0a307c10593dc98f319bc51e8cf8983f33241f587f707f249842bf93ee92b3130c25e8cf119ea1ae49fb476584e201f46158cd7009632741398cfd04920fac1fc917b11a63fac8b6896d12b21d9425884c3097a33c467a9405199243d43c547659e0234149308c81003a1d924acc27300fa33f466b8249193a45ec7f5896d0d3a09c461582b512b234042629148979f1fec3fb84c31e024f74682495984e601f467e8cd7049232748bd8feb12da2334817869d04e230ac15a82b31a0231443d08bcf097a33d44ac92911a052f3e3368cd7193a45ec7f5896d0f861a7464986cd12b2221e3b08d028f43006c336928c8e83140423c407d84e609243a0888700fa3384652804b23da0634469916d0f42344c010807b1233130469a47a1849209cc67091ed11a645b40c687a119920c9448c49938afe1eda3d0c27319c2012c12482b31326316a03ec74107f20fcc1c7807d0f42223c5e78c9919ca0d943b08bca979f1e844478699110e092402591ed11a63fac8b6896d252232a40c68919064a2f3c2948d16979f223c1248cc90566317c4c9c01b00e91e8644382490ebe0c043d086d3096213142618cdd1a1e1e2c66483251232063463c47a192da25cc4ba8feb11ea45b48f68c9900920d940c683b30a520c946648cd880fb1d0444383f907e60e3c124807d06020c143d08c9919ce0d943bf8bcf19d91e864c98699009647b44d48feb0962131426184bd12da1b2c33587a1064a24640c68ca28f431ff43fd87a1199219a435a8d1880fb264c4478c1f0cda32a403e8ce4983f1a64365896d1fd6307c26291ed1956339a60fcc1f0096204a60fcc9906ca2f2a4c9c6990ebe223c4c98ce51932339c336876d0092063465586cf12da25d4851916d00ae14a460f4cab898612f460fc95919b5264e3af888f0d32012c8748feb12da01f46558ca9233e1db426184bd12b23282447c7fd0fee223a03ec04b21d2234c8b6818d00fa063448c8325009643a4469916d0a5212c426284bd0f42256468c878b280a15fc648889b1ad9256635a93f71a1d1e863e185eb0be216c4686878b0ac216042bf87a0910f09cc1388249186e309c60f869d110e264c4a88c3d0d6a30bc4ac8595281d264e124917b1fd625b402a869d04e226a436584b10ce219bc6168c3f0afe1e2a4a8c7fd0fee1d7c3b08c3b111f0ad49bc4887849209c49fb8c2d122612fc619474184e6))) (q (ReplayFast.packedGroup 6 0x1b0c02085b516aa0dec5ab8c4b0aca2d445e790bb1a912f3e02087fd0ff61fdc118868d18b619a436a872e96af010427d8b5f0aca357c71991b51a9d0dee11485b516aa1b0c1bd93a9179e312a5aac7fb0fee4ff22dac22902062a0c36185e30be2162c7e985eb0bea125429885eb0ff617d43fe80410d86125434885b505ca14cc0a7804107e61fe41fc910516de2dfc3e187cd07222d2a2dac5b50b662d3c5aa86690a822d5c3a58530a20b1a443fe87f7220a451615a8736a20b1fe46a487d100053f4e2b0802b0ce211ec681d02f12de4ea2630c69b0eda3f4a625c0411abe08c4630492389f22d8a114cc4b1506248c114910518ae010401e91451a0634e28a2c04101f944160208231218e34e287ac6d50cd1431e54184950d8601043fb8ad705661a1c26f8b5b169e1c3c59942299246312c01e8a83008208a462b82b302fb086c0be907182420332114c923189608a469c85011add1d060138740845301041144923989635bc27c84fb20e2248a85dc68700822b5c62f5071807a01043438ad7008203f462f492392461b0c54849239506125426f81a709f6010401e808f008a248c784c2b302f9248e4918c5a9c6712540944c4b990e312c6b7ca8300822d8a625c04109f213ec6478231189535b6356849e9a0714045b14ce7832601ea664c7fb0ff21aec1bf87e6995b4f9c34d91a6995741f409c4ca983461732649c7fd0ff20b849984c91807a48ba50acd0104ba30ea362c25123d91b0e25886c5142a414c3618c91097612dc6874c91986612cc61646c38d8a12c450a90530d8630bc68684c11a41285650a84b1008217ac541809b27ee1e2c35586e90e52464a541c0410bea178c28c82310a2d285650a86c50d8601f603e8c36942b1b143618c8491a3234461784b5185927762518a1513b927ee98689dd150607c44fd4c85a17630cc25e8d208d8b1b1402d85eb0d8617d429949198bd617d429d47e19a4a344c2598d348d8b12c402087e08d8712c402086c50fc61b0a362c91918f212c43628d1318fb414c4bcc0410bea178c0fd934b0a391b1648c84b1098a1b144bc82551a1e1a4c4a88cdc92f3343c9fb86b51a764fdc34a804112f24a445bb4979a0a613c4020809b052625bc4bc8c7d0e2b1bbc3b0871498fb01045bbc1fb1a711b1648c84b11a1e1e2c2bf93fe8d87246463c84b1008230dc616809b20a631f4362866d0d8630ec3948b7698fb2464616869327ee1ad461e85eb0bc61ff42fa83ff215e310c258878b0ac24fdc34a804111420c942bf8c3f0f1a1ea44c689630dde07ec61d4919923212fc26184b1186601043f14919808231e448c8c3709621f8a63cc6870415305e816928b19992f3e8108d14945333f46788d0519021db492249a9804246c24a8c7fd0ff638ca388c97920e21c42020c261008122962d4888f8ff61fe435d87e4808309bc02048138ff61fe440948398ff61fe49a348138d721efe2d287e48f4319c426191e68ecb130c68742e58ff61fdc172449ba04202d2172c34b27b9083648c8d1280fb1efc692404184e6126c02082e500fa09243fe87fb0ff21e843b286690cd61a34348820d1a92353c40985af0fc9204e67083f30fee0fe41c88d530d4e0d8c8f6878d11522f345c387050cb51d9613980410f424fdc6708271049234949f68765093f1fec3fc87e50fce16341af849e8f43126c020827319c2012c172807d04921fe434a865d0eca1ae435985a90fd20d7c11788d322da1e8462d801b04e2092403c807509624fb40c994108f43352c692824900720acc11187a118de22943dfc4bb1a691e86159803907d6178c031809f043244a23b2c04104e6338417283f307f20e4460f8d528a530bfc433451597820e945e8449f9e12438a24dc04104e209cc61b43fb8b521f92105c7fd0ff64e8a020c2e500fa09c412480410416309c616869d0ce20fec617849b0002014460b849f0d9625442968c3c893f1a744b7902f04e2127c35a8c3d12a230cc13882491fee426c60a84f1099300e41599108893f1ff43fd86690d1a30ec8d88c32893709c41fd8c2f0d3a09243fd87f9093625b47f590e9045e310c1af93f8893709c41fd8c2f00d619c434e82490b4e126c62188130d9612c44a88f0b1879126e3fd87f9093d0fee12493bc84170104124820b009a248c25e869b04d20fec3694269897a013441c420b80820b9403e824904163364025826923da3fac4b6849b098a343a24dc69d13520fee8cf875f111e345a134cd0d0ff61fe468e83fb0b5e1ae43a2866b0fde12c41af82688417092403e82e50416126c26186710a2a45b44ba80b509911456124807d05ca082c24d84c90096065429444c98ff61fe466d876519d5126e261867107e60fe43e1869907221b3c4b7896d205e3fac8f68cdb19d201ac68a8c7d0b4e0d4607a819d02f5082e2618671004209243fe87fb0fee1a4424d86990d9e25bc4b68975205e3fac8b691e708f247b42b084f10f7e083c10583510e6e31f467281930f4201ec62680472212319224dc691098619c43fe85f50ff60ffc2f585e30fee132433490af0d2a1b3c4b78975205e45b48f3849b0ac20d443df44c9898619c43fd87f719b602d44b7902f23ce15843db449b99d6325402581930a510fee3fe85f507fe17ac2f18d1d215e34321bbc7fb0fee1eda020c37707f6) (q (ReplayFast.packedGroup 6 0x2d412a8c3300c2069213ac21d042e31e469a86710d8601041fe85f507f217c46438d15205e25bc4cb80b51a760954619852d05660184055845b23ed087663c8d350d3a19c436180410ffa17d43fd83ff0bd6178c8578c910cd2350464386b50f1a34547ef8d3a813b00ac6908c791a6a343c36180410ffa17d43fd83ff0bd6178c3488951215e19a434a86b51a761d841728d4119ba19c41f983f919f20e44129836313722d142698c3280ef343c0158d2118f234d43388a830d8601041f587f707f201dc62b837b1a7214043a0902f12de027469e8691113e09d410e871312a22d9459a938b19ba1c2c8028c328caf09741298c33210633721bdc7fd0fee382204ecd0f0fee14045fc8d0f0ce21d04817896f132e34ec28088011a8a2e44385877f17ed01de0158d2118f234d46878a830d8601041188039227a34e410f83250d2234f404e8349190e159468a8077122e264432a83778e121c2c5c8409d8056348463c8d35008200e410f86911a7a19741188d391a1e19c454186c30fee02745be87fb0ff20ddc3df8d4086ef3c043c6869912da02ce0598b350e06258a059c70512c501de3388d150dda40bc32b91e480572a0c03b802b18ae12542fa85eb12e902760208039043e44f41f583f919f24d9412e8c3320e23c22015ca8300561f1c03b83771a6a1254059849f013a34e4338869b0d8601042fa85eb0e8240bc4b7837b0b3a0d2467c825319ba265c37f8d3a86f719c43a0902f12de140469e85e30fee17c4643858b0aca2e3c5fa870b0d91027614987c700ee0ddc69a86710d8634e404e8d3b0dde1d841598c570a0240ac3a0409d80ee027405bc2b318ad027603b8d3905261f1c1bb8d350ce200ac24a86c3008217d42f580270a021d0448a86ff112a337412a8253186633e41bd8c6d013a02da059c6710d8601042fa85eb0d22127c56b8d3918ae14043a0891512f609d414987151a761bfc66e825504a602ca13ac6910082087c10e803319f2097461940b3986609d467c4077808238cc059807686771ff43fb87750e5d01de3e3807709f213ec19d875f15061b0c020849f1a92317c56b84c90d2231cc656817c86772a0c24a85f50bd6235c4ba8c5e80ef38cc3e38a8300ee0cec46b8d490cee1b0c6498ce10f9213244b98c5a867701dc7198a83092a1b0c02087fd0ff60fac3fb87f907f20cec5f484df00661f24173837b00b61d74047865d0b86069c9338220867738cc03b8c931506235c01584950bea17ac3b68ce504aa094c61d8d0106f614ca03bc9251c6600ac5418495008217d42f586ff145201dc19d84c9189a09541298c1506f6314219dc04107fa0fcc6328c4904a60acc634913d0676033203bc4950bea17ac03b4a29892a17d42f58c5b12eb00e415991090a6524963af8e330f8e125436180410bea17ac4b586ff124a3524670867712e747d43a049258f8e1b0c492496b9506127a492c69b0ce24b1a491c2b31e12086c7fe80cc91af1ff43fb93ba8f8f38cc3e38d130d0e22963fe87fb0d5619a23e4c4950bea44523e3cd0f15061b0c34d87c718d605f44928975093e462c68b449f8ffa1fdc24f47c78056125402087c919e2094c3e347c980561254020837b185a09543e3ccd9029e04a21bdc033035625aa0bec05323bd00ae01580410f8e314c1188d1706f6320c01e8a83056605f486347c780560ddc689804106f6320c44f8d1b007a343c54184950fee03f468b84ff0eda2d945b088011a3e1dfc094437b80562a0c3fe87f706f6345c24fc68d22890dee0158d0f15061b0c02087f706f62d6c5a7870f09fe2ccc1598c5286f700ac1bb8d130d361b0c68784950082137c1bd865d0d221f1c68e87c9093e33623e4cd1b1a2619b43b686cd12e623d408188d7114a4bbc5148c9f06be0cc40c383b28f8f00ac1bb8d130cda1a6c3618d0f0eda1b344b68a83092a01042fa85eb0fee1fe42da8e3319b21bfe0a7853286f70ddc0158d130cda1a6c3618d0f0eda1b344b68a8300821ff43fd87f70ff20dec68e8e330b6a435c66c45b5a1463fac2c990e30f921f344b18b810e062d9a1bdc02b06ee344c3368d0f0ffa1fec33486bb0d66336451e8d1886ef1a1c24a82298ffa1fec33480578d5604a2015ca8300820dec49185b50d0e0dec33b822900562a0c36180410dfe0ddc2b0847b05ca244448d8cf9214622443e38c33006613748b591071946015c6a047c7809a339a37fc1030ffa1fec2f187f70be2162c69e8b590aca2d8c5b687090cd21b545b445b586f608a4015810315061b0c02085e30fee17c42da86910b161bfc34d87c71a7a15945b68b5f0e123fd23e3d1b12042318237fcd351a9e13e42b28b5e8b6b0dec33b822900562a0c36180410ffa1fec3fb87f90b6a2d4469a84f916ca2d9c23c8b610dfe19a448887630d2a3fac6a5896321ae1acc6708d530f8e164a5a8c5b506f62a0c0208b5109f21db45b04b5186f619dc361804115ae315c68187408b6b0dec33b822900561b0c3fd87f70ebe16d434d86cd1fea25bc2b08565205e46c45a845b58ebe0dec33b822900562a0c24a86c300821fec69a84f9169e11e426f8915006625ec10f829323e2417c6a5437b84522a0c36180410ffa1fec3fb837b1a721a34397875f0b6a34d434d8ff50ac215945a8c7b71a7916d63fe87fb21ea2d621bdc2291506) (ReplayFast.packedGroup 6 0x22462ca8f6690d7251449847e3996616546bb47c98a861f1e1728f308f7f185c92c47a98c6e20c23d2c86722851d762f185eb0c9d1d0622788368e2b4b3c99947138c8a1c0a37fc4430dfd1c461dc90688e0b18a4798470390aa229a37fc3b924851b560da84008d9310fc87e46c38892408a35bc70d20291a4625c84c51bad042e303854f02163ed233ac99506a519669f188e68caf23449f645b5951e150496d4577897a37622a4c725204d151e1dc846a8993188c2149027115a1c9c653449f90be1c9c90041d1885207421bdc41706f511ee22a83d888ef102472e445b881e403469b437b862e0ee41ab434b862e0ee4221838e83530d6c0d483548677347c2598d4485cb41fc3244275888e415a12fc67d065e23144c887a484a318d42fc422989864c8a10ec4c50ce2008423c87d700f1055632e86630e6501e602384c500f102de33986cc816b104c3858601101102764eb93b28137079c0f88ac080ef1bcc9d5872e80af00b423d40418c2a4b32015c0570056010469e402b92b200aa020c0770056010445083eb07f21e741ab8581013901de02b802b00821a4c36187fd0ff601dc86b809b1a7602d44cb8b76816b015c020802b11420d2c69e809b27ee01dc35d8d410cde1e34192896f21e21ea42b0809c813700ac9fb80770d62026a03bc077008200ac450834b0452026c020802b03f6015c9fb869511420c9436187f70ff234f466e8c7d12f234e46a0866f0f1a13642658379186634842b082550f5216d44c6409b80ae34d203bc02b00ae4fdc3568d3500564fdc3598041005607ec9a580571142026c3fb87f919ba34ec63e89791a721d8426c83791866170c2df825500ee21945b98b7b16f220fc6a240578056015c26c8c7c81671cec094409d92f20de202bc09d00ae00ac0208c7d03f6132c694409d80ae00ac9fb8041269607ec61d8c5f013a34040598d5b249228541288d490d623392059cd0118760fcc1fc86ab0d6e1acc6a48ce50722000c12e9268813b015c0158041269607ec62f801b18fa4fdc34a86c309ae352404e8d5b0d6e339412a90be813b010401581fb00ae1a4c6488c8f2696317c0c7825e80af00ac9fb8057005625e41bc8c7d0b7e02cc3fb87f910ca027455640b3808200ac450934b12f20de48488c7d01360c0c2df85c313f5015e63c8056813b1db43b78d5680ef424418189fa805701040158077258201b422d4077813a00ac63c80b300ee1b0c05a8d1319c2008433b84f9009611e448a891b1276224403c825119fa1fdc3fc85470a92191c3af876f1aae11a443540b5813a02cc03b8a830d8601043fe87f70ff21db433680b519b2095480280b712da0b147f58d6f09fe314c56b84c90cba1a446358d1b0a2634643ae877f1a3e200451840b580ee02743b6802b01661b0c4d4902f12de40148c58699102633aa04ec02b18f202cc36187fd0ff625ac68b8d49004202746ad86b50cd21a446af80b519ca1a7412a804b253502d64b5802b013a356c020837a813b25ac015809d19ca0104960873b06fd02764b58077013a345c27d8c5f005631e46a480b300422a0c361825502aa1324639409d950611dc0158c7915060b94059802100ee426c817896f12d619c410e86c3013a02d4672409d8ce2087401586c312a21a446af8f010139087601580b300ee2a0c361804104aa127c672881300da3bac0018d5b0d321d9c364402b950600ac10e849f1a5108760158d0d043a349403b80b300de137c54186c3008217d42f584f913522d3c817825512de336c37f89971a550876059802b1a1a008403b86c30d0e09d4694867709f211e448a897b043a0a4c19d88a51a550cee3b191f0843b00ac686807704ea34a427c80b300421b0c33b847912223fac34380410ffa1fec2bb86690d5a1ac410e8d2f19b634b4362834b19e902ce05982298d0e31e41144275805631e4686868700ee2a0c36180410ffa1fec3fc823111ae0cec62a87811a5613ec69886690d5a1b545f68d2e816701dc01586c3016634346178d2512d634a427c876d0cae315483c8f0681672a0c0598275093e30ea32bc033150601042f1892289371ad43344477893e345a172c49f1a9102ce36182e50165116e775837f85be3f62172c4d3152102ce172807715061b0c02087fd0ff630dc61e8c2d0cda1db435a84f90cd21a4461f845b182a0dfc8c5896f12da40bc8788d1508ee306c388865906f6309c159913d064a0d243d28c2b04a602ca1bfc37f186d116e3b6866d1e0e40bc4b786c906ff1a74613837b80da3baa172c0770d8609d461b8c2d0d2e0dec60a82e51e0d0dee39d8a8309923f62172d02f12de462a13ac04109a61f8a10ec6950d561ab46958d2f0dde1e344b141a580ba19d205bc2550096267204ec813000501de5418077093e34e203bc0771a1e00ac6908c791a6a19c436182e5013a33e40158d2118f234d403b8d0f0ce21b0c3fe87f90d6a195c05b875f0eba0acc1708c5719ba126c3a040b780ee00ac6908c791a6a027467c86571a1e19c436180b70da502760158d2118f234d404e8d3d1a1e1b0c02081a519ba40b4036837f1a8208747758d3a843b1a643c686710dde265c10bd1ef12dd06960158d21013a34f403b8d0f043a085c0d2827485cb34ec05b8996834b31e469a86710d8601040d280b792de40bc3a080b6834b)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1b40788d57049e096c6768c472106333435e81df204903c6036896b192e09240158cd307d6178c1fc85f10d5e458c6ba835b0666044468f858b0aca2eda036c7fd0ff603c40ba8d570d5e01b20bac0f1008a2a446a284c5188e018401a81ab045503c66a281af1a3e204c6bb8c130ffa1fc43fb87f9047a318c10e8b5b16ba08e45a784f709f213cc6b582bb23121cdc39a817516662b1c34487791aae406c6598d751ae226d43c68f01104623f44b680f10ac616442a842399a8a06bc11e8c63043a00ac6698d1f0cfe00b44098d770ffa17d42f187f709e2145c6a382bb02ea40bc6ab896f0d32456c780875f270635d210ec239188e06bc0158cd31a3e19fc01688131aee0114131827b19da355c35383b509e208748ad8c750ece14b46b843b5902635dc022826319da1a9c13d8d57035e347c3fb83b509f235ac15d9189158e244c65943b58056334c33f802d0fee20bc5f5915b05261d7c38587351ad508f66a28d1f0bea178c05684fb0a322a3211cc1af1a3e01142fa85e300c206ac6a282791302318c28c9206835f347c0d78d57097e35120d7cd1f035e311c2608d44835f1abc68f80450056334c1f585e307f217c4030827f23ae458c64b835b1aea162c51b409584f20252088c7fd0ff601b63428668808b34240d78c47008a01b46ab81110d9e00ac11c8cd2822335dc0368d57008a06bc6238d090056334c11e8d31022234240158cd3188e095c676828124d108f63398257003e12f439c913117820e848604111822201b46ab8045035e311c68486bd12a22b1c3478cb31a3e0d942618bc0822301b46ab80451a1200ac66981af188e095c1f583f91aea0d541978bb117522d0425e8365050234c419e8cb280db01140368ba51aed01b668486bb008a06bc01587fd0ff60fac1fc867506aa2ec45d4836306ca33b465986b1158e19a46988685281501160d78c47008a355c036823d1a6225440158cd31a12007c12b835f076a04446ba868f1a3e13562618a90876b01b411e8d310d7a06bc6238d09031a2b1c659404580da08f469886bd008a0fcc1fc8585158e0e4a11ec06d0ffa1fec11e8d570d6219a413383b4847b00ac66981af188e342411cc1950e7101b61af8d090056334c0d78c4704ae007c1f987f907f233b41c8838f0e8a34c42c988cd209e2dd46ba84d50b52081c3e886731aad0116684802b19a606bc6238257003e0fcc3fc83f9008a0d7c11c806d19da0e3c0b9806b1a62164c466904f16ea35d43e884d52732355a036c0451a1200ac66981af188e095c00f87fd0ff608dc036823d1a6219a41da8d57097a1a6c85f43b59a1200ac66981af188e095c1f583f90d061a142418d7528160cbc59d423987e60fe41c8806907250116684802b19a606bc62382570ffa1fec2f585f1008a01b40348d3119660ed46bb85b106ca16545a48bbf0472502c25e86690d0a355a1dac7fb0ff24d0a022c0451aee0ed4367c8391a610ed66768d090056334c0d78c4704ae17d42f584950d520ed446990e51966018c29943b599da1aa40228d771a1200ac66981af188e095c00f87fb0ff241443678d7516ea22fc7f583b521ca32cc03185a918ea1fbc16586b31ae11b3e3fb87f926da46dc5d285611a3e1e846ab404599da0114684802b19a606bc6238257003e0d8c87488cd209e2dd46ba895900d634c436791ca92b334240158cd3035e311c12b801f19da011487488d322da32cc455c18d00e91b3e8db940a87f71fec1f987f907f20e441c786ad07f519d601587fb07d61fdc1fc86748d7700ac66987fb0fee0c94197939d1ae919d63418675273919ee1b18ba889ab00ac66987f7064a0cbc1968d750cf6325a19ec6bd158d0666018805d03320242175c65d0fc906be684802b19a60fcc1fc84d5035e4c1c6ab867305d635dc34c86cf12de413c4558c97067a33b41c8836317810cf602f833c85d735143fe87fb05d633b480190830d7619a463189591ae21a2c34b87671fee347a175c02b19a619cc34e86cf12de25b48278feb115645cc64b8cb301ea01743a2819905d634c20d7c4d51a1200ac669827d035e33b41258ced1a1225e4698897b1ada35da4bdc3f307f21f0c1c890a0835f400c0d7895892f334241f983f913321f6465983931aee0d945a244d59a8a34240158cd30bea0fcc2f183f909aa33b4125897904fa25ec68f84b31a6226643ec817519660e4c6bb8d6b0a2e0d9427c8b4692f7351426a897904fa34240158cd319da092c3428d090056334c1f583f307f2228c8c08abb220e0d4c9ae8cb3072635dc1b28b3892f333b4684802b19a60fac1f983f91aae12e425f8d311a3e1f648c08d77072235d41aa8363065e2ea226acd4507e60fe4841826509aa355c25c84bf1a62347c55d8c1689ab17d42f584d492d700ac669896b1a124c1c12b824b188e33b4018900092d709240158cd30ffa1fec4b58c4704b609346ab8ced0d6219a434289759a3e35144b9c4c1152125ae2fa85eb13b60eda4accd6b1a8a00ac66983fd0bea0fac2f1851d18c60b0c27f8297171924c607c900b07c63f52492c1b90c2e466c84449238e9a317248dc3f507ce0d4a48bc7f70ff2219a488c2010539235e60e8d8b03063672468cacb16820eac5a648ad95822b240f38ab8914b38849df881c9143003c8a7489f8f1e4eda44ac4031ec5) (ReplayFast.packedGroup 6 0x92c94a40d38056308c61583eb07f240fc33a826706aa30fc61383fb065e2e9433d8c4280fb012c022878700da1ff43fb903f0492099c48b83fb0cea0bfc5d2807d01a634146748d731abe0d8c53a8a790e1628e2069c3fb0cea05d401583f907d60d54069820d1a0d034e00f802b07f20fac33a8355041a335c67c80d3193a26641458cf4841b0cbc5344175805632f465c8c1f19a103c601580f1197a333c1988c7a81e342e41978333190101f634087810e61012e0158ccb00da33f40ba8c3704ae007c0788ce10096083403e82691aa643a4466904f16ea353c69a84c10472344a134c7fb07e61fe41fc87450d720e3c3f3420d80da05d40788ce100560a0467e8ccb186e095c1f983f912f6354c1068745194a0e3c5dd420d80da33f40ba80f119c200ac6658c3704ae012c00f8d25032a47e2078ca91186e03c403e820d12a233f4652818d009200ac665801f04ae1a3c6a78b75118e45b403a40f1867a00ac6658c37003e33f412b87f71a4a013403e8269030201ec444902f209e2dd46a7827f1a2619fc07891e684ff00ac3fd83eb0fee0fe4499868f06a61ee2134c07d186e09a401583eb07f20b7413f893306aa00fc2c0813884ff00ac6658cfd07d60fe41a9827e85bb00ac6658cfd07d64b9407a827f95a6322a134c6571521077e6b487d7110d05d603681df02ea1f4c0158ccb19fa33841258e61001e00c401a8c8b1a26194445f8feb04d24be42d48d5321d201640288d25135e31ba134ccfd0056332c670824b07e60fe41af83910b261d14692417583be00ac665806d19fa0fac1f983f9194a05d4192835506a624cc0188d13222619fc016838f19c2092c02a8207117e3fac87489571aa620e4692417583be00ac665806d19fa05d4197832d1a9e322c01880910062004c2c1813882eb077c036826904ca420c0ba4269994a33f41f983f9071e338411ec36103162b420efc1a1008a01b469a802b199633f42fa83eb0bd60fcc2f183f9211208f43c2877f1a923f640ef8031006a00bc1a98c8b1faa344c28b8c5b065a070427c8af483bf352469a802b199617d42f1805b25660c0417d910d18b614740ef423d80da17ac1f99089152208f46898035194a34d40158ccb19fa17d41f585e307f2069c8c0835319163f546a78029065a09a469285330056332c95982dd049233849ad8b7484d332940378cfd07e61fdc3fc83f9092a1f642638d53072624a449583651fc226b458b8bad174e2eac57988e70ec64b0a11ecca50056332c67e83eb07e60fe4236821d0fb2069c6a9839306a6322c1b2832d14bd01b60368a9083bf13fc059c297147d01b603681df00560fac1fc80b3199634d467091bf00fa30dc40984c1049a007c6a98d1301a608e46528d4f0346169c85e8c8b06b6063c19989d0842f085c26284bf1859085e3b28c328167077c036804508d2085c66e8111098a12fc4098c2719b208e40594217808a11a411e802b0bd60fcc3fb87f90d3a085c0028d3b0ce6093c433875f0f0a1b2c69c896f12da413c7f588cf18ae46fc6428c330a26012c00f852118da08bc10382c500ce44341af8325259e0f3a10bc06d042e204c8df807c842f011423484bf098a12e410b8d1d188634bc11c8268842f01143fc84690fee219c3c284bf098a0e6c01585f50bc6085c3ce82390a2e345c6168cbf04f2093c5a68b7f16fa2d8c21a84fd08ed08e63fd87f70d1e264a10bc04500da077c3fc84690fee219c3c2823d047202cc10b8c3e81670fcc1fc8279035609a41e980b30439085e3c6869d005630f46118c3b049e1bbc10b929084d300ac1f583f904f201840d583b721b908f6234877f122d08e601586730cde333a0efc04503be1dfc649421da8061f820efc26302eb05d4094407d990a01f20bac37f258104466708cdb0972337205bc69b016d03c61038561157901b6036804481672aec1cc406d84f640fa02bc6a900b221f2022c045022225d4623404580ae09240788d5700da01140158cd30bd6178c2f88685220e2fc43588ced049a311c55d81ab10e1015e059804500da34c40788d5700ae077c0788d5700da34c402b833b0d0a17ac3fc85f1220e35dc0ba8cb30b6216545b840b380ae03c46ab806d1a6202cc356821d17e20cea059c05700da34c42f585f1016616c410e833b02eb2aec0ba421d80da34c402b80f1043a355a115d339117d02ce059805716de03c46ab806d1a62087602281df84fe05d662384bb1a8902ce02b80f11aae01b469880450056334c2c680b319da077c6bb85950f9a05d4659859304fe068c466940b209e473485e8d75157e325a0efc7fb0ff206be35687e482eb03c46ab806d1a62015c6a2812909661aac5f88d1e816716342c7888f0fc5015e0788d57008a015c8e48cec80af01140788d5704f603c46ab80b31ae21aac0ba858d00da34c40158cd30ffa1fec3fb87f916b62d748b186691aea19ac3428d1f00ae23342c9835f0f9a1fbc6bb40b380da02ca0bac06d025205d40788d5700da34c4022802b19a61ff43fd85eb0fee17c4355827b16b6458c3348d750cd61a1468f8057123e438c676858f199216c202bc02d205e413c02b87a3040d05d60788d57008a09ec5a940f180da34c40888c47097a00ac66980f10ce609a48984111a37e0112078c0450056334c12d91bf188d01b60158cd30bea)) (q (ReplayFast.packedGroup 6 0x41924cacfdd0619131e212889901763f5405f84c693271e8c85b498d891a122c00587b0930300d4030809092f7045499d49798c2e109444c82391fa925d631c896b8c2e193a4acc70925850cf6227833c92ab105c86f49518c824b8a499c61d025a162a498c95511a124ae3938851204d24a649483a1074a2eba494cad5073a2b72491c0671791247e30a881c9233092c8744135806e4ebc09a49178c7205b48444913880a1172003c64309ce188495788f907e60fac84480071fa923e60db89310bf10e6620d839891a710a456246f38892107430f86f2919b109487b42f187da0bc2461c63520dd0cce19990e1040d015602a91d4917b331440c48b594fe27dc0f38a10915b07240e583e311571774844489b8c3e4e9a443c4d3068921f631a914309a24402438c61720e9036e01480da907310fc7f448318afa1732417c6110b99022e0458bb2904749944118f2b049a37f2411c25b049e370a166c22705990b4e14282d2902b0fc42f68836902718045618d36900b107c1a747fd8e764c423f8d0cf0bf11fb630f881c8713084c909438387120e0c20047e7901a13d21dbc1a1076d1f8e8da80028fc3197424746d389621b4a05bc4bd016d03be25d90be81b703bc06d47df8aaa41623e0c70f0f810a3e214828e8fb71a0c34088148faf003c005817a8fa713fc33c88cf11864df204dc8ad0fa62bac04d8b048fa707940f58aee8f7306e449142ad80560ab2088c621022108a625f82288bcf0e8495c40238bce008a382c8430e0915464288550834b00c40d2471188861c420bec4b902f919fe33f93248f4318c4915471d8e3a43b205ac84901690a5614b82948f374c7491a42cf87b60b3a3c0c41d22b11d9620588048e7345a497947319dea2e2a10cc421043113a61fb84e88e2f0b7c9d245f3889e4ee214cc3d70531008e2f9802287930f2496947038c7a1bee20e84490de51be618f879a8de721540ba8702867b214c19e46cf8fee4f02229c45308011aee31690148d3b068c1e9469990ae2eca33dc63724ad19d620f82c28cd30c5419c46578c5220a20e8c62303a1194641e8f308bd30c5436445d9916a22f22e9c56d15b5164625f915a87bb26cc4db88df110a4e5c1ee845c8b1f04fc1b645638ac6163c74184c11cf9163e25b84bb1cfd158e6c78d8d096636422a8c7170aa220dc2ee85e920620f9c37d455187c60fbc81885e10df514863ef837e8a2f4ed451f8a450e1229220c9c5171b463ab40c98e628a2f145c6c8818d1ce5145e0c381851b990326008800b019113f62238639263a4dcc67d81b90fee1074671886108d645d436a44f78a0a17642b444f388a23bfa263c45106c9126e75288fe82eb05d441a43b58836185c1c583b51fa9126632184819fca4c7464d43fb8fbe1f6c33443b7a5f2003c90543b5a6e608e467d40c58c461cb40628db08733111c9e143938c6e216c224883486ff18f441843658c723bfc0039088867b18dc30a883502ea20da15fc7570ea619a20efc4c103bd0ab615682bf080101d6023819500e909a65ba878d117e2e543ea423d8972151449b91de8473027c01b8006843b3f941f190f6842f185431c84291faa0e2c9418eff2112027c00341758d66174c81841518de6126a088c48101821462078c7eb069e1f9203ec03b1c42124c347881c80930124455407b85764422036c049030a03bc0a8807a809716040ce9066808b0114036804b04d22a4403e86c1005617d41f585eb07e61fe41fc8111043a1d1456385a70722197435a8537135e0a0410b86f906a608e40788b3902ea2d0c59f84c50f9a350210ec11107e60fe41c78839043a08e411e8d41097e347211ec239047a0fcc1fc838f00fa1fdca038365097e33e419e8ca286cb501c11c83f307f20e3c03e87f719e2327c19ec05503162d2c47c8ad9067a0c942e087ba847b337425f8cd8843b04441f983f9071e20e410e8cd719d6337464c84c506ca309c030823c843b04441f983f9071e20e403e86c1043a085c030823d280e2f1c683423d80560fe41f5835507e60e3c52f922501e1087601583f907d60d541f9838f1072087411e940714be03c401f85810272004c9128281169508f601583f907d60d546838cb1072608f210ec02b07f20fcc1c78839043a0a040d6858106fd0e4e0158d0719a20cbc6b9437f80560fe41f583550fee2d045be8b4b16d6501c3d18d72843b00ac1fc83eb06aa069c0788a68841b3a7c28e848c822300ac1fc83eb190a1b0410e918106aa00d408885eb07e617c4905838f06fe16c41c981a7041a03c425c8ba919ea34bc1b28ca0872700ac1fc83eb190a1b0410e918106aa17342c0820d01e212e456a8cf5031632821bfc7fb0ff21f9c3f4837f0cba0cf485985b701310dfe3f387e90cba16cc859433d8fee1fe443283050fd90b867fc8a7c84d32a44170804500da012c13486c1190a0fcc1fc805f04ca095c55d821c85c30114036826905c20b7c48c433b8a9e0b763038fb484ff00d4246426987f233342d283f30d7a2b1c1c98499182e1fdc3fc82f905f6219a12bd205072608fa03dc01f009201ea03ec02b04ae01f465e4257805609641298cb8841b34f467c8ca31136321a03ec259049e335a025c04500961e1c03e80d384fa1ba203ec04b008a01b403e80d282eb310c0158c2318560fcc1fc8c270722) (q (ReplayFast.packedGroup 6 0x1f7a05bc25b016d1ec626787b09213133c4c045f180b645ba011c5f100450a563f9829487bb10141ee45918ce2164243dc6331249205e4258cf2827b10a409e45df81a220e2211c431086a29721fdc8510aa2108c43d927b0bbe205c38f927d07f648c243dc42324f6206223ac709279511ce23a847310f5088e14282228bb3101485345d188122422111c41103620c542ec421d83da2c7a095c42102560722055cfe507de02ac10e41d1844600f401c81d082a3445c0a8443b887630f20f1d1c503c505962e8863b230644cc5fb93112596440c03185ef02c9151e221854698532ad44218aac83c730a499781e2987b10fc5274c2d91ee162a615cab10a822a72572cae910862b92613cae7107e2ba2611cdfb1da606147494c1f9656210c59844a18d52128260ec32f264d1bae33086ea83c730a497681e2983718ec9ab4c17800a305c12c824b1e41305e7a5824f1e2d305632e91d298274cdc0e44bf9a7b2249c09c419b8aa6066a5fbc5f526220112101c02b08320a941014bf5950e21345594757950e213c55645218eae14825f8cbe510862f825f7c16906452fb620f900697d716248c74be98bbe42a25e2cbc518412f3e82f84a920dd085610a82be8e63122c3478730978f49fc9144bc58b5246f25e0c0351e092eb62a18aac94bf148c34f49619f763d547948fbd1d2625846fd458983764daa083c58913f227640838a6488a71fe41438452944725744d68bac9443297c5118a2094bf0ea41d18a5e977f414c3428c10977710947ea4ba9a102203c0e44929975224a45de4ba992522ea25dbc17302d6005a5d4cad907562ea25d7cbaf17c61e8c5ea4bb195022a2469b8a60975b2acc5d5ca691a6e2a825d3caa115661e8c534433f87ea0cfa5d2d2b50e5d15de7c782290aee3d9a5cbc435087e2e5a055c5e1015505964bf85b082b705940ad479581761e525cac72b0f7923365fc8bef08de2ff20cdc4250bbe156c4668fd5017e04e208bc19b03d2045c4ff4b6d844e0da208bc11705ea2db20cdc19b14312e460f78a8682b7056c00b4117822e20ec5b683031aca2e3e559884915592de6597884916552dde55a883f15652d3e50b81ed13bd274650481ed139d045e0cd811701d517764e881ed1415045e5b6842519de2d3c5bb8ffd24a604841e3811722fa177c2ee80bb002e05940d6805f00c20d2c2d893ef07da0c6c8ff90f922052dde52c8b6d16ee359c55a8fdd16da2ddc24f8b790b7a16d25bcc19b16da28645bb8cef1fba127c31590430f8e2ab25bbcb6d19de2a845598a6916ee3f745bc8b8da3322a625bcc19b143218ac4094b7786062db60cd8a37a5622a1a0cdcb6d16ee28e451b883b06062de40cd8b8b94ea2e0655b8849156129d641f8843155d28de51c8ab3196a18fc4f08447211205a413a9279146e26e47ee92af017e4e54081830315422e045348a750baa0b725c0ca6f0742298a53ac3a11026150453a4b7b8f462b825bcca3704e92dde5bb8669a7d62a1a1d0c3a10cd12bd6514931b26564abc0b7927f21de2bd251bca29146d288e1ce8a2296ef2db44468b7387b20fb493a816101c24cec4bd922896db2db45b8c57b150d2db665a82e2835f0c7c0d74b698026002c09c4b67806232aa5b2c64324664b7a264c85d09912d8e11983c3276d2d869a98fe696bf06748324af988a2085a452c013095d1d2627390970e911e5e392828f0a9210a40db861f0fee36c427386431fce425c2b9868f20be229457c90928f2b02fc00b4715a496047c38a901e8b0f1e542c34385870a1e5c9c042d1844e0b425aec617111a109461c8fd5002225ea446c425111912163fc86450fbe12124c5d13513152d6e1e5830a96af2a348144b55a02e34da49fc0bb0bbe4cec2bc810090f721ec49f4ad38c864f3c3108007201e2b4c10e4b53854a0ac42004b51888e4bfc5a7c11f017e4e525a4c09918211ce60bd873901ea3bea5a3c7fb20d5131e30b84c6968b109448b4b438ada416259fcd5d1d3e412259dc85b26e92ce62278b3590ae4ab2599c80f21023bea58bc421122d2be6858811c95eb13bc99640f1a35203c2579d31f23b52bbe98c811c828305045e24aeb88aa1fdc0dc841d0e26215465d82ed23d6308256bd1c5047e01a486944eb89d6005a48bc61707163f5401b844d122e027c77f48aba6363ff48be81210bbe02ec2bc88ab07da040499d4715817625ea24fc623093d13f631c8447083a218438a84fc95ab184c6124399888e1fdc321839911a63f92569c0bd0af12b4642d9036959344842968af8958b1a3c24547dd889e1f748304ac1837217e22a8c7470aa112162428487057e27ec8f94abd8146005a437c64110dd078e31f927f03c52ae63568a8f95061b8a041c083203e2a3605e80c1002d2a0e3418681051d28fe0e683e307b1266e31f85530c3a06dc0ee8fe5043a49fc1f9899a947b0a1441c400781c2001a096c4ef025928e631f8275088e407c925823921111bee31186fa946f4c6c957486f906a41843a6886e9213242480d4a298ab605a408c908a8df7190437d4a15888e4bfa4fdd0590aae4aba4edc12d11e126e620d8447090101f6214862300fa074401f8af109261a2c14747b180c21ec4858486ba37a407c92582391c351416282886b0ad126be98986e09353386c2969186933b00ec7f74997a4fe) (ReplayFast.packedGroup 6 0x14da1d1c3a315b1172e88d8c70851b0f9c14691ce89330c5c1ad447586f20b0a239c4270e561a0c40e43a192622b721b9c1b7084a114a199c60b08e90c8633e8332859f1f0c167421d888e166210ac9bf03b72204804412b953207dc095883b042a08740ed837306424cd41d04373a61a076e10e81b9042a04ac41d844706421fdc20e90eb243235948138cdf2496407c941868922121ccc0ed86f708020dcc07b43bf93922c0a190c215171e04aa10ec321189a0efc37d821c877f085409581ed16f10c86095821503da307a10ac12b107608545d989d5267a0852166c1450f9a4022144c9ab1dba26c210ac215025620ec5bb90eb04824b142148623036e1fdc2239219077e0d3446991cf203e0f4486980a1238d0856095883b042a1c9c81381f306062bf210acb77025707dc095417b87724822095c17b059a2a1c095864502ca191c10a89b90b950856144862702ca04ac10a81f3140227ac40d8541267a27f2166c1ed02f62c7c0f6812b02ca11245728321189a0b34313933d16261c6446843218256313437d816502562b9431381ed267a1772166c85506990a260b28aa6842b191422a931d237a386c0dc87f9083a1c4c69382ed0da905ee09585ff02ca07b40bd8289261a42ac98d8aa7141e2a0431384550c8a386c8de931d10d604fc544808b150a1504384864912b625744a389ad1f0e200c3e1879d255e03848908321042a4102144c17b03da04ac0b2930d084a2a9c5308a0f08aa191443584811512042c540417b83da04ac3fc816508920a240bd90eb036e4c6c50c8645237a4c748b4924d24260adc9ca417b8606106422481ed02f6359c5538627160217720bdc303083211240f681f30bfe2a9c4f789f113fa279c3138145062a15040dc8645237a4c74324817b12b603ec4748453059a11cc17f89e8851304ac0f6849921d606dc98d880514320a2451a449982560c0c20c844903da17fc0b290eb1ace2a9c31385dd0c8a120424c8a230c9117762ff8b4f0bba286c2a08ac307bd11ce21b8472949b0a9448d4a3582da46f2482c6b301e104ae0fb812a90f340e45284299853221e2095ca8702562ad22ccd28316ca492a239c3a716d904ae87581ed025611cc1cc824088e7127c941924b08e6111c5b244738c5217fc50b85410c92256c7f0870505ea2822095c165154e090459684730a2e293485589050a8216645578c3f148a40e409589b30826295c0569054920b18a42ff864912b625747f089ad187e1c1481c8905146911ce1208b6302ca2a9c577847313792bbe58884470c864c7420d83b9060a2bbc90c4b6382ca2a9c20d8241088e2c02596c165154e090431485ff06062cb4855931b0b32192417a8b628b33111c3148541153e190c2a7934d2112038409f816d179624043e6859896c742ac20d81b712b625747f089431202293c1dc83172432304c101810306aa1e749358a550e0a2a7a596c165154e09041818a4d888e106c31485ff0932192481c8a4c8933150424c8aae949b256c7f08a4d14b61c145574a4d92ba26b44ad8fe1165a295c1ef8a4c965b1c1424cca670216126454f4a4f97961c145274b11920229da580cab314d2042c24c8aa095d31bfc388806902ed11ce4d69363156503ce0798472905b20b45de4ae583da2ca253ad283221e492a0b2c165207203aa51cc589241928ce588870f165927461198280939f3f8c54448d190362cba38cc541165519a641d90370743191c5f88719109e3032171c8d1075a44ea13ac5411035059654c8a5913c219a40b282e30e062acc3348165022e0b8c38180eb267a18f44dc8a470a2e2e3c2248275082649e45568aa114ee1ff460d83a1015a04ac53447fd8a821424470904a82cb2a643fe8a5d0ffa059433489d1139e312c08b8629059a295c51a8a391086241640d8a5a8ffb059433487fd120a09d406889e5022e277c38289c111ca0b4c4e649058ffa2ba43fe816515ca18a43fe8165022e27345198b4e8ffb19a45808165120a28e43fe8b810cd2059458089050ffa18fc4dc827524f228e42238117156e30f46158517154a29ec4da8509074202b4535812b18351ff651c8a75087e18a413a8a390836045c28b91b30bc21ff42a08c008ffb045c3148aaf187e29144d58fe1103620a43fe85b4920b2d8c61345098bfe24d44828508984f07b45984b6383da05945b1884316552d8e31481ed02ca045c5a78a33140d2c060b2866916022794334816516022b943148117139a28cc4ef4b0183e607b4576827501a2045c4fe89eb14061cfc42182850c5220e2519c5410d6d27264218b0082cb059452c42cd83e627b20b2c66902ca03ac51c82e282cb2784334816504ea034493c811703e62ddc4ff841b23660c142f08c5114f6292c61e8a33086e0a1416689aa82cb045c1208c2702ca128a120c1ed143105964f18241139219a420d81b70c8e273480d89ab1fc2239c646873b0f86059430e91b316c5314621f8ab30c52291c80d881b13563f84414873b26224762626c1ed1b75312e2a08a5691e70a144794c49887e1fd49f047038c461c0a623d1d123f930fe557901b148930f655b901b14952c56384870d16292d8e9b89024930320f49f2497b823e25ea23ac84b08e905468a98150890b06e4242433f883e0cfa4aac44b16c524c622c8930924b110c4aa47df8ff6)))) (q (q (ReplayFast.packedGroup 6 0x2aca05acb91014a45540e980eb064a191c16b80b50b1a04849ca92391ffa0f1c85581d3253e14e430d851f035a221c2e3461b878e0c14082453983a60b5c090939524724a7c20b88650e6a145c1778e5f0a3e426216bc3c7082e0be417e853905ad0d362248d2710aa0f1c1a684a28bbf053419440a5814a151e92991548a8740e458f453990d20bf4432451fa2fa48e400a939102fd11f6273847c89d72b344e9423b85be08ec27544858c76139c5f5443d8c8644e2203c0690489023e02f808e851f188c383828e877f0224075431ba49a0722176c6610cba1fba169c4170a8d0a863fc86410a71052e595884f163d02d655382d314b202240a580b5079213c40b2935106362ddc0f489ff063613c40b2812122fa02b420b84f102ca0f1c9a881e9022e0bb43fa843d03662acc1508a4685db10f40d98a03149604848be8285015a0bb218dc1e909e2059492989fe816b0c6c0f4843d036613c40b283c7082e045c20383bf24a604848be8b8b015a02d45588aaf148a1fd415043bf877e27f44f5857b1405101e4ff84f102ca0f1c6938b8f022e10f40d98417024245f405680b5155e29143f982a1850a0a8205ac117156602d4523431b89e205941e381170636285c2038d2716f2286c4f389591366281c46f8820880f307c50b854121a2281c35b8a1c863713c40b2917d015a494c08b8b2f162602d450b42a18542406a176cab7187a1fcc150c4130e1e0a820a5c3c902962a6491c915482970f240b2862b05a6105c52c80890c8e045c17692a303da2774814814b139a278c31080bd050a3f5410c831b13ca20fc31d84e709562c1c89c873b0bbd0fee9428db085db045c0b2862b0c8e0fec0f689dd13be27344f286212156101c14288430e7e086441c80d105d90fee08b81650c8e18f437981ed13ba277c4e689e3205202b405a43c98112286218dc4170ff2112442c863d114e311c23540b5850a262c05a42a1935626cc41988df06264a8415042d385a6022418d81ef16510c6e5eb82d397220b4c044831b0792211c24283fb16610f2618d83c914b202240fa851f15da05945918117084204840e480ad0e562c4a28fcb2f1e32494c0b24485963e213459743c981120f22202c0ad08090f264ea923912950dbe38584130da90c8e208870d01621ff218dc089163d0bb631d921685a72a9c08b830c84eb212413a42bf9896294a155c601016a150c56142579ffa178c09081b7078e105c221831716a64822123c257069502260448a5884271cfc51e4089811229a2107c7990645047632e8246818b190c20d8953000e4d32045ce1b0c8a115485682ed1fae4482044c08b011211540dc864708f6083c20f80c5078e49b48ff82ff1c3646f469388ab107604fc50a898504264a9452683530f3a04743da91a906260afc89087c3156629dc4ff8a2f10ea10dc11389ab11d20dba08ec64522be4684344912117da149c08e420f8112022c3228455018a105c1e3926d23fe176470d92e710b20c2c50a8985041e021c1e4921b05020c6c9899387144e170c3db41c183823a32062c0c5150d022e044808b13c2105c0f989ff08aa1fe49e1812a82bf121428f411d8c4a13a2045c0890c8e022c08b930d1c36038422a8645263a46f420f87f910d642ac98d924d10de4b8495792d1223e07248d093ef055640cc567408b81160c32044c797018a2a1c55a844723fe191c0448865088e32d455383c7155a1c144df89c111022394321934521123f9453b813f01a21f341698f87148e186c5504089888e47fc1e383050f0a1e1c0af8ad7142a04740448035006600bc28d8a2f23b2305a30dc7b30c360ad496e489d971a19223cbc0c505b22a1c4f0844702562bcc4ff460f8f9a29da2bdc6290e7e1c344c34405880a4d62062ca5914d2183c06292530af5031630792810f2e031444547979f921e5c445c12b13c1220e01791288c1f15ec0fb860f11562782307c45917ea4fac91c917d015a2acc523872b15310ca63e6890111163e1a193caa5120229c218ecb470abd035e205843d01ad0a6e0dc87f908aa033c6108e1b113a46f20e2c60f0fe6102c058829b203626ac4da88331106071214dc70f01624dec80d429582b20c7212cc40f2169035e142870b0fe60964193829501ad09663f988d906524dfc14d424384b236dc78782551de10196960824300ca14d24f8c00f001605fa476cdd1031e39da44ec2ed27b5096612c824f04b6371212ccf2d049a37fa129c89d04a609641258f2a84a73c341298eee913b3d5c77b824f1e35205603581768bdb480c61645e581ea43620bac5e50bda05d440a44759dea11d20adc63b02b616c2166c62d0599214607b92108dc70ee418b84830dc64aac3568710904b31244de4821882246b22eccaeb1c350b3e3fa8fe111c620cc167882487c310142ec41d18852188c82681d0825b04b42be436b862a1fd444e83e1104223b41b545218372386c22a8c21019e42b448243fb90a214841fd471f8e3e1ef2486c4351219272618a839d27a507e643681f8820b0c5c08249b98a7e491a498c6231ffa3f3c0fcd02703f2337a485c359101a4272468c633100920762d483929037218484348058c2a218432748038e7e11bc7bb472b8e1e406c86289b28e4f149c8904719a2a6157a2ecc5d920951b5639f86588bb3242c2ec45dd9246) (q (ReplayFast.packedGroup 6 0x58642a816081072ab40388253061201b4925901f143229a408a808303f20f2c69383cb081618ac0d98ab514b211042bd86c915320c4c18a8a8d14ee058c2218e3e83f30c2c041c25306121bec129830900e2056c0368a1914d2074404185bd154d020e17c901f015a492c08a9283145e2ad42ef8a770782020c54c8b8d0e1a1424470891081072a34041823b27be2ae4608415b9522094c184806d00e207e41508a1914d218ac20d8ab31756204c4d591d91fc218849e79029017a4cf47ea8ab50206045464682dd06762a343e1854d154e12ac0ad42a183f201b450c862b155a0aac55941f984a60c24036924b203e040c05681f905424a8c54c42a194322eb4191862b2496040c80f80ad03f2045494185fd0c92256c7f0864715322ab455a8a8d0542239c52c873b231e139c92f85c68647191c38185c6861301b48cb42d7943607a450042bf941607a44f742bda7d206b2150c6290f922a42111c54f203626ac3f991c104450a76086833a851f2f542378bd084a72a1c0f7808a8447264c80d41f98bfe14f423781c512ba19242eb85d50a090716497894309ed0706217929682470f0c4e8408b943201b609181c5267a01b450a8127011633bc2ec85c30b6a0702091c1c508aa19143fc806d037201c49ea93a112a207e451f861d1fe2386c98e812325fe3f5c8d080e10076449c49985ef229a42bc93741f9838a11549ea8951274201c42158e1b01d211541ec84550ff206e48de926d02ae07e20e0c735019a27fc28b81c11c69022e11181c50372191403687df207632ec22a87f900e249b430c82a10612022c2338400844701b40e286192076170c3dc830c83f34e143ac9340838b01b40e285b7154d07160e2822303f201b40e683e319de3f3c321934501e64224129813f14ee0c541ce836c84eb422418a839d0b1d094e53f89cf262e29b20e2c22303f201b409180ad19de3f3c5258a9d156e2a2c39581c484472b4c0fcca47156a03cc4ff81f9036224044de8c4903ff40e452c41f9a68a29da0e2d03914b905865ad846a82630e7c30441218806094a036c12100da21ac23d926d15a604c4553862701e640e45fe8bf302c24cf45208275153d058652a8a7114822a041ce85d0826304840368ad3237a055c09f8e1b24da115423d886b20720224553862702624abc08f8161267a4e5405681c5171a204a0e2ca9b1492145c557840b0ff90586323886f0f863e1c4a4894f135a23bc69b8a89121e29e2098c627011204fc098933d17420afc409413181121154323886f0f863e1c4a489ad1a6e296a036caa10242074c0388647156a18a481c8089026207145538cb502c249e43dd886916e6047c456803b007200bc0d683cd04922acc3d188131d3a3b947c68f151c1e130403641c581124d1453b8901137a26b469b8ab28263048409888d324ea407c2148623239e028c925811525061fdc0dc80710c8e190c1cc932b0e0e0a3c00c81f919be1ddc901413195a60486098812124da07fc52090390112088c0d881f5152629c452a8a81050a10dc2ec81c51545088e4fc81ff824211ec0989039011227fc0fa810d154e153c16e81ff0bb2296c54d8a4906464cf455741ff811204342a782dd147629fc5448a5127420c8c542412180e2048452089f9036207d45328a81196a2a9c81c81fe824304c44ff9345024232d45538447156a190c844813f065229da090c1f500e2048451d8a6114fe1fd432190391fe229445368b970445094e1ce890c820b041458141318c062a844ff813103ea11ec553854f150e176481c8089021a0b74559413182622a820ffca55268a2a945388825064d04c614e89ff0362094c0988cb5154e153c81c8089021a0b745248ab714b64d140ff8a78826307d40d8807102422ec451d8a6102622a243fa89ab021a0b742a78aa724f24af45368b9711e62942129c1f500e2187c9518725024228ec530903914a210fc12986570e764dbc7f393532691094e0d889bd04a631242a78a6d24f22a9a14ec9ff03ea06c4038829d148229945528a81153e32d45539039268a29543b28a70853b27fc0fa81b100e20a7415e8cb5154e153c81c93450112043416e8a49155e2adc52d876514f10af60908bb1150a2a2431489ab1fc2194443c429da68a27fc14e81f5036201c40908a3b14c22a143148411057a2a9c93c92bd14da17a452842bd8c5201c4530861f0a9e094c7988878853b32d422381b900e21fdc30f841d2072190c50a84e7201617e4006855f041e199c15e4253821a26f4459894311f610342b484e1015a11b428c41ff98924c12038c0710bfa094c0ff829d215627640f68a12853b094c25181ff864a07fc129c0710bf63ff430141ffa0720efa090ca0303ea2a2a082c7cd15f501c619280f300e22862079d039011102d60a6854f0fe618ac0d985410e12192428485db12b625744da84e509c622e44a3892f213e429421c8f870b2e26e428383d70f3e1bb43e7805301e501c60f78a8703a601c407540a589be171a038c07122aa42ac5504071816a0f1c20b80a50ac245540db812103fe0c5c082834f24124fbc130807083ff455491c8121272a4e4405680b526a2029428b8735036e158422483c70ff20b5c5238413101226cc46f829d03fe0a7c1ac8ffb082e0a0c142840114b20be48af8245270e094c51742d7814a) (ReplayFast.packedGroup 6 0x17c036807d03d20f22036c05f00da01f681c814a80db017c067806d150e0c0c0a58097155a033c03682ff022e2a9c9a28a59145e04c453b405f93fe2a1c02f80eb01e6278202fc9ff02be2a1c09380cf00da2a1c02f807d0606033c0368fdd207a045c5538627011230ac0528a97142208ec54985df137a29bc4d682571a6e298a052c0cf00da3f740448c2b207a045c55386270c02150454f8a170a9e06cc2ef80a503f101f6543807d019e056a03ec0cf00da3f7402f8117154e189c300808900fa2a5c172823a80fb033c036903d00be045c55386270112296403e8a9f154a1c2480a407d80be033c036903d018a29645438117154e189c300864912b63f8405a8651039201f205ac0cf00be01b408b8aa7150e18040448ab1143a29ac12b917d016a089a062c0cf00da045c55386270112103c0b28a9f154a260452a40a58fe634dc3d1828880bf017c0528a0100be029406780c5254604340ad89c6818b017c57e80a5814a03140f6821d01e6278a10ec1ed019e2d4403641ed819e286c0f689e302b70c0c03640c5951202960678a87093e4a8c036888a80bf025c4ff805f014a056c4f1810d03da031450d415b955e18a4067815b024e45c454d8a5b0a821f1a052ca8900bf2a1c10e80eb019e01b40ad8cef00be0bd4067806d022e2a9c821862900fa270c49a889c80fb033c4808a4e80bf033c0368cef022e407c92581150f2a056c03e92530fee06dc044864708860bd41e082ff02c61e4c15b9277063e2a3c3f283952582017c0524227811229ea0fbc7f7147107ce273910a83df06dc3a881ee824f033c09341ef8c76172407381ee82573f9c23e8487025507be837862109ce2fdc2c484a90bf22a342ac83fa8257011404140f3818a043204bcab50113025c0448a36812f04ac079408ba31e025c3ad808a82cb189c067881282bf033c055806c82b7033c7ee806c8257057c095808910d628da07cc0f9027104ae044812b03ee2a1a095c089019e191c095815b0c02103c0f781f3084a3f740b289d5154e191422a91bd090204fc5bd88071356251c43787c31f0e2b820f9c089261907be0ad840f02560c94044815f03e607bc0558a1883e73f7421281cd019e045c55386270c021fcc5d78807135626c44da8945126a19240558a8114fe153c24d81b3141d057e0448b7082b704ac573815f03de07d40ad8a1a82bf0224544415b81562802044c0892072022406780eb024f0bd4036408982be022409388550892056c20e933d0ff20d3415f8d6519be409c925901f06160abc9e2939a82bf049c37d89ff064a049c42a844902b610740a5871318421acc69391bd1c360a6c1c08387022e2324367917525ad049e0af8127021a07cc06289fe82bf0904093c9e1064e04ac0558a59064e4cf4095808924da28548de813f196a2a9c17f8aad019e180c559840f13fe28bc53b829d062a10dc113839f15420da447589ad07be201c9618a990f3a1bf4061812702bd0c9e075812b232e4cf45598aad1432033c08b8cef1fba0dd4553862715322e34550881314d2095c8be8a77016b02b405a41f99796072612b8a66829707a450c412b819e01b44f040cf839204ac0fc80cf029619a404441c986520c9c0fc81c9163e04ae095832983f24b12095c83b206e0cdc09583288117022c178433797ea07e619b81f918510cde1a78329069a033c41d8336869f07e45c74337a71a02220fcc1f9019e0bf41e441f9865207e417e812b8a8e04aa194c0cf14d107e699e8b768393033c41d92c90111033e0fc80cf185102ae0e4811512f602ac00887948393223497f83ed084a072449f8fd48157190c08f811512f64abc05541f983f2033c96241f9819e07e45bb89e1254604320fcc329083620ec17780cf16ee409c925901f093e0c1437e8103015a07e45234329819e4b141948303148d0ca6194810d13c20cdc20e883b05de102c17e80cf14b227fc14281b103d22864999839b07962ad421d8a7706d628ba194c83b066e226c951894b167a35641944337819e2dda194c61f0c860b6e9aa874882ef183c55a413d80ba05da067c13d0eae04f43fc83251076112416d81b91842033c35991bd1c360e1c5c7841d1a4e0a6c2009175022e41b496b42db90760ca416d8d65232d0b6e224883b0652056c20e87f9064a349c19b91970c46337c8138fd5203e1a2407b84010dee470c16d82f90d860f443c78cef0f790cde20e883b0c8e0bbc37d89dc86532e3c09ed33d10762ecc5fa8551064a20ec46589d51296337c09e8fcf24ed0c9e41d8bb325610c8e3fa87f3181d0c867d982971c6d080618a82850402089c1cf8cb7066d0c4e22b8850841f083c5f243098af2077216bc6f90be50aae2018f8882631cfc18a8130854320f41b74253901e11d2111c4170dc5083e2c6882c8117223c04540838c86020a0e0c403038105d60158b5282b70fa40ba412b864a0efa07fc0ff041d04360c0812a81170fd41c24083837227ea038c7fb117900a6014832080db022c0f4806d04a633bc4ff406d948e2a840ad85bd04a604340418aa70c4e01c42fe806d156629a419d8813020643543108a190366088c54c410d81062a9c036807114d20b5c19d810d13fd08ee54e865114a5020e129807101060c24534901f10be107492582ef204e1bf40568103060a07e6517833514ed))) (q (ReplayFast.packedGroup 6 0x2f9448089bd135a0f7c9ba8bd28117020403e8089011602ac5e68121181d02ae00c8af9014b025c59881211639025e53b89c91569022e040807d011200641078be3177a2f9457c8fcf0c5a240458f8bd5137e05340ed4081811217040448637249e01f430b8019156602040458aa11a6e26dc442903903822c72045caa1086618bc0d987f30ff206dc2a787a30c0e34dc4d588ff09c217e407f837314ee2ab4523839d102d0206044807d249e2acc3f986370c2e00640db8bd50a9e181c69b89ab0a8622e45de81b30c5e10e447f80d109c21e9a03ec0890c2e00640db89d70896022c2e080810ffe219c3dd807d012e2cc4593862d086a34dc22d89ab07360ea47f08b0b1052209c11982f30e761f0c1c882f126ea0f948d9409795422ad4219862f03661fcc2c6854f0f46181c69b8d75135626dc7f088ff110a323427088950f8628bc31a892d12aa3ffa03ec0890116170404087ff0f76219c5d78be117aa01f45c4870b1f9a4dd439a40818112275c50c80a501160224040809715410206040901f15650206559808b0102022204bc54f086618bc0d980190896185c2c681b7084a0a1c61c8fdd168e004c179855f156a2acc3fb87f5153228bc3028895012e241a052c0890b82022c00c808917c62f943fb84292496407c0818115014a02060e88081062102964eb8b1f17aa153c31781b30896185c2c681b7050e3f745a38bd30abe181405289410b8a0a3c2b440a58fea025e47f84e104a1020600c858d125a0f0c04b8a8d01021c8c9ef81af0245025e00c892d08521fdc22586170b1a06dc14691cf168e028c861408b8112275c50c80890c6e185c327808901162a1c31780a5003216345238aad01560f941f385c108662eac55089ab08b622e41d48097145d02ae385862f036618dc3fc80190896185c2c681b7071607347ea80ad154204542a787a30c0e3a6c40584e105060c742fc40a58112493c5594097889608cc1e18dad071e0e4409f8ae32026075a045c089003216340db8425187222342298013011501b602f8b928033022492a8a69003201b404485c1173d006604487bf0032022404b80a5016a01b44eb80aa816b0ed434c830c815734dc4d58ba3262a2e6a036c019012e022405580d700da03ac2e080b481d7275c2e08bff02422f0a036c09701ae029400c808913ae1efc2a7861705ba34dc4d988df08624f5c22d806d170d035e00c808901ae0ed42e08bd481af006404489d7076a163404b80ab041e1fa4052854f00be0c943ff85610f761e8c0df818103a607f445d902f15a617145998f8b0f46185c1da830d228620ec3c287871f720b740018fc5021e46c205ac84117fd02ae1da869901560c32052c0ab0031025e00c80890c2e025c5598429249602f458c91b316bd025e044801916ba00641da830c80db040c19684050395006650c80890b8200640368097156a210431781b301121fcc1928bab154226ac4d8854f0f46181c7f0894511fe18d447384e10e762c1c91e856a812f2864044887100da022430b80190b8210cc0d98aad15422964425854f08b60b7406b81031776291a036ca8701122834036407d8c2e10947ea81031fba2f4c384825880db022400c806d141e282450b8cef21ce284c50e862d0ca220f45aa406d94b2022400c8a8721ce33bc317806d1fba2ab455a8aa1148e181c150406d881e2ab455a89811531006655980891f862acc52c806d01122864214838b08b2025c03e87f50c5e06cc925811508520e2c0568fcf08621fdc201883b155a3cc44de89c5110a429c05a8a471fba30e400c812114ed00660b187f50c5e06cc20183250b1a3cc44e189c515322a8444286050a9e0aac85388fd145e0e6c31a84e1046e496c00c4097a49610a41c587f708b206dc04b80a519be409c9278312814b214c55a409788520cf455a406d950e01b404b8a0d0149025e20d901f2496217c182849f015a040c81382ef0dfa025c506805f166e2e0c19a8b98812f492c20d885f05de337c07b87f7036e407c81382af080210b418292a3093e4e4411f8a0d00be492c20d885f05de407c24f90270dfa040c0568305012e2c3c58d83351611025e42f8cdf0f3a127c20d832525060c1410d82ef0366017c5218a73145a102c100406d81122a1c03680971566188486a8115205233bc40f858d036e1fdc07540c58f22157a04bca8701122acc1928861012d02f642e8548816b253414c407da79a409a036c07d017a01b460790290c42435408a8cef0b1a06dc3fb92a301d602d2036cfdd083601b422492a302c102f602f807d017a2f745f39085132902f602f807d0c4216340db87f7085203145ef8fcf0716492c05e81150992017c5ef80eb89ce18d42fc80cf8e322c1a062c05f249e2f6a036c05f00d9025e6778d650f01022602f8aa880fb017c03e8089012e031499e80ce818b106c0db87f7203e492c941885f0196337c17780a101ee10042248a0d0169025e02f80c500be025c7e18bde812f21c404b408986060222067ca0d1811022602f8089018b2f744388be68113017c58c892b17bd01f604480c500fa33bc19280cf0f0202d2067c85512610316044830c816b017c60340a580be301204bc05f17b50226543807d1ace2ad203ec05f156e01b68738aaa80bf01b49f5805e80db017c0fa89ff02be4ac402fc05f05b2) (q (ReplayFast.packedGroup 6 0xca695b8a18848f0c5c221824682f7105c0bd43238c2e3bec7ea930f00b6449218fcbb918161e8c5fd4313a37a018c70d42f1814a2a9a175c0511fd60a3a054c0a908010b86941863f133629d40ee40a7814e15f2164cc0d12be2f2a152c2a516f90afe0c48d94826f15f409b42a78cc20baa152cb6b0f462d02128c61309ce0942013c02709f6130494742898fee0a22147c6a322ed094e0418534825329440f889ec810704a422383e3014a020c8818fd505e1085e0c781891cd508066cc81831b55020e044812907c6020c01b838b007e00c42dc81d9089a115422380a50c7e14c42f785b10dd6094a0f1caad042e2a1a041c12907da080404181e28403022431f853b09de265a041c129089a115422380a50112230c31f80e503b24abc2dc855b012216c42d992510dd60a3c5148c7f079e24a45488201010640647e18ba6851f18fc09481d9255e156c2d88455089a022437580e50b72230c92880a50122111c129c2531f86406410082e084a70c7443382e10f0e08020f1c0e1178e4aba094c16f0252029404488c30c7e49e484485b9063e440c8a181e304a6218c178842116660f3c49482570f762a445d38f4509663cea12bc7bb174e3d42129c46710cd078e81c83e707ca06e408a86cf1f860c320b7c5b3011105a61e28352809f18440274129859205c409480a5011218fc29a91031fa203a418f90ad0b720c9c2d9825302d202640f1816f04ae08043c582b9145d095e15282b916b105be052846907a505a6052808902520b240b8816902de18fc7e88535063e16e488183270b6616a412980e9215a230c95782a7051e0aa418082ff04c6219c12b83ce851f0aa4180828f15590a9e1cd89e106020bfc43389290a2a2f6415f92230401094e461853501c20c8c07490ad13c241ec3c3903f05fe2ab416e82a6842f211455a41298252022446180a50c7e3bfc84485b901c20c8c18982170b66440c8a1825305fe40fc04c82af84022a4210bd1030112230c77f863f211203841918313042e06e420082af08d20c9e8a18088855f02244618eff0c7e42240708323263a11ac43180890b72029446185b3055e2a4454c8aad0e6a03344f0853f064e06540c8806d1d1a488c6f943278e6a145c11b43238c2e25e48e742af89162f6433082ae824f1a9c093431f8b52448218ed10322850c563dd8137020e2e9c73d42178112085c08a8313814a0bc64f082e5950e0b760f889fe85b33cd47a084b71b990afe4f0851507360afc987803312160c3215fc1910ac50ae61248b48856f2a1c1d28a7680e32064818807117290abe0b88bee85571c845e79284854f29f453f8a8b14a22a0429f8802854318c4328429f826e0f5473a429d9eae3d2c27f8e2685333b6c70181851d310a3e7a7828f1ebe1db47ac428f9e9e0a3c3b38f56851f1d8c7a7428d800a35849138dbe85131fe403e8044850f0f5417188d684eb107c24c42698b02179212cce751b1639c473c8e6d0ec20dc212bc6bf054d093626b86e884830f8c96a42298c2a11ca100c2010aee08a4348423f8956129c2e6423d8c62260211dcd8d1b2212fc6c94239a7e22d3206bc3af01ad08de79c8f4d09f638a2086c10d20a508ce34f92fa844f3d4c71684fb1e7908761ad831707a5086e1c48174840315dc10084c10966379a100cddb09763da20fec2b9174907e674f848d1fde1fb20fac5e1222107b61c188dc8273154c2ad813883d3216c2d141db88420e2c0558e1b047246f20ebc83d0215074631682151f4507362089073053d072e27386351c8e054429b41c98c262d846ae41c19dda3c2c72341b385f229620d7c65d26ed061e3098fe682db3b2c7a581871d15048e58a8b0d0e162c9208bca33164101b628b8ce3024601b4386811682cb4dd4044416187f200ac1a9415f876a02220adc787182105364768195032236520a5c24d03bd04fe70381951ec104c6226816d227d049e1b1878d04d21f5400089a31152246202fc05f0479048e02f8a948243017c2a5411f80be151208bc05f1805045646884fc821f137c086c5bf06f103fe0f58a18818318dc417864e813f027c9d640839e7649c47a8400792ea20ec31c8617036e139c5698007008a17345a1857d208e3f5406080832249001e56984e70c2e04440039065224a10f40358f031fa903de47c919107c6254c95740f392f246f2075c7cd074e3ad206bc3a714d902d6292869e8157185c82e40a58b76022204bcdff1f3a0a2c7d5408b811200642dd8aa68033006492a8088803329a400c883b0103421c044407d80fa02044258841181902065f0883d17c901f66058c0f108a2f8a00cc07d19de006404480811242040c559833b154102064908115023e1114430804112d241da03ec089003201f433d8081150e022c53b8ab5143218e422882748117006433d809681030064044807d13ae112c0408a871566022c0528d370b822c9a052c67b166210d420189b7110a11741d482fb1615022e04485c100320224225808115660294219862f036619ec1918aa11756153c3d18607135626c47f088ff128a20a47d186f10f8a1f2c04540a58cf62ad2045c75f058a17143a18a9112fa159c23891ee8103185c0db84291f9e2c6405e885d051a01c466f871f204d01f600c807d0102022c81c80a48117020404587ff10ce01f40448be1177a) (ReplayFast.packedGroup 6 0x1b6c2538aac89571f6400144a78dba0d4c54c80890d0a1a040c344a389460c6c1458ddc89473dac4b98de8825b06dc096421d843a0f5224bc4971baa3d5414582471e92263c7ae449f9af213fc6ca449d9b260e9c6c7449b848e35ec27f8dd08933126c24c8973076a373a24dcf351b9a13547a544999b92091c79b44979baa3cfc4b98f548907063c0c48e8b1cca0a2c2d38e84890301bc11d85a703123b2c4b98eba88fb0e944b98f9288f70e9476141cd8c2607346ae8b3f035e002c25788c288f311e418d828b1bc511e66f789731ee1107e20f8f951bee0e947bc44759caa075422944739f5225cc6fe4471876a13546f9446f92e63eb2235c0c7164502a605485f888b718d41a285350efe193a099c133069e354222bc00523d200b46ec441f883e3db41458dde883f25cc20f43bb87760d6221fc63904762f6421f92ce869f102c5b742af9ea6374c1458f46846f08dc1a782ae857f0afc0c781831b4d0afe15f8e6687cb0f9441a433589960cd425744539f222b1c76644518772105c18b848301621ba480c82670e21112e5be8b7f10822d3221fc10d091649443478ee8887b0d2c3a287108877185c04444399e6a0dcc7a044379bf60e947cc436f80ce0dba217d18f04a2230c2ae8754885b00bc959401980322a9a215cde1063637b2213cf7b1f2e0e946fc441f9bd60c6c6fb441d8b961d1c3a0440d8c6a10347859094881b18d489c908d21950c0e3ec830288172d2c3e68b7e85971bbc02886a3059646ba1e1c3c3126e0482195c18913c10c0e6668394850b169483041cda03a36c2058c2fd06060224431933d141a02c42e285bf083e0cac39d877919c6108467d8c2501a216e42fd8a59148e2784142840b14062a742958ab7154a04240e6440b954e18b421f912f11ca2704415840d05c10cae058808910c60cac43e87888657107c04480b10b7e0bf4195868b0926102c61284cb2205102e0058635099644ca195c7830656022405885c505fa0c14881853504763094981432b811202c42dc841f10c616fc2e28a0d06060c142108cfb26e604548ba875d0e360cac20584470372105c38085cf23fa36bc9b0432b8656107481a4421816202242e289e1141a4a1a20fc0b1011218d4506830305fa2b54273841f0ef2230c58384cb2091107e30981c91fce132c72340b18112218c9ba8089141a0c0c18280cd01621e0c5178421084e2a644f080730132107c2158dd909fe3772215c4fb0a0237ca20fc9e100e6026420f8d8109f235f2213c0b10efa022431a82fd060a41ec342848f0c22002c612898f226510863be808910c6450c18e88f70b76248a20fc09913c201cc6c240b181620c667e180888163022443180b10f120c0c8c4831913c2283418e8ac726e64a1a18cc0890c6a218c1819143100a0c7447b91890b764972058c0890ef2338c5598a990606291c3bc830301122834066870f063202c495f8e35048e3612058c70f019a38e405889fe8633022450683050631073638781cc883b1f5c20b870086330c6404c44119532291c3878ab2863310442dd83050631104643185c106064854206c2d3081729a45598a9913fe2a8445b8a4686332a9c99e8303019a4afc17e87e91b3629dc52c8177063228ba202c6b522950fee3428c7685df106417743eb8b660a921f3c3df155908d60de81bb04690f96482883687bf0efc51743838706284a1ecc08b06510f5e1d383731ef10f361539106879312c4366411f8962047a090c4b102410f162588478878712c424e43bf8d8e2a421dac4bf15210ea625e8a90874f12e454843a5896e2a421b9c4b515210c6e2598a908497125c5484247898a2a42075c14501d504ae30c812a800312e400042178772091a100c2170401049e125812680db1bf403642d7a2360b5a0fbc4d706e502f605e81f6855718ec1554169882e05a2171c42106350a3e0c082e280a301441474269833a09a21d1c5ad0b0d05861f58160873f0cec4fa42cf887e0b3a14dc52105350e6642b87a88713060c0c88eac870f185c77d803113490e160f589e0870727e40f38a8086f308ec2dc85b309150dd6031926286e727842e0907a859b278449087bf1202179c4df8881059a048a0e2c6050389048e534812f1541045e091811686df1abc05ac0b5095d02be05789ee86db2a1c1b5c3ab14d10b6654882e307aa026416c4369836e06e419bc337141e07944f940c592fe02d42b780c486c725fc05a92fa86a714fc548434f89fe41121a6c56515ed0cf62ab858a83372a440cd8bc90ac50cee30a808885831a2c8594001823e017c49c800105810b860bb8aa685b72acc55a8841150d08e611c80d707462b7211cc23915950b6616c92711b9212ec79942b7856e2782039c073152100a63c68028855f08dc71184f91c4908ee26f82ae818f11bc54840a18ada2fa201cc02b00720acc06381bd0142249209cc6330886106c4a989210c4206dc27382510b12464409c8b57077249ca07bc9751076011407b41f796321c9405c885d1136185431a82da838307246d881c11ac5073e27387f7039e1cb42138db11fce030c2b981f881ef18d430b81b703ee139c07b800683ef139c43d8006833708ec0cd8e7f098a3a020cdc4c309823a2a041c1b70c6a18543fb8af505c207dc0cd897f0a4e020a19bc1eb03e2279a19ac5b30919))))) (q (q (q (ReplayFast.packedGroup 6 0x193420b80d70772110c18b80b101120b4c43080390146008c17a82ff044617142df92d9042e446491080f5211e3c0c13481b909be03149c94023882e035c1dc8443062e02c404482d310c2216c01c80a30e6a145c004840100464e4c27180a9243a09cc13882612642043c07a85c503b22052054c211054e0b541854023862e105c221840105a6216c1dc8af10226036c32f82a70dfe0b5401182910c6a02a2089c0b10446099c3e8871081b70c5c20b844308020b4c43080b10772036c37f839105aa008c034830b04ca137c4bf85c51e05036e2df903281470ffc1fe802b06aa028c39a8517257e317a051c2c30d1207f201cc85b107602c418b84430772105c06480cd27621eac01c801721de0bd417f90f302f60d5405189250446085c95a8af10bc617ac02281a509be4b0438885af054e42ba06bc089124204bc550808924aa278406b8a991036036c0448a0d155a248408c925502be16e45538a191566050c166862f088220f453b8ae90f86085441340db81122834556852f015a2484081815f018e0d4c0e289bd143202245068aad06a6022440d80d7141a2ab429780ad156620f415087c114b20bd452340d78112439c55a40d5811249544f080d503d62a1a06ac0af143102fe25184b481770f5424c40af815e057c3d640af8112044c58c8425122e28bc0af8fdd0116278406b8899017602fc30b8fd506ca11541f983ef0c7202bc26383d305b60acc06a807324a237543c3849881ab245c0af83d301b6035c0dc85b901aa25d417081890f0e3ad40f68c108227057c263830e81b71fa456f86eb0b72441c60840d582be16e41e980b38fd20b846e940af8be206940ee4091812216cc3eb40758c26259202cc05900ea3e6c18d8fa880eb0ed41b98f9080b33dfc7b583a71ee9012634384a7000a09ec34286810d061b7432e80590092022202cc2491e9a3dd47d9802d04fa099c25a8df31e46125406a845280931a0434281870c6a0164341918d0d0e129c002827b0dba19ac124804919f233dc7a88f35098600b413e82671b9a3c5c4cc8ead01b639cc03a88bf1fd601547a985a5054e46843a0844f25fa0e3c29183f50afa0f945d3407599ee33e446782051c4a0a4c01b80cd272244240658617179213bc8c840498d021a140c3863500b21a0c34384a7000a19ac124827d04ce115c02488cf16ea081471b829312d60332024c687094e1a1422b80590dba0924463916d00ea37ec21b899900923b4a03ac6810d0a0164341918d094e01d47bc8801156501d645f8feb118a1a1434384a7000a1a0c36e8075064a0cbc196841f1bee3c9474789990d8a3b3c7dc818d0b0a2784009800b0b82022c09d4075932223d43408685030e0164341918d094e1b7432e824900ea200420f8df71e4a26647678361031a0eca03ac8cd0ac217042d9865513c237dc0c684b680b31a1c25386dd04f61a14341824900ea1254057827d098a22fc7f5805904ce12fa057c075092a1b7434284a704f6130a03ac65d0dba1a0c3408685094e09ec41d804501121934343800500ea061c05784b10db602cc67b8f511e8226641b789a91d5a39240ea8117022616ec2e0808b038e06b2089cead13c206241c48dcd1ce6018491140b38cba1b7434186810d0a129c13d883b008a02243268687000a01d40c380af10b612c436d80b302263e5411485c101164adc142819d237a2e9c08b8125024d0a167ca826d86b22e9a114c9e1032a06446f28e8300624d3a089c64106de248c29683f1050902ce32e86dd0d061a0434284a704f620ec02280890c9a1a1c0028075030e02bc42d84b10db6386c0598e571ca22664721818b13c216ec2e0808b17922e9c95b80c9248219d408b40b3811202bc70d865d0dba1a0c3408685094e09ec41d80450c9a1a1c0028075030e216c25886db049209f40598229032a2784556808b022508a64cc86810d0637dc6d1818b03aa278408b85bb0b82022c0d6c1ad17922e9c0648127867e4c22059c457098a13046f24075849200247a68f751f6600b45ba88c722da02cc7c8845306de062c72a89e100ea16ec0e38df2816709247ba802d16ea22fc8518feb092a12d41368f230166255c2c9858d1d9a0d7c1db4113916a1c2450084b9143502ce250812709563e42057c681094e02cc32e86dd015e116413d8f4d0d0a3dd434380050d063ecc1978249005a2dd446288f504fa099c6f98f23074a044c22940af816609ec25386870d0a1a0434186db10da219c1cf8a83045200147a68fb3030e0cbc06680af1c6902ce13d84a70d0e1a1434086830db613240028089030e119c433839f150608a406684fd01660cbc27b40b39e6a02cc71244fd9ef202cc71b446788ce1a0436d86830112247c43382ff0d021a0c36d8089123e1a140c3806d10cd13de5c2870d176913961869039065107669958cfb03b22d92271d241124902ce28080b289931b6c556447d88fa37d2261cf351e8209f426144bf897e36fa02cc05912ae164c874835f084e46842d48da3074a3ae221bc4371ef913160028457083e2dd479a8f4109870e946e644c1918201d2250c059094112d625a8f74897f3c741d28f1e88fb11f47bb44bd8b423fca25dc52314be20c206dc565030a036a25cc1e717c512de767914b083d12d67c883a51be512ce76681891be512c6429918c894f) (ReplayFast.packedGroup 6 0x3f6a146c28d13c10546169815108160046052808b095e004400580670611102e2058481857606c2205c9e102a2085c41d8045051b036c1b4900f016b019c05a415185fe05441cb80a50131054617f813d035a05440b780a51dea27841f384811be1054617f813d04561a9411481ad05a62a9c66684af0fca002c0338f0505ea08240a885370dea1cbc346828d081611a41ca44cf85fe0262264c9a90651131e8e7832886130c2419444c5a50e27821c4ca8b03e2280a1c1c9e9140a0e0a0b6c16d0712130674183731cfd0366017821507ca3f9c02d910d0d0203642174383a5762c12097c12f070512e619480b107cd12de058832883e713e454c4093806a0184267809282770b54044813b03e5022610a81bd2021001e003808881e703cc044407580ea02220c3c18701110cd619a808880a7014c04444b5a31a0222258c7390111017602e808888b7116c044443f887e0222012c0250111107620e8088881b1034044442f885e02221f5c3eb011112ae5a28088827304e404441f783ee02221c3c387011107060e08088817b02f404444a7a28202221ccc39901110de61bc808889472cec044408381060222250d0cb0111013e027808884a3094404443238646022218ec31d0111045608a808883930724044410d821a0222237cfcb011107a60f4808888d72c5c04441f583ea02220e5c1cb0111076e0ed8088815702ac044446796720222060c0c10111043e087808888ab1e940444451903a0222220cb33011110de4028088884b439c0444415966a0222200cad501110ffe48b808887fb2b4404443f5967e02221f8c97501110fbe461808887cb391c04443df8d3202221dfce6f01110ee633d808887270e4c04443b789e6022204ec09d01110ece49080888083010404443a59ac602221d0cc2501110e7e90a80888723493c044438fa46e02221c5cce301110dee660808886df41d40444365963202221b0c38b01110d4e2978088867f421404443378f020222197cefb01110cb68d58088863f44dc04443178a160222174d04901110b56319808885a7192c04442d18b820222167c5bf01110b362dc8088858718d404442a18c220222148c5c501110a1642e80888507215c04442678c6e0222132c8530111098631c8088846b218c044422b90c20222114c85b0111088e3278088842f193404442158c260222108c089042224247234211806a4d3a104c209042237e41da8e008423135423742058112139c31a86130422081410b8d511aa6085210bc08909ce18d430982471a7e350410ac69f168613b2102c46d0409084604484e70c26003c24382151882310c10842158112139c30982151aa2354c10842158112139c30982471a7e3504108c23304a108267c18de1048e3dea102c08909ce18d43098c41188637845a190c884070e9c1d48df883ff303c3e68bcc83fb022431a913905ce230a0e6c08909ce184c31a81cd03823bb480e81af0e9d07b66ae808880730b8401c40f98bf215f407c41e58112011441d875c83b30a3c1d041c58f7605e45d384eb1d65070e75d8f830b2a3da20dfceb91d860dcc765413d827a2a620d8c899011106b637480490dc1069660a91a4833f2f24005911c831b0c6c6d04175801a002c01789da81ef36ac0c58dd4800f03dc2dc800681e703cc70d414d891608ea09ec353155904ee0dd8016825f031c54c4127854a0efc18f41258dd2012480c411f806a07e208cc117267a2ad208bc11701622ab208bc41515321834384883d213e26ac7f081170cb2049408f8a990c1a105441e87090cb2427c4d988df1356238c08c8821148e29dc0448a1919f6034417f82d1145d049641e8aa725d2046208bc1170e7e046208fd279143104660ff8a18822f1cfc54c8415107a427c4d988df13563f84384881f037e323408b82e10046296453482f505f2291c95f8911145d045e0f280a513c1044e3b38697023e24f41e440df935e0124374409181be276a02ec05d0121036e19b89e081530754047c46b164d01fe03f873480db3bcc0248c7680a7216c97a403980da1cd400140258b8a17045ec4023882e02241dc8317004600942dc80a8804b022401185b90046022416988610162114401281190b4e169437f402581120b4c228883b008a008c93c858d01ae00e40588aad10b6218418b84430772105c192829305ea0bfc1ef808f01b6100495a81750552490402c879d004a4c842d48710804b0a0c55682e92662044c77e8f811ed238bc7268679004a082435080528227044c71d8e1d1c62384c350867f00a7014c11541138a0227dc54e8a9b14a606c443a81c30e7e0b3c4d5408fa58210f2011c3170772105c01180a90225008e011837b0772105c904808905a6218405883170886023c2e285bf13c23fec93393ef09ea227c37f814d04c24a7417a806c811f0ee420b920902c20c5c1388033271629341018701037608d409e808f0695044e04482d310b6008c1bd81130772105c90480d7007202c45568861062e028c08c82ff056a080c1ef80591912344462c85012551008e04482d310c202c418b83b9082e008c22880a30152045c08cc7350a2e016208bc0a308a220ec02280b1155a0c5c22183b9082e0bfc1ef80db080205d492085830476069c2e640db9a46344418d8d328153414c0cf40a3999a10f2011c08905a6)) (q (ReplayFast.packedGroup 6 0x1440c2804f210241ec241827c830b00244c682a10ada17e2028d05304f214942918185199a26340cf88230afe49447868e591f7e3cac7e08e9500a23fb455f4185853209e42548ac702de494413e907b1d2a061476a429984f237746fe86850532122c247800b02de2f2214cc685187600240f68251007615b4248427984f2377414c85a7053e494415f827c853f0a642cd8c3b0012094214ccc3b0d82002414c8ccd1b8630ec004905324a226346da88231b2a0a842bf856d058625fc70385f91b0e2afc29188bf05d6381213cc24704f20ab403982f3199a0a7c8299251131a0a842bf856d1d1a06141238495001234e479180051f66114c4bf8abf0d6a395445f8fb11fd6144a14fc009053d0bce15682470b4e12ca156c247001209f469c82ad05af166c12842ad801209f414fcd3905330a342b68250851b07b4128803b0922198432e88a50abd09f64f082d1014a263213cc2471ee9062675e81891bb900d626c827e8067018401a803284230f540ec829f1ce60e9c738418b893a364204ac18b012a05441da83a71edd025613980950302084413f40958316160413e82730306064404a83a71d8e3d1c13c8aba812b00d47a980951da109f674483a71d2109ee15081b7177623c456d80ca84e7062c101c2031bda091c7cb418b9f3e062c700828b1f59062e7cf818104e63b6404c818b04f23d6a139cfad06363e0c01a920a84bf109c215897305163dba117c3a9074e3642116cfa504063f12113c78b0d0e08ea107cfa1048e37ba0e9c2a1042a203a0dac6af0359064e35581ac82533b0418d8ed2817701bc6118247053100f60ec80ba80671f8419a402985a61ba406f8528802300a478287850022085c41d8045241600cc56389990b4e01ac3a28f0b199a30549498209072208ac406816d008617340da833d0bda448c1944033805200449058785027a3c1411d868120324a9c0d686e9084e0a4c60a87ff101a107c3c68249047609cc13d84c3000a097c14640298f0a0044169802904561cd460a81ad158e00cc11d868b13421cba019c1a1099d00a63c280110052029416881a11dea04f401e823b0d0240640d684270066305201ec2d11dea06840528ac713321d1460a820900670e440b640298052278400587850022085c41d8045027a0da401986d1007a00dc002804304761a0480c806d254e06b4374842708fa0a4c0d88695182a0924406841f05e619f43c6828d025222fc4b1873d1559010e2d38f030b9a15c44bf403380522784005878500220b4c10b883b008a064c0da8043006608ec24c85a70322066a019c83b008a085c16980110f0a00a44f083690326074c0da80db0016003c77a868b0afe15b40b785f90fae1bd416b9039198e25fc2938033061d074e0aa8ac704763bd4345856d112e1cca0dad24b17761cd2021c9e106d2002c06d916503a6010c77a868b0ada05bc2fc87d7036a1bd422687330e5e0aa436741d38016003c086823b158e169c9b08155036a113415641938f0a2784008821700da4a9c0d686e913322eec60a80db072200ce10b8bbb0f0a04f437e883b05e604a41298033154d034e0c88d9080672ab435d838880531e14069802f006200cc5e089e1001e1e140088193158e169c3a29361182a1734406813d01322a642b083bb000a092413c836d1ce6089c0148f50832700c45e089e10f0a46fc09e81930872064426041939d1606447a54105820a07c410740118f0a00420b6c01902020b82096c2e11f163f141da8fb8824f1fa4170820882034d1419440a9874e3aea053c32f014e276a043d00f095202d2008c2d3002226840439251021a3bd434581e117820cbc168857f0e5e04f44f0822b0326036c3b59088810f021c39a822b0152234c27240a9810e1cd4408822b00220b4c10b84a103ba13bc26340879076004404382d303ba128427085350e7601b405482d10202120409640a9827a1bf409380a91c963ae40ea8b2716461814281892f13121dcc55640a986e63b0c0548e50824f3b2c72980a91ee50406008853500da08ec16981dd027a026405282d10032069c3f384b902da3b2c7298e8b1ee607542b28b26810f04f400880870dd208ec02d809923ae0ef421680a505a200640d580050fce0d64080816d024e30747458f730f5e0d320b6cfab07ae3e52080c22b061e40e416f81d2810f0ad41498249045a085c02d9225027a004416982f304fa05b49e891bd21120404433844d02a220348d1808682db085c02d922517760bfc1944101a37a422422682e1237e02940b689e0810f489429891330bde13bc12990890b160fb42e68101010e4cea116c13d000a004416989a104761a0480c806d035a1ac439784270a6211f434a82c7097e0e4440685ef083e16c43c6828d0cfa22fc43f865b1fd608b4117873d06be0b22146c457279200120e9cc17070505467cb8fad06e63dea096c2ff01b503b60d3883080230b4c10b883b008a004460a86b90d7a12b435784a9072204f409681b903a6403c844897f0a4a11340a88ef50b9a08cc07682e11f5a3b447938209137606ac7a9415187220b442b889e105c23b440c18e90825b00442548c15102208ac25682d3042e20ec022815105a2036c0968fd482a308ac1ec85cc80230b4c10b883b008a054439a822b10221cd4008828d036e3f5446991cf0976) (q (ReplayFast.packedGroup 6 0x19740d1843f0fd609145df8c21025501060f281030166003403480410fae0832034cfef13e206e41308706808302cc0f281a300d2067400c8abb001a1e2c1ac813100820e443f4834f070606e4130815d02ae17e497d82af04062d047e283311d2d04c60d1800d01661e2c0ce835903ca01a40818abb0262198432e868b2342433c563851d025612341338ac113e104c615281e50922122c007800b13e206e413085f907464bec095833f02370f9c04b4069957600343c58147182201a412286650cba433c24885f904c227c2081c0b3157600343c581d300760784407899d0a1e1244330865d219e2b1c0f2811b02062b6c133826105a60bb40bc84b5034606741ac812b080e3042095c2a5069e08b2081c00d15761e2c0dc83f7036e0fa494c817903f206a403481a318220a94081411b801a1e2c052919d03720fdc0db83e9099a4a640fc835b00d20f4415c83eb020712e46a640b3a1b608ec2d384050e8a02cc8908209001a17349a282e081eb00342e640b3801a08ec2d38ca9001a08ec46a90cf0b4e33343a28a1f058601ac8a581e504a202cc21b80b1027a03d440a817f003210f47fd84b901f72e9c7d540f58476169c3a280b3154e0e4c24c820900d603d40cd819113c205640bb40b38476169c8a5865d0e8a082466688d5001a046c00780f501f602cc0818c1105c2088410f82b10722499a08dc23b0b4e205400c8328820708ec2d3817900320e0a059c5a7001a05642e64073900207fa027c18d1b3d003600682d1059e0264039823b00860a841bd82cf008626a4039800d05a2026402780da80e7010c16782a106de1ba2027d0ab0079010e16889e1009e003416882cf013205bc02180730166036c85583d503b2374c1e6803c81672ad4021807302de2a9c5178a19250e050c85583b3023629a40818583075a02ca039c2cf00e5010e1678073037205bc027800d05a20b3c04c82a10256060c0cb8131237206240318c37008608ea098c2d1059e02640b781d5079a04c40eeca2f075e2a1a0eac00d05a20b3c04c820f1c01065e13093d103a9060e095857104c206e4027800d05a20b3c04c816f05421b040c1908903ba0fcc226897f0fd209ca095c261009e003416882cf013205bc0cb812b03060756844844d07a608e40ea41838d820b3c0c187450475060e36082088257003416882cf013205bc09581830322082c1e68da9041f266412f420b826236920cbc04f05a20b3c04c816f27a206240cb83e702560644098419785420e8208bc9ff022e2aca0c4c2cf05420e8437441319c02373c1c087e882570b44167809902de364c1e68d96809f0b441678189145e27840278ab5215602bc0b78aa7143229a40f58143075a2a1c1d981030b06046c059c197008222bc4588ab3117226b43d080d1016242ac534840f015e0b44167809902de1ba41f38aad1b4a20f484f881507ca2a62027c9ff03e22a1c0b78aa7250e05dc9e881670886098498e91b9022a0b3c168800d01320a8455a8ab3022e10043748aad107a08ec25792df0256411c32e86630dc9003616783bf107601142b6804f05a202640b7800d046a0a0c1698581090e022413d818901b604c41e98239016507563f48dd2831301cc4f0404f859e0b444f0807305a227841df800d046a0da42b68581077e0b4c167883b008a07540c4856d05420b3c1df883b008a0b4c54c858103aa0b4404c800d0f0a002482989e1046a15fc027849f09fe082c6bf80db032225fc6bd939f0439013e2c083bf059e0b4404c800d0f0a002482989e1046a15fc002804f1b020f541e9829704ea291a105ca99077e0b3c1688099001a1e1400484ff074e40fc6c141d5854206dc4788bbb0bf200ec99f418980760622006c2cf0b020b4404c86e9001a278409e81d507ce37c20eac6e907ce0142006c2cf07ce07541df856d0b020b3c41d80450dd20b44128800d191107561df856d059e20ec02286e905a202640ea8c3504a1075616783e6831315b415085f90ba6423208cc189041e04641458e0283133ebc7cc83a91bf504661d3820e80e701cc51740d39b9a372c1d38dce817f0984111408f86760a143ed4051831e3a2a027c0d31b9900360c789e08013014402780bf001241ec112803b03d9002608c82a1001a0a2c02780bf00a20b4419388a31d1a34e400482d3011e0cbc8668e3482330034028804f017e002469488a30ada3a1c0c7825103ed023e01d911d044a028456d400d809e02fc028800d011e382c1fd83ee811f00340278c3b00a202fc004808f1076003410a8f110445023e01d822501420942006c04f017e0144451911d20f600ec6c2800b001a36544ed887280a3013c0288de91be60e9c6fe405180a2091c1458f9a80a33ea41d48f90809f0144027847108e50146027846d030e014419d82a10232085c705804f1332369c357808f1b0e248c29685a506fe06b405882da811f03440ea900f011d0466027805108760cec2f0846d030e0b0c357849512e6266410b8fb70966278405289230bba06b480784750e9a279c16d81191435014619386af0f0e06b2027c00904f201440278185830e139c161821516861a7c146404f84f2013c028cd491a2e1a14105404f809e09e47bf899900a209e47bf89231c9e2f24005801313323af4995920e80a302940c489e0809f0b0c14c82790012) (ReplayFast.packedGroup 6 0xb340548467079d02a605487790732099c141874102a20c049c280fc82a31d3401a80ed267a07641ef828304ce0b3c1dc8741060e0d9416681c5154d0506978823a81db0f7c07640fda34203f2096c215025903b623382cd03124e140c580a901da0c0407e412d89ce42bc1f740fd867e0e4439b40ed859a06240c58283255a0f8c1f684670e9a4cf40548267059e0ee401a83d303ea0e4429b9033124e03f41aa40c9959a050459440a987be0a0c13380a90db2107436f803501924cf411c40c98506099c05486d9083a00d416681790dbe0ee43af80c901620f4c7578ead09ae13747558d9d0cee008427c83c50efa0c1c48a8eb105264c2a064c2cd154e02a414182670db2107401a8acd13c102a6141918480e7182c3028aa2806b0a4401a4067842a146c3c28222806b029400c80350162040201ac0a500ce0b44039823505061fa407680c905820294054806700e603b414187e9042e08d416880c91b6200d2076c2830fd21e1c170806880e701cc0528019096d01ce05280ed0fd2019c168818104c2088c058833b042a2a9c064827f20b607dc5628009023201a40398096819302940b680a500ce03240d0817b02a103b60b58067814a03b400c806700d6403c25b40ed814a2f2478580b1095e1ae41cc82c301da0b4400c8171041206ac0d081a706060c647fd8329025a42241f683e306ae2e9a0b8c0a51e1602c425786b9073205b2076c0a505a202a43d8898d07ea00640058bc903ca05fc0b24097812e03b41d483a71bed03b66f582471f29032600c832902da4d143f4825e815303240bd80a8819302a416880a51792006400580c91dda08940c140a983ca0b440528181015203b40b8827d03c20a340b281b702fd05c607680a9014a02c4093c01906524d144d4812681db02a40f282d1014a00bc03092990116103404f821502e502a616880a501da02a40e9803b09220dbc153817100d202c40b641718076029400c81a101620ca4807935306024aca054c0a5003208ec0d080b101522a9c1948595268a46f43f4815081db029400c80ed047606840588329268a46f43f482e102a305c40a840ed814a00640f282d103a600ec7f78491101e1e2c1b782a70a1e03b4058822304c20ca2076c0a500320b44142823505a60ca40b681b900d23e9407681ab04d90636829827f20f62b14246848b1dea0024005865d031a12d4208873106022e9c1228243145d063677a827f001220ec1428235050610445598a870e620c0417b8b9d14422e9c23b418b854e119c8d041898506232a0c1c729030d05fe11a8215199a0b0c3c5800f03720d1c1c183010f0a07020bdc7870efa0c720bbc1f50a6d05c6553816d02e105ce0308f0b0f62061482383a50e52220a0b8c171074e0c6c0e141719ede0ed47cf416b8e9a0c72036c16500da0fba0accfa71f7a0a2c708415582aa0a2c1238d2482ab30dc1d38c2e801f085414685111d3e0564007800b046504ae1cb812b02a9040e202810282c701140b58163131a0a3462282471aa905ae4b983b51c05058e6f182471f0904c65dd80cb065d04ae030930f05d1034e76983b51db502a60df80d301523ada094c3e50919013e0278eb908f6368a027c04f051625cc75b411782523b22069c3b506363b12054c0a9037d02ce08b8ab480eb034c03a8f41048e3d0a03ac3a905163d2a020c00d0166010409582d502e605ac03a8131087607942208177065d04c60598abb0256003402085a702e605ac03a811b02e202943c5810702f6036a03ad25104d2012c01f924d151a01d208dc18b02363a141458e8a825700342e680898256003405980410262022455d81a302c64d1400c84050f1605fc1cf817b0f763bac25c8c11054a025a0bfd345003210143c5816d070601a41c68c1082570034059810307de04aa0bbc03b0a1e124494c86610fe101d674f8074825705dc16980f503460034059810301122aec407848b158a0a9c034816d016204aa0bbc00d0166040c18e4131833a173208dc18b045e091c741410399fe23544c6899f074a433c10a81e512fd02260208267089e02242d38745080a4182044c04104ce1fe4059800d020602942cf817103d2046c5db80890919046e01d803f065e036a081c041089e099c0598abb001a1e2c2e68019268a068c0ce81630722040c34787b7113e3bac3ee410387220d6425c8ba7012d01a61018fad1c020a2c7cf404181662aec0068041014a169c034846f0676085482d848d22a22f140048ac5091a046416d80b10236118428b4069820602cc0068069026104ae0598abb001a1e2c21b8353023609a41ac4069842e01042d380a503ca02cc55d800d22a206e48ce806908d21a72034c0af007e0b54034812b086e02c408d41598a1a3bd208dc7bb174e046a095c107042101a60dc803f0f162f641ac891b091214345f68177001208e40698159060e09641db818f05be0ae44e540418166003403480410256139c5624177886e111c20b90fa82b31dfc188830b05ce46e2095c1030166003409587d7026104ae08180b3001a04ac098c48d1d3e07b2095c00d01661e2c0ce81a306b201a40208abb001627c427381f50f162634245865d234209146088131069e04ac1018285028f04f47d641318e4e386a034c0b31576003419d8215042e2634246848b158a002c3eb89f10cc2)))) (q (q (ReplayFast.packedGroup 6 0x40c3c580410502016470d89f10251016616f92e712cd013e01a8291004a00a4433808b009e064c09291210651013e014808b006a0a44012801910ce132411d40478052022c0804025801e07d402781a300320a44168803505860594298819304760094023404f801e068c0ce801905220b440528029006a26646668ac7080a1d140b28ffb225a305403e816312c1011e3dd8ba7012d003e14882d1001e00d40c981b507de41ec0928019014a00a40458aa7027a011c8de825f009e04bc448404785220b440078035032606d41f7907b0027049400c825f005202940b6400f801e006414880a50052022c1949345237a05b43f48068801f006414880a500520604007827d024d003e148803500520a2400c82d1014a0b0c02c800f04a2004c023820880b300a40dc81b70651011e0b68ac9007100660d080188027313c00990fe803300a40458329201e098484483e3237a011c014803500b20294148801900be220c1688867023e0ba202fc05904c246f40dc8047052208540148035039e219a02cc08b04c2319c8079089008e0a44008809f00b200a401a830d04e20902023c047068200e2023c04700b300a401a830e808f00a40528035011a011c19d8215027a00e49a291bd0fd205b403e8fbc808f02fc01cc02907b100de0928193225900a602f804705220b440528035030200e40dc934527a246e40ae815703420164038883b042e01140398363005207dc3c5848b01120474140402980724f440d0829100e200d41688047088e05740ab80a5268a016410b883b008a01cc0088009013a019c553823b04be00a401b407384c206e427385f9219e08cc8a983ee80e300d405282d10522011c01c934527a2068402c806700be022c97582ff039a00d401c804700be4bac17f806705224f440d087350a2e002202cc44704c208a41c980df135246840b2814c8073019c02f829105a200d401c826704520e3c02987bb174e10641118215027a1cd428b8fb2807302940338aa700be011c14882d1006a01cc02c807100720bfc37483e701121bfc1ca87bb174e4b0476b85951f3900e6033808b008e0a4416880a5006a073409e803880b3019c045804705220b44052803500f2073403c80a5054e0a4401a812500e6019c02f82d101da145c245800903420c0c02c407980ce0b4405282a720660a4401a8125008e15d4039805f05fe0bbc1f382d3011201e409e848b01f6028c0a0834a80f31c7409683a502924da2038c0730886019c02f808b008e0a4416880a5006a0a5403c82ff0dd20f9c6a98d511f5a04f40388927016d01ce033808b008e0a4416880a5006a0b843f4807300f3073403c4073811601cc14882ff097101e639a8517000501ce05287e905c2011c14882d1006a01cc9ec892700f2354c6a88147016f0b0c12884e7019e0fd203cc291014a248c036807880e702943f482e1052200d403981ad0d5e0f9403cc067052200d40d686e9182a000c17f851680e702943f482e11aa635447d68071808e0a4401a813d07ca072c0c2406f86760c9a033c33b04560c9a02fc04705220b440528035078e0f2c1e086e908d2117c231830b00ce0cec18b838b055201c41f3805e80cf11a401a829107961ba41e382d10f760f9c07d81650279011e0528019088a0b4401a804704560bd48ff8165066d017e3f48132808f011c0b2821500ce0a4416880a5006a0be417a846903fa02240e081af12ee017c1cb82bd095d019e1628291006a06cc374405f842a111416880a5082e0f1c8ff82f505f24d7c16984e709d1011e1fe80b280734afc39a80cd0a2e38d201bc2c906ee07fa018c22b046a0e4c01c4021864600c40cc934f201d007e2ac85550b99007606a80da8037006c763869b0ce600746d484d91d7e00b400f859107923fdc278896f12da385c82790a3112605f414991671c89007e00d801d1b52136475f8ec70ece3b8484193bd1d4d0076763869b003e03ba00dc291195e32c426884d309963b647688da91d7e19cc00d801f0ee21d9c7738ee1042e0b4c2968e45008e01e44f081df111201cc70b904f006e081c291832501f1006e123801b003a3a8412d80dd016e391403c923b02410076123829100de1b046578cb1003a092412e82551d6a3a9c010837d1d8e043c02684f100bd0086231834307a9007612380dd0da5006e12382cf0522006c010801f003a385c75f8ea11cd2019c349810d0996000c1d88ec70cda0d2434d8eb504ba1b2c06ec9711276048412340b784b619cc05b83c91d8e1a5c2968ee080e736a40c78e6880cf388416781e0809700d44f0836d059e012c01a80db065e407c1668aa700e61eec5d38b6922323acc0a18a18809701cc01a8261059e0c7c0b580dd06c20cbc1f883e32112012c3c2806706da08dc54c40dd86da0c52039c073050a0c7c13080fc80e701cc172816a80e70b3c5d3836107c603741309089065e0b3c1f8804b02a2146c41d8171073602a454c8a8700e6108c23b8ab281bb0cbc0d8817102a200d41ea86df04921d7c07e826f04c61dfc1678ba717f21eec52380dd0642001206ec0dd1c7a390470a82cb1c3d03760898fc71cb603747974113852e13fc7878f130cda044a0b8c03505f60f520a8c15102d60b943c283f082d700d44f041518f0a03f601a808101b503b68c485ab0fc902a601a80ed267a) (q (ReplayFast.packedGroup 6 0xbc81c8035001a1d4429a823f058614dc277801d0162278401f91bb019a032c01980ab007b00f40248286807f00bc81c8285006a00343a88535047e0b0c29b84ef003a02c44f0803f06c20cbc1718465051e095c3c28a99053a012c24d401f8022002200ec035005e1d441dc835d003a14d426889990d5e1b9c047801e803b00bc07480b1006a013400e83d4809b00d405889e103ba00bc18c83b905b61e1c01a835d005e1d4418e84d1092d012616688a080830bdc017403b93fe07c44f0402f816200bc0b580af05c900be0178013006a00ec1518165046a026a017c421005e00d406d877f010100be517804100920194058803b005e00d406d80d503620f541598c1080830104268817a8083010418c802f004a01344cc85a50312007e05882db0f0e007a026c0490082260c058803513c2007416c4041816200ec01780350082007401e404180820034058803513c249443988286809300bc32e874b009a012402884a9004901461bc8024809b1d2c32e802f26524e3c493800d0925012616186ad0d5e14c429a91330bde0dd4012403b88420c1a017c0352606026401d84d3094213bc1619139068a003402493ad005e03545b38130809300d401d800d20fa0e1c01fc03501b500ee01a93030132134c1618345046a088a019c5f50bee17bc56d801500762af2016c7fb0aba094200fc00f003e1b0408c802d1bf60ed46f1803313c2494410040339bf60ed46f18c450d8200cc08c402d801e1b0402284d5048e3df46a1802d001e00fa019c00f008a00b601682d70b9900b600784bd1685007e00080591bf6380c00f86b10d5e1ab402d8dc708f237bc0ac907b0b2a0d9c006824900ad007e02c8c451c0637ec0078045035a1d7c02680511bde12f40168025124633341248d891b8e007c2918e0d05961e0c004401f804a012400785cd0542177400f85f8805b0164701804d1bf606b40288def0066378c00784bd00be311402280010b4a384403086810dce092403380b50a4a10ec07b820104d609dc09b8dc71b720c9402a802d22ad019e02c8e03035a01843ba804d1bf601446f7800f097a05da030c0591c0601346fd81ad00a237bc0198de303e60022028c495000a11e40b7907a809b01647018c451bf6011402684790d0a0142026c215001e013202fc00f13c1016e35886af0d5a004c6e38def02b20d9c2ca805680b30004007832a80a3003c1f782510326007e00f905e809b12f4111403f93c2494405d402780522782000ced302ca00040138dab048e25cc1458edb1d823b24019d07b02de067a013c001001e009c0198ec115fe034a013cec9022e0e9c66a8eda800300fc760802709ba134c76d8ec9009a000427c84fb1dbe386401782bb00f6032c27784a0809b3b243b687671dbe3b8c4d390831d463aa412793bc804f00fc760800f13c201342688edb004e1d7c3b687671dbe3b8c54c84fb1c320aec03f80cc804f19c46d580271c320144100404d9b5600fc764823b00b2013429a877d1559013602c804d0ca63aa435483c280b31d7c09e80591dbe00fc0f98ec080b31a0409e82c3007e134426e91e11d8226846d582c71d521ccc15d82b51c32052c751403f801e13644f084d71db6132c7648ed3059e36ac100803f02ca04342498ea30d160dc43b68ede80a336ac7698247001e0b3c0b28327087604d2027c5a7010d011e3c7832c800b00d42e6803513c200141df823505c900160028035092a05d49a7845a800b001424a817a800b125401a85cd0476160408d857f012e0094124856d0ebe2a9c1258047009e0ea43378c3318620944829800525122afa027c047092a00d42e6823b0b0237c402889e0808f02c424a80350b9a08ec2c0857f054215b40aa83a7051630d412889e1008e28941b68074808f125401a85cd0476160408d8025049215fc04b83a7051605540588aa70ada30d412890531b662afc45f8feb13c20e6c1318dc10b260d7c0a283cf1dd210548558105041500e60548283018100de5568aa705c22b343b48ee0804b003c07a401988d2088a009c249004a004c4c784cb001e059441d8045004a004c00c84e7042a0924049800d0b9a1e2c1a3869e8027009410a8249208e004c03080848027092401b8019002630440c38215208e059415d8876806f09240c380250d5e1a0491f402584920fbc0078037030e46d40124037801e0fbc1f281650032092401c8047006e07f40fd9195182100de124816507de00dc023c77b049900de12483e5001e00e41f78165003200dc0158c1103fa465201bc2151b6209241f2800f0072006401b934b182100de1f78165006e08546d8803b008e0f9421782492329011e12483e5001e00e400683ef02ca006410a847f044e17346088485232900e600682150be20b046d84037801e0f940dd81bd02a61bf40c382151b6200ec00b805b00c6133460c89e0804b0f9410a90470be208ea00cc24900324b04161871680330f940a783ee8027061c11882e8801f0094007801905220b440528029002600dc132816d00724d143f480690206082201bc06f0049004e01a8291036a0b44009806d20f5004e01a8291004a00dc0da8012806f099401b4025801e0a4416880a5005200d40128867008e013c02c8193024a089489089f080b3003c01280a505220b4401a8019034600a44338047009e) (ReplayFast.packedGroup 5 0x57c2238029103e085400984e700320fe40158045059a0b3c01387e905c20d444ff8c95020e04240b48a2a80330b0c0dc919d0f35000e00e8a870036207c0148001059a011400282c3059a139c0b78019124e4d3c1fa8b07221a4bdc296800306e90066161800509ce085429981cb2322166c11f8db10172030c00c401d8036207c0078a8700020b3402284c50586139c10a8589036e2d5c073919080370014161881f155a20f40f184371565000617080008033085409d4017800a1152006c0290271002e38a8082800b001453b800d060a2a1c01a800b002b03fc4f0400b801a0c14543800b006a00ea005c01706320034182927900160b6c553801508d605ac550810b14d1005e1618319089a330c8448167263a06e401a82a1059e088c0f289e103e227fc2558021014e2a34208801e802b0c64559400581620d7c18c8035056e2a1c4f08015154e002c170814505b62ad40e881f1154200144ff4015950e0c64559803513c20d7c0b78aa10c0e00544ff81b708760b340f281eb1432008402780170476001c0c64017858610ec16681e5036e013c111877b04a500560f88a86800b002c3f4800d006a0b3c8558005079e3d1c75a899900d601741048301040a12c2005c0350071000e27382c30a660394073800b0ab20fbc00782cd000612440b2801501b63f743bf8902802b08d4114911680070b341f7823b0d56139c253823b055606b2000c0010192009a000c0b1155a1fa40148179196232bc013800104a2005c6d4800315fe026404a82ff1212173409580a08007004c65880031db2071c26d80d905d1000e768876d0006269c00d8ea080031fa401481791da202c45568a99002a3b643b8876d0ece00040018ee1045600c417a8076802f0b0c3f48027042a00640ca8eb4802b1fa401481791da20054058802902f21fa409e86d7002e000417f8030802f2ab40148179004e1fa401b876f00060be489540158fd200a40bc8ed1004e00345568aa7002a000401b876f0fc500560068aad045606940018709146229e455b846901d5003601783b905861d440069389002641bc05e84e70082038c07382fd089600740db81ef004a044426584a5002e00540c3401d83921e140b24015805a4a12006c02f05ee00d401780b1006603a406d802f0066039c0718751016200d44f0800d007e0054171828f065e48842ce8081050a1eec12b878505be056c1528f651df238ac3e9813e802b00fc21d81b7005e00cc07180e9003a02c401a89e10be244249e391bb047600f400a8161018a342a01fc43b005e00cc07380e3016200d410c83d4806700bc3a882c3006a23dc29a891d0446))) (q (ReplayFast.packedGroup 4 0x2e007800700162ad44f081f113fe21ac07f400b800a002c556884508b2000c54c8a470e1a00544f0808b06520a44052903914b204f435d8aa6802b0014556800b108a001400380031532291c55681f113fe10a40c0870d08b2005480f903907fe296405682b707c1002e40f80190116278407f808b13c21584003800b002e2a9a00cc9ff03e2017a00ac08b0029005e002800708b210a455a81e307fe4d9c53b4007800e017a009c9ff03ce2862003c0ff00262a840f88007215627fa003ca69000a2ab40018a9915660ccc42587090756005c0f88ab513fe26dc44280f3000e386c1898a4708620f7452c80ad0121005e00283ab155a000c54c8333136e22144258409086a1172009c1f113fe004c21d8459002d004e0028aad1566212c00983db086628640ed8a6906d60ce2009c00500062a64556884b066626dc44280ff000f03cc0ed8a4706d6244a001c007000600360078014800f003c4f0800705ba000e0018a870946003441d8164801b00141618013145e2ad40148aad086e0bfc5598a4708261c2c00c8aa724f20b34022800d0989006600282ff148e00a44f08aad0c5a00640d988db250e02b41a94019800a2ab48dc903901a2084c52c400380062a1c2518ab4800700145568003150e045400c883d156500669e891b900c6) (q (ReplayFast.packedGroup 3 0x140058007000604f440f8a9902de02cc550841b01ae2ea406387bb174e3de2005c00b1569003620d93c50085002e00282c3000e08a445383930d66109418b8449000600a44f08a99155a2acc38483fd0ea64a1c70d91bd062606e4070845101822a9c1678aa11b7a29a420b802301e2014c14d9063008e086c9f94007950e002c550800705a22782003c00b1542001c53490ab05b9001e002800f156a11640f1800b1542001c53b800d13c2179c0b78aa6801b00140038a77073a100c22c800f03c62ad448682f0800f00340039345089a27842cc82dc801f003c50c801301160e12009c013001f001c007886b0075) (ReplayFast.packedGroup 2 0x586001c21b8001059e0b3400940018586001c21b8005000e00a4005881f00062a64556800f002a15840598ab302be0ecc3848a190002048c006840f002208f40048a5905f2026200ac00f00272a9c0028003000e00a44f0800b103e2ab40598ab31542035c0eb8a68801f)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37636 : (runProg 6 (evenMask 217) (s37636,get4 s37636 0) p37636).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1.H2 := by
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
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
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
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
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
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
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
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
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
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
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
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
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
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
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
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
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
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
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
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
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
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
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
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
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
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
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
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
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
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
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
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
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
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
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
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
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
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1938 := (m.upC 37 0 [39, 45, 53] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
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
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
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
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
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
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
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
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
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
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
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
  have Z2640 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2644 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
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
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2848 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2851 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2854 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2857 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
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
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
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
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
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
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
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
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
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
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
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
  have Z4037 := (m.poolC true [7, 59] [16] 0 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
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
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5935 := (m.poolC false [53] [12, 60] 1 0 (by decide))
  have Z5950 := (m.poolC false [63] [12, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6351 := (m.poolC false [17, 18] [60] 0 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6369 := (m.poolC false [17, 39] [12] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6371 := (m.poolC false [17, 39] [60] 0 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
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
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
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
  have Z6681 := (m.poolC false [53, 58] [12] 0 0 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6683 := (m.poolC false [53, 58] [60] 0 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 63] [12] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 27, 58] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 54, 57] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 58] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 27, 53] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 27, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 39, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [10, 51, 57] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 39, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 54, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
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
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 57, 58] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 57, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [53, 54, 57] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  intro h8 h16 h60 h72 h80 h88 h103 h104 h108 h124
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u24 := (R u88 Z1201 88)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u44 := (R u108 Z2242 108)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u17 := (R (R (R (R Z4037 u8 8) u60 60) u72 72) u124 124)
  have u81 := (R (R (R (R Z4038 u8 8) u60 60) u72 72) u124 124)
  have u33 := (R (R (R (R Z4039 u8 8) u60 60) u72 72) u124 124)
  have u97 := (R (R (R (R Z4040 u8 8) u60 60) u72 72) u124 124)
  have good : Claims4 f s37636 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3169,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z894,(R (R Z4766 u8 8) u72 72),Z894,Z894⟩,⟨(R u93 Z1499 93),(R (R Z5857 u60 60) u124 124),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u45 Z2332 45),Z6872,(R u45 Z2332 45),(R u45 Z2332 45)⟩⟩,⟨⟨Z175,Z3333,Z175,Z175⟩,⟨Z1039,(R (R Z4852 u8 8) u72 72),Z1039,Z1039⟩,⟨Z1751,Z6192,Z1751,Z1751⟩,⟨(R u113 Z2549 113),Z7251,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z455,Z3595,Z455,Z455⟩,⟨(R u88 Z1240 88),(R (R Z5187 u60 60) u124 124),(R u88 Z1240 88),(R u88 Z1240 88)⟩,⟨Z1943,Z6516,Z1943,Z1943⟩,⟨Z2737,(R Z7540 u104 104),Z2737,Z2737⟩⟩,⟨⟨Z565,Z3823,Z565,Z565⟩,⟨Z1396,Z5417,Z1396,Z1396⟩,⟨(R u108 Z2177 108),(R Z6723 u104 104),(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨Z2877,Z7755,Z2877,Z2877⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3216,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z933 u81 81),(R (R Z4786 u8 8) u72 72),(R Z933 u81 81),(R Z933 u81 81)⟩,⟨(R u93 Z1532 93),Z5974,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u109 Z2364 109),Z6969,(R u109 Z2364 109),(R u109 Z2364 109)⟩⟩,⟨⟨(R u65 Z226 65),Z3418,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1120,(R (R (R (R Z4886 u8 8) u60 60) u72 72) u124 124),Z1120,Z1120⟩,⟨(R (R Z1791 u33 33) u39 39),Z6260,(R (R Z1791 u33 33) u39 39),(R (R Z1791 u33 33) u39 39)⟩,⟨(R u49 Z2587 49),Z7318,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z497,Z3645,Z497,Z497⟩,⟨(R u93 Z1299 93),Z5281,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R Z1976 u104 104),(R Z6572 u104 104),(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨Z2772,(R Z7606 u104 104),Z2772,Z2772⟩⟩,⟨⟨(R u108 Z600 108),Z3856,(R u108 Z600 108),(R u108 Z600 108)⟩,⟨Z1416,(R (R Z5584 u60 60) u124 124),Z1416,Z1416⟩,⟨(R u108 Z2220 108),Z6770,(R u108 Z2220 108),(R u108 Z2220 108)⟩,⟨Z2953,Z7786,Z2953,Z2953⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3268,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z984 u81 81),(R (R Z4806 u8 8) u72 72),(R Z984 u81 81),(R Z984 u81 81)⟩,⟨(R u29 Z1569 29),Z6022,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u109 (R u103 Z2422 103) 109),Z7031,(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩⟩,⟨⟨Z291,Z3489,Z291,Z291⟩,⟨Z1140,Z4921,Z1140,Z1140⟩,⟨Z1831,(R Z6369 u104 104),Z1831,Z1831⟩,⟨Z2628,Z7361,Z2628,Z2628⟩⟩,⟨⟨Z518,Z3707,Z518,Z518⟩,⟨Z1343,(R (R Z5349 u60 60) u124 124),Z1343,Z1343⟩,⟨Z2044,(R Z6624 u104 104),Z2044,Z2044⟩,⟨(R Z2808 u39 39),(R Z7697 u104 104),(R Z2808 u39 39),(R Z2808 u39 39)⟩⟩,⟨⟨(R u16 Z682 16),Z3884,(R u16 Z682 16),(R u16 Z682 16)⟩,⟨Z1445,(R (R Z5669 u60 60) u124 124),Z1445,Z1445⟩,⟨(R u108 Z2281 108),Z6812,(R u108 Z2281 108),(R u108 Z2281 108)⟩,⟨(R Z2998 u124 124),Z7834,(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3306,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u88 Z1016 88),(R (R Z4827 u8 8) u72 72),(R u88 Z1016 88),(R u88 Z1016 88)⟩,⟨(R u88 Z1641 88),Z6092,(R u88 Z1641 88),(R u88 Z1641 88)⟩,⟨(R u113 Z2508 113),Z7177,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨(R u103 Z341 103),Z3533,(R u103 Z341 103),(R u103 Z341 103)⟩,⟨(R u88 Z1181 88),(R (R Z5039 u60 60) u124 124),(R u88 Z1181 88),(R u88 Z1181 88)⟩,⟨Z1871,Z6428,Z1871,Z1871⟩,⟨(R Z2675 u124 124),Z7393,(R Z2675 u124 124),(R Z2675 u124 124)⟩⟩,⟨⟨Z545,Z3763,Z545,Z545⟩,⟨Z1368,Z5386,Z1368,Z1368⟩,⟨Z2136,Z6681,Z2136,Z2136⟩,⟨Z2841,Z7724,Z2841,Z2841⟩⟩,⟨⟨(R Z774 u80 80),(R (R (R (R Z4748 u8 8) u60 60) u72 72) u124 124),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u29 Z1483 29),(R (R Z5747 u60 60) u124 124),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u109 Z2315 109),Z6846,(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3043⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),Z3182,(R (R (R u1 Z18 1) u17 17) u33 33),(R (R (R u1 Z18 1) u17 17) u33 33)⟩,⟨(R Z908 u17 17),(R (R Z4770 u8 8) u72 72),(R Z908 u17 17),(R Z908 u17 17)⟩,⟨(R u29 Z1504 29),Z5868,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u45 Z2336 45),Z6876,(R u45 Z2336 45),(R u45 Z2336 45)⟩⟩,⟨⟨Z182,Z3352,Z182,Z182⟩,⟨(R u93 Z1076 93),(R (R Z4857 u8 8) u72 72),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1757,Z6210,Z1757,Z1757⟩,⟨(R u113 Z2553 113),Z7263,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z472,Z3615,Z472,Z472⟩,⟨(R u88 Z1249 88),Z5203,(R u88 Z1249 88),(R u88 Z1249 88)⟩,⟨Z1948,Z6532,Z1948,Z1948⟩,⟨Z2748,(R Z7544 u104 104),Z2748,Z2748⟩⟩,⟨⟨(R u16 Z570 16),Z3827,(R u16 Z570 16),(R u16 Z570 16)⟩,⟨Z1403,(R (R Z5461 u60 60) u124 124),Z1403,Z1403⟩,⟨Z2182,Z6747,Z2182,Z2182⟩,⟨(R Z2887 u104 104),Z7761,(R Z2887 u104 104),(R Z2887 u104 104)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3235,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z957 u17 17),(R (R Z4790 u8 8) u72 72),(R Z957 u17 17),(R Z957 u17 17)⟩,⟨(R u93 Z1536 93),Z5986,(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u45 Z2385 45),Z6987,(R u45 Z2385 45),(R u45 Z2385 45)⟩⟩,⟨⟨(R u65 Z239 65),Z3427,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u88 Z1125 88),(R (R (R (R Z4895 u8 8) u60 60) u72 72) u124 124),(R u88 Z1125 88),(R u88 Z1125 88)⟩,⟨(R u103 Z1808 103),Z6276,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u49 Z2591 49),Z7331,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z501,Z3652,Z501,Z501⟩,⟨Z1311,(R (R Z5300 u60 60) u124 124),Z1311,Z1311⟩,⟨(R u103 Z2020 103),Z6584,(R u103 Z2020 103),(R u103 Z2020 103)⟩,⟨Z2776,(R Z7611 u104 104),Z2776,Z2776⟩⟩,⟨⟨(R u108 Z607 108),Z3868,(R u108 Z607 108),(R u108 Z607 108)⟩,⟨Z1424,(R (R Z5595 u60 60) u124 124),Z1424,Z1424⟩,⟨(R u108 Z2225 108),Z6777,(R u108 Z2225 108),(R u108 Z2225 108)⟩,⟨(R Z2970 u60 60),(R Z7803 u104 104),(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3278,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z989,(R (R Z4811 u8 8) u72 72),Z989,Z989⟩,⟨(R u93 Z1583 93),Z6032,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R Z2456 u44 44),(R Z7120 u104 104),(R Z2456 u44 44),(R Z2456 u44 44)⟩⟩,⟨⟨(R Z295 u72 72),Z3496,(R Z295 u72 72),(R Z295 u72 72)⟩,⟨Z1165,Z4941,Z1165,Z1165⟩,⟨(R Z1843 u44 44),Z6378,(R Z1843 u44 44),(R Z1843 u44 44)⟩,⟨(R Z2649 u60 60),Z7369,(R Z2649 u60 60),(R Z2649 u60 60)⟩⟩,⟨⟨Z525,Z3718,Z525,Z525⟩,⟨Z1347,Z5357,Z1347,Z1347⟩,⟨(R (R Z2053 u8 8) u39 39),Z6656,(R (R Z2053 u8 8) u39 39),(R (R Z2053 u8 8) u39 39)⟩,⟨(R u103 Z2816 103),Z7704,(R u103 Z2816 103),(R u103 Z2816 103)⟩⟩,⟨⟨(R Z718 u80 80),(R (R Z4734 u8 8) u72 72),(R Z718 u80 80),(R Z718 u80 80)⟩,⟨Z1453,(R (R Z5699 u60 60) u124 124),Z1453,Z1453⟩,⟨(R u108 Z2290 108),Z6829,(R u108 Z2290 108),(R u108 Z2290 108)⟩,⟨Z3015,Z7844,Z3015,Z3015⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z3313 u124 124),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1023,(R (R (R (R Z4835 u8 8) u60 60) u72 72) u124 124),Z1023,Z1023⟩,⟨(R u88 Z1650 88),Z6128,(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨(R u113 (R (R Z2521 u81 81) u97 97) 113),Z7186,(R u113 (R (R Z2521 u81 81) u97 97) 113),(R u113 (R (R Z2521 u81 81) u97 97) 113)⟩⟩,⟨⟨(R u103 Z346 103),Z3572,(R u103 Z346 103),(R u103 Z346 103)⟩,⟨Z1186,(R (R Z5055 u60 60) u124 124),Z1186,Z1186⟩,⟨(R u109 Z1905 109),Z6440,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R Z2679 u124 124),Z7490,(R Z2679 u124 124),(R Z2679 u124 124)⟩⟩,⟨⟨Z551,Z3773,Z551,Z551⟩,⟨Z1381,Z5399,Z1381,Z1381⟩,⟨(R Z2158 u44 44),Z6686,(R Z2158 u44 44),(R Z2158 u44 44)⟩,⟨Z2848,Z7735,Z2848,Z2848⟩⟩,⟨⟨(R u16 Z781 16),(R (R Z4752 u8 8) u72 72),(R u16 Z781 16),(R u16 Z781 16)⟩,⟨(R u93 Z1487 93),Z5757,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 Z2319 109),Z6851,(R u109 Z2319 109),(R u109 Z2319 109)⟩,(R Z3048 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3199,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z924,(R (R Z4775 u8 8) u72 72),Z924,Z924⟩,⟨(R u29 Z1508 29),Z5935,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u109 Z2356 109),Z6883,(R u109 Z2356 109),(R u109 Z2356 109)⟩⟩,⟨⟨(R Z189 u72 72),Z3359,(R Z189 u72 72),(R Z189 u72 72)⟩,⟨(R Z1091 u81 81),(R (R (R (R Z4865 u8 8) u60 60) u72 72) u124 124),(R Z1091 u81 81),(R Z1091 u81 81)⟩,⟨(R Z1762 u97 97),Z6220,(R Z1762 u97 97),(R Z1762 u97 97)⟩,⟨(R u113 Z2557 113),(R Z7270 u104 104),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z480,Z3632,Z480,Z480⟩,⟨(R u88 (R Z1253 u72 72) 88),Z5218,(R u88 (R Z1253 u72 72) 88),(R u88 (R Z1253 u72 72) 88)⟩,⟨Z1967,Z6546,Z1967,Z1967⟩,⟨Z2755,Z7559,Z2755,Z2755⟩⟩,⟨⟨(R u16 Z577 16),Z3847,(R u16 Z577 16),(R u16 Z577 16)⟩,⟨Z1408,(R (R Z5478 u60 60) u124 124),Z1408,Z1408⟩,⟨Z2205,(R Z6756 u104 104),Z2205,Z2205⟩,⟨(R u113 Z2927 113),(R Z7771 u104 104),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3258,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z962 u17 17),(R (R Z4797 u8 8) u72 72),(R Z962 u17 17),(R Z962 u17 17)⟩,⟨(R u29 Z1555 29),(R Z5998 u104 104),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u45 Z2398 45),Z7003,(R u45 Z2398 45),(R u45 Z2398 45)⟩⟩,⟨⟨Z267,Z3433,Z267,Z267⟩,⟨(R u88 Z1132 88),(R (R Z4900 u8 8) u72 72),(R u88 Z1132 88),(R u88 Z1132 88)⟩,⟨Z1818,Z6288,Z1818,Z1818⟩,⟨(R u113 Z2605 113),Z7349,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z505,Z3674,Z505,Z505⟩,⟨Z1323,(R (R Z5311 u60 60) u124 124),Z1323,Z1323⟩,⟨(R (R u103 Z2024 103) u104 104),Z6600,(R (R u103 Z2024 103) u104 104),(R (R u103 Z2024 103) u104 104)⟩,⟨Z2782,Z7625,Z2782,Z2782⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z3876,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨Z1434,(R (R Z5614 u60 60) u124 124),Z1434,Z1434⟩,⟨Z2241,(R Z6798 u104 104),Z2241,Z2241⟩,⟨Z2990,(R Z7808 u104 104),Z2990,Z2990⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3292,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z997,(R (R Z4815 u8 8) u72 72),Z997,Z997⟩,⟨(R u93 Z1593 93),Z6060,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u49 Z2490 49),(R Z7137 u104 104),(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨Z300,Z3503,Z300,Z300⟩,⟨(R Z1171 u24 24),Z4979,(R Z1171 u24 24),(R Z1171 u24 24)⟩,⟨(R u108 Z1852 108),Z6396,(R u108 Z1852 108),(R u108 Z1852 108)⟩,⟨(R Z2653 u60 60),(R Z7375 u104 104),(R Z2653 u60 60),(R Z2653 u60 60)⟩⟩,⟨⟨Z534,Z3733,Z534,Z534⟩,⟨Z1353,Z5375,Z1353,Z1353⟩,⟨(R Z2107 u33 33),Z6666,(R Z2107 u33 33),(R Z2107 u33 33)⟩,⟨(R u103 Z2823 103),(R Z7709 u104 104),(R u103 Z2823 103),(R u103 Z2823 103)⟩⟩,⟨⟨Z722,(R (R Z4738 u8 8) u72 72),Z722,Z722⟩,⟨(R Z1463 u124 124),(R (R Z5714 u60 60) u124 124),(R Z1463 u124 124),(R Z1463 u124 124)⟩,⟨(R (R u108 Z2294 108) u124 124),Z6834,(R (R u108 Z2294 108) u124 124),(R (R u108 Z2294 108) u124 124)⟩,(R Z3021 u60 60)⟩⟩,⟨⟨⟨Z155,Z3317,Z155,Z155⟩,⟨(R u88 Z1027 88),(R (R Z4842 u8 8) u72 72),(R u88 Z1027 88),(R u88 Z1027 88)⟩,⟨Z1726,Z6150,Z1726,Z1726⟩,⟨(R u49 Z2525 49),Z7239,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R u1 Z421 1),Z3581,(R u1 Z421 1),(R u1 Z421 1)⟩,⟨Z1200,Z5079,Z1200,Z1200⟩,⟨Z1924,Z6496,Z1924,Z1924⟩,⟨(R u49 Z2693 49),Z7498,(R u49 Z2693 49),(R u49 Z2693 49)⟩⟩,⟨⟨Z557,Z3795,Z557,Z557⟩,⟨Z1388,Z5407,Z1388,Z1388⟩,⟨(R u108 Z2166 108),Z6700,(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨Z2857,Z7740,Z2857,Z2857⟩⟩,⟨⟨(R u16 Z789 16),(R (R Z4756 u8 8) u72 72),(R u16 Z789 16),(R u16 Z789 16)⟩,⟨(R u93 Z1491 93),(R (R Z5787 u60 60) u124 124),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2323 109),(R Z6857 u104 104),(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3105⟩⟩⟩,⟨⟨⟨⟨Z35,Z3207,Z35,Z35⟩,⟨Z929,(R (R (R (R Z4781 u8 8) u60 60) u72 72) u124 124),Z929,Z929⟩,⟨(R u93 Z1528 93),Z5962,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u109 Z2360 109),Z6931,(R u109 Z2360 109),(R u109 Z2360 109)⟩⟩,⟨⟨(R Z193 u72 72),Z3385,(R Z193 u72 72),(R Z193 u72 72)⟩,⟨(R Z1116 u24 24),(R (R (R (R Z4873 u8 8) u60 60) u72 72) u124 124),(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨(R (R Z1786 u33 33) u39 39),Z6244,(R (R Z1786 u33 33) u39 39),(R (R Z1786 u33 33) u39 39)⟩,⟨(R u49 Z2577 49),Z7282,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨Z491,Z3639,Z491,Z491⟩,⟨(R u93 Z1286 93),Z5248,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R Z1972 u104 104),Z6556,(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨Z2763,Z7582,Z2763,Z2763⟩⟩,⟨⟨Z593,Z3852,Z593,Z593⟩,⟨Z1412,Z5527,Z1412,Z1412⟩,⟨(R Z2212 u44 44),Z6763,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u113 Z2939 113),(R Z7775 u104 104),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3263,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z972,(R (R Z4801 u8 8) u72 72),Z972,Z972⟩,⟨(R u29 Z1565 29),Z6010,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u109 Z2412 109),Z7022,(R u109 Z2412 109),(R u109 Z2412 109)⟩⟩,⟨⟨(R Z273 u8 8),Z3460,(R Z273 u8 8),(R Z273 u8 8)⟩,⟨(R u88 Z1136 88),Z4905,(R u88 Z1136 88),(R u88 Z1136 88)⟩,⟨Z1824,Z6352,Z1824,Z1824⟩,⟨(R u113 Z2615 113),(R Z7354 u104 104),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z509,Z3690,Z509,Z509⟩,⟨Z1330,Z5340,Z1330,Z1330⟩,⟨(R (R u103 Z2028 103) u104 104),(R Z6612 u104 104),(R (R u103 Z2028 103) u104 104),(R (R u103 Z2028 103) u104 104)⟩,⟨Z2786,Z7692,Z2786,Z2786⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z3880,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨Z1440,(R (R Z5647 u60 60) u124 124),Z1440,Z1440⟩,⟨(R u108 Z2273 108),Z6805,(R u108 Z2273 108),(R u108 Z2273 108)⟩,⟨(R Z2994 u124 124),(R Z7815 u104 104),(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3299,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1004,(R (R (R (R Z4823 u8 8) u60 60) u72 72) u124 124),Z1004,Z1004⟩,⟨Z1606,Z6078,Z1606,Z1606⟩,⟨(R u49 Z2499 49),Z7158,(R u49 Z2499 49),(R u49 Z2499 49)⟩⟩,⟨⟨(R (R Z323 u8 8) u39 39),Z3527,(R (R Z323 u8 8) u39 39),(R (R Z323 u8 8) u39 39)⟩,⟨(R u88 Z1177 88),(R (R Z4999 u60 60) u124 124),(R u88 Z1177 88),(R u88 Z1177 88)⟩,⟨(R u108 Z1859 108),Z6412,(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨Z2666,Z7386,Z2666,Z2666⟩⟩,⟨⟨Z541,Z3756,Z541,Z541⟩,⟨Z1357,(R (R Z5379 u60 60) u124 124),Z1357,Z1357⟩,⟨(R u109 Z2121 109),Z6674,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u103 Z2832 103),Z7719,(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨Z767,(R (R Z4744 u8 8) u72 72),Z767,Z767⟩,⟨(R u29 Z1470 29),Z5742,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u45 Z2306 45),(R Z6840 u104 104),(R u45 Z2306 45),(R u45 Z2306 45)⟩,Z3025⟩⟩,⟨⟨⟨(R Z164 u8 8),Z3321,(R Z164 u8 8),(R Z164 u8 8)⟩,⟨(R u88 Z1032 88),(R (R Z4847 u8 8) u72 72),(R u88 Z1032 88),(R u88 Z1032 88)⟩,⟨(R Z1735 u33 33),Z6172,(R Z1735 u33 33),(R Z1735 u33 33)⟩,⟨(R u49 Z2529 49),Z7244,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R u65 Z441 65),Z3589,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u88 Z1232 88),Z5123,(R u88 Z1232 88),(R u88 Z1232 88)⟩,⟨Z1936,(R Z6504 u104 104),Z1936,Z1936⟩,⟨(R u113 Z2720 113),Z7519,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z561,Z3811,Z561,Z561⟩,⟨Z1392,Z5413,Z1392,Z1392⟩,⟨(R u108 Z2173 108),Z6714,(R u108 Z2173 108),(R u108 Z2173 108)⟩,⟨(R u88 Z2870 88),(R Z7745 u104 104),(R u88 Z2870 88),(R u88 Z2870 88)⟩⟩,⟨⟨(R u16 (R Z798 u8 8) 16),(R (R Z4761 u8 8) u72 72),(R u16 (R Z798 u8 8) 16),(R u16 (R Z798 u8 8) 16)⟩,⟨(R u93 Z1495 93),(R (R Z5814 u60 60) u124 124),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2328 109),(R Z6861 u104 104),(R u109 Z2328 109),(R u109 Z2328 109)⟩,(R u109 (R u93 Z3147 93) 109)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3179,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z904 u17 17),(R (R Z4767 u8 8) u72 72),(R Z904 u17 17),(R Z904 u17 17)⟩,⟨(R u29 Z1501 29),(R (R Z5863 u60 60) u124 124),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u45 Z2333 45),Z6873,(R u45 Z2333 45),(R u45 Z2333 45)⟩⟩,⟨⟨Z176,Z3337,Z176,Z176⟩,⟨Z1042,(R (R Z4854 u8 8) u72 72),Z1042,Z1042⟩,⟨Z1754,Z6196,Z1754,Z1754⟩,⟨(R u113 Z2550 113),(R Z7257 u104 104),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z459,Z3596,Z459,Z459⟩,⟨(R u88 Z1242 88),(R (R Z5191 u60 60) u124 124),(R u88 Z1242 88),(R u88 Z1242 88)⟩,⟨Z1945,Z6520,Z1945,Z1945⟩,⟨Z2742,(R Z7541 u104 104),Z2742,Z2742⟩⟩,⟨⟨(R u16 Z566 16),Z3824,(R u16 Z566 16),(R u16 Z566 16)⟩,⟨Z1400,Z5426,Z1400,Z1400⟩,⟨(R u108 Z2178 108),Z6725,(R u108 Z2178 108),(R u108 Z2178 108)⟩,⟨(R u88 Z2879 88),Z7757,(R u88 Z2879 88),(R u88 Z2879 88)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3228,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z934 u81 81),(R (R Z4787 u8 8) u72 72),(R Z934 u81 81),(R Z934 u81 81)⟩,⟨(R u93 Z1533 93),Z5976,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u109 Z2365 109),Z6982,(R u109 Z2365 109),(R u109 Z2365 109)⟩⟩,⟨⟨(R u65 Z227 65),Z3420,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R Z1121 u24 24),(R (R Z4887 u8 8) u72 72),(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨(R u103 Z1796 103),(R Z6264 u104 104),(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R u49 Z2588 49),Z7319,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z498,Z3647,Z498,Z498⟩,⟨(R Z1304 u81 81),(R (R Z5282 u60 60) u124 124),(R Z1304 u81 81),(R Z1304 u81 81)⟩,⟨(R u103 Z2015 103),Z6578,(R u103 Z2015 103),(R u103 Z2015 103)⟩,⟨Z2773,(R Z7607 u104 104),Z2773,Z2773⟩⟩,⟨⟨(R u108 Z601 108),Z3857,(R u108 Z601 108),(R u108 Z601 108)⟩,⟨Z1418,(R (R Z5585 u60 60) u124 124),Z1418,Z1418⟩,⟨(R u108 Z2222 108),(R Z6771 u104 104),(R u108 Z2222 108),(R u108 Z2222 108)⟩,⟨Z2965,Z7789,Z2965,Z2965⟩⟩⟩,⟨⟨⟨Z87,Z3272,Z87,Z87⟩,⟨(R Z985 u81 81),(R (R Z4808 u8 8) u72 72),(R Z985 u81 81),(R Z985 u81 81)⟩,⟨(R u93 Z1580 93),Z6024,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u109 (R u103 Z2423 103) 109),(R Z7060 u104 104),(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩⟩,⟨⟨Z292,Z3491,Z292,Z292⟩,⟨Z1146,Z4925,Z1146,Z1146⟩,⟨Z1834,(R Z6370 u104 104),Z1834,Z1834⟩,⟨Z2640,(R Z7362 u104 104),Z2640,Z2640⟩⟩,⟨⟨Z519,Z3708,Z519,Z519⟩,⟨Z1344,Z5351,Z1344,Z1344⟩,⟨Z2047,(R Z6626 u104 104),Z2047,Z2047⟩,⟨(R Z2810 u39 39),Z7699,(R Z2810 u39 39),(R Z2810 u39 39)⟩⟩,⟨⟨(R u16 Z685 16),Z3885,(R u16 Z685 16),(R u16 Z685 16)⟩,⟨Z1447,(R (R Z5690 u60 60) u124 124),Z1447,Z1447⟩,⟨(R u108 Z2283 108),Z6813,(R u108 Z2283 108),(R u108 Z2283 108)⟩,⟨Z2999,Z7835,Z2999,Z2999⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3310,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u88 Z1020 88),(R (R Z4829 u8 8) u72 72),(R u88 Z1020 88),(R u88 Z1020 88)⟩,⟨(R u88 Z1643 88),Z6100,(R u88 Z1643 88),(R u88 Z1643 88)⟩,⟨(R u113 Z2511 113),(R Z7180 u104 104),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R u103 Z342 103),Z3536,(R u103 Z342 103),(R u103 Z342 103)⟩,⟨(R u88 Z1182 88),(R (R Z5044 u60 60) u124 124),(R u88 Z1182 88),(R u88 Z1182 88)⟩,⟨(R u45 Z1879 45),Z6430,(R u45 Z1879 45),(R u45 Z1879 45)⟩,⟨(R Z2676 u124 124),Z7394,(R Z2676 u124 124),(R Z2676 u124 124)⟩⟩,⟨⟨Z546,Z3765,Z546,Z546⟩,⟨Z1369,(R (R Z5387 u60 60) u124 124),Z1369,Z1369⟩,⟨Z2144,Z6682,Z2144,Z2144⟩,⟨Z2843,Z7725,Z2843,Z2843⟩⟩,⟨⟨Z776,(R (R Z4749 u8 8) u72 72),Z776,Z776⟩,⟨(R u93 Z1484 93),(R (R Z5750 u60 60) u124 124),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2316 109),Z6847,(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3044⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3183,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z920,(R (R Z4771 u8 8) u72 72),Z920,Z920⟩,⟨(R u29 Z1505 29),(R (R Z5869 u60 60) u124 124),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u45 Z2337 45),Z6877,(R u45 Z2337 45),(R u45 Z2337 45)⟩⟩,⟨⟨Z183,Z3353,Z183,Z183⟩,⟨(R u93 Z1077 93),(R (R Z4858 u8 8) u72 72),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R Z1759 u97 97),Z6212,(R Z1759 u97 97),(R Z1759 u97 97)⟩,⟨(R u113 Z2554 113),(R Z7266 u104 104),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z475,Z3617,Z475,Z475⟩,⟨(R u88 (R Z1250 u72 72) 88),(R (R Z5205 u60 60) u124 124),(R u88 (R Z1250 u72 72) 88),(R u88 (R Z1250 u72 72) 88)⟩,⟨Z1950,Z6534,Z1950,Z1950⟩,⟨Z2749,(R Z7545 u104 104),Z2749,Z2749⟩⟩,⟨⟨(R u16 Z571 16),Z3830,(R u16 Z571 16),(R u16 Z571 16)⟩,⟨Z1404,Z5462,Z1404,Z1404⟩,⟨Z2187,Z6753,Z2187,Z2187⟩,⟨Z2893,Z7766,Z2893,Z2893⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3237,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z958 u17 17),(R (R Z4792 u8 8) u72 72),(R Z958 u17 17),(R Z958 u17 17)⟩,⟨Z1552,Z5988,Z1552,Z1552⟩,⟨(R u45 Z2386 45),Z6989,(R u45 Z2386 45),(R u45 Z2386 45)⟩⟩,⟨⟨Z244,Z3428,Z244,Z244⟩,⟨Z1127,(R (R Z4896 u8 8) u72 72),Z1127,Z1127⟩,⟨(R u103 Z1809 103),Z6280,(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R u113 Z2602 113),Z7343,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z502,Z3653,Z502,Z502⟩,⟨Z1315,(R (R Z5307 u60 60) u124 124),Z1315,Z1315⟩,⟨(R u103 Z2021 103),Z6588,(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨Z2778,Z7618,Z2778,Z2778⟩⟩,⟨⟨(R u108 Z611 108),Z3873,(R u108 Z611 108),(R u108 Z611 108)⟩,⟨Z1425,Z5596,Z1425,Z1425⟩,⟨Z2229,Z6778,Z2229,Z2229⟩,⟨(R Z2972 u60 60),(R Z7805 u104 104),(R Z2972 u60 60),(R Z2972 u60 60)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3279,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z991,(R (R Z4812 u8 8) u72 72),Z991,Z991⟩,⟨(R u93 Z1590 93),Z6036,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u108 Z2467 108),(R Z7129 u104 104),(R u108 Z2467 108),(R u108 Z2467 108)⟩⟩,⟨⟨(R Z296 u72 72),Z3498,(R Z296 u72 72),(R Z296 u72 72)⟩,⟨Z1167,(R (R Z4949 u60 60) u124 124),Z1167,Z1167⟩,⟨(R u108 Z1846 108),Z6380,(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨(R Z2650 u60 60),(R Z7371 u104 104),(R Z2650 u60 60),(R Z2650 u60 60)⟩⟩,⟨⟨Z528,Z3719,Z528,Z528⟩,⟨Z1348,(R (R Z5360 u60 60) u124 124),Z1348,Z1348⟩,⟨(R (R Z2055 u8 8) u39 39),Z6660,(R (R Z2055 u8 8) u39 39),(R (R Z2055 u8 8) u39 39)⟩,⟨(R u103 Z2819 103),(R Z7706 u104 104),(R u103 Z2819 103),(R u103 Z2819 103)⟩⟩,⟨⟨(R Z719 u80 80),(R (R Z4735 u8 8) u72 72),(R Z719 u80 80),(R Z719 u80 80)⟩,⟨Z1456,(R (R Z5702 u60 60) u124 124),Z1456,Z1456⟩,⟨(R (R u108 Z2291 108) u124 124),Z6830,(R (R u108 Z2291 108) u124 124),(R (R u108 Z2291 108) u124 124)⟩,⟨Z3016,Z7846,Z3016,Z3016⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3314,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1024,(R (R Z4837 u8 8) u72 72),Z1024,Z1024⟩,⟨(R Z1655 u80 80),Z6132,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨Z2522,Z7187,Z2522,Z2522⟩⟩,⟨⟨(R Z347 u72 72),Z3574,(R Z347 u72 72),(R Z347 u72 72)⟩,⟨Z1187,Z5057,Z1187,Z1187⟩,⟨(R u109 Z1906 109),Z6444,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R Z2680 u124 124),(R Z7493 u104 104),(R Z2680 u124 124),(R Z2680 u124 124)⟩⟩,⟨⟨Z554,Z3774,Z554,Z554⟩,⟨Z1382,(R (R Z5400 u60 60) u124 124),Z1382,Z1382⟩,⟨(R Z2159 u44 44),Z6688,(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨Z2851,Z7736,Z2851,Z2851⟩⟩,⟨⟨(R u16 Z783 16),(R (R Z4753 u8 8) u72 72),(R u16 Z783 16),(R u16 Z783 16)⟩,⟨(R u93 Z1488 93),Z5759,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2320 109),Z6853,(R u109 Z2320 109),(R u109 Z2320 109)⟩,(R Z3049 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3202,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z926,(R (R Z4777 u8 8) u72 72),Z926,Z926⟩,⟨(R u29 Z1509 29),Z5950,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u109 Z2357 109),Z6895,(R u109 Z2357 109),(R u109 Z2357 109)⟩⟩,⟨⟨(R Z190 u72 72),Z3373,(R Z190 u72 72),(R Z190 u72 72)⟩,⟨Z1095,(R (R Z4869 u8 8) u72 72),Z1095,Z1095⟩,⟨(R Z1763 u97 97),Z6224,(R Z1763 u97 97),(R Z1763 u97 97)⟩,⟨(R u113 Z2558 113),(R Z7271 u104 104),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z483,Z3633,Z483,Z483⟩,⟨Z1254,(R (R Z5219 u60 60) u124 124),Z1254,Z1254⟩,⟨Z1968,Z6548,Z1968,Z1968⟩,⟨Z2756,Z7561,Z2756,Z2756⟩⟩,⟨⟨Z579,Z3848,Z579,Z579⟩,⟨Z1409,(R (R Z5500 u60 60) u124 124),Z1409,Z1409⟩,⟨Z2207,Z6758,Z2207,Z2207⟩,⟨(R u113 Z2928 113),(R Z7772 u104 104),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3259,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z967,(R (R Z4798 u8 8) u72 72),Z967,Z967⟩,⟨(R u29 Z1556 29),(R Z6000 u104 104),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u109 Z2409 109),(R Z7010 u104 104),(R u109 Z2409 109),(R u109 Z2409 109)⟩⟩,⟨⟨(R Z268 u8 8),Z3452,(R Z268 u8 8),(R Z268 u8 8)⟩,⟨(R u88 Z1133 88),(R (R (R (R Z4901 u8 8) u60 60) u72 72) u124 124),(R u88 Z1133 88),(R u88 Z1133 88)⟩,⟨Z1819,Z6292,Z1819,Z1819⟩,⟨(R u113 Z2612 113),Z7350,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z506,Z3675,Z506,Z506⟩,⟨Z1327,Z5317,Z1327,Z1327⟩,⟨(R (R u103 Z2025 103) u104 104),(R Z6606 u104 104),(R (R u103 Z2025 103) u104 104),(R (R u103 Z2025 103) u104 104)⟩,⟨Z2783,Z7688,Z2783,Z2783⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z3877,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R Z1437 u60 60),Z5618,(R Z1437 u60 60),(R Z1437 u60 60)⟩,⟨(R u108 Z2269 108),Z6800,(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨Z2991,(R Z7809 u104 104),Z2991,Z2991⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3293,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z998,(R (R Z4817 u8 8) u72 72),Z998,Z998⟩,⟨(R u93 Z1594 93),Z6064,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u49 Z2491 49),(R Z7146 u104 104),(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨Z314,Z3505,Z314,Z314⟩,⟨(R Z1172 u24 24),Z4981,(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨(R u108 Z1853 108),Z6400,(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨(R Z2654 u60 60),(R Z7376 u104 104),(R Z2654 u60 60),(R Z2654 u60 60)⟩⟩,⟨⟨Z536,Z3735,Z536,Z536⟩,⟨Z1354,Z5376,Z1354,Z1354⟩,⟨(R u109 Z2110 109),Z6668,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R u103 Z2827 103),(R Z7710 u104 104),(R u103 Z2827 103),(R u103 Z2827 103)⟩⟩,⟨⟨Z724,(R (R Z4739 u8 8) u72 72),Z724,Z724⟩,⟨(R Z1464 u124 124),(R (R Z5722 u60 60) u124 124),(R Z1464 u124 124),(R Z1464 u124 124)⟩,⟨(R u45 Z2299 45),Z6837,(R u45 Z2299 45),(R u45 Z2299 45)⟩,(R Z3022 u60 60)⟩⟩,⟨⟨⟨Z161,Z3318,Z161,Z161⟩,⟨(R u88 Z1028 88),(R (R Z4844 u8 8) u72 72),(R u88 Z1028 88),(R u88 Z1028 88)⟩,⟨Z1729,Z6152,Z1729,Z1729⟩,⟨(R u49 Z2526 49),(R Z7240 u104 104),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z429,Z3582,Z429,Z429⟩,⟨(R u88 Z1228 88),Z5115,(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨Z1925,Z6498,Z1925,Z1925⟩,⟨(R u113 Z2708 113),(R Z7514 u104 104),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z558,Z3797,Z558,Z558⟩,⟨Z1389,Z5408,Z1389,Z1389⟩,⟨Z2170,Z6704,Z2170,Z2170⟩,⟨(R Z2864 u24 24),(R Z7742 u104 104),(R Z2864 u24 24),(R Z2864 u24 24)⟩⟩,⟨⟨(R u16 Z790 16),(R (R Z4757 u8 8) u72 72),(R u16 Z790 16),(R u16 Z790 16)⟩,⟨(R u93 Z1492 93),(R (R Z5799 u60 60) u124 124),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 Z2324 109),(R Z6858 u104 104),(R u109 Z2324 109),(R u109 Z2324 109)⟩,(R u45 (R u29 Z3115 29) 45)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3208,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z930 u81 81),(R (R Z4782 u8 8) u72 72),(R Z930 u81 81),(R Z930 u81 81)⟩,⟨(R u93 Z1529 93),Z5964,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u109 Z2361 109),(R Z6951 u104 104),(R u109 Z2361 109),(R u109 Z2361 109)⟩⟩,⟨⟨Z194,Z3386,Z194,Z194⟩,⟨(R Z1117 u24 24),(R (R Z4874 u8 8) u72 72),(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨(R (R Z1787 u33 33) u39 39),Z6250,(R (R Z1787 u33 33) u39 39),(R (R Z1787 u33 33) u39 39)⟩,⟨(R u49 Z2578 49),Z7285,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z492,Z3641,Z492,Z492⟩,⟨(R u93 Z1287 93),Z5253,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R Z1973 u104 104),Z6560,(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨Z2764,Z7583,Z2764,Z2764⟩⟩,⟨⟨Z594,Z3853,Z594,Z594⟩,⟨Z1413,(R (R Z5529 u60 60) u124 124),Z1413,Z1413⟩,⟨(R u108 Z2217 108),Z6766,(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨Z2942,Z7782,Z2942,Z2942⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3264,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z979,(R (R Z4802 u8 8) u72 72),Z979,Z979⟩,⟨(R u29 Z1566 29),Z6012,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u109 (R u103 Z2419 103) 109),Z7023,(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩⟩,⟨⟨Z281,Z3470,Z281,Z281⟩,⟨(R u88 Z1137 88),Z4907,(R u88 Z1137 88),(R u88 Z1137 88)⟩,⟨Z1825,Z6358,Z1825,Z1825⟩,⟨(R u113 Z2616 113),Z7356,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z510,Z3691,Z510,Z510⟩,⟨Z1335,Z5342,Z1335,Z1335⟩,⟨(R u103 Z2029 103),(R Z6616 u104 104),(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨Z2787,Z7694,Z2787,Z2787⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z3881,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨Z1441,(R (R Z5650 u60 60) u124 124),Z1441,Z1441⟩,⟨(R u108 Z2275 108),Z6807,(R u108 Z2275 108),(R u108 Z2275 108)⟩,⟨(R Z2995 u124 124),(R Z7816 u104 104),(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3300,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1005,(R (R Z4824 u8 8) u72 72),Z1005,Z1005⟩,⟨(R u16 Z1625 16),Z6080,(R u16 Z1625 16),(R u16 Z1625 16)⟩,⟨(R u49 (R (R Z2505 u17 17) u33 33) 49),Z7164,(R u49 (R (R Z2505 u17 17) u33 33) 49),(R u49 (R (R Z2505 u17 17) u33 33) 49)⟩⟩,⟨⟨(R (R Z325 u8 8) u39 39),Z3528,(R (R Z325 u8 8) u39 39),(R (R Z325 u8 8) u39 39)⟩,⟨(R u88 Z1178 88),Z5001,(R u88 Z1178 88),(R u88 Z1178 88)⟩,⟨Z1860,Z6416,Z1860,Z1860⟩,⟨Z2667,Z7387,Z2667,Z2667⟩⟩,⟨⟨Z542,Z3758,Z542,Z542⟩,⟨Z1358,Z5380,Z1358,Z1358⟩,⟨(R u109 Z2122 109),Z6676,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u103 Z2833 103),Z7721,(R u103 Z2833 103),(R u103 Z2833 103)⟩⟩,⟨⟨(R Z771 u80 80),(R (R Z4745 u8 8) u72 72),(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u29 Z1473 29),(R (R Z5744 u60 60) u124 124),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u45 Z2312 45),Z6842,(R u45 Z2312 45),(R u45 Z2312 45)⟩,Z3037⟩⟩,⟨⟨⟨Z165,Z3325,Z165,Z165⟩,⟨(R u88 Z1033 88),(R (R Z4848 u8 8) u72 72),(R u88 Z1033 88),(R u88 Z1033 88)⟩,⟨(R Z1736 u33 33),Z6180,(R Z1736 u33 33),(R Z1736 u33 33)⟩,⟨(R u49 Z2530 49),Z7245,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R u65 Z446 65),Z3591,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u88 Z1234 88),(R (R Z5135 u60 60) u124 124),(R u88 Z1234 88),(R u88 Z1234 88)⟩,⟨Z1937,Z6510,Z1937,Z1937⟩,⟨Z2731,(R Z7523 u104 104),Z2731,Z2731⟩⟩,⟨⟨Z562,Z3813,Z562,Z562⟩,⟨Z1393,Z5414,Z1393,Z1393⟩,⟨(R u108 Z2174 108),Z6720,(R u108 Z2174 108),(R u108 Z2174 108)⟩,⟨Z2871,(R Z7746 u104 104),Z2871,Z2871⟩⟩,⟨⟨(R u16 (R Z799 u8 8) 16),(R (R Z4763 u8 8) u72 72),(R u16 (R Z799 u8 8) 16),(R u16 (R Z799 u8 8) 16)⟩,⟨(R u93 Z1496 93),(R (R Z5847 u60 60) u124 124),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨Z2329,(R Z6862 u104 104),Z2329,Z2329⟩,(R u109 (R u93 Z3150 93) 109)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3180,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z906 u17 17),(R (R Z4768 u8 8) u72 72),(R Z906 u17 17),(R Z906 u17 17)⟩,⟨(R u29 Z1502 29),(R (R Z5866 u60 60) u124 124),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u45 Z2334 45),Z6874,(R u45 Z2334 45),(R u45 Z2334 45)⟩⟩,⟨⟨Z177,Z3339,Z177,Z177⟩,⟨(R u29 Z1044 29),(R (R Z4855 u8 8) u72 72),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1755,Z6200,Z1755,Z1755⟩,⟨(R u113 Z2551 113),Z7259,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z469,Z3613,Z469,Z469⟩,⟨(R u88 Z1245 88),Z5197,(R u88 Z1245 88),(R u88 Z1245 88)⟩,⟨Z1946,Z6524,Z1946,Z1946⟩,⟨Z2743,(R Z7542 u104 104),Z2743,Z2743⟩⟩,⟨⟨Z567,Z3825,Z567,Z567⟩,⟨Z1401,(R (R Z5440 u60 60) u124 124),Z1401,Z1401⟩,⟨Z2179,Z6726,Z2179,Z2179⟩,⟨(R u88 Z2881 88),Z7758,(R u88 Z2881 88),(R u88 Z2881 88)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3233,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z936,(R (R Z4788 u8 8) u72 72),Z936,Z936⟩,⟨(R u93 Z1534 93),Z5978,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨Z2381,(R Z6984 u104 104),Z2381,Z2381⟩⟩,⟨⟨(R u65 Z232 65),Z3422,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u88 Z1122 88),(R (R Z4888 u8 8) u72 72),(R u88 Z1122 88),(R u88 Z1122 88)⟩,⟨(R u103 Z1797 103),Z6272,(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨(R u49 Z2589 49),Z7323,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z499,Z3649,Z499,Z499⟩,⟨Z1307,Z5283,Z1307,Z1307⟩,⟨(R u103 Z2016 103),Z6580,(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨Z2774,(R Z7609 u104 104),Z2774,Z2774⟩⟩,⟨⟨Z605,Z3861,Z605,Z605⟩,⟨Z1419,Z5592,Z1419,Z1419⟩,⟨(R u108 Z2223 108),Z6773,(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨(R Z2968 u60 60),Z7794,(R Z2968 u60 60),(R Z2968 u60 60)⟩⟩⟩,⟨⟨⟨Z88,Z3273,Z88,Z88⟩,⟨(R Z986 u81 81),(R (R Z4809 u8 8) u72 72),(R Z986 u81 81),(R Z986 u81 81)⟩,⟨(R u93 Z1581 93),Z6026,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u109 Z2424 109),Z7066,(R u109 Z2424 109),(R u109 Z2424 109)⟩⟩,⟨⟨Z293,Z3493,Z293,Z293⟩,⟨Z1148,(R (R Z4934 u60 60) u124 124),Z1148,Z1148⟩,⟨Z1837,(R Z6371 u104 104),Z1837,Z1837⟩,⟨Z2644,Z7364,Z2644,Z2644⟩⟩,⟨⟨Z522,Z3710,Z522,Z522⟩,⟨Z1345,Z5353,Z1345,Z1345⟩,⟨(R Z2051 u39 39),(R Z6628 u104 104),(R Z2051 u39 39),(R Z2051 u39 39)⟩,⟨(R Z2813 u39 39),Z7702,(R Z2813 u39 39),(R Z2813 u39 39)⟩⟩,⟨⟨Z696,Z3886,Z696,Z696⟩,⟨Z1450,(R (R Z5695 u60 60) u124 124),Z1450,Z1450⟩,⟨(R u108 Z2286 108),Z6815,(R u108 Z2286 108),(R u108 Z2286 108)⟩,⟨Z3011,Z7840,Z3011,Z3011⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z3311 u124 124),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u88 Z1021 88),(R (R Z4831 u8 8) u72 72),(R u88 Z1021 88),(R u88 Z1021 88)⟩,⟨Z1645,Z6120,Z1645,Z1645⟩,⟨(R u113 Z2512 113),Z7182,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R u103 Z344 103),Z3540,(R u103 Z344 103),(R u103 Z344 103)⟩,⟨(R u88 Z1183 88),(R (R Z5051 u60 60) u124 124),(R u88 Z1183 88),(R u88 Z1183 88)⟩,⟨(R u45 Z1880 45),Z6432,(R u45 Z1880 45),(R u45 Z1880 45)⟩,⟨Z2677,Z7396,Z2677,Z2677⟩⟩,⟨⟨Z547,Z3767,Z547,Z547⟩,⟨Z1370,Z5388,Z1370,Z1370⟩,⟨Z2156,Z6683,Z2156,Z2156⟩,⟨Z2845,Z7727,Z2845,Z2845⟩⟩,⟨⟨(R u16 Z778 16),(R (R Z4750 u8 8) u72 72),(R u16 Z778 16),(R u16 Z778 16)⟩,⟨(R u93 Z1485 93),(R (R Z5751 u60 60) u124 124),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2317 109),(R Z6848 u104 104),(R u109 Z2317 109),(R u109 Z2317 109)⟩,(R Z3046 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3195,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z922,(R (R Z4772 u8 8) u72 72),Z922,Z922⟩,⟨(R u29 Z1506 29),(R (R Z5870 u60 60) u124 124),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u45 Z2338 45),Z6880,(R u45 Z2338 45),(R u45 Z2338 45)⟩⟩,⟨⟨Z187,Z3355,Z187,Z187⟩,⟨(R u93 Z1082 93),(R (R Z4859 u8 8) u72 72),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R Z1760 u97 97),Z6214,(R Z1760 u97 97),(R Z1760 u97 97)⟩,⟨(R u113 Z2555 113),(R Z7267 u104 104),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z478,Z3619,Z478,Z478⟩,⟨(R u88 (R Z1251 u72 72) 88),Z5213,(R u88 (R Z1251 u72 72) 88),(R u88 (R Z1251 u72 72) 88)⟩,⟨Z1956,Z6536,Z1956,Z1956⟩,⟨Z2750,Z7552,Z2750,Z2750⟩⟩,⟨⟨Z573,Z3842,Z573,Z573⟩,⟨Z1406,Z5464,Z1406,Z1406⟩,⟨Z2189,Z6754,Z2189,Z2189⟩,⟨(R u49 Z2895 49),Z7767,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3242,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z959 u17 17),(R (R Z4794 u8 8) u72 72),(R Z959 u17 17),(R Z959 u17 17)⟩,⟨Z1553,Z5992,Z1553,Z1553⟩,⟨(R u45 Z2394 45),Z6990,(R u45 Z2394 45),(R u45 Z2394 45)⟩⟩,⟨⟨Z247,Z3430,Z247,Z247⟩,⟨Z1128,(R (R (R (R Z4898 u8 8) u60 60) u72 72) u124 124),Z1128,Z1128⟩,⟨(R u103 Z1810 103),Z6284,(R u103 Z1810 103),(R u103 Z1810 103)⟩,⟨(R u113 Z2603 113),(R Z7345 u104 104),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z503,Z3658,Z503,Z503⟩,⟨Z1321,Z5308,Z1321,Z1321⟩,⟨(R u103 Z2022 103),Z6592,(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨Z2780,Z7620,Z2780,Z2780⟩⟩,⟨⟨(R Z612 u80 80),Z3874,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨Z1427,Z5597,Z1427,Z1427⟩,⟨Z2231,Z6793,Z2231,Z2231⟩,⟨Z2979,(R Z7806 u104 104),Z2979,Z2979⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3280,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z992,(R (R Z4813 u8 8) u72 72),Z992,Z992⟩,⟨(R u93 Z1591 93),Z6052,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u108 Z2473 108),Z7131,(R u108 Z2473 108),(R u108 Z2473 108)⟩⟩,⟨⟨(R Z297 u72 72),Z3500,(R Z297 u72 72),(R Z297 u72 72)⟩,⟨(R Z1169 u24 24),Z4969,(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨Z1847,Z6382,Z1847,Z1847⟩,⟨Z2651,(R Z7372 u104 104),Z2651,Z2651⟩⟩,⟨⟨Z531,Z3722,Z531,Z531⟩,⟨Z1349,(R (R Z5370 u60 60) u124 124),Z1349,Z1349⟩,⟨Z2083,Z6662,Z2083,Z2083⟩,⟨(R u103 Z2821 103),(R Z7707 u104 104),(R u103 Z2821 103),(R u103 Z2821 103)⟩⟩,⟨⟨(R Z720 u80 80),(R (R Z4736 u8 8) u72 72),(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R Z1461 u124 124),(R (R Z5705 u60 60) u124 124),(R Z1461 u124 124),(R Z1461 u124 124)⟩,⟨(R (R u108 Z2292 108) u124 124),(R Z6831 u104 104),(R (R u108 Z2292 108) u124 124),(R (R u108 Z2292 108) u124 124)⟩,⟨Z3018,Z7847,Z3018,Z3018⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z3315 u124 124),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1025,(R (R Z4838 u8 8) u72 72),Z1025,Z1025⟩,⟨Z1712,(R Z6140 u104 104),Z1712,Z1712⟩,⟨(R u49 Z2523 49),Z7204,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z406,Z3575,Z406,Z406⟩,⟨Z1190,(R (R Z5070 u60 60) u124 124),Z1190,Z1190⟩,⟨(R u109 (R u103 Z1911 103) 109),Z6448,(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨Z2681,Z7495,Z2681,Z2681⟩⟩,⟨⟨Z555,Z3793,Z555,Z555⟩,⟨Z1383,Z5401,Z1383,Z1383⟩,⟨(R u108 Z2164 108),Z6692,(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨Z2852,Z7738,Z2852,Z2852⟩⟩,⟨⟨(R u16 Z784 16),(R (R Z4754 u8 8) u72 72),(R u16 Z784 16),(R u16 Z784 16)⟩,⟨(R u93 Z1489 93),Z5760,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2321 109),Z6854,(R u109 Z2321 109),(R u109 Z2321 109)⟩,(R Z3050 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3205,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z927,(R (R Z4779 u8 8) u72 72),Z927,Z927⟩,⟨(R u29 Z1510 29),Z5956,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u109 Z2358 109),Z6898,(R u109 Z2358 109),(R u109 Z2358 109)⟩⟩,⟨⟨Z191,Z3375,Z191,Z191⟩,⟨Z1101,(R (R Z4871 u8 8) u72 72),Z1101,Z1101⟩,⟨Z1765,Z6228,Z1765,Z1765⟩,⟨Z2575,Z7278,Z2575,Z2575⟩⟩,⟨⟨Z486,Z3635,Z486,Z486⟩,⟨(R u29 Z1255 29),Z5220,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z1969,Z6550,Z1969,Z1969⟩,⟨Z2757,Z7565,Z2757,Z2757⟩⟩,⟨⟨(R u16 Z582 16),Z3849,(R u16 Z582 16),(R u16 Z582 16)⟩,⟨Z1410,(R (R Z5503 u60 60) u124 124),Z1410,Z1410⟩,⟨Z2209,Z6759,Z2209,Z2209⟩,⟨(R u113 Z2933 113),(R Z7773 u104 104),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3260,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z968,(R (R Z4799 u8 8) u72 72),Z968,Z968⟩,⟨(R u29 Z1557 29),Z6006,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u109 (R u103 Z2410 103) 109),(R Z7011 u104 104),(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩⟩,⟨⟨(R Z269 u8 8),Z3456,(R Z269 u8 8),(R Z269 u8 8)⟩,⟨(R u88 Z1134 88),(R (R (R (R Z4902 u8 8) u60 60) u72 72) u124 124),(R u88 Z1134 88),(R u88 Z1134 88)⟩,⟨Z1821,Z6350,Z1821,Z1821⟩,⟨(R u113 Z2613 113),Z7351,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z507,Z3677,Z507,Z507⟩,⟨Z1328,Z5318,Z1328,Z1328⟩,⟨(R (R u103 Z2026 103) u104 104),(R Z6608 u104 104),(R (R u103 Z2026 103) u104 104),(R (R u103 Z2026 103) u104 104)⟩,⟨Z2784,(R Z7689 u104 104),Z2784,Z2784⟩⟩,⟨⟨(R u45 (R u29 Z637 29) 45),Z3878,(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨(R Z1438 u60 60),(R (R Z5622 u60 60) u124 124),(R Z1438 u60 60),(R Z1438 u60 60)⟩,⟨(R u108 Z2270 108),Z6801,(R u108 Z2270 108),(R u108 Z2270 108)⟩,⟨Z2992,(R Z7810 u104 104),Z2992,Z2992⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3294,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z999,(R (R Z4819 u8 8) u72 72),Z999,Z999⟩,⟨(R u93 Z1595 93),Z6068,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u49 Z2492 49),(R Z7147 u104 104),(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨(R Z321 u8 8),Z3506,(R Z321 u8 8),(R Z321 u8 8)⟩,⟨(R Z1173 u24 24),(R (R Z4988 u60 60) u124 124),(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨Z1854,Z6406,Z1854,Z1854⟩,⟨Z2660,Z7383,Z2660,Z2660⟩⟩,⟨⟨Z537,Z3738,Z537,Z537⟩,⟨Z1355,Z5377,Z1355,Z1355⟩,⟨(R u109 Z2115 109),Z6670,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R u103 Z2829 103),(R Z7711 u104 104),(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨(R u16 Z729 16),(R (R Z4740 u8 8) u72 72),(R u16 Z729 16),(R u16 Z729 16)⟩,⟨(R Z1465 u124 124),(R (R Z5735 u60 60) u124 124),(R Z1465 u124 124),(R Z1465 u124 124)⟩,⟨(R u45 Z2302 45),Z6838,(R u45 Z2302 45),(R u45 Z2302 45)⟩,(R Z3023 u60 60)⟩⟩,⟨⟨⟨(R Z162 u8 8),Z3319,(R Z162 u8 8),(R Z162 u8 8)⟩,⟨Z1029,(R (R Z4845 u8 8) u72 72),Z1029,Z1029⟩,⟨Z1730,Z6168,Z1730,Z1730⟩,⟨(R u49 Z2527 49),Z7242,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨(R u65 Z434 65),Z3585,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u88 Z1229 88),Z5118,(R u88 Z1229 88),(R u88 Z1229 88)⟩,⟨Z1930,Z6500,Z1930,Z1930⟩,⟨(R u113 Z2713 113),Z7516,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z559,Z3799,Z559,Z559⟩,⟨Z1390,(R (R Z5409 u60 60) u124 124),Z1390,Z1390⟩,⟨Z2171,Z6708,Z2171,Z2171⟩,⟨Z2867,(R Z7743 u104 104),Z2867,Z2867⟩⟩,⟨⟨(R u16 Z793 16),(R (R Z4758 u8 8) u72 72),(R u16 Z793 16),(R u16 Z793 16)⟩,⟨(R u93 Z1493 93),Z5800,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2325 109),(R Z6859 u104 104),(R u109 Z2325 109),(R u109 Z2325 109)⟩,(R u45 (R u29 Z3121 29) 45)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3209,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z931 u81 81),(R (R Z4783 u8 8) u72 72),(R Z931 u81 81),(R Z931 u81 81)⟩,⟨(R u93 Z1530 93),Z5966,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u109 Z2362 109),Z6953,(R u109 Z2362 109),(R u109 Z2362 109)⟩⟩,⟨⟨(R u1 Z195 1),Z3403,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R Z1118 u24 24),(R (R Z4875 u8 8) u72 72),(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨(R (R Z1788 u33 33) u39 39),Z6252,(R (R Z1788 u33 33) u39 39),(R (R Z1788 u33 33) u39 39)⟩,⟨(R u49 Z2579 49),Z7291,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z495,Z3642,Z495,Z495⟩,⟨(R u93 Z1292 93),(R (R Z5255 u60 60) u124 124),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R Z1974 u104 104),Z6564,(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨Z2770,(R Z7589 u104 104),Z2770,Z2770⟩⟩,⟨⟨(R u108 Z595 108),Z3854,(R u108 Z595 108),(R u108 Z595 108)⟩,⟨Z1414,Z5531,Z1414,Z1414⟩,⟨(R u108 Z2218 108),Z6768,(R u108 Z2218 108),(R u108 Z2218 108)⟩,⟨Z2946,Z7784,Z2946,Z2946⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3266,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z982,(R (R Z4803 u8 8) u72 72),Z982,Z982⟩,⟨(R u29 Z1567 29),Z6016,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u109 Z2420 109),Z7028,(R u109 Z2420 109),(R u109 Z2420 109)⟩⟩,⟨⟨Z282,Z3471,Z282,Z282⟩,⟨Z1138,(R (R Z4918 u60 60) u124 124),Z1138,Z1138⟩,⟨Z1828,Z6360,Z1828,Z1828⟩,⟨(R u113 Z2617 113),Z7357,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z511,Z3694,Z511,Z511⟩,⟨Z1336,Z5345,Z1336,Z1336⟩,⟨Z2041,(R Z6620 u104 104),Z2041,Z2041⟩,⟨Z2791,Z7695,Z2791,Z2791⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z3882,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨Z1442,(R (R Z5660 u60 60) u124 124),Z1442,Z1442⟩,⟨(R u108 Z2277 108),Z6809,(R u108 Z2277 108),(R u108 Z2277 108)⟩,⟨(R Z2996 u124 124),(R Z7817 u104 104),(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3304,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1009,(R (R Z4825 u8 8) u72 72),Z1009,Z1009⟩,⟨(R Z1628 u24 24),Z6082,(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u113 Z2506 113),Z7165,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨(R Z326 u39 39),Z3530,(R Z326 u39 39),(R Z326 u39 39)⟩,⟨(R u88 Z1179 88),(R (R Z5009 u60 60) u124 124),(R u88 Z1179 88),(R u88 Z1179 88)⟩,⟨(R u108 Z1864 108),(R Z6420 u104 104),(R u108 Z1864 108),(R u108 Z1864 108)⟩,⟨Z2670,Z7390,Z2670,Z2670⟩⟩,⟨⟨Z543,Z3759,Z543,Z543⟩,⟨Z1359,Z5381,Z1359,Z1359⟩,⟨(R u109 Z2128 109),Z6678,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z2835,Z7722,Z2835,Z2835⟩⟩,⟨⟨(R Z772 u80 80),(R (R Z4746 u8 8) u72 72),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u29 Z1474 29),Z5745,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u109 Z2313 109),Z6843,(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3038⟩⟩,⟨⟨⟨(R Z166 u8 8),Z3326,(R Z166 u8 8),(R Z166 u8 8)⟩,⟨(R u88 Z1034 88),(R (R Z4849 u8 8) u72 72),(R u88 Z1034 88),(R u88 Z1034 88)⟩,⟨Z1749,Z6184,Z1749,Z1749⟩,⟨(R u49 Z2531 49),Z7248,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R u65 Z447 65),Z3593,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u88 Z1236 88),(R (R Z5145 u60 60) u124 124),(R u88 Z1236 88),(R u88 Z1236 88)⟩,⟨Z1938,Z6512,Z1938,Z1938⟩,⟨Z2734,Z7525,Z2734,Z2734⟩⟩,⟨⟨Z563,Z3820,Z563,Z563⟩,⟨Z1394,(R (R Z5415 u60 60) u124 124),Z1394,Z1394⟩,⟨(R u108 Z2175 108),Z6721,(R u108 Z2175 108),(R u108 Z2175 108)⟩,⟨(R u88 Z2873 88),(R Z7747 u104 104),(R u88 Z2873 88),(R u88 Z2873 88)⟩⟩,⟨⟨(R u16 Z800 16),(R (R Z4764 u8 8) u72 72),(R u16 Z800 16),(R u16 Z800 16)⟩,⟨(R u93 Z1497 93),(R (R Z5850 u60 60) u124 124),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u45 Z2330 45),Z6869,(R u45 Z2330 45),(R u45 Z2330 45)⟩,(R u109 (R u93 Z3151 93) 109)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3181,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R Z907 u17 17),(R (R Z4769 u8 8) u72 72),(R Z907 u17 17),(R Z907 u17 17)⟩,⟨(R u29 Z1503 29),(R (R Z5867 u60 60) u124 124),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u45 Z2335 45),Z6875,(R u45 Z2335 45),(R u45 Z2335 45)⟩⟩,⟨⟨Z181,Z3351,Z181,Z181⟩,⟨(R u93 Z1070 93),(R (R (R (R Z4856 u8 8) u60 60) u72 72) u124 124),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1756,(R Z6204 u104 104),Z1756,Z1756⟩,⟨(R u113 Z2552 113),Z7260,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z471,Z3614,Z471,Z471⟩,⟨(R u88 (R Z1248 u72 72) 88),Z5199,(R u88 (R Z1248 u72 72) 88),(R u88 (R Z1248 u72 72) 88)⟩,⟨Z1947,Z6528,Z1947,Z1947⟩,⟨Z2744,(R Z7543 u104 104),Z2744,Z2744⟩⟩,⟨⟨Z568,Z3826,Z568,Z568⟩,⟨Z1402,(R (R Z5451 u60 60) u124 124),Z1402,Z1402⟩,⟨Z2180,Z6743,Z2180,Z2180⟩,⟨(R u88 Z2884 88),Z7760,(R u88 Z2884 88),(R u88 Z2884 88)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3234,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z941,(R (R Z4789 u8 8) u72 72),Z941,Z941⟩,⟨(R u93 Z1535 93),Z5980,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u45 Z2383 45),Z6986,(R u45 Z2383 45),(R u45 Z2383 45)⟩⟩,⟨⟨(R u65 Z233 65),Z3424,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u88 Z1124 88),(R (R (R (R Z4891 u8 8) u60 60) u72 72) u124 124),(R u88 Z1124 88),(R u88 Z1124 88)⟩,⟨(R u103 Z1798 103),Z6274,(R u103 Z1798 103),(R u103 Z1798 103)⟩,⟨(R u49 Z2590 49),Z7330,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z500,Z3651,Z500,Z500⟩,⟨Z1309,(R (R Z5295 u60 60) u124 124),Z1309,Z1309⟩,⟨(R u103 Z2019 103),Z6582,(R u103 Z2019 103),(R u103 Z2019 103)⟩,⟨Z2775,(R Z7610 u104 104),Z2775,Z2775⟩⟩,⟨⟨(R u108 Z606 108),Z3866,(R u108 Z606 108),(R u108 Z606 108)⟩,⟨Z1421,Z5594,Z1421,Z1421⟩,⟨(R u108 Z2224 108),Z6774,(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨(R Z2969 u60 60),Z7796,(R Z2969 u60 60),(R Z2969 u60 60)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3274,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R Z988 u81 81),(R (R (R (R Z4810 u8 8) u60 60) u72 72) u124 124),(R Z988 u81 81),(R Z988 u81 81)⟩,⟨(R u93 Z1582 93),Z6028,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨Z2435,(R Z7087 u104 104),Z2435,Z2435⟩⟩,⟨⟨(R Z294 u72 72),Z3495,(R Z294 u72 72),(R Z294 u72 72)⟩,⟨Z1160,Z4940,Z1160,Z1160⟩,⟨(R Z1842 u44 44),(R Z6372 u104 104),(R Z1842 u44 44),(R Z1842 u44 44)⟩,⟨Z2647,Z7368,Z2647,Z2647⟩⟩,⟨⟨Z524,Z3716,Z524,Z524⟩,⟨Z1346,Z5354,Z1346,Z1346⟩,⟨(R (R Z2052 u8 8) u39 39),Z6654,(R (R Z2052 u8 8) u39 39),(R (R Z2052 u8 8) u39 39)⟩,⟨Z2815,Z7703,Z2815,Z2815⟩⟩,⟨⟨Z715,(R (R Z4733 u8 8) u72 72),Z715,Z715⟩,⟨Z1451,Z5696,Z1451,Z1451⟩,⟨(R (R u108 Z2289 108) u124 124),Z6817,(R (R u108 Z2289 108) u124 124),(R (R u108 Z2289 108) u124 124)⟩,⟨Z3012,Z7843,Z3012,Z3012⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z3312 u124 124),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u88 Z1022 88),(R (R Z4834 u8 8) u72 72),(R u88 Z1022 88),(R u88 Z1022 88)⟩,⟨(R u88 Z1647 88),Z6126,(R u88 Z1647 88),(R u88 Z1647 88)⟩,⟨(R u113 Z2515 113),Z7183,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R u103 Z345 103),Z3566,(R u103 Z345 103),(R u103 Z345 103)⟩,⟨(R u88 Z1184 88),(R (R Z5054 u60 60) u124 124),(R u88 Z1184 88),(R u88 Z1184 88)⟩,⟨(R u109 (R u103 Z1899 103) 109),Z6436,(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨(R Z2678 u124 124),Z7397,(R Z2678 u124 124),(R Z2678 u124 124)⟩⟩,⟨⟨Z550,Z3769,Z550,Z550⟩,⟨Z1380,Z5389,Z1380,Z1380⟩,⟨(R Z2157 u44 44),Z6684,(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨Z2846,(R Z7733 u104 104),Z2846,Z2846⟩⟩,⟨⟨(R u16 Z780 16),(R (R Z4751 u8 8) u72 72),(R u16 Z780 16),(R u16 Z780 16)⟩,⟨(R u93 Z1486 93),Z5752,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2318 109),Z6850,(R u109 Z2318 109),(R u109 Z2318 109)⟩,(R Z3047 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3196,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z923,(R (R Z4773 u8 8) u72 72),Z923,Z923⟩,⟨(R u29 Z1507 29),(R (R Z5872 u60 60) u124 124),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u45 Z2339 45),Z6882,(R u45 Z2339 45),(R u45 Z2339 45)⟩⟩,⟨⟨(R Z188 u72 72),Z3357,(R Z188 u72 72),(R Z188 u72 72)⟩,⟨(R u93 Z1083 93),(R (R Z4864 u8 8) u72 72),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R Z1761 u97 97),Z6216,(R Z1761 u97 97),(R Z1761 u97 97)⟩,⟨(R u113 Z2556 113),(R Z7269 u104 104),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z479,Z3620,Z479,Z479⟩,⟨(R u88 (R Z1252 u72 72) 88),Z5217,(R u88 (R Z1252 u72 72) 88),(R u88 (R Z1252 u72 72) 88)⟩,⟨Z1957,(R Z6540 u104 104),Z1957,Z1957⟩,⟨Z2754,Z7554,Z2754,Z2754⟩⟩,⟨⟨(R u16 Z576 16),Z3843,(R u16 Z576 16),(R u16 Z576 16)⟩,⟨Z1407,Z5474,Z1407,Z1407⟩,⟨Z2204,Z6755,Z2204,Z2204⟩,⟨(R u113 Z2921 113),(R Z7770 u104 104),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3246,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z960 u17 17),(R (R (R (R Z4796 u8 8) u60 60) u72 72) u124 124),(R Z960 u17 17),(R Z960 u17 17)⟩,⟨(R u29 Z1554 29),Z5996,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u45 Z2395 45),Z6995,(R u45 Z2395 45),(R u45 Z2395 45)⟩⟩,⟨⟨Z256,Z3432,Z256,Z256⟩,⟨Z1131,(R (R Z4899 u8 8) u72 72),Z1131,Z1131⟩,⟨(R Z1815 u97 97),Z6286,(R Z1815 u97 97),(R Z1815 u97 97)⟩,⟨(R u113 Z2604 113),Z7348,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z504,Z3672,Z504,Z504⟩,⟨Z1322,(R (R Z5310 u60 60) u124 124),Z1322,Z1322⟩,⟨(R u103 Z2023 103),Z6596,(R u103 Z2023 103),(R u103 Z2023 103)⟩,⟨Z2781,Z7624,Z2781,Z2781⟩⟩,⟨⟨Z618,Z3875,Z618,Z618⟩,⟨Z1430,(R (R Z5605 u60 60) u124 124),Z1430,Z1430⟩,⟨Z2235,Z6795,Z2235,Z2235⟩,⟨Z2982,(R Z7807 u104 104),Z2982,Z2982⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3284,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z993,(R (R Z4814 u8 8) u72 72),Z993,Z993⟩,⟨(R u93 Z1592 93),Z6058,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R (R Z2485 u80 80) u104 104),Z7132,(R (R Z2485 u80 80) u104 104),(R (R Z2485 u80 80) u104 104)⟩⟩,⟨⟨(R Z299 u72 72),Z3501,(R Z299 u72 72),(R Z299 u72 72)⟩,⟨(R Z1170 u24 24),(R (R Z4976 u60 60) u124 124),(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨Z1848,Z6392,Z1848,Z1848⟩,⟨(R Z2652 u60 60),(R Z7374 u104 104),(R Z2652 u60 60),(R Z2652 u60 60)⟩⟩,⟨⟨Z533,Z3724,Z533,Z533⟩,⟨Z1350,Z5373,Z1350,Z1350⟩,⟨(R u45 Z2084 45),Z6664,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2822,(R Z7708 u104 104),Z2822,Z2822⟩⟩,⟨⟨(R Z721 u80 80),(R (R Z4737 u8 8) u72 72),(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R Z1462 u124 124),(R (R Z5706 u60 60) u124 124),(R Z1462 u124 124),(R Z1462 u124 124)⟩,⟨(R (R u108 Z2293 108) u124 124),Z6833,(R (R u108 Z2293 108) u124 124),(R (R u108 Z2293 108) u124 124)⟩,⟨Z3019,Z7848,Z3019,Z3019⟩⟩⟩,⟨⟨⟨Z141,(R Z3316 u124 124),Z141,Z141⟩,⟨(R u88 Z1026 88),(R (R Z4840 u8 8) u72 72),(R u88 Z1026 88),(R u88 Z1026 88)⟩,⟨Z1723,Z6148,Z1723,Z1723⟩,⟨(R u49 Z2524 49),(R Z7207 u104 104),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R u1 Z408 1),Z3579,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1193,Z5077,Z1193,Z1193⟩,⟨(R u109 (R u103 Z1912 103) 109),Z6494,(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨(R u49 Z2682 49),Z7496,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z556,Z3794,Z556,Z556⟩,⟨Z1386,(R (R Z5405 u60 60) u124 124),Z1386,Z1386⟩,⟨(R u108 Z2165 108),Z6696,(R u108 Z2165 108),(R u108 Z2165 108)⟩,⟨Z2854,Z7739,Z2854,Z2854⟩⟩,⟨⟨(R u16 Z787 16),(R (R Z4755 u8 8) u72 72),(R u16 Z787 16),(R u16 Z787 16)⟩,⟨(R u93 Z1490 93),(R (R Z5786 u60 60) u124 124),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2322 109),Z6855,(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3051⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),Z3206,(R (R (R u65 Z34 65) u81 81) u97 97),(R (R (R u65 Z34 65) u81 81) u97 97)⟩,⟨Z928,(R (R Z4780 u8 8) u72 72),Z928,Z928⟩,⟨(R u93 Z1527 93),Z5960,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u109 Z2359 109),Z6930,(R u109 Z2359 109),(R u109 Z2359 109)⟩⟩,⟨⟨(R Z192 u72 72),Z3382,(R Z192 u72 72),(R Z192 u72 72)⟩,⟨Z1114,(R (R Z4872 u8 8) u72 72),Z1114,Z1114⟩,⟨Z1773,Z6232,Z1773,Z1773⟩,⟨(R u49 Z2576 49),Z7281,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z488,Z3637,Z488,Z488⟩,⟨(R u93 Z1281 93),Z5235,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R Z1971 u104 104),Z6552,(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨Z2762,(R Z7580 u104 104),Z2762,Z2762⟩⟩,⟨⟨(R Z589 u44 44),Z3850,(R Z589 u44 44),(R Z589 u44 44)⟩,⟨Z1411,Z5521,Z1411,Z1411⟩,⟨(R Z2211 u44 44),Z6762,(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨(R u113 Z2934 113),(R Z7774 u104 104),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3261,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z970,(R (R Z4800 u8 8) u72 72),Z970,Z970⟩,⟨(R u29 Z1564 29),Z6008,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u109 Z2411 109),(R Z7013 u104 104),(R u109 Z2411 109),(R u109 Z2411 109)⟩⟩,⟨⟨(R Z270 u8 8),Z3458,(R Z270 u8 8),(R Z270 u8 8)⟩,⟨(R u88 Z1135 88),(R (R Z4903 u8 8) u72 72),(R u88 Z1135 88),(R u88 Z1135 88)⟩,⟨Z1822,Z6351,Z1822,Z1822⟩,⟨(R u113 Z2614 113),Z7353,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z508,Z3689,Z508,Z508⟩,⟨Z1329,Z5335,Z1329,Z1329⟩,⟨(R (R u103 Z2027 103) u104 104),(R Z6610 u104 104),(R (R u103 Z2027 103) u104 104),(R (R u103 Z2027 103) u104 104)⟩,⟨Z2785,Z7691,Z2785,Z2785⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z3879,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R Z1439 u60 60),(R (R Z5635 u60 60) u124 124),(R Z1439 u60 60),(R Z1439 u60 60)⟩,⟨(R u108 Z2272 108),Z6803,(R u108 Z2272 108),(R u108 Z2272 108)⟩,⟨(R Z2993 u124 124),(R Z7811 u104 104),(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3298,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1003,(R (R Z4822 u8 8) u72 72),Z1003,Z1003⟩,⟨Z1604,(R Z6072 u104 104),Z1604,Z1604⟩,⟨(R u49 Z2496 49),(R Z7149 u104 104),(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨(R (R Z322 u8 8) u39 39),Z3514,(R (R Z322 u8 8) u39 39),(R (R Z322 u8 8) u39 39)⟩,⟨(R u88 Z1175 88),Z4992,(R u88 Z1175 88),(R u88 Z1175 88)⟩,⟨(R u108 Z1858 108),Z6408,(R u108 Z1858 108),(R u108 Z1858 108)⟩,⟨Z2664,Z7385,Z2664,Z2664⟩⟩,⟨⟨Z539,Z3739,Z539,Z539⟩,⟨Z1356,Z5378,Z1356,Z1356⟩,⟨(R u109 Z2116 109),Z6672,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R u103 Z2830 103),Z7718,(R u103 Z2830 103),(R u103 Z2830 103)⟩⟩,⟨⟨Z750,(R (R Z4741 u8 8) u72 72),Z750,Z750⟩,⟨(R u29 Z1469 29),(R (R Z5740 u60 60) u124 124),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u45 Z2303 45),Z6839,(R u45 Z2303 45),(R u45 Z2303 45)⟩,(R Z3024 u60 60)⟩⟩,⟨⟨⟨(R Z163 u8 8),Z3320,(R Z163 u8 8),(R Z163 u8 8)⟩,⟨Z1030,(R (R (R (R Z4846 u8 8) u60 60) u72 72) u124 124),Z1030,Z1030⟩,⟨(R Z1733 u33 33),Z6170,(R Z1733 u33 33),(R Z1733 u33 33)⟩,⟨(R u49 Z2528 49),Z7243,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R u65 Z440 65),Z3586,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u88 Z1231 88),Z5120,(R u88 Z1231 88),(R u88 Z1231 88)⟩,⟨Z1935,(R Z6502 u104 104),Z1935,Z1935⟩,⟨(R u113 Z2714 113),Z7517,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z560,Z3800,Z560,Z560⟩,⟨Z1391,(R (R Z5412 u60 60) u124 124),Z1391,Z1391⟩,⟨Z2172,Z6712,Z2172,Z2172⟩,⟨Z2868,(R Z7744 u104 104),Z2868,Z2868⟩⟩,⟨⟨(R u16 Z796 16),(R (R Z4759 u8 8) u72 72),(R u16 Z796 16),(R u16 Z796 16)⟩,⟨(R u93 Z1494 93),(R (R Z5811 u60 60) u124 124),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2326 109),(R Z6860 u104 104),(R u109 Z2326 109),(R u109 Z2326 109)⟩,(R u109 (R u93 Z3141 93) 109)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3211,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z932 u81 81),(R (R Z4784 u8 8) u72 72),(R Z932 u81 81),(R Z932 u81 81)⟩,⟨(R u93 Z1531 93),Z5968,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u109 Z2363 109),Z6968,(R u109 Z2363 109),(R u109 Z2363 109)⟩⟩,⟨⟨(R u65 Z221 65),Z3417,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R Z1119 u24 24),(R (R Z4885 u8 8) u72 72),(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨(R Z1789 u33 33),Z6256,(R Z1789 u33 33),(R Z1789 u33 33)⟩,⟨(R u49 Z2586 49),(R Z7312 u104 104),(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨Z496,Z3644,Z496,Z496⟩,⟨(R u93 Z1293 93),(R (R Z5265 u60 60) u124 124),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z1975,Z6568,Z1975,Z1975⟩,⟨Z2771,(R Z7597 u104 104),Z2771,Z2771⟩⟩,⟨⟨Z599,Z3855,Z599,Z599⟩,⟨Z1415,(R (R Z5569 u60 60) u124 124),Z1415,Z1415⟩,⟨(R u108 Z2219 108),Z6769,(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨Z2952,Z7785,Z2952,Z2952⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3267,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z983 u81 81),(R (R Z4804 u8 8) u72 72),(R Z983 u81 81),(R Z983 u81 81)⟩,⟨(R u29 Z1568 29),Z6020,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u109 Z2421 109),Z7029,(R u109 Z2421 109),(R u109 Z2421 109)⟩⟩,⟨⟨Z290,Z3488,Z290,Z290⟩,⟨Z1139,Z4920,Z1139,Z1139⟩,⟨Z1830,Z6364,Z1830,Z1830⟩,⟨Z2626,Z7360,Z2626,Z2626⟩⟩,⟨⟨Z512,Z3697,Z512,Z512⟩,⟨Z1341,Z5346,Z1341,Z1341⟩,⟨Z2042,(R Z6622 u104 104),Z2042,Z2042⟩,⟨Z2796,Z7696,Z2796,Z2796⟩⟩,⟨⟨Z671,Z3883,Z671,Z671⟩,⟨Z1444,Z5666,Z1444,Z1444⟩,⟨(R u108 Z2279 108),(R Z6810 u104 104),(R u108 Z2279 108),(R u108 Z2279 108)⟩,⟨Z2997,Z7833,Z2997,Z2997⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3305,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R Z1015 u24 24),(R (R Z4826 u8 8) u72 72),(R Z1015 u24 24),(R Z1015 u24 24)⟩,⟨(R u88 Z1637 88),Z6084,(R u88 Z1637 88),(R u88 Z1637 88)⟩,⟨(R u113 Z2507 113),Z7166,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z340,Z3531,Z340,Z340⟩,⟨(R u88 Z1180 88),Z5015,(R u88 Z1180 88),(R u88 Z1180 88)⟩,⟨(R Z1867 u104 104),Z6426,(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨Z2673,Z7391,Z2673,Z2673⟩⟩,⟨⟨Z544,Z3762,Z544,Z544⟩,⟨Z1360,Z5383,Z1360,Z1360⟩,⟨(R Z2133 u97 97),Z6680,(R Z2133 u97 97),(R Z2133 u97 97)⟩,⟨Z2840,Z7723,Z2840,Z2840⟩⟩,⟨⟨(R Z773 u80 80),(R (R Z4747 u8 8) u72 72),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u29 Z1477 29),Z5746,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 Z2314 109),Z6845,(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3042⟩⟩,⟨⟨⟨(R Z167 u8 8),Z3328,(R Z167 u8 8),(R Z167 u8 8)⟩,⟨Z1035,(R (R Z4850 u8 8) u72 72),Z1035,Z1035⟩,⟨Z1750,Z6190,Z1750,Z1750⟩,⟨(R u49 Z2532 49),(R Z7249 u104 104),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R u65 Z452 65),Z3594,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u88 Z1238 88),(R (R Z5154 u60 60) u124 124),(R u88 Z1238 88),(R u88 Z1238 88)⟩,⟨Z1940,Z6514,Z1940,Z1940⟩,⟨Z2736,(R Z7531 u104 104),Z2736,Z2736⟩⟩,⟨⟨Z564,Z3821,Z564,Z564⟩,⟨Z1395,(R (R Z5416 u60 60) u124 124),Z1395,Z1395⟩,⟨(R u108 Z2176 108),Z6722,(R u108 Z2176 108),(R u108 Z2176 108)⟩,⟨(R u88 Z2875 88),Z7754,(R u88 Z2875 88),(R u88 Z2875 88)⟩⟩,⟨⟨Z883,(R (R (R (R Z4765 u8 8) u60 60) u72 72) u124 124),Z883,Z883⟩,⟨(R u93 Z1498 93),(R (R Z5851 u60 60) u124 124),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u45 Z2331 45),Z6871,(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3158⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37636 ok37636)
