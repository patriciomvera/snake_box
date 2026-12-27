import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1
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
private def s28064 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3309861) (lf 57349) (lf 57349)) (node (lf 90671650296583557193433100) (lf 6420178592157042720796) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 1908945) (lf 1130504672680280102) (lf 1908945) (lf 1908945)) (lf 68727060930637)) (node (node (lf 81000834017446539126980612) (lf 3473761) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 11215908654132681342992) (lf 138554572243056) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 12396716473473078755344) (lf 1130522267685158992) (lf 12396716473473078755344) (lf 12396716473473078755344)) (lf 62129722499121)) (node (node (lf 14026940557) (lf 100065222246416) (lf 14026940557) (lf 14026940557)) (node (lf 31339772796967) (lf 9372063005305799114848) (lf 31339772796967) (lf 31339772796967)) (node (lf 16711950553) (lf 7674674273965792755724) (lf 16711950553) (lf 16711950553)) (lf 139654621749490)) (node (node (lf 8117414155484147122316) (lf 2031736) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1548349) (lf 1130494775464869902) (lf 1548349) (lf 1548349)) (node (lf 15101272273) (lf 9076770944255903072278) (lf 15101272273) (lf 15101272273)) (lf 8523849825))) (node (node (node (lf 4630618117) (lf 3211569) (lf 4630618117) (lf 4630618117)) (node (lf 130304812884109) (lf 9150539909450900865052) (lf 130304812884109) (lf 130304812884109)) (node (lf 13758980235) (lf 1130538757541249062) (lf 13758980235) (lf 13758980235)) (lf 139104396091597)) (node (node (lf 7527046286980976582794) (lf 3244399) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 1080969475564880044) (lf 9150666019036560490540) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 16175079633) (lf 1130534362850115672) (lf 16175079633) (lf 16175079633)) (lf 1085498367919390896)) (node (node (lf 29139004465171) (lf 9297969740255699828752) (lf 29139004465171) (lf 29139004465171)) (node (lf 135801968418983) (lf 747682759421771784) (lf 135801968418983) (lf 135801968418983)) (node (lf 1827019) (lf 7231799294908138962958) (lf 1827019) (lf 1827019)) (lf 66528306077785)) (node (node (lf 12953313425) (lf 105564793733166) (lf 12953313425) (lf 12953313425)) (node (lf 16980091061) (lf 1130537656418992142) (lf 16980091061) (lf 16980091061)) (node (lf 7047258181) (lf 7674674293757002055728) (lf 7047258181) (lf 7047258181)) (lf 8120967233))) (node (node (node (lf 1543577607) (lf 3522875) (lf 1543577607) (lf 1543577607)) (node (lf 97318524510375) (lf 105564659515436) (lf 97318524510375) (lf 97318524510375)) (node (lf 112713566560397) (lf 1098975076504469552) (lf 112713566560397) (lf 112713566560397)) (lf 69826438291503)) (node (node (lf 10671497359) (lf 3383707) (lf 10671497359) (lf 10671497359)) (node (lf 31339638579237) (lf 9298077846437966217268) (lf 31339638579237) (lf 31339638579237)) (node (lf 102762089264516544363790356) (lf 1108015261108060268) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 112434676557187077582389332)) (node (node (lf 954862087519248516) (lf 1277980) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 1405189058262908980) (lf 1071941932593037320) (lf 1405189058262908980) (lf 1405189058262908980)) (node (lf 8389369933) (lf 8707610878401625505806) (lf 8389369933) (lf 8389369933)) (lf 1121531563521933496)) (node (node (lf 1315079681447600132) (lf 112162400469046) (lf 1315079681447600132) (lf 1315079681447600132)) (node (lf 12953575599) (lf 1071941933398343700) (lf 12953575599) (lf 12953575599)) (lf 16443547813) (lf 3211529))) (node (node (node (lf 2885804043) (lf 3342673) (lf 2885804043) (lf 2885804043)) (node (lf 8781505959783715651750) (lf 123158187999296) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 1712271) (lf 1107986673805738040) (lf 1712271) (lf 1712271)) (lf 1144046262788374702)) (node (node (lf 44533509398537) (lf 138548129792016) (lf 44533509398537) (lf 44533509398537)) (node (lf 134702322573461) (lf 9371954901322555981888) (lf 134702322573461) (lf 134702322573461)) (node (lf 9002984002601856041108) (lf 7674638242969750470664) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 9298276040563618513108)) (node (node (lf 1286299) (lf 105563719991326) (lf 1286299) (lf 1286299)) (node (lf 1564861) (lf 1130511268005314572) (lf 1564861) (lf 1564861)) (node (lf 6510338079) (lf 9076734911060837531662) (lf 6510338079) (lf 6510338079)) (lf 139104664527037)) (node (node (lf 10847144912193109417990) (lf 136353133035596) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 869299194305118384) (lf 792723704772952100) (lf 869299194305118384) (lf 869299194305118384)) (lf 16175145189) (lf 3277077)))) (node (node (node (node (lf 155659) (lf 3227943) (lf 155659) (lf 155659)) (node (lf 90673421238057828838834188) (lf 100066027552796) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 1908873) (lf 1130517866820010022) (lf 1908873) (lf 1908873)) (lf 110016824881924623630630988)) (node (node (lf 112710479093899) (lf 3195235) (lf 112710479093899) (lf 112710479093899)) (node (lf 11216124835161333661712) (lf 139654889193596) (lf 11216124835161333661712) (lf 11216124835161333661712)) (node (lf 14027432081) (lf 1130533262801600592) (lf 14027432081) (lf 14027432081)) (lf 7583965233)) (node (node (lf 7674638247921714299016) (lf 131951059927056) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 65424767508503) (lf 85221278965768) (lf 65424767508503) (lf 65424767508503)) (node (lf 761931) (lf 9076734909961325903884) (lf 761931) (lf 761931)) (lf 139654554599606)) (node (node (lf 10551816850382935736334) (lf 98967589650476) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 8389140541) (lf 1130511268139532302) (lf 8389140541) (lf 8389140541)) (node (lf 942181) (lf 7674674287159932289060) (lf 942181) (lf 942181)) (lf 8523817025))) (node (node (node (lf 9463472261) (lf 3424565) (lf 9463472261) (lf 9463472261)) (node (lf 8707709976289488486540) (lf 112160789856286) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 44535388921925) (lf 882802294390292528) (lf 44535388921925) (lf 44535388921925)) (lf 139104127590573)) (node (node (lf 25839664226315) (lf 3195253) (lf 25839664226315) (lf 25839664226315)) (node (lf 1080969475564863632) (lf 9371810776238875213870) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 16309199059) (lf 1062977065811017832) (lf 16309199059) (lf 16309199059)) (lf 16577896691)) (node (node (lf 10182836931262867980292) (lf 9150449830861283524624) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 7010591510958326464662) (lf 828747552714588168) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 2056403) (lf 8707538820807587446798) (lf 2056403) (lf 2056403)) (lf 8120901689)) (node (node (lf 15100780689) (lf 136351119769646) (lf 15100780689) (lf 15100780689)) (node (lf 1564735) (lf 738675560972320788) (lf 1564735) (lf 1564735)) (node (lf 7315693605) (lf 9076861030542101807152) (lf 7315693605) (lf 7315693605)) (lf 3187075))) (node (node (node (lf 2617434119) (lf 3473729) (lf 2617434119) (lf 2617434119)) (node (lf 131403519221927) (lf 138550008840236) (lf 131403519221927) (lf 131403519221927)) (node (lf 121509793800333) (lf 882806692436803640) (lf 121509793800333) (lf 121509793800333)) (lf 13503584177088541540398)) (node (node (lf 11745353871) (lf 85771570872336) (lf 11745353871) (lf 11745353871)) (node (lf 33538930286613) (lf 9371900851529957670964) (lf 33538930286613) (lf 33538930286613)) (node (lf 134704470319301) (lf 1130537662861443182) (lf 134704470319301) (lf 134704470319301)) (lf 139104933028083)) (node (node (lf 3691241495) (lf 100066027552796) (lf 3691241495) (lf 3691241495)) (node (lf 136901614297269) (lf 1107970729612066824) (lf 136901614297269) (lf 136901614297269)) (node (lf 15101305037) (lf 7231916388498450808846) (lf 15101305037) (lf 15101305037)) (lf 1121530463204868280)) (node (node (lf 125906229502117) (lf 138550679928886) (lf 125906229502117) (lf 125906229502117)) (node (lf 17114325175) (lf 792718756635082774) (lf 17114325175) (lf 17114325175)) (lf 7047274535) (lf 3326217))) (node (node (node (lf 13624254603) (lf 3359063) (lf 13624254603) (lf 13624254603)) (node (lf 8781505959233624260750) (lf 139650862661696) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1826959) (lf 1130522266879852612) (lf 1826959) (lf 1826959)) (lf 62129856946225)) (node (node (lf 9731956877) (lf 6641530507245635469328) (lf 9731956877) (lf 9731956877)) (node (lf 134702591025317) (lf 9298276011418640646208) (lf 134702591025317) (lf 134702591025317)) (node (lf 6376071191) (lf 9076861008551869251592) (lf 6376071191) (lf 6376071191)) (lf 9298262528114529304756)) (node (node (lf 1286173) (lf 136350046027806) (lf 1286173) (lf 1286173)) (node (lf 2056381) (lf 1130522263121756172) (lf 2056381) (lf 2056381)) (node (lf 1843423) (lf 7674584207470803320854) (lf 1843423) (lf 1843423)) (lf 1139548160517701820)) (node (node (lf 3154485291) (lf 136353669906516) (lf 3154485291) (lf 3154485291)) (node (lf 1459221259950268420) (lf 936838892849070116) (lf 1459221259950268420) (lf 1459221259950268420)) (lf 1925227) (lf 3440925)))) (node (node (node (node (lf 1204363) (lf 3391789) (lf 1204363) (lf 1204363)) (node (lf 130303739125901) (lf 7084360458003596869660) (lf 130303739125901) (lf 130303739125901)) (node (lf 15638143173) (lf 1130531060959739942) (lf 15638143173) (lf 15638143173)) (lf 132507057873101)) (node (node (lf 112710479126669) (lf 3211625) (lf 112710479126669) (lf 112710479126669)) (node (lf 106114751783057) (lf 9150395803058917769260) (lf 106114751783057) (lf 106114751783057)) (node (lf 16175079633) (lf 1130537660848177232) (lf 16175079633) (lf 16175079633)) (lf 132507192074449)) (node (node (lf 82814444134824463330082835) (lf 6420241635954756255760) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 93696104730989123407855638) (lf 698134917183275016) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1007699) (lf 9076861010750892507148) (lf 1007699) (lf 1007699)) (lf 8121147497)) (node (node (lf 12819095703) (lf 116559775957036) (lf 12819095703) (lf 12819095703)) (node (lf 8389107757) (lf 1130522263255973902) (lf 8389107757) (lf 8389107757)) (node (lf 1594336947366314084) (lf 8707800041680603316260) (lf 1594336947366314084) (lf 1594336947366314084)) (lf 8389599345))) (node (node (node (lf 10000375941) (lf 3211577) (lf 10000375941) (lf 10000375941)) (node (lf 61026184060967) (lf 7822230222052832739358) (lf 61026184060967) (lf 61026184060967)) (node (lf 59928820162629) (lf 972874286937866288) (lf 59928820162629) (lf 59928820162629)) (lf 9298240007368016167084)) (node (node (lf 25840603750407) (lf 3424633) (lf 25840603750407) (lf 25840603750407)) (node (lf 7717953587) (lf 7527136372163099492404) (lf 7717953587) (lf 7717953587)) (node (lf 1744981) (lf 1099005862830047336) (lf 1744981) (lf 1744981)) (lf 16577880243)) (node (node (lf 117108525670547) (lf 9371864802941729341456) (lf 117108525670547) (lf 117108525670547)) (node (lf 9076653869361651826838) (lf 936833943771676680) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 9224371956932425629850) (lf 6493992582353198022670) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 136905775554777)) (node (node (lf 123155906789520) (lf 105565196386356) (lf 123155906789520) (lf 123155906789520)) (node (lf 8523358271) (lf 1130500273425743892) (lf 8523358271) (lf 8523358271)) (node (lf 15906709733) (lf 8560262142076933308496) (lf 15906709733) (lf 15906709733)) (lf 3285391))) (node (node (node (lf 1188959098322862084) (lf 3195205) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 96218744414351) (lf 138550143057966) (lf 96218744414351) (lf 96218744414351)) (node (lf 8707800064226900869260) (lf 972878684984377400) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 132507192090799)) (node (node (lf 26939175854093) (lf 95667175669776) (lf 26939175854093) (lf 26939175854093)) (node (lf 33538661720085) (lf 9298276004821570879540) (lf 33538661720085) (lf 33538661720085)) (node (lf 119311307415701) (lf 6493884492663606050824) (lf 119311307415701) (lf 119311307415701)) (lf 139104933028069)) (node (node (lf 10604437650) (lf 136349911810076) (lf 10604437650) (lf 10604437650)) (node (lf 1116998273120780468) (lf 698140415009931276) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 16980353237) (lf 8707655914397899292686) (lf 16980353237) (lf 16980353237)) (lf 1007723)) (node (node (lf 125355869642884) (lf 123158187999296) (lf 125355869642884) (lf 125355869642884)) (node (lf 1581121) (lf 936833944711200790) (lf 1581121) (lf 1581121)) (lf 1908841) (lf 3244303))) (node (node (node (lf 42332338626571) (lf 3277145) (lf 42332338626571) (lf 42332338626571)) (node (lf 62125695688749) (lf 138552156323916) (lf 62125695688749) (lf 62125695688749)) (node (lf 62128917192781) (lf 1130533261996294212) (lf 62128917192781) (lf 62128917192781)) (lf 7584211025)) (node (node (lf 97316511015049) (lf 8855139796094808195088) (lf 97316511015049) (lf 97316511015049)) (node (lf 134702322458773) (lf 9150539935839179931724) (lf 134702322458773) (lf 134702322458773)) (node (lf 1777753) (lf 7231790286609372577804) (lf 1777753) (lf 1777753)) (lf 69827109511223)) (node (node (lf 10478164998020038606868) (lf 1425454) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 2056383) (lf 1130533258238197772) (lf 2056383) (lf 2056383)) (node (lf 1826975) (lf 7231916392896497319958) (lf 1826975) (lf 1826975)) (lf 115457101795695841518534718)) (node (node (lf 15772016811) (lf 138553498501216) (lf 15772016811) (lf 15772016811)) (node (lf 125908377247941) (lf 1044925283906158628) (lf 125908377247941) (lf 125908377247941)) (lf 15906726059) (lf 3359007)))) (node (node (node (node (lf 1409359877) (lf 3408175) (lf 1409359877) (lf 1409359877)) (node (lf 103915728511117) (lf 9297969746852769595420) (lf 103915728511117) (lf 103915728511117)) (node (lf 15638143113) (lf 1130534359494672422) (lf 15638143113) (lf 15638143113)) (lf 130307900154029)) (node (node (lf 112711552966797) (lf 3342697) (lf 112711552966797) (lf 112711552966797)) (node (lf 132504104607917) (lf 8265060173910305767468) (lf 132504104607917) (lf 132504104607917)) (node (lf 16174948557) (lf 1130531064315183192) (lf 16174948557) (lf 16174948557)) (lf 132507057660081)) (node (node (lf 12013723795) (lf 7084360451406527102992) (lf 12013723795) (lf 12013723795)) (node (lf 101717107859607) (lf 698139315229851656) (lf 101717107859607) (lf 101717107859607)) (node (lf 1810635) (lf 6051207674188580175886) (lf 1810635) (lf 1810635)) (lf 66528440295481)) (node (node (lf 8191210140077751713934) (lf 138550008840236) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 12953559197) (lf 1130533258372415502) (lf 12953559197) (lf 12953559197)) (node (lf 16242262244) (lf 8781695104366632828964) (lf 16242262244) (lf 16242262244)) (lf 8389533761))) (node (node (node (lf 13221666949) (lf 3391803) (lf 13221666949) (lf 13221666949)) (node (lf 61026049777679) (lf 9150666011339979096094) (lf 61026049777679) (lf 61026049777679)) (node (lf 59928551661581) (lf 1062946279485440048) (lf 59928551661581) (lf 59928551661581)) (lf 9298240007367613317292)) (node (node (lf 9961448981879698046982) (lf 3391869) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 16308936883) (lf 9298023803242437673012) (lf 16308936883) (lf 16308936883)) (node (lf 48933972254741) (lf 1130534364192292972) (lf 48933972254741) (lf 48933972254741)) (lf 68727329415221)) (node (node (lf 954848892909928580) (lf 9150666003643397701648) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 66524279136309) (lf 1044920334828765192) (lf 66524279136309) (lf 66524279136309)) (node (lf 8389402717) (lf 7231871352502177021966) (lf 8389402717) (lf 8389402717)) (lf 136905775325369)) (node (node (lf 123158188490896) (lf 136351522422836) (lf 123158188490896) (lf 123158188490896)) (node (lf 4228243487) (lf 1130517865612050452) (lf 4228243487) (lf 4228243487)) (node (lf 16443613413) (lf 9076870070726705397868) (lf 16443613413) (lf 16443613413)) (lf 3449251))) (node (node (node (lf 9731907717) (lf 3342661) (lf 9731907717) (lf 9731907717)) (node (lf 131404458746023) (lf 139650057355316) (lf 131404458746023) (lf 131404458746023)) (node (lf 1712331) (lf 1130533261190987832) (lf 1712331) (lf 1712331)) (lf 17114718443)) (node (node (lf 44533509398543) (lf 112159850332176) (lf 44533509398543) (lf 44533509398543)) (node (lf 101716973740197) (lf 9298113881832055013440) (lf 101716973740197) (lf 101716973740197)) (node (lf 134704470204565) (lf 9002641686692668473352) (lf 134704470204565) (lf 134704470204565)) (lf 136905641074869)) (node (node (lf 1269787) (lf 94568603549726) (lf 1269787) (lf 1269787)) (node (lf 136352328261812) (lf 792718755963994124) (lf 136352328261812) (lf 136352328261812)) (node (lf 16980353181) (lf 7674728318260832927758) (lf 16980353181) (lf 16980353181)) (lf 2056427)) (node (node (lf 1324087980348203014) (lf 139650862661696) (lf 1324087980348203014) (lf 1324087980348203014)) (node (lf 106115557171377) (lf 1130533258909286422) (lf 106115557171377) (lf 106115557171377)) (lf 1621361843598311524) (lf 3457297))) (node (node (node (lf 42334217674757) (lf 3539291) (lf 42334217674757) (lf 42334217674757)) (node (lf 35737416605713) (lf 139652204838996) (lf 35737416605713) (lf 35737416605713)) (node (lf 1513271053890756684) (lf 1130537660042870852) (lf 1513271053890756684) (lf 1513271053890756684)) (lf 62129722695761)) (node (node (lf 114910844559503) (lf 86871082516496) (lf 114910844559503) (lf 114910844559503)) (node (lf 9002839869819446395028) (lf 9150666047623862812768) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1549304248956297300) (lf 6789194529629104635916) (lf 1549304248956297300) (lf 1549304248956297300)) (lf 140204444672243)) (node (node (lf 14832345237) (lf 1671244) (lf 14832345237) (lf 14832345237)) (node (lf 1400987) (lf 1107970729880502284) (lf 1400987) (lf 1400987)) (node (lf 12986944728738600517712) (lf 8781442895090918227990) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 1148555359906676926)) (node (node (lf 26941055082509) (lf 138555109113976) (lf 26941055082509) (lf 26941055082509)) (node (lf 1777861) (lf 1107975678689460260) (lf 1777861) (lf 1777861)) (lf 1941613) (lf 3490079))))) (node (node (node (node (node (lf 90117) (lf 3326245) (lf 90117) (lf 90117)) (node (lf 90673421238059478307651620) (lf 6641539521041959993372) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 1712265) (lf 882796796832153638) (lf 1712265) (lf 1712265)) (lf 62129722466349)) (node (node (lf 86321394720907) (lf 3490145) (lf 86321394720907) (lf 86321394720907)) (node (lf 11216124835161333678124) (lf 139654083887216) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 1712333) (lf 1044949473161969744) (lf 1712333) (lf 1712333)) (lf 7584161873)) (node (node (lf 11879456905) (lf 105562780467216) (lf 11879456905) (lf 11879456905)) (node (lf 65425170178103) (lf 9298276037806919712880) (lf 65425170178103) (lf 65425170178103)) (node (lf 136354476007636) (lf 8707800028486463782924) (lf 136354476007636) (lf 136354476007636)) (lf 1144050661371822262)) (node (node (lf 1302559) (lf 2064508) (lf 1302559) (lf 1302559)) (node (lf 4362575925) (lf 792718756098211854) (lf 4362575925) (lf 4362575925)) (node (lf 1013431976714764496) (lf 9076861016248450646038) (lf 1013431976714764496) (lf 1013431976714764496)) (lf 8523849793))) (node (node (node (lf 2483200005) (lf 3244337) (lf 2483200005) (lf 2483200005)) (node (lf 6936768500368374268044) (lf 8855446047466539712540) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 1925323) (lf 828759098861748272) (lf 1925323) (lf 1925323)) (lf 139104396091565)) (node (node (lf 7527046286980775231620) (lf 3285391) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 1080961229026328720) (lf 8855256906177794457646) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 16174948497) (lf 1130537661385048152) (lf 16174948497) (lf 16174948497)) (lf 1085498367650955440)) (node (node (lf 46731190509587) (lf 9371756716550672252944) (lf 46731190509587) (lf 46731190509587)) (node (lf 105015642742935) (lf 1130494775062216712) (lf 105015642742935) (lf 105015642742935)) (node (lf 2056415) (lf 7674521152677973508110) (lf 2056415) (lf 2056415)) (lf 66528306077753)) (node (node (lf 15100797073) (lf 112161863598126) (lf 15100797073) (lf 15100797073)) (node (lf 12684992669) (lf 1107970730014720014) (lf 12684992669) (lf 12684992669)) (node (lf 7047258149) (lf 8781587024572645507120) (lf 7047258149) (lf 7047258149)) (lf 7584096321))) (node (node (node (lf 2617319431) (lf 3350935) (lf 2617319431) (lf 2617319431)) (node (lf 97318524510351) (lf 112161729380396) (lf 97318524510351) (lf 97318524510351)) (node (lf 130306155323589) (lf 1130537658700693552) (lf 130306155323589) (lf 130306155323589)) (lf 13503584177088541573222)) (node (node (lf 11745239183) (lf 3408255) (lf 11745239183) (lf 11745239183)) (node (lf 31339638579221) (lf 8855392017465150701620) (lf 31339638579221) (lf 31339638579221)) (node (lf 102762974726248130400632852) (lf 1108015258960576620) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 112434676557187077582389300)) (node (node (lf 1237015) (lf 94568469331996) (lf 1237015) (lf 1237015)) (node (lf 1405189058732695606) (lf 1130534357481406472) (lf 1405189058732695606) (lf 1405189058732695606)) (node (lf 6241755165) (lf 8781397854696597929998) (lf 6241755165) (lf 6241755165)) (lf 1121531563521802424)) (node (node (lf 1315106069726666756) (lf 116560447045686) (lf 1315106069726666756) (lf 1315106069726666756)) (node (lf 12953575583) (lf 1098963531162615828) (lf 12953575583) (lf 12953575583)) (lf 15369543845) (lf 3227913))) (node (node (node (lf 5033287691) (lf 3391829) (lf 5033287691) (lf 5033287691)) (node (lf 8781442908838841073806) (lf 131954281152576) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 16040730767) (lf 936856485035114564) (lf 16040730767) (lf 16040730767)) (lf 1974385)) (node (node (lf 10035389090457605750796) (lf 139647641436176) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 103916265447589) (lf 9150666030031676768320) (lf 103916265447589) (lf 103916265447589)) (node (lf 9003002017000365523092) (lf 9002803816279254106120) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 9298276040563618513076)) (node (node (lf 1302683) (lf 112160789856286) (lf 1302683) (lf 1302683)) (node (lf 1548467) (lf 936833944040112140) (lf 1548467) (lf 1548467)) (node (lf 1040479) (lf 9076861011850404134926) (lf 1040479) (lf 1040479)) (lf 1139548161054703836)) (node (node (lf 1425575) (lf 138552156323916) (lf 1425575) (lf 1425575)) (node (lf 1613893) (lf 828752501791981604) (lf 1613893) (lf 1613893)) (lf 16712016101) (lf 3162391)))) (node (node (node (node (lf 1161938600137375748) (lf 3309863) (lf 1161938600137375748) (lf 1161938600137375748)) (node (lf 90673421238059478307602444) (lf 112160655638556) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 14564335813) (lf 972868789379727398) (lf 14564335813) (lf 14564335813)) (lf 110016824881924623630630956)) (node (node (lf 95117487743109) (lf 3309923) (lf 95117487743109) (lf 95117487743109)) (node (lf 106114751783085) (lf 7084360466799689891884) (lf 106114751783085) (lf 106114751783085)) (node (lf 1843409) (lf 1071971070926241872) (lf 1843409) (lf 1843409)) (lf 132507192107241)) (node (node (lf 1204243) (lf 136349106503696) (lf 1204243) (lf 1204243)) (node (lf 30239992635415) (lf 85221547401228) (lf 30239992635415) (lf 30239992635415)) (node (lf 1007709) (lf 8707836057283482812428) (lf 1007709) (lf 1007709)) (lf 2039929)) (node (node (lf 10551960982613777399830) (lf 100067101294636) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 4094074925) (lf 936833944174329870) (lf 4094074925) (lf 4094074925)) (node (lf 876647) (lf 7674728330355460833316) (lf 876647) (lf 876647)) (lf 8523751521))) (node (node (node (lf 10000343173) (lf 3408183) (lf 10000343173) (lf 10000343173)) (node (lf 8707709976289488437388) (lf 6641602572536254922782) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 44535388921869) (lf 1130511270421233712) (lf 44535388921869) (lf 44535388921869)) (lf 130307497500845)) (node (node (lf 25839664226311) (lf 3228023) (lf 25839664226311) (lf 25839664226311)) (node (lf 1466419) (lf 7822239241346715402292) (lf 1466419) (lf 1466419)) (node (lf 14295916691) (lf 1130533264412213352) (lf 14295916691) (lf 14295916691)) (lf 16443662547)) (node (node (lf 10182981046450943836164) (lf 9371810759746200797200) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 9076653869361651925158) (lf 1130504670667014152) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1728667) (lf 8781325797102559870990) (lf 1728667) (lf 1728667)) (lf 66527500640313)) (node (node (lf 15101075613) (lf 138550143057966) (lf 15101075613) (lf 15101075613)) (node (lf 4362592311) (lf 747682760227078164) (lf 4362592311) (lf 4362592311)) (node (lf 7852564549) (lf 7969930289725995352120) (lf 7852564549) (lf 7852564549)) (lf 3195139))) (node (node (node (lf 1122313) (lf 3506497) (lf 1122313) (lf 1122313)) (node (lf 105015240155279) (lf 105564793733166) (lf 105015240155279) (lf 105015240155279)) (node (lf 130305886822541) (lf 1130511270958104632) (lf 130305886822541) (lf 130305886822541)) (lf 13503584176538450182190)) (node (node (lf 783713206245908618) (lf 86871082516496) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 31339638464533) (lf 9150666023434607001652) (lf 31339638464533) (lf 31339638464533)) (node (lf 117112149942421) (lf 1108016360619688046) (lf 117112149942421) (lf 117112149942421)) (lf 136905641320629)) (node (node (lf 10256632915856606773254) (lf 105563585773596) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 136902151184567) (lf 1130538755527983112) (lf 136902151184567) (lf 136902151184567)) (node (lf 16980386013) (lf 7674638246268285353998) (lf 16980386013) (lf 16980386013)) (lf 1024123)) (node (node (lf 125905692565637) (lf 139650191573046) (lf 125905692565637) (lf 125905692565637)) (node (lf 12819226783) (lf 1130500273559961622) (lf 12819226783) (lf 12819226783)) (lf 7986864231) (lf 3195149))) (node (node (node (lf 11476787339) (lf 3424599) (lf 11476787339) (lf 11476787339)) (node (lf 1450033) (lf 116561923440716) (lf 1450033) (lf 1450033)) (node (lf 1958031) (lf 1044942876092203076) (lf 1958031) (lf 1958031)) (lf 7584211049)) (node (node (lf 97316511015053) (lf 7084252365015470014480) (lf 97316511015053) (lf 97316511015053)) (node (lf 134702591025301) (lf 9372062987713613070400) (lf 134702591025301) (lf 134702591025301)) (node (lf 7986683927) (lf 6493893502061884063756) (lf 7986683927) (lf 7986683927)) (lf 9298276040562678857908)) (node (node (lf 33537050976269) (lf 138549069316126) (lf 33537050976269) (lf 33537050976269)) (node (lf 1564851) (lf 1044920335097200652) (lf 1564851) (lf 1564851)) (node (lf 17114603743) (lf 6494001593950499291158) (lf 17114603743) (lf 17114603743)) (lf 9335178535360133824700)) (node (node (lf 11745468587) (lf 138552693194836) (lf 11745468587) (lf 11745468587)) (node (lf 1459221260487139332) (lf 936838890701586468) (lf 1459221260487139332) (lf 1459221260487139332)) (lf 7449976939) (lf 3473693)))) (node (node (node (node (lf 9799024772) (lf 3457325) (lf 9799024772) (lf 9799024772)) (node (lf 103915728511141) (lf 7527082315773431414812) (lf 103915728511141) (lf 103915728511141)) (node (lf 14564237449) (lf 1062940781927301158) (lf 14564237449) (lf 14564237449)) (lf 132507057873069)) (node (node (lf 112711552868493) (lf 3228009) (lf 112711552868493) (lf 112711552868493)) (node (lf 132504104607919) (lf 9297969755648862617644) (lf 132504104607919) (lf 132504104607919)) (node (lf 15101206673) (lf 1107999867945271376) (lf 15101206673) (lf 15101206673)) (lf 132507192074417)) (node (node (lf 10134659219) (lf 6641602564839673528336) (lf 10134659219) (lf 10134659219)) (node (lf 93696104730988573316399126) (lf 1130480481410842632) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 104576584825608356753915930) (lf 6124985643284297842702) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 8121147481)) (node (node (lf 14966579351) (lf 123156845821996) (lf 14966579351) (lf 14966579351)) (node (lf 8389107741) (lf 1044920335231418382) (lf 8389107741) (lf 8389107741)) (node (lf 1925349) (lf 8781587017975575740452) (lf 1925349) (lf 1925349)) (lf 8389599329))) (node (node (node (lf 11074117765) (lf 3277113) (lf 11074117765) (lf 11074117765)) (node (lf 61026184060943) (lf 8855247890182446678046) (lf 61026184060943) (lf 61026184060943)) (node (lf 44535388872717) (lf 1130522265537675312) (lf 44535388872717) (lf 44535388872717)) (lf 8855504637150434525356)) (node (node (lf 81604190059559036492267526) (lf 3449251) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 3691405331) (lf 7822284277342989189172) (lf 3691405331) (lf 3691405331)) (node (lf 48933972369477) (lf 1130537662458789992) (lf 48933972369477) (lf 48933972369477)) (lf 9224480056519836713138)) (node (node (lf 117108525670533) (lf 9371900831738748370960) (lf 117108525670533) (lf 117108525670533)) (node (lf 9076653868811560468630) (lf 1130517864806744072) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1810525) (lf 7674584203072756809742) (lf 1810525) (lf 1810525)) (lf 136905775554745)) (node (node (lf 123158188507292) (lf 112162266251316) (lf 123158188507292) (lf 123158188507292)) (node (lf 4228309039) (lf 882790749048438804) (lf 4228309039) (lf 4228309039)) (node (lf 16443580645) (lf 9076861048134287851600) (lf 16443580645) (lf 16443580645)) (lf 3293443))) (node (node (node (lf 145136138895364) (lf 3227973) (lf 145136138895364) (lf 145136138895364)) (node (lf 131403384971431) (lf 139649654702126) (lf 131403384971431) (lf 131403384971431)) (node (lf 8707854109071898132620) (lf 1130522266074546232) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 17114734831)) (node (node (lf 44531361898509) (lf 98965710602256) (lf 44531361898509) (lf 44531361898509)) (node (lf 64324987297813) (lf 9372026953419035902006) (lf 64324987297813) (lf 64324987297813)) (node (lf 134704738771093) (lf 6789032397843495747592) (lf 134704738771093) (lf 134704738771093)) (lf 139104933028053)) (node (node (lf 12215050386) (lf 138548935098396) (lf 12215050386) (lf 12215050386)) (node (lf 1116998273120780468) (lf 738675560435449868) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 14832803997) (lf 9002803819577788989454) (lf 14832803997) (lf 14832803997)) (lf 2072827)) (node (node (lf 125356406513796) (lf 131954281152576) (lf 125356406513796) (lf 125356406513796)) (node (lf 4362543153) (lf 1130517865746268182) (lf 4362543153) (lf 4362543153)) (lf 13282196226605860044900) (lf 3326223))) (node (node (node (lf 24740957921293) (lf 3359067) (lf 24740957921293) (lf 24740957921293)) (node (lf 35737416622097) (lf 139651667968076) (lf 35737416622097) (lf 35737416622097)) (node (lf 53331750395921) (lf 1071964473856475204) (lf 53331750395921) (lf 53331750395921)) (lf 7584210993)) (node (node (lf 114908697059465) (lf 9150287701274697891856) (lf 114908697059465) (lf 114908697059465)) (node (lf 6936804533563976614036) (lf 9298113888429124780108) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 6510288981) (lf 7674512144379207122956) (lf 6510288981) (lf 6510288981)) (lf 8121147447)) (node (node (lf 10478164998020038606860) (lf 1474612) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 1466539) (lf 1071941932861472780) (lf 1466539) (lf 1466539)) (node (lf 17114587295) (lf 7674638250666331865110) (lf 17114587295) (lf 17114587295)) (lf 1148555360443678942)) (node (node (lf 1053937981860438154) (lf 136355548954736) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 117111747289221) (lf 1062939682415673380) (lf 117111747289221) (lf 117111747289221)) (lf 16040943819) (lf 3408159)))) (node (node (node (node (lf 2483101701) (lf 3457327) (lf 2483101701) (lf 2483101701)) (node (lf 130304007577741) (lf 9371756723147742019612) (lf 130304007577741) (lf 130304007577741)) (node (lf 1044953874766004360) (lf 1098969578946330662) (lf 1044953874766004360) (lf 1044953874766004360)) (lf 139104396091621)) (node (node (lf 6346382602072256233604) (lf 3195245) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 132503030833297) (lf 8855355984270085161004) (lf 132503030833297) (lf 132503030833297)) (node (lf 132506252353741) (lf 1062968269717995608) (lf 132506252353741) (lf 132506252353741)) (lf 132506789224625)) (node (node (lf 14161207443) (lf 7527082309176361648144) (lf 14161207443) (lf 14161207443)) (node (lf 135802102669479) (lf 1130484879457419272) (lf 135802102669479) (lf 135802102669479)) (node (lf 2056413) (lf 6124994650483552600078) (lf 2056413) (lf 2056413)) (lf 66528440164409)) (node (node (lf 10671595665) (lf 139649520484396) (lf 10671595665) (lf 10671595665)) (node (lf 16980123837) (lf 1071941932995690510) (lf 16980123837) (lf 16980123837)) (node (lf 1876069) (lf 9076861023945032040484) (lf 1876069) (lf 1876069)) (lf 8389402689))) (node (node (node (lf 13221798021) (lf 3440955) (lf 13221798021) (lf 13221798021)) (node (lf 91276186993368266130636814) (lf 9372062969021915398174) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 100344827885064449117683724) (lf 1130533260654116912) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (lf 1957999)) (node (node (lf 96216999387275) (lf 3416479) (lf 96216999387275) (lf 96216999387275)) (node (lf 12282388627) (lf 9371810779537410097204) (lf 12282388627) (lf 12282388627)) (node (lf 51132995510293) (lf 1099008061853302892) (lf 51132995510293) (lf 51132995510293)) (lf 68727597867093)) (node (node (lf 954862087519248530) (lf 9372026932528314974224) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 66524816023607) (lf 1130531058946473992) (lf 66524816023607) (lf 66524816023607)) (node (lf 6510321693) (lf 7674593210272011567118) (lf 6510321693) (lf 6510321693)) (lf 136905641238713)) (node (node (lf 1351717) (lf 138550545711156) (lf 1351717) (lf 1351717)) (node (lf 8523341871) (lf 1044920335634071572) (lf 8523341871) (lf 8523341871)) (node (lf 15906676933) (lf 9076897092324469669996) (lf 15906676933) (lf 15906676933)) (lf 3482023))) (node (node (node (lf 9664798852) (lf 3391821) (lf 9664798852) (lf 9664798852)) (node (lf 131403384938639) (lf 112162400469046) (lf 131403384938639) (lf 131403384938639)) (node (lf 16040730827) (lf 1071957876786708536) (lf 16040730827) (lf 16040730827)) (lf 140203773485231)) (node (node (lf 26939175837705) (lf 116557896908816) (lf 26939175837705) (lf 26939175837705)) (node (lf 101716973740181) (lf 8855446067257749012544) (lf 101716973740181) (lf 101716973740181)) (node (lf 9003002018649834406084) (lf 6493893499862860808200) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 139104664461525)) (node (node (lf 237595) (lf 95668115193886) (lf 237595) (lf 237595)) (node (lf 499755) (lf 1130500272888872972) (lf 499755) (lf 499755)) (node (lf 1826911) (lf 7969930266636251168782) (lf 1826911) (lf 1826911)) (lf 2072701)) (node (node (lf 1324114369164197927) (lf 116561923440716) (lf 1324114369164197927) (lf 1324114369164197927)) (node (lf 12953559225) (lf 1071941933532561430) (lf 12953559225) (lf 12953559225)) (lf 1621361844068098150) (lf 3358995))) (node (node (node (lf 42334217805837) (lf 3318163) (lf 42334217805837) (lf 42334217805837)) (node (lf 62126769446957) (lf 138553498501216) (lf 62126769446957) (lf 62126769446957)) (node (lf 1513271052884082704) (lf 1107993270875504708) (lf 1513271052884082704) (lf 1513271052884082704)) (lf 62129722695729)) (node (node (lf 9731940489) (lf 94567664025616) (lf 9731940489) (lf 9731940489)) (node (lf 9002857884217955877012) (lf 9298240000213807661152) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 15101272277) (lf 7674638245168773726220) (lf 15101272277) (lf 15101272277)) (lf 136905775538359)) (node (node (lf 12684861581) (lf 1736788) (lf 12684861581) (lf 12684861581)) (node (lf 2056363) (lf 698139315632504846) (lf 2056363) (lf 2056363)) (node (lf 15101321433) (lf 8560262110191096102934) (lf 15101321433) (lf 15101321433)) (lf 9408965512754617893054)) (node (node (lf 59926672416805) (lf 139654620758136) (lf 59926672416805) (lf 59926672416805)) (node (lf 1908933) (lf 792724804284579878) (lf 1908933) (lf 1908933)) (lf 68726792478797) (lf 3178789))))) (node (node (node (node (node (lf 90119) (lf 3162407) (lf 90119) (lf 90119)) (node (lf 90673421184014633310388236) (lf 8855148809891132719132) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 1908953) (lf 1130511269750145062) (lf 1908953) (lf 1908953)) (lf 59930162339885)) (node (node (lf 95117487743115) (lf 3514795) (lf 95117487743115) (lf 95117487743115)) (node (lf 11216124826914795126800) (lf 138555109113976) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 15101206733) (lf 1130531063778312272) (lf 15101206733) (lf 15101206733)) (lf 7584161841)) (node (node (lf 14026940553) (lf 112159850332176) (lf 14026940553) (lf 14026940553)) (node (lf 31339772698647) (lf 9372063014101892137072) (lf 31339772698647) (lf 31339772698647)) (node (lf 778333) (lf 8781587004781436207116) (lf 778333) (lf 778333)) (lf 136356019716278)) (node (node (lf 34636696838159) (lf 2080894) (lf 34636696838159) (lf 34636696838159)) (node (lf 4362575917) (lf 1130500273023090702) (lf 4362575917) (lf 4362575917)) (node (lf 843877) (lf 7674593222366639472676) (lf 843877) (lf 843877)) (lf 8523817073))) (node (node (node (lf 4630683653) (lf 3309873) (lf 4630683653) (lf 4630683653)) (node (lf 8707709976289488486564) (lf 9372026939125384740892) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 1663115) (lf 828759096714264624) (lf 1663115) (lf 1663115)) (lf 132507057627309)) (node (node (lf 7527046286980976582788) (lf 3342703) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 8855301943827497320592) (lf 8855301942174068244526) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 132506252353681) (lf 1108004265991782488) (lf 132506252353681) (lf 132506252353681)) (lf 1085497268139327664)) (node (node (lf 46732801122323) (lf 7822284257551779889168) (lf 46732801122323) (lf 46732801122323)) (node (lf 135802505322663) (lf 792718755695558664) (lf 135802505322663) (lf 135802505322663)) (node (lf 1826971) (lf 7969669057857863204878) (lf 1826971) (lf 1826971)) (lf 8121032793)) (node (node (lf 15101075615) (lf 116559910174766) (lf 15101075615) (lf 15101075615)) (node (lf 16980091053) (lf 1130538755930636302) (lf 16980091053) (lf 16980091053)) (node (lf 7852630117) (lf 9002947953457562779696) (lf 7852630117) (lf 7852630117)) (lf 14167666970339222224960))) (node (node (node (lf 1543626759) (lf 3375425) (lf 1543626759) (lf 1543626759)) (node (lf 105015240155303) (lf 116559775957036) (lf 105015240155303) (lf 105015240155303)) (node (lf 114912724033677) (lf 1107982275759226928) (lf 114912724033677) (lf 114912724033677)) (lf 13503521126143666995246)) (node (node (lf 10671480971) (lf 3506559) (lf 10671480971) (lf 10671480971)) (node (lf 29140480991253) (lf 9150539922645040398388) (lf 29140480991253) (lf 29140480991253)) (node (lf 102762974726248130400518164) (lf 1130538762238869612) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (lf 112434676557187077582258228)) (node (node (lf 30238650327059) (lf 95667980976156) (lf 30238650327059) (lf 30238650327059)) (node (lf 1405189058732695604) (lf 1098963530357309448) (lf 1405189058732695604) (lf 1405189058732695604)) (node (lf 8389369885) (lf 9002758783581515202574) (lf 8389369885) (lf 8389369885)) (lf 9187586568371679461560)) (node (node (lf 1315106070263537668) (lf 131953610063926) (lf 1315106070263537668) (lf 1315106070263537668)) (node (lf 17114341567) (lf 1107970730417373204) (lf 17114341567) (lf 17114341567)) (lf 7449944167) (lf 3260681))) (node (node (node (lf 9597722763) (lf 3424597) (lf 9597722763) (lf 9597722763)) (node (lf 8781505959783715651726) (lf 136352327729216) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 1663119) (lf 1130517868833275972) (lf 1663119) (lf 1663119)) (lf 62129856946281)) (node (node (lf 10035389090457605734408) (lf 85771570872336) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 103916265447573) (lf 9298239982621621616704) (lf 103916265447573) (lf 103916265447573)) (node (lf 9003002018649834291348) (lf 7674674271766769500168) (lf 9003002018649834291348) (lf 9003002018649834291348)) (lf 9298276040563618382004)) (node (node (lf 1269907) (lf 116558836432926) (lf 1269907) (lf 1269907)) (node (lf 1548459) (lf 1130517865075179532) (lf 1548459) (lf 1548459)) (node (lf 778271) (lf 7674584206371291693076) (lf 778271) (lf 778271)) (lf 1139548161054703804)) (node (node (lf 1491111) (lf 139651667968076) (lf 1491111) (lf 1491111)) (node (lf 1459221260487196741) (lf 882795697320525860) (lf 1459221260487196741) (lf 1459221260487196741)) (lf 16712081641) (lf 3375389)))) (node (node (node (node (lf 1138821) (lf 3326247) (lf 1138821) (lf 1138821)) (node (lf 97318390292645) (lf 116558702215196) (lf 97318390292645) (lf 97318390292645)) (node (lf 15638077637) (lf 1130522264866586662) (lf 15638077637) (lf 15638077637)) (lf 110016382146554406048989228)) (node (node (lf 112709673787525) (lf 3342691) (lf 112709673787525) (lf 112709673787525)) (node (lf 97318524526737) (lf 7822230229749414133804) (lf 97318524526737) (lf 97318524526737)) (node (lf 1974481) (lf 1130534362313244752) (lf 1974481) (lf 1974481)) (lf 132507192107217)) (node (node (lf 1543675923) (lf 138548129792016) (lf 1543675923) (lf 1543675923)) (node (lf 34638307581975) (lf 96767426125872) (lf 34638307581975) (lf 34638307581975)) (node (lf 778315) (lf 8707908114877520871436) (lf 778315) (lf 778315)) (lf 8121147509)) (node (node (lf 10551960982613777399822) (lf 105564659515436) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 4094074909) (lf 1130517865209397262) (lf 4094074909) (lf 4094074909)) (node (lf 942183) (lf 7969930278730879074340) (lf 942183) (lf 942183)) (lf 8523751489))) (node (node (node (lf 11074084997) (lf 3424567) (lf 11074084997) (lf 11074084997)) (node (lf 1433647) (lf 8855211861385427648542) (lf 1433647) (lf 1433647)) (node (lf 42336231399437) (lf 936845489918836784) (lf 42336231399437) (lf 42336231399437)) (lf 139104127393965)) (node (node (lf 25840603766799) (lf 3252619) (lf 25840603766799) (lf 25840603766799)) (node (lf 3691421747) (lf 8855256909476329340980) (lf 3691421747) (lf 3691421747)) (node (lf 16309182611) (lf 1071984265065775208) (lf 16309182611) (lf 16309182611)) (lf 16443662515)) (node (node (lf 10182981059645083369476) (lf 8855355968876922372112) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 9076653869361651925142) (lf 882790748243132424) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 2056395) (lf 9076473702282449567758) (lf 2056395) (lf 2056395)) (lf 113643491687329514818043960)) (node (node (lf 15101075601) (lf 139649654702126) (lf 15101075601) (lf 15101075601)) (node (lf 4362592303) (lf 1130494775867523092) (lf 4362592303) (lf 4362592303)) (node (lf 7852564517) (lf 9076861034940148318264) (lf 7852564517) (lf 7852564517)) (lf 3219847))) (node (node (node (lf 1188959098322862084) (lf 3547567) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 131404458762415) (lf 112161863598126) (lf 131404458762415) (lf 131404458762415)) (node (lf 8707854109071898132676) (lf 936849887965347896) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 140203907735787)) (node (node (lf 1187857) (lf 1179664) (lf 1187857) (lf 1187857)) (node (lf 64325255864357) (lf 9298239976024551850036) (lf 64325255864357) (lf 64325255864357)) (node (lf 134705007239381) (lf 1130538762373087342) (lf 134705007239381) (lf 134705007239381)) (lf 139104664576213)) (node (node (lf 100615985488019) (lf 112160655638556) (lf 100615985488019) (lf 100615985488019)) (node (lf 136902151184565) (lf 698136016963354636) (lf 136902151184565) (lf 136902151184565)) (node (lf 15101304989) (lf 7969786151448175050766) (lf 15101304989) (lf 15101304989)) (lf 1040507)) (node (node (lf 98967590576260) (lf 112163071557696) (lf 98967590576260) (lf 98967590576260)) (node (lf 17114325167) (lf 882790749182656534) (lf 17114325167) (lf 17114325167)) (lf 7449927719) (lf 3244301))) (node (node (node (lf 7453250302387237781643) (lf 3490135) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 35737416622125) (lf 131955086458956) (lf 35737416622125) (lf 35737416622125)) (node (lf 1071978771065159822) (lf 1130531062973005892) (lf 1071978771065159822) (lf 1071978771065159822)) (lf 62129856913489)) (node (node (lf 114908697059469) (lf 7526974222785304559632) (lf 114908697059469) (lf 114908697059469)) (node (lf 103915996881045) (lf 9372081002112122585152) (lf 103915996881045) (lf 103915996881045)) (node (lf 1540295950055702610) (lf 6124985642184786214924) (lf 1540295950055702610) (lf 1540295950055702610)) (lf 2023543)) (node (node (lf 10478020865789331144716) (lf 139648580960286) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 1564843) (lf 1130531059214909452) (lf 1564843) (lf 1564843)) (node (lf 15101321375) (lf 7674593214670058078230) (lf 15101321375) (lf 15101321375)) (lf 2089087)) (node (node (lf 15772000427) (lf 139652204838996) (lf 15772000427) (lf 15772000427)) (node (lf 14295867589) (lf 1130517866685792292) (lf 14295867589) (lf 14295867589)) (lf 16040960235) (lf 3490077)))) (node (node (node (node (lf 1089541) (lf 3506477) (lf 1089541) (lf 1089541)) (node (lf 97318390243469) (lf 8855247889082935050268) (lf 97318390243469) (lf 97318390243469)) (node (lf 15638143185) (lf 1130533259983028262) (lf 15638143185) (lf 15638143185)) (lf 139104127639757)) (node (node (lf 112710479093893) (lf 3260777) (lf 112710479093893) (lf 112710479093893)) (node (lf 132503030849681) (lf 9371756731943835041836) (lf 132503030849681) (lf 132503030849681)) (node (lf 16174948497) (lf 1130538760359821392) (lf 16174948497) (lf 16174948497)) (lf 132507191877809)) (node (node (lf 12013707411) (lf 7527046280379342618640) (lf 12013707411) (lf 12013707411)) (node (lf 101717107957927) (lf 698136016694919176) (lf 101717107957927) (lf 101717107957927)) (node (lf 1827037) (lf 6493920524759159963662) (lf 1827037) (lf 1827037)) (lf 8121147449)) (node (node (lf 12819095695) (lf 131952938975276) (lf 12819095695) (lf 12819095695)) (node (lf 12953559221) (lf 1130531059349127182) (lf 12953559221) (lf 12953559221)) (node (lf 1990885) (lf 9002947946860493013028) (lf 1990885) (lf 1990885)) (lf 8389599297))) (node (node (node (lf 13221601413) (lf 3309881) (lf 13221601413) (lf 13221601413)) (node (lf 25841409253391) (lf 8855301933377975222302) (lf 25841409253391) (lf 25841409253391)) (node (lf 51132727140365) (lf 1044931880975925296) (lf 51132727140365) (lf 51132727140365)) (lf 9298240007368015970476)) (node (node (lf 9961376916589078724614) (lf 3187075) (lf 9961376916589078724614) (lf 9961376916589078724614)) (node (lf 12282405043) (lf 8855301945472603127860) (lf 12282405043) (lf 12282405043)) (node (lf 46734814781461) (lf 1108013062084804712) (lf 46734814781461) (lf 46734814781461)) (lf 2007157)) (node (node (lf 117110136348821) (lf 9150593946049359642640) (lf 117110136348821) (lf 117110136348821)) (node (lf 1515577) (lf 972862740790706184) (lf 1515577) (lf 1515577)) (node (lf 6510321749) (lf 6494001589552452780046) (lf 6510321749) (lf 6510321749)) (lf 136905775456473)) (node (node (lf 1008911880251736208) (lf 116560312827956) (lf 1008911880251736208) (lf 1008911880251736208)) (node (lf 4228309023) (lf 1130511268542185492) (lf 4228309023) (lf 4228309023)) (node (lf 15638241477) (lf 9076861052532334362712) (lf 15638241477) (lf 15638241477)) (lf 3326211))) (node (node (node (lf 145136608681990) (lf 3260741) (lf 145136608681990) (lf 145136608681990)) (node (lf 131403384971407) (lf 116560312827956) (lf 131403384971407) (lf 131403384971407)) (node (lf 8707854107422429315212) (lf 1044936279022436408) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 140203907735727)) (node (node (lf 26939175854089) (lf 100065222246416) (lf 26939175854089) (lf 26939175854089)) (node (lf 93091568025198314593337380) (lf 7822338327135587500096) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 134705007206597) (lf 7674476113383164837896) (lf 134705007206597) (lf 134705007206597)) (lf 139104933028021)) (node (node (lf 12215107735) (lf 139648446742556) (lf 12215107735) (lf 12215107735)) (node (lf 136351858475188) (lf 747682759690207244) (lf 136351858475188) (lf 136351858475188)) (node (lf 16980353229) (lf 9076590795872761413646) (lf 16980353229) (lf 16980353229)) (lf 2089211)) (node (node (lf 1026919682631049348) (lf 136352327729216) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 11806208975238779568176) (lf 1044920335768289302) (lf 11806208975238779568176) (lf 11806208975238779568176)) (lf 13282196226605860044900) (lf 3375377))) (node (node (node (lf 42333143965709) (lf 3440987) (lf 42333143965709) (lf 42333143965709)) (node (lf 62126769446959) (lf 136353669906516) (lf 62126769446959) (lf 62126769446959)) (node (lf 62127843418129) (lf 1130534361507938372) (lf 62127843418129) (lf 62127843418129)) (lf 62129856716849)) (node (node (lf 11879456911) (lf 9297861653864642740240) (lf 11879456911) (lf 11879456911)) (node (lf 9002857885867424759972) (lf 9371900864724097204300) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 8120901717) (lf 8559955859918876213260) (lf 8120901717) (lf 8120901717)) (lf 8523800631)) (node (node (lf 85837127663780156267462668) (lf 1490998) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 1466523) (lf 1098963530625744908) (lf 1466523) (lf 1466523)) (node (lf 1843297) (lf 7969786155846221561878) (lf 1843297) (lf 1843297)) (lf 1148555360443678910)) (node (node (lf 1417261) (lf 138554572243056) (lf 1417261) (lf 1417261)) (node (lf 1026937276964839556) (lf 1071946881670430756) (lf 1026937276964839556) (lf 1026937276964839556)) (lf 16040943787) (lf 3440927)))) (node (node (node (node (lf 4630585349) (lf 3506479) (lf 4630585349) (lf 4630585349)) (node (lf 103915460010125) (lf 7822338307344378200092) (lf 103915460010125) (lf 103915460010125)) (node (lf 1679563) (lf 1130537658029604902) (lf 1679563) (lf 1679563)) (lf 132507057823949)) (node (node (lf 7526974222789667537028) (lf 3244397) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 132504104607889) (lf 8855446056262632734764) (lf 132504104607889) (lf 132504104607889)) (node (lf 123709085556881) (lf 1130533263338471512) (lf 123709085556881) (lf 123709085556881)) (lf 1085498367919587536)) (node (node (lf 7748434236364146507923) (lf 8855247882485865283600) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 135802102669463) (lf 698140414741495816) (lf 135802102669463) (lf 135802102669463)) (node (lf 1810587) (lf 6493929531958414721038) (lf 1810587) (lf 1810587)) (lf 8121131113)) (node (node (lf 12953313437) (lf 98967723868206) (lf 12953313437) (lf 12953313437)) (node (lf 12685058221) (lf 1130534357884059662) (lf 12685058221) (lf 12685058221)) (node (lf 7315726437) (lf 7674638259462424887334) (lf 7315726437) (lf 7315726437)) (lf 8121098337))) (node (node (node (lf 7231862348606289805445) (lf 3473723) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 91277957943850287122169894) (lf 95669054717996) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 100344827939109294114947084) (lf 1071953478740197424) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 69826572574767)) (node (node (lf 9731956875) (lf 3539325) (lf 9731956875) (lf 9731956875)) (node (lf 16308953267) (lf 8855355988668131672116) (lf 16308953267) (lf 16308953267)) (node (lf 64327135043605) (lf 1130537662727225452) (lf 64327135043605) (lf 64327135043605)) (lf 66528305913909)) (node (node (lf 954862087049461892) (lf 9372062961325334003728) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 66524816023605) (lf 1062934733338279944) (lf 66524816023605) (lf 66524816023605)) (node (lf 6241820749) (lf 7969741115451901263886) (lf 6241820749) (lf 6241820749)) (lf 136905641107641)) (node (node (lf 29140078338053) (lf 139650057355316) (lf 29140078338053) (lf 29140078338053)) (node (lf 8523341855) (lf 1062934734143586324) (lf 8523341855) (lf 8523341855)) (lf 15906676901) (lf 3514795))) (node (node (node (lf 1138699) (lf 3457357) (lf 1138699) (lf 1138699)) (node (lf 131404458745999) (lf 138550679928886) (lf 131404458745999) (lf 131404458745999)) (node (lf 1827025) (lf 1130534360702631992) (lf 1827025) (lf 1827025)) (lf 16040943791)) (node (node (lf 44531361882121) (lf 131951059927056) (lf 44531361882121) (lf 44531361882121)) (node (lf 134702591025331) (lf 9150593972437638709312) (lf 134702591025331) (lf 134702591025331)) (node (lf 8117540287063797563540) (lf 7674584199774221926408) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 139104664461493)) (node (node (lf 253979) (lf 98966650126366) (lf 253979) (lf 253979)) (node (lf 417835) (lf 828747552983023628) (lf 417835) (lf 417835)) (node (lf 794719) (lf 8560226076996030562318) (lf 794719) (lf 794719)) (lf 8389566573)) (node (node (lf 1324114368627269638) (lf 123158993305676) (lf 1324114368627269638) (lf 1324114368627269638)) (node (lf 12953559217) (lf 1107970730551590934) (lf 12953559217) (lf 12953559217)) (lf 1621361844068098148) (lf 3424531))) (node (node (node (lf 80999653353768227677749252) (lf 3375457) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 62125695672337) (lf 139653010145376) (lf 62125695672337) (lf 62125695672337)) (node (lf 12396716473473078755344) (lf 1130538759554515012) (lf 12396716473473078755344) (lf 12396716473473078755344)) (lf 7584194641)) (node (node (lf 97316510998665) (lf 95667175669776) (lf 97316510998665) (lf 97316510998665)) (node (lf 9002857885867424645268) (lf 9372026976508780085344) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 136904298930389) (lf 8781442889593360089100) (lf 136904298930389) (lf 136904298930389)) (lf 140204444672183)) (node (node (lf 103914386137229) (lf 1835104) (lf 103914386137229) (lf 103914386137229)) (node (lf 2056347) (lf 698140415144149006) (lf 2056347) (lf 2056347)) (node (lf 15101321425) (lf 8707836062781040951318) (lf 15101321425) (lf 15101321425)) (lf 8523849849)) (node (node (lf 59926672416781) (lf 139654889193596) (lf 59926672416781) (lf 59926672416781)) (node (lf 1613961) (lf 1130500274633703462) (lf 1613961) (lf 1613961)) (lf 68726792478765) (lf 3195173))))) (node (node (node (node (node (lf 155655) (lf 3211559) (lf 155655) (lf 155655)) (node (lf 90673421238059478307651596) (lf 94568469331996) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 1777801) (lf 936839992360697894) (lf 1777801) (lf 1777801)) (lf 68726792233005)) (node (node (lf 112709673787531) (lf 3162467) (lf 112709673787531) (lf 112709673787531)) (node (lf 11216124835161333678096) (lf 139654620758136) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 16174948557) (lf 1062963871671484496) (lf 16174948557) (lf 16174948557)) (lf 62129454063665)) (node (node (lf 14027202705) (lf 116557896908816) (lf 14027202705) (lf 14027202705)) (node (lf 65424767508519) (lf 9372081028500401651824) (lf 65424767508519) (lf 65424767508519)) (node (lf 761939) (lf 9002947933666353479692) (lf 761939) (lf 761939)) (lf 139654621749430)) (node (node (lf 52228882882575) (lf 95669054717996) (lf 52228882882575) (lf 52228882882575)) (node (lf 4362575901) (lf 882790748645785614) (lf 4362575901) (lf 4362575901)) (node (lf 876645) (lf 7674638258362913259556) (lf 876645) (lf 876645)) (lf 8523817057))) (node (node (node (lf 4630814725) (lf 3375413) (lf 4630814725) (lf 4630814725)) (node (lf 8707655931444491223180) (lf 94568603549726) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 1679437) (lf 1130504673351368752) (lf 1679437) (lf 1679437)) (lf 139104127590605)) (node (node (lf 1171471) (lf 3482023) (lf 1171471) (lf 1171471)) (node (lf 1080969475564880016) (lf 9298023799943902789678) (lf 1080969475564880016) (lf 1080969475564880016)) (node (lf 696403) (lf 1130538760896692312) (lf 696403) (lf 696403)) (lf 7986913395)) (node (node (lf 46732801187861) (lf 8265006115321614434320) (lf 46732801187861) (lf 46732801187861)) (node (lf 135801968320663) (lf 1130500272620437512) (lf 135801968320663) (lf 135801968320663)) (node (lf 1728715) (lf 8559964868217642598414) (lf 1728715) (lf 1728715)) (lf 8121032761)) (node (node (lf 12953297041) (lf 131953073193006) (lf 12953297041) (lf 12953297041)) (node (lf 16980091037) (lf 698140415546802196) (lf 16980091037) (lf 16980091037)) (node (lf 7315693637) (lf 9076734929752535203888) (lf 7315693637) (lf 7315693637)) (lf 3162371))) (node (node (node (lf 2617368583) (lf 3408193) (lf 2617368583) (lf 2617368583)) (node (lf 97318524477583) (lf 131952938975276) (lf 97318524477583) (lf 97318524477583)) (node (lf 130306155323533) (lf 1130538758212337712) (lf 130306155323533) (lf 130306155323533)) (lf 13503584177088541573166)) (node (node (lf 11745222795) (lf 3178881) (lf 11745222795) (lf 11745222795)) (node (lf 33538930286629) (lf 9298113875234985246772) (lf 33538930286629) (lf 33538930286629)) (node (lf 134704738771155) (lf 1099009161364930670) (lf 134704738771155) (lf 134704738771155)) (lf 112434676557187076642734132)) (node (node (lf 2080563219) (lf 98966515908636) (lf 2080563219) (lf 2080563219)) (node (lf 106115288719541) (lf 1130537656016338952) (lf 106115288719541) (lf 106115288719541)) (node (lf 15101305045) (lf 9076545759876487626766) (lf 15101305045) (lf 15101305045)) (lf 1121531562716496056)) (node (node (lf 99517413499013) (lf 136351656640566) (lf 99517413499013) (lf 99517413499013)) (node (lf 12819292335) (lf 1130494776001740822) (lf 12819292335) (lf 12819292335)) (lf 7986815079) (lf 3293449))) (node (node (node (lf 11476770955) (lf 3539285) (lf 11476770955) (lf 11476770955)) (node (lf 8781505959783715618958) (lf 138551351017536) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 1958111) (lf 972885282054144068) (lf 1958111) (lf 1958111)) (lf 62129856946257)) (node (node (lf 79724190736521) (lf 6346382602065745772560) (lf 79724190736521) (lf 79724190736521)) (node (lf 101716973625493) (lf 9372026958916594040896) (lf 101716973625493) (lf 101716973625493)) (node (lf 5973368855) (lf 9002947931467330224136) (lf 5973368855) (lf 5973368855)) (lf 9150688575524852891828)) (node (node (lf 1269899) (lf 131951999451166) (lf 1269899) (lf 1269899)) (node (lf 1548443) (lf 972862741059141644) (lf 1548443) (lf 1548443)) (node (lf 8523603999) (lf 9076861015148939018260) (lf 8523603999) (lf 8523603999)) (lf 1139548161054572732)) (node (node (lf 12215238823) (lf 131955623329876) (lf 12215238823) (lf 12215238823)) (node (lf 1459212463857246212) (lf 936838887815544859) (lf 1459212463857246212) (lf 1459212463857246212)) (lf 136355549880548) (lf 3391773)))) (node (node (node (node (lf 1204357) (lf 3375405) (lf 1204357) (lf 1204357)) (node (lf 97318390292621) (lf 6641602571436743295004) (lf 97318390292621) (lf 97318390292621)) (node (lf 14027366537) (lf 1044926383417786406) (lf 14027366537) (lf 14027366537)) (lf 139104396091627)) (node (node (lf 95118293082253) (lf 3178857) (lf 95118293082253) (lf 95118293082253)) (node (lf 132503030849709) (lf 8855247897879028072492) (lf 132503030849709) (lf 132503030849709)) (node (lf 1712273) (lf 1098992668690514000) (lf 1712273) (lf 1712273)) (lf 132507192107185)) (node (node (lf 5570207763) (lf 139647641436176) (lf 5570207763) (lf 5570207763)) (node (lf 65424633159703) (lf 129752774959212) (lf 65424633159703) (lf 65424633159703)) (node (lf 680011) (lf 9003074034455920082956) (lf 680011) (lf 680011)) (lf 66528440393833)) (node (node (lf 10671546511) (lf 112161729380396) (lf 10671546511) (lf 10671546511)) (node (lf 4094009373) (lf 972862741193359374) (lf 4094009373) (lf 4094009373)) (node (lf 942187) (lf 8560226089090658467876) (lf 942187) (lf 942187)) (lf 8523620417))) (node (node (node (lf 13221568645) (lf 3178809) (lf 13221568645) (lf 13221568645)) (node (lf 26941189316623) (lf 7527055295275178770462) (lf 26941189316623) (lf 26941189316623)) (node (lf 51132727140421) (lf 1130517867491098672) (lf 51132727140421) (lf 51132727140421)) (lf 9298240007368016167116)) (node (node (lf 25840603750411) (lf 3342711) (lf 25840603750411) (lf 25840603750411)) (node (lf 3557187603) (lf 9297978767246163886132) (lf 3557187603) (lf 3557187603)) (node (lf 133055135768722) (lf 1130534363923857512) (lf 133055135768722) (lf 133055135768722)) (lf 16577880275)) (node (node (lf 10182981059645553156100) (lf 9150503874056812068880) (lf 10182981059645553156100) (lf 10182981059645553156100)) (node (lf 9076626847213796245654) (lf 1130511267736879112) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1663131) (lf 6125057700878335901710) (lf 1663131) (lf 1663131)) (lf 136905775554793)) (node (node (lf 105563720745104) (lf 100067638165556) (lf 105563720745104) (lf 105563720745104)) (node (lf 4362592287) (lf 792718756500865044) (lf 4362592287) (lf 4362592287)) (node (lf 6778560549) (lf 9076861041537218084932) (lf 6778560549) (lf 6778560549)) (lf 3227907))) (node (node (node (lf 1188959098322862084) (lf 3178821) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 131403519221903) (lf 131953073193006) (lf 131403519221903) (lf 131403519221903)) (node (lf 8117504253868195217548) (lf 1130517868027969592) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 16175194347)) (node (node (lf 9346855575561) (lf 94567664025616) (lf 9346855575561) (lf 9346855575561)) (node (lf 64325255864341) (lf 9372026952319524274228) (lf 64325255864341) (lf 64325255864341)) (node (lf 134704738771141) (lf 1130538762775740532) (lf 134704738771141) (lf 134704738771141)) (lf 139104664576181)) (node (node (lf 100066162565266) (lf 131951865233436) (lf 100066162565266) (lf 100066162565266)) (node (lf 105565532897460) (lf 698139315498287116) (lf 105565532897460) (lf 105565532897460)) (node (lf 14832804045) (lf 8560081961807954444302) (lf 14832804045) (lf 14832804045)) (lf 1007731)) (node (node (lf 125356406571173) (lf 116561118134336) (lf 125356406571173) (lf 125356406571173)) (node (lf 17114325151) (lf 1130511268676403222) (lf 17114325151) (lf 17114325151)) (lf 7986798631) (lf 3162383))) (node (node (node (lf 1155085) (lf 3211609) (lf 1155085) (lf 1155085)) (node (lf 26941189365777) (lf 136353133035596) (lf 26941189365777) (lf 26941189365777)) (node (lf 1712209) (lf 1062957274601717828) (lf 1712209) (lf 1712209)) (lf 62129856913457)) (node (node (lf 9731956873) (lf 7822122127965194256400) (lf 9731956873) (lf 9731956873)) (node (lf 134702859460773) (lf 8855392030659290234956) (lf 134702859460773) (lf 134702859460773)) (node (lf 12618104422856315781142) (lf 6493920523659648335884) (lf 12618104422856315781142) (lf 12618104422856315781142)) (lf 8523817079)) (node (node (lf 10478164980977407000588) (lf 1409068) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 1564827) (lf 1062934733606715404) (lf 1564827) (lf 1564827)) (node (lf 2089183) (lf 6789194535126662774806) (lf 2089183) (lf 2089183)) (lf 8523800687)) (node (node (lf 11745452171) (lf 131956428636256) (lf 11745452171) (lf 11745452171)) (node (lf 13758931077) (lf 972867689868099620) (lf 13758931077) (lf 13758931077)) (lf 15906726091) (lf 3522845)))) (node (node (node (node (lf 872488965) (lf 3359023) (lf 872488965) (lf 872488965)) (node (lf 130304007577765) (lf 9150395794262824747036) (lf 130304007577765) (lf 130304007577765)) (node (lf 15638077577) (lf 1071947981182058534) (lf 15638077577) (lf 15638077577)) (lf 139104127639725)) (node (node (lf 112711552835717) (lf 3309929) (lf 112711552835717) (lf 112711552835717)) (node (lf 106114751766673) (lf 7822338316140471222316) (lf 106114751766673) (lf 106114751766673)) (node (lf 15101206733) (lf 1044953871208480856) (lf 15101206733) (lf 15101206733)) (lf 132507057856689)) (node (node (lf 14161191059) (lf 7822194185559232315408) (lf 14161191059) (lf 14161191059)) (node (lf 105015777091751) (lf 1130481580922486792) (lf 105015777091751) (lf 105015777091751)) (node (lf 1810643) (lf 7674512145478718750734) (lf 1810643) (lf 1810643)) (lf 66528440295513)) (node (node (lf 14966579343) (lf 136350985551916) (lf 14966579343) (lf 14966579343)) (node (lf 12953559213) (lf 1062934733740933134) (lf 12953559213) (lf 12953559213)) (node (lf 1990891) (lf 9076734923155465437220) (lf 1990891) (lf 1990891)) (lf 8389533793))) (node (node (node (lf 11074183301) (lf 3359035) (lf 11074183301) (lf 11074183301)) (node (lf 34637770711055) (lf 9150449838557864919070) (lf 34637770711055) (lf 34637770711055)) (node (lf 59928820162573) (lf 1130531061630828592) (lf 59928820162573) (lf 59928820162573)) (lf 9298226494919463764140)) (node (node (lf 9961448974183116652550) (lf 3219847) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 12148170899) (lf 9150449850652492824628) (lf 12148170899) (lf 12148170899)) (node (lf 64327403610181) (lf 1071986464089030764) (lf 64327403610181) (lf 64327403610181)) (lf 68727329415253)) (node (node (lf 810733704834072708) (lf 9371954874934276915216) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 35737953558581) (lf 1130522262853320712) (lf 35737953558581) (lf 35737953558581)) (node (lf 6510321741) (lf 6789149494732342476814) (lf 6510321741) (lf 6510321741)) (lf 136905775456441)) (node (node (lf 123158188507280) (lf 131953475846196) (lf 123158188507280) (lf 123158188507280)) (node (lf 8523341879) (lf 936833944576983060) (lf 8523341879) (lf 8523341879)) (node (lf 15638241445) (lf 9076861061328427384936) (lf 15638241445) (lf 15638241445)) (lf 3350935))) (node (node (node (lf 145136608681988) (lf 3293509) (lf 145136608681988) (lf 145136608681988)) (node (lf 105015105872015) (lf 131953475846196) (lf 105015105872015) (lf 105015105872015)) (node (lf 8707854109071898083468) (lf 1062950677531951160) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 16175194287)) (node (node (lf 44531361898505) (lf 105562780467216) (lf 44531361898505) (lf 44531361898505)) (node (lf 93091568025198314593337364) (lf 8265096213702441074752) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 121510330671253) (lf 8781280757807751200776) (lf 121510330671253) (lf 121510330671253)) (lf 136905641205941)) (node (node (lf 100066162565266) (lf 1294366) (lf 100066162565266) (lf 100066162565266)) (node (lf 136352328261814) (lf 1130494775330652172) (lf 136352328261814) (lf 136352328261814)) (node (lf 14832738461) (lf 7674674275065304383502) (lf 14832738461) (lf 14832738461)) (lf 2056435)) (node (node (lf 56628540203047) (lf 138551351017536) (lf 56628540203047) (lf 56628540203047)) (node (lf 12953575601) (lf 1062934734277804054) (lf 12953575601) (lf 12953575601)) (lf 1621357445551800420) (lf 3408145))) (node (node (node (lf 42334217707533) (lf 3490139) (lf 42334217707533) (lf 42334217707533)) (node (lf 62125695688721) (lf 138552693194836) (lf 62125695688721) (lf 62125695688721)) (node (lf 62128917192721) (lf 1098986071620747332) (lf 62128917192721) (lf 62128917192721)) (lf 7584194665)) (node (node (lf 14026940559) (lf 9371648630159615164432) (lf 14026940559) (lf 14026940559)) (node (lf 9002857885867424759956) (lf 8855446073854818779212) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 8120967257) (lf 7674584201973245181964) (lf 8120967257) (lf 8120967257)) (lf 113039213253971786519593014)) (node (node (lf 10537312397) (lf 1572928) (lf 10537312397) (lf 10537312397)) (node (lf 2056371) (lf 1130537656284774412) (lf 2056371) (lf 2056371)) (node (lf 6510288977) (lf 8560081966206000955414) (lf 6510288977) (lf 6510288977)) (lf 1148555360443547838)) (node (node (lf 24741897609229) (lf 139654083887216) (lf 24741897609229) (lf 24741897609229)) (node (lf 1712325) (lf 1098968479434702884) (lf 1712325) (lf 1712325)) (lf 9224444023324234301610) (lf 3473695)))) (node (node (node (node (lf 2483134469) (lf 3178801) (lf 2483134469) (lf 2483134469)) (node (lf 130303739076749) (lf 9298077833243826683932) (lf 130303739076749) (lf 130303739076749)) (node (lf 15772262603) (lf 1107976778201088038) (lf 15772262603) (lf 15772262603)) (lf 132507057823917)) (node (node (lf 7527046280383705464964) (lf 3162479) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 864788446912544912) (lf 9150593961442522431532) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 132505178579089) (lf 1071975468972752984) (lf 132505178579089) (lf 132505178579089)) (lf 8892402629997261095088)) (node (node (lf 1220629) (lf 9150395787665754980368) (lf 1220629) (lf 1220629)) (node (lf 100617327796375) (lf 738675560167014408) (lf 100617327796375) (lf 100617327796375)) (node (lf 1827027) (lf 6789077437138304417806) (lf 1827027) (lf 1827027)) (lf 8121131065)) (node (node (lf 15100797085) (lf 100067235512366) (lf 15100797085) (lf 15100797085)) (node (lf 12685058205) (lf 1098963530759962638) (lf 12685058205) (lf 12685058205)) (node (lf 7852597349) (lf 9076861025044543668262) (lf 7852597349) (lf 7852597349)) (lf 8121098305))) (node (node (node (lf 1006706695) (lf 3506491) (lf 1006706695) (lf 1006706695)) (node (lf 91277957943850287122169870) (lf 100067101294636) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 100344827939109294114897932) (lf 1130534360165761072) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (lf 69826438324271)) (node (node (lf 96217938927759) (lf 3359103) (lf 96217938927759) (lf 96217938927759)) (node (lf 1482805) (lf 9150503893848021368884) (lf 1482805) (lf 1482805)) (node (lf 102762974726248130400632900) (lf 1108015258624950299) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 68727329169461)) (node (node (lf 7822230220957683957892) (lf 86871887822876) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 1405158271937331252) (lf 1130533257969762312) (lf 1405158271937331252) (lf 1405158271937331252)) (node (lf 6241820701) (lf 8560036925811680657422) (lf 6241820701) (lf 6241820701)) (lf 136904835801273)) (node (node (lf 55528894341157) (lf 105565330604086) (lf 55528894341157) (lf 55528894341157)) (node (lf 12953575607) (lf 1130533258775068692) (lf 12953575607) (lf 12953575607)) (lf 16443547845) (lf 3178761))) (node (node (node (lf 1006739467) (lf 3244369) (lf 1006739467) (lf 1006739467)) (node (lf 7010555477762724118670) (lf 116561118134336) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 1958097) (lf 1098979474550980664) (lf 1958097) (lf 1958097)) (lf 17114718383)) (node (node (lf 44533509398541) (lf 136349106503696) (lf 44533509398541) (lf 44533509398541)) (node (lf 99517816152213) (lf 9298167925027583557696) (lf 99517816152213) (lf 99517816152213)) (node (lf 9003002018649834406036) (lf 6789194527430081380360) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 139104664330421)) (node (node (lf 221203) (lf 100066161770526) (lf 221203) (lf 221203)) (node (lf 94905178124558540946620442) (lf 882790748511567884) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 8523620447) (lf 8781587005880947834894) (lf 8523620447) (lf 8523620447)) (lf 114852565098911132447113276)) (node (node (lf 1324114369164140550) (lf 131955086458956) (lf 1324114369164140550) (lf 1324114369164140550)) (node (lf 12953526449) (lf 747687708499165220) (lf 12953526449) (lf 12953526449)) (lf 136905372803301) (lf 3195157))) (node (node (node (lf 81000833945388945089052676) (lf 3408225) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 62126769446929) (lf 136355548954736) (lf 62126769446929) (lf 62126769446929)) (node (lf 1513271053890756624) (lf 972891879123910736) (lf 1513271053890756624) (lf 1513271053890756624)) (lf 7584194609)) (node (node (lf 11879456909) (lf 98965710602256) (lf 11879456909) (lf 11879456909)) (node (lf 1499191) (lf 9298276029010826690656) (lf 1499191) (lf 1499191)) (node (lf 16711885013) (lf 9002803818478277361676) (lf 16711885013) (lf 16711885013)) (lf 140204310421687)) (node (node (lf 121506572181645) (lf 1966192) (lf 121506572181645) (lf 121506572181645)) (node (lf 9224227824150015983770) (lf 747682759824424974) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 15101305041) (lf 8781623039076013375510) (lf 15101305041) (lf 15101305041)) (lf 8523849841)) (node (node (lf 59926403915789) (lf 86871887822876) (lf 59926403915789) (lf 59926403915789)) (node (lf 1777873) (lf 828753601303609382) (lf 1777873) (lf 1777873)) (lf 59930564993069) (lf 3227941))))))
set_option maxRecDepth 524288 in
private def p28064 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1dbc4c24d31800e0004701834088bb0c4c06d80dd007e3532189c1e3091a122c22e845f062609140f2832708b226144be878b12fd11663aa877a8627036c01f846106260fdc6a44313807e036c230831303ce0c9c6988d54862700fc06d8461090634c46aa8327062605544e0845900ea06744a44e05914620ca189c0db01ba0c4c17f8041008600fc7028d731ada0e640f34e0585fe0104021803f1c09387601d80129c370b2c68a4e03825a38544184d158002171439585a31c050c4e18982ff01ba010c01f8d531a2a118469cc3f71a71385e2a785309c2b22dc3ef489f916a227a5cecb9d173614c2701c5d9038a1ec6689889086270bfc18987b101ba0104021803f03ce346c6b64de190f6215a3d8c0cd05fe0c4c5e580dd008600fc0f387b11a752f2e0c7814f0022032a3d8c2ff06260ffc0668461007e010c06d8de103ce2f2c1ef8d3d1c1634fc3d88e029c171a6c1534bcb9bfa2f2a68dc4611a3535ae38c8ddc9a2722dc3fe4bcb808600fc0f3846108be34f46898d371a8612e45e58d6a9bc3079c2308d3486270bfc06e8041008600fc18984591bc20e64702c46103ca346a6f0c2ff1bc20374021803f03ca345668a8d3a9bc30ffc23082ff0626010c01f8d531a7a3784701cd131bfb044c0a94de1808600fc3d88d6b880234fa6a9c2ff03c9354615f83529a9f0cdc4b947b18972033400380010b420fac42a87b10fc204ac0b48075037215d43928de088b3036c06e80cd008200fc6b584591a9b352c68ac18f02a91166230845907fe353222cc46117062e1422e84590906122c24681b9036e054c1e5811b022627742988d1503e207ac2ac8553097218d44ed84391aa134c600083ff080235346a785a10b8e380c38b80770bb222443d687fd10a2070c1f58d31096212e425b8d151aa6044c01b82f1027937962e285a1000237f42ec8077113235e60e188038f6e200a036c16700d935c6122824106fd2f2e00085a10b8a1cac5e54d238b422f2e2ec8a019bb60faa438c8a310e10e6669182471ad90c4e17f80db01ba03340208d7106260e640b48e050362122c6f249dd88c2382a3f8ce1d0fe10e661898d7107820bfc06d80dd00de0104021803f1c0a27744a08161073206ac5008c2f1a9635cc6ce8e2304a20dfa500c161140207ac68e8e251c46060428d837e9403264c246878b1329277670283c105fe25040b08399140207ac4c2875513ba11845e54a019c2a266a4eecd731c460dfa189cd711402036c06e80cd00de01cc03b89dd062535ae6b98d1d88c234724eec04105fe0f8c6bc8d6b035627746f2c1551ae52776241848d13ba35de3c589de9ad7253470081b0862700fc0218d791c2e38541894bcb82aa3472189c39902c200fc021804105fe35e41e08de513ca05740c485570fea06043dc8e25105a35cc6b58bcb1a3a0ffc20082511aea35dc1bf8e030625385e1e0894d036225542b584970eaa1de46a5825b1b39385632f856f0782383e3aa877886270aac1894d79852635e44a0897f03561e2c4be4d798782385a6b8c0db01ba35c46bc8e05033a0f0401f894303d603246a58e0b88be09926bcc0751c0a0f0401f8d791a96120c22f8e15131d380e38b85c71bb935e60208043007e063c6b98d6b07fe100412d8e031aee35e43928dfc9ae3067403989409403036c06e8041007e280470f8e0f076a0ecc6b8895b1c1e35c41da83b3076e0ea40668e0b02d2386c0d84e0b9c160bfc7068de50eaa25640d8839703d605841bf8e271c4704640a74d71876625c47028d711c52063c7114e2987ee35ca6b8cd49031e35c270cc6b10b31383e0398077076a0ecc1db83a91bca383c70c4e279ae60fdc6b84e258226053a711c3f71a95383e1db83b51bca0ecc7074e01883a3802710c961033e252a500ca011c3f0eac4bb4aa78f2e2a9a70ec8c110f904ce09981310025386e0d2896d1c33381c4ad4a01876a0ecc500895b076e0ea470bce07130938262308c2c94030ecc4b8803f01ba036c50083b5076e0ea47028e1700ea261432f80c91c12352a70bc19d1bca250c32f80c91c2b07ac1324e138a9e1372708c54f09c93816145896e94030f8c1da83b3076e0ea4037807300ee37947078e051c0e2802702c9630aae10747024e0f833a15cc4a689450906107432f80c908d938360d281ab127d382e1458a269c1309940f58483131d381e3aa856f0cbe1de2702c483089d37966f2896c9c0735d40c78d4c9c03152424b844e9bff214c3e6c8ad0f9937f62e28ddc9bf7228c3f0489d915a22726fcc549089d37de2a58df5874237ce3a987689bc3000427c8de107cd37c645b88509bdf0fa46f6c89d115a214a434c8c110d137ae6e9887e9bd321fc408c8bb102121b6442886c9bcf1ee44354de5833a25526f1c85710f620026f0c851116e21ba414c82911661fa26efc7550ee9377600085a107d217646edc851116e22426ecc5ed0c61375e0f582608f771eec3ec80e29bab211c6e9c8bb0fcd374627a84a70985373e25384ee9b9b0b646e44dcb856a37260f5839d06fd371e0ad854502e11fee3fd8887916a20123d4c7a9110e164240dc8a71035205e46088169b8b044c00948b9917622e26e1c8451b8323043f847f9910a1fe245fc8c1117d36fe2c8888f116a221a3dec7bd0fd936f60ad807302e6038c3f388bb0fad) (q (ReplayFast.packedGroup 6 0x361a755c0430f821f1c45b887b10a2202c0ef85cf1b2e3aa61fd8d8b1d4f00741f58e6909723a546ca82eb1ac9163602184051b1a01543e087c7116e21ec42888a910161ca4753858d060e3a746cb458d83be16342e78d970e5e3654360c75d0d8212dc7484ea79d4e10146c6804300aa1f0445b88510f8e21ec4058729106a3aa418383231b2d3aa602181df0682173c15f83fb1b2e3a546c54ea7880a363402180550f8222dc42887c710f6202c394883505fe077c1a085cf057e365c74e8ea59d2a3a42751c2ff064505f62028d8d02fa362426a8ea19ad23a7e0f2831b1d2d05f66c8817d03c93a666e987f29d2707c41bf43238e0a0fec3548d8b1d3636520bec4051b1a0bfc7498e991ad20c7c1918e91003a05f402b8d599ab221420becbed17d200741f583e90972015c25884391aca1f1c67b811310f600c441a80130682019c15f837f02fa04fa74cc2ff080a363402080550f821f1c45b887b10a220d41a082bf1d323a5c74ec72f1b2a0fec6c58e9b803a39a274ccd8d07f6362c74a8e9789d6365a74ac01d07d639a42588d950b66388a749c4050e523632748c3fb1b153a3e25884d107d6362a746c3d31b0d3a2e1e982869d130c146b0cd6100a93a1e11781dc9d0b05dc01887789d071c942ec4e818b920c1439587331a8e39c273fc219041e0dfa73ec71d1cf70bf46ca4e79897a359273bc7111b2d39d62cb86609ce700741f44e718b3a1762265c0191aca044c00e8d8b1caa00545f68be9019a05dc09c84cb09ae0fb404e8069032614c2737c17d1c6d39b611881dc9cd719cc1434e698b56399e25b83ea9ccb18c431a8597084e1b8c1f384b71b29398e35485bf0b3139862358d929cbf12e41f54e5d8062396e0bb8e189cb30c3c3994e5787f217642d08d8a9cab006c00b8cf68327064c7194e53912e3946029833190f61f1a197c32f06d60cc2727c04500be002a726c30703be351c2ed4e4b90121f4645687d09c93003c0a74e4783ba39166af80528e67172402481de85fb1aa4399870485f30bf41b182f89c8715bc32987729c0f0f347034a7b94f629f63cd878f151129ee53d878314f9390628d851507921dda71fc6fd07311bae01981cc8dcb044c09b46398dd6165437246358c72164c31a4813914e204a71ec1e9047d38ee2e181d49c73132c2984e3780ca026a71ac3c7065138ce08981509c63164c3304e2f90862262170c2e1026d37662dd8dd89c5b007c0ff81c29c57044c09e4e2980ca032a713c065013d388e35486e69c3f0d7c4268840905b22cc4164e1b8de61bbc4e54e1980ca0272701c16702c202726f3c4a90d65379645b88a89b3b0b6c09b4d73860e077a6b6ce1906fd35860ef8d5f910e1efa6aec11b095d356e02887fd8ffa356645b87c09aaf224c411c8ad104535362eb81dd1a8f221c447481f916a207a6a2c051116a1efa432c8b310c9350e2cc87570d5e14c2458c8b50f4d1ee63dc88b09a831474297844e8f6f1edc42c4d3f91aa052446546ab8eae1aaa69ec5a107d11aae35585309a770b2c2d18023038934e62d085d88dbf1b7c3b34779822604e2052c573079e1de2050c0a1001a029269bc47301c534d62a783ed089d34be24c86a48d9b1b6c36685988ed31d541e2856b0eee0e6c2a587691a5b17b4690443f8ad634aa21dc43b0a1210fa695c755078a1de2694c4ef1a4f379c3fa49f193de27c43cc89d09a4b15543b44d2388461d642b786590ef20db42fb4d218ea61d9c3b481418d5216e42cc413b8276003c0a04d1f85d2074a3d6c00b0f5a1eaa68ec7550df21ddc28f86b29a370f3422c4d198cde17142ed4d178b46070a26ac31903c90e661e48dde8233046406d80dd0082010c01f84d51ae635b41cc81e289ab04640208043007e346c26a8119008200fc230845f1a5513560f184d50232010401f82471a2e07942008d271a32347c18d87111a59346639583ff1a49345e26a82470232010401f840107ee349c69085c51bba379403b84391a3225bc10b8d2889ab046406d8041007e3472264c4c909aa14c268ac24903c511762e2866b0bb5090624581b08233036c06e80cd008600fc120845d1b3a301c69d8c09031e0bbc0aa8151078e090c08c811b06fe119423483dd0a62264e0db854d035d11761208043007e118422e84011a7e264c38587170e561c846a38d371a8a1aa418e870488bb00fc021824108c211744c9c3ff1a79172e0008d2288bb118401f82410086117c6a184011a7e34e42e280db008600fc69a80010b4237746f285d9087201dc69788911a82085c3d6885109160fac2798992857b0af41bf43a38a9e114a189c2b50655090612081e285df063c6a6424183ca0c7c19183270632117418980dd007e091c124824117162e346ab8d611abe0dfc2e582ef07f210146ac8d5d0e3237946ee8d3300ee084c4b742ef88ba0374189803f048e2e340f2831f06462e2c120837f07ba09246af83271ac20c646ab80cd00de356c38d898105de0fec2f282a9074606e44a08e0100ea25e2177c03f1ab6355c0258d5d08361d141778d331a2a386c15f8d170226369e01c8da389b204f2177c5bf0076084c17781d488bb037401f80db0626352c0c780cd08ba3536065801102a1117606e803f01b60c4c6a5825b04ae11741938d4c9aab10143514d4d9b4e368c23484591a93) (ReplayFast.packedGroup 6 0x11ac3bd8d9304bb1dbc1188a5284af1cfc75c8d8c8443361c003870b1b1208846cb825d045a39ac13f8d8503ca095c17f83d106860c24418427f8086173c723425784ba361c06a8d3303ca095c1288e6b04fe35a40208ec0861322dc42884051c5509fe06d8cf701aa34cc0668bed17d2063c18f837f02f606ba12ec0070442365c6c48d8701b633dc06a8d330e160334714818f1ad201041848e6b00a61f1c43d8835068609fc13985e5149d08866c48d8701b633dc06a8d3300ca033439a872f1b1a36541e9822104ba0f041f0817b072a0e5c050809b006a00c46c58d65096e0b3c7088a5484bb0334714819507c225c41cb826f12dd08865f68be90bca178c531827704fa19fc3398a4b148236446c981eb044217b412e8d6c8be317ac30643038ede190a003c0cd17da2f9c2f88d970f6e010c020803f023236146b48d3319ee135420280651d2236246c68d87031e38a412b825b08d21dec1fd8d8b0eea215c428885510f622dc451883510de1f840038d65059300c46e240078e36001c00084b9025604b427c8169059215d429d81b502e60f443f3834311760c0c37a87f3031228ea3dbc5f11b2e03347548d851d8e33dc72a80cf1a663b146b48e450b9e07743db81de9d8f3aa46c285f11b2e03347358ec71a6603546c38e451d950b96172837e9d97173c0ee81df045a08e41838d931b121a4c1ef82a69d8f39ac2f88d971d5236142e780cd1d8e35a40c78e291d9308b47234ec79cd63b162e7830f1d8739140ef4ea99cd63af467b80cd1d523a446c38ec187f6362c02987c1080a22dc6c688510ee93af606d80cf1b0e3aae7488d329d5334cc06a8d8700a60fec6c581e30f82101445b8d8d10a239a41f483eb1b2a109c25c85b31aca179c0bb828f01413a4612381e29c5736343ba8e908f6f0bfc1168bca8c971dbc32545f19c5616c42f88e2b1b0e3a542028d8d0f6e10146c68e2b1d2a0fec6c5877510a222dc3e08ea91ad201040294ea9864e3a8e0f38e070e0d3a5606d8cf7003a00646c58d651cb7112c1914e2b9b22396c6c28e6b1c55110622484410a6138ae2028d8d00863a547158d889d2b10146c6804300a61f043e388b710f6214441a8ea29cd700747484e2b9c56014a3dbcd871b0a010c1fd80531b161f243db87749ccb063c7144e5b97da2fa42028d8d03c607941fd8321064e362c6b4801d0082014c3e088b710a23a5473483eb0eea36542588d870b661aa437083a11ae11dd600e80db19ee0fa41f5842709723594191c031019a035472d8d3280ab363c19180548ec30fec2f38d8b0d2e169c6c846ad80d607ca191c58506461ab46cb87611b0a1dd46c48d618e7635266ca85ab1d211dd602183071ac11d8619187611a9236223b0c6ad0646015c3e3887b106a1c2c3b08d8703c609140f282ff0eea0d0a3b0cd530e163aba360c5ab1b291ab619187351d5636322c6c6f90b310c8e2c28ea51d520c8c6cb859b1d4a10146c68eb30be236246c3871b00ae1f1c43d8835104a1ab42c686c1068608b417f81e68d5b166c75284051b1a0c8c7598d8900ae1f1c43d8825106a1f0445b88511b2e1c6c2f88d8717da2fa41fd8d8b003a16ac6ca8eaf05fe079c11683d3050239ac1a281f51b260afc2f6825904a639942cc87610d5a0dfa757c3d306850c8e2c28ea506463aa66c280431d510c8e752859b0be2361c1918eae8be31a5c2f343239d4a10146c680570f8e21ec412883506461634360822d0e52079c17f834286471f0445b88510b363a942028d8d17da2fa41fd8d8b003a16ac6ca86a90b3217c475e83231d7f0c84192837e9d7b166c3b086e30dc20e742588635084e0f9a752cd910b4e3a426a4c73b1b2a1cfc6c684d51ad23a440208d48911322dc44485909a9300747348d59009d083e00180b682fb00c407f817700ce083c04d40559b1e05f42028d8d1d4a35246c4873b1b2a3ae46c2804300aa3aee3e088b710a2399a75cc7371b2e13542758d689a933a942028d8d00ae1f043e388b710f621444058d491b0a010c7338d950e5e35cc6cb4e6787f6362c00e8e669a9307942028d8d1d4a3aac02b87c710f620d438582ff0686078c1e387759b2e2fb41e98d871a2a364c3ba8d489d57015c3e088b710a23a72752c4051b1a3a946cb8eab1b123acc6c280430b9e3aa602a87c710f6202c0ee8e8d9d1a3aa275bcd931d6b11ac6994eb39b2e16c45f681e50bce0c5c34587751b261dbc3898a869d573a946cb80570f8e21ec4058eab1b0a010c6b9c5cf1ae53aae2028d8d00ae3a946cb871b1aa63aaa758c5ed0c65015e02a800100ad3aae3e3887b106a0d0c2c68ea98b62179a752c4051b1a3aac6c2804300aa1f043e388b710f6214441a8ea31d523622751cea30e523a92755ceab1d5f3624756c31b03c93aae2028d8d1d56000402080571ad21f0419388b710a20c8a755c4051b1a1ca40f28d8d00aa1f1c43d88350f8222dc42882ff1d4b0d0415f8ea49d4f00741f54e8d8d161a5c7568d929153364c3b78a868d83198c745458d8d2e3a320becd8f1b2210146c6817d1b0a010c2c68d8900aa1f0445b88a91d4e38ac39b873b1b2e365435386c09c571f0445b88511c553a9e3e088b710a21c2c715ceab07f6362c00e83eb07d239a425c8ea7096210e46ca8d651b2e33dc175830f006238ac6b44ead8462))) (q (q (ReplayFast.packedGroup 6 0xc8e0038cdd04fe13c42e88d890e56106c19180390baa35a40898441008600fc6c28d3303c6031e06380128883044c003871b1b2e171c2208d85060e39343f3866f1d6d110601c81e3002608b402e80c7088234cc3df80d514751c6e39a8d850e36132e02b84cb00a51c6e00387c90f8e210c43d8899101634647478eb68bab001c39580410e3617546c2471b8082001c2e48e811d12364406d8e5b19ed17560f282ff088221ac3e344418072015c02980d51caa34cc03284690026045c2204323800e09fc66e8d890e5635941918043007e361469981e503c6096c17f8d931a32225445188331d5d0c8e00c800700a61f243e3884310f6226440588351a32364c2358d331d1e36140f282ff1d5d09fe66e80071b1a09fc385871b0e721cf474a8d971b2a1a142e3859f0baa224445b8851000e167c1fc8d8b003a0c8c73c83ea90d721ec41a8eae8e3709fc6c68cdd000e09ac2e8886b09fe0fe46c5871b0e62365c342887512fe015c35180d51d6921ae13f8d8d19ba21ac0218041007e36146b48d3303c60324719486b87f2362c00385a10e160c8c34285dc8977354c6c2427f99ba09fc6b284bb1b12006443548759d3a1f22435cd8d19ba3a54029886b0f923a746cb486b80a639147568d84897700646c6800713021c8c38c8d951b2e1aa438284bb1ad20c9c6c2804300a6391439a8d84897700646c6804100a61f244218899097638bc6cb44bb8032001c02080530f7e22d43f187cf0f92210c44c87c1116e21440868d8d17d62f9c3768e451cd6361469981e503c6035417f83f9045a052c6c585650b420fac05b84a70976018c269c4ed0a2621ac459887484ff36342698d8919ba001c13f8d690226054c17f8319063a36146cb85c90086077c4068e9d90862264717427f808209fc6c28ea31c8a014406a8d331cd60c8c74e4e45800e17243e487c7108621ec44c880b1cd63912751c01d1d3b0fe46c54e95808601046c284d51ad13a3e2e48e869d1b1c9c0034e6b800e0fe42358d8b1b26399e2d085c50cde175a722ce871a65134e003872713010846108837e8647007400385a11122225c45b887b10a21f1c1f48051084e036c1918cf684ff0fe46c5801d000e16841358e671b2e171c13f85030af61a1472285d708d6225c699887b01aa1f1c028427f800e171c269827f1b2a215c387887b112e395a733c31b1d4539166c98d97000e17445f686a30ee61c443b78b0488832fb45f480db19ee11041914e2f800e171c715c7111cad38463e48e2f0bad371671787c89b1f1efc02980571d2a36446b6c59d0cf6175a6b0cd5900a535166a288049a931efc0264d1b88d214c2107c20f00992f2e06a804c955736546c48d6505f213841678aaa94c708c475b4a4f87a206ba44dc8b71135292e20e8530947702dc455c8b50f9d17c60fe85a7087217c2452c1dd0c8a203442188a49153063c0a848a183fa10e404040098012052a418c8c1106e0d7a40fc3df05511f9e06a822f00ae357c0ec412d821a12e4012812c8fbf15a42c147b78d521c023bdc5b10bda1a2c319427f84fe3a3a3bac5ab0ec312f41f5471b9aca36246ca82f9059e12f452a40079b1e001c2048cdc89cb00ac02d44e189c2145c272464b9b1a1ca44c0430981fa016a122c02901f6016a110c81f1009015645a87e2800f363c02a80070442358411080071cd616141228d850086014c3e3887b101607747468ea4848b07941fd831b080a362c6c685a71d663642110ce6b000e16140668d89044233dc08c80cf1d7a34cc6c28e4700a608b43e3887b10161b040ef8d6905fe2f2a110cd89061239ac00382211b0a010c02987c710f6202c6b98d970e5e3522110c3090e1639ac00385890b0a033438d8d690e6a365c1108053007e34cc32588a108d622b46c988ab0ede354c37b42218e6a365c38580cd17da2fa43e487c7108621ec45288350c9634cc06a8d8703c6079412282ff063e39fc1a183d10441192e2c28587031e38a4235822d0c96364a39ac32703c91c6e735804100a61c6c6cb84eb080a363238dc7c1116e214439a8e9d1b190c267358007061233dc08c8ebd00a636143e3887b10161b046b98d690eea365a184c007080a363406683091ad21dd46cb871b0ec200fc699818f1c5211a42358d1b11511d8600383091ad239ac2c28587019a014c3e48843114a1d846c380d51a66063c714846b045a364c33986448eeb39ac2c283fb1b1616ac6ca86a90e0a0bfc1938d8500863b0a184c007080a3634735804100a61f0445b88510fbe1d846c383091d2d1d862cd87608d831614321c30503bd0c2673580070b3603341fd8d8b0b4e16ac6c88d950d5216641848d65097204341f3812b025a109c0b482bf0142185c371430981aa34cc066803102ee0c8c30c8e3684ff134426986c11b15095e17584d30dcd065e1168644832b10742364007800e065412b81971b121cfc39d8d8d1b2a39ac75d805284af010c01f8eab1b09065e735800700a61f1c43d880b032e365c6b98d851d7a33dc0038e6b00a6065c6cb87c710f620d40ca870b019a2fb45f481e503c60bfc1e38343080a0f446c684eb1ad20c7c73f82218bca0aa20cbc7c1116e214439a872f1b1a399c6ca4195800e03346c380d501b634cc67b82210e6e365c73582571b0a010c2e78ec91b2e2fb47148197032a) (ReplayFast.packedGroup 6 0x36246c38d8d0e560f4c34285dd112a228c4198d530685375601281929b9705dc09b8da78022026a6c8c40700d1363e1e38dca8fdb1fb41af8d31910a20fa457c113115d337615f813c915f0c9c0a94875820601a218ac31506fd218e01788358206016a417c41d08a520163cf89768f8f08c43378d4c8f5717b42cc46f7804a34e46ed819289971c646b984c99a8e17621abc31b0e720d5a1c3c1e503c60c546b8434190fe0c9645d886284ff03d406541938b42397a0b6c01d00a5051e0c181b480d3337400380690682051c0b68d970b8e064c08984d51bfa361417f804303be203442188991069064e0a3806919ba13546c2804304fe361c1a0800719ba35940b68d970b8e064c6c584410f92210c44c85d90b3639c46c885db0cc60c9467b87c710f6202c034814709aa36140ef82ff0f8222dc3d5801902a6042c005805f1a6611ac2648d92864b001c10d844b1b4e18ca0b6c14700d20c740b68dfd1ac905b60348147063a0d0466e800705fa13546ca8d850b3e172402185d91b8a11020a3c1471b1a35a474b80071ad201a42658d8504fe361c1a085c919ba01040c98d8b064a11046b280531caa38ac44788b5100a1ccc1868017066a2f9c1ef8177128225dc1c3816d0c9737541ea4325800e17243e487c7108621ec44c880b0bb239642cf8d97064a3652265c1471b1a3a7c0344341828e0c8c6c64325800e0c846c287c710f6202c39982ff05f90c8618d82fc80d3051c6c68cdd000e3624395832100d236142e48043064a0d046cb432599ba010c00385c9028e3634395827f1b0e35cc1838e4d101a20143318843116a22643df882f1ce2014c02b83431b22395406683248683001c0c984cb1b15064e00e8e531a7101a619081471b1a33746c480070e56174420d8069007e34cc2358d9303263594089803900261324032889719ee21ec08c87c700ad064e190827f1b0e3374034803f1a66091c0f382ff08d6364c2328469000e17440a3841b1b1a36243958bed17d2064c2648895112e228c43d88330f8e0d0402b82cf0232365467b85bf14c600d4224c44907e9132622e800683272fb45f484b11a620b3c2648d9480d3001c2e881470642106c66e8bed17d2192c22080531aca005472a81130026064c03484d71d09192e003864b1b2e171c0a38d8d1b121cac13f8d870f92210c44c88af0bb239c42ed85891b22198c43a82490bda079c33082ff0eda1bda43ac007113221d2531c6ab1aba14c2325c0070ba2051c190841b1b1a33746c4872b04fe361c38d8a63048e364c69985c5007e132e71c84ca8643051c6c68cdd1b12001c395827f1b0e35a402084eb1b2e0c846c285c91d120c142338e81019a20344028d91108622d444c87bf105e176c02983430cc63954192c3d104360aa2190c0070ba2051c20d8cdd1ad201046c68d890e5609fc6c38bed17d2363c220805300ae359472a80cd02fa192c71585850b8a17746c986630492079c19283211d7e39fc1ee82a48c9733740a38d8d1ad201046c784411aca36240298e5500ae05dc0668015000e174420d872b04fe361c5f68be9112a228c4198e451cae192a722ce4503c9395e0a380070ba213643a44e4585fe0c9419083411cfe0afc04d8011027d38e63e48843113238aa6c7c7c91086226400385d1028e106c6c68d890e5609fc6c38e2b0b0a17142ee8d930cc609240f38d8f1c8a1d2471c4e45800e1bfc32c85990cee16ec6c84e399cea1c0226bc4d71c71363e0038d8f1cc538ae00385d91ce2167c6c88d951cc6369e2f6887588ba364a0a3ccdd028e3a540a38cdd000e369c6b48e2b10ea39146cb85c71cae11046b24e57800e37f417f83191b0a077c40688431132395a722c8751b4e35a40a38cdd000e0c7417e84d51bfa36546c28d650b3e172400c85d91bb6396a43ac0071cee369c6b48147063a21d2715cda71ad2051c66e80070f821f243e38e45116e210c43d8d8510a2226440585c903be0bfc6fe8d650032396c7158d969cb737f46b2800705fa0fe46ca8d8b0b3e1d826d3cda7028e001c3e487c7108621ec44c880b1c8a36142e48e590e66365c17f82fd1b2a167c43a85d89c8b1f244218899028e09fc6c3800703ca078c1fc831b0492362c6cb8d930b42171c717c66b0bad051e6c481471c5e33740218d85008235a413f8d87007e34cc1238057019a04647328cf69c5f36240a38da799ba3a8c029414784fe361c66e80070f92051c4218043008200fc44c8d851ad234cc123871b1c5d051e13f8d87000e1f244218899028e369c717cd970b8e1c6472b4da7800e3a3472b85c50b92364c5318d84828f1f1c43d880b0f92210c44c80071ad23a342338d85028e365c2e38e5688cf172432141479ad2337474687c9108622643e088b704fe361c0038be907f2395c6c585850b8a00742ee8d930cc60924235846703ce34cc1928199028e1bf43308d8f8bda363a0a3c7ab135225a40a380af0015363e33b8d9094c7092438d48759cfa001a435c0cf00a11c6e19381e68bab000c02843238e4a001a13fc00719ba09fc1918e950e3635a426a8d850b9217544068805108622d444c87bf088235940898dfd063a365c38b88359a7217646c5859f1b2a0bac6d3471b9d2a001c74f8d850b9217544068805108622d444c8d8e8bab001c2e481dd1d1e298a220c01900a5)) (q (ReplayFast.packedGroup 6 0x233a005c7cd001503c6184840310c6367c68a8db9106a359c0788d631b66034c1fe8407081236bc6da8db71baa10cc33688b490c7040c6de88629b9708540e84dbd880e03c46b188351ace36f46cd802d00b536f62e48db5008e008c2d18d991a76345c6d681f51d06223c44381dd045a36761ef829e9b33172468988911d05365e0e28d9a9b2b345c6cd4835805620d2078c40701e2218e2048db681e336d407888631b5d03c60788d671b2a1c9437b40f181e213926cac5c91d22367a6c9c7270bb136462e48d931b22039e073805a9b2700a46c8cd110d06215a6c6cdb31b5e358c6c680590052344422880d31a4936366d98daf1ac6215441a8da886130c246884cdd804e0fac0e284b119b921562e488549b1700b441a4d8987f20ffc6d78db30cda2102415c7c10f7e344c44381c5038607740ef838b058a07a41d9876510560c4222bc04308811146228851908ad0f9e01283e69b0f030c0f14d8584b6078a0a6c013029a032a42bc857107935a62588d65857e04ea6a9c6c90b3102e602f84330171351e1df83e097db204c3b345878b0e2fb2699c2b505e507c6129837e83df07c42cc411d84ca0dcc0f78013023a147c293846c9a63376c2ee4d25886623625f6c2330c892fae26c83f497d315c40bc40678bea019c0f94be7907a10cc45a4acf9bb6174a555c5a700be00840fe80811bfe0fa2531c90b0bca2422500c183118315d40d948bb8b621a2c2f348b7886234f20a5c305029522d6439847a91671a4c2f343e789720f9a458c41d089922be1e4837e915b19f423d48a78aea06c2451c54b033122662ce86790ba522564c98583036d2156426868710a922360bb813a80db05dc036488b8d062102442c549089902e605b80b907cd220e2cf87230bb120f6010883c90f71c9c2ee48798d06175a430c6830bb911f623e80b68f9f08bc41b447d88fa1f3c4304875883a113a439c7af10a517762ee85850bb521be2dd882e90bf15cc0bc485d8ad6160a42dc43307d1215e6ed884090ab351c4204851908216840128a00909b011c74748438b920772420c5a10bad20fe34386751b3120f62198d3c90771d2435487469073167c39185dc8107020c0094837816e392c0ee48278086391a406c38f1b791fbe0188dca8f8f17243e344cb8b92132a184c02906111f8e01f8e8e8be319a42f847e180863a1a360c0490d81095e39e82568fbb04546ce42e1822a0b8236fc7530dbd1da63b4843e8fb73834710417182b605c20c4c15d031106360ae818c8ebf1d2c3af417382b605ca0bac15b02e905be0ad816e831705740c547718e9a1dc23ecc84d0fdd1f4e44288828bef210c2fb47cf90861f4a3e4c8430f911ace43d86b28f97229c42e47b5914e1f623b1c8b30ec51d9645d87648f6722ec42d477391821dca088c8c102211ebe456885e8f4f22dc3e5471b916a1c6a2c8c88d0b211dde44585908a2721e4289477390e6144a1afc83f06bd1dae41d835e8ecf20f41af476590720d7a088c7db02211d8e3ee811080171ebc005471b8f4e002a359c7b3001517de3da800a8b971d5c6f344e98b5238b2273c7551c8513263a98d24823b059408e44bb8eae1aca212c7550ee50d0e3aa8776830305840c043238eb217da16ac7530ecd08ae3a9876483331d4c3b1417982c60662095c7530ed502963aa80a4817322ac427400780d204ac5f4800717da101c1fe8d8d1b160c8c1158d8505aa00ac0898013084a02e471988af0ae2365c2e385cb096212dc3bc8d9502f2298a05cc06902560b5401584071b1a0c8c1158d850226004c02e800707fa362c2d08e33115e060c0628d971a66171c2ec888f116a1f3c05c822d03c50b5603484071b1a0c8c1158d8505aa0ff46c58d65068636346c58d65097204ac00385c70b8a365c6c98ead0e360c9c32f8aab0d521c221a1c00706461bda115c06907fa362c00382d50b4204ac115802b022638cc18680471a660314009430d8b9213240ef422b800e01a41fe8d8b0b92101c1158d8c85ab12ec17f806907fa362c2038d8d000e0b5439587170e42362473d8d9685ab001c2e482ff0256054c089822b8dee3592095c12b0685089e11383650455078628c846c825b1e3c567412b80d204ac2038d8c82573a846b48d85068604b46998007009201a41fe8d8b0b4236446c685c90256361c11781dd101a210c44c83230bb104ae0348d691b0a0d0c0958d65005621d402d412d80d204ac6b2802b000e01241fe8d8b0b42172445880f100b504ae024806907fa362c6c88d8d066a001c2e48beb17ce043425c8dd5004a215c427885110aa21ec45a88b71146202c3d387e310de1f84005812d02562254699806300c20b540f080af02950b561c6830b061a0d7c4208837109a230443c882705aa1c8427c84e909ce14ec289489580d20ff46c580071b2236346ea885710f6202c44a873299ef03c40654895809201a41fe8d8b1b2236340038dd510aa228c3f0812d057e16842e482ff112a22c66c387c71cc122561ef834e90ef19942e948338a260d7c6988876868736446c68d6900d2001c6c4872b068636142e483050e66203442188991a7220ca1a1c069068620ce1fe8d8a86870d0c0f182471b2236346998d6900d220d40348007002a00ac0148d6519ee04340c98e4f1162213a1a1cd91000e01a41fe8d8b0b42) (ReplayFast.packedGroup 6 0x1f443e180568893170c0328e1d022e1194234836309ae1122323c0f119d2035c0708d631b5205dc10a8e36843b03c4674801d1b5e0fdc6d980091b6e00540788ce90036366c00e8daf0032359c0498dbb0b3e03346dc85c50cda175c08ec8970662015a049c5c309b20bc41fa809303a901766dc80091b6e17146628cc1042a074410e859b0b8236b42ec87231b7500260788ce9001236a402e811d01c211f62308db2859316bc72f411d80ba00246d48db901e233a46628cc108c236cc08e80010082010c6c18d9f00ae1f043e183fb1be21ebc6d782c91b36218c019847d1a210b262308db30666191c6888d6700ca0b22324c1f9050904766dc80091b5203c4674811d1ace006402687bf110e0b346cf87c30f5e1f046f8805d08c236cc6628cc107f636bc23e8d110c8e366c01988628c8f03c467480190b5e397c1ecc4051b6904760788ce9023a00740c7411d801236a46dc805d08c236cc33a80f119d201443df87c3110e208c3d783d9023a34421ecc47b0866063a08ecdb9001236a41668d9f023a078a1b1c4651a350b362e68e6c823b00c40048da91b7201742308db30cea08b414281f502ee03a471b405d801236a46dc80f119d2358c01f823301aa0d8c6d6838707b2221c45582cd1b3e02dc02e805f1a2207940f1831704ca07ac08e81770062028c04d8427020236cc33a85e180a2107e23d87af0f8504766b183631b5a03c46748db9001236a41ec8887059a367c455803f01aa08cc05b805f1a22079418b81e309aa0e1c6b3804d0f8237c420083fb080a04746d78db50066397c2d78d9a87b30d8c6d6838701e233a40048da901aa00fc6a4438781e233a400a801b0032366c6b383818b6e0b9c0e9436381e233a40048da901aa36e41b1800307021efc02b438181e233a406a8233007e28ea166c5cd0fc103e616680f886c700246d48db9046603c467480d5007e0bb43e188230ce63a2a1a8c6470b161922176c0f1009a33a2121c5af07d103e62d681c4801303e46cd82ed01e233a40048d11002e090c06e80510f8237c40c783338b5e216a07cc0f905db10046d940f987f636bc07c80f119d200246888db908de03742198451120a0a6c3388a6c8553107c19140f981e233a40048d11002e03e41ec8d9e81f316dc0e8803b1b7217346d780091a22090c0788ce905521efc44381dd045a08e46b180f91b66114406e82db886603d448240f98d3603e415142a981e233a400b8052849711846b1400988020022121c0f119d2010c01f8d9f1d22358a0bdc4b91a4904364bf89830efe2612004cdb3001236b40868d9f1d22358c202817b1b6908666dd820f9cd2063e1fd8dae82f703c467480d701fe05ec331872914c505ee6dc8671121104366dc80f119d2010c2e6810d1ac6035c11c81dd1012202c3e88331041d04366dc85cd01e233a40218dad01d601941fd8daf003a014c41387bf045a221c06582ed031e360a004c3df1b6633146608009043204341c38d9e821b03c46748db3001208546cd801b03ea36e402185cd00a603c4674804300361f043df8d13110e070c0e081df0b5a0afc17f8dbb0e760d42004c009021a084c6c8817b1b3d084e0788ce9002a006c0e88d9a82f736e42e680f119d2010c6628cc100c6358c075829f045a092c12181dd06fe202c19884411ace0b6c3f7410d801236e40788ce9198a33042db8d9b00360e1c6cf80631ac603ac2f082a8801303c467480090426366c00d810d02f6367a086cdb901e233a402185cd00c6358c0758ec9053d018e2e6804301ae08e40288d5f03b900261c0836106c60cd46dc80f119d232fc6618015006a00cc0188daf1b36359c2d780091b3e010c2e680530f8220ac6f88d130286397c0e283331b6a0afc39f8350801316bc0788ce9197e330c74881e303ca13546b1822d05fe360c01f80d7021a014c3e087bf1be2344c3d6800907d20fac0e2806300c215940c2842f096a0b14419447d81e233a406d8675086611ea1ecc0f119d23a440f18d63045a00fc02f80cf009e28ec3df42e38ec236ea109c21305c607320bdc0f119d23a446b1803f1b220f6407f8d8d02f60aa4116809b0142198c34d805d084e36cc06b847d1b3b15d40dc4d91998a33041c34d8d81fe367210ec38705c60872078c40701e129d634385d6906b037c219883d0d0e22d23a2c43312f1190e00f81f90385138601282cb03890bb6024864283e317040e940f181e236a46628cc11b6a38346cd802d081236dc1fe84031b5e36cc3438d8d1b3e079441a81e3056a0f1c6c781d10b8236ec39084b71b221d1453a8a7f09c21a7c17681f09b230ff46d78db51c1a366c0168cc5106a33046c68d9f03ca078c6c781d10b8236ec25b84091b6e1c84173834909c227a241acd8d1b3e03c46d484091b6e100c6d986871c1a366c0168835019a36d40e681d303ea17046dd872103c608b46abc2851aae17726c6c40307fa10246db8d911b1938ae6898e219122175a706c0f11b5206ec41a80fb1a22089c0fc896e801301144558055001202ca6ffc0270b5e397c1658de790b2200c0e24835906a34446dec02900b5087610e81cc9b230ff420484031b5e36dc6c88db29a4b16bc0e18de307d520d6037883501e236a406f84031b65218e2db81e503c6074c6c781d0906b0ff42018daf1b661144692430983f2)))) (q (q (ReplayFast.packedGroup 6 0x5ac6d4822f050105ae6b380f119d2006410c8dad0012367c0fa8d63007e035c02687c11a2607046cd810f072e3314660828b041a23f41eb8235046e0dfc155807c821f359c0788ce9043236b40048d9f0032358c01f82530b0a0f646d980d7009a1f043df83311a26221c44b8e8703ba077c6d4822d046a08dc18080b5054a07d403e81c11b3502d600086630d2621ec6db407d81e233a46b380191ac600fc06b804d0f7e22ac3e087a7197e330c0fa82151a22017c040807d0f5a10ac21a816b021e387c28985650169070616581c08b0f0ffc6da872b0bb1094e12983db87b236ca1c3c0010d2a1a446d483871b6d094e6b380f119d208646d680091b3e00646b1803f0002035c02687c30662208c44b82530cc60f6c6d486931b6e11262e485d687b7198c0048d9f1ac608bc745425381e233a46b380191ac600fc06b804d0f820f6c6db8df104a50f6e0788ce91ace00640048d9f1ac600fc06b804d0f7e221c1c388431b5208b4153421981e233a46b380190012367c10c8db70b9211246da84570f820cc46f88897032636bc2c383db1b65161e0788ce91ace08646db83871b5200246cf84571ac600fc3df8887108608b4000869507be041c153444981e233a46b1844901ae0ffc6d94449843236dc0048d9f0b9203c467480191ac600fc0288331112e0f646d9888b1b5e0f6e43c82138b36168c2cf8d9b042636ea1ecc45f00010e1e0048d9f01e233a400c8d63007e0bb606a8d45109908660788ce90032358c01f80530f7e221c3e08df10012367c0788ce90032358c01f82191b523a1c2c2825387f610146d78e5f1b69086600086930f8237c41ec80f119d2006410c859b0b6a083a10cc5e70e760862107ce5f1b5d00260788ce91ac600fc0048da901aa11242c38db705da36b41c387611b76094c6b383811b3616dc2f3873f009e36d43e08df1041d0e062d682d30b25094e2c38db705da36b412c82531b35096601b838084a7161c6db82ed1b5a0e1c0788ce91ac600246d480d5007e356c22485871b6e0bb46d687611b7616b41c380091b52070c3218d1100620bb46d68449001236a40008cc5198225fc138827b12e225dc12c825302ee0f6c3ee837e85db161c6db80f119d2358c0048da901aa00fc3d88d9b00360bb43e08df11a260fec3238daf057e0b2c2d78d670c861a6c4468d10901310346d747ef8b5e33723d8c5871b6e03c467480091b52358c06a8cc5198223342008863006604223b0c5b30e76179a34dc0f119d20074339c4b107d5191e0788ce90036035401f804d0f82344c0e285af031d17d62b7834285c70b8c2708d9a8bb71a142ee42e38b36170c2e082e31b5d164e6ad81c48b0f00246d484490d0a25fa269c55d094e134a26bc0f100ae33a223ec5a30c8511a62e1803b07e9119639483448893000432b81e286c7208c142405d8b46017218fc5f503e5094600086930b2619842b7814d87920d0a004cd15000300246db8db9029a366c2d185c51c5e000468880f119d2225c198811901e233a40008d11112e0cc410e8d631b7200246db814d1b36168c032847c8497168c2e2866f1c56190a10ec017007e21aa0a6c14d1b6a092c19888971b7200246db85c51b11053612580091b6e36e40a6824b0662225c6dc80091b6e171410e414d8cda05346d9424b800234440788ce90496046608c8056849703c467480011a22005c02880dd019e092c6d9421d8bae176c420859b0b3e1cac6d78dbb1b5a084e01d8d1e829b05341fb8dae829b1f046f880f119d200046888017001236dc2d08e5f1cd2359c6dd8093806e0bc40f84065802e171406e866d00bb3844028400181e233a404980410086360c6cf84d501e233a404980431b3e00fc6b180411b0600246db805d1b36168c0008db90b8a33146608dad00ca36a433781e503c6175c1e3831f04a2224444b837f1a260cc468b8d3b00ae07d46b380cd006239ba032c0f119d2024c01f8d6300ca010c6cf80411b0600246db805d1b36168c6dc85c501d6091c0f3814d08c200d40188db31b5e359c33688410f621382049c0091b6e01746cd85a3000236e42e280f119d2024c0294129884e0fa2049c331112e38ba02ec00101e233a40498d63007e014c0498d631b7200246db85c50f7e0cc402e889f112e36a433785870bad024e074803300ca004c08580931ace00040788ce9198a33042308465042636a410a8e271c6e05a42ab844d06c638ec08d82bf1b06010402981291bf61f12109cdb9001236dc2308db30cda03c4674826b01c21a7c4844093806600046dc80091b6e17140788ce90426358c03280130226360c020821d00a20cc444b844901da36cc33688410bae36bc2cf80931b7511260788ce90066084c6b180650026044c6c180410002087402887c30f5e045c0048db71b723314660846106c636cc0bf866d08f6109c70c421d80660334323847c842700cc000821d042636a210ec0f119d200fc6dc80091b6e1714337823301aa01443e183311046225c14288410bae07d46d7859f1c760bc46dd421381e233a401f800100a601760788ce9007e00cc0048db71b721efc1988887112e01746cf80038472210a000c0f119d233146608001002a000c00d801d0032366c6d78d670b860fdc6d9821d0c8e11246b18469042a084a234cdb901e233a46d48233016e) (q (ReplayFast.packedGroup 6 0x179a03fc0f119d2358c01f80b51b5e007402a80510f7e221c3e08d131be201f408f80091b3e000465f8cc31b5a01fc09c814b05fe0cbc19582bb03be07640a182ab056a16142e4822d045e08d411b83eb1b6e36a425884050d260a9c09e8db5010600dc2598d111b36017c0e282c70229052e0a58dfd00f9020e0188083027d052e03f8dad01e233a46b1803f016a36bc00e805500a21efc44387c11be200246cf8001031e360a09cc07f1b5a03c46748d63007e02d46d7801d00aa01443df88870f8237c403e80091b3e000409c82ff065e0f1c0ef87e70b0a17246d483eb07d236dc25886931d0a052c153413982fa360c0c8813882fb03c46748d63007e02d46d7801d00aa01443df88870f8237c40048d9f060a1b043f388d507d205f46d4418f860a119c36081d90fce36dc1f4822d1b521a4c153817d81fe052e0838d11086636ca09cce2500f904563b587630f5901fe1e88dad022a03c46748d63007e02d46d7801d00aa01443e087a700fa05a40bb8d1100be01fc21983da822b03c46748d63007e02d46d7801d00aa01443e08d131be201f408a80371b3616bc09bc3eb1ad2071208ac0f119d2358c01f80b51b5e007402a80510f8a38143e08d131be201f40048d9f022a0afc09b8d8302261de43f784b11b360fac17885ab1b7504de182833e822b03c46748d63007e02d46d7801d00aa01443df88870f8237c403e80091b3e04ec37284b11b061b041f5405580fa358c00080f119d2331466080cf01aa035c6888da91b6600c40bb817d0d2a04546da818f0afe15f402a83dd07ae0f7c09b8df3068636b43a1872913e627e43bf89fa80ab358c0788ce9019e344403e80d51b5205f40bb8031019a331466081af030601546d687dd02721b940c882e48273358c0788ce9019a01f40678d1102ee06bc06b8db3031e15f400080d51b521a5405a8daf003a00fc0bc824d00a60a9470587c103ea08546db8d131b2901566b180f119d2063c2ba81151b6a01f40678d1102ee00c405a8daf003a00246cf803f0e52014c3df87c500aa21c427c84b102723a14085814b1b05063e08a8db501e233a46b180d51b52033c688807d02fa05dc01880cd016a36bc00e803f198a330402987c11be239a46dd81b9026f0f741eb82e106fd04566b180f119d2033c688807d01aa36a40be81770062035c6d980cd016a36bc00e8cc5198216040d881b907860f741bf811505c204e409b8dbb09620afc16f85ab07d6379c6cd416b8b46006c2e4803f0f821efc68988871a2e07143f1884303be0ab41c58235046e20c44078206816b02d4129412f8f5e1a0c23d40b59ac603c467480b51b6e10346d980d7025d02d605a8d1100fa00246cf80f119d2358c0b5812f019a035406b8da91b6605dc22280a103ea08546cd801b1b32345a097c12f09ad05ae05a8d1100fa00e42cd85a30b3e366c6dd82f109b207541fa8099027504be0048d9f01e233a46b1803f0f7e0cc4443889707f636dc2e4816b03be084c0978dac82d70cc444b80091b3e172474140b584a600246cf80f119d20fec6db85c91ac608743df8887007e077c1988897025e02d46d6412f8012367c2e4807d00720c143958d830bb2044c2d1859f1b3636ec1788da2816b00246cf80f119d2358c1fd8db70b920874198889704263a0a03ec0091b3e03c46748d63007e359c00c80b5019a01343e08df100fa16142e48db7080a36d40c7810f8032397a03ecd6301e233a401f80091b3e359c00c82191b5a02d4066804d0f7e221c3e08df11d0e07740ef8da9046a08dc180810f1b6e04bc6d781071b6610146da8dff1cbe0f9c6cd859b086601f41068d10825f0b8c087c0091b3e08646d680f119d2358c01f8d67003202d4066804d0f7e221c0ef830103ba08dc11a8e871b521f1470287c11a2634ec6cd810f1b5e00ec2e181071b6604bc1678345057e01f40ea412f9ac6359c10c8dad0012367c0788ce9016a00fc00c80cd009a1efc44381df1d0e36a40838db30662225c19d8860821f00246cf80f119d2359c00c8d63007e02d4066804d0f7e221c7438da9021e041c6d9410f81e233a46b380190012367c6b1803f016a033402687c11be21efc4438e871b5220f407f8d10816b359c0788ce9043236b40048d9f0032358c01f816b025e36cc06b804d0f7e0cc44438897021e3a1c0ee8da9045a02d4151410f9ac603c4674803f0012367c6b38019025e36cc06b804d0f8237c42c285c91b6e10146da820f021e0b8e1fd8db6821f03c46748d67003208646d68d63007e04bc6d980d7009a1f1470287c11a2605ac08783d11a76366c01d8e3b057e0d14167c72b04a70fe46da412f82d6359c0788ce9043236b400c8d63007e094c0678d11025e014a129cd67070e05ac08783d101e233a410c8dad0012367c00c8d63007e01343e283311c0a225c1298d9b050236bc1718345057e0b3c6dd85c1039d0b8e38582e31b6e16dc2f342e38b9216842c342818b8600ec0e842538f82344c0788ce90032094a097c7c11a2603c46748019025e366c129c2cb1a7607146db85af101104be3e08e1501e233a400c803304a636bc2e184451c7602841fa82bf02d212c409742538f82344c6f880f119d20064106859b05c5083601981d082d70f6c0fa810f07a2359c0788ce90012367c00c8d63007e035c02687c31046) (ReplayFast.packedGroup 6 0x7f41b3836f066a0f841e98a4083f710e455540f786f203dc1168695002a0d9c1148221082a1d9c39f81fb0b52070c3ff889d0cd22d040178c728cd31cfc2d481fb06f20dbc2f586690c1a1e9c01789dd0d7d1e9e1bc836f0fb91d9e1b38379045208b420a836f04ca14bc28e83e308aa1d9c3d386690f621f7658880df13ba2cc23d8c51d0a5e0f8c22a80cd02c2058c016864716a6037c21c8007153612440d847a7968200b45fa47678b4e00540fd81c30ffe22743b3876116e51d9e2d383e30bd619a430684610d7d105600a84150cd21d9c588802f005a2d7c3238b530b4e0a140e187779a2620823b3c66903fa0a14410889b1a2617c4274873f8e7e00ec0178b1e8e7f2cb40168be4882b14bc28e8b73168207f43bb422186f20dbc07b8265045a1a5400a84150c8e08842d481c30ffe208c39f867f05091cfe1bc836f0e7d10561bc836f01ee1a541b382290a5e059428e81671c3a115420a873f81c2036c4ee8b62882b00dc0b381651c3a08b400a873f082a1d9a3b5cbcd1892187e18c8e48882b19a40b381651c3a01443e087c31be2208c14281fd16be2d3c2d3810f07d22d9c35f861f082a2daa39fc16702ca387400280570f821f0c6f887a710461cfc5b988a118e51cfe334828503fa2d7c5a785a7021e0fa45b383ff0d7d1b7e2308c8a844300543238b5317ea036c3348285104220943d38331009a0014040843708c2001a07bc69506ce0de411486df0c8e1dac33487b10e7e03dc58f80db03c608845ef47639b8a014207bc5a90e7e1ec41b3837904521a5436f876b0cd217ac323816702c613a43ff889d104618343ee84370ec62cc407b8b148ec71cfc1b3837904521a5436f876b0bd6191c33485a909d21ffc44e860d086e208c3ee80db050a08c40f1816702c62dfc60380f781ee032a39fc36706f208a434a86df0ed6191c1b3837904521cfc3b147b186ce0de411486950dbe1dac32387b116a616a401786690bd600540b0816303861ffc44e88230c1a1afc34d8b4d04660a1414180cd149d1a6e0b381630d351ec628e852f0d2a00bc22a836706f208a436f876b0cd217ac323816702c61ec42d484e90ffe227441185f10c1a1afc3ee869b170d1f7611980d105091ec6017876117c91dae323852f0a3a2dcc5fa876b16821dde01784550ec231ca3b5cb73002a036c47d84e90ffe20043e6833116e6036c3b580f702fe2e6a3b5cb73191610dc040800500991b7e1b38379045214bc0b2851d02ce387422a86df0ecf31cc5b984390e8707f44c746df8a3a14bc0b381651c3a115434a802d06ce0de411485eb0cd21d0c58886df0ec7078c5aa474383fa1d0c3b0c43914851d0e0fe873f03c6300a39fc2311479088611885cd00860a1411081dc8e53371405a46df8462173402188a48c8f1b7c3238b6e8dbf07e40fe8bf28d831b04119822f182d1b0629785250a3a14ac5bf823117391afe35f843708622d7a35fcb630872318a34dc0f301951a560b281670025191e0fd8b528c3f059c0b285c5002600540168b110bae225c198861d82fe11845a646118aa20e8436f45b585d2073a2d5c07b02e5164e308861d0b31161e1d38559098e37cc36485128afb1d642f9853088cf0bc423345138c36183c2cc450f8d9e1b742cc420b8a7613e2102c20b06b6081227cc38f00e605ca26cc68d1d61135e2a986d3098f0e9c16a42e38ab20b8a215c38504da10aa233c5c103a9099e28784290981098e133836d04c510d60618657052a0992215c1e9040d0f7e32a83de881b15ac1efc3cd1c1d0f762a58df287b70e6c6f943d98b7a07421ebc38f046a1afc3ec88bd05c90e1e18c8e2486ab0cbc11f43458ade34aa19fc5bd039d0cbe3fc881c865707a4138820685cb181c2a0875e85c70e9c6f942e18daa0b5216fc6b30eed0b3e30f86130b310a862a583a50ad60f246f983430c2e3482045c3a505410216045808500250b1e2908452854b20b43fa42a18a96094a12cc7d910cd094e3118df284a3143421e424d898e14c211bc2ad106108d61c5853d00f608660938174842721b4462420f806e07320c9ca2d00f628120c8c077015a09bc0c68d370f6a1fda0c7c5af0c8505fe01f8bca82fb13843fe80568297009c07c8de31cd104e6018813f02c205fc2984119863e0dfa08ac5a300361f043df8d13110e345c0e28843071607a400440f18036036c6ad847c816b046402940098b92010c42180b503bd0006004846b000102d615683b3047e206c3b340838b92168c53a407f8ad60d0a03ec01d1ac239a202ac019088235640c9400980fe03c46748d63007e02d46d7801d00aa014419888970f7e221c0048d9f01063a1c0ef8da905fe04546db85a10bb21c2c03e83df06a501f603f80f119d2358c01f80b51b5e007402a80510f82344c03e82bf05ce365a08ac0091b3e03c46748d63007e02d46d7801d00aa01443df88870106077c17f807f0f82344c6f8807d04b204546cd83550b5e0afc0e2408380fe03c46748d63007e02d46d7801d00aa01443e08d131be201f40048d9f0b0a17246db82591b36071415f808306aa04560788ce9003a1cfc39d8db51cd236ea041c58501e233a405a8daf003a358c01f805500a21f04689807f00fa00246cf85c91b6e09646cd81c303ea1efc443800105fe0764116822f1b521a4c15082510696))) (q (q (ReplayFast.packedGroup 6 0x198c2eb85c70b921c743938b4916422d141908b28851316ec0b281670c660fbc0094221807a05940b3822105122c445968e1d163e11f41258d13168222443928668851300f4392828916be176c00b8728851300f4002837902ca0d9c0b38e1d04460bc45a9801b0512225c19884148513177468c868705122dca178c2f102ce059470e85bb016a0cc444b85dd1a321a1c5fa80070886136205ac0170169105630e830c85e311f412588011a260cc444885dd0d0e0bc218ecb7917f203c4125803f199611ac5d1430d80ae02d40708b62844300f4392822085e30bc45b18c8b043a1052178c45f08c22dcc10e8b9a844316840b281610442176437b8891112e37c46898331061a2c4458c8021031e0fac7348b1f09622d1401b82f1027d08862e2831d0f822244110830d0cd3177434381fe863b05940b38df11a26375434285dd112e0cc41868b111632063c58f803700250c3600e8057016a038430e8b6284432d045b9801d016907fe22f8b30807b00145ac81ff186a00f41108c23061a2c9400b80b50f820cc46f88d13112e1cac18e8c290b4239a469c87431882171462285b90d521eac61e431d82ca059c3348012861b00f41108c230d2a00bc016802b18522f846ff8bae844300f40ff8c3502ca058c3a2814f05fe0c6418e8bfb188a1a542688717061a1d0c0218891164a37c411047458d2a00f40ff8c350e8a2fec2e484d116b23a0c00a8891112e37c41988221016a2c923a2cbc91d5a13ac62247438b8e1c5c2ec4221805e00ac6148dd5175d03e60b2816302a100f634a8c3116b214bc28e803d005e1ec46148c2d089e1d1201ec1ff186a1a5426880f9002a30c45ac8b2504421d843a1803d18451d863b3805089a316842d18c2900762f8201ec7c11a2637c400a87a7188a1ce426887dd185200f401b8baf0eea310435482e90dcd00f600a816117c21d8401e47dd802a00ec01c8be1175e071415f82d31c463102268cd131be2005425883eb185200ec5f084d103891e9e19888970b8e1c442ec41c7838e088a3a1c331112e1f046898df10cd230a42d0883d185a364c2e2845f187919a601d803917c234ec5d7422182ca058c021804117f62f241fc83ff02ae0c9c6148c2d063231142198c230b8e35aa07cc695002a30c45ac800502c6166c2dd85bd0b7230a45f08c410cd22c9401e874309620fac42c87c9100603e4611876700a2010c02082208ecf05840b180cd01ba1e9c616474397c205843a188010ec335940e247439bc20ccc1ff8c2c8d2301d4503466998822f8461483670a3a0dd4295802b175e138c17d84bd05a62952268c4d1099e2ebc1698c4089d3033423d41ff82ca059c0ff801288ab1b4c16a441789ba12e453541ff880a30c41fd8c29002a2d640ff8b25080230b42198417175e0e1c1f34417802a00dc5f08333070f21643e480b484432f241c38bfa83ff105c1fd8c29080a30c40158baf097214ac28e84dd16b230b46a0843314d5001634a800518722d640ff8c29005e2c9401d8be1002a088427441ff800a2d6461c86950a5e14741f185a70872115433481ff17c200b4592801507d221643e48161129a01cc02788d9008600fc5fd8d87170519a628e852f07c611540028b5918720d9c1bc82290ec1191e06f8433122903de2308b96800b001434a8669167a00b45f980f718de2dbc00a864700562ef40c78d25100212e46f08c9b06661ec46434669800a1a5407b8c6f16de00543348bf3006e1a44654874308d632dc33785c510ae16a23a1c0050d2a03dc637801516de19a45f980370d2232a45cb821d0f820cc46f88897107a321c733845f196d1a4605a87c11be210145de8c6f19360f9c2198401190d19a6110818e81ef03dc5b7404d808201322d4c461190d03de0178b3d01b600ec5f980570f82344c23e83fb1951001634a836706f208a407b80050b521474017852f08aa1a4401781fd08be1d9a040c05f01a202022d4c69501ee00141b3837904521a442d486690a5e14743e683e3087211543a147cd87ee2cb23a1c69501ee00141b3837904521d0c3484669966a07f41b38379045214bc292851d08a62cc421b85830aee2a622d4c36706f208a434a80f7000a1a4400a87cd0cd22cc42d483f9165916a621b80df0d0216a23e6c6910a5e147401784550f9a1ec60b081630f611f3601781fd0ecd1ec608287a78b0206c2348c0150a5e1474588802f005a11545af864716a61a445b584170ecf1afc4c746919a2e20046f088b70513117c5b1400581ee001434a801502ca059c22f8b630d0203841448e1d16be1afc2d4c5a7116a0fa2144c00516c60384340804b01ee1a5400a816102c6191c5a985a90d221ffc411828907a211ac08481ae8d23191c0e18b52800b03dc22f80048cff10e41f44005800a03dc34a80150cfe10dc35f8c830076001c23e8801066211ac0bf8b8a8cff14bc28e845301b607f402580f706ce0de411489150c8711ac084422190020cc405a400581ee1a5411086690b52190c40083310ffe1f3406d81fd002a0134002803f010210dc20a466988be03da20ac46b171508860fe80f706ce0de4114852f0a3a088433f8a470d22114c0038437148508860fe80f706ce0de4114852f02ca14740b38e1d0b6e115411084150b6a04ac5218a490d7e18043488a46882b07f43b08c488443) (ReplayFast.packedGroup 6 0x4a017c37906ce07041118081001600f4002852f02ca149428e816716aa2d342368013005e113c5af877b10aa2daa1f3c69506330164186c8e5120a0a2603d88fa850b05940b3802f002508860fc8be4838302dc0054081801605940b38081024700b400940818102301c5b1800b007a0de41b3836f0446001c0fc80ef04be2e2c1178a3c81032d8c01e810917160344040410986f20dbc0b38163019611ac13040b7805a1a52040cc0716c6002c01e837902ca0d9c1b7816704be2e2c1178013005a088c00381f91221002e05b8221007a05940b382890026005420f8b6b1672320c1f7800b195a19d40408e1d00722fc45dd81f907f2325c18687c10f86344c41181c1050a315411681e706320c6c5ea84eb1969020601e8221016e107c641800b195a19d459c8c6b02ce0594009801516d6320c21983ef07cd002e01e80b70442107c59c83ef19062dac144852f0a3a002c2278c6b0866361408488d8801700142f68221083e2dac0b38165002602dc01e837906ce14742dd8e1d0b32088c5f881f9001618dc6908c830a4a14741ba852b196a12ec36483f9192e160c2bb8713153d002e01c8bbb16720fbc5b5801502c2109c1f9846b02122e4c48b88e7007e017c04081230015107e14480b7000a107c2f0c5b10bda1664345852f0a3a0dd429581e507f622ec37d844f09761b24317441f82ce05941448013002a02dc01e852f06f20dbc28e83fb089e107c26a81e3080a3ab41328d870c3e0fbc2f08c7f17a213ac64945e18bc2319c63d84eb17991786292836f08b217845b38c9f194a10cc33a8931125a1bbc2f2892e8bc30dbc29284590e522de46658bdd086619d402085e08e531ca421984eb16a11ca649884eb0dde2f6c49786750bca24b230fcb1d166a13ac5a4441f816e1494297846d02c60a241b3816106de14740f180c3080a160c1f081b4882f1f0409bcdf11a2604da1f3c41f06190a2605b83e716622c44144852f02ca147429581670c3e3874009844f165a00dc2198b19080a105c59a461f800a0a2430f868b0bda02dc2d8852f06f20d9c28e822307f6113c319461f87ce2c8405b8289007a0de41b78261168208c41fd8b31162214bc28e844f165a10cc52644678b620dd429585ed1176166439d873709750f9e01e80b707de0a2400285b10a5e14741f38b550086187c227846716be01443e087bf1be2221c1668b730bda1a2c317840516ce39a42cc8b750d9222ea324cc6317ca19d4324461d808618721f3c03d016e0fbc14480050b6214bc1b3851d0c3e113c1f385ed0d1618bc2cc88bb0d1b1b2416a43e7802e05940b3868d002600dc394804300a21f043df8df1110e0b346458c73178210cc1f38405193d1ca66038c17180619d4219841f00ad1a3600b868d180e300c5ef818f831e378c199468d802e010c02887c10f7e344c44382cd17ea063c639461f87f60a2605b8221007a0de40b2836702ce2dac59c8c83181e036c30f8cad051231ac70e822317e207e432188fa8513187c656804301b6005c21980510f821efc6f8888707d216143f082888c3f010c06d80170c3b3514166417f88c22e4a05bc03d0442100459c845f08c22dac5c9805f195a08cc01f80db002e02dc3e887c302fd134e30f8bd488cf005c00e8b5e870f12140d8431d84ca078a178c7fb03b90a262358b92849700dc2334221870e0a2401e822105e2092c18e816702ca387406d846109a60cc444b83ff193e399c63345db807e0ffc5c744d3802e0874028804101f22df21c3c45f05e1092e178803d0512088418e83ff04962fba18ec3ff16cd0bc601e8289044200140ac83ef05e22c2c5b38b630d0e176c5a985a3003618743e087c3066237c43d788970bae171c1fc8b5f08fe11ec1f585350852134a178c289007a0fbc178831d0d0a190c484431d807a0a241f7831d070e1a1c178897e870f059c0b28e1d1916318c3378766863b00f41448729007a08845f780070d0e0c745fa85c510ae1d8218ec03d000e08845f7828907de1a343e08df10ec50bc61448005007a0884178831d002e05940b3874518fe092c5f78e1d18ce0e1c41e424b81e2092c01f8c9f08d62e3a3a2c005007a088414482f1063a17443a286a28ecf005c3b38891112e37c4198883d009a03e45e847679cce2f9c64547458cc60fbc394801702ca059c2f6868d0f820cc46f888970bba1d9c2de8e1d0e8a16643d3883d10821dd42e38c8f0d52324a3d3c7110e3a31ec3548c768ecf001c3b1c83d0ec30fe45f2474582ca059c70e8013006e2edc41e8bb28d1b005c10e8051008203e4346472981e2092c01f804101f22f6c346c46b16f90c761f7866316ce176c5a985a3003618743e083311be2344c44b81c5063a0fe45af431d8cc6177438582bf16a6006c2d183670a3a0fac733884109621af45b985c716ea17b418e86699a4218e22edc16502ce16f470e801316be005401b8b4f0bb6187602680f916a1176e3e083311be2225c3ba8e6710822dd45b985c70bda2de426cc6a90b3110563b1884087df038406d8b6285e300143468663007a0a24110816502ce0ffc5b38c9f0b8a092c5f78e1d18ce210444b8331043a11845c74289807a0a245968221166a2c441ff883516610a26588803d000a0de40b2836702ce38741118b1f0b4611f41258d13168222442f686690512)) (q (ReplayFast.packedGroup 6 0x2220bcbe517c22f7c2d086870891105600a8694881f09045f24409884e34f41b143ef884e112c69e8c2887cf00140fa821f1a2e2f821b1c4470896318a199cd210a4a0dbc1a14319884e34f2186cc0f182e399c6014241806609020e7cc4509aa2f2420284eb1861005e2f686970b620d9c1ba8017042e00dc0e7863108ce143c17b4309880211b2178c0cd050900ee01d8016850b05840b3828485b714942978e9108d90a1610d809a848316f410f81d0843b111c70141878e6e179a07bc6970b6218ca027c3670a3a18d431985b905a9005e10b83d8800b005c6438285048231bc0028bf3004e013c02980f7177a00145f9824118de16bc0138161082d06160c281871065013e00b804f190d03de00b8c87080232a41ff8c9b048231bc02a804f807e03da002c24118de005c6438695002a00cc0168037000a2cf45de83ff0802326c6548dd5043a21643e48457009e304c01f81e3048e2e5a10ec695005a2cf40198b6f019e08745cb428588062cf2120c01707ee321a09fc2bf027d087600b85a883a722447174115804e090c6bc885881fb00d42228e02813b0de41b3816102ce02740508033044902ce3c58a58802f074c0598bf318de16bc013846f0a3a14bc2268115172e005c5b7836702c2059c10e80cd01fa2cf401f805103f21f040fa8df11a26028c1f581c5006212c415f8bbd02fa043c3ba8c57193632ec39e8df30c7103f61bc836702c2059c01480fd044a028a10ec46f0a3a14bc2268c6f022a2e5c0598bf3002e2dbc0788e0303ea00a459e80d7007e07e62d780271ab6070a08ac0b317e6005c5b7846f0a5e14740b38163022a30e407580f103ea074c0658c6f089a08b41278247004e16bc7018cb7182600a42e68b3d00860bc40e141d3802e2dbc0c7c0350d290456059801716de11bc1bc836704d6089407480f18a5e058428e81670142026c01a844c8167005c02f8b6e80cb00cc009405f80661a5200bc01701662cf406e805f172e11bc297851d00de114c0b28167000a387416d8c6e802f02cc59e801701ba017c587815917e6063c65485a303a6304c021806500a203c408a41d380be2e5c037816702c60014123827e831f2fcc0c783fb18dd063e0598b3d002e037402f8b97031e0ccc61c88591d221f24609814580860142059c05f172e01bc0fc8005049e091c65b8c13050a31bc0598409195104be120830c81671734336885680bf017c59e828518de10cc0698409195220f4097885280bf01bc005805f014e11bc29785251a2a11b202fc21d1abe017c069803f1826051465b830917ae005c237852f0a3a01bc229836f06ea08743e087bf1be202cc1178c3903a6077c39985cf1952000418c832907f6296c2198c6e83a7005c237852f0a3a01bc2298305061e315c0008319195220f463781d317e61a0c02e41d38a3a14ac01d85c308d20fe468f81d305ce137a18cc6930e6e0fec2f38c6f0b36216a184cc13002e00fc10e87c10f7e37c418c888703be0bfc18443198b0a172465483fb10b631ba184c16502c6053a0a2c2390b9a20da059c8ab110e076405981450e3501762e4805c8483290c0398a0a8443159c0c641f982ce058c67b8004824721cc1f441058b3a175a079c41518c502de05b8927126a1e2449b40b7816e24ac3d0893c816f1e3c3c389288103052437a8bdc80b30f544098848805f05840b181ae805705840b181b0801700bc005840f005500f602387ce80570d9c1bc800b016e00b41118059005e00f4079802b002a05843d8810501022d3c5d981f908fa23ec503880100ea378412140818a56147401584dd005a25bc04081f916ce12e44bd40f3805600b402581610a3a14ac39f8b5317521ec40828bef09ba12e45228a0d00e6241a05bc00b00b600bc082800a80b301641108b6b007a002c017846317260344082812280b308845b5802f001600f402c80b701e5048e1108b6b001600f41bc816506ce059c009802d04460c245f840f386f20dbc18e40b7801600bc079816102c6090202cccad06f20dbc607826104621a6c5c980d1020a23f2017c00b02ca059c091805916c600f401780b71b0a2e2c068800b050a14bc28e844f06f20d9c0b0822307cd07062d18e2a80b300f4297851d00160a14227805901be0de40b2836702ce004c016822302c20c6202cc02f016e001402c85e116d5016601e802f016e36140f1822d001605940b381230d0e2d3406c816502ce004c5a9828516be009c2d0802b169e01647568b790b8e21044288891112612f425c8d1310462dd45b381c5050e1cf415f83d106b101660158b4f16a60d9c1ba8b5d05e60b2c02c88fe816f0884297851d001600bc142844f007a0de40b2836702c2059c05b81c116c6322c641866f03c6004c116802d0446001c23e8a0714861ffc03a83628383002c0b28167024600f4005802f044202dc297851d050a113c1bc836706de088c34a802b03c608b413281c101be0fbc061864687df31ac5f28c730c921ddc23e41c187de2d7a05bc0b703820a14040816502ce004c00a802b07de037c0fc843317e220fc45a8d3c87df2dac5b98b4f0d0e171442884b9080e2d9a110c409001507065b181f9000d02061108b5e805f00bc084802f01de002a017c00b050a020401e802f01be0de41b381c10446002c297816502c214740b3844f0632) (ReplayFast.packedGroup 6 0x18dc35486c91692171c388884110a2224468981c5024e2542014c0290015025e0b08167043e026a041c101001501a63ba82d31bcd015601385af038500260b3816304b6032a003c695001600c40038baf00662f8401a8c29001201540348c231bfe10146184055800e002c00a8009000a10045fd8c2d00ae30f403180551705015e005837906de015c235825e80d33ab40e7405d80d23944400401b8a4a0dbc70740078016002400d8401080a001a02ac0e90211001e0218033006200d400a80050b6201540038ba9176e038402881f90f821efc0fa8df1110e090c16684270ef62f02003c0430066005400284410f821efc6f88887059a001c070805d021e0fa45f78c9f084e07e40fa877a80bb00cc00285850b5e07745fa822d00ad001e00382c918fd015e2d883670a3a17b43458661066618bc04b863080ab010c0028bb317ca318c07084410c3a0e043df8c7318ee221c2f685990d5231ec2e787e108d62e1a00dc00908020154004800b006600c401a80050a4a0dbc28e852b080a137400d80e118c62edc63f805d0972119c7568e0f1916324c3b78a7880370024005803300aa101401a80150036018404180570f821f146f88e0501e631241648be281e7002c01a803100660174295851d09ba03cc5f284b906ce14941b7851d07c2160c1e9857715ad03ce16583d308c9020e6338bef18a216bc0be40698b5e1382032c8d3024e2322030c00506f20dbc23381e304ca361c466401b801600cc0188ba9006a2ecc2d780150012001429781610a4a015c3e08df11a26090c0e1842703ea1dec00d80a080bb318c5db8007189a37fc63f40558012002c0198031006a00546018bab17be16bc2008c0701c2015c3e08df11cbe1014605401b81d211b2004c009001605940b3801b00ca2fc200dc00b00aa00246078c350086063c635801d00ba01443e08d131be205842d7801b07d607140188bbb024e250202ac009001630d40c78c6b02c61a54018803317762fc42d7805d02fa015462a804109a5017607080d502fe320a02ac0090016063c635869500662fc42d7803117760074002816100a207e40be87c103ea31546f88d1307d20fac3ba8e5f038a109c2588cb1192e0afc0938125014216e439e86e70b2e18cc24a86a308d601845c9401b831e31ac2d7801d000a05840b3801b00a207e43e081f51be204a4051401b819a038410e8c828013002c025800502c2059c0048055002a007400d8363081e028c1fb821f00d10156004800b00aa017434a803508be318a02ec00b0012015402e8695006a00c40198c63185231cc337816b01aa11845c3405d8016002402a816502ce017470e83f7000e322c6168c070b4603e202ecc29180603cc0218c29170e03540288c290d82050202ac0830012015422f8c0700860b4422f846b05da2e2a02ac0830b420f8c004800b00ba2fec61680430d2a00c45d7805507fe30c202ec0f30d82017401f8bcb02831efc1988887112e210c186405d96fe017407cc0430f8d03ce053810900ba033407685c50cde301c02180f2810700240058695006203e40a0818501aa020c5db846116f506161bc836f185a118418e40838282033434a8033000a058406a805d030a17143378891112e21446f88d13066212e420480530142020c0fa84611a2e001a0a0c46b08be30b406a8b8a81f3002c34a80310012047407c8baf176e399c22f8bc081f31a540058033023a002400280570f8237c468984090eea05042f6846b05a2117c0038c8f1a2e16e40fa86330cc603e2168c45f185905061bc836f02820c720c2c14100ba399c5c14141814e01747338e08810700fc2ed8b8a80bb14bc292851d0a561b7c5ce40098016105434a8035006200cc004808300ba1a1c0a0846b02d6168408e8e67108217745fa8bc10b8e1c2c0be8ccb18b60c6c0f3822d030a214c42c882310060a1c0e283d11aa1061673387750642331a0b5c16317ca2ecc2d18c730b8a175c44888971a260cc469d804d0ed505063438035010600cc018800502d62f945d98b870b4600fc02887c10662344c44b81c50bae0b4c2e385c518ee31ec0a08c7282d71a1c01a8083006600c40b5816310b237c43e4889100a2210401f80410b8e2df45d183271c9105ae3438d3d084e05ac3e0805682d7047468985a107d612c400288410bba171c38580f917522f140e282bf0d7a2f0c2dc8e2281f3177438588410b8e399c2d083eb000a1dd407c8bf517f22fdc0a0c5ed028103e668984b10b4200141b381610a3a345c0e2817d03ea0afc0938125014203e462d8c5f18c217b433440f982c2253c0308ba306422e7a030c16102c624fc1bc836f007e1eb405784351289017600584150d2a00d40418033006205640b08163161a2f8461484d1175e01745c1803f00a21f046f88d131a7a0fac0e280f9085210bc25a82d1058a049c0928bc9127e1eb4030818480bb03a4002816100b9020e0028161019a038406b8c29170601762358c3d0b8a19b442088911be2344c1f783e70141002600480cd01c2035c0848b828013015c0058695006600c401a841500de0cc444b841700ba010c004405d8662225c3e08df1000a2fec601830d17561a1c2f687751082306c2e385b909b2307a004c5a30f82344c0e28d1707160cc444b87bf110e0564041805d10862c3433681e902d6))))) (q (q (q (ReplayFast.packedGroup 6 0x1561d5826d03d20f541af804f860208ea01dc0e91cb900a60218842804f168474d8721159d008e01c8bea803f167443b40178b8e1c3c2ec400980122ce40028007003e1a3c5a085c50cc6005c013870b0e4a1c9c38e8711166a2ca45a28b490b7216d43548b1f04ae168c58c85d7004622446f88d13038a0afc37384b1099e0fac5964027804e2c840038005003e1a6434782da804f002459c801f0cc617744478887000a001c3478b4100aa002459c8005000e007c3478b410b8a05940b381630092011c58e8b1502ae0bfc0ed822d04fd007e0048b3900522d042e2816502ce007c598866d004e2d142cf85d71122344c0278b2d00762c7c07e801280ab002459c85c5000e059c0b181dd045a08e413f8b148077001c01d8004809f002459c866d0b8a167c2eb88930f5e22446f88017000a05840b3805710ae2c7c588804f0146025c21384e8804f002459c8b410b8a2cc4336801700aa2cb42d0885710822c444488df11a26020c58f80270ce601a2041c16102ce092c0198b190146009418c406980122ce42d0837d0a5e05940b085250a56009c1f581c5057e04e407b8b1880ab0fe402a401780122ce40038005042e005c0e08b1e80ab00142dc8b4100122ce4598866d02c2149428e8b350b061c942bb80cb15f2288c44888930836344c3d78017153a015431a8af70da601ec1fa803516210156213844b090201cc588401f80122ce40148b410b8a001c002801f042e005c58f8d130b46074a00fc02900aa007c0048b39168203cc447845c803f00140148b4100d2002459c80831be2007c31985970a4a0dbc3858e0f0e221c045a440f3913e00140048b391682020c6f8801f0c6a0d9c28e80f305a9013e00a8037009d03ce0028b4100d2002459c80831be2007c31985970bd218d468985c502c2102c596866b01e62c7c1258b19004a214469e80f702121b5453f410982c207545478a15006601ec58840f7824e253a079c0091672168433585c5004e0fac0e284b1057e1b9c3988303169101560028029168201a40048b39010637c400f86330bd218d43ad8de51a261714584837d0a5e05940ac81610a4a0dbc2958163166a03cc707866b0e4a1f342d086f71632092c58f802700aa222469e83eb038a0e2c158853d096212cc15f8139162207dc03d8193085a28942b383bd106503ce59a800916722d14390800916722d142cf8005003e171407b8b2d01e61a5407ec015007207141698b1881ef2d142cf8b3502ca058428e852b07c612dc37b8e6909b61b1c58c8015027d03ce5968b1f0e7e38ec23482bf09621b1a00fc443003d020e0048b391122020c59a80cb8e4a1172041c89100122ce42e2866b1082102c596406980122ce42e280050b3616ec2de85b9165a2c7c5a2805711220186335884080af009c0348b1902c204da027c775163100a60048b3900522d242e380050bda001c292836f06861c44330822d0492093c5908b15008e0774443888f00122ce42ee868303fd00a600285ed00122ce41b3851d005216ec1fc83f7166a2cc439286830bba22446908d13002e18c2014c00916722cb422f8b31000a17b400380290b923454590402980122ce434185a1000e001442b85d716222244449821b1be21ebc02784271a7a11ec00a82f0803f2cb421384471a7a0084588401780122ce4003800503ea086c10b8b11163e007c68b4009800e14bc29280091d223454184400988020024003816702c610141fd8b3504fe030c5968005000e1a5c2d885e7002e0a14120801500622c7c58c85af1bfe01a4594873b1689005e5968b31000e001429781610a3a2c442278433025e07d410b80f3163d00265908b15008e001c002852f0a4a11b42f68029045a197c00b8b1f000e00141fd8b2d00ae0024403405782ca058c0ee81d90b9e0bfc5a481570e0e1cdc58e8305165100a600285ed000e1a5c2d8852506de198420283fb166a2cb445d8017163e002440380291652061c1a14029829635cc5a2872f169100260138df11a26090c02a842703ea03da003c00502ca059c004808301fa001c009852f0a4a015c23640078196001c0148b3501062cc407e800b000a0fec5968b2500122c5406c8695048200c458f8b191bfe018459440fd819600a40418695001600d420d40838196001c0148b35001600140b084470d2a0fdc00a803100662cb40418b19163e028425c81f51a49002607c810901fa03e4004810e81fb03e4065800700522cd4005800502c2111c10e80fd014200540188033165a07d458c817b163d043e01480071682032c59a8b250016058459886750d2a005401a803100662cb458c8b1f097216bc69283eb03ea214c05087af084e15dc23c40f981d2002a014c0290d2903ce2d781148197101c003800502c2002c59283ff080a0fe45988b39165a1a1c2d08695002a00c40198b19163e01a45a285b9019603cc4488e670bae2d042e385ed0b321aa45a440f39be2344c69e8055084e07d405040cb800a001c1fc8b2d080a2ce42d08695002a002c0188b1900662c7c0348b450b722c941ff8b310d0e0594042808d01962d042e28e6710a222442588d131a76071459482bf0e7a1b9c2cb86a3009d032e003800b0d2a02340b28085000a0fe459684051672168400a8031163200cc58f8069168a16e459283ff16621a1c0b085ed0b32) (q (ReplayFast.packedGroup 6 0x348a327c35d0a4e0d841a1417d80f6180c0be464b8b7218ca31ec5510d9a0b521dbc48910e90c3e31e856702ba0ab41db874d04e2187c0f488c30fe620643b8830f047917d61e285f48c931704371405d803a017215dc5c10dd1046600882bb023113861d384e08487090c29846298c52191e368822a86130d8416a42c3855a0a961da82a484330e3429f821882eb056c18482c302e914261db850884ff0eec13f4639873616be1df85ae85af0ab416b462d87361152187c30f0315187e0f4838b0ec918761d2868c84b70cdc12d45e98b7a18ba16bc38d05ae0c4211bc3b3046d179e31181f10455078628a81e08b970dd42e540fd84ee03f21aac27706a914262b185088bc317e435a875e8bb7374c18840cb874a032a2dac6b9111116be1a583e088ab154422a42d7824e0b5a2adc6210331149e2c683638aaa0d8a090c41d0492156a088c121022113461cd82d486c7189c368819886bb155426482d50c2a189c6a9435587720d52195c5550c42107426842cb8da60662161c2cb05862fb4100430987160d720bec32b061205f212ac3c906c501ae12a806a86bb1f943f5883110260d7416082008887154c2938d3486230e3429f812702e107761da81dc854b05242b28311054a062a16ec29305b90b5e41482d685e715141c98443021d07c61148225006607c2018c03300620bca2d5ce990385162636385890d89080e1c282028b53196c2cc459f870a081a2cbc3a105da04aa26fc77909bd161617b803705e908360bb820c8aef159c1de818a84430ef4110426983ca09a22b8cb470eba2cfa2adc48308d9098e0f282628aaf165c382455387da384a26fc2f309be0742297c5bd0c61142637a877089df1b5c365859889db1d6474944418cba1662217c54f07da136a18fc39505b90a163ab8284863b0e84170421b84360c7456f406b80d60c7a067c42f0882033c06b8cfa89c3156427082e288cf1554264861508cd13a620e865308d9084e10984ec841b137c10682f289c302942f6846689bf0bcc2e082f681e715bc329841d090e03ca25cc41d090e11b432784b889bb137413f4355815a0d5413f44dd8ff20d7a176c2f50b7a0bb226cc2a307c1134e184820689a320bc22683f7806a38da175c3f705d5102e36b86cb03a508fe1dc8dc1102e063411f855b081511a62348344899f1bcc25384f5029213ba263c3090401013e3f987f70eca206c02744438fb2110a25fc3c507c112f61e283028973121c2cc85930b7e113225ac5290a361372259c7e50776370413f43f78966103c1fb44b3881e2c0223ec6f308f3129c09bc565026d11a632c850e85d72b741758ada88cf348409442eb8f0a2b8216ec3c107c108763a9839d043a089428e82e9025508463a9839d0ab205fc17182eb05ba08440c0446587820a2c1f044638daa05fc0d8445d8ade383c1a1865903f5115e1ce86dd0c5208aa0b7c07502dd11261c98082888f0e4c6e344458bca1d2216dc2cf05b61662221c8bd0ebd110666d8ceb01ba352a217ccdb19a2034c670442d8ade028c707440b8c76383a1f7c6fd025107fe2a981fe813302642ab882e87030ad41c08d8f0eae102a10dc21b07dd10a621588130fed0d5631e8354883f07ac1d08623051e04ac1748224882f0e841ee44158c460492207c7890f1a2be2205cd8f0eb21662204c6fd1c820b52200c6d502fd0fee31182e287ef1e7c57e43ef95fe1e7c57d43e78dda139a1f1c431097d0f7631084c885a70a3c0f583cd0caa0b4a163c515058d0e061ce81c90dae0bd20c4c15d1b82205c0c4883084ff159c13f43638dfa17d2199c7bb0fed0c861dc818c863b0c7456d42b782ca0adc6e4431d8f222b72186c65f014907e605683b903f10c2e215830990261faa182c3c9060715bc3298e0e860337b430642f1902e1f9211dc3c90bca0b9471f86fd047619342cc42398a9e08e2176c2f505ee00dc0e842e585721b2c68e42db88460c8a16cc2b7002508ee36b8740831308ec185818885a7079413042d18a3a14bc078845285931794351428585720dfa13fc0ad0319099e0a4818884bf1654382421d873a087212dcdc307a9095e01a83f4849700440a942438d5e1662111c1eb073a001c6e6822284730fb4226421d844a0b641bf421b8f2a1e6457c41ff826a06020fdc6ff0b31075630381d483f315940c641f78066372a0eec1490aca062a0edc54509f1076635b888883ab01dc10341d38c9e16620e7c6510b3106461dc8190820b1724082414b8a12099a029c04300a504be20e814a809b1574097401f8b8a007a00bc59f002d006600c804c82bf03440fd40038086000a012c0251cbd04460af811083870e3c0be416b8ad205aa0e0c569027104961d08124821f0e4c08741098a9204220c9c0250ee9063e1c882e4830f17ac32241578ae2055a011c5bf004506161cd83dc82ff1564263417d8a8616aa0bdc5430c9616aa0a6c56b029905ae20e848508d905661c2827907a9020e2a1808282af0f2c0648178829721bc22741418caa029209fcb6916ce14c209cc549090a160a09bcd29031504be2798dce825315cc1e78342824b1b5411541158ca60292087c54502e5042620e848508a503f623a80e281ef12442c140f39c5211b2065c62d0991028e32c8598812f15d40db408380ea05ca034c3cd0caa377a02bc3cf10bd) (ReplayFast.packedGroup 6 0x1b61bd8371008b27740f1403b86f60dc413084b10eaa00ec39c876f150e0ffc2018747006e2c8a01dc75504b9007e3ac87570ea6182421c801f191216f4167862e803f10e40fa8c65096232142d087590a5a0df4291851b0bf21f346488743007632342f586650b8a007c448888f113637c4305867f16ca085434f87a90d4e1ae464a8a570392350a01dc4b1190a1f346488743087231942d087590eaa00ec331867b0cc230bc10a824916ca30243e2867e807710e43ab87590b32072c0e484b1190a00ec3e68c910e8607d463285a10bba224444788971be20cc433f819316ca2ee410a8c2f008a17242e38c09192a078c39a822d17a6355c02080cd09ca2cca022cc9118ca37c40c98bb9190a168462787430a361d4c294804507a6320426d84b707ca29dc52a85fb0b6901166278c8519221d0c63285a10ea63254353804503ca302426583070f5237742fd8a5c808b0dc41bb806d065900ee2588c850f9a32443a18c650b4200ec60481e509aa0c6c5e98c950b8e1eb46468d151b0a30bc5c6867b008a174c44b833109d632042038b33003a2f2a3d6c5c70d4e16842f58dbf003d00ee2588c850f9a32443a1843918ca18243d684b1190a16843b588911be219fc5b28215185e19ec117803b17191eb62588c850e8616845dc87c503250ba62e085988217042c17444398c121eb45b286d3191210e464887cd8b821efa21cc43918c91b4e3ac87530da51eb601981d10b8232441208c890ea61d744c145fd8bfa290c2fd87a88bfb17f43d443d3985e1d5c1b487530eaa044c38085af07a51d0e38787230e42325462782bb19010c06180867e8e731c2c608871d0e4e30741668c008bd31d643a985e888731d4c21c875d14e119fe010867e87a70f4c38b850114c91ba61228b708dc3170437042e985d212d4374471794f61c5a38cca7314de1df453847038eae1d5418d87028e2f29a453087118f02299a386c7110e1a32ca370c7570ea6024c25a86e08dcb2efc0498cbc8c1314b428d844f048211322dbc70b0e321c3c62582cd18f112c62db87be82271d5c3aa8708808301040b640c588c22e8200cc6790bae224444b8df106620fac6158bb5179e038400c406d8226004c1bd852d1c661b94062806c87d7007445b411d98b2047465e4327989631b46158c7901c20476391811d0bb9076644d81d90c11087e3ac87530a5e18bc10f84271626008469e41778eae1d541938708806f05dc606810b183a0aec61080171122225c6f8833107d612c401b42bb8eae1d5439c870082ef1d64296837d0a46146c0bb8c211a8616f42e08c15183a19ec74d87211a6105de2d0801d0eae1d4c2e387170e861bdc4488bad1be20b9c1f58e6909620aec60e4037803a064c5d6803705ce04ec09e8113178e01040bb805101b62d5a166c7570ea60b32324c7211a71176663c872118d10fae2d08ea682171d5c3a982e90e7a1922038c5c90086077c17f80290eaa30ac00e85a107d6310c03885d9002e1c2c3838c4680e3168400e8891112e37c41988d3d1d4e064c028842709622ec401b82e7027a042c3d680a900e22e1401d8b5a87d716843ab875305d21704374864909621c2c1f587c59bb61daa2eac5d71b8a0512166c2e90c9100f6021845f08c232bc5ca85cd059a0354405803d066217523dfc7590eae1662075c033042a03ac71347bb8d321d643a987ba8f4f170c3d347bb842e14ba3d8c45f16851e9e22f8c648b871d643ab85c30b3116962d284b708620f923bbc75906f60dc43aa87771802312c2e48e671082317433186870cc2277462747778eb21d5c3bb85988ef732e47338c708eef16f42e087770b92305460e867b10711dde6b68883197912066068c33109a2e42091c4310b4e048c240422f808e08bc3b14775869a0b723b5c5c90bb11d9e17386ea8ec717246a642e18742152c1704761878a0d0a3afc41d1c2d17c621c80211bde17c23a2c29107c11cfe3cb897c888f0e6c115418b888e3a640c5473b8c420b2a32dc41d0ae6058c3a9865b0252189c30a82428a4f0b2c09486150a4d1bee1cd83dc8dc714ec37186fb0e7623cc39f86210f3a23c239fc6fb0a761cfc475839b09921b8a39fc53b0e761e84479473b8a7614d447786fb0dc618b4475864f0f1e23da39bc3cd1bbd1b6e31386db025518a61c68170899f1594267416f8a8605ba11dc3490475103e3c7840e86430e943144267876a099a069c379000e17e41b3822880ab207402a40b981a602e20bdc38f02f505ce1c7817281a302b419040cf819e035406880d919a91cce291852d08d9095e22582568e5314dc29a8a6a85b716640f682da8e4b0dac1b082f48e3715640954713806238da37dc5390a7623d20ffc39f03fd1b8e29d853711d91b7e29d880c8daf14dc29a8ad48da716f431b46c78bf2001a362c5390a6a2b62360c4f3139d1ade27989ea8d3714ec29b853514391a566698cdf01be3392046c08d0025133629c853b0a6e287a126c4cd0499095e2dd82568d271fc40c5468b89ee1a2a346c755056a22ba345c4f313d10b6616c837e813318942438098811f023c0db467591be0cec46a427984e609e44c346738ce615bc1d286290b1a16641a1861d0d920dac28b84ba8ce7185c69146698622197674c81dc8cb7154469186518d9a0662165c5510595193e2b7864f0c2a))) (q (q (ReplayFast.packedGroup 6 0x8b468a8b99182a011c05c403d8ba6172401e8c1480b7087c2e2801f0cda1684203802d0ba622446f8883d03961ba2016c01f08de18243ab870b0dc200b43908cbd007717a416786d2805b1d64296837d0a46146c64e8ca30b7a1c3c6a18ca68053146c29484b50126136a013c0250eb21d5c05a4025804e00ec016802518da016c0778b95020603ec61b815f16d900960128c75080e007c0148c0500c2362c61540618cf21674117846b171100a63ab87590b3217042ec801f03c634546c2822d18562e2406c8c2b003e19e46ab81fd048a2d82012c01f08de00a40f18407004a014e68a8045848e1cca012c0290f7e17040128c43199236145d0815f048a2dda012c0290f7e1704294851b09b6007c21886790bf211bc30480450d3e009465040458a5a148c28d85291b0a00f425b8c331722057c122813e807b078c32b8aee8053007c21886790bf211bc30487590eae146c2948d8b005216642e0803d183a101c60684db096e1a94577403d8b9210c433c859d0bae101c448888f112637c444387af08d612042d2847b188603645d0403b804e17e400f846f0c121d643ab8b3b16862cbc2ce8679086216642e08b47007600f458980451132224444788931be237943d783e503b2163c0298b2300c22c9c10a86eb057e17f4361406190aa11ac58b40539a2a36145938b1701b211ea022cb3b0b922c8c68a86a514d900f621886790b3a20f44298df1113a22442e9858b0b92183459181fd1a2a2c9a01dc70f0e421c8c5a58b3705762caa013c01f0cce009c59d8b2f0b8a00ec593803d10ae2c4a01ec01f0c7611bc30480eb0e6500ee00f8027165e10c4333863b0bf211bc304826b00531a7c5364027803e199c31d85f908de18240168029004e09ac34f803b086229b201dc26b0b3a199c31d837b06e200ec07382651712078c1178c04807709ac2fc837b06d208a45b0843703fa2a6a013c01f08de18243df85c11b16199c31d85f908de146c2948c2b0d3e310c2188407004e30ca014c02d003e199c2f585f918da169c2188029186e00ec0e881f703ea0c045b6403b8b82101c659801f18da10c423786090a361d4c2948c9909b612dc3ae8af2805331b431d801f08de182428d852904d61a7c2038c990f7e1704659802789b6009625b8aee803f007c013802509620182012c029004e12c4636801f007600742d384b1007a304402183ff1932014c03e87c1196637c42e080930cfe00940fb8cf4807b12c40f187bf048e17045ca8cb3007e01f41ff8c98805312c4013801f06f60dc40228c37007a3042013c029004e1e9c63a40278052007c01384030f61009e014801f007601b4085845f199219dc0628c190b92009a062c1e5063633342e38027804e0ffc650407180861d8a036c01f07fe00a400f803b08be19dc3ac875705d231746508cc91d361cac6984029803e00ec33285c50052100c0368c2b164e0ffc61980270f9a310a036c01f005201b420185c50076199403880c51be2033401d859d0bae225c19880ed0f9a31e2076c59d0cfe007469e842702da00fc3e68b7701d62e82066c01f007600a403686650b8a100c03880c51be203340768c4b1d36314a076c6b50ba21d4c391875d0e922a12066c3ff003d03162e286650b3a3882038c03b0b3a2cac7108b2f007616742fc8df11bca19fc589821503ee1bac2e080ed057e2d1c39584b70ae21622036c4030b8a00ec33285eb0b3a0334448888f1be2221c44f806d021605140388b2f168e19fc0c98b13018a2c6a0a2c19703c501c60858df1007616740388003180a307433f819316ae2eb4062c2150ecd01c601d810b0b8a0314124804303be0bfc038410b8eae1d4c2e08093021501c62e285eb0eae1d54384859d00e21a9c444407188c22e92036cb2700da01c45fe40cd807616742e9870b059a00ec066871d199e04143818c1c819b1c2c16685d10e1900a600f8403003e09ac2e2803b0cca16741bd8371019a2cbc2eb888f110e00a40228c04805308c401440ed87fe2cda06ac2e7041d033600f803b0b3a17c4733888f113e033406a822d0462078c5ab40d58b8a00ec3328186819b399c447889f003e171401d86650bd60334322822d0462078c59140cd803e00ec3328e67003a18ec44b8331019a03b406a888f113e17142f58144849311845c0414584d60dec1b8864508c22774118824881db123448440cd84d60dec1b880cd01da05140288265007e09260f18b80839335640a2403b8eb21d5c258803b016b32ac2de859880c3100c59d403b88be00ec3dd8c71197217142018b3f003a0ffc6388c9d00c232f404986e1177e1c2c37b40619cd2376c324403b843e00ec05a8c3b00c2376c12440b58eb21d4c05a8cb90a5e126436940b59cce224444b8df10662092405a801d08062cfa05ac249016a07442e08cbd1cd20722020c04117b102d60168033167e02d45b8424987b21b4c00a8318843f072c638403b807601840e5877a80c330fc2e28060807700ec0e58c3a807700ec65c81cb8b7a1efa01dc8911be216842e2866f00760ffc20181cb0b7a17a410f84271ce5072e64e8b3f1baa009c372403b8cde17143ac852d0eae0df4291851b0076350c16785c1197a100c59f802703930ffc64e403b8cde224c41181f506f60dc43a9875500da098401d8c210462294c52887830505) (ReplayFast.packedGroup 6 0x160a204c5bf03310dbe1b783670391100e2a5858287ff1af402d43eb874e07221f4c3dd074e06ba1f2c6f3076a052409b407d8792072201fc27d00e6150c30181c3101a343c3f587b50f96039421d803f00fa342a1edc3a10daa10220f8c1eb051e07c21ecc6150b310ce619d833913610f4e4dc833713a90f1e31186a0845f0f141cd8555045d0ec62dc85ef0b310e664df898b04da267a12dc38304b50c2e03d830b038503de2a380f68703151c130435d87360d721bdc4a90ebd0dde4c9826086e30e9c38d43698b6616c40cc40f789f603da0a9c00f02a5034e0b2808501a50d5e3c7871084630ed41184091824e0242067c0a7019d0a1e2a3828686830e5c23243338aaa1b6a075c36901d505d61c78174809f0ecc02741898766062202ac84b00a904660b28118841b0e7c10642db83a60b6a090c247024108460b0821083ab0e440ea433186920e02193c3c908b90c6e3ce878715050c6653f878b150d0c5e1cd83c5045f08bc69543158dda17d2183c73108490c06279847884b70ebc12d81dc85ff0cdc0bd42e784e60b9a0c8c56103210ba61c6808285cf083c0568332859b129c02d42c984da0f52118c14904610b0e2aa855a857709b40bd42a5875a05ea020c55900810a1e27d81cc85071bd4152426589420b22130c56901ed09762b583de84af0cdc16142538c1e094c70785150a4237cc1b2832284a70d841b68df30a320c8a124c1fb073109163d58264846313d423e41df87620eb40ef8ad2845f064c1a1421f8dda04da107c56101a107f603984d3041507de27984a70af20d0426141f58ad61d820efce07154507662ac82e302fe065c32541cd89161f7a029c05302e1072e1d082d4839315ac2a583430326383a02dc53f024e016a0b6c2d50a2a16341a140438b42010c0b68dc50ed5065e1d2861d064237cc30b8598832734b46f9418d8dfa05320c3c5610d2615e20c0c56f08461964236412b8e0a1a343804035806a095c1fa85bf025505f630f884680630f1c15a8d8f056e059c06980310025023631a85bb089d021e043808c82ef25dc4c0833d12e5057e4bd84f312f9051636089d080bf017c005413f801e0542091c48f083504762b5842482270f24707410b87820a2c6eb410589460b22081c15d0e9a0ef426e40eb86f603aa07cc115035d03d60a58772807b0e5401e40ef81ea03e2076c0a7044103ae000822481cf0e3c0be40d98666063205ac395016903561da80cd829211e2022c3cd008903166e081dc81731fc42bc40b5869a0f82010c3470041024e31082e2812314fc35e8dd080db0e94311822a80c70e94129406186c20c0a02dc31100a709642614051812207fa025c551008f188c1ed40458caa0992020c3a7030100f61a38d468077074417c402d872a00b201bc555063900ce15683390de60a92016c2b5068e0bda014c2b5068e0efc1944027875e05ea012c54b10b900861ca84be803f155416a401d872a1dd200cc7e910ca130200bc3170629000e2a584d08003170c00f846f0006078c02987bf0b3600042588021003e005c6368c37003a10c41f480e10d0222d200bc7bf0b82000425880210096007c23786090ea61d5433c801907d637c444880251886177400b841b0e46311c15d8c26804b10c400e867901c229cc53887810245006600f80010cf21efc2e084b100420c9c00f802118560384000867900061efc2cd81e3045a079426a831b18fa16dc2e38d57003207d406a4003800212c4010801f0006009433c859d004e30ac602822f00862e243e3846b18e9009e00f8001004212c400180250cf20fac6f88891020a2ff401b8776804b31b461b8c11003a169c21880e103920fa2001c0010962008400f800318da00742d3843107d2214c3d788ad0962008400f846f0c12035c06e8b9501d62db2001c0010042007c23786090eb21d4c3aa86790b3a009460285c900860414038888f112608b444387af03be009c21b8b6103ee03ac2e08b8918f2000c06b8c750cc211fc2ba87170eba0a74486402785fe007c23786090eaa29cc08986f518f900960108001003e19e41f58df11122041425887390bb900062588021003e11bc30487590eae00940138c711956007421985a116e200cc2cc85c1197a000460a85c9008600a461d80eb042a2e640e680d700a21f041988df1112e064c4418bbf05ce3162014c5c901c21a1c2ea4001804e1d5c3ac8029197216642e08cbd004231c400e84b11956007c0f18d151b0a08b461d8b9901c21a1c01f80510f821f0c1988df11046225c74d8287002e32741e8800106ae0472014c027096232ac010801f08de0dec1b8863b0cda00a460a81e3005a30ec34f826501c2030c484402d804e007c0148c1503c618ec23780448053009c00f802518e210cc5b884b119561684010801d08de182402180630f8e2e640758c3a804f007c23786090eae00ea012c21f0962007c23786090eae009401d8caa804b008400e801f08de18243aa8d3d109e21646f888870f92224453981cb0b4200840128c150b92010c3b581df05fe1bc40898000804b00843df85c1197a005c0008177008100862588025004e00840e58b3e8043072c374805b043e101c0e58c9d0eae1d6465c85990b8232f425b802d0052168400f846f0c121d540108433107a37c4448803d0cc61a1c3308c3b08d6)) (q (ReplayFast.packedGroup 6 0x16be1cb828b1c0e238c4fd8955089216bc3f280c5139517f64d688e304ee11ea2e9c10d13ea278c0d688e10356254c1e28e071356020c07ec1a512d5020e056827700ea020c07e45c1930625dc3cc897e8b17381c4d340e3815a038a258c33d13390fee0cf896282db05b43bf878d13ad05b64e9878313e90036171861b07f6156404f83a702c21d541e4837f02da003221bcabf0f422ac220fcac10f362ac2069c12901a61c121bfc09f0b6d0c1e37f81fb0a26162a164c40b0d39071e0e3846280470e9c171817f08aa16e4364856f0046028c18342bd852a195c0824249870a0eb4164404d8fca21a40264119878610da080c607072208a2042c0a50c9a04a414d862300da021418486a902021b9a069c0a50c9a050409483cf02c61d5435486b100da0dfc0f986ad01a5019e2398516801b092408c863d0a260af4033800d03e50e7614e803c83c303040f042b787421b540928349056a0bb20e3c29d0ba5045e1d38559022e37cc27386a90a2505b604f84b10c3637ca047c08f03fd04062e085b3020104ae32a8e3f05a501ae095806b03e6034e125805681770e7436a81250642185c0b6408580da027c2874045851a1d541e682b703d60e7402280bb01a602140e382d880631d4c6c780310a3a107a2eccac30c5a2b2a1fac29d0c710df6198837d0bb1098e14983c1086a0fd413142238192088a2fdc5fb0f461e2c4ec45fb93ee1e3c4e945f59c0e0c622f8c9670f3a25a22dfc9c50f3a271a2ddc5bb0b7e111a2f7c7f31ba6070c4a045e99332250c4c4862d0bd117ae4cb81c312a117a618889908bc31e3c47545dd8b6218da131c657052a030c13145d9869200c2261ca390f4228d2207c5750986103c3d087a31609088e32b8262843b0adc10e85f9010a088a2ebc347063d175649f896b12ba0f5c4b244d3934e1e744d444cd935a1e2c4d34425869a10921c9c9a90f0e26b217bc94f0f3a2542114c1c300f6134a087c3930316043c08f806f05ee1784114449592d21e4c4b5448382b61fb427c43c7892a01b41908483078d089e266862d0d35040611381010d49174e1cd86d5024a105405a834d06d60bb22e4c47108e623722adc95113e6039c4cb41f78aba07da26ace750ab50dee3ab837a8437135410d41f1882a07c218fc28b063d01561c2805483ef14d40fb41d98b0e07620fec38f03f900c61ce80308b8f14ec2bc45c58aa2196a2e1c3ad075e28ba2dec7a10f1e27cc08a89fa83bf0eac0ef45b78742143c16a41e1892a07822dac3ad12aa279415d899a8b5309b44ca45a78f4216963d189f28a1b14344ec45a18f3a29922c6c58d157516764c381c31289166e103858f9bd215e22c6c78b1569162e1d086dd045514363c389d4887b14dc3eb87b50f66220421e850d0af116263d0878f13f511f623e81b88ae30cec4cf455b9c621eaa2a9c8e30f0e237a2a3c8e10f02238a297c52f0f3a1e2c49e452f92761e1c49c45239c0e12d218dc31b0a4512e64c0878713090c6e3c084b886330c6c18c452d8a5a1e743c98a808a5b29fc3cb8a848a5314dc29a8af08a4727f43c989fa8a3713744bf413d939626f416b89ec81d71d5c09e80ea8a2f158405c820e8a0b26b43c089aa89d726143c0898289cb259c3cb896a89bb1e2c4c244db956e1e4c55c44d589aa1e843d1879b1605132e26587a30f1e1e6c58344d589aa1e743cb8ae889ab2b8c3c98ae48997132c3c0878b15c9132e573879715d9130e26187870f162b8a261cae70f3a2baa260c62305951086239847713bd019603288da87a719d446b433987a60ce44df43d38672271c19e89ae86730ce41e9413d8c5618642cc4133884204ca006c00d027a010225dc477157912de29a84b689731e1c4fc44b78a6e2bd225ac4b513ee1e5c4fe44b58f021e2c4fa40e381b2141407144b183f601a21fbc3f7116112a6682876f1a11128e1d2845483e30e9431181f100d9128620e86ab0971094e329830309ce094c1b086f90b1a144c323449786421632247c58d0e6d120e36481d2837f06f40df82de89031be42d44131895604c223fc6af1ab911f627081b688f711d4071446f879a0c0a232ce9904150d6e2598448802f0a2c32b84910d42005c35140838faa1f5c11f8dd306b6020a15ec75705790b6e25082da868301d407141e58936195c6aa81c08217369c0a84017852617e400385b1072e0d040f5810b0c2607942cc8757002d1116280844487630e5c1d844618b0200fa0eac26f03d2075222fc549092e0b6e280885c84a314040e640e3815a038c3ea87d71b821ecc12880d0850b0a2c16d412b850a04aa22ec2990169011e2ac8046887717e4185443989220b3a21bc321085b15bc216420983760822216c3430df210b216dc34d063d0b3e27386530df20b3c16d85df0d3910962f286a510760b3a098c1310aa50fd61b285ae87630a642d7438189fa0e0218bc56f045d0c262a8865084730c7409283a10daa145c30d860f02da16341b584bb0a25048e2448194822f0c24181409f8c9a094a04ac4830471022604480950025008e2b785590ea60584327817f05c6065c01186c90da20ec40518531084a12bc3978011001e045c020809f01f6048a01ac559006908be2a88316807315cc11740358ade0c5a011c3a70ab200d4020803900460fd42dd837088671cf416a4427893a) (ReplayFast.packedGroup 6 0x270402781f880c3062411f83c9138100364e6898f01f2278c13684e1001a258c4e0806104b637044d9884505c2092419d89e080b3016406c89a1130e2344303827900ee1e544d4818d133e0eac08e859d128a1fac0bd82f310260cd419b86b5040a26740dd8725060504760cf895b134206344cf83ab09ce0ddc1c086ed09e203344d240d980b21d2c06c898d11ae0e440f4826f03aa203c08a830312c20f240568189137d036607c83ad00b215340cf80d90f2a265c0c6898b12b20ddc273838109e21bb4066899081b30e24136879505b607a43a5896911be02b40ea880f060606241e489c680b3016407c89d70ad613840068961137e03644ea823101ee273a02cc0591356261c468827901f22344270800d12b6267c1d781dd04b637044ce884505c2090c0ac4059822a01640d780d98a9a0b6a02cc059133225644cb88cf04e606bc006898b04b608c44c48611132101660d7849101b209b41c283ad12d6232c4b4800d05c601dc4af85f90676016421540d98ad603dc0308dc1108a09243f98325102215942a6856b0b0613c413683ad023a23844fc89eb00ee02b438f853d094e10ac1f180d8823b003404f817f0a1e0ce2030c1dd03f2235400688e0804f25f401f802700c204744e6878313c9047601f897d023a009a0c7c60706161e0c4aa411d80c2063c030811d12ee181c1858783035225520c7c9a10f0626b208ec98d018b1e0c4cd40798f2a1e0c4fd4061834625e40d484a500c2063403c859d0c12256a03cc977031a06a44b78607061624fc4a481dd0e960574071860704da07a41c483ad0fe61fe440888b90eca01542cf8203031e0acc05880af00f216b435988010389018603089a10f2a26a2030c75b00c226344a5838f03d2181c114826b0ca60c0c27386a10d460f242ab85dc80c301843ca899680c3181c185879512a1009e4be81a312fa009c0418982804f25f401f8027139a263c4d189e10b86258c1c2826d00c21e244f2406193c2273418289c106760f540628844804f018401382570a9606a415282bb12ee0e846f985f9023a0c2c1a942a5936226f43c489b8804f0184013425793ae27e40bac78913f9009e0d4802712c201ee4b4878912d9009e15f84a504ae009c1a083b900f605d44c689d5129627640e185670fca370445f82210e2a08cc3b84175867a09b44cb407b854a26344a589d900f607a42a1874d02e90a9619e899713f625440f4874d00f9009e01382a5057726844d6878913510a961dc82a5131a27544a589d90386159c3f28dc1117e088411986ef0ee10a9613682bb0b69009e013815d07720a944c6894b13b20e2c0f481c3045205f43a685670fca1ef42fc86050bfe06f41af8dc1117e205c35082b1055e088431d80b1015e08f43b885f70b9e1642152c3b9070616d41ea88471ba61e242f54257857e09ac0bb8257004f26844c380271289095e1dc8257054a26341a9c99b05771e244cb42a582f625da12bc94b023b25543c4895080c306a4030811d13ae26644d5896b13f2254c1d7826d02f60cec18289c8823b06a4182825712c225a44ac895b12be09b419d811c84af0c1404f854b035216dc4d88989133a251c19c825680c306a403089d7133226ac4b589f912a60cf412bc3af0575018615f81a9060a0ce4030825712c225644ad826d0239095e15f83530672057412b82a5076a0e644ea8997057626a21ccc033054b26fc1d78399137e05ec4c542579296250c4a2894904da30940714061857e0c1419c81a904d6018408ec96112b224fc152895a80c301842a58df30d1e0474376897704ae25d20bec07b098e070a071c3ad066e0ab40be824880fb150c03d817502f500fe4be803f01c601f21aac66912cd065e13f85fc81c725fc0418769130a1e144c0407d807e065c4bf845b00fa27344d0898d04e2039c301894b074e0d5427081c912c20ea40d488d708ea01dc0714355939a2684073894b03d227640cf896106aa06a446b407d88b601f44c789a3070a07a41d6846105c226cc3c689e5031a270419b82ad049221144238dc11ba611ec4a6815b062220c44ed850b09fa13e4012849311b111ee0c689c1033e07744b1446188c201f603e80838a96094203ec07d0f3e265a03ec45b00fa020c3cf860c80fb0e9c0fa807d02fe0b8c2dc86330bda155c08e445b9c0e116a230c79f13c1065e0cb897e88b726143c689768683268425889a8848726842b889a883eb07d44ea878513b107d63c6879f13f5065e01f854b032e20144c0408393421e7c4d4403f92fa17042e98083007e277c4c7877f0f2227944f081ab031a25344e081ad11b2076c0d287e5018a258a01fc5c1010618d42e9897f0c021dfc0d681ab01420a2401f88e31336255423a82f31a061ad4230403f8c021e440d681ab051206942a083d11c0e00fc12181f50fb611ec46441f581ce07d2121c1ab034a2344305895a83eb233c4ac898708ea0d0201fc43f03ea15ac3aa81ab0512028430080050f221a243428d031a1a19642bf858108b6090c2f185b311be265c01f895085130a2403b86908c1b039c4a8428985122322041c08312f117f60d28962810725fc2e981ad0efe1e440d58083034a255a2d7c1a51195020e30085410b5e020c2fe88e300ea2552041c3c5119a182c04189408c1725144d48449031a18263f280c5133d)))) (q (q (q (ReplayFast.packedGroup 6 0x10742aa84890899014e29f82b51a660bd408f86b500a50476244811c82d30fcc2274159865e38f208ec3330ade15540ca81810326028c36685cb06f5030e2b780c3023904f620488b08247185431381fa823b197c091410f8a2a05e2081c4cf1a4e099a080c3730572091207ec09f06fe0c1c72040918432096404840f98cba070a076c4a709ea0ffa06cc6f5138d033e5b9876f16f102163bf878513f100fe01f85a913a500fe13a82711319009e1d081c8802f027c04284970251003601f897d001a009c00b80cf0116268c0d28963097a06b446c89e504fe1c641d889c10fe622e46e985670772278c14c839703560e044a689db0a8a0c444d9845d069a0dac1b68149021d033e06783b1035a069414c808b097a06ac4c280ed127e232c4b5895f08921f9445f80d881db033c1d884bd130a022c4c180ed01f211241ad860881f303b40d681a5019e12f44c283810922236c1d888d5077a0a6469f86690dea11e446984f1084903b614c81ab035a033c1d884bd130a2514464827f0ff223144a480d98a1218ec13240cf835a06ac04580cf02b2022c2b3898301b21df44d488df0892034674c80d081b31df44a840cf897a2612013c00d12fa00fc01380cf01b203f44c781ad11b203e40d5894d13c6076c3f28dc10526069408180ed12c503f606c80cf01f206ac0d6829301fa250c46781891332047422440fd81f20a4c0d5801d019e03644a081c30fca37040d28381020603b42ea40d981f20e6c2a582dd08660982067c0f9003a06ac12e89e5019e0e0406c40cf835609744aa801d05260e6c31680030c720b7435a83350279009e006897d007e03e412e80270e32263c07c81ab129a06b446c807304ba27944f080a105260e6c2a58003034a0b7435a80cf12c5009e006897d007e03e40d581ad014209740138997133603f43be899881fb06ac467825d13360a24149839b0a96000c0d282dd0d6a033c4ac4027801a25f401f80f90202009c07e8159834a25ac3be896881fb03e40d58027052603f40e1811d8fca370411080a7020715a4248865708da1a8c35084230bb903f64a8877d12a5009e2a582930922195c01340cf866a124432b82610d4613c420c85d1019e08843fa87b90e5a1bb43b784a901fa33f2080c00d12fa00fc07c81ab035a0a24050825d13f6255408089fd0c0e0bcc35d828713d9040612e88e3052608b41e886630eb6152c248865704c21a8c20c87a5118e227c1a88cfd1a0a03f60708cd681f306b407c898f134623640f4810281f306b407e81ab01f204740ac8189031616bc0f4826f07a206943ed810112d5056608e81a512b205a44ad411d851204740ac89871356251430382f30d6a0e044d283d7133a0d3422241598ace05644a188cf06b626620acc17511c2232430380f6823b1d6c17089710ace04742f484b3119d03f607e898f134607a40d688d9020709bc0d5894d097a279408187f3032d040e1c780731ba620440ed820713c617e40c240fd835a040c0d5815901fa06260d2895881fb05641e880fd031605a60c285f907a207a43ed838f045209bc2d740fd82d21f6c0c4838f03d209bc114860701f9062e0d2895a81ef0e3c0f480f7119905664b7856702b106264d5877d135105d606887f31ba620440e181d512a505a6470877d11bd05664b8811d919a17bc0684103835a03e60d58103097a266c4d688e312aa27f41c7860701f1040e3b48185133626b447189550bf20e3c07cc1e901ef09bc11440d9933627f44de895507ae27b2041cd4f12e900364bb897d007e003406c808b0105036606c8439130903664c0808b018b1e544c1406183f60532027c149031500364be803f001a25dc027806101071e0c4c1404f8106013a03ec78313f101ee3c488de80f31b3c289404f809e018612e898480b30ab4141404f8f122602013cd5504c100364be803f004e003402789cd13ca0184027898f11b227344d1800d13ca01644a68073014209b43c489e105c20e044d989db0276049c14f8cee80b30164030c78313c5016646c82e30bf20fec3a6898f04da0e140f4815d015a09fc08187f31b821fe4408884500aa1e2410182491382278416082b71365013e006804f134226b43c189ab0a961e2412889a8809f0034027898d13b2235c0f4826f00b2275c1c8860703aa08a4407894b1b82067c13f896080b3235c4c684910ad209bc03b83bb0e9a07a42a5858309e20164050894b0a86070c1c7822902fa120c3f485f910ca37cc0cc83a10d6a26c416280f71296150c4e7813b098a10c46794059931a09bc03b81e902d20b8c0bf87db0bf2183c13f87f31022081c1c5850f1361013e006804f00b2063c06240598a9a094403c404f801a013c4cd89990a960162027c04f075a00340f4826d00c227f44a9874d09220c2c0bd807d0f1217e419a89bb13f211142f282c880c3152c00682510a9609b40f483ad00c21d343c48951061601f42fc8df5137101864aa89fb0b6a0c2c19e85f91bea26f2027c19f0a9a0034027899b00b31e241288996809f1534006804f04a201ec03b805913f227ec171827f0bf210a202cc0590bf20b8c0ba405980ee10ac4078dc103f1013e00688e111c60b8c307878903b2237a006c059139a263c4d188d9001a013c08a8962809f1d2c136838503d205740568061108a09243ca89e1031a) (ReplayFast.packedGroup 6 0x5240c386830cfa19c43448d7b1afa35fc6ba85b1116508264f989c50462279a0d9c4bd0365070e29a8516836715d40d880350a59063e2ca870882d30f1405a8297034e09ac01b81250bf225044b7818f12f1051635b879713cd00b6234802c825b27d423b88e081fb077410788d4817b153c20e80bd010e05a4009408f8eaa15bc525405180d6005c1218051075a1e843cd878f00de070c4c1406f92d227e44fd80fd0c22271c345812d13d10146121806b002e15d44b083b90492275412589d706ae276411d8145048a1fcc028808f0365014640886d90e9625841dc815d0aea26340f483910eca0aac0d98391073e01440ff8135139a01bc17d86070411092e20b841508020adc4e6898d129616ac1224145939e15d40a28961047604b44df42498f261e1c4eb89d90c2203f44e78231137d090e0b780170aea090c0d9424592c207744df42438ab20c74102c5a70b42274a0b7c20502dd08fe4e680e7131908e626187a30f3a28da119c26f1c7908ae15485988453164c35042218f362a1210fc4871161033637a80cc842f05240f1c31508f104b60a483e708f101ae4ce80170aea04b410b895b03c6269c0e389ab0f0201aa0f1c7970f1626ac4d6831d0c5a0f6c28a89a503c6267c3b084a7076a052410f4217825a26843d1878f0f36269c0e189aa80a301440db412d802e04b20ddc1491b0104b6269895b13521e4c3c389ab135a184407e89a50462267a035c4bd1359005e00b806b025a06844d0412d80d62674096806b099a01ac096821709a6269c3cb89ab023206ea10ccdeb0415085e096806b002e085c552857503721384553421795521e2c552412d822a04b40d08216825b01ac10b899d0432268c46889ad0a6e11cc2af819d0f0226ac308878703c626a42bc812d10fe374c2ce42198df6141210bc06b002e2682060c4f70181084e23984ba80d701ac4b941e193721e1c4de41c5937a1e2c4db41818f16286a07bc9bb0f0226f2035c0f7002e01ac0d0818113aa04543ce89d28303068408a89d3030207140f04181834204544e9818103c31e5c4eb41bd8f2e2382035c06b01ee15d408a81bd039f26043ce897e837b07144bf81738e7e260a035c0f702e604540dd8395014a04a432c81bd068e01aa0dec0f702e604541e7839509b106ee1ca83cf069a13620c5c4f1085d05f646c817d119101ae1e7816300d505f607388ce82e703dc00b85750372138408a816f93ae1e5c4e940f781ee05bc0ce894082df005c07b894b13b20d5c200850c81ef005c2ba80f702de18440d0850d063a17ec2ae814513b2273c20a84a7056e26fc37a81e10c76084c284416f83420d5c0d089d881ef005c0de817302de236447187870f16237c46e8415024a233c2fc80f682df05cc1d0816f130a1e1c4c086d5082a04942fc861b0c1e05f40fe898c82fb0d3417682b90b3105be308853b08420c642fd86d5024a0f0c1a685f9016a09ac0e7817d0abe1e2c4ef8995031605ba0bec53b13ca266c2ae80d302df085c2bc82f910fe047c6e9816e82e715742a3831b096a14ec10c874d07761e041ab89e307860e54096834d08e601d405a899902e609ac1c781e90906374c0be82ab10fe06ec2e382f50db21ada10cc9e513b227f41e1812d016a266c1358607039d06f64c287870f1606f41d08555019613241ee831d154217e429781fd84de073a0dec9850f0223844c284b506361e041dd874d0a7607f41c781e9041601cc13784830fd60aac40982010376275c1ca834d037a0bd20fec78106ae04b44cc41bd8bca121c365840b0327164c34e4053868e014a0c5c4f302f71e2c4f3412d87861172069c4f313d9005e00b80d31339005e3d08016818313cc56240b18f4604b200bc0d3037a07f405887a30f3626ec4dc89b3136e0fbc0cd8947075a005c4c4826d010605ea058c1fd01a606f406087a3136e04a42aa83cf093e064c04f82c3016218840c586a901fe1b9c1b486a4818307f406981bd0f461e6c566849f0ae6030427441fd81a607ce3c789bc81a7034c3c789ad022a1e8c4d341e389e62692069c7a1037a07f410c80d303c607142d241e38432034c0cd818103c6156c4f041e384320f440c083a103c506061d083cf0eaa058c36a83ef045602942f681810496054c0f982d881a708e40694219822a08163d1879b13e907f653e83d10f461e3c2fd81c303f9080e27081b883f71e843cd8ad0837b06f40fd41fd93e6034c4fd41fb8f4616f20f1c46707ba103a0edc53b0a6a28820eac47313c1073e0f481fc83931e6c56641bd8f4606f20e2c3cf017506f63cd83d1037a26dc4d389f507421b542fd812502fe0f3c23380bb0bf2253c4ef830b132906f61e885750f1e06f40e1847d1379070e11c8401082a00dc09289ad1336255421d89e4837b1e3c08a89fc815f159c3a683b903d20e2c0e187e51b8222fc418857704420aac15882af02860cb437687710c8218fc11980ae835310742a783a31bb221d20ccc45703d6188c03680630d9e14640e783230a1d00b61a382b5005a16143bc81e30051034e07e83a101a5065e310855503321b241b1849f03a6179434e41938aaa18840cc86c906c6027c2cc40b18c42027c18440af83d20e2c114817d044218140de80b1015e0b7a0c7c1e9071e08a20c5c2c708a2398c1a14189828606060608be882eb)) (q (ReplayFast.packedGroup 6 0x26e2019c04d007e0064080852d03420bdc2f885bf006619a418b89e8809b00b402689af009a00fc0a0862d00d60ecc016812d136a052427981e2828301340168019024b26dc3cb89ba809b013401f8019020205043168125129214ec2ae89c5138613cc18882cd1ba61ad443f84d10af2155423889c0824b250409289568283006408bc97f0f2e260a026c1a1007f00642fd8019040a040408b803f0f46252c4d086730c9e08fa01fc117003204040a9894f040a17ec12a804d0946230400b81df0a4e269c4e2803f132a0bfc4ef404d809a05044b3404d802e04a41e786ed13ce062402641538032274a07ccabd155a03e4547414589e60b32026c04d0621045e00c816e803b1a2c00e878712aa0b344f6401d92a20b344f44019803a006425e84b8803b006408b801d0059045e00c8263022d0166334805913d9045e0808019022e06841fa84bd0c5a25040a2806b025a26bc4de89b50766052437a8300828b255c4ba81258cd225ea08bc4eb097a0062027c5890a1900660108977009e1e3c0a289770f1e045c027810100321cec26082cb08aa17e41b0836513ca25544cd830b086a26b200cc9770f1e045c027810112aa04940cb853b01a615744f289ed137a266c11a84a71ba6006443f857908620c2c15e89ac82971f943f48dd30ee6219443f814b0af1006609380190469045e0278028820b07ec26d404f809e0404500404f820a1e840278253022a25a2082c11512c1013e08a804e8203069c08285fb020a04040118204820b069c08289770f1e2612082c117020304040d3816e8203055c0d38101034e05a4016819b009e054c3cd89bb0ca638fc08289c904d6096a0b4ce0702d105c655c8797156905a60d385fb02ae054c2c3858882af069c0144153834e25da0a0c021136e27144a7866913cd02be6bb815d0f1626dc0578994826b07744d7412d805a005c4ae412585360f1a08fc16f13e10106020800c821f103c17540518a9e014207ec729001903661cd82dc805b0afc01640c9874a179a05fc4f3158d02f624480bc8177121c19540a386ce0dec05183f10c4e05d205cc1ef064501460b284ab011d011620081b480430afc010403188ca07e2010c02d0042000401880b9008a06640144031850a00c4703831a80630c7c1e0828d03d61d4c10e400180420afc01680010bae02e4147803106fa0402000c2bf005a00840008051012d02e62fd820502de0f3405d40518aea0a141e0831f0362084418d82d30a59008615f802d00a211bc010404f92d61e6c4b0402180a2008400082bf005a013c00e802908020adc05c824b0f1e27944cd89cb01f2255205cc96d0f1e2582027c05100020afc016831b03b6162430880b9009e09244ea40b98aea140c34581db0e0e055405c80d90376271a027c293007900de2798964804301440108037057e00b400e80010aea02fc014402180a20afc016804f082e0c6c080868b0caa34ac0108069072a0b7428f82fd0315013e0288001057e00b420b831b092a0f7c03485610a3e14543768101072a0a4c25f802101fa0bf41f684e3023e04d40648793138e25441da804e8193272432e80c88203040411089d482031e843c989d680430a4c01040fd83661e4c4f480d5138d03264cc80fd12a502fe1e68655036e0b9414a849f0451014615f802d0a46014400082bf005a15d405f8e070bf502fe1d0834d07821d142314001857e00b40968001050a02fc0a081f1005102fe15f802d025a000414283cb0bf602ec0b740018002184409682bf005a02fc0a0801d005102fe3088522807708642e34001825a0afc01683cb000202fc0d0803b02820a5401483a108021b5415b82d5024a145430d8179020205a201dc1a1061a17ea000c12d057e00b40008401033a00ea000c5750372381c2ba801d000212d2014c357005100ee1ab816f028200a64fe879b13b1000636a83a102ae03241e5816303720d34703812502e200a400082b9007609a42d8844080531b541b2837305da0dc42cb8171021d00061a482b5066206e41ca83e109da13bc0b882f5000200a201dc741031e054c3bc803a82e3161426f416982a61de40e882fa828b1e844fd412d857e00b402881410971036670d80d913f503f61c7853b02e100a615a83951ae200a2028c2bf0bea00b2020c5c908422362016c06b002e0144020802d0a3615d40e384ea819b13cc0bd80d280df27143c589ca8083014425e8575002e01ac028802d008209541e280b509ca01bc0d38107052e03fc066812d13ea254c4cc80e7068a06a44f140cd819a03f4096c79712fd03f61dc89eb042e2722037c575005a01042728255078a02d41a681b100de1b640ff813505f20854151406f80de0336279814480df0ee40378797138a085c4f3406f93d6238409681c2808305a4231402d805a0c6c18c875b0c221a2c0ed83b900820e7405c89e9138e033403740b98f0e27b411889ca8083076c18c831b0c221a2c2ba85030df6075405c82b5068e00f414c81b1041a05fc17180410d6a1a5c34c811f1b5636c40fb872713d102e6345855d01fa082405c41d584761e1c0ea88de8477279423988e284131a2c28385370a520f944e041db92d21e1c4b6402d897a00b20d9c9f913d608c44e4402d83660e5429685f10c22069c1dc802d0d1615d428185f102aa08243ce89c703b6) (ReplayFast.packedGroup 6 0x840168029003a006448c879b04a62482016c01d006a027c016806300da032c28a85330aa20f7c03580390a1e007402780c100cd00e601a802d00da027c2878038805b381c016801d00d600ec10787f31ba600d4014804d0322082c027809314221e8450b404f8052007421b404d8052007454587a11521010e13780b8807700b401cc029003a006448c87a1123d00d600c8029003a000408240298032000401d801d038a013401d8029003a0712014ce07009e010c3168039005200ec00e8017146628c4515847700ea00d4501404b814a197c00b4029807600742b080430096013c01480cb015213cc10985350a2e15e4035887d0516370431c8134815302a4021804f0c5a1c2c01d801d0bb21e2c56440a9805201360218673009d00a600e804d1c0e0074014804d816600ec00e89b68053010c01a804b003a01ac10787f31ba600ec014801d009a082c547878b152900a6025801d0086013c316803b04aa00a423b8a150c9e03e2014c06b041e370443e85610152193c01440a9941e2a3427985c6809f00ec00e81408097010c01d801d003224743c58923009e010400e80190f16248c3ce891f009619cc489404f80320074021803b123a1e2c01a89228097006400e878b12461e7448f88e901ce193c48d40438076007409240419c0e01aa01dc0210086010437d801d009618b401c895d136604b44da855d08e607c40ce84f3131200ec4a3404b897a00740f04043804212f402086fb003a00e44de89b30f0e0ef42398537137218b44da84f30a2e061c0358149052618e44d74041804212f400e80f68073007400c88d2805309bc05681910dbe284a00ec01d0072146a00ec01d008600e4014809305c6183c0ec804e8053012c00ec043003a0364055834b0b0e0a4c00c8575044606c200ec041007200743c7802900da188c03186b505c615444aa814513d90076020801d005201b431180630d6a0b8c2a8894b028a273a023c4f30a2d010601c80470f1e01044d640758aba01d2023c041003a2682020c01d007201044c6878f133501060548047008200e413781e9016a1e3c01484d701260b8c25b89e50bf2034c23980770aba163c2cf40b583d20104137838b0152011c00e802909ae024c17186d7139a17e42ae86c108e601dc2cd4029803a00e40144089893213fc09880891a6a04cc22140a9803a012e00c8d9c808f00e400e804e806f02ec250401d8086007401b804b008e01b435a8945028a269201bc043015202d4171860f03b2007401c8392803b010c01c82bf006e0a64025804700da032435a81ed003a0c846a94037808602a402080ab0c5a02d417185f901fa25e42398037132213cc28b819d12b100de239855d071609bc0f4819100ee081c40a87d30af2067401b40b5808602ac3168039015201041138941016a1f943f48dd310ca21fc4bc80b702b6266c4c8874d0abe049c06640b788e615d44c2815f0abe00ea05ac2e9041602d2055c039097102a637d8043807213aa020c039008202ac02180a9016d033627984a701ea15e2054c039003202a431688d911c6236c3a6855f09e6129c0ce88db057e1b8c464806502b6052c31440b78032235c3c788e2815701040558587019902ae01c80a98032154a021c019007201042ba80930df6188416180b705961ad402181450032178447b4043803224943c78932808300e400c85468073010401c80ab003215d41018023803215d401181b4808300e42ba8097023d00e608080ab0aea00e408c80ec8073381c08080a50c7602ac1f7819d078a025c00c81e7015218b401c80a1008204440a9842d0bc616ec36884470bf20afc09d870b0aba25040218987134a01d6279803a808709dc0fe8991131e049c2798075087a33c40728cf5008633b2088c8d102fa2372054c101014a18ec05583ef033a025c2ba811102a61cfc4e489ab12a602a44cc4153929e26544d380a91389044600c81bd11b9040606680350aea03b60b9809712fd02e610780ad07720562055c097015615d410d80b909c200640dc40b98aea02ac00c81b6815703b405c80390ae608bc0ce809700320bdc020868b0aba00fc2e3879d10fe176c4f440a987660ab41c6815b041601cc0f4826f0fca1fac11b8817102614443a78751046608f410080a7015202ac0eb8057037e050c08840ed817200d4066c019114d02e62968097897a025a05ac311152d025e08a8019012d02be243819280df123416740598172123a019c0af0f4605c200cc019019a0c64066803301da0a441e080b502a61e2c4de8153006603b40d082910782033400c810102ae1e2c4aa84b5073618e41f0833500de01644b64153806603b41e08291016a00644db8101003200cc07681a1052203340a981578c5a12d20a9c94f02a618e425a415393ce259c334806e81db00642fd80cd9c0e00ca057c1c9156900fe4f980ed13cd00ce00c8033063200cc0168019007e0712026c181142900fe01984dd007e0134316839b006600640808153077e0d2c31c81a1052e253c01689a713ee03344f38967059a02bc35a801e82a700fc026862d02020064019894f007e01bc4f381a106a9013600c84b5006700b400c8033028200cc026879d1301013600c803f0066013408082f713e603b418b89e6809b00cc00c852c806709540168019009a00cc0a0c9b70f3a))) (q (q (ReplayFast.packedGroup 6 0xbbc45480250236004c03b8059011a1d643184031803200342428569035a06940d5854902d605440b2811b0042023c2be87bf0cc204bc03b8025801a0a2c07581ad001a0694012802102360542012c4850a5600ca00fc6c705a1005e00b88df00f600b43bf88e0802f1e143c889850ed22382000c017000200c40b64017800200c44e98789005a27ca000c00d083a00042b480310a922614049836f002e01fc1b08df300d6007a00bc00d000226140188093007a1d541b78021090a009427880170dda11fc03e808900ad00f62428549029a048c09e83268063000400681c1000215ec2788031012e259c1de8563000206ac4a7800d035a23740408995050e01bc4f3803f13e608c4253853f136e1bbc4e2813700e600f415a83470286269c0908e34806300040d280010356253c4c2876913ea15140184097834a0002018c001087e18ec0d688dd0356253c4b38081132a00c42c5409393ea274c3b6807b0f2a27ca044c46b01490206041876d0101020e00680cb0219020603d800d019626044bf8791130501f64e2896701aa279a03dc9850032117c0064079838212742a483f9116101ce06884f880cf0a4c0f2400b8a9209842428625001610444584063929601cc46b402d801a00641b1806700aa25fc03c897700c600b403e407986ba0032033c01900f20cd4033897300f618b40018639035625ec35a897505ae250203dc06700aa25fc4bb8081069d01e60068067019601544bf896f00f206b40d1897704f602044ab808312ea05540a48d6e80f300341b180cb00ce0154466897f12de09f403c89770112255c0cf894102b601ec1f7807c811301e44bb8067001a032c4b7805512fe233413e836302ba01ec040c18d00fb1e344c2407b92e6020c4ba8c2501c61e344b8802d130901e600680cb12de019c4b9805512fe0e6c31c81a50ed20f844ba8957130a0f04187897080db297c53286bb14cd008e011806d14c900e603c803880ef04fc0854075850222141208df880e3003400c849b034a152403a807104c20fe443a4075801a006424d85490ad209840ca868f07f2087a038c293053a38a200ac015003101be280813880db01f4543406b8d56011a004c26f0011005e3b48016806f024c01b4069809a16da01cc0390031009e013801880cf0b8400c406380820a9a02cc165004100a601480590d29017e481807b121d016607080db1a01005e20e81c1002e171402c403380660082005c625001500de045849b0c420b44161854b0ad200da02cc36f0ad61d54126817f035d0156024800d00aa188402c869c80bb1bec1f440598bbe015416183dd0d920d94115405580aa0b0c00640558d921b440e9405191460062027c5950e0101362a58018809706b400c40218a9210740104049890e0032023c62707b10106020800c808b01144eb879113a901163cf879913f1010e4b389610f3e25a2020c019020e03fc70085690a920fe42c1403b801a152421340398a96072a01ac1a3003100ae20e84850ad213542364013890a15241fb810880130ee4056815903f1001600280ef0011002e24d86a48013001c2fc816102c6002c019838701390016148828b0526207c1488247051600141e0824f001205941b3837502ce058c00981510b0a38d401586a90e0a1cc400ac1c100190026292831308b2058c0b2814f00120d9c0b083750e2500260b18985019e002400a807311f20204480401582c2058c4ff8081141100260b18a27010228fa002c2930516091c148816506ea058c1e08005103e0544194400585260a2c148802b103e0a4c148828b049e091c0b281610a3a058c053822d018e122c1288287039a053c00a813b07f2101420380050bf20cfc0048035007225fc3358c0f0b9a209a01ccbdb18e6305c5fa8bc10092017201acbff18b62f8c62a85a30cd601c2002c163000a03c416886bf006900ce005805f006500d652d8a6b1452040c537403386f20d9c00385f9044a03c2018c0ad077213e41788232800300044f7400d80020032016c02d079a01fa016c481081900a666f8da101ba33e2011c0230efa1e24533402395121e5453440218ad214c200ec0ad02050066000897c802f15bc2448051002e02f40518194802f014405e811c8003006401485fb1c0e00840008029003a005c01140218032045a000c019000200a400e804b0471006601080350f1e025c00e89bc800300a400e80190aea060c01680010996043c0188045016100c600e802d000200a42c68575021e132c200803080030064000802d0052007401980390306008a01cc1cf005b0084016801d03e600d600e8029136100c600c8146805b00840168253006a00c423980390052007420f4039805a194c27385e50df202ba018c01d008200d4018803900de00b201cc01d00721e6c1738a9300ee2b0201cc029003a2ac40c88a8a806300d4016801d006204ac035803900761e6c56380bf038500ee014801d0d8a011c5594039805a060c01480190aea02240da4031805a0074018806b00d219541ef86f90a42164c02c85df09321a72018c0350052007401c851709e600c4563879b156500c601a80ad005a0074018879b04e62a4c36f8089143100c601a802d0052007454580310112284201cc035041e1fe4056802d02ba00a400e850b0a722ae4549804300aa18ec71f8aae806b) (ReplayFast.packedGroup 5 0x4a004c005005d001e0d78005801a00240028621000d002602580670036001a002c017007e010400384051a5d00060278001000a1e144c2400580060014027800906761e7c4e24009800a1c2c19c8065004e0f343088011009e001c02189cf134226fc00e83d2800b001400183c9009e01940298007035d0016027800500220172002c0030056044c1e4804f0e16019401d8053006a01a419e800d000200144a58009012201444e786cd0be60252034c003009e26dc3cf89b080cb0174027c01b009e0194385800300450196385800d0586006c3db404f8e16013c001800d082e05da027c0030e16139c0114039805a07d400040158066005200dc02b005a194c2738305003600e42ab800d002e10746a14039809e0c1412f401980720062016c02d00aa000c032807a80cf2614032c9830f0625da016c02d00b9018e0388d2e80c3242c48187951219017600185c08027004c006405b80b6017468380db19cd017607080df19b1016e67f8da501ba338a00ccdf7003101660338018806f00dc00c405387d60062022c403003100fe0e68018807b022c00c403b85420062019c4fb003100c62b48018805715ac00c40258ada0062010c1a50031005e2a48018800f001c00040098032003433185c10012189c30a80611309001e00c800d0a92001c0b580e900620eda003c019000e01e400640078032003424e85490082001c1db83fd0c85001e00c800d002e112c01080410bf2001c2a486630a02000c2358087004a00ac04784ad008e0112012c019001a005c22580210006140406181f48043006424e80fb0835005e20280190ad200ea009ce01003100461e78026801f067c00c400b83820062004c78d0f0a2752002c0631319000e00c800d0a9209441438003000a06940d681ab001626143b4843f097a18ec0008017001e1e444b489a90012265a007c96b135600244cc400b801a003c3c2877d00020174470896b12a626ac4cc800b13d5003e4b4895111be26a44f489970017158c29f8072800b003404080710015000e00681c109e206940d68485035610747038067130a020c00080050f0a02144b48951132e27a4001839b02920e3c25386b5138e016c4dc807500a500163b68001010a00340e084850ad206ac2a4841d0026000c0c286150c4e00140b5802b08821b3403486ab02762e9c5e88b7d080e019406b8b1c800b00340e081ab000a0044007809b004900160018753001a07042b48549083a00cc7008e29000a0084355824d095d00ce006803187f20702009c00d003206ac0d281ad0026032c03b81c1004b0fe47004013803206b40d281ab001a152420e84850062)) (q (ReplayFast.packedGroup 3 0x402e400b80621aaa002c017011d0006002800108de00b4006803700b2008a000c01100360074385800b004a012400080450045000600280011b7a104c0094001800a006c00e80010e160044005800f0092008c02f803d00320a7c1ac8029006e028200ec01d00aa260200ec011005a008c00dc11500150046010800b8022003400b86250132087c005800500c606ba005c411001500460018005003600c40248895005a00cc006801d053e007c00880271301004620e801700360044018804900da00ac229805b0d56164a015c005003603cc01140278036031200ec00500c1006e00280370019004600283fd1b7a) (ReplayFast.packedGroup 1 0x3001e002400082e302fe0034026841d0016011a000c007002a0034000812902c60224002847f00ad00060008038801f))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28064 : (runProg 6 (evenMask 217) (s28064,get4 s28064 0) p28064).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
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
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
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
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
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
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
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
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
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
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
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
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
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
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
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
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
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
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1319 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1367 := (m.upC 26 0 [27, 30, 58] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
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
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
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
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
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
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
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
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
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
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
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
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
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
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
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
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2753 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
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
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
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
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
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
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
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
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3053 := (m.upC 59 0 [58, 57, 63] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3057 := (m.upC 59 0 [58, 63, 51] (by decide))
  have Z3058 := (m.upC 59 0 [58, 63, 43] (by decide))
  have Z3059 := (m.upC 59 0 [58, 63, 27] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3065 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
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
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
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
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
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
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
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
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3853 := (m.bitC 58 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z4057 := (m.poolC true [11, 19] [16] 0 0 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4059 := (m.poolC true [11, 19] [32] 0 0 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5875 := (m.poolC false [3] [12, 60] 1 0 (by decide))
  have Z5879 := (m.poolC false [5] [12, 60] 1 0 (by decide))
  have Z5907 := (m.poolC false [23] [12, 60] 1 0 (by decide))
  have Z5935 := (m.poolC false [53] [12, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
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
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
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
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 57] [12] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 58] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6369 := (m.poolC false [17, 39] [12] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6371 := (m.poolC false [17, 39] [60] 0 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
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
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6451 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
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
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [27, 57] [12] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 58] [12] 1 0 (by decide))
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
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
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
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [43, 58] [12] 1 0 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6681 := (m.poolC false [53, 58] [12] 0 0 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6683 := (m.poolC false [53, 58] [60] 0 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 58] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 10, 53] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 58] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  intro h12 h20 h36 h64 h76 h80 h84 h99 h103
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := posOk (f:=f) (i:=99) ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mpr h99)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u29 := Z1466
  have u93 := Z1467
  have u35 := (R u99 Z1765 99)
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u128 := (R u64 Z3264 64)
  have u17 := (R (R (R (R Z4057 u12 12) u20 20) u76 76) u84 84)
  have u81 := (R (R (R (R Z4058 u12 12) u20 20) u76 76) u84 84)
  have u33 := (R (R (R (R Z4059 u12 12) u20 20) u76 76) u84 84)
  have u97 := (R (R (R (R Z4060 u12 12) u20 20) u76 76) u84 84)
  have u100 := (R (R (R (R (R Z4942 u12 12) u20 20) u36 36) u76 76) u84 84)
  have u107 := (R u103 (R u100 (R u99 Z1796 99) 100) 103)
  have u115 := (R u103 (R u100 (R u99 Z1797 99) 100) 103)
  have u67 := (R u103 (R u100 (R u99 Z1798 99) 100) 103)
  have u43 := (R (R (R (R (R Z4946 u12 12) u20 20) u76 76) u84 84) u107 107)
  have good : Claims4 f s28064 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3495,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1116,Z5059,Z1116,Z1116⟩,⟨(R u100 (R u99 Z1850 99) 100),Z6408,(R u100 (R u99 Z1850 99) 100),(R u100 (R u99 Z1850 99) 100)⟩,Z2748⟩,⟨⟨Z270,Z3761,Z270,Z270⟩,⟨(R Z1222 u20 20),(R (R Z5413 u20 20) u84 84),(R Z1222 u20 20),(R Z1222 u20 20)⟩,⟨(R Z2056 u36 36),Z6604,(R Z2056 u36 36),(R Z2056 u36 36)⟩,Z2856⟩,⟨⟨(R u80 Z394 80),(R (R Z4787 u20 20) u84 84),(R u80 Z394 80),(R u80 Z394 80)⟩,⟨Z1362,Z5867,Z1362,Z1362⟩,⟨(R u100 Z2285 100),Z6984,(R u100 Z2285 100),(R u100 Z2285 100)⟩,(R (R Z3046 u107 107) u115 115)⟩,⟨⟨Z722,(R (R (R (R Z4949 u12 12) u20 20) u76 76) u84 84),Z722,Z722⟩,⟨Z1500,Z6120,Z1500,Z1500⟩,⟨(R u80 Z2479 80),Z7381,(R u80 Z2479 80),(R u80 Z2479 80)⟩,(R u64 Z3267 64)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3546,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1141,Z5175,Z1141,Z1141⟩,⟨(R u109 Z1906 109),Z6444,(R u109 Z1906 109),(R u109 Z1906 109)⟩,Z2774⟩,⟨⟨Z297,Z3821,Z297,Z297⟩,⟨(R Z1249 u84 84),Z5503,(R Z1249 u84 84),(R Z1249 u84 84)⟩,⟨(R u100 Z2073 100),Z6640,(R u100 Z2073 100),(R u100 Z2073 100)⟩,(R Z2890 u128 128)⟩,⟨⟨Z465,Z4836,Z465,Z465⟩,⟨Z1401,Z5978,Z1401,Z1401⟩,⟨(R u109 Z2319 109),Z7058,(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3066⟩,⟨⟨(R u80 Z811 80),(R (R Z4968 u12 12) u76 76),(R u80 Z811 80),(R u80 Z811 80)⟩,⟨(R u93 Z1533 93),Z6160,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u49 Z2525 49),Z7635,(R u49 Z2525 49),(R u49 Z2525 49)⟩,(R u64 Z3283 64)⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3596,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1175,(R (R Z5316 u20 20) u84 84),Z1175,Z1175⟩,⟨Z1957,Z6482,Z1957,Z1957⟩,Z2805⟩,⟨⟨(R u103 Z335 103),Z3881,(R u103 Z335 103),(R u103 Z335 103)⟩,⟨Z1309,Z5623,Z1309,Z1309⟩,⟨Z2158,Z6682,Z2158,Z2158⟩,Z2967⟩,⟨⟨(R Z511 u76 76),(R (R (R (R Z4905 u12 12) u20 20) u76 76) u84 84),(R Z511 u76 76),(R Z511 u76 76)⟩,⟨(R (R Z1437 u12 12) u20 20),Z6014,(R (R Z1437 u12 12) u20 20),(R (R Z1437 u12 12) u20 20)⟩,⟨(R u45 Z2337 45),Z7102,(R u45 Z2337 45),(R u45 Z2337 45)⟩,(R Z3100 u128 128)⟩,⟨⟨(R (R Z904 u17 17) u20 20),(R (R Z4993 u12 12) u76 76),(R (R Z904 u17 17) u20 20),(R (R Z904 u17 17) u20 20)⟩,⟨(R u93 Z1581 93),Z6218,(R u93 Z1581 93),(R u93 Z1581 93)⟩,(R u113 Z2557 113),Z3352⟩⟩,⟨⟨⟨(R u1 Z206 1),Z3696,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1196,(R (R Z5368 u20 20) u84 84),Z1196,Z1196⟩,⟨(R u103 (R u99 Z2010 99) 103),Z6526,(R u103 (R u99 Z2010 99) 103),(R u103 (R u99 Z2010 99) 103)⟩,(R Z2835 u115 115)⟩,⟨⟨Z372,(R (R Z4749 u12 12) u76 76),Z372,Z372⟩,⟨Z1343,Z5746,Z1343,Z1343⟩,⟨Z2186,Z6821,Z2186,Z2186⟩,Z2993⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R (R Z4926 u12 12) u76 76),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u93 Z1484 93),Z6064,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u45 Z2386 45),Z7150,(R u45 Z2386 45),(R u45 Z2386 45)⟩,Z3202⟩,⟨⟨(R Z962 u17 17),(R (R Z5026 u12 12) u76 76),(R Z962 u17 17),(R Z962 u17 17)⟩,⟨(R Z1654 u128 128),Z6354,(R Z1654 u128 128),(R Z1654 u128 128)⟩,(R u100 Z2666 100),Z3417⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3501,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1120,(R (R Z5076 u20 20) u84 84),Z1120,Z1120⟩,⟨(R u100 (R u99 Z1854 99) 100),Z6420,(R u100 (R u99 Z1854 99) 100),(R u100 (R u99 Z1854 99) 100)⟩,Z2755⟩,⟨⟨Z282,Z3767,Z282,Z282⟩,⟨(R Z1227 u20 20),(R (R Z5417 u20 20) u84 84),(R Z1227 u20 20),(R Z1227 u20 20)⟩,⟨(R u103 Z2060 103),Z6612,(R u103 Z2060 103),(R u103 Z2060 103)⟩,(R u64 Z2860 64)⟩,⟨⟨Z402,(R (R Z4795 u20 20) u84 84),Z402,Z402⟩,⟨Z1370,Z5875,Z1370,Z1370⟩,⟨(R u45 Z2299 45),Z7014,(R u45 Z2299 45),(R u45 Z2299 45)⟩,(R (R Z3051 u107 107) u115 115)⟩,⟨⟨(R Z745 u16 16),(R (R Z4953 u12 12) u76 76),(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u29 Z1504 29),Z6132,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u49 Z2492 49),Z7514,(R u49 Z2492 49),(R u49 Z2492 49)⟩,(R u64 Z3271 64)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3566,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1145,(R (R Z5199 u20 20) u84 84),Z1145,Z1145⟩,⟨Z1925,Z6454,Z1925,Z1925⟩,Z2778⟩,⟨⟨Z303,Z3843,Z303,Z303⟩,⟨(R Z1253 u84 84),Z5541,(R Z1253 u84 84),(R Z1253 u84 84)⟩,⟨(R u109 Z2115 109),Z6654,(R u109 Z2115 109),(R u109 Z2115 109)⟩,(R u113 Z2921 113)⟩,⟨⟨(R Z480 u12 12),Z4856,(R Z480 u12 12),(R Z480 u12 12)⟩,⟨Z1407,Z5986,Z1407,Z1407⟩,⟨(R u109 Z2323 109),Z7063,(R u109 Z2323 109),(R u109 Z2323 109)⟩,(R u64 Z3071 64)⟩,⟨⟨(R u80 Z818 80),(R (R Z4976 u12 12) u76 76),(R u80 Z818 80),(R u80 Z818 80)⟩,⟨Z1553,Z6178,Z1553,Z1553⟩,⟨(R u49 Z2529 49),Z7680,(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3318⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3617,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1181,(R (R Z5325 u20 20) u84 84),Z1181,Z1181⟩,⟨Z1968,Z6494,Z1968,Z1968⟩,(R Z2812 u39 39)⟩,⟨⟨(R u103 Z346 103),(R (R Z4733 u12 12) u76 76),(R u103 Z346 103),(R u103 Z346 103)⟩,⟨Z1319,Z5637,Z1319,Z1319⟩,⟨Z2170,Z6692,Z2170,Z2170⟩,Z2973⟩,⟨⟨(R u43 Z531 43),(R (R Z4909 u12 12) u76 76),(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1443,Z6022,Z1443,Z1443⟩,⟨(R u109 Z2357 109),Z7108,(R u109 Z2357 109),(R u109 Z2357 109)⟩,(R Z3104 u128 128)⟩,⟨⟨Z927,(R (R Z5000 u12 12) u76 76),Z927,Z927⟩,⟨(R u93 Z1592 93),Z6246,(R u93 Z1592 93),(R u93 Z1592 93)⟩,(R u49 Z2579 49),Z3359⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3716,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1200,(R (R Z5372 u20 20) u84 84),Z1200,Z1200⟩,⟨(R u103 (R u99 Z2021 99) 103),Z6544,(R u103 (R u99 Z2021 99) 103),(R u103 (R u99 Z2021 99) 103)⟩,Z2844⟩,⟨⟨(R u80 Z381 80),Z4755,(R u80 Z381 80),(R u80 Z381 80)⟩,⟨Z1348,Z5750,Z1348,Z1348⟩,⟨(R u43 Z2196 43),Z6876,(R u43 Z2196 43),(R u43 Z2196 43)⟩,Z2997⟩,⟨⟨Z671,(R (R Z4934 u12 12) u76 76),Z671,Z671⟩,⟨(R u93 Z1488 93),Z6076,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 (R u103 Z2410 103) 109),Z7312,(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,(R Z3208 u128 128)⟩,⟨⟨(R u29 Z1044 29),(R (R Z5039 u12 12) u76 76),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R (R Z1735 u33 33) u36 36),Z6370,(R (R Z1735 u33 33) u36 36),(R (R Z1735 u33 33) u36 36)⟩,Z2681,Z3454⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3528,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1131,Z5116,Z1131,Z1131⟩,⟨(R u100 Z1858 100),Z6428,(R u100 Z1858 100),(R u100 Z1858 100)⟩,Z2763⟩,⟨⟨Z288,Z3794,Z288,Z288⟩,⟨Z1235,Z5440,Z1235,Z1235⟩,⟨(R u103 Z2064 103),Z6620,(R u103 Z2064 103),(R u103 Z2064 103)⟩,Z2872⟩,⟨⟨Z429,Z4799,Z429,Z429⟩,⟨Z1383,Z5954,Z1383,Z1383⟩,⟨(R u45 Z2307 45),Z7029,(R u45 Z2307 45),(R u45 Z2307 45)⟩,(R u64 Z3057 64)⟩,⟨⟨(R u80 Z756 80),(R (R Z4959 u12 12) u76 76),(R u80 Z756 80),(R u80 Z756 80)⟩,⟨(R u29 Z1509 29),Z6144,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u49 (R (R Z2505 u17 17) u33 33) 49),Z7541,(R u49 (R (R Z2505 u17 17) u33 33) 49),(R u49 (R (R Z2505 u17 17) u33 33) 49)⟩,(R u64 Z3275 64)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3582,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1155,Z5240,Z1155,Z1155⟩,⟨Z1936,Z6466,Z1936,Z1936⟩,Z2782⟩,⟨⟨Z317,Z3860,Z317,Z317⟩,⟨(R u29 Z1261 29),Z5599,(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨Z2136,Z6662,Z2136,Z2136⟩,(R u113 Z2934 113)⟩,⟨⟨Z492,Z4875,Z492,Z492⟩,⟨Z1411,Z5998,Z1411,Z1411⟩,⟨(R u109 Z2328 109),Z7083,(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3081⟩,⟨⟨(R u80 (R Z825 u76 76) 80),(R (R Z4980 u12 12) u76 76),(R u80 (R Z825 u76 76) 80),(R u80 (R Z825 u76 76) 80)⟩,⟨(R u29 Z1557 29),Z6188,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u113 Z2549 113),Z7797,(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3324⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),Z3633,(R (R Z164 u20 20) u36 36),(R (R Z164 u20 20) u36 36)⟩,⟨Z1186,(R (R Z5338 u20 20) u84 84),Z1186,Z1186⟩,⟨Z1973,Z6506,Z1973,Z1973⟩,Z2817⟩,⟨⟨Z356,(R (R Z4737 u12 12) u76 76),Z356,Z356⟩,⟨Z1324,Z5650,Z1324,Z1324⟩,⟨Z2177,Z6719,Z2177,Z2177⟩,Z2983⟩,⟨⟨(R (R (R Z560 u67 67) u76 76) u107 107),(R (R Z4918 u12 12) u76 76),(R (R (R Z560 u67 67) u76 76) u107 107),(R (R (R Z560 u67 67) u76 76) u107 107)⟩,⟨(R Z1461 u84 84),Z6038,(R Z1461 u84 84),(R Z1461 u84 84)⟩,⟨(R u109 Z2361 109),Z7113,(R u109 Z2361 109),(R u109 Z2361 109)⟩,(R u45 (R u29 Z3125 29) 45)⟩,⟨⟨(R (R Z932 u81 81) u84 84),(R (R Z5007 u12 12) u76 76),(R (R Z932 u81 81) u84 84),(R (R Z932 u81 81) u84 84)⟩,⟨Z1606,Z6262,Z1606,Z1606⟩,Z2628,Z3385⟩⟩,⟨⟨⟨Z251,Z3729,Z251,Z251⟩,⟨Z1205,(R (R Z5388 u20 20) u84 84),Z1205,Z1205⟩,⟨Z2044,Z6552,Z2044,Z2044⟩,(R u64 Z2848 64)⟩,⟨⟨Z385,Z4764,Z385,Z385⟩,⟨Z1353,Z5799,Z1353,Z1353⟩,⟨Z2242,Z6907,Z2242,Z2242⟩,Z3006⟩,⟨⟨(R Z694 u16 16),(R (R (R (R Z4938 u12 12) u20 20) u76 76) u84 84),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u93 Z1492 93),Z6084,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 (R u103 Z2423 103) 109),Z7333,(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩,Z3237⟩,⟨⟨(R u93 Z1083 93),(R (R Z5049 u12 12) u76 76),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1755,Z6378,Z1755,Z1755⟩,(R u113 Z2714 113),Z3460⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3538,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1135,Z5125,Z1135,Z1135⟩,⟨(R u100 Z1864 100),Z6436,(R u100 Z1864 100),(R u100 Z1864 100)⟩,Z2770⟩,⟨⟨Z293,Z3800,Z293,Z293⟩,⟨Z1242,Z5476,Z1242,Z1242⟩,⟨(R u100 Z2068 100),Z6632,(R u100 Z2068 100),(R u100 Z2068 100)⟩,Z2882⟩,⟨⟨(R u65 Z446 65),Z4827,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1394,Z5962,Z1394,Z1394⟩,⟨(R u109 Z2315 109),Z7054,(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3061⟩,⟨⟨Z776,(R (R Z4964 u12 12) u76 76),Z776,Z776⟩,⟨(R u93 Z1529 93),Z6152,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u115 115),Z7553,(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u115 115),(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u115 115)⟩,(R u64 Z3279 64)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3591,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1167,Z5307,Z1167,Z1167⟩,⟨Z1943,Z6474,Z1943,Z1943⟩,Z2786⟩,⟨⟨(R Z326 u39 39),Z3874,(R Z326 u39 39),(R Z326 u39 39)⟩,⟨(R u93 Z1287 93),Z5606,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2151,Z6676,Z2151,Z2151⟩,Z2953⟩,⟨⟨(R Z507 u76 76),Z4898,(R Z507 u76 76),(R Z507 u76 76)⟩,⟨Z1417,Z6006,Z1417,Z1417⟩,⟨(R u45 Z2332 45),Z7097,(R u45 Z2332 45),(R u45 Z2332 45)⟩,Z3088⟩,⟨⟨(R u80 (R Z829 u76 76) 80),(R (R Z4988 u12 12) u76 76),(R u80 (R Z829 u76 76) 80),(R u80 (R Z829 u76 76) 80)⟩,⟨(R u29 Z1567 29),Z6204,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u113 Z2553 113),Z7844,(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3333⟩⟩,⟨⟨⟨(R u100 Z180 100),Z3641,(R u100 Z180 100),(R u100 Z180 100)⟩,⟨Z1192,(R (R Z5351 u20 20) u84 84),Z1192,Z1192⟩,⟨(R u103 (R u99 Z2004 99) 103),Z6516,(R u103 (R u99 Z2004 99) 103),(R u103 (R u99 Z2004 99) 103)⟩,(R u103 Z2827 103)⟩,⟨⟨Z363,(R (R Z4742 u12 12) u76 76),Z363,Z363⟩,⟨Z1335,Z5736,Z1335,Z1335⟩,⟨Z2182,Z6728,Z2182,Z2182⟩,Z2988⟩,⟨⟨Z618,(R (R Z4922 u12 12) u76 76),Z618,Z618⟩,⟨(R (R Z1465 u76 76) u84 84),Z6054,(R (R Z1465 u76 76) u84 84),(R (R Z1465 u76 76) u84 84)⟩,⟨(R u109 Z2365 109),Z7129,(R u109 Z2365 109),(R u109 Z2365 109)⟩,(R u109 (R u93 Z3151 93) 109)⟩,⟨⟨(R (R Z957 u17 17) u20 20),(R (R Z5011 u12 12) u76 76),(R (R Z957 u17 17) u20 20),(R (R Z957 u17 17) u20 20)⟩,⟨Z1643,Z6276,Z1643,Z1643⟩,(R (R Z2652 u20 20) u36 36),Z3395⟩⟩,⟨⟨⟨Z266,Z3741,Z266,Z266⟩,⟨Z1215,(R (R Z5402 u20 20) u84 84),Z1215,Z1215⟩,⟨(R (R Z2051 u36 36) u39 39),Z6560,(R (R Z2051 u36 36) u39 39),(R (R Z2051 u36 36) u39 39)⟩,Z2852⟩,⟨⟨Z389,(R (R Z4768 u20 20) u84 84),Z389,Z389⟩,⟨Z1357,Z5863,Z1357,Z1357⟩,⟨(R (R Z2268 u12 12) u36 36),Z6971,(R (R Z2268 u12 12) u36 36),(R (R Z2268 u12 12) u36 36)⟩,Z3026⟩,⟨⟨(R u80 Z710 80),(R (R (R (R Z4943 u12 12) u20 20) u76 76) u84 84),(R u80 Z710 80),(R u80 Z710 80)⟩,⟨(R u93 Z1496 93),Z6094,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R Z2457 u16 16),Z7339,(R Z2457 u16 16),(R Z2457 u16 16)⟩,(R Z3261 u128 128)⟩,⟨⟨Z1107,(R (R Z5054 u12 12) u76 76),Z1107,Z1107⟩,⟨(R u100 (R u99 Z1846 99) 100),Z6394,(R u100 (R u99 Z1846 99) 100),(R u100 (R u99 Z1846 99) 100)⟩,Z2734,Z3465⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3496,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1117,Z5060,Z1117,Z1117⟩,⟨(R u100 (R u99 Z1851 99) 100),Z6410,(R u100 (R u99 Z1851 99) 100),(R u100 (R u99 Z1851 99) 100)⟩,Z2750⟩,⟨⟨Z275,Z3762,Z275,Z275⟩,⟨(R Z1223 u20 20),(R (R Z5414 u20 20) u84 84),(R Z1223 u20 20),(R Z1223 u20 20)⟩,⟨(R u103 (R u100 Z2057 100) 103),Z6606,(R u103 (R u100 Z2057 100) 103),(R u103 (R u100 Z2057 100) 103)⟩,(R u64 Z2857 64)⟩,⟨⟨(R u80 Z396 80),(R (R Z4788 u20 20) u84 84),(R u80 Z396 80),(R u80 Z396 80)⟩,⟨Z1367,Z5869,Z1367,Z1367⟩,⟨(R (R Z2291 u76 76) u107 107),Z7011,(R (R Z2291 u76 76) u107 107),(R (R Z2291 u76 76) u107 107)⟩,(R Z3047 u115 115)⟩,⟨⟨Z724,(R (R (R (R Z4950 u12 12) u20 20) u76 76) u84 84),Z724,Z724⟩,⟨(R u29 Z1501 29),Z6122,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R Z2482 u128 128),Z7390,(R Z2482 u128 128),(R Z2482 u128 128)⟩,(R u64 Z3268 64)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3547,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1142,Z5183,Z1142,Z1142⟩,⟨(R u109 (R u103 Z1911 103) 109),Z6450,(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,Z2775⟩,⟨⟨Z298,Z3823,Z298,Z298⟩,⟨(R Z1250 u84 84),Z5528,(R Z1250 u84 84),(R Z1250 u84 84)⟩,⟨(R u100 Z2075 100),Z6644,(R u100 Z2075 100),(R u100 Z2075 100)⟩,(R Z2891 u128 128)⟩,⟨⟨Z466,Z4837,Z466,Z466⟩,⟨Z1403,Z5980,Z1403,Z1403⟩,⟨(R u109 Z2320 109),Z7060,(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z3067⟩,⟨⟨(R u80 Z812 80),(R (R Z4970 u12 12) u76 76),(R u80 Z812 80),(R u80 Z812 80)⟩,⟨(R u93 Z1534 93),Z6162,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u49 Z2526 49),Z7663,(R u49 Z2526 49),(R u49 Z2526 49)⟩,(R u64 Z3284 64)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3613,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1177,(R (R Z5318 u20 20) u84 84),Z1177,Z1177⟩,⟨Z1962,Z6484,Z1962,Z1962⟩,(R Z2808 u39 39)⟩,⟨⟨(R u103 Z336 103),Z3882,(R u103 Z336 103),(R u103 Z336 103)⟩,⟨Z1310,Z5634,Z1310,Z1310⟩,⟨Z2159,Z6683,Z2159,Z2159⟩,Z2968⟩,⟨⟨Z512,(R (R Z4906 u12 12) u76 76),Z512,Z512⟩,⟨(R (R Z1438 u12 12) u20 20),Z6016,(R (R Z1438 u12 12) u20 20),(R (R Z1438 u12 12) u20 20)⟩,⟨(R u45 Z2338 45),Z7103,(R u45 Z2338 45),(R u45 Z2338 45)⟩,(R Z3101 u128 128)⟩,⟨⟨(R (R Z906 u17 17) u20 20),(R (R Z4995 u12 12) u76 76),(R (R Z906 u17 17) u20 20),(R (R Z906 u17 17) u20 20)⟩,⟨(R u93 Z1582 93),Z6222,(R u93 Z1582 93),(R u93 Z1582 93)⟩,(R u113 Z2558 113),Z3353⟩⟩,⟨⟨⟨(R u1 Z207 1),Z3708,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨Z1197,(R (R Z5369 u20 20) u84 84),Z1197,Z1197⟩,⟨(R u103 Z2013 103),Z6538,(R u103 Z2013 103),(R u103 Z2013 103)⟩,Z2840⟩,⟨⟨(R Z377 u16 16),(R (R Z4750 u12 12) u76 76),(R Z377 u16 16),(R Z377 u16 16)⟩,⟨Z1344,Z5747,Z1344,Z1344⟩,⟨Z2187,Z6826,Z2187,Z2187⟩,Z2994⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R (R Z4928 u12 12) u76 76),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1485 93),Z6070,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u45 (R u43 Z2394 43) 45),Z7165,(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,(R Z3205 u128 128)⟩,⟨⟨(R (R (R (R Z985 u67 67) u81 81) u84 84) u115 115),(R (R Z5027 u12 12) u76 76),(R (R (R (R Z985 u67 67) u81 81) u84 84) u115 115),(R (R (R (R Z985 u67 67) u81 81) u84 84) u115 115)⟩,⟨Z1712,Z6358,Z1712,Z1712⟩,(R u100 Z2668 100),Z3422⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),Z3505,(R (R (R u1 Z18 1) u17 17) u33 33),(R (R (R u1 Z18 1) u17 17) u33 33)⟩,⟨Z1121,(R (R Z5079 u20 20) u84 84),Z1121,Z1121⟩,⟨(R u100 Z1855 100),Z6422,(R u100 Z1855 100),(R u100 Z1855 100)⟩,Z2756⟩,⟨⟨Z285,Z3773,Z285,Z285⟩,⟨Z1229,Z5432,Z1229,Z1229⟩,⟨(R u103 (R u100 Z2061 100) 103),Z6614,(R u103 (R u100 Z2061 100) 103),(R u103 (R u100 Z2061 100) 103)⟩,Z2867⟩,⟨⟨Z406,(R (R Z4796 u20 20) u84 84),Z406,Z406⟩,⟨Z1374,Z5879,Z1374,Z1374⟩,⟨(R u45 Z2300 45),Z7017,(R u45 Z2300 45),(R u45 Z2300 45)⟩,Z3052⟩,⟨⟨(R Z747 u16 16),(R (R Z4954 u12 12) u76 76),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u29 Z1505 29),Z6138,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u49 Z2495 49),Z7523,(R u49 Z2495 49),(R u49 Z2495 49)⟩,(R u64 Z3272 64)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3574,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1147,Z5209,Z1147,Z1147⟩,⟨Z1928,Z6456,Z1928,Z1928⟩,Z2779⟩,⟨⟨Z306,Z3853,Z306,Z306⟩,⟨Z1254,Z5591,Z1254,Z1254⟩,⟨(R u109 Z2116 109),Z6656,(R u109 Z2116 109),(R u109 Z2116 109)⟩,(R u113 Z2927 113)⟩,⟨⟨(R Z481 u12 12),Z4858,(R Z481 u12 12),(R Z481 u12 12)⟩,⟨Z1408,Z5988,Z1408,Z1408⟩,⟨(R u109 Z2324 109),Z7064,(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3072⟩,⟨⟨(R u80 Z819 80),(R (R Z4977 u12 12) u76 76),(R u80 Z819 80),(R u80 Z819 80)⟩,⟨(R u29 Z1554 29),Z6182,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u49 Z2530 49),Z7705,(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3319⟩⟩,⟨⟨⟨Z141,Z3618,Z141,Z141⟩,⟨Z1182,(R (R Z5329 u20 20) u84 84),Z1182,Z1182⟩,⟨Z1969,Z6496,Z1969,Z1969⟩,(R Z2813 u39 39)⟩,⟨⟨(R Z347 u67 67),(R (R Z4734 u12 12) u76 76),(R Z347 u67 67),(R Z347 u67 67)⟩,⟨Z1321,Z5647,Z1321,Z1321⟩,⟨Z2171,Z6694,Z2171,Z2171⟩,Z2976⟩,⟨⟨(R Z533 u12 12),(R (R Z4910 u12 12) u76 76),(R Z533 u12 12),(R Z533 u12 12)⟩,⟨Z1446,Z6024,Z1446,Z1446⟩,⟨(R u109 Z2358 109),Z7110,(R u109 Z2358 109),(R u109 Z2358 109)⟩,(R u45 (R u29 Z3115 29) 45)⟩,⟨⟨Z928,(R (R Z5001 u12 12) u76 76),Z928,Z928⟩,⟨(R u93 Z1593 93),Z6248,(R u93 Z1593 93),(R u93 Z1593 93)⟩,(R u49 Z2586 49),Z3373⟩⟩,⟨⟨⟨(R u65 Z232 65),Z3719,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1201,(R (R Z5383 u20 20) u84 84),Z1201,Z1201⟩,⟨(R u103 (R u99 Z2022 99) 103),Z6546,(R u103 (R u99 Z2022 99) 103),(R u103 (R u99 Z2022 99) 103)⟩,(R u64 Z2845 64)⟩,⟨⟨Z382,Z4757,Z382,Z382⟩,⟨Z1349,Z5751,Z1349,Z1349⟩,⟨(R u43 Z2199 43),Z6889,(R u43 Z2199 43),(R u43 Z2199 43)⟩,Z2998⟩,⟨⟨Z688,(R (R Z4935 u12 12) u76 76),Z688,Z688⟩,⟨(R u93 Z1489 93),Z6078,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2411 109),Z7320,(R u109 Z2411 109),(R u109 Z2411 109)⟩,Z3209⟩,⟨⟨(R u93 Z1070 93),(R (R Z5040 u12 12) u76 76),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R (R Z1736 u33 33) u36 36),Z6371,(R (R Z1736 u33 33) u36 36),(R (R Z1736 u33 33) u36 36)⟩,(R u49 Z2682 49),Z3455⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u81 81) u97 97),Z3531,(R (R (R (R u65 Z34 65) u67 67) u81 81) u97 97),(R (R (R (R u65 Z34 65) u67 67) u81 81) u97 97)⟩,⟨Z1132,Z5118,Z1132,Z1132⟩,⟨(R u100 Z1859 100),Z6430,(R u100 Z1859 100),(R u100 Z1859 100)⟩,Z2764⟩,⟨⟨Z289,Z3795,Z289,Z289⟩,⟨Z1236,Z5441,Z1236,Z1236⟩,⟨(R u103 Z2065 103),Z6622,(R u103 Z2065 103),(R u103 Z2065 103)⟩,Z2873⟩,⟨⟨(R u65 Z434 65),Z4800,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1386,Z5956,Z1386,Z1386⟩,⟨(R u45 Z2312 45),Z7040,(R u45 Z2312 45),(R u45 Z2312 45)⟩,(R u64 Z3058 64)⟩,⟨⟨(R u80 Z757 80),(R (R Z4961 u12 12) u76 76),(R u80 Z757 80),(R u80 Z757 80)⟩,⟨(R u29 Z1510 29),Z6146,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u113 Z2507 113),Z7542,(R u113 Z2507 113),(R u113 Z2507 113)⟩,(R u64 Z3276 64)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3585,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1158,Z5243,Z1158,Z1158⟩,⟨Z1937,Z6468,Z1937,Z1937⟩,Z2783⟩,⟨⟨Z321,Z3861,Z321,Z321⟩,⟨(R u29 Z1266 29),Z5601,(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨Z2138,Z6664,Z2138,Z2138⟩,Z2942⟩,⟨⟨Z503,Z4888,Z503,Z503⟩,⟨Z1412,Z6000,Z1412,Z1412⟩,⟨Z2329,Z7087,Z2329,Z2329⟩,Z3082⟩,⟨⟨(R u80 (R Z826 u76 76) 80),(R (R Z4982 u12 12) u76 76),(R u80 (R Z826 u76 76) 80),(R u80 (R Z826 u76 76) 80)⟩,⟨(R u29 Z1564 29),Z6194,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u113 Z2550 113),Z7810,(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3325⟩⟩,⟨⟨⟨(R (R (R Z165 u12 12) u20 20) u36 36),Z3635,(R (R (R Z165 u12 12) u20 20) u36 36),(R (R (R Z165 u12 12) u20 20) u36 36)⟩,⟨Z1187,(R (R Z5339 u20 20) u84 84),Z1187,Z1187⟩,⟨Z1974,Z6508,Z1974,Z1974⟩,(R u103 Z2821 103)⟩,⟨⟨Z357,(R (R Z4738 u12 12) u76 76),Z357,Z357⟩,⟨Z1327,Z5704,Z1327,Z1327⟩,⟨Z2178,Z6720,Z2178,Z2178⟩,Z2984⟩,⟨⟨(R (R (R Z562 u67 67) u76 76) u107 107),(R (R Z4919 u12 12) u76 76),(R (R (R Z562 u67 67) u76 76) u107 107),(R (R (R Z562 u67 67) u76 76) u107 107)⟩,⟨(R Z1462 u76 76),Z6046,(R Z1462 u76 76),(R Z1462 u76 76)⟩,⟨(R u109 Z2362 109),Z7115,(R u109 Z2362 109),(R u109 Z2362 109)⟩,(R u109 (R u93 Z3141 93) 109)⟩,⟨⟨(R (R Z933 u81 81) u84 84),(R (R Z5008 u12 12) u76 76),(R (R Z933 u81 81) u84 84),(R (R Z933 u81 81) u84 84)⟩,⟨(R u64 Z1624 64),Z6264,(R u64 Z1624 64),(R u64 Z1624 64)⟩,(R Z2649 u36 36),Z3390⟩⟩,⟨⟨⟨Z261,Z3733,Z261,Z261⟩,⟨Z1209,(R (R Z5389 u20 20) u84 84),Z1209,Z1209⟩,⟨Z2045,Z6554,Z2045,Z2045⟩,(R u64 Z2849 64)⟩,⟨⟨Z386,Z4765,Z386,Z386⟩,⟨Z1354,Z5800,Z1354,Z1354⟩,⟨(R u43 Z2243 43),Z6909,(R u43 Z2243 43),(R u43 Z2243 43)⟩,(R u43 Z3009 43)⟩,⟨⟨(R Z695 u16 16),(R (R (R (R Z4939 u12 12) u20 20) u76 76) u84 84),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u93 Z1493 93),Z6086,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2424 109),Z7335,(R u109 Z2424 109),(R u109 Z2424 109)⟩,(R Z3258 u128 128)⟩,⟨⟨(R Z1091 u81 81),(R (R Z5051 u12 12) u76 76),(R Z1091 u81 81),(R Z1091 u81 81)⟩,⟨Z1756,Z6382,Z1756,Z1756⟩,(R u113 Z2719 113),Z3462⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3540,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1137,Z5126,Z1137,Z1137⟩,⟨(R u100 Z1870 100),Z6438,(R u100 Z1870 100),(R u100 Z1870 100)⟩,Z2771⟩,⟨⟨Z294,Z3811,Z294,Z294⟩,⟨Z1243,Z5477,Z1243,Z1243⟩,⟨Z2070,Z6634,Z2070,Z2070⟩,Z2885⟩,⟨⟨(R u65 Z447 65),Z4829,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1395,Z5964,Z1395,Z1395⟩,⟨(R u109 Z2316 109),Z7055,(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3062⟩,⟨⟨(R u80 Z805 80),(R (R Z4965 u12 12) u76 76),(R u80 Z805 80),(R u80 Z805 80)⟩,⟨(R u93 Z1530 93),Z6154,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨Z2522,Z7559,Z2522,Z2522⟩,(R u64 Z3280 64)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3593,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1169,Z5311,Z1169,Z1169⟩,⟨Z1947,Z6476,Z1947,Z1947⟩,Z2787⟩,⟨⟨Z329,Z3875,Z329,Z329⟩,⟨(R u93 Z1292 93),Z5607,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2154,Z6678,Z2154,Z2154⟩,Z2958⟩,⟨⟨(R Z508 u76 76),Z4900,(R Z508 u76 76),(R Z508 u76 76)⟩,⟨Z1420,Z6008,Z1420,Z1420⟩,⟨(R u45 Z2333 45),Z7099,(R u45 Z2333 45),(R u45 Z2333 45)⟩,Z3093⟩,⟨⟨Z883,(R (R Z4989 u12 12) u76 76),Z883,Z883⟩,⟨(R u29 Z1568 29),Z6210,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u113 Z2554 113),Z7846,(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3335⟩⟩,⟨⟨⟨(R (R (R Z188 u67 67) u76 76) u84 84),Z3672,(R (R (R Z188 u67 67) u76 76) u84 84),(R (R (R Z188 u67 67) u76 76) u84 84)⟩,⟨Z1193,(R (R Z5354 u20 20) u84 84),Z1193,Z1193⟩,⟨(R u103 Z2006 103),Z6518,(R u103 Z2006 103),(R u103 Z2006 103)⟩,Z2828⟩,⟨⟨Z365,(R (R Z4744 u12 12) u76 76),Z365,Z365⟩,⟨Z1336,Z5743,Z1336,Z1336⟩,⟨Z2183,Z6736,Z2183,Z2183⟩,Z2989⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R (R Z4923 u12 12) u76 76),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u29 Z1470 29),Z6056,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨Z2382,Z7145,Z2382,Z2382⟩,Z3158⟩,⟨⟨(R (R Z958 u17 17) u20 20),(R (R Z5022 u12 12) u76 76),(R (R Z958 u17 17) u20 20),(R (R Z958 u17 17) u20 20)⟩,⟨(R u80 Z1644 80),Z6278,(R u80 Z1644 80),(R u80 Z1644 80)⟩,(R (R Z2653 u20 20) u36 36),Z3401⟩⟩,⟨⟨⟨Z267,Z3756,Z267,Z267⟩,⟨Z1216,(R (R Z5410 u20 20) u84 84),Z1216,Z1216⟩,⟨(R (R Z2053 u36 36) u39 39),Z6562,(R (R Z2053 u36 36) u39 39),(R (R Z2053 u36 36) u39 39)⟩,Z2853⟩,⟨⟨(R u80 Z390 80),(R (R Z4784 u20 20) u84 84),(R u80 Z390 80),(R u80 Z390 80)⟩,⟨Z1358,Z5864,Z1358,Z1358⟩,⟨(R u100 Z2279 100),Z6974,(R u100 Z2279 100),(R u100 Z2279 100)⟩,Z3029⟩,⟨⟨(R u80 Z711 80),(R (R (R (R Z4945 u12 12) u20 20) u76 76) u84 84),(R u80 Z711 80),(R u80 Z711 80)⟩,⟨(R u93 Z1497 93),Z6102,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u80 Z2468 80),Z7377,(R u80 Z2468 80),(R u80 Z2468 80)⟩,Z3263⟩,⟨⟨Z1108,(R (R Z5055 u12 12) u76 76),Z1108,Z1108⟩,⟨(R u100 (R u99 Z1847 99) 100),Z6402,(R u100 (R u99 Z1847 99) 100),(R u100 (R u99 Z1847 99) 100)⟩,Z2742,Z3488⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3498,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1118,Z5069,Z1118,Z1118⟩,⟨(R u100 (R u99 Z1852 99) 100),Z6412,(R u100 (R u99 Z1852 99) 100),(R u100 (R u99 Z1852 99) 100)⟩,Z2753⟩,⟨⟨Z276,Z3763,Z276,Z276⟩,⟨(R Z1224 u20 20),(R (R Z5415 u20 20) u84 84),(R Z1224 u20 20),(R Z1224 u20 20)⟩,⟨(R u103 Z2058 103),Z6608,(R u103 Z2058 103),(R u103 Z2058 103)⟩,(R u64 Z2858 64)⟩,⟨⟨(R u80 Z397 80),(R (R Z4790 u20 20) u84 84),(R u80 Z397 80),(R u80 Z397 80)⟩,⟨Z1368,Z5870,Z1368,Z1368⟩,⟨(R u45 Z2297 45),Z7012,(R u45 Z2297 45),(R u45 Z2297 45)⟩,(R (R Z3049 u107 107) u115 115)⟩,⟨⟨Z741,(R (R (R (R Z4951 u12 12) u20 20) u76 76) u84 84),Z741,Z741⟩,⟨(R u29 Z1502 29),Z6124,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u49 Z2490 49),Z7493,(R u49 Z2490 49),(R u49 Z2490 49)⟩,(R u64 Z3269 64)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3550,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1143,Z5189,Z1143,Z1143⟩,⟨(R u109 (R u103 Z1912 103) 109),Z6451,(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,Z2776⟩,⟨⟨Z299,Z3825,Z299,Z299⟩,⟨Z1251,Z5538,Z1251,Z1251⟩,⟨Z2076,Z6646,Z2076,Z2076⟩,(R Z2892 u128 128)⟩,⟨⟨Z469,Z4852,Z469,Z469⟩,⟨Z1404,Z5982,Z1404,Z1404⟩,⟨(R u109 Z2321 109),Z7061,(R u109 Z2321 109),(R u109 Z2321 109)⟩,(R u64 Z3069 64)⟩,⟨⟨(R u80 Z813 80),(R (R Z4972 u12 12) u76 76),(R u80 Z813 80),(R u80 Z813 80)⟩,⟨(R u93 Z1535 93),Z6164,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u49 Z2527 49),Z7664,(R u49 Z2527 49),(R u49 Z2527 49)⟩,(R u64 Z3288 64)⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3614,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1179,(R (R Z5320 u20 20) u84 84),Z1179,Z1179⟩,⟨Z1963,Z6486,Z1963,Z1963⟩,(R Z2810 u39 39)⟩,⟨⟨(R u103 Z341 103),Z3885,(R u103 Z341 103),(R u103 Z341 103)⟩,⟨Z1315,Z5635,Z1315,Z1315⟩,⟨Z2162,Z6684,Z2162,Z2162⟩,Z2969⟩,⟨⟨Z524,(R (R Z4907 u12 12) u76 76),Z524,Z524⟩,⟨(R (R Z1439 u12 12) u20 20),Z6018,(R (R Z1439 u12 12) u20 20),(R (R Z1439 u12 12) u20 20)⟩,⟨(R u45 Z2339 45),Z7104,(R u45 Z2339 45),(R u45 Z2339 45)⟩,Z3102⟩,⟨⟨(R (R Z907 u17 17) u20 20),(R (R Z4998 u12 12) u76 76),(R (R Z907 u17 17) u20 20),(R (R Z907 u17 17) u20 20)⟩,⟨(R u93 Z1583 93),Z6226,(R u93 Z1583 93),(R u93 Z1583 93)⟩,(R u49 Z2576 49),Z3355⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3710,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1198,(R (R Z5370 u20 20) u84 84),Z1198,Z1198⟩,⟨(R u103 (R u99 Z2016 99) 103),Z6540,(R u103 (R u99 Z2016 99) 103),(R u103 (R u99 Z2016 99) 103)⟩,Z2841⟩,⟨⟨(R Z379 u16 16),(R (R Z4752 u20 20) u84 84),(R Z379 u16 16),(R Z379 u16 16)⟩,⟨Z1345,Z5748,Z1345,Z1345⟩,⟨Z2188,Z6831,Z2188,Z2188⟩,Z2995⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R Z4930 u12 12) u76 76),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1486 93),Z6072,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u45 (R u43 Z2395 43) 45),Z7207,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,(R Z3206 u128 128)⟩,⟨⟨(R (R (R (R Z986 u67 67) u81 81) u84 84) u115 115),(R (R Z5028 u12 12) u76 76),(R (R (R (R Z986 u67 67) u81 81) u84 84) u115 115),(R (R (R (R Z986 u67 67) u81 81) u84 84) u115 115)⟩,⟨(R (R Z1733 u33 33) u36 36),Z6362,(R (R Z1733 u33 33) u36 36),(R (R Z1733 u33 33) u36 36)⟩,(R u100 Z2671 100),Z3451⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3506,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1122,(R (R Z5081 u20 20) u84 84),Z1122,Z1122⟩,⟨(R u100 Z1856 100),Z6424,(R u100 Z1856 100),(R u100 Z1856 100)⟩,Z2757⟩,⟨⟨Z286,Z3774,Z286,Z286⟩,⟨Z1230,Z5436,Z1230,Z1230⟩,⟨(R u103 (R u100 Z2062 100) 103),Z6616,(R u103 (R u100 Z2062 100) 103),(R u103 (R u100 Z2062 100) 103)⟩,Z2869⟩,⟨⟨(R u1 Z408 1),(R (R Z4797 u20 20) u84 84),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1377,Z5907,Z1377,Z1377⟩,⟨(R u45 Z2303 45),Z7022,(R u45 Z2303 45),(R u45 Z2303 45)⟩,(R u64 Z3053 64)⟩,⟨⟨(R Z748 u16 16),(R (R Z4955 u12 12) u76 76),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u29 Z1506 29),Z6140,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u49 Z2496 49),Z7539,(R u49 Z2496 49),(R u49 Z2496 49)⟩,(R u64 Z3273 64)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3575,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1148,Z5218,Z1148,Z1148⟩,⟨Z1931,Z6462,Z1931,Z1931⟩,Z2780⟩,⟨⟨Z308,Z3854,Z308,Z308⟩,⟨(R u29 Z1255 29),Z5594,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u109 Z2128 109),Z6658,(R u109 Z2128 109),(R u109 Z2128 109)⟩,(R u113 Z2928 113)⟩,⟨⟨(R Z483 u12 12),Z4872,(R Z483 u12 12),(R Z483 u12 12)⟩,⟨Z1409,Z5990,Z1409,Z1409⟩,⟨(R u109 Z2325 109),Z7066,(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3076⟩,⟨⟨(R u80 Z823 80),(R (R Z4978 u12 12) u76 76),(R u80 Z823 80),(R u80 Z823 80)⟩,⟨(R u29 Z1555 29),Z6184,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u49 Z2531 49),Z7725,(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3320⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),Z3620,(R (R Z162 u12 12) u20 20),(R (R Z162 u12 12) u20 20)⟩,⟨Z1183,(R (R Z5331 u20 20) u84 84),Z1183,Z1183⟩,⟨Z1971,Z6502,Z1971,Z1971⟩,Z2815⟩,⟨⟨Z353,(R (R (R (R Z4735 u12 12) u20 20) u76 76) u84 84),Z353,Z353⟩,⟨Z1322,Z5648,Z1322,Z1322⟩,⟨Z2174,Z6696,Z2174,Z2174⟩,Z2978⟩,⟨⟨Z550,(R (R Z4912 u12 12) u76 76),Z550,Z550⟩,⟨Z1452,Z6030,Z1452,Z1452⟩,⟨(R u109 Z2359 109),Z7111,(R u109 Z2359 109),(R u109 Z2359 109)⟩,(R u45 (R u29 Z3121 29) 45)⟩,⟨⟨(R (R Z930 u81 81) u84 84),(R (R Z5003 u12 12) u76 76),(R (R Z930 u81 81) u84 84),(R (R Z930 u81 81) u84 84)⟩,⟨(R u93 Z1594 93),Z6254,(R u93 Z1594 93),(R u93 Z1594 93)⟩,(R u49 Z2588 49),Z3375⟩⟩,⟨⟨⟨Z244,Z3722,Z244,Z244⟩,⟨Z1203,(R (R Z5386 u20 20) u84 84),Z1203,Z1203⟩,⟨(R u103 Z2027 103),Z6548,(R u103 Z2027 103),(R u103 Z2027 103)⟩,Z2846⟩,⟨⟨Z383,Z4759,Z383,Z383⟩,⟨Z1350,Z5752,Z1350,Z1350⟩,⟨(R u43 (R Z2210 u35 35) 43),Z6904,(R u43 (R Z2210 u35 35) 43),(R u43 (R Z2210 u35 35) 43)⟩,Z2999⟩,⟨⟨(R Z692 u16 16),(R (R Z4936 u12 12) u76 76),(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R u93 Z1490 93),Z6080,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2412 109),Z7324,(R u109 Z2412 109),(R u109 Z2412 109)⟩,Z3211⟩,⟨⟨(R u93 Z1077 93),(R (R Z5041 u12 12) u76 76),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u100 Z1749 100),Z6372,(R u100 Z1749 100),(R u100 Z1749 100)⟩,(R u113 Z2708 113),Z3456⟩⟩⟩,⟨⟨⟨⟨Z35,Z3533,Z35,Z35⟩,⟨Z1133,Z5123,Z1133,Z1133⟩,⟨(R u100 Z1861 100),Z6432,(R u100 Z1861 100),(R u100 Z1861 100)⟩,Z2768⟩,⟨⟨Z291,Z3797,Z291,Z291⟩,⟨Z1237,Z5442,Z1237,Z1237⟩,⟨(R u103 Z2066 103),Z6624,(R u103 Z2066 103),(R u103 Z2066 103)⟩,Z2876⟩,⟨⟨(R u65 Z440 65),Z4804,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1388,Z5958,Z1388,Z1388⟩,⟨(R u109 Z2313 109),Z7041,(R u109 Z2313 109),(R u109 Z2313 109)⟩,(R u64 Z3059 64)⟩,⟨⟨(R u80 Z758 80),(R (R Z4962 u12 12) u76 76),(R u80 Z758 80),(R u80 Z758 80)⟩,⟨(R u93 Z1527 93),Z6148,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u113 Z2508 113),Z7543,(R u113 Z2508 113),(R u113 Z2508 113)⟩,(R u64 Z3277 64)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3586,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1160,Z5264,Z1160,Z1160⟩,⟨Z1939,Z6470,Z1939,Z1939⟩,Z2784⟩,⟨⟨(R Z322 u39 39),Z3866,(R Z322 u39 39),(R Z322 u39 39)⟩,⟨(R u93 Z1281 93),Z5604,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2145,Z6666,Z2145,Z2145⟩,Z2946⟩,⟨⟨Z504,Z4895,Z504,Z504⟩,⟨Z1413,Z6002,Z1413,Z1413⟩,⟨(R u45 Z2330 45),Z7095,(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3086⟩,⟨⟨(R u80 Z827 80),(R (R Z4984 u12 12) u76 76),(R u80 Z827 80),(R u80 Z827 80)⟩,⟨(R u29 Z1565 29),Z6196,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u113 Z2551 113),Z7825,(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3327⟩⟩,⟨⟨⟨(R (R (R Z166 u12 12) u20 20) u36 36),Z3637,(R (R (R Z166 u12 12) u20 20) u36 36),(R (R (R Z166 u12 12) u20 20) u36 36)⟩,⟨Z1190,(R (R Z5345 u20 20) u84 84),Z1190,Z1190⟩,⟨Z1975,Z6510,Z1975,Z1975⟩,Z2822⟩,⟨⟨Z359,(R (R Z4739 u12 12) u76 76),Z359,Z359⟩,⟨Z1329,Z5718,Z1329,Z1329⟩,⟨Z2179,Z6723,Z2179,Z2179⟩,Z2985⟩,⟨⟨(R (R (R Z563 u67 67) u76 76) u107 107),(R (R Z4920 u12 12) u76 76),(R (R (R Z563 u67 67) u76 76) u107 107),(R (R (R Z563 u67 67) u76 76) u107 107)⟩,⟨(R (R Z1463 u76 76) u84 84),Z6050,(R (R Z1463 u76 76) u84 84),(R (R Z1463 u76 76) u84 84)⟩,⟨(R u109 Z2363 109),Z7116,(R u109 Z2363 109),(R u109 Z2363 109)⟩,(R u109 (R u93 Z3147 93) 109)⟩,⟨⟨(R Z934 u81 81),(R (R Z5009 u12 12) u76 76),(R Z934 u81 81),(R Z934 u81 81)⟩,⟨(R Z1627 u16 16),Z6270,(R Z1627 u16 16),(R Z1627 u16 16)⟩,(R Z2650 u20 20),Z3392⟩⟩,⟨⟨⟨Z262,Z3737,Z262,Z262⟩,⟨Z1210,(R (R Z5400 u20 20) u84 84),Z1210,Z1210⟩,⟨Z2046,Z6556,Z2046,Z2046⟩,Z2850⟩,⟨⟨(R u80 Z387 80),Z4766,(R u80 Z387 80),(R u80 Z387 80)⟩,⟨Z1355,Z5801,Z1355,Z1355⟩,⟨(R u43 Z2245 43),Z6911,(R u43 Z2245 43),(R u43 Z2245 43)⟩,(R u43 Z3018 43)⟩,⟨⟨Z696,(R (R (R (R Z4940 u12 12) u20 20) u76 76) u84 84),Z696,Z696⟩,⟨(R u93 Z1494 93),Z6090,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨Z2435,Z7336,Z2435,Z2435⟩,(R Z3259 u128 128)⟩,⟨⟨Z1095,(R (R Z5052 u12 12) u76 76),Z1095,Z1095⟩,⟨(R Z1763 u97 97),Z6386,(R Z1763 u97 97),(R Z1763 u97 97)⟩,(R u113 Z2720 113),Z3463⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3542,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1138,Z5158,Z1138,Z1138⟩,⟨(R u109 (R u103 Z1899 103) 109),Z6440,(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,Z2772⟩,⟨⟨Z295,Z3813,Z295,Z295⟩,⟨Z1247,Z5499,Z1247,Z1247⟩,⟨Z2071,Z6636,Z2071,Z2071⟩,(R Z2887 u128 128)⟩,⟨⟨Z455,Z4834,Z455,Z455⟩,⟨Z1396,Z5966,Z1396,Z1396⟩,⟨(R u109 Z2317 109),Z7056,(R u109 Z2317 109),(R u109 Z2317 109)⟩,(R u64 Z3063 64)⟩,⟨⟨(R u80 Z806 80),(R (R Z4966 u12 12) u76 76),(R u80 Z806 80),(R u80 Z806 80)⟩,⟨(R u93 Z1531 93),Z6156,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u49 Z2523 49),Z7570,(R u49 Z2523 49),(R u49 Z2523 49)⟩,(R u64 Z3281 64)⟩⟩,⟨⟨⟨Z87,Z3594,Z87,Z87⟩,⟨Z1170,(R (R Z5313 u20 20) u84 84),Z1170,Z1170⟩,⟨Z1948,Z6478,Z1948,Z1948⟩,Z2796⟩,⟨⟨(R u103 Z330 103),Z3879,(R u103 Z330 103),(R u103 Z330 103)⟩,⟨(R u93 Z1293 93),Z5621,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2156,Z6680,Z2156,Z2156⟩,Z2962⟩,⟨⟨(R Z509 u76 76),Z4902,(R Z509 u76 76),(R Z509 u76 76)⟩,⟨Z1426,Z6010,Z1426,Z1426⟩,⟨(R u45 Z2334 45),Z7100,(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3094⟩,⟨⟨Z900,(R (R Z4990 u12 12) u76 76),Z900,Z900⟩,⟨(R u29 Z1569 29),Z6214,(R u29 Z1569 29),(R u29 Z1569 29)⟩,(R u113 Z2555 113),Z3337⟩⟩,⟨⟨⟨Z194,Z3675,Z194,Z194⟩,⟨Z1194,(R (R Z5361 u20 20) u84 84),Z1194,Z1194⟩,⟨(R u103 (R u99 Z2008 99) 103),Z6520,(R u103 (R u99 Z2008 99) 103),(R u103 (R u99 Z2008 99) 103)⟩,(R u103 Z2829 103)⟩,⟨⟨Z366,(R (R Z4747 u12 12) u76 76),Z366,Z366⟩,⟨Z1337,Z5744,Z1337,Z1337⟩,⟨Z2184,Z6798,Z2184,Z2184⟩,Z2990⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R (R Z4924 u12 12) u76 76),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u29 Z1477 29),Z6058,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u45 (R u43 Z2383 43) 45),Z7146,(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,(R u64 Z3169 64)⟩,⟨⟨(R (R Z959 u17 17) u20 20),(R (R Z5024 u12 12) u76 76),(R (R Z959 u17 17) u20 20),(R (R Z959 u17 17) u20 20)⟩,⟨(R u80 Z1646 80),Z6286,(R u80 Z1646 80),(R u80 Z1646 80)⟩,(R (R Z2654 u20 20) u36 36),Z3405⟩⟩,⟨⟨⟨Z268,Z3758,Z268,Z268⟩,⟨Z1217,(R (R Z5411 u20 20) u84 84),Z1217,Z1217⟩,⟨(R Z2054 u39 39),Z6564,(R Z2054 u39 39),(R Z2054 u39 39)⟩,(R u64 Z2854 64)⟩,⟨⟨Z391,(R (R Z4785 u20 20) u84 84),Z391,Z391⟩,⟨Z1359,Z5865,Z1359,Z1359⟩,⟨Z2280,Z6978,Z2280,Z2280⟩,Z3032⟩,⟨⟨Z714,(R (R (R (R Z4947 u12 12) u20 20) u76 76) u84 84),Z714,Z714⟩,⟨(R u93 Z1498 93),Z6106,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u80 Z2470 80),Z7378,(R u80 Z2470 80),(R u80 Z2470 80)⟩,(R u64 Z3265 64)⟩,⟨⟨Z1111,(R (R Z5056 u12 12) u76 76),Z1111,Z1111⟩,⟨(R u100 (R u99 Z1848 99) 100),Z6404,(R u100 (R u99 Z1848 99) 100),(R u100 (R u99 Z1848 99) 100)⟩,Z2743,Z3489⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3500,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1119,(R (R Z5073 u20 20) u84 84),Z1119,Z1119⟩,⟨(R u100 (R u99 Z1853 99) 100),Z6418,(R u100 (R u99 Z1853 99) 100),(R u100 (R u99 Z1853 99) 100)⟩,Z2754⟩,⟨⟨Z277,Z3765,Z277,Z277⟩,⟨(R Z1226 u20 20),(R (R Z5416 u20 20) u84 84),(R Z1226 u20 20),(R Z1226 u20 20)⟩,⟨(R u103 Z2059 103),Z6610,(R u103 Z2059 103),(R u103 Z2059 103)⟩,Z2859⟩,⟨⟨(R u80 Z399 80),(R (R Z4792 u20 20) u84 84),(R u80 Z399 80),(R u80 Z399 80)⟩,⟨Z1369,Z5871,Z1369,Z1369⟩,⟨(R u45 Z2298 45),Z7013,(R u45 Z2298 45),(R u45 Z2298 45)⟩,(R (R Z3050 u107 107) u115 115)⟩,⟨⟨Z742,(R (R Z4952 u12 12) u76 76),Z742,Z742⟩,⟨(R u29 Z1503 29),Z6130,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u49 Z2491 49),Z7504,(R u49 Z2491 49),(R u49 Z2491 49)⟩,(R u64 Z3270 64)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3563,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1144,(R (R Z5193 u20 20) u84 84),Z1144,Z1144⟩,⟨Z1924,Z6452,Z1924,Z1924⟩,Z2777⟩,⟨⟨Z300,Z3830,Z300,Z300⟩,⟨(R Z1252 u84 84),Z5540,(R Z1252 u84 84),(R Z1252 u84 84)⟩,⟨(R u45 (R u43 Z2084 43) 45),Z6648,(R u45 (R u43 Z2084 43) 45),(R u45 (R u43 Z2084 43) 45)⟩,(R u49 Z2895 49)⟩,⟨⟨Z478,Z4854,Z478,Z478⟩,⟨Z1406,Z5984,Z1406,Z1406⟩,⟨(R u109 Z2322 109),Z7062,(R u109 Z2322 109),(R u109 Z2322 109)⟩,(R u64 Z3070 64)⟩,⟨⟨(R u80 Z817 80),(R (R Z4975 u12 12) u76 76),(R u80 Z817 80),(R u80 Z817 80)⟩,⟨(R u93 Z1536 93),Z6170,(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u49 Z2528 49),Z7665,(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3317⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3615,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1180,(R (R Z5323 u20 20) u84 84),Z1180,Z1180⟩,⟨Z1966,Z6488,Z1966,Z1966⟩,(R Z2811 u39 39)⟩,⟨⟨(R u103 Z342 103),Z3887,(R u103 Z342 103),(R u103 Z342 103)⟩,⟨Z1318,Z5636,Z1318,Z1318⟩,⟨Z2165,Z6690,Z2165,Z2165⟩,Z2972⟩,⟨⟨(R u43 Z525 43),(R (R Z4908 u12 12) u76 76),(R u43 Z525 43),(R u43 Z525 43)⟩,⟨Z1440,Z6020,Z1440,Z1440⟩,⟨(R u109 Z2356 109),Z7105,(R u109 Z2356 109),(R u109 Z2356 109)⟩,(R Z3103 u128 128)⟩,⟨⟨Z926,(R (R Z4999 u12 12) u76 76),Z926,Z926⟩,⟨(R u93 Z1590 93),Z6244,(R u93 Z1590 93),(R u93 Z1590 93)⟩,(R u49 Z2577 49),Z3357⟩⟩,⟨⟨⟨(R u65 Z226 65),Z3715,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1199,(R (R Z5371 u20 20) u84 84),Z1199,Z1199⟩,⟨(R u103 (R u99 Z2020 99) 103),Z6542,(R u103 (R u99 Z2020 99) 103),(R u103 (R u99 Z2020 99) 103)⟩,Z2843⟩,⟨⟨Z380,Z4753,Z380,Z380⟩,⟨Z1347,Z5749,Z1347,Z1347⟩,⟨(R u43 Z2193 43),Z6860,(R u43 Z2193 43),(R u43 Z2193 43)⟩,Z2996⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R Z4933 u12 12) u76 76),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1487 93),Z6074,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u45 Z2398 45),Z7285,(R u45 Z2398 45),(R u45 Z2398 45)⟩,(R Z3207 u128 128)⟩,⟨⟨(R (R (R Z988 u67 67) u81 81) u115 115),(R (R Z5038 u12 12) u76 76),(R (R (R Z988 u67 67) u81 81) u115 115),(R (R (R Z988 u67 67) u81 81) u115 115)⟩,⟨(R (R Z1734 u33 33) u36 36),Z6369,(R (R Z1734 u33 33) u36 36),(R (R Z1734 u33 33) u36 36)⟩,(R (R Z2676 u84 84) u115 115),Z3452⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3527,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1124,Z5089,Z1124,Z1124⟩,⟨(R u100 Z1857 100),Z6426,(R u100 Z1857 100),(R u100 Z1857 100)⟩,Z2762⟩,⟨⟨Z287,Z3793,Z287,Z287⟩,⟨Z1231,Z5439,Z1231,Z1231⟩,⟨(R u103 (R u100 Z2063 100) 103),Z6618,(R u103 (R u100 Z2063 100) 103),(R u103 (R u100 Z2063 100) 103)⟩,Z2870⟩,⟨⟨(R u1 Z415 1),(R (R Z4798 u20 20) u84 84),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1380,Z5935,Z1380,Z1380⟩,⟨(R u45 Z2306 45),Z7028,(R u45 Z2306 45),(R u45 Z2306 45)⟩,Z3054⟩,⟨⟨(R u80 Z755 80),(R (R Z4957 u12 12) u76 76),(R u80 Z755 80),(R u80 Z755 80)⟩,⟨(R u29 Z1508 29),Z6142,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u49 Z2499 49),Z7540,(R u49 Z2499 49),(R u49 Z2499 49)⟩,(R u64 Z3274 64)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3581,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1154,Z5226,Z1154,Z1154⟩,⟨Z1935,Z6464,Z1935,Z1935⟩,Z2781⟩,⟨⟨Z314,Z3857,Z314,Z314⟩,⟨(R u29 Z1260 29),Z5596,(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨(R (R Z2133 u97 97) u107 107),Z6660,(R (R Z2133 u97 97) u107 107),(R (R Z2133 u97 97) u107 107)⟩,(R u113 Z2933 113)⟩,⟨⟨(R Z485 u12 12),Z4873,(R Z485 u12 12),(R Z485 u12 12)⟩,⟨Z1410,Z5992,Z1410,Z1410⟩,⟨(R u109 Z2326 109),Z7082,(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3080⟩,⟨⟨(R u80 (R Z824 u76 76) 80),(R (R Z4979 u12 12) u76 76),(R u80 (R Z824 u76 76) 80),(R u80 (R Z824 u76 76) 80)⟩,⟨(R u29 Z1556 29),Z6186,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u49 Z2532 49),Z7761,(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3321⟩⟩,⟨⟨⟨(R (R Z163 u12 12) u36 36),Z3632,(R (R Z163 u12 12) u36 36),(R (R Z163 u12 12) u36 36)⟩,⟨Z1184,(R (R Z5336 u20 20) u84 84),Z1184,Z1184⟩,⟨Z1972,Z6504,Z1972,Z1972⟩,(R u103 Z2816 103)⟩,⟨⟨Z354,(R (R Z4736 u12 12) u76 76),Z354,Z354⟩,⟨Z1323,Z5649,Z1323,Z1323⟩,⟨Z2176,Z6704,Z2176,Z2176⟩,Z2979⟩,⟨⟨(R (R Z559 u67 67) u76 76),(R (R Z4917 u12 12) u76 76),(R (R Z559 u67 67) u76 76),(R (R Z559 u67 67) u76 76)⟩,⟨(R (R Z1460 u76 76) u84 84),Z6034,(R (R Z1460 u76 76) u84 84),(R (R Z1460 u76 76) u84 84)⟩,⟨(R u109 Z2360 109),Z7112,(R u109 Z2360 109),(R u109 Z2360 109)⟩,(R u45 (R u29 Z3124 29) 45)⟩,⟨⟨(R (R Z931 u81 81) u84 84),(R (R Z5005 u12 12) u76 76),(R (R Z931 u81 81) u84 84),(R (R Z931 u81 81) u84 84)⟩,⟨(R u93 Z1595 93),Z6256,(R u93 Z1595 93),(R u93 Z1595 93)⟩,(R u49 Z2590 49),Z3382⟩⟩,⟨⟨⟨Z247,Z3726,Z247,Z247⟩,⟨Z1204,(R (R Z5387 u20 20) u84 84),Z1204,Z1204⟩,⟨Z2030,Z6550,Z2030,Z2030⟩,Z2847⟩,⟨⟨(R u80 Z384 80),Z4761,(R u80 Z384 80),(R u80 Z384 80)⟩,⟨Z1351,Z5798,Z1351,Z1351⟩,⟨(R u43 Z2212 43),Z6905,(R u43 Z2212 43),(R u43 Z2212 43)⟩,(R u43 Z3005 43)⟩,⟨⟨(R Z693 u16 16),(R (R (R (R Z4937 u12 12) u20 20) u76 76) u84 84),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u93 Z1491 93),Z6082,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 (R u103 Z2422 103) 109),Z7332,(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩,(R u64 Z3216 64)⟩,⟨⟨(R u93 Z1082 93),(R (R Z5047 u12 12) u76 76),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u100 Z1751 100),Z6374,(R u100 Z1751 100),(R u100 Z1751 100)⟩,(R u113 Z2713 113),Z3458⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3536,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1134,Z5124,Z1134,Z1134⟩,⟨(R u100 Z1863 100),Z6434,(R u100 Z1863 100),(R u100 Z1863 100)⟩,Z2769⟩,⟨⟨Z292,Z3799,Z292,Z292⟩,⟨Z1241,Z5474,Z1241,Z1241⟩,⟨(R u100 Z2067 100),Z6630,(R u100 Z2067 100),(R u100 Z2067 100)⟩,Z2879⟩,⟨⟨(R u65 Z441 65),Z4806,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1391,Z5960,Z1391,Z1391⟩,⟨(R u109 Z2314 109),Z7045,(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3060⟩,⟨⟨(R u80 Z759 80),(R (R Z4963 u12 12) u76 76),(R u80 Z759 80),(R u80 Z759 80)⟩,⟨(R u93 Z1528 93),Z6150,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u113 Z2515 113),Z7544,(R u113 Z2515 113),(R u113 Z2515 113)⟩,(R u64 Z3278 64)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3589,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1165,Z5265,Z1165,Z1165⟩,⟨Z1940,Z6472,Z1940,Z1940⟩,Z2785⟩,⟨⟨(R Z323 u39 39),Z3868,(R Z323 u39 39),(R Z323 u39 39)⟩,⟨(R u93 Z1286 93),Z5605,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2150,Z6674,Z2150,Z2150⟩,Z2952⟩,⟨⟨(R Z506 u76 76),Z4897,(R Z506 u76 76),(R Z506 u76 76)⟩,⟨Z1414,Z6004,Z1414,Z1414⟩,⟨(R u45 Z2331 45),Z7096,(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3087⟩,⟨⟨(R u80 (R Z828 u76 76) 80),(R (R Z4987 u12 12) u76 76),(R u80 (R Z828 u76 76) 80),(R u80 (R Z828 u76 76) 80)⟩,⟨(R u29 Z1566 29),Z6202,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u113 Z2552 113),Z7835,(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3328⟩⟩,⟨⟨⟨(R (R (R Z167 u12 12) u20 20) u36 36),Z3639,(R (R (R Z167 u12 12) u20 20) u36 36),(R (R (R Z167 u12 12) u20 20) u36 36)⟩,⟨Z1191,(R (R Z5348 u20 20) u84 84),Z1191,Z1191⟩,⟨Z1976,Z6514,Z1976,Z1976⟩,(R u103 Z2823 103)⟩,⟨⟨Z360,(R (R Z4740 u12 12) u76 76),Z360,Z360⟩,⟨Z1330,Z5733,Z1330,Z1330⟩,⟨Z2180,Z6727,Z2180,Z2180⟩,Z2987⟩,⟨⟨(R (R Z564 u67 67) u107 107),(R (R (R (R Z4921 u12 12) u20 20) u76 76) u84 84),(R (R Z564 u67 67) u107 107),(R (R Z564 u67 67) u107 107)⟩,⟨(R (R Z1464 u76 76) u84 84),Z6052,(R (R Z1464 u76 76) u84 84),(R (R Z1464 u76 76) u84 84)⟩,⟨(R u109 Z2364 109),Z7120,(R u109 Z2364 109),(R u109 Z2364 109)⟩,(R u109 (R u93 Z3150 93) 109)⟩,⟨⟨Z954,(R (R Z5010 u12 12) u76 76),Z954,Z954⟩,⟨(R u80 Z1640 80),Z6274,(R u80 Z1640 80),(R u80 Z1640 80)⟩,(R (R Z2651 u20 20) u36 36),Z3393⟩⟩,⟨⟨⟨Z263,Z3739,Z263,Z263⟩,⟨Z1211,(R (R Z5401 u20 20) u84 84),Z1211,Z1211⟩,⟨Z2050,Z6558,Z2050,Z2050⟩,(R u64 Z2851 64)⟩,⟨⟨(R u80 Z388 80),Z4767,(R u80 Z388 80),(R u80 Z388 80)⟩,⟨Z1356,Z5807,Z1356,Z1356⟩,⟨(R u43 Z2248 43),Z6951,(R u43 Z2248 43),(R u43 Z2248 43)⟩,Z3021⟩,⟨⟨(R u80 Z708 80),(R (R (R (R Z4941 u12 12) u20 20) u76 76) u84 84),(R u80 Z708 80),(R u80 Z708 80)⟩,⟨(R u93 Z1495 93),Z6092,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u64 Z2452 64),Z7337,(R u64 Z2452 64),(R u64 Z2452 64)⟩,(R Z3260 u128 128)⟩,⟨⟨Z1101,(R (R Z5053 u12 12) u76 76),Z1101,Z1101⟩,⟨(R u100 (R u99 Z1845 99) 100),Z6390,(R u100 (R u99 Z1845 99) 100),(R u100 (R u99 Z1845 99) 100)⟩,Z2731,Z3464⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z3545,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1140,Z5163,Z1140,Z1140⟩,⟨(R u109 Z1905 109),Z6442,(R u109 Z1905 109),(R u109 Z1905 109)⟩,Z2773⟩,⟨⟨Z296,Z3818,Z296,Z296⟩,⟨(R Z1248 u84 84),Z5500,(R Z1248 u84 84),(R Z1248 u84 84)⟩,⟨Z2072,Z6638,Z2072,Z2072⟩,Z2889⟩,⟨⟨Z459,Z4835,Z459,Z459⟩,⟨Z1400,Z5974,Z1400,Z1400⟩,⟨(R u109 Z2318 109),Z7057,(R u109 Z2318 109),(R u109 Z2318 109)⟩,(R u64 Z3065 64)⟩,⟨⟨(R u80 Z807 80),(R (R Z4967 u12 12) u76 76),(R u80 Z807 80),(R u80 Z807 80)⟩,⟨(R u93 Z1532 93),Z6158,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u49 Z2524 49),Z7625,(R u49 Z2524 49),(R u49 Z2524 49)⟩,(R u64 Z3282 64)⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3595,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1172,(R (R Z5315 u20 20) u84 84),Z1172,Z1172⟩,⟨Z1950,Z6480,Z1950,Z1950⟩,Z2802⟩,⟨⟨Z334,Z3880,Z334,Z334⟩,⟨Z1307,Z5622,Z1307,Z1307⟩,⟨Z2157,Z6681,Z2157,Z2157⟩,Z2965⟩,⟨⟨Z510,(R (R Z4904 u12 12) u76 76),Z510,Z510⟩,⟨(R (R Z1434 u12 12) u20 20),Z6012,(R (R Z1434 u12 12) u20 20),(R (R Z1434 u12 12) u20 20)⟩,⟨(R u45 Z2336 45),Z7101,(R u45 Z2336 45),(R u45 Z2336 45)⟩,Z3098⟩,⟨⟨Z901,(R (R Z4991 u12 12) u76 76),Z901,Z901⟩,⟨(R u93 Z1580 93),Z6216,(R u93 Z1580 93),(R u93 Z1580 93)⟩,(R u113 Z2556 113),Z3351⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3691,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1195,(R (R Z5366 u20 20) u84 84),Z1195,Z1195⟩,⟨(R u103 (R u99 Z2009 99) 103),Z6522,(R u103 (R u99 Z2009 99) 103),(R u103 (R u99 Z2009 99) 103)⟩,(R u103 Z2833 103)⟩,⟨⟨Z369,(R (R Z4748 u12 12) u76 76),Z369,Z369⟩,⟨Z1341,Z5745,Z1341,Z1341⟩,⟨Z2185,Z6818,Z2185,Z2185⟩,Z2991⟩,⟨⟨(R u45 (R u29 Z637 29) 45),(R (R Z4925 u12 12) u76 76),(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨(R u29 Z1483 29),Z6062,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u45 Z2385 45),Z7148,(R u45 Z2385 45),(R u45 Z2385 45)⟩,Z3183⟩,⟨⟨(R (R Z960 u17 17) u20 20),(R (R Z5025 u12 12) u76 76),(R (R Z960 u17 17) u20 20),(R (R Z960 u17 17) u20 20)⟩,⟨(R u80 Z1649 80),Z6350,(R u80 Z1649 80),(R u80 Z1649 80)⟩,Z2665,Z3413⟩⟩,⟨⟨⟨Z269,Z3759,Z269,Z269⟩,⟨Z1221,(R (R Z5412 u20 20) u84 84),Z1221,Z1221⟩,⟨(R (R Z2055 u36 36) u39 39),Z6602,(R (R Z2055 u36 36) u39 39),(R (R Z2055 u36 36) u39 39)⟩,(R u64 Z2855 64)⟩,⟨⟨(R u80 Z393 80),(R (R Z4786 u20 20) u84 84),(R u80 Z393 80),(R u80 Z393 80)⟩,⟨Z1360,Z5866,Z1360,Z1360⟩,⟨(R u100 Z2282 100),Z6979,(R u100 Z2282 100),(R u100 Z2282 100)⟩,Z3038⟩,⟨⟨Z715,(R (R (R (R Z4948 u12 12) u20 20) u76 76) u84 84),Z715,Z715⟩,⟨(R u93 Z1499 93),Z6118,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u80 Z2476 80),Z7379,(R u80 Z2476 80),(R u80 Z2476 80)⟩,(R u64 Z3266 64)⟩,⟨⟨Z1114,(R (R Z5057 u20 20) u84 84),Z1114,Z1114⟩,⟨(R u100 (R u99 Z1849 99) 100),Z6406,(R u100 (R u99 Z1849 99) 100),(R u100 (R u99 Z1849 99) 100)⟩,Z2744,Z3491⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28064 ok28064)
