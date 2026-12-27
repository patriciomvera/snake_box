import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1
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
private def s40062 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 69826975031351) (lf 7674476113383164837896) (lf 57349)) (node (lf 5973155865) (lf 79171280199696) (lf 972885277557686320) (lf 5973155865)) (node (lf 3825655861) (lf 7822338305145354944536) (lf 3825655861) (lf 3825655861)) (node (lf 134704470319301) (lf 1130512367248523272) (lf 134704470319301) (lf 134704470319301))) (node (node (lf 1122313) (lf 3211529) (lf 8707745985290935238668) (lf 1122313)) (node (lf 352291) (lf 6442999838) (lf 352291) (lf 352291)) (node (lf 12819292335) (lf 95661806960670) (lf 12819292335) (lf 12819292335)) (node (lf 14564384921) (lf 1130533258372415502) (lf 14564384921) (lf 14564384921))) (node (node (lf 2080514063) (lf 3473723) (lf 9003074038853966594068) (lf 2080514063)) (node (lf 15772016811) (lf 8456265792) (lf 15772016811) (lf 15772016811)) (node (lf 57729796874249) (lf 954857684640202796) (lf 57729796874249) (lf 57729796874249)) (node (lf 1892581) (lf 1044925283906158628) (lf 1892581) (lf 1892581))) (node (node (lf 86321931657363) (lf 3162467) (lf 8707745998485074772004) (lf 86321931657363)) (node (lf 12148170899) (lf 810727104206766096) (lf 12148170899) (lf 12148170899)) (node (lf 8707800064226900869260) (lf 918834385984782390) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 15638241481) (lf 1130512371275055172) (lf 15638241481) (lf 15638241481)))) (node (node (node (lf 1335431) (lf 2023609) (lf 747672308155727880) (lf 1335431)) (node (lf 972878684850651272) (lf 954870333587488792) (lf 1108015258624950320) (lf 972878684850651272)) (node (lf 516147) (lf 954848888546902044) (lf 516147) (lf 516147)) (node (lf 65426915254343) (lf 1130481581190922252) (lf 65426915254343) (lf 65426915254343))) (node (node (lf 900803498022609030) (lf 3162391) (lf 7969732108252646506510) (lf 900803498022609030)) (node (lf 1026915284114751620) (lf 954857684640227372) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 55530505183301) (lf 100059853537310) (lf 55530505183301) (lf 55530505183301)) (node (lf 2056413) (lf 891797948303196180) (lf 2056413) (lf 2056413))) (node (node (lf 1140973577) (lf 3211591) (lf 7231952421693516349462) (lf 1140973577)) (node (lf 90673421238059478307602444) (lf 963886881576763476) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 128107132035269) (lf 94566322274348) (lf 128107132035269) (lf 128107132035269)) (node (lf 7315726437) (lf 936839992360697894) (lf 7315726437) (lf 7315726437))) (node (node (lf 7822122132367603810436) (lf 3285391) (lf 8781623046772594769956) (lf 7822122132367603810436)) (node (lf 93091568025196665124454420) (lf 963849491537641488) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 12322920488879004368910) (lf 963886874261880896) (lf 12322920488879004368910) (lf 12322920488879004368910)) (node (lf 15906726061) (lf 972886381565771846) (lf 15906726061) (lf 15906726061)))) (node (node (node (lf 4630814725) (lf 1024123) (lf 7674674271766769500168) (lf 4630814725)) (node (lf 990895282651873420) (lf 918841536836894748) (lf 8707908139066776682552) (lf 990895282651873420)) (node (lf 1466539) (lf 819740900531290140) (lf 1466539) (lf 1466539)) (node (lf 119311441649815) (lf 972862741059141644) (lf 119311441649815) (lf 119311441649815))) (node (node (lf 24740957921293) (lf 3244321) (lf 7674737325460087685134) (lf 24740957921293)) (node (lf 3825524773) (lf 900818892459933748) (lf 3825524773) (lf 3825524773)) (node (lf 8412670170696942895236) (lf 109957605818398) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 6510321693) (lf 85222217875478) (lf 6510321693) (lf 6510321693))) (node (node (lf 114908697059469) (lf 3539279) (lf 9076861016248450646038) (lf 114908697059469)) (node (lf 61026049810471) (lf 684626314640162832) (lf 61026049810471) (lf 61026049810471)) (node (lf 630859) (lf 7822338317239982850094) (lf 630859) (lf 630859)) (node (lf 16443547845) (lf 138001863180336) (lf 16443547845) (lf 16443547845))) (node (node (lf 84023517546408279848181766) (lf 3441021) (lf 7231952430489609371686) (lf 84023517546408279848181766)) (node (lf 9002857884217955877012) (lf 900803493189894168) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 114912656949392) (lf 109959619280968) (lf 114912656949392) (lf 114912656949392)) (node (lf 16040927441) (lf 1062963871671484496) (lf 16040927441) (lf 16040927441)))) (node (node (node (lf 1543626759) (lf 3162371) (lf 6789077436038792790028) (lf 1543626759)) (node (lf 4362313753) (lf 100060054863902) (lf 7969930297422576746566) (lf 4362313753)) (node (lf 8389107757) (lf 963856088607408156) (lf 8389107757) (lf 8389107757)) (node (lf 53332287348761) (lf 1130494775464869902) (lf 53332287348761) (lf 53332287348761))) (node (node (lf 95117487743109) (lf 3522863) (lf 747678905225494548) (lf 95117487743109)) (node (lf 7046897713) (lf 112155286855744) (lf 7046897713) (lf 7046897713)) (node (lf 57729259987013) (lf 8456503326) (lf 57729259987013) (lf 57729259987013)) (node (lf 8523604055) (lf 1130534358420930582) (lf 8523604055) (lf 8523604055))) (node (node (lf 7748434236364146507923) (lf 3227993) (lf 1044925280483147812) (lf 7748434236364146507923)) (node (lf 3288719405) (lf 79173158944784) (lf 3288719405) (lf 3288719405)) (node (lf 100344827885064449117683724) (lf 7822320306140008218676) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 16577798375) (lf 138005219033136) (lf 16577798375) (lf 16577798375))) (node (node (lf 13745439023113) (lf 79167186255888) (lf 8560262118987189125158) (lf 13745439023113)) (node (lf 101717107957927) (lf 7896017195049270280216) (lf 101717107957927) (lf 101717107957927)) (node (lf 48933972369429) (lf 1130481580922486792) (lf 48933972369429) (lf 48933972369429)) (node (lf 68727329415253) (lf 1130533264412213352) (lf 68727329415253) (lf 68727329415253))))) (node (node (node (node (lf 90119) (lf 16577880247) (lf 6789041405042750504968) (lf 90119)) (node (lf 101715094462601) (lf 878287699444989976) (lf 972886377069330480) (lf 101715094462601)) (node (lf 3825655833) (lf 7896161310237346398232) (lf 3825655833) (lf 3825655833)) (node (lf 119311307415701) (lf 1130522262853320712) (lf 119311307415701) (lf 119311307415701))) (node (node (lf 79791760533807327459983364) (lf 3178765) (lf 8707908114877520871436) (lf 79791760533807327459983364)) (node (lf 1400995) (lf 13087244318) (lf 1400995) (lf 1400995)) (node (lf 11806208975238779568176) (lf 963865983540641822) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 14564270233) (lf 1130538755930636302) (lf 14564270233) (lf 14564270233))) (node (node (lf 81604190059559036492267526) (lf 3375425) (lf 7305649325995941199894) (lf 81604190059559036492267526)) (node (lf 59926672416811) (lf 954873077803057219) (lf 59926672416811) (lf 59926672416811)) (node (lf 99135754527527676485861384) (lf 94566456229932) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 1876131) (lf 1071946881670430756) (lf 1876131) (lf 1876131))) (node (node (lf 117108525670547) (lf 3309923) (lf 7674737337554715590692) (lf 117108525670547)) (node (lf 16308920467) (lf 918813493921579024) (lf 16308920467) (lf 16308920467)) (node (lf 5436432455) (lf 100063880413238) (lf 5436432455) (lf 5436432455)) (node (lf 15906726091) (lf 1130522266879852612) (lf 15906726091) (lf 15906726091)))) (node (node (node (lf 1597579) (lf 2007273) (lf 7969741112153366380552) (lf 1597579)) (node (lf 1286299) (lf 107212585041944) (lf 8560172056890246201400) (lf 1286299)) (node (lf 417819) (lf 85770362929180) (lf 417819) (lf 417819)) (node (lf 65426781003799) (lf 1130493675819008012) (lf 65426781003799) (lf 65426781003799))) (node (node (lf 2885787659) (lf 3391773) (lf 9076536752677232869390) (lf 2885787659)) (node (lf 3691372583) (lf 94568939520044) (lf 3691372583) (lf 3691372583)) (node (lf 97926090784102505085681668) (lf 100062001020958) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 2056415) (lf 972862741596012564) (lf 2056415) (lf 2056415))) (node (node (lf 44533509398543) (lf 3342663) (lf 7969876227838769135638) (lf 44533509398543)) (node (lf 130304812884109) (lf 117654187327555) (lf 130304812884109) (lf 130304812884109)) (node (lf 128106595131529) (lf 819750793988456494) (lf 128106595131529) (lf 128106595131529)) (node (lf 7852630117) (lf 1044926383417786406) (lf 7852630117) (lf 7852630117))) (node (node (lf 1237015) (lf 3309941) (lf 9003056033251550101540) (lf 1237015)) (node (lf 99517816152213) (lf 6346382606463792283672) (lf 99517816152213) (lf 99517816152213)) (node (lf 5436448785) (lf 117654187327552) (lf 5436448785) (lf 5436448785)) (node (lf 1067481769849749676) (lf 1062958374113345606) (lf 1067481769849749676) (lf 1067481769849749676)))) (node (node (node (lf 13221568645) (lf 68727329366077) (lf 7674728314962298044424) (lf 13221568645)) (node (lf 86441664369572064459407374) (lf 89620667432988) (lf 8560181070686570725444) (lf 86441664369572064459407374)) (node (lf 2056363) (lf 963856087936139292) (lf 2056363) (lf 2056363)) (node (lf 135804116066455) (lf 1130533258238197772) (lf 135804116066455) (lf 135804116066455))) (node (node (lf 42334217674757) (lf 3260711) (lf 7969930266636251168782) (lf 42334217674757)) (node (lf 3288653833) (lf 98962489499700) (lf 3288653833) (lf 3288653833)) (node (lf 98531217821732469624815622) (lf 963882476215304222) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 8389369933) (lf 882790749182656534) (lf 8389369933) (lf 8389369933))) (node (node (lf 936828446616682632) (lf 3293523) (lf 7305658340891777351716) (lf 936828446616682632)) (node (lf 91277957943850287122169870) (lf 702640711002193936) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 1053954476615417994) (lf 963865984212058158) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 1892455) (lf 138002668585008) (lf 1892455) (lf 1892455))) (node (node (lf 118207768879239) (lf 3359103) (lf 8560118003799113007142) (lf 118207768879239)) (node (lf 31339772698647) (lf 83569326407704) (lf 31339772698647) (lf 31339772698647)) (node (lf 5704933395) (lf 112158642536524) (lf 5704933395) (lf 5704933395)) (node (lf 1941713) (lf 1098992668690514000) (lf 1941713) (lf 1941713)))) (node (node (node (lf 4765048839) (lf 3227907) (lf 7674584201973245181964) (lf 4765048839)) (node (lf 6510092317) (lf 13086752798) (lf 8707836089169320017990) (lf 6510092317)) (node (lf 12684992669) (lf 810742494416699422) (lf 12684992669) (lf 12684992669)) (node (lf 48933972287513) (lf 1130504671069667342) (lf 48933972287513) (lf 48933972287513))) (node (node (lf 112711552868493) (lf 3375413) (lf 1062930883168043028) (lf 112711552868493)) (node (lf 10920940896786848186376) (lf 116561319460928) (lf 10920940896786848186376) (lf 10920940896786848186376)) (node (lf 44535120453641) (lf 783720899605282860) (lf 44535120453641) (lf 44535120453641)) (node (lf 8523603999) (lf 1130494776941264932) (lf 8523603999) (lf 8523603999))) (node (node (lf 29139004465171) (lf 3359067) (lf 1107975676205858852) (lf 29139004465171)) (node (lf 3288719377) (lf 774698305040252944) (lf 3288719377) (lf 3288719377)) (node (lf 114912724082885) (lf 918833286473154612) (lf 114912724082885) (lf 114912724082885)) (node (lf 16040911047) (lf 1130512370469748792) (lf 16040911047) (lf 16040911047))) (node (node (lf 3825410071) (lf 774698305241579536) (lf 9076861025044543668262) (lf 3825410071)) (node (lf 135802102669463) (lf 7896026202248525037592) (lf 135802102669463) (lf 135802102669463)) (node (lf 64327403610181) (lf 1130485978969063432) (lf 64327403610181) (lf 64327403610181)) (node (lf 13724936101522781798484) (lf 1130537662458789992) (lf 13724936101522781798484) (lf 13724936101522781798484))))) (node (node (node (node (lf 77978150488493595035746308) (lf 135805995245751) (lf 7969660047360073564168) (lf 77978150488493595035746308)) (node (lf 119307280490633) (lf 774702703288090648) (lf 972891874627551280) (lf 119307280490633)) (node (lf 11511056563710617616408) (lf 83571340214296) (lf 11511056563710617616408) (lf 11511056563710617616408)) (node (lf 134704470204565) (lf 1130533257969762312) (lf 134704470204565) (lf 134704470204565))) (node (node (lf 84122371432581) (lf 3293453) (lf 7231799294908138962958) (lf 84122371432581)) (node (lf 29140078338053) (lf 810742501865848876) (lf 29140078338053) (lf 29140078338053)) (node (lf 614467) (lf 819754091852234782) (lf 614467) (lf 614467)) (node (lf 761883) (lf 747682760227078164) (lf 761883) (lf 761883))) (node (node (lf 79174434898054) (lf 3547567) (lf 8707601875600417259542) (lf 79174434898054)) (node (lf 59926672416805) (lf 109957605818435) (lf 59926672416805) (lf 59926672416805)) (node (lf 110514274869385) (lf 7822338316140471222316) (lf 110514274869385) (lf 110514274869385)) (node (lf 1892515) (lf 91269867372582) (lf 1892515) (lf 1892515))) (node (node (lf 99516071190661) (lf 3228009) (lf 8781541981979301953572) (lf 99516071190661)) (node (lf 64324987412517) (lf 79173159223312) (lf 64324987412517) (lf 64324987412517)) (node (lf 5436399631) (lf 963880277192015936) (lf 5436399631) (lf 5436399631)) (node (lf 68726792478797) (lf 1130533261996294212) (lf 68726792478797) (lf 68726792478797)))) (node (node (node (lf 872488965) (lf 16443580601) (lf 882780298319101960) (lf 872488965)) (node (lf 1946329101) (lf 774708756574732316) (lf 7969885253729721565240) (lf 1946329101)) (node (lf 1548467) (lf 774704904257503260) (lf 1548467) (lf 1548467)) (node (lf 103366625961301253300994070) (lf 137998104920076) (lf 103366625961301253300994070) (lf 103366625961301253300994070))) (node (node (lf 11476770955) (lf 3359007) (lf 828740400520232974) (lf 11476770955)) (node (lf 100617059360903) (lf 95668450885678) (lf 100617059360903) (lf 100617059360903)) (node (lf 125907840344261) (lf 116553870213150) (lf 125907840344261) (lf 125907840344261)) (node (lf 1728667) (lf 1062934734143586324) (lf 1728667) (lf 1728667))) (node (node (lf 3288473613) (lf 3391821) (lf 7674737329858134196246) (lf 3288473613)) (node (lf 1062952877763674252) (lf 13087244384) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 128107668906121) (lf 918829986595995694) (lf 128107668906121) (lf 128107668906121)) (node (lf 6778560549) (lf 1071947981182058534) (lf 6778560549) (lf 6778560549))) (node (node (lf 47830836387863) (lf 3309943) (lf 882796790993518630) (lf 47830836387863)) (node (lf 134702591025317) (lf 7822122132363240767512) (lf 134702591025317) (lf 134702591025317)) (node (lf 53331750395977) (lf 8456503360) (lf 53331750395977) (lf 53331750395977)) (node (lf 8523735087) (lf 1098987171132375110) (lf 8523735087) (lf 8523735087)))) (node (node (node (lf 11074183301) (lf 14020088513050138345532) (lf 7969885227341442498568) (lf 11074183301)) (node (lf 6509813789) (lf 94568939094046) (lf 8560226106682844512324) (lf 6509813789)) (node (lf 4362575925) (lf 7527172387765978988572) (lf 4362575925) (lf 4362575925)) (node (lf 9076770979996205891734) (lf 698139315632504846) (lf 9076770979996205891734) (lf 9076770979996205891734))) (node (node (lf 81000834017446539126980612) (lf 3244331) (lf 8707908115977032499214) (lf 81000834017446539126980612)) (node (lf 7046750217) (lf 900819991971561526) (lf 7046750217) (lf 7046750217)) (node (lf 1035945575462789314) (lf 963886874261880862) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 14832803997) (lf 936833944711200790) (lf 14832803997) (lf 14832803997))) (node (node (lf 114358941221000) (lf 3424597) (lf 8707610890496253411364) (lf 114358941221000)) (node (lf 131404458746023) (lf 810727101253795856) (lf 131404458746023) (lf 131404458746023)) (node (lf 59928551710733) (lf 900818886352961588) (lf 59928551710733) (lf 59928551710733)) (node (lf 7047274535) (lf 138004279394352) (lf 7047274535) (lf 7047274535))) (node (node (lf 819738705199775878) (lf 3473791) (lf 7969876236634862157862) (lf 819738705199775878)) (node (lf 65424633258007) (lf 7527046284777389129752) (lf 65424633258007) (lf 65424633258007)) (node (lf 14295916691) (lf 117656066457686) (lf 14295916691) (lf 14295916691)) (node (lf 7986913395) (lf 1044953871208480856) (lf 7986913395) (lf 7986913395)))) (node (node (node (lf 13355786375) (lf 3318163) (lf 9002749775282748817420) (lf 13355786375)) (node (lf 6510092305) (lf 112155286855710) (lf 9076861048134287851600) (lf 6510092305)) (node (lf 4362592287) (lf 918828887084204062) (lf 4362592287) (lf 4362592287)) (node (lf 12691760790363645214744) (lf 1130512367651176462) (lf 12691760790363645214744) (lf 12691760790363645214744))) (node (node (lf 6346382602072256233604) (lf 3522869) (lf 9002839851673342902292) (lf 6346382602072256233604)) (node (lf 7181017131) (lf 6442975267) (lf 7181017131) (lf 7181017131)) (node (lf 48933703852101) (lf 7822230229749414133804) (lf 48933703852101) (lf 48933703852101)) (node (lf 12986944728738600517712) (lf 1130504672546062372) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 46732801155093) (lf 3490139) (lf 7969822192339821985828) (lf 46732801155093)) (node (lf 35737416605713) (lf 6715398548333900709904) (lf 35737416605713) (lf 35737416605713)) (node (lf 121510062301381) (lf 900819985864589366) (lf 121510062301381) (lf 121510062301381)) (node (lf 15503777959) (lf 1044936279022436408) (lf 15503777959) (lf 15503777959))) (node (node (lf 1677893641) (lf 79169334018064) (lf 972878680487821360) (lf 1677893641)) (node (lf 7010591510958326464662) (lf 954846689523925016) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 64327135043605) (lf 1130494775062216712) (lf 64327135043605) (lf 64327135043605)) (node (lf 16443547861) (lf 1099008061853302892) (lf 16443547861) (lf 16443547861))))) (node (node (node (node (lf 1335429) (lf 16577896665) (lf 7674584199774221926408) (lf 1335429)) (node (lf 972861642219094152) (lf 918817891968114712) (lf 1071975465952673840) (lf 972861642219094152)) (node (lf 12416622745) (lf 819740897712521244) (lf 12416622745) (lf 12416622745)) (node (lf 9002984002601856041108) (lf 1130537656016338952) (lf 9002984002601856041108) (lf 9002984002601856041108))) (node (node (lf 684626317392527492) (lf 3178773) (lf 6789140487533087719438) (lf 684626317392527492)) (node (lf 125906229502117) (lf 900814494413422636) (lf 125906229502117) (lf 125906229502117)) (node (lf 1663171) (lf 954862082686615582) (lf 1663171) (lf 1663171)) (node (lf 104576584825608356753915930) (lf 828747553519894548) (lf 104576584825608356753915930) (lf 104576584825608356753915930))) (node (node (lf 95667109314694) (lf 3260741) (lf 828744798566744086) (lf 95667109314694)) (node (lf 90673421238059478307651620) (lf 112161125564492) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 128107668906183) (lf 918828890439909420) (lf 128107668906183) (lf 128107668906183)) (node (lf 1990851) (lf 882796796832153638) (lf 1990851) (lf 1990851))) (node (node (lf 117108525670533) (lf 3195245) (lf 8560226089090658467876) (lf 117108525670533)) (node (lf 64324987297813) (lf 7822338300747308433424) (lf 64324987297813) (lf 64324987297813)) (node (lf 7449665551) (lf 963882476215304256) (lf 7449665551) (lf 7449665551)) (node (lf 13429788191944845590604) (lf 1130537660042870852) (lf 13429788191944845590604) (lf 13429788191944845590604)))) (node (node (node (lf 1409392645) (lf 1777849) (lf 1044909887320358920) (lf 1409392645)) (node (lf 121506572181645) (lf 85766202220572) (lf 9076689898154307928120) (lf 121506572181645)) (node (lf 1564851) (lf 810733699129049116) (lf 1564851) (lf 1564851)) (node (lf 103367511432038389123694614) (lf 891797947766325260) (lf 103367511432038389123694614) (lf 103367511432038389123694614))) (node (node (lf 7453250302387237781643) (lf 3490079) (lf 7674674275065304383502) (lf 7453250302387237781643)) (node (lf 1035923583015338118) (lf 819754099167117364) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 117111747289221) (lf 8456241182) (lf 117111747289221) (lf 117111747289221)) (node (lf 1810525) (lf 1130537656821645332) (lf 1810525) (lf 1810525))) (node (node (lf 5435957257) (lf 3359055) (lf 7969930271034297679894) (lf 5435957257)) (node (lf 26941189349415) (lf 684626312492679184) (lf 26941189349415) (lf 26941189349415)) (node (lf 8560262138234951729288) (lf 95665833639982) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 15638241445) (lf 1130538757541249062) (lf 15638241445) (lf 15638241445))) (node (node (lf 47832447049751) (lf 3219847) (lf 1044926379994775590) (lf 47832447049751)) (node (lf 6936804533563976614036) (lf 783709901133430808) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 14027432137) (lf 7896161336625625464904) (lf 14027432137) (lf 14027432137)) (node (lf 16040960233) (lf 972891879123910736) (lf 16040960233) (lf 16040960233)))) (node (node (node (lf 1105927) (lf 14093884496544902529118) (lf 8560262102494514708488) (lf 1105927)) (node (lf 4362330129) (lf 98966985670686) (lf 8707908145663846449220) (lf 4362330129)) (node (lf 4094074925) (lf 918820092333621276) (lf 4094074925) (lf 4094074925)) (node (lf 53332287348821) (lf 738675560569667598) (lf 53332287348821) (lf 53332287348821))) (node (node (lf 112709673787531) (lf 3506477) (lf 7305649324896429572116) (lf 112709673787531)) (node (lf 3825508361) (lf 109962102112320) (lf 3825508361) (lf 3825508361)) (node (lf 1035945575395639430) (lf 117654187327518) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 794719) (lf 1044920335768289302) (lf 794719) (lf 794719))) (node (node (lf 10134659219) (lf 3424599) (lf 882795691481890852) (lf 10134659219)) (node (lf 1071952929991475342) (lf 918813493921300496) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 59929625468997) (lf 98962489475124) (lf 59929625468997) (lf 59929625468997)) (node (lf 7986798663) (lf 138004682096688) (lf 7986798663) (lf 7986798663))) (node (node (lf 963870386017198214) (lf 94568939282476) (lf 7969885243834116915238) (lf 963870386017198214)) (node (lf 93696104730989123407855638) (lf 7527055291976643887128) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 8929188018558074372242) (lf 138002668584987) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 16443662547) (lf 1071975468972752984) (lf 16443662547) (lf 16443662547)))) (node (node (node (lf 11208417415) (lf 3482023) (lf 8707691942095406694412) (lf 11208417415)) (node (lf 10625756967207180632080) (lf 117653516083230) (lf 9076861061328427384936) (lf 10625756967207180632080)) (node (lf 8523341879) (lf 94566321848350) (lf 8523341879) (lf 8523341879)) (node (lf 14564384981) (lf 1130522263255973902) (lf 14564384981) (lf 14564384981))) (node (node (lf 7527046286980775231620) (lf 3277113) (lf 8560181044298291658772) (lf 7527046286980775231620)) (node (lf 11745468587) (lf 10939760704) (lf 11745468587) (lf 11745468587)) (node (lf 48933166948361) (lf 819749694476828716) (lf 48933166948361) (lf 48933166948361)) (node (lf 876647) (lf 1130512369127571492) (lf 876647) (lf 876647))) (node (node (lf 83418980732527781374738436) (lf 3408225) (lf 7305793448880598712356) (lf 83418980732527781374738436)) (node (lf 3691421747) (lf 7822203192758487072784) (lf 3691421747) (lf 3691421747)) (node (lf 130306960629957) (lf 100062001102902) (lf 130306960629957) (lf 130306960629957)) (node (lf 1908967) (lf 1071957876786708536) (lf 1908967) (lf 1908967))) (node (node (lf 48929945329673) (lf 954842291477438480) (lf 1098979471933243440) (lf 48929945329673)) (node (lf 9076653869361651826838) (lf 83571339952152) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 102762974708232082422267924) (lf 1130504670667014152) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 2023543) (lf 1099009161364930670) (lf 2023543) (lf 2023543)))))) (node (node (node (node (node (lf 90117) (lf 13798732086116386390070) (lf 8559919828922833928200) (lf 90117)) (node (lf 84122774184073) (lf 107212048171024) (lf 1044942872669356080) (lf 84122774184073)) (node (lf 31339772813337) (lf 7896125281440327368728) (lf 31339772813337) (lf 31339772813337)) (node (lf 117112149942421) (lf 936833943771676680) (lf 117112149942421) (lf 117112149942421))) (node (node (lf 1677860873) (lf 3227913) (lf 8560181039900245147660) (lf 1677860873)) (node (lf 417827) (lf 13087014942) (lf 417827) (lf 417827)) (node (lf 12819284142) (lf 900815587817930782) (lf 12819284142) (lf 12819284142)) (node (lf 14564368585) (lf 1071941932995690510) (lf 14564368585) (lf 14564368585))) (node (node (lf 3154255887) (lf 3506491) (lf 9076861015148939018260) (lf 3154255887)) (node (lf 1417261) (lf 918844280247222307) (lf 1417261) (lf 1417261)) (node (lf 57730333745161) (lf 963864884029161516) (lf 57730333745161) (lf 57730333745161)) (node (lf 1925349) (lf 1130531060825522212) (lf 1925349) (lf 1925349))) (node (node (lf 99516071190675) (lf 3195235) (lf 8781532974780047196196) (lf 99516071190675)) (node (lf 16308936883) (lf 819734301314039824) (lf 16308936883) (lf 16308936883)) (node (lf 8707854109071898132620) (lf 954863183003811894) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 1908937) (lf 936856485035114564) (lf 1908937) (lf 1908937)))) (node (node (node (lf 1597575) (lf 16577798361) (lf 6789149491433807593480) (lf 1597575)) (node (lf 1269787) (lf 83569326448664) (lf 7305793459875714990136) (lf 1269787)) (node (lf 516139) (lf 963856087935860764) (lf 516139) (lf 516139)) (node (lf 48934106488855) (lf 698139315498287116) (lf 48934106488855) (lf 48934106488855))) (node (node (lf 900803498022609028) (lf 3211543) (lf 8560027918612425900046) (lf 900803498022609028)) (node (lf 1026919682161262724) (lf 954870334929666092) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 55531042086981) (lf 918834384642424862) (lf 55531042086981) (lf 55531042086981)) (node (lf 1810587) (lf 1130512368053829652) (lf 1810587) (lf 1810587))) (node (node (lf 44531361898505) (lf 3227975) (lf 7305739397988488773654) (lf 44531361898505)) (node (lf 130303739125901) (lf 116554675683395) (lf 130303739125901) (lf 130303739125901)) (node (lf 114912455598217) (lf 94566456492076) (lf 114912455598217) (lf 114912455598217)) (node (lf 7852597349) (lf 1130517866820010022) (lf 7852597349) (lf 7852597349))) (node (node (lf 7822230220957885309074) (lf 3482023) (lf 9002983975657512042532) (lf 7822230220957885309074)) (node (lf 93091568025198314593222676) (lf 79173159485456) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 1712209) (lf 116554675683392) (lf 1712209) (lf 1712209)) (node (lf 15906676941) (lf 1130522267014070342) (lf 15906676941) (lf 15906676941)))) (node (node (node (lf 9463472261) (lf 1040507) (lf 7969822176946659196936) (lf 9463472261)) (node (lf 8117414155484147122316) (lf 954870333855924252) (lf 9076861034940148318264) (lf 8117414155484147122316)) (node (lf 1466523) (lf 900805692213428252) (lf 1466523) (lf 1466523)) (node (lf 135804116164807) (lf 1044920335097200652) (lf 135804116164807) (lf 135804116164807))) (node (node (lf 42333143965709) (lf 3277089) (lf 7969885230639977381902) (lf 42333143965709)) (node (lf 2617548809) (lf 918833290969448500) (lf 2617548809) (lf 2617548809)) (node (lf 8412670172895966150788) (lf 109959484866590) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 6241820749) (lf 137998776008726) (lf 6241820749) (lf 6241820749))) (node (node (lf 114908697059465) (lf 3244369) (lf 747687701318516772) (lf 114908697059465)) (node (lf 61026049777679) (lf 702640708720492560) (lf 61026049777679) (lf 61026049777679)) (node (lf 614411) (lf 7896125293534955274286) (lf 614411) (lf 614411)) (node (lf 16443547813) (lf 108862053597232) (lf 16443547813) (lf 16443547813))) (node (node (lf 100615582834835) (lf 3473789) (lf 7305739406784581795878) (lf 100615582834835)) (node (lf 9002857885867424645268) (lf 918817891967811608) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1728595) (lf 954875277631717452) (lf 1728595) (lf 1728595)) (node (lf 1958097) (lf 1130533262801600592) (lf 1958097) (lf 1958097)))) (node (node (node (lf 2617368583) (lf 3187075) (lf 738667307924226060) (lf 2617368583)) (node (lf 6509797401) (lf 4295254046) (lf 8560226107782356140102) (lf 6509797401)) (node (lf 8389107741) (lf 85770229252124) (lf 8389107741) (lf 8389107741)) (node (lf 48934106505241) (lf 85221681004558) (lf 48934106505241) (lf 48934106505241))) (node (node (lf 112709673787525) (lf 3244337) (lf 828743699055116308) (lf 112709673787525)) (node (lf 7046832137) (lf 112163272884288) (lf 7046832137) (lf 7046832137)) (node (lf 40136939708425) (lf 8456732702) (lf 40136939708425) (lf 40136939708425)) (node (lf 6376054815) (lf 1130537656955863062) (lf 6376054815) (lf 6376054815))) (node (node (lf 1220629) (lf 3277145) (lf 1062939679261065252) (lf 1220629)) (node (lf 35737416622125) (lf 79173293162512) (lf 35737416622125) (lf 35737416622125)) (node (lf 100344827939109294114947084) (lf 7896107282434980642868) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 15638257863) (lf 882806692436803640) (lf 15638257863) (lf 15638257863))) (node (node (lf 31337759301653) (lf 89619861585936) (lf 8781623047872106397734) (lf 31337759301653)) (node (lf 105015777091735) (lf 810731502253277208) (lf 105015777091735) (lf 105015777091735)) (node (lf 64327135158341) (lf 698139315229851656) (lf 64327135158341) (lf 64327135158341)) (node (lf 68727329415221) (lf 1071984265065775208) (lf 68727329415221) (lf 68727329415221))))) (node (node (node (node (lf 155655) (lf 16577781975) (lf 7969633025762309292040) (lf 155655)) (node (lf 119307280507017) (lf 89620398456856) (lf 1044943972181000240) (lf 119307280507017)) (node (lf 4362543157) (lf 954846690329395224) (lf 4362543157) (lf 4362543157)) (node (lf 134704738771093) (lf 1044920334828765192) (lf 134704738771093) (lf 134704738771093))) (node (node (lf 84122371432583) (lf 3195149) (lf 9076861010750892507148) (lf 84122371432583)) (node (lf 1466531) (lf 8456265758) (lf 1466531) (lf 1466531)) (node (lf 1597507) (lf 95663954444318) (lf 1597507) (lf 1597507)) (node (lf 977398781112287384) (lf 698140415546802196) (lf 977398781112287384) (lf 977398781112287384))) (node (node (lf 96216999387275) (lf 3408193) (lf 7674584207470803320854) (lf 96216999387275)) (node (lf 24741897609229) (lf 963880282359513160) (lf 24741897609229) (lf 24741897609229)) (node (lf 114912455614661) (lf 7527172396562072010796) (lf 114912455614661) (lf 114912455614661)) (node (lf 1925351) (lf 1130537657895387172) (lf 1925351) (lf 1925351))) (node (node (lf 86321931657349) (lf 3342691) (lf 7969885242734605287460) (lf 86321931657349)) (node (lf 1482805) (lf 954842291477413904) (lf 1482805) (lf 1482805)) (node (lf 7449747531) (lf 100064014630966) (lf 7449747531) (lf 7449747531)) (node (lf 16040943819) (lf 1044942876092203076) (lf 16040943819) (lf 16040943819)))) (node (node (node (lf 1597587) (lf 2007257) (lf 8560036922513145774088) (lf 1597587)) (node (lf 1269907) (lf 89620666892316) (lf 8707746009480191049784) (lf 1269907)) (node (lf 352283) (lf 774704902110019612) (lf 352283) (lf 352283)) (node (lf 52232641372183) (lf 747682759690207244) (lf 52232641372183) (lf 52232641372183))) (node (node (lf 5033271307) (lf 3440925) (lf 6789149494732342476814) (lf 5033271307)) (node (lf 3154436103) (lf 94564442988588) (lf 3154436103) (lf 3154436103)) (node (lf 97926681079912863791333380) (lf 100063880069150) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1826971) (lf 1130522263658627092) (lf 1826971) (lf 1826971))) (node (node (lf 1140957193) (lf 3375433) (lf 8560172038198548529174) (lf 1140957193)) (node (lf 846771849111306380) (lf 117660831187030) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 128107668971721) (lf 7896026214343152943150) (lf 128107668971721) (lf 128107668971721)) (node (lf 7315693637) (lf 1130531060959739942) (lf 7315693637) (lf 7315693637))) (node (node (lf 17044108140563) (lf 3162487) (lf 9076861023945032040484) (lf 17044108140563)) (node (lf 103916265447589) (lf 6420169582758764707864) (lf 103916265447589) (lf 103916265447589)) (node (lf 6510223433) (lf 117656066375744) (lf 6510223433) (lf 6510223433)) (node (lf 1957999) (lf 1130533262130511942) (lf 1957999) (lf 1957999)))) (node (node (node (lf 10000375941) (lf 14020088513050675347548) (lf 7969876220142187741192) (lf 10000375941)) (node (lf 2080612377) (lf 85768349966364) (lf 8707755023276515573828) (lf 2080612377)) (node (lf 2056347) (lf 85768349941788) (lf 2056347) (lf 2056347)) (node (lf 9076798002144061571270) (lf 1071941932861472780) (lf 9076798002144061571270) (lf 9076798002144061571270))) (node (node (lf 42334217805837) (lf 3326247) (lf 8560226076996030562318) (lf 42334217805837)) (node (lf 7046832167) (lf 107214464090164) (lf 7046832167) (lf 7046832167)) (node (lf 127008023060679) (lf 112156629106718) (lf 127008023060679) (lf 127008023060679)) (node (lf 6241755165) (lf 1130511268676403222) (lf 6241755165) (lf 6241755165))) (node (node (lf 936828446616682632) (lf 3342675) (lf 7674593222366639472676) (lf 936828446616682632)) (node (lf 91277957943849737030778894) (lf 702640713149677584) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 1679437) (lf 95665833902126) (lf 1679437) (lf 1679437)) (node (lf 7449944167) (lf 118757658394672) (lf 7449944167) (lf 7449944167))) (node (node (lf 118209782161559) (lf 3383707) (lf 8707691956389057855526) (lf 118209782161559)) (node (lf 65424767508519) (lf 83571205455896) (lf 65424767508519) (lf 65424767508519)) (node (lf 102158438002440724053245970) (lf 963886874932985940) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 1908945) (lf 1130537660848177232) (lf 1908945) (lf 1908945)))) (node (node (node (lf 9597689991) (lf 3260675) (lf 7969732107153134878732) (lf 9597689991)) (node (lf 4362280977) (lf 109955995164702) (lf 8707908146763358076998) (lf 4362280977)) (node (lf 103915929829532) (lf 819749693805658142) (lf 103915929829532) (lf 103915929829532)) (node (lf 53332287234073) (lf 882790748645785614) (lf 53332287234073) (lf 53332287234073))) (node (node (lf 95118293049477) (lf 3391797) (lf 1098959680723877908) (lf 95118293049477)) (node (lf 1400875) (lf 117658683621440) (lf 1400875) (lf 1400875)) (node (lf 57730333745223) (lf 810742495222071340) (lf 57730333745223) (lf 57730333745223)) (node (lf 1827030) (lf 90170355744804) (lf 1827030) (lf 1827030))) (node (node (lf 46731190509587) (lf 3391835) (lf 7231952429390097743908) (lf 46731190509587)) (node (lf 35737416622097) (lf 7379472327789397770256) (lf 35737416622097) (lf 35737416622097)) (node (lf 114912724082829) (lf 954862083492184116) (lf 114912724082829) (lf 114912724082829)) (node (lf 16040911015) (lf 936849887965347896) (lf 16040911015) (lf 16040911015))) (node (node (lf 5972893719) (lf 810737552788455440) (lf 882806686598234160) (lf 5972893719)) (node (lf 100617327796375) (lf 819738701508034584) (lf 100617327796375) (lf 100617327796375)) (node (lf 48933972254741) (lf 738675560167014408) (lf 48933972254741) (lf 48933972254741)) (node (lf 13724904574675183108148) (lf 1130538761970434152) (lf 13724904574675183108148) (lf 13724904574675183108148))))) (node (node (node (node (lf 1106053) (lf 1112522164304265398) (lf 738665108900970504) (lf 1106053)) (node (lf 119309428007061) (lf 89620398735384) (lf 1044949469739221040) (lf 119309428007061)) (node (lf 101717107974297) (lf 774704900767727644) (lf 101717107974297) (lf 101717107974297)) (node (lf 9003002018649834406084) (lf 1071941932593037320) (lf 9003002018649834406084) (lf 9003002018649834406084))) (node (node (lf 110510650499205) (lf 3162383) (lf 7305586271203111387150) (lf 110510650499205)) (node (lf 55528894341157) (lf 94568939257900) (lf 55528894341157) (lf 55528894341157)) (node (lf 680003) (lf 98960341893150) (lf 680003) (lf 680003)) (node (lf 778323) (lf 1130494775867523092) (lf 778323) (lf 778323))) (node (node (lf 783705509597364358) (lf 3178821) (lf 8781388851895389683734) (lf 783705509597364358)) (node (lf 59926672416781) (lf 109964249792584) (lf 59926672416781) (lf 59926672416781)) (node (lf 119311039013063) (lf 7896125292435443646508) (lf 119311039013063) (lf 119311039013063)) (node (lf 1990891) (lf 137999849750566) (lf 1990891) (lf 1990891))) (node (node (lf 117108257235077) (lf 3260777) (lf 9002902910864219226148) (lf 117108257235077)) (node (lf 31339638464533) (lf 79173293441040) (lf 31339638464533) (lf 31339638464533)) (node (lf 7449747471) (lf 109957605818432) (lf 7449747471) (lf 7449747471)) (node (lf 68726792429645) (lf 1071964473856475204) (lf 68726792429645) (lf 68726792429645)))) (node (node (node (lf 1409359877) (lf 16443449529) (lf 891787497708060680) (lf 1409359877)) (node (lf 33537050976269) (lf 878296495806578716) (lf 8560181064089500958776) (lf 33537050976269)) (node (lf 1548459) (lf 783712101364776988) (lf 1548459) (lf 1548459)) (node (lf 103367511432038939215151126) (lf 828747552983023628) (lf 103367511432038939215151126) (lf 103367511432038939215151126))) (node (node (lf 13624254603) (lf 3408159) (lf 882783596853985294) (lf 13624254603)) (node (lf 127005875364007) (lf 900815593925050414) (lf 127005875364007) (lf 127005875364007)) (node (lf 112713432342661) (lf 117653516058654) (lf 112713432342661) (lf 112713432342661)) (node (lf 2056395) (lf 1071941933398343700) (lf 2056395) (lf 2056395))) (node (node (lf 5435957261) (lf 3440973) (lf 7969885235038023893014) (lf 5435957261)) (node (lf 8707709974640019669132) (lf 8456503363) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 8560262142083443769540) (lf 954858784151830574) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 15906709733) (lf 1130534359494672422) (lf 15906709733) (lf 15906709733))) (node (node (lf 47832447000599) (lf 3342711) (lf 891803990382477350) (lf 47832447000599)) (node (lf 134702591025301) (lf 7895909108658213191704) (lf 134702591025301) (lf 134702591025301)) (node (lf 53331750395921) (lf 8456732736) (lf 53331750395921) (lf 53331750395921)) (node (lf 16040943791) (lf 1130537660177088582) (lf 16040943791) (lf 16040943791)))) (node (node (node (lf 13221666949) (lf 114852565098911132447113276) (lf 8560181037701221892104) (lf 13221666949)) (node (lf 2080579601) (lf 94562496643102) (lf 8560262135479863541828) (lf 2080579601)) (node (lf 4362575917) (lf 7896107269240841109532) (lf 4362575917) (lf 4362575917)) (node (lf 9076798002144061472918) (lf 698140415144149006) (lf 9076798002144061472918) (lf 9076798002144061472918))) (node (node (lf 81000834017453136398098436) (lf 3326251) (lf 9076861011850404134926) (lf 81000834017453136398098436)) (node (lf 3825606693) (lf 100066497658934) (lf 3825606693) (lf 3825606693)) (node (lf 963880284776317062) (lf 116554675683358) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 14832738461) (lf 1130517865746268182) (lf 14832738461) (lf 14832738461))) (node (node (lf 1204243) (lf 3490133) (lf 8781397866791225835556) (lf 1204243)) (node (lf 131403384938639) (lf 819734300642754576) (lf 131403384938639) (lf 131403384938639)) (node (lf 59928820162629) (lf 918833285130879028) (lf 59928820162629) (lf 59928820162629)) (node (lf 7986864231) (lf 129752774836272) (lf 7986864231) (lf 7986864231))) (node (node (lf 963853893275631750) (lf 3506559) (lf 8560172046994641551398) (lf 963853893275631750)) (node (lf 65424633159703) (lf 7895981166252251250712) (lf 65424633159703) (lf 65424633159703)) (node (lf 16309215443) (lf 117656200675414) (lf 16309215443) (lf 16309215443)) (node (lf 7852679251) (lf 1130531064315183192) (lf 7852679251) (lf 7852679251)))) (node (node (node (lf 10134610055) (lf 3326211) (lf 828739301008605196) (lf 10134610055)) (node (lf 10625612833327407104016) (lf 112163272884254) (lf 8707908156658962727000) (lf 10625612833327407104016)) (node (lf 8523358271) (lf 954857684640038942) (lf 8523358271) (lf 8523358271)) (node (lf 12691792317210438467608) (lf 936833944174329870) (lf 12691792317210438467608) (lf 12691792317210438467608))) (node (node (lf 7526974222789667537028) (lf 3359031) (lf 7305793440084505690132) (lf 7526974222789667537028)) (node (lf 3154468875) (lf 10939531328) (lf 3154468875) (lf 3154468875)) (node (lf 57729796874309) (lf 7896017206044386557996) (lf 57729796874309) (lf 57729796874309)) (node (lf 843877) (lf 882795697320525860) (lf 843877) (lf 843877))) (node (node (lf 46732801187861) (lf 3539291) (lf 8560118002699601379364) (lf 46732801187861)) (node (lf 4362477585) (lf 783705504295010320) (lf 4362477585) (lf 4362477585)) (node (lf 130306155323589) (lf 918834384642506806) (lf 130306155323589) (lf 130306155323589)) (node (lf 9076870068535266164902) (lf 1130531062167699512) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 3825410069) (lf 107212047908880) (lf 1044936275599491120) (lf 3825410069)) (node (lf 9076653869361651925158) (lf 963853888912883736) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 102762974726248130400632900) (lf 85221278351368) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 16443547829) (lf 1130537662727225452) (lf 16443547829) (lf 16443547829))))) (node (node (node (node (lf 1597573) (lf 16577896633) (lf 7969732104954111623176) (lf 1597573)) (node (lf 972878684850667668) (lf 918841536568459288) (lf 1062977062656868400) (lf 972878684850667668)) (node (lf 101717040857240) (lf 85766202179612) (lf 101717040857240) (lf 101717040857240)) (node (lf 9003002017000365523092) (lf 1107970729612066824) (lf 9003002017000365523092) (lf 9003002017000365523092))) (node (node (lf 7379382255801213173892) (lf 3195157) (lf 7231862345302922264590) (lf 7379382255801213173892)) (node (lf 125906229436549) (lf 918828887084204067) (lf 125906229436549) (lf 125906229436549)) (node (lf 1728707) (lf 98962489376798) (lf 1728707) (lf 1728707)) (node (lf 1827037) (lf 1130504671472320532) (lf 1827037) (lf 1827037))) (node (node (lf 1187857) (lf 3293509) (lf 891795194289455126) (lf 1187857)) (node (lf 90673421184014633310388236) (lf 112156629106755) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 119310502125705) (lf 7896161321232462676012) (lf 119310502125705) (lf 119310502125705)) (node (lf 1990819) (lf 1130511269750145062) (lf 1990819) (lf 1990819))) (node (node (lf 117110136348821) (lf 3244397) (lf 9002947946860493013028) (lf 117110136348821)) (node (lf 93089501971846011145191444) (lf 7896125277042280857616) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 12322920488879407054918) (lf 112156629106752) (lf 12322920488879407054918) (lf 12322920488879407054918)) (node (lf 13429788191944845590572) (lf 1130538759554515012) (lf 13429788191944845590572) (lf 13429788191944845590572)))) (node (node (node (lf 2483134469) (lf 15638143161) (lf 1098953083654111240) (lf 2483134469)) (node (lf 846763051944411276) (lf 89620667170844) (lf 7969930289725995352120) (lf 846763051944411276)) (node (lf 1564843) (lf 7379508363183486566428) (lf 1564843) (lf 1564843)) (node (lf 119311441748167) (lf 1130512367516958732) (lf 119311441748167) (lf 119311441748167))) (node (node (lf 1155085) (lf 3522847) (lf 7305793436785970806798) (lf 1155085)) (node (lf 1035927981061849222) (lf 98966985769012) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 8412670172896167502018) (lf 918844280247222302) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 6510321749) (lf 738675561106538518) (lf 6510321749) (lf 6510321749))) (node (node (lf 44533509398537) (lf 3408207) (lf 8560226081394077073430) (lf 44533509398537)) (node (lf 26941189316623) (lf 7526956208386795044880) (lf 26941189316623) (lf 26941189316623)) (node (lf 8560262142083443769480) (lf 95665967857710) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 16443613413) (lf 101165472088112) (lf 16443613413) (lf 16443613413))) (node (node (lf 84022336846697872777953286) (lf 3375485) (lf 1071947978161651750) (lf 84022336846697872777953286)) (node (lf 9002857885867424759972) (lf 810731499300306968) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 114912724066449) (lf 954873078608461896) (lf 114912724066449) (lf 114912724066449)) (node (lf 1958125) (lf 1130522267685158992) (lf 1958125) (lf 1958125)))) (node (node (node (lf 1543577607) (lf 14093884496544902398014) (lf 8707908112678497615880) (lf 1543577607)) (node (lf 6509813777) (lf 98960543219742) (lf 9003074065242245660740) (lf 6509813777)) (node (lf 4094074909) (lf 918820094212669468) (lf 4094074909) (lf 4094074909)) (node (lf 48934106603593) (lf 738668412469018638) (lf 48934106603593) (lf 48934106603593))) (node (node (lf 95118293049483) (lf 3408175) (lf 7674584206371291693076) (lf 95118293049483)) (node (lf 7046897701) (lf 109955995164736) (lf 7046897701) (lf 7046897701)) (node (lf 1646665) (lf 117656066375710) (lf 1646665) (lf 1646665)) (node (lf 8523620447) (lf 1130531059885998102) (lf 8523620447) (lf 8523620447))) (node (node (lf 12013707411) (lf 3490135) (lf 891802890870849572) (lf 12013707411)) (node (lf 1071961176664260750) (lf 954842291477135376) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 59928551661581) (lf 98964368523316) (lf 59928551661581) (lf 59928551661581)) (node (lf 7986798631) (lf 134150821412912) (lf 7986798631) (lf 7986798631))) (node (node (lf 963870385950048390) (lf 684626312694005776) (lf 8707755006783841157158) (lf 963870385950048390)) (node (lf 93696104703966975552176150) (lf 783709904489005080) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 1744981) (lf 130852286586990) (lf 1744981) (lf 1744981)) (node (lf 16577880275) (lf 1130537661385048152) (lf 16577880275) (lf 16577880275)))) (node (node (node (lf 13355901063) (lf 3514795) (lf 7305793435686459179020) (lf 13355901063)) (node (lf 1335331) (lf 117660831105054) (lf 9076870070726705397868) (lf 1335331)) (node (lf 4228243487) (lf 94566456066078) (lf 4228243487) (lf 4228243487)) (node (lf 119311441764505) (lf 1044920335231418382) (lf 119311441764505) (lf 119311441764505))) (node (node (lf 7527046286980976582788) (lf 3359035) (lf 8560262109091584475156) (lf 7527046286980976582788)) (node (lf 11611234443) (lf 8322048064) (lf 11611234443) (lf 11611234443)) (node (lf 57729259970569) (lf 819749696624312364) (lf 57729259970569) (lf 57729259970569)) (node (lf 942183) (lf 936838892849070116) (lf 942183) (lf 942183))) (node (node (lf 83418980840616371656237074) (lf 3490145) (lf 7674728330355460833316) (lf 83418980840616371656237074)) (node (lf 7717953587) (lf 783705506442493968) (lf 7717953587) (lf 7717953587)) (node (lf 130305886822541) (lf 100063880151094) (lf 130305886822541) (lf 130305886822541)) (node (lf 15638257865) (lf 1130534360702631992) (lf 15638257865) (lf 15638257865))) (node (node (lf 48932092846101) (lf 963849490866135056) (lf 1107986671322202160) (lf 48932092846101)) (node (lf 9076653868811560468630) (lf 7822320290746845429784) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 102762974726246480931749908) (lf 882790748243132424) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 69826975260759) (lf 1108016360619688046) (lf 69826975260759) (lf 69826975260759)))))) (node (node (node (node (node (lf 155653) (lf 13798700558169410289718) (lf 5534662808028219293704) (lf 155653)) (node (lf 101715094462613) (lf 79173293465616) (lf 1062957271447273520) (lf 101715094462613)) (node (lf 4362543159) (lf 918817893310365720) (lf 4362543159) (lf 4362543159)) (node (lf 121510599237781) (lf 1130517864806744072) (lf 121510599237781) (lf 121510599237781))) (node (node (lf 4899086345) (lf 3260681) (lf 8560262104693537964044) (lf 4899086345)) (node (lf 1351843) (lf 10939760670) (lf 1351843) (lf 1351843)) (node (lf 4362592313) (lf 918829986595848222) (lf 4362592313) (lf 4362592313)) (node (lf 119311307448473) (lf 1130534357884059662) (lf 119311307448473) (lf 119311307448473))) (node (node (lf 2080497671) (lf 3522875) (lf 738672805482364950) (lf 2080497671)) (node (lf 26941055131685) (lf 918844286085726280) (lf 26941055131685) (lf 26941055131685)) (node (lf 99135754527527676485877828) (lf 94564442964012) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 1990885) (lf 1062939682415673380) (lf 1990885) (lf 1990885))) (node (node (lf 117108257235091) (lf 3228003) (lf 9002893903664964468772) (lf 117108257235091)) (node (lf 12282388627) (lf 819734303461523472) (lf 12282388627) (lf 12282388627)) (node (lf 8707854107422429315212) (lf 963870382258569270) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 7449976939) (lf 1130517868833275972) (lf 7449976939) (lf 7449976939)))) (node (node (node (lf 1204363) (lf 16577798329) (lf 7231871349203642138632) (lf 1204363)) (node (lf 237595) (lf 89620398997528) (lf 7674728341350577111096) (lf 237595)) (node (lf 516123) (lf 85768349663260) (lf 516123) (lf 516123)) (node (lf 65426915254295) (lf 1130484879725854732) (lf 65426915254295) (lf 65426915254295))) (node (node (lf 1138699) (lf 3277079) (lf 8781388847497343172622) (lf 1138699)) (node (lf 8412526040113556504708) (lf 963877534184423468) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 46734412128261) (lf 954863182198259742) (lf 46734412128261) (lf 46734412128261)) (node (lf 1827027) (lf 936833944576983060) (lf 1827027) (lf 1827027))) (node (node (lf 3288473615) (lf 3260743) (lf 7674674279463350894614) (lf 3288473615)) (node (lf 103915460010125) (lf 116561319559252) (lf 103915460010125) (lf 103915460010125)) (node (lf 128107668906181) (lf 810743594733699118) (lf 128107668906181) (lf 128107668906181)) (node (lf 7047258181) (lf 972868789379727398) (lf 7047258181) (lf 7047258181))) (node (node (lf 7822230218758660702340) (lf 3178869) (lf 8707908128071660404772) (lf 7822230218758660702340)) (node (lf 101716973740197) (lf 79173293703184) (lf 101716973740197) (lf 101716973740197)) (node (lf 5436448841) (lf 116556554731584) (lf 5436448841) (lf 5436448841)) (node (lf 15906676909) (lf 1044943975603830854) (lf 15906676909) (lf 15906676909)))) (node (node (node (lf 10000343173) (lf 2056435) (lf 8560117987306438590472) (lf 10000343173)) (node (lf 2080563215) (lf 963877533110681628) (lf 7674737355146901635140) (lf 2080563215)) (node (lf 2056371) (lf 918820090991345692) (lf 2056371) (lf 2056371)) (node (lf 135804653068487) (lf 1130531059214909452) (lf 135804653068487) (lf 135804653068487))) (node (node (lf 42334217707533) (lf 3227941) (lf 8560181040999756775438) (lf 42334217707533)) (node (lf 7046750245) (lf 954862087988478004) (lf 7046750245) (lf 7046750245)) (node (lf 1630279) (lf 109959619084318) (lf 1630279) (lf 1630279)) (node (lf 8389369941) (lf 828747553654112278) (lf 8389369941) (lf 8389369941))) (node (node (lf 114908697043081) (lf 3342673) (lf 6789149506826970382372) (lf 114908697043081)) (node (lf 91276186993368266130636814) (lf 6346382602065745772560) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 15772262603) (lf 918829987938271278) (lf 15772262603) (lf 15772262603)) (node (lf 15369543845) (lf 138001997414448) (lf 15369543845) (lf 15369543845))) (node (node (lf 118207768879251) (lf 3506557) (lf 7674674288259443916838) (lf 118207768879251)) (node (lf 1499191) (lf 954846689523646488) (lf 1499191) (lf 1499191)) (node (lf 5839167571) (lf 963882476886474828) (lf 5839167571) (lf 5839167571)) (node (lf 1941737) (lf 1071971070926241872) (lf 1941737) (lf 1941737)))) (node (node (node (lf 4764852231) (lf 3195139) (lf 6789140486433576091660) (lf 4764852231)) (node (lf 4362313745) (lf 10939269150) (lf 9076734941847163109446) (lf 4362313745)) (node (lf 12685058221) (lf 85770363469852) (lf 12685058221) (lf 12685058221)) (node (lf 53332287332425) (lf 137998239137806) (lf 53332287332425) (lf 53332287332425))) (node (node (lf 95118293082253) (lf 3326257) (lf 972858889278455828) (lf 95118293082253)) (node (lf 7046897673) (lf 116559171977280) (lf 7046897673) (lf 7046897673)) (node (lf 48933703852103) (lf 783720897457799212) (lf 48933703852103) (lf 48933703852103)) (node (lf 1040479) (lf 1130538756467507222) (lf 1040479) (lf 1040479))) (node (node (lf 15944596496403) (lf 3293529) (lf 1071946878650023972) (lf 15944596496403)) (node (lf 26941189365777) (lf 6420241635954756255760) (lf 26941189365777) (lf 26941189365777)) (node (lf 100344827939107644646129676) (lf 900818887963639860) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 15638257831) (lf 1130511270958104632) (lf 15638257831) (lf 15638257831))) (node (node (lf 48929945346069) (lf 79169333739536) (lf 8707908129171172032550) (lf 48929945346069)) (node (lf 101717107859607) (lf 819738699360550936) (lf 101717107859607) (lf 101717107859607)) (node (lf 46734814781461) (lf 1130484879457419272) (lf 46734814781461) (lf 46734814781461)) (node (lf 68727329300533) (lf 1130534363923857512) (lf 68727329300533) (lf 68727329300533))))) (node (node (node (node (lf 548871) (lf 16577781943) (lf 8559928836122088685576) (lf 548871)) (node (lf 119309428007063) (lf 83567380250648) (lf 1062958370958917680) (lf 119309428007063)) (node (lf 3825639449) (lf 963853889584152600) (lf 3825639449) (lf 3825639449)) (node (lf 134705007206597) (lf 1130531058946473992) (lf 134705007206597) (lf 134705007206597))) (node (node (lf 110510650499207) (lf 3244301) (lf 6051198666989325418510) (lf 110510650499207)) (node (lf 1351717) (lf 783720904101576748) (lf 1351717) (lf 1351717)) (node (lf 565315) (lf 95665833492510) (lf 565315) (lf 565315)) (node (lf 761939) (lf 738675560972320788) (lf 761939) (lf 761939))) (node (node (lf 96216999387271) (lf 3473729) (lf 7969732112650693017622) (lf 96216999387271)) (node (lf 59926403964965) (lf 963880284506996808) (lf 59926403964965) (lf 59926403964965)) (node (lf 119310502125765) (lf 7896107278036934131756) (lf 119310502125765) (lf 119310502125765)) (node (lf 1990887) (lf 1107975678689460260) (lf 1990887) (lf 1990887))) (node (node (lf 99516339658901) (lf 3178857) (lf 8560181053094384680996) (lf 99516339658901)) (node (lf 31339638579221) (lf 963849490866372624) (lf 31339638579221) (lf 31339638579221)) (node (lf 6376005703) (lf 918844280247222336) (lf 6376005703) (lf 6376005703)) (node (lf 9224444023324234301610) (lf 1130531062973005892) (lf 9224444023324234301610) (lf 9224444023324234301610)))) (node (node (node (lf 7158066364012550996100) (lf 2007225) (lf 9002758780282980319240) (lf 7158066364012550996100)) (node (lf 1269899) (lf 85766403506204) (lf 9002893914660080746552) (lf 1269899)) (node (lf 94905178124558540946620442) (lf 7527046286976412385308) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 65426780905495) (lf 1130494775330652172) (lf 65426780905495) (lf 65426780905495))) (node (node (lf 2885804043) (lf 3490077) (lf 7969741115451901263886) (lf 2885804043)) (node (lf 6912663591) (lf 107213927219244) (lf 6912663591) (lf 6912663591)) (node (lf 97926681115941660810297348) (lf 109955995140126) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1728715) (lf 1044920335634071572) (lf 1728715) (lf 1728715))) (node (node (lf 26939175837705) (lf 3424585) (lf 8707745990788493377558) (lf 26939175837705)) (node (lf 1062952877763674276) (lf 10939760736) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 119311039013001) (lf 819750796135940142) (lf 119311039013001) (lf 119311039013001)) (node (lf 7315693605) (lf 1062940781927301158) (lf 7315693605) (lf 7315693605))) (node (node (lf 17044108140551) (lf 3252619) (lf 9076870031144286797860) (lf 17044108140551)) (node (lf 103916265447573) (lf 702645109048705048) (lf 103916265447573) (lf 103916265447573)) (node (lf 5436416017) (lf 117656200593472) (lf 5436416017) (lf 5436416017)) (node (lf 8523735147) (lf 1071965573368102982) (lf 8523735147) (lf 8523735147)))) (node (node (node (lf 11074117765) (lf 14020088513050675347516) (lf 8560172030501967134728) (lf 11074117765)) (node (lf 2080612369) (lf 107212853477404) (lf 9002902928456405270596) (lf 2080612369)) (node (lf 9224227824150015983770) (lf 85770228989980) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 8191327264458147414166) (lf 1130534357749841932) (lf 8191327264458147414166) (lf 8191327264458147414166))) (node (node (lf 80999653353768227677749252) (lf 3424553) (lf 8560262105793049591822) (lf 80999653353768227677749252)) (node (lf 3825524745) (lf 98964502765620) (lf 3825524745) (lf 3825524745)) (node (lf 118210990497927) (lf 112158508154910) (lf 118210990497927) (lf 118210990497927)) (node (lf 8389369885) (lf 891797948437413910) (lf 8389369885) (lf 8389369885))) (node (node (lf 114358941237388) (lf 3375445) (lf 7969741127546529169444) (lf 114358941237388)) (node (lf 96218744414351) (lf 774698303697960976) (lf 96218744414351) (lf 96218744414351)) (node (lf 44535388921925) (lf 95665968119854) (lf 44535388921925) (lf 44535388921925)) (node (lf 7986815079) (lf 138003205521456) (lf 7986815079) (lf 7986815079))) (node (node (lf 118209782145171) (lf 3408255) (lf 7305793449980110340134) (lf 118209782145171)) (node (lf 65424767508503) (lf 83571339673624) (lf 65424767508503) (lf 65424767508503)) (node (lf 14430150867) (lf 116556554829908) (lf 14430150867) (lf 14430150867)) (node (lf 130857723298000) (lf 1107999867945271376) (lf 130857723298000) (lf 130857723298000)))) (node (node (node (lf 10134560903) (lf 3285391) (lf 8560027917512914272268) (lf 10134560903)) (node (lf 6509764625) (lf 109964249595934) (lf 9076861042636729712710) (lf 6509764625)) (node (lf 4362592311) (lf 94562295316510) (lf 4362592311) (lf 4362592311)) (node (lf 12691792317210438565960) (lf 1130511268139532302) (lf 12691792317210438565960) (lf 12691792317210438565960))) (node (node (lf 112710479093893) (lf 3424565) (lf 7969822183543728963604) (lf 112710479093893)) (node (lf 3154485291) (lf 117653516083264) (lf 3154485291) (lf 3154485291)) (node (lf 48933166964745) (lf 7379508371979579588652) (lf 48933166964745) (lf 48933166964745)) (node (lf 6510338137) (lf 137999715532836) (lf 6510338137) (lf 6510338137))) (node (node (lf 29139004497941) (lf 3440987) (lf 7305739405685070168100) (lf 29139004497941)) (node (lf 4362477613) (lf 7527046280379342618640) (lf 4362477613) (lf 4362477613)) (node (lf 130305886871749) (lf 98964368785460) (lf 130305886871749) (lf 130305886871749)) (node (lf 16577781959) (lf 1130517868027969592) (lf 16577781959) (lf 16577781959))) (node (node (lf 48929945346057) (lf 810727102260609040) (lf 891813885987192880) (lf 48929945346057)) (node (lf 105015642742935) (lf 900803493190172696) (lf 105015642742935) (lf 105015642742935)) (node (lf 64327403610133) (lf 1130493675550572552) (lf 64327403610133) (lf 64327403610133)) (node (lf 16443662549) (lf 1071986464089030764) (lf 16443662549) (lf 16443662549))))) (node (node (node (node (lf 1138821) (lf 2023669) (lf 6789140484234552836104) (lf 1138821)) (node (lf 119309428007049) (lf 83567380529176) (lf 1044953867785797680) (lf 119309428007049)) (node (lf 12416639157) (lf 783712100156686364) (lf 12416639157) (lf 12416639157)) (node (lf 8117540287063797563540) (lf 1130534357481406472) (lf 8117540287063797563540) (lf 8117540287063797563540))) (node (node (lf 110511187370117) (lf 3244303) (lf 6125057700878335901710) (lf 110511187370117)) (node (lf 88255274414894044026257412) (lf 94562496806956) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 1614019) (lf 900818886352863262) (lf 1614019) (lf 1614019)) (node (lf 778315) (lf 85222083657748) (lf 778315) (lf 778315))) (node (node (lf 95667176464522) (lf 3195205) (lf 9002749780780306956310) (lf 95667176464522)) (node (lf 59926403915789) (lf 954875276826345507) (lf 59926403915789) (lf 59926403915789)) (node (lf 128107132035271) (lf 918828888426643500) (lf 128107132035271) (lf 128107132035271)) (node (lf 1925315) (lf 828753601303609382) (lf 1925315) (lf 1925315))) (node (node (lf 117110136316053) (lf 3309929) (lf 9076689887159191650340) (lf 117110136316053)) (node (lf 64325255864357) (lf 7896107262643771342864) (lf 64325255864357) (lf 64325255864357)) (node (lf 7449698375) (lf 109959484866624) (lf 7449698375) (lf 7449698375)) (node (lf 68726792429613) (lf 1130534361507938372) (lf 68726792429613) (lf 68726792429613)))) (node (node (node (lf 2483101701) (lf 1908953) (lf 936823494652854280) (lf 2483101701)) (node (lf 85837127663780156267462668) (lf 783715955829489692) (lf 8707755016679445807160) (lf 85837127663780156267462668)) (node (lf 1548443) (lf 783712103512260636) (lf 1548443) (lf 1548443)) (node (lf 103367511405016791359471638) (lf 882790748511567884) (lf 103367511405016791359471638) (lf 103367511405016791359471638))) (node (node (lf 11476787339) (lf 3440927) (lf 891790796242944014) (lf 11476787339)) (node (lf 819750800901554310) (lf 918829992434565166) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 117111478853765) (lf 6442975262) (lf 117111478853765) (lf 117111478853765)) (node (lf 1663131) (lf 1130534358286712852) (lf 1663131) (lf 1663131))) (node (node (lf 44533509398541) (lf 3457357) (lf 8560181045397803286550) (lf 44533509398541)) (node (lf 1062952877763625100) (lf 684626310210977808) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 7969930299079227113608) (lf 963865983540789294) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 16443580645) (lf 1098969578946330662) (lf 16443580645) (lf 16443580645))) (node (node (lf 30238650327059) (lf 3449251) (lf 936839987327270950) (lf 30238650327059)) (node (lf 103915996881045) (lf 702645111196188696) (lf 103915996881045) (lf 103915996881045)) (node (lf 53331750363153) (lf 7822338331533634011208) (lf 53331750363153) (lf 53331750363153)) (node (lf 16040911023) (lf 1107994370387132486) (lf 16040911023) (lf 16040911023)))) (node (node (node (lf 13221798021) (lf 69826975227999) (lf 7969930263337716285448) (lf 13221798021)) (node (lf 4362330137) (lf 107213926793246) (lf 8707836088069808390212) (lf 4362330137)) (node (lf 4362575901) (lf 900805693824106524) (lf 4362575901) (lf 4362575901)) (node (lf 9076798001593970114710) (lf 1130485979371716622) (lf 9076798001593970114710) (lf 9076798001593970114710))) (node (node (lf 86321394720907) (lf 3391789) (lf 738671705970737172) (lf 86321394720907)) (node (lf 3288637449) (lf 100062001127478) (lf 3288637449) (lf 3288637449)) (node (lf 1035937878814244998) (lf 116556554731550) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 121510263619740) (lf 972862741730230294) (lf 121510263619740) (lf 121510263619740))) (node (node (lf 1543675923) (lf 3539285) (lf 9002758795676143108132) (lf 1543675923)) (node (lf 855780147877691534) (lf 79169132412944) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 44535388872717) (lf 954862082686713908) (lf 44535388872717) (lf 44535388872717)) (node (lf 7449927751) (lf 138004547862576) (lf 7449927751) (lf 7449927751))) (node (node (lf 963870386017198226) (lf 3539327) (lf 8707745999584586399782) (lf 963870386017198226)) (node (lf 93694038668630720082395158) (lf 774702705234247704) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 14430134419) (lf 8456732768) (lf 14430134419) (lf 14430134419)) (node (lf 7986896979) (lf 1062968269717995608) (lf 7986896979) (lf 7986896979)))) (node (node (node (lf 11208351879) (lf 3350935) (lf 936825693676109836) (lf 11208351879)) (node (lf 10625756948515482959888) (lf 116553870237726) (lf 9003056061838852423768) (lf 10625756948515482959888)) (node (lf 4228309039) (lf 963864884028997662) (lf 4228309039) (lf 4228309039)) (node (lf 12691792317210304249880) (lf 1130517865209397262) (lf 12691792317210304249880) (lf 12691792317210304249880))) (node (node (lf 7527046280383705464964) (lf 3408183) (lf 8560172037099036901396) (lf 7527046280383705464964)) (node (lf 7181033515) (lf 6442999872) (lf 7181033515) (lf 7181033515)) (node (lf 44535120437257) (lf 810742497369554988) (lf 44535120437257) (lf 44535120437257)) (node (lf 942181) (lf 1130511269615927332) (lf 942181) (lf 942181))) (node (node (lf 46732801122309) (lf 3318163) (lf 8707691955289546227748) (lf 46732801122309)) (node (lf 11215908654132681342992) (lf 7379481334988652527632) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 114912724033677) (lf 954863182198341686) (lf 114912724033677) (lf 114912724033677)) (node (lf 1908841) (lf 1062950677531951160) (lf 1908841) (lf 1908841))) (node (node (lf 5972893717) (lf 918813493921341456) (lf 1062950674377408560) (lf 5972893717)) (node (lf 9076653869361651925142) (lf 83569326686232) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 102762089264516544363790356) (lf 137997836484616) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 16443416757) (lf 1108015261108060268) (lf 16443416757) (lf 16443416757))))) (node (node (node (node (lf 1138823) (lf 2023657) (lf 8707601867903835865096) (lf 1138823)) (node (lf 7969822186296669536392) (lf 954852741401444376) (lf 1071984262045827120) (lf 7969822186296669536392)) (node (lf 499755) (lf 900805692213149724) (lf 499755) (lf 499755)) (node (lf 9003002018649834291348) (lf 1130538755527983112) (lf 9003002018649834291348) (lf 9003002018649834291348))) (node (node (lf 900799099506311300) (lf 3277077) (lf 7305649321597894688782) (lf 900799099506311300)) (node (lf 810742502000967812) (lf 918828892922937388) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 1613893) (lf 98964368424990) (lf 1613893) (lf 1613893)) (node (lf 1810643) (lf 882790749048438804) (lf 1810643) (lf 1810643))) (node (node (lf 1140973581) (lf 3342661) (lf 936831191234248726) (lf 1140973581)) (node (lf 90673421238059478307651596) (lf 112163273048140) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 128106595147913) (lf 954857685445673004) (lf 128106595147913) (lf 128106595147913)) (node (lf 8929278100447367282850) (lf 891803996086911014) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 117110136283269) (lf 3309933) (lf 9076734923155465437220) (lf 117110136283269)) (node (lf 93091568025198314593337380) (lf 918813495263854608) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 12322848423588385046542) (lf 112158508154944) (lf 12322848423588385046542) (lf 12322848423588385046542)) (node (lf 13429720636300764741676) (lf 936857584546742342) (lf 13429720636300764741676) (lf 13429720636300764741676)))) (node (node (node (lf 4630618117) (lf 1108019664322756792) (lf 7231952413996934955016) (lf 4630618117)) (node (lf 990878240020267148) (lf 85766403784732) (lf 8560226100085774745656) (lf 990878240020267148)) (node (lf 1564827) (lf 810733701276532764) (lf 1564827) (lf 1564827)) (node (lf 122610110881991) (lf 936833944040112140) (lf 122610110881991) (lf 122610110881991))) (node (node (lf 24740957888523) (lf 3178785) (lf 8560172033800502018062) (lf 24740957888523)) (node (lf 8486322024707295297670) (lf 98960543318068) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 7822338331541218279556) (lf 954873077803057182) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 6510321741) (lf 747682760361295894) (lf 6510321741) (lf 6510321741))) (node (node (lf 5436219409) (lf 3440975) (lf 8560262110191096102934) (lf 5436219409)) (node (lf 61026184060967) (lf 7822104113566684741648) (lf 61026184060967) (lf 61026184060967)) (node (lf 8560262142083443753096) (lf 7527172397661583638574) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 15906676933) (lf 138001057775664) (lf 15906676933) (lf 15906676933))) (node (node (lf 84023517438318590189256710) (lf 3391869) (lf 1098969576328527910) (lf 84023517438318590189256710)) (node (lf 9002857885867424759956) (lf 819738698689265688) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 14027432081) (lf 963880277863219272) (lf 14027432081) (lf 14027432081)) (node (lf 16040960209) (lf 1044949473161969744) (lf 16040960209) (lf 16040960209)))) (node (node (node (lf 2617319431) (lf 14093884496544365527102) (lf 9076861008551869251592) (lf 2617319431)) (node (lf 6510092319) (lf 107214463729694) (lf 9076861041537218084932) (lf 6510092319)) (node (lf 8389107765) (lf 954848889352650780) (lf 8389107765) (lf 8389107765)) (node (lf 48934106603545) (lf 1130493675953225742) (lf 48934106603545) (lf 48934106603545))) (node (node (lf 112710479093899) (lf 3457327) (lf 8560027921910960783380) (lf 112710479093899)) (node (lf 7046733833) (lf 109964249595968) (lf 7046733833) (lf 7046733833)) (node (lf 44535120453701) (lf 117656200593438) (lf 44535120453701) (lf 44535120453701)) (node (lf 6510338079) (lf 1062934734277804054) (lf 6510338079) (lf 6510338079))) (node (node (lf 14161191059) (lf 3178841) (lf 936838887815643172) (lf 14161191059)) (node (lf 1071961176664227982) (lf 963849490866094096) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 100344827939109294114947140) (lf 98964502741044) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 6912794663) (lf 138005084799024) (lf 6912794663) (lf 6912794663))) (node (node (lf 1253401) (lf 734172510832263184) (lf 7969930279830390702118) (lf 1253401)) (node (lf 93696104730989123407757334) (lf 810731500105793560) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 48933972369477) (lf 698134917183275016) (lf 48933972369477) (lf 48933972369477)) (node (lf 9224480056519836713138) (lf 1130538760896692312) (lf 9224480056519836713138) (lf 9224480056519836713138)))) (node (node (node (lf 13356032135) (lf 3547567) (lf 7969876222341210996748) (lf 13356032135)) (node (lf 303139) (lf 6442737694) (lf 9076897092324469669996) (lf 303139)) (node (lf 8523341871) (lf 810743593928343582) (lf 8523341871) (lf 8523341871)) (node (lf 14564384969) (lf 1130531059349127182) (lf 14564384969) (lf 14564384969))) (node (node (lf 1171471) (lf 3391803) (lf 9002983966861419020308) (lf 1171471)) (node (lf 15772000427) (lf 13087244352) (lf 15772000427) (lf 15772000427)) (node (lf 57730333810761) (lf 900814488306450476) (lf 57730333810761) (lf 57730333810761)) (node (lf 942187) (lf 972867689868099620) (lf 942187) (lf 942187))) (node (node (lf 83418980840614172431630340) (lf 3514795) (lf 7969876235535350530084) (lf 83418980840614172431630340)) (node (lf 92487031301390908245950482) (lf 810727102059282448) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 8707854109071898132676) (lf 7896107283534492270646) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 15638257865) (lf 1130537659237564472) (lf 15638257865) (lf 15638257865))) (node (node (lf 3825410057) (lf 963849490866397200) (lf 891820483057057840) (lf 3825410057)) (node (lf 1515577) (lf 7896107267041817853976) (lf 1515577) (lf 1515577)) (node (lf 102762974726248130400518164) (lf 1130511267736879112) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 69826975260727) (lf 630578717843881992) (lf 69826975260727) (lf 69826975260727)))))) (node (node (node (node (node (lf 286725) (lf 16577880279) (lf 639585917098639368) (lf 286725)) (node (lf 119307280507029) (lf 734172511369134104) (lf 936857579513495600) (lf 119307280507029)) (node (lf 35737953558553) (lf 918817895189413912) (lf 35737953558553) (lf 35737953558553)) (node (lf 134704738771141) (lf 972862740790706184) (lf 134704738771141) (lf 134704738771141))) (node (node (lf 4899151881) (lf 3326217) (lf 8707836057283482812428) (lf 4899151881)) (node (lf 1368227) (lf 8322048030) (lf 1368227) (lf 1368227)) (node (lf 4362543153) (lf 954858784151683102) (lf 4362543153) (lf 4362543153)) (node (lf 14564368537) (lf 1107970730014720014) (lf 14564368537) (lf 14564368537))) (node (node (lf 3154370575) (lf 3350935) (lf 7231862349700968775702) (lf 3154370575)) (node (lf 26941055131661) (lf 918844288233209928) (lf 26941055131661) (lf 26941055131661)) (node (lf 99135164195684672269221896) (lf 94566322012204) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 1876163) (lf 1130533259848810532) (lf 1876163) (lf 1876163))) (node (node (lf 99516339626131) (lf 3260771) (lf 9076680879959936892964) (lf 99516339626131)) (node (lf 16308953267) (lf 900799095143661584) (lf 16308953267) (lf 16308953267)) (node (lf 8707854109071898083468) (lf 963870384271835190) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 16040960235) (lf 972885282054144068) (lf 16040960235) (lf 16040960235)))) (node (node (node (lf 1335435) (lf 16577667257) (lf 7674593206973476683784) (lf 1335435)) (node (lf 253979) (lf 83569326710808) (lf 7969876246530466807864) (lf 253979)) (node (lf 417835) (lf 85770228711452) (lf 417835) (lf 417835)) (node (lf 47834326425623) (lf 738675560435449868) (lf 47834326425623) (lf 47834326425623))) (node (node (lf 1006739467) (lf 3326231) (lf 9002749776382260445198) (lf 1006739467)) (node (lf 1368103) (lf 94564442800163) (lf 1368103) (lf 1368103)) (node (lf 97926681115943860034904130) (lf 963870381587218462) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 1827019) (lf 1130517865612050452) (lf 1827019) (lf 1827019))) (node (node (lf 5435957263) (lf 3293511) (lf 7305793441184017317910) (lf 5435957263)) (node (lf 130303739076749) (lf 116556688949315) (lf 130303739076749) (lf 130303739076749)) (node (lf 119310502109321) (lf 810743596881182766) (lf 119310502109321) (lf 119310502109321)) (node (lf 7047258149) (lf 1130522264866586662) (lf 7047258149) (lf 7047258149))) (node (node (lf 7822230220957885309060) (lf 3195253) (lf 8781695104366632828964) (lf 7822230220957885309060)) (node (lf 101716973740181) (lf 702645106767003672) (lf 101716973740181) (lf 101716973740181)) (node (lf 6510223437) (lf 116556688949312) (lf 6510223437) (lf 6510223437)) (node (lf 15906480301) (lf 1130531063107223622) (lf 15906480301) (lf 15906480301)))) (node (node (node (lf 11074084997) (lf 2056427) (lf 7305793433487435923464) (lf 11074084997)) (node (lf 4228112407) (lf 85768349704220) (lf 7969885260326791331908) (lf 4228112407)) (node (lf 1400987) (lf 954848888547180572) (lf 1400987) (lf 1400987)) (node (lf 122609976533143) (lf 1062934733606715404) (lf 122609976533143) (lf 122609976533143))) (node (node (lf 42333143932933) (lf 3309861) (lf 8707754993589701623822) (lf 42333143932933)) (node (lf 3825606695) (lf 98966986031156) (lf 3825606695) (lf 3825606695)) (node (lf 5839069255) (lf 954875276826345502) (lf 5839069255) (lf 5839069255)) (node (lf 6241820701) (lf 1130504671606538262) (lf 6241820701) (lf 6241820701))) (node (node (lf 79724123619464) (lf 3277139) (lf 7231871364596804927524) (lf 79724123619464)) (node (lf 91277957943850287122169894) (lf 6420169578360718196752) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 13758980235) (lf 954858784957300782) (lf 13758980235) (lf 13758980235)) (node (lf 9003074085041038983332) (lf 114359611818032) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 100615582834823) (lf 3539325) (lf 7969822193439333613606) (lf 100615582834823)) (node (lf 65424767508531) (lf 963853888912605208) (lf 65424767508531) (lf 65424767508531)) (node (lf 7718215763) (lf 112158508318796) (lf 7718215763) (lf 7718215763)) (node (lf 15906709713) (lf 1130534362313244752) (lf 15906709713) (lf 15906709713)))) (node (node (node (lf 4764917767) (lf 3219847) (lf 7305649320498383061004) (lf 4764917767)) (node (lf 6509797393) (lf 4496818206) (lf 8560262136579375169606) (lf 6509797393)) (node (lf 12685058205) (lf 783720896249823262) (lf 12685058205) (lf 12685058205)) (node (lf 53332287332377) (lf 828747553117241358) (lf 53332287332377) (lf 53332287332377))) (node (node (lf 112710479126669) (lf 3162419) (lf 1044916484390125588) (lf 112710479126669)) (node (lf 10920724719606016802824) (lf 116553870237760) (lf 10920724719606016802824) (lf 10920724719606016802824)) (node (lf 57729796874311) (lf 7527055302971760164908) (lf 57729796874311) (lf 57729796874311)) (node (lf 778271) (lf 747687708499165220) (lf 778271) (lf 778271))) (node (node (lf 29138736029715) (lf 3342681) (lf 1098968476816900132) (lf 29138736029715)) (node (lf 4362477615) (lf 6641602564839673528336) (lf 4362477615) (lf 4362477615)) (node (lf 100344827939109294114897932) (lf 7822338320538517733428) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 16577847527) (lf 891813891691561016) (lf 16577847527) (lf 16577847527))) (node (node (lf 1677910025) (lf 107212047630352) (lf 8781695105466144456742) (lf 1677910025)) (node (lf 135802102669479) (lf 7379517368183718068248) (lf 135802102669479) (lf 135802102669479)) (node (lf 64327135158293) (lf 698140414741495816) (lf 64327135158293) (lf 64327135158293)) (node (lf 68727329169461) (lf 1099005862830047336) (lf 68727329169461) (lf 68727329169461))))) (node (node (node (node (lf 155659) (lf 16577650871) (lf 6789068426640514777096) (lf 155659)) (node (lf 101715094446217) (lf 107212584501272) (lf 1098987168514752560) (lf 101715094446217)) (node (lf 4362543129) (lf 83571205996568) (lf 4362543129) (lf 4362543129)) (node (lf 121510330671253) (lf 1062934733338279944) (lf 121510330671253) (lf 121510330671253))) (node (node (lf 110511187370119) (lf 3260685) (lf 6051207674188580175886) (lf 110511187370119)) (node (lf 3557138469) (lf 878297596391964716) (lf 3557138469) (lf 3557138469)) (node (lf 581699) (lf 95665967710238) (lf 581699) (lf 581699)) (node (lf 761931) (lf 1130493676355878932) (lf 761931) (lf 761931))) (node (node (lf 783705509597364358) (lf 3522881) (lf 8560027923010472411158) (lf 783705509597364358)) (node (lf 26941055082509) (lf 109962102308936) (lf 26941055082509) (lf 26941055082509)) (node (lf 128106595147973) (lf 900814489917128748) (lf 128106595147973) (lf 128106595147973)) (node (lf 1892547) (lf 91262686642203) (lf 1892547) (lf 1892547))) (node (node (lf 117108525703317) (lf 3211625) (lf 8707755005684329529380) (lf 117108525703317)) (node (lf 29140480991253) (lf 79171280175120) (lf 29140480991253) (lf 29140480991253)) (node (lf 7449747527) (lf 954873077803057216) (lf 7449747527) (lf 7449747527)) (node (lf 1941613) (lf 1062957274601717828) (lf 1941613) (lf 1941613)))) (node (node (node (lf 1089541) (lf 16443580633) (lf 828737101985349640) (lf 1089541)) (node (lf 1286173) (lf 107212852936732) (lf 7674737348549831868472) (lf 1286173)) (node (lf 1564861) (lf 7895981168451274506268) (lf 1564861) (lf 1564861)) (node (lf 103367511432038939215151174) (lf 85221546786828) (lf 103367511432038939215151174) (lf 103367511432038939215151174))) (node (node (lf 9597722763) (lf 3522845) (lf 9002758783581515202574) (lf 9597722763)) (node (lf 88859811120685952352403462) (lf 94566456254508) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 117111747322053) (lf 112155286831134) (lf 117111747322053) (lf 117111747322053)) (node (lf 2056403) (lf 1130531059751780372) (lf 2056403) (lf 2056403))) (node (node (lf 44531361882121) (lf 3375437) (lf 9002893895968383074326) (lf 44531361882121)) (node (lf 1062944631225090188) (lf 8322285635) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 128107132035209) (lf 819750798149206062) (lf 128107132035209) (lf 128107132035209)) (node (lf 7852564549) (lf 1130533259983028262) (lf 7852564549) (lf 7852564549))) (node (node (lf 30238650343447) (lf 3277175) (lf 828753594659766310) (lf 30238650343447)) (node (lf 101716973625493) (lf 7526974227183351070744) (lf 101716973625493) (lf 101716973625493)) (node (lf 6510223377) (lf 8322285632) (lf 6510223377) (lf 6510223377)) (node (lf 8523735143) (lf 1130534361642156102) (lf 8523735143) (lf 8523735143)))) (node (node (node (lf 13221601413) (lf 14020088513050675216444) (lf 7674737322161552801800) (lf 13221601413)) (node (lf 4362330141) (lf 85770363232284) (lf 7969930296323065118788) (lf 4362330141)) (node (lf 1548349) (lf 85770363207708) (lf 1548349) (lf 1548349)) (node (lf 9076798002144061571222) (lf 1098963530625744908) (lf 9076798002144061571222) (lf 9076798002144061571222))) (node (node (lf 81000833945388945089052676) (lf 3457321) (lf 8781623034677966864398) (lf 81000833945388945089052676)) (node (lf 7046897703) (lf 100066497396790) (lf 7046897703) (lf 7046897703)) (node (lf 127008023044231) (lf 112158642372638) (lf 127008023044231) (lf 127008023044231)) (node (lf 14832804045) (lf 1130512368188047382) (lf 14832804045) (lf 14832804045))) (node (node (lf 114358941237384) (lf 3391829) (lf 8560036937906308562980) (lf 114358941237384)) (node (lf 131403384971431) (lf 783705503086919696) (lf 131403384971431) (lf 131403384971431)) (node (lf 59928551710789) (lf 819754094670823476) (lf 59928551710789) (lf 59928551710789)) (node (lf 7047274567) (lf 127553751547952) (lf 7047274567) (lf 7047274567))) (node (node (lf 118209782145159) (lf 3441023) (lf 7674728331454972461094) (lf 118209782145159)) (node (lf 30239992635415) (lf 774702703086764056) (lf 30239992635415) (lf 30239992635415)) (node (lf 16309199059) (lf 116556689047636) (lf 16309199059) (lf 16309199059)) (node (lf 1990771) (lf 1130538760359821392) (lf 1990771) (lf 1990771)))) (node (node (node (lf 11208302727) (lf 3293443) (lf 8707601870102859120652) (lf 11208302727)) (node (lf 6510092313) (lf 112161125400606) (lf 8560262142076933308496) (lf 6510092313)) (node (lf 4362592303) (lf 900814488306286622) (lf 4362592303) (lf 4362592303)) (node (lf 12691792317210438565912) (lf 891797947900542990) (lf 12691792317210438565912) (lf 12691792317210438565912))) (node (node (lf 112711552966797) (lf 3506485) (lf 8707691946493453205524) (lf 112711552966797)) (node (lf 3020251147) (lf 117660831105088) (lf 3020251147) (lf 3020251147)) (node (lf 57729259986953) (lf 7527082324569524437036) (lf 57729259986953) (lf 57729259986953)) (node (lf 6510288977) (lf 828752501791981604) (lf 6510288977) (lf 6510288977))) (node (node (lf 46731190542357) (lf 3473755) (lf 7674674287159932289060) (lf 46731190542357)) (node (lf 3288702993) (lf 774698307187736592) (lf 3288702993) (lf 3288702993)) (node (lf 130305886871693) (lf 98964503003188) (lf 130305886871693) (lf 130305886871693)) (node (lf 16577781927) (lf 1130522266074546232) (lf 16577781927) (lf 16577781927))) (node (node (lf 48932092846103) (lf 89619861864464) (lf 936849882931986480) (lf 48932092846103)) (node (lf 135801968320663) (lf 918817891968090136) (lf 135801968320663) (lf 135801968320663)) (node (lf 51132995510293) (lf 747682759421771784) (lf 51132995510293) (lf 51132995510293)) (node (lf 16443662517) (lf 1130534364192292972) (lf 16443662517) (lf 16443662517))))) (node (node (node (node (lf 1204357) (lf 16577896681) (lf 7305649318299359805448) (lf 1204357)) (node (lf 828746454143238280) (lf 107212584779800) (lf 1062968266563715120) (lf 828746454143238280)) (node (lf 12416639129) (lf 810733698323562524) (lf 12416639129) (lf 12416639129)) (node (lf 9003002018649834406036) (lf 1098963530357309448) (lf 9003002018649834406036) (lf 9003002018649834406036))) (node (node (lf 110511187435657) (lf 3260687) (lf 738668407435853838) (lf 110511187435657)) (node (lf 99517413499013) (lf 107213926957100) (lf 99517413499013) (lf 99517413499013)) (node (lf 1630403) (lf 918833285130780702) (lf 1630403) (lf 1630403)) (node (lf 680011) (lf 137998641790996) (lf 680011) (lf 680011))) (node (node (lf 95667176464518) (lf 3227973) (lf 747680004737122326) (lf 95667176464518)) (node (lf 90671650296583557193433100) (lf 954875284275494988) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 114912455614601) (lf 918828890305691692) (lf 114912455614601) (lf 114912455614601)) (node (lf 1925283) (lf 1130504672680280102) (lf 1925283) (lf 1925283))) (node (node (lf 99516339626117) (lf 3178861) (lf 7969930278730879074340) (lf 99516339626117)) (node (lf 64325255864341) (lf 900799096754339856) (lf 64325255864341) (lf 64325255864341)) (node (lf 7449698319) (lf 954875276826345536) (lf 7449698319) (lf 7449698319)) (node (lf 68726792233005) (lf 1098986071620747332) (lf 68726792233005) (lf 68726792233005)))) (node (node (node (lf 4630585349) (lf 1908921) (lf 972852292208689160) (lf 4630585349)) (node (lf 103914386137229) (lf 810737553593761820) (lf 9002902921859335503928) (lf 103914386137229)) (node (lf 2056381) (lf 783712105525526556) (lf 2056381) (lf 2056381)) (node (lf 103367511432038939215052822) (lf 1130511268005314572) (lf 103367511432038939215052822) (lf 103367511432038939215052822))) (node (node (lf 13624270987) (lf 3473695) (lf 972855590743572494) (lf 13624270987)) (node (lf 1035927981531652258) (lf 918841538044854318) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 125908377247941) (lf 8322023454) (lf 125908377247941) (lf 125908377247941)) (node (lf 9224371956932425629850) (lf 1098963531162615828) (lf 9224371956932425629850) (lf 9224371956932425629850))) (node (node (lf 3288473609) (lf 3490125) (lf 8707754997987748134934) (lf 3288473609)) (node (lf 1433647) (lf 6420151563962208682000) (lf 1433647) (lf 1433647)) (node (lf 8560226109437932765320) (lf 95663954591790) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 15638241477) (lf 1130537658029604902) (lf 15638241477) (lf 15638241477))) (node (node (lf 30238650327047) (lf 3187075) (lf 972868784883105830) (lf 30238650327047)) (node (lf 134702322458773) (lf 774702701744472088) (lf 134702322458773) (lf 134702322458773)) (node (lf 12396644407632368042000) (lf 918844281589432392) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 131407344877742) (lf 1130538759688732742) (lf 131407344877742) (lf 131407344877742)))) (node (node (node (lf 7231862348606289805445) (lf 69826975227967) (lf 8560226073697495678984) (lf 7231862348606289805445)) (node (lf 6509813785) (lf 95668450738206) (lf 9002983993249698086980) (lf 6509813785)) (node (lf 8389140541) (lf 7822338307344378200092) (lf 8389140541) (lf 8389140541)) (node (lf 1777753) (lf 738668406630473742) (lf 1777753) (lf 1777753))) (node (node (lf 95117487743115) (lf 3457325) (lf 7231862348601457147924) (lf 95117487743115)) (node (lf 7046832165) (lf 107214598307894) (lf 7046832165) (lf 7046832165)) (node (lf 8486466154191170060422) (lf 116556688949278) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 6510338135) (lf 1130522263792844822) (lf 6510338135) (lf 6510338135))) (node (node (lf 5570224147) (lf 3359063) (lf 828752495148138532) (lf 5570224147)) (node (lf 1071961176664260774) (lf 900799095143383056) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 59928820162573) (lf 963869282075672628) (lf 59928820162573) (lf 59928820162573)) (node (lf 7449927719) (lf 130852286480432) (lf 7449927719) (lf 7449927719))) (node (node (lf 7896026202252887867526) (lf 107212852977692) (lf 7674737338654227218470) (lf 7896026202252887867526)) (node (lf 93696104730989123407855654) (lf 783709902341521432) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 16309182611) (lf 108862054031430) (lf 16309182611) (lf 16309182611)) (node (lf 16577896691) (lf 1130533263338471512) (lf 16577896691) (lf 16577896691)))) (node (node (node (lf 13355835527) (lf 3449251) (lf 972854491231944716) (lf 13355835527)) (node (lf 10625756967207314849808) (lf 116561319460894) (lf 9076861052532334362712) (lf 10625756967207314849808)) (node (lf 4228309023) (lf 94564442800158) (lf 4228309023) (lf 4228309023)) (node (lf 119311441764553) (lf 972862741193359374) (lf 119311441764553) (lf 119311441764553))) (node (node (lf 7527046286980976582794) (lf 3424567) (lf 8707745989688981749780) (lf 7527046286980976582794)) (node (lf 90068884478223274941366282) (lf 13087014976) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 57730333745221) (lf 810742499248603180) (lf 57730333745221) (lf 57730333745221)) (node (lf 827427) (lf 891802896575283236) (lf 827427) (lf 827427))) (node (node (lf 83417800140907063963435012) (lf 3375457) (lf 9002839860469435924516) (lf 83417800140907063963435012)) (node (lf 1466419) (lf 7527055287578597376016) (lf 1466419) (lf 1466419)) (node (lf 130306155323533) (lf 963870381587300406) (lf 130306155323533) (lf 130306155323533)) (node (lf 1621353597059760200) (lf 1130533261190987832) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 31337759285257) (lf 918841536031588368) (lf 1071957873766367280) (lf 31337759285257)) (node (lf 9076626847213796245654) (lf 83571205734424) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 102762974726248130400632852) (lf 828747552714588168) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 1103514964915290292) (lf 1130538762238869612) (lf 1103514964915290292) (lf 1103514964915290292))))) (node (node (node (node (lf 1204359) (lf 2023641) (lf 9002749773083725561864) (lf 1204359)) (node (lf 972878684850667656) (lf 954846689523949592) (lf 1099005860212703280) (lf 972878684850667656)) (node (lf 499739) (lf 918820090991067164) (lf 499739) (lf 499739)) (node (lf 1761367) (lf 698136016963354636) (lf 1761367) (lf 1761367))) (node (node (lf 900803497552822404) (lf 3326229) (lf 7674584203072756809742) (lf 900803497552822404)) (node (lf 1026919682631049378) (lf 918841537910636588) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 46734412161093) (lf 98964502642718) (lf 46734412161093) (lf 46734412161093)) (node (lf 1810635) (lf 1130511268542185492) (lf 1810635) (lf 1810635))) (node (node (lf 26939175854093) (lf 3162439) (lf 1107967979624464406) (lf 26939175854093)) (node (lf 90673421238057828838834188) (lf 112158642372675) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 119311039013061) (lf 963864884700430380) (lf 119311039013061) (lf 119311039013061)) (node (lf 1876069) (lf 1130512369261789222) (lf 1876069) (lf 1876069))) (node (node (lf 6641530511650192507012) (lf 3342701) (lf 8560262117887677497380) (lf 6641530511650192507012)) (node (lf 93091568025198314593337364) (lf 954842292282884112) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 12322920488879407054862) (lf 112158642372672) (lf 12322920488879407054862) (lf 12322920488879407054862)) (node (lf 15906726093) (lf 1130517868967493702) (lf 15906726093) (lf 15906726093)))) (node (node (node (lf 4630683653) (lf 2056315) (lf 7305739390291907379208) (lf 4630683653)) (node (lf 990895282651873428) (lf 107212853215260) (lf 8560262128882793775160) (lf 990895282651873428)) (node (lf 2056383) (lf 819740898383806492) (lf 2056383) (lf 2056383)) (node (lf 135804250415303) (lf 1130517865075179532) (lf 135804250415303) (lf 135804250415303))) (node (node (lf 42334217674763) (lf 3211553) (lf 8707745986390446866446) (lf 42334217674763)) (node (lf 3288653861) (lf 107214463828020) (lf 3288653861) (lf 3288653861)) (node (lf 8412634141899923931268) (lf 963880277192015902) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 8389402717) (lf 1130494776001740822) (lf 8389402717) (lf 8389402717))) (node (node (lf 79724190736521) (lf 3457359) (lf 8707908120375079010326) (lf 79724190736521)) (node (lf 61026184060943) (lf 7895891089861657165840) (lf 61026184060943) (lf 61026184060943)) (node (lf 1663051) (lf 900815589428756526) (lf 1663051) (lf 1663051)) (node (lf 15906676901) (lf 107762541953072) (lf 15906676901) (lf 15906676901))) (node (node (lf 84023517546404981246148614) (lf 3416479) (lf 1107976775717486630) (lf 84023517546404981246148614)) (node (lf 9002839869819446395028) (lf 83567178924056) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 14027399313) (lf 109959485063240) (lf 14027399313) (lf 14027399313)) (node (lf 1958121) (lf 1130531063778312272) (lf 1958121) (lf 1958121)))) (node (node (node (lf 4764803079) (lf 115457101795695841518534718) (lf 6051171644292049518604) (lf 4764803079)) (node (lf 1946361873) (lf 100066497314846) (lf 9076897070334237114436) (lf 1946361873)) (node (lf 4094009373) (lf 954848891231698972) (lf 4094009373) (lf 4094009373)) (node (lf 53332287348809) (lf 747682759824424974) (lf 53332287348809) (lf 53332287348809))) (node (node (lf 86321394720901) (lf 3506479) (lf 8781388850795878055956) (lf 86321394720901)) (node (lf 3825606665) (lf 112161125400640) (lf 3825606665) (lf 3825606665)) (node (lf 48933166964805) (lf 8322285598) (lf 48933166964805) (lf 48933166964805)) (node (lf 778327) (lf 1071941933532561430) (lf 778327) (lf 778327))) (node (node (lf 14161207443) (lf 3211609) (lf 972867685371478052) (lf 14161207443)) (node (lf 8781505959233624260750) (lf 79171279896592) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 100344237589254090412032012) (lf 7527172400960118521908) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 16040927463) (lf 135250333057072) (lf 16040927463) (lf 16040927463))) (node (node (lf 1677910037) (lf 878287698908119056) (lf 8560226090190170095654) (lf 1677910037)) (node (lf 93696104730988573316399126) (lf 7379508360984463310872) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 64327403610195) (lf 698136016694919176) (lf 64327403610195) (lf 64327403610195)) (node (lf 2007157) (lf 1062977065811017832) (lf 2007157) (lf 2007157)))) (node (node (node (lf 7305658333200028598407) (lf 3178761) (lf 8560172032700990390284) (lf 7305658333200028598407)) (node (lf 319523) (lf 10939531294) (lf 319523) (lf 319523)) (node (lf 8523341855) (lf 819750793317302302) (lf 8523341855) (lf 8523341855)) (node (lf 119311441666201) (lf 1062934733740933134) (lf 119311441666201) (lf 119311441666201))) (node (node (lf 25840603766799) (lf 3440955) (lf 8707908119275567382548) (lf 25840603766799)) (node (lf 11745452171) (lf 10939777088) (lf 11745452171) (lf 11745452171)) (node (lf 48933703852041) (lf 918828887084367916) (lf 48933703852041) (lf 48933703852041)) (node (lf 106994141370981130044981282) (lf 1130522264732368932) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 83418980840616371656237060) (lf 3539297) (lf 8560172045895129923620) (lf 83418980840616371656237060)) (node (lf 12282405043) (lf 7822230214356251344912) (lf 12282405043) (lf 12282405043)) (node (lf 8117504253868195217548) (lf 900819987475267638) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 1908965) (lf 891820488761327684) (lf 1908965) (lf 1908965))) (node (node (lf 5972893705) (lf 89619862126608) (lf 936856480001851440) (lf 5972893705)) (node (lf 35737953558581) (lf 900803494800850968) (lf 35737953558581) (lf 35737953558581)) (node (lf 119311307530389) (lf 891797947497889800) (lf 119311307530389) (lf 119311307530389)) (node (lf 69826975162423) (lf 6789032397843495747592) (lf 69826975162423) (lf 69826975162423)))))))
set_option maxRecDepth 524288 in
private def p40062 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x26e44af8674a7931e143ce53c78766068a9e2c155037d4f0e2e886b6a7831c3c388802ca77f15ec25f46438c861ada9dec13722b94ece397919aa75b017c9cc53a1a3324ef49d6916f2742452c164915ca74320c48cd883b232e46741438765057618341e2910b2756462424b93a103da016c9d953ab83da1d649d553bd904a4eba9ddc9071365260e4dc89830dfd4ee64ba89b0a76f0a1c15d487190e2246a9dac9b713554ece01b86a527634cbc04453afa2de4eb616f915ca757017c24786230992247c49289b7134221fc4528089000a06fa9d4c3e705754e9e246803709594bfe10292fea74b02ec0a8539b892a4e6a9d1c30108994e868bd850f09a94cbe9978914a73f00dc352539b80a64e6a9cec7650c194e6e29284c0a733123c3ac862109914e5e00980230e82181c2605395a59624829c9d37f2723249c9c7d38f0eed1c4e38987b6a71f25d44ca5323a6362632352c48d0e5e17a42564653892e144499146518ca21a94329538d80fa4b929c5c5cd0c9d4e262f584aca70f1d043039324822f125408b5385891e13240de937112494e0e0f693818c462ff29bfc7590c5a13229bec20b26f701b404f43f98eda01c426b43f787ee10e41fc5359808604fc9ac537980c209140de5377935a22529bac017002607429b9c01303a5134624b84d0a6e32684452536f8a6202821e1c07709a90efe1e18431077d4b2603e92c899ef063c368861683b3115c228845319ed07560ec801f03a9200e3a687230fa21ddc4c689b71356200a9b6c285009a0a729b5c159033d4a6601280dd25314da642086c9018a159c3cb831d26cf270c46bc9a311ad4d961768348a6c71d1415246038c061ada9b0c48107e14d7e0ac81d2a6bb24c44df893aa51b0d24421928ca6b705640d247038e021c0c3db87cca6b302bc07a534f83124d3a9abc73d0f994d564ea8905885a2444482535387b24d464e788f7936a23da9a7c6d12501094e129934f04e2096c5df534f84a62f2412c8bf484a7094c136826b19690906114824084bf097c135825904ca2e9a12fc25f175a09345df425f84a6097c60d534d815e03ca9a5c22d045203ca9a4c5cf0fb94d1e49089a79372269a9a2c0af02214d0e14482fb00594d06010871ca67f00c401d901ea67b0dfc226533b850e1dac38e5339829a028299bc76b00de0ae299ac09f26670284998c06b02994cbe4dc888091c726b4471532d923e26dc43f532b8a02139c70043939efa0e4c75c53298be64c9e4e08951936a2542992c4950a4e4c8e02484c08fb71c7442287db0d6d4c862378488a63f115c426531d8d7e212a255c48d09554c6e4db891ea6331a8c35a857e909b21044265075825604e409b90749097210442553179d5a07c40ef8e0b00da3b623ecc8450fb14c56246872509e612aa5d8c23117614c4e0fa85eb18151f663ec86b6a62305640d040fb8a821af42af40f781ee005407d530f8d9e12bc2bf456788c21e5c42845618ac21a3c2b3530d8d76199437841a790ee22d20d1c1a3002e069a051c285008e1d0c1d882a28143028c00980a0a5e701b4050486780a612f2432c01110ce219226cc07b09b100364e489768003003400092f289b3125c324876d09b14c2e39b84ba8c1b0a1c1f282ba8c03180430686b6a6130e1c22653078d9e160a982c7f510794c0e24b85150ec6135a980c37f07e5258e02981a490db21b44b18670a5df08a497752ff82b2075a47cc9a111f1134e24b84d2a5fb12541428055005926a628792f491e30be4195400b80160004478489b9372226a438c87113513a0e7428e830d6d4bee3a28055097d4be64ba891a91e305f4478867089a7190428984d2a5ef145497ac76325d5227e2f58bfa82b7056c226487592ce05e443a889e817308b405c52f38ce24b0c25652f19342258a977c6b7086e090a976c49709a54bae24b84d4a5d31da4973c77106ad4b9624b92e4a52721e445b493fa52624fa972c77109a94b8e3b782ba857b0a1c15e52e182b2074296fc469047d4b762a380b8a5b706640c4802ca5b306140c9802ca5af0be41ad423f8da208fa96ac6cf0c294b4e24b84d8a5a3125c3b884d8a59f0a1c3b882bca59b245c446c9ad111924e64e58938a583246444ec9a11139266e4d6899a91e34b0444d487d90fa23c2965c9b912294b263b882ba92af272c4ab487990f224fa46ac9bf11a94b1e4ab89cb1375256e4be895a90ef21dc4ac52c58ce24b0e48a92c19372257a456c6d311594afe47689b511554af61168110a57723b44da89c0a5730be41ab52b781761e3c95652b5939226ea959c3fb256311041af52af85120a2c22652ad85f20cc294bc841252d22a64df88a8a5574a7c24452a9921623ae4df88eaa54f126424d86b6a54b171431952a386fe4a8617c846508994a7e4de890aa53b30745e08c952537119c0c69280a533090411e846703494a5e366884ea52b065411041178e82130208ac115003a045a4c0c9d50912243e43e890e91c321f4470486390c6260437f528da51a2172949c9a313a14a460e3821ea51f0d24946c9d111bb268c46e528b82b200b2944c5cd0c2d26f64df89bc9163272c458528793a622e64be88b89393272c4e4528588ca0cb2941c9c913962422456c22901de11a4120487b90f622b211fc229031e08fa940c229047d49fe3c684470d6d) (ReplayFast.packedGroup 6 0x25d44ca93938eee130439194029ac70f94970491f923e46246b1883922dd358e2608d6309b64fec4428211008a4b8a97fc5470b050aee15d83e10899358e4428211008a358c8a593df22de4ecc885806d02b24df433e868325fe10540d24d638e3e2214260874f091e01bc9fc88c927fe46749c9910a8e3f2214260871f0e4a358aa03c231019d247e48f9405a2964ff68ae82cb0981229e3e8862d07a6229a9d9c4c10e9e123c4138833233a466c3e8862d27664dfa9c7c0490a4e4df248dd38f1235247e9fc90db09824624442806f119246749fe919709d618849cc891f136e257433885ed280720b48cd53fd910a4fe40379189098208549fe940189b6138404f804922f54ff69fc9189110a01bc464919d09821d3c24793ff22164ff49bf53ff910a0854260874f091e0f940ea861f09924ff64938975132a20cc8cd93bb8e461dda453c1bf100a4eec45353fb859e452a971c06f013d044e00a811287df0a1c1f792e2a7f345bc26093f785c245729fac86512414fce450898ca7130a1c1f3876f056d4a66369929891930a1c464494f937e253a80cc48d0e4a4e223ecc48f203117663ec86b702be1762307c07d25a1180e3078602895b12342564885910a45729d4c2872751406631184c8910b221480c53ef850e0f9c96449598d3225644da896ca7530f94964519980ee4b4a464c76f2751221617184c18982457226ac15503ca06fa260c8c9233213043b18497110a136c16484d520314fb610793e08c87191432153eb91961bfc483898a8bff17fc35b48c9a33213043b18497110a136c464914aa7731b3c30b53af8ec6269624b84d580e21352464c07d09a913068cc9189134a0164260901900da01bc035910b2296427c13f875d275e45bc41d88251062465c8ce919b0c460f4c3e88805135e268446482af067645729d7c9a50982406403793df229513064d280130046462444284db233213b4271919722f620ec411882f0e6e26cc260916f233a466c86d83bf0d0e19e40fb8397059a2f848a5862d00f2442a4ccc9b9133126968cc8837231226948cc916f22ba4ee43b293aea7734574442919709be45ec8cc84db09da40648b78efb25ba4ebe163914aa5bb125439b8049098212fc36782870572027c04e92dd1052185c3e286ad0ba2160c06c802c934b45bc8c493af203245748cc82c722961d948cc8823233a20bc8cd87d1110a136c14382bb17ce0f1486d8397134a26ac8bd80490e6e4c94343809e93571cbc2f887ea934b4664417919b110a208c8ce87d10eb226944db89ab098e2012449c9b711254e6e189872b0ab64f225f3c21127c126ce39b89b297bf003c0dd49b38c124e6a47dc9cb11f610b2442d19917be01645f3807d00f601c403b914b2216406484f827f277220ec4128831232e46748cd81ed07a61d6c31287d1100a26bc4d989a1120e232444288a7055e06fc0e0800501fe02229dcc07100fa452c80c82cd22dd4ece1e993b8912b07ac44a53ab82aa07942f5803f02f9358e9d9932522f52f9e8cc8bdf106e4624247805922de4eac036806f00d6442c8a5909f07921d746b18be7232e07bc9f54be7a29645bc88583c90a62208c5f34d6380de452c3ae916f00da442c1e4806b213e123c02c81dd011e358c8cb93eb8c46132449289a1114a09140e053aba2de40649f6916f203246249f7807900ea442c84f81212312465c80c93ab27d54fbe8b793ef22de123c02c910b104620bc8ce919b0eb218b41e6937f0fa24ee29f8c3c503754fbe03c93ed859a452a9d5c3cd275524562468914a7430844022809a97bf2f7c08d915d024a04c484f934520d12f7e9d0901923322f7c9f4c4970ec6147426a53e5850e4b229c0c80f07ed2fee101809e97cf0fdc0f48be697bf4e8480c9199106e1e0c5ef461d808a026230cc6190d3a187248ac5eb007e19c44af8965137225d448a89b1095a1bd44024bdfa3124e049f4916f27da465c5fd914b013e011486d81fb17be205c9f2919c97f7465c8c482870eca0aec04f83ef009201148ce917b21b618842f581fb17f62ff42e686150d36192a9f6c48f104620bc8ce919b0fa2027c0178049008a45ec86d872f072e17c425688710fd54fa68b7820b232e4fa48a593e527d720748ce53e58eba01a431083cb27ca4e629f4c20b232e123c143876505760ae41e283ef0386072c8ce87590c424f942648065213e1e0c5ca8b0d01224f9e085802ca7cb249c4ba89b1100a1f44414919aa7031e0c9c053e382aa17ac0df8671114e241c4b35381a21645bc9c081dd03c6436c9f0c045013d4e069c0914b22de4f7e163915ca703442c8c482870eca0aec9ef809f008a2f7c417919727ba4e025efd0db22de466c1df839717bd4f7e3b282870576442c8c48d6327ba442c6b191970c4645bc8ae84871b214f764078650a5bb125439b84bf0982061401682ff01b2042c96e4d63a2de208c4178681042246748cd83bf21b618b41cb8d62a7b707d48cb53d983d6465a9ebc03d02aa17ac1188178912b01942478623048a13249c28923001e26b444a8108a7ab125426053d38da208f29e8c6ad0d4e192a9e7c44106a94f362198354a77b00fc2f58155095a06fc48988a1936e22829d0d3bd27414efe24a804f277d4ee649393b910094ece304860b276645ea1d3c3ad074e11329e5c9150bd6)) (q (ReplayFast.packedGroup 6 0x4bb29fcd2ed27074e0c8c684f322f14fde27e84f122fd4b7603692ed25ba070404f8209213216448b653e38ed2135a9ebd17309ce45b29e9d0a309ce42729ded15b09ce45829d6d0a309e6426a9ced0a109fa428a9c2c55526294e0e27384dd22fd4dfe2a585550aae45e48c7936f8e7a12fa96ec06d03824bb49be92dd25da4dbc2c8909721421bbc6de82c70c4242541f790a8a6df456c8c584870dde364a9b4d09705c2428a9b1d15b05c246324dfc3fd077e436483389bf23254b7604e81c1135e26e424a8737097e053406c9337050e1d94016822b25b94cde99b934989ca457c163914ca66f456c1639148a6174d7c86c52fb81aa00b2979d15b090e2e1a967c8c3111d4a9e94b92cf0b224a9c85052cfa3164a9e3778b96a033429480c5297824e04cc82f50a58b22163c852527f89ce16448515019a13a164c8c849af935e462c273919e976b2ed48b082c7229d2ed616782e12285272e3b582b8937f08c41cb8c3a937326e48c584dd22f926e627884e522f126de44e8010936b2fd45e4824f176926be27e84e5231926b63b884d69347049c09e909693431d8c26b498b83ca4ef22ecd2a70bb126260f293e2930f01ac975498580ce4e124bec1f527ad25ee276938292eb11849b44973908e49fa260c495098125c6247937e8acf21042b340fb8b4e03ea429c84110a50a5613e8294846b089411a44a7891a129a254c48d095109261138248855f09fc15744c9891e132242fc84310bd216e421885a90b3210c42c484f9082213a428c84110a12176421885c922313dc80c48bb922222ea457c911115d240e4be890292a725f44bd493792fa254a483c97d126d21ae483886a90e7241c43948e5920e2392443c907110d23fe4ba88fe90df25d4437496592ea2592493c975124d22464ba8890926b268c49a48cf9346233a496c9b5125923b64da88ec919b26d44664901937e2402468c9bf11a124c64df8930928f272c4a348f3939623ca47ec9a111f925be4d089ae9187268446142f7935a0bda4a1c9ad128523064d688c0911726e4445437d936e0df2430c9b710c11bfe4c586fe92db262437f496b930e1bfa4b4c9850dfd1a664b98698929725b434c494992de1a624a3c9690d31240e4b88698920325ac34c45cb9296172a47fc9490b9523f64a385ca885b240c21648e791fe10b2469c9010859234647e842c86fb239c1be42f791a20bda435c8d305ed0046435801090d321a4008486190c20042437c86f002121ce4398010a33b08a49e951978ed213428c4c21526dd0fe624b83f8a2f713b49d643c3892e0f0a8b7c28526c545761439336a29721149a44867892a219a269c07b09a5436e24a930a82c308ac0b047dd908a1f7215cc28705710ade14382b68a9312642a4423b845208ea11ec2290479090e1148242854b0a1415242a3850a0a8a14fc285053d0a8614282a0856b0a1c15a44bd892a12f2261c49509851e36423878c89af125c26b429d850a0a7284fc463252d12fe24a84be8977125425d43ef80f20fba834c07927393bee03e92ce910b125497d44c18aea12fa1a8c44108760fca0e0c4c1110a0704036917b23120d44034914b233a4fdc8ae82e122de0f949ba92e1013e436c33e919703ea45ec8c4835100ca427c44292f3027e41a48ce81c100d2452c260915d05c245bc1f2806d25c2436c11881d102be4fdc1f78efb0c961a6c11e93f3974e2ed412e8baca5e74fdc8bd8885038201b48ce84c10eea4bcc04c804927e54fde8ce917b23120d44034914b038213040ea83e527ed4fce33e8532a5931734325519d910a0704260820927ed45ee9fe914b03824ea49fc510b8da2069219ac725123640620e0c1c127f10cbe19784330669358e407883c914b058c10d41c19ac622140e09197280a01bc8858067114a46226b1c8850382465ca02806f06a222963b8851b25d5070688581eb0982442c0e09405110a01bc03391890ee24ecc8ce862525d6136c288917b0e4a00042f494028383442c0f5910b110a50149d9919d0c4a0a1c1a892c9078a01bc3b882b928121304a0084db0a2245ec9f190db008a02643a6872527e6427c12281c1114a26844c98d62a7e70d4424b8885280a01bc143910b0982042c01681530eee4fcc0df5409a80a2214143835125920f1403787712766467488586250982083c86d940922f6503628892eaa81701c4969471f8d3210b438f8970a8030d44a00888500e213049f6809f21b601248bd9409891a1c9427b93bca803125c442861f0c4a0fe48ce53ff865211329fbd3f722dd406601f9018a7bf01c49ecc76925d54efe03892e4a727146c24b863f07f10d468ae84c105960d42951c73d277d247e24092a286a3247c0ee84c1231222148a5806f28020d428cdc049013d1c7e4be890286a3452c48f919b21b64fe41a8871e9ac74e4c260471f910a01bc0ee93d91ac6442a1a8d3ff124e25d44ca84c123121d3c38f8776857701bc14393370ed60d3c1a882baa7b70c0c066519ba296247c26091890e9e4f7c9ff892712ea26549ed84c123361dda9ffc8852766467448f81dd098246243a7848f09924dfc30f910b27f70f940ea53df923e07cc8b7519b910a1304391872523364e1c8bd53b380de2322465c9071195247e9fe8885229601bc2609189123e465c275874f27f223248ce9399124e) (q (ReplayFast.packedGroup 6 0x83c031859325a61db43b490df222646b41e98625131121d643a8674890b05dc2888071090a0702853d3cb1221396e3b492d297fb149c8bc4bb58b264b4c3b49152972b164c9698769234d12162c992d30ed2460a0bbc48500de05dc5da4589807a4e12242c48502ee4a9c2c490191cb642748478b9521ae429c5fe50d78c5a209485450a783d620ec8504e5b9cb641b62c881c0a0bf1cbc2564e5b82ee4a9c2428589203244241229405178207ac41d918a8b13162484a90a30596425a72bc7772152263498d897097c3457c3129168934309bc6604485934212140bb81c11cae20ec4d081c102ee1214953908f1cae4064a0089b3211a4e1c853909d21320efc0f18397098e2f8272bd3d3275a35f6038919a934305dc4d0806f176b027c0219338937f10bc1fd49a18b12121441d89a0935f012439b84be93434b740e08591280912160bb81c1090a26fc02492e2890b26840e092dd090926860e092dd269105de0bb89af042208544d0908d2132425c2438bb5214620bc1df90a7072e35425dad09905c2425a5cad099212e0b1c84a49a1935e085410892dd02ee4a9c0e089a10b22442486c916d048a20bc1df9193072e32524d0c215134126be96e89af213a4a9c84790a10c4605dc0e086ef1b7926be96e8177254e07042c881c122124bcc8c549a1838216449b148a7924a4bc43394589a5ba07042c893fc82ef077495381c102ee26fc108821525ba4e0ca008d7d00c20914453858900de1d949db882f078a16448bc90d92326055401f83970be206ec0be889b114516264df821504224b749c181dd105e4e0c4118d7d280201842c448a7a2da13748b54589a80a137486b9187228e46140aa8759114d05de0bb8043038216244d093d3213a1cdc272906d27a9268603889a1135a4e748519095042a0b3c84c478b80de02722c4c177092a010c0e092dd0b12084410789af24fe1cdc9ea84bf030a1e2c04580d9266e0a1c016478b83824a9c8868245024e4ef22c4c177008616243c587370d0e4f523c5c589270e4a9c0e092dd042a0efc9eb90dd048a4b3c27390d923260e5c2d58c9a8c570a1c3b593b7005a0e140b04589a5ba4a9c0e0821b090b20dc4d7438d976a45cc8a282cb22ad05de0ee92a703821e2c5ca8211042a4a5c88392dd2582396c72b905f2136423c8469099213a05dc851882f214e0efc1cb85f10d0e3582123c6d3047905de033823102aa155401e9395270a189c315891712322234460889d019e034c0bc81770b1202a422c85ef071a1a644828485048e09ca960c1c125ba4b042c89066a5830704953878b172a08440ee9107252e4b74960848d28260184053803d0aaa164486c941102aa033c444888d10c2245c37b84aaa83317c46da52c18b2245e2883d297220e4eb480c9400a20f4b746be859122f2419ca08803d0aaa029c12280cf111e230c2d582749afb442426e9106972b1e2c95381c1137e4b0482f909b211e42846be909d00ce188c9ca90a3038226fc5ca5395807a1d3c9c2939509915026367937f8c2a1ab42bf52c183824a5c96090190f1626fc0a69408a5834b740e0878b137e4a5c96080450b2245e48c6906727f24dfc01e9385122e250c2db52c183824a9c3c592dd28264b042c8918aa58316448bc918d20ce436401e9385258225f2a0bc06122f2419c86c9149091a00f4053815512fa09fc4db54158c4618948ca54138b2244229fbc943122d4bce12286ef198126fe4dc807113424fdc8be84f3233d1e2e024878b137e417c9798211042a4e1c8469099214e0efc11883971876467411e86d309794bce95389bf0f16070485092f321462e5685092a7211e406484e862303824a5c0a68b94a5e7423c0ee8d7d213a019c311874f0992249497886ef0ce535f6847807107f226b4854909507a618946be841707ed26fe3c5804903824b749798211042a4e1c2c883bf20ce45b486c919326fe26fc1cb823d0da6357aa07c4bf097a1d0430b52f3a5ba4bcc107940ea823419c11890d8a81f07043c580490b22419c9fc940f26fe08f43698db6a81f419c9fc90d904623152979c1c1252e4b743c5814d03821644979916ca8132e5c2c893f98dde462a8c8c5930b22464208bc611022d4b7603892eca0db1a1c850501980e226823c5c04920da1cdc9ea868725ba01bc0388021009241b439b93d5097e1b3c24a81c120321d7c3dc85830d5a1e2c38e87ed0c2e083c9a45019a032070296ec04925b94d2693f934928094ef60e085ab16bd49fe8b684e522e1443688684e5221141b695381c124fe01c4037906d27a54b760a6809ca59f16448c6514f8a8e02e2887cef71df21ada86ed10f09ce4422836c9af042a4f5c10881dd25ba123c2738065221e41b48a790dd0792055412280a7007209fc0dd937100214ace24092b2a4ff070493f8049254e070496792ed21394b3e0ee929725da44244d79067277a084410a80a726fe43649eb80390462121c12280cf259e09ca96ed18d27ae0b3c8a452a780da4b7400b81d3281201b49fc89a125ba010c95381c0a81301b49fc89a125ba012400b81c11372082c0e95405a29245b4163915aa80720bc30d5401a13a137484d53f9a5ba005c03693f903a54d8e9b1916ca7fb46348a482cb22b54fe69fe81c125ba012402193f9254f082c04892a6a7f301b49fc53fd80da) (ReplayFast.packedGroup 6 0x48843ae82cb24f245cc4929371058e490c05081dd041e464c88151738c4613245b584df24e2497439b84c0a11f48848b99279211e460e16591e8a11f136c8a0862321a601848b992790e9e132449092cb00de423c938852324ba24448818b3b013145ce869852f21192ed600888a521152dae31184e5099122960359344802349dc00890d3114a2daa5cdc047065d2dae03580bb24420274024804724ba46ac197830f173604c45b54b9b89e213dc26f9271176a49e2452c01121a601ac91088a524da147428b92790f9a0b2c26a91e8914b49dc8a088a509b6131403386230ca22e6c93c874f13ea4c8c2644b9b817614a4297925d24e216042aa8b9a93eb488417082d7248646ac05193bb24f922960989220802322948a0927713ea02540478b3b2206055401c8010967748847fb8ff5041e490c16982e1058e46ac4f0d279229247a2008c08f03ba488408f80a700c202ec59d9103048a08c44f089e5168600448ce937116be2d6c32c9378a2931d9439c8b3fa76e0ae4151891f05412cee0ee80612442083c921824513c2279417082c710ca49e48f488a30eca4fc49db49f5914a488408f80a72282018493b89f524da194431181eb167d27ee3a282a293eb02ec288851d0a2e497493c92710b02123401e85550b1227d45ac8b3b122606ac43048a58142488408f9141114a440c1079243090e09145aa49e988760cc2452c1dd2442047c053914100c202ec0aa8039114a08c44fd91ab065e09f418789e9019a223443449fba282055493b80470146027493e80710bda49b43288179091e188c4fd89b6a2130124291809ca20f1d1415050df81e6188c436c86d124943660aa80a70072428a854c06d04120262851c48f27ea03ca84dc047053942669ec927aa12b00fc2468155136e4eaa847c59121a542362c89270a0db01c4833c51d0139397603893e89caf16449364bfda5a247a25dad2f724d92e560248529013926260c68467122b1b4c94047d9859648822c3c03d014e15542c492cd01a116062c0869f0b0d181601f91728bff1e9c3e642bd86a61dac15e44d586a6272a1d6c6050bfd000e00189a3038105de392910681e7019c3ec4003800603cc0bb84db0382425484e8b95122a423c0338bb52142188c4c493b3215225c44929371214a397472c806f0ed60aec9db83c509aa423402283ad013205340f58237037e054c0cf4989800605dc84c909705c226225dac17701e6000c84a909d122a423c03384db0a62149c851909b0e9e1c945da90992766395a5dac00302ee14c49b44915972a000c84a909d01e601bc0bb81c1122a428429890a3176a000c0e09095214a427248ac3ef21521d6403784db0c422ff485187650a5241a49db909b21320f14100891526be42325fec06f214a2ed63b593b7212e0f941709098972b05dc0018b950d1242825cac003172a423c0bb8097212a42740e086ef0c462e825cac00302ee025c84a909d01e6070410583ef214242a437786211741234e18f88d711a5264e1bf83b891831dbc15c48758eee20144b7899286530c0438e432382c200b2001d06d000509e6344809882531844261400382ee09e45fe9149176a0c8c77c8ef703821c9409480f300de136c43a93b3232a1d343bb898f131a4b2c44988a10b12419c02188c10ed6457415d93b7066e0f141f2910900c2091408480a50006003c98a81bb0a96154c0ef918f21b20ca411b80f8918346440e048758eea4d8a191c1c101e601bc86f817684f303cc8cd9095231a09e443a832322d921d683493b323590c8e13c81c10dde42541008323172a4422191d19b038205dc3779095040209e4079918d00de14a48bc84db10ea464213cc0f323362ed40e081770dde42548c6876500de4edc15c84810a5245e40948279090e20dc8b64279812e136c0e08279221209145af427983ba3be477b820307d643642f5803f0cea460c4b0854b0aaa154c4609067231e09e411780f706464ffa8cdd19b01e607043ba909500de4d8c9d991910ed64edc1f291ada21209140f59415178d466e07981c10eea425403791910ed64edc20b9362a29345248c685312315452628d851d233d437e28d90de976b03cc0378bb4a12b03cc03792d0976b4b448ad40f382ee03cc84a9097059626263c190a281e741b407944858e56029c01e831301a24b3425540f3838203cc8a48071176903ce0bb80f3090a14c428e918b03824fe44c4910903d62e561228bc8931305dc07984850a6214748c581c100da46444c481f52615262603681770a3a14a48bc8531231607049fc84db10eb4c2c2f5803f2306154c3dc918e890b07049fe80710b262e5496982cb0ed24592079c1c10b2205dc0e0848501e614c428d821526c512160478bb5229103ce0bb8095012e077426d81c104fe018c8cd8209041e121428e852927f2462c88490d922f2505c0aa85eb007e123443a91830cea08bc2a5895f01e602944324485a35a4ff44c48484a35b457c8d3c2cb233d466e1c6851d2809464e0aa9378a30f154c98a4bfda30e146c5fe5187a31614448be51858bd6079433851838cea4b0c25451738bd612a28b5c03f024e029c2aa9406a28f4bc449248a7a732188445351138e424e42886c7210eed441e48d8588a1bf164c9698769234143761d98612a1af263c3bb498982ee01c426d81c10412)))) (q (q (ReplayFast.packedGroup 6 0x188c5da46058b1e18149364bfd8a2a0f0a302d2f725ea49c428c85550c0a49da5dac83b24ed2cee0088b3b20b92ec63b882b896770b8c910432580224174192894ba3560b5491043258022417419291e905924882192d27b002241747fb8ff524420b8c93c914900fa01d4936859921a50af69968088802300444a5851b24da0af4021832524860854910853124f20b2c8f4806f013204fc869852d2119252e15e804300220c9492182152442252c04f41138226026a15ec011064a490c91082bd129701bc8f482cb107649e215ec94b24e200441929243042a14b4050814321a6046c15e9141211648849f6809f2206011c0ef803b2355252e2d18011064a490c10a894b0092149c99a494ba442422c09a82bd22824974246803d0aaa252c59d90d3014e01845d880711cad2ec615e9141211600441929243042a48849f6809f2206011c0aa91ab04fa0c3c430888901a12cee00883252486085415e914100d64fb404f9103008e077c84791aa92970044910851b0a6249b493c82cb23d2163c2c8806f24f6135486942bd864a490c008922100da252c28d852d0a6249b49389279059647a42c7859107ca49ec15e90d292970044910937d008e2ff48d54325a4420c9416391e8864b48841928b3a912717dc3ecc9511295161e3a182a2864b48847fb8ff513220b4c8d5427984f202720bcc37f09020fd2008cff71fea224c8d5804702f201c45d887d923d24f9400887710572247c1508743107a05e400887d923d210549f240118fb247a49108bb124f205e45da851724e2144492e8071112646ac023801102363fdc7fa829d06061f3426a90d305c2490c15d83250b0e422a3eccbb10fb249e284cc69b0c9d2ed60bc8071112646ac0238bb50546343638092ea976b48840bc8071176249e444991ab008e2ed404f4c5388ca4ab25dac2e10596490c8f4841327c92ec672e817893c303a42c0489b838a058244ad3d90f9905e60bc926d002204fc0a2908d21a505e644d88932356011c8458179054611944f04179a4ee49b444a927909d61d3c0bc88932356011c3a2874324ba49f441e803d0d4a244c98d80f313ea45024f0c89b255a0cc444a927902f2224c8d580472442460c21d844100de0ad404f82b908260fd438781c3268522560bc926d112646ac0089277112a137c272925d24e216f444248959fea3fdc44991ab132247a40238739054605e40089221112a434c035813f013e2784845889b08ca05e49368893235649dc1d78209220608ec8a086510462188c6294895a4da3fd47fb8893235626448f4875d008e05e4008811b24ee488419d8895058e450492189f580da082404f4991808e01bc8a4498b8e720a8244dc17924da224c8d58047053a0a8439c87431136027c20c883c9137224c8d5873924f21d3c93b874524ba137c008811b244201bc036806b23d24504869833b112905e693688932356011c00892211fee3fd426d809702f226449388143028a14bc869908b24f2029c44d829d0b3249ec17082cb248647a41d582ba91371d3c92e908b007a224c8d580470022046c93b830311360a8c3a1927d0d4a244c48b931b111a03cc0669141045e08c49b591029137422c92e8893235649dc232898b01460ebc93e91030c3208ec2f8889a9317262c9104991a4da05e4008808d112646ac02392211fee3fd42d1853322921ce48f482a3054211944c889e1858e490a4c8c17924ba004404b8893235649dc05183af24fa440c30c85f10b22434c09f823b2116226e0fa8bb082f3148c938817922e6434a0bcc52924f21d3c2919271112646ac02380110e8a0a841518465092a023426d811b24ee04fc8458331268627d40a986ef131e26344c8889b2636250c07985b72282152c0ac84c32206176c0fa8231007205e2449d22113c2224c2948bb491270044449814324e2278409f828d065e4884845830f2322343484c519180d614449ec92f50f99224e910889321332ff48a0489393c2434c449927122e6164493680710b2642628b9c5111cad34360d4927724da194431184e51a19224e869828d0022046c93b9221028a422c197830f03d6091401d9103176e083c169924280770914053830f0076018411880cd1112223c44988c302120d9c13949e184fa004493b922124ba27848a082d7057e0b4c93c91e9248601bc8b98143028a14bc869908b27da20c403080a7220649f41cc9094a2e727848a0927724ba07ac91082bf23d201bc16b92790eca4edc1e282b9066e0b4c92180410e620a34008927109e245cc869813f21160cbc2c0908f061e155404b8d0aa2e749dc37784f103d6004408d824517be22f4489827520ce12b4352822f2206176c93e820f278d2f7e030889311422f7c084508f8b464974146922121160cbc2c0830f0aaa2f424f0cbfd244100464f08010a0cf17ac25649e180da48847fb8ff517fa46ac02390a924860b8416389e097fb0b5c15f82d324f247a48349242976b0b5c93c4b3b85c249e24c5c2e124850046008908b0086423c93680711316419c93c498ba11e49b4038898b0c3e1f645fe498ba442460c847926d00e245045da90d300c20044845804324ee45cc26d851124ba1234392809927ca0f144c58b3b220545ce84793bf24d9423e8a08bb521a60044845804324ee423c8b9878b23d145ce31180610086) (q (ReplayFast.packedGroup 6 0x8ea22fc45f26161f9c45789c7197551663648850a8af0f9403c92e0a8ab06e442f9451a50e0922a27c0790569513639f829ea53b22e446f49a1934232b21c7c38f0469331695d839c99870c64213839c997b058c11d49a19342513265dc7970d92214a64ac6c90acd0c162138305073926864d081dd198209a464a929d183a23a46378453198a102c65d823d1986063c35f8cbd06da4aac9e54cbb934207746608269192a4a742058cc5183a23a463780e719761af41b684530912242c4de8567198532566608269183a26844748c6f08a61ae436986d11976330c65e879710a227044e189c711da24d44879451192a02eca154c95998a114c1b68c95289e1222662c473198932560b1818d192a1f9c2059453891210841cf5451998209a460e86d30b4e32eaa27c23b08ce102c64a542b8a82158a4a6c7ab10b923a6474942b129a26864d08bc0a89b2d5c1388cc0a8971f9c9b4544992a217daa23c2b126c1510e3d287a18f421c72a20c09102a132fe239885a929b23a44a68cc494db102c990494da85611cc4748a6d198209a413886db183a2d5c23488ad25be49fc0728cbb197a1a7434d86b90476330c0b1818d192a51149e587e7028e05444dd89c501fa168c4e4893912a6253442d86f10a8216743fc8659098a192c65f542b91d232b2a14c5a70de14f2e22e87e7109d34fe4ad8632929b195c4e089510bee17143408cbe91d3089c9e588e91a7e2fb456e939d08d222b496f8d8d1b1e1b0c6c9942b04b61b746ca8d51170e21043f3942924fe039434f823b031606044339445129a195c3408d910b8a51024a6c7e708ba210436e86c3044e087ca218d910cb217142fb894d12a2251c4e088530a9e154483e544588d2039411d81810316022c9a19412a887117456e8ad9035207240e5802d268635c405c847706f203f412488b311d626f41d08853051a1e3c19954418bee25342a08946a87b0384a1e543f8b8a3642a1ec0d7005950be1bf83bc9a7f34fc9ce454d8a9a17caa0ec73d27a9505e48189c49a7f4f2c69f53f9a556213a69fc46904b20974238824f282a4fe45ff8b97048208ec96f86b91b7e058c0c6818b030236ec6b287e70816115c42789c7121e27044768b0f26d20e8c2448379051a35fca0e83671a7d23a69e5822707fa505c23b942f049e097412c939d27f22ffc5cb846925be08ec6dd8dbf02c6063442084571aca0de4474543b89124a7c42854398d5a160aa17d41708ee0ff49e58bed083235441bc942ea86f15044289435a58a1572a19c3d926a2216aa18c5410ab950be6a88227273a364c23492df04b636546c78b8710821174a1488e98fce0e7c47488fb05d6504aa16c1950c2d50ae232939d1b26063412d823b01ca2e1aa14c16302e6310c234823b01ca364c12d8b86a84f0de49b4c45d26d2213aa12c741097d508e4e4885ca82f4f2ca0b54218ba20582a0fc2c32371507617c84810656035c0168955856204341aa487d92aa21f41d1541b915e2552a0bd41717da09745ff539da73a310c12e8c54a82f505c20b8d7ea82f097420b8d70a82b2b7412e8b12a827039411d83310656062ca0953ad8dce4eb2a09c73f054550460c683bca80b173432654018fbe0ef29ffc2a907ad4ff6072823aa7f331540728b96a7eb022c08c53f1832a0ef29f4c06b02314f5e4e293d392a61bc29e5c25504ae364a9e3c3af277f014415153bd829a0544195806b259d4eee3d380e906614eb60838248a75701ec9705293a526167a9cec251049e364a9cad36706314c8e421880106f24c8a9c2c76d09a14e0e08386e710861ec42cf893b128221e448088bb13a20924314885ea6f31b942a09362a6e31ec442e5339a672166a9b4d2bb073d4d8e42e893f0b3d4d5624e88850abe4d2605d832ea67324fc42f533783364a0299ac90313a54cb64a885f2a6474d5442f53159002216a985c4590d86032c981c17304694bce3b282b6a59f011c04f495b92b6274a966c76d13494b1648389c4a5831d0c14f52a7a19a091489e52978f2e159c06589c3126a158a945c9350c2612742ae527f81ca090293ec051053949ee23f824910b606a43fc83f4a4f31ce414f5277853e0a743808013057149c603d92eca4db4cb4264525d8bd619d4978803f1232419a921c20326bd48860fd85eb007e4b1425651e9966e041c59a51ad8e7246ae02382a0a033147480c519b80e64a2a8cac5c50e3d464e0578150a32301dc9ec505f8be2417a4a4c59f10f225228c1c7450a3e130226ac07509a945ce01984f920cd450602682a08c7b1d1431e510380a22ed25efc24517bd183603c860c876f01443a183b70545434e02784bca0bb1d1402a84c2864b144c9754011a4420c9400887bf24f1004600882e320b918f602a93d48c7718f431d86b6a11f142c260508d8c12219a845c7370a4213027fbc053022d130602784c09caf24d44a44bfd837e187c9694bb58e720ebc15149a980fa26a259dc07b25e9252e3b18bfc8a8b15143c6460586fe0fd2192d27b002241741928b3b24f22ed4302908b009a252a5dad2210022417416f82d5248646ac02a925d107613e493b4605967649e401780130022417491082c905be0b5409691e9248646ac3b2906900aa01449db914124ba440c1e2805b03c20554044888110fe4b2c45081bf0c3e1814938930324da) (ReplayFast.packedGroup 6 0x51de16a8e0e951f43f4115822d151e51dc7f6833d1e5a0a1c016870f057151de547822d023208ac1169487050e00b424a9476a1fb522487e8e46a87f51fc5188435088e0cc435a822b087a1a8c1168585092a00b41438357290a521c5479489287e391aa44c30f06263c12a43d487067e0cec79854878d6a1aac35186b11cbe0cf47415485845a0462a3fca31086a111c19886b5045610f4351822d1ea638bc7ab8eeb290a0c542c28495005a0a1c1ab8f11151e0d0c08c8e62946310d422383310d6a08ac351822d14623d4c717947f1dd652142c18585092a00b41438f11058a1f047a754859dd60c54115822d28f6155c2ad8f471e7e125401682870e123c4425f852329030b0c6f9547f886a111c1989114a87f38ac70f8e2706760c445475115845608b4a3f50f1857e0702518d0f1086a111c198822b045a28c4188831328fe389a518d0f1086a111c19891150d6a08ac351822d14621614a1f947b28f2496c9ce947f85420a14383802ca8f708ac1168a9d153e00b2a3cd4790aae154c71a54799c7a156c7c1543f888e08ac21e822d06aa2a3ca3b802d14a250fc54e5477953e2954a1fc1071cd6156c70f5415a57614a49ced39d057e0b546f7539d9dce0b246f552bba5760b5c1658ee6a5773c0415f8f28946310d42238331045208b41158495005a28c452882511551496e0a192bca1e310d42238331222a08ac1168f2d21e200b4142925aa1e310d42238331222a3cb4878925b857e3c1288ac6b504561a8c1168287005a12543838585222a391c92d82a11e09496e24a8f8f061e2a7c2aa8fc105ae1f047ef51158d461ad424a8585222a0c4454f925b25764cfe16b8e42a5771a8c35a84950b0a0c4454f925b1c6a154c3e08e3ca4b712542ad85571f0645de16b87c11f1544563838495222a0c4c54f855b05423bca88ac2a11c4d2a3e115822d151e2a3401650fd8622389a878c707054143ae2df92bc90db1884436939884cf09c4133507187620a7a3d1c7b525d51e7e3cf87a30e3936ee24d84970c9936de144828706a936562e686770c29364617f835a9b1f1af4a154d718dae1b6c6d64d0f8a7a14d43b192d2998711f43d8928c883b1dec265853286431ab4353864e86370c8420e831a97ff19eca394bed8db61b7465c4b9784ce2e1e5a4825116a9099e133825b18352686928905709c6498a474c25d141d08de505825d1449045e4d0811706ba08da3ebc5c50cba17da1aec25704ba2fb211bcd9304aa2ffa08bc9a111d24e741ae825d04b2343c5cb82370fae359408b80df290a0db4205828f105a455a08bd4831b7636fc36287df08a6330c205828f1b6e1b4c2de823d02c6062c08b83a30b0223b43c789c110a52c3e086814e8faf1f7c229822708ce0634457823f250202ec0738dbb0d7236dc6df8797108232ec4dd89c3126a1b9c2a094790aca251c2e285dd1b7a0db434090e4846f0d749ce9415046d159e0c683be846f0974687845304b22e5c11387d70176039c6db85671b7e21043648797197626ec4e18935046e1b4411c8dbb0dce1504a3c89470aca43ac2ee848721fa20e4878423784ba09645cb8dbf01ce36dc587825d04b22e5c05d80e71b6e159c6df879708a632ec4e1893513761b244208227046e1b9c2a089470aca170c24e861b1b7651e45c34cfd88a60d8ca3d4b8786da43aa587c23f25022e1c6dd456784ba36fc12e8259172e039c6db80df01aa2c3c3cb85671b7608fc0c786d108ce359434386170c32174444292a3097e00b43bf808b043201e4147901d234a0b448a845678d92210412e8259172e2c3c11387e71aca119c0c68419077a0e04016808b042e07246de86e30b8a51dc2b347d79a1e1f5c6db8cc39b7e1e5ca418dbb08a60db45c3823b08ce35943f3840b051e32ec4e089c311da235c6614b8788a6058c0c68d650fce102c1478cbb128b4aec1d147d7a90636ec6df8b971a1e07742a586d30b7a08f40c5818d053a3594205828f0fce45dc83881c1040a083c2db9115203e4cfc4a2805b110e02221aed39d282a089c67e8d9304b61b745c3948106ba363436980e7047a520c0b1818b030206346ca8d8f1aa21afca3f87d70b7a0a7414781c10dde468c6b893cb290e270424e89510bf935c635f884110a626ec4e089c511da25444a9881f1b1e35c46c886570d0250fc2fb4d7187fa105c1cf83791ae1364641e87c50efe4f542c0858524b6168c29f946f0de11f5e6ca86bf0dba089c08b948710a626ec6ca88411b1e2b642de857f0b0214fc35686a70a8e1e8c4a3802d0fee171404587d71b2205240e480770ca9521e3c785bd0b010d7667e835d0f2e3652a42c743054952062308d9486bb36546c98cfd273a15042d3948086b30d7421d8358a9031b74113948110821af44dd89c3128e24d42ae85630176520c6c785dd28f9520e0c7919ca9031af42b3547f831a063c6c787e71aa122be23388aea8fb1af49eb8566a8f70bb418e5479844e1b9c2a089470bca1592a3bc541282d51d62e28946a8e7063c30a547186a20d5aa37c5dd128d51b60e4821ea8d7041c1a4c7b1069151a6073823ca51f1ec4947885ea8cf1dbc15b497585da0d944ba54658fce0e7aa31c5d502c15156374847f10025152a30c0750569517e89f824521a15126a2489c0a8bb11fc374885ca8b723b41ce48af831a))) (q (ReplayFast.packedGroup 6 0x3c12462c1310077077c01d47cf888e10f415f82d71e5a3f7c3b282b90a3a261c1ad47a3890a10d422383310f460b8c7ef47a385aa3c1439c82c905be0a7c7968f750eca1cb620a93b68aaf015402494771e0912165188435088e0cc435a86a30f9e121454783130f46155c02480450b0a1cb404988c5287e26747c19479026a2db24cec52f05ae3e2a462c3130ab62db4678811f026a394492d8ea48e5b1a8c02480450d6a161454783130e5a156c6788ea91c9e4f64750472d8d621a8c02480450c2a0c4ca1f8f8722ee3e0ca3c81351a1634445b6866901222f422abc435088e0cc451887cf090a2a3c2ab872d0ab650fc3e08e328e5b12143e78a31086a111c1988a8f0f46267c9ec8dff1c0e0c4c017822d1c9e50fc6fd80531bc61cb4462888d1d6e377c4ce81109d6f029c08f80d09c9f1ad4351849d09be1614685499f94621f3c2428435088e0cc454785570d6a1a8c727849d0ab616144cf4e4fa87e37ec2908e3385ae382a4cfca310f9e121421a844706622a3c1898e328aaf0c4c21a844706621ad435185831c06155c09a899e8f47121421a8447066228c43e78a8f06261ad435187a3093a156c2c28e3398e208a461682511a291e8e21a8447066228c43e784850f462a3c1898229287e37ec0298de3026208c44ce8b449c470b4c16b8df71076382a396c72d06260a5416982d7073237dc70588311c2d26761468147290a0d4c9ce47a3951e0c4c1148049008a1e8ca1f8e9d026208c45a2809117520afc16982d703be3c647b18f8b20d23b223d1c6a30d6a01242c28045008e0c4c2ad8cf11d1a2674752813516da024c68582bf09ba3a44750876b0f460ae24cec55b0d461ad42c28435088614b49ec8d0b1d421384756882f07822672678c22929152a3e35a86a31bba012402380450b0a43f471382d71c862a3c3e09479105e388c71a86a30d623904673c6150bd63442547ce231c4e38d421a86a308861ac472783c10c3633c2242c4850f9e0b8c721875f1c8610d4223833105920b5416f8e2b1c4e38cc9db8739082a0a7a4a5d48506a60b2471544858f9e28c421a84470662252c6738a8f090a0b8c73d948506a6345e1648f28890b0b8c2428f8b00aa33be16a8f00890b04b42718484951f2a3c1718fa4951f04b435a86a30ed24bac26d850b0b0a2a3c87583131cd6156c2df8b6c951f04b42428a8e99cf252c673855705c63ef2673c6b50d46160c0968313010210d42238331133f05445b6494b85aa252a4cec6a30d6a161411486b10c36267c6778c2d1a2e34443f381731d6d252e4a58081273a0c4c5188435088e0cc435a822b0d461ac411692fd00a21ce42c282df133a41c430d82c91e323a4479a855b153717c4688499f8f8251e24cec2c91e29252e16f87cf0ebe0c4c5188435088e0cc415c899d0f66252a242c55b090926763af93b7086a111c19886ab0d623bbc83488c91d763c3441d8efd0c9e18940f6841717a5252e00d84350886014439c92792676252c4b9c7ef0779252e22186b1119252623e7ca310032006c21a844706621ad4355843d0d46110c358897319ce0d5ca4782d505c60b7c4ce87cf1e123f8c4a58f78933b110c3588e271c8638cc4a5c7390eca2324a4d47cf8d461ad451886ab0d6225cc223843d19ce0d5ca4782d505c60b7ca48858506b600bc00c801b086a0cc4189812d0f9e26744cf855b28f2252c7bf499f86261aac3588b6d133e3d8c7bf93a911924b4441d864e933f0c4c6388229185a4e6c4cf88e5292926761148f011f1601442ad948b1d591f3e3e78f8b0e564e6c2ad84e3133a4be425547cf8eaa123c18987850eca525c7778f630e721cac9cd855b0e3a265c54d87cf10c5525e3b284430d6241a446494970e72526e38e9499a0e21f72a4bc6ab098a1ac432a8ef31d763c342ad862d1a25524600c801b08861ac402a8f01292e3bbaa47c447087a339c1ab86a30d561ad435889731462006400d84432922523c24e943f05ae0b4c7058df7292f1d9439b88c90e3a20c43ee548fa92237741898435088e0cc4518843d19ce0d6ca4786b504521a8c11685851bf64e6c2ad899f185a31c44728111292b0cdc08d824f06e9524621a8447066228c421e8ce706b61ad411486a30092011c2c290fd292202440a19479292730b4638824b17a152461168447087a339c088835a99e317c41cc8cf0a91f1ad411486a31c96384c1898049008a16147c98eb30ab6522aa1fd43f00aa01246f5543f9bf6011c77953c587ca4dd2673d43f19ce4f14a44cdeb273a0b8c15c87651e014f16673943f273a0b5416b82b90eca382a68cc05b03c24f12673d43f19ce389c16b82bf1c8651fc7154ce78d461ad451880490b0a10d42238331287e522487e804919ce34647794ce780920b5c15f8ce70ab63e2ca3f8f18a9133c2416b82bf2911523608c8e82a87f28c421a844706621ad411582290d4608b497e80510b0a50fc7c98e4b1d66156c189948b846230b2a44cf311fc651fe3b282b8a87f1a8c35a822d04564bf42c28a31008e10d42238331287e37741648e2b05721d941718e42a87f0c4ca1f8d198ab6339e67387b11a3150fe6fd82c91e320ae43b28a8f85c63e2a519c63f07e928c621a8447066244545188435088e0cc4115843d045a51fca1f90fd151e0d5c143802d045228cc52a82511559) (q (ReplayFast.packedGroup 6 0x195c11582290d461ac41168095005a12543838f3f05b63bac15185571d2a185411885eb1485155e24b8f43092a3cfc32b86ab04060edc0ca8ec11b763d6c31185e91641030e15e82951e9e38bc004822b045208b40618557168a1c9c7af88891d822c2c3e793b3041e3c4474a8231144200b424b8a450c463d0a3e7c009052a3d3c15e8557168a045c32b822b045a1f3c24a84970a712c2e71782951e9e030c00482bd0aae2d143938f5f1112195c11586ab045a36ec3e7c7cf005922260ee822b04120fa46f981db006204ac30f86491e861d3c02f926d01111c9e32b8f4f04561aac358822d0ff21c9c20b81db0c96125c44447278ff2195c7a7822b0d561ac41168ec10c9e1894393888903ba195c24a84971e7e3d0c29c806710da083c2f58e948e4f08ac1168b0b161a00b22abc0c3057a195c14a8f4f0d561ac42ab8f1111923d7c5b68ec10c9e1c9c26d84eb135a3d0a393c6250e4e37cc04a81168e4f1c9c115822d05ba3bac97e80511e7e3a548b992c323092db632b822b0d561ac41f281db2752192a061c2bd052a3d3c11580c303a607441f283e91e22155c35886570d56192c24b822b045a00b4510c28516d9030e15e822b045a3b040618a1d092a2f4401682871e21287632b822b0d461ac41168f3f17a63a5430a85eb03ca288450e802c97a708ac11486a30d62068486e819e97a30a547a7822b045a4bf45b6c2c51dd52d1626d84f709fa3cfc7a3873d118d030e15e82951e9e38bc06185571e2125ee0248f3e8aaf0b141688eeb008e37ca061c0c31e861dc432b86ab0d622324259c64f25a50c9616e8eea818700bc76086571e9e08a435586b1098a1d3c275862301e6019c326892112524b2c44383251be607b44bd8bb3011214e425980c318050c9602480451e7e244474a42bd852a3d3c7178f4b0aae0c947a1874f057a37cc02480471e7e3bac27082db058a267c79d8f111e8e08549d98589278a3d7c4898ec12636019c31684c8857b00bc16e82e509de0b4402f8eeb1e763c4402888c91d2a3d7c5a281dd041a3b0409582bd12e12d1602f802f02564f14760872d92e2078415e43258aae00bc7a582951e9e38bc3968df305ba0c9477580511d291cb62ab8f4b052a3d3c023851b1dd60b149728f10864b08ac11682dd05ca0b447758f3b1e224bf49d4872d0ee23cfc76084fb03c20c947a38589025e4ec254dc245174d1c9e39287271e7e01547754a8f852e0caa396c05f00ba016c7a18f1127523b022abc22b045a1f3c01687071e96155c14a8f4f0012267479f822d04561f3c01684971e8613844cf8df3053e0b9416e82d11e763bac788872d05451f3e14a87cf1e9d28c61728df2933f14b408b499d8e7a147c463c573097d155e14a8f4f045608b42ab8889805a1f3e14282870f473bac1628f108aaf3d1c14a8f4f1c5e1ad411486a3092a3cfc2bf8555148229cc2c4891712861554279813304a216da242ca7f049e2bca1d9c6a30d6214a441893d527da185a14fc22b045a4f020cec19d1e850a563e2800884fb1a8c35894031b6907de38587a883471f1c004419d9e8e1644731411f89fe045a004c447086a0cc4518811f1ea638bc0048f3f00aa01247758df3033a0b7416c8f4f10763cea0cec0491be6014c74a8f4b03f20154775831504521aac35882dd05b20b0c0ce8f4f1e763c4446490690eca3d7c3278ec1276e18946178bd31a3605cc2098cf2833b01246f980551dd6014c35186b10c2e0b7416c8f4f10623cea004c11f1c5e3d4c518802f086a111c19886b504521a8c358849d0e56156c2c2819d062a3bac02380511be63a540048f4b0c2a13e40fc91730bd6300448e8c571b6a221c060808900be017402d8f431e223b0496884cb03964eda004c0511d2a011c6f9849d005e08a435186b1034607dc2558917123a2234443829f0e863d6c30d85f11ace315c060816d001107de26d84fb09c60a547a741a3808e37cc02884350886068c27d8f4f10760ecc1de41a380a23a540238df3005e12ac48b891d111a221c0d1812b0013022400494068347014474a804703e237ca0cec6a30d6a12742c2811f1c5e3d4c2ad872b146200bc21a84470662067402380511be63a540d1827d1e7607dc1728f4f0766342c255891d110e121428c852b1e863d1c02f812f0111121674a849d0d461ac46738f4a876713e44178f4a84fb068c3a1907083473a5424e86a30d623d6c30d8a9a833b1a8c35a849d0b0a047c7178f530ab628c40178435088e0cc4775827d1be6015c24281a3033a0ecc6888f5b0bd220e47a544859be63bac16c8f3a852b4bd47a141a38ab61cac0d181dd042608147a58ec109f2016c09593b10955068e2ad8c7104522f440d180870586342c78894571d8206c40f68d130cee3d2a13ec229185a01141188e94823f28c421a844706621ad435184851c8e155c2c28f8f0f46383c02390fd1e0a1f3c08f809302ce3f0429782d71fbd059e09a855516d9047e7d4811f1cfe496c7e0855509ba342a08fcfa9008e3c14398827d008a3ac4246802f0452029c08f806504622d140668091111222445d48861118e059c14a47cf890a10d422383311462155c7c787a31c1e011c87e86a30d6a161472387cf133a39fc08f93d90126145c5b685551f8126761169191012604423e7c48514621e8c70780470f9e) (ReplayFast.packedGroup 6 0x3a947688fcd09c61cb2055c3530156030c2ab81a3005e03440048165017a155471c816d037505961a980c30346155c01780d100121ad411586ab0d461ac411692fd0f7205942c782d51e1106ee0dd8e38806b08ac116803525fa2f42055c0ab06a700bc6ff82230b1e384a111c0c30012155c0d1802f0f720342055c0c3005e1ad411586ab0d461ac411680ab09d213d47bf92fd02cb0b5488740ab8186068c2ab802f01a202ac0b28e388377163c725416d8b22252c70f41658012163c50740bd9efe1ee411940ab81860b5406181a30aae00bc06880090d6a1aac35186b10156443c2c7816c815702f406181a3025a155c01780d102ca08b411592fd1efe375c018822305920b7c78e8f670eca0ae49db906922060cdc1e28ecd01563a820b2c1a3045a08ac97e80bd0062030c0968557005e034402f81bb124224a4965888b110e3adc069808905920b7c0ee858f04fa12a42ed816f0d4a059213ecf9304fa39aa0b2c1651d22135472841bb834602f4061812d0aae00bc068800905be06ea13ec4d51e3106ee0dd827d0b1e16443dc86b5088e1aac21e86a30d6208b41ab948c84fb08b411592fd0062088c3b282b9276e41a419b83c50f7208cc2c781651dbe376c05542338b1e3e4a0ddc05f00620b2478a82331102022413e8917111a06ea13ec1dd045a08ac97e8f63095612a437985db0f9e1a9430f8e9903a607847624233911606ee75b8e6709aa163c7bc40bd8062030c0d180090aae00bc068873306060c3c05e888110fe4b2c98d81bb04661ee4116822b25fa4454028827d0b1e3d9c7bf8ea120e2417c7d8427d9f2605947bc905f20e23fe2119c6b50d561a8c358910f1dde017c9ce906911923aec4b88f0c83770b7c061416d8f723c2205ec0c30346155c01780d1017a017c02e805b1e3a3b34834816b85be3d9a05ec0c3061e00c40d1812d0aae00bc068808905920b7c05e8f1d1dee3d9c83491031d9a078475040bd891e030c1b682df05920c3c115822d0b1e164405e92fd1dce3c24a4483531cb102f6061830f0aae068c01780d100121ad4351857f0f723e4c05e81659e123de48818eb2817b00c411481e103f205ac29a8c4503ba08ac05e816f02ca12a44898861162a19dc3dc81d31dbd05ae0b1822918a205bc3dc827d1fb1034635a822b04521a8c1168e431c163ef47d28031025a13a4247805f01a205b41878f01050a4bf42bf85371f1631445818b07017a00b40288ead02d6220404482c905be07740f08f29185e3dc20b5d2cb10ca05ac254416d9c86382c7de8fa5025a034402f84e900621ad411582290d4608b416a8f01050a4bf42bf85371f1631446858b07005a014414b8ead1abe05b40b98089265e12a2068c22b045a15546798f8a805f155c061822b045a30b47058cf30186155c0d18c2d1f7a382c096822d0456125c2598287005a00bc3b88f8b09ea0b5478080511d5a034476c81bb078a4f920ddc05b02aa0784044887f11422ff2068d3a918ad02ae02d815503c20224440887f11064b2c44588a111c612ac25480d101a606fc0dd83750dea1bdc2f785e502e602ac05482330dc611c41be871e985b1e0c97a4a31904a193a259ca311bde068c7018ddd09661d8c004849701861ad4223822b087a1a8c358822d058e4e746fb828525fa440c41d857f1bf6378c30a8e070aaa17ac58583571c260cf46a04b0b8e66110c35887870e3a20c441287dc946312cc0d180c30d6a08ac35186b1045a04b416482df273a38ac7908f1525fa440c41d857f1e3218547488f250aaa17ac0a88b98941f1ee472548899e423c647738555061e342a259c5570186345c70541a38186155c0d18e0b141e111c585843d096628c41ad82c917623ca2259c0c30d561ac428982c905be22247948f710ee24ea42594a0f8aae068c70580c31616111c115843d045a3e94616835b141e33ce97e8cee941f3e947058f8b09c6283a673c22b045201441d78213033d315e16f8f70985f4f1476c4c2d8aae068c5858fe3045a166408c8e7a98073cc478e85991cbd2f4601880371c692db66828c2b04a231b25a2c2d505be3bba586c41507792c2e3de8008948b291427684e31f0d29167bf84f91f4100d601a80311c4d222616482df1e5223247b84557801229143de8557018608ac1168b0b25fa22244bd4b0b961613ec2808f829617380c2798dfa948b030c1718a4512f6030a522c55709b6030c223822b087a08b497e88891bf613846ff8a3106b60b2c5d88dee9463111c21e822d02324b9c1e1455781860b8c2ab412d827604b471e4a218b7e045a2abc0090f92155c7098e030b26377c0a892bc941f43ac08b4557801237745078dfb0aae381c51087bd1c05288639285892596263c3bb87490e9a1d3c70d8dff0c7e4b4a507c0c3045608b45074557818608ac1168557111237ec507d2fd12f70b5c6f5488985c6030a2abc55701851f3e02f84c88aaf0b8c2ab46a5845608a402881a08aaf0b843928ddd1bee00f416b82cb1bd637bc2ab89110d4a378c1db8e168aaf232470d874d12350af63c3933a81870a547a780c31e7628c414a8f4f01863cec15e82850f9d0af614a8f4f057a030c71788890aae3cea444c2951e9e0af4004811709ee25ec5a24557840208ac11685570e4e00b402387cf85b63baa393c2291412283c1278a168aaf))))) (q (q (q (ReplayFast.packedGroup 6 0x3ef2396c72d168609745a5472d84d2093c5af471f8e3e3c441718f288e3f0b241688f4e8deb0b7c78a42078346004c6f982071bbe01d438f8435088e1bd4198898b27391bd638f81a3040e377c03b807500e637bc6f98447087a0b1c6fb87271c260d5c19e88250de91c9e01080230ebe2c2a38fc1a3040e377c03a86f79bde37cc1658e0a8deb379c6f78dff0d5610f422186b11c360fec32a862d07a634aa0bec9b702f9081e0d182071bfe01ec6f38df300fa37bc19d843d01fa111c1aa86f48de722142b98330840f068c10380791bce1bcc70380fd1bba37cc2598229028e09145a18e23046237ac6f18ce71bee121c5aa46f581fa12cc0a38245169d081e3798e07098a03f46f981a3088e10f46f7835500fe0cec6ee84b30452051c5a38b4f0462092c6f18207166d1bce07e8ddd1be612cc0d18013088e08a421e81470de601e46f7835506762d1c9ce82cb058e08c47058df7176a378a379c657098a1aac3588de70bdf1934122862316b912ce0d184b31c5e04ac08e8df300d6398a259c137026204946ee806b1c3d0a565cb8b8e84fb38d472184e11c7108ce08b80ab846602ac27084f71f4108ce7bf8f8b09d63e1a055c0ab1f4906ee39e80490a46231a0d1c02f0f920022088c623164103464f3822913be093c4f940c39c6a3d8c11883af1d3902ae26f8fd0805f00240688111005e1ee47de402f805e02ac08880d10ed6030c00493b703461cfc02382a305c210547b5416f8bb605bc3528ea48347044409680c2822306ec05580d10f5600bc143837d054e04447bf859104f90446116822b01560a1c0d1802d0186034426a8111026a1ad4351802f06fa15fc2aa814d13ed068e0dd80c3034602ac01780d109aa011c16b8e590b223bda0ddc0c303460024055802f050e0df406887b909aa0444115822d092e00b402380450376162448b888d05ae39648b58e8c8377011c37a41a3801202ac35a86a3005e0a1c1be857f01a21ee426a80c30222111c1158435045a3e2c2aa81a3092e00b4023804506563c04756830f19e1068e73d81678b223e92088c0d1001204443dc8e428223030c05580d109aa387c0178287045608b40888047005a125c2c88e3882230b5c71340d1852a00bc0558287018608ac11680d11f7a044424b802d008e04b616b81c082230a540688fbd1f8a00bc055828706fa3e0c1158229045a3e7427085991ce6044408b8093012e00b40d18a2f1412095451f40d1805e02ac143837d045608b40968047005a125c06881670aaa06ea0b3c4970465034635a86a30afe08a4068412d818600bc0558295025a1ad4351828706fa15fc0048447086a0cac25986f30ee217bc37a816701264baa379c6b50d4615fc37946f59f160b5c77946f3837608cc2aa81670126342c26e84f31f4908ce1198f7e896708ac116802d0e0e1c543d4412d8606155c09684b28aaf011c88a412d8d561ac42ab812d0ee217bc1878f0105c23bbc9d488c925a64bac28d864e8bdf4cfc7134557898a06ec187858f1e1112ce71e8353861e0702111c4170396203c1fa416d82da068e0d182610e4d068e0b68a6904a22bda0b6c229145e293412e8a3e82cb2bdc1288a3e81570594055412d8d6a1aac35186b11c720c3c88740ab825a030c0048353018605b421e844706aa02ac21a812d065600bc11481a30e222a3451a830f01963bdc55a940d2631068e06180ab025a00bc1be822309b64aec35a86ab0d461ac497a81a286fb08ac1168495009200b2111c0c302da111c0558435025a0cac01786b50d561a8c358857f2576088c28e81a383463c72111d2bb0d6a1aac35186b125ea22240d1c2bf221d05b6096837d018502ae055816502da10f4223816506aa1ad41118435025a0cac055802f0186002435184b30aae15fc0d185550bde17941878d0b0126059a2f7c5ef28f5155e21e844706aa12cc115822d009200b41a985568bdf0c3c2f2c5911cb1155ea0a8ab2896708ac11684dd0346012401684b30f72521c546830f214912ce21a844309b6139c272941d1e023f443038609061e3f9c75683c107322a421bece2b057e389a111c22302cb111c0968009018610f4a42816506ad088e223812d00121ad435184950afe02ac061843d06aa05b41118353a90e05963dc92ba825b02ac01780c300121ad4223822b087a1a8c116828525fa011c2bf802d025a05941aa816d0446521c3dc83530b22397a1a9c33b059639ea111cab70aaa068e2c88e6a82db164470f4165815608b411592fd0d6a1a8c2bf8285005e011c016812d018600240b28e351c56137495e8117012e05b429882cb1c8505b61148e410dde28a4526824b15050596116822b050a011c01692fd0e7e059478c804704521a8c358816d01463e5c15183af1d3a186c1188a43059617b47c5883b1f0d05b61638f6282cb04d4114855509ba27dc5208a73160e025c1258a1a825b125c1148e391efe1554068ca4114e6093c57140bd850a011c01640ab9e4238f401780c3045608a435186b1045a0b2c15f82c71f7a07047b5828525fa011c88180a3005a3e0c7528fc90c3617c41188a42806b138408b402f888e10f411681a3005e02ac7ce82231f8a00d41ab81190b3239ca01ac1a30156380c0178f9d006a030c096855701a2017c115822d05aa0b7c0e08f6b25fa440c83488c91f06) (ReplayFast.packedGroup 6 0x8a40f2803b01862eca305c1bb03521aac35186b10142026426d852d0a5e145c02c806b00de19345e9861500ba182c39f82a1064e1a947c58ead1f4a00ec7e846a584fe1d441658e631c5e3d2c7a190d91d29182e35886a30c2a1aac0d4864d02221464295803b1dfa0b147e8452b9f4a0b1477b45199de60b147c541119d5a0b14746405d8d621a8c30a86ab035219347928f1d1e323a4401dc6230bd60794604400980ba3f0401d80091e0a0444707852f1fbe0b5c7a9411d84124f14854411180122adc78240098222004c0268008822304741db803b09b604447ef805d1f8214ac7ea85151f5214bc707805f023a3ac40fc85191f1e17ac40b886d0021047602e8fc1007604447ef852f1c1e14547d485191f1e14ac7ea873909b610d42218ff1273e244c98d917b1fea047415188250779047601d805d1f8214ac7ea85151f5214bc70784db0a323e3c7f8939f12264c6c8bd8ff512324bc42f486b10d46184c88186a51eea077416686711e5a188c3054111850a14647c7803b00ba3f0411586ab0d461ac4116811d1c1e14b428b8fd51f5222047f886130bd2286c352808f040600b476e8dbb0221286e02e8fc100760474707852d1faa220428c8f8f0a2e3ea43a78725050a136c1158435088608b4758803f20ce244c98d80f31dba01b4016870705460ef4104841503a1220601d805d1f82047470785171f5214b47ea85191f1e1c9426d80a31eea0edc7589221059e18843118f2d1fea182e1f78edc8a3301747e0803b0a46383c2908fdf023b0b8c7a9403b8a32004c01d8f8f022e182c796811d1cfe01dc0358880823b182c796811700763e3c28c8013023a3b74036807b1103383c7d484ef09da3f7c7ea9397110226cc39b8a8c941f20ec1de4a0981fa051a08ec0fd0c163cb401d8f8f0a32004c02e8fc1088e10d421e8a091c1e047450781451ea60d54198833b220e091487e8c66941f06a43058f2d00763e3c02e8fc1045210f42218a1b0142391c1228b4304623ac41078f7507e20f245a9411d80763e3c02e8fc10236286c08e8e46941328d4305c11700763e3c28c801300ba3f0403e806f1f52383c2778fdf2116111c21a8f5306620b544c58f048077045c01d8e0f09c63ea428c802300262ad451a403b8a32004c223843500d601bc038806d1cfe3cb47d484e109be3f7c7ea803b13160cc402e8fc1028a46247a982c71ee900ee76e805d1f82111c21a8229045a00ec7238145065a03c201dcf05045610d4114844300763ac410881a1033e182c41d83ba8077047401d8f528a33002428c8fdf00ba3f04223822b086a08a41168a0f028a383c08b84fb1f1e4bf402785751411283e28c8fdf00ba3f0450d8f8f141e010c7078a4389f6045a507c5191fbe290c7d48497045608b455a802d141e3cb2521c5191fbe290c08b4a1b809e286a521c05d1f8213bc2708e0f1f1e010c50dc57526951466004805d1f82146470792f721163e3c43f8fa891030b0c782487f89c6045a28cc00901ef0514021809c80bb220473f8a430a320174723804f01ee14440388a1a81ef220443f805d1c8e168c2238435065a053c07b4ab5845608b4143807d005914664408e7f148621fc2d186a30d6a15f4440805d1c8e14640a78447086a08a4116804314130cb407c45198b461a8c35a857d10fe3c1402e8e472696010c70782c305ba0b647968fdf0a323dd2440cf5310fe3c1402e8e470b46111c21a832d01ee04fca3b40f78d6a08a4351822d01ee03c4027857c90ff017472385a30d6a08ac351822d009a21fc796888125fa15f49a58f53141204fc1648e0e94130174723822d009a08ac4408285005a125c5044881956a3ea44408f5300d6383c43f82c91e592ad60388e0f10fe28d2546c435088620ec1de82a290ff21fc03a807d1413290c73f487f80ba391c0268285045608b401684971f5221fc440c5911cfd21fe02e8e47045a01341158285005a125c7d484d50b1e3fb202ec0bb151a39fc43f805d161521fe5818ab51c1e168c35a86a30176160c26d84f5110a3e3a02ecab51c1e01741538b03006204bc5468e7f059a28247ba91031d62220403b80731f523b740f0808910fe4c6c4b888251fe9220658191031d621ce455a8e0f006204bc115822d25fa3e3c2aa823103e2022444092cb1116417c0698ff1060641c258ac6830a752c0e5468e7f01762c0c585cf2d00ea068a581cf05156a0b0c7074ab785aa3d4a55aca8d1cfe02ec0358008817b08ac11680bc951b08ac1168a8d1c1e2ad479685930b223fb47d484970ed201c4975851d1fbe2adc0168a0f850a283a55bc047141d2ad65468e0f017601bc0044a8d817628d40d1807d1485146683487650d561ac403e88c925d64b4c28c864e948716447d44a35946a3cb2520c3af0c2d28d61648f5294370a7c9754a0f858a3c12504cf2d05a23f7a503c013023127de1288cae8e5b01d408c429584521cb4114829493bf1b342318850936f3d5c1648f30929706ec03880a1042a02aa494c1a31cc639ec49482e3040d24a60dd80711cd6138473748e39112219211bc22b045a045c0498097005a08a411b8a3b140e09bc5244237846e284c1258a64846f098411b48c780fa2ec2444c5930b223eb2441c8c90c9d219635a86ab0d461ac47398e830b1e39ba3e7ce7b0596397a0b3ce7b02ce)) (q (ReplayFast.packedGroup 6 0x1f40b580750b3208da0b5c16b1e8508de73382df1cc50676412819d005e05bc0b68207034601e403d807304661c9c4db82370b323d0c1648f1c846f398c1648e5e833b06740b7816d005e081c3b28837046506760b7816d0346004c4c587330546008c14284430d6208dc1d8819c846f1ccc0b7816d0346004c1518023005e081c1428447087a110c35883f5046601d415b835b0f0e1c743f787dc846708cc37a8f1084670b241668f3a833b1f743d0416d809a05b20b7c02f02de37cc6f5802f05a620dc6fb416f82de3bac41b8b4482df0b6416a88371e75059e9ce8f1129023baa088c04b0291034643889aa80bb072c10d403b84060262017c02f088e10f4088805d00d601bc1aa803b011603447628f3b1cce3c54092824506762d3a068c05d0076022c0178443087a044403783f100d6004c0b78237048a03442598127024a06747a340d196aa10145a9403b80ba01c4037806b005e08cc0b3860b007603442cc8f31059e3f8a01dcf7100763cea0b3c7c702cd08de72f82c71cc508ce3de816780ba01ac0378071002600bc0b380a1029a05b413e82330f72238a119cf211ed60b1c7a3416d8e7e0c9c150416780ba08a412f808d052901760d1804300ba027c04c84db0452059c11b405d8346010c2ab822b045a05b4016828700ba09f20b6c22902cf14640b2c165049e09745264111845608b403681a30086155c0b3827d050e0df4016849702da082c1198111033a14ca119c20b012e08ca295c25704aa2bda0b3c06d0346010c115816703a6074404f880f0bc9059e03681a3008601762ab802f02ce027407b805d0f724bd4432888903823dac1698f468a3308a41d9ca69145e09a45414167845608a41168097052a0a7c0b3802d07662a0a0b7cebd058e3b02068cf1d058e3d0a01dc2e105963c52017c6ab0d6200bc10a82090f4600ec14388c906fa193c0b780d1135a08ca068c287045608a41168097012a00b406883b314d2099451743b3849a096451f429f8452099c14a419d8aee4d2a0b7c765017b105c9db403b805e082410a86ab0d6200ec05e8a31203102f63d1803b092e02f413e4167845227fc524824d14fd044604e8117009202aa01dc7a300764af402ec13f034500ee3d1802f0076017404b8095045208b40d1934b0f4e03c202ec73304121aac35882150c9a111c21e8443104a0fec02e809107661ee41aa829f0d4a3c7479280c31e3101760ce809c80771e8c0178209042a083c0ee803b09b6059c0dd805d0aae068a02ec6b50d561a8c358805d1d763964780910f1d1a3bf47738155048a188c3a8898480bb1ac435186150d5619340b7805d02223ca475e8f1d1d221d3c0aa82450c462612088c52b02220b1428c8ed90bd609143118cd082cf08ac116853325fa059a01dc02f04121aac35882150c9a1e8c115822d1102045c05581bb25fa000c295805d09ca00ea3d1c02f011e045c01782150412023c035806f00e21e8c0458013041e1a8c358894b0156059ca0e80a30c2d22067948f1d1e4a1f3e27581168f471aac358864d088e10f42218727104a0d7c1fd829f18061a963528e6f1f6a3eb47d0834307a6189469546a58d561ad435186b10d4a3fec74183d30c5a091465346a58b3239dc743862307a634ac3d88d86853f394c3528ecc805f00bc14f806b00de01c40368ebd1d82394c76682cb0f450a7e017822b0346010c04f8099053e05142ab87cf0a5214c45e9888103a607441f485e491031ac435186151da23b2476a8e8b0dde4c4a3e7c27d0c1a3aec76082d71db1155e19385568f473b6439386a58b323b7a2f2c6ab0d621474298864a805f00bc009819d8086068a0b3c167007605bc2c8852b1e3905be73d82c51cbd059e35586b50d461ac40e085e5221d01767e882c51e4900ee79082c51f7900be0b7803b0d4a00bc035806f00e209f40b3883b03521aac358864d17a6017415f800282cf1c9c038806b0f4500be352816f007606a435586b1013e0264017813f02ce09f428e85310c9a2f4c02e8003057e28747a54167853e06a4223822b0d5610f4358822d050e232415c802d06b6125c32a8003033a0b5c3dc81668d4b05bc01d87cf013e0df414386a48f9f06a435586b100d601bc038827d0e4e209432a80030f460afc79088891cbd1e8e7a388891cc509f695d827c8d4b14a4a0a827d8f463d3a0b7c03b088e10f439f80a305460a841d783270966068c035806f06aa05bc13e860b0d4a47a444081df1d291a9699881a28c171f3c731427d8d461ac4294941d1076185a0b7c327034601ac038843d088e01bc1aa84b3075e028c11486a30d62186c30586a50e4e09f4a43808d168e2de459b88e302dd1a9630581a300d610f4223806f06aa12cc3e786a5011a47a4440d31703be0b2c74846a5a666068a305c1a300d601c40ce427d888e10d49de80a0807706ec305814503460234037807104fa1cfc15183af007509f63e392bb022e3d3c788851909c214aa01dc60b028a068c038806f011a050c0dd83fd0d461ac439f80a30546186c01d827d1d223a54165883b1d5909f6114883b022e077c13e892904622a6a01dc43d088e0d540d18059035208a435586b10c9a017413f803b1d523d2c73b8e41067608c40ef8baa80770e2c01d8e6f1efe3a8471c80a7212900ee01d8e9d0187137c08b403b8c46) (q (ReplayFast.packedGroup 6 0x27ea455c8ab11da0e6a7abcf571a9e102c6bc4f57880210146ac4f53802e007c04c4f4f8fe21c727a5c331065a01342c34f47809a012c1dc4f4388a60c6279fc35b06ae01d49a2401d803a004c07a4f3b8d9e1614356861a9e6b119c7944f318d1214f2796cefd008e0ee2794c18d1d8a22ba709c561258a3252204ce131af210245fa4f25899614ea790c59310b9213617f80dd229d0c36186884c9e3b06cc0d78cd89e3319dc2e68f15895e4b52788cdd71b350a6e0cb829b077d3c3626392309e130ac4a23807306b13c169b3884c9e0347d48ab831520e53bf61dc8ec105413bde9b3831e9c071a247014ef39002217a777c37f0fe61fbc51f4ee7908e4e8a76fc7ab28b93b762d187cc9db33b5403c83549dab0d6c1aa876b276d3b468df83d111f50d161a28ecd83520a9c1f84ec996322c740164d3f8dc22004352865d0b8a06cc69f419b8fea1b440cd4ec59d8245041dc4ec187721d0c1de4ebd88ce065c1df804d04753aee498894f0abe1a5c2f9431d88c20c749b388528337066c750442d917210b2759c3bb0e7e329a758c6e5251d3ab6062879706353aa634b855c834301140d04ea585da0c5a750c67925110d2623e8103069128c6230886526ce28c274ec2db23713a6634d86149d2b1abc35086149d23235c18b4e8d8442085c34081da9cff39fc8b0941f207139fe73f82d105ba450a745c6e526c53a1e035806f06a93a0e0e394469cff404c16290209cf7130c82e804f065538ae23282971c5539de16f82e305924722739c2c7204932ee2e988070fde32ea737c6810ca139ae270904e9ccf0dfc1f84e6388ca065c075823a9cbf26ec72cc9c90d49394e02180989ca3393c6fc82e11c19393e6fa8f3d05ca3d42725c06d03a1391e79e8f13059a37d2721c44106553906021809a9c7b1dbc03a82b887530ea42264e398d02385a71ac465052e065c1dc4e3380da075a717c8f707b538ae021832a9c4f01bc4604e2386b60d543b58e1f80de4eda70dd28728b926de3d289b6968b1b445a24e17a8ce3bec15a80790ca1382e1bf8def123e21147054e13881e10145f54e0f88ae213a705c37f123e12044238a3e9c0f1fd40ca83be9c071e0c29d4dff8ebe1c726fdc7a7065d37de372937082ff0724266865082f705fc002817a98130a2c6044ad3880a2b4a6f9c0bb0f1e314a6f7c46505321fcc1dd4c518f0631425fec06b013903be0778bfc9bd70aa48554de78b5a131c2ce4de38cf6173467b4ddf84560e049504ddd8cfe087a6edc345084e0f7a6ebcc95258a2cda6ddc28d077136d62dc85fe9b1f0a5c9a64d878fbe213a6b3c7d101a1357e03c82b89a371b5435b4d17830e065c0164b378d921e5c59b4d1388de11c46454d1188ca11041d4832a99fb0aa420291ae865311042198447065133ce60681b9179133c60c1802c99df2fac6c281b11951339e362885299770e0c3ee40d181a22202653c3bb077a01441504c5795522ab438e4c518d1220f2617c6c90d9a3162604c3810059300e2028ad697ff1e846d14bfd8da6090a5e9cb9700260124969853a87830d5c1e0835a86534abc194844c97a311c42368ca8976b01d446443c180ea4eda199c33307812ece22692af05fa1c725d8c299065d2eb602784c297571cf45cbc53d281614ca5bcc06f05692dae257857c968f12bc3428618874b0e942264b458336090a59bc0c50b5250aa518c79714612c363ef861896171a14a394b0388d203bc1984ab791ae33f255ac2fd0f191e8623387a09537065430c4a8d8ff220f251fc71d146a0acc1f9433388820cca3f0c7e1130528d6404880d0e3928c6062831c943b241c46c4a1b88ce4a024dbc46505320be419649af8f661ed438e49ad8bca51121bec50306f905be27c816e860b116418249ab89ee429a4c2c01525311ac63fa86b08a331b5c28c497b8e9644324b8c5cd17fd252e2d38d8e9253119ca0848ff80ce2daa01fc03f20cd23f624988fe91c7124c47e45cb8926172a435c28110d50bde14082f68d571ba435546a588f21a92193c071064d227e36293ca911313e49cf4881807e417a438c06d248521962308cba8f4711a493f47a18da24cda3c3c06712e104a63a081288e67015488347318a5226ba393c07d13591bd602a916e8d6b2214951832a8d630dfc0cd8b0c8d5711fc42d46a58dc24c52351c809101a1e7a305c7f50c2d179607288ae8af3039ca41457788ca08a4072891f0d42090a2b6c43b085e0cb22abc467047d05f6053803902f9146632c92a489671fd4a16444380a6180ca0e443d8da609021eec56d0af21ada1edc3dd08420f6a1bec72512364e7a193c51701ed04a60298128864b14a49d7404180821cc4256416b845608b40b5429580e6046213ec24f1b35097e12f8fa11f3a13c47bf425f84be3e1c2728f8284bf137c26e8fb8846f139c08b423380464d02103c26904ba2e9a0cec251175905be0fc889e82d70a14026802c805f15cc4424009801205ac017871f02de05b40d1807d02d600bc0b7816d03461c7c03a819d05c639ec7d285990b223f8c3de8fbc833b05ac017871f02de05b40d180751e86398c2cc85911eae1ef47a3416f82de0c947a7416f85c633ba017c16b005e081c6f98e0b02da25ea0b5c7b902de05b40178207033a05ac7ab82df1ef105ae017816f02da081c0ce81a30466) (ReplayFast.packedGroup 6 0x51de81884df206551ce271917ca8cf1ab434f8612a8cb1a6c309545b80de0ae2a2bc727288b203c9f2543f802a004c04a91e89f730de47dc542d87fe1222a15d243283f0a3c0e054178ec613429dec89f0fce512203ac07528fd3f2623f82489e9f4ef427d84ef23f92c2e3688b0a930b08a44c24df788ee3d3a617c6bf185d1ac623e8df6888f119c358438987123f2221ac44700121e3c21a8330a4f71ba493d532388f24c8a9c1c47f2705504e2349412a147019c851531980e64d7a8efc2d7057e477a80dd01b26314aee12b8a68a3c7412c2799058a19f0eec7fb83b8a15b478c85690cf067a42da8f1d1e3257646da505c26f1415284e12e8a12a7bb072c9ee5415885e0fd2a08cc9518554c4e60c86a518514bf665086a519714b9e97e9312852f0a5c97344d78d121a0426b4e078832381a590c65f0cca2c8244dc1831135470681a82c3236928be0b28a6904d228ba739ce7323820b2481e4e7385be39caa05d03123620b348f54cdd8db61b7436b8cdca80f1d0426146078c0e0ef2a01c6db0dba2d8a9ffc7710e394fc602784be975b15ec5d653cb87de192a9e0d03d09c240fa9ded20309c6482a9d8d22909c648ca99bd337242a40dc17291f086670ccc25e53afa62a4d4e825935320b14e8e81c903109c240ca9cfc6ad0d3e185a9cec439085e0eea9cdc18d04414e5e012801701e94dc615f82d5204d4d8e14293629b1f11941968d8f06614da6342853aa6cf1a2429d43a59cfe0e947a88df51ca30b447894e4f9ca2393a5a2c46716894d2e80d934aa37313ec9274e519ca20b7c1718f7299a3197c6684e779cee46e298ad31524a6138c933536385120cb29a9c4e120a14c5627784fb248d4a6694c837326294d2e8f8903705b2457a9a0c73f0f514cfe31e85809137175444d4605a8c223043024b998d7a1aec5cc528fa51e2d32433c8850976219c3a083bea66f4cdc16f82e120b14cde82182e3247d4cce97a87cca66340d416691b48e6b1cd439c83ba827b04f425e532f8e6e4f5283ac6bf0d7636927fecffd17e219846d04ffd8cce19645f9433380aa0cca58bc6bd0d762c5a09ec467032e013c11d4131826241d4099813d1ff94c668af91b7058640da73bce7726320b2c1709022a63339dc81582c7208940a62338c09077a0eec1428d16a0374c6481482bf20354c6616a82c92299038e071802ca62f1cfc8d5489b8702226a0fbc70103ed316e35f86c10d7a316a98acb4d06da4a625d9c46517654c4e532825114754c0e0c181daa5fb09741348a2a98bf1afc36086bb18bd4be621c816093ef498493784ef20a9081e10389f71889081e12e8269183d0676103819d040e2efc1318c1a840f09bc103419d84ae067297bc01901f14bd639e84ba975b1cf45d64cf1808a33c404f52a5a50e4a92973c19100ad4b9603892d5808e02721d5c04717f90e961d583a4a4ff08641d7821e866711940278053066546e693f91af23720b94810527fa4fe40e4167902ea4ff0b4416691f2970f01cc03a8e669687099c5c3826904ba2d0a5b2cb6524fd4b4635f86bd1b394af6038814ea4ff49fc672836f16e5478e19f833b23c52d961b98b64a5770d0c90c4369a5760dcc1b452bb969e0d9c5aa436986d2320221ec0e70879284e12b8a12a54b32041b08c6ca54326f464a529fa42e41dc18a915ea53331b41b78b5487af11b41eb4a5594e6295464a8a88a51f32545b0528992ea31b259cc47527fd2cd61298b3504ae09bc5aa4b35966a097459c528786ce0db46334b6586ce0db45b2527f86d20d845b4526d8da21e8a7a7c6e3037209223f6c7ed1e9d496e239847119c10d1e1b082ed068d490e399944d26da16028f4c68725b208828c4cc7704962f528bbd2b510a145ce1bc8fdea2df096464d516b838e0ac41fb514ba6da49f411d4cf3831e090a677ccf319dd25c63688970a2831b44120411380d6044a152c6f5054a1cfc2be4f1d9506096457b4cf39e3a33ca88ac6d10c29441e0759001831608ea098d075200204c481a4e339ea638ca87ec04701313ef637281031f7943ae22d86c72605437615a8b7900f2085a86cc225044e309239dc73b0fed429e34481169feb1b4c0c58ff4a14b4294132825918494296625824d196926064c086a4a12b4a7c990508b913e1714a0b50718fea4fc2833c1b91f5103be23480ee9de711e47794f3ba58251349b686f524fa3cea82fc01f03493fee228839e9ff310c41204ff581da08f27f8c45710a13fb681b903909d640ca7f3c8071016510a3edc76d0fb51f5e0b887d69fc711dc23f8d8a9fbf0bb422c88d096071e9c5814fd98fce334a7dec7b11f79214e22e88528e271c3438946b78dd61ada1c8c8d511a20e4418c410f804e00840874fd582c60e6a7e8c38707e53f361bc839c9f93175c3ee41b388f23bcc40081b326a53f163f386c502e24da27e0c7df07413bce3708ef29f5b109c1bb8fac9f7b15042d4859e9f7306cc7d44fb5870a0fd2473d45b11cd3cfe2198f3e9f631d8c38e434991b60d227d6c3f3054e0d1a7d4c47910024d4c3524fa586563e5e39f8f749f270ac41aa4f8f85f24ab47c5c32d1f0701347bfc73905453de61c387ed22953dd602382a29ee3189442d4f6b901e072c9c088c71cdd3d9e78a86ad261d3d8e0b994649ebf1b340b9944a9eb701140cf49fb80aa)))) (q (q (ReplayFast.packedGroup 6 0x1ce438e876107f6195463f8c890b320f3c0d94b718d4210dc120843f08920d547388f1f1d9e38ec7a2833b048a30545dc823103d20b2c7518f6922063e9a14cc43f02fa01ac036806f00460abc4238449108a1114142808b053239c478f8ecf14823e9c39c871d06aa3d143b0833b07f63edc1e98b71020231fa520c17d055e01bc78f82cf1ed20854520429982fa01bc14c84eb09c234ac1fe82cf1ccf10dc2228f271e3608445b24d2b886e1114520821504223d945b2d3870779290615784db0d421abca5694bb0c7a028c520429982fa022c21f806b0d5201b403782af08921abc1aa829906d21d843af8655083228cc7ac85991cc928ce21f844507f60cfc77085991ca90cfe19f8e61058e39a219fca331e2e3ce4799862d079a0cfc6954a338b320b1c7bd4369887e11241aa8e7d1ea23b6c122836891973cac1638f72853310fc224817d00d601bc1aa808b0046211c42282850e3a1ce414c8b651ea105f602382af09b6112421b809f02fa125438382a1054628cc07b8331119652b43e38fd31f4e137c7c648cb89b6027c21b84451056232a71bcf6905c23d12519c4db086e111419394af119620bc3edcfa70c0b3e3426e8fbe82fb136c023809d013e11243598437088a05f43fd86050fb64fac4fd46058d66112426d8047013a05f43fd8025013e0abc21b8445050a0c9c5f382150c0a50f4762829c8c0b011c26d809f055e1acc224809d02fa1fec193821517ce4df421f80b9021634bc3028e67146638dc26e8f1f1ed20b1c7a24e37886e1a849408e371e363d0474f8f651d9608c424383c9187d28ce7a48f6d058e3c8a3fdc0f7028602e20bec04709b6027c0ee809d055e112421b843f088a1abc142802d02a628cc3ed80f7028634bc1c58cf102c208240e18f2d1daa0cc486e81bb02fa3d347b782c71e4d05f63fd8f1f1c7639c47c08ea304fe018c24685eb02f91fee26f8f1b1e820b1c7b247db89b6011c04f82af0d421abc19389fb096618f2193c3270fb63e8c26e8fba8fb713c426f8f9e864f3e047c284e51f110abe26d87fb0fb6011c038809f25ca125c22486b3050a0abc1938143017200b4697889b25b934be2248437053a0a8c39f833094674df45f38160855f136c15787fb0fb637a40238071013e10fc2228d2f29724df410a8a331eca0b3c78d4d2f89b61fec3ed92e5089210dc69753eba70e232a6f4d2e52996112421b8f8d1a5f1ccc9dd88848ff70abca6587fb1f1a3436a6582850e8a1f84a6647fb855e136c17182d10ff64e3478d47fb850a1d143f08f128fb70a141578dfd0e8a1ede3f08df12996530c70642af892e211c22486b3108a112c354843f0d421114142848d29561c9427d87b70fc21f6c38e87490ed2343402c807b00ee01c42678de907f60d7c6f08df11c3a38541e9834304fe34ac69782af0f5a1fec9f54d0da95613ec14287b70fc2136c27b84f31a1a53466f894c3859637d2686c285092e1f8422486b3088a1abc02392e5054234349be8be702c200b4a1e80b9028652367a482cb1e4534367a682cb1e4d232e5f3821507791edea5584f709f6136c3a1873f0e021c94246843f088a0f0c686805900f601f40388de91be238247088e191bc21d443db8e150f0a0d0c4658e1d104e0fc4a4648cb84fe1f441e986ff11960abaa55d4cb09b6530c70680711a1a532ca618e0d09b601c4023809f25ca125c42386b3108a112c354843f0d42111414287e10fb61c741518f2b1fd61da4a678fbf09e23f4c9be82151db60fd47b983cd2955533e13f838b013e077424684490d6611143578143028a39f472280b900c600b4678815302c23abc0be937d0bd63f4aa65c2850e7200caa61c4f909ea136c7df8fd32986134ca6593e5299b3cac1648f50a997209c21f8445271a0feaa61c4db09a63dcc21f844514660b34795548d908a1db4a614a33a7ca28cc39353ff9fd23e347f58eaf0fa252323f0c847108a125c9ff479993321f843cc54c98f22001c4c146078c7a182430353a789c222027d8c72509f64e9a4cec055089210dc4ce4e258ed23e9a3dbc847089210fc3b4919106aa1eda4ced183133a0cc2019c847108a125c7d84031806200cc71254c78c0e18f2a62c55b0955530e31f8812a98313bc27d8f80a97f3f4c2778e08a96f0f4c31694b6a97b52f47048fa309c63e22a5ed4bd1bfa13b47c054bd89be13e470054b9a9723e242798fbaa9773dbc2758f68a97313dc27e8f84a96f0cf46954b4b968642945af8b8f049e2d2a4dac19d136a52d6a5a82550496312aa5accb504c23092a59c64124e152c6405864aa95f52bc27384f31f0152be7cf84e11f0952b6a5684e109d63e22a56cfa309ee3e02260c4c1066152ae7a88f2b089210fc1ab8fe5067a3d447b984871a5152a628d8116a94f3c8c0348f9ea94b145c08b54a38ed21edaa50c20326b5527e4238845050a12543a2871ca93b1ca42f48553094d526e3a787511e3d52667d38f8d09c63832a4bc7250e463e6296ac06f25a952569c880f2a92313bc08b548f8c421d64402548d872e0342088c045022119c686f86230df619c43f589a712bd501630c85cd17f6184c34d940497f701b40228bfa8c8b19149c2548b81ce1602569cad315e552260aa817ca90f1e0c9ea548583da188c3385481a45e137c912547b898e488aa3cc40b0911) (q (ReplayFast.packedGroup 6 0xfc39f93c714820b8c1be8f5c807f0abc0d980010e9e393c2478031007e38641718f5c807f17a41be88210fd23872005ce1105c63d52000c2af036600c40238001076e028c2c3838b001607bc01f8e9b05c23a5a0f7c03103660abc0238001076e028c2c3838b067e002a01fc03103660abc0238001076e028c2c3838b00161d3c19a400b9f1a3abc7b985eb001620547f5400b83f61884005886c8003011c1578657036600c442284370d421114357861300023e347f4872f0bd218147b981ef1db619c41de8eaf27fe0a8c14e803f03f648841cb87010e7e246492e861f102605ec47c83c516fe09c4208467180da011c21b86a1040643f49888145048107be7b985e90e5e195c26286a90d5e06a431181ef0c9a19c42058da08c0b1cbc01886f31d5e00fc48c92f10c0a3b6c31191848c0b011c21b86a1041242a40a280f3848226d2000c2af0cae1abc3508613008e00c4224843f0e9e525c0008f99111e03cc771860511963cdc1658f5c8c0b0004302488f80622484965803f1d721814379d3c7075e223c39f817b24f90006a4b874f055e00c4a4a80010de6227644e8f1705c23c4a44ec2cf05963cf2379c6f31d7e0b2c76146f3808e01b410490a90b7e027a000c2af292e1d3c32b86af0d42184c018806f0de60004079892512de22742f485ed1f363a7c3e8948f078a0f3470f8f650e024f1a44ec6230d52131432b86af0c96011c01890df16e236e2000c6a9098a0abc32b86af0d42184ca4b86f30c9601bc0238031089210fc44e88cb1dca3b2c31085e91b7200045b8c1dd0b7e0262000c621000221b2465c06f21520f940a18ed516f122761578657292e1bcc0d9883c8de71d3c157803127660fbc37980f31d8e0b8476146f38e9e00c49c842af855e1bcc44e817d0a5a0abc0d98e4e8de70abc0d986f31fa518167be82e11eb90abe46582af16e206cc7f586051c3a0b8c7b04b71904e232a507c52d02f60282465c1b3098a3f4c3a78fd316e2283c4658e08941f3e2401886a10d5e011c05186131fb6283c75593ed075e083c82f4a0f8e4a283a5b8cf891fa61c9401886a10d5e16fc29c80a30c263f6c4478a0f1d55223e02383af041e3d4c0d242af83661314447817d16e23f4c157853896e320e44474b659bfa0b8c7a04a419c323794507c91b11011fa639287d10eee263c96589a71f6212b425387e9299238424cfd3910f0d232e1718f4c911f06cc4478fd3113b3dbc1708f4c8b2b16544a3488f83661bce72786058062267a19fcf6505c23d02157c0471f121c943ac80310d421abc05186131fb61ddc4c7898d25964c6c9d387871d563b5c1d794a083671e0c0bec031022d05ee22484370c0900c6018817b293e1d843b289fb09b618f40be82af0d5210fc22286af01a6440c0ca89b307e6192c0d9833f1c3a13b47ee433f867e38246fc8df10c4208041e58be8867f13b47b782cd1e4d06ce7008f1f059a3da20bdc17d00620abc41a94bc82571acc350857f02da15f2069c4370d42111435787f5141e185a018c1b302fa0abc26d94991c1a3e9c39989fb110a18f427684e906060e2c2a585db297e3efc8c186091c8a3abc018812b046207c4069817b113a223a0d9c17d055e136c19f863d03661bcc27785030d0e3e8a379ce0109d61a1c704433fa98238042708dfc836706cc14ccb3504a62d045c7825516bd06ce157817d0532136c2248437036652f4399888501d21bca14cd32b1c0a13bc7cf41b3855e05f499581b309de13846fe8a331c0906ce157817d265638047cf84fb14663e020bec2af09b6112421b804702fa06cc7bf829d13f60a8c39f82991f4e52bca56833f014218160a28330867f01bc78f8215059e3da214cc1b313f6011c7bf817d00de0abc26d82991a5e0514050833f1bfe3e3219fc4e109be3d447e9821511950a66a578604836705f403582af0366008c4238845050a0cfca578a411f3e39c47d3873905321c72520c17d055e06cc19f94af0046211c42282850c0a1ce41b4c7790e390cfe0d984db086e111439988850c7a2dc4050819514820cfc7a484e51e9a08545b2433f82fa01bc0d9849d09b61ccca4f888516e2028452083690c7a01ac0368d2b067d0da679184e51e4e0854733433f89b6028421f844906aa111472a8e7509ca139c73c8369042a208c33d875f07e20cfa695ca4109b605f40d98733293e22145b880a1093a01ac037806d0b2216647e3875f06d20b3c6954a4189b60abc0be81b30e66527c4428b71014201ac7cf8e7114823e9c14cc75f05312dc6224843727750a662c98fae8377163c74241b382fa01ac036806f055e136c2248437053202840a28b71036613846ff873303760cc26ffcf1b05963d02519c99d0e6506ce157817d00d601bc036829909b602840a28b71087e11241aa8023108e211421b86a90d5e0a140d98edb1d8646b439c83310e3a06ec3b0875f1d96195426f8a3310763b5a0d9cb71108e211414281b31e56398439c871d0ebe166479941b396e210fc2248355108e211435484450d5e0a140d98e7d1cca1ce438e87610ebe0fec32a8e89296e3a120d9c847108a0a1412281b306760d0c7a88f590e7237fa0d9cb71087e11241aa8bb91d9e3d440f481b29d9f1a8421b8241182a0b1c0d98e45119608c41d78eae836710fc3548c8f108e211422286af050a) (ReplayFast.packedGroup 6 0x1d4416582cf1eba3cf40268f4d0a3605ee10a809e809b0134a4e4007807e125c0058031108e21141428e0d1c2a37f43908769091a154c38e87431c3205ec886898f131a4b2c9da9187293a129c0038e090f321bf4a68876927ca01f41e292d30c3e18fc4028e1c82f738343a8874d1be2387403e88c91c9d034609f80af269a0264016818125010136965898f221900fe3c787ab1dba002e000804d00161e3c01f80d102f63e9c19a8e0c82f7532c700852f235a1f040bd835f1f5d034601f800101a23e9c140c83700023da400082df1e890346026803f29963d440408e4f05920a0c795403f809a0a0401f403b80da00ea01fc775000200fc71b83351c9d00fe01f83351bea0a0c068403f80161c8400080311c0200fc965898f0eee1d34a4d93b31f6d0a0600081ef009a0a04141837d85c63942140c081050105be4228743076e05ba1afc0470f5600c4224843f25aa2ff478f8e7106be0d0c5ba810119050cd601894a485071aa4357877127ca01f49d483e725d64b4c289864e85031dd4727403f80023e04005878f00621a8435780a31f66220475186f3041e0ebc3098a0f24f9002e000803100163e047d5873f1e8a1f1c7d382811c02011c151838b05c23da405183af1f6600fc75142818f8e3e9c0f7c2e31e89002e14284972996002c7c68fe10e7e1f847a88f2b0592383402380710a2e4b94a6782a280170a140f787e10e7e4e3428b800a83df00c40688f1305a252946fa40d180620b2c17194a51be1013600082851f3e532c7df804d1f861cfc3f0948c809b00047cf94cb1f7e123c0008f9f29963efc0688fcb009a0c0c7c287251bb200c441f81ef1e464f9403e93a9078a0f9c7698fcf0fa21d341408fc71e921ddc4c693b5100a187c31293e31f76146c1718e0485031d343e88725091a1e144bd8803131e263442b885513324b2c4c193b527921e6c1408007050620142a785591092465425641ef80023e7ca658fbf05963d22068c0011f3e532c7df8845050a1d0c1db87e101a205be41981ee81a33c8c1678f6c809b00047cf94cb1f7e04ac018804d1c7e04ec7e180d1091d04ee423934081a33e1439281f92596263c4108fcf0e9a1dda026c0011f3e532c7df8f85006201349b682a107161d0c7e580d1075e00fc75340d180023e7ca65848f1f7d00fe392888101a24b2c37d90d68003000419a803f02763efc0b78fcb06fa0eaa247cf6d05c23d221bec03102da1cfc7a482e305c20b2c7028f6d1e46011c9d993c71a5e3f3c1be8ea68757000409d87cd007e000419a813b1f7e1c943a780311e920b8c17082cb1c0a3db479193b30ed63f3c306899f1da505be7a482e305c238140518f6c82771f1439c803f066a000409584c50062211c42282851f861efc7e387550f0a04ec38e87610eca3f3c79194a702de38fc7c18f490592381420885991ce905be13f872b091e07e4489931b10c64e643e88fbb105e3f2a09dc01b131600fc00087bf0256112421b8331027620dc7b6413b9e921ce400d82a30046112421f82df058e3814791841106b651fa01fc335000204ac0188847108a0a1409d803f0e721d7c119871d0036262c15187b9089210dc198816f0aa607820b7c01b0d423d540b784d51e5e0b24708813f1ca64a6c9a6403f866a0eac2a98555007e3f840b68e44807f04ec19a83ab0aaa18142c3816d007d161e09d8335075615543c343ab82761cbc1d5816d1c8a16443028e2087571cbc09d8001098a21b47a88e450b2239f426a8f2b05920b1c7068f7300d604fc87e8587075521b609d872f0f0f18142c8874f00623a043388e650ed60b8c1708de11cd24ecc3068e891caa444c3c346058002131426a87e9009a21b478982e305c237c43028f1690db013400084c505a20b2c1678df51e7a1816035813f0c0a43f23f4ce31059638b2397c3350e5e00c40bb8f508e5f1cbc19a813b000204ac01880bb089210dc1988591098a05dc7f08e7d062613546858f2b0a660b1c41c8f728e5f1eec09d46719cfa39941658e6082770cd4000812b0062211c142858f02763fbc0b6873f0f5239342aa86711fca05de3a781768ce321140f08779288507863c18b068277163c19a80310e56154c3388e1500be00dc255891d2596221c4c7872f1eb204ec16f82c901123dec799910320d23ad40f08ee08e5f3f943a7910c8ce31e3c2c7800102561f340238449086e46b47bf85911d0a0cc4208c06b008e1a8409f934d253643f21bec38b1acd0cd60008f8508223e341be8f910f720cd21bec0011f0a0cd41be878f08223e3439c88470892211421b82850ebe1c7400d82a1066210447c68739050a2114423875f0e3a006c15182a109aa3c6c1198001025611243508f41059237f409f90fd2536363a1bec00106fa3e12302c09d0b0f0854299441180023e142c785911f2a39b426a8dfe86fb164473643358b1e3e52157c7830a6507e601e94c482df1644740403f8b223882000c2af0cae06cc2628031108a000429c803f1f1a383402f83350e860edc74a8eaf0fee05bc0fc85eb076208744368f731fd60b341f78f2a866b06cc01f8f8d0002383415780311fd217a4444891312324c6c978917b290a3fac76d83ef299900fe0008b6503660abc32b8001108a393c01f8743076e07be1d88e950fed00fe0d982af00021d3c72787250062))) (q (ReplayFast.packedGroup 6 0x34c7e74055807e00044fd83b10e8a4f1c35086af0c2e18f43be949e805f00bc00089fb00aa1fd4068412b93f61fd431e4055800200fc02a8745278e1a8435786170c7a03462dc905c80ab000401785210a46393a017c001086e1d143998449005e130201fc00113f610dc222803f00aa147c303405581a2002c02a8fbe81a300fc00089fb086e111429289b3298d015600580d100aa3f2a068c03f00163db4000938705ca381202ac03f00163db4000949f13f61ccc21b84450fbe0ef4304863d20ba01547e3876b059e3c8a02ac7750f5636d201fc00b0002527c3a489fb00620ec402a80d11f961c8c3bb80d1001600044fd83b11f960154a4f803f0ede3f3c39187d10e8a0e2c4c789a70fd6176c9928e0505c63d22068ca3300010156000949f007e1d940058733133a3efa01fc00b00021ccc4ce803f10763efa01fc00b00021ccc4ce948c801700044fd873300aa10dc22285a3007e002c0688527270e182444283bd042a027c050806b01d20532068c0d10002527c09581350ede227209ac12b001603443ba816f000104ae005803f00021d1435086af01460782008c4152609002e068877500021ccc3a28495108e211431e905d00164cec6da400b8002417431e80d10eea1ccc6da800120ba1d1401f932500161ccc00887a71fad00460008745007e194ca4f876720ba034400587490e6600c400880a31139004600887a71fe5004639187770f4e26347d58f2f00224c6c034939881a71f449cc93470fd5034601f800b00021d1439986a10d5e034c29485271fc2034405193c70c2e1e9c82e40d1807e000406985291ea203447d38745092a211c4228f73058e3cac99d812a81a700fc00089fb0e66221431e8135089210dc0b6819501a505b621b84450fea0ef209ac0010c7a221401f87450e66112421b86af01464f1c9dc821501a74eec05040d1800212742888de8807f000401f80d301a23434000949f1f4e1d947a282c91e3d0346069803f03de0a1400087450fc21dd406880d3800200fc3a282850f6e380201fc4c50b460004a4f8745092a211c422803f0eca4cec069853b00021ccc2d185ff1109034e000949f007e1d9441c8e4e807f0004a4f803f098a002c2d1873301a61d7c7f087a702da2212069c00b00021ccc2c78fef1fca1e0c3d3888481a305f44fd403f8eea00044fd817d29a1002e2d18001293e1e3c06880d3007e002c70080d101a600fc7068df5026a034401f80010e8a1254423884526760a0201fc0d300021ccc3c78449086e0cc4a4f833f03761dac1418fa7007e3d12141c1bb00021ccc3c78449086e0cc419a949f0ed6034c2c8867083770004399878f089210dc1988283066a06ea141c0010e661e3c224843706620cfc1418fae867f0004399851125ca03a444242838f1e00043998449086e0cc400082830a22164c738833580d604fc9a2428380021ccc44280e925ca0d7a069c0010e661e3c224843706620344a4f89fb29961d7c14185290e6218f407480a1032a034a0ddc59103750a0e70082818b1e38520b7d30513f503463c7816f0b460004a4f80d10002527c3bc80810b4600c429d811683c34f1c30b417d81021124225843f1c9e0b8c1d2416f800205f43c785a30e661acc35086830d1241742c180e9053105b658a905c8257163c7f240d1a996002e3b487cc800f163c7ac40018016168c00380810002532c068877100fa4e34969867d0a790346003800129960df4a664001800203447d381ef000d034614080078016168c09580010062112421b8285000e1ce4a658f811c02011c8d68f7f0f8a3eac198855301a23ebc208816c81a3211c422875f03c21c72003c001000e38040008fa71e8a034401f416d8b2639c2068c0011f4e3d1406882e11ed1034600580011f0203447d5803102de4ecc7d98fb70e9a013409dc8391f4503460008f810e4a002c2d1812b006205b409d8e3b1e8a0c0c01e85550b12245c965888d131e3adc738803f09aa3ebc3a58776807f0b2c78f4007850a001c01f80d11c221cfc3f094d0826b0b2c6f840d18016168c03880d1026a0a0c7f787691eaa0b2c79782e11eee0cd45cb93e28507125c4238845050a1cfc3f0871d0ed23d641658f3281a30a140688f910e7e1f846ff40d180621d2c00587250eee263c965858900e2011c24b85a302560a14068816d0e7e1f843f440d1886e1a8472480d10b263a0209ac031295100fe00384970016168c0958031108e1124422843f0d421abc1428fe11f1a38340b6873f1c8a1f8438e8f510aaa3cac3b481351fca0d5c19e8d3d16ee146c2658097058e3f4c6a18bd91ee619740b786131a81001e24b800b0b4604ac0188847108a1a843578285007e001c1418f8d1fca154c3b4871d0e863fa4a548fd30c2617a47e986ef1b850a0e01882831f2a52a46ff8285108a211c24b87690e3a1d0c7c48f990e4201c401893e5078a0cfc9d488c91d963e6c3a687d10c4a21d2141c047087e111414193e5075601c428d9393013e4df410a83f487570a0c03882850fc21d0c9f2877125a6358c19ac6a90d5e4ea444142838016154c39080470f1e125c2d1812b0062211c42286a10d5e0a143e687690e3a1d0c1418f131e6e0cd47938613293a17a402689170df2266c3ce836d1b2d0cd679b80710d421abc28d8be71d26186ca0c428380e2) (q (ReplayFast.packedGroup 6 0x2ae4f9825b14d1018624b84950b7e09d201cc5410b524e0a017c2d7057e4782005c02f001607bc26d80230036027c0ee83aa805f002c1d884e500c200e40178495092e20dca40848723fd00e60f784db0046006c04e800b076213ac030849500721f2c24392028073002c01c87cb015500e600d802303de136c04f81dd028a050c08d800b076213ac0308707092a097c4fa93ed240642f483f912b21ea01940538623048a055411888c5007206f48bf88a30542222c9ed43b180c207bc26d8707092e008c00d84950762027404f80f702860edc83d91fd2176488c4fa93ed224e43cc462917908320a8a1dbc497092a121c8fe43b1892a018424b800b005e47f441b8487244501860f784db0046006c04e800b09be13dc278849700c20aec24387cb24150aee243920680c3002c27884f709be125c0309263106e48ba030c061001613dc26f849723da097c905406183de05140a1800b09ee137c26d84970576097c86284972106029c01e87070916008c00d809f13ea4fb489a90f912fa01840aa8231118a22648c68861054622bc4eb42bb89ee137c24b87cb2465097e26d81ef00464fb400d89f50016125c24a8831104a186432883b08157125405584df09d648a2055c497092a48cc27b9222805f125c24a802f249213f4922402f89d61394928400b83de136c3878707092e008c00d809f00160004151802f083202ac7d09231167e0b1c8ec40ab81561f2c26d801b004607bc04f800b005e1c1c151870f08320aec26e8001092e125412f923b167e0b1c8ee42bb8e0e006c3878001004612547c39227167e0b1c8e840ab805e002c000801b00461c3c3838497092a02ac59f82bb24a60b2c8e842bb83de006c01184db013a125415d83b7028603dc00580010e0e1c3c24b80ab167e00bc04f82a30716077424584e123c24214866827f00d20b1c91f820901460ebc89e927521f617c4a4442bb8036002c00080230e0e1c3c24a849701562cfc017926705964762017c497092a00bc1f39208805f006c01181ef09b6027424b8495241200bc0a187c1216e166490c400b892e002c90484db092e002c8c5801b004607bc04f870f092e008c15f82d323b202f4918400b892a002c15d83e7a42a138490042bb8016125415d802f09b6006c01181ef013a125407b87c70b7a0cbc83b92010822485a15dc4db0016008c0f782bb01ee1f1c94f42bb892a00be90884dd2401002e15d800b0f8e129a005c1ef0036008c26d809d092a0edc0a180f70236027c38783e7233e421415f82d323c248fc15c8209066e002c517802e8577006c01181ef09b6027c04e870f092e125424784ad01560edc07b8143065e0f9c7e9919f057e0b4c8f0923f276e0ae415d8413001611aa256c48f0f82129e00d802303de136c04f870f092e125425384dd137212b415f8417276e4742253c70f0046070415f82d323ba02f491d448f83de136c011849507ce123c26080f7065e129a260c837095a13740e082d3247512b68be82d3244d129e26d870f092a0f9c247801b004607bc04f809d028616f425682bf05a6129c8e880bd244d12b68d085992141129e15f82d3094e0c441879086894f136c387801b004607bc04f8497092a2a7c263849f154a2a8c9ee9405276e20c48e3448f8036008c26d81ef013a12543e69253233e49cc07b85bd06220cbc84284118ab62a7a1f3c4e105ae45f21dbc3b7249e138493743b789ce137492941ef83de0f9c1db82d508210ede24a849703de1c1c38783e7076e2914a5e802300362cfc24784e305924762247c49505924742208c3b703de125c24a947323150f9e1db81ef092e12540f0c1e124010ede0f784f909da125424b83a5148a52f4011801b23fa0b2416a91cd229245e21d2d31509da140c27c924883df07bc3e583b7092e12541d2835f89be13ac82641ef83de0d7a1dbc497092a4d4a1d9d39d26010ec65908b2b0cb62c921d5c49515ee285c32f866515de2ba44b88a2e874b411c1bec4f720a50d7e24b849506be412c82884dd20a90d7e24b849506be13a427a924686bf125c24a924f09c6498219ac497092a1e0c34480970a7107be0f78497092a0cd219fc4fb1cd50cd619a904709ca412219ac4f109be413a0f7c4f903dd0abe366943513bd0a0e24b8495050316fc1574275812e14d20fcce73281507be24b849509fe13b492241e189c648220ddc783013906ce2c484f3123505f603793ec826f05f409b8125201505f685b8121206d05be7a793a282db1cac0fc405585ae01520b2c6870c3104d62e892f881a716c410340d181a2034c09a84fd226a09148624135a266091486140d389ca139c95340d181a2091486590c909d64302068d13b226213ac89c4055807e0b6c8f7403fa47a0b4c909403182ca0eca017c1dd219a029c953913d00c2042444b88c304ea09dc118848721f6083c91f400b80de4334017809f008a002c217823a805f421490a88af012200bca09829d233e0b4c91f93ed041243ec462913c805f10cc17c823b2296083c8cf82d3247d002e0379085219a48540238045233e43ec11d82d3118a10cc91f913d07ca3b52000c00b005e00047b68f4903660b847df4001807e002c0178fbb000227ec1c5949f0e8a1ccc01886a10d5e0ec49e38fcb0c2e3a9c82e85ed00aa3efc39185ff0ed21dac3b38f9f294e) (ReplayFast.packedGroup 6 0x1c0415c404d906e1a84357804d0a560124096941d022e05ec037817d013e0854416861682f7000408981c11e0613f42d4412d825a045a089c2d7022504b641b804d0a5604b40bd807100de0afc37d412d906e0134096852a8df73cac78f84e71e4504b644a8049025a1acc21f86a1088a1abc4fa93ed013e02740b082150df6160c071813f1b6e034452b836114a11bee35086af281d14e635486af2766193c393417b8092000435986a90d421abc0e08f030a72443c038811709fa05ec77f4539800208dc0e0452b906e00042958f0305c637b2295c2d70a55148600085390a423c1a29cc311061e3922292c2cb00020b5c774412d8002112421b832b254614e2026c837000204b4781804d0a4a14ae16a8e0c8a4b112421b800106563c0c2958113857e3caa026c837025a3e347df80011e06013435984370d42045c26e84f509e23e9c7068fd3042a14943dd86fb022604fc722857f04820c3c2aa94928df73f947df85931cf91496224843f0a4a1eec1ad4525889210fc8c883570ee2261a096c001025a1494379c4f3022d154e41c8e088a57002c02184450d5e0a1c0be806f0f1627d40b0943c809b20dc0268f8d0a4b000416b8ef4809b1a84359857d106e0004292882d0e8e14ac2a9812d0aa6000427982d71e1601342d4c8391dfd154e0058001089210dc1968847108a3c0c7df83110aa6342c54e84dd0f9a389438e452b80161a84359857d0002112421b832d108e21143a4871d0a563c0c7df83110aa62a72295c2870e9a1d442958f230aa62c12295c4f32972209c7e7452580023c1c16b8fe08a430c4c71444e1857e0b546f8449580023c4c77682c31be9001e0038f48891f051472044118016120417c837f123e377c11684351e8e00b45c38f92866b110421983b8863701845b68c31049e31da141c28f0635038e00580d901c5068e00580df25f504460058111005a03540cf416b801605ac0d1427d802e4dca131c207199609f462c406180c2094412e8c2a80c3304c1348c6c806300c46098263176d00c612882571751006e20981788017006c005825d006229ec2958061050616a408b40318016006c12e8031091e29dc295806109c22c5c36b865908220cd4378852112f217944de889f14b90cd601880610a560cd424a400b8de614ac19a8add0016195c379852b0d0e006c0188a6909c22b8c2d8852515f91be64a88932891f123c29545958dc2210c2e286bb0de225dc4e4895710b6216431784250b291bce030801a8b0f272435844958b4612542c3452b8a56006a141c67d050506ce39281b28ce3118c11a45e381ca0caa1c6c38d0bc60b4c16b82bf2391178e2f182c11d3918fe10a82090ca114e622485388c4b139c28090468c3707049b891c08c0f1b142e281712779181616a82bf05ae40aa2ffd14522ae0b2480a45e3a35e0b148f9417789ba05da2d4c6810015161e2d385ab160d16169eb884e8983271432b93d2893345dca2e449589321254260452188221afc3788979137a148452a947d04ba2a5a2acc0fd0176052a29cc001065902ae4de884a80c3018405544c18da61302295c52b11d2285a295c26f257512b623484ac8a4b1af436e825d0de251f45748979152e26f42f2889f157d1486571825d14e51046544825d15f90f9e277904884eb02ec4a5406184e209744f340558bc6251a01fc5bf0057025c0a7402980aa00fa00dc01b15ed008e3fa86871535006e0308acb07ce1c54383802b0046006c0148f1d00622a0c50184670a5610f45148ec9115e4a6c0c685e5083209d43d490ef090e104227dc0e5029912b607292ac8823006c015802900463b241f387150e0e08e407287a904ea43a2030c03116620e2c1f387150e0e00ac011801b0e3200a420884fb164a1fdc3f38061034a12b424b87a91d9209d48804061966213ec59286c507ce018432b8681165617149de44fb89f6123c51444fb84aa2a0a247c18f0d0e123a271c28f06da455a245c48b27624112256c02b003611a425644e18932125436985bd0983039c2bf44ad81ca49b40d2823a894f1e3c2c243e787ce28a42958a8289371b4c0738242891f125424d911487cf104457b80610cae058c34086890d0e2cac5898b250b8a0f9c018849716622c74362849f091e2b2c3f385f312a22704707448f882e0dfc415892887cf01843438b250d122c4c3408b2b08222bdc0b187070e322b5c2478acb02e6293459887f707ce127c58e84978da651a21f3c7e70d0e125c24a83e7249a0834413912f0c5a497a247c0610d122c4c24b84950832123c10584a7091612b441a9228895b01843438b250d122c4c3408b2b092e17c42639237105e48ca253cc0315ed123e20c8ad700c21a1c59286891626104457b87150e1e1c1c011849518064edc2478a4d131217945988b1d0f522ab424f87972455123e0b1821700c21a2458986811656104424b84950462123ca3d80610d0e2c943448b130d022cac24b85f1098e48dc8e1881907a648e2247c497092a4484891906109ba0514892448ba78213bc27d922288233c7450143e78e0e1c6424a838b07fe1f9c3fb922c876f459c8aa82c9203d01860058b131e3a01821d8c45727f101860308a0287571174955889e8543025c110427596621e5c556425f8db2169ca3e41ef92f224c4a1841bd8db632fa006c00d0de1)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x29944f1827114fd229e453825d04b627ba453caf304b227fa451c4171ed522763f287e30dfd099644a824f04ca278a44cc141065d225e4de8d86912b28ac12e8a48911f2b1c13889ea911b0de47e248838d7e383a440c47108da297a43ac45108a62a42436c6db10b9025643683c9012a44621e4c3d3079246ba436d1fb0792447a430c7b1020e515242bc5b916d51fb63fd9012876f0a1c142934a85870edc3f691bd058640ea42ad1a722992126143828522ce46a41659154907f20741f9483ba2ea47d4187907890070a1c142838d0f8a45d48e582bf23e91fee16691428fef40bc16191ae890b4b9c2428a488fdb0b5415f902c8fd71fac0fa81ff0402403a3f5c7eb208607cc80847eb83fa07c487647e9897e1852126c11b049a29941328a2a8ebf1d7c99047e1898e045a3edc40108162b3a126c24d049e09644ee424d947609344f747b783964e023cfca37049e2962078c64b0c9a1fe40d49432804f006401380f1122a03d215ec35b057a0d523cec35f208d1e6e01188851c0d1e661bf94468f170dfc20983bc8f13210436289008f0f157c34b85f48ecf0d8c99046c38d8615362a689468ecb028444f4039844e00e238ec025003e1c721c8c39110a51d8620c821a8ebf161c48443cba0d24ea429943c9879a0f248df4095a23e0f2c88b408f812a023c016474d901e072c7374749815e012c00546098e1610541bf870d0e0218223a3c733262e16023a2c07725d91d0e2c086f503811cbe2e286d70c611cae3c480b30a91002e005919a8e43002ca1f471d801640a238cc00b17651c560058c088e1f002c8f44707801633c2359c00b1a2d1abe00587ec8d53002c7f346a380163bba194c00b0651194e0058e0a8c57002c35142bd80160af230bc00b288518260058a3e8bdf002c4d74553801628d229cc00b25b11486005879e89af002c96d448f801650f2191c00b135905ee005862a8277002c9a1412580161c72016c00b005903de0a18bfc809b01c4a064031882a4c02003c031000e013444e40f380e21a1c26b87010ca5013608b8001088a10dc018804d10560eec40f855300de001c9c687750d521a8435780f70276084429c817b091e03ca07bc55300de03dc0188007009a4e343ba843f088a04940bd938f06450496026882b0002111421b8031077601bc3e48001089210dc19686a10a4209040924521828a4e8429040f781ee154a2bec5c50d8a4ef22a9c0070eea00c472740f7801610fc0188001088a01344158007050e1dd44238449108a1abc0378be70aa60d6c07b938f009205849f3827881ef10dc350806f009a2f9c94080310276000422283bb000e4e343ba80f70f9205ec6b28d5104d230ea07bc4370d4201345f39281000e1dd40008449065a1f3407b8125824a018467a4553801620ac40f933b0ed6387c1fa938f0f761d1a29cc60912c61a2c0ac86548a434a045a54393887a26d21b4c04909790c8e46083f5056902862c389ba809b045c0188007009a0da400080a106460da69c694ba864713ac000938d05b63be2050c2db1dfd013600380311139001e0268007106a00c419188290d421abc05087370c260c9c7a68f5d046637d47a085e909f23582193c001064e37e41698dec814300041b48287072602841938dec87270a1c7234369801621144238368864f000416a82df1de10c8e0008437088a00ca003c04d0062000421b8445000e00ce41483ba800f00c40268007106a01b441484370d421abc019873700921cc49ea86170406026c21e936a8067002c21b88450646000442384490d661a843e287cb0efe1de4196857d00662fec38e81252502009c97b4007806220d440e8006864720d41c588290276011421b86a10d5e2074003806d040605649b5809b034a10f439886128467000479e8eed072a3d72003c00b0d5e1aa43279019088a10fc1fa8001108e112442287bf0f961dfc3bc83c11c3e1c7411980270232000c05080071e8904ee000813b1de23c2c1cb8e8e806733b45488033064d04ee1c9839507323a6a092c0010a423bb471883151ea9044e3b28e1e81430b4c15f8f16809b00c40008f031ee60b4c7a84031906e013409d81131f4e0c8c706803100d6050c05082151fa6045c26f91091f1902860a180a080633d441918e0d00023c0c22484370d4239f409281451c8a0cac120830f006200047818209041e3b6c4628eae824b3d440928e7d1f4e0c8c70686a90d5e14e410482151db617bc7e94539864602847064125824a39f2089c13b106e00047818f51271a044a191c3231ea1149602f84ed114d0c8e00082d51e0500c60189189186104ee3838525009a0c8c9c68117027614e4700413b8a0613bc09d453989d6154a191c3230e3214e41918449087e050c38788c7022e20e4a56470f8f860d6a383c04d0e0e3c4c3878df50e2a1c6610493c513e91c5619186a10d5e1aa403780f70d6605f49778e97088a058438a85398142085429c81168e2b002c761806f01ee38c414384490d66050c3fd8e65005a091411881df01222e9a191c00b02fa01bc14384490d6610fc22286af0092442446587fb06451c3e16e852a8e0f0b1429545398a7252b2295c0011dd9013608b8837009a3d44026852a8dfb3f7c485452b9e9213f429546fb89fa045a2d4d2a1121514ae41c8f4c82f752bc3ed412d80de) (ReplayFast.packedGroup 6 0x18523bdc1a70c611d262468493113e1f9c99447298cb6045a390c6e9128d1c6e421849309221b8499a86a48e2f285c25e4711992a1e5c387c9c3126a1592384c2450b411c1e72b855e8d67025c10c46af812e0872354c36d051e0b9a346ca4f163e15e450245f98bf21a342fe402f805e2152351c9ff182d173e25786850d9e063c585885726fe17442e7804101ba023c3bd853c8ca71e0c2dc853c8c5732845c1825b1af1185e0c081a281a7034c08b460985820b4c8da45ff8ae64bd20ebc1d713e917be17f80b88b5300840cf81a501b645022a9c0511efd14e623482408a630de4a25452188724ac226bc9651361113609f8e5280330064226448f803227ca242c0190e91023e00c808e8823006430443b7803210420d1c0190345044600c811081c70064071400b8032002a193c0190e410b0e00c870e85170064383428980321aca143c0190d5d0a1600c86a884f7006435142658032194a126c0190c5508ce00c8616837700642f741258032154a087c0190a71010600c85208067006426b402d8032123a013c0190249008601680199416043c01980190376119c44a8485085e0a1c142838d051620741f9826915a5006600c8033085e043c52f8287050a12141c6871105120a2c2ff91af012e1f2c3df91ef06ae20d440e91f107e6008427884e523d601348f6402195660aa45684019821e297c1438285090a0e3400c8021004e20a40dd85ff22ae46bc8fc906d172a02742988a5923d6136c8f880690bd20104489931b273220748fd41bb806610bc1438285090a0e341458232804f00cc0878465004d00ce1438285090a0e34414810f076e00cc00c8021111e06ec1324033850e0a14242838d051600cc1428289050e12141c687c5065a1efc3e5810f14be1c5c388870904f61c6c40e88290f060934205880323de47e48ab91f7235e47ec394828f0eae1e143e889d91532315c43185b1132e4f22126c287050a12141c68783021e20d43e58a5f158e2b043cf823f087a2b1456186650b624842087c5a9049a043c1438285090a0e341448abb10522bcc132809715b21f143e5832d15260a3c2d581c084cb0a1c14281670bfe0c9c16192af0fb60e5424082650fd916a612683b7850e0a14242838d051600ca126c42f049a0a1c1428485071a1c2400c828b106a20744148e0707e60efc5728acf0b520edc16185e9290e07e22d4c42f050e0a14242838d0512080c3df809506ae0992126c24d123e11aa126c42f15760a2408782850bc62a4c1478287090a0e341458835103a0fcc57987db100617fc8b88a25012e15e4465410f850e0a14242838d051609344f7810f085e11a42338a9311862aec1479157046720fc3ed410f849a121400c828b0b52284c1438285090a0e3412689ef0b522a4c46187cb04522aec4148233051e4abc8ab91430fb60b343db84812026043c00145a9850e0a14242838d0f8a4d8a126c24d13dd121620c848484cb297c2d48ab0804f009c13245a986c22462242c3fd0b52246452f8abb051e2bfc5328837105a105c4248acf15f21f9c1bc8ae520ce2bac6f184848b5320dc2d48abb105a21d414382851cfe297410488810732208420b9143220a45a41e98ace91030a1c1429167237a0b1490f4875850e0a1410788748b530a1c14285a910eb20dc73f485790ae1ab478a45a9890a083c20b83fd114e0a241428881092e178c43a8489121626f452289170b5228fa52fc36d12312976143828521aa438416290e694b30a1c142915b23660b048f64a579062459a524c47d2519282e5058a4894ab16ec0a84a13831a3bf2505ca0b142629fa512caf90f2e2b7a509ca49142609545124a5188ce10f2526d10b0475282e5098a0a949329945098af2948b2cb412e8a848b5311c412e8489163216a45964a4188c232543cb9394947f29bc64a8a5091f31afc9eb889e8fef27044e388ed121e514a013c467031a009c45745ff850e0a142ff88f90fed28ee2e68679271651143264a378e6628d60288618889b1b4426b8ea087db4f949e543eb87da0fac2264a338a1e3fda517c38528c528ae34482209453136c3a787768d8f20241c383f48bef1b1c0b985f68d331b242a08698942f004c9764a0f8f2e384a0ebc0170026075a0f1c155079a078c0df4a03808e4b8a4ffcc27113e30824f9c22b091e10d24f5c9fb0b01279e0e1821a805300a40e049e38b7a522a351c4150d4527762f2941290af1b3c42b472f8cb21cba1afc4ed06bd0cfe279833e93af100c7dc4327864e391a3dbc4170f6d00ee022803a8e3b005c38e49918dd23f22194c43b06511cae00089908adf15bc39547398e723dd24dcc51727bd26ce0008ee8935f00046f649ad88423eb24d3c4751bb51a8e24086a2933f1b84991499d844e4e0a199d2f50665266e2318f6293331b7c6f34653882a194a4c3c47d1d6112ce34384b2827b1e8409e426784ce42924c1c41920e10ca6224832892fb0e1c3ee497b8ba218524b1c2f91605008e7038733004524ce1c281c326c1246648c891f923e11a4242491f85120a14195848501ca229a48ec0e91bf5246e0508ff08bc711a42f149199526245e528825d155124561bc906691f30a1c14285ff057e0b5481148e987fe0de47fd48cb95ca199456c47db8fb62aec2028ab891870dcc1b78a9291831ef41ac48a7914e)) (q (ReplayFast.packedGroup 6 0x1b6c340893f13620be447c87e7113e117433289bb1382045c4e488ed140218ac40781cb0902105c02e83f502fe27f61bb89fc940324fc234847906f2216c3fc817f13fa4a0411d869d0d36036c32789ff838a00824fec46902c606041d08021051a036c1954535899a14d24fcc47b020e1c424f9c1c50302086a4edce6313b527c633f8021011e51b24d8cb35127e276c4d849e58db227924f6cb89172227962d388f893632cd44d88469047e27945c9825d16c527964f2825d16b62d3c5a8876516c127965b98b9117161d945be49db831a226c45780db004207244ecc6810ec126c6138825b1972096c4568271195e200c640488d88fa1c4235bc0db01721a7c29c4403880622322b7c56f0d6d0a4e075802085230a4414988628d5f1744357496d882a05e20b6c16d0bf925ae71789ce92d30de47af491f825214f2489c913123e1c6c12c8cd8923f247c489493f88d2441a48fc2710e35245e95a889e92271c6c6d4825b1965218e431887491e70bdc44048c3908a4c2244ec161004122564398424911f20144b7886e884b109444e4869884a21a2439c42510e52206212896890eb10944b646ff884a1bfa437c42512d5218e212886e90b31b143f3885290ab14cc3b6c76d172d20fe25786830ca51d663d788590eb2166a173c3d305cd200e7de893f0d611fb641b87cc8e931e5c64a92c512951c861b683aa8e372e845c6825d16b91c463d885a726f11c3e154840506ce46ba376c29d258228da357c1891e29124e0d190008923025c975448d8d0a1aba212c425091a09a41288a66891b2a0457a824f084b1094525870f0cae124c248848d16462a041138b2f10821b143768b290cb619743718b11144e251c4dd8b330e36227c56a8ac9082e0dfc233818d115e086c1108ec50386036c04746ed884a1bb441f8a268ddb10942468b23165e1b145408a4b0e1e195c59986ed1376227c564885711022802376c227092612444218720891b10942468a808d1b071c076448d884a2cbc373868d144e10945258af5044e0964a41848d14011a362128802891b02ec420842514961234249849101ce039458d891f10a9109621289b0834f069c31c4429895e194a076c0dd01da0082212c42511862a1a212c7ed08521afc420870f0cae124c24886ed0e921c444dd8947044e218c138868d14e2262453a8665044e045c212809713c91a3638784290e921a32431c42916011c463a486bf10c608fc0c7844f109e1f7c6f1871115c22bb45a3865f15b51c46431818f0d7e08fc227884f0fbe378c3a4825d04e229c42bc8b470e2227f2346c9d90d19218e3a48b0104ba29c44c48a75113e296a3a4c6ed0dde1afc420848d092612443a480bb0abe24bc4a3822715151d2637786bf0e92520c4578b27159a2abc2348cbd091a124c3f3889f264e17ea388c65f14d510a63878429122e1c4443a865f0cb21bbc447825d04e229c43a488951612218c55080e51197025c453c5bf02a1225696f8a52911f2b9c57092df0e922a5243ac6590cc2287c50c86ef0e92284493688ca8b9f16e42e74711922e1964330888f01ce1c4412e8ae729062852388c71129062832431c9fd0cb227e2388ca790cb229d2214c7ed0db61afc4208493092210a411f92df2906378c22780bb0fbe213c4dd8947044e299c38880e710e910a63f6870f13e6199432b842910c6226c4538a6b115e02ec4c4818d0d7e1c4420c80db011e0882431c6db0d7e2104249849110c6227c4dd8947044e225243ac27113c9218e52d825b13d9215e0c6889b115e068c0e4808b043110a63328657022e025c214818d113622bc10c81c9034510a636d86bf1082124c2488425128e26ec44f8abd04ba296a212c48d0926109420f82270852296c533889f0fce26ec4e088f311da25442fd8163044208641fe841703520eac1ce8a61057e0f523f6c85710c51d263cb87ec8e1f26c44f8870f10ea215c3a4888e9197276c12d8a0c8fb311a49fe47498fb2125c35f86db1086124c2488749044e09744a389bb1196113c2348851152a1e5c57048cb8e921afc24884930db6210c1138947125e097424b823b017603944654749892e1afc3a4891304751d2624b8467140a296c3a48a748fb31b6c421816313fe27cc3a487d9044e28340c68a5a93ff063c43149f395ce097453a491794f20974576487595f61c3c12e8a868e1f26c441f8a2715ea1c3c43a8a008e1f2cbc4ff8b1b123e27cc387891729062c8a387c0bb01ca282c38749f3831a063c4f94a138352264242ac947155624bc42a47d98926124436287d9091a124c36285f494171e5c5554a058da21afc936823d01761c424ffc579131227ce5918749159127c65808b3304ba2a2a4f7cc9506c642524ecc25b151526c651e8a2d04ba292a4cbc6d90b391c3e24684910e1e3fc24b2c4690475247e35f86c9163524660e181c70345245e2468493115e08ec56484690fce2aac2f9932710c9244e05d80e50e2312342488a530e2229c2465c48d09222a5442a8ae09187097457d488f911e229e12d825d13e1223e447889593ca09c4533488f94022a04440c25915e91d26362874890eb09645404863942a0974506485784ae09bc53348558f2e1592424c033233920fe540880384aa2bd237cc55f0df217d23f6c48d09221b243edd43519291e7e08780210972) (q (ReplayFast.packedGroup 6 0x198464086bd0823169c00643b78b4e20042ca4281957a095c97e405580aa0a045518bee8753099422583b68537203c240822908ce1054208837f197625b45388ee7004e073413d8ec1053600841dd82ff07510c2e17f84330da2090c558810d00650a061378055152506f6229845116cd015659a841f00aa1c445e686db177e11cc5e5830b176e32544dd89c910ba1eac0de87f9138a254c4e1893512721e5c35e85a728fa067432b84c1085e10cc1ad80fd14ce50c426284df093a0a045e044c1929602ec120869d0d361b443258bc5098a28345338bc101fa2a72185c6db177e1af42d3819d0b52039423484ad0f4608ec3c782850d3629d42608ff080ab2cd402a825d0dba089c20f8711033a2fe45e78bf708fe32544dd89c928ba1eac4318c95138624d44e088ed137611843cb88430d7a51f455c8be50a8250c44a385dd17e2066c5ee837911f6195c35e8541129650c44a380bb061612742ee85c317e21b448ce861302c63f0255cc6bd0a82252ca188947017617745f8919d0157066455c8ab080ab097436e8227083e1af4388819d17f22fdc55e80e508d212b493687a3108608ec3c78bf10d36218c1428a750cae1bc44bc805501552afe1b78282883f107c59a4aab89024cf2534c46905f20394539466785f2178a20fc26f083e2aac12b8ca1033a1af45f688630de2195c333820103ea32c42e686d1033649b465b8c9318da1504a138c950f2e1f7c94589c2883f095c0ce841f0e2117d60b185f4883f32dc65c8bed108625e44de86bd192a31b423480e5255a1e3c428931d083e1174649819b1962169c02ac979126225dc35e854100aa29a2555c26f155516a6240822908d20be407282650bc60af411d800100a204340ad85a895572afc12b819d0d7a1c4455e8ac118da195c3358667195a32c42df85cd0da2066c5558c931587169ca0f4ac197da218c3784abf84de25e44de8257033a1c4455e8c6d192a32da55ec22908d20be407282650bc629cc9df823a9577066455cc1891567042c086802091871274a1842bd890208a423482f901ca12b44618a7305792ac624083591b220ac401945778aee0ea42f143b7882a0eda439ccb728fa31b21bdc87306f6172a07cc14d029e010c07c434788ea0aa41a34a49820e2922557c0fd13212ab633288f895571ccc93e8614955311f44219172954b4d6c11d4a9199c6325463d47a58f4a2ec253bc76b1abd29be2d78a908efb202c53b4699827629ba249c0170925075e10481d68cbb210434c43c98ff20f221dac77d1c2d0ea61da83a88c0f19743034a6b88a229aa226c06b08991046240841081e311e407845958cb216521dbc465076d2a7e237847308e2323a388c711153e09bc551c25d17852a862d385ab1b191c46388886390c6095c2d38cae953f169c38848638b4e2fba252c0e51689128e25284a310c52a5e6bd8c9519f128d6070832f110a28d2510c6bd0d763002388ca9704ba09bc0ce8b3517862ee436c846f17962f343588711139a274c07e89bd12a632545db80e524da2f140a6930d14411d9e229876693df115c4f745f59d5217d254bd2d1033a2cd454b8257190232bc65b86d9197211f43d8885d139a274c4de8953192a1bc4636866724da32c254ec5bf02992a6e33388f8953301140a3400d801a1ac254bcbef17ae2efc54ac9f917f1065e233819704752a4e12b8cae9523169c5c44a8b904220e4328464f904220e43274a5394a6296219ac047008a0cd47154a89914638e23bec8c727120f9432842c5858a07023b9c0490985132e265877d10161dca35ac8850d6a0cb2162d1df05892a1e9ae80fa858b46d41629212950b043c1104a838882058409d4a8185c20b9481a48118092011430a45d38ba62042517c1cd145d2046408897c805f00bc8af91b7058a485253ccf8b0661296652c933105be29e253fc69d0d3652c2115c049280d056e115815a8fd31fc43f44a7b8d7e1af46034a79858e409a53bc4cf00da01bc32888350ee529d634e8a3f2756192a539c3310e7e0caa538c2b1039e4e02537c021052602e235bc2fb0d6d29ae22e845b189929a62a086bd01f64adc2ae4853998a214a25dc50309ee412220ec7c9083a08ca199c4bb0e820cca3c6c7c50ef21e32533c6d90a82169c2ce4a658b562d5a530c41700b9297e442832e94bb1de43e083c08c7b18f41974a5ba1ca17c49004a59a082471416491ee94a71f2c73b4a4f839e07340104a4b8e9a4e343db4a4597162e4444f8b7c947b28f44b84a3f8d3a42623c6c78d004d28f6a128de2946f151c01949a1902a20841de43a980020ea21f3c9a1067e0f9c9224a2d827602e2513d38d23224ae2512c773004d287e2e987dc9433036c4ff401b8396006a4ffc1c913fd0a4e06d8292942f07243268071043128566ce8d97113e354a508c6bb0d7a331a0bfc67f02fd282e3f38cc6936326c45a54a058b9a1b3c25949b193622cd2500c54128de15724fec0710ca126c64d88469141609745c988ad171208fc5c589db17222df42d38a049363282c5aa84691362282c5b1823f16b622b45ac9403127e0be434089db16c22d4422b87e7113e26ec4e089c5139223b44a981bd0ff2283408b8a0102fe2d4c0e58481082e01744fe83f4941b16c49864a0b84b609c44568caf0b6611a411f8cb1196e276c6498cb9140b) (ReplayFast.packedGroup 6 0xd1c42b8206868f096c5c442f193624a245aa4061868e018412e825116d63122030c3471682094412e8b5d16d62ccc62688a3140a30fc5c68c4f00c2118411386b1139a27444e988dd11720bc25bfc0af00410d1e1a38b7f19652e561348c22868f2d045ae8b6b166628144518b8d00c22e541348c29068e30625caccb919420d1e35887b113a223741a34b8d8b7a03a452a8b2a970f31cc3328c6e96ff09a45b58c2296ef05440a6806b013d2dd617d814d27d205425b8c6c10d7630825b6c09100412dae5288b5c96cf4c3408b4b658e6a20f25aecb3513122d0a5abc7d717e52d0659c8c7d04ba349259ccb411671295604b8a54968310645a08b5704ba094412d8d3b18662dcc2f2898910ae2be46728d311a6a128c6944b57968232041388269169e30542ab85e51312215c6438c67190a2c946444af986fe119c0c688af1233246457c4b478f062c6a42bc68110ad2d06646825d1a712cfe12b8c8096732ce45eb825d17712ce612b826f19012cce52889b49663131c9304b2f871a426c73b4b2d8b56310a54bc97712f227244de86a5152e35ca593c5bf164d2cae07487a7267e2472594c5ab0de12c9e04b8e0292b71964208451990021a944ad8518964b196412f4b238dae104258cc8091ef127ae2de80e90f4e27ac48e4a9980962a62589cff5092e10f40c084311d062c4a542c67b15090e3e366884108b2032c58c8c951376271447d887b071d2c862de80e70299213623d93ac861b0de422c890b061a23ac7e640198da23a8455d884d00312c7e2df8f30963b0ca41ab4b1b8b7e4d9a3cfc6cf0f3d2c663cb80cb162f3bdc64a430d9082242448588fb137a0c3258ac5bd24852276048820f11392b9e57391570eea426c93b8e76928b227c3f3817312891d0e0e0944d0e851d9e0e18fb48cb711743f386c50ece171432d94488723117442089bd072114fe34384170439129e29f849d094d2c4e010810b10991d9e3f38ce68dfb1bf43b343199e0a0c62588c4bb162126fe21889be89772c4c25d8a74962713c427e84ff209913ae82b89f709d6413a588d1e320a92c2e02984be96130a3c63b4b07a0b607fc9394a0798ee0a3c64d4015802a281a582c093011a0082581c08b0b7e19fc29a4b01838e070c0164aff86f2217c9a88b3895fb01e410f4afba5521222178c47f10860bb43d8810711a20bc41a54af99e5a085a57bcadf1879138e20584e295c32b846704af5821636421c2c385030a5082579cbad02952bbe62c85a518a91606071858095db11f4a354aeba6da426c0a34ae980f64c0a565c41715952b9e8f9927922ad160e18388fa8b0316042c184b90a8e0082044c4db0111101e203898095cb4f3c1fd4ae3812e3772455d30b02e622aa570c24f18c92b7e1278c9a95bb15041e3431791aa0c5a56dc10f04312b661278ce0862f0a3c18b4ad785f2277256ac40b28752b4e0c5823c95a30be4956832b1f2e051a567c0d7005a27fc045821e930311cc4c04acd86f20ffc8334acb83961a0410f4ac98d0e520c0c7891904352b1e20583aa85431a1c1504ac5880a32a2560c681147d2ae6202943a956f022c0104ab186fe3cd2551c0970d124e6a524c79b0d0e106404b92949457025c5154191830606440104a238cf64b224d6cd050196312a2fbd0eb283617da4a4c6df1291246e3cb8498920b1ec455145a18c4e1682460c3c7137517be176836319850f3e3cb83cf1929172649a94308ab70bb41b183058dd20c12251ce5f19290f3e55b89c2878f1b7ca3a43058f622922178c3cf132105e61828904820b2ac40828c05181e1b245fa89b508d2039493687a30476302c0b18179090e0bc45f5853117c60d9c5ed92ad05de043427d814700de2302178cbf502f204144da8abd06ce2f6a0bcc105136a2fd45e4847101ca11a46078457180a1b240bc92ad157a1e3c4288409255505e65fa8bc908e2303c22b8bdb18221ba40bc8409091224243d8942282f330445fa8c0f17b630143648105136a2f24238845702f20ff42058be30dd2089c072846910821e943d8849910ba1e3c4e689d106622374175843b05fa234409289ac82f3303c60286c9020a26d45fa8bc908e249b460580e508ae12241d5890b17c626f420a8e630f4a3fc483984c30ab647aa082cc0f180a2f545fa8bc9136a30440bc836d02090bbe34f82390512042c2f741058f2e1b245fa845710a226ec4e486ab17d61ff424c87530dd2271c48789c3126a22c423882271082288c24483ff078e0f345f188fb13221e8417782f1181615040828593128e50c42e484a282f30db45e487970d92115c42889bb13921aac3fc84990f56271c4878471045212241fe891b17b612042058be308ce0dfc14d81791dce3c249af827b0779246e3cb86c912352ac61298b409547041c7454a9d917619724b6c163084d13464b684d0830f119c50d81871527068c1204a75a4a249bc27c905687874bac1e192bc92db1d143b4479da75e0e943ce47698ed221ce9c6835890c71ce419747d784de0a0454942438512090a388c3611d4919863f387d68bbb03f453345a9a82231322cacc13192a309a140c26f0501130617f8aaa884f11441b6828f1e86109c1cd4281850209b412b8b54883f39644bb428180aa095c0ce8cb31ae232e420f88630cc21af4378897713920a04439441f84ae)))) (q (q (ReplayFast.packedGroup 6 0x2ebe147874296e330ac2de8b15283d2cf62de8b2993ce50ac18d49e793ce324c1288c3895d32ba413cc27904a209746244ae995d2094412e8c4f188e315c61f4ae996e2329a54bc41722d612043b3802093cf09741348c168e5f0de41ff8fa88d771a1c0c786d119ee18543f893f08973064c25c816488531a1c04b8428863f197c18f457d88a2107a237c46f08e630da2b3c363083f0ffc4c0426d8cb215f20c1c65911f103d607a86c10d761af40c1841f0ace1e84528872f04da095c5ad472f978a096c59e4567830626d220fc7d7175e1e846004183804603d435c929b18bd03d607a8b3501ea060c20f87d700aa2edc5e189b50f422fa412f8bca883f03d459941db9a122a5c68140f581ea076c45780df01aa107c0c684670cae1064604939a883f107c0ed80f515f226240c18aa310ae045c66e8c3b1651107e07a81db15f226243d0818318f631ac6398c710db62a8c42b811718ea107c50641db83060e2c0ed806115d22ce45ca8567030603d41c581db00c20c6c04b89e7082616fc1508cc50d12380c637821f16b2131410381a9192a4b1c39742a1832a0a82574c659004633124f3c0f50b7e025c1c581db00c2187c34484191c060884574821e83b70c6c07a8183190610640118cc3198a336c1bf801b1d0609e45ac865903b62c9406c85bd0322279c5ae4cdb830603d40118cc519861064641831b03b6045c3328ca704f2226c5ac8b25161f16f45ae41db812e16fc58781da972b2e5465c4cc5984209a46584cc38832060c641831b01ea195c340868904f2329c2408b59164a16f465ecb5d103e1d9a653c1171906323c4e989531651323e97e826926253216377861a99071b6c5f68b9584d230a20edc0970b7e08840ed814e96b332dc1348c2695631f0c57a4279972a32ca0edc10b0321010e0218279043503d65a189890f42060c1c580f5167201842da81db0cb231cc66a897516b5076e0c18b4313120e2c07a8061115e00749cb818d08322ac40ed45b5995e09c45ac41db8c3e319c36d81da81eb2d0c4c488af003a4e5c94d869b0d3a06342338419153a3a34021935901ea0bfc2da86570436320c60145b596862a740c18c670db62624457801d272e063420c8c851226076e0ed821b0d12045c2da86f118762a5c5a6c271169932165a188af131200749cb8419031a2a74746804301ea0bfc9ac929b0d361a74233868113b2320e79483ed08720d522dac5b50b622d6263ec5491a35319e65c827116c525ae4b586a496d716ac08b4aa388322a8a592c20701a651f20c1c25d04ae060c5b587a1164a2f3c5f78bf700aa3ff412f4b2583061e845b5825d164a319c57c885718fa34046cb8da51aea128c6d04c7d83062c94633885715f222bc05d8b6b04ba1b7463e8c83190a2a5c32c8c570de2169c6b94c858e923662641ccf918ae340a63ecd7b18ae36aa633c8af01762dac12e825b17222e243a48b68964b1e845b5825d04b636cc6848b931b3e369c42b8b251b59060e12e8251071626d462784190046311c0c18b3900c21964633856718df2d0c2de89b5012e1e0c70188c71ced060e12e8251168626d40118c470832313c63385bd16ba060c44d8c4918ae30fc24087670386207c10d4b5d81b22d7408680e328820082633cb43136a097412886dd040e16a44dd89c51392254c3558a0d0ff2045c48fc689012e16fc3c18c51123e088262bc1b90a3130ee4bb8979139226f46058c95194633243528cce981732ac67186a519b5302604587151e592a760c6846704520dfc2408a9d0f152be62098af8980f340432c8d02980b366432c8d968037203c00d44c1809e50921ddd3e507764eda116c22d0981300e4578989272e00740ed4a819502484c16f905697e746f481d82d1243d15de24082f9045215da2a2c3290a892fa65e28659178d036617f810b0a8e036405c479d8b764c3a3b7ce87013d0eee3b78650874b47b481982e524150df61bf8aab00020eea1afd3af0f3a0e941af837c97b312bc2dd85329783183c73b4bb389d2499a5d8c53b0a7a4f94399901a97531a74a1c4a9d9dce09ea39ac735194d2a560378098951f0be42328a8e850301841408b4094f70a2411d4813953a2132140c281166a2ccc409825d152a2fba409c281033a1e8436b8bc50cb22f3459a8b3314f610445e1428184de095c59a8b33050232ba382c7050e02204a5aec14f029a022c07148d39136063445780d501be068c4ff808b042d21960488ab68c93121410f4567822e0c7e36d85ab00190bc63bc804080c32d0403082f112260c7c2b3825d10ca09a461185e5115e336c3248c7490cb0a045e3456796820184178831f04ba332218fc913196636645ae822708f610641288c4908ce06342f288af1b56340c05d884105da11843cb831f10ca1f7c2b38929051a0ddc469431f9376270c47d88d706ee36ec18f4b5d85022fca178c06116820bc45ae825d00aa10645d488a3151209a43878c189753215c4d88271115e2d845a6864981760f3a178cb5d05e219241288ba193f2313a324c25b00aa215c4fc8b9285e301545f68cb719720bc442b864918362e5e65885df844a1af42d385410d6200344e689bd0f12177c84f4b5d96ba09745cb464988321fd43cd81950f06025c2df848d18a219249b44b9796ba0154138826310ae2d625aec055195e) (q (ReplayFast.packedGroup 6 0x1e5c4e089c311da235c213414988a632ac0a4846d06f20db457d839a8b530a0c0e4802b038a068c465842381ea00ac0698283073a161434086bd08a6045c21180130116072451e84bd0432087c0b183fd082e0a742d48cd5194a1e5c2f945a98d7a127c332917d0bfa0522211c39d0b620a0c340802b01ea108c06f80d50c2e27fc10c81452136507a211c02b073a1af422994830b5233543cb840b06da0a3ca1d8423148116a6015839d0d7a034c07a8665167a520c2d445858d021af464e8c950f2e270c4e2893512a6161404b86b30b5e087a359c45307fa105c64885f386da11b4a1d45af88a6072c648846d06da2ae22c2c11708423264215c18f0b9a1aec8ce44218b621af424f8a0d0d2a157220fc6bd0b62127c332841f12f21bc434a86930df1107e498894f0f0d0e76069802b01ea0a0c12e85b5073a0e860c7867b12e2467402780d5147a27fc359439d999a325c66385af138223b43f3845306da0a3c205839d08420eaa13ac18f04ea467218ec46d28590a0e13883a1063a00ac0c780d301ea09748ce85b516a22d8494780bb0f2e270c46b929905050c761d080d31732244c66e80f504ba319c2da8b5116b6210c2e2865916c24a3c3f3879711f226ec4e089510a9a17cc215855525320c721d0c02b01a603d412e83a1031e467405d86a30b0a1d242298c971992333c651836d083d1616605858513a91a8e20b8ac88743034c01580f50741173e3d5886c8743097466e85a90742045c04b85bf0f062c6c58f88a701be130c3809199029d16a64bc89bd0b5216be64a88831416325a2d4c97f0b0b243c2298ce3193a11cc258c36d28f10e8650885ab261a33443784149851e3272069c0d302920c64636825b16d10c6612e8b4c84f312c40928a9684e716ac556414981a60524139825b17221afc07a8b7d08b21b640158ff5053a0a3c13c80bb01ba0c645c5818f0b9e045c2d581c10aea25c40b289130fbe197c2c2431984b62df41478b9108b21f9c44f89bb1382270c4e488ed11ae1c445b98b930d561fe454b862b060b10047e6427996fa0a3c5c884590da6520c1238241148a2e2c0b18431085e27043f388ed07420de4315822304da244a139c1490db2034c5aa85af196e052407a8c9300563fd40699299053a0a3c0e085b9022e2ab465894830aea25c41398cb282db10bc79f414984ba09c4069802b01ea2d445b084531fea4a6414e828f0816052405d816d16b6173c08b8a65038215d44b8891304e7197c343915e82db114c44f83ab1386108c7484149a906091c5ad81630fce1fdc44f40d3805615e406986d9087a10cc24b81811fea039c07a816d19d6341c680889f137627144e4895304f205245598ce50d6234220b6c16d005615e40699075092e058c07a82730b7a0c642d486a30dde1d0c24e85fd1a660bb41b083051b4d17f63f3889f264e17f23a1c0e71fea125c0c085bd0da615fc2a3802101160542351c02b01ce03d45d745a996820bb41b083051ab90c66139816d01a634e41768361060a36ca139c02b087a10cc24b81811fea039c55985a882db00ac2bc80d320ea1b6421e8433089e125c0c081631fea039c08d822f03ba03d46498c6d04e632c465b88bf0fce227c96589c1138627144a888d712a609e40a48ab319020bb4952828f0e861c4418c86ef0b5605b22d4d14f0b2b0084045814681a7034c01542798b4616ec5b340d384ba10f4219844f092e06047fa80e70af203d42de814901fa2acc54f928701a631a463c8ac718e5034e54f86d901a609e42ca89c7121e12242f7840b168116562f78c87113e2d0213ccc9f158e335a0a4d14f156e0522069cce30bde3232015c02b04a2034c1038c3b0635034e07a80d3168616f4214827881a72d0c2de802b04a203d44f3831b0d8233140b98b59113e1f9c4e0895116522c54600828f0dde16ac8d185fd022e20a424e80970a7900ae5a180d3189e034c60d847f1086165462286bd0dba089c51c8c2b005603f42d385411d161ebc62685a904be1d243cb89bb1386032405f88b11272251c49a899114ce055ca1884df214516562de80d30b2a1bbc59680970ca71e0c3449337082e2ec22cac0d301ea2dc461c40d384d2034a1c2c1c30709034e12e80d2871f197c12f40d381a6307c5ca84731826114c07a8c1708160e3c1b68488871f242c4de859481a72d0c12e8c83172a11cc12e85bd01ea034c13cc1170b562ca2069c5bd012e10a4344878314aa1a8c32989bb175a27244a687cc80572d0c0158b31040e034c13c8251174230ca13cc0d3063603d44f3802b040e2cc460d8cb91902089423e82ed071e2d62069cb31005600fc18d80f513ce116462f8251189e045c06982070d7a2fb462685a90f2e2c9424c87491386197c3d580bb126a09e41ac81472862292c9c68aeb0226137c27b8c0898bf081c60d8c3b81961d245ac4b31966200ac12e8269040e2e5460a80a10b2930de3d58af4966309745ca8473190600ac01f80d304d2307461b8207063615042ca8b591376270c3cb8b25139224d42b194310cbe21b405d84df09ee09e43d5814714960d64089938d06da482a4cbc5ab1661255e20b81c7043918c636e893912ae18c44cb4c378d821af460f4c09851e46324b6c40b12d92cf636c94288c630914318402b81ea16f459e85ab0056045a600c68916d5) (ReplayFast.packedGroup 6 0x2ec07080fb097e24bc38089c90b9e0f02382c02b18321a1c3a48c1d0b56306c17c87050de2197c611878781e2388c0a787818f864b5a078c5cd02160434513810f1d3203c2382c68708e600ac4bb8979139226f44368e0f0f561f7c96b8165146a061455945dd8a8211cc7f889bb138627144e48939126a254c436855d0de21eac26f85dd25ad0586343802b0e920be435a87810f1e4ab47c7832d1e96038415181650e02083c0c2835f15664e341e187c306b103de0158749183a16ac36c8c5b0bce081c3ac8aad18421a1c60d838b05f21c14218842f04be022c0488e230216289c07b8ab3021e1acc2e88161038a308a382c68700561d2417c86b50f021e3c9568f8f065a3d2c0708165107a0a8c0c28acf0e091e062a08ff11376270c4e28939126a254c2ae894b0de2137c05d8a6701fa2b422f3c02b0e92081c4f3802b0e92316c3a182f90db2119420c83a90f361ad43c085e704ba310a2f3c22710861e1c3c78c53017609746238541083f16c4332930d093e107c4bc8ebb0bce1c1a3c3c25d188e07be2d8930d093e07ba3c0cc1b1832307461084050cca127c5748681244d1d66626825d184d1d263d3891d0be603a46294743989e09746144711990e323444f87e704da270464488ed159623a463f46f981ae0be42c1889b005a27fc045927f25091ace32f899684e71b641394661900225aa329c05516ad160636785808c93116c4a24631890251c2298c6c50a610d1e3bf8346863b114418e43a18af20e822fec5bd165512ee32b84ba8be727ac58a45af8d8a19822c2c5e515f1160e0708a8e8ac3288408245599682349a248c30300550a061c5828080c30e2c030442783ba1f5a1a3c7bf0f190a0e372875884eb050c711408f811e4a44010425f8442087c0c9818515663b620edc6490441052604b867f0b7e00fc0a880af01be27fc10c86171606133426187810a75034e1a38cae8057052412f8c6d0dba03d467580d319fe00ac12d8b691a0e076c1d08d01113e26ec4e189c5127224d44a98a0d022e025c2df87831c062c7c262849d0b4e15042ac859c83b7097c0a48c6d04b62da407a8ceb0056340c0ed8427180e063c3518a2b19f20ff41bc90671a11076e12f81491a06341c636825b16d21b740698cff0d7a03d4675802b022e16c432f8aad0de2340435181da84bf097c141814901a600ac2108275092215340c78971233a127405d8a6f141d124606981490506097c2108797192a270c49a89bb10821af407a8491044e1b7412d8b7d14de28044f644919bae2d5213ac2830292097c2108c95138624d43cb802b01ea124413a854d9716096c65844919ae2244c64a89c112a226ec42086bd0cb21714a3e85b316aa2df411387e70a99108665b825b17210c6604b82e98f062c7a12fc2830d7a0524069802b06320e8412f8da5192a1e5c4e1893505d2025c3c18b1f093a169ca1842e9850600ac06983190742052412f8da5192a270c49a89c1119a26ec65886dd0f2e118442080f5022e16c4a3e85b1044e355435e828f149650c44a58d7509f213dc23b83790802160c174425f85061af42488c950f2e270c4e2893512a6108408b80970f062c7c24e825f0dde50c2248c283029203d46ad8491012e16fc3c18b1f0dea2b0a248c149196e1b7401580d306320e8434082830d7a03d408b85b1261a127c3328979126250c46ad828f092245f4869915f062641aa248c6f524fa4b049b6907d24ae0c4c52d431980560a0c0a480f5063232543cb89c3126a12442c280970b7e1e0c58f849d0dea109c37781c10ac202eca41828f1aa916166b88c95138223b408b85b10b0a51f432b865f1b42063c351919d1aee02ec5078305093a2c322c2c5b11926355c36e865f28f912461418319192a27144a989c3126a1e5c0a480f50842045c04b85bf0f062c7c37a849104be1bbca0f4491812e16fc6ab86590ca50c66015814901ea32dc6ad8dab063236943518d7b06f210048338db28633052465b82830cb20c6408b8427812e16fc32943198dba16c498689770b62171432c8541098e18c2141c14901a632bc1a380f50292034c0158283063235cc211c7b70e9a2b2c0378a890566124218cc3a11aa636746cb8a150fce2704476830588b20a3c18242838292034c6ce802b195e1b7407a8d531b320a0c6b986a3082e365c602826d11f2058c5158aa0850705240698d9901ea354c65783790802419c6cf414984ba05241418318873b063c4b88423233a12d406a89fe8507052407a8c6908a2034c6388c790506161404b85bf0f06380c58f84c5093a1bd42d381c108160e742138909121624e44988a670ab3156407d458581a631c435e80f518d200ac08b85b1085631cc5c387e7113e2ab424f89c10d264cb2141c14918ea03d414180970b7e1e0c7018b1f0dea194c3078c84884f12242398c7a873b0b5c16a905685071b5c0a48c79005603d463480d318e21af408b85b10cbe2ab43788c7312ee25e435189c9137a31ac3528a9082930974141839d029216141388b61251e1e5c4e089c3138e23b446b890f0d02114c94c831d0816109c5a9816314c116a69f28e7e8b0b03d41388b50829309740a44423831e19ec2e6823f233a086c10c843101aa022c44e414985061a04015839d01a603d42c28423012e16a410c821f02c60ff420b8149192a))) (q (ReplayFast.packedGroup 6 0x16f4073883f095e1a0c9878bd900e228dca04425f8d76520a128c0bb0e0d062624b818116b905be0b7818901f7015412b826f01f62944649418984a205bc30380550b7a187c12b826f01f6125c21e8437031232c2128c16f03df095c1378cb682df05bc02a800f16662eec12e8bdc82df015407d843d086e125c0b185bd0c3e003c0b7826d03de06260c4823581ce16f4590806b02a107be5e2825d17e1062636980e7045200cc0c485470b0215fc3ce86eb088505be5fb816984ba2f2a07acbb704ba2f3a02ac169001e109c02a825d17de1af45fc8653136a2fdc0b780f5179e2f7422c838f0f2e0d7424c85bf0f061eac3e6944d158505be007865300aa109c55e926d17ca315c5f84169801e109c02a825d17f2003c02a825d084e2fbc4fc8bd680ab003c213816900aa26d45e28be902de003c2138055178e2f0c0f78bbb01ea15dc5de83b7179907be0078427178627945e5416f801e109c2b08bc300aa2f1c5f48bcd001e2c8c5dc4169801e109c4da8bbf17862f3493687a10d7a11cc5db8bbb08b22f2c3cb836d15a903ee007819c81e31ac40b789d48173086c10f808b021d0186356869f0fd24e7a007c00f04a203c2007c02b00c203c436c8749078232dc65785410b4e003c04b82e90f062d1c2df849d098a0abc3c787cd0f56166c49d8931274a03ea007c02b00c21d241e08caf0b4e150465c8843196e1b6407886c1044a32b40078cb1155a07bc20f8df31925003e01580610e920f043cd8c930bb632b465785a70a8232dc65c8a630db20cdc07886c10922046c15086f10cbe32cc5258ca108f202e44e6893b0506217442d87ab0f5a1fe43fe82350802003c3ef842504be239424e8375055e47bc3c787ec801f328423185411972210c53186c1045e089484f94271376270c1188169128e24d44a585cb001e1e4c43742358b4e1504015874905f203c411a87df04be127444286b5055e10bc3c7889925ad097e2e6868702ca184c0c981850d362acc4398a22846b1a1c07884630d8200ac84f89c1138a23b443d82350f920c7a11ac0bb01c2035c0a2825f04690c7e17c8331065e10bc14692d715ea3f34086814307fa2a1205cc68701e2118c01582f90d8222a449889bd213e277c3ef878f146a02e424e8885269203ea05cc68702ca519c0b18185046a2acc05d80b90b290a8601580610e920f043cd8c930d0e176c6568caf0b4e03c465b84630a8232e44218a630db20cdc360822f044a12444bb8979139224e44a389bd0506427c4ef87df0fa61f943c78791146a21bc37f800f14960a8426886b31965003e4e48cb910863284647837908f2238c47d800f10d50a86240838515661e02030c02b063e119403093bb08820bf44c185fd012e1e0c5a394a31b69018603086d708322ce4078841105421e6a237c097168e123426c8c50882309a46578cb7172e32e218fc02b13d603c4360802b07821b6465b8c81195e32e435884110f6222342d385410bbe27344e8865701fa32c449889bd10f200fc4ef909f0b3632b418f878f0fbe131426f80fb0176051c197888528090c7e6568c8119720c7c65943c184d203c2199c6110a7d097e0b189ff0431081e086810b012e1a140878385156612d468786190a7a072c6ca8817147d03c612f86dd040e00ac0788469087a4b7c072832302a216fc0a380fd0b461e8c35c8ad70bca045c19983c10cca2ab45a0800d1ab90f066d38d33111a365a199cdb31a7222346ce425f805603c419180e502a216fc08b8207005603c496f85e5196e324c1398cb0840f00ac078832301ca05442d1814701fa0974234843d25be08ec2df816315ae1794103811682df243c0b74207840e325c64f888d1681081e10386d90e222ab4663888d19ad081e6468ccd111a338a0cad3e51ced05be228836714d905863d38b8d01d216f43a49307029a05442a393f481ef1e6c19940f1805603c407b8097007e16fc5a3815100ee035c08c412b8916121c0b740f781e200ac07b812b04ba313c61989f9188904ae62d86d9182a306c6138c29183e3074358841106ce11bc22b89d50cbe243c03084890816279a07bc7a7123a17cc5c680e90b7a2784983812b032a1a1c9cf40f1805603c404b82e9007e16fc5a3849d01fa054405d80e9098a098c5438a6681e3045c07b86d900561d0c3a48c5b0bce081c3ac8a6b07160be419b84910b622ab40b08a39188e1a1c2a080f107fa105c61f837920ce1284624878f04be10bc2ae849d110a0cbc05d80e10abe12fc497870113923b7c1e0455d85f21e1a12fc5cd0d0e1d2417c86b5255a3d2c07080d70c2627fc34d864e81e316c45568c470d0e28e4015874905f20cdc24885cf149630fc1bc840109421e3c2ae842f04be388c078813f14bd1576015874905f21ad42ae45cf89a2312432f84c70d661f2c933923105c248222aec5b1155a311c3438a39071600ac17c833709220de42009067189212843c792ad1e9603840b28185159d12862a085b108fe089c4218851093226ec4e187af0f5a27244a388fb126a216c3ea855d1296128405488f282c3097407bc6d90bce1d6460d8c1d081616ac5568c210d0e03dc20b8a4b09a2308c32f8f0c81ef00ac3a48c1d0b561b643a18c5b0bce081c3ac8aad1842306c205847307160be460c837901ee058421785dd0f1e1c1424e8885065e) (q (ReplayFast.packedGroup 6 0x4047fc927a84d300340b78d0501ea2e3c6eb8d9b051e0dbc65a8db108fe1b8422e884f113e1a3c6d1868708863cec6c981011332250443c88bb13a2457c7b8824882df003407a803912c636c46cd86c904d235e413687e702dd09b622e816884d3003401c80f505f211a424082690fce109c6d14269801a00e407a89631b3615045c78cb502021b246d8845d08fe1b8c1138841109e26ec45889c9128e2644314885a8073003401c8b7b1916003412c8d3682d3397c4274103801a2e3c5ce83cf16dd00e60068169007209a41388467031a262411f80f5083209b412c8ca921ba2b1408a810284db00343158cb51b36368c0dc86e304d909c60068169007209a407a8419031a187c5c28271115e2624601801d0086085a138c00d16be06e43718467115a2e7411f8b9f04db171423c4039801a05a41348467031a111c3c587df01ea09b44c4803904b209be665880319c100e6006816904d2111c233818d0f161f7c07a826d25361ae44c48cb51b6200e46cd426d801a2e3c5d28b9f08ae1b14050884e84d3003412e8d5881a700340694265801a2ffa12ec00d22de2e0212bc89f173d05a6006825d0d0e063c12b8c8b02d22d7c1b580f525be31dc4ba8ccb19c215f46548417070a0994a41425d801a095c07a816916be00346698c8b06d6344c5634257801a095c0b4825916f5095e12b816904ba03d2132c221043601b4076425d84b20034343818f08ba2e9496f948316de02ec2b383cf170a2e7420b825c84af05a412c800d01ea2e7c5bd8765174907be113845d10820de42168df683071fe4a41823f031e0e1407681c7043201bc4df4055801a01520b4c00d01ea32d45c78d37044e1b8c07f847b1b6205a4682836505da060c6bc841704ae520c6d185c50fce28c46cd86d3048e09040b18431085e07bc36287e7129e0e443c484a70bf5095e00680f504ae32d212ec3850d1a086a12bc00d017634dc5c78db102d234141b282ed08ba0c5c1a441ef9166236c1a2824882d300346d88d3708d208fc4568da302d2366a0cec00d0d8a171432b86890542364c2a8865a830711ec113845d108206e41bc88011bee515445988b7116a234446e88f70682269a0b7d2df1b4505a6362803881eb00340078ba301a7096466f4055851e33ea015c2ed130d003e6d7800d801a09a412e826f001e2e9c0158055001e0034137825d14a22eec006825d04de00ac00780d300aa22b452880e7178e03d40b48bc50916045c2d585bd175d05a60158055115a0034137800f01ea060c0b4843d086610bc073816f08e6227c13989bb1382045c4e488cd0b7621b43d5835702a20a9c040840b0d51060e0158055115a05bc36d800f001a09bc12e80f5177217bc07e8b2082d3003c006826f02d105be007800d04de09745e640d382de00ae59a800f801e2d2c069800d04e2003c01589b10e361b5c14f825d25be22b45ad85b516c6060c5a8818d04ca10645a986a50a32274c0d48953043628348534183801a00ac138800f13621c6c45692df04ba2d845ad86590919034e0068271001e00ac4d8871b0dae09745a5841116c64b7c4568b9916b6256c2da400d81a60034117819c81a70034007822f1685003600680d30339003600680d303de2cd402a80e714a20364456849702c6060c12b8c9318da08d44248cb1113e1f9c4e0825b91da0e8a0c1c0d3166a015424b8163087a113c2178431115a003406c8a5101ce060c0f78bdd177e03d42de82351642212407e8bf1113e1f9c4dd89c1116227244768baf051e0c1437783df17ca0ff493d40fb88022452006c0d305022cd400680fb17b900360698b3500aa1244006825b084209b45b5425b81a6060c3b281ee801b034c2488b3500aa0a042de825b084209b4006811689232cfc5eb400d81a6060c59a8055115a039c5f681ef001a19ac5d78bce801b1afc006442197e2095c658425b81a6060c5f681ef113e2a6c4dd858717ad060e65c825717f1034e00781ef01a6099c5a440d3801e00ac4d889130dae1afc96f88ad0922153406986590306096c2d98420830700ac96f800f0a9a22b44d8891317262d541138c57170629bc0c14491801e00ac456849109b2096c65788030821136612d8cb8892300ac45692df001e26c448986d70d7e2e4c5c58b8912b62dca0c1c00f005626c448992df1716171432c88ad171211a436b86bf1082060c3788b7d12ee25e40c688af128e26f43c580bb0fbe3aec2a7884a8843060c378849112ee272497e41ef83de046c21041ef9722003c0f744af8082009c3bf87cc89431f544a3449185f211a41148c93031a104c4c980011555109e0c78427070a1a1c1498e8712ad122e07385bb0915060e36b8182891b27942da41ef83de2fda245c79d0a8e3c6433b84af0d5e2c1429a803288f3089c4094459898e456a221c7830b7220fc25786830d5e14cc03880ed261e28dc7b344278da233ca212c06d03a5040e0818dea883f4db493e823c8823104412e825b16e510465a7827119010e8e22c828f081a0e8a1efc7e7074623bc4768937138217e442c849d0f1e278a1e0d15f0dea4802157c459055d0e3e22c828f071d0ede218941486870d0c1ef438f86f21004455437586c20aa48a1435d853a0054575431f85be4122174d2dd25da01dc0a342af8fce1e5c42942a190821f9c449426d8f06) (ReplayFast.packedGroup 6 0x5fc2df8207007d05fe0068c6118aa134457784c7245e47b43e187cb06da48cc61882e325ae050c81f4179828a3e920b7c76716b9031636488410dc6089c2a086b1139a27444e9890110f222e4062416d89a20db41478458826301dc72d412781760ba2076c08b029d0316370884d0f62041c2d0405d805a054201cc00d020200e45b78b81003a244c3408131173a1b4c7fa80dd174a1b9406289bb1382270c4e488ed11ae1ac465f8b7b0ff2049c20b8acb0e9a292c02e8a71152e27cc28b878f01da4bfa098c00d02022e940068101003a244c01c8b6f17461e5c5c084730dca32544dd89c11386272447688d710ba1ac43d58b7b00ba049c11f816d2905049e0068ba317022e7c3f38b8507fe04c202ec681082e25b402e4101803a244c042810101bb1a040c78de30b9a08fca418f1902fe10c406e81270412518c3cf881b00e239ba080c00d02f236c4006801d122605e401c80851b5e368c7fa86d3196a003408082270dca35643f38d0508c22bc4340889f137627044e188b1139224e447688d713221aaca2e81a90ff21d4c3d683211cde13140b78a4b1b2635e42d681b7079a06d43fe859d1f9a150c148416f801a1d4c6ac87e70d8a21045788d050b720a9407781c10266162c2508abf060a1e544474085801a05e401c8d051b3636bc077808502dd05e60068039003a244c92d825904ba337c63b837102f2102c1d58cd3031e378c78c87df1496069c65441bd801a33d4690889f1a3906060c78de3290619ec4b884c102ff3fd410c824701ba27fa0bcc00d04d2337a09bc00d1a0a3c446d74131801a2e045c781bd16de2d7c5d180c5173e2e145e88227108227044e383ab06f223b40bc41278da2063c2e694830cf6204451e89f30436072407640ff801a33d469083ab1a3903d658884bb01ea29d427a925281eb14048dc40ef801a34141478d5881a300345034085801a34141b78b8e808711a409d8293065500e600e89130072010c17c893f115a11a411f8681010a1fe440580ef050a4ab419680db1042003400e891313fe27cc4f8821f0b8226945fe87391eae03441b990b1024e47ba068c00d196a03446c940ef801a2e045d18ba516be2e7c48b86aa810b0074489803900860be449f88ad08d208fc340808501ea058c0c08205041e03bc7378a3f27ca0904149817f01fe12f42e08359026e045c25d87b914f103d649f8469250208ec50c8a3e810b00744898039127e010c234823f0d0227cc04280db0a7208ec51f8163040603bc95687c9026103be0068b81171e2e141ff826e810b1a044ff802113e239bc10f84cf1349010e49f868108d2203c0e58a97147e036c1204039803a244c021880f127e22b4234823f0d02045435b8821001a007448989ff022a086c10f816316f23d5c137803901dd010e08a801d122624fc35b89ff1cde1a0451f832108d24a04021817f00fa01c410f83fd149608fc45684bd02c617041378085106203d401cc25900710216042825684df00345c08ba3170a14c45cf4265801a35646d78d7908ba0de44294257801a364c12c8cc081ff072403b8e6e81eb003469b8d591b5e32d46bc8da3055203fc3f390ae81df003469b8cb51af203fc6f54085810a2c42062c00d1702095c5d140438316060434c4039801a09bc645401d81de03144578989272e007420c8039153a063430f8c0300863a32077c00d01ea031401c8a9d050203bc22b825906e632a4562827281df003406282810072063407780f5153a32d41328d9b0c5636c411386e30b8a06e4080865d11762642140c00d018a0634077803901ea106454e8b8f16be2e745c284570d9206e45d281690fbe24a41bb84051f5109c61af811684db20244be418389020ac49e78e82818b00340628d59018a097207dc00d19f603ec691416f966e287475640c5801a05bc06280f508ba00e40c1826d12c609c46548c7707fe0dc4139c98119c109c60628259030509b6138800d08ba09646708ca919961b240b492df1fb1060e006816f018a2e141bc83ff16be419c5d2416f801a105c01c80c501ea117430f925b02de258c0c1825919c24a6458486e108160eac2448cd312121a1c2218f3b139245c465f86210ff245b48b592ec8307003401c816f12c6031492d80f508ba2d7c5d28b6f0dc6102c1b683ab09122e7c48486871392060c65f416f8072031407a826d02de09c612c826882df003492d827104b2332c66986c908161f9c0b7427185f211a4240842684db003422e8841173a2d7c5d286c9044e1b8c1368b6f0f2e325424c89bb138622c44e48935197e15044a383c70b8618a45cf89910da2063c343859311861852136c00d16be1b8c11386c91082150496f908b173d09a60068c771bae332a0d3c45d09120ec4348830c82df0dcc1d840c5801a03d45c7816f1a0a09a46bc80c51b3632d437181b904da1f7c3f38da30d0e110c67b8d930b8636c44008101098e069c6fb426d801a09a46bc8b8f02de341465a81011bee22cc4758304818b1e5c0628abf11b2241c59b4269801a05bc6828b8f01ea32d46eb8d9b051e09a43ef87e71b46063c2218f3b097205946c984b7010a040426385ad04da0704847948284db405c5fe909c84d3003401c80f5171e05bc6828dd71b361b4c65a8db108fe1b8420b848104d226ec45889c910b61fe48b5876701da))))) (q (q (q (ReplayFast.packedGroup 6 0x168413384fd0b42040434f801d091a226c0c686d313b20724149813689ff06340e589d889fb094c2d044e78ed2269226ec4dd09fa13fc27390508dc320b49dc46dda5d24baa36dc0490edd1b662008c9507bd1b5e1c28b0e8d8326cc29582c9135d1afe14e936d008e05420bfc17f1e011af650f838903a51aee35d86bd22c60b848d246bd85b60b4c90d46bba3ea490416b91748d6712044aa46af89022b92356c11b0202099a354c55908160a1234fc11b115e04022c4c5550b124fdc2c04699a1b64cca348c391001e1364201854688fb2a7c142847d04dd1a3e421884104ad1a3620583d689cf13f4273905889fb137427f84fd09ca414a27fc50109fe2eca312c28509d709542d944dd89d627dc28184ed24c50fae28d92dc87cf231c1f58654867f13741f3833f0c491a1640e83f68d0711ec373810704921ec470d44dd87ce1a0c27a84dd20a51a0e82684e9249119ee083929310990fae1f5944e8cef022c0488145028628b44324675849e0c5a31ec2890fb107860f09477206d07860f084f909da47f2277cfed09de4824281920a89df13b42779214888b4bd431e43b99c3e2bf49db40db81b605ae4ff89d882cf059c1dc801302d50ee60b38f7f0e3e1bda000c44500020ee2339c229051202d41d34173891a1b84343817309b119be04b8b470f062f02157c6c5055d19b61bf88af031a179423389188cd73254208466588ce126a32fc281001e093c2d3429781c20a5a2eac2850552151a196c5d528c62a0c218832c82f305142ea80910116518c541843102f20cc205cc67b0171196e2188e428cb32a7c32bc45728750e0e1c1841912e509ce139849f0981194e202854e8573022c15c434786520d1a2efc52900924f520fdc1fb0bbd17be37285ee801b00345774649801a2b12082c00d020918ae00689ac8a4b00342924627801a52d2308c00d19dd17ee0068f568bf3003492d45f7801a43622f9c00d1fc5102600684088bcf00345e845df801a26aa2eec00d1b09173e0068bc88b97003455345c1801a2f522dbc00d16f516d60068ce88b67003464545b1801a2f6a2d6c00d1a9516ae0068dc68b4f003463145a1801a2e3a2cac00d1739162e006866e8b0f00343394581801a16da2bfc00d0cd915f600686748acf00346e54561801a34b22aec00d188115460068d4e8a9f00346c0454d801a35fa2a3c00d1af1150e0068d888a7f00346c54539801a2e7a29ac00d1b8514660068cd289bf00346c144d9801a368a267c00d1a8d13060068dcc897700346e744b9801a347a25bc00d1b79129e0068cd8894300346304491801a3712246c00d1b5111e60068dd088b700346e94277801a09da22cc00d1849113e0068cca88870034654443d801a326a216c00d196910a60068b5e884f00345fa4421801a2bc2208c00d1b3510060068cf487bf00346b443d7801a2f8a1d8c00d1ad50e460068d5886e700346b6436f801a35ba1b5c00d18190d960068bea86bf0034608435d801a303a1a4c00d16dd0d160068cfa868700346904341801a31da19cc00d1a290cae0068d04864f003468e4317801a30c2189c00d18950c460068c64861b003452342f7801a3162174c00d18790ab60068c5c854b00345d142a1801a351214fc00d18690a460068d48850b003469b4281801a337a139c00d1b7d09be0068db084d30034670425d801a372212bc00d1ba9091e0068ba4847f00346a64225801a348a103c00d1b810816009801f03df293429c407b80f601b429b41c78df24ab20d3c1bb06520d6a0cec845108e009a0c7c42f13d105fe41d8311062641920b6c00d011e36a40bf816c82e717143f38173044a195c0ce85f682ff00346d88d37196a36bc06281611b3505b6006808f1b6232d469b847b1b5e3564625845b044a36a468282ed02da35e41bc81b910022aa40f7899f11ea0d0a0b6c08f001a36c420b800d1a6e1ec465a81071a0a0bb423d80ef06ba0d8484b916526ca261c26a88df0ff222e450983f6815b003467d88011a3d023e00680ad001a2b840bf808f031e05b40d38263049e27ac20580d10c91069e006824f19a505b60068c6118b2309462e8acd113e31044dd841713921ac461a87490be605b20bfc00d02fe02b6631800d015905fe047800d21b2063c0d3824f001a1b244208cd902fe334a0d3c00d0d922104630817f18b9063e0068af682ff1504460889e825704ac08b416d801a138c618408f801a023c0b68ad9011e05b40bf800d049e098c66c80f102c217cc2148c8b01a20c6c08b84d106da11620bfc00d15bd05b60068c3d18c2319462c89eb085217cc0788c3118aa05b461a408f811e05fa057d1af27ca47b2047c00d011e02b61278cde811f0034420925b0d9611541128687011e093c66c8c9b14fa338465486e10a82200425183ff06f215f4352872f02d227344e789d103521f8c3f288eb137a240446888f710f2277c31383d70f220ce415682bf11020e6c17b8163015a08642ce80970b4a3302047c00d0d0e105c1c2824f1936063c04b83270b7e00fc0a880af011d063e0068ce119b20e1420b868719821694263840b031e03c4645848109a247b43e187cb15ea48cc05c82e3038e2db481f418f801a336466084c723de48bc1b384d1191505fe0068c25001a30f46328c6318c22b3462084170a96031461a84810816) (q (ReplayFast.packedGroup 6 0x4f6438091bb23ce0a8c16b915280c3106414980eb001e01541918209042a083c1fe854d00c203a406c86cf10ca25eca1089fb0cb5018617c808b0122025c1048215041e018407d849f284210c421c86b51daa059409f80a30cb503ee17c8209041e19dc09a827480ab0a4c0758097041208541fe80550832426c07d800f0a8e0cac1c880ef085a21041e0837905ce089c23b826503b213643f3833f0612239a132c3fd041e025c19583910a8e0de415583130d9a024420884790f2e0e3c2d2826509b207043ef814502ca4dbc83742ab892e10442d282af038213640a2919c83b3085410780d910ca174437040fb88320a4c0758209041e0ff42f381d9055603ec200837306da122448589bd0db2125c12782e881f7083c10a8209052603ac04b84190556426c045809106ea0d1411384190bce0ff41bb868f0dce03ec11284b907760c6c24b83a1067206f419384bd0d9215044dd89c50a62040c48189c90bc2216c89483d323a10dd6147836d05cf457c8828245212e050c0e086fb09ca13c48b0915b064a4562155d09b0102110c0688341087a0db488283fd063a243441088cf05ce45a202ac29301d6025c1048215041e077420c8b7907fa426c1ba85e709d60e642a180550ac215448af90d5220a450c0aa82ab07f2187c0df88a112ba0eac2c543f9a2be17743118be107f2456a1ccc4eb03b2161c20085b5055243848a18399105a46f22c3c5e707fa161c14783730ab2210415482ed222e3c3c244890910423b422c3d10522860f4c410916886eb151c195828501de0dd2149c4190d5900e6075869f0072007494d89130d3a1a6c06d889b0525136e26d87768aff136c2c344a989b612a2255c4db095515f626d857e8a0f136c2be44c989b6132208bc507022d142628481168a0b141408b44f989f2045a27bc4f7022d16962d2811689eb13d408b45df8cc6045a276c4ed022d13a6274811689cb139408b45038a06045a280c501022d162610481d088571b9c33d40dd81ba10aa102c46904090e4e1c9829889e713cc2c44445a1a611122dbc46714f50a5e0488296810b046c042410182360402249c0130925000621b8000873b1cdc2ef4149873a05222d8c0e1159d168622e88528b2b067438c44ef8e6e2c2a00bc0171eb5078608b81e121b613ba278c4f1022d09862e7826108b115361c8854709b225a4189453d880614ee12a851887af0f5c27185c08a731a442134537839e043415886ae8a431b1436682ac89fb0d0412a85c0847f08fc2ac44eb86da0d9c2da40d381a60e4c12a810489bb18942d844c7820e10b2261c7f316c912de334811686e30d4401883f3086229e206dc11b04ce063450d813704b20d041b880da87970a7c1b3831285ab12143f540518382410416a91ee803f01441e58a98802f005c00f809e893f00b422acab3029910a6012801f02310f2e07088f10029076e0ed815081eb03d429e81168693006c451433f87221f9c36283fd10b209944e080ef11da22b44cd8312854b184488e425b8f7e396c10342478e66433a043c087022d090e0eb868d084d081e29d820684430e44246852104dd05ae17483130622157439784a0823b14dc08e4103893e045a075c299020605ac5a584ff01d5071e31b86930c69040e0e38349048e0a942d08457169605ac23387a10a721b1414c80eb031a10643408989115e4a6c4ec84290442165405d869d0d364d643cb8103093216dc3d584fc838f05ac5a5829913b603aa0b5cb4b0b4200e414c4127938205c412d411588ce090a075cb4b003a1c6a06dc0db1312007425384ff05021184227879725361ae421685e70c9250ea06dc341024e063408a85e5094e10a434f80eb01b5049e1a0842d08ca116422a812716960a041d485f904d21b342218649130250ec253878f0d02071a093c4590bee0d045a5828101a61b3425386df0502210420c81610cde113c524811701ee150428c849f098e16942e291fd024e1c1a08ac5e50039034e21685b301a60a0422b811510ae173c1b3840f264224244e485f0822b10b44da85b306ce10642d988a3151233f422140d3885a16cc214811516960a64069818d1312113c4ba8341127e1adc0b5427d8b8a25220ebc40f081a0e420e8c27d26f5047619f811680f30f9403c93b7023a075c8348f250ee2081a08ec1d707ca01e4104860d0e0207441f6869b023a4dd497089f50796106c30584c30cca26d20e8c3e500f208240af81d08523053c5a5420789ba045a0ebc60f20d20a4429d81d707ca0a9c0d483fd040e12dc330854c85230f9410481d483af41a41f284db03ae137211fc5b304b216dc27585b1049e0a7c35184cf113e26ec378838b044e2a7c420823f0dd21aa445183ab06da0a442da85c5171a251c2a082a08de31b3414f86c50d92133c2bc82a08c57116487585188be316cc35882688bdb05440a780d70e59160626d858088f318ac20843c188ae1184195405580aa15421bbc37701a6003a1bbc257001e0a94378835d06ee197c140854306e60de42288405122a11e434083a109821bdc56b834306da0a3c18e890b11d60c141cd85ed0be20f0237bc0f10b590dde0078543080a095c20c82810cbe17944698f3508f20ddc83346f185020954007463f812e269431f4293942e0a4a377c22715b914864eb854689fb3b141f68520826f) (ReplayFast.packedGroup 6 0xec0e0805f22be15fc4ae931b0b22132484b858f00d20f8a033c0590076070404e805f22be14ac775806720c601ac0468097027e020c10081eb03ea455c88290d502b22c1408880b1074e4b82041c11b020a15fc2a5896112861602035c06720c600ec0e080eb114a268a033c03b038204cc075805f22be02748ac803d007607042aa806b21aa04cc05d8059029a019c8ad853307f2020c88288ff03d60482041c09d07f2025c022803b0382155401e805902b2002c55980a500ea450c03484c912424b2c44584a9019e176c11781a080cf00ec04e9159038204cc28e84f322c1016601d81c1013a017c8af861f0006016404b813f20c6019c8ac803d0aaa01ac86a9319220a188c8ad851d0c1e45848a18751036501ae2f581f50a0e4b0c25440678076187c0018059027e418c04e809700be457c288915b0c46441498c90d503ea08c4082849727e5016601d861f000601ac02c915700aa019c024809880cf017c01d805922ae019c88280792286187c00180830182456c3ab813122c9030601d81c1013a456406090630106456c28e81b322c1020e02c808322ad030602c915700aa00ec30f800300d6394a033c09d00be457c311915b0a3a14445f0803b0c3e1db202cc03b0c3e000c0e0809d00be457c02c915b0a3a1444098916122b245940fd874b036643548318485220a21545f0405987fa017c8af8623220a0274310916907de1e0c1c6403b813a017c8af852f0a2e148c8b0915b22b201648ab81fb21aa0304033862300764412060c05922ae027402f915f012e16ec100810480cf017c8af809d0a5e458402c91570a46456428b915b0e9e0b3c8a181fb21aa011454a803b03ba44142bf806701810c960fa90d480b302742df8058842b07ac8824059813a015428b915b0106016429791610a4645643928a2880b3027429791610a2e456c3a7852322b2017c8af898f131a4b2c98d89110992435402c861c8107015402f915f0c3e188c10a805f22be1884311808322d108567199104813b017c8af809d22b61f3c8b084e5081902764d28215038201c402f915f0e021d8c8b084f722b2012404e84be842b017c8af84f10df645641929160841b4fbc73f41f380be07fc8af4177904a4582090d1470afd03ce40d91668183451c264409b8bd22224961850681070fa4882405f8106017c8b4408381e6026c060852d202620d48b082e522ae39fc5da8121212d017e04d80c10a5a404c0798083106a458417291570a3e456401b87250a26456c02f874f09b6263c4c692cb263612ac264854b0c5a0414106910481e7026c06085bf01d5030604d80c122b6146c809883522c20b940f940c1818245640e0809b106a131408e80f3000605dc8318689089905de41a817722c103ce33e809a8183026c41a91610a4e404c06082e522ad0306060809b0a4e404c286915b00be20d48b0874f104e19f4419916922ce1c8c26d898d26361324316910527f639fa060c689013720d48b0809b07d6456406081c1046e14048ad80f3202503061f59159087215cc2ba832f20c615c404d883522c211848ad949120260854108938722ae435411e9167077e03041cb82e888c33bac1f59159087215a42b8852b0c761c9c41a8e7f07d6456421c804900e202762de809c87d7026c340883522c2290c809803507d6456a21cc83522c210e4809846122b200d48ad809b0d020faa230c09b0872404c34383688873026c41a91612922290c8ad915908721a0438b44398d0e026e04d88351cfe20d48b0809b20265244230409b813607ce41c9156813720d48b0809b0872070204dc3fd106a458404d9159006a456c9c6838c813707cc1fe883500920e3403785bd013507ce41a9161020a11d48ad803522b242340f9447583d252cc8824461a71a456a21cc6f3046e45646be915a83e707cc86a440d8f960702060d15721aa459c1df8397080203042de80ea87f31d543ae83e3a2ca13548a143c38a0613e48b084ef22b10e9e1f183a687334b743a2814e81db160c24f8ab301d90e3e082837584aa113a19fc6570d8a14ea196c82f0e69067e37387290b8a06e43f0877b1bed05c6230828f081a05c43f3887d0b5d010e022815900da080c021819e85cf0bb4426929d15d90abe7ff82db20050aae140865f04aa16141ae4293849e032c1e785b284eb113c1a089ef0b6509961e089cd13aa26f44878c9509120caa107c6b1099d082604b83190a1e39da0ecc7df0c2505e606587970ac505960c792d6826b10ec7d2818e81d3480c90580c32429028e90087cf23f9015620b805480c3068c8ce402f805e0b1437d84f101d10156051829301d6082402a832300c210640478a8b00aa0a4c075808b005a0854104832300c2106404783bb0122025c72e92cd134a0c843808677054600bc162832f0df613c407489eb26dd03a68e99203057e45fa051c215052603ac045820900aa0c8c0308419011e0eec0488097041e0ff4a3181790872110409a8e5d07864b3436e8701147e10a4151814d065a0b14074878f0cbe003405192a312f5028e29080a2826b0a4c07580550646018420c808f0412208473740fba36e46cc06191b08147196412783670b65018614980eb00aa151c191808b0122025c104821507fa10641c8806116f205b414285d508ea09bc37287b115fe1fe4328863f1cba))) (q (ReplayFast.packedGroup 6 0x26dc17440a386220a7c35889d5121e028a035c31108b201ac341829e80d70c4c06785a708ae157422c86e704aa4fcc05284a10d020c4423885f700360c5c03580fd0216092445988b7117222ec3a48931137a21e44e982f7185e003442788510d56150432e859d0fbe1e3c3fc85c3098a4d5432586510d3627fc3098297055a227c174406b8aba0c4c06785a708ae116407482e907fe0de400d831705f209549f980a509421a04188847113d630bc03580550522051c07080d713fe08640b18531284e0ab43ef85cd0f864b5c1ac842f14761ad4a32406b85f21a04076835900d61eaca2e8499139e1e3c47b8f8f1e962a341ec40ed8d020a9c1dc83d510161de447a8897107903a618980cf08b209549f980a509421a0400d83171136106465d89b70b6203b40dd87c902c902961888313019e1164373825527e6006c18b861f0d4a20040dc8861011e273c4e889d3053e106447b8879117237dc07e840507b60a9c1ac87490cde1eac17b85410fc200342cd40a3853e0c4c2d38457080a0f2c990401b969602942ae80e905d226d4209837f022212047418121003603645ae81c30ece207c02c401b81d20ba4052855d136a044420985a705ee32544e18935003619bc00680a2824303a417480a50aba26d408885a70b4616f403382f7192a270c49a801b0145044622c831102220c4a074c3130622116407481118ab60a7a074c313062211cc22980e9138e243c25840e9936a033c2d380a50aba227c64a82ad0dae0bda067c31301d6096422c40a5878a0ddc22c826701d60c4c23683c501d209549f98681014a106444d80cf0a42044409082f70b7a2d7414f8e170e1d0486189879706da195a088c4050625033e052831308b2095406793f2814b0c4c074845904aa4fcc2fb826701d6210423682e906f20ffc08882ad014a1bf414f411186260ffc2368720814b0c44420831308a603cc17b8c2f192a1e5c2a089bb1386195c47d8935060e158c05285a481e7173434085bd16ba06140e286e1043503a622c84a103721b8c13380eb078a0c4c181831104aa05ac40086a527e6273c4e9802310ee22e41568df70b8a03f4319803f0e51033e181802281832094418877f143e06ea059c47b020e1ec435889d113a6237445c834b1d9a2132058c28f06c22b9a052c31308e6169c64a89bb13921e5c364854b08b21aac3fc836d0cae26d41fe891e81471b242a08179166e03ac3cb943102060ab404d854b136a1e6c047409d89ee030c935409b8d920c4c2a08178813300d490640898d82138424a4085a126424443f90048107036424b82350065014e1b0805280fb03a4051803509ee4822035c42f279901a61b6800480a70a3c00240398b7e03ac2dc806700a609ac082801d010a19fc0c6803880a703ac12980eb00a60212033c5bf1695017e3f0922e803b0074489403b816600ea02dc26f1002151a02cc1910ec1014e09b929a809743ac95f899a807715ac2a44037806e047c2789030806f40d427c91fe800b00ec809800522ae00dc1729160806f00148ab803b20260164882805b00be457c0f6805322d22f8429283cd22b6019c2bf850f0a2a25744b39159038222844438037059a078c0df8089228643540a9812f024601f4831909700962dfa033c05f22be00ec8098059220a07b402991690a4a456c0029157271a1fea029c00522ae00ec809805f22be0b348a1878309da515c8ad400580be00ec809915f000a140c41b9160800b0164882803b2026019c8ad805f22be07b4034803b00ce456c02c910500be00141068be0800b00ec809800521aa019c8ad8059220a017c8af81ed0afe2574450806b1a310016033915b0076404c02c910500be457c0f6805322c2140c002850b22b200dc39282d1228601f43b8808317c215fc4af92cb0956152c05e81048107014c8b0805f22be00ec8098059220a07b4033915b0a0600142859159013603ca002c03b00a6019c8ad81c1041a00ec809805f22be014c8b0850300ce456c02c910503da2f842bf895d12ce2284443800480d70f142d440058076404c02f915f22c2140c02d81ed0272022473f800500fa4f9446483c517c206fa029c06722b6017c8af803b2026016488281ed0a563bac035811f09f20f0c0e091590e6e28cc029856922ce26a49ea91430bb6180c322916917c21f443ad83d30b16135c402406b80ce456c01d901300b2441402f915f03da01a628791590136295a033c03b20260164882805b00be457c0f684ed0c4614942bf916912ba4c6c264874f02ed016602c91610076404c02f915f00ce01643c1916080cf13b459d915a80b300ec809805f22be1dd473f82e507de01648ab9169275214948ad4059807607cc809403b80be457c04e803b00b2019c294851122c2456c3a7808301320f14052806b220a01e41f4914322d201a4264892525e225bc2be948f0bb61f44115916680d70294035809d00ce14448ad852922c21d3c01d81c100be457c47f81e5124e43544ca812922ce1c8c26d40a58a960294041809d00ce14448ad852922c21d3c02480590076070402f8079228601a42648923128602c204cc06b00be457c04c83248163160408d90a8814b01ac02f821522bd0266035805f22be085403581dd00da4b82041c06b00be457c100915680d70274033851122b614a48b0874f00b2) (q (ReplayFast.packedGroup 6 0x31e00d8197001e118c21681070dce11ec11388410b7a10442a086c90842099c2d1822b04de167c215899d1276250443c81a9091a22a4475890111c2274434087b702ae217c10f82190baa151c1e687ff07a210640b1834b036e0e44338839f05ea0bcc0638894832f099c0cb8277047e1edc0b64277832e08fc1bb801b06ce17ec0a9824f04d1065e1b382670b7a00e4072846913ba179411d926d028e110421d82fb052a111408c807703c2084c73b870f03f20fc42a9882f032e1542139c26f0dca1f8402d9338847f168c11f42678f861f24133426b81ca11a43338a69278e08ea133d2b906b205040c74259849e006a0f6c2f90f8e07b452e42538be617e421642458a82241211fc41914a505ce00d8681011e1044007826f02e60e4211cc0e5136908c623489b4845f04ac067422b84de1ec41424215887a09541c8420f8d620dba106c1af0859082e13985aa840312ec081825c83ff040c2608797064d07f60a2823a83f70a8408184ce83e713641c88607001d07c634593d504e1040610784ba803b03ac00e8101169507b62178f8e820303ac0808298803b007413341e9896e177c2b341e7915e05149cd41e58b4a47fa0f1c2550a32129c303843c82e31364246839102e20caa0ecc3670ba906fe1278442836b0db41a240db8e624d5c3b9401d81d60a6400e89db01b506ce1fe81d707ad068681080051cfe0b0441b902e82fb114422e800e82b740f49119491245105568189033006a40e2099c13323e207fc817413383fa080481b40ff88160a3c07f4109881e054a053c6d1269e2a4a04ec225051e0dba032c32b050a0d841c880ef000a49e420f92c1213649dc3688bf30fce136201ec0ef0009005e3e08039002e26e404e803d036626e404c8065041601b496782cb057e469204cc099243501968f2803523b5018e9368469154900f600b89b9013a082c3b58a030c1a1aea00bc9b90286005c3b5803900c600f40d08a0302b500f601a803c80c7050c0a29205217e4204896824500c6280c8c0832f118a0c3c87b8bb702fa07a49154063a40a046c0ee80550572387c031922a807b046c863920d226e00f40ee80550572387c91a8063866e0f142438132807b483450182d7231d005e0a28143007206cc04e8063007a06d4108921b23ca0b1c15f924117ce46941d78aeb040a005a031c063006a01948684063a18e018c8ed403d823606cc0da921b211243448f2913f21fe00f4053833b04fe0554434937728be04220dac035241a0b2c8ed41b3a40a475416592588343025c0a280550d76486c92090890b7a22140d0832300360b1c11891e521fe4e34108809c8343015435d9089213646ac457870100362694118809d042243fa0adc1a120b616f4082815b03e22c1c26990ff24d6423443f92588343469490d814521120cbc18785c102430d0412a832a813b068404e81210f9e492a0d0d25524e600d4934416182c247fa0cbc005032e0e54817887f23d9065e907887f207505de80390b310fe42d2061d1eb23da030c8f8416b82d6493c82484ed248905ae0b584f910fe49820b5d04f018641520b0d03510fe481a0adc1e7227d054e22b875e8273041c2f78674826f4e148cb9271256504be09790bc826709145ef88bd04ed04be806887f218904a6122912482470a2c235815a8243027492c402f81ea4b3c01740ed827e0b5201bc0372402484427a9036816702cc0e5880f158103a64078030816726d420a80b281a703943d28594816703a427f8467024215dc06980e9024215dc07280ed08ce0dfc21682850f92063c19882eb016609ba090c0ed0b4603a436984ff020a1b4435c8129085a136420880cf001e0cac11384b70f2e119c35c8c9502460482094c4670556095422b844f0a320d0425b81030f2e283c42880bb024327044e1823b12a224d42fa40ed81d213fc1bf80ed0241048e64a89c3126a27044a889bb0f2e210423386b9017608e45078565285e1a5434b87df0d850486233811104723b12088c19716ed03b61bf80e51c6a2dda074c6d309fe0414075826b026d033e26c810308210316275828506c20caa052c23f0b59028e1b6831a80d7095414040678496109a00dc067001a116406785a700360c5c18889b507520a7c0b082f7018a0d242504067936a0c4c067808f001a108c067400d8aba116418980cf00360c5c12a93f3014a1284006809700d607240e2802d00ce0542035c55d001a028c03589d5121e27344758313019e169c22b845904aa4fcc04b80a509421a042388ae304320ff420c816309120ba41bc8783164e0e6c9f2860480d70c4c06785a708ae1164373825527e6025c188847100360c5c42e87ab0e92019c3c1831905ee30bc3e6849d0a821e3c42889c3126a4e942b2400d8626033c2d384570aba1164373825527e602942508681062211c42fb884100360c5c03581a901460be4074885d0d561eac3fc87491cde28fc17b8c2f001a13149c6854106b24ae4122810d021610bc2ce80590d6a24ec17489bd1202227c42785c303b20ab2074c9d110f227344de81a9014611640da8313019e169c22b86e704aa4fcc05284a10d020c4423885f71082006c18b830d048a1d2417b8c2f001a150442788510b3a3a2c480878f0f261e4426287550f56170c3e9864d0ca221d4353880b100e23f455a8027113e) (ReplayFast.packedGroup 6 0xd6c3de801680ef0f04221842d089e01dc1a086c900361e5c64a85410f4227044e189c7087a23b449a890f07fe0de42b1831d01760c3c7ea919c80ef1b2c1408077068101f63658377068a01de2a09296807711fc12240338b7a002c01981050076005423e8077006a01c4275807d044a0d042da80f102721614200407d8d921e5c64a86571376102c14989c900361614107855880e31b241e0826f065610b4115891a807716f400580390b460ddc01d8071065500ee2d18039001616f41bb807d0782179c202803b01030d0403fc36d0912242c4de8c95089d01f603e83448077179c2de800b006604141bb83c1080a00ec1b68489121626f464a825d0a6a093c4c083ab05ee124442b86d88077168c01c85bd001600cc0828377080a1b9c2f3868f044a0ce41938103007606f420c831b10ae079c233818d00fe134c0fe82168077150436485cb044e0f0408d89bb1382270c4e48939078e251c47689350636093c42e82830972171ca18855f10ae1e143c9840110ea1f9c1bc839f02ea224447d80a9019900ce0058121006600541bb85bd0072168c01d825500e301c4208403b8b7a00e42d185190076113a03ec4df0a9e00ee3628103007500ce2de800b0072168c03b8035024200cc64a810300f900ce3648797006501f695a810080ef095c1a1800f0b5a156c140403584ba0a8419c84110ab6113a019c3c1286d00562d180390b7a002c00a80331496105c268807f090200d404087cb00ee0db43e187c915ea0214901807d05ca207c0aa8091152d02161b4888521a61aec00282d9062a0aba040c7cb007200cc52584d1093a168c2de800b002a105c03f80cf06da01f424087c30f92207c57a80990ece07fc43284910fc20e9201ac5a3007216f400580150066292c20b84d100fe021404080cf06da47b43e5803523e502162ff888521a605fa040c5a3007216f400580150066292c20b84d100fe47ac1b6807680ff1a3c19c832706820d0c25c86c90206089c2a087290fc20f1c49589bb022e14140de80810eea0b94433815a80d70db43cb8410806716f40828015001600e403b801f0b4600e42de8015001601dc019806b020900ce08280330f2e0dd2019c10506ea041401981030a7500ce364803280ef168c1958411001e01c606786c900771e5c019c5410fb5007e12a8340802b0054240801f070a2ac443240158f86007c2408af500660d6415882b30029007e00f89b48067007c4da810b021a050c20b82c2803f1b4400f8141157608f200fc01f00721204359835506b61ecc038803b0b9a051c06f80d5149e00cc0bd40718da20514a41823d0332027a01dc6eb0da208a40538147086e00ec9e181a2803f1b4411485bd007210cc22482ff0602152403881450282037c94080a701560ac43e0801f026e1bac1d6860304e101c62199140803f14dc527864300fd005605e82c280171f24042807700e2007c00a803900164e342de8417083207b40b982710f86031a042c07700e2007c00a803900164e342de85a30f861f2c04280c7910a0cbc2b6814125ad021634785f704e2197c131812b0d0205cc3438541185e09bc372848d18a6136406785c504a101de00a8143028a1f243e1816480e326d400fc01505f200e4005938d0b7a11a4256866715ae2af4135926d0d6a1f1c2048a03045e056a00ac00b007200540a2806f003e11a419193e10475007e4da800b002a16f401c809100aa01bc713814500e2228c0b684650f92063c1988767027500563e580390016007c4da8015007216f40058071003e03dc451816c802b00e42de800b00e2007c34785f700364e342d182710cbe26d413186cd0a82228c34384170256005426c822b091a03f413e401fa71a08a4072846924da1e8c11d81470d3a1a6c350801f1c7a1cb405a89dd14e60f9c0f84071a71a4bcc15a82b728c22de40098701028e12fc072801b002a0ff4063801b06ee01c4127836702a609a2038c9b516f25184a278547085a041c04281b91512123200ac12b050a10b40838177025e0b8c17090088017005400d800b0286099c03b807100aa05b43db85fb018e006c08491af0baa0aa40df410983b242ac1b384c681a70bf4092835080ef002c0a280710122022c3d2846500721f0c3e487cb0662110417d82fd02760a2c44d838313424b745124071936a00560058145086a050c13385bd007211a40fe832324da01145fd8105013e01c41028d1100ee07a4345801480ef1e8c34d869d197602cc32a84831016034a00ac6250f8642b2005c00b04ce137403b80e5007216f40058105010e065c00a902106ce0e445a28445019e409200ac07701ca28242d180390b7a002c082807702ae065c072808704ce00545a284452062033c10081090415055e1b381570859005601c85bd020a021c2d18015087a055c803419780ee039400582670716051c00ac46901ca005421481ee82af1b9c1b384110a82041c04382cb067a167c215893d03d624b493680cf0a1101de4da800b807216f4133800b00ee006c063c285049e16ca03bc5ad01ca11a42f2823b24da15643548163088a07ec26781f9082e14c42b0400b84ce16f401c85a3032e1044007842d0d9215044208227020e031c072846913ba1e8c249823b24da051c17d869d0d36002c22280cf09b2046411581f904fa01dc109864d0919)))) (q (q (ReplayFast.packedGroup 6 0x1a6c30a80510122025c25f40518b9a1a0434d86150bf627ec0288647105a0872028c01d01d6002c59382070b4a20c40284087803a03ac00587f1017e1a0405e81670112021c2d2882d14b1021e3408b27063212d41048601010e206c19040bf8d02007407580550122025c2fd82a3017a16948f790f12389025600e80eb001610443408ea10c321a6c04a88850b4a02f416287310c3502f62e683ed14750256750869b0d0218642e684b508de193c043c097001627fc03cd193007d00d600f801d01d600d403c83a109b101e601a801f0a8e094c007801d01d61b140058857072217ec1bc87e7007a018e56b89dd01ca2dd201ec01d072205f42168227001e1a3c075832b01de1afc2d088e70612001201ac01f085a09bc2a3800f003a03ac2468861050a2b5c1e0832b006a136436284a302d210443f38a51072100d600e80eb003e151c137842d10c20a1456b832b001e15e42518410803f007c2a3826f084e00d424682211a7e13643d089b4806b00740758035003e09bc213803d0016025404386e504a6003c4da80af10ba01e403180e7046a294429c822b01b22122031c32b085a104436485410b4a325403589c300c624d40678563033619e4376835280f326d400e80eb001613ec93680790a7102be00e80eb001610b44e689d3137a22e4057899080c726ec4e180630b91025600e80eb003e09bc04a800b0f561b94213803d085a094c00780bd01fa092445988b9137a274c42d87f90cfa1e0c3e6878f13be006c05f841114a2122c29c40bf801e277c00d801d01d6002c00f86c9192a212c19587df019220f205ec01d01d6007c04a800b04561eac216842706b2053c0a68e1f02264f94380870b0f9a19f4299824b0af6036c00d926d0f51025600f8427007a10b4137800f003a03aca2e89cd13a626d44de88b9132203f4005809480f300740758a510f4204f40888411019e04fc2d29048803f01e401a89b5017a0074075836d06ce007c25684dc817b04144da8035115a02f203cc079136902f61b685c080f301e401a80a186da13f203cc78f001e1e9c08280bd00f202fc0508624817f115ca2c8374817b041400e80eb0016003c00e80eb01ca11a412a80bd0f46053411d810d05dd00d600e80eb001600d2057c0fd012b13ec590866b065501e6137807180e209a2031c6e5116227247908248807b08342a3403584a6003c204803527ca018c21385cf06ca0d7c22b803d13020dac03c81a91515018e01a93e50812094c031854704de10b401e81af00f31b9404a80790b1e1644a28945c80f3447441c807880c700d49f2840904a6003c22b803d091224244e4809500c620e441080790ca20a9204ac839104201e432886112235018e2c7858d10ba0954134403d854e47bc057858f0b2247dc26a90b0806b10244da803523de0254204801d01d610b42a38427035e44640ea9375007a2944063867d23e204cc0fa8e4b02b2438a01ec01d01d600f40728062807b0a7401e409588120074075809504aa04143698a51115a107c1eb4095801e115c00e80eb04a609a422185cf0dca054c203848909ba129c48489c910ba216c3d5858f0ff20d648f680950216043432080ed0b6e212429e821480e309541af4035936a106c233840904a6003c1c9810501920f0401a80bf0a8e09bc2168411065606bc1328c9528ba26ec3d588b1155e0d6201ac00f006a01c412a82748193106c233801d01d613ec072826b0f4604440a8823b09061a840468672818f10443d0813d019e079205fc255010102f600e80eb0886098421e840324da1462054c225192a097204dd1ef23e21bec8f94099800a0e343988099013613c48f882c1236d026e30491ee813347ac16091b0810b007407581491495003e042800f06ee007415580ea810b0ddc00e828101d6003c12a835d06e6021400d8257001603c40528ad70686105c35f84e2810b0a04127800e80fb1694208407781860b0407d4039a5e600e2027c36702a500ee99780158092005201ccefb16f2081a00ec11b003900ce4238449089610dc20a827b06f9005e23f86e310be273c4e8887710f218bc0e386970e1100560278150801b0d04065844e801716f42d1800d001616ac2d682810076095a005c00d006616f40058039002a16d419583410636041c37382270672150436488410b4609540829483028a060425c87e10b3a24ec48085c304bd005600583c11082003401985db0b7a168c00a841108420a142a086c90f2e325417689bb138622c449a809b0ac61e8405d80c9017e0e44a418105085a089c373847b109a23ec4a381b1035a06ac1bd4015801a00cc2de85a3002a0a842a086c90f2e32544e189350ac605e405d801b2906137200ac00d0066002c1b182ed002a27bc1e78a41052602ec146801b29061e840d94015801a16f40058034801b002c00a8377006616f401c85a300ee0034208825d0a9e0954127810505ee520c2ab814507be06045668490801b00541bb80330016168c006834500fa1e5c64a80170ab9003600a83770b46002c2de803300ee0214006831b192a093c4e189350135021600a83770b46002c2de803300ee00e43d08085065608942008255159a041406e84b8810b00cc00a83770f2e325400bc9c3126a1b4400a83770d92168c2a094310ac6127405d919d04822aec2178433028e) (q (ReplayFast.packedGroup 6 0x126010801d01d6002c5d6814d005e0acc39e819d0042007407584810f762bd441c83e5082e1e3c004800b069a012454582070dd61b6c3b98b050082175c1ee4049805e0acc00e80eb00422eb4005804d02a1008600e80eb09021eec57a882d107200bc1f283e1082e0ac4159800b00ce1864a108021009212d4975820680cf007407580ab136900be3dd802e80bf007407583890d7a10940398af300f500be02f882100ee00740758359021a12041ab844115ea017c20b800b07f601e45278067107220b42e983290e7a03d4049802e80cf120441885d300cd01e600e80eb06b204341ab84412332074c0af807910621f74033407988820074075800b107220b410387dd0b122eac194407789020d5c21992b900be105c1c981f680bf017c40687b50c61017e240807700be019e3bf87b91639017e240807700ce017a03bc8091fa1019e0dd873f0719017e2408357257218c42208433102a3acc597405d80ce10b202dc9b508ce09541c9810480ab003c216826f084e1234a2e81b1015e26d2025c24f04c1011621381f3091900fe80e82c922a100f610d8055043100e600e80eb030e26d2015c3010866039c24d84af02960c2c02281a502ba09b200fc01d01d60af41a0848108ae17e41ac8af50562103c1b6807f01ce1b4c0a58747022a03440024017807200d400e80eb0016005c00f802b090e093c00d801d01d62b5c1fe85fb00462a8c79a898911a622bc1c0865310ce134406a85a510ca0582015c039006a003c00b801f04a600f401585dd0a7e0074075800b00b6242402589c901fa51740a7803f09ce164c2cc8055245d016e22b801d01d6093c244801b15ae06d2025c53f0dce089c00e80eb1212243c45889c904921aac1278629003619740c4854e80570074075800b08ae093c00d8ad7005603f402d84890312012a02dc05b06da12e202dcdf71172274c352836d044900ae00e80eb08ae002c127801b15ae053c01f814d09ce2c8402a804b09120db401584b90b4a017a025c909121627244de80a90d561a940568c95092100f601e801d01d6007c02a8039006a002c00b824f029e054400d810d0216037c30b89ff1072086201ec039006a0074075800b002e007c127801b007a07240e281a3029a05440488ab2807b007c00e80eb006a002c340821f043627cc048808b0c2e115201cc017001e115c01a826908860074324803901d6007c02a8097007a129c04580910016094c02d804b00361a044f9405b803a115c0758b5d093e0202025c01d01d6009444d81c5087a02e41bc8f5f0a3100f600e80eb0016187c4c087e125ba0db491783410b4a1d242274039802e192400e844304d200d4075800b001e115c00f825300722b5c3a4801b185e053c0a8810d021602ec070805d007a023c25384650e2a06440b48419280100f64ff889b087a0de402585190d022b6a01cc2690886115c1a0836d00fe12244c0890b094e22a400e80eb001605445ae80bb01ce226c21e80f30c5500d600b800f006a09a42d98649009d00d600e80eb0016005c00f803500c6096201ac035003a03ac005801f007201545bc803d071a01468d593170e0500f600e80eb003e002c00b91ad1cba20d400e80eb000a025c02a809900ee0e742bc8258807300d400e80eb001600f401c80510f0600dc41b873314b24d2c08f81a080a303d43998e7e807b00d400e80eb0016007c3408689106a20e401e8a8123dd00f600e80eb007a40e411b8399206500f600e80eb09d214041cc920a806b031400e80eb003e002c031801b049e005a015c01d01d62b5c0738338802f0074075800b0a8e10b4015848d006a01446fb80fd052200ac2468253085a151c0dc801d01d6007c00b8051001637dc07e814d01761a1c1378861050a016c007803500361b34372809725ba1f8401e8ef3139a273c45488eb10ee19c431c81630d2e170c13985a508221b3c3a493b909660cac3ef830507210146015848d00b609bc37282531172274c42d403d8f5603f42c9835922620fbc93240178a8e10b4015848d0372016c007803500361b34113826f0dca007c00e868f01d613642e2803d012e1f84394819f038e005c2cb8958807b136400e80eb001612342168547007a19bc1fe84190a9900f60cf80fd052100ae00e80eb001e007c01a805100161a0400d802b082201e420c803d012a033c2d288670112489204acb2727ca0822044c411003a03ac0058319006e033c2d2831e807b104400e80eb012e0da401e80cf0b4a47fc17082c724a2044c8e7403d8822007401e80ea80f3104426c8547003a03ac1c885fb06f2012c05d815100aa00f604b8369019e1694912402b803a03ac007801f04de00d402884d90016006c366854704a600ac1c889eb0bf60de43f3803c80570074075800b0d02106444d8cbb00f200ac06c8865010e065410340878efe1de417881bb0a8a12ba015c32b085a151c062828500720b9c08383c9005501e600587490bfa00e41048b2680a30144502801d01d627ac005924301de001407980c480a31a0400e80eb0822002c52480510326061404380890b4a2c9c2668079021d0226340801d01d6022430d8a8915660a42044c9fb0aa603d2043c42d003a03ac02a80970116080c43285fb0b4a0eec09491c52172042c2ea4051803a03ac52484110b9a1a0404a87f1010e) (ReplayFast.packedGroup 6 0x740758005004240bc00f800b0046026c345882b04220efa011c019000600d420a80c5003a03ac0028021205e007c0058097011a26d41c6846728b6272c4c987010e161f3414489850f51008600c8003006a1054062802105ba47ca010c019000600d420a801d01d6002c06291ef0f0620d408f91f0803f006400180350046111c4da40198006031400e80eb001600d4007847d0032228c0b686a300ca1afc00280a501a2027407f855b08010066121801900060074075800b050a0cac1c8805301621bd484d9279107203d200cc243001e000c01a801580e2013c052400988620edc53b83f2800f1c4c001c01d01d6003c00180090f5600643a483c1000e0d7c2e7842708e6517412789d50036243c52882430099001e00c801d01d6002c00b8481082e32f400487bf002a0074075800b002e00243d987b50032007c2688417162603643a48481040e022c4328007038624cc1a781230079007e06c800b0f061a2418c8bd304f100660048015003a03ac00580170006041420b80190d12025c593825b0262060a00cc01d01d6005c0078003020a105c01580090f560054268800d0032007c3f080210b4a113c12e833928ba0db412789cd23da006c4de840b0b0a1b62010c01d01d6002c15d922e803f115c22d84a70922246c25c401987522af4047400d803a03ac005848d00fa1f847ce9207008248bc16391d680130074075800b0012005c24087cd15ea207441a88370efe1de400c876710ca00340ed81a6801b007407580090016005c3e6800d103a20dc31882b1090200643b3801f15ea219454b80150f06505c41a8b1904da1a640f0869d02d601f401081a315a5008600e80eb002e006404783a90145007e005808701c62ea41364019803a03ac00580090f9a207441b8631056200342408003020a01240434015803a03ac0058009002e203c29b8019003a03ac005801700061ecc3da80150f061dfc5258027020a109c1c38cbb13d6490c06083d6802b1eac00e80eb001e005c0018015003e0d7c2e78105084e090c239945d0e92115c941804c803f1ed440784810f6e105c34082231496135441e838706321d040d34015802e0d2400f400383ba000c00a8017003f0a6c4da40198f9a30b43bc877f0012005c407800d106a174c9e88346802b007407580030016002400b880f0a6e003c3138abd0d7e007c216826f07220cac077847f0dd2070400a87cd0f5621744e680af11d626f40ef83a3113e32543ef84d90032104200ac009003a03ac00587830b4a1044a4580830075000e00b80150006007407583a900660dfc20a800b0c4e3af4233871d1dfa2acc1168289029e01b43cc4003803a03ac0eb800b0012003c3138abd0d7e007c216848d065603bc0b881b1000a1b44041806b22ea44441f2803f10e2000c09f823c803f09541a080d100d1005600e80eb001200343d987b5050e005c13d800f0c4e2af40f18170801b0074075800b10521f32004c017003a03ac240801f0042002440783490446292c0e58c51070e025c18c83330e750026006801d01d61234010801f005e0ac415984810f1e0024005866f25a61f8402085a5002a1042020d207245e0b4c16f82e10382413c3959262801b0074075802f0566007c0108041001a2c6435182330036008ca26824f0682138c21e40418902002c00ac24d02dd0036010802f0566120400e80eb00ae00341d48233011e0e1c111400d80ae006c00e80eb001e115c3c7801f004201044dd8015138a21ec015802f05620acc12785190682003422f836d0ce210f40b1834914564b4c25392f502061f848fe4057803a03ac00784570f1e007c0108041137600544e485f9005600bc158868f001616140318085289a19bc97a805704d212ec377845a80af120400e80eb0dca217465f87ab0ff22bd43b38a9710ca068c0c58056802b272400e80eb001e007c010802b005e0ac4240878f0016097422784990d561eac13187f915ea16140318767152e513443281a30316005402b402b803a03ac36486cd0055010600e80eb1fe2277c364802b8d8a006c3518b130a69008601782b3001e1e3c01085f908ae016c58c8233008200ac7f886c9071d016e00e80eb001e008422b85f90f1e016c0308ff100ee00aa030c01d01d6003c3628521157a0c9a02dc00f0042115c2fc801f005e0ac415984810f1e0c0c0158ff1263e325436287df0a6a09340208049870e1af4363402b938e243c026824300b6103c2e74021803e00bc158801d01d6003c240878f085a09bc02484d90d8a00841e0832b093230dc181802b06fe26d42db828908ce3b12024c01d01d609bc216801f005e0ac4159800f09021e3c0048b19046601041e0832b08221b2464a849913761eac4e48af500ce1aac4da87f9014e018442486d1076e10dc0af8a2f0add007e41b801e8043007403b80ea803f105420b83fd003a03ac007878f001620e4010804901ea007c09f807300ef2af44da4073878200ac2fc804d1216235447589bd1fe206f435c86c50a4208f44b683b0809b0284244402b884e0cac1c884d910b21f9c093401f882a1eec20b878f00560074075800b09022bd496b804d020a0d6c175800f029a02ec0398255003d01ce1e080ef06562c5c208404d803a03e4075402b89021eec00e80eb06b620b420a8417005e0acc005802b1369))) (q (ReplayFast.packedGroup 5 0xfdc1a881cf039a00b400c82330f9a063c1b84019800a007407580010006005c451800b0ef21f347cb85e313690036002801d01d6000c00b88a30016001c41b88390f9a0ed4119877d0996027c9f689b501c22592003c017070e20240068a1f105a001a008c06302d9003600e80eb002e2c640078005000227ac0038417020a078c0224007800e1f140008f9700061c34a2d838c800f001c001870d28b6005c4048001000a0074075800b0f9a20dc1b887390ad9000600b800508ca000c00e80eb00160dfc20a8def002200043c18097011a0034069801f00321c4c3f78b1910121f3402f83f6803f1bac00e80eb000a119420a837f1bde034c9dd848f0e1620341fb803126be074c0af843f077a00943fa863d18f90066002801d003203aa006c01d01d6000404680970f06004400180050016272c6da87cd0f1e0414001847d001e007400280eb136a1294312800d000608ac02a400d86ce103c19f40018022001400e80eb082a0cd4001800f06fe37bc232800b003e19b44c1808b0dd64b7400d85fd001a1b540008021139651fc3e6878f13be26ec4e4824f0be10006045848f06fe11945808203038600041de8865029a02dc2ec4021800a10541bf8def01a60074075808b08ca0fdc406880904660cc406b819100b220641de401f800a007407581d1013e01bc06983f7101a202400cc233002708e41984011800a105419a80031146004404f937b00de4e02008ccbb101e000c4518005082a0dfc6f784650cfa1e0c0088005003a03ac005801309f626d2009c01d01d6023433e80050006046409f80b506624eec73d841c800b000c00e80eb0016031400c8035082a00144518013003e231c01080290046516c03780270cfa29fc01c40278032001400e80eb0016000c01a80c50026007c0108415118e00a4011806f114602cc01c4023874a081c33e823709d240e2010c00b0ef201d4a2d814e803f10541bf9381071a03a43c1842f13260cb41238bfb006d004e40788a3082a0dfc0099381003e03a473b842f2356011c9bd867d0985001600c8003006a1054062801d01d6002c0028013003e014473b401f8e6610541bf8783235a00dc1968823085e00c2009c733118e007c08e898b002651fa00fc12d2355001600c8003006a1054062801d01d6002c002801f05b60b6401188c7004240e4014920b28b61dac2c7921c8043000c011801d01d6002c0108075029d008e00180c5000a007c16082d9003200d420a838d204200860018019006a1de4a2d8415103a20a41d9401f800603140028019006a105400f8021205e008c3c1883520320e7406140238032000c01a8415018a) (q (ReplayFast.packedGroup 3 0x3ac00089eb000e00340828243001e005c00180a506ea0d9c364865880230004002801d01d6002c43187cc801b0014001801d01d6002c00840098f56001c001800f002e0004121801500a9001e00b80050006007407588a3101e001c3dd915d001220e40068013039e27f2009c017101e001400e80eb0026110421d82fb07f60734527802d1735004e00b800311460074075801300090036118800480130fdc1a881cf039a00b4198818f0011001e0008003002e203c00e80eb00160014006800700de51fc3e68f97003211a407281350cb60fd4021823a8033000c00b88a31369001e00b880f000e001400e80eb0016) (ReplayFast.packedGroup 2 0x1d01d6002c0028001000608e40a84003800600d4003800d083200740758005001600040a885ed16021a1473b40078006228c01a40018002001c00680090036012c006805c80130004003800d0012001400e80eb01ca00443c7800f24da0112007c005003a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok40062 : (runProg 6 (evenMask 217) (s40062,get4 s40062 0) p40062).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1.H4 := by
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
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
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
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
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
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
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
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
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
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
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
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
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
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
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
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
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
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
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
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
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
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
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
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1436 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1478 := (m.upC 28 0 [24, 12] (by decide))
  have Z1480 := (m.upC 28 0 [20, 12] (by decide))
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
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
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
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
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
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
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
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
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
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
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
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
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
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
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
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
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
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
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
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2901 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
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
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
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
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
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
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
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
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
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
  have Z3902 := (m.poolC true [13] [16, 32] 0 1 (by decide))
  have Z3915 := (m.poolC true [21] [16, 32] 1 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3981 := (m.poolC true [7, 14] [16] 0 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4013 := (m.poolC true [7, 37] [16] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4025 := (m.poolC true [7, 42] [16] 0 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4101 := (m.poolC true [11, 47] [16] 0 0 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4145 := (m.poolC true [13, 31] [16] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4169 := (m.poolC true [13, 47] [16] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4209 := (m.poolC true [14, 31] [16] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4233 := (m.poolC true [14, 47] [16] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4333 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4349 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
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
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4571 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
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
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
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
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5919 := (m.poolC false [34] [12, 60] 1 0 (by decide))
  have Z5922 := (m.poolC false [39] [12, 60] 0 1 (by decide))
  have Z5939 := (m.poolC false [54] [12, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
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
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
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
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6113 := (m.poolC false [6, 17] [12] 0 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6115 := (m.poolC false [6, 17] [60] 0 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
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
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 57] [12] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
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
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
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
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6401 := (m.poolC false [18, 23] [12] 0 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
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
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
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
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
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
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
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
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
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
  have Z7096 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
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
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 57, 58] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  intro h16 h20 h39 h79 h80 h88 h103 h120 h124 h128
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u84 := (R u20 Z989 20)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have u60 := (R u124 Z3052 124)
  have u64 := (R u128 Z3264 128)
  have u127 := (R u128 (R u124 (R u120 Z3295 120) 124) 128)
  have u126 := (R u128 (R u124 (R u120 Z3301 120) 124) 128)
  have u112 := (R u128 (R u124 (R u120 Z3307 120) 124) 128)
  have u96 := (R u128 (R u124 (R u120 Z3308 120) 124) 128)
  have good : Claims4 f s40062 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3018,Z6723,(R u1 Z3 1)⟩,⟨(R u16 Z584 16),(R Z4031 u112 112),(R Z7645 u88 88),(R u16 Z584 16)⟩,⟨(R u20 Z1415 20),Z5022,(R u20 Z1415 20),(R u20 Z1415 20)⟩,⟨Z2170,Z5996,Z2170,Z2170⟩⟩,⟨⟨Z141,Z3352,Z6996,Z141⟩,⟨(R u49 (R u1 Z849 1) 49),(R (R Z4235 u79 79) u112 112),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u93 Z1590 93),(R (R Z5224 u79 79) u96 96),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u124 Z2278 124),Z6152,(R u124 Z2278 124),(R u124 Z2278 124)⟩⟩,⟨⟨(R u39 Z309 39),Z3594,Z7284,(R u39 Z309 39)⟩,⟨(R u93 Z1083 93),(R (R Z4551 u96 96) u127 127),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1837,(R Z5457 u96 96),Z1837,Z1837⟩,⟨(R u113 Z2506 113),Z6378,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z486,Z3765,Z7526,Z486⟩,⟨(R u93 Z1286 93),(R Z4833 u112 112),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z1973,(R Z5675 u112 112),Z1973,Z1973⟩,⟨(R u120 Z2666 120),Z6536,(R u120 Z2666 120),(R u120 Z2666 120)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u128 (R u124 Z3085 124) 128),(R Z6806 u88 88),(R u65 Z26 65)⟩,⟨(R Z617 u80 80),Z4096,(R Z7680 u88 88),(R Z617 u80 80)⟩,⟨(R u29 Z1473 29),(R Z5066 u79 79),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨Z2197,Z6032,Z2197,Z2197⟩⟩,⟨⟨(R Z192 u84 84),Z3422,Z7088,(R Z192 u84 84)⟩,⟨(R Z932 u84 84),Z4343,(R Z932 u84 84),(R Z932 u84 84)⟩,⟨Z1724,(R (R Z5247 u79 79) u96 96),Z1724,Z1724⟩,⟨(R u109 Z2316 109),Z6198,(R u109 Z2316 109),(R u109 Z2316 109)⟩⟩,⟨⟨(R u16 Z358 16),Z3644,Z7343,(R u16 Z358 16)⟩,⟨Z1121,Z4652,Z1121,Z1121⟩,⟨Z1856,(R (R Z5501 u112 112) u126 126),Z1856,Z1856⟩,⟨(R u49 Z2523 49),Z6418,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z507,Z3823,Z7548,Z507⟩,⟨Z1332,(R Z4889 u112 112),Z1332,Z1332⟩,⟨(R u39 Z2003 39),(R Z5732 u96 96),(R u39 Z2003 39),(R u39 Z2003 39)⟩,⟨(R u120 Z2764 120),Z6574,(R u120 Z2764 120),(R u120 Z2764 120)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u45 (R u29 Z3115 29) 45),Z6831,(R u1 Z45 1)⟩,⟨(R Z721 u80 80),Z4156,Z7718,(R Z721 u80 80)⟩,⟨(R u93 Z1493 93),(R Z5133 u112 112),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨Z2224,Z6074,Z2224,Z2224⟩⟩,⟨⟨Z261,Z3471,Z7137,Z261⟩,⟨(R u20 Z991 20),Z4430,(R u20 Z991 20),(R u20 Z991 20)⟩,⟨Z1762,(R (R Z5272 u79 79) u112 112),Z1762,Z1762⟩,⟨(R u45 Z2333 45),(R Z6246 u88 88),(R u45 Z2333 45),(R u45 Z2333 45)⟩⟩,⟨⟨Z383,Z3688,Z7390,Z383⟩,⟨Z1161,(R Z4746 u112 112),Z1161,Z1161⟩,⟨(R u45 (R u39 Z1873 39) 45),Z5552,(R u45 (R u39 Z1873 39) 45),(R u45 (R u39 Z1873 39) 45)⟩,⟨(R u113 Z2556 113),(R Z6456 u88 88),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z537,Z3876,Z7578,Z537⟩,⟨Z1358,(R Z4927 u79 79),Z1358,Z1358⟩,⟨(R (R Z2078 u103 103) u112 112),(R (R Z5782 u112 112) u127 127),(R (R Z2078 u103 103) u112 112),(R (R Z2078 u103 103) u112 112)⟩,⟨(R u120 Z2872 120),Z6610,(R u120 Z2872 120),(R u120 Z2872 120)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3317,Z6921,(R u1 Z99 1)⟩,⟨(R u16 Z789 16),(R Z4207 u79 79),Z7769,(R u16 Z789 16)⟩,⟨(R u29 Z1509 29),(R Z5178 u112 112),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨Z2249,Z6120,Z2249,Z2249⟩⟩,⟨⟨Z285,Z3543,(R Z7215 u88 88),Z285⟩,⟨(R u20 Z1007 20),(R Z4519 u96 96),(R u20 Z1007 20),(R u20 Z1007 20)⟩,⟨Z1821,(R (R (R Z5306 u79 79) u112 112) u127 127),Z1821,Z1821⟩,⟨(R u45 Z2394 45),Z6280,(R u45 Z2394 45),(R u45 Z2394 45)⟩⟩,⟨⟨Z455,Z3727,(R Z7506 u88 88),Z455⟩,⟨(R u20 Z1202 20),(R (R Z4782 u79 79) u126 126),(R u20 Z1202 20),(R u20 Z1202 20)⟩,⟨Z1947,Z5610,Z1947,Z1947⟩,⟨(R u113 Z2603 113),(R Z6488 u88 88),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z567,(R Z3981 u79 79),Z7612,Z567⟩,⟨Z1388,Z4985,Z1388,Z1388⟩,⟨Z2140,Z5960,Z2140,Z2140⟩,⟨Z2952,Z6656,Z2952,Z2952⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),(R u124 Z3029 124),Z6737,(R u1 Z8 1)⟩,⟨Z599,Z4052,(R Z7653 u88 88),Z599⟩,⟨(R u20 Z1421 20),Z5036,(R u20 Z1421 20),(R u20 Z1421 20)⟩,⟨Z2177,Z6004,Z2177,Z2177⟩⟩,⟨⟨Z163,Z3372,Z7022,Z163⟩,⟨(R u113 (R u65 Z875 65) 113),(R (R Z4248 u79 79) u126 126),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R Z1628 u64 64),(R Z5229 u79 79),(R Z1628 u64 64),(R Z1628 u64 64)⟩,⟨(R u124 Z2288 124),Z6164,(R u124 Z2288 124),(R u124 Z2288 124)⟩⟩,⟨⟨Z321,Z3614,Z7311,Z321⟩,⟨Z1099,Z4563,Z1099,Z1099⟩,⟨Z1844,(R (R Z5463 u96 96) u127 127),Z1844,Z1844⟩,⟨(R u113 Z2510 113),Z6386,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z492,Z3773,Z7531,Z492⟩,⟨(R u93 Z1299 93),(R Z4850 u96 96),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u39 Z1978 39),(R (R Z5700 u112 112) u126 126),(R u39 Z1978 39),(R u39 Z1978 39)⟩,⟨(R u113 Z2713 113),Z6544,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R u128 (R u124 Z3089 124) 128),Z6811,(R u65 Z30 65)⟩,⟨(R u109 (R u93 Z654 93) 109),(R Z4104 u112 112),Z7691,(R u109 (R u93 Z654 93) 109)⟩,⟨(R u29 Z1478 29),(R (R Z5072 u79 79) u127 127),(R u29 Z1478 29),(R u29 Z1478 29)⟩,⟨Z2205,Z6048,Z2205,Z2205⟩⟩,⟨⟨(R u1 Z200 1),Z3452,Z7093,(R u1 Z200 1)⟩,⟨(R u20 Z941 20),(R Z4350 u112 112),(R u20 Z941 20),(R u20 Z941 20)⟩,⟨Z1734,(R (R Z5253 u79 79) u112 112),Z1734,Z1734⟩,⟨(R u109 Z2320 109),Z6206,(R u109 Z2320 109),(R u109 Z2320 109)⟩⟩,⟨⟨Z363,Z3651,Z7355,Z363⟩,⟨Z1141,(R Z4675 u112 112),Z1141,Z1141⟩,⟨Z1860,(R Z5521 u96 96),Z1860,Z1860⟩,⟨(R u49 Z2527 49),Z6426,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z512,Z3848,Z7554,Z512⟩,⟨Z1341,Z4906,Z1341,Z1341⟩,⟨(R u39 Z2034 39),(R (R Z5738 u96 96) u112 112),(R u39 Z2034 39),(R u39 Z2034 39)⟩,⟨(R Z2785 u126 126),Z6582,(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3176,Z6840,(R u65 Z65 65)⟩,⟨Z750,(R Z4170 u112 112),Z7735,Z750⟩,⟨(R u93 Z1497 93),(R Z5142 u96 96),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨Z2235,Z6084,Z2235,Z2235⟩⟩,⟨⟨Z266,Z3503,Z7145,Z266⟩,⟨(R u20 Z995 20),(R Z4451 u112 112),(R u20 Z995 20),(R u20 Z995 20)⟩,⟨Z1789,(R Z5279 u79 79),Z1789,Z1789⟩,⟨(R u45 Z2337 45),Z6254,(R u45 Z2337 45),(R u45 Z2337 45)⟩⟩,⟨⟨(R Z401 u80 80),Z3704,Z7492,(R Z401 u80 80)⟩,⟨Z1172,(R Z4757 u96 96),Z1172,Z1172⟩,⟨(R Z1920 u103 103),(R Z5572 u112 112),(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨Z2575,(R Z6464 u88 88),Z2575,Z2575⟩⟩,⟨⟨Z547,Z3880,Z7582,Z547⟩,⟨Z1368,(R (R Z4932 u79 79) u112 112),Z1368,Z1368⟩,⟨(R u45 Z2090 45),(R (R Z5810 u112 112) u127 127),(R u45 Z2090 45),(R u45 Z2090 45)⟩,⟨(R u128 (R u120 Z2880 120) 128),Z6618,(R u128 (R u120 Z2880 120) 128),(R u128 (R u120 Z2880 120) 128)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3321,Z6951,(R u1 Z104 1)⟩,⟨(R u16 Z793 16),(R (R Z4212 u79 79) u96 96),Z7777,(R u16 Z793 16)⟩,⟨(R u93 Z1534 93),(R Z5209 u79 79),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨Z2257,Z6128,Z2257,Z2257⟩⟩,⟨⟨Z289,Z3563,(R Z7233 u88 88),Z289⟩,⟨(R u20 Z1015 20),(R Z4528 u96 96),(R u20 Z1015 20),(R u20 Z1015 20)⟩,⟨Z1825,(R Z5426 u112 112),Z1825,Z1825⟩,⟨(R u45 Z2398 45),Z6352,(R u45 Z2398 45),(R u45 Z2398 45)⟩⟩,⟨⟨Z465,Z3733,(R Z7510 u88 88),Z465⟩,⟨(R u20 Z1207 20),(R Z4802 u96 96),(R u20 Z1207 20),(R u20 Z1207 20)⟩,⟨Z1951,(R Z5620 u112 112),Z1951,Z1951⟩,⟨(R u113 Z2613 113),Z6500,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R u16 Z571 16),Z3991,Z7625,(R u16 Z571 16)⟩,⟨Z1396,Z4996,Z1396,Z1396⟩,⟨Z2150,Z5968,Z2150,Z2150⟩,⟨(R Z2967 u60 60),Z6664,(R Z2967 u60 60),(R Z2967 u60 60)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3041,Z6757,(R u1 Z18 1)⟩,⟨Z606,Z4063,(R Z7660 u88 88),Z606⟩,⟨(R Z1436 u60 60),(R (R Z5050 u112 112) u127 127),(R Z1436 u60 60),(R Z1436 u60 60)⟩,⟨Z2182,Z6012,Z2182,Z2182⟩⟩,⟨⟨Z178,Z3378,Z7058,Z178⟩,⟨Z900,Z4318,Z900,Z900⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5235 u79 79),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u45 Z2301 45),Z6182,(R u45 Z2301 45),(R u45 Z2301 45)⟩⟩,⟨⟨(R (R Z348 u79 79) u103 103),Z3620,Z7315,(R (R Z348 u79 79) u103 103)⟩,⟨Z1108,(R Z4571 u112 112),Z1108,Z1108⟩,⟨Z1848,Z5474,Z1848,Z1848⟩,⟨(R u113 Z2514 113),(R Z6402 u88 88),(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z499,Z3795,Z7535,Z499⟩,⟨Z1316,(R (R Z4857 u96 96) u126 126),Z1316,Z1316⟩,⟨(R u39 Z1984 39),(R Z5711 u96 96),(R u39 Z1984 39),(R u39 Z1984 39)⟩,⟨Z2742,Z6552,Z2742,Z2742⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R u124 Z3093 124),(R Z6819 u88 88),(R u1 Z36 1)⟩,⟨(R u16 Z682 16),Z4130,Z7698,(R u16 Z682 16)⟩,⟨(R u93 Z1485 93),(R Z5097 u112 112),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨Z2211,(R Z6056 u88 88),Z2211,Z2211⟩⟩,⟨⟨(R u65 Z226 65),Z3460,(R Z7107 u88 88),(R u65 Z226 65)⟩,⟨Z979,(R Z4378 u96 96),Z979,Z979⟩,⟨Z1750,(R (R Z5261 u79 79) u96 96),Z1750,Z1750⟩,⟨(R u109 Z2324 109),Z6214,(R u109 Z2324 109),(R u109 Z2324 109)⟩⟩,⟨⟨(R u16 Z367 16),Z3672,Z7362,(R u16 Z367 16)⟩,⟨(R Z1145 u88 88),(R (R Z4704 u112 112) u126 126),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z1864,(R Z5533 u96 96),Z1864,Z1864⟩,⟨(R u49 Z2532 49),Z6434,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z519,Z3856,(R Z7568 u88 88),Z519⟩,⟨Z1348,Z4914,Z1348,Z1348⟩,⟨Z2041,(R (R (R Z5746 u96 96) u112 112) u127 127),Z2041,Z2041⟩,⟨(R u39 Z2807 39),Z6590,(R u39 Z2807 39),(R u39 Z2807 39)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z3182 u64 64),Z6849,(R u65 Z69 65)⟩,⟨(R u16 Z781 16),(R Z4194 u79 79),Z7742,(R u16 Z781 16)⟩,⟨(R u29 Z1501 29),Z5148,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨Z2239,Z6102,Z2239,Z2239⟩⟩,⟨⟨Z270,Z3521,Z7158,Z270⟩,⟨(R u20 Z999 20),Z4474,(R u20 Z999 20),(R u20 Z999 20)⟩,⟨(R Z1812 u103 103),(R Z5292 u79 79),(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u109 Z2362 109),Z6262,(R u109 Z2362 109),(R u109 Z2362 109)⟩⟩,⟨⟨(R (R Z405 u80 80) u88 88),Z3710,Z7496,(R (R Z405 u80 80) u88 88)⟩,⟨Z1192,(R Z4771 u79 79),Z1192,Z1192⟩,⟨Z1934,(R Z5598 u96 96),Z1934,Z1934⟩,⟨(R u49 Z2579 49),(R Z6472 u88 88),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R Z559 u79 79),Z3884,Z7590,(R Z559 u79 79)⟩,⟨Z1376,Z4957,Z1376,Z1376⟩,⟨(R u109 Z2116 109),(R (R Z5855 u112 112) u126 126),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R u49 Z2895 49),Z6630,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3326,Z6956,(R u65 Z118 65)⟩,⟨(R u16 Z797 16),(R Z4219 u79 79),Z7810,(R u16 Z797 16)⟩,⟨(R u29 Z1556 29),(R Z5213 u79 79),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R Z2266 u60 60),Z6136,(R Z2266 u60 60),(R Z2266 u60 60)⟩⟩,⟨⟨Z294,Z3570,Z7245,Z294⟩,⟨(R u29 Z1051 29),(R (R Z4533 u96 96) u112 112),(R u29 Z1051 29),(R u29 Z1051 29)⟩,⟨Z1829,Z5436,Z1829,Z1829⟩,⟨(R Z2456 u64 64),Z6360,(R Z2456 u64 64),(R Z2456 u64 64)⟩⟩,⟨⟨Z475,Z3739,Z7515,Z475⟩,⟨Z1215,Z4814,Z1215,Z1215⟩,⟨Z1961,(R Z5653 u96 96),Z1961,Z1961⟩,⟨(R u113 Z2617 113),Z6510,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u16 Z576 16),(R Z4007 u96 96),(R Z7636 u88 88),(R u16 Z576 16)⟩,⟨Z1407,(R Z5005 u96 96),Z1407,Z1407⟩,⟨Z2156,Z5980,Z2156,Z2156⟩,⟨(R u124 Z2986 124),Z6678,(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u124 Z3081 124),Z6798,(R u65 Z22 65)⟩,⟨(R Z613 u80 80),Z4087,(R Z7669 u88 88),(R Z613 u80 80)⟩,⟨(R u124 Z1455 124),(R Z5061 u79 79),(R u124 Z1455 124),(R u124 Z1455 124)⟩,⟨Z2186,Z6020,Z2186,Z2186⟩⟩,⟨⟨(R Z188 u84 84),Z3412,Z7084,(R Z188 u84 84)⟩,⟨Z927,Z4330,Z927,Z927⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5240 u79 79),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u45 Z2312 45),Z6190,(R u45 Z2312 45),(R u45 Z2312 45)⟩⟩,⟨⟨(R (R Z352 u79 79) u103 103),Z3637,(R Z7332 u88 88),(R (R Z352 u79 79) u103 103)⟩,⟨Z1117,(R Z4602 u112 112),Z1117,Z1117⟩,⟨Z1852,(R Z5480 u127 127),Z1852,Z1852⟩,⟨(R u113 Z2518 113),Z6410,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z503,Z3811,Z7540,Z503⟩,⟨Z1327,Z4869,Z1327,Z1327⟩,⟨(R u39 Z1996 39),(R Z5719 u96 96),(R u39 Z1996 39),(R u39 Z1996 39)⟩,⟨(R Z2755 u56 56),Z6560,(R Z2755 u56 56),(R Z2755 u56 56)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R u128 (R u124 Z3097 124) 128),(R Z6823 u88 88),(R u1 Z40 1)⟩,⟨Z715,(R Z4145 u96 96),Z7703,Z715⟩,⟨(R u93 Z1489 93),(R Z5116 u96 96),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨Z2215,Z6066,Z2215,Z2215⟩⟩,⟨⟨Z244,Z3465,Z7120,Z244⟩,⟨(R Z985 u84 84),Z4422,(R Z985 u84 84),(R Z985 u84 84)⟩,⟨Z1756,(R (R (R Z5267 u79 79) u96 96) u127 127),Z1756,Z1756⟩,⟨Z2329,Z6224,Z2329,Z2329⟩⟩,⟨⟨(R u16 Z371 16),Z3680,Z7370,(R u16 Z371 16)⟩,⟨Z1149,(R Z4740 u96 96),Z1149,Z1149⟩,⟨Z1868,(R (R Z5540 u96 96) u126 126),Z1868,Z1868⟩,⟨(R u113 Z2552 113),Z6444,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z531,Z3868,(R Z7572 u88 88),Z531⟩,⟨Z1354,(R Z4923 u79 79),Z1354,Z1354⟩,⟨(R u120 Z2068 120),Z5768,(R u120 Z2068 120),(R u120 Z2068 120)⟩,⟨(R u120 Z2867 120),Z6602,(R u120 Z2867 120),(R u120 Z2867 120)⟩⟩⟩,⟨⟨⟨Z88,(R Z3232 u64 64),Z6863,Z88⟩,⟨(R u16 Z785 16),(R Z4202 u79 79),Z7754,(R u16 Z785 16)⟩,⟨(R u29 Z1505 29),(R Z5160 u112 112),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨Z2243,Z6114,Z2243,Z2243⟩⟩,⟨⟨Z277,Z3533,Z7206,Z277⟩,⟨(R u20 Z1003 20),(R Z4514 u96 96),(R u20 Z1003 20),(R u20 Z1003 20)⟩,⟨(R Z1817 u103 103),(R (R Z5298 u79 79) u112 112),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u45 (R u39 Z2384 39) 45),Z6270,(R u45 (R u39 Z2384 39) 45),(R u45 (R u39 Z2384 39) 45)⟩⟩,⟨⟨(R u65 Z434 65),Z3719,(R Z7502 u88 88),(R u65 Z434 65)⟩,⟨(R Z1197 u88 88),(R Z4775 u79 79),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z1941,(R (R Z5603 u96 96) u112 112),Z1941,Z1941⟩,⟨(R u49 Z2589 49),(R Z6480 u88 88),(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨(R Z563 u79 79),Z3915,Z7598,(R Z563 u79 79)⟩,⟨Z1383,Z4970,Z1383,Z1383⟩,⟨Z2133,Z5922,Z2133,Z2133⟩,⟨(R u113 Z2927 113),Z6638,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3335,Z6987,(R u65 Z128 65)⟩,⟨(R u16 Z803 16),(R Z4231 u79 79),Z7835,(R u16 Z803 16)⟩,⟨(R u29 Z1566 29),(R (R Z5220 u79 79) u126 126),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u124 Z2271 124),Z6144,(R u124 Z2271 124),(R u124 Z2271 124)⟩⟩,⟨⟨Z298,Z3585,Z7259,Z298⟩,⟨(R u93 Z1070 93),(R (R Z4546 u96 96) u126 126),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1833,(R Z5443 u96 96),Z1833,Z1833⟩,⟨(R u49 Z2495 49),Z6368,(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨Z481,Z3759,Z7522,Z481⟩,⟨(R u29 Z1255 29),Z4819,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z1967,(R (R Z5658 u96 96) u112 112),Z1967,Z1967⟩,⟨(R u124 (R u120 Z2659 120) 124),Z6518,(R u124 (R u120 Z2659 120) 124),(R u124 (R u120 Z2659 120) 124)⟩⟩,⟨⟨Z580,Z4023,(R Z7640 u88 88),Z580⟩,⟨Z1411,(R (R Z5011 u96 96) u127 127),Z1411,Z1411⟩,⟨Z2160,Z5988,Z2160,Z2160⟩,⟨Z2999,Z6690,Z2999,Z2999⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z3021 u60 60),Z6725,(R u1 Z4 1)⟩,⟨Z593,(R Z4032 u112 112),(R Z7646 u88 88),Z593⟩,⟨Z1416,Z5023,Z1416,Z1416⟩,⟨Z2171,Z5998,Z2171,Z2171⟩⟩,⟨⟨(R u20 Z158 20),Z3353,Z7003,(R u20 Z158 20)⟩,⟨(R u49 (R u1 Z850 1) 49),(R (R Z4236 u79 79) u112 112),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R (R (R Z1604 u79 79) u96 96) u127 127),(R Z5225 u79 79),(R (R (R Z1604 u79 79) u96 96) u127 127),(R (R (R Z1604 u79 79) u96 96) u127 127)⟩,⟨(R u124 Z2282 124),Z6154,(R u124 Z2282 124),(R u124 Z2282 124)⟩⟩,⟨⟨(R u39 Z310 39),Z3595,Z7285,(R u39 Z310 39)⟩,⟨Z1095,Z4553,Z1095,Z1095⟩,⟨Z1838,(R Z5458 u96 96),Z1838,Z1838⟩,⟨(R u113 Z2507 113),Z6380,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z488,Z3767,Z7527,Z488⟩,⟨(R u93 Z1287 93),(R Z4838 u96 96),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z1974,(R Z5688 u112 112),Z1974,Z1974⟩,⟨(R u124 (R u120 Z2671 120) 124),Z6538,(R u124 (R u120 Z2671 120) 124),(R u124 (R u120 Z2671 120) 124)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u124 Z3086 124),Z6807,(R u65 Z27 65)⟩,⟨Z618,(R Z4101 u112 112),Z7688,Z618⟩,⟨(R u29 Z1474 29),(R Z5067 u79 79),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨Z2198,Z6034,Z2198,Z2198⟩⟩,⟨⟨(R Z193 u84 84),Z3424,Z7089,(R Z193 u84 84)⟩,⟨(R Z933 u84 84),Z4344,(R Z933 u84 84),(R Z933 u84 84)⟩,⟨Z1729,(R Z5249 u79 79),Z1729,Z1729⟩,⟨(R u109 Z2317 109),Z6200,(R u109 Z2317 109),(R u109 Z2317 109)⟩⟩,⟨⟨Z360,Z3645,Z7344,Z360⟩,⟨Z1131,(R Z4655 u112 112),Z1131,Z1131⟩,⟨Z1857,(R (R Z5502 u112 112) u127 127),Z1857,Z1857⟩,⟨(R u49 Z2524 49),Z6420,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z508,Z3830,Z7549,Z508⟩,⟨Z1333,(R (R Z4896 u112 112) u126 126),Z1333,Z1333⟩,⟨Z2030,(R (R Z5733 u96 96) u112 112),Z2030,Z2030⟩,⟨(R u120 Z2772 120),Z6576,(R u120 Z2772 120),(R u120 Z2772 120)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R u45 (R u29 Z3121 29) 45),Z6832,(R u65 Z62 65)⟩,⟨Z722,Z4164,Z7725,Z722⟩,⟨(R u93 Z1494 93),(R Z5138 u96 96),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨Z2229,Z6078,Z2229,Z2229⟩⟩,⟨⟨Z262,Z3472,Z7138,Z262⟩,⟨(R u20 Z992 20),Z4434,(R u20 Z992 20),(R u20 Z992 20)⟩,⟨Z1763,(R (R Z5275 u79 79) u126 126),Z1763,Z1763⟩,⟨(R u45 Z2334 45),(R Z6248 u88 88),(R u45 Z2334 45),(R u45 Z2334 45)⟩⟩,⟨⟨Z386,Z3691,(R Z7489 u88 88),Z386⟩,⟨Z1167,(R Z4751 u79 79),Z1167,Z1167⟩,⟨(R u45 (R u39 Z1886 39) 45),Z5553,(R u45 (R u39 Z1886 39) 45),(R u45 (R u39 Z1886 39) 45)⟩,⟨(R u113 Z2557 113),(R Z6458 u88 88),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z541,Z3877,Z7579,Z541⟩,⟨Z1359,(R Z4928 u79 79),Z1359,Z1359⟩,⟨Z2083,(R Z5797 u112 112),Z2083,Z2083⟩,⟨(R u128 (R u120 Z2874 120) 128),Z6612,(R u128 (R u120 Z2874 120) 128),(R u128 (R u120 Z2874 120) 128)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3318,(R Z6947 u88 88),(R u1 Z100 1)⟩,⟨(R u16 Z790 16),(R (R Z4209 u79 79) u96 96),Z7770,(R u16 Z790 16)⟩,⟨(R u29 Z1510 29),(R (R Z5185 u112 112) u126 126),(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨Z2251,(R Z6122 u88 88),Z2251,Z2251⟩⟩,⟨⟨Z286,Z3547,(R Z7227 u88 88),Z286⟩,⟨(R u20 Z1008 20),(R Z4520 u96 96),(R u20 Z1008 20),(R u20 Z1008 20)⟩,⟨Z1822,(R (R (R Z5312 u79 79) u126 126) u127 127),Z1822,Z1822⟩,⟨(R u45 Z2395 45),Z6284,(R u45 Z2395 45),(R u45 Z2395 45)⟩⟩,⟨⟨Z459,Z3729,(R Z7507 u88 88),Z459⟩,⟨Z1203,(R (R Z4783 u79 79) u127 127),Z1203,Z1203⟩,⟨Z1948,Z5611,Z1948,Z1948⟩,⟨(R u113 Z2604 113),Z6494,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z568,(R Z3982 u79 79),Z7614,Z568⟩,⟨Z1392,(R Z4986 u112 112),Z1392,Z1392⟩,⟨Z2144,Z5962,Z2144,Z2144⟩,⟨Z2953,Z6658,Z2953,Z2953⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R u124 Z3033 124),Z6741,(R u1 Z9 1)⟩,⟨Z600,(R Z4054 u79 79),(R Z7654 u88 88),Z600⟩,⟨(R u20 Z1424 20),(R Z5037 u112 112),(R u20 Z1424 20),(R u20 Z1424 20)⟩,⟨Z2178,Z6006,Z2178,Z2178⟩⟩,⟨⟨Z172,Z3373,Z7029,Z172⟩,⟨(R u113 (R u65 Z876 65) 113),(R (R Z4251 u79 79) u127 127),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1659,(R (R Z5230 u79 79) u112 112),Z1659,Z1659⟩,⟨(R Z2290 u112 112),Z6170,(R Z2290 u112 112),(R Z2290 u112 112)⟩⟩,⟨⟨Z329,Z3615,Z7312,Z329⟩,⟨Z1101,Z4566,Z1101,Z1101⟩,⟨Z1845,Z5464,Z1845,Z1845⟩,⟨(R u113 Z2511 113),Z6392,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z496,Z3774,Z7532,Z496⟩,⟨Z1307,(R Z4852 u96 96),Z1307,Z1307⟩,⟨(R u39 Z1980 39),(R (R Z5701 u112 112) u127 127),(R u39 Z1980 39),(R u39 Z1980 39)⟩,⟨(R u113 Z2719 113),Z6546,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u128 (R u124 Z3090 124) 128),Z6812,(R u65 Z32 65)⟩,⟨(R u109 (R u93 Z663 93) 109),(R Z4122 u79 79),Z7692,(R u109 (R u93 Z663 93) 109)⟩,⟨(R u29 Z1480 29),(R Z5091 u96 96),(R u29 Z1480 29),(R u29 Z1480 29)⟩,⟨Z2207,Z6050,Z2207,Z2207⟩⟩,⟨⟨(R u1 Z201 1),Z3454,Z7096,(R u1 Z201 1)⟩,⟨(R u20 Z942 20),(R Z4351 u112 112),(R u20 Z942 20),(R u20 Z942 20)⟩,⟨Z1735,(R (R Z5256 u79 79) u126 126),Z1735,Z1735⟩,⟨(R u109 Z2321 109),Z6208,(R u109 Z2321 109),(R u109 Z2321 109)⟩⟩,⟨⟨(R u16 Z364 16),Z3652,Z7356,(R u16 Z364 16)⟩,⟨(R Z1142 u88 88),(R Z4676 u112 112),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z1861,Z5526,Z1861,Z1861⟩,⟨(R u49 Z2528 49),Z6428,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z513,Z3850,Z7559,Z513⟩,⟨Z1344,Z4907,Z1344,Z1344⟩,⟨(R u39 Z2035 39),(R (R Z5741 u96 96) u126 126),(R u39 Z2035 39),(R u39 Z2035 39)⟩,⟨Z2787,Z6584,Z2787,Z2787⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z3179 u64 64),Z6841,(R u65 Z66 65)⟩,⟨(R u16 Z778 16),(R Z4171 u112 112),Z7736,(R u16 Z778 16)⟩,⟨(R u93 Z1498 93),(R (R Z5143 u96 96) u112 112),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨Z2236,Z6086,Z2236,Z2236⟩⟩,⟨⟨Z267,Z3506,Z7146,Z267⟩,⟨(R u20 Z996 20),(R Z4452 u112 112),(R u20 Z996 20),(R u20 Z996 20)⟩,⟨Z1799,(R (R Z5280 u79 79) u112 112),Z1799,Z1799⟩,⟨(R u45 Z2338 45),Z6256,(R u45 Z2338 45),(R u45 Z2338 45)⟩⟩,⟨⟨(R Z402 u88 88),Z3706,Z7493,(R Z402 u88 88)⟩,⟨Z1174,(R Z4763 u112 112),Z1174,Z1174⟩,⟨Z1924,(R (R Z5579 u112 112) u126 126),Z1924,Z1924⟩,⟨(R u49 Z2576 49),(R Z6466 u88 88),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z548,Z3881,Z7583,Z548⟩,⟨Z1369,(R (R Z4935 u79 79) u126 126),Z1369,Z1369⟩,⟨Z2107,(R Z5838 u112 112),Z2107,Z2107⟩,⟨(R u128 (R u120 Z2883 120) 128),Z6620,(R u128 (R u120 Z2883 120) 128),(R u128 (R u120 Z2883 120) 128)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3323,Z6952,(R u65 Z115 65)⟩,⟨(R u16 Z794 16),(R Z4215 u79 79),Z7782,(R u16 Z794 16)⟩,⟨(R (R Z1552 u96 96) u126 126),(R Z5210 u79 79),(R (R Z1552 u96 96) u126 126),(R (R Z1552 u96 96) u126 126)⟩,⟨Z2260,Z6130,Z2260,Z2260⟩⟩,⟨⟨Z290,Z3564,(R Z7235 u88 88),Z290⟩,⟨Z1042,(R Z4530 u96 96),Z1042,Z1042⟩,⟨Z1826,(R Z5432 u96 96),Z1826,Z1826⟩,⟨(R (R (R (R Z2433 u79 79) u103 103) u112 112) u127 127),(R Z6354 u88 88),(R (R (R (R Z2433 u79 79) u103 103) u112 112) u127 127),(R (R (R (R Z2433 u79 79) u103 103) u112 112) u127 127)⟩⟩,⟨⟨Z466,Z3735,Z7512,Z466⟩,⟨Z1209,Z4803,Z1209,Z1209⟩,⟨Z1954,(R Z5633 u112 112),Z1954,Z1954⟩,⟨(R u113 Z2614 113),Z6502,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u16 Z572 16),Z3998,(R Z7633 u88 88),(R u16 Z572 16)⟩,⟨Z1400,(R Z4997 u112 112),Z1400,Z1400⟩,⟨Z2151,Z5974,Z2151,Z2151⟩,⟨(R Z2970 u60 60),Z6668,(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z3051 u127 127),(R Z6794 u88 88),(R u65 Z19 65)⟩,⟨Z607,(R Z4078 u96 96),(R Z7661 u88 88),Z607⟩,⟨Z1442,(R Z5058 u79 79),Z1442,Z1442⟩,⟨Z2183,Z6014,Z2183,Z2183⟩⟩,⟨⟨Z180,Z3382,Z7059,Z180⟩,⟨Z901,(R Z4326 u96 96),Z901,Z901⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5236 u79 79) u96 96),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u45 Z2302 45),Z6184,(R u45 Z2302 45),(R u45 Z2302 45)⟩⟩,⟨⟨(R Z349 u103 103),Z3632,Z7316,(R Z349 u103 103)⟩,⟨Z1111,(R Z4572 u112 112),Z1111,Z1111⟩,⟨Z1849,Z5475,Z1849,Z1849⟩,⟨(R u113 Z2515 113),(R Z6404 u88 88),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z500,Z3797,Z7536,Z500⟩,⟨Z1321,(R (R Z4858 u96 96) u127 127),Z1321,Z1321⟩,⟨(R u39 Z1987 39),(R (R Z5712 u96 96) u112 112),(R u39 Z1987 39),(R u39 Z1987 39)⟩,⟨Z2751,Z6554,Z2751,Z2751⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u124 Z3094 124),(R Z6820 u88 88),(R u1 Z37 1)⟩,⟨Z688,Z4132,Z7699,Z688⟩,⟨(R u93 Z1486 93),(R Z5104 u96 96),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨Z2212,Z6058,Z2212,Z2212⟩⟩,⟨⟨(R u65 Z227 65),Z3462,(R Z7108 u88 88),(R u65 Z227 65)⟩,⟨Z980,Z4382,Z980,Z980⟩,⟨Z1751,(R (R Z5262 u79 79) u96 96),Z1751,Z1751⟩,⟨(R u109 Z2325 109),Z6218,(R u109 Z2325 109),(R u109 Z2325 109)⟩⟩,⟨⟨(R u16 Z368 16),Z3674,Z7363,(R u16 Z368 16)⟩,⟨Z1146,(R (R Z4707 u112 112) u127 127),Z1146,Z1146⟩,⟨Z1865,(R Z5535 u96 96),Z1865,Z1865⟩,⟨(R u113 Z2549 113),Z6436,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z522,Z3857,(R Z7569 u88 88),Z522⟩,⟨Z1349,Z4915,Z1349,Z1349⟩,⟨Z2045,(R (R (R Z5752 u96 96) u126 126) u127 127),Z2045,Z2045⟩,⟨(R u120 Z2817 120),Z6592,(R u120 Z2817 120),(R u120 Z2817 120)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3183,Z6850,(R u65 Z70 65)⟩,⟨(R u16 Z782 16),(R Z4195 u79 79),Z7748,(R u16 Z782 16)⟩,⟨(R u29 Z1502 29),Z5151,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨Z2240,Z6106,Z2240,Z2240⟩⟩,⟨⟨Z273,Z3525,Z7165,Z273⟩,⟨(R u20 Z1000 20),(R Z4494 u112 112),(R u20 Z1000 20),(R u20 Z1000 20)⟩,⟨(R Z1813 u103 103),(R (R Z5293 u79 79) u112 112),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u109 Z2364 109),Z6264,(R u109 Z2364 109),(R u109 Z2364 109)⟩⟩,⟨⟨Z406,Z3713,Z7497,Z406⟩,⟨Z1193,(R Z4772 u79 79),Z1193,Z1193⟩,⟨Z1936,(R Z5599 u96 96),Z1936,Z1936⟩,⟨(R u49 Z2586 49),(R Z6474 u88 88),(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨(R Z560 u79 79),Z3885,Z7591,(R Z560 u79 79)⟩,⟨Z1380,Z4960,Z1380,Z1380⟩,⟨(R u109 Z2121 109),(R (R Z5856 u112 112) u127 127),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u49 Z2901 49),Z6632,(R u49 Z2901 49),(R u49 Z2901 49)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3327,(R Z6971 u88 88),(R u65 Z125 65)⟩,⟨(R u16 Z798 16),(R Z4220 u79 79),Z7818,(R u16 Z798 16)⟩,⟨(R u29 Z1557 29),(R Z5215 u79 79),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R Z2267 u60 60),Z6138,(R Z2267 u60 60),(R Z2267 u60 60)⟩⟩,⟨⟨Z295,Z3572,Z7248,Z295⟩,⟨(R u29 Z1056 29),(R (R Z4534 u96 96) u112 112),(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨Z1830,Z5437,Z1830,Z1830⟩,⟨(R u49 Z2490 49),Z6362,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨Z478,Z3741,Z7516,Z478⟩,⟨(R u20 Z1218 20),(R Z4815 u96 96),(R u20 Z1218 20),(R u20 Z1218 20)⟩,⟨Z1962,(R Z5654 u96 96),Z1962,Z1962⟩,⟨Z2626,Z6512,Z2626,Z2626⟩⟩,⟨⟨(R u16 Z577 16),(R Z4008 u96 96),(R Z7637 u88 88),(R u16 Z577 16)⟩,⟨Z1408,(R Z5006 u96 96),Z1408,Z1408⟩,⟨Z2157,(R Z5982 u88 88),Z2157,Z2157⟩,⟨(R u124 Z2987 124),Z6680,(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u124 Z3082 124),Z6799,(R u65 Z23 65)⟩,⟨(R Z614 u80 80),Z4088,(R Z7673 u88 88),(R Z614 u80 80)⟩,⟨(R (R Z1460 u84 84) u96 96),(R (R Z5062 u79 79) u96 96),(R (R Z1460 u84 84) u96 96),(R (R Z1460 u84 84) u96 96)⟩,⟨Z2187,Z6022,Z2187,Z2187⟩⟩,⟨⟨Z189,Z3413,Z7085,Z189⟩,⟨Z929,Z4333,Z929,Z929⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5242 u79 79) u112 112),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u109 Z2313 109),Z6192,(R u109 Z2313 109),(R u109 Z2313 109)⟩⟩,⟨⟨Z353,Z3639,(R Z7334 u88 88),Z353⟩,⟨Z1118,(R Z4603 u112 112),Z1118,Z1118⟩,⟨Z1853,Z5488,Z1853,Z1853⟩,⟨(R u113 Z2519 113),Z6412,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z504,Z3813,Z7543,Z504⟩,⟨Z1328,Z4870,Z1328,Z1328⟩,⟨(R u39 Z1998 39),(R (R Z5720 u96 96) u112 112),(R u39 Z1998 39),(R u39 Z1998 39)⟩,⟨(R Z2756 u56 56),Z6564,(R Z2756 u56 56),(R Z2756 u56 56)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R u124 Z3098 124),(R Z6826 u88 88),(R u1 Z41 1)⟩,⟨(R Z718 u80 80),(R Z4146 u96 96),Z7705,(R Z718 u80 80)⟩,⟨(R u93 Z1490 93),Z5117,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨Z2217,Z6068,Z2217,Z2217⟩⟩,⟨⟨Z247,Z3467,Z7128,Z247⟩,⟨(R Z986 u84 84),(R Z4426 u96 96),(R Z986 u84 84),(R Z986 u84 84)⟩,⟨Z1759,(R Z5268 u79 79),Z1759,Z1759⟩,⟨(R u45 Z2330 45),Z6238,(R u45 Z2330 45),(R u45 Z2330 45)⟩⟩,⟨⟨Z372,Z3682,Z7371,Z372⟩,⟨Z1154,Z4742,Z1154,Z1154⟩,⟨Z1869,(R (R Z5541 u96 96) u127 127),Z1869,Z1869⟩,⟨(R u113 Z2553 113),(R Z6450 u88 88),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z533,Z3873,(R Z7574 u88 88),Z533⟩,⟨Z1355,(R Z4924 u79 79),Z1355,Z1355⟩,⟨Z2069,(R Z5769 u112 112),Z2069,Z2069⟩,⟨(R u128 (R u120 Z2868 120) 128),Z6604,(R u128 (R u120 Z2868 120) 128),(R u128 (R u120 Z2868 120) 128)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z3234 u64 64),Z6869,(R u1 Z90 1)⟩,⟨(R u16 Z786 16),(R Z4203 u79 79),Z7760,(R u16 Z786 16)⟩,⟨(R u29 Z1506 29),(R Z5163 u126 126),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨Z2244,Z6115,Z2244,Z2244⟩⟩,⟨⟨Z281,Z3538,Z7207,Z281⟩,⟨(R u20 Z1004 20),(R Z4515 u96 96),(R u20 Z1004 20),(R u20 Z1004 20)⟩,⟨Z1818,(R (R Z5301 u79 79) u126 126),Z1818,Z1818⟩,⟨(R u45 Z2385 45),Z6272,(R u45 Z2385 45),(R u45 Z2385 45)⟩⟩,⟨⟨(R u65 Z440 65),Z3722,(R Z7503 u88 88),(R u65 Z440 65)⟩,⟨(R Z1198 u88 88),(R Z4777 u79 79),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z1943,(R (R Z5606 u96 96) u126 126),Z1943,Z1943⟩,⟨(R u49 Z2590 49),(R Z6482 u88 88),(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R Z564 u79 79),Z3975,Z7600,(R Z564 u79 79)⟩,⟨Z1384,(R Z4974 u112 112),Z1384,Z1384⟩,⟨Z2136,Z5939,Z2136,Z2136⟩,⟨(R u113 Z2933 113),Z6644,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3337,Z6992,(R u65 Z129 65)⟩,⟨Z830,(R Z4232 u79 79),Z7844,Z830⟩,⟨(R u29 Z1567 29),(R (R Z5221 u79 79) u127 127),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨Z2272,Z6146,Z2272,Z2272⟩⟩,⟨⟨Z299,Z3589,Z7272,Z299⟩,⟨(R u93 Z1076 93),(R (R Z4547 u96 96) u126 126),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1834,(R Z5449 u112 112),Z1834,Z1834⟩,⟨(R u49 Z2496 49),Z6370,(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨Z482,Z3762,Z7523,Z482⟩,⟨(R u29 Z1261 29),(R Z4821 u112 112),(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨Z1969,(R (R Z5661 u96 96) u126 126),Z1969,Z1969⟩,⟨(R u120 Z2660 120),Z6520,(R u120 Z2660 120),(R u120 Z2660 120)⟩⟩,⟨⟨Z581,Z4025,(R Z7641 u88 88),Z581⟩,⟨Z1412,Z5014,Z1412,Z1412⟩,⟨Z2161,Z5990,Z2161,Z2161⟩,⟨Z3011,Z6694,Z3011,Z3011⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z3023 u60 60),Z6732,(R u1 Z5 1)⟩,⟨Z594,(R Z4047 u127 127),(R Z7647 u88 88),Z594⟩,⟨(R u20 Z1418 20),(R Z5024 u112 112),(R u20 Z1418 20),(R u20 Z1418 20)⟩,⟨Z2175,Z6000,Z2175,Z2175⟩⟩,⟨⟨(R u20 Z160 20),Z3355,Z7016,(R u20 Z160 20)⟩,⟨(R u113 (R u65 Z866 65) 113),(R (R Z4246 u79 79) u126 126),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u16 Z1612 16),(R Z5226 u79 79),(R u16 Z1612 16),(R u16 Z1612 16)⟩,⟨Z2283,Z6156,Z2283,Z2283⟩⟩,⟨⟨(R u39 Z318 39),Z3596,(R Z7308 u88 88),(R u39 Z318 39)⟩,⟨Z1096,Z4554,Z1096,Z1096⟩,⟨Z1839,(R (R Z5459 u96 96) u112 112),Z1839,Z1839⟩,⟨(R u113 Z2508 113),Z6382,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z489,Z3769,Z7528,Z489⟩,⟨(R u93 Z1292 93),(R Z4844 u112 112),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z1975,(R Z5693 u112 112),Z1975,Z1975⟩,⟨(R u49 Z2682 49),Z6540,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u124 Z3087 124),Z6808,(R u65 Z28 65)⟩,⟨(R u45 (R u29 Z628 29) 45),(R Z4102 u112 112),Z7689,(R u45 (R u29 Z628 29) 45)⟩,⟨(R u29 Z1475 29),(R (R Z5068 u79 79) u112 112),(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨Z2199,Z6036,Z2199,Z2199⟩⟩,⟨⟨Z194,Z3427,Z7091,Z194⟩,⟨Z934,Z4348,Z934,Z934⟩,⟨Z1730,(R Z5251 u79 79),Z1730,Z1730⟩,⟨(R u109 Z2318 109),Z6202,(R u109 Z2318 109),(R u109 Z2318 109)⟩⟩,⟨⟨(R u16 Z361 16),Z3647,Z7345,(R u16 Z361 16)⟩,⟨Z1138,(R Z4656 u112 112),Z1138,Z1138⟩,⟨Z1858,(R Z5510 u96 96),Z1858,Z1858⟩,⟨(R u49 Z2525 49),Z6422,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z509,Z3842,Z7552,Z509⟩,⟨Z1335,(R (R Z4897 u112 112) u127 127),Z1335,Z1335⟩,⟨(R u39 Z2031 39),(R (R Z5736 u96 96) u126 126),(R u39 Z2031 39),(R u39 Z2031 39)⟩,⟨(R u120 Z2773 120),Z6578,(R u120 Z2773 120),(R u120 Z2773 120)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u109 (R u93 Z3150 93) 109),Z6833,(R u65 Z63 65)⟩,⟨(R u16 Z729 16),Z4168,Z7733,(R u16 Z729 16)⟩,⟨(R u93 Z1495 93),(R Z5139 u96 96),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨Z2232,Z6080,Z2232,Z2232⟩⟩,⟨⟨Z263,Z3491,Z7139,Z263⟩,⟨(R u20 Z993 20),Z4442,(R u20 Z993 20),(R u20 Z993 20)⟩,⟨Z1765,(R (R Z5276 u79 79) u127 127),Z1765,Z1765⟩,⟨(R u45 Z2335 45),Z6250,(R u45 Z2335 45),(R u45 Z2335 45)⟩⟩,⟨⟨Z392,Z3696,Z7490,Z392⟩,⟨Z1169,Z4753,Z1169,Z1169⟩,⟨(R u109 Z1905 109),(R Z5554 u112 112),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u113 Z2558 113),(R Z6460 u88 88),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z542,Z3878,Z7580,Z542⟩,⟨Z1360,(R Z4930 u79 79),Z1360,Z1360⟩,⟨(R u45 Z2084 45),(R Z5802 u112 112),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u128 (R u120 Z2877 120) 128),Z6614,(R u128 (R u120 Z2877 120) 128),(R u128 (R u120 Z2877 120) 128)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3319,Z6948,(R u1 Z101 1)⟩,⟨(R u16 Z791 16),(R (R Z4210 u79 79) u96 96),Z7774,(R u16 Z791 16)⟩,⟨(R u93 Z1531 93),(R (R Z5186 u112 112) u127 127),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨Z2253,(R Z6124 u88 88),Z2253,Z2253⟩⟩,⟨⟨Z287,Z3551,(R Z7231 u88 88),Z287⟩,⟨(R u20 Z1009 20),(R Z4526 u96 96),(R u20 Z1009 20),(R u20 Z1009 20)⟩,⟨Z1823,(R Z5420 u96 96),Z1823,Z1823⟩,⟨(R u45 (R u39 Z2396 39) 45),Z6288,(R u45 (R u39 Z2396 39) 45),(R u45 (R u39 Z2396 39) 45)⟩⟩,⟨⟨Z460,Z3730,(R Z7508 u88 88),Z460⟩,⟨Z1204,Z4799,Z1204,Z1204⟩,⟨Z1949,(R Z5612 u112 112),Z1949,Z1949⟩,⟨(R u113 Z2605 113),Z6496,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z569,(R Z3983 u79 79),Z7618,Z569⟩,⟨Z1394,(R Z4991 u96 96),Z1394,Z1394⟩,⟨Z2145,Z5964,Z2145,Z2145⟩,⟨Z2964,Z6660,Z2964,Z2964⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R u124 Z3034 124),Z6742,(R u1 Z11 1)⟩,⟨Z601,(R Z4055 u79 79),(R Z7655 u88 88),Z601⟩,⟨(R u20 Z1427 20),(R Z5042 u112 112),(R u20 Z1427 20),(R u20 Z1427 20)⟩,⟨Z2179,Z6008,Z2179,Z2179⟩⟩,⟨⟨Z174,Z3375,Z7039,Z174⟩,⟨Z883,Z4314,Z883,Z883⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5233 u79 79) u126 126),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u45 Z2298 45),Z6178,(R u45 Z2298 45),(R u45 Z2298 45)⟩⟩,⟨⟨Z332,Z3617,Z7313,Z332⟩,⟨Z1102,Z4568,Z1102,Z1102⟩,⟨Z1846,Z5467,Z1846,Z1846⟩,⟨(R u113 Z2512 113),Z6394,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z497,Z3793,Z7533,Z497⟩,⟨Z1310,(R Z4853 u96 96),Z1310,Z1310⟩,⟨(R u39 Z1982 39),(R Z5708 u96 96),(R u39 Z1982 39),(R u39 Z1982 39)⟩,⟨Z2731,Z6548,Z2731,Z2731⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R u128 (R u124 Z3091 124) 128),Z6815,(R u65 Z34 65)⟩,⟨(R u109 (R u93 Z664 93) 109),(R Z4123 u79 79),Z7694,(R u109 (R u93 Z664 93) 109)⟩,⟨(R u29 Z1483 29),Z5093,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨Z2209,Z6052,Z2209,Z2209⟩⟩,⟨⟨(R u1 Z206 1),Z3456,Z7100,(R u1 Z206 1)⟩,⟨(R u20 Z945 20),(R Z4352 u112 112),(R u20 Z945 20),(R u20 Z945 20)⟩,⟨Z1736,(R (R Z5258 u79 79) u96 96),Z1736,Z1736⟩,⟨(R u109 Z2322 109),Z6210,(R u109 Z2322 109),(R u109 Z2322 109)⟩⟩,⟨⟨Z365,Z3654,Z7357,Z365⟩,⟨(R Z1143 u88 88),(R (R Z4702 u112 112) u126 126),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z1862,(R Z5527 u112 112),Z1862,Z1862⟩,⟨(R u49 Z2529 49),Z6430,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z517,Z3854,Z7562,Z517⟩,⟨Z1345,(R Z4910 u96 96),Z1345,Z1345⟩,⟨(R u39 Z2037 39),(R (R Z5742 u96 96) u127 127),(R u39 Z2037 39),(R u39 Z2037 39)⟩,⟨(R u39 Z2801 39),Z6586,(R u39 Z2801 39),(R u39 Z2801 39)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z3180 u64 64),Z6842,(R u65 Z67 65)⟩,⟨(R u16 Z779 16),(R Z4172 u112 112),Z7738,(R u16 Z779 16)⟩,⟨(R u93 Z1499 93),(R (R Z5146 u96 96) u126 126),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨Z2237,Z6088,Z2237,Z2237⟩⟩,⟨⟨Z268,Z3510,Z7152,Z268⟩,⟨(R u20 Z997 20),(R Z4467 u127 127),(R u20 Z997 20),(R u20 Z997 20)⟩,⟨Z1800,(R (R Z5283 u79 79) u126 126),Z1800,Z1800⟩,⟨(R u45 Z2339 45),Z6258,(R u45 Z2339 45),(R u45 Z2339 45)⟩⟩,⟨⟨(R (R Z403 u80 80) u88 88),Z3707,Z7494,(R (R Z403 u80 80) u88 88)⟩,⟨Z1186,(R Z4769 u79 79),Z1186,Z1186⟩,⟨Z1925,(R (R Z5580 u112 112) u127 127),Z1925,Z1925⟩,⟨(R u49 Z2577 49),(R Z6468 u88 88),(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨Z554,Z3882,Z7588,Z554⟩,⟨Z1370,(R (R Z4936 u79 79) u127 127),Z1370,Z1370⟩,⟨(R u109 Z2110 109),(R (R Z5845 u112 112) u126 126),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R u120 (R Z2889 u88 88) 120),Z6622,(R u120 (R Z2889 u88 88) 120),(R u120 (R Z2889 u88 88) 120)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3324,Z6953,(R u65 Z116 65)⟩,⟨(R u16 Z795 16),(R Z4216 u79 79),Z7789,(R u16 Z795 16)⟩,⟨(R u29 Z1554 29),(R (R Z5211 u79 79) u96 96),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R Z2263 u60 60),Z6132,(R Z2263 u60 60),(R Z2263 u60 60)⟩⟩,⟨⟨Z291,Z3566,Z7241,Z291⟩,⟨(R u29 Z1044 29),(R Z4531 u96 96),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1827,Z5433,Z1827,Z1827⟩,⟨(R u16 Z2442 16),(R Z6356 u88 88),(R u16 Z2442 16),(R u16 Z2442 16)⟩⟩,⟨⟨Z471,Z3737,Z7513,Z471⟩,⟨(R u20 Z1212 20),Z4804,(R u20 Z1212 20),(R u20 Z1212 20)⟩,⟨Z1956,(R (R Z5645 u112 112) u126 126),Z1956,Z1956⟩,⟨(R u113 Z2615 113),Z6504,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z574,Z3999,(R Z7634 u88 88),Z574⟩,⟨Z1403,(R Z5002 u96 96),Z1403,Z1403⟩,⟨Z2152,Z5976,Z2152,Z2152⟩,⟨(R u124 Z2975 124),Z6674,(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R u128 (R u124 Z3079 124) 128),Z6795,(R u65 Z20 65)⟩,⟨Z611,(R Z4079 u96 96),(R Z7667 u88 88),Z611⟩,⟨(R u124 Z1443 124),(R Z5059 u79 79),(R u124 Z1443 124),(R u124 Z1443 124)⟩,⟨Z2184,Z6016,Z2184,Z2184⟩⟩,⟨⟨Z182,Z3385,Z7082,Z182⟩,⟨Z908,(R Z4327 u96 96),Z908,Z908⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5237 u79 79),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u45 Z2303 45),(R Z6186 u88 88),(R u45 Z2303 45),(R u45 Z2303 45)⟩⟩,⟨⟨(R (R Z350 u79 79) u103 103),Z3633,Z7317,(R (R Z350 u79 79) u103 103)⟩,⟨Z1114,Z4593,Z1114,Z1114⟩,⟨Z1850,(R Z5476 u112 112),Z1850,Z1850⟩,⟨(R u113 Z2516 113),Z6406,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z501,Z3799,Z7537,Z501⟩,⟨Z1322,Z4862,Z1322,Z1322⟩,⟨(R u39 Z1989 39),(R (R Z5715 u96 96) u126 126),(R u39 Z1989 39),(R u39 Z1989 39)⟩,⟨Z2752,Z6556,Z2752,Z2752⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u128 (R u124 Z3095 124) 128),(R Z6821 u88 88),(R u1 Z38 1)⟩,⟨Z696,Z4134,Z7700,Z696⟩,⟨(R u93 Z1487 93),(R Z5110 u112 112),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨Z2213,Z6062,Z2213,Z2213⟩⟩,⟨⟨(R u65 Z232 65),Z3463,(R Z7109 u88 88),(R u65 Z232 65)⟩,⟨(R Z983 u84 84),Z4386,(R Z983 u84 84),(R Z983 u84 84)⟩,⟨Z1753,(R (R (R Z5263 u79 79) u96 96) u112 112),Z1753,Z1753⟩,⟨(R u109 Z2326 109),Z6220,(R u109 Z2326 109),(R u109 Z2326 109)⟩⟩,⟨⟨Z369,Z3675,Z7364,Z369⟩,⟨(R Z1147 u88 88),(R Z4734 u79 79),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z1866,(R Z5536 u96 96),Z1866,Z1866⟩,⟨(R u113 Z2550 113),Z6438,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z524,Z3861,(R Z7570 u88 88),Z524⟩,⟨Z1350,(R Z4916 u112 112),Z1350,Z1350⟩,⟨Z2048,Z5754,Z2048,Z2048⟩,⟨(R u120 Z2820 120),Z6594,(R u120 Z2820 120),(R u120 Z2820 120)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3228,Z6856,(R u65 Z71 65)⟩,⟨(R u16 Z783 16),(R Z4196 u79 79),Z7749,(R u16 Z783 16)⟩,⟨(R u29 Z1503 29),(R Z5152 u112 112),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨Z2241,Z6108,Z2241,Z2241⟩⟩,⟨⟨Z275,Z3528,(R Z7203 u88 88),Z275⟩,⟨(R u20 Z1001 20),(R Z4495 u112 112),(R u20 Z1001 20),(R u20 Z1001 20)⟩,⟨(R Z1814 u103 103),(R (R Z5296 u79 79) u126 126),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R (R Z2381 u112 112) u126 126),Z6266,(R (R Z2381 u112 112) u126 126),(R (R Z2381 u112 112) u126 126)⟩⟩,⟨⟨(R u1 Z408 1),Z3715,Z7498,(R u1 Z408 1)⟩,⟨(R Z1195 u88 88),(R (R Z4773 u79 79) u96 96),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z1937,(R Z5601 u96 96),Z1937,Z1937⟩,⟨(R u49 Z2587 49),(R Z6476 u88 88),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R Z561 u79 79),Z3886,Z7592,(R Z561 u79 79)⟩,⟨Z1381,(R Z4961 u112 112),Z1381,Z1381⟩,⟨(R u109 Z2122 109),(R (R (R Z5868 u112 112) u126 126) u127 127),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u49 Z2907 49),Z6634,(R u49 Z2907 49),(R u49 Z2907 49)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3328,(R Z6974 u88 88),(R u65 Z126 65)⟩,⟨(R u16 Z799 16),(R Z4227 u79 79),Z7820,(R u16 Z799 16)⟩,⟨(R u29 Z1564 29),(R Z5216 u79 79),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R Z2268 u60 60),Z6140,(R Z2268 u60 60),(R Z2268 u60 60)⟩⟩,⟨⟨Z296,Z3574,Z7251,Z296⟩,⟨(R u29 Z1057 29),(R (R Z4535 u96 96) u112 112),(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨Z1831,(R Z5438 u112 112),Z1831,Z1831⟩,⟨(R u49 Z2492 49),Z6364,(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨Z479,Z3756,Z7517,Z479⟩,⟨(R Z1225 u56 56),Z4816,(R Z1225 u56 56),(R Z1225 u56 56)⟩,⟨Z1963,(R Z5656 u96 96),Z1963,Z1963⟩,⟨Z2628,Z6514,Z2628,Z2628⟩⟩,⟨⟨(R u16 Z578 16),Z4013,(R Z7638 u88 88),(R u16 Z578 16)⟩,⟨Z1409,(R (R Z5007 u96 96) u112 112),Z1409,Z1409⟩,⟨Z2158,(R Z5984 u88 88),Z2158,Z2158⟩,⟨(R u124 Z2988 124),Z6682,(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u128 (R u124 Z3083 124) 128),Z6801,(R u65 Z24 65)⟩,⟨Z615,Z4094,(R Z7674 u88 88),Z615⟩,⟨(R u29 Z1470 29),(R Z5063 u79 79),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨Z2188,Z6024,Z2188,Z2188⟩⟩,⟨⟨(R Z190 u84 84),Z3417,Z7086,(R Z190 u84 84)⟩,⟨(R Z930 u84 84),Z4334,(R Z930 u84 84),(R Z930 u84 84)⟩,⟨Z1712,(R (R Z5245 u79 79) u126 126),Z1712,Z1712⟩,⟨(R u109 Z2314 109),Z6194,(R u109 Z2314 109),(R u109 Z2314 109)⟩⟩,⟨⟨(R u16 Z355 16),Z3641,(R Z7335 u88 88),(R u16 Z355 16)⟩,⟨Z1119,(R Z4604 u112 112),Z1119,Z1119⟩,⟨Z1854,(R Z5489 u112 112),Z1854,Z1854⟩,⟨(R u113 Z2521 113),Z6414,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z505,Z3816,Z7544,Z505⟩,⟨Z1329,(R Z4871 u112 112),Z1329,Z1329⟩,⟨(R u39 Z1999 39),(R (R Z5723 u96 96) u126 126),(R u39 Z1999 39),(R u39 Z1999 39)⟩,⟨(R Z2757 u56 56),Z6570,(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R u124 Z3102 124),Z6829,(R u1 Z42 1)⟩,⟨(R Z719 u80 80),(R Z4147 u96 96),Z7706,(R Z719 u80 80)⟩,⟨(R u93 Z1491 93),(R Z5122 u112 112),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨Z2220,Z6070,Z2220,Z2220⟩⟩,⟨⟨Z255,Z3469,Z7131,Z255⟩,⟨Z988,(R Z4427 u96 96),Z988,Z988⟩,⟨Z1760,(R Z5270 u79 79),Z1760,Z1760⟩,⟨(R u45 Z2331 45),Z6242,(R u45 Z2331 45),(R u45 Z2331 45)⟩⟩,⟨⟨(R u16 Z373 16),Z3683,Z7377,(R u16 Z373 16)⟩,⟨Z1155,Z4744,Z1155,Z1155⟩,⟨Z1870,Z5542,Z1870,Z1870⟩,⟨(R u113 Z2554 113),(R Z6452 u88 88),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z534,Z3874,(R Z7575 u88 88),Z534⟩,⟨Z1356,(R Z4925 u79 79),Z1356,Z1356⟩,⟨(R u120 Z2072 120),(R Z5774 u112 112),(R u120 Z2072 120),(R u120 Z2072 120)⟩,⟨(R u120 Z2869 120),Z6606,(R u120 Z2869 120),(R u120 Z2869 120)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z3235 u64 64),Z6876,(R u1 Z91 1)⟩,⟨(R u16 Z787 16),(R Z4204 u79 79),Z7761,(R u16 Z787 16)⟩,⟨(R u29 Z1507 29),(R Z5173 u112 112),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨Z2246,Z6116,Z2246,Z2246⟩⟩,⟨⟨Z282,Z3540,Z7209,Z282⟩,⟨(R u20 Z1005 20),(R Z4516 u96 96),(R u20 Z1005 20),(R u20 Z1005 20)⟩,⟨Z1819,(R (R Z5302 u79 79) u127 127),Z1819,Z1819⟩,⟨(R u45 Z2386 45),Z6274,(R u45 Z2386 45),(R u45 Z2386 45)⟩⟩,⟨⟨(R u65 Z441 65),Z3725,(R Z7504 u88 88),(R u65 Z441 65)⟩,⟨(R Z1199 u88 88),(R Z4778 u79 79),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z1945,(R (R Z5607 u96 96) u127 127),Z1945,Z1945⟩,⟨(R u49 Z2591 49),(R Z6484 u88 88),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z565,Z3978,Z7605,Z565⟩,⟨Z1385,(R Z4980 u96 96),Z1385,Z1385⟩,⟨Z2138,Z5954,Z2138,Z2138⟩,⟨Z2942,Z6648,Z2942,Z2942⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3339,Z6994,(R u65 Z130 65)⟩,⟨(R u49 (R u1 Z840 1) 49),(R (R Z4233 u79 79) u112 112),Z7846,(R u49 (R u1 Z840 1) 49)⟩,⟨(R u29 Z1568 29),(R Z5222 u79 79),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u124 Z2276 124),Z6148,(R u124 Z2276 124),(R u124 Z2276 124)⟩⟩,⟨⟨Z300,Z3591,Z7275,Z300⟩,⟨(R u93 Z1077 93),(R (R Z4548 u96 96) u126 126),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1835,(R Z5454 u96 96),Z1835,Z1835⟩,⟨(R u49 Z2499 49),Z6374,(R u49 Z2499 49),(R u49 Z2499 49)⟩⟩,⟨⟨Z483,Z3763,Z7524,Z483⟩,⟨Z1278,(R Z4827 u96 96),Z1278,Z1278⟩,⟨Z1971,Z5666,Z1971,Z1971⟩,⟨(R u124 Z2662 124),Z6524,(R u124 Z2662 124),(R u124 Z2662 124)⟩⟩,⟨⟨(R u16 Z582 16),Z4027,(R Z7643 u88 88),(R u16 Z582 16)⟩,⟨Z1413,Z5015,Z1413,Z1413⟩,⟨Z2162,Z5992,Z2162,Z2162⟩,⟨Z3012,(R Z6719 u88 88),Z3012,Z3012⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R u124 Z3028 124),(R Z6736 u88 88),(R u1 Z6 1)⟩,⟨Z595,Z4050,(R Z7652 u88 88),Z595⟩,⟨Z1419,(R Z5027 u126 126),Z1419,Z1419⟩,⟨Z2176,Z6002,Z2176,Z2176⟩⟩,⟨⟨(R u20 Z161 20),Z3359,Z7017,(R u20 Z161 20)⟩,⟨(R u113 (R u65 Z872 65) 113),(R (R Z4247 u79 79) u126 126),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u16 Z1623 16),(R Z5228 u79 79),(R u16 Z1623 16),(R u16 Z1623 16)⟩,⟨(R u124 Z2284 124),Z6162,(R u124 Z2284 124),(R u124 Z2284 124)⟩⟩,⟨⟨(R u39 Z320 39),Z3613,Z7310,(R u39 Z320 39)⟩,⟨Z1098,Z4556,Z1098,Z1098⟩,⟨Z1840,(R (R Z5462 u96 96) u126 126),Z1840,Z1840⟩,⟨(R u113 Z2509 113),Z6384,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z491,Z3771,Z7529,Z491⟩,⟨(R u93 Z1293 93),(R Z4849 u96 96),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z1976,(R Z5697 u127 127),Z1976,Z1976⟩,⟨(R u113 Z2708 113),Z6542,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R u124 Z3088 124),Z6810,(R u65 Z29 65)⟩,⟨(R u45 (R u29 Z634 29) 45),(R Z4103 u112 112),Z7690,(R u45 (R u29 Z634 29) 45)⟩,⟨(R u29 Z1477 29),(R (R Z5071 u79 79) u126 126),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨Z2204,Z6046,Z2204,Z2204⟩⟩,⟨⟨(R u1 Z195 1),Z3430,Z7092,(R u1 Z195 1)⟩,⟨Z936,(R Z4349 u112 112),Z936,Z936⟩,⟨Z1733,(R Z5252 u79 79),Z1733,Z1733⟩,⟨(R u109 Z2319 109),Z6204,(R u109 Z2319 109),(R u109 Z2319 109)⟩⟩,⟨⟨(R u16 Z362 16),Z3649,Z7353,(R u16 Z362 16)⟩,⟨Z1140,(R Z4671 u127 127),Z1140,Z1140⟩,⟨Z1859,(R Z5516 u112 112),Z1859,Z1859⟩,⟨(R u49 Z2526 49),Z6424,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z511,Z3843,Z7553,Z511⟩,⟨Z1336,(R Z4904 u79 79),Z1336,Z1336⟩,⟨(R u39 Z2032 39),(R (R Z5737 u96 96) u127 127),(R u39 Z2032 39),(R u39 Z2032 39)⟩,⟨(R u120 Z2776 120),Z6580,(R u120 Z2776 120),(R u120 Z2776 120)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R u109 (R u93 Z3151 93) 109),Z6839,(R u65 Z64 65)⟩,⟨(R u16 Z730 16),(R Z4169 u112 112),Z7734,(R u16 Z730 16)⟩,⟨(R u93 Z1496 93),(R Z5141 u96 96),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨Z2233,Z6082,Z2233,Z2233⟩⟩,⟨⟨Z265,Z3495,Z7140,Z265⟩,⟨(R u20 Z994 20),(R Z4450 u112 112),(R u20 Z994 20),(R u20 Z994 20)⟩,⟨(R u39 Z1770 39),(R Z5278 u79 79),(R u39 Z1770 39),(R u39 Z1770 39)⟩,⟨(R u45 Z2336 45),Z6252,(R u45 Z2336 45),(R u45 Z2336 45)⟩⟩,⟨⟨(R (R Z400 u80 80) u88 88),Z3703,Z7491,(R (R Z400 u80 80) u88 88)⟩,⟨Z1170,Z4754,Z1170,Z1170⟩,⟨(R u109 Z1906 109),(R Z5567 u112 112),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2574,(R Z6462 u88 88),Z2574,Z2574⟩⟩,⟨⟨Z546,Z3879,Z7581,Z546⟩,⟨Z1364,(R Z4931 u79 79),Z1364,Z1364⟩,⟨(R u45 Z2089 45),(R (R Z5809 u112 112) u126 126),(R u45 Z2089 45),(R u45 Z2089 45)⟩,⟨(R u120 Z2878 120),Z6616,(R u120 Z2878 120),(R u120 Z2878 120)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3320,Z6950,(R u1 Z103 1)⟩,⟨(R u16 Z792 16),(R (R Z4211 u79 79) u96 96),Z7776,(R u16 Z792 16)⟩,⟨(R u93 Z1532 93),(R Z5208 u79 79),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨Z2255,Z6126,Z2255,Z2255⟩⟩,⟨⟨Z288,Z3553,(R Z7232 u88 88),Z288⟩,⟨(R u20 Z1010 20),(R Z4527 u96 96),(R u20 Z1010 20),(R u20 Z1010 20)⟩,⟨Z1824,Z5422,Z1824,Z1824⟩,⟨(R u45 (R u39 Z2397 39) 45),Z6350,(R u45 (R u39 Z2397 39) 45),(R u45 (R u39 Z2397 39) 45)⟩⟩,⟨⟨Z462,Z3732,(R Z7509 u88 88),Z462⟩,⟨(R u20 Z1206 20),Z4800,(R u20 Z1206 20),(R u20 Z1206 20)⟩,⟨Z1950,Z5618,Z1950,Z1950⟩,⟨(R u113 Z2612 113),Z6498,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R u16 Z570 16),(R Z3984 u79 79),Z7619,(R u16 Z570 16)⟩,⟨Z1395,Z4992,Z1395,Z1395⟩,⟨Z2146,Z5966,Z2146,Z2146⟩,⟨Z2965,Z6662,Z2965,Z2965⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R u124 Z3035 124),Z6753,(R u1 Z12 1)⟩,⟨Z605,(R Z4056 u79 79),(R Z7657 u88 88),Z605⟩,⟨(R u20 Z1430 20),(R (R Z5049 u112 112) u126 126),(R u20 Z1430 20),(R u20 Z1430 20)⟩,⟨Z2180,Z6010,Z2180,Z2180⟩⟩,⟨⟨Z176,Z3376,Z7054,Z176⟩,⟨(R u20 Z894 20),Z4316,(R u20 Z894 20),(R u20 Z894 20)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5234 u79 79) u127 127),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u45 Z2299 45),Z6180,(R u45 Z2299 45),(R u45 Z2299 45)⟩⟩,⟨⟨(R Z347 u79 79),Z3619,Z7314,(R Z347 u79 79)⟩,⟨Z1107,(R Z4570 u112 112),Z1107,Z1107⟩,⟨Z1847,(R Z5468 u112 112),Z1847,Z1847⟩,⟨(R u113 Z2513 113),(R Z6401 u88 88),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z498,Z3794,Z7534,Z498⟩,⟨Z1315,(R (R Z4854 u96 96) u112 112),Z1315,Z1315⟩,⟨(R u39 Z1983 39),(R Z5710 u96 96),(R u39 Z1983 39),(R u39 Z1983 39)⟩,⟨Z2734,Z6550,Z2734,Z2734⟩⟩⟩,⟨⟨⟨Z35,(R u124 Z3092 124),(R Z6818 u88 88),Z35⟩,⟨Z671,(R Z4124 u79 79),Z7697,Z671⟩,⟨(R u93 Z1484 93),Z5096,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨Z2210,(R Z6054 u88 88),Z2210,Z2210⟩⟩,⟨⟨(R u65 Z221 65),Z3458,Z7104,(R u65 Z221 65)⟩,⟨Z962,(R Z4367 u127 127),Z962,Z962⟩,⟨Z1749,(R (R Z5259 u79 79) u96 96),Z1749,Z1749⟩,⟨(R u109 Z2323 109),Z6212,(R u109 Z2323 109),(R u109 Z2323 109)⟩⟩,⟨⟨Z366,Z3671,Z7359,Z366⟩,⟨(R Z1144 u88 88),(R (R Z4703 u112 112) u126 126),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z1863,(R Z5531 u127 127),Z1863,Z1863⟩,⟨(R u49 Z2530 49),Z6432,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z518,Z3855,(R Z7567 u88 88),Z518⟩,⟨Z1347,Z4912,Z1347,Z1347⟩,⟨(R u39 Z2039 39),(R (R (R Z5745 u96 96) u112 112) u126 126),(R u39 Z2039 39),(R u39 Z2039 39)⟩,⟨(R u39 Z2804 39),Z6588,(R u39 Z2804 39),(R u39 Z2804 39)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z3181 u64 64),Z6848,(R u65 Z68 65)⟩,⟨(R u16 Z780 16),(R Z4187 u127 127),Z7741,(R u16 Z780 16)⟩,⟨Z1500,(R (R Z5147 u96 96) u127 127),Z1500,Z1500⟩,⟨Z2238,Z6090,Z2238,Z2238⟩⟩,⟨⟨Z269,Z3512,Z7154,Z269⟩,⟨(R u20 Z998 20),(R Z4470 u96 96),(R u20 Z998 20),(R u20 Z998 20)⟩,⟨Z1811,(R (R Z5284 u79 79) u127 127),Z1811,Z1811⟩,⟨(R u109 Z2360 109),Z6260,(R u109 Z2360 109),(R u109 Z2360 109)⟩⟩,⟨⟨(R (R Z404 u80 80) u88 88),Z3708,Z7495,(R (R Z404 u80 80) u88 88)⟩,⟨Z1187,(R Z4770 u79 79),Z1187,Z1187⟩,⟨Z1930,(R Z5593 u112 112),Z1930,Z1930⟩,⟨(R u49 Z2578 49),(R Z6470 u88 88),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z558,Z3883,Z7589,Z558⟩,⟨Z1374,(R Z4955 u96 96),Z1374,Z1374⟩,⟨(R u109 Z2115 109),(R (R Z5846 u112 112) u127 127),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2893,Z6624,Z2893,Z2893⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3325,Z6954,(R u65 Z117 65)⟩,⟨(R u16 Z796 16),(R Z4218 u79 79),Z7797,(R u16 Z796 16)⟩,⟨(R u29 Z1555 29),(R Z5212 u79 79),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R Z2265 u60 60),Z6134,(R Z2265 u60 60),(R Z2265 u60 60)⟩⟩,⟨⟨Z293,Z3569,Z7243,Z293⟩,⟨(R u29 Z1050 29),(R Z4532 u96 96),(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨Z1828,Z5434,Z1828,Z1828⟩,⟨(R u16 Z2453 16),Z6358,(R u16 Z2453 16),(R u16 Z2453 16)⟩⟩,⟨⟨Z472,Z3738,Z7514,Z472⟩,⟨(R u20 Z1213 20),(R Z4808 u112 112),(R u20 Z1213 20),(R u20 Z1213 20)⟩,⟨Z1960,(R (R Z5646 u112 112) u127 127),Z1960,Z1960⟩,⟨(R u113 Z2616 113),Z6508,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z575,(R Z4006 u96 96),(R Z7635 u88 88),Z575⟩,⟨Z1406,(R Z5003 u96 96),Z1406,Z1406⟩,⟨Z2154,Z5978,Z2154,Z2154⟩,⟨(R u124 Z2976 124),Z6676,(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u124 Z3080 124),Z6797,(R u65 Z21 65)⟩,⟨(R Z612 u80 80),(R Z4080 u96 96),(R Z7668 u88 88),(R Z612 u80 80)⟩,⟨(R u124 Z1449 124),(R Z5060 u79 79),(R u124 Z1449 124),(R u124 Z1449 124)⟩,⟨Z2185,Z6018,Z2185,Z2185⟩⟩,⟨⟨Z185,Z3386,(R Z7083 u88 88),Z185⟩,⟨Z926,(R Z4328 u96 96),Z926,Z926⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5238 u79 79),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u45 Z2306 45),(R Z6188 u88 88),(R u45 Z2306 45),(R u45 Z2306 45)⟩⟩,⟨⟨(R (R Z351 u79 79) u103 103),Z3635,(R Z7320 u88 88),(R (R Z351 u79 79) u103 103)⟩,⟨Z1116,Z4596,Z1116,Z1116⟩,⟨Z1851,(R Z5479 u126 126),Z1851,Z1851⟩,⟨(R u113 Z2517 113),Z6408,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z502,Z3810,Z7539,Z502⟩,⟨Z1323,(R Z4863 u112 112),Z1323,Z1323⟩,⟨(R u39 Z1993 39),(R Z5718 u96 96),(R u39 Z1993 39),(R u39 Z1993 39)⟩,⟨Z2754,Z6558,Z2754,Z2754⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u128 (R u124 Z3096 124) 128),(R Z6822 u88 88),(R u1 Z39 1)⟩,⟨Z714,Z4138,Z7702,Z714⟩,⟨(R u93 Z1488 93),(R Z5114 u127 127),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨Z2214,Z6064,Z2214,Z2214⟩⟩,⟨⟨(R u65 Z233 65),Z3464,(R Z7111 u88 88),(R u65 Z233 65)⟩,⟨(R Z984 u84 84),Z4388,(R Z984 u84 84),(R Z984 u84 84)⟩,⟨Z1755,(R (R (R Z5266 u79 79) u96 96) u126 126),Z1755,Z1755⟩,⟨(R u109 Z2328 109),Z6222,(R u109 Z2328 109),(R u109 Z2328 109)⟩⟩,⟨⟨(R u16 Z370 16),Z3677,Z7365,(R u16 Z370 16)⟩,⟨Z1148,Z4737,Z1148,Z1148⟩,⟨Z1867,(R (R Z5537 u96 96) u112 112),Z1867,Z1867⟩,⟨(R u113 Z2551 113),Z6440,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z529,Z3866,(R Z7571 u88 88),Z529⟩,⟨Z1353,(R Z4922 u79 79),Z1353,Z1353⟩,⟨(R Z2056 u56 56),(R Z5756 u112 112),(R Z2056 u56 56),(R Z2056 u56 56)⟩,⟨(R (R Z2839 u103 103) u127 127),Z6596,(R (R Z2839 u103 103) u127 127),(R (R Z2839 u103 103) u127 127)⟩⟩⟩,⟨⟨⟨Z87,Z3229,Z6857,Z87⟩,⟨(R u16 Z784 16),(R Z4198 u79 79),Z7751,(R u16 Z784 16)⟩,⟨(R u29 Z1504 29),Z5158,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨Z2242,Z6113,Z2242,Z2242⟩⟩,⟨⟨Z276,Z3531,Z7205,Z276⟩,⟨(R u20 Z1002 20),(R Z4496 u112 112),(R u20 Z1002 20),(R u20 Z1002 20)⟩,⟨Z1815,(R (R Z5297 u79 79) u127 127),Z1815,Z1815⟩,⟨(R u45 Z2383 45),Z6268,(R u45 Z2383 45),(R u45 Z2383 45)⟩⟩,⟨⟨(R u1 Z421 1),Z3716,(R Z7501 u88 88),(R u1 Z421 1)⟩,⟨(R Z1196 u88 88),(R Z4774 u79 79),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z1940,(R Z5602 u96 96),Z1940,Z1940⟩,⟨(R u49 Z2588 49),(R Z6478 u88 88),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z562,Z3902,Z7597,Z562⟩,⟨Z1382,(R Z4968 u96 96),Z1382,Z1382⟩,⟨(R u109 Z2128 109),Z5919,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R u113 Z2921 113),Z6636,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3333,(R Z6975 u88 88),(R u65 Z127 65)⟩,⟨(R u16 Z802 16),(R Z4228 u79 79),Z7825,(R u16 Z802 16)⟩,⟨(R u29 Z1565 29),(R (R Z5217 u79 79) u112 112),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨Z2270,Z6142,Z2270,Z2270⟩⟩,⟨⟨Z297,Z3575,Z7252,Z297⟩,⟨Z1065,(R (R Z4536 u96 96) u112 112),Z1065,Z1065⟩,⟨Z1832,(R Z5441 u126 126),Z1832,Z1832⟩,⟨(R u49 Z2494 49),Z6366,(R u49 Z2494 49),(R u49 Z2494 49)⟩⟩,⟨⟨Z480,Z3758,Z7519,Z480⟩,⟨Z1254,Z4817,Z1254,Z1254⟩,⟨Z1966,(R Z5657 u96 96),Z1966,Z1966⟩,⟨(R (R Z2649 u56 56) u60 60),Z6516,(R (R Z2649 u56 56) u60 60),(R (R Z2649 u56 56) u60 60)⟩⟩,⟨⟨Z579,Z4016,(R Z7639 u88 88),Z579⟩,⟨Z1410,(R (R Z5010 u96 96) u126 126),Z1410,Z1410⟩,⟨Z2159,Z5986,Z2159,Z2159⟩,⟨(R Z2997 u126 126),Z6684,(R Z2997 u126 126),(R Z2997 u126 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u128 (R u124 Z3084 124) 128),Z6803,(R u65 Z25 65)⟩,⟨(R Z616 u80 80),Z4095,(R Z7675 u88 88),(R Z616 u80 80)⟩,⟨(R u29 Z1471 29),(R Z5064 u79 79),(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨Z2189,Z6030,Z2189,Z2189⟩⟩,⟨⟨(R Z191 u84 84),Z3420,Z7087,(R Z191 u84 84)⟩,⟨(R Z931 u84 84),Z4336,(R Z931 u84 84),(R Z931 u84 84)⟩,⟨Z1723,(R (R Z5246 u79 79) u127 127),Z1723,Z1723⟩,⟨(R u109 Z2315 109),Z6196,(R u109 Z2315 109),(R u109 Z2315 109)⟩⟩,⟨⟨Z356,Z3642,(R Z7341 u88 88),Z356⟩,⟨Z1120,(R Z4619 u127 127),Z1120,Z1120⟩,⟨Z1855,(R Z5494 u112 112),Z1855,Z1855⟩,⟨Z2522,Z6416,Z2522,Z2522⟩⟩,⟨⟨Z506,Z3817,Z7546,Z506⟩,⟨Z1330,(R Z4884 u112 112),Z1330,Z1330⟩,⟨(R u39 Z2001 39),(R (R Z5724 u96 96) u127 127),(R u39 Z2001 39),(R u39 Z2001 39)⟩,⟨(R u120 Z2763 120),Z6572,(R u120 Z2763 120),(R u120 Z2763 120)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3105,Z6830,(R u1 Z44 1)⟩,⟨(R Z720 u80 80),(R Z4148 u96 96),Z7712,(R Z720 u80 80)⟩,⟨(R u93 Z1492 93),(R Z5127 u96 96),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨Z2223,Z6072,Z2223,Z2223⟩⟩,⟨⟨Z257,Z3470,Z7132,Z257⟩,⟨(R u20 Z990 20),(R Z4428 u96 96),(R u20 Z990 20),(R u20 Z990 20)⟩,⟨Z1761,(R Z5271 u79 79),Z1761,Z1761⟩,⟨(R u45 Z2332 45),Z6244,(R u45 Z2332 45),(R u45 Z2332 45)⟩⟩,⟨⟨Z380,Z3684,Z7383,Z380⟩,⟨Z1158,Z4745,Z1158,Z1158⟩,⟨Z1871,(R Z5546 u112 112),Z1871,Z1871⟩,⟨(R u113 Z2555 113),(R Z6454 u88 88),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z536,Z3875,(R Z7576 u88 88),Z536⟩,⟨Z1357,(R (R Z4926 u79 79) u96 96),Z1357,Z1357⟩,⟨(R u120 Z2075 120),(R (R Z5781 u112 112) u126 126),(R u120 Z2075 120),(R u120 Z2075 120)⟩,⟨(R u128 (R u120 Z2871 120) 128),Z6608,(R u128 (R u120 Z2871 120) 128),(R u128 (R u120 Z2871 120) 128)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3237,Z6887,(R u1 Z92 1)⟩,⟨(R u16 Z788 16),(R Z4206 u79 79),Z7766,(R u16 Z788 16)⟩,⟨(R u29 Z1508 29),(R Z5176 u126 126),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨Z2247,Z6118,Z2247,Z2247⟩⟩,⟨⟨Z284,Z3542,Z7211,Z284⟩,⟨(R u20 Z1006 20),(R Z4518 u96 96),(R u20 Z1006 20),(R u20 Z1006 20)⟩,⟨Z1820,(R (R (R Z5305 u79 79) u112 112) u126 126),Z1820,Z1820⟩,⟨(R u45 (R u39 Z2393 39) 45),Z6278,(R u45 (R u39 Z2393 39) 45),(R u45 (R u39 Z2393 39) 45)⟩⟩,⟨⟨(R u65 Z447 65),Z3726,(R Z7505 u88 88),(R u65 Z447 65)⟩,⟨Z1200,(R (R Z4779 u79 79) u112 112),Z1200,Z1200⟩,⟨Z1946,Z5608,Z1946,Z1946⟩,⟨(R u113 Z2602 113),(R Z6486 u88 88),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u16 Z566 16),Z3980,Z7606,(R u16 Z566 16)⟩,⟨Z1386,Z4981,Z1386,Z1386⟩,⟨Z2139,Z5958,Z2139,Z2139⟩,⟨Z2946,Z6654,Z2946,Z2946⟩⟩⟩,⟨⟨⟨Z139,Z3351,Z6995,Z139⟩,⟨(R u49 (R u1 Z846 1) 49),(R (R Z4234 u79 79) u112 112),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u29 Z1569 29),(R Z5223 u79 79),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨Z2277,Z6150,Z2277,Z2277⟩⟩,⟨⟨Z308,Z3593,Z7278,Z308⟩,⟨(R u93 Z1082 93),(R (R Z4550 u96 96) u127 127),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1836,(R Z5455 u96 96),Z1836,Z1836⟩,⟨(R u49 Z2505 49),Z6376,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z485,Z3764,Z7525,Z485⟩,⟨(R u93 Z1281 93),Z4831,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z1972,(R Z5667 u112 112),Z1972,Z1972⟩,⟨(R u124 (R u120 Z2665 120) 124),Z6534,(R u124 (R u120 Z2665 120) 124),(R u124 (R u120 Z2665 120) 124)⟩⟩,⟨⟨(R u16 Z583 16),(R Z4030 u112 112),(R Z7644 u88 88),(R u16 Z583 16)⟩,⟨Z1414,(R Z5016 u112 112),Z1414,Z1414⟩,⟨Z2166,Z5994,Z2166,Z2166⟩,⟨Z3017,Z6720,Z3017,Z3017⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p40062 ok40062)
