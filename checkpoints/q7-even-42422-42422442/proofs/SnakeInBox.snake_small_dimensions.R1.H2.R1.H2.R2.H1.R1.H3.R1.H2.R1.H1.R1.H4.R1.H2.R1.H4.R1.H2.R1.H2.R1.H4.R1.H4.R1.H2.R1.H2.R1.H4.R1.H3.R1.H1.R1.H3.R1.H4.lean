import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H3_R1_H1_R1_H3_R1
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
private def s32540 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 136905775440055) (lf 8707800028486463782924) (lf 57349)) (node (lf 125356406513796) (lf 783705504496336912) (lf 125356406513796) (lf 125356406513796)) (node (lf 11806208975238779568176) (lf 139650191573046) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 1117015867454554312) (lf 1044920335097200652) (lf 1117015867454554312) (lf 1117015867454554312))) (node (node (lf 110510650499207) (lf 2089087) (lf 9002803831672416895012) (lf 110510650499207)) (node (lf 11142112670088899674126) (lf 918821190502998046) (lf 11142112670088899674126) (lf 11142112670088899674126)) (node (lf 57729796874249) (lf 8265096193911231774748) (lf 57729796874249) (lf 57729796874249)) (node (lf 15101321425) (lf 1044925283906158628) (lf 15101321425) (lf 15101321425))) (node (node (lf 44531361898505) (lf 3326231) (lf 9002947953457562779696) (lf 44531361898505)) (node (lf 93089501971846011145191444) (lf 1117010368419266646) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 16040730827) (lf 9371909855430677545006) (lf 16040730827) (lf 16040730827)) (node (lf 1117020816129425608) (lf 1130531063107223622) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 118209782145171) (lf 3375445) (lf 118209782145171) (lf 118209782145171)) (node (lf 499755) (lf 100066027552796) (lf 499755) (lf 499755)) (node (lf 134704738771093) (lf 9150593976835685220424) (lf 134704738771093) (lf 134704738771093)) (node (lf 7047094321) (lf 8560081958509419560968) (lf 7047094321) (lf 7047094321)))) (node (node (node (lf 1204363) (lf 66528440393817) (lf 9002749776382260445198) (lf 1204363)) (node (lf 3825606665) (lf 13087506460) (lf 3825606665) (lf 3825606665)) (node (lf 46734412161093) (lf 116561923440716) (lf 46734412161093) (lf 46734412161093)) (node (lf 1728715) (lf 698140415546802196) (lf 1728715) (lf 1728715))) (node (node (lf 24740957921293) (lf 1040449) (lf 9076680879959936892964) (lf 24740957921293)) (node (lf 8781505959783715651726) (lf 954870335466537012) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 128107132035269) (lf 9150548917749667250206) (lf 128107132035269) (lf 128107132035269)) (node (lf 1925351) (lf 1130517867491098672) (lf 1925351) (lf 1925351))) (node (node (lf 14026940559) (lf 3522857) (lf 9002902921859335503928) (lf 14026940559)) (node (lf 6936804533563976614036) (lf 86871082516496) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 53331750395977) (lf 9371846808334429126708) (lf 53331750395977) (lf 53331750395977)) (node (lf 7315693613) (lf 1044953871208480856) (lf 7315693613) (lf 7315693613))) (node (node (lf 10478020865789331144716) (lf 3440987) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 2056371) (lf 112160789856286) (lf 2056371) (lf 2056371)) (node (lf 103367511432038939215151174) (lf 9372081014206750490710) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 68727597867093) (lf 8560172030501967134728) (lf 68727597867093) (lf 68727597867093)))) (node (node (node (lf 11074084997) (lf 136905775554777) (lf 9076536755975767752724) (lf 11074084997)) (node (lf 59926672416805) (lf 13691805772) (lf 59926672416805) (lf 59926672416805)) (node (lf 1630279) (lf 138553498501216) (lf 1630279) (lf 1630279)) (node (lf 8389369885) (lf 1071941933398343700) (lf 8389369885) (lf 8389369885))) (node (node (lf 112711552966797) (lf 3227907) (lf 9002983975657512042532) (lf 112711552966797)) (node (lf 3288702993) (lf 954873085252239432) (lf 3288702993) (lf 3288702993)) (node (lf 1679563) (lf 7379562415175108132908) (lf 1679563) (lf 1679563)) (node (lf 15906709733) (lf 1130512370469748792) (lf 15906709733) (lf 15906709733))) (node (node (lf 10134659219) (lf 3326265) (lf 8560226106682844512324) (lf 10134659219)) (node (lf 12819308727) (lf 7379400270195359711248) (lf 12819308727) (lf 12819308727)) (node (lf 123709085556937) (lf 8265096208204882935862) (lf 123709085556937) (lf 123709085556937)) (node (lf 9298226494919463764140) (lf 1130534364192292972) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 14966579351) (lf 3342703) (lf 14966579351) (lf 14966579351)) (node (lf 12953559213) (lf 136350985551916) (lf 12953559213) (lf 12953559213)) (node (lf 8191327264458147414166) (lf 1130500272620437512) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 139104933028021) (lf 9003074032256896827400) (lf 139104933028021) (lf 139104933028021)))) (node (node (node (lf 9597689991) (lf 1040507) (lf 8560027923010472411158) (lf 9597689991)) (node (lf 103915728511117) (lf 774704902311346204) (lf 103915728511117) (lf 103915728511117)) (node (lf 57729259987013) (lf 7822230220953321111580) (lf 57729259987013) (lf 57729259987013)) (node (lf 6376054815) (lf 1130533258909286422) (lf 6376054815) (lf 6376054815))) (node (node (lf 9731956875) (lf 3195149) (lf 9076626843361478115376) (lf 9731956875)) (node (lf 12282405043) (lf 1144026463994478659) (lf 12282405043) (lf 12282405043)) (node (lf 130305886871749) (lf 9372062976718496792620) (lf 130305886871749) (lf 130305886871749)) (node (lf 16040927463) (lf 972885282054144068) (lf 16040927463) (lf 16040927463))) (node (node (lf 99516339626117) (lf 3342661) (lf 8560262142076933308496) (lf 99516339626117)) (node (lf 8120639543) (lf 9150449830861283524624) (lf 8120639543) (lf 8120639543)) (node (lf 64327403610181) (lf 9298113881832055013440) (lf 64327403610181) (lf 64327403610181)) (node (lf 7449976913) (lf 7231799291609604079624) (lf 7449976913) (lf 7449976913))) (node (node (lf 1008911880251736208) (lf 3342711) (lf 1008911880251736208) (lf 1008911880251736208)) (node (lf 8523341879) (lf 109963242962996) (lf 8523341879) (lf 8523341879)) (node (lf 12691900403601495457864) (lf 1130534357481406472) (lf 12691900403601495457864) (lf 12691900403601495457864)) (node (lf 69827109511223) (lf 8707601870102859120652) (lf 69827109511223) (lf 69827109511223))))) (node (node (node (node (lf 155655) (lf 140204310323415) (lf 9002983962463372509196) (lf 155655)) (node (lf 15503581319) (lf 900827137522073616) (lf 15503581319) (lf 15503581319)) (node (lf 12953559217) (lf 117660629778496) (lf 12953559217) (lf 12953559217)) (node (lf 778315) (lf 698140415144149006) (lf 778315) (lf 778315))) (node (node (lf 900799099506311300) (lf 1148555360443678910) (lf 7969822192339821985828) (lf 900799099506311300)) (node (lf 11142328850567662002190) (lf 1134993975838007326) (lf 11142328850567662002190) (lf 11142328850567662002190)) (node (lf 99135754527527676485877768) (lf 9150593952646429409308) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 1013431976714764496) (lf 1071946881670430756) (lf 1013431976714764496) (lf 1013431976714764496))) (node (node (lf 44533509398541) (lf 3473693) (lf 8707908134668730171440) (lf 44533509398541)) (node (lf 93091568025196665124454420) (lf 1144031966183538774) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 16040730767) (lf 8264961099116549947444) (lf 16040730767) (lf 16040730767)) (node (lf 136355080093896) (lf 1130534361642156102) (lf 136355080093896) (lf 136355080093896))) (node (node (lf 963857191810515078) (lf 3539285) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 94905178124558540946620442) (lf 116558702215196) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 9003002018649834406084) (lf 8265096220299510841420) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 7986913395) (lf 9076590792574226530312) (lf 7986913395) (lf 7986913395)))) (node (node (node (lf 1089541) (lf 66528440295513) (lf 7305793436785970806798) (lf 1089541)) (node (lf 1333122668064702472) (lf 11677319203) (lf 1333122668064702472) (lf 1333122668064702472)) (node (lf 97926681115941660810297348) (lf 138552156323916) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1663131) (lf 1130500273425743892) (lf 1663131) (lf 1663131))) (node (node (lf 80999653353768227677749252) (lf 8389599297) (lf 8707755005684329529380) (lf 80999653353768227677749252)) (node (lf 26941189365777) (lf 900827140743299136) (lf 26941189365777) (lf 26941189365777)) (node (lf 128106595131529) (lf 9371954882630858309662) (lf 128106595131529) (lf 128106595131529)) (node (lf 1925315) (lf 1130531061630828592) (lf 1925315) (lf 1925315))) (node (node (lf 114908697043081) (lf 3457325) (lf 9002947957855609290808) (lf 114908697043081)) (node (lf 9002857884217955877012) (lf 100065222246416) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 53331750395921) (lf 9298113875234985246772) (lf 53331750395921) (lf 53331750395921)) (node (lf 68726792233005) (lf 1071975468972752984) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 85837127663780156267462668) (lf 3375457) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 9224227824150015983770) (lf 136350046027806) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 135804250415315) (lf 9372081032898448162936) (lf 135804250415315) (lf 135804250415315)) (node (lf 112434676557187077582389332) (lf 7969885227341442498568) (lf 112434676557187077582389332) (lf 112434676557187077582389332)))) (node (node (node (lf 13221601413) (lf 136905775325369) (lf 8781442893991406600212) (lf 13221601413)) (node (lf 90673421238059478307651620) (lf 14362894422) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 98531217821732469624815622) (lf 139654889193596) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 15101304989) (lf 738675561106538518) (lf 15101304989) (lf 15101304989))) (node (node (lf 7527046286980976582794) (lf 3318163) (lf 9003056033251550101540) (lf 7527046286980976582794)) (node (lf 4362477585) (lf 1135017070347386952) (lf 4362477585) (lf 4362477585)) (node (lf 1679437) (lf 8265006130714777223212) (lf 1679437) (lf 1679437)) (node (lf 16443613413) (lf 1130522266074546232) (lf 16443613413) (lf 16443613413))) (node (node (lf 14161207443) (lf 3473723) (lf 9002983993249698086980) (lf 14161207443)) (node (lf 12282388631) (lf 7379472327789397770256) (lf 12282388631) (lf 12282388631)) (node (lf 1728595) (lf 9371954895824997842998) (lf 1728595) (lf 1728595)) (node (lf 8523735087) (lf 1130538762238869612) (lf 8523735087) (lf 8523735087))) (node (node (lf 12953313437) (lf 3359091) (lf 12953313437) (lf 12953313437)) (node (lf 12685058205) (lf 100067235512366) (lf 12685058205) (lf 12685058205)) (node (lf 9076798001593970114710) (lf 1130511267736879112) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 139104664461525) (lf 6493920523659648335884) (lf 139104664461525) (lf 139104664461525)))) (node (node (node (lf 10134610055) (lf 2056435) (lf 8560262110191096102934) (lf 10134610055)) (node (lf 130303739076749) (lf 819740898585133084) (lf 130303739076749) (lf 130303739076749)) (node (lf 44535120453641) (lf 7896026204447548293148) (lf 44535120453641) (lf 44535120453641)) (node (lf 17114603743) (lf 1130538756467507222) (lf 17114603743) (lf 17114603743))) (node (node (lf 11745239183) (lf 3244303) (lf 8560172052492199690288) (lf 11745239183)) (node (lf 16308953267) (lf 963886881576763476) (lf 16308953267) (lf 16308953267)) (node (lf 114912724033677) (lf 7896026214343152943150) (lf 114912724033677) (lf 114912724033677)) (node (lf 16577847527) (lf 1062957274601717828) (lf 16577847527) (lf 16577847527))) (node (node (lf 954848892909928580) (lf 3260743) (lf 8781695128555888640080) (lf 954848892909928580)) (node (lf 8120705081) (lf 7822338300747308433424) (lf 8120705081) (lf 8120705081)) (node (lf 102762974726248130400632900) (lf 9371909865326282195008) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 7449944113) (lf 7305649318299359805448) (lf 7449944113) (lf 7449944113))) (node (node (lf 417827) (lf 3375485) (lf 417827) (lf 417827)) (node (lf 12953575607) (lf 123157382692916) (lf 12953575607) (lf 12953575607)) (node (lf 119311441764553) (lf 1130538755527983112) (lf 119311441764553) (lf 119311441764553)) (node (lf 113039213253971786519593014) (lf 7231916387398939181068) (lf 113039213253971786519593014) (lf 113039213253971786519593014))))) (node (node (node (node (lf 77978150488493595035746308) (lf 9372063017957968363702) (lf 6493992582353198022670) (lf 77978150488493595035746308)) (node (lf 15436529798) (lf 963849490866397200) (lf 15436529798) (lf 15436529798)) (node (lf 581699) (lf 139650862661696) (lf 581699) (lf 581699)) (node (lf 1810643) (lf 828747553117241358) (lf 1810643) (lf 1810643))) (node (node (lf 1138699) (lf 8523849849) (lf 9002839860469435924516) (lf 1138699)) (node (lf 11879702671) (lf 963864884029186092) (lf 11879702671) (lf 11879702671)) (node (lf 110514274869385) (lf 7895981169550786134046) (lf 110514274869385) (lf 110514274869385)) (node (lf 942183) (lf 828759098861748272) (lf 942183) (lf 942183))) (node (node (lf 10035389090457605734408) (lf 3408159) (lf 7305793459875714990136) (lf 10035389090457605734408)) (node (lf 134702591025331) (lf 1144037459110920259) (lf 134702591025331) (lf 134702591025331)) (node (lf 16040648847) (lf 7822284277342989189172) (lf 16040648847) (lf 16040648847)) (node (lf 16040960235) (lf 1130531063778312272) (lf 16040960235) (lf 16040960235))) (node (node (lf 237595) (lf 3539287) (lf 237595) (lf 237595)) (node (lf 1548443) (lf 138548935098396) (lf 1548443) (lf 1548443)) (node (lf 9003002017000365523092) (lf 9298276018015710412876) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 16443662515) (lf 7969822176946659196936) (lf 16443662515) (lf 16443662515)))) (node (node (node (lf 4630585349) (lf 8121131065) (lf 6493992585651732906004) (lf 4630585349)) (node (lf 11745468587) (lf 12214362166) (lf 11745468587) (lf 11745468587)) (node (lf 112713432342661) (lf 136353669906516) (lf 112713432342661) (lf 112713432342661)) (node (lf 6510321741) (lf 891797948303196180) (lf 6510321741) (lf 6510321741))) (node (node (lf 95118293049483) (lf 991329) (lf 8560226089090658467876) (lf 95118293049483)) (node (lf 35737416622097) (lf 963875879145463872) (lf 35737416622097) (lf 35737416622097)) (node (lf 128107668906121) (lf 7084360466799689891884) (lf 128107668906121) (lf 128107668906121)) (node (lf 7315726437) (lf 1130534360165761072) (lf 7315726437) (lf 7315726437))) (node (node (lf 11879456905) (lf 3408175) (lf 9003074058645175894072) (lf 11879456905)) (node (lf 11437260579666835947542) (lf 116557896908816) (lf 11437260579666835947542) (lf 11437260579666835947542)) (node (lf 6510223377) (lf 9150593965840568942644) (lf 6510223377) (lf 6510223377)) (node (lf 139104127590605) (lf 1062977065811017832) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 103914386137229) (lf 3162467) (lf 103914386137229) (lf 103914386137229)) (node (lf 4362575901) (lf 98967589650476) (lf 4362575901) (lf 4362575901)) (node (lf 135804250415303) (lf 1130481580922486792) (lf 135804250415303) (lf 135804250415303)) (node (lf 139104933028083) (lf 7969930263337716285448) (lf 139104933028083) (lf 139104933028083)))) (node (node (node (lf 7231862348606289805445) (lf 136904835801273) (lf 8781532965983954173972) (lf 7231862348606289805445)) (node (lf 97318390292645) (lf 16643981379) (lf 97318390292645) (lf 97318390292645)) (node (lf 13490512007) (lf 9150296715071022415900) (lf 13490512007) (lf 13490512007)) (node (lf 16980353229) (lf 1130504671606538262) (lf 16980353229) (lf 16980353229))) (node (node (lf 17043571204107) (lf 3514795) (lf 7231952435987167510576) (lf 17043571204107)) (node (lf 106114751766673) (lf 954875276826345539) (lf 106114751766673) (lf 106114751766673)) (node (lf 59928820162573) (lf 8265042159511796252716) (lf 59928820162573) (lf 59928820162573)) (node (lf 16443547813) (lf 1130533261190987832) (lf 16443547813) (lf 16443547813))) (node (node (lf 29139004465171) (lf 3408193) (lf 8560226107782356140102) (lf 29139004465171)) (node (lf 16577388695) (lf 7379481334988652527632) (lf 16577388695) (lf 16577388695)) (node (lf 14295916691) (lf 9298059838636526469184) (lf 14295916691) (lf 14295916691)) (node (lf 16040943791) (lf 6493884492663606050824) (lf 16040943791) (lf 16040943791))) (node (node (lf 15101075615) (lf 3277173) (lf 15101075615) (lf 15101075615)) (node (lf 16980091037) (lf 116559910174766) (lf 16980091037) (lf 16980091037)) (node (lf 66526426882133) (lf 1130517864806744072) (lf 66526426882133) (lf 66526426882133)) (node (lf 9298276040563618513108) (lf 6051207673089068548108) (lf 9298276040563618513108) (lf 9298276040563618513108)))) (node (node (node (lf 13355901063) (lf 114852565098911132447113276) (lf 6789194542823244169252) (lf 13355901063)) (node (lf 8707709976289488486540) (lf 918820090991370268) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 48933703852101) (lf 7896071240443822080028) (lf 48933703852101) (lf 48933703852101)) (node (lf 14967038111) (lf 828752501791981604) (lf 14967038111) (lf 14967038111))) (node (node (lf 11745222791) (lf 3457297) (lf 7674737344151785357360) (lf 11745222791)) (node (lf 31339638579237) (lf 1135023662652096579) (lf 31339638579237) (lf 31339638579237)) (node (lf 130305886822541) (lf 9150449847353957941294) (lf 130305886822541) (lf 130305886822541)) (node (lf 2023655) (lf 1130537660042870852) (lf 2023655) (lf 2023655))) (node (node (lf 954862087519248516) (lf 3539273) (lf 8781713156148537688168) (lf 954862087519248516)) (node (lf 136902151184567) (lf 9371909838938003128336) (lf 136902151184567) (lf 136902151184567)) (node (lf 119311307530437) (lf 9298276011418640646208) (lf 119311307530437) (lf 119311307530437)) (node (lf 893033) (lf 8707601867903835865096) (lf 893033) (lf 893033))) (node (node (lf 55528894341157) (lf 3506559) (lf 55528894341157) (lf 55528894341157)) (node (lf 12819292335) (lf 105565330604086) (lf 12819292335) (lf 12819292335)) (node (lf 136903762043081) (lf 738675560435449868) (lf 136903762043081) (lf 136903762043081)) (node (lf 113039213249465437307715638) (lf 9002803818478277361676) (lf 113039213249465437307715638) (lf 113039213249465437307715638))))) (node (node (node (node (lf 1597573) (lf 9372058511608756486326) (lf 7674584203072756809742) (lf 1597573)) (node (lf 7046832165) (lf 1134986279256612880) (lf 7046832165) (lf 7046832165)) (node (lf 1630403) (lf 123158724870216) (lf 1630403) (lf 1630403)) (node (lf 1827027) (lf 1062934733740933134) (lf 1827027) (lf 1827027))) (node (node (lf 11476787339) (lf 1040505) (lf 8560172045895129923620) (lf 11476787339)) (node (lf 131403384971407) (lf 963865983540813870) (lf 131403384971407) (lf 131403384971407)) (node (lf 128107668906183) (lf 7822230222052832739358) (lf 128107668906183) (lf 128107668906183)) (node (lf 1892581) (lf 1130511270421233712) (lf 1892581) (lf 1892581))) (node (node (lf 9731956873) (lf 3522847) (lf 9002893914660080746552) (lf 9731956873)) (node (lf 101716973625493) (lf 1144050653250650179) (lf 101716973625493) (lf 101716973625493)) (node (lf 1071978771065159822) (lf 9371810779537410097204) (lf 1071978771065159822) (lf 1071978771065159822)) (node (lf 16040943787) (lf 1130534362313244752) (lf 16040943787) (lf 16040943787))) (node (node (lf 1269907) (lf 3293529) (lf 1269907) (lf 1269907)) (node (lf 1564827) (lf 98966650126366) (lf 1564827) (lf 1564827)) (node (lf 48934106488855) (lf 9371909876321398472788) (lf 48934106488855) (lf 48934106488855)) (node (lf 9224480056519836713138) (lf 9002839845076273135624) (lf 9224480056519836713138) (lf 9224480056519836713138)))) (node (node (node (lf 4630683653) (lf 8121032761) (lf 7674584206371291693076) (lf 4630683653)) (node (lf 15772016811) (lf 13087801408) (lf 15772016811) (lf 15772016811)) (node (lf 7822338331541218279556) (lf 136353804124246) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 8389369941) (lf 1044920335634071572) (lf 8389369941) (lf 8389369941))) (node (node (lf 112711552868493) (lf 3162371) (lf 9076734923155465437220) (lf 112711552868493)) (node (lf 3288702993) (lf 1135012667535679552) (lf 3288702993) (lf 3288702993)) (node (lf 8560262138234951729288) (lf 9297969755648862617644) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 7315693637) (lf 1130538758212337712) (lf 7315693637) (lf 7315693637))) (node (node (lf 7674638247921714299016) (lf 3473717) (lf 7969885260326791331908) (lf 7674638247921714299016)) (node (lf 11437512784544570728470) (lf 138548129792016) (lf 11437512784544570728470) (lf 11437512784544570728470)) (node (lf 14027432081) (lf 8265006136212335362102) (lf 14027432081) (lf 14027432081)) (node (lf 1135037413930598604) (lf 1130537662458789992) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 10551960982613777399822) (lf 3342691) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 4094009373) (lf 112161729380396) (lf 4094009373) (lf 4094009373)) (node (lf 118211661586583) (lf 1130485978969063432) (lf 118211661586583) (lf 118211661586583)) (node (lf 139104664576181) (lf 8560262102494514708488) (lf 139104664576181) (lf 139104664576181)))) (node (node (node (lf 4764803079) (lf 9187586568371679461560) (lf 7231862349700968775702) (lf 4764803079)) (node (lf 130303739125901) (lf 17046683683) (lf 130303739125901) (lf 130303739125901)) (node (lf 8486466154191170060422) (lf 8264916049926136627228) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 6510338135) (lf 1130522263792844822) (lf 6510338135) (lf 6510338135))) (node (node (lf 9961448974183116652550) (lf 3227913) (lf 8560118009296671146032) (lf 9961448974183116652550)) (node (lf 105564995960976) (lf 1008918479804039244) (lf 105564995960976) (lf 105564995960976)) (node (lf 100344827885064449117683724) (lf 9150548925446248644652) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 7047274567) (lf 1130538758749208632) (lf 7047274567) (lf 7047274567))) (node (node (lf 46732801187861) (lf 3195205) (lf 9002983994349209714758) (lf 46732801187861)) (node (lf 3825655861) (lf 7527082309176361648144) (lf 3825655861) (lf 3825655861)) (node (lf 8929188018558074372242) (lf 8265060184905422045248) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 17114718383) (lf 6789041405042750504968) (lf 17114718383) (lf 17114718383))) (node (node (lf 15101075601) (lf 3211639) (lf 15101075601) (lf 15101075601)) (node (lf 4362592287) (lf 138550143057966) (lf 4362592287) (lf 4362592287)) (node (lf 53332287332425) (lf 1130531058946473992) (lf 53332287332425) (lf 53332287332425)) (node (lf 9298262528114529304756) (lf 7305649320498383061004) (lf 9298262528114529304756) (lf 9298262528114529304756)))) (node (node (node (lf 4899020807) (lf 1139548161054703804) (lf 7969786163542802956324) (lf 4899020807)) (node (lf 26941189349391) (lf 1134992876326379548) (lf 26941189349391) (lf 26941189349391)) (node (lf 48933166948361) (lf 7822320292945868685340) (lf 48933166948361) (lf 48933166948361)) (node (lf 1843297) (lf 936838892849070116) (lf 1843297) (lf 1843297))) (node (node (lf 9346855575561) (lf 3277077) (lf 7969930285327948841008) (lf 9346855575561)) (node (lf 31339638464533) (lf 1008923970718318659) (lf 31339638464533) (lf 31339638464533)) (node (lf 8707854109071898132620) (lf 7896125293534955274286) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 991337) (lf 1130517868967493702) (lf 991337) (lf 991337))) (node (node (lf 10256632915856606773254) (lf 3457357) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 1116998273120780468) (lf 86871887822876) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 134705007239381) (lf 8265060189303468556360) (lf 134705007239381) (lf 134705007239381)) (node (lf 892977) (lf 7231916385199915925512) (lf 892977) (lf 892977))) (node (node (lf 125906229436549) (lf 702640711203520528) (lf 125906229436549) (lf 125906229436549)) (node (lf 17114325167) (lf 117659958689846) (lf 17114325167) (lf 17114325167)) (node (lf 1008925627905638600) (lf 882790748511567884) (lf 1008925627905638600) (lf 1008925627905638600)) (node (lf 140204444672231) (lf 8707691942095406694412) (lf 140204444672231) (lf 140204444672231)))))) (node (node (node (node (node (lf 90117) (lf 136905775308983) (lf 8781587004781436207116) (lf 90117)) (node (lf 1026919682631049348) (lf 864770297789153296) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 12953575609) (lf 109964048269376) (lf 12953575609) (lf 12953575609)) (node (lf 778333) (lf 1130531059214909452) (lf 778333) (lf 778333))) (node (node (lf 110510650499205) (lf 8523800687) (lf 7231952429390097743908) (lf 110510650499205)) (node (lf 11142328850567662002218) (lf 963857187447791646) (lf 11142328850567662002218) (lf 11142328850567662002218)) (node (lf 57730333745161) (lf 9150539909450900865052) (lf 57730333745161) (lf 57730333745161)) (node (lf 15101305049) (lf 1044925281758674980) (lf 15101305049) (lf 15101305049))) (node (node (lf 44533509398543) (lf 3375389) (lf 8560262124484747264048) (lf 44533509398543)) (node (lf 93091568025198314593337380) (lf 1135024762163740739) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 14966988999) (lf 9150593962542034059310) (lf 14966988999) (lf 14966988999)) (node (lf 136355080093924) (lf 1062958374113345606) (lf 136355080093924) (lf 136355080093924))) (node (node (lf 118208171532423) (lf 3391829) (lf 118208171532423) (lf 118208171532423)) (node (lf 516147) (lf 105563585773596) (lf 516147) (lf 516147)) (node (lf 121510330671253) (lf 9298276015816687157320) (lf 121510330671253) (lf 121510330671253)) (node (lf 663601) (lf 8707655911099364409352) (lf 663601) (lf 663601)))) (node (node (node (lf 1597579) (lf 8121147497) (lf 9076536752677232869390) (lf 1597579)) (node (lf 7046897713) (lf 10603749406) (lf 7046897713) (lf 7046897713)) (node (lf 55531042086981) (lf 117661435084876) (lf 55531042086981) (lf 55531042086981)) (node (lf 2056403) (lf 738675560972320788) (lf 2056403) (lf 2056403))) (node (node (lf 42333143965709) (lf 8523620417) (lf 7674737337554715590692) (lf 42333143965709)) (node (lf 1450033) (lf 963869282075697204) (lf 1450033) (lf 1450033)) (node (lf 114912455598217) (lf 9371909846634584522782) (lf 114912455598217) (lf 114912455598217)) (node (lf 1990887) (lf 972874286937866288) (lf 1990887) (lf 1990887))) (node (node (lf 114910844559503) (lf 3375405) (lf 7969930289725995352120) (lf 114910844559503)) (node (lf 9002857885867424759972) (lf 94567664025616) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 5436448841) (lf 7822338320538517733428) (lf 5436448841) (lf 5436448841)) (node (lf 8389501005) (lf 1130531064315183192) (lf 8389501005) (lf 8389501005))) (node (node (lf 10478164980977407000588) (lf 3473755) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 1400987) (lf 116558836432926) (lf 1400987) (lf 1400987)) (node (lf 103366625961301253300994070) (lf 9298276029010826690656) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 68727597867061) (lf 8707745983091911983112) (lf 68727597867061) (lf 68727597867061)))) (node (node (node (lf 13221568645) (lf 136905775554745) (lf 6789194534027151147028) (lf 13221568645)) (node (lf 59926672416781) (lf 14227767363) (lf 59926672416781) (lf 59926672416781)) (node (lf 47833655336967) (lf 139653010145376) (lf 47833655336967) (lf 47833655336967)) (node (lf 15101305045) (lf 1130534358286712852) (lf 15101305045) (lf 15101305045))) (node (node (lf 6346382602072256233604) (lf 3260675) (lf 9076770951952484466724) (lf 6346382602072256233604)) (node (lf 4362477585) (lf 963880277192015907) (lf 4362477585) (lf 4362477585)) (node (lf 15772262603) (lf 7527136367765052981292) (lf 15772262603) (lf 15772262603)) (node (lf 16443580645) (lf 936849887965347896) (lf 16443580645) (lf 16443580645))) (node (node (lf 12013707411) (lf 3359035) (lf 8707800059272789360708) (lf 12013707411)) (node (lf 12416639127) (lf 6420241635954756255760) (lf 12416639127) (lf 12416639127)) (node (lf 114912724066449) (lf 9298113876334496874550) (lf 114912724066449) (lf 114912724066449)) (node (lf 1135037413527748780) (lf 1099008061853302892) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 12819095695) (lf 3408241) (lf 12819095695) (lf 12819095695)) (node (lf 12953559197) (lf 138550008840236) (lf 12953559197) (lf 12953559197)) (node (lf 9076798002144061571222) (lf 828747552714588168) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 136905641205973) (lf 9076861008551869251592) (lf 136905641205973) (lf 136905641205973)))) (node (node (node (lf 10134560903) (lf 1007731) (lf 8781388851895389683734) (lf 10134560903)) (node (lf 130304812916909) (lf 878296495806578716) (lf 130304812916909) (lf 130304812916909)) (node (lf 40136939708425) (lf 7896017197248293535772) (lf 40136939708425) (lf 40136939708425)) (node (lf 8523603999) (lf 1071941933532561430) (lf 8523603999) (lf 8523603999))) (node (node (lf 96216999387271) (lf 3244301) (lf 7305793455477668479024) (lf 96216999387271)) (node (lf 12148170899) (lf 1144026468625399884) (lf 12148170899) (lf 12148170899)) (node (lf 112713566560397) (lf 9372080991117006307372) (lf 112713566560397) (lf 112713566560397)) (node (lf 16577798375) (lf 1130522266879852612) (lf 16577798375) (lf 16577798375))) (node (node (lf 117110136348821) (lf 3162439) (lf 8707836094666878156880) (lf 117110136348821)) (node (lf 4362543157) (lf 9298023783451228373008) (lf 4362543157) (lf 4362543157)) (node (lf 48933972254741) (lf 9371900858127027437632) (lf 48933972254741) (lf 48933972254741)) (node (lf 7449976881) (lf 6493992579054663139336) (lf 7449976881) (lf 7449976881))) (node (node (lf 123158188507280) (lf 3449251) (lf 123158188507280) (lf 123158188507280)) (node (lf 4228243487) (lf 112162266251316) (lf 4228243487) (lf 4228243487)) (node (lf 12691900407449987498056) (lf 1098963530357309448) (lf 12691900407449987498056) (lf 12691900407449987498056)) (node (lf 66528440148023) (lf 8781388846397831544844) (lf 66528440148023) (lf 66528440148023))))) (node (node (node (node (lf 155659) (lf 140204310323383) (lf 8707908114877520871436) (lf 155659)) (node (lf 12215238790) (lf 918813493921603600) (lf 12215238790) (lf 12215238790)) (node (lf 12953526449) (lf 123158187999296) (lf 12953526449) (lf 12953526449)) (node (lf 680011) (lf 1130485979371716622) (lf 680011) (lf 680011))) (node (node (lf 109960357789828) (lf 1148555360443547838) (lf 8560118002699601379364) (lf 109960357789828)) (node (lf 11879702699) (lf 1144001175226966046) (lf 11879702699) (lf 11879702699)) (node (lf 114912455614661) (lf 9298167905236374257692) (lf 114912455614661) (lf 114912455614661)) (node (lf 843877) (lf 1098968479434702884) (lf 843877) (lf 843877))) (node (node (lf 44533509398537) (lf 3490077) (lf 8781695110963702595632) (lf 44533509398537)) (node (lf 93091568025198314593222676) (lf 1117015860944044099) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 16040681671) (lf 9297978767246163886132) (lf 16040681671) (lf 16040681671)) (node (lf 136355080077512) (lf 1130537660177088582) (lf 136355080077512) (lf 136355080077512))) (node (node (lf 963870386419851410) (lf 3359063) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 1564861) (lf 117658213859356) (lf 1564861) (lf 1564861)) (node (lf 8117540287063797563540) (lf 9298113888429124780108) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 111830139851395719213236274) (lf 7231952413996934955016) (lf 111830139851395719213236274) (lf 111830139851395719213236274)))) (node (node (node (lf 872488965) (lf 66528440295481) (lf 7969876223440722624526) (lf 872488965)) (node (lf 1400875) (lf 11677491246) (lf 1400875) (lf 1400875)) (node (lf 97926681115943859833552900) (lf 139651667968076) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 9224371956932425629850) (lf 828747553519894548) (lf 9224371956932425629850) (lf 9224371956932425629850))) (node (node (lf 81000833945388945089052676) (lf 1024097) (lf 8781541981979301953572) (lf 81000833945388945089052676)) (node (lf 3288719405) (lf 918839882200670272) (lf 3288719405) (lf 3288719405)) (node (lf 128107668971721) (lf 7084333445201925619756) (lf 128107668971721) (lf 128107668971721)) (node (lf 1990851) (lf 1062946279485440048) (lf 1990851) (lf 1990851))) (node (node (lf 11879456909) (lf 3506477) (lf 8707836081472738623544) (lf 11879456909)) (node (lf 9002857885867424645268) (lf 105562780467216) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 5436448785) (lf 9371900851529957670964) (lf 5436448785) (lf 5436448785)) (node (lf 139104127639757) (lf 1130534362850115672) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 10537312397) (lf 3408225) (lf 10537312397) (lf 10537312397)) (node (lf 1548349) (lf 138549069316126) (lf 1548349) (lf 1548349)) (node (lf 119311441748119) (lf 698134917183275016) (lf 119311441748119) (lf 119311441748119)) (node (lf 112434676557187077582258228) (lf 8560181037701221892104) (lf 112434676557187077582258228) (lf 112434676557187077582258228)))) (node (node (node (lf 11074183301) (lf 136905641238745) (lf 9002803822876323872788) (lf 11074183301)) (node (lf 90673421184014633310388236) (lf 15033172003) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 12027736550504384708614) (lf 6641539521041959993372) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 14832804045) (lf 792718756635082774) (lf 14832804045) (lf 14832804045))) (node (node (lf 7527046286980775231620) (lf 3326211) (lf 9076843009546522525732) (lf 7527046286980775231620)) (node (lf 106114751783085) (lf 1144024264971190339) (lf 106114751783085) (lf 106114751783085)) (node (lf 59928551710789) (lf 9371810775139363586092) (lf 59928551710789) (lf 59928551710789)) (node (lf 15906676933) (lf 1044936279022436408) (lf 15906676933) (lf 15906676933))) (node (node (lf 14161436819) (lf 3506491) (lf 9076861041537218084932) (lf 14161436819)) (node (lf 16577388723) (lf 7527046280379342618640) (lf 16577388723) (lf 16577388723)) (node (lf 5839167571) (lf 9372080996614564446262) (lf 5839167571) (lf 5839167571)) (node (lf 13503584176538450182190) (lf 1130537662861443182) (lf 13503584176538450182190) (lf 13503584176538450182190))) (node (node (lf 15100797085) (lf 3424627) (lf 15100797085) (lf 15100797085)) (node (lf 16980091061) (lf 105564793733166) (lf 16980091061) (lf 16980091061)) (node (lf 1777753) (lf 891797947497889800) (lf 1777753) (lf 1777753)) (node (lf 139104664461493) (lf 6789068428839538032652) (lf 139104664461493) (lf 139104664461493)))) (node (node (node (lf 1171591) (lf 2056427) (lf 8707836062781040951318) (lf 1171591)) (node (lf 6936768500368374268044) (lf 900805692213190684) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 57730333745223) (lf 8264961085922410414108) (lf 57730333745223) (lf 57730333745223)) (node (lf 15101321375) (lf 792723697592205339) (lf 15101321375) (lf 15101321375))) (node (node (lf 10671480971) (lf 3260687) (lf 8707746005082144538672) (lf 10671480971)) (node (lf 16308920467) (lf 1008922871206674499) (lf 16308920467) (lf 16308920467)) (node (lf 130306155323533) (lf 8264961095818015064110) (lf 130306155323533) (lf 130306155323533)) (node (lf 16040911047) (lf 1130533261996294212) (lf 16040911047) (lf 16040911047))) (node (node (lf 954862087519248530) (lf 3293511) (lf 8781713142954398154832) (lf 954862087519248530)) (node (lf 11511308769138242404404) (lf 7896125277042280857616) (lf 11511308769138242404404) (lf 11511308769138242404404)) (node (lf 102762089264516544363790356) (lf 9150593972437638709312) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 909393) (lf 7674584199774221926408) (lf 909393) (lf 909393))) (node (node (lf 1351717) (lf 3416479) (lf 1351717) (lf 1351717)) (node (lf 12953575599) (lf 136351522422836) (lf 12953575599) (lf 12953575599)) (node (lf 136903762043093) (lf 698136016963354636) (lf 136903762043093) (lf 136903762043093)) (node (lf 113039213253971786519461942) (lf 7674638245168773726220) (lf 113039213253971786519461942) (lf 113039213253971786519461942))))) (node (node (node (node (lf 1106053) (lf 9372063017957968232630) (lf 6789140487533087719438) (lf 1106053)) (node (lf 126456052433030) (lf 963877532305375248) (lf 126456052433030) (lf 126456052433030)) (node (lf 614467) (lf 112163608428616) (lf 614467) (lf 614467)) (node (lf 1810635) (lf 1130512367651176462) (lf 1810635) (lf 1810635))) (node (node (lf 1006739467) (lf 1040509) (lf 7305793448880598712356) (lf 1006739467)) (node (lf 16040468655) (lf 1008913530458210348) (lf 16040468655) (lf 16040468655)) (node (lf 119311039013063) (lf 8264916051025648255006) (lf 119311039013063) (lf 119311039013063)) (node (lf 843811) (lf 828759096714264624) (lf 843811) (lf 843811))) (node (node (lf 79724190736521) (lf 3440927) (lf 7674728341350577111096) (lf 79724190736521)) (node (lf 134702322573461) (lf 1144037463741677664) (lf 134702322573461) (lf 134702322573461)) (node (lf 1071978771065159878) (lf 8265006135112823734324) (lf 1071978771065159878) (lf 1071978771065159878)) (node (lf 15906726091) (lf 1062963871671484496) (lf 15906726091) (lf 15906726091))) (node (node (lf 253979) (lf 3178841) (lf 253979) (lf 253979)) (node (lf 2056381) (lf 139648446742556) (lf 2056381) (lf 2056381)) (node (lf 9003002018649834291348) (lf 9372062994310682837068) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 16577880275) (lf 8560117987306438590472) (lf 16577880275) (lf 16577880275)))) (node (node (node (lf 1409392645) (lf 66528306077785) (lf 6789140490831622602772) (lf 1409392645)) (node (lf 11611234443) (lf 13087719478) (lf 11611234443) (lf 11611234443)) (node (lf 125908377247941) (lf 138552693194836) (lf 125908377247941) (lf 125908377247941)) (node (lf 8389402717) (lf 1130512368053829652) (lf 8389402717) (lf 8389402717))) (node (node (lf 112710479093899) (lf 991297) (lf 8707800041680603316260) (lf 112710479093899)) (node (lf 4362477615) (lf 1008911876090257472) (lf 4362477615) (lf 4362477615)) (node (lf 8560262142083443769540) (lf 7822230229749414133804) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 7852597349) (lf 1098975076504469552) (lf 7852597349) (lf 7852597349))) (node (node (lf 14026940553) (lf 3457327) (lf 9076861034940148318264) (lf 14026940553)) (node (lf 11437512784544570728498) (lf 117657408552976) (lf 11437512784544570728498) (lf 11437512784544570728498)) (node (lf 12396644407632368042000) (lf 9298167918430513791028) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 139104127590573) (lf 1130533264412213352) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 8117414155484147122316) (lf 3195235) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 4094074925) (lf 100067101294636) (lf 4094074925) (lf 4094074925)) (node (lf 119311441649815) (lf 698139315229851656) (lf 119311441649815) (lf 119311441649815)) (node (lf 136905641320661) (lf 8560226073697495678984) (lf 136905641320661) (lf 136905641320661)))) (node (node (node (lf 1105927) (lf 1121531563521933528) (lf 8560226080294565445652) (lf 1105927)) (node (lf 97318390292621) (lf 16644595832) (lf 97318390292621) (lf 97318390292621)) (node (lf 127008023060679) (lf 6641602571436743295004) (lf 127008023060679) (lf 127008023060679)) (node (lf 14832738461) (lf 882790749182656534) (lf 14832738461) (lf 14832738461))) (node (node (lf 17043571204103) (lf 3547567) (lf 7305739412282139934768) (lf 17043571204103)) (node (lf 105564995961004) (lf 963882476215304259) (lf 105564995961004) (lf 105564995961004)) (node (lf 59928551661581) (lf 8265060173910305767468) (lf 59928551661581) (lf 59928551661581)) (node (lf 15369543845) (lf 1071957876786708536) (lf 15369543845) (lf 15369543845))) (node (node (lf 46731190509587) (lf 3522881) (lf 8707800060372300988486) (lf 46731190509587)) (node (lf 9076653869361651925142) (lf 7895990169053459496976) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 16309215443) (lf 9371846814931498893376) (lf 16309215443) (lf 16309215443)) (node (lf 17114718439) (lf 6789032397843495747592) (lf 17114718439) (lf 17114718439))) (node (node (lf 12953297041) (lf 3309941) (lf 12953297041) (lf 12953297041)) (node (lf 1564735) (lf 117659421818926) (lf 1564735) (lf 1564735)) (node (lf 53332287348809) (lf 972862740790706184) (lf 53332287348809) (lf 53332287348809)) (node (lf 9298276040563618513076) (lf 6493992581253686394892) (lf 9298276040563618513076) (lf 9298276040563618513076)))) (node (node (node (lf 1630343) (lf 139104664527069) (lf 7231916400593078714404) (lf 1630343)) (node (lf 8707709974640019669132) (lf 1008913529384468508) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 57729796874309) (lf 8265006121918684200988) (lf 57729796874309) (lf 57729796874309)) (node (lf 2089183) (lf 882795697320525860) (lf 2089183) (lf 2089183))) (node (node (lf 11745353871) (lf 3490065) (lf 8560181059691454447664) (lf 11745353871)) (node (lf 31339638579221) (lf 1135023667417153620) (lf 31339638579221) (lf 31339638579221)) (node (lf 8707854109071898132676) (lf 9298023799943902789678) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1892551) (lf 1107993270875504708) (lf 1892551) (lf 1892551))) (node (node (lf 1237015) (lf 3375437) (lf 9076861061328427384936) (lf 1237015)) (node (lf 136902151184565) (lf 9298167898639304491024) (lf 136902151184565) (lf 136902151184565)) (node (lf 134704738771155) (lf 9372062987713613070400) (lf 134704738771155) (lf 134704738771155)) (node (lf 7315726417) (lf 8781388844198808289288) (lf 7315726417) (lf 7315726417))) (node (node (lf 88255274414894044026257412) (lf 9663963152) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 12819292319) (lf 109963377180726) (lf 12819292319) (lf 12819292319)) (node (lf 123709622493385) (lf 792718755963994124) (lf 123709622493385) (lf 123709622493385)) (node (lf 140204444672243) (lf 7231952416195958210572) (lf 140204444672243) (lf 140204444672243))))) (node (node (node (node (lf 1138823) (lf 2039929) (lf 7969732108252646506510) (lf 1138823)) (node (lf 3825508361) (lf 1143993478645571600) (lf 3825508361) (lf 3825508361)) (node (lf 1663171) (lf 136352864600136) (lf 1663171) (lf 1663171)) (node (lf 1827019) (lf 1071941932995690510) (lf 1827019) (lf 1827019))) (node (node (lf 13624270987) (lf 8523817057) (lf 8707745998485074772004) (lf 13624270987)) (node (lf 12819226767) (lf 1116999921649516590) (lf 12819226767) (lf 12819226767)) (node (lf 119310502125705) (lf 7896017198347805163550) (lf 119310502125705) (lf 119310502125705)) (node (lf 1925349) (lf 891809493645049904) (lf 1925349) (lf 1925349))) (node (node (lf 97316511015049) (lf 3195173) (lf 7674737348549831868472) (lf 97316511015049)) (node (lf 134702591025317) (lf 1144052852273938499) (lf 134702591025317) (lf 134702591025317)) (node (lf 1071978771065127054) (lf 7822320306140008218676) (lf 1071978771065127054) (lf 1071978771065127054)) (node (lf 9224444023324234301610) (lf 1098992668690514000) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 1269899) (lf 3342681) (lf 1269899) (lf 1269899)) (node (lf 2056383) (lf 100066161770526) (lf 2056383) (lf 2056383)) (node (lf 65426915254295) (lf 9298167936022699835476) (lf 65426915254295) (lf 65426915254295)) (node (lf 2007157) (lf 7305793433487435923464) (lf 2007157) (lf 2007157)))) (node (node (node (lf 4630814725) (lf 8120901689) (lf 8560027921910960783380) (lf 4630814725)) (node (lf 1053937981860438154) (lf 13422362691) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 8412634141899923931268) (lf 138552827412566) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 6241820701) (lf 1130531059751780372) (lf 6241820701) (lf 6241820701))) (node (node (lf 95118293049477) (lf 3187075) (lf 8560262117887677497380) (lf 95118293049477)) (node (lf 401453) (lf 1135014321366990912) (lf 401453) (lf 401453)) (node (lf 8560262142083443769480) (lf 9371756731943835041836) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 7852564549) (lf 882806692436803640) (lf 7852564549) (lf 7852564549))) (node (node (lf 1204243) (lf 3359031) (lf 8560181070686570725444) (lf 1204243)) (node (lf 11437512784544503578646) (lf 139647641436176) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 15101206729) (lf 7896107283534492270646) (lf 15101206729) (lf 15101206729)) (node (lf 1135037413930598572) (lf 1108013062084804712) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 86441664369572064459407374) (lf 3244399) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 8389107757) (lf 116559775957036) (lf 8389107757) (lf 8389107757)) (node (lf 135804653068487) (lf 738675560167014408) (lf 135804653068487) (lf 135804653068487)) (node (lf 134706483601589) (lf 8707836055084459556872) (lf 134706483601589) (lf 134706483601589)))) (node (node (node (lf 1543626759) (lf 1121531562716496056) (lf 7305649325995941199894) (lf 1543626759)) (node (lf 103915728511141) (lf 17046683715) (lf 103915728511141) (lf 103915728511141)) (node (lf 1646665) (lf 7895990175650529263644) (lf 1646665) (lf 1646665)) (node (lf 8523620447) (lf 1044920335768289302) (lf 8523620447) (lf 8523620447))) (node (node (lf 9961448981879765196810) (lf 3260681) (lf 8707691961886615994416) (lf 9961448981879765196810)) (node (lf 105564995944592) (lf 1117004865827602499) (lf 105564995944592) (lf 105564995944592)) (node (lf 100344827939109294114947084) (lf 9150593961442522431532) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 7986864231) (lf 891820488761327684) (lf 7986864231) (lf 7986864231))) (node (node (lf 46732801122309) (lf 3227973) (lf 9003074066341757288518) (lf 46732801122309)) (node (lf 66524279136309) (lf 7822230214356251344912) (lf 66524279136309) (lf 66524279136309)) (node (lf 1744981) (lf 9150503900445091135552) (lf 1744981) (lf 1744981)) (node (lf 1144045712696983726) (lf 7231763262812585050120) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 105563720745104) (lf 3252619) (lf 105563720745104) (lf 105563720745104)) (node (lf 8523358271) (lf 139649654702126) (lf 8523358271) (lf 8523358271)) (node (lf 66526963769429) (lf 1062934733338279944) (lf 66526963769429) (lf 66526963769429)) (node (lf 9298276040562678857908) (lf 7674584201973245181964) (lf 9298276040562678857908) (lf 9298276040562678857908)))) (node (node (node (lf 1140924421) (lf 1139548161054572732) (lf 8560081973902582349860) (lf 1140924421)) (node (lf 34637904994319) (lf 1144000075715338268) (lf 34637904994319) (lf 34637904994319)) (node (lf 57729259970569) (lf 7822338307344378200092) (lf 57729259970569) (lf 57729259970569)) (node (lf 6510288977) (lf 1130517866685792292) (lf 6510288977) (lf 6510288977))) (node (node (lf 26939175854093) (lf 3293461) (lf 8560226095687728234544) (lf 26939175854093)) (node (lf 64325255864357) (lf 1008923977362178134) (lf 64325255864357) (lf 64325255864357)) (node (lf 8707854107422429315212) (lf 8265096203806836424750) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 860233) (lf 972886381565771846) (lf 860233) (lf 860233))) (node (node (lf 10256777044238822162438) (lf 3490125) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 136351858475188) (lf 94568469331996) (lf 136351858475188) (lf 136351858475188)) (node (lf 121510599237781) (lf 7896161336625625464904) (lf 121510599237781) (lf 121510599237781)) (node (lf 7315529777) (lf 7305703361494888349704) (lf 7315529777) (lf 7315529777))) (node (node (lf 98967590576260) (lf 711647910458277904) (lf 98967590576260) (lf 98967590576260)) (node (lf 17114325151) (lf 123157516910646) (lf 17114325151) (lf 17114325151)) (node (lf 1117015867454570708) (lf 1130512367516958732) (lf 1117015867454570708) (lf 1117015867454570708)) (node (lf 140204444672215) (lf 7674728317161321299980) (lf 140204444672215) (lf 140204444672215)))))) (node (node (node (node (node (lf 155653) (lf 140204310421719) (lf 9076734909961325903884) (lf 155653)) (node (lf 12282355847) (lf 900799095143424016) (lf 12282355847) (lf 12282355847)) (node (lf 12953575601) (lf 112163071557696) (lf 12953575601) (lf 12953575601)) (node (lf 761931) (lf 1062934733606715404) (lf 761931) (lf 761931))) (node (node (lf 79174032212100) (lf 115457101795695841518534718) (lf 7305739405685070168100) (lf 79174032212100)) (node (lf 11142328842871013457934) (lf 1116979577060089886) (lf 11142328842871013457934) (lf 11142328842871013457934)) (node (lf 99135754527527676485877828) (lf 9150548916650155622428) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 15101305041) (lf 1130531060825522212) (lf 15101305041) (lf 15101305041))) (node (node (lf 26939175837705) (lf 3391773) (lf 8707836077074692112432) (lf 26939175837705)) (node (lf 93091568025198314593337364) (lf 1135024766928781398) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 16040730823) (lf 9298167915131978907694) (lf 16040730823) (lf 16040730823)) (node (lf 128108541542600) (lf 1130533262130511942) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 118209782210711) (lf 3424597) (lf 118209782210711) (lf 118209782210711)) (node (lf 516139) (lf 109961632350236) (lf 516139) (lf 516139)) (node (lf 134705007206549) (lf 9372062992111659581512) (lf 134705007206549) (lf 134705007206549)) (node (lf 13577299093589848621104) (lf 8781442887394336833544) (lf 13577299093589848621104) (lf 13577299093589848621104)))) (node (node (node (lf 1597587) (lf 8121147481) (lf 6789194530728616263694) (lf 1597587)) (node (lf 7046832137) (lf 13087522846) (lf 7046832137) (lf 7046832137)) (node (lf 97926090784102505085681668) (lf 123158993305676) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1728667) (lf 738671711003901972) (lf 1728667) (lf 1728667))) (node (node (lf 42334217707533) (lf 1024121) (lf 7969885242734605287460) (lf 42334217707533)) (node (lf 3288719405) (lf 918834384642531382) (lf 3288719405) (lf 3288719405)) (node (lf 128107668906181) (lf 9150593953745941037086) (lf 128107668906181) (lf 128107668906181)) (node (lf 1892547) (lf 1130522265537675312) (lf 1892547) (lf 1892547))) (node (node (lf 9731940489) (lf 3391789) (lf 8560226100085774745656) (lf 9731940489)) (node (lf 9002857885867424759956) (lf 95667175669776) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 44535388905489) (lf 8265060178308352278580) (lf 44535388905489) (lf 44535388905489)) (node (lf 8389500973) (lf 1062968269717995608) (lf 8389500973) (lf 8389500973))) (node (node (lf 10478164998020038606868) (lf 3539291) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 2056363) (lf 117658348077086) (lf 2056363) (lf 2056363)) (node (lf 103367511432038939215151126) (lf 9372063005305799114848) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 66528305913909) (lf 9002893888271801679880) (lf 66528305913909) (lf 66528305913909)))) (node (node (node (lf 10000375941) (lf 136905775456473) (lf 7969786154746709934100) (lf 10000375941)) (node (lf 59926403915789) (lf 14228676692) (lf 59926403915789) (lf 59926403915789)) (node (lf 12027664485213765386246) (lf 138555109113976) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 15101305037) (lf 1130537656821645332) (lf 15101305037) (lf 15101305037))) (node (node (lf 7526974222789667537028) (lf 3285391) (lf 8707908128071660404772) (lf 7526974222789667537028)) (node (lf 532529) (lf 963880277192015939) (lf 532529) (lf 532529)) (node (lf 1925323) (lf 7822284272944942678060) (lf 1925323) (lf 1925323)) (node (lf 15638241477) (lf 1130517868027969592) (lf 15638241477) (lf 15638241477))) (node (node (lf 14161191059) (lf 3391803) (lf 8560262135479863541828) (lf 14161191059)) (node (lf 16577405111) (lf 6641602564839673528336) (lf 16577405111) (lf 16577405111)) (node (lf 123709085556881) (lf 9298122883533751631926) (lf 123709085556881) (lf 123709085556881)) (node (lf 1957999) (lf 1130537662727225452) (lf 1957999) (lf 1957999))) (node (node (lf 8191210140077751713934) (lf 3457393) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 16980123837) (lf 139649520484396) (lf 16980123837) (lf 16980123837)) (node (lf 9076770979996205891734) (lf 1130504670667014152) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 136905641205941) (lf 9003083039456151584776) (lf 136905641205941) (lf 136905641205941)))) (node (node (node (lf 1122439) (lf 2072827) (lf 7674638250666331865110) (lf 1122439)) (node (lf 130304007577741) (lf 783712101566103580) (lf 130304007577741) (lf 130304007577741)) (node (lf 48933703852103) (lf 8264952078723155656732) (lf 48933703852103) (lf 48933703852103)) (node (lf 15101321431) (lf 1130534358420930582) (lf 15101321431) (lf 15101321431))) (node (node (lf 9731956871) (lf 3162383) (lf 7674728336952530599984) (lf 9731956871)) (node (lf 16308936883) (lf 963886874261880867) (lf 16308936883) (lf 16308936883)) (node (lf 121510062301381) (lf 7896017207143898185774) (lf 121510062301381) (lf 121510062301381)) (node (lf 15638257863) (lf 1044942876092203076) (lf 15638257863) (lf 15638257863))) (node (node (lf 117110136283269) (lf 3211591) (lf 9002983999846767853648) (lf 117110136283269)) (node (lf 66524816023605) (lf 9371810759746200797200) (lf 66524816023605) (lf 66524816023605)) (node (lf 64327403610133) (lf 9150548936441364922432) (lf 64327403610133) (lf 64327403610133)) (node (lf 909417) (lf 6789140484234552836104) (lf 909417) (lf 909417))) (node (node (lf 123158188490896) (lf 3187075) (lf 123158188490896) (lf 123158188490896)) (node (lf 8523341871) (lf 116560312827956) (lf 8523341871) (lf 8523341871)) (node (lf 12691900407449987481672) (lf 1130537656016338952) (lf 12691900407449987481672) (lf 12691900407449987481672)) (node (lf 69826975031351) (lf 9076536751577721241612) (lf 69826975031351) (lf 69826975031351))))) (node (node (node (node (lf 286731) (lf 140204310192311) (lf 9076861010750892507148) (lf 286731)) (node (lf 15436529838) (lf 918841536031588368) (lf 15436529838) (lf 15436529838)) (node (lf 869299194305118384) (lf 136352327729216) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 104576584825608356753915930) (lf 792718756098211854) (lf 104576584825608356753915930) (lf 104576584825608356753915930))) (node (node (lf 109960827576454) (lf 1148555359906676926) (lf 8707691955289546227748) (lf 109960827576454)) (node (lf 131403519221931) (lf 864785690951942188) (lf 131403519221931) (lf 131403519221931)) (node (lf 119310502125765) (lf 9371954881531346681884) (lf 119310502125765) (lf 119310502125765)) (node (lf 942181) (lf 1107975678689460260) (lf 942181) (lf 942181))) (node (node (lf 10035389090457605750796) (lf 3522845) (lf 8781713125362212110384) (lf 10035389090457605750796)) (node (lf 101716973740197) (lf 1135030259721961539) (lf 101716973740197) (lf 101716973740197)) (node (lf 13624729743) (lf 7379562419573154644020) (lf 13624729743) (lf 13624729743)) (node (lf 1925227) (lf 972891879123910736) (lf 1925227) (lf 1925227))) (node (node (lf 963870385950048390) (lf 3408215) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 1548467) (lf 123155772080156) (lf 1548467) (lf 1548467)) (node (lf 9003002018649834406036) (lf 9150548943038434689100) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 16577896691) (lf 7305739390291907379208) (lf 16577896691) (lf 16577896691)))) (node (node (node (lf 1409359877) (lf 66528440164409) (lf 9076680867865308987406) (lf 1409359877)) (node (lf 3154485291) (lf 12080021539) (lf 3154485291) (lf 3154485291)) (node (lf 117111747322053) (lf 117661971955796) (lf 117111747322053) (lf 117111747322053)) (node (lf 1810525) (lf 1130504671472320532) (lf 1810525) (lf 1810525))) (node (node (lf 81000834017446539126980612) (lf 1024065) (lf 9002902910864219226148) (lf 81000834017446539126980612)) (node (lf 3288719377) (lf 954868679756505152) (lf 3288719377) (lf 3288719377)) (node (lf 119311039013001) (lf 7895990184446622285868) (lf 119311039013001) (lf 119311039013001)) (node (lf 1089999768121016514) (lf 1130533260654116912) (lf 1089999768121016514) (lf 1089999768121016514))) (node (node (lf 14026940557) (lf 3522861) (lf 9002983986652628320312) (lf 14026940557)) (node (lf 1499191) (lf 109960827043856) (lf 1499191) (lf 1499191)) (node (lf 6510223433) (lf 9150548929844295155764) (lf 6510223433) (lf 6510223433)) (node (lf 139104127639725) (lf 1130537661385048152) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 14832345237) (lf 3440993) (lf 14832345237) (lf 14832345237)) (node (lf 4362575925) (lf 139648580960286) (lf 4362575925) (lf 4362575925)) (node (lf 122610110881991) (lf 1130480481410842632) (lf 122610110881991) (lf 122610110881991)) (node (lf 112434528969722038816768052) (lf 8707754990291166740488) (lf 112434528969722038816768052) (lf 112434528969722038816768052)))) (node (node (node (lf 13221666949) (lf 136905641238713) (lf 7674674278363839266836) (lf 13221666949)) (node (lf 90673421238059478307651596) (lf 15033172035) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 14430052551) (lf 7895918118056491204636) (lf 14430052551) (lf 14430052551)) (node (lf 16980353237) (lf 1130500273559961622) (lf 16980353237) (lf 16980353237))) (node (node (lf 7527046286980976582788) (lf 3449251) (lf 9003074047650059616292) (lf 7527046286980976582788)) (node (lf 97318524526737) (lf 1144024269602144328) (lf 97318524526737) (lf 97318524526737)) (node (lf 59928820162629) (lf 7527172396562072010796) (lf 59928820162629) (lf 59928820162629)) (node (lf 15906676901) (lf 1130531062167699512) (lf 15906676901) (lf 15906676901))) (node (node (lf 7748434236364146507923) (lf 3350935) (lf 9003083072441500418116) (lf 7748434236364146507923)) (node (lf 135801968418967) (lf 7822194185559232315408) (lf 135801968418967) (lf 135801968418967)) (node (lf 14430150867) (lf 7527172407557188288576) (lf 14430150867) (lf 14430150867)) (node (lf 17114718443) (lf 1108016360619688046) (lf 17114718443) (lf 17114718443))) (node (node (lf 12953313425) (lf 3178869) (lf 12953313425) (lf 12953313425)) (node (lf 12684992669) (lf 109962840309806) (lf 12684992669) (lf 12684992669)) (node (lf 53332287348821) (lf 1130512367248523272) (lf 53332287348821) (lf 53332287348821)) (node (lf 139104664330421) (lf 7969660049559096819724) (lf 139104664330421) (lf 139104664330421)))) (node (node (node (lf 13355835527) (lf 2072701) (lf 8781623039076013375510) (lf 13355835527)) (node (lf 8707709976289488486564) (lf 900805692213452828) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 48933166964745) (lf 7379562406379015110684) (lf 48933166964745) (lf 48933166964745)) (node (lf 1827031) (lf 792723704772952100) (lf 1827031) (lf 1827031))) (node (node (lf 11745222795) (lf 3375377) (lf 8781532981377116962864) (lf 11745222795)) (node (lf 1089971177462849682) (lf 1008922877850550356) (lf 1089971177462849682) (lf 1089971177462849682)) (node (lf 130306960629957) (lf 7896071250339426730030) (lf 130306960629957) (lf 130306960629957)) (node (lf 1958119) (lf 1071964473856475204) (lf 1958119) (lf 1958119))) (node (node (lf 954862087049461892) (lf 3342663) (lf 9076861048134287851600) (lf 954862087049461892)) (node (lf 106115288719541) (lf 8265060158517142978576) (lf 106115288719541) (lf 106115288719541)) (node (lf 102762974726248130400632852) (lf 9298167925027583557696) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 909361) (lf 7969732104954111623176) (lf 909361) (lf 909361))) (node (node (lf 3557138469) (lf 3539325) (lf 3557138469) (lf 3557138469)) (node (lf 12953575583) (lf 138550545711156) (lf 12953575583) (lf 12953575583)) (node (lf 123709622509769) (lf 698139315498287116) (lf 123709622509769) (lf 123709622509769)) (node (lf 113038991888536552793096246) (lf 8560081960708442816524) (lf 113038991888536552793096246) (lf 113038991888536552793096246))))) (node (node (node (node (lf 1138821) (lf 9150697582724241866934) (lf 7231862345302922264590) (lf 1138821)) (node (lf 3825606693) (lf 1008913528579162128) (lf 3825606693) (lf 3825606693)) (node (lf 680003) (lf 116561655005256) (lf 680003) (lf 680003)) (node (lf 2056413) (lf 1044920335231418382) (lf 2056413) (lf 2056413))) (node (node (lf 9597722763) (lf 8523849825) (lf 7674728330355460833316) (lf 9597722763)) (node (lf 131403519221903) (lf 864786790463569966) (lf 131403519221903) (lf 131403519221903)) (node (lf 128107132035271) (lf 9150359766565317345310) (lf 128107132035271) (lf 128107132035271)) (node (lf 942187) (lf 1130504673351368752) (lf 942187) (lf 942187))) (node (node (lf 9731956877) (lf 3473695) (lf 7969876246530466807864) (lf 9731956877)) (node (lf 103916265447589) (lf 1135043453861691459) (lf 103916265447589) (lf 103916265447589)) (node (lf 999913480043151502) (lf 9150449850652492824628) (lf 999913480043151502) (lf 999913480043151502)) (node (lf 15906726059) (lf 1130533262801600592) (lf 15906726059) (lf 15906726059))) (node (node (lf 1286299) (lf 3211609) (lf 1286299) (lf 1286299)) (node (lf 1564851) (lf 94568603549726) (lf 1564851) (lf 1564851)) (node (lf 1761367) (lf 8265105231896812109908) (lf 1761367) (lf 1761367)) (node (lf 16577880243) (lf 8707691939896383438856) (lf 16577880243) (lf 16577880243)))) (node (node (node (lf 2483134469) (lf 66528305946681) (lf 7231862348601457147924) (lf 2483134469)) (node (lf 15772000427) (lf 12885426211) (lf 15772000427) (lf 15772000427)) (node (lf 117111747289221) (lf 139652204838996) (lf 117111747289221) (lf 117111747289221)) (node (lf 6510321693) (lf 936833944576983060) (lf 6510321693) (lf 6510321693))) (node (node (lf 112709673787525) (lf 8120967233) (lf 8781587017975575740452) (lf 112709673787525)) (node (lf 3288719377) (lf 1116998268757762112) (lf 3288719377) (lf 3288719377)) (node (lf 7969930299079227113608) (lf 7896017206044386557996) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 7047258181) (lf 1130537658700693552) (lf 7047258181) (lf 7047258181))) (node (node (lf 114910844559497) (lf 3506479) (lf 9003083065844430651448) (lf 114910844559497)) (node (lf 93696104730989123407855638) (lf 123154966773776) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 14027432137) (lf 9371954894725486215220) (lf 14027432137) (lf 14027432137)) (node (lf 130307497500845) (lf 1071984265065775208) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 1302559) (lf 3228003) (lf 1302559) (lf 1302559)) (node (lf 4094074909) (lf 105564659515436) (lf 4094074909) (lf 4094074909)) (node (lf 135804250415255) (lf 1130484879457419272) (lf 135804250415255) (lf 135804250415255)) (node (lf 136905641320629) (lf 8707800026287440527368) (lf 136905641320629) (lf 136905641320629)))) (node (node (node (lf 1006706695) (lf 1121531563521933496) (lf 8560262109091584475156) (lf 1006706695)) (node (lf 130304007577771) (lf 16912449603) (lf 130304007577771) (lf 130304007577771)) (node (lf 15503909063) (lf 7379472334386467536924) (lf 15503909063) (lf 15503909063)) (node (lf 16980353181) (lf 936833944711200790) (lf 16980353181) (lf 16980353181))) (node (node (lf 25840603766799) (lf 3178761) (lf 7674674293757002055728) (lf 25840603766799)) (node (lf 97318457409680) (lf 963882483530252364) (lf 97318457409680) (lf 97318457409680)) (node (lf 100344827939109294114947140) (lf 8265096202707324796972) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 1892455) (lf 1130534360702631992) (lf 1892455) (lf 1892455))) (node (node (lf 46732801122323) (lf 3547567) (lf 8560262136579375169606) (lf 46732801122323)) (node (lf 1515577) (lf 7084360451406527102992) (lf 1515577) (lf 1515577)) (node (lf 14430134419) (lf 7822338327135587500096) (lf 14430134419) (lf 14430134419)) (node (lf 140203773452463) (lf 6051171642093026263048) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 15100780689) (lf 3342709) (lf 15100780689) (lf 15100780689)) (node (lf 4362592311) (lf 123156980039726) (lf 4362592311) (lf 4362592311)) (node (lf 66526963769431) (lf 1130522262853320712) (lf 66526963769431) (lf 66526963769431)) (node (lf 9298276040563618382004) (lf 6789140486433576091660) (lf 9298276040563618382004) (lf 9298276040563618382004)))) (node (node (node (lf 1122313) (lf 139104664527037) (lf 7305703376888051138596) (lf 1122313)) (node (lf 8707709976289488437388) (lf 1116978477548462108) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 44535120437257) (lf 9150449837458353291292) (lf 44535120437257) (lf 44535120437257)) (node (lf 1826975) (lf 891802896575283236) (lf 1826975) (lf 1826975))) (node (node (lf 6420178585566483398790) (lf 3522833) (lf 8707755012281399296048) (lf 6420178585566483398790)) (node (lf 64325255864371) (lf 1144030862041055299) (lf 64325255864371) (lf 64325255864371)) (node (lf 8117504253868195217548) (lf 9371810776238875213870) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 1908841) (lf 1130538759554515012) (lf 1908841) (lf 1908841))) (node (node (lf 47830836371475) (lf 3391821) (lf 9076870070726705397868) (lf 47830836371475)) (node (lf 105565532897460) (lf 9372062961325334003728) (lf 105565532897460) (lf 105565532897460)) (node (lf 119311307530389) (lf 9372081002112122585152) (lf 119311307530389) (lf 119311307530389)) (node (lf 7315726385) (lf 9002749773083725561864) (lf 7315726385) (lf 7315726385))) (node (node (lf 99517413499013) (lf 9664225296) (lf 99517413499013) (lf 99517413499013)) (node (lf 17114325175) (lf 112162400469046) (lf 17114325175) (lf 17114325175)) (node (lf 136904298930389) (lf 1130500272888872972) (lf 136904298930389) (lf 136904298930389)) (node (lf 136905775538391) (lf 7674674273965792755724) (lf 136905775538391) (lf 136905775538391))))) (node (node (node (node (lf 1204359) (lf 8121147509) (lf 8560027918612425900046) (lf 1204359)) (node (lf 7046897701) (lf 1144021517400522768) (lf 7046897701) (lf 7046897701)) (node (lf 1728707) (lf 138551887888456) (lf 1728707) (lf 1728707)) (node (lf 2056415) (lf 1130534357884059662) (lf 2056415) (lf 2056415))) (node (node (lf 7453250302387237781643) (lf 8523817025) (lf 8781532974780047196196) (lf 7453250302387237781643)) (node (lf 16040583343) (lf 900827139937992756) (lf 16040583343) (lf 16040583343)) (node (lf 128106595147913) (lf 8264961087021922041886) (lf 128106595147913) (lf 128106595147913)) (node (lf 1990885) (lf 1130512369932877872) (lf 1990885) (lf 1990885))) (node (node (lf 114908697059465) (lf 3309861) (lf 7969885253729721565240) (lf 114908697059465)) (node (lf 134702591025301) (lf 1144052856904466556) (lf 134702591025301) (lf 134702591025301)) (node (lf 1071978770662473870) (lf 8265042163909842763828) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 1941613) (lf 1130537660848177232) (lf 1941613) (lf 1941613))) (node (node (lf 1286173) (lf 3359067) (lf 1286173) (lf 1286173)) (node (lf 1466539) (lf 105563719991326) (lf 1466539) (lf 1466539)) (node (lf 65427317907527) (lf 9298276023513268551766) (lf 65427317907527) (lf 65427317907527)) (node (lf 66528306159701) (lf 7674728314962298044424) (lf 66528306159701) (lf 66528306159701)))) (node (node (node (lf 9463472261) (lf 66527500640313) (lf 8707601874500905631764) (lf 9463472261)) (node (lf 1417261) (lf 13423370312) (lf 1417261) (lf 1417261)) (node (lf 8412670170696942895236) (lf 139652339056726) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 8389369933) (lf 1062934734143586324) (lf 8389369933) (lf 8389369933))) (node (node (lf 112710479093893) (lf 3195139) (lf 8707836070477622345764) (lf 112710479093893)) (node (lf 35737416605713) (lf 1144019866924638272) (lf 35737416605713) (lf 35737416605713)) (node (lf 8560262142083443753096) (lf 8264961094718503436332) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 7852564517) (lf 1130511270958104632) (lf 7852564517) (lf 7852564517))) (node (node (lf 1543675923) (lf 3424567) (lf 8707755023276515573828) (lf 1543675923)) (node (lf 12416639155) (lf 6346382602065745772560) (lf 12416639155) (lf 12416639155)) (node (lf 14027399313) (lf 9298059833138968330294) (lf 14027399313) (lf 14027399313)) (node (lf 1067481769849749676) (lf 1130538761970434152) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 10671546511) (lf 3260783) (lf 10671546511) (lf 10671546511)) (node (lf 8389107741) (lf 117659287601196) (lf 8389107741) (lf 8389107741)) (node (lf 135804116066455) (lf 1130493675550572552) (lf 135804116066455) (lf 135804116066455)) (node (lf 139104933028069) (lf 8781623031379431981064) (lf 139104933028069) (lf 139104933028069)))) (node (node (node (lf 4764852231) (lf 1121530463204868280) (lf 7674584207470803320854) (lf 4764852231)) (node (lf 97318390243469) (lf 17047249022) (lf 97318390243469) (lf 97318390243469)) (node (lf 44535120453701) (lf 8264925057125391384604) (lf 44535120453701) (lf 44535120453701)) (node (lf 6510338079) (lf 1130531059885998102) (lf 6510338079) (lf 6510338079))) (node (node (lf 9961448981879765196806) (lf 3326217) (lf 8781478938181588418608) (lf 9961448981879765196806)) (node (lf 1466419) (lf 1117004870861127756) (lf 1466419) (lf 1466419)) (node (lf 100344827939109294114897932) (lf 9298167914032467279916) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 7449927751) (lf 1130512371275055172) (lf 7449927751) (lf 7449927751))) (node (node (lf 10182981059645083369476) (lf 3260741) (lf 9076861042636729712710) (lf 10182981059645083369476)) (node (lf 4362543159) (lf 9150395787665754980368) (lf 4362543159) (lf 4362543159)) (node (lf 64327135158341) (lf 9371864829330008408128) (lf 64327135158341) (lf 64327135158341)) (node (lf 7449976937) (lf 8559928836122088685576) (lf 7449976937) (lf 7449976937))) (node (node (lf 123155906789520) (lf 3277175) (lf 123155906789520) (lf 123155906789520)) (node (lf 4228309039) (lf 100067638165556) (lf 4228309039) (lf 4228309039)) (node (lf 66526426865737) (lf 1130533257969762312) (lf 66526426865737) (lf 66526426865737)) (node (lf 2023543) (lf 7969732107153134878732) (lf 2023543) (lf 2023543)))) (node (node (node (lf 4899086345) (lf 1139548160517701820) (lf 8707655926492527198244) (lf 4899086345)) (node (lf 61026184060943) (lf 864777994370547742) (lf 61026184060943) (lf 61026184060943)) (node (lf 57730333810761) (lf 7896125283639350624284) (lf 57730333810761) (lf 57730333810761)) (node (lf 12986944728738600517712) (lf 972867689868099620) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 44531361898509) (lf 3162391) (lf 8707800048277673082928) (lf 44531361898509)) (node (lf 64325255864341) (lf 1117010363385823267) (lf 64325255864341) (lf 64325255864341)) (node (lf 8707854109071898083468) (lf 8265105211006091182126) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 136904835915977) (lf 1130522267014070342) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 10256777044239291965446) (lf 3539277) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 136352328261814) (lf 95667980976156) (lf 136352328261814) (lf 136352328261814)) (node (lf 134704738771141) (lf 8265096218100487585864) (lf 134704738771141) (lf 134704738771141)) (node (lf 860241) (lf 7674638242969750470664) (lf 860241) (lf 860241))) (node (node (lf 125356406571173) (lf 774698305241579536) (lf 125356406571173) (lf 125356406571173)) (node (lf 1581121) (lf 136351656640566) (lf 1581121) (lf 1581121)) (node (lf 1117012018962530504) (lf 936833944040112140) (lf 1117012018962530504) (lf 1117012018962530504)) (node (lf 140204444672183) (lf 7969876222341210996748) (lf 140204444672183) (lf 140204444672183)))))) (node (node (node (node (node (lf 90119) (lf 140204310421687) (lf 8707836057283482812428) (lf 90119)) (node (lf 15503646895) (lf 900799095143686160) (lf 15503646895) (lf 15503646895)) (node (lf 106115557171377) (lf 116561118134336) (lf 106115557171377) (lf 106115557171377)) (node (lf 1007709) (lf 1071941932861472780) (lf 1007709) (lf 1007709))) (node (node (lf 900799099506311300) (lf 1148555360443678942) (lf 7674674287159932289060) (lf 900799099506311300)) (node (lf 91277957943850287122169870) (lf 1116999920575774750) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 99135754491495030974873608) (lf 9371909845535072895004) (lf 99135754491495030974873608) (lf 99135754491495030974873608)) (node (lf 15101272273) (lf 1062939682415673380) (lf 15101272273) (lf 15101272273))) (node (node (lf 44531361882121) (lf 3440925) (lf 9002983982254581809200) (lf 44531361882121)) (node (lf 93091568007182266614972436) (lf 1144031961552699459) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 14027382927) (lf 9371954891426951331886) (lf 14027382927) (lf 14027382927)) (node (lf 1117020816129425608) (lf 1071965573368102982) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 819742003734659206) (lf 3473749) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 417835) (lf 112160655638556) (lf 417835) (lf 417835)) (node (lf 134704470204565) (lf 9372081006510169096264) (lf 134704470204565) (lf 134704470204565)) (node (lf 1990771) (lf 9002803816279254106120) (lf 1990771) (lf 1990771)))) (node (node (node (lf 873778601320824964) (lf 8121147449) (lf 8560081961807954444302) (lf 873778601320824964)) (node (lf 7046897673) (lf 11543273516) (lf 7046897673) (lf 7046897673)) (node (lf 97926681079912863791333380) (lf 136353133035596) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 2056395) (lf 792718756500865044) (lf 2056395) (lf 2056395))) (node (node (lf 42334217805837) (lf 8389599329) (lf 8560181053094384680996) (lf 42334217805837)) (node (lf 35737416622125) (lf 1135007169977540662) (lf 35737416622125) (lf 35737416622125)) (node (lf 119310502109321) (lf 9298167906335885885470) (lf 119310502109321) (lf 119310502109321)) (node (lf 1990891) (lf 1044931880975925296) (lf 1990891) (lf 1990891))) (node (node (lf 97316510998665) (lf 3440941) (lf 8707800052675719594040) (lf 97316510998665)) (node (lf 9002839869819446395028) (lf 98965710602256) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 6510223437) (lf 8265096207105371308084) (lf 6510223437) (lf 6510223437)) (node (lf 7315497005) (lf 1130533263338471512) (lf 7315497005) (lf 7315497005))) (node (node (lf 10478164998020038606860) (lf 3318163) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 2056347) (lf 123155906297886) (lf 2056347) (lf 2056347)) (node (lf 119311441748167) (lf 9372081019704308629600) (lf 119311441748167) (lf 119311441748167)) (node (lf 68727329169461) (lf 7674737322161552801800) (lf 68727329169461) (lf 68727329169461)))) (node (node (node (lf 11074117765) (lf 136905775456441) (lf 8560081965106489327636) (lf 11074117765)) (node (lf 90671650296583557193433100) (lf 14362001475) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 12027736542807803314182) (lf 139654620758136) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 16980386013) (lf 1130538756333289492) (lf 16980386013) (lf 16980386013))) (node (node (lf 7527046280383705464964) (lf 3293443) (lf 8781695104366632828964) (lf 7527046280383705464964)) (node (lf 401425) (lf 1135017065582231619) (lf 401425) (lf 401425)) (node (lf 1663115) (lf 7896071249239915102252) (lf 1663115) (lf 1663115)) (node (lf 15638241445) (lf 972878684984377400) (lf 15638241445) (lf 15638241445))) (node (node (lf 12013723795) (lf 3440955) (lf 8707836088069808390212) (lf 12013723795)) (node (lf 135802102669463) (lf 7084324422609508073488) (lf 135802102669463) (lf 135802102669463)) (node (lf 1008921229187940496) (lf 9298167919530025418806) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 8523735143) (lf 1108015261108060268) (lf 8523735143) (lf 8523735143))) (node (node (lf 10671595665) (lf 3482023) (lf 10671595665) (lf 10671595665)) (node (lf 12685058221) (lf 98967723868206) (lf 12685058221) (lf 12685058221)) (node (lf 9076798002144061472918) (lf 882790748243132424) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 136905641074869) (lf 6051198665889813790732) (lf 136905641074869) (lf 136905641074869)))) (node (node (node (lf 13355786375) (lf 2089211) (lf 8707745990788493377558) (lf 13355786375)) (node (lf 103915460010125) (lf 810733699330375708) (lf 103915460010125) (lf 103915460010125)) (node (lf 57729796874311) (lf 9371756723147742019612) (lf 57729796874311) (lf 57729796874311)) (node (lf 1843423) (lf 1130537656955863062) (lf 1843423) (lf 1843423))) (node (node (lf 10671497359) (lf 3211535) (lf 7969876242132420296752) (lf 10671497359)) (node (lf 12282388627) (lf 963886874261880899) (lf 12282388627) (lf 12282388627)) (node (lf 130306155323589) (lf 8264952088618760306734) (lf 130306155323589) (lf 130306155323589)) (node (lf 1908967) (lf 1130531062973005892) (lf 1908967) (lf 1908967))) (node (node (lf 810733704834072708) (lf 3227975) (lf 8707908152260916215888) (lf 810733704834072708)) (node (lf 8120639541) (lf 7527172381168909221904) (lf 8120639541) (lf 8120639541)) (node (lf 64327135043605) (lf 9298122889031309770816) (lf 64327135043605) (lf 64327135043605)) (node (lf 7449944145) (lf 7231862342004387381256) (lf 7449944145) (lf 7449944145))) (node (node (lf 303139) (lf 3219847) (lf 303139) (lf 303139)) (node (lf 8523341855) (lf 117659824472116) (lf 8523341855) (lf 8523341855)) (node (lf 123709622509781) (lf 1107970729612066824) (lf 123709622509781) (lf 123709622509781)) (node (lf 113039213253971786519593046) (lf 6789194529629104635916) (lf 113039213253971786519593046) (lf 113039213253971786519593046))))) (node (node (node (node (lf 286739) (lf 9372063017957968363734) (lf 6051198666989325418510) (lf 286739)) (node (lf 15436464262) (lf 954870333050617872) (lf 15436464262) (lf 15436464262)) (node (lf 565315) (lf 138551351017536) (lf 565315) (lf 565315)) (node (lf 1827037) (lf 1130500273023090702) (lf 1827037) (lf 1827037))) (node (node (lf 109960827576452) (lf 9408965512754617893054) (lf 8781478931584518651940) (lf 109960827576452)) (node (lf 12819243183) (lf 918841537910636588) (lf 12819243183) (lf 12819243183)) (node (lf 128106595147973) (lf 6641602572536254922782) (lf 128106595147973) (lf 128106595147973)) (node (lf 827459) (lf 828759092217905179) (lf 827459) (lf 827459))) (node (node (lf 10035389090457605750792) (lf 3359007) (lf 9076861030542101807152) (lf 10035389090457605750792)) (node (lf 101716973740181) (lf 1135030264486920288) (lf 101716973740181) (lf 101716973740181)) (node (lf 14966907023) (lf 7527136372163099492404) (lf 14966907023) (lf 14966907023)) (node (lf 7449976939) (lf 1044949473161969744) (lf 7449976939) (lf 7449976939))) (node (node (lf 963870386419851398) (lf 3424599) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 1548459) (lf 136349911810076) (lf 1548459) (lf 1548459)) (node (lf 9002984002601856041108) (lf 9298167931624653324364) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 16443662547) (lf 7674674271766769500168) (lf 16443662547) (lf 16443662547)))) (node (node (node (lf 2483101701) (lf 8121131113) (lf 9076861011850404134926) (lf 2483101701)) (node (lf 7181017131) (lf 12080144436) (lf 7181017131) (lf 7181017131)) (node (lf 125907840344261) (lf 123159530176596) (lf 125907840344261) (lf 125907840344261)) (node (lf 6510321749) (lf 1130511268542185492) (lf 6510321749) (lf 6510321749))) (node (node (lf 112709673787531) (lf 8389402689) (lf 7969930278730879074340) (lf 112709673787531)) (node (lf 401455) (lf 954870336271843392) (lf 401455) (lf 401455)) (node (lf 128107132035209) (lf 8264925065921484406828) (lf 128107132035209) (lf 128107132035209)) (node (lf 1876069) (lf 1071953478740197424) (lf 1876069) (lf 1876069))) (node (node (lf 114910844559501) (lf 3359023) (lf 8781695115361749106744) (lf 114910844559501)) (node (lf 65424767508503) (lf 112159850332176) (lf 65424767508503) (lf 65424767508503)) (node (lf 5436416017) (lf 9298122882434240004148) (lf 5436416017) (lf 5436416017)) (node (lf 130307900154029) (lf 1130538760896692312) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 12684861581) (lf 3514795) (lf 12684861581) (lf 12684861581)) (node (lf 4362575917) (lf 95669054717996) (lf 4362575917) (lf 4362575917)) (node (lf 135804653084887) (lf 698136016694919176) (lf 135804653084887) (lf 135804653084887)) (node (lf 112434676557187076642734132) (lf 9002902895471056437256) (lf 112434676557187076642734132) (lf 112434676557187076642734132)))) (node (node (node (lf 13221798021) (lf 136905641107641) (lf 8781478922788425629716) (lf 13221798021)) (node (lf 90673421238059478307602444) (lf 15033983072) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 15503794375) (lf 8264852999531353325596) (lf 15503794375) (lf 15503794375)) (node (lf 14832803997) (lf 828747553654112278) (lf 14832803997) (lf 14832803997))) (node (node (lf 1171471) (lf 3482023) (lf 9076861023945032040484) (lf 1171471)) (node (lf 106114751783057) (lf 954875276826345507) (lf 106114751783057) (lf 106114751783057)) (node (lf 44535388872717) (lf 7822320301741961707564) (lf 44535388872717) (lf 44535388872717)) (node (lf 16443547845) (lf 1062950677531951160) (lf 16443547845) (lf 16443547845))) (node (node (lf 1220629) (lf 3375425) (lf 7969930297422576746566) (lf 1220629)) (node (lf 16577454263) (lf 7084333429808762830864) (lf 16577454263) (lf 16577454263)) (node (lf 16309199059) (lf 7822320312737077985344) (lf 16309199059) (lf 16309199059)) (node (lf 140203773485231) (lf 1130538762775740532) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 15100797073) (lf 3195253) (lf 15100797073) (lf 15100797073)) (node (lf 16980091053) (lf 112161863598126) (lf 16980091053) (lf 16980091053)) (node (lf 48934106603593) (lf 936833943771676680) (lf 48934106603593) (lf 48934106603593)) (node (lf 134705544077493) (lf 8781316788803793485836) (lf 134705544077493) (lf 134705544077493)))) (node (node (node (lf 1237127) (lf 8389566573) (lf 9076861016248450646038) (lf 1237127)) (node (lf 8707655931444491223180) (lf 900827138327379996) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 57729259986953) (lf 7822284264148849655836) (lf 57729259986953) (lf 57729259986953)) (node (lf 17114587351) (lf 1130500274499485732) (lf 17114587351) (lf 17114587351))) (node (node (lf 10671480967) (lf 3408145) (lf 9002893910262034235440) (lf 10671480967)) (node (lf 1482805) (lf 1117009268907638868) (lf 1482805) (lf 1482805)) (node (lf 121509793800333) (lf 8265006131814288850990) (lf 121509793800333) (lf 121509793800333)) (node (lf 16577781959) (lf 1130534361507938372) (lf 16577781959) (lf 16577781959))) (node (node (lf 7822230220957683957892) (lf 3457353) (lf 9076861052532334362712) (lf 7822230220957683957892)) (node (lf 136901614297269) (lf 9298077826646756917264) (lf 136901614297269) (lf 136901614297269)) (node (lf 102762974726246480931749908) (lf 9371954901322555981888) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 7449747505) (lf 8560027915313891016712) (lf 7449747505) (lf 7449747505))) (node (node (lf 3020201989) (lf 3383707) (lf 3020201989) (lf 3020201989)) (node (lf 17114341567) (lf 139650057355316) (lf 17114341567) (lf 17114341567)) (node (lf 136904298930391) (lf 698140415009931276) (lf 136904298930391) (lf 136904298930391)) (node (lf 113039213253971785714155574) (lf 8707655913298387664908) (lf 113039213253971785714155574) (lf 113039213253971785714155574))))) (node (node (node (node (lf 1204357) (lf 9372063017957162926262) (lf 7305649321597894688782) (lf 1204357)) (node (lf 3288637449) (lf 1116971880478695440) (lf 3288637449) (lf 3288637449)) (node (lf 1614019) (lf 117661166649416) (lf 1614019) (lf 1614019)) (node (lf 1810587) (lf 1130531059349127182) (lf 1810587) (lf 1810587))) (node (node (lf 11476770955) (lf 8523849793) (lf 7969876235535350530084) (lf 11476770955)) (node (lf 16040452267) (lf 918829986596020270) (lf 16040452267) (lf 16040452267)) (node (lf 114912455614601) (lf 7895990176750040891422) (lf 114912455614601) (lf 114912455614601)) (node (lf 106994141370981130044981282) (lf 882802294390292528) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 97316511015053) (lf 3490079) (lf 8707746009480191049784) (lf 97316511015053)) (node (lf 103916265447573) (lf 1135043458626453624) (lf 103916265447573) (lf 103916265447573)) (node (lf 1071971074081079438) (lf 9298023803242437673012) (lf 1071971074081079438) (lf 1071971074081079438)) (node (lf 16040943819) (lf 1071971070926241872) (lf 16040943819) (lf 16040943819))) (node (node (lf 1302683) (lf 3277145) (lf 1302683) (lf 1302683)) (node (lf 1564843) (lf 95668115193886) (lf 1564843) (lf 1564843)) (node (lf 65426915254343) (lf 9150548947436481200212) (lf 65426915254343) (lf 65426915254343)) (node (lf 16309182643) (lf 8781478916191355863048) (lf 16309182643) (lf 16309182643)))) (node (node (node (lf 4630618117) (lf 8121032793) (lf 7305649324896429572116) (lf 4630618117)) (node (lf 11745452171) (lf 12885450816) (lf 11745452171) (lf 11745452171)) (node (lf 8412670172896167502018) (lf 123159664394326) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 6241820749) (lf 1130522263658627092) (lf 6241820749) (lf 6241820749))) (node (node (lf 112710479126669) (lf 794689) (lf 9002947946860493013028) (lf 112710479126669)) (node (lf 4362477613) (lf 1116999922857476160) (lf 4362477613) (lf 4362477613)) (node (lf 8560226109437932765320) (lf 8264952087519248678956) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 7852630117) (lf 1107982275759226928) (lf 7852630117) (lf 7852630117))) (node (node (lf 14027202705) (lf 3424565) (lf 7674737355146901635140) (lf 14027202705)) (node (lf 11437512781245968695318) (lf 136349106503696) (lf 11437512781245968695318) (lf 11437512781245968695318)) (node (lf 15101206733) (lf 9372080995515052818484) (lf 15101206733) (lf 15101206733)) (node (lf 139104127393965) (lf 1130534363923857512) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 10551960982613777399830) (lf 3309923) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 8389107765) (lf 109962706092076) (lf 8389107765) (lf 8389107765)) (node (lf 135804116164807) (lf 698140414741495816) (lf 135804116164807) (lf 135804116164807)) (node (lf 139104664576213) (lf 9002947931467330224136) (lf 139104664576213) (lf 139104664576213)))) (node (node (node (lf 1543577607) (lf 1121531563521802424) (lf 9076861015148939018260) (lf 1543577607)) (node (lf 95119232770189) (lf 16913031292) (lf 95119232770189) (lf 95119232770189)) (node (lf 14430036103) (lf 7895981168451274506268) (lf 14430036103) (lf 14430036103)) (node (lf 1826911) (lf 972862741730230294) (lf 1826911) (lf 1826911))) (node (node (lf 9961376916589078724614) (lf 3211529) (lf 7969822198936891752496) (lf 9961376916589078724614)) (node (lf 864788446912544912) (lf 1008918473160097859) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 100344237589254090412032012) (lf 8265105209906579554348) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 7449944167) (lf 1130537659237564472) (lf 7449944167) (lf 7449944167))) (node (node (lf 29139004465157) (lf 3178821) (lf 8707836089169320017990) (lf 29139004465157)) (node (lf 35737953558581) (lf 7379508356586416799760) (lf 35737953558581) (lf 35737953558581)) (node (lf 16309182611) (lf 7896125303430559924288) (lf 16309182611) (lf 16309182611)) (node (lf 16040911023) (lf 6493893499862860808200) (lf 16040911023) (lf 16040911023))) (node (node (lf 15101075613) (lf 3162487) (lf 15101075613) (lf 15101075613)) (node (lf 4362592303) (lf 136351119769646) (lf 4362592303) (lf 4362592303)) (node (lf 66526426882121) (lf 1044920334828765192) (lf 66526426882121) (lf 66526426882121)) (node (lf 9150688575524852891828) (lf 7231862344203410636812) (lf 9150688575524852891828) (lf 9150688575524852891828)))) (node (node (node (lf 1140924423) (lf 1139548161054703836) (lf 7674638258362913259556) (lf 1140924423)) (node (lf 1433647) (lf 1116999920441557020) (lf 1433647) (lf 1433647)) (node (lf 57730333745221) (lf 9371810766343270563868) (lf 57730333745221) (lf 57730333745221)) (node (lf 17114587295) (lf 1130512369127571492) (lf 17114587295) (lf 17114587295))) (node (node (lf 1187857) (lf 3195157) (lf 9002902917461288992816) (lf 1187857)) (node (lf 29140480991253) (lf 1144030866671910996) (lf 29140480991253) (lf 29140480991253)) (node (lf 8707800064226900869260) (lf 7896107279136445759534) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 8121032777) (lf 936857584546742342) (lf 8121032777) (lf 8121032777))) (node (node (lf 47832447049751) (lf 3440973) (lf 9076897092324469669996) (lf 47832447049751)) (node (lf 1116998273120780468) (lf 9372080975723843518480) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 117112149942421) (lf 7822338331533634011208) (lf 117112149942421) (lf 117112149942421)) (node (lf 893009) (lf 6789194527430081380360) (lf 893009) (lf 893009))) (node (node (lf 125906229502117) (lf 13087408144) (lf 125906229502117) (lf 125906229502117)) (node (lf 12819226783) (lf 116560447045686) (lf 12819226783) (lf 12819226783)) (node (lf 136904298930377) (lf 828747552983023628) (lf 136904298930377) (lf 136904298930377)) (node (lf 136905775538359) (lf 7969822179145682452492) (lf 136905775538359) (lf 136905775538359))))) (node (node (node (node (lf 1597575) (lf 66528440393833) (lf 8781388847497343172622) (lf 1597575)) (node (lf 7046733833) (lf 10469531676) (lf 7046733833) (lf 7046733833)) (node (lf 1613893) (lf 139651399532616) (lf 1613893) (lf 1613893)) (node (lf 1826971) (lf 1098963530759962638) (lf 1826971) (lf 1826971))) (node (node (lf 1155085) (lf 1040481) (lf 9002893903664964468772) (lf 1155085)) (node (lf 16040452239) (lf 918833285130903604) (lf 16040452239) (lf 16040452239)) (node (lf 119311039013061) (lf 9150449838557864919070) (lf 119311039013061) (lf 119311039013061)) (node (lf 1876163) (lf 936845489918836784) (lf 1876163) (lf 1876163))) (node (node (lf 11879456911) (lf 3457321) (lf 8707755016679445807160) (lf 11879456911)) (node (lf 134702322458773) (lf 85771570872336) (lf 134702322458773) (lf 134702322458773)) (node (lf 1712209) (lf 9298059832039456702516) (lf 1712209) (lf 1712209)) (node (lf 68726792478797) (lf 1107999867945271376) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 33537050976269) (lf 3391835) (lf 33537050976269) (lf 33537050976269)) (node (lf 1466523) (lf 109961766567966) (lf 1466523) (lf 1466523)) (node (lf 65426780905495) (lf 9372062999808240975958) (lf 65426780905495) (lf 65426780905495)) (node (lf 68727329415253) (lf 7969876220142187741192) (lf 68727329415253) (lf 68727329415253)))) (node (node (node (lf 10000343173) (lf 136905775554793) (lf 8781388850795878055956) (lf 10000343173)) (node (lf 26941055082509) (lf 13690830915) (lf 26941055082509) (lf 26941055082509)) (node (lf 8412670172895966150788) (lf 136354475212896) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 6241755165) (lf 1130533258775068692) (lf 6241755165) (lf 6241755165))) (node (node (lf 112711552835717) (lf 3219847) (lf 8781623046772594769956) (lf 112711552835717)) (node (lf 4362477613) (lf 918844288233209928) (lf 4362477613) (lf 4362477613)) (node (lf 1663051) (lf 9297978762848117375020) (lf 1663051) (lf 1663051)) (node (lf 6778560549) (lf 891813891691561016) (lf 6778560549) (lf 6778560549))) (node (node (lf 3422740499) (lf 3277113) (lf 7969930296323065118788) (lf 3422740499)) (node (lf 135802102669491) (lf 6641530507245635469328) (lf 135802102669491) (lf 135802102669491)) (node (lf 15101206673) (lf 9298077847537477845046) (lf 15101206673) (lf 15101206673)) (node (lf 1135037413930401964) (lf 1071986464089030764) (lf 1135037413930401964) (lf 1135037413930401964))) (node (node (lf 12819095703) (lf 3285391) (lf 12819095703) (lf 12819095703)) (node (lf 12953559221) (lf 123156845821996) (lf 12953559221) (lf 12953559221)) (node (lf 9076798002144061571270) (lf 792718755695558664) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 139104933028053) (lf 9002983960264349253640) (lf 139104933028053) (lf 139104933028053)))) (node (node (node (lf 4764917767) (lf 1024123) (lf 7969732112650693017622) (lf 4764917767)) (node (lf 130304007577765) (lf 711654507528044572) (lf 130304007577765) (lf 130304007577765)) (node (lf 48933166964805) (lf 7527082315773431414812) (lf 48933166964805) (lf 48933166964805)) (node (lf 8523604055) (lf 1062934734277804054) (lf 8523604055) (lf 8523604055))) (node (node (lf 96216999387275) (lf 3178765) (lf 9002839867066505691184) (lf 96216999387275)) (node (lf 3691421747) (lf 1135019264605519939) (lf 3691421747) (lf 3691421747)) (node (lf 114912724082885) (lf 9371954890327439704108) (lf 114912724082885) (lf 114912724082885)) (node (lf 7986798663) (lf 936856485035114564) (lf 7986798663) (lf 7986798663))) (node (node (lf 99516339626131) (lf 3293509) (lf 9003083073541012045894) (lf 99516339626131)) (node (lf 66524816023607) (lf 9371756716550672252944) (lf 66524816023607) (lf 66524816023607)) (node (lf 46734814781461) (lf 9150539929242110165056) (lf 46734814781461) (lf 46734814781461)) (node (lf 909421) (lf 7674512142180183867400) (lf 909421) (lf 909421))) (node (node (lf 123158188507292) (lf 3309943) (lf 123158188507292) (lf 123158188507292)) (node (lf 4228309023) (lf 105565196386356) (lf 4228309023) (lf 4228309023)) (node (lf 103972048137830297584173128) (lf 1071941932593037320) (lf 103972048137830297584173128) (lf 103972048137830297584173128)) (node (lf 69827109511255) (lf 8560027917512914272268) (lf 69827109511255) (lf 69827109511255)))) (node (node (node (lf 9740205138888510980100) (lf 9335178535360133824700) (lf 8781442902787499622436) (lf 9740205138888510980100)) (node (lf 61026049810447) (lf 900806791725080606) (lf 61026049810447) (lf 61026049810447)) (node (lf 48933703852041) (lf 8265060165114212745244) (lf 48933703852041) (lf 48933703852041)) (node (lf 15101321433) (lf 1044925280483049499) (lf 15101321433) (lf 15101321433))) (node (node (lf 26939175854089) (lf 3277079) (lf 8781587024572645507120) (lf 26939175854089)) (node (lf 64324987297813) (lf 1117010363385823299) (lf 64324987297813) (lf 64324987297813)) (node (lf 14027415751) (lf 9150548926545760272430) (lf 14027415751) (lf 14027415751)) (node (lf 136904835899593) (lf 1044943975603830854) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 118208171532435) (lf 3244369) (lf 118208171532435) (lf 118208171532435)) (node (lf 136352328261812) (lf 98966515908636) (lf 136352328261812) (lf 136352328261812)) (node (lf 119311307415701) (lf 9298113886230101524552) (lf 119311307415701) (lf 119311307415701)) (node (lf 860209) (lf 7969786148149640167432) (lf 860209) (lf 860209))) (node (node (lf 125355869642884) (lf 878296495001272336) (lf 125355869642884) (lf 125355869642884)) (node (lf 4362543153) (lf 138550679928886) (lf 4362543153) (lf 4362543153)) (node (lf 1117015867454570696) (lf 972854493581082636) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 136905775440087) (lf 8707745985290935238668) (lf 136905775440087) (lf 136905775440087)))))))
set_option maxRecDepth 524288 in
private def p32540 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4b0c3af90b4a39f1b948e7848f212a103c0189232a39f106422c91cf245f156c91752e18e221cf296fc6c10e054b761a28210a58f105c963522f8ac2159484a922f20714b6e4798910a5b308e41d452d7898a1c6a91ed23d12b11fbe0d8816e8fd71fbc34887eaa5ab1b9420c8803107e116485b848f212a4b4e01892a8a5a306ac0b752c7809a4b1a967c6e723d94b362ad857f08524252965c6e704214b260148031005a40e484a857f082e1b14963c4a508794b1620886df0b2e1122961c29323c94afe95f92c180ca3daa95fd0b301ee089c112908720ee102c3ae82d9052642d295ec1ab2577004c00e857f02d14ae6130825307514ade4508c1ea56b468c4b252b3802600742c0831d02d9204e40988150dd21812958c61b09e5497e92f8956a55f1a9c3ad52ad84ca031c26484f1212a00c421352ab8026006c35890b30d6a099484a84f1018d4aa620786bb246715842144445882211122e3c419092248ca2e2c5c50c32171a953c54d0b854a963c686cf0d594a8e2b18428a543103c02f84610b3e4a7e948929da52a05ea94dc6cf0afa48d294cc40b03b54a5e017802b1fb54a5693e8968a527166460b52918dbe167c224528f80c6022a946c6c310961c1a945c6c3109a1c1a944c041250f019c045528593b623a2941c5b308b14a0600b8013030d49fe0098188a4fb26fc47f432b8962023a193c32b071a0c9a93dc66d089a16fa8d0c073234149e634b87e71366279c4ec51ad87f246b293bc4a124eb1b14380418f8c2a183c1fa888a8317063c00e818aa4e70d8c1b447db808e07ea1b4cbeb06d22f7a3eac4c10a291d0e3ed869d0fa91cfe3a1869b0e7d49c61c9838b111924a64e389289ac31e8c3d28d608137146c289809b01e924b64aa892ca4df08b414345778aee18aa936c7110eb5025604a80c2a4d72e745cc8357173549a60a08188a4cf1a6434d875aa4cb1b2c2788742a4c7155c3155261814a31fa92fc9e512c6492a92ec14102d9496e04a80f4902f0254063481390261a8c40b50ffa1fa43fc3ae90faa4b31bc410944dd87d6137249ec9e3127908ce13682750466031292bc095018949560cd81950189494e2a78798a4a32594927c9e7139d487e90f875aa49b08cc013524b8822111a924c9bf13a1491e17083a8a48b1bb435645ab829216ac2ac5243872218aa920c6670a2948fe3768065041d48f64f388d6a477258c4f288d4a47312042338dcc9c3b0f0470e498593c6261291bc0f50a2948d620b84a72467010c21e5231894a1c02917c04d087948b63708702a457103c213522993ca258a913c6170c5213d2912c063010d488e5998b2902ee2c8290dc8692435488620786b508e6109a90fc2310751487612a83a8a4371e3c31552198462026407a52178f9a21ea90ac14102d1033633b83fb1119032606480150199484e294810ca423192c21684f4901b219c337880d1115483e1f788670fe6222a3dbc7c90f6e1ab243ec86707de19a444586e9078a191c43e871102e11816334920c89bb08c416582a089b3136430284dca41b219c1f7888c8b4b16944668912a417224c4528da4a413224c6545207914a30fa644c8a51911481662088931885480e9018d6f112635b2901c8a1115a369a900cc41115a302a8ffc65110f947f6262886b0ce61d3444683970e3505c6432887b10fa1e3436486ac82d705ac00b8170a3f701048fcc6d123ef0c6c100408f811e004c04651f5809a10e245fc011117e22f28f9c8670fe6222c30c8798a3e30fe444751ef8d8e1c128e5c419239547b61a18210a3d70fd45a848fb8de6083a464c8c911f547a624a8708a3cf16c422c51e58dce083a8f1c1e30c92076a8f0c7c710b1477e20c84950dca11628edc1bd23b603d28eec04d02d9476e0108188918b23144cb85e0a3b3220c60f488f90ce223a49fc9bf127d475620b91d4a3af105c0278026a3ab10fc29a843ca32f192c3154e1d846209aa000c0090002465a4e9c8c913a5140e27f85030b7218aa70dce1d1c3618aa8e9c6d3009e10ea8e8c1bd030e008407a519782ba465c2f0491b93ce246a8e7c5950bc147363c68814a39716cc2498458a393158c60a51c7804e47160cd809ca3870a3c14583a8a38326fc4cb51bd8c8a130429b84f4a36b141c8de490fa36a243a8dfc867111946f628282a0a377219c10986ed0de2223a8dcc6f1042146de5ce81cb170533ce4558cf2a36b27bc4d451b39d3e141c74d51b18c96162a8d7c1d103ae2de28d6c8670ce61d6444651ab8de6084a8ced19d175946a64ad88e393b6238a47cc9bf11f1469e32284f4a32f465c47b51a590ca21f28d1c9e712b146863798210a33f26a44c5c9ef1315263e47989aa924b27ac49248cd919a263a8cec1c91725464e1e09192a33717848ccc959232f279c4ca5195926e278c4834b5190ce22224e2c2c905662d42385c7110e751c2638486990e15233e46789c4a32708c41385191919e23c4086490592a223ce4f5890491a32344479518f88361074315518d9412009a8c5c54b0b49462605f81f504e5461e392824ca30b0b844d8c231078e0ea24a9c1910c820692469c8d312a522ee45d89b10d2d24ce4e38932925f27bc49751838a9a16328c0c94f22ff27bc4874917935e245a485c8d1121545f60c880a1034e45ee086890513d623ba8bcc4c50a25) (ReplayFast.packedGroup 6 0x212c85c90b70f12022c0148043007e425481c86bb05fa159c214895f0f590c1e851905d25da12c485785990dfa0844107830716660d240989077058a0aec6048e1d1779266e09e856302f61784480894d13354bb682e90a30dce0844045803f25ce212c857830725254b9e81c9087216e0c9c17e8be0860f200c2e2409da16201dc7b5809d259e0c1a48fd2b525510c1e85880771ed6027438484b1027f428c857905d0b32017c858807706aa10443738211065a0d1485c85c5252230e44b48229104226fc48f90b711fe271c0bd8939027e04f41839039063a2f9a972c41708794b4614d92c4a4eb492c14dc0d901bf4a144b3409da10e0d2414d905d0e1212c485790a31cf21b9c108820f06a242e44168597166e020c61c8a530302009c06f8237013a188430d85be85370d2438490a3053612c485785990dce421c8578fdb212a00dc41d87030d8642dc2b0919b2551109e0938084869300f4092808485371b9c25492748517279447e4077a162109c14586e505361abc03b92e7109a42dc35d92e5212901de98d908725ce206c14586e5053603dc73d8e7900ee088483b931323ca468414792ed215e4b441a4905ca5a30cb485c868d0d1605cc2cd83530fda0b8417389d713c227944a68993120217840bd855b027a40e402292d0a6030d448d052e785160a6c37286af0e051ade24c870685174c3c40d90a300b20a6c346868b0d6e42bc145884721724c44962428ba636421c98790a300b203dc110828b20ed1ade987829b0d5e212c85b86b70d7642cc84a84a52636473e20b804926091a3e347868d0d16167c948832f137b25ac97387ec911315fc2c0930121290b0e18b830f07510a6e987881b00ee01ec4de8851108e213485790b9216e4c8485186e5053641dc37291ed2586084482e90b5065a166c36d91ce853742e473d82c301fe4064107821105360a7c1b88889216a220c6085321908e42e442690b70f122144857881b258a1b7c988c597261725ac4b189a713ca277c4c987e7113e178a4dec0f71cf639e4843822120ee1b9c98591e504223f6c14789bd06930d2498891c2a5e3130428c49bda10e088483b92c3216a03dc987930b1fb601dc03d828b21464c4c85c86db0dce08448f2828f25da42bc20c832d04ee206c82e83530b360ba48e790b70d861ab4441870d0fd627744df89bd0e95473e3c487ed13b2275c4f389e512b2264c8e752ed8932211497892d58d821c12145c6e704220cb496190b523ca0a2c147881b25aa1b744b589a713be1fa485793212172165c97653219cf639e41a5834f26234ae498847e99036211442590b9216e220c3c487e8a5db220c3f551cfa39e4aa4976531fa03203e47ed531d92b2158c4f389950bc94c6e9858fdaa6331c0c38486c509694c5e81c9315827a05ea987c2c7261e41da989c6e7041e0a2c1088e7b1cf20d3c130931188120b6a987d2c3216a1b9c96f875f21654c3620582d8a5071b9420c849925054c2e08280f920ee4064984c29123c94c1e3528026a60b13c421d44ef8cda18aa271c4170d8a1294024843b087a13bc27185710c5616bc33f85fea3cf1064371849923cd4b569619233a16a111e36e924a884f42c421386af260a4b549198447216548ce98286b7216e21349199086a5ab4c1441f92d5216e1adc85953058d5e4c0e3738702a6031aec85b52ff8fe61ab2979c05925894a9e3c883a8869f0d2c1a783a8884f42c421386c125fe4b54223c447254e421a972c48f0e094a9e42690b710a242bc85c86e7042247b4196905d0d2a428c20c89c1212a123c22c922f0cda4a9c60a49c180ae4bca34ac6df25c9111e96a90b910361b0411090770dce084410792c3065a09dc14890b50e0a406436d8055088e428c2479095006201fc46e894d1382278444187e90d2a1d2a96ac6c10dc6211442390af210e111c851821106a24b5482e870512b2015c24789e7212a235c018807ea5ff109c977c6e725bd487639c873d10ea48723f8c6df08224a442cf896b0fe24b9e4d389dea5af1b8c38149d38062158495487a912bf274c4af4427a5ce4bbc96b90b90dca10648598211041e0cb41f892f1215e48cc84391ed067a41742cd8427212a4bf624792fb8d8a1c1297cc48f0d8a4bd63728704a5e31b9420c90b31cf61264425885108b242dc2d9886f06a60e3443c8c1ca5af1b9420c8e7b108e421c11090770422083c96188030fee0a2c22c86ff25ae1ab2977d2e725de4bc485c92f7212a42bc37284192166084410792f5065a0fc484391ed067a41742cd8426a5e31b949788210a5ef1b942479274884f015c73d8e79081e00c403f88d711aa279c4f2895911fa4aa4213842902f642dc269855b0ac604ec7ed9039008a0c74013816f012e06c41d452f5841e088483b82912032015497a8702a5e342bc1a8905d00ae4bc497ac6c50d86425485b92f380624aa491ed23d00fd4bc63728702a5df4b9c24c8708888f0164208822120ee083c9618277052242d480c86dd088e258c4b389e513b62354474807f00060362973d0a3216648cc9739086a5db1b1484a52e580b210442cc92e508914bae022812b0356025c12980c2a5d33f6c02281ab02d14b9e02c84110dce47b4108905d065a0d1485c92910b3e4b964b1896913ca26fc46a88ff00fe00140bd52e38042032a919c22120ee)) (q (ReplayFast.packedGroup 6 0x1dc22d90b108da118c857909510a2211442586c511ee10f484390b9216e40e419385eb05fa2f9c2cf806f20b9110e851807708b642c44a1844310a234f2221d0a3088601dc857845f212a116c23689d91ed5146e260862a8887421c4a190a323c6110c7b545178a2e186c28d4443a1621b9c85888452172212c85b8789103601dc22d820f042226f4196903905fa110c51486bb0ace1eb2221d0b1109642dc03b845b04ee211485c87890dbe206c4e889cd137e279447589d70fd21fb485a85950b3e110c14f905d011a022c80c80f7002e0374917c1b50311478e03b90b108c6387684a86c50dce01dc22d8705216134f6857846d08be3dac514d09513b3010c04549cf8262023a4e0c0d911cb279447249bb93b626ea4dec03f011523de36288f6813719b404d4091812203624d9c1bd0311266e08c8086933319cc8c7499781d2023a4a1d0b100ee116c38448f78afe4b1a45ec9ef12860e22446c70f0fda27644f089e7129a26cc4808697001e05ea04ec45b011501de03b807301391a5620582da813b01dc032809c869f158c01c815c813b42c404e8076851b0a341d442538aca17820d5d1e303c604fe3338688813b3dac04e90a300de417412990af0b3204fc40d8847109a42e485b92f30dbe1e24985413f80de417412990af00d6406404e86e72146014c0d585991cf639e409f80a9000640e41a7837b06fa0834187831707d609dc1d48297216a16e614d8446869f0cb41a286952171094e04e8851259201ac80c806f20ba1b9c8518053027e06ae07b80ff20ee102c1be8205261904fe2088e7b1cf201fc46e894d12da4a4422390b9216a0d141bd837d041a0efc1f5829707520c3c1729039102a1654054c02d069d027603290871ed6428c05490af00a6004c00e801f003601bc035905d203223dc04e80f701fe03e483b8fdb027e265c0d584b502d210b4062413fa14616648439039027a04fc85c92f3065e4a7209fd039210e39ec73c883f04a642dc19382fd117a2f9a04ec81b214642bc7b5809d0b7242e441f90b7027e12d44cc802d252e40e40d58169085a223406249998b320d3a47bd0a31ed602a43739318917b19b428d488d825616be1109076869f273c03f40a980de421c208805320ba02a440d8845109642e485b86df0b3e0cbc9488789137902a603590190dce41740298013003a006c73c834f015203dc07f80f920ee3f6c0d592bd02ce05a406280c30af616041308265064613cc1ca82e10c3608340e282cb03b502a6964841100fe235c46e89e7129a2564470896d088e42d42718169033a06ac7ed8093015202ac11e84c90b5e129484a84d32166222636092e08b5f2cb40ea860089c72224966434f80d6406484392c90822014c81c813d133201fc07f80f920ee3f6c4cd80f7027a01ac80c86e70822014c73d8e7909c6425412990b5088e25944b489e7137e22f447b88ff069e2704106828f0b5e42dc17e856702b916be373878d102a20442d7888c9383014c196820502f228a40688010869f014c13b80d5041a0cb40bc42538dce0a4c16c82d5041a1024129834e93331b9c208805311ae23744f3894d12b225b494890b91382129484a89cf0b2a26642ad84291a771a2c92549cf91ba25344b6844493831b9c94692e6933742e42cf832f253d266681c8999216e1aec2b3842893331b0c3c687d70fa2205417083cb0641265e851905d215e166407b80530026006c373806b203203fc07c90771fb64bac0d580c5018609841328997133242e42e292f3065e25a469d89bf040a23fc67b80d502f9266685986e71cf639e441f834f23fe42dc106886f0526137469e835d1aa1265e8598e7b0e0e20ec36191ff216e23f64378d828b730cbc34a413f8b32104491785e1132a265c4c989e7137e27944e7896911b623f4224807f0d161a4400287ad06b205ea04ec6c50d8642544e090b680ef42c403b8f6b013a16e409f47eb881e4bb22dcc0f7093a023a183c03f010d04fe04e80771ed642c418392cf00ee3dac858809d060e03dc19590a320ba017c990813e860f428c07b9087060e41740468085096212a401f90af212a16e481c430781ee017c04680851c3a12c4254803f215e425481c8599060d16e620886e704220cb41a890b90dbe165c41692ec860f20ec4cd409d80ee3dac858809d08321b9424e84590cda0c1c2dc8851108e4b3c85785c30a9a022c021803f212a472481c45b9860e206c3728419093a11642ca908725964a0c2de85b9215e42e40458043007e425481c8563182a1784973858b0f8e1efc4cc864317c230744d38c1906b2277c44a87eaa5970c1c3728419093a1164336808b008600fc84a903925ce212c41f90af0b86158c2a68c14860f1274384409d80ee3dac85890a3013a206c1838851108e213485790b9216e165c3c492cb259e4172965c6df0822017c948896b134e277c3f68e1d865a4b2a183d0a3060e387437e84b1095242bc9829094a61f00fc042459397ca163e2c786110b254c1640d841104220cb41a890b90dbe165c9769039007e02141078277069204647ed901900ba4b4604992d0a5db158c01c85e1132a26644f389a712b2277c214868d0fd938768518307210e387485790a30dce08440458351008600fc85c90952072165c2b18c15182e15342c5860f0b7d387640d8411108a) (ReplayFast.packedGroup 6 0x232e4658010a15f1a9c39d444780ba111a851c0630691425623692f2a10f21a492945ab883a16aa83bc66924e1417643291fea073105c8fa501980de47b27edc07123953dae37391ee829b06640a6479990d21e62443c867110d222e433888a836706540d94439882e10e221fc417087d1c6e435871a90f7219443d487990ca21e243bc86510ed116620c84588ab310742ac41c5832e071243fc86510fd10ee20b843a886f105c21b417d80de05f273dc673090d0236377808c9cf301bc9674a5980d64c22406c3f51019033643380cc945301cc8d549e1882e474a4efc4e90875161601386a5041d06b60d6858524292746472895684eb0194148820e84df09bc1c7827492c7184c28c4959a55246642f2494388ee48ca490c0430922022a47fc09301b123a601c92328b270084061448980ca0c5a14ec6cb239d0a5e1f891848283019491f86ed052e0a7424440778282164a001c00300ee1dfc3b29077216a1fa6149923e8fcf019428745af8dda08422c9c3510319138e01f81ae8913084419e83a8862f04c4042430f898213e20bcc1b524964a540bc428f8dd21c4435641af80ca022a0bec351237102a645f896480f721048e640058c421722001c0771ed6089c843800300b2164c85140038fd241dc03b800300e61bcc10782930eca42d2001c00500ee428c36c84111ed611bc0d785950892259c4ed88e912c6279446a896513ce2564113908700f601bc035830f0b8a406403f92650006026e13b80d880f701dc7b58227210e1fa483b850f0b8a0d0c514400580ee3dac11390870fd241dc18b80a9207201dc85186d908223dac23781af0b2a11244b189e511aa25944f38959000a0c3c03f8031252e4af484a400580ee428c36c84111ed611bc0d78595089225a44df88ff12ce276c47487e920ee026c001800500f605ec196820b04ee0a4406c901881373dac03b80a92072428c36c841108de06bc2ca844912d226fc47f896313ca23544b289e712b21fa483b84e3051e01fc09d80f70136406407c92e881371654148820f04161bb4196817d036a026a187c30f1ed502a67b58077044e421c3f4907701520c5e52c905c861f004c0358921263d0a3e03b90a30db210447b5846f035e16542248969137e23fc0bd832d0fd2278483b41af80ee3dac851846f044e421c3f49077061e0d0c037820b1286259c4ed88e90fd241dc03b8f6b00de089c843834304160a4480c828f04ee39ec73c818b031a06d40108017028e03748e180f701f23f6c95c81af01850c3e03b8f6b214611bc37a905d215e01dc82e80a920723dac113908709124acc85b801d214611bc36c84110fd241dc73d8e7913a215fc8ee830f062e470c2d7926521724a442cf881f0f1225ac61c89a70bee277c3f38c36a4cb0d148f1c6f1041916be60b85af0b3e212485c49d19ed601dc82e90a308de1bd425b8c1713a2167c85c4489a0ba01dc7b590a308de1bd424490afa3c642ba858c4c10a2534f6108820f067a470a244cf6b00ee089c84380a92072428c208846f0a1e42e49488969137e23fc2cf86f5182e12dc2bf804d1a7a082c196817b027605b41b78489187134f63f490b120ed02a603b8f6b2146089c84387e920ee499403580a921720d143788d3d041902a603b8f6b00d64064009846f08224a442cf89650152279c07c895912423f6a4e8c0771ed6089c84387e920ee39ec73c884913a149967b5813d00ee428c2378411044e421c3f490770a1e42e4948859f12d226fc47f817b065a27864f08210a4b326ac4c1c9eb130548ce20786b5254547c60da81e08fcf227c3f34905920a10028f1c4bb2525208e2088822a167486c31581490ab1160e13292648aef160c2bb50b1852234f270ec5670853103c2144d3d8526145a52cc34300de28a68f689e184161bb4148851693af0a4c4b849d1868a1bc440a820d0f2a470c203837c92e301bc1a8925892870a4c919492181ee1fa483b8f6b00ee006c95592ad257d240636c924a81db03b401348238b3211223f4cf6b044a01da2dec57d0c0116be2bf85fc8b27015c82e857586864682287c6f125b9096612c83a88913208c03b44878eb247c2221c071250510f62ba862a8453143c315408d883201c42de845880ef110c1aa90b1087a1b9420c844100ee116c03991ed08b2083c108928b0cda0d1485b85931ed608a4490895512e2122424385cb0ac2170c310854d12860dc404680e90a324b0c60382c520ed164e22190b1087a1b9403b845b1286214485784790fd1110e843843d00ee116c03984430b5e240485b89d120720c9c17e89d9216e42bc84a85610b25274603989bc920342c421e86e500ee116c36187048b5f16bc7b5488d900646822d7d0b1088642bc03b84791c39110e4a1881b087a42c4372807708b610640398459210e212c2f590b708863dac4ec89bd212a40e419382fd0ace2f92221d0b1087a01cc8f390b92506417419790b70f121b9403b845b083211642d3866d0b2a015c2d790b50db61fb422189e1212a253447b8901262d110e85a90b721721e24858840f0d76223422186c1216516be858843d00e64b0c2d7488da16e1aec20790b90f1242c421e86e5083239ec85a88870db6220c6008a5924f21c3435682e90f31110e36d888c887b110c21e92c08fd34bec84a443d9286110c009801f2146))) (q (q (ReplayFast.packedGroup 6 0x488402184b30de6083c8599287251542ce03281312442005c0c481b504ee037447391a3007e010c85190ad213227cc85950ada15a4a5a94fc61f0c5214522c3c587087d109e0329185084e3f8a94ec15d0922000c839929780ca46143b3909ca52b19d40e2529185fa2d6a04bc09704754a2e94590a709624292945c49b093a42ea943c065093642fe83c91850ece42fa941d0c32602417a939c7c70b1149c635c8093006e090c8d4c0ad235248aa929c67903bd48ce37092dea06f20ec8454d3b9a76126c81b4d3ba14a124484b4993907242222f2c0390ac617944ca8993234648a469d8428a46303f40554533898213ca055c093006e133c06b80ab0a6606d40ce922f8cf207728fad2c50b2e47d2910c063010948763238876a3eb25a42f1d1c10bc542b647490aca1730c742c450b39fbe133c01b809301fa103c85c90b30ab6158c46f903b015600fc0ce9214a173103c07e8093099e42cc85c51d18072024c26791d0a3b74c7447451d1881e04f42b188b92173255c21250b391ca22e406b813b245d42b62ce8fc6a10b190c315505b8b322cca81bc4a7212505d60ba88bea06b19142795021965e130490850158aca2cc24e8c0d913a2109273fd05b20b23f4402e8093099e28b68e880d882bb01944f7815d011e022c021803d026228b2561d07b20e642e47e94a2d8006279c8dc8c130a4e30640ec8c03058a41cc2678fd28b3b00dc2ce49d98d7610a249fc67b0a6507a685d859b2195067e33a83f3038905760ae8003033e405c80a86c523e9067e73f91ff15850576810819f000601944f781e90dce022c4de928d042200a4021803d065a476c4e7815d10632144384415d80b60c9c842815d0822117481a909f1fae41cc09e82fd01260ffc4188a2d06d624fc008415d80b63f6481b90ad2126024c09e82fd0ace103c0ae41e980ca27bc00189d903d105760ae8a2d2165485e02186c5087540860019021008606ba8ffc043250d47d64df8516a10b421422e9082a3df019404451ed8dda084401382e70299476e82d845d20b1473e95a8448a373130427a50b9806e167436c925ea04342e403389eb2042425c23990baa0473f442cc8fdca0371b2c187501780ce27aa809c815101e0fcc807c677038939de334868884f739d473b862a833f000c031928f002e00a4021803d007e067c8e78189036a023c07b9017139e07348e99011201e39e40be86e72026408c8dc901b251a09ea8e9c05d02fa1b9c107827701ba239c94291a312ce492c34586df21423f94267922aa3a3239c94291a312ce34ec9155017811e03dc947801700c606240da91cf033e27ac01f803d008600a400190171fb2424c81b8093099e073c373820f04ee4744212895711ca036a8e8c55b0ac617e485251cf80c6067c4f5928f007e00f40218017000642e40c4808f239e04c40e781cd0bfe214442583270006474422e9083206a41cc84f83ff05fa2f7a8e8c32700063f648499037210a41d485684cf07fe0bf43ea8d0ea39f1864307866b0bfe17e44258590a02b405c22e9014a39b040c07e8fd2833f000c031819f203a407e3c087672022461480f51cb9172255a0cfc08f01ee018c9478017031a06240da91cd0006010c01e91cb007e145c4f3813102fa0d0c376820f04ee466402e819f01ba1b649428967249546668cc9084a39b018c4f751cb80c627bc0f4c1e9214e11cc849502188fa11c484c4e838dd6116273fd01d08ce405a561d01d08e64052535c7810ede431a13dc32704f640822cec4cf244109ee17e83ff1a1909e642e878d10b507a6233845d2131067e208817320f6407473f8e8321963f7c81d805d0dbe024c019924b12ce25b494280d901ae09e413d81b5031204ec46581e9158616740db891111860eac0cf81b314d543163c0877b218946e62cb8c16a36f211442587990d5946ae30c86210a29466683a8223214d461e1119078a30b0a4c8bec6ed041d42e685c90a508ba425a85cc47108ca424a4f3c60f13cd42de83a8781214d42d633387d4a16723e400849ef8de611624f5c6e508b1279e309851493cb1b2490e49e3a31e42ca4e9c47913a5277e1dc917c8fe3017c3f849dd88da4a4a347c05f0d1d276e03491d0939701a48ed49c98776461a4e3c41713bd109e01e842680ef01bc03b49bf8dc21c124dcc417254926de2089290935f0ff493949a790ca485a43ec87d0c0925ee362923092ab46bc8db41a5832206920dcc193037121c642f887083e7079c0f941a78322069a0d4c191035106860c881a0834706440d14425881e1092215c40f085506ee0c981ba836f064c0db444988221122442c8611109112e208844a91d311dc474491992aa2462486c955121923d64aa88f4929b26bc4bd48cb929a232a4a0c94d128123764a688dc918f269c463496b934e25aa4bcc9c712f125be4e3896e91e3271c47849a593c6269249bc9e3126d25264f58948918727ac461497593d625d23c5c9ef0f15252e4f7894a927727bc49d49b5937e27724bfc9db12fd23864f388e09173279445c478b93921e2a4d2c9cb0f151a5e4dc8696934726dc34b49a1936a1a5a306c9a50c19267e4d0860c933b268c306494b933a18324a4c99f0c190e264a58388928f251c1c4494592920e22461c9450711004646180109183230400848b991720042463c8c70021) (ReplayFast.packedGroup 6 0x45cc82b805f0b3200dc36c91cf12852b0e37386c713a308441078201052e07fa2bdc08f0066443c07d906f22de15ec8ae85c520b5230636982008af7027c2488497229645b411c9286887b0a9c591411b91c62302019c57b0fd245d4032811b205e27448ae805d088e25944b391a3250a2b0c8068093006645b407e80d904ee47948b9859d2296010c2444033826a00cc8b784ad011d00ce03281351a76452c21e905715864034019811b205e1fa48ba89d122ba111c4b291a30ac6250c21491730d5e39fe37384af0e0934ee02184a301112b0e08d902f0fd245d44e8915d088e25948d18065087a415c01e812701122b0c25784ad094645cc8b788e922952b0e08d87e913a2145a516c6d303fd27464e88135092e023a4e8c7e922ea45b4098808f093a1d9c8b949b984ba07fa4bfc0ab0b3224fe4628968815304f40498033082202a40554823826a023a2f2c66d25e115ee22d89ce89fb19b42df443d807e122208dc43d2266046c148930c887b10f48678061023613de0208084887b087452c9172884f0184043431780c2021211cc4f70c2613f20f4c6f301d2083a0aec29f0dda084a06fc29f22f9036e2bd843c8157017c411400b8de2002a03dc7b10d59002e1a8807a800f001c00580030a2e1fa43c1901080ef1e2495487ed136a2572005c00702ba000c24e901d00ca407a003c06502ba116c0018077096212742548349000e03dc07e91cd261e02147ec8fd71fba109c7e38029088e158c4b291a30a561092003c07700ca0d24373820f04ee0574254849d0962116c00180db00ba001c055800b1fba024c26780371459002e03286e7041e09dc1a480ab00ba084419680df20463f44222896712d24a1493e80d9001605ea06fc05d012600dc06c8e7f250a16644b3844481570174055823901be1112003c0db00ba000c03b806506921b9c107827702ba12a4258845b1cf205f40038fdd2186024c36f9274800f01740f4831724d206d400391d3250a00dc4b392c51fc90c5e02e83171faa3f1c41d867b0bc90c5e02e8093006e03644dc92850ac6259c962904083d301747eb92d12141036e03b815d093a0194001851725861e0c83a409180ba1114509896723564a1404891ec8157425c2cc905880ef01940ae845b0006036c220805d00ee1f9c1a480ab21963f7c36f80fd0126492c4b3928501b209dc91f8516815701941a48003015603f40f491cc8157000c06d805d02ba116c36c924b12ce25fc942896511c20c5c253806506921d9c49f91850262109c055909c862f000c02e845b0db2492c4b3928500ca0d2422084b300860c5c49fc781127e3f4c91f80930135025e38a80969327024c01b89929373024c4c9c4cf13a123fe1f4840c8fd724a44a2407780061fac0ae845b00ca036c03b84a711fe01743c08349158501de06d844100ca0574259804300ee03dc04240778fd6036c02e806502ba116c69d90bb20f601dc0928fdf01260a6c86386ed041e084413b80d9250a259c22292c50b32432c1a8906085370174223827d053501de3f58d3b20f6036c220815d0966264c220800313ce46ac86290bb20b641843768711217601dc8658597166501de85d89b900ee43242c690152075264e4c980da9a77036c220815d09661fac02e806508b61b649258967250a264c3768d3b024a083c13b80d901263f4c1118fd49a77010c4f9c0650109264e2208516927f1e043b3907e8fd7036c2208065230a145a0e0c2e1064106ae378820e81b7057400180db0b96126c94590b700ca46143b390aa81b7000c0d590b702ba000c0d580db00ca0d248e686f30aea083c13b87eb00ca057424880030692116c0e047eb9a764a2c7ee905f0126167402d89c112ad07063c191cd038241ea06dc1ab233206ac0ae80db2516461c84440db82ba12440d5800301b603dc09287eb11ff1e0c83d47eb82ba116c0018781038108e682c8fd700b623fa0e0d0731fa61674267895b12fe24fa06dd1a100ca1bcc10783f102ba124420c81ab00064c3c0e0908b213241ec81d81030ac61fac41d903b2132158c001907b02062cc459b80db0f861ecc15082390d591fae81d908b2192163c193929083830194987815d00060d248e68781000641cc8188fd30ac6133c8108b3081bb1864310851881b7426481d856316622cdc2c787c30f66491438890c4800f037400380da835701940ae81310382102c18b8043096615d48d08341252a06aa0e0c1c100ca46140ae87eb13264a2a3f5c003206e20f43b3908e8383070400180fd00ca1fac1a48fde8fd7000c07e800303d31d9c21341c183d21fac02d81c1250642920e0c7eb00b6001c03291850382000a3f5c2a302ba000c3f590b3026201940ae845b0006418c8539061092242641a4848913e63f7c01f91d12075418e03291852462145a0f4c065230a057400190bf03d2001c02d81c1838241843b39062838304c4032918502ba000c8519221002e010c01f8189096606d40e086f3041e146413b84c101b6239c8d190ad21323f7c943c4cf165d42fe15187eb80ca42fc94541e9a1661f74032918502ba116c28b849123420cb4244803f2462426483090c7207607a436d87eaa463122401f8065069205742488131230a0a8c22d8003253a42b44ab895b11ca238c4bf92310ece3f8a859c131054601940ae845b0006)) (q (ReplayFast.packedGroup 6 0x475c09d90cf043644ca1bbc45b0e1200cc7e1846308f245748b786e510a21c1489986c70436433a0bcc10322e600a400980331f8605e48878221042e041489990cf0dce39e402586c7042241bc82b832d00ae04f403f88d5051605ec2ca876f22da477c8ae859922de2144255870682f3040c8b98029002605e212dc85109561c2212bc6e510a21ada0bcc0331f8629648f2902f04ee015404980f900fe270446a41038052004c00a80331f861b5c1138225043e44cc88790cf009e012c023914b20ae403423d810322ba01640bc906f0686082c13b8291205e024c07c85b882f300cc7e18059027a095c1bb916d205e0a44091820b01ea0cb40bc41038d6a00cc7e1847b043e433c112910f044e44cc7a48f47137a1bcc8178d3d00aa03e412d831500fe07f446b86d1234638748bb4079a2ea00cc7e18f491e8e040c806837d00f2433c4c99173044e08942379133221e3f5c8ae499380f2433c418c45b1ed504ee22d813b106245ba09dc45b00663f0c23692f522b901e60198fc300f201f422d900d1e923d1c10f8217043645cc88791330dce296473c902f20de024c4c9915d083201cc8d08d3d041e27ac196838f04ee165433680d911d634ec93e885102f6170c09d8621238d34ee0198fc325ee47a48a5847522d9264e0198fc308d2118c236916d229645bc428927686fb00cc7e1802b1e923d1c4c9915d06fa40bc02a80f900fe23544728d3b22e6089c112821f2266443c8678fd780e61bcc69e825b062a07ea69dc0331f8603e4049805500e6026c8f24ac3892a1c121bec9bd06fa45ca4dec06d00663f0c112910f052223ea4c9c0331f863d247a38377205e0df48b98227044a087c899910f219e01ac148820b041e0cf41a08699123708040ff831511bf09441d4437d86fa2964887437d80663f0c7a48f47042e433c0358ac286ef00ac07c88b884af1b7402c802b020e08162bd924a820745d40198fc31e923d1c12b90cf043e085c10d802f22e6443c8998a591cf21b9c817906f06fa08f41308d3d00e64574081844712ca25a48d1891b238222e407b810122da102c16c820511be1c0c1bb86af05de07ca46fc10310362144426916f22ee166495485e12296156c27484a10871040e0198fc308b611a423181029173015445c437d80663f0c12b90cf042e443c10f9173043644cc1be840702560b6a34ac67903c90df63738f491e8e34f452c80730a2e04bc34a4257862e095c899431780663f0c1108227221e45cc12e814084af45d40198fc31e923d1c18b8993221e089446f917322da1b1c5618e790dce08040ff807300d60c3412b902f075203fc1a0820d09ba0fdc8ae906f00663f0c1be885122de17144ee853d2445264e18b825d03fe1f6c34c869b061a34f48e1801b041a08ec1a083a891bf00cc7e18f491e8e042c11291730d8e2b0c100805300e601ac18c915d205e415c234802d1173111c2bdd23b00fd0c5e18a8316806700cc040c065069100ce040803322da129e25682978266023a019c0810066010c25381ae806700cc887900d02120a5c837914b081e00dc267857b132640bc049805b00ca0a5c837900d0066443c4de808b20ae010409e90cf03ce08fc45c88df0159264e08c808e8af70204019910f096215ea14bc0810066443c14b84ad096234ea2bdc78122e50a5e019910f251e01047eb90ce81231b4410040818066443c80a91730102088c899408181023f64248914b22de15ec86780411e9202447a391a100ce1bcc107829703fe1b448bb8561202a45cc419831906de163c61842678c1e170a048c0811fb212448a5916f0af6433c02082010da245dc2b0901522e61a640fd8033221e125c8b680911fca019c07b8f491e8e088c89985752342083c0f4906f067a0d0413b8231205e016c1d482671326403280ac08100ce15ec8678041093a022a808c0b904713f9604080670af6433c04ec041013902060408fd98af6433c14dc041035d050636381fe810302447ec915d02820244040857b219e01047a48f470a3e2b0c25941418122116c2bd90cf008203dc019910f1e923d1c36984a9040207fc8b983c71fca40bc092900d0446024c899829b028245d27f2c119012113be2a684ee8af702440928fe5202207ac8b78033221e4034137823f202a00cc8879011095215ea80ad16d176e11f4232917322ba1b1490b85c70c960c3a808d14b00761afc04880f722de00cc887811902660494817916d201a11c411f84cf012646a27f2c13301213f66099916c81233f640484fdd8ac610a27ecc033221e3f5c867804124413f5e10c821522e639e4899457b843245ca048c09122ba019c2bd900d1fab00f4042431784ce07ea048c3170af6403401e916f08821714048808e820745b48a586c5138d024622d906f0b3240bc02d809122e61b64224896523460194081916d0946452c474930f20ad040e837902f0066443c081905a8123116c8378599088240bc019910f095e45b408185170dc201942208517041e4c3c13b8090862f15ec806803d062d3f4601e80868af7023c019910f0af6457424e84971a7745cc3c0916c8af745bc837857b205e018469d84410b3217147ea8fd122e53f5604f84a9095e452c8b68239099e2daa7e8c0610066443c06f876922e934ee22d8033221e04248b684971a7612bc987915d2296) (ReplayFast.packedGroup 6 0x20c5a58f13095e08647984b4b8212133c5a5432b9e064af470c832b1e26133c22e8ccc8657065408e832b169231540518ccc8657117c2308f2506563cc295ecf0301f64ad495e845f257f4aac79252bd82662d2295ac0cf253d4ace3bc8391074609c426692a31dd24a946ed80410482185c31484fb1c0a4acc28292b51e254ace3bc84cd254a376c02092b31d0d4ad62678bb8a5670e8c1cc82191e621b9c107849d132e0a82957d2ab1e254a963bc8391074609c495282251e614a9610b8e870d8e08840fe8ecf0dce4a9410852a3809e010c9518e86815b024c07d80aca55b085410c8dc304b6375a955c195032e04cc954c68703b94a961b78702a53b085c740527189a649c2948c59b177948c61cf86250a1e48c43cc528387460e646d58dcb021246d46e75277a4ee013c0218dbaa4ef371c0208e729bf30d0c9404a638336065c94149ff89a62ee2268c5b106a513361c883a304e22a3c6fc8391074609c40cc8399033649dc948824109a24a741508027082e4a9426689ff0ec6381a4ffc19514c6028c09089fea54b09040ca8a63082e38147438ee90146133c4ff8f13023a4a8e10b8ddaa53b06640cd8584a52f144c945c419004d090694582411c094a4631481990c2e066c948528b847e090c743527787220e8c13886290332185c0cd8eab251637ca6fcc391074609c431481990c2e066c93b8eab1be637e4945d28b25234a1c27d528b9cda09140cc819b09a2134c74b9287882e009a6fcc391074609c4547c199033607fc34f802689a306640cd8a8f004d133694384d1099a37e2943cdfd09a63b7a93bc391074609c493b5283823a03d293bc6290332185c0cd8027082e1a7c27d87791c0a49dc0ff8e86a4ef105c774869f0dda08fc54784cf1e26086479882170e0a12bc6ed526984323802120c2411be148fe116824d124648ee4978282934f19341e589a6927f165c49f92c48bc71bcc03985e2a4630c6c0fe5217814e069a38bc86b0e2e18aa0b2c1650f8e163a909c17f0306009a11bc23705411ee63dc87cb0d5947b631a91e8849f0ae403e81108497093c1c0824a800b19b4002851ca3d30ee405081a6a3cb45047d9846322a1474e86890d708f23dda8e8c64f0f7e47328e7c5ad0a2947361e8887aa187195486151c78ff619bc44551a98ff639ea8cdc66907f246fa8ccc647234905362aa814ca30f115c3ea517d878a46928bbc06b041545d6155822d0e4e029c1265173926e0c0a8b7c4c7238945b636681fea2bb1a8c957514b8f261562899c8bd12460922897c935050d443e339920ca19f1b340fe50cb8ffa222a864c86110be361a49ac9171269431e36886cd10fd431611682ab0499430e1e891a4a17f1f0443d50bb8df20cb41b090a7225d428632383cf0cd20fd48d2888b237e1cb485050b784620b34074875907f20a82859c6cb25c942b61e7864710f542ae49e8912a14f1bb410650a580d60a82850c6e902e126264868988a13b09ac3668200a13315342e0508f88aa1ab24a2c2df128a24cc141506f873a09b2831c54d0b1141861cb826ca0bf182426d505b930a15a282bc0a720ad41662b9862aa0af10840d4902fa05e1362820d02f09ad06a61d98637014e05640d450378dce0832817c979121107ee02581faa0471b1c0fe5021814a035415481b92426407e4788914a03b158c01c919b0851405e3639015808207fa806c49d202d3f5e0a2802682bb01ac0ae4fc38cd2222a4ecc56713b101e6369849f138100ce019807901bf01ac06f402d805a11e47ee4f49891a4b924c9c6d103f9246e369804f03fd236e09b82d888731b4c7eb40d788161a1c09b81e2806700cc7e1902f00aa01e406b910f01fe10e48b9900d2266264c73c8f4920de45dc80a9057042e433c3638f6b245a116c40d885100fe45bc46b88db0aca468c8e085e12552166448d5015887245cc806913301ae443c0198fc30b72085c86745b9809616e2806c0331f86035c110910e9e931b0c426922c8f231e4417649d18ce6222a48dd14b091e45723f7c0450fdd178e369804f13a110e60198fc301ae08948874341931a168218bc049087105d6369804f087d035e06b902e82071c6411d40d780f20a4c376820d202a01e414986ed041e01bc0398013041a00cc7e18f491e8e035c8b98227043e44cc8678341067a246a06bd15d082241bc0198fc300aa01e4081922d0bc644cc10d90cf062e4034015809301f201fc46b88d524522394925844501ae1a4c0ba45e3903641bc8ae80331f86264c428837122de171416c859901ee302403f88b70bc6236a80ac69b0eb619cc7f2410380663f0c22d846302061c127f2c3f5111504ee148813a9fb3012c18f80909faf013c9724e1d89fe16b62d685a70c5534f620581e49a770c640b349c78d8a12844e0c049138d26f626d899d92f22672114c50d0451264e0198fc3005200bc01690cf20ae16e636384c386320802203c46324950df6250870484c3130c38d417985c20d4a09dc12305a9040e362914a80f345d40198fc31e923d1c03c80130052040c8b9813b02f240340248047008a452c8679057042e086c35f910f22661b9c52c8d3d205e101c130805506ee45b4080807f1172235c8ae91a308523f742b3916f22ee12649464377825e0b6a09dc013002e005409d8377229504ee0198fc30d8a)))) (q (q (q (ReplayFast.packedGroup 6 0x372c10880df0fee36bc6f3805d127d2abe4ff8dd30a0a1b840cd819923ae371c36683910732185c312801904220804381836f1b864b3c41f840d0b12378c1ff8561155d4b3e0cc861f07320e7c31281970b7e06241a949ff8dc21b344ff52cd833606648eb845b0a0a4b344df8dd6a59b116c9668463137e3bfa966c45b137e3b92965cdcb08c2371a963c507054223ea2bdc6cb0af54af608581051bf94a1e314861f0a2542e63bf8082918b08646dd457b89ce4b82266c199032a012c0b4432b8e224912041c0831d4e133474892c701063a9c19584cd1d2223142e58199072206541cc819b032e009c20b84190af612cc099840d03b515ee20b8e9701063a9c19584cd1d2200b42bd88c51be618a430b808902663a7c27a84cf157d2316020821d1cd915ee23b857b118913360cc8197099a0d0c0c344cd865606640cd84cd250e172c0cc86170c4a066c74b8b011c4e162c2b18a45004d2c060cc81950c2e18940b490b902cd231622d847708fa3a5c74f86cb236d13361958083099a37ca2bdc0431d2d13367258ea7099a010c01f87e70af63a5c7138eb712ba11dc2b188290b362312266cb011d363a9c72585cb0746187c1cc86251b7e4af42878eb70b86166c4f784bd0a7a46d42668b32a57b013c9604b018052392c2e58ea7032a187c31284410db211ac2cc80ab00be17044b2896d234623742bd8dbf13ba2e2c03f84b9086216760518c228af7010c01f8e9711d2389a195c0831d4e37cc0cb8ea306562c0474d86d90af636fc02180411d2e39b4230821d25563a4474f87e70b3a37e475b89571c9648a402f859f089115ee113846f1d22143c75b80590052065c92f8df91c9615ec4db4b01865600a40418ea71be62c0495e8dbe96032c041958ea3005a18a41d183910c3e185c0218041093609ac379820f132e4acc28c84f525c14af60cc819b043e089c7368e9123ae33343798e97041e11ec9598e9f0b3a041c91e52b387460e648da4b018656020c753802d0d961b343648b00a4bf06540cb80f7020e4aa474f4ccd80b2015c74d85751c952c067368e971d660e4430b839f0c4a087c6df803f1c4e1644194856705fe2f92195c1990336009c34f819b03323a8c01384191d3633340418ea7005a4a9474b8461255636fc02c86d90d6a37cc01b832b0ab6497c214432b9d4633340418ea70336066401384191d364aac6df92b30656187c31292bd1d66089c10f8e911cda0804287901904223adc72585c906de207c2cf8b00a59306640ca8168a57b3a9c95e884f1d224aac963c2271b7d4af675387d7257a12b46df92c7044e3a42963c31b2583087c73652bd8d0e1802959c19903361aac01352a58d96127c8dbc4e70875333674f80830efa3a9a041cdf3005a18a40cc86170336020c1958027082e3a5c6668e9f09ea133c8db8ea30d521b041c886170e7221ec4258702a36f172c74f861f0c2e1a2433d8ad8999b37cc0cd81990106009c195802d0d8246dc3828ccd0e054a8e2b0893e999b106474d84af1b7e016420b8e971d46117c01b8391032a0e640cb8ccd251a103403f80f7252314ec0f0528d9d46106474d84171d2e187c30b8625109a211c75985891d6e16fc2b0859715d146de36089ff89561c124e9c7bf10f50cae0cc819b260d020e01680290656020c4ff89d30dce46da913c57b212946de6df8e971d4611e43608195032e1c1438184951d360164666807f01ee35ee29d81dc999b11e446b88d5234648a496990951d6620fc75b4b698a6a1c124e9c32b1d2e020c6df89ff1d46006401686c1244e2da4666871124661ab439c881b0f0e21b43d88eb30d76274a666ceaf0ed63a7a4ffc019005a18a430f89ff1d3e333424c8d7b0dc2144a6bdc6c1073e18943b58eaf0e2246dc9194ccd805a27fc96a8b698c52187c37086e50a2527fe36084ab18a9020e195802d0d8200fc0418ea309621c1438486e113fd020e74b8041007e389c1c883a304d637cc0ca86170c4a172c2b1858b199a3a7c91384cf08e22ee463d8d770142020c5b44ccd8b961b0430f8625095e1c1437286e31d363adc2df845f0b2e35ea62ac6e70e0927fe7578e271d2e0e4430f83990c2e0e7c312884b108a21447598591237e3adc74883250ace220c17e8d2a865700b4360804f008601347368dbf0656389a266c19b032e03dc07c80f51c190cae30f862504363a442878e790dce084475b8e4b065a015c1208ea30b86166c98a927d12d2425474d848f13d5090625288510e0d00b61d1839104e213341208eab1be600b474b804f008639b46df832b043e086c7538e910d8a129442886e70e0d0cae0218dbf1d46013c73682450c3e189410f821b1d4e3a442878e791d6e170c9488e4a805b09046f98eab099a00a41c883a304e218a40ca86170c4a107c35c84d309f60cac1228e6d0082012c6df8e2713fe3a8c2c58479005a158c4b08c7b11ba028403f8c5516d127fe0208dbf005227fc666847b20463a9a4ffc0411b7e012c1c8839f03f24a3423d84631d4e3a6c372825713fe0c92946c0411b7e00a4666d22b12c223740ca8b87014201fc5978c5580b2015474d81e91c1927fe22d8479251a3a8a195c6170c52107c27d82411be63aac1c883a304e227fa120c4cd07220e8c13886290c2e1de470292a309f63ba49528ddb0082090474392b30656) (ReplayFast.packedGroup 6 0x1894853832d141e11144b4927d262a36cc5358dd7043236ec3668fd9248a201c3cc4a6b8e221bb41cc839f0d822b0c91992450fee0d4a507c45b08d62cf2225c08300de36dc2cc85cb0c3e189422085c11b56024c08d8053141e082453580d9250a259c22584450db2116c59ed2d51bad29ae2cc8dab1b7e0e8c1c8824384e2376c1218bbc941f020c0378db70b32172c30f86250882170408d8b53141e375c235853d19ed283e0ca85cb0c3e1894220808300de17046db859918b6046c5a98dab07460e4429e85391ed633e413580a7195916763fd85be8237046c2ce8a0f01f603fc6d54a0f8106283c0358dea94c706540cb92a8941f167408d8083020a27760358dae932f211c96b459d80ca020a08dc0831be6046c70680f900ca36fa08dc06100da01a46df81071d3e392c74d80f7032a187c312819703ba497c75185c10b3227745c585410b39020e11f802d0236020c40fc6cb0086128c8db40838236298c01f8041132e207c11f8083032a065c111821916e239c4711850f1d1a283c95581331cfa0774414867923b5283e50792b311f5298e08d8085047e04cc08d4a0f84322dc42308e74932f046c59e881f1dca265c7008083023608fc2848e1501f60e8c0cc83910c2e18940cd92ab02664c3c790858b1c72158c50782bb004e2d34020826a932f298c1d183990542265a531c11b047e04740ca819703ba14ec0474997847e046c314861f14c623ec28e481f847e046c01686c11cfd08fe0168997047e207c2218f0e903f046c59e823f1dbe265c3768083005a066430f86170c4a066c1088a6b0d9a0104100802708323bdc1118ec30a1e40648fd831906de3c7c72a85c91e3638d42c8859f103e159c6cb4a6b847e2d2c041423f81061e0401686290c2e046c59e84f5132e110c06f808314d60e8c0cc839103363b94267929f0832009c020826b1d0208fc5dc444381be18a430f844294d7265c01686290c3e037c5358e010887110c28a4a6b8106265c06f811b0c52066430f819b14d6010401384190a2929ae10c8df0932f265c08d80830332066c5358f0f250e10640138041169708640014a6b823618a40cc861f033629ac020929694d7020c08d899714d618a430b8b3d09ea0e8c1c8839904d64a1c47d82a116d62dc40748b4a96e33b9410c8e72969310642894a6b847a04845a48b6b047e29aa5b5d2691be1265e314811b0746187c1cc86e7041e0a844cb8512969337f411f8002932f12744cb4b3d8332066c20b8043004d2a3e5b38b41014e2d22090c041151d046e090811b0c52187c289882581be14520f4c0e90271054e1108ebe8237020c85c812103d23c3c08d876f1e69046e0418121217207a46eb92bd1e1e38043148617023613d477284cf01be04e4597411b805a1c4485c81e91c02066c0cc8419004e1bcc090808307460e4430b86cb23ae49141358e8103ce08fc08d874102e23c3c20c861f0c2e0e7c3128f3b0f321edc3d88437091a3c84344867b104a336a08dc04d1c72375c95e8e010052065426484350a2204e470a8b4d167a27f402a8093015a054c08d41e9824200b40f484438d82106438892450de618a430b839f0c4a468497e92330fee13d43cc87b10e7107a601686c10882048404186290746187c1cc86170c4a4be427a84430aea23ec12b850f0542223c2e181e920464af45b58f171e1a39545b88f1e96d7187c31285c30732223c5b58eed1dc23bcc5b88e5296d7187c31285c316d61dbc7944b6b8732187c4478b6b0ede3d325b5cb6b099e381c6f78b718b36220c5b84b6b96d6166c3b78e62a047187c31285c30c52185c27a8dab1b9e371c6db92831ba6379c267859b16d5110e090861f0c5214640cb8391032a0e6430b88fb234203a42218689081a0782221c399073e479c221835295871b041cf86250e2248cc356884d108e1e624ffc7b110f5048609083a313fe0e649634121a17204846eb80831c0227fc0cc819b15863cd477f86dd1bae04140158ee508c6408a69dc199032a012c69d529184423b2a811c05904092b0e8eb929c824304844ff86290c3e2b0c372851c958704844ff802d0d822b0c9744d7b8d820e4430b87050e121a84425887b0e7104861c883a3204609ac0ca8197024235ec7b55023a0464a440ca819725d714dc0ee52e98c52187c28e52918a72408a918d231087a2d1e1558b46a46348c45a15023805a0e4430b873f204621ea918c2bf169d408e01686c10e7a1a841c881950732065c811923125ba04842069290a5cf085c1108e70a5bb213438152d18336065c29e80f4a46300b4360873d0d4227fc1d183990542083a811c02d0d821cf43508704955f0e441cf9023151e012c19249ff805a27fc91886c1155e4b82967d2cf08da118c77052cf9db611e477d52cd805e00ac6f85231805a27fc85c80831bae1c4410b82211d023b2c37686cd151e48c45b4c0190d5927fe01690b901060e8c1c8826b0d9a4b344ff8b691c021bb42828eff00b204149678f3b0dbe037c1078e1504ee024c93a52cf8442143c7654b698dc200b43888391074609ac366861716d23dac29a873910f61ec43e086ad003208025b4c6e10d9a1c0a557c6e116d127fe04190b9005a1c441c883a304d61b34966819b0332475c6e38dd70dc214144ff8dd3155e009c356804b1b661c0c2b1881b1ba6)) (q (ReplayFast.packedGroup 6 0x7d408b8f1306fa376c24b8f03095a3c940548ee90d6a116c8fd8ecf107a059c71e901d0b2e16647a3817d1cbd059e0cc8195063e059a1bece6301523ba401881f508b6045c7898225044e3aac7678d3b1c7a0df479f91f91e8627644ab9229088e3864035829125a10df60548ee9230a1bb4149806f041a499472f832d006604f495040a9822e3c4c0548e05025a13a2054c1171e2607d42458f030946376c02c84a11e621b6424f8f2508b6066430f86170c4a066c1be8e8723ae013c36987071c7a089c035806f1d9e386472f85c123ee16640548f430b1a1594572470786fa3a1c369804f022e3c4c0fa84a31bb61284798822704020c64767437d822e3c4c0fa84a31bb612845b541f5822e3c4c0fa82971bb507d63838ee9022e3c4c0fa8f310d8a1b9c1be41f58e0e3ba40fa8013022e3c4c0ca86170c4a065c10f8227044a3a1c7678eab0da608048fb840b026e4b9418c81e10d0e1632383c1f500a6004c3838a051d5601ac0328e191bb603fc112821704423cc47438ecf0d8e33dc1004a8f825a13ea502c70703ea045c789861f0c4a28146ed806700c64aac7818e5f1e4a17049494a05822e3c4c0cb8137032a37f4113821b1e623dac74349c7832e04dc0ca92a88e0f07d4009801f0e0e376c2318e0d1e051c1e0fa80671e06117c7928117255d07d608b8f130e0e3cc471a8ee903ea11ec23b92bf1bb507d64e38e050e0e3cc40168d1b1c6a3ba473f8deb1c32024c35a8037081e185c31484fb07460e440ca8c791bb603e45478b41140a09cc02581f51c7a2d5c0ac8151085201548e54c799cfe38d477486170c52271c27d8e05022e3c4c1d18391032a1894955803f00823c942c58e3d04e6158c63c8d77014e333a6f5c19b032e37aa73fcd1b138e00b40cd81971bd638d477487071e6206640cd8e191cfe11849458f029cff346c4e38e050332066c8c680f9010e376a71ac19b0332105c013819b0332475c74387071e62010c10f8dda9a37346c4e3c1171e2604b43838f311c6a271c731cf031bdf106470649c78e0e3cc408b8f13032a066c6f78e3501860974743821f138d38d601e80471bb6087c74344e9809213a492a4def8e0e3cc408b8f131be213a47748461022e3c4c6f884e91dd213243838f311bde3f446ed4def8d6a1b640188def245537c61d18391032a066c06280c9008e09b26f7c05912ae36ae91484069a3700b408b81371e251c1e08b8f131b561c1c4e3cb4d1bb51c1e08b8f131b56271c77483a307220e6430b839f0c4a1b9c1078707083246d4706812f008e01143828e871c7a1b0c7a183290b220bfc2b38d1b00fa2d6a383c6e7042236ac5b88eab042e08847438ecf008e1b1c100836f0e0d36ae6d58f03022e3c4c2838e191c0a37bc6ed80f90dca477c016862907460e4430b92fd0e121c1427d8ee90d8e09cc09b81171e2606542a38a8f0bde11e47924def904600b26d5c02d08822dc6314861f14b24b0c28e4b4d82523f4208bc6290c3e147c08b85151b562d347028b710a3e0e8c1c88def04da049467c4def9bde2d3470280491b5612440338127010d36ae6ed8dab1be1090636282409c1b06640cd8073004d37be6f78df1822e187c314851f0a2937be5b8851f0c2e18a42798b4d1c0a37bc6f88dab1bb537c61d18391032a066c01e812704da032a6d5c11716e23a1c28f86290c3e085c75580731b5537be28f86170c5213cc08b8b71169a38141d183910c3e33e492a826d002636ae8c28518822f2d34702819b032e36ac75581171bde2d347028dab1d56045c28f806b1be137f694c8ece9be318a430f819b032e03d414a85129bdf01b46f5c29101e936ae5b88b4d1c0a147c1d18391054609b408a8cf98c52065430b819b0192030c02484f296e3147c314861f16e22d4e0358b5299ef00c42dc831b1c7a3d0c91e89d896e32d3470280470a3e18a40cc861f0336009c20c8515169a38140cd80470a3e185c314819923ae13cc08a9254969b147c04f8b4d1c3201ac531802c96d7087c7984a63852201ac8c28a62969b033c28f8629013e187c5a6808316a701cc28a4b4d819e147c314861f0a32033c28f86290c3e0a4c2c085149697116c03f4b3d8cc606e2531c6290c3e16042894a2d8c52187c047849b0a252776753846f1d351e1e23d84831dc1160603988fa889706540cb81da888b019c28a4035810600d44ee427d908e1c0a12dc01f0dc22b0a121c6c1137d00d6041803500e6372a01acdbf0486374c01a8dbb255a112a01ac441019e18a430f85151b7e00d413e8ddf04ee429c2228dd7065a1bb4041806f1b6e090c6e984411b56046c00f825b1b8e4b2c9388ddb0e221b343ad924511021e1c40387f11bcd1116041806f0026007c1d18391028229ac138425b9b7e020c00983a307224a941388a2d255a36ea01ac083023636ac1218dd30896298c0378db70822024c029801303320e440ca839f0a7a14e406c88e7167a00d445f813d1b664b2495d81670b0211146eb8f6b04b60c8a01ac035006e36ec4f08dc6967b110434981e724ea36ec4f08f6b2596375a507c195032e0772225c4412569111622086d9259649d2121c441019e18a430f8515010601bc6db85990b96187c31284410b8236ac6df83a30722112c13b827d1bbe090c0418dbf0dda1c443ad806f1b6e1664029801f073e) (ReplayFast.packedGroup 6 0x1d1428e4121832a099409080c9009213ac25a41f39d123d3410d89971da504ee3608063073e189404d81670dce36bc22d813b132e39e496e8de71b6e1e6402d81f3065a4684108820d1b96007c12d82770dbe26dc3568ddf12ce1c3444189bb0e9507ce03186c10276265c6f386e725ba378c3c4861f1cf236dc22286250b86059c22d809b03e601cc12d8dcb1bbe220c3f8413b82ce018c04d84450c4a04ec6db806f02fa49ec0f9d2c316e218a430f91df0a3104ee373809b0c52187c09d832d047d04ee36086e70e06018c04d84450c52187c0f9813b047f468410682930a3904ee031813b1b7605cc6e186c10dce1c0c2228dd303320e440ca83990c2e0e7c1a9883f0ffa378c191887b05f608fc0b7804d1b8e158469588931a5108fe0b384450c52187c30b86250b12123c25085830886144a0f9cdc31ba605cc1c883990c2e0e7c3128db303e60d4c41f8de30b1a0c942b282fd17c907ce0b98dd30c3e18948d08dcb0b82133209dc04b022d048e0278116805300b401486290c3e026c2258123230a04dc28c41238052112c04d8073026e4a7a04dca6300d6048c6f5402980c600a404d81f304f9026e6e1823f1bad00a60318445022e097c0258047002600a40279185063e04ec04d8ddf0eca375a04dc489093a01542748f211c023b9423c809301f201fc45c88d51dfe239404d858089d301543c382271c5637dc75d8ec711d203e491e431f8026461418f449d9da6089c79a44899c2a089c708444b832a065c94c4121832a066c0904445888a271c314861f16a511168c289c7063f187c3148a630a310a2e255884b0e1109f6765821f1ce107ce11381f2847f08741138dba83e7375c10d8e8082cf1b9c96a412184ca030a054c6cd04d207fa031c0a900c606640ca861f0c2e065c8518083031204c404781dd0bda1a240be8444815302a401f844a815307cc05492ab0962023c4e7812504f902a614581670332187c312819b0152122425784a9093a1704032802709d2048418f87068243019431286170b16059c7108e571ca6158c11f8e4b010608540908e48847f0e441cf823e89d3019431286170b16059c1c8839f1c623bec76d8563105a08fe11f84e906420be4550482d8c52187c30b86251d36020c10a812104f51c1e03286250c2e162c383882d1d46020c10a81211cf920b60328b708e0f066c0cc8065004e16645748b7114260b1c35fce270ac63a5a274c23f14b2001a266c59917f1122614586c10c52187c244808900c2019c4df851c815302a48f7848980ca0c7e0988125010502a67638e2b1c9e187c30b8625095212742c58ebb0b8202a475f428b8516004c01e808302621b040ca861f0c2e065c3738705095e1a240ee428b807a010c3148617255612c427a8d7a83e7059c2258013007a020c0988041008600a43f481f3099a393c715828b09123b1a145c013007a020c3f48ed30dae010c75d8029128611dc4ab9229051602ac75f88fb23420c7c148832d0b2a384402d9314899b004c01e80830fd204c40208075043a392471192770d6a122473e883d08ee40742ca8599063e39d20f9c391073e0c8472d8e391d963a04700813d05f207cc244d2ab145907ce77286bf1c72065430b86250b163c841a7856311922d6c630891d014207ca225c48900ca0d24041412184d20482222c61f0c4a04d40478497095a16fa18fc7e90c52187c47d89ef0522125c28c423f8082045a0fac13105b5059e0fa8167007a004c225840b010507d60b38013007a04c4041416782ce06540cb92990262059e0b381f502ce0214092823e83eb18a430f81f484fb18a430f808303eb01842224167826627ca08bc25f22d902a62cc8563185900b60cb81171e2607d422d80a91dd200b4743803b0d7e059c6ed84ad095e125c7928f311e061b6410c821d1d563b3c09a827d1cbe02ac4b291a31fba38f401f8b0084fb37e4910416782ce00b474381171e26085c09b8eaa82cf00b47438195032e086c767821725323aaa016c0a91dd207d422d81171e26059c0098029008e0104025802d1bb638f413e8f03092612547928f3111d20c7c4b088dd00fe015447d82911c3109f60b380411bb602a477481f5022e3c4c02c827d1e4a12ac79886d9099a36ac46a44cd83ea0c7c0b380411bb601640148b4a863f059c0208ddb0026011c0168e0501ee03e46f58e1884fb059c0208ddb00b211040098047005a381401480a903ea116c2e584b904fa01fc07c8a591c3109f60b381f50082110405485cb09721b1c774804b1c7a158c6ed80590052116c46b88d5234648a44ec90951e863d1c18f92d682cf09f47ec81f508b6059c79881171e2612ac79284951e0612bc6ed805904fa38f40548ee90ac60c7c31286170b161b1c1c8820106363b3c1be8f470f1a46943e8437d905a24fa18fc81b107e24fc019427d822e3c4c0fa81671e6212bc6ed84951e0602a477484ab1e4a1b1c22d8391073e3d0c9698957245242547a386e3063e080413e8324863f07d408b8f13095602a431286170b1213320b3c0a903ea045c78986170c4a0df46ed84ad02ce162426681171e2607d41be8ddb095a3c940b38f43106602a477485610c4a185c2c484971e061b6435a845b03320e441cf819b032e38f401c8fdd12ae48a40558e5f00c6009c34f8aef04020c941b7818682cf))) (q (q (ReplayFast.packedGroup 6 0x24bc14049cf8cc6273a63cccdf11ba3232630c7fd13a105761fd867702ba03325fcc725045a09225f2c933051128160608a0496e3313c06a8c5c96d7464448a4b5b821a23444954817902e32f2580c0ef16012d5e16e88bc81e30f8c0dc40ed81e203b25a9c8a51ad50cee1c3833a969b1d640664b4ba2ee40924a1c0d507c6250a5a4c9291211205e46e8c6a8477496c009881681d703ac11d4b41a1b621bc86f41618fa20c920afc15f02c2009a584c17302412c060758026919317c4464415d82ba46ec03781c495df0e741c7832295cb12ec27384b895870b943cc4aaf86460c9402581fe95431c946694a6b85ca1ed48f9471b898a1c6a531c2e3004d28b63e28854936326c417286ac940b194c0d948079016201a4f7c9d905412776023814093b301ac10849cf81aa06e24e3cc8103ce36224ddcd0301aa32924dcc41b1691259e1e38966936f021425b48dfa3021002186c3c7061a237a4d9c049087d26963c986ac932f033c0b9929492db0194105496784da258618683a8911f19dc1fd888e82c7058c0d948d78eaa1ab2403c8070d591ca639488d6928719840dc491f8a6a484248ec3f3075123ee4548da491cf011c4dc48e582ee19840db48e1878e058c06081b291bb19048f448d9840e1ab2400c7f710021ab246bc0a5049923563368518919311342e248c587c6408226fc65109bd22fe23c91c88aef13042bb44438cb2110a07dc0fb24e122e603489b290c700e47ee478b90c61e2a416c863134920761dc86bc8c3f199c30f44e98cce13a21c1c3cb07050cde1de8336863f19cc18f427d8c8a09f208bc067022d1fc623c92d28fdf00e44ec400b8b6a002a3c3c05f136d160e33a858282370c4c08d40ff8d9e03fa3a5c3c523311c1e32a91cc8d7f01cc4f7428f87de4834147888a89bf219427384df2486469235ec63f242d1a4e31f8905242d18a63348fe48c3f130429b85188b4b0ebc15e84008b0f18ec8f441e78c7e079a2c1c3f701e607122bbd01b09e913b630a81b2833f06140cf44e98c8a14dc34444cd8b4a06da087c1b9203e043a24ec5190c261a2224ac2c113bd112e06781b8888717348c544078cee0fec44543838f8221e219cc3c720de0c8a19bc641034d0c7e3a987f9110d09f6260853709f109ee295810c836306c428c425b809a15dc859423f8e6e4172102c74d0d5907ce33c81e283cf028c0d341b1a4b601b428941538ff24bfa09ec3fb201d04ee27084ed0c55048619c8383066d011602281b125c61fba08dc1430f21045e24b8b4c81ff01342c340cb8c96130427740558332066c02a40a9803e1ab203fc399237d018e5938159163d0156023802680a7187c1cc888a806b1ad4915402b89ce2782014c02d0052014c01a80550136020c0398053006a015404d808300d600aa02ac05525823a9a02ac225253900ae01a86290c3e00ac28e403580a6018c01a8dbf1bae026c462402b8e22014c1cf86250dda015480c80a9044a085c77f8e151cb63a04208805901fe1b3404d80831c02007c009802b0126491410081ff06320c6c11e8e390f3204f4932827701b2239c94288e1117e259c46c80ad0d26101c03f84c91dca116c4f040a980a601544ee8e9b1d4e333410f86d91cda492c04d896d023637cc46e802b00fd015602a8227044a3a4202ad2911d4d014e31483910c3e185c36080550136020c05486e300e601ac029871124664b5441f887b0e7214d428a405380aa026c03180350196014c75782211da5014e0318055013600d4065808300e6045c4188052822f054c74d40538dba018c02a809b006a032c08b802b0106014c08d8204822f37cc1108df6819702a43608996815302a402a809b00de020a054c6e700aa026c04180130d820804054825b0e060dbc1d1839900d60a8410640a98d82015404d80830026080400f83a307320e7c312835325be01ac10682a10e221ab43da87988137011c05440558d82018c37380551b7e36ec10a8dc31cf21c0c03182151b8636dc428884d108e378c6f380631ba64b5404d87831b9d026e22d84950942372c6e3805f136e00ec48f40558dce18a430f86170c4a015473692e71cf2392402b92ef1036214442688471cfa3a2c74692d508b6026c24a84a104f64a8c739409b8f06000a02ac21b042e3a4408b805507460e6493290a50a1d01561cc861f022e46fc7578e791c96079c37386c1073e189475b809b00aa1b6c4418e9b0b923acc3cc84110b3e1e2435e881d0195045e37392331586214494640cba4f22c2438686ac81370e6430f80551d6e39e472586e70d820e8c30b862508821064039858104ae3834561808305423a8c2e191b5009201148d986bf0b3619ec34485891b29015637386c125b900a601680290c52187c04d8167063e032c11f805481970c7c09086c10dce1c0c09d87dd132e20fc0f9811704be004c557405582420c7c7838063088a059c0658f290c52026c30b861f0c4a386c22d813b04fa4b3402a431f8dce4614149801f00de29ac106405580aa381c7a680f9244d09f636086e70e06059c22d809b0c52187c30b8625022e097c0258123002607f4961821106de386c7948f071e9a39047768ed300aa158c1be41218c3e1d140b3809b0c52048411fc4950a31048604d823e819706540cd8265024204bc25a804909e2032a11fc6290c3e) (ReplayFast.packedGroup 6 0x24a412581eb06460e545fcc2d50819272674883b901420aa41168e8b09132d2412642878ce60f8c0c983ef077e217c1dd822d1c0a4834491874517f20a1c0f5893109120c8a0c3c9c9171901a6034818693932f5474889c918810cc61ee892f127619d41984e95809202526d2c8190b6a19c40e243139b4a0c4a539ca731b9d322692d8013012929ce6448a73149e3a22644ca7315271f047384a739be648145498c8b14e60fb47438c8895272a4c6204e818c9613ca549cdf317aa481454989c9814208b415a88dd121224a44e44a93800a0fb466e80051d2e2a4c7408e949d2f1f1474ac8a519b53a460028bbe9a930f741f28d489d1b248c48183b901423a2c126871d20b938161f1917f125e06e414386571c093a2e1dc8587138d3a266fb910e9d0f1f14740c7b5040932364498c8c9cff224c66f4e7d9692091a73ac91512660a024f6c90d13d939ce66e80a11915162e31186150b15397e0508e53921224a41254d03921202841168929048d083e15682b9195d00161078e530e0e083c7298655032a00141e380f71cbe1cb468189b103c5340e1078d030f82369645988a11b4935ae33b918e9a07001410787c11ad6394c32a8195078e03dc0f18e5f0e5a340a72fc20f2186394e0028dce9c631f8c2a584cd8cc213326fbc74d1ca5377e8d0851c9b7f1f0438381e4841345bc1048026932f265c0904313862635aa681c3131363219420380cd0cee1ba46ca4313913235ba12cc3eb081908ce830840c800b083c002823307d603dc507825901ee077416583eb06da37dc37689b084670014205823284b321941e386550e0e0964861423381ee001418983c7141e083c1b6886522ee082c009806f0466340c32a870704b30c7418882590365340e07b929503b908ce1e3823f218621e418d82328627100c00242e3887e05d4024826a800b0f1c002825587d60b2c2064005841e001465489a7078e0fbc20688650626065c0e4840704aa0b846678e73100e0064012816884ab0fbc12a8ca91c4603343a28bfb217630fa12ac3c707de072433b8ca9134e10343e083831a0629ac12f82e3051e36fc19340059cbe0fb40cb8005041e21941e381c91bbe0b841d4825522fa183c30982e1078e065c66785811c6232940de851c9bbf377c7384e73878e0ea412883209ce3310c731c899187d377e10789a70f820e0c681825f05c60c9c6ef81689cbf0014189c20f10ca0f1c07b823f080a07740ca86550e0e430c396826513ca0c4c0d94e5b8f821c1c0ee4005878e00141f6840c994b1bb43ad4005878e10341f4820f01ee077438387c1000a329272bc673237e222c3a688069ca71d4c3dc4ca9878e1f2c3998878994b32a444c8ca49a070f1c3e0838304be0c8a276c20d214e25b43738f8521ba089c8854005841e28a410690a723c645dc105896d0dce01bc16384ed01aa001468187c110a9393e3a48c5c9c97028c0d14e49877a079a107c20f240a0fbc1fd8b0892a70ef44a94e3d8aa61fd43da8ac29c7318740e24daf8de2216a107c20f235a36bc9014df381ee07724d8c197046240644ec821113de071400f8df3136218743888966936326c49224daf9b5e0dcc1078c41235a482a71ac4611f4d36be10782cb1b5d37ce009801b078e07dc136826b0e6a0312107cdf3041e302a715c421227d083e1078c411c3f0dcc90349ed93da21c270acf8710de3e0a107cdf3041e302a703cb012529083e1078daf878e103267ec3611b8a088c6ec49bb8c1e184c28e43619b823a541138ea8800b33ac1b090e10fc6001467e48e189821472276cf571696089c813448985ba230a107cdf3041e102c605430d878e0c3412e831909d90d4632788e0841f31041e3858116a20b84715835106a61bc4107801f00d601946d787fd0912385471144898ffa381c4dd84889c0f1ff4406886705c20f1c66783a9100e094457786cf0f9e26ec703807d1c3e17ec25c49bb914a26ea70fc8a51b01381e7aa8f59043a3d726d7c2e1078e36bc70387031c2b07dc36183229c0f36bc17083c71c0e20fc66780291c2a482443780d51c3d36be17083c71b5e333c9058e0785c2381a6d7ce1524120354244c4891b5d0d465a8806f06a246148f592049c5738ac9024e31832e0b841e383530de2083c00e801300d6071430e86710752094457783210f1a05a43e3880e9c57101c066817d1c4f037c09e4b51a14e478c5a892049c471c0c91686e316a1386e00a80f4840b19cc18f8205237d38669038c409c2b224c6834e1190de3e62706c8911ad5381e66688009c0b1d148df47558eaa40644ec813c97cb03544e7874917ca2452700d0a723c62d426fec065042126c643489b09bf323cc0d14df781e613726f9c3fd240137ae6bb8de78ffa101a584c0f703c50cc6198838705020a0c067888316120712198c331066605cc44181c5019e0a220b1c64f02c5375e8538dd69bc701bc0024ddf8026082a6edd1e31452082c03785c49baf28a48bb85169b9f03dc0f24d77915a35da6e1c07d183136fe00c81689b771d248974da3913a368a0c7c7fd031e21ea6d9c7c10e0d36ae22784b481d70ea409e871901d536568c781708eab1d54378888e9a8332f42c38d409af7028c8bd4d779166368a69dd03721b1346e1d881e699ef113428b4ccf90d608d41d44ccd878e07dc3e283229903)) (q (ReplayFast.packedGroup 6 0x9ea5a0c2b5168139ce43c8e718f360c224e3c3b51cbe271a3e2c65f0f89387e4798e5e9b770f3c11f4d498a124a5269ac3ed1a130dec2064d0786e210324e9c64d13a5340e1c3828299f7056470f4c8d8d321d6a63fc153034319440d04157814206440ab48e189820a4c4708dbb0a3131e63c6881098c31c748be4b71800a32dc62c83b50206334c0f3852b22f52d2e1e2887a83431cc43de887680f7194482e887b0e561cc403d415782ae06825a0c3e319f51e2e3a388830f161a5a4a3c6e50d590bce3df8876834302841dc819123d2068430382f28fd7344c4508d3485e70be417987eb048d055e1d98156902f056461746bda18a2d2435e47db8e3a1c9c82e8c7e8f67352467583e11a0d13b605083b9247d0ede38e872720ba34921d5c94f0b490bc61fa8c6081330a6404c41579206242445e8929070e0bc4123415182a2055c46543898d8e0802174c2e905131ecc8434285843e4362107cdf31882083c9028de7240d09fe1448385050908de5f48367187d083e07b820f046e07845a69202846f0edc00283c1081209fc1db84090782001411b8c6518d631641ac82b903da41c44c990cf168108de1db83c1046e32f415c8d02846f0edc1c5838f041e0f04204823707560d6416f82c718f2241c49b8bbf03da32344378302846f001407b8cb7057202847388fe70fb608dc8388013007a16bc7bb821f21b21b9c4ec420f841e373a198c7c310b9083e1db800507821024107827f9a66351c1ac8da2841f0edc1e0820f0812001413f8c6518ba31ac62c83dd06b208b45a58e8f071205745b8427f876e0e2c1e0820f1ce2064420483ab1be60cc413f8ceb197a251c40b427f841e2f541ee8b4b09da057413f8388866300146848e010661397e1da863b02b206926d1cd331b46337473981ed1fce1f6c8384c7991ba2efa472c3df11c923ee11888fa876f03dc1db81e494e70fdc47d43b7988229cc1f5840d05960a8c6818c79235a0eda646c0a11ca623721dbce7f03da323473f83b7014223744378e5298f3001463c4d03800a34246358cbd102e1c940f68e5e98f3224c8d68d349183013c460433197aa083c0028c65196e34d419888dc866b05dc3308335215606da5a8c00517d10ede5a883b706b20b7c73f81ed1d6623725a8c0051a66319465b80a10e4a27b2539c0f703ca2d4407b82d514e5251e0f68d0287130edc42f82df128e0e244a2893d12160ccc4418c789d6745cc4834e71800a329e5fd835917d12d4607b81e504aa329c5a84e1fa32a0c126d3c017003a021246bcd051b4e0f9446b4ca787da37ca4f6c641077a27b419b48d7858e34146d38be5194d1ebe20e84170b111eae4508c428d1b1ebc34687aa8e9f1d3c46b40978a3a11342a34005800a387c04b87070f820f2c07b81e305020c4a557c7130a39025e6e78005812e46b400283731ce1001604b91ad000909660098168800b001470f8259012d2a4e1e58aaf10fd096607b8a0f0796219417091c304b128b690a88d884b30f2c12c4889864a012c1914005812e0fac70f83cb000a03dc75982e5152621ec38388790c1e184c32881dd1ce203cc6ef871111121d5c516873c9d6f22646214eb39c3e0f2c0028a931d5f2abc43c4a939526387a755c66307ce06da753c03d23dd2cf61f38b3c9d473e14441850f1f11177661f8c2f0bba306274dd281244938e63b88ddc87e3065c1f88343052238e48e1428d832e219c14680cc9d1b37944378ddc9d1714ac0528110811b1464470853501193a1e1ea84009c3f025c8d692049b4b1b1c36183268d4f1a9c35088149b470ae466e4d77897e13ea516ca2d1b4a217246cc3211d2207fa442c6cd0e751f163f288848f6b1f143da88d896a721ac96c4b098ea21d5c35649978d421cea47dc0f30b0601bc2d747e1877e09622d7c5af054108de04a80c3003616bc11b431d879642fa0f5cd7716a635b2081c7e118b2028c66940998132040a0c3c8fb1b45025e07b81870796025c0f581e305020c7404b8312863b061c6d981ea850319540ca8b09218507ae6e78097830e0f2c43281eb000a03dc2018a0f050219548618707063a0c4404b81b28503061c0f589a701ee0f2c002820f06da07745ea8281019a2efc3a289969c1b194482e872b1361265e1168b8d17f63a341ee923a850300140f5835506e6061c4d38bd501ee0774107840306da0f2c14047e181424982140cd49171a2efc6218c3f17f608b43f08e8d125e24ec4cb8280830f310470f8187115a07246054da39b4e368c6b648fb91f6225c7064e1f988207ac07b8e1f03c50cc619889029bd715543154dbb8a6a1afa143c5190a2e131484741eb83d60f240ca8e8b050e19548618dbb1613033438889b0850f3a2c1438e87161237ac1438e8b02ba2c2274bc3f521953a4619086d106493a2e62188a11d0f0a1c60548fb91f635ba48ec2e1123936ee584828783d6065414386550e0e36ec43289991d1136ee14381eb15261c1a143cc4117aa3a440f583c9240a0fbc20682a31b7607245d380d5050d33ee06a8cfa9b77310490283ef149e3a1c9034cfb9b76273a557c3230d9a2aba04bc097075107ae0f58b8c94e703dc4e4c40d07da07720f5cdcf03d6061c1e58a73134e21e443d871d0ca227220f5c005195e0b040508187079629cc07b89a710f233ec38e85871212) (q (ReplayFast.packedGroup 6 0x274c61749318a7246e2493c7a519f50f863a4819305be0f8443082ab118608b4498828292170f94430890311e6327445e484d85022cd240bc1ed1a250a0607b82810022078a1e1cd3103da336a1a5c34b2385004600883ef235a3804008867310ce03ac1e183ef111648343a68753102e1f4e0ca87d2902f00443398e971c311f4e32a8d948eab0fbc4e845dd8da21f4a1a6c4c10a6a13ca043c0611c36021a1a3c103075101a646b80688503004407581c9240208061e88280827b0fec6f391c70319040e1a6810281df024410086cd10f103ae07b81e501ee077448580eb00223b1c326881707de0f040668407081a001407b82c70eaa0a3469a880d068e17ec09e8d4901de144442684bb1b8617747bf484d811e2134042490b9c321d5640b80eb078200441f7840d01ee07741b88755002223ee1f78e00909b010c42648d78042007407a48cba31e269431548179be6004420388170199213628885090965205e4eb8e268fd747e43688b68866b1ccc3de887885ff0bec17c904a8533264c867887681d703ac6e7428d87de0f1471186c30d8221e2107c3df06b20b7c19a40eb81d637ca081c1470fd503ae07b820f078a065c00883ef1c1a03240818407000a0b1c0ab80eb051a103469a8fd31086274c7f8816b17d20bfc7e4428d81ee00448d682d481d70334203819707de0a34206829901d50a3633b80cd080e0b5414a828d069a07123f5c79505d91f1616f833f87be0cd2107c01101ee07740668759041d0a66433833f068e0ea414c813c841f083c00880f703ba499420340eb90ce0cfc1a380ea8f1706440c98c4e89db19342c442dd879a2812008cc43000a2fa44508011181508fe0d98fd904d5046e1f087c48023226461f82dd032a00441e08893000a13b41f9920510ca08fc32a870713a627fc3de878b04620fac171840d1d660ea4427884d02361e440d9801d029616bc1a48229161212e41638dc31d451e2e00883c107e607243d982c717aa2f945d344ed80220b2c15182dd03922f545d383e517c9108e06a810e85bb004444c920505ba30fc1e089d319de0b1c00280f702d60c0c653904303ba100c47d82c717aa1d241dbd0a720910b7644c8c3f00220b74902430b87ca273a16ec3c113a60b2c11f800502d60c0c18582dd08162f543a490a7209d0b761e0823f0596274c18583e906e20b72185c303058e2e345ea8c25076a271c3a483e5014614ac4818909120e24bc47888cf126e044410d8227050613b43c242dd81ee283c4e98303000a05ac11f8865171a309461780a31f96099495c887905ba0c263cd8cfa8607205c5c64011914200420abc993219e21e2008ce63000a2fa40ab8011181508ae987803f003a05b2008c893058e0edc1f58011177e0f0c0ca8005076608bc43286550e0e430c3cd871d03da329c181809f0366053c08d830b075224e4115892904910c0e0028ca703da0ecc1258927126e3b0a117c893188100465df83c303920fcc44983b7032a0b1c0028c4110ca195438390c313a61e6c38e91c305ba0b9c008809f014a06cc0b680191a0a3092008c1ed07660cb4430824b1246249c495892522fe24dc4a688d113860c241818a4b149a293c5d38c2f03260f9c3318b3d036e05540ad913301a6034411788cb0022341493e8c2502f614ac745854b09b2089c211878b0f090ede1e182c7000a03dc16a81c907e61ecc46b87072186264c38e83b7195e2f9464943b7991a1ecc43083b303da39ac899822d17a9055e7318b5102ae224c07b83b71882079416383c513a61fac62c8cbd19aa0ed416f835902b2397c67d8909120e1e6c47888cf126e21e443d83010e3a183c30986510206334c5b8852b019e044410f8ddf0e8a1e123f5cb8d076607b41e289d3058e001407b80a119ce1c741258927125624dc48581a71a8218b416f835910f61e6c18143b7876e373c16387ea9a0b0f14103807a99cf0f1482e88790192264c3de87b11fc21d7c3938fe315b22c223f5c3c513a62efc0f68b8d185e02842c389091252092c38e872720ba30921dbc893076e35b2276c71d070e39ca1dbc371041d055e73182c7000a224c0ab87eb19ce32dc6328d33078a1d241f283b709d9055e0ab8df299df0f141f9c3e91a0d055e16380f705aa224c0ab886107e61ecc6828c73199233bc69c8191076a1d2411689449a0b001407b83ed078a10344e98ca702d634148678da310f6194408180c91f923f4c17f8ff09b471e6c4268eed03da40c483d88170eca31741d98da29ddb316465e8cd51dd30b7c67d4da383da08b47359031128a205c6354d0581ee417443c8103019221347f787711fd90fce1f98dcf078a341a0abc861000a322c66e8d6d1a0a06441da822d0e920f940ab89451b460dc46a34ee5878a274a770c0cf012d340e0ca80ca99d71fd42a985be89df193c2774c9d9262340a461c22d0766230a04bc66d012e2352646c38705be32745a08cea8e171c2c3888c8c9dbf08b45a04aa18e462a824ffc3cf13fd237e1ab88de9d672c3c7598edb879e0ea2769c6cd0e7133ee1da8cfb1cbd3b3e96d89429363065c4d891a49d9716d46a44ec78782065c8be89b18e5a26c2761c30305be2fea3cbc7970aaa0bb24b1c60f12c53afe2ab87989d7721a417583a89d671aac01282ec9cff008400b80c4873f0e7c843427b856a) (ReplayFast.packedGroup 6 0x1a344ea894106d535b67c5845f1f1900460088cdd8ffa46b48f14011802220fc360802f19fa31225b6cfbb138e1d7c7de82930eb5004644f8010951f33f460e423999fa30745b68cfd151e08e40ec8cdd138e0aec5e14cdd9ada04dc267852d0a46363a267c0031f62086c8914239826607645b68cfd026208e42678cdd0a5a43e43bc916299bb33746998d8f03da148c0014a8f96da33f45e18e27057633f40ec81d318822e442ec828d18662a3c6144e2799fa07b40e98bed1722133c1dc82cf1ada2f6411b8c289c473d9c22f8f689c3721bc7d2909f04364462547cd790c962a3c7404e1988f211b4888821b212538364378f749bf321bc6f9cfa508be1afc7d74d95859e10326bcc6210c261622682c6430b12186630c868896d3000c893821b1f69256637f808e899f0efc5b4840c8697088410d907c805f1b1436086c70dfe211c41f881b0696133c4ac802f0076023c11cc133024a08e24acc4cf06961b1436086c70dfe20fc4228958825f192c2c486211d0204bc27d49598e4a25646ca8c13176e2efc2e985d9177a34145dd4c138a8a341a550c86f0ebe0a4c7e2495989d222ac0088b34899f0d2c36286c10d8e1bfc423883f099e25640ec8aa10e46304a550c08f0e462cbc297807d10de1d7c7e28fa51f6e117c2828fae92b31c8c4558aa112b22db6168823296cf14b42988b6692b300445b644cf907e211c36386ff0d821b141a5881b005e00ec047813303b204c409288ab099e1e0c0018215224d133e87e8fef21d6133c2388d78805f00bc84d90cd115611e40188958805f086c0179117226211e445589588077206c7e08fa31ee222ac01d895908be3eb46e1c88d0d7d25662b0895886971b0436386ff108e20fc422834b1b86373e2048dcf043634e26e7c86f21811026437912c86971b043638847107e1b8c42280291e4e42f48958da3042a34e48828065042206ac204834a9b87023c3bc886f0eee459409a91069b4742f410d912a84b3007412c4233878208ca6cac0b905a209ba6b6c137025608e26a0d14910de451a69ccfbb10de3efa69ac1a31a63263c33e4d139bf226aa683c64525621a22682c64b20c533f61e2887899f719240d94ce78c86179c8c14303898219dc0cb88650606033420387310e561d4c4654c7f85e6101c3958c7e99b71d4c33985128f931cc43e4887e989f0ed40d24517989e145a5f2cbe508f611bc8714a638c7e392a19ac3cf06690bae1758ebe8d270e8c014871d072209c21e4c66d239d01de410807686530ee4349415f8792057c531832899af300c2ec8c0698c3066475d45b38b6631820b2c7c70f5e05949398fd70b1d32f67cf84731f7132be1dc81a69957088c11082151edd329e2e985d915d1327630e851499271b3c21f4c8d8afa0c92078c0d501e1322e30e86270a3131ae33685c08d7b186435e4c6180e2116262ec01b0026030a62cc6f30d59313e46a8458927313c449c4be5a1d2118c87949d7939e3e7c4eb8fb896e33e047bc84611ef52da61ca838b06452d460108017018d283e32a887e86c3283c1b04b4f8c3a189c28941638792058a5a3c47b227d2d0e3658050923b065c48e4a4b8c6a277a507ccfd0442089476649cf939e45142319154940b273c7cf89d788c23ea24e7c46f08f644e24e3d0d71efe086c83c49b38d8a4b92084cf531eee04247c749a58ca213ca46cc16911b125c64b885be932702d401340f58d9a405200ac015002603d22bcc57920b125868a7916108de3ec24a2c6cb086d24e636589b29217019c044c04101111f5e48781b68f231e442ea85db18591ece0208426862b0c544b0479198721734618478d88b21a8c2ac42ad85620ab215bca6307510ab61568cab05722d3a158c2b1056d1e2e32e81b88df3301c2ed8c0c8d7b188428e443d864a1e340b0ce9102c10ade21e82b716850ac615882bd175d1aae32c85a0855b0ab45a343e18c221e621e1ce5f25b623921dbc6ab0d3e1f5a181c64d0ce647f443b91a50f6e0e2c3a991be85e71934179428d814e1c9c729881c84930c7c33982490e5647f2124c07b18fe0e2c4454237814e1c9c35e40ef97d203bc8d683ef1c0221340e980ef0ce63a5c8d6920d0e9a1d4c42683ef1116219c11b83c105a238643ed828d1b2a19340b58303187e1be482382af17a908de07786731d2e08dc1e28e18846f03bc339920d0e9a1d4c74b83ef1116203443382371c321f6c0ab828d1b2a19340b583030bf6092437c903b20aa07b466b85d119a909261e18249081640ca1a3c197068e0712117c6c90e7903be07781d3109903be5f48c4307c20f043c5822f109a481443287db076e0fac0748231075216bc00e801323421e44077887b04d604b44f343b797aa1d241578899187e274c0b58303076d0f863c5822f109a07341f083eb240a0f140ab840d06f6274c0b58303177e07b415d903087c30f8415782bb195d1e2e117884d039a0a8c16882cf07c31ecc621878b189e31ac62c83e118b91e2e5ea88610f161d245df83b5045a25145fd422f845e2fa23edc61718c200a2117d205045e3adc124ccef187d08be621884d059e0b4415181cd0f1621841178c4f18ba316472783e7045a07b41d9889319160f143ed82492266249464e422f909a0b3c16882a3039a1e2c1178bbf17aa08b43a483c5076a242c44c8e5f187e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2772008c0450d8a1b0436386ff108e20fc4228117024e0044204802f08f200ec6fc8e0d1006085470a8aa11bb500be6e78da31a71004608b82fb008a004436286c10dfe20fc3718845005e37f440187fd025e40348ab886f22b104be6a0845d115a224c455920309d2357439191630a7e023a017c11700221b14360883f0dc6224c456802f025e05f4032821120ce200c3fe8d69201a166489e412f90de1d7c3bc90ef0fd24532017c117115a224c45582fb008a20fc22f802f0e4621bc3af8779025e43dc3f4915e825f0044422900d0ff6480c2748d5c805f011422f86c1107e00bc119915a805f011422f8471022e22b444988ab024e0bec36086c70dfe158401790a9042a43d4047813522a500be00886c5107e211480687fb0b6e480c0178d62824f045c456883f108e1bfc36386c10d8a045c4228239008a0dac23c812708be11c400888ab112604bc0149131223e3b448938561201a1fec2db85bb09fe358c8428d6e825f21bc3af9129226a141489041279c2200ea08bc11705f60044607411785f6011436286c1108e21141628127025e045c0f7835d197e1ff44508ce283df434486b90db03de1d7c22f90dd0a0a434a08bc12f058a0bec02286c50d821b1c423883f108a0ce4137824503ea474c86890d7022e117c86941f58d8204bc41f86c7108e0ce417d81f4848b0b140fa81efa1b61ddc86a412f824e0bec02286c50d821b1c423883f108a2f0c097834b116e09140f782ff0a5e148c1bb8b732022363a1bbcd0716de0b342c042ff899e444c23c8f8e848b0d8c1ae82ff1a0e34141bb88a1048a1ff43fd8d3f1a8a148c2e784ce86ef34a44a08d42869704c44ac42ff9a6625046a341f586c60d7468588a10ffa0912097c845108e1b1c36086c50022011417d8127178604bc45081f503de0d74271824483eb22840fa91ad11b507d612281f500fa04dc5bb424586c60d7469b89411a9507d628282fe83df07bc0fa911508c63e420face191ad907be88e911108f23e32097c6ff1045049e16282fb008a004436286c10d8e211c41f8845047a049c0fa81ef05b60914393834b116e04ba1a5cc131b1604dc6824245826204dc5b4852d0a4604bc6098d051b1504be6cd812f1b1d07be02286c50d821b1c37f86af108e20fc422881b03de441487590db0696117c7c190f50467223480641ef83de07b43938245085608cc3bb910106ee4392215d1d304363de47c383778856257c346423386ee10ac119895d220e492434643779fd204a4753423388be10ac4ae92490d1a43dc08b8ff083eb0b141bb81f520fa41cc3af877708be41fc001850520e907d616d81f5213611c423c8003026a3dc20fac7770465049e11e82c5008a004436286c10d8e20fc42281270d3607d41bbd0bd06ee41e234dd09b20e60dde3bb82db046704dc00141f5858a11e42b08f75210208f40fa4127908a20fc42386c10d8a004402282c50466086c1ae86c7102e0c9c11e82fb0dfe1a6c371812706ee0b6c0988b6d09c71ff45ff437789c6271a093c12709c63de42b08f86824f08f416d8137024e11c42b081311f6d049e1bb82450eee3fec0938f9c86ef04c47d14233951e31b41198c650eee11c488b4233847a0b6c1bb8135048a08cc23c911698db437c2b090d086ef0b6c1bb81351fe611e41194c65a25215848894a8f847a319240bc845107e211c36386c518de08f416282fb008a00443608a8f102e228469b87fb1a5e173c632d12b21ae09143bb8ff706ee448a547ca8f102f0d7468587fd114234da17dc04500221b1436086c7108e20fc42290c307060bcc19a81a110ee191c17d82c5102e31b445b8c6518df0d8c6664c6598ca3494053852308421c9c7ff914306ee43aa636cc6d116e349a636c36303da423439388b71b11205e40b88b719a9205e40b88b719a5205e162881706c622dc65b48178842445486885d911420b4c8d68cde85f7205c6588cc51992330c2ec84212292445417d9096902f0aec40b8d111aaa31bc4eac1ed0519205e15d88170e4e343c6ac81ed0bb241e444f82d3235a357240bc8170842343c6ac81ed0bb242f240bd1472136176440b404580221b0436386ff107e275465c8d5121860e0c179833510f206846368d0d1a9e33046a6815903da029c393903d008a3f8265cc845107e211c37f86c70d821b144ea8cb9116e0d8c60e82f3066a21dc3238d7d19a233360f68a8e997322dc65c8d1f243a347265cc38318392a3e84890830ac242224eccd87070634824eac0110dfe22b4601494185c23332204ce1b2136086c7d1436ba23221bc88b4239881244aa119cf8b0ac23e62017c6430b1100460088845107e211c37f86c70d821b14017823919fa2ce2008c8450dc620fc423869b0dfe1b1c36086c5005e2a3c11c82c700fa0044119808f16da271c30287fd0526478a17fcf950ebe3e5a119c6ff108a20fc42386c70d821b140178239011e2a3c297807d05fe08cc7c78f951ada1d7c2828f9685ff3dc40018e230ebe14147b942338022199c42284e90dfe1b8c41f88470d8e1b04362802f0472023c34e8a8f058e01f466e8cfd07fa206c1b5880302fa27646ed91a1042231ac84c801b003a004c35e81d7018a05a41498f511b4a08cc7c182ff048a32e21b5c07d103237cc19682fb02fa1afc1b58f9b1ec2166461d436b8ac2) (ReplayFast.packedGroup 6 0x14262128507909213ee378886910ce0d1440844c38246023a212c1171e461dc43bf8f2708563a92204c0410632369c0b6438982520d82044c4ad026a0222129c22306ee3a92093c127022e01747918f3704a60ddc7544253822e3b9c12987791e65094e006886b10ca026c366842b0e7222147018ea9099208f401b82532456256c47180ad01be385a129c00d0d763ce42968ecd104e1a3c72e825306c10176093805d0ee23d04215877f1d6101763bf8509001a21ac43283771d32383c02e890112ca468c3b88ead01361b3439c8df509921a421bbc86b10ce0a4c652426f9bba10ac6e040f78d6a1ac407b4253808212b494741278eca049a0fcc04b098506be76882271bb904a602084ad035d049e08b812708561d7c79941278eda3aa208bc3770a7a0ddc255826f0d8e003420481170252134414b81271dc63cb40fc8e370b72088476441f98fde255c91487870a0d049e1bb84ab0812045c13781290d8e134414b800d0b2e42544b2896923464704110812710421fc41298ebd0b7238ba093c26f022e0ddc25587dd081204a436384d1052e088484a8965234600347788ed7024e16e42b18e44824f00c4093842509f613240fc42978c4618542c4861d08821f742df8e991d4a0a5c75a41658ac2365a094c61d0882188c3ee85bf0d8e21ac43486150dfa1ab4054802300320e240b281291d323a942cb8ae90ac615847148fd91d6904a630e84410c461f742df81290b2e167c283ce59044239e47644129858e284a08bc40906ee12ac13786c7001a21ac43485070dfa1ab405480190712045c74c8ef5108e04a208bc2ef103614d441f884702fa15d41108ea51d6a045c72645759dae3b2472881178d76158408b45359d7208441b782211db1141e363930288131b1c204930289f7188c30a85890c3a11042df8f451dd63c9c14b803289a321a44328fd90b161f42204c02f08560ddc25586c710d621a430a86fd0d5a02a4011801907120594204886510ce2b8c58e8af70e463bac79385630ac238fc7ec8f448813219429d8893113e2c3a1bbc00d10ce219460f835191263072137c6c704de09de0fc85351ed509be13b826f1bb909de36384410c4e18742579017137e048c3d9851c82470e941c9812284df1b1c220861d0c2a188c6e486b904de379413b87090e0612ac37185891baa16fc6f482978ac220842cb8d9684ef37946e486c710d621a430a88650c4609dc6f486e3108a1ab42c48dd51d1a158457942779bca3724363800d0f1209dc6da804b0b720e2417787dd10ce215c74684ab13b226fc4418de084ef206c6f287ef0ace25749248e8d0f5109be6e486c7001a21a44328fd9051636d42c58dd50fa2206c41f8de90b2e40720fcc86b10ca1ce2094c2211d7900be3138615085600bc27d409d8c4e185427a809b09e50036418800c80b70e4c30a83a10c461f1c2c6885106490036094809d001a116c1c983a104de3764780891b1182278421c846d08d20d441bb8f1100b615f42bf832502a31a1c09b8d3c8253003404e81f908b627840a8812904ee373423586871ba909de23784830d0e3bf20fcc4091b9a11846e441298252003404e815108b60e4c1d082771b9a11ac2308dd503f2372213bc00d013a04a40a8845b07260e8423d846f09063b7477e81f99236230421c805b06a215f42bf81e508160c92094c00d013a054422d83a5072604a41b5891b13c202e4015813704e1054691c8dd108de3be2094c00d013a48e40a8846f08c237240948dd082a3003404e92391b9a3be423d8edd025304dc02d4123825204d4138409d813a018430e800d0c4e145422d829680b701e448d400d801a015c37d805b1dcd011631386150246011427c40f79dd6024e2158e9880b71b4c34d400d8d360034239847708f6116c02d92891ba1016e03986990a0e1b4436686b5081e107c31383930c2a188c22c850501ee0104025804703f237546ee8de51b6237846da8591036636b427d85b30b621b5c387856709a6024c6dc8de918f6348c567805b0f12054434b40f78a0a1b340458ddd01b31d746f0400d80ae00346ec845b2511015e36384e2801b11e423a840f08b63c4479184d10a5a3ce435d857523420e941cd832d0b021afc2c191b50a0e14142ca800d01ee1aba006cf370d361b34799870f0b763cf436d8e170b0209dc72e80570a5a3ce43c4800d13424a1406c80931c0604b4357c6870816078a006ce170b0209dc72e8057001a003c06c88eb24fa05ea268c45b09a21bcc7ed44d187360e848d084d10d7d1a6e435886908323162348c03700691a3621c857f1919178633e80048bbb21a443386f1101d16ee434886710921bbc2d8880e80f3013c1d2839300f114b643488650636213c2ee407980f24a9413844ff91262b32271c86b10d210644a344cf991a10e2215c86b10ca097c442440988de11ec76e43779e4611bc6ea436b86d6375477e84631dc50dae1b58dc908da3b721b5c45f08f237321a5c829107a3b6219cc06113350bfe41588291d910bee4358869082e1b4c356426f9e023b9c2318dd884bb1ad43598ef0848b10e42a0817481130194044423992fa243440e42338b2e1b7c3f641f58796191c85f41ef87de222a097c4c1232d049e01886b90851045e4bf85990d2217843d6924f1329011612e891a807716642f0402f84ba)) (q (ReplayFast.packedGroup 6 0xd4004c00b008200c47a08073230a0022018c009005e01042c087450a3e00da004c0090082047475640098082015c004802f0a3e0274112805d1e65002e017851f013a0172004c0090062015c0058e9d005e147c04e877b00ba3c12005c0310012015c017851f013a21ac313861d10ce002c782876100763c22018c031008300bc28f8b4f005e147c04440318062010402f811d1bb9017e02f811d1e82019c0178781230a3ab202fc767005d010603b8031801a00c40208067006a3b9c04281191c2e04c40928ea901f6380a01cd185006f0a4464540358ee600ba019c49b011500c601787731bb100be004811700621c7402f802f006a00cc78040358d8e015c6e684af202e26fc09180351e1100be02f81170062002443588690c2a219431180391dba3c04363802f0b7200dc71985911e16159c37380910d5900be37380091d8200c4434886b0d8e1ab400c8141004a008c05480091dba088474e802f14b2239c2c28e131bf60b3426980f9141900e608b803100ae017c01c8505022d017e08b8771006100de43488650da23f6402f403580821d14313861d084e1472018c00900623b74782842b1d3a035c78080350ed23c2201ac1271b9a03d411e809b1bf600dc06b8f0108563a74006805d099200d44ad88e3015a037c709412781ae3c0421582251d39035e36682768063015c0188077823a3cca019c1291bb100c6282812708563bac7a086d7085604cc6ee8031001a21ac4348393074206bc2c086f3234240643f5832d07e20d147308f450066035c2498f270b3601da06bc6f32032187431186bf01ae170a099c497026a242a094c4970266242a093c3a5073646d42c0411780123be408b8f15023b1b3434d411780123be402b8f1100e61d7478c91850eea3a8202fc52d00bd02ae38f88ba8127089c6e8409190de2bca044c6270c3a209202ec86b10ca3b4a01dc6e10eb60a5428a4009807611040048b4e8077037c00484410c4e3272005c86b10ca1b3412f87408013002c2e581170882002425c805d1dce376401d8fd90b1622fc71d403b8112045c02e8ee700123764005800d1e7215843f8895712ba48a48e0909500763cf40be8e5c8113045c02e800b0b96206c0448f39106a208476684fb1e79022636884d080bf0c6c2c587d88013002c2e58117001a010402f86d11fb213448fd80890122002471682231c5210ac3f48e3f0eba390a048c00d022e002c020805f1fb21b442e584d123f6022475e809304463a643f4875d1ddd002600681170016010402f8fd90da2172c268809105de022447489572452257447c834f00122402044c81b1dce38ec2b18133244239742cc897f0d164072000c59700020df202fc00b0b96045c30a86230b12017c7738f390156022472e40ab8ac2172c220861d0c4605cc2cc85c11859017e00585cb0c4618542c48041001a0e941cd86d904ba017c77881290156399c08e805f00823b5c11181271d6904a600689652346218c72281291dae088c75a842b0fd23d143ae8f4a825307e418c84090d9a048c0fd4089808204cc910405f801620cc36c85cb0c4618542c48117001a017c04480ab12d226d409485610aca3bd4717878904660cb41978dfd1d7a1a640fc41298b32187422085cb0c4616fc4298d9681131874220800b0b96188c30a858900be16fc4198041022e0e941cd8089023a39a42cb88530251047603292210686047409a85af12d904a64328d9d1b2e1e9c2b085651a5a0c6471740898016172c31186150b12017c419811710b20224111812902c9022630e84410b96188c2df8ed901123af20b2c2971d7104a60208127826a27ca044c59702c9017e36c800b001a1f9c378817d00be02ac72882231c9a1fa413a8e65088e382a02fc6230882187400585cb02fa17043f38833001a219c4b491c100be049c04985610111024e75e8eeb0446024a093c8330db21d743ba897f0ac23bbc3f48e9880bf05f43f38e510446017c726875d0fd23992044c5991b32227c2ef405f9c9a10ac730400b884a002c02f8ec9044e088c6ea8ea508561fa4793875d1e55017e02f84ad0016109408b836108561dc40d7405f8d0e0034432886700bd003e4328ed1105e23f2005c00b084a045c044800e81ef467c33e40899e4600344328867011217dc1c4842b1e6621bc624889f1881022643288670d0e017e60f8c1d112a3062007c127022e3cf47918ee700161094434886701121a64366880f10223ccc2ca85b5065a397400781291bb1003e1c4800f06ee3cda007c03100be1aec208800d10ca1b74387844912ca25a44b591a324fa10a40bd800f13461e7c3ce8c448113049c08b8f3d084a3c8c43588690de202a41c4842b230a3ccc01cc75f1e6d002e093811700163c8c79c8f3d10ca1b4443488410fa2003443586f10a0d002e212800b0d6a03dc1118ebc801710940058ec90eca094c795400b884a02247ec86d10db21094093800d10d221942848ed91d7a38b442080390fa2156c21489572452002c2ee8e510b2a017c2244509844e1b44006886b10d221940948de910821bc43e885078bba1ab42f48a3c81133b5c11382231bca022475a4425824e109429685090a0e3d3a284c425024e142408b8f3d1dea14b430a886510ce188c34385751c8e16442b38c3518662254617457583f21b3429ac7710065) (ReplayFast.packedGroup 6 0x1a9420c841b082e14fc28a809301d21d6c09381d9023212d4091408b8c8e219420d841d0115049e3238e7682472b244568aa8823b1c8c0519000822f0654324803a81f70b2c8c940f58832105c07a853b096503e609b812d010503d601c8a3c8117065c335862a807300e422d801f0032022a01cc45b0d4a1a7c20c841700721c1405640d9913e297206bc7c102dd02b64e7846d090611e489d40ab8cde18aa03bc45f08d63e8202ec7bf01f100e622d86a50d3e106420b80f500ba036401c841908b61a9434f845f08ee3eac380883f00ee1efc05680d680ef106402e86a508b6036422f84771f561a7c380883f007201dc055889f11562c7404e8b048157106420e8afb161e16fc449866f162501de2e98a4e80bb036401c86a90d3e106403b85950156117c2e980d700ba03e456c8739161e1c8c7d640f9882e107427640f5940a1c147dc407780ee02ae20b8419140a3ee422d869f0d4a1c12054c65110f501de06c80390d521a7c20c8417083a117c03b80d700ba1624326873901563eb203bc69f0d4a116c20c80d908be11dc7d587011f5e00e43548417083a02a402e85890c1e193403b87391f5a21bc587889f163902a620c80d908be1a7c352845b08ee3eac3808561007202a457640d9882e106422d86a50d3e3e6c7cf846b0e0a3e8206bcca715f6173c57640ad8832107427e40ab95aa1c8c58240a98cda01dc44f8af6813b19cc03b4039882e10641b5809d007202a422f846d1b8e0222054c09d0072105c20c836b0152372c04440a9813a00e420b841906d64b3c044409d882e10641b5809d0152022620d841d011102a620c841701523e7c7d4845d1f6102a620c8417015211a423a91388153106420b913f08c6453a04ec419082e4b3c6e940938cce26e2044c6850d0218aa01cc0390832105c044409188f638d2044c0891f3611947ce408988e2117c7d3403988f200e203cc05f1c9101de20c841d0b39017e051904080bb192c3d7405b829e254a02bc97909a9013e20c841b0cea039c28a40458a4e2b7201dc8670cd2463a01cc419082e11fc2369136806f1c4438a82a0806b1a64350873c805f2f945b8400f8432003410e90d4801b449410a90fa8017191c5a54009809e00046f785e28003002c00488c10da621a4432800f1fb20c6c01c800110361f44006803700750036004800f000200e4460831b094200ea000c009006a122c02e802f00ae00e400488c1001e3f6417d86d3009e003400091d480831ffc2df400185de156c1138db51b9a00043788de8806b0104007800911820034432886708721f1c022402f80120bec369802f0d3600d2017c0091182003c18d8fd9005e0bec434839310ca0e8402d843902c212846d7405b80ae00e400488c1001e3f6417d82ef001a156c3e3805f094238ec000805a80bf0104006886510ce011202bc0091182003c18d82fb00ba015c3738ecc80bb002448d84a3103e130a02bc0091182003c18d86d300ae1a6c7604057801e0024460831b1b8a00e43698417001a21ac434805900ae3b6449f855b02ea139c0d792450eba3b5202bc0090de20bea020c03900122304007831b1fb20bec00682450ab614dc4f084a30942122c02e805700be37147608059127e010202fc55b05de017c1138db51b9a37740008de90dd2036202fcdd91e0201641be805b8de23cf202bc0091182003c18d80390a6e278425082fb10763b34378834a807720ec41b8ecc80730024460800f1fb200bc01d8057007215042738f27006e1dc47914057801e0024460803b0f8e00bc18d8ec905f6003402b8039801e00bc00488c106363b2401c89e080af2194433842d008a209c41c8f2f0dc63c8a022cd811b0a22546c1403b805e0024460800f06363b2421c8039894612846ea82271e45003e004802f001e1b4c0fc86150c46163402791d4801f0024007804f0da64752007c02f00120bec46082ef001a156c00784a30942122c01d8dc51d9a3b2476b8ec110661acc02c803900831bc476c403b80120bec3788009001e122c25084a3118200bc8f0804100760d82020c61d0c4616fc79c8f231e023cf441a8597187100ee151802f0012230400784a123c210b424584a30ab600ec113861d005e188c2df800905f61b5446082ef10ca09bc6f28de91baa373435887890822165c3d68d8d15fa367405589cc801f0024460802f05f6003401580450082003c004891b00560e941c986d3138209c441182271c71003e0208ed710ba003a022c0090dce0bea020cf391d9a3c8c41a8c1b0de24782017c00911820e4c1d08041005e127c346402f80ae00bc0228f1080af010400488c107260e8425288f7099d01160178057008a3c7202bc041005e3b14004929b0125011637a804100122304369839307421e6c192857f02ea48d40228360808300bc0048057008221ac20b88690da649143b28f1880af0104004886b082e21a43699245009e4a9402b87711e81015e004804f254a010417d86f10a6a0034004849f10ce4762020c00905f61b9c017891b008201e47884041801223041d3839b12360c3401781511e2100ee17f834b1e5d00e63c492c524a21eb201bc05b0e1100d63738f00806306740ef402f8a3e002e00482fb0da6189c30e869b0dda144a004c02f0a3e01042c08073007201040048057005e002c3bd8ea88017))) (q (q (ReplayFast.packedGroup 6 0x6c00980c488931744718444790be18e44a444438a720c3a220c171111510ee3ee84cc8857202440281748853199c2e285c30a0a184434444278cba03c2212c0a1091247b2211c44d18d510763fd87b1074a105a20dc5cd0a9619f492c856c811b130404644198cd207ba20bc66f110d08be32a90c30e0e0dac11744098c8e0fc629d813e82c305840d243b7879621ea1d3c6690c8e222c0b891be82cb18ec0ac8164874b1d4c3a6817487431b8c3ca817484ff24d413f439b8ce6483a1c4c87b0c1e054c445426384c60f1416d437da35649ea1bbc7c11d5d0dae1e789ff066a46941b0c72d02e905c637491a50e2205c21a7c7fd0c510d2e38886eb02e90d1632e87d70cf90cbe33984c50e9a1462195c049127210fc367887e8033006463f430380320c0a0afc01902bd0ade00c82b684930064124407b803201ea190c0190f690c6e00c8b08863300643a7430d803237da104c01904110a1e00c8286840b006410242ff8032381a17dc0191d110a5e00c8e5681db0064076429580322c02147c019100d054e00c815284ef0064195427580322002137c019051d097600c921284a700643dc4245803242820ffc019249907ee00c87b682f3006443e4171803205c20bac0190d59009e00c802682df19bc3fd888680cf010c033849108b2171c065843a80b3016423691f4827b000410c82251b7904ce00083a5072609ac14e8088822f15342f3858881f30e741c7832081eb1c2437180110e0902be39f86cb09e901fe0f6824a80bb0064057899280ab006402a8082808b005c93f403b8a7a12f201cc98512ed006600c804500ba00e4341867f00fe00ea02ec05d008903ae334888681b719dc906409d87d2027206cc3ef03fd011602280d8813b0db40bc409396ae0ea2044c3a504a5013e23384811f35011600c80930d0e00e2012d1252226118488d401f877e04ca00cc41b082e03d443380190a3e009400f8651134a1c740fd401f81ea05bc00f402581ea05bc00c8a4f004a22c40224023823e0454041401f803e293a00cc0f5003219cc08b8a4f01d6007e012826e80330064011804f01ea1d6401180f5003e04f452780250b9602244588a77150e18d4045c65d0cf90226339841b083214540678025135245fc4588175150e0f8c3c54023803214f400c801f01f203d4527802510ce04f430085ff0cde036c137401f803203d409e86690832007c20d853f04ba145200cc0f5027a0064044868703a2008a044ca390ce622b44598089162e022c34380228113295c3238088803303d45278025013a03d41f7813d149e0094339886704de222c0ee819701b618042fd85b51a921a9434f8419003e006420b824484df22ac4588b1681f3007c07c416f81ea04f4343826f0d0605ba137c6690836106428a801f0046097608a86830076047c04140f58d4a1aa43ad80f50832106c06c8667053e1452129c00104d9091638189b681eb04f434380d981b2293a06dc41b082e107406d857901e908de1dc8236844700041d28393059609b20ffc3c5081904f609e803900bb017452741a396d606e209eca5d0072227c527409d916e22c455b405d8346009633c8419004a007c00c841704a619dc1fd816f044648348e3813d039a07241228ee50ca235245248a451482288404e86590b9a01740ff89b70bf10276293809c8447094c1fd91c704a6379c12983fb0cee009400f818d038a19e407381e501d6088a129c253116e28e2111c8ab044506b61df81ac84a7289433981ef0fba0bc41f791c7149228cc4728177122623342218a451dca09164558a56846734c472f4223916e2aea044c867231e0e641c8888b108221ea011c6730832007c20d8023011108862938b66842b11bc7ce41ff908a101a0fdc029133105be0cb816e801f0fec8e3400d801e00320fcd17f11c906be487867c835b0dcc20641a39162294a0bec3e3084505ee8bf80f082eb22c454d416f90ce35aa0b2ce5f02c326242b6415187de471a0a0c653016e06ca096c655025a04d61e881b282670db447f412983fe0c9a06bc3bf01ad048e328831c823b1f041e5832481eb19342c840eb90ca065432a918e81af0b841b68324813b14c45064089a35a48da02ec64d148a017404480a313ed022600c865100461954062864d0c5a009420b8ffd011240242b38fcd02de344c3168039013902260448417003219440118655018a3ff46ff81910c9a18b401c83b710e6401c265894b135202762f0867d1429022620b80190ca2008c32a80c51ffa18b401c854b0abe15747e69009011234d457d40898032183c20c841d035a170202ec0190ca2008c32a80c50c9a009420b805d01123ff42af855d1f9a035c80440898a9600e40518a151426027444f8a1c80bb01740518039142a1a9400f889f143a0bc48d6821280bb195401c805d01d6285202ec62d0cfa105c00c8651004619540628ffd1bfe064431689a91356252c47984cb200e21cc8048567034500e601c853b0832105c25a8123003e006404240398072048c504869f01ea1a943808025003213a455f811d0d0a04a4432805d03ea02245608a9d032a4954537816f014605646f64129957e1aa434f8ac90e721c8c016803b09fd047601c8123141213a455f852b0cce1aa434f801900461a24323864915921ce453780c50239048e33380390d52) (ReplayFast.packedGroup 6 0x5e40a881d903ae171c24385d714aa229453a8079881e104c03c45d780be18e450d8a1902a2229450b45c78d1e29e431f8ade827f13a451f405f916604fc2e385d70d02017c2748ada8d0304fc2748a8080bf04fc0dc84e900be22844568ae104762b7a2ebc5c7027e10542098a3f14a2288c2f785f50326291c52186610d0224442238a550492175a340c5ef148e2394518834f0baf228452d45c7827e28fc2e384e90c8a06e445088ad0bae17d458c83031629175e2fe8a550492296a2e3c4e90bde29422ddca430b9e291a18bd039062e33ea2cdc5d714a10d0629289f8861317e41a0413f914222b452a8a5b027e22cc18481b5099206e4528823b87a2102433490c30e0e1b244328649032a474418f87b10b8e10741b585b9074a18ac0758559108200740a2868908b206cc096823b0b7504fe0dc8a3b0a46296c09f8493915a295209fca1f061218fc264805f11662944323866906120c7474b85ef145e28c409f8a4686130c2434f44878a4614ac503430994461a040e789f480bf22b445088b300be2b7c5388ae115b6191c33481f5069e2a7c552835705be121c56991c70716274c43d830915a1121e27d849305661f742438a9680bf228402f8a5a827f103c20988e509f624443bc859a80bf22cc3528a551166191c093813f00be14fc50b91ad063e28041b5823713f91a961ec8a7914ea191c09381f5069e299c53483ad06ae14fc4fc82c9235a0c7c2008a6506d625445308925014a1c9c862413f8a3e04fa34bc39907220e9a204c3f9074d06e634b8a5503721022350c6470d111a06295805e8b33166434441b98d2e1a042e585f70be61a84528889d0372105452a8a5b1486288c1fd83a7079628bc3d281648d4306e434fca230396287a34bc8ad0d031a0451b468d8c82103c20a85690f422942340c1d10372288a32bc1d103ae297a31cca0302f2286a02fc40f0826346c31f805e837306e432386808b3725d426a4565933a135a266c415082618fc05189bc876f064c20a84130c1a24640db41b9899a29541db81b907b2064c20a84130aca111c48881b7115229442cd889714b5166e1a7868d146205dc52345658cc6198452d8a470d1a22a452843b7876e06e451b81d903ae27d450f85650cae198c3308a5b148e113429d83f1235a2034308859a8acb0ef431c885f0326105420984471296244448189e901e2254c8f4833714561594513809f10e21c7407d44978c8a125a0dcc4a1148503f60c984150826183448c890d037203f40d3468f8c8218f453844cd899a291c52a868f0d232294528468f8d1a296c1db83f10cc6217c0c98415082618b432286490c1a28fc50f890d1c9227d40ec868e8d1b0edc3fd927b0c220fc2266c3b7099a2954346862d0c8218f450f8a3f03ae150451b88971cee296a346c85f0cc2064c20a84130c1a2464472868d14611a3e44b8a368d1b0d3c4498a5a8d030edc1f844cd899a2942314c4150822168e0bb85a31322246447244cd882a18a43f183df02ee1332314ca3114aa18a43208a1f03ae22a451b46298326198442f84150822104c4a4898d0c5216821dbc1930b9617dc2f685f3148e29445218661089228c41db8a550c721a021dbc6610326105420886290b4226341db863b143e0f44345889914b518a63ee87df0c52296a345c3f5074d1a0620784150826217c3d0905b133d0ede2098415088e29543238983081e15a43cd87a5076e28ba335c3bf248d187616080a10e4e0a3440e8fef1212102c4788ff9043604420c7c3cb0f82063a0c3c1870c3a22bc45a88a31b5118760c3861d1ae2226c6ba4627833e404a30ec895114e35ca30dc0a301e2035415a8b6a8bf3104c20a89488bd314dc85a45e38e5605d21afc35f06b62f7a2f0c647109e212443d838b1f85177e5f583571819177603689ea8777029411682a916b60eea220c3ef078a194422045d38cce14dc85845d197c22e140ac8c148b8f05d439e87390f6242b22ddc711155d16e6364871302e916ce953887a871b0e3443a879889f70eb427d45b18bce13a22cfc64f03c116761e2807a85cf429c8f18886829b0b9c0a6454f8a9e04ba198c0110661166e4f389db0b81166633581da8b2f0f44507418d802e004c0c645919146162e44a8c0e801b003400144d38c36134a224c3df089101de2368076812311cc04844a38c86128a250c643094109561e08254822f190c08b43938ca21f22044c393011116260008e848b0b0004737457f87ba39d22bac3dd190115b643287d2847f0f3411f42878cda0a1a2b1c29111c10eee1dd8728862b000418a4561879e26c214bc3f5052d157e260853911a91576337842b111514d6337852d878a0fbc220c4412419142e4328d028a131f743aa450790ca3b6a282c841110d13fe1e484fd9d061f5227dc3d911be2392276c7dd09250ca61ab8328895f028c25744d38c42142c2df4385870a0ca2268c65d1189133e1da81e686fb11341be44cb81aa130e2958d7b1a3512be21380d516d506961d8863f034912b676788dc894b152c0b242a7854e1002224c1770891128e33285e70d1104d632a8134894317cc1f8433f8fca0cfa24fc6430bea1a2224bc5410d11124e1ab87c48923202420b448b86ae3ba222dc3ad058a0d8c200419b8332066c01342a184ee0a8200dc01b0b5d031603b8f9a8037)) (q (ReplayFast.packedGroup 6 0x2b9c11c83b7063a0e0c1b987c114d6183c328826f0d9a2b4c19a83270a4e2a440a780a7007108e6184832b115628dc00c823901150066184832b115628dc00c8a5504733b9424240f787de19cc1cd82050662222a00cc019077a0cac07b852704722a2431482f1154d08e61788249150218a455240f7946e0ef428480f680330ef402b832b0c6a103c20984070fba10445588ab9082a03dc266864d05e600642b0871d15562a3411c84d4882b0cac29382491555104620387dd077a291c2438a5481ef015c1958635082a104407b86aa890f220402b832b0c6a1054208819d1dca149435588cd135a19f42988527039a282a1dec32b00ae196432e808b077a2a0c55883fb033a0e6c8d6820515a62a6419a823715210ef60a8800f14f90ede5738aa30656015c72f8159120e26142494309916e0caa17fc7ff0fea05d20c9c53925e104b6260891e817b154c561408d85be0d6c493405f886610d41d2830905fe0234447405780be293450f805711560ef40968a5507a2195405e8a230392121a05eca430bb228ec31784850cb621842e5819307ce0edc2fc817312222cf4336844d019e170405e86bc890b135c521412d94b6015c45583bd025a1212285c3d102de01ec388822e817b05c42e240b3816602f4013412d8b9600ec29640c78d861b042cb403b8ce61954432819504921c1c861831f06d601343d887bd0b720e9420e862b110e156441f8021002e00740a28135018e04b408a81250076145a242cb1b15e2176c2e68b15116e022a1dec3bd1156474452a442d885a150c6bc84f4877b22ac02b83bd090a226c58a448580ae22ac2ad83bd0aca196c430840f082a104c2858adb0c62228c33d90c3156a1c740e484d5150a12144b9456580ae22ac44d83bc8ab729442ea8a46877b295452d8a510baa0ef4523452d9486176c528452594b6290c0a884d78b9a291a266cab10b9a2ab202bc0570993227c1954493881e1054317856a890f228c51b432b80be293202bca1f0656017c02b8691090e2c3457c8b1100be195429a8ab311662c2a243ca1f00ae1a4424388b1162a2c6432a8535116e2ad21dec64f0a6a0ef2243c32b00ae1a445838b0315fe121c45a8ab0890f287c21fc65501f9015e50f832b00be015c52d8493011622ac57c81511565022e58181511571015e1e8805f081e105438389d30f36015c5888af50c5e15a44c189ab087e2af40e98a1b0a6207240458a8a887f017c45b8b1080af017c02b8487116e2be202bc3d113a6015c02f8525099218bc21f8af909ae2aca264c70721861b2420e87070f36105420783d113a614942b489831356080402f8af9099a1322243c707090e430a292cad115ce2ab426bc66f0881133638390c30d9214c420e8ab103a62842264c08b1505015e1e8805f081e105420984c921861c1c4e9871d0f3610fc266848715f2015c57344cd899210fc02f840f082a104c5888af500af15a42938057130d121e364841c890b064c4a5443f80be10fc575863715ad10fe317863115a10fd63678f48857b0af427d43bd916e22c455a432b80be293450f832b0c5e18cc5218a5507a2017c1de8a4c8657017c5268659082a1044209832b0fba1aac4c683f514aa217c4a48193144622bc0e48a3687eb0f4402f8a4d0822105419587dd0d5626344c1840f0e0e1e6c2b48a43077b274c4588a5086570cac52a805f149a0ef444f8a5a877b017c5268659082a10441008a2313a20fd42d18a308657017c4558a4c861304bc2a8829483731934296419d8cee110207fc673088103f6339852c809b0f4432a832b026a013407f843f0d96165a03cc84f10f5017e24381d700be01e450f405f80be156c07e81b90b7628ea03cc19d00be18ec0c88309090e03f4207841508262184306894b121a260472f856b0ad2053c3cd8a47145e035c03c419d833a296a184c19d01fa0c243318661160d0c260ce848703a203f4541865f1515067624381d703a206745114039881e10542098038827f173c2b5407990c2064418487e51461017e02f8a37027e075c5218a5b02f206e40e881d9033a29fc32b8a8913f619042978079150213a445285f515090c2620a8411061106760bc8a5501fa291c42f819308321f7433481b9082a104420986611476287c320860d0bf224644c688e50b4228c474b859a827f017c51b8485090e22645288a431dca17d40ce81d103b204fc27485c6827f04fc0c88861082a104c1de865f0c1a243452a8e4913e90ef643080fd03722b1454183bd142103f607e89f503b2121a01cc63709ae00e42b5448583ae287a07ec0fd0bce290c07e85ef0b9606e426685250d1a29444c3896f0909149607e85ef14a21334292898712de03f42e581b9090b103c2088a3b0a5e1212292c63b090e03f42e5840f082a15a43cd800b14a9133650f81d7090d121637b8484890f017c51b40fd80be03f451b43bd8a4a198c31f85648683151434440fd827e19940dc848703ae133428f868903b218b432381d1068227d42928a7f158e2b2c864866307ce0ef407e4341868229b2266c4cd03b227d2266c487027e07442664565881e1054209819101461592266ca5b0bae1d2c38e8a1f10c2064426686631445175e264840f082a104c2e385d714f22c6c54481910146218433185648baf224c03c8a7a890f04fc26481b91102) (q (ReplayFast.packedGroup 6 0xbb433681470b8500fe257803921861cb432a836b0e0e1ec46dd8db31dca21940ca840513ca099409a85a30286173c0b685f10c1a114c01f416d807212bc6d98ee52186099409a8dbb0e5a1c1c0e482cb02da1ec419a81510cf2151c65282868ac318cc3188c2889f328a48bb90a70416478c6f141af8cba06bc213413d827a3762265c7170eb512be01c849182a217021ccc85710b61b0c1cc447790ae216c1be86c30e0a1b843518286873319b442d85bf24f61154382416d91ae00540b6427184e21b341354379881600e21b2c6230f2e0ea2183c8ab17550a562a9879704bb333c0ba42338c6a176411940b1890611dc7ce4039816200e445b88b116c100e6058825d116e227c5b291c7072a05bc3fd803884bb22dc4558b62816302c46dd825d03e722dc0f94289916e02ea12ec0b11b7619e445b8597017502c633c80b1116e09740c281f30c9a15840f1425d916e02c42a686790bd6132c05d866f001e46a43fd91c702de16fc1ca838b072e0e64375828904ba05d42cf871684bb1f0c42986c10d8e0b6413640b1916e02c414a818503e646b4654861506ca097214ac0b1116e19e414a8dbf01750a5633c859684bb22c46ad8cf118ea327c15a84ae83e722c44558d708177162c4558d74816307cc45b85310d2a02c405d8185913e22c46b940bb901a033420383fb040209741bc86f90e8613e48948ecb225902c644f800f0cda19e44558d750caa131c1b58455030a02c405d85c9119218842aa8547052a14520c2c00f115635d432a836b08aa013438383cd0cf206cc2d181850be2212c183854703fe354a0c2c00f115635d432a836b009a358c2e381850bf10d961b2870721861244396825280730cd401c826e8c2b033420388050749175e3e085d70239177e1e391888baf222490a406f80de17222eac3610705105e21584168acf41142b390e68a27011c92b4439833237aa16ec4c10a2615dc1d2406380c62cc2139c439216609ca060c2dd032a194c06084c10429165e00781e286cb19541e6830d0ea6165c1b08171017909761b2825d17e10d9612e8bfd06ca2f7227cc4f91a2a35c43d38d5e89f3358468b87a11a21131e32a87ff06d50d7e2ea922084cf1844133425d86be177a12dc7350e5e05d210ac4f504b613e20fbc39703ee0b6413541ffa3ca024410a9136816302c412e41bfa2ba175c3ad4185837a07fc05d81bf02fe061433883cd032a113467582ed199e183401f81b3098e184430a8041243d00fe8ee803f0971183637e86ff02e917e622a87ff0b89175e1768cce83ff060c0bf81ff0bad131e33883cd0a3a26ec26381b304bb02ec12e45d782fe0f3412e816d016206cc30991c48bab02ec01f81348b9f05b401380b10269171e6ae86791aa6151c2ec8e2a8b83227c4558c488ab7156c2ddc8b11871156e2a18381066a156c09745ab8346180c20845a3803a004c0b645938b260e0409786551666075c140850981fa14222c9c12f1666075c1408543070204bc32a917d0e0e1b242adc3ef0409150e44f8c3c8a1322c444f8d9e89933a542994329a006220c802412f8992076c1c0855b025e132428483291811142626086670c8e21940cb862b0a6e09241818407019a049c2b087930ea60e942d58559102a189c2bb801701291326604812f0702156c28484c9098214dc33381950c8e219438381272186486c2bc87310e5605d42fe844f19b514261c082490651132e1e789d2825f302409788a1235a30f2264c8b31142367a194c8a1187904be6118c090b2604bc4508b330a86302419488b3190a33fc2658ca0865330241c0855b0c8e22cc6428d9f19fe08dc2b08cd8825f30244508b331812150c2c985a3025e321c68084cb194504be60485090702156c0fa8b330a86164c323834f04de13240978c5b19ca32b41948ce8825f03542618c6318ae04bc63444c9899231322d1cc3d0ab6166e1a7815c8b27302445083810ab630242c988b31871164e61e83d113a6080401d85f7047515d6389851882a70cd40a941f18e4207c4125433187f619dc198456b8caa09ba18cc7f3063115964588d64854303cc150455d8c6a18c463e43618e660d822adcb330502156c207c8b7081d156e0f181e504020e022a1c2b5059233b2257c529095d14b634e90ae875714ac208412f845a03541eb83570aea0eaa02fc8670cee04bc2a8854f07f6017a292c8ab05010f860a291dc87030f8461d41e791da23bc70288f30702079a1f0c8ad07c10cae19592e4803300644d145178032231a284c3d907ae325a1f0c3e1235a224c61e43e187c2302428488a5187114264498c3d07de19a474b8e0089af028c20844cd8b260622264cc97046e3242126c22d05520932249c6450a8217dc73b4487a2f60cda242c5f70a7612f220acb6b1679104e2fb83f08823035408688ed11de45fc4ba905f01e1103e44f8d6886130b2c18443e1877a0a0459943bd915630ea1dbc335040b19cc1024331866a0812195c0170ab1081644587f304090c261b987e084df0c7c1b54239879e36ec21b89450d9e21e2045c74d0ab9006600c8a5111620caa02bc7c701ad006600c84c914b50066184832b00ae22ac00c859502a2471c0b787fb01160e541fc8a95063e09245558237151a0cd41b58039883a0f841d24019865622ac1848057146e0fbc00c808b1dca) (ReplayFast.packedGroup 6 0x18c41a9889b18550d4e3188c268473158404cc00f047205441a9800f0472054404c841d0a6a19542268237046911360a8800d01111076007823902a2060211cc89f1856026444f800f083a08e426882372339112e4588ce0884b07b45f7441d913e026459d4239801a2f1204cc00f013208e40a883539162309a11cc09902db227c6154099801e11340b681510a6a195404c8239116207346284239813205b4007844d02a222c411b823900720d4a11cc151056e0d4a04cc00f02da113429a865502a2026411ac8b1171d0266007816d02a2113411a851f0a42026411c42358cba14d432a866f037205442128039083a19f44d588f3103a02264588bc0807319bc1f7888b1012201429a861705a200e41b082350111109632e85350caa19bc0dc8151056e106c20e867d135623cc72f881d17610ade1f7880d02a20f141688d0882db227c007816d056d0dee18e860f0c220dcc71e87c11dca0f1416885d5035a1ffc1ca88550bae1b942e442b7839a2eb20b6c00f089a040c44f816d1b66149c5c98db30cba06d4772837b056e19f21bdce3d0b960dec11b87ff0baa2f120b6c103089a227c007842507c619747728c3517de149c1198e5f183e240c29e85f122fe112c0b6445591623642226c00f09220602216c81d014e1222212c1d317250d4e0e68c94830f02840f68fc680830d4c020839d030d108e391872717850dee3e0837310ad0c563d881748427039410942c3983e176461a42b78cda26ac47989a922fe2eb461a8b930cba0f8c40e8e5f036e2f145f781731c7a0c742ea861108aa1ffc2e440fb983e108461a40998a6a03ec04580e101ca047c337920d02a220341f78423013214d430b83c501b2046408a837b10ca0d2c18a82b705862d0a211c2d119520dec06c441d8836176c5c782371781106e5c4823717750fa6325842c86bf19641af42ffa2ba0bfa13cc2791bb500fe3bd803e872f0654277408b8116443a02fc19700bd0df61f4866a83e721a42a741eb83e607aa1bcc28924050d96006855a86bf18bc20d420981da0822199c66709390c0e1dc8424838718d433e41bd8c9a0c0a007c8b7001d05b667b816d0dd20df20c3d1c5004d012e1e5825310f5003e00785271809003e45b800f009602ee4558c0e8097039c929870721861b24458841d181900e6654842a801f00e433c800f030e0ccc01c80bb001f003c0f94039916e2f2c1bc90c30e0e1b241e886550072012c1cb88650ce2065c33c818505ae1cf48e8831d098a1c4438a835f012e18ac0de81c306ca200c4648cd70a8e45e42d390f9055248c21bcc695009700e40e3834700960de411b835e807300e4073c89f182100e601c80e7033e05721ccc89f1a310e5e100869486f3227c63b435f913e332a1a5c3cb0f9621e21a3c00f068722c46064333914622bc0078c48840722c46ad404b913e3572023c2030096011c09a42ffa4ce0d2a0a6c029029a1a4a0e2c66d1452071463542798b0249941a185c484e322c444f8b74838b28a44b8416d889a4a7c0b640c7818e1c020b6c44d0cda33dc07d91ab0995020644f8b3a80cb0194040413d827a3702040c231010205b2006c1c5235a0032133d1ad0b8108e64588c1a838b00e40e2910f0019088638886e10eb5071606f81c4811302241e089670819022e1f7808a81a70e1c19940d181a6034428b41c5838a003600681039162040a0e2c66d038a00e400683c10cf2219c1f7888b0e9a10ac11082391952060211cc34703b908863a6866d00720fbc4458753001a0f042b68180838b08d427c880d1949060645888ab188901be1658231078201ba0a6c71d1be102ae43380aa8207227c62340fb889a279a020c1810299003601c83c10cf20034020823105960fcc53981dc80df03ec289826c808301042f884af066a315433c800d008216042f884af1b7601bc1108547011e17ac11c833503fe040c047816b0ba2414c82682271ebd040e1c187c10e5a0bfc42a406f808200e425783c106e201e40df86110c1e1604037820a808300e408183c106be003433c81dd095e00e41e081bf02060fcc006837306aa36ec77281510cf20fb4020854704f2214c3cd889f172605fe6008bef1dd230d2020c19700820dac0bf81bd04cd06fe3fa827082ff19b40e2896302fe06fa020c66d0bf211540de91ab00810d7e33c800d13910a5687c90e508f23df2143c86904b60222138c7ff108609c2134c4b304d212ea13cc6ff0dfa49ec312829484d3010c649410382060034917410380720f040cb867107da0de41348103095d09c61b088788207113467581030dfa0dac1b0861110f220fc1cc4103866a216c42e88030ffe0bfc3e08ccf052a040c211426980720fb41e083790cf212bc6dd8547066a09a407a870508ee06f42fc4269866a2194338819710b6217413c88030ffe0bfc3e08361046a333c14a83470e36040c2888c6a847f0b2c11883c1213a03ea0b6c4f704d5050e0a190fe806f0fac11883c101f609c401b8738828700fc8b3876922d500fe3b1877522d1003601c84af1dca36ec3838655009a430c26387b106d61cb400685f10c1a114c25c835f0b89003601c84af007e195438390c31b760f0433c85470442050c427884b081a0e5c11f82690019050e01c84af078200fc1f987070f62131c6d981951bb608c41f5850706ca))))) (q (q (q (ReplayFast.packedGroup 6 0x1dac3be90ed0dc243a20f3c63f09ad05be0b7801a838b18dc20841b383662f2c1648b2483670acc15a8b2a82df0f3c204824500b319a4173402d979622cc5eb401b80363104612805905022cd444988a5188630fc0b78bbf005a068e11b91ad17a905be1f78281166a0b4401bc1ad01dd00b60e98b8c8037016400d8037005a2ee444988a51856309c0eb834f02a22e1c5fa8c2303b22cbc46e81d1120607e45d0402d80b200dc39f801b112607640eb80c9005a2cec5e28b930a561872016c723114a07640eb806903a218f41fe91ad005a05bc0d1895507562c7a0d1c237034505be0eb81d1164a05bc5cb41a396462e545d7852b09ad00b630284190dd219a443381d700d20324391802d114a1e0c3bf900120161d3434285011196004459b8bc10c3a2e3a034c069014a028c5bd4163846e2e3a034cb1f014e2c8a01bc01b03b200dc03480d383a22e82034cb2f112622946158c270c0a46b41a781510e8a2f3c5fa8c23056a03540d140378036076444988a503ae00dc03480d303a22eb2069c1630a5610643ee86050e8a1c8c1fe81d112aa2e5c5d48e4901460ad41a7890312122e6c497893b11e2233c1ee81110f0a0a0c11380d282c70744590406983a246b45d640378e4618f40b18037021e2cec0518b92806f18141f78745006e05bc03482b501aa2e3c1a7815117020e040d1c27f11c905be5be8bd71c920d3c0a88903179207e45e9403788321f743028745036a2c9459b83e3069e054401b8b292446245448982af126624f419d828282c71c8c1e082cb235a2cec6238b930a56392418483f30146240c4848bef180227b48bf89790f4e23943cd84d9186a30f420f8116821f2f6c59d82b5075500de1a7815116522394599401b83ae076459c801b178630a405284230e7e14ac5c880c90c7e47a480089090a7623c41278c1c8037076459c8163189230a400d8bd9021e14ac331861b03ae2e4200dcc2903b22ce4295816318920fac12a82cb046207440eb8bab1722198c1f380a3113231141b882c70346033c00d803682c730a40ec8b3903ae2e441f791ad17b201a4087c1d1175501a606a82b50146079c13d4059871e480402c88ad180a1c8c4528c0d00d22cac295810f173a0fec066840703961d145c18e49014624244788979119e136420f91ad040a2f2c00882b502221e1403a847b090a300a087cb2b0a563034391863d036a46b45e582b501aa104426b809f170619242098c03021e0eec60481631769043e29582b501aa30341a78bf107be198403e810e82c70f3432481b3032a0d3c334886702de17bc3fd91c7073a1a2426992810a060e5c92e8ceb03ee0e92034c8ad180a01a45da91ad179608dc0ea8b8280d342dc29f88ad114a30341a78dd680b348041c78c0f1166311402c8bab069e072c5c883b117fe0f5461481cf16720b2468d88f312a2115202ccc0f071e48044598c45069e2ffc1ea8c2900b22f0c21182bf00d22ce429580a5235a2f6409fc0d50b5501a60ea91ad172208dc5ec4059836a303c1c79201116631141a78bff07aa30a40e28b390a560b248d68bd901aa130c5c88649079a104c60e80590702198447284fb034624445f6809f130606cc0b1814f186618dc2a58421027d01666228649082630740ca91ad069e30a4433816f073a17bc3fd80691d3639dc2698503072e30cc18b8421205a3d6c8158059205107164598c45038a0acc85b8bd8838b42dc29f81d517220ec41a784770bde39dc30881c488ef2ffc1ea8c3b11ca45fc4a7845586ba1002214cbdd11ca2f9a1e3cb81171e23948d48b8a873b17bc3fd84290ff603aa1c7c34b18220e264568c488697224c4508c0e851f22dc6ab40db90ce0f2c48e80db06da101c38c880b051e094c1a586cd15dd0d1e32687cd15250a9e1e890c30e0e274c36487b10ce600ec1d2850484a30ebc1eb82a684230fb41db42039156359a086c3ef021a06b20cfc3c1021a0fca08dc91713e2046a0c1c3bf03160114170836d145903e612880f882db0f1c3e08383066a1cb41c4410d85a2077204bc39d071e0c92037c4dd00de081c1b0407f857601fa007c00f012e0434602816d114646a4615416d916e080a086c097021a05440b6410d801e025c44f88b1235a364a04bc10d012e060c073c8b701cd060e45b8346812f003c08683f7036e19e40e6800d051a067c2c180f30306025c01a82108603227c5e2428da35a040a04bd17d19fa184c3de87b10636025a0cfc19f052233ba086c10d051a22dc5ce428d821a06fc0a8823391622ea20dfc89f175906de2e091c70301043600791ad021905fe36586cf19f90436318867902fe003444f8b3b178a14a405285c102061c9c1608e5b17de07b403f828d12562e4c4a688d10e0e430c26d810d0f7a4b8425f8ee082ff1974007889f0b82040c45b852718220fac16781d3078a3b9467781ad081a2e4c61a8c0117de0d541ef82df076a397c0ac823302fe240c4838c1f0f3645fc49b85f110f606dc18086110c1e05cc0f685c3037e2f1220ecbc316f62ec4772841c889b2f0440e8b8e88970ae403f441d9cbe2eea1a9c89f0895026645b8184801f0d4c007815101320ade4588bd6807300e415b4353813208e644f8bda8133003c04c862d0c6218cc11c81510a6a115211cc0990c5e18c4007823906a63b9461043538132) (ReplayFast.packedGroup 6 0x992028c069054605ac5bd8b23083a2ec45dd852b121205644788fc70222102c10d8fca80830fac67789ee805f076401281d700d203240fa800b0e961b240fe8ee50e7a1c4c38880350e3a191c017841303a22e7c03b8b791732415c5d1402f82d60fac333841325aa023c4a28051005e2074481917f1d562cf40b980cf0a3a377c6e186bf00e60dc4020402f96fe2e1437d81ed1fbd00960bc8025005b30ac44c8c26804b05e40128bc111322f12012c647078a05e40eb81d900d2199c15d802517262cec31f881d0a56277c48480cf11e2031429d824f183d00963a5803500161b2439e87110e2a075c0ec80c9004a22644ea8b8e804b0764005874b0e3a05e4012802d113221945f587db06f900b644c8bfc804b01a41968c7911322cdc2268beb0a5624244d3832912f230c429d84d90842306a00cc01b004a00640168c0517962ed415582370e4e2e0c1e8802f04020e9c5ce83d303aa2cac29580a5027d00be6028bcb046e2e0c1168c1103962e745a081d5165500b600c802d17722f3c1d7822d07ae00bc0fa8be3114230ac1a78bf506ae0b7c128894f12a245fc4798087170e064472f88bd1842181c2fa91e9024e14fc5974087869e2fd40e590c3174200d428588e5184500be0b3802d803200b40fa802f175e2ec415983d7075a021c5bd804d069e2ecc1ab840112a223cc0d28e5f029e106c4e987bf05e617d42c790770af6049a043c6470396104c11d804d91422f12017c02d003200bc026834f010e05740ed4087869e0afc0fa81cf0a7e049c2f785f5010e08dc5cb8bd1178e2f241e18bd2810f2dfc5c08b7909f62e2a026c02f003222845ed8237172500be01680190c8e21940ca81cb23a21c1c86187b1006a16e401786690a1618ac2ac8145026a07545a8402f83aa104c15f872700ee2284104813117b62cec31b80a5082100b601688b3178100b600c802f005a22cc0b1402f8032191c432819507a2089c334868b0e0e080486186c9006a1cf4388871301d618ac353854d0b5216dc02681d505ae0afc323851d07e2021c063802f1166306a00cc64701f630145da872702de2cac29580a5058200645c1863f103a240c484898b11e225e4467811109b2136c20f86090c1646b4608822703ea104c5ef8c0320ae11ec23c8463180e1e143df8883022e1684097401981f62ed40b78b2b05823014052852b0e4e28d43238865032a0f440e58409173a304420a8667044e07d48e8870708262f7c8618c070f361ef43d88c03006a18dc210873d0b721364386862b12ee25f44ba8549130a23d449689c30ad215bc088824b03e2056c0aa82f7090603443c28747110620b400c416f81f630145da87270c8e06cc0fa8bdf03aa2e0c33384130a7e300c344852320ae17d460340fb81f622848d68c2a81f706cc07d81f7114205bc8d68bc482df46b4450816f03ea09965c989d517dd07de07d81b303ea073c45081f7057e2e545d88bc5069e46a41fc8bb3177a13b47e141f79142073c0fa81f7172a2ec45e2834f23522ecc27d8bbc83ef073c0fa8727075e07dc0988b79069e10b4935838483ef0ebc45081f507b207dc2008265069e46a4134891111e620745bf8357170109a61ec845b08510996450845b17dd07de40d894f12a245fc479881d17260d3c1e340fb836607d43238865032a0f440e591d10e0e430c204879b0f621c7401a85b903aa05bc450813104122f1459d8bef07b218dc29580a50cce104c31580fb0a9213644bb897d130a234c496856f0b4a0be412541b3a35a089a0b7c2bf05922c8a062c87b234a1b2439e87110ae9009600d827b03ea42b43df80250f3630846028be302de2e1c2b580c482df122c5fa834f0189059e4598c26818b22846154079a282458423c8fb2804b05bc00d8647004a089c20983cf044e274c026864706d607548d2807704fe0824210827f011e01e43438167018904c65ce88a11759031637980c480f3059c13540778a4614ac596402584f6006c323836b02de009403c83cf10f646944e98077004a01e416c40c593ae02b406240778d92006c32380770366006c32381310b3217dc13f81f708420822098c01b0c8e1a1c209808f026108266038147914230d2098c1b304fe1bec3738f8121d211e4881407983b6065c32389ff06d60f3c4e991a50e5a21ec364823107ee141c03c826504be01dc0ed89d303ea05ac323887b026216642fb884b011e09fc291826a82631a1c098860d028e369c10382ec828f1bcc25c4131811e160c0288147041101e61fb82310541009632383cf13a6469443d86c9004a01de2098436804b09a4323836b079e469443d8025023e04c409b80770bee36aa03bc27f0a4601e4135402584d2191c29f84130c8e0dac1e791a510f609fc29180770232009403cc22110960cca012c647079e0dac13f89d303ea199c34480790de605ac14a80250efe0ffc82982839706301c0ac8bde80ef01dc425826b8de607fa134c64713fe0dac1e789d3234a1cb443d86c904620b34171853f04d209fc2918283024a0a6c135429583ee43c423090fa850701dc2f7884b0d7e07fa03bc6e7052a1dfc3b680770dd645a213fd2b7180509a62fb860d0de609a203bc02f13ae02b43bf80771f5509ee0b78226848b26bc1b483671819089e1138c0d11323042113c8a103f322cc62341f7a1ca)) (q (ReplayFast.packedGroup 6 0x1592051c67903d6269c04c88b71162327c05580a3001d02ae6af862f16c214c437c81ae80a719b4432865100a602aa0b0c66d0a72461a0a2cbc701b60adc0b08b971156227c5ec8bdb063a3b940a8818f0c1e2f440a28bd3179207bc2a583df02ee10ea0b0c8b71795036e45b80db02c207345e5416181b62f1c06d823901b6058c15b88ab17b208440b04167931e47b20b1c0db116e058c33c81e5040233ca0b1c89f19e9036e0b181cd01b622dc5ef416381b62c9c0b380db116e058c33c8bdf02d208442928bec82d322c45f5416781b62c9c45b80db02c6059c33b867917be2ec45bf91ed121224a4018852517c611045f641678cf207241008b550a4a345a0b1c0db02bb227c5f74155913e319a08dc32b0275036e08d88b701b607340a0834281b7055408d815d01b6379c0c04161877e0fec1b98bf882ab046c45b867903ca080405d411b823605540e4815b913e2e4a0aac8b702362e0c60885911b66061208dc11b039a039a08dc155010217044d385310206039c3e0838307da0dcc38e81ad0546046c44f800f0c6a30ac61e8bc50cb2054c12f867d064e26ac0a788f314c502de1b680b682ab17041e586511b76417418e871d04e20d4c15a811a82a7173461a414d91462fba0a2cbd10b9a2f4a0a0cde702b904fe10081e4826300f404a412d8c6a18bc641411b845a0c0a08bc7f705d1043e1ec802c81fb19cc74b81ea81f714b42ac407f80fe2d240d340d9886614ca05cc0b901630364058807881b311c423e847f1f41035e7d9896108d63e9a05cccbd1f6102760388188803b0db417080d7111248540b4809d003a06aa012c025003202e439b86510885034e26086510a7213ca068c0e90cda0342018c3b922e9009601881cd004902de31d82e103820c8c0a7879b02c100ee1b982e1016d00c6018803b0032310c3288899063a30fa00fc2cf003d02de1e28376807703bc0124031974e00c401280b7134e00645fd8c2f0ca20c7429a803b187d02de01883cb05c200941b681d3101a0d1c06c8183059e02740d5801d00262362012c025181500c605b80ef006102de0778025003219444328c73032a0f4405b81410ce6130429c821509ea18ac09683e0818f14e406340d18982157c31585530635031621a84f48157130421c866d0a72157c3ea82ff08ae0312051c66f0ca22194260853900a610e4072805d061e15dc39580a3082d014e337865110ca130429c92f10faa10e4197845700ba15dc1d2842b0aa6014c05540c9926a49ba063c3930ce61944978832f0ea605c41d281fb073e07ca056c67301d202b2062c05d061d02f643d91a50d920a5a012c0190f56092401240ad8eb2064a023c3d10caa431c023402d876200b2052c6990419028e3a6830d074a10ac05e4093866a0f3c18f83b704de0e5404991fd062a21e2049c6110e5a0d8443981530f31021e4498899188901de14e857d10ed01d6440822680df4b6c078406980fa3072028c35d06c62f72020c11b11c900e63d38164806f0b7c19f402f91223042016ce5f06c6241200dc0a71cfa207200cc01b00323094016802f05022cd401c8bd507d60b3c01b403985022cd40e68281166a2e9c0778db3171a08dc5df819f06f604345fd8c37188623943a4811a805f0064426802d039a006400d802d184a2e9c0178b8d187e00e40d18eb680732efc75b82d101fa1934077801f007230bc5fd803b889230da017c1d3005b00644268019003600bc016803b18160cc43d5403b9816077c2b587aa805f00646058c25177e00bc0e38b8d03461eaa017c01b0032302c01681df218600d411787110f560f444e987070ce6141401d402d8032302c012c8b3187d006600d801903ae0094017817903b200b40fa8ee500822f3c6158b87165e2f8c6108e5f120645fc18580d2808300b477281d703ea0764012802f00161e6c3a5871d02f2191c0e880410a56104c0348051056a2e4c0f38bac80a3191c3a5871d00161e6c012802f03ae076401681f51dca0744020852b02f22514034806f05fe088403a91af17322e8c0288b9e80eb0ad4295866302fa186c03a8b8503fe1a1c056406f8e923b940fa816b00de46bc5cc8ba3173e0564210905080df0ad4295866302fa186c03e8b8480d32df45e68bc717a201460518421205e133a020cb1f164e018c598863f0826313c03b8b2d1212241c2108979130a1354305856e805b05e401681d903ae0094017874b0e3a05e40e8804117262cec5d6863f0146043a020c025005e075c0ec81d1008214ac0288899175101463318899171e186c5eb404191322cda017c00b0e961b241e2864710ca07641f582cb046209540a685070b66075c188831b00de0bb400b8e7f047d00963a5800b0d921cf438a871102f20f14432802503ea3b9401781d702d601045dc8bcf18562e1c5f18c21055608b43a483e510c206441dc8e5f02b241244818e41080a024a020c1f51dca05ac0bc81d9019201a40208baf178a2dec5d88bbb0e9205647e7404180d23b940fa874b0e3a191c2098077008208dc5e38bd120ae2f32020cee50e961c745be8b89235e2c7c15581c4805f009477281f500161d2c36481d903fa075c0b580c9005e2ee45c38be318422cbc0ac8186805f1d2c01a800b0d921cf43888715004a010415181d903ae03240fa81fd1dca05e44368051005e) (ReplayFast.packedGroup 6 0x2040498b448113006c0068047113e10fc5af40818036003444f8b5f11622d7459f823704922d62023c00d032500d68d681448063003400d8b26801f0aa406a84d11496317a006c03101ce011c05e810301a200c400d808102460504317800d1b7607242a180a7006a06fc00785cd027e19f412a89a906e245fc472812c801f18bc018801b001e00d40df80890a85011e091862f0102040c05e90c30e3a1c1c3cd80310036011c00780350a86029c2e6835f0cfa053c4d58135124a027c225404783da048c04082ef017a040c11e80470e0e1e6c86180d11dca006c2ce8531000613ac09a814f04560d7c2c980ff0dfa17c405240ff83da0bbc05e8103047a011c04085310006227c38380d11dca00c407f8c1f00fa1bec7b6828b1edd04fe0188238817b02f40818031003604fc31a81231cbe23cc4d58141001a0d946dd80a70b9a00d433e414180620c02091c0d102063b940188122817b0ecc04080d102063b94018813f014247b44848907125224dc15c80bd02b2048a09fc03102b50206018801b0101040e01885c081a300c408140bd83da112c123871d070e39c467e40a78cb2196c61e40898b9a06ba01bc357006d01fe32c80888063029c03f8031003619e409f80bb803619e415381e0814f02ac03fd1ad00fe050401840898b9a02ea03fc07f087e029c04486790a4a00c40a8801b00fe164c33981ef0fba0c1c1078bfe814f0bc4018408980fe22ac00d843f167100c6018867903d60224100801b03c9022633c80310036078a018d1ad014e06040ce86770372072400d80bd06ca0224007823517a6308c0188c2c817b029c0c0819d0cee06e40e4801b0b2a08d401a87910cb2070c45889ab1c3e30c2053c181087e01fe00d922e806f0eb4743401b80fe040c01b80a7003614d4328800e814f01fc0c0401b80fe006c2dd407f806e01fc05380d1078a02f420683eb07e613e2068c07f006e0f14053800f0ca221ec4278403017a0fcc0d0886501a209e2091c89f186903fe44f82c2817b00dc03f80a7001e0b3c08f805280ff01fc2e040a780fe006c2a1407f80fe092400d803702a20ef203fc03702a2006c1de81d30aba308c5c5800117ce01fc0498bbc80ff0ed4053872700fd00de0b780e7006e02ac124800e806f22dc00d8c08803b22dc0c2401b803a040c00e801b017a0b3c1f581ad113e2fbc00d80bd039a0b3c1f5801d030e03fc44f8b930b820f14677840d06aa04b401b8bac81ff3b942e040bd81ce00768d6801b8036040c00d801d02ba061c00e8123017a3b940b583c50036227c0a980ff06e233bc0e682d102ae2e4c1da819117b630d45d68bc502b2129472f81ed07c608b448190331c4a05c207fc1870246006c05e889f17263b940968c35039a0f0c5d640bd8b82006e00e819f02d2061c091818f033e068c2ca88b1003a19e45eb82af00360b4414b80bd02fe1e440b585fb1862159c0c4401b9162006c07f8c26834706040cfc2f1031d064e4558bec831f23ec091c0e702de061c05588b717062f2c0498249024506365c984a5186906265c784a51861006e5c78bc100362f5a01bc3c3006e30d200dc1ed054a08b400d40398a9600e20c3c1d301ce061c153816e830f074c05541859156345a0c1c8e517b905c617a88bc817b0f3c32680bc80370ee400d40778c9a01da0b6c0ab240100d601a80188163172c058409981320c4a094c64b025105860728160803b0bbc00e41678ce60b72062c539018904ee06e82ff2355034e1c881f3074a10cc39880d2806306a45a4803081a303a40688161074616ba094c1990aa205ca08ecdb303c100ee2b8813a80030bbc00e826700760004177801d0cf204748d680e6823b0f2c1b983eb1b2a396a079c3b9091232ba071c0e300450006177801d0076000418483f701ce05b4055400180020bbc00e89a704cd02ee0b381c280030bbc00e8001039a2d34073400180760bbc00e80011b6607240554001a35a19e42e087c1079619d42c180f307ee065c0f28373235a0e0c18e80bb0002184c172811d1bbe1b0418d40a388d24552000c36f05c207941df840d16a60c8419180010145047642e88550b6a060c0c69215025102ee4448a2c814b114c57240a385c20efc8e1403b85de0a3400e40358a4e14c4597401d8146051406d8171014a007433c85c11b6600ec00e85c106e602ec01a8395023a36cc7728259041504b644f8c00806b19e472d831d070606b409b811f05a200d49368962814b036c0a281710146029400ec103030a0efc0c08233134e074c1f1801d0b2a1e4433c85fb0466062c4588bfd025a05dc1a2877d0eee1dac834906b246641b20c2c67903ba10fc0c041838d3a1a6440c403b833e00ea00ec2fb0039031632584c101ca038402e80c5004d05ce43386730a3505c605580db0cf2077c32a831d02df22dc1a14163915a2eaa091cc05046e2ed2086c8b71162327a051c0db0146058c09183650cf2074c44f8c3d021a16ea091c14501b6028c0b18ba502462ef426882371666074c5c541238146058c09188ab1162227c6ce8da1014b443c178839b014a0e92091cc230246194428441638146003c05d866d001e0fbc22081b68177170409181028147051405188b70176103c1018db3024631c414782370126331a05dc00f024602ae45b80ba8147051406d80a3116e))) (q (q (ReplayFast.packedGroup 6 0x3626084e9001a06f40aa4011806e300c05281d1002100ae1dc80a123d20934301817b124500460088b9f014a2f840ae802b183e05e420c87dd0082306c077815117e6083c1c04041814a00445f0802b183e05e44528c1c8057049c5c2808d1cbe30541a88ee502ad00460ae8011011a00ac0938b85003230545968dbb0b0e2eda015cc1d11262e7c008802b06e6029440d8127170a023460e8337013e254c0a783bf0322006460f8c15165a03bc322866908320fbc0a8920f0ff2161c5f981ad07022edc07c88e50cc2152c12d85df04e624446bb84468057049c5c2808d183a254c0a783bf014a306c0158bf305c20db4448843d0832307a015cc1b183a224460d8127170a023460e8337013e029400c8c1f182a2cb420c86050b0e11243748bb7182e20140494011934e3074008836d05c20efc0468127170a254c02b814f18363a444488297183d00460938b85011a00440a78953134e3072008cb9f17e6029432183bf0116034c60f89a702b601043a2805b0f8e0dcc2fa885d0b1a163c42b8325064e025c00c801102a60e84015826081a7022c0528ce70f9a1f1c02d4071803a1f54038805480b7016c60d408b97e602945cf80d30242339c3e7808a824307640bc838111ca05dc489893d0241034e1b980d2824310643ee83bf10261eec172832506aa0482049c25b04f90236052809302f2307c05280930c8e023418e8156811b02345f04093812630744528c1a8127240c8bf80a503a22e7c00c84e90bde05ba046c90322fe0234049816102d205be40d8c17183a23945f9889301dd05a605281d1173d0586049890322fe02940e88b9f014a05e460f8b3d019e02941e2801900f6187c37585e88127029460d88a5183a05e444c8c1e811b02943328127170a0ed4483893702c22fcc16f809318360d6c046801902d20c1460a814f114a179c251854d2362137c60e4169814a049c5c2808d0f361e8c00585b11afd024e00c80930149058605280ff101a055c60f415d83b202920adc0a503b20e02093c0a503ae00dc601405b913222946c34037814a4adc02d86970c8e00dc00c8545024e092400681730bfa169c2a9855502c201740b34037a56e00dc02dc8ad183900de052805b014a22cc60d81f5069e2fcc0ae85e107ae056c4e283fd00322f846dd803706ae0b7c16b8bb712a23a3c74988c282bb2f340adc8a1235a307a068c53701b60c3c068861e82af226460d41558d2e19a443385790e0e076a077c0ef0149054e3088618823b430c67e921d0239016e05e812680af016c02b4123a0fa21bc840411d80020792051ca290ce6130429c831f04261452048c091023a028c0918fa8829b2294624401f83b2007a0a2d1090ec2442a0a0c6470001007e00f80ba803b1914260801c820f2194083413f827e2d844508b74827f22cc44c8b64800b001404c41378e62178a06bc0d7003104d633385ef0d4104b6333849e825304a460788a5181904a645988ad1889048e08e84671f71047604880a308fa11947d540a3890211fc051410790ce00ba06bc0d7023e0b342c085e881fb12342fe40d7800204dc16682d101fa375a048c0d712c2120c2369150809f041c0ff8091009d03f607e8378821b16b43c640f590ae03d442e410783fe041c23a845d1f55041e7d084692275040e00c8645068103fe049801881ef02ac44980b081df307c1a78c1a81c7130429b866701c5039e2d6855881c717a417f851881b714dc32284c904f9034e2fa80f681a3317474185e8819b1a644cb40c987c603540648942818f066414880e301da00a438e8195032e004c041805525d637c2062c4e9003102f629b801880ab020c02a83a3072200a438e826d19f100fe01f81430ede1e048b840258952010c97240018002009205dc00101dd02e60008be88163000462140ab80023102053c001187d02960008c188133000459a40938bde13a201ac1eb233600ba018c0310432087c6e040319bb2085c754402f806a00bc018408990d221ac0ba401980020062040c08107f23f0a040c319233501fe28685ac80f302e4058807f00f211d48a2407f89022d1a023cf7721aa041c7f34035806a22b44498d72806b36a44508d70805f22a40174031913222cc6ba401d8cce18aa002c0010009006e0008280801f1e3c2ac400d8ce614e4094800d018a034c978400d825203140634001801e039c8d6801b0002003c00680db0175006e00780aa80030004007800d006a0432000c00f001a006c33c81b500020a2404c801d023a053200ec00d0002003c1cc867901320a246d9803080030004007800d003a011c0da80ba808f003c0b74031803647c2007c001001a0574044800f001a0572007d1ad010205440238ee50062003c00680db1932323c64d853100fe10fc6254035819a1d6406d400f801a006c32e8047006a0204007836501261734298862f035e19f40a289a9059645fc67781828127024c02380811dca003444f8d2a8127003c044c04701260202007c00d02ba46b4006815d008e10fc01a800d028a109c48888f3001e00340aa91ed113e32ea007c035001a0514213891111e6011c0408ee502a2003c65a91ed18c5003e2988145084e45fc4d4865d01120924007408998a632cc2e681c2810300340b44035808e003400d889f16be022401a800d0036227c5af88b116ba) (ReplayFast.packedGroup 6 0x2f72016c019069e028c01640378a8a1914095811f04fa15dc197873a805b19a400c8493069e219c01685370182076c8538604805b006401683ef03ae181433484930c8a034c10285370aee322462e84fc805b034c06e834f005a2ecc5ca8bb5056213ec5d880f7115a2f0a016c0d301ba0d3c0168b9717962c945e482bd178e03dc4568bd8805b034c06e834f031619a400c8493055a0b5c01b802d01d646fc3fc838b07a601ec0288bf1173a05dc0a2853720c9014611688ad17fe2eac0bb866101aa15fc0dd4037965600044568b38805b1d140648b9d0002058a015c00300362d342cd4003800630441c48003182200040fc401589d21304333854510ca191413e8533234a21dc05a8115072215e41fa87d4802701bc8f440038162004c00181d9006d000e00c80b103ae130429b8667178a13a40ec8b3b0582000c3a580db02aa312428c81450e4a014487e4003803202c40eb801309d2172c01587570ea200542f6802d187a000c00540158e3a00ac0288029003202c40eb8bc50cce076459d82c11726028427484c10a6e19140a28feb1d42005462e84fe80a30a4c009402b816200643338013178a130429b8519052202c400c85370982199c28c85d303b22cec16084e9002a05143b5877d0932442a00ac013018e033c00c80b103ae076459d82c1172602842748537092a121c750863b1892007461a85730015004e5ed80651676006405885370c8a0ad40158bc51b7601440098bad01aa01f404f827d0aee46f407180150162006429b802d09464b9203ec0b103ae2e4c6248487005a0512015c06516760ad405881d717260ee4050807d18921d2c0e8871d175a09345a4802a80fb08b4320872501e501960ec80b080071e6c12981fb0005014661e8013175a198405881d7172600646dd803718922cec5d680b100322f6c078891111e60cdc052809f09d2311c13e91bd01c600540ab404d8eae1bcc2e94037859600640588dbb078214dc59d802d028a0b1c59d806500fa3df2016c019016219140528413188d004e0e880b0800706345f74001803200dc0008dbb0006056c16a84e90cce17bc2b1400381ee00640008003034200dc0538bdf010202e2001c001003214dc00c80030b3a1a8c00087db02b63b943a581a110ca04d407a85f7011e024433f811a800700640008003005a023401b8001003236ec16d8003014e151407b802d06ea01440d0865110ca487405480cb072209d407a85f7009a0e3417586210256047c8d38157002604342f4404d803200dc05380f7009a0dd207ac01909d20002028c2f3022e013610381368007006400080371b760b6c0ea854501ee194414c8bb503da000c096828302d61ddc3b5877d207a40fc81d8413048500b60008019034200dc05380811b760b6c0e782a303aa04ac01685f50f7e0fa407a402d828e0134016810f07b62eb2026c8a1172500de0268001800200da026c01901ee36ec0d081fd00a2048407c8375069e013405cc8a117dd013600c8dbb01720132090c0510032002c046c84f09d1014600c81a101ee36ec0fe80511dca0f140468cef03a205e40eb840d07d605ac0908bef17622c9c5cc8edf178d048605c8b2316f62eec5d982c702b20d6482140518032068407b8dbb03fa03e41628121069e124c0408051029e34ea090c019034203dc6dd81fd058a00944508425178903e65da8bdf01730aec05c40cb8e56487205cc1ed0049015e076801d00ae174a021d2f9048614ca012c005000f031400d4005800e001400d854100310016002907b0efa000a003c00520f6001c7b180f900060534839813120ea161473686bf1c3a139400c4007894e001483d80030282048483991ff20e900160b49075000a3d8c258801b0156000c07f9073004a010c2f38339000d02ae343801a800b05740b4907502da000c255810920e6001442585bc800b05740b6800302d241d4255810920e6006427380cb0172001409180aa819742040b6800302d241d4255810920e600640ae88f72062161473682fd20e2214430080cb0bfd05760ae816d82d241d4093801b0bee05b4360877720f905b6916876b20fd05a624c801b0e1205862f786be82bb1a1c001415b83b2006a0abc5f50bee42ca0aac64501b60d3424685e8808b011462e84cc82a3246c81a809b234d004623c8010829f1bec008414d88f6004203ec07d002105162978010828711d4008414188e6004209dc47f002104c62378010825f11b4008412788d20042090c4670021042e23280108213118c008410588be004207fc45d002103e6240801081930aa4064400d82f20032033c08900cd016e08981308097016c02540258d8a009207bc1f5000903be04488ca81bb04bc0bc838081a703fc00d40bb88e20042053c2d301ae0b62052c8990299026611883c107d60ea204bc1990039015e2ab831a807f00fc0a1814502861d9c3b9910c808f011c02b810880ff1a0c03f409380fe1162048c6f30dce0102046c1d9000101e603c84bd0021003e114807f0ae6003a045c13b06360372002c0010009016e0a086470009006e00d8099000205b400d8099000202ac04588a500b602ec1f781ad014d016e45280a70116006c04c83ef059e016a045c01b0132000407b405b85e2380202bc10b020a3fd2027c4bb01220042020c4b7009e004201bc01b0131)) (q (ReplayFast.packedGroup 6 0xee063822301da02640a5801c805b0fac015815b078202fc90c825b18c203b2013c06901360112009c6bf00b20a7c0314001808600040134003809e012c38480ab0026012c001808f00a61afc020401380a6004c05585710afa012c001808f009e00ec00c805f10ca269c03b811d10f60dfc12284e104c60e443158047005a04fa02fc01900be06542b8804f007605cc017405f8032000c027802f00be076a013c013004d01a600380230a6500460368092801b0034008800d00d23e7c07f8fa880d3003409381432271006e03f801a80cf054c00d401d803a006a032c0db0035018e2e9801a80b317a400d40578942006a005c00b0035014e2f3801a809f17d400d404b8be6006a021c5ef003500fe333801a8077190c00d402d8cd2006a015c1d10035008e29b801a802b1a2400d40078c8a006a001c01b0032191400185d30c3e04544988007091a13a2003c01b00321914001861f0086151400381151262174c036802302b600fc274801b003213043338645007600542f781070b59005600d8019086a005c00384590f1a17f400e800102660332001c01b000600640ec8015004f0d2c01581288007006c02180190a8a1914003871d0052012c2bb893100a604e40ad80e101ca1444027802d086217dc0138075000605cc2ab8166805b006c00c8545000e012c38e80290c8a15dc4988053008604e4288804f03d2056c0e78667007610d401685ef020e00742a983a5044d00b600d871d005200642fe802d22ba0cac00e800102661c2a01dc01b02ae041c01d40538036014c08c85e880a71bac033404b824a006c0258019008613c4028871d00521514020851103b2058400d804100321304322810707921afa025c01b0032010c27880510e3a00a42a286450bee17b4009804b00821444227845100ba014c07181730aae04dc09440538036006402184f100a217b400985f7015a089a025c49b0095014600d8545024a01e2026c01b016a191402e819b24c5010e00d80c5009a006400d85450c8a1304074861f24821264021404d803600642a28645009a1b840288053005617dc2fa8881044214cc13e80b51365014e00d80190e1225ec24c91bd022a17a2028c01b0cce040a026c01b003213a402680190036174c30f85dd0bde1c22026c0190036174c30f848f022a46f201dc03b2165012e00d86451262044c2f44045a37a006a01bc1d70035004609d810b01763e6a006c00d227e3e740979136801b00340088109229d00367d381051f61001e0ad800d00ea001a006c0010056056c1a54007803600642a280030cd204ac08f802b000e035c8d680370faa46f4029800d01f900e6274801a8027006c009802b0002006433381d903ae011432284130a6e127c449805917222f0c61982c1028a02842c3890911e201a4088401383ae07640e88045007230e45d48b8f166e2f040098c45095a01bc8d68bd6802700640ec81d7008a191400984a101a213a4432804c807300640ec81d7008a191400984a101a2074427480510096002c0bc857d0072038a025c05103b201140e8838100de229402c86050e8a012a028d1ad1132000a026c71d0cce130400580290af100e664491bc802700e402281d103b2075c009800302f2181406e874500b2012c4528ba917ae03245e0404b97562f640648bc28027226461c8ba9171e2cdc5eb8c311782197c31d8012808b07440ec81d700a100e600c84e90b9607440ec853703ae13048d680030072011444c808718722ea45c78bc11862002c1e281770772152c3cd8bfd02ca2fac0a880b6808b2204043801909d214dc33381d70c8a1304022800b0e961cac398804d0bd2187c07186eb063607ec025921b0bfa05ac7108e551c12126c03181011b6d013600c874b0e62002c43284e90cce075c260804d0042066400b88d7018615e402b80fd237901360058865003213a433381d70c8a130402691bd1912031c00e921b0af21562026c0190e961cc400584e90afa17f424684310ba603b48ae8276808b006400d864503ae07440ec804d10ca00040058dbb008a199c26084e9237a15f42fe89e3091a066445c85e8809b006c0ec81d103ae006432284c10a6e01944e588b9009a052406d8045012e02bc435873a80cb006c00c85370cce07640e881d70c8a17a430f809d0dd606640a4801d02e61c5c044875b0aee0114026c01905960194026828680cb076400c86670a6e0744032801d0292027445c87d480cb14dc3338625033222e4038405980b22cdc015800111262ce202cc899114a000c0bc8b3880a300e43348867003219140ed83ef0c0a10641e086e900b2125c2f985ed00a2130431580650f26096a032c5410cd2219c322862b206a452c3c9842f02960972028c0190a82014400c8669088a125a02cc03903b6181420c86e9110219a400c864500b21c743978735098200a40774039800600646dd86450696075c037841309d214dc2fa85ef0072000c1c0865f11262ce45ec8bab00d20b1c0a2817c807300646dd83810b9601bc001834b04aa0b2c184835506e2214401c87e500ca05140a782c721f501be043800280b3000c33480190c8a00ac02c880d017a1a242fe80d9052d01660018059235a000a028c0290ef21ddc74f402b800600ac028801a80cb2c8459487c5164d01468d6802c80732e045fb8bff0072) (q (ReplayFast.packedGroup 4 0x2cc005804d03b5002e04c800b0a590036011808b063604dc0068034802f0d2403c400380d21cc439a86c90d3a008c00391b90022003c2c080730a1e39ec8d080090002000c0108017004e030c00f802e804f00dc0af837e8007000c034871d0052008c00391b900221bcc00780250012006c03984c100ba3f5400280e700390016018813d000a08942c440258072095c12086c100d1003e008800f25f2003c00886f3004600fc00380690d82005400086b6801f002400d801100e6008c003800f124246e401e80850046001c0088073124246e401e803300a100260088009004d003e0078cab004a086c10e8f80803700442c08073004600fc2b1918505221792007c00f1eca0094112908a8023016406f8062801f003c7c982191eed003e10b8284801b0064015803702b600ec007800d00c2016c92d8757005900360078511007613c402086e1001a000496f400d896a0032007c03b09e21304003802b006e056c01f80630362031c021809500b6005c02280110d82138c114800f00cd0046003803b09e2018c01b802b007e13040ad81b1018e010c02d8095002e011488780790002003c432806e801f006c1148011001e015c00580fa808b033437288650016003c03c404380da1bcc016403b8056056c01b806500d2012401d806b24b5) (ReplayFast.packedGroup 2 0x32008c01f8007002201cc00d800300020052001c1990106017402a4001802201cc00089210de6003c0128009003616042608007091a00142d6801280030044003803f004601cc00786f3004a46e400b80690e3a00a426080030d36007400085810a1e39ec80c858323420cf400685572436)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32540 : (runProg 6 (evenMask 217) (s32540,get4 s32540 0) p32540).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H3_R1_H1_R1_H3_R1.H4 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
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
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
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
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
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
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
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
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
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
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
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
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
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
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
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
  have Z1436 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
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
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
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
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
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
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z1977 := (m.sepC 38 (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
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
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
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
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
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
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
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
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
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
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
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
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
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
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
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
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2747 := (m.upC 53 0 [55, 49, 21] (by decide))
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
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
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
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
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
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3022 := (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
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
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3053 := (m.upC 59 0 [58, 57, 63] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3057 := (m.upC 59 0 [58, 63, 51] (by decide))
  have Z3058 := (m.upC 59 0 [58, 63, 43] (by decide))
  have Z3059 := (m.upC 59 0 [58, 63, 27] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3065 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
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
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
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
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3973 := (m.poolC true [7, 11] [16] 0 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4009 := (m.poolC true [7, 35] [16] 0 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4065 := (m.poolC true [11, 22] [16] 0 0 (by decide))
  have Z4067 := (m.poolC true [11, 22] [32] 0 0 (by decide))
  have Z4069 := (m.poolC true [11, 25] [16] 0 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4077 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4101 := (m.poolC true [11, 47] [16] 0 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4111 := (m.poolC true [11, 59] [32] 0 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4117 := (m.poolC true [11, 62] [16] 0 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4149 := (m.poolC true [13, 35] [16] 0 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4387 := (m.poolC true [22, 37] [32] 0 0 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4479 := (m.poolC true [26, 37] [32] 0 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4543 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4565 := (m.poolC true [35, 42] [16] 0 0 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4611 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4612 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4649 := (m.poolC true [41, 42] [16] 0 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4681 := (m.poolC true [42, 59] [16] 0 0 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4684 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4699 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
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
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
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
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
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
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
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
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6075 := (m.poolC false [5, 43] [60] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6179 := (m.poolC false [9, 17] [60] 0 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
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
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6353 := (m.poolC false [17, 23] [12] 0 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6377 := (m.poolC false [17, 51] [12] 0 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6379 := (m.poolC false [17, 51] [60] 0 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6449 := (m.poolC false [23, 27] [12] 0 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6451 := (m.poolC false [23, 27] [60] 0 0 (by decide))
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
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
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
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 58] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 58] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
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
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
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
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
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
  have Z7648 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 54, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 54, 57] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  intro h12 h20 h56 h64 h76 h80 h83 h84 h103 h120
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u83 := posOk (f:=f) (i:=83) ((cell (p:=z) (x:=18) (s:=1) (by decide) (by decide)).mpr h83)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u19 := (R u83 Z936 83)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u128 := (R u64 Z3264 64)
  have u81 := (R u113 (R u83 (R u65 Z872 65) 83) 113)
  have good : Claims4 f s32540 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3034,Z7011,(R u1 Z3 1)⟩,⟨(R (R Z933 u81 81) u84 84),Z3995,(R (R Z933 u81 81) u84 84),(R (R Z933 u81 81) u84 84)⟩,⟨(R Z1627 u16 16),(R (R Z5001 u12 12) u76 76),(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨(R Z2294 u76 76),Z6078,(R Z2294 u76 76),(R Z2294 u76 76)⟩⟩,⟨⟨Z174,Z3211,Z7509,Z174⟩,⟨(R Z1169 u19 19),Z4219,(R Z1169 u19 19),(R Z1169 u19 19)⟩,⟨Z1837,Z5173,Z1837,Z1837⟩,⟨(R u80 Z2470 80),Z6378,(R u80 Z2470 80),(R u80 Z2470 80)⟩⟩,⟨⟨Z360,Z3430,Z7664,Z360⟩,⟨Z1328,Z4684,Z1328,Z1328⟩,⟨(R u103 Z2006 103),Z5576,(R u103 Z2006 103),(R u103 Z2006 103)⟩,⟨(R Z2675 u120 120),Z6580,(R Z2675 u120 120),(R Z2675 u120 120)⟩⟩,⟨⟨Z554,Z3707,Z554,Z554⟩,⟨(R u29 Z1470 29),(R (R Z4909 u12 12) u76 76),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨Z2178,Z5780,Z2178,Z2178⟩,⟨(R u56 Z2859 56),Z6823,(R u56 Z2859 56),(R u56 Z2859 56)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3055,Z7092,(R u65 Z28 65)⟩,⟨(R u20 Z1006 20),(R (R Z4052 u12 12) u76 76),(R u20 Z1006 20),(R u20 Z1006 20)⟩,⟨Z1723,(R (R Z5022 u12 12) u76 76),Z1723,Z1723⟩,⟨(R u109 Z2322 109),Z6170,(R u109 Z2322 109),(R u109 Z2322 109)⟩⟩,⟨⟨Z261,(R u64 (R u56 Z3273 56) 64),Z7529,Z261⟩,⟨Z1198,Z4444,Z1198,Z1198⟩,⟨Z1856,Z5300,Z1856,Z1856⟩,⟨(R u113 Z2511 113),Z6464,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R u80 Z388 80),Z3515,Z7702,(R u80 Z388 80)⟩,⟨Z1354,(R (R Z4734 u12 12) u76 76),Z1354,Z1354⟩,⟨Z2041,Z5616,Z2041,Z2041⟩,⟨(R u56 Z2747 56),Z6630,(R u56 Z2747 56),(R u56 Z2747 56)⟩⟩,⟨⟨(R Z692 u16 16),Z3737,(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R u93 Z1495 93),(R (R Z4928 u12 12) u76 76),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨Z2210,Z5862,Z2210,Z2210⟩,⟨Z2958,Z6842,Z2958,Z2958⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3081,Z7213,(R u65 Z64 65)⟩,⟨Z1108,(R (R Z4088 u12 12) u76 76),Z1108,Z1108⟩,⟨Z1765,(R (R Z5049 u12 12) u76 76),Z1765,Z1765⟩,⟨(R u45 Z2339 45),Z6218,(R u45 Z2339 45),(R u45 Z2339 45)⟩⟩,⟨⟨Z293,Z3321,Z7549,Z293⟩,⟨(R u56 Z1217 56),Z4564,(R u56 Z1217 56),(R u56 Z1217 56)⟩,⟨(R u109 (R u103 Z1899 103) 109),Z5454,(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨(R u113 Z2549 113),Z6500,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R u65 Z434 65),Z3587,Z7742,(R u65 Z434 65)⟩,⟨(R u83 Z1391 83),Z4758,(R u83 Z1391 83),(R u83 Z1391 83)⟩,⟨Z2067,Z5688,Z2067,Z2067⟩,⟨Z2785,Z6676,Z2785,Z2785⟩⟩,⟨⟨(R u80 Z757 80),Z3825,(R u80 Z757 80),(R u80 Z757 80)⟩,⟨(R u93 Z1528 93),(R (R Z4963 u12 12) u76 76),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨Z2237,Z5984,Z2237,Z2237⟩,⟨Z2985,Z6875,Z2985,Z2985⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R u45 (R u29 Z3121 29) 45),Z7314,(R u65 Z115 65)⟩,⟨Z1135,Z4131,Z1135,Z1135⟩,⟨Z1821,Z5120,Z1821,Z1821⟩,⟨(R u45 Z2395 45),Z6276,(R u45 Z2395 45),(R u45 Z2395 45)⟩⟩,⟨⟨(R u103 Z330 103),Z3373,Z7641,(R u103 Z330 103)⟩,⟨(R u93 Z1281 93),Z4619,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z1956,Z5507,Z1956,Z1956⟩,⟨(R u113 Z2602 113),Z6542,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z502,Z3641,Z7797,Z502⟩,⟨(R u20 Z1422 20),Z4856,(R u20 Z1422 20),(R u20 Z1422 20)⟩,⟨Z2150,Z5736,Z2150,Z2150⟩,⟨(R u56 Z2843 56),Z6769,(R u56 Z2843 56),(R u56 Z2843 56)⟩⟩,⟨⟨(R u80 Z827 80),Z3857,(R u80 Z827 80),(R u80 Z827 80)⟩,⟨(R u29 Z1566 29),(R (R Z4981 u12 12) u76 76),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R Z2266 u12 12),Z6016,(R Z2266 u12 12),(R Z2266 u12 12)⟩,⟨Z3006,Z6954,Z3006,Z3006⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3042,Z7019,(R u1 Z9 1)⟩,⟨(R u83 Z981 83),Z4012,(R u83 Z981 83),(R u83 Z981 83)⟩,⟨(R u80 Z1646 80),(R (R Z5006 u12 12) u76 76),(R u80 Z1646 80),(R u80 Z1646 80)⟩,⟨(R u45 Z2303 45),Z6106,(R u45 Z2303 45),(R u45 Z2303 45)⟩⟩,⟨⟨(R Z190 u84 84),(R Z3259 u128 128),Z7515,(R Z190 u84 84)⟩,⟨(R Z1173 u19 19),Z4247,(R Z1173 u19 19),(R Z1173 u19 19)⟩,⟨Z1843,Z5184,Z1843,Z1843⟩,⟨(R Z2482 u128 128),Z6386,(R Z2482 u128 128),(R Z2482 u128 128)⟩⟩,⟨⟨Z369,Z3455,Z7673,Z369⟩,⟨Z1332,Z4692,Z1332,Z1332⟩,⟨(R u103 Z2013 103),Z5593,(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨(R (R Z2679 u84 84) u120 120),Z6588,(R (R Z2679 u84 84) u120 120),(R (R Z2679 u84 84) u120 120)⟩⟩,⟨⟨(R Z560 u76 76),Z3715,(R Z560 u76 76),(R Z560 u76 76)⟩,⟨(R u29 Z1483 29),(R (R Z4914 u12 12) u76 76),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨Z2183,Z5797,Z2183,Z2183⟩,⟨(R u49 Z2895 49),Z6827,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩⟩,⟨⟨⟨Z35,Z3060,Z7128,Z35⟩,⟨(R u20 (R Z1013 u19 19) 20),(R (R Z4065 u12 12) u76 76),(R u20 (R Z1013 u19 19) 20),(R u20 (R Z1013 u19 19) 20)⟩,⟨Z1736,(R (R Z5027 u12 12) u76 76),Z1736,Z1736⟩,⟨(R u109 Z2326 109),Z6188,(R u109 Z2326 109),(R u109 Z2326 109)⟩⟩,⟨⟨Z268,(R u64 Z3277 64),Z7534,Z268⟩,⟨Z1204,Z4516,Z1204,Z1204⟩,⟨Z1860,Z5306,Z1860,Z1860⟩,⟨(R u113 Z2516 113),Z6472,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z392,Z3531,Z7709,Z392⟩,⟨Z1358,(R (R Z4739 u12 12) u76 76),Z1358,Z1358⟩,⟨Z2045,Z5636,Z2045,Z2045⟩,⟨Z2754,Z6638,Z2754,Z2754⟩⟩,⟨⟨Z696,Z3758,Z696,Z696⟩,⟨(R u93 Z1499 93),(R (R Z4934 u12 12) u76 76),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨Z2218,Z5872,Z2218,Z2218⟩,⟨Z2967,Z6849,Z2967,Z2967⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3088,Z7234,(R u65 Z68 65)⟩,⟨Z1117,(R (R Z4100 u12 12) u76 76),Z1117,Z1117⟩,⟨Z1789,(R (R Z5056 u12 12) u76 76),Z1789,Z1789⟩,⟨(R u109 Z2359 109),Z6238,(R u109 Z2359 109),(R u109 Z2359 109)⟩⟩,⟨⟨Z297,Z3326,Z7554,Z297⟩,⟨(R u56 Z1221 56),Z4584,(R u56 Z1221 56),(R u56 Z1221 56)⟩,⟨Z1924,Z5459,Z1924,Z1924⟩,⟨(R u113 Z2553 113),Z6508,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R u65 Z447 65),Z3594,Z7751,(R u65 Z447 65)⟩,⟨(R u83 Z1400 83),Z4803,(R u83 Z1400 83),(R u83 Z1400 83)⟩,⟨Z2083,Z5701,Z2083,Z2083⟩,⟨(R u56 Z2796 56),Z6684,(R u56 Z2796 56),(R u56 Z2796 56)⟩⟩,⟨⟨(R u80 Z806 80),Z3833,(R u80 Z806 80),(R u80 Z806 80)⟩,⟨(R u93 Z1532 93),(R (R Z4967 u12 12) u76 76),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨Z2241,Z5992,Z2241,Z2241⟩,⟨Z2989,Z6905,Z2989,Z2989⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R u109 (R u93 Z3150 93) 109),Z7377,(R u65 Z125 65)⟩,⟨Z1140,Z4143,Z1140,Z1140⟩,⟨Z1825,Z5132,Z1825,Z1825⟩,⟨(R u109 Z2411 109),Z6288,(R u109 Z2411 109),(R u109 Z2411 109)⟩⟩,⟨⟨(R u103 Z336 103),Z3385,Z7646,(R u103 Z336 103)⟩,⟨(R u93 Z1293 93),Z4652,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z1963,Z5526,Z1963,Z1963⟩,⟨(R u113 Z2612 113),Z6550,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R Z507 u76 76),Z3647,Z7804,(R Z507 u76 76)⟩,⟨(R u20 Z1431 20),Z4869,(R u20 Z1431 20),(R u20 Z1431 20)⟩,⟨Z2157,Z5742,Z2157,Z2157⟩,⟨(R u56 Z2847 56),Z6797,(R u56 Z2847 56),(R u56 Z2847 56)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z3873,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u93 Z1580 93),(R (R Z4986 u12 12) u76 76),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨Z2270,Z6024,Z2270,Z2270⟩,⟨Z3021,Z6972,Z3021,Z3021⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3047,Z7083,(R u1 Z18 1)⟩,⟨(R (R u83 (R Z986 u81 81) 83) u84 84),Z4027,(R (R u83 (R Z986 u81 81) 83) u84 84),(R (R u83 (R Z986 u81 81) 83) u84 84)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5011 u12 12) u76 76),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u109 Z2314 109),Z6126,(R u109 Z2314 109),(R u109 Z2314 109)⟩⟩,⟨⟨Z194,(R u64 Z3265 64),Z7519,Z194⟩,⟨(R u83 Z1180 83),Z4347,(R u83 Z1180 83),(R u83 Z1180 83)⟩,⟨Z1848,Z5216,Z1848,Z1848⟩,⟨(R u49 Z2496 49),Z6450,(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨(R Z379 u16 16),Z3462,Z7688,(R Z379 u16 16)⟩,⟨Z1337,Z4707,Z1337,Z1337⟩,⟨(R u103 Z2022 103),Z5601,(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨(R u113 Z2708 113),Z6608,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z3724,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u93 Z1487 93),(R (R Z4919 u12 12) u76 76),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨Z2187,Z5814,Z2187,Z2187⟩,⟨(R u113 Z2928 113),Z6832,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u64 Z3065 64),Z7203,(R u1 Z39 1)⟩,⟨(R u93 Z1070 93),(R (R Z4075 u12 12) u76 76),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1751,(R (R Z5039 u12 12) u76 76),Z1751,Z1751⟩,⟨(R u45 Z2331 45),Z6198,(R u45 Z2331 45),(R u45 Z2331 45)⟩⟩,⟨⟨Z281,(R u64 (R u56 Z3281 56) 64),Z7540,Z281⟩,⟨Z1209,Z4531,Z1209,Z1209⟩,⟨Z1864,Z5432,Z1864,Z1864⟩,⟨(R u49 Z2523 49),Z6480,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R u80 Z396 80),Z3538,Z7724,(R u80 Z396 80)⟩,⟨(R Z1381 u19 19),(R (R Z4744 u12 12) u76 76),(R Z1381 u19 19),(R Z1381 u19 19)⟩,⟨(R u56 Z2050 56),Z5644,(R u56 Z2050 56),(R u56 Z2050 56)⟩,⟨Z2777,Z6654,Z2777,Z2777⟩⟩,⟨⟨Z714,Z3765,Z714,Z714⟩,⟨(R u29 Z1503 29),(R (R Z4953 u12 12) u76 76),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨Z2223,Z5960,Z2223,Z2223⟩,⟨Z2973,Z6856,Z2973,Z2973⟩⟩⟩,⟨⟨⟨Z87,Z3098,Z7253,Z87⟩,⟨Z1122,(R (R Z4111 u12 12) u76 76),Z1122,Z1122⟩,⟨(R u103 Z1798 103),Z5070,(R u103 Z1798 103),(R u103 Z1798 103)⟩,⟨(R u109 Z2363 109),Z6252,(R u109 Z2363 109),(R u109 Z2363 109)⟩⟩,⟨⟨Z302,Z3337,Z7633,Z302⟩,⟨Z1241,Z4595,Z1241,Z1241⟩,⟨Z1940,Z5468,Z1940,Z1940⟩,⟨(R u113 Z2557 113),Z6516,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z465,Z3615,Z7770,Z465⟩,⟨(R u83 Z1406 83),Z4816,(R u83 Z1406 83),(R u83 Z1406 83)⟩,⟨(R u109 Z2116 109),Z5715,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R u103 Z2829 103),Z6719,(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨(R u80 Z813 80),Z3847,(R u80 Z813 80),(R u80 Z813 80)⟩,⟨(R u93 Z1536 93),(R (R Z4972 u12 12) u76 76),(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨Z2245,Z6000,Z2245,Z2245⟩,⟨Z2993,Z6918,Z2993,Z2993⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3183,Z7501,(R u65 Z129 65)⟩,⟨Z1145,Z4155,Z1145,Z1145⟩,⟨Z1829,Z5142,Z1829,Z1829⟩,⟨(R u109 Z2421 109),Z6358,(R u109 Z2421 109),(R u109 Z2421 109)⟩⟩,⟨⟨(R u103 Z345 103),Z3395,Z7652,(R u103 Z345 103)⟩,⟨Z1309,Z4667,Z1309,Z1309⟩,⟨Z1969,Z5539,Z1969,Z1969⟩,⟨(R u113 (R u83 Z2616 83) 113),Z6560,(R u113 (R u83 Z2616 83) 113),(R u113 (R u83 Z2616 83) 113)⟩⟩,⟨⟨(R Z511 u76 76),Z3660,Z7833,(R Z511 u76 76)⟩,⟨Z1446,Z4893,Z1446,Z1446⟩,⟨Z2164,Z5750,Z2164,Z2164⟩,⟨(R u64 (R u56 Z2851 56) 64),Z6801,(R u64 (R u56 Z2851 56) 64),(R u64 (R u56 Z2851 56) 64)⟩⟩,⟨⟨Z901,Z3885,Z901,Z901⟩,⟨(R u93 Z1590 93),(R (R Z4991 u12 12) u76 76),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨Z2276,Z6046,Z2276,Z2276⟩,⟨Z3025,Z6979,Z3025,Z3025⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3051,Z7087,(R u65 Z23 65)⟩,⟨(R u20 Z1002 20),Z4043,(R u20 Z1002 20),(R u20 Z1002 20)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5016 u12 12) u76 76),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u109 Z2318 109),Z6150,(R u109 Z2318 109),(R u109 Z2318 109)⟩⟩,⟨⟨(R u65 Z232 65),(R u64 (R u56 Z3269 56) 64),Z7525,(R u65 Z232 65)⟩,⟨Z1190,Z4399,Z1190,Z1190⟩,⟨Z1852,Z5240,Z1852,Z1852⟩,⟨(R u113 Z2506 113),Z6456,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨(R u80 Z384 80),Z3467,Z7694,(R u80 Z384 80)⟩,⟨Z1347,Z4727,Z1347,Z1347⟩,⟨(R u103 Z2027 103),Z5607,(R u103 Z2027 103),(R u103 Z2027 103)⟩,⟨(R u113 Z2720 113),Z6616,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z3730,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1491 93),(R (R Z4924 u12 12) u76 76),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨Z2198,Z5842,Z2198,Z2198⟩,⟨Z2942,Z6836,Z2942,Z2942⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u64 Z3070 64),Z7207,(R u1 Z44 1)⟩,⟨(R u93 Z1083 93),(R (R Z4080 u12 12) u76 76),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1760,(R (R Z5044 u12 12) u76 76),Z1760,Z1760⟩,⟨(R u45 Z2335 45),Z6210,(R u45 Z2335 45),(R u45 Z2335 45)⟩⟩,⟨⟨Z289,Z3317,Z7544,Z289⟩,⟨(R u20 Z1213 20),Z4547,(R u20 Z1213 20),(R u20 Z1213 20)⟩,⟨Z1868,Z5441,Z1868,Z1868⟩,⟨(R u49 Z2528 49),Z6488,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z402,Z3568,Z7734,Z402⟩,⟨(R Z1385 u19 19),(R (R Z4749 u12 12) u76 76),(R Z1385 u19 19),(R Z1385 u19 19)⟩,⟨(R u103 Z2060 103),Z5658,(R u103 Z2060 103),(R u103 Z2060 103)⟩,⟨(R Z2781 u120 120),Z6664,(R Z2781 u120 120),(R Z2781 u120 120)⟩⟩,⟨⟨(R Z748 u16 16),Z3774,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u29 Z1508 29),(R (R Z4957 u12 12) u76 76),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨Z2230,Z5968,Z2230,Z2230⟩,⟨Z2979,Z6863,Z2979,Z2979⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3102,Z7310,(R u1 Z92 1)⟩,⟨Z1131,(R (R Z4117 u12 12) u76 76),Z1131,Z1131⟩,⟨Z1815,Z5097,Z1815,Z1815⟩,⟨(R u45 Z2383 45),Z6268,(R u45 Z2383 45),(R u45 Z2383 45)⟩⟩,⟨⟨(R Z323 u39 39),Z3353,Z7637,(R Z323 u39 39)⟩,⟨(R (R Z1252 u84 84) u120 120),Z4604,(R (R Z1252 u84 84) u120 120),(R (R Z1252 u84 84) u120 120)⟩,⟨Z1947,Z5496,Z1947,Z1947⟩,⟨(R u49 Z2578 49),Z6528,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z478,Z3633,Z7779,Z478⟩,⟨(R u20 Z1415 20),Z4829,(R u20 Z1415 20),(R u20 Z1415 20)⟩,⟨Z2133,Z5720,Z2133,Z2133⟩,⟨(R u103 Z2833 103),Z6737,(R u103 Z2833 103),(R u103 Z2833 103)⟩⟩,⟨⟨(R u80 Z823 80),Z3852,(R u80 Z823 80),(R u80 Z823 80)⟩,⟨(R u29 Z1556 29),(R (R Z4977 u12 12) u76 76),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨Z2253,Z6008,Z2253,Z2253⟩,⟨Z2997,Z6950,Z2997,Z2997⟩⟩⟩,⟨⟨⟨(R u20 Z151 20),(R Z3206 u128 128),Z7505,(R u20 Z151 20)⟩,⟨Z1151,Z4183,Z1151,Z1151⟩,⟨Z1833,Z5150,Z1833,Z1833⟩,⟨Z2435,Z6370,Z2435,Z2435⟩⟩,⟨⟨Z354,Z3417,Z7660,Z354⟩,⟨Z1321,Z4675,Z1321,Z1321⟩,⟨Z1974,Z5553,Z1974,Z1974⟩,⟨(R u56 (R u20 Z2646 20) 56),Z6572,(R u56 (R u20 Z2646 20) 56),(R u56 (R u20 Z2646 20) 56)⟩⟩,⟨⟨(R Z533 u12 12),Z3675,(R Z533 u12 12),(R Z533 u12 12)⟩,⟨(R Z1462 u76 76),(R (R Z4904 u12 12) u76 76),(R Z1462 u76 76),(R Z1462 u76 76)⟩,⟨Z2174,Z5756,Z2174,Z2174⟩,⟨(R u64 (R u56 Z2855 56) 64),Z6819,(R u64 (R u56 Z2855 56) 64),(R u64 (R u56 Z2855 56) 64)⟩⟩,⟨⟨Z929,Z3979,Z929,Z929⟩,⟨(R u93 Z1594 93),(R (R Z4996 u12 12) u76 76),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R Z2290 u76 76),Z6062,(R Z2290 u76 76),(R Z2290 u76 76)⟩,⟨Z3030,Z6987,Z3030,Z3030⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3035,Z7012,(R u1 Z4 1)⟩,⟨(R Z934 u81 81),Z4007,(R Z934 u81 81),(R Z934 u81 81)⟩,⟨(R u80 Z1638 80),(R (R Z5002 u12 12) u76 76),(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨(R u45 Z2297 45),Z6080,(R u45 Z2297 45),(R u45 Z2297 45)⟩⟩,⟨⟨Z180,(R u64 Z3216 64),Z7512,Z180⟩,⟨(R Z1170 u19 19),Z4231,(R Z1170 u19 19),(R Z1170 u19 19)⟩,⟨Z1838,Z5175,Z1838,Z1838⟩,⟨(R u80 Z2474 80),Z6379,(R u80 Z2474 80),(R u80 Z2474 80)⟩⟩,⟨⟨Z363,Z3451,Z7667,Z363⟩,⟨Z1329,Z4687,Z1329,Z1329⟩,⟨(R u103 Z2008 103),Z5578,(R u103 Z2008 103),(R u103 Z2008 103)⟩,⟨(R (R Z2676 u84 84) u120 120),Z6582,(R (R Z2676 u84 84) u120 120),(R (R Z2676 u84 84) u120 120)⟩⟩,⟨⟨Z556,Z3708,Z556,Z556⟩,⟨(R u29 Z1473 29),(R (R Z4910 u12 12) u76 76),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨Z2180,Z5786,Z2180,Z2180⟩,⟨(R u64 (R u56 Z2860 56) 64),Z6824,(R u64 (R u56 Z2860 56) 64),(R u64 (R u56 Z2860 56) 64)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R u64 Z3057 64),Z7093,(R u65 Z30 65)⟩,⟨(R u20 Z1007 20),(R (R Z4055 u12 12) u76 76),(R u20 Z1007 20),(R u20 Z1007 20)⟩,⟨Z1729,(R (R Z5023 u12 12) u76 76),Z1729,Z1729⟩,⟨(R u109 Z2323 109),Z6178,(R u109 Z2323 109),(R u109 Z2323 109)⟩⟩,⟨⟨Z262,(R u64 Z3274 64),Z7531,Z262⟩,⟨Z1201,Z4447,Z1201,Z1201⟩,⟨Z1857,Z5302,Z1857,Z1857⟩,⟨(R u113 Z2512 113),Z6466,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z389,Z3527,Z7705,Z389⟩,⟨Z1355,(R (R Z4736 u12 12) u76 76),Z1355,Z1355⟩,⟨(R u56 Z2042 56),Z5618,(R u56 Z2042 56),(R u56 Z2042 56)⟩,⟨(R u56 Z2748 56),Z6632,(R u56 Z2748 56),(R u56 Z2748 56)⟩⟩,⟨⟨(R Z693 u16 16),Z3738,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u93 Z1496 93),(R (R Z4930 u12 12) u76 76),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨Z2211,Z5866,Z2211,Z2211⟩,⟨Z2959,Z6843,Z2959,Z2959⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3082,Z7227,(R u65 Z65 65)⟩,⟨Z1111,(R (R Z4095 u12 12) u76 76),Z1111,Z1111⟩,⟨Z1774,(R (R Z5050 u12 12) u76 76),Z1774,Z1774⟩,⟨(R u109 Z2356 109),Z6220,(R u109 Z2356 109),(R u109 Z2356 109)⟩⟩,⟨⟨Z294,Z3323,Z7550,Z294⟩,⟨(R u20 Z1218 20),Z4565,(R u20 Z1218 20),(R u20 Z1218 20)⟩,⟨(R u109 Z1905 109),Z5455,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u113 Z2550 113),Z6502,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R u65 Z440 65),Z3589,Z7743,(R u65 Z440 65)⟩,⟨(R u83 Z1394 83),Z4799,(R u83 Z1394 83),(R u83 Z1394 83)⟩,⟨Z2069,Z5691,Z2069,Z2069⟩,⟨(R Z2786 u120 120),Z6678,(R Z2786 u120 120),(R Z2786 u120 120)⟩⟩,⟨⟨(R u80 Z758 80),Z3827,(R u80 Z758 80),(R u80 Z758 80)⟩,⟨(R u93 Z1529 93),(R (R Z4964 u12 12) u76 76),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨Z2238,Z5986,Z2238,Z2238⟩,⟨Z2986,Z6876,Z2986,Z2986⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R u45 (R u29 Z3124 29) 45),Z7316,(R u65 Z116 65)⟩,⟨Z1136,Z4132,Z1136,Z1136⟩,⟨Z1822,Z5121,Z1822,Z1822⟩,⟨(R u45 Z2398 45),Z6278,(R u45 Z2398 45),(R u45 Z2398 45)⟩⟩,⟨⟨Z332,Z3375,Z7643,Z332⟩,⟨(R u93 Z1286 93),Z4620,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z1957,Z5508,Z1957,Z1957⟩,⟨(R u113 Z2603 113),Z6544,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z504,Z3642,Z7798,Z504⟩,⟨(R u20 Z1424 20),Z4857,(R u20 Z1424 20),(R u20 Z1424 20)⟩,⟨Z2151,Z5737,Z2151,Z2151⟩,⟨(R u56 Z2844 56),Z6794,(R u56 Z2844 56),(R u56 Z2844 56)⟩⟩,⟨⟨(R u80 (R Z828 u76 76) 80),Z3861,(R u80 (R Z828 u76 76) 80),(R u80 (R Z828 u76 76) 80)⟩,⟨(R u29 Z1567 29),(R (R Z4982 u12 12) u76 76),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R Z2267 u12 12),Z6018,(R Z2267 u12 12),(R Z2267 u12 12)⟩,⟨Z3009,Z6955,Z3009,Z3009⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3043,Z7022,(R u1 Z12 1)⟩,⟨(R (R u83 (R Z983 u81 81) 83) u84 84),Z4015,(R (R u83 (R Z983 u81 81) 83) u84 84),(R (R u83 (R Z983 u81 81) 83) u84 84)⟩,⟨(R u80 Z1649 80),(R (R Z5007 u12 12) u76 76),(R u80 Z1649 80),(R u80 Z1649 80)⟩,⟨(R u45 Z2306 45),Z6108,(R u45 Z2306 45),(R u45 Z2306 45)⟩⟩,⟨⟨(R (R Z191 u76 76) u84 84),(R Z3260 u128 128),Z7516,(R (R Z191 u76 76) u84 84)⟩,⟨(R u83 Z1175 83),Z4251,(R u83 Z1175 83),(R u83 Z1175 83)⟩,⟨Z1845,Z5185,Z1845,Z1845⟩,⟨(R u49 Z2490 49),Z6390,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨Z372,Z3456,Z7674,Z372⟩,⟨Z1333,Z4699,Z1333,Z1333⟩,⟨(R u103 Z2015 103),Z5596,(R u103 Z2015 103),(R u103 Z2015 103)⟩,⟨(R (R Z2680 u84 84) u120 120),Z6592,(R (R Z2680 u84 84) u120 120),(R (R Z2680 u84 84) u120 120)⟩⟩,⟨⟨(R Z561 u76 76),Z3716,(R Z561 u76 76),(R Z561 u76 76)⟩,⟨(R u93 Z1484 93),(R (R Z4915 u12 12) u76 76),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨Z2184,Z5800,Z2184,Z2184⟩,⟨Z2916,Z6829,Z2916,Z2916⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3061,Z7130,(R u1 Z36 1)⟩,⟨Z1042,(R (R Z4067 u12 12) u76 76),Z1042,Z1042⟩,⟨Z1737,(R (R Z5028 u12 12) u76 76),Z1737,Z1737⟩,⟨(R u109 Z2328 109),Z6190,(R u109 Z2328 109),(R u109 Z2328 109)⟩⟩,⟨⟨Z269,(R u64 (R u56 Z3278 56) 64),Z7535,Z269⟩,⟨(R u56 Z1205 56),Z4519,(R u56 Z1205 56),(R u56 Z1205 56)⟩,⟨Z1861,Z5420,Z1861,Z1861⟩,⟨(R u113 Z2518 113),Z6474,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R u80 Z393 80),Z3533,Z7713,(R u80 Z393 80)⟩,⟨Z1359,(R (R Z4740 u12 12) u76 76),Z1359,Z1359⟩,⟨(R u56 Z2046 56),Z5637,(R u56 Z2046 56),(R u56 Z2046 56)⟩,⟨Z2768,Z6640,Z2768,Z2768⟩⟩,⟨⟨(R u80 Z708 80),Z3759,(R u80 Z708 80),(R u80 Z708 80)⟩,⟨Z1500,(R (R Z4935 u12 12) u76 76),Z1500,Z1500⟩,⟨Z2219,Z5954,Z2219,Z2219⟩,⟨Z2969,Z6850,Z2969,Z2969⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3092,Z7235,(R u65 Z69 65)⟩,⟨Z1118,(R (R Z4101 u12 12) u76 76),Z1118,Z1118⟩,⟨(R Z1791 u39 39),Z5060,(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R u109 Z2360 109),Z6246,(R u109 Z2360 109),(R u109 Z2360 109)⟩⟩,⟨⟨Z298,Z3327,Z7555,Z298⟩,⟨Z1229,Z4587,Z1229,Z1229⟩,⟨Z1930,Z5463,Z1930,Z1930⟩,⟨(R u113 Z2554 113),Z6510,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R u65 Z452 65),Z3595,Z7761,(R u65 Z452 65)⟩,⟨(R u83 Z1401 83),Z4804,(R u83 Z1401 83),(R u83 Z1401 83)⟩,⟨(R u45 Z2084 45),Z5707,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R Z2813 u39 39),Z6692,(R Z2813 u39 39),(R Z2813 u39 39)⟩⟩,⟨⟨(R u80 Z807 80),Z3837,(R u80 Z807 80),(R u80 Z807 80)⟩,⟨(R u93 Z1533 93),(R (R Z4968 u12 12) u76 76),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨Z2242,Z5994,Z2242,Z2242⟩,⟨Z2990,Z6906,Z2990,Z2990⟩⟩⟩,⟨⟨⟨(R u83 (R u65 Z126 65) 83),(R u109 (R u93 Z3151 93) 109),Z7378,(R u83 (R u65 Z126 65) 83)⟩,⟨Z1142,Z4149,Z1142,Z1142⟩,⟨Z1826,Z5133,Z1826,Z1826⟩,⟨(R u109 Z2412 109),Z6353,(R u109 Z2412 109),(R u109 Z2412 109)⟩⟩,⟨⟨(R u103 Z341 103),Z3386,Z7647,(R u103 Z341 103)⟩,⟨(R u93 Z1299 93),Z4655,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z1966,Z5527,Z1966,Z1966⟩,⟨(R u113 Z2613 113),Z6552,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R Z508 u76 76),Z3649,Z7808,(R Z508 u76 76)⟩,⟨(R Z1436 u12 12),Z4870,(R Z1436 u12 12),(R Z1436 u12 12)⟩,⟨Z2158,Z5744,Z2158,Z2158⟩,⟨(R u64 (R u56 Z2848 56) 64),Z6798,(R u64 (R u56 Z2848 56) 64),(R u64 (R u56 Z2848 56) 64)⟩⟩,⟨⟨Z883,Z3875,Z883,Z883⟩,⟨(R u93 Z1581 93),(R (R Z4988 u12 12) u76 76),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨Z2271,Z6030,Z2271,Z2271⟩,⟨Z3022,Z6974,Z3022,Z3022⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3048,Z7084,(R u65 Z19 65)⟩,⟨(R u83 (R Z988 u81 81) 83),Z4028,(R u83 (R Z988 u81 81) 83),(R u83 (R Z988 u81 81) 83)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5012 u12 12) u76 76),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u109 Z2315 109),Z6136,(R u109 Z2315 109),(R u109 Z2315 109)⟩⟩,⟨⟨(R u1 Z195 1),(R u64 (R u56 Z3266 56) 64),Z7522,(R u1 Z195 1)⟩,⟨(R u83 Z1181 83),Z4352,(R u83 Z1181 83),(R u83 Z1181 83)⟩,⟨Z1849,Z5217,Z1849,Z1849⟩,⟨(R u49 Z2498 49),Z6451,(R u49 Z2498 49),(R u49 Z2498 49)⟩⟩,⟨⟨Z380,Z3463,Z7689,Z380⟩,⟨Z1343,Z4708,Z1343,Z1343⟩,⟨(R u103 Z2024 103),Z5603,(R u103 Z2024 103),(R u103 Z2024 103)⟩,⟨(R u113 Z2713 113),Z6610,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z3725,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u93 Z1488 93),(R (R Z4920 u12 12) u76 76),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨Z2188,Z5815,Z2188,Z2188⟩,⟨(R u113 Z2933 113),Z6833,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3066,Z7204,(R u1 Z40 1)⟩,⟨(R u93 Z1076 93),(R (R Z4076 u12 12) u76 76),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1755,(R (R Z5040 u12 12) u76 76),Z1755,Z1755⟩,⟨(R u45 Z2332 45),Z6200,(R u45 Z2332 45),(R u45 Z2332 45)⟩⟩,⟨⟨Z282,(R u64 (R u56 Z3282 56) 64),Z7541,Z282⟩,⟨(R u56 Z1210 56),Z4535,(R u56 Z1210 56),(R u56 Z1210 56)⟩,⟨Z1865,Z5436,Z1865,Z1865⟩,⟨(R u49 Z2524 49),Z6482,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R u80 Z397 80),Z3540,Z7725,(R u80 Z397 80)⟩,⟨(R Z1382 u19 19),(R (R Z4745 u12 12) u76 76),(R Z1382 u19 19),(R Z1382 u19 19)⟩,⟨(R Z2052 u39 39),Z5645,(R Z2052 u39 39),(R Z2052 u39 39)⟩,⟨Z2778,Z6656,Z2778,Z2778⟩⟩,⟨⟨Z722,Z3767,Z722,Z722⟩,⟨(R u29 Z1505 29),(R (R Z4954 u12 12) u76 76),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨Z2224,Z5962,Z2224,Z2224⟩,⟨Z2975,Z6857,Z2975,Z2975⟩⟩⟩,⟨⟨⟨Z88,(R Z3099 u128 128),Z7266,Z88⟩,⟨Z1124,(R (R Z4112 u12 12) u76 76),Z1124,Z1124⟩,⟨Z1799,Z5089,Z1799,Z1799⟩,⟨(R u109 Z2364 109),Z6254,(R u109 Z2364 109),(R u109 Z2364 109)⟩⟩,⟨⟨Z305,Z3339,Z7634,Z305⟩,⟨(R (R Z1249 u84 84) u120 120),Z4599,(R (R Z1249 u84 84) u120 120),(R (R Z1249 u84 84) u120 120)⟩,⟨Z1943,Z5476,Z1943,Z1943⟩,⟨(R u113 Z2558 113),Z6518,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z466,Z3619,Z7771,Z466⟩,⟨Z1409,Z4820,Z1409,Z1409⟩,⟨(R u109 Z2121 109),Z5716,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u103 Z2830 103),Z6720,(R u103 Z2830 103),(R u103 Z2830 103)⟩⟩,⟨⟨(R u80 Z817 80),Z3848,(R u80 Z817 80),(R u80 Z817 80)⟩,⟨Z1553,(R (R Z4973 u12 12) u76 76),Z1553,Z1553⟩,⟨Z2247,Z6002,Z2247,Z2247⟩,⟨Z2994,Z6947,Z2994,Z2994⟩⟩⟩,⟨⟨⟨(R u83 (R u65 Z130 65) 83),Z3201,Z7502,(R u83 (R u65 Z130 65) 83)⟩,⟨Z1146,Z4172,Z1146,Z1146⟩,⟨Z1830,Z5143,Z1830,Z1830⟩,⟨(R u109 (R u103 Z2422 103) 109),Z6362,(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩⟩,⟨⟨(R u103 Z346 103),Z3397,Z7654,(R u103 Z346 103)⟩,⟨Z1310,Z4668,Z1310,Z1310⟩,⟨Z1971,Z5540,Z1971,Z1971⟩,⟨(R u113 (R u83 Z2617 83) 113),Z6562,(R u113 (R u83 Z2617 83) 113),(R u113 (R u83 Z2617 83) 113)⟩⟩,⟨⟨Z512,Z3671,Z7835,Z512⟩,⟨Z1452,Z4896,Z1452,Z1452⟩,⟨Z2165,Z5751,Z2165,Z2165⟩,⟨(R u56 Z2852 56),Z6802,(R u56 Z2852 56),(R u56 Z2852 56)⟩⟩,⟨⟨Z908,(R (R Z3973 u12 12) u76 76),Z908,Z908⟩,⟨(R u93 Z1591 93),(R (R Z4992 u12 12) u76 76),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨Z2279,Z6054,Z2279,Z2279⟩,⟨Z3026,Z6982,Z3026,Z3026⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3052,Z7088,(R u65 Z24 65)⟩,⟨(R u20 Z1003 20),Z4047,(R u20 Z1003 20),(R u20 Z1003 20)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5018 u12 12) u76 76),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u109 Z2319 109),Z6154,(R u109 Z2319 109),(R u109 Z2319 109)⟩⟩,⟨⟨(R u65 Z233 65),(R u64 Z3270 64),Z7526,(R u65 Z233 65)⟩,⟨(R u83 Z1191 83),Z4412,(R u83 Z1191 83),(R u83 Z1191 83)⟩,⟨Z1853,Z5241,Z1853,Z1853⟩,⟨(R u113 Z2507 113),Z6458,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z385,Z3489,Z7697,Z385⟩,⟨Z1348,Z4731,Z1348,Z1348⟩,⟨(R u103 Z2028 103),Z5610,(R u103 Z2028 103),(R u103 Z2028 103)⟩,⟨Z2731,Z6618,Z2731,Z2731⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z3732,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1492 93),(R (R Z4925 u12 12) u76 76),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨Z2199,Z5845,Z2199,Z2199⟩,⟨Z2946,Z6839,Z2946,Z2946⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u64 Z3071 64),Z7209,(R u1 Z45 1)⟩,⟨(R Z1091 u81 81),(R (R Z4083 u12 12) u76 76),(R Z1091 u81 81),(R Z1091 u81 81)⟩,⟨Z1761,(R (R Z5045 u12 12) u76 76),Z1761,Z1761⟩,⟨(R u45 Z2336 45),Z6212,(R u45 Z2336 45),(R u45 Z2336 45)⟩⟩,⟨⟨Z290,Z3318,Z7546,Z290⟩,⟨(R u56 (R u20 Z1214 20) 56),Z4548,(R u56 (R u20 Z1214 20) 56),(R u56 (R u20 Z1214 20) 56)⟩,⟨Z1869,Z5442,Z1869,Z1869⟩,⟨(R u49 Z2530 49),Z6494,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z406,Z3572,Z7735,Z406⟩,⟨(R Z1386 u19 19),(R (R Z4750 u12 12) u76 76),(R Z1386 u19 19),(R Z1386 u19 19)⟩,⟨(R u103 Z2061 103),Z5666,(R u103 Z2061 103),(R u103 Z2061 103)⟩,⟨(R Z2782 u120 120),Z6666,(R Z2782 u120 120),(R Z2782 u120 120)⟩⟩,⟨⟨Z750,Z3821,Z750,Z750⟩,⟨(R u29 Z1509 29),(R (R Z4959 u12 12) u76 76),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨Z2232,Z5974,Z2232,Z2232⟩,⟨Z2982,Z6864,Z2982,Z2982⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R Z3103 u128 128),Z7311,(R u1 Z99 1)⟩,⟨Z1132,(R (R Z4119 u12 12) u76 76),Z1132,Z1132⟩,⟨Z1818,Z5109,Z1818,Z1818⟩,⟨(R u45 Z2385 45),Z6270,(R u45 Z2385 45),(R u45 Z2385 45)⟩⟩,⟨⟨(R Z324 u39 39),Z3355,Z7638,(R Z324 u39 39)⟩,⟨(R (R Z1253 u84 84) u120 120),Z4611,(R (R Z1253 u84 84) u120 120),(R (R Z1253 u84 84) u120 120)⟩,⟨Z1948,Z5500,Z1948,Z1948⟩,⟨(R u49 Z2586 49),Z6534,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨Z479,Z3635,Z7788,Z479⟩,⟨Z1417,Z4831,Z1417,Z1417⟩,⟨Z2136,Z5722,Z2136,Z2136⟩,⟨(R Z2835 u120 120),Z6738,(R Z2835 u120 120),(R Z2835 u120 120)⟩⟩,⟨⟨(R u80 (R Z824 u76 76) 80),Z3854,(R u80 (R Z824 u76 76) 80),(R u80 (R Z824 u76 76) 80)⟩,⟨(R u29 Z1557 29),(R (R Z4978 u12 12) u76 76),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨Z2254,Z6010,Z2254,Z2254⟩,⟨Z2998,Z6951,Z2998,Z2998⟩⟩⟩,⟨⟨⟨(R u20 Z153 20),(R Z3207 u128 128),Z7506,(R u20 Z153 20)⟩,⟨Z1156,Z4187,Z1156,Z1156⟩,⟨Z1834,Z5158,Z1834,Z1834⟩,⟨(R u64 Z2452 64),Z6372,(R u64 Z2452 64),(R u64 Z2452 64)⟩⟩,⟨⟨Z356,Z3418,Z7661,Z356⟩,⟨Z1322,Z4676,Z1322,Z1322⟩,⟨Z1975,Z5567,Z1975,Z1975⟩,⟨(R u56 (R u20 Z2647 20) 56),Z6574,(R u56 (R u20 Z2647 20) 56),(R u56 (R u20 Z2647 20) 56)⟩⟩,⟨⟨(R Z536 u12 12),Z3677,(R Z536 u12 12),(R Z536 u12 12)⟩,⟨(R (R Z1463 u76 76) u84 84),(R (R Z4906 u12 12) u76 76),(R (R Z1463 u76 76) u84 84),(R (R Z1463 u76 76) u84 84)⟩,⟨Z2175,Z5768,Z2175,Z2175⟩,⟨(R u56 Z2856 56),Z6820,(R u56 Z2856 56),(R u56 Z2856 56)⟩⟩,⟨⟨(R (R Z930 u81 81) u84 84),Z3983,(R (R Z930 u81 81) u84 84),(R (R Z930 u81 81) u84 84)⟩,⟨(R u93 Z1595 93),(R (R Z4997 u12 12) u76 76),(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R Z2291 u76 76),Z6068,(R Z2291 u76 76),(R Z2291 u76 76)⟩,⟨Z3031,Z6993,Z3031,Z3031⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3037,Z7014,(R u1 Z5 1)⟩,⟨(R u83 Z979 83),Z4009,(R u83 Z979 83),(R u83 Z979 83)⟩,⟨(R u80 Z1640 80),(R (R Z5003 u12 12) u76 76),(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨(R u45 Z2299 45),Z6082,(R u45 Z2299 45),(R u45 Z2299 45)⟩⟩,⟨⟨(R (R Z188 u76 76) u84 84),Z3237,Z7513,(R (R Z188 u76 76) u84 84)⟩,⟨(R Z1171 u19 19),Z4243,(R Z1171 u19 19),(R Z1171 u19 19)⟩,⟨Z1839,Z5180,Z1839,Z1839⟩,⟨(R u80 Z2476 80),Z6380,(R u80 Z2476 80),(R u80 Z2476 80)⟩⟩,⟨⟨Z365,Z3452,Z7668,Z365⟩,⟨Z1330,Z4688,Z1330,Z1330⟩,⟨(R u103 Z2009 103),Z5579,(R u103 Z2009 103),(R u103 Z2009 103)⟩,⟨(R (R Z2677 u84 84) u120 120),Z6584,(R (R Z2677 u84 84) u120 120),(R (R Z2677 u84 84) u120 120)⟩⟩,⟨⟨Z557,Z3710,Z557,Z557⟩,⟨(R u29 Z1474 29),(R (R Z4911 u12 12) u76 76),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨Z2181,Z5787,Z2181,Z2181⟩,⟨(R u56 Z2863 56),Z6825,(R u56 Z2863 56),(R u56 Z2863 56)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u64 Z3058 64),Z7107,(R u65 Z32 65)⟩,⟨(R u20 Z1008 20),(R (R Z4056 u12 12) u76 76),(R u20 Z1008 20),(R u20 Z1008 20)⟩,⟨Z1734,(R (R Z5024 u12 12) u76 76),Z1734,Z1734⟩,⟨(R u109 Z2324 109),Z6179,(R u109 Z2324 109),(R u109 Z2324 109)⟩⟩,⟨⟨Z263,(R u64 (R u56 Z3275 56) 64),Z7532,Z263⟩,⟨(R u20 Z1202 20),Z4479,(R u20 Z1202 20),(R u20 Z1202 20)⟩,⟨Z1858,Z5304,Z1858,Z1858⟩,⟨(R u113 Z2513 113),Z6468,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R u80 Z390 80),Z3528,Z7706,(R u80 Z390 80)⟩,⟨Z1356,(R (R Z4737 u12 12) u76 76),Z1356,Z1356⟩,⟨Z2043,Z5620,Z2043,Z2043⟩,⟨(R u56 Z2749 56),Z6634,(R u56 Z2749 56),(R u56 Z2749 56)⟩⟩,⟨⟨(R Z694 u16 16),Z3741,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u93 Z1497 93),(R (R Z4931 u12 12) u76 76),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨Z2212,Z5867,Z2212,Z2212⟩,⟨Z2962,Z6845,Z2962,Z2962⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3086,Z7231,(R u65 Z66 65)⟩,⟨Z1114,(R (R Z4096 u12 12) u76 76),Z1114,Z1114⟩,⟨(R Z1787 u39 39),(R (R Z5054 u12 12) u76 76),(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u109 Z2357 109),Z6224,(R u109 Z2357 109),(R u109 Z2357 109)⟩⟩,⟨⟨Z295,Z3324,Z7552,Z295⟩,⟨(R u56 (R u20 Z1219 20) 56),Z4567,(R u56 (R u20 Z1219 20) 56),(R u56 (R u20 Z1219 20) 56)⟩,⟨(R u109 (R u103 Z1911 103) 109),Z5457,(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨(R u113 Z2551 113),Z6504,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R u65 Z441 65),Z3591,Z7748,(R u65 Z441 65)⟩,⟨(R u83 Z1395 83),Z4800,(R u83 Z1395 83),(R u83 Z1395 83)⟩,⟨Z2071,Z5696,Z2071,Z2071⟩,⟨Z2787,Z6680,Z2787,Z2787⟩⟩,⟨⟨Z776,Z3829,Z776,Z776⟩,⟨(R u93 Z1530 93),(R (R Z4965 u12 12) u76 76),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨Z2239,Z5988,Z2239,Z2239⟩,⟨Z2987,Z6878,Z2987,Z2987⟩⟩⟩,⟨⟨⟨(R u83 (R u65 Z117 65) 83),(R u109 (R u93 Z3141 93) 109),Z7335,(R u83 (R u65 Z117 65) 83)⟩,⟨Z1137,Z4135,Z1137,Z1137⟩,⟨Z1823,Z5122,Z1823,Z1823⟩,⟨(R u109 Z2409 109),Z6280,(R u109 Z2409 109),(R u109 Z2409 109)⟩⟩,⟨⟨(R u103 Z333 103),Z3382,Z7644,(R u103 Z333 103)⟩,⟨(R u93 Z1287 93),Z4649,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z1961,Z5515,Z1961,Z1961⟩,⟨(R u113 Z2604 113),Z6546,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z505,Z3644,Z7800,Z505⟩,⟨Z1426,Z4858,Z1426,Z1426⟩,⟨Z2152,Z5740,Z2152,Z2152⟩,⟨(R u64 (R u56 Z2845 56) 64),Z6795,(R u64 (R u56 Z2845 56) 64),(R u64 (R u56 Z2845 56) 64)⟩⟩,⟨⟨(R u80 (R Z829 u76 76) 80),Z3866,(R u80 (R Z829 u76 76) 80),(R u80 (R Z829 u76 76) 80)⟩,⟨(R u29 Z1568 29),(R (R Z4984 u12 12) u76 76),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R Z2268 u12 12),Z6020,(R Z2268 u12 12),(R Z2268 u12 12)⟩,⟨Z3018,Z6957,Z3018,Z3018⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3044,Z7029,(R u1 Z13 1)⟩,⟨(R (R u83 (R Z984 u81 81) 83) u84 84),Z4016,(R (R u83 (R Z984 u81 81) 83) u84 84),(R (R u83 (R Z984 u81 81) 83) u84 84)⟩,⟨(R Z1654 u128 128),(R (R Z5009 u12 12) u76 76),(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨(R u45 Z2312 45),Z6122,(R u45 Z2312 45),(R u45 Z2312 45)⟩⟩,⟨⟨(R (R Z192 u76 76) u84 84),(R Z3261 u128 128),Z7517,(R (R Z192 u76 76) u84 84)⟩,⟨Z1178,Z4327,Z1178,Z1178⟩,⟨Z1846,Z5186,Z1846,Z1846⟩,⟨(R u49 Z2492 49),Z6394,(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨(R Z377 u16 16),Z3458,Z7678,(R Z377 u16 16)⟩,⟨Z1335,Z4703,Z1335,Z1335⟩,⟨(R u103 Z2016 103),Z5598,(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨Z2681,Z6602,Z2681,Z2681⟩⟩,⟨⟨(R Z562 u76 76),Z3718,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u93 Z1485 93),(R (R Z4916 u12 12) u76 76),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨Z2185,Z5804,Z2185,Z2185⟩,⟨(R u113 Z2921 113),Z6830,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3062,Z7135,(R u1 Z37 1)⟩,⟨(R u29 Z1044 29),(R (R Z4069 u12 12) u76 76),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1749,(R (R Z5036 u12 12) u76 76),Z1749,Z1749⟩,⟨Z2329,Z6192,Z2329,Z2329⟩⟩,⟨⟨Z270,(R u64 (R u56 Z3279 56) 64),Z7536,Z270⟩,⟨(R u20 Z1207 20),Z4527,(R u20 Z1207 20),(R u20 Z1207 20)⟩,⟨Z1862,Z5425,Z1862,Z1862⟩,⟨(R u113 (R Z2521 u81 81) 113),Z6476,(R u113 (R Z2521 u81 81) 113),(R u113 (R Z2521 u81 81) 113)⟩⟩,⟨⟨(R u80 Z394 80),Z3534,Z7715,(R u80 Z394 80)⟩,⟨Z1360,(R (R Z4741 u12 12) u76 76),Z1360,Z1360⟩,⟨(R u56 Z2047 56),Z5640,(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨Z2769,Z6644,Z2769,Z2769⟩⟩,⟨⟨(R u80 Z710 80),Z3760,(R u80 Z710 80),(R u80 Z710 80)⟩,⟨(R u29 Z1501 29),(R (R Z4936 u12 12) u76 76),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨Z2220,Z5956,Z2220,Z2220⟩,⟨Z2970,Z6851,Z2970,Z2970⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3093,Z7240,(R u65 Z70 65)⟩,⟨Z1119,(R (R Z4103 u12 12) u76 76),Z1119,Z1119⟩,⟨(R u103 Z1796 103),Z5067,(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R u109 Z2361 109),Z6248,(R u109 Z2361 109),(R u109 Z2361 109)⟩⟩,⟨⟨Z299,Z3333,Z7558,Z299⟩,⟨Z1230,Z4588,Z1230,Z1230⟩,⟨Z1936,Z5464,Z1936,Z1936⟩,⟨(R u113 Z2555 113),Z6512,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z455,Z3613,Z7763,Z455⟩,⟨Z1402,Z4806,Z1402,Z1402⟩,⟨(R u109 Z2110 109),Z5708,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R u103 Z2827 103),Z6694,(R u103 Z2827 103),(R u103 Z2827 103)⟩⟩,⟨⟨(R u80 Z811 80),Z3842,(R u80 Z811 80),(R u80 Z811 80)⟩,⟨(R u93 Z1534 93),(R (R Z4969 u12 12) u76 76),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨Z2243,Z5996,Z2243,Z2243⟩,⟨Z2991,Z6910,Z2991,Z2991⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3158,Z7379,(R u65 Z127 65)⟩,⟨Z1143,Z4151,Z1143,Z1143⟩,⟨Z1827,Z5138,Z1827,Z1827⟩,⟨(R u109 (R u103 Z2419 103) 109),Z6354,(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩⟩,⟨⟨(R u103 Z342 103),Z3392,Z7648,(R u103 Z342 103)⟩,⟨(R Z1304 u81 81),Z4656,(R Z1304 u81 81),(R Z1304 u81 81)⟩,⟨Z1967,Z5536,Z1967,Z1967⟩,⟨(R u113 (R u83 Z2614 83) 113),Z6554,(R u113 (R u83 Z2614 83) 113),(R u113 (R u83 Z2614 83) 113)⟩⟩,⟨⟨(R Z509 u76 76),Z3651,Z7810,(R Z509 u76 76)⟩,⟨Z1440,Z4871,Z1440,Z1440⟩,⟨Z2159,Z5745,Z2159,Z2159⟩,⟨(R u64 (R u56 Z2849 56) 64),Z6799,(R u64 (R u56 Z2849 56) 64),(R u64 (R u56 Z2849 56) 64)⟩⟩,⟨⟨(R u20 Z894 20),Z3879,(R u20 Z894 20),(R u20 Z894 20)⟩,⟨(R u93 Z1582 93),(R (R Z4989 u12 12) u76 76),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨Z2273,Z6034,Z2273,Z2273⟩,⟨Z3023,Z6976,Z3023,Z3023⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3049,Z7085,(R u65 Z20 65)⟩,⟨(R u20 Z1000 20),Z4032,(R u20 Z1000 20),(R u20 Z1000 20)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5014 u12 12) u76 76),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u109 Z2316 109),Z6146,(R u109 Z2316 109),(R u109 Z2316 109)⟩⟩,⟨⟨(R u65 Z221 65),(R u64 Z3267 64),Z7523,(R u65 Z221 65)⟩,⟨Z1184,Z4379,Z1184,Z1184⟩,⟨Z1850,Z5219,Z1850,Z1850⟩,⟨(R u49 Z2499 49),Z6452,(R u49 Z2499 49),(R u49 Z2499 49)⟩⟩,⟨⟨(R u80 Z381 80),Z3464,Z7690,(R u80 Z381 80)⟩,⟨Z1344,Z4723,Z1344,Z1344⟩,⟨(R u103 Z2025 103),Z5605,(R u103 Z2025 103),(R u103 Z2025 103)⟩,⟨(R u113 Z2714 113),Z6612,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z3726,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u93 Z1489 93),(R (R Z4922 u12 12) u76 76),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨Z2189,Z5838,Z2189,Z2189⟩,⟨(R u113 Z2934 113),Z6834,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3068,Z7205,(R u1 Z41 1)⟩,⟨(R u93 Z1077 93),(R (R Z4077 u12 12) u76 76),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1756,(R (R Z5041 u12 12) u76 76),Z1756,Z1756⟩,⟨(R u45 Z2333 45),Z6202,(R u45 Z2333 45),(R u45 Z2333 45)⟩⟩,⟨⟨Z286,(R u64 Z3283 64),Z7542,Z286⟩,⟨(R u56 Z1211 56),Z4543,(R u56 Z1211 56),(R u56 Z1211 56)⟩,⟨Z1866,Z5437,Z1866,Z1866⟩,⟨(R u49 Z2525 49),Z6484,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z398,Z3542,Z7727,Z398⟩,⟨Z1383,(R (R Z4746 u12 12) u76 76),Z1383,Z1383⟩,⟨(R u103 Z2057 103),Z5646,(R u103 Z2057 103),(R u103 Z2057 103)⟩,⟨Z2779,Z6658,Z2779,Z2779⟩⟩,⟨⟨Z724,Z3769,Z724,Z724⟩,⟨(R u29 Z1506 29),(R (R Z4955 u12 12) u76 76),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨Z2225,Z5964,Z2225,Z2225⟩,⟨Z2976,Z6858,Z2976,Z2976⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z3100 u128 128),Z7272,(R u1 Z89 1)⟩,⟨Z1125,(R (R Z4115 u12 12) u76 76),Z1125,Z1125⟩,⟨(R u103 Z1808 103),Z5092,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u109 Z2365 109),Z6262,(R u109 Z2365 109),(R u109 Z2365 109)⟩⟩,⟨⟨Z308,Z3351,Z7635,Z308⟩,⟨(R (R Z1250 u84 84) u120 120),Z4600,(R (R Z1250 u84 84) u120 120),(R (R Z1250 u84 84) u120 120)⟩,⟨Z1945,Z5489,Z1945,Z1945⟩,⟨Z2575,Z6520,Z2575,Z2575⟩⟩,⟨⟨Z469,Z3620,Z7776,Z469⟩,⟨Z1413,Z4827,Z1413,Z1413⟩,⟨(R u109 Z2122 109),Z5718,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2831,Z6734,Z2831,Z2831⟩⟩,⟨⟨(R u80 Z818 80),Z3849,(R u80 Z818 80),(R u80 Z818 80)⟩,⟨(R u29 Z1554 29),(R (R Z4974 u12 12) u76 76),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨Z2248,Z6004,Z2248,Z2248⟩,⟨Z2995,Z6948,Z2995,Z2995⟩⟩⟩,⟨⟨⟨Z141,Z3202,Z7503,Z141⟩,⟨Z1147,Z4179,Z1147,Z1147⟩,⟨Z1831,Z5145,Z1831,Z1831⟩,⟨(R u109 (R u103 Z2423 103) 109),Z6366,(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩⟩,⟨⟨Z347,Z3399,Z7655,Z347⟩,⟨Z1311,Z4671,Z1311,Z1311⟩,⟨Z1972,Z5541,Z1972,Z1972⟩,⟨Z2628,Z6564,Z2628,Z2628⟩⟩,⟨⟨Z525,Z3672,Z7844,Z525⟩,⟨(R (R Z1460 u76 76) u84 84),Z4902,(R (R Z1460 u76 76) u84 84),(R (R Z1460 u76 76) u84 84)⟩,⟨Z2166,Z5752,Z2166,Z2166⟩,⟨(R u56 Z2853 56),Z6803,(R u56 Z2853 56),(R u56 Z2853 56)⟩⟩,⟨⟨Z926,(R (R Z3975 u12 12) u76 76),Z926,Z926⟩,⟨(R u93 Z1592 93),(R (R Z4993 u12 12) u76 76),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨Z2280,Z6056,Z2280,Z2280⟩,⟨Z3028,Z6984,Z3028,Z3028⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u64 Z3053 64),Z7089,(R u65 Z25 65)⟩,⟨(R u20 Z1004 20),Z4048,(R u20 Z1004 20),(R u20 Z1004 20)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5019 u12 12) u76 76),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u109 Z2320 109),Z6156,(R u109 Z2320 109),(R u109 Z2320 109)⟩⟩,⟨⟨Z244,(R u64 Z3271 64),Z7527,Z244⟩,⟨(R u83 Z1192 83),Z4432,(R u83 Z1192 83),(R u83 Z1192 83)⟩,⟨Z1854,Z5253,Z1854,Z1854⟩,⟨(R u113 Z2508 113),Z6460,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z386,Z3495,Z7698,Z386⟩,⟨Z1349,Z4732,Z1349,Z1349⟩,⟨(R u103 Z2029 103),Z5612,(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨Z2734,Z6620,Z2734,Z2734⟩⟩,⟨⟨Z671,Z3733,Z671,Z671⟩,⟨(R u93 Z1493 93),(R (R Z4926 u12 12) u76 76),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨Z2206,Z5860,Z2206,Z2206⟩,⟨Z2949,Z6840,Z2949,Z2949⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3072,Z7210,(R u65 Z62 65)⟩,⟨Z1095,(R (R Z4084 u12 12) u76 76),Z1095,Z1095⟩,⟨Z1762,(R (R Z5046 u12 12) u76 76),Z1762,Z1762⟩,⟨(R u45 Z2337 45),Z6214,(R u45 Z2337 45),(R u45 Z2337 45)⟩⟩,⟨⟨Z291,Z3319,Z7547,Z291⟩,⟨Z1215,Z4551,Z1215,Z1215⟩,⟨Z1870,Z5449,Z1870,Z1870⟩,⟨(R u49 Z2531 49),Z6496,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R u1 Z408 1),Z3575,Z7736,(R u1 Z408 1)⟩,⟨(R u83 Z1388 83),Z4753,(R u83 Z1388 83),(R u83 Z1388 83)⟩,⟨(R u103 Z2063 103),Z5670,(R u103 Z2063 103),(R u103 Z2063 103)⟩,⟨(R Z2783 u120 120),Z6668,(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨(R u80 Z755 80),Z3822,(R u80 Z755 80),(R u80 Z755 80)⟩,⟨(R u29 Z1510 29),(R (R Z4960 u12 12) u76 76),(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨Z2235,Z5976,Z2235,Z2235⟩,⟨Z2983,Z6865,Z2983,Z2983⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z3104 u128 128),Z7312,(R u1 Z101 1)⟩,⟨Z1133,(R (R Z4120 u12 12) u76 76),Z1133,Z1133⟩,⟨Z1819,Z5110,Z1819,Z1819⟩,⟨(R u45 Z2386 45),Z6272,(R u45 Z2386 45),(R u45 Z2386 45)⟩⟩,⟨⟨(R Z325 u39 39),Z3359,Z7639,(R Z325 u39 39)⟩,⟨Z1254,Z4612,Z1254,Z1254⟩,⟨Z1950,Z5501,Z1950,Z1950⟩,⟨(R u49 Z2587 49),Z6536,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R Z483 u12 12),Z3637,Z7789,(R Z483 u12 12)⟩,⟨(R u20 Z1418 20),Z4835,(R u20 Z1418 20),(R u20 Z1418 20)⟩,⟨Z2144,Z5724,Z2144,Z2144⟩,⟨(R u56 Z2841 56),Z6742,(R u56 Z2841 56),(R u56 Z2841 56)⟩⟩,⟨⟨(R u80 (R Z825 u76 76) 80),Z3855,(R u80 (R Z825 u76 76) 80),(R u80 (R Z825 u76 76) 80)⟩,⟨(R u29 Z1564 29),(R (R Z4979 u12 12) u76 76),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨Z2256,Z6012,Z2256,Z2256⟩,⟨Z2999,Z6952,Z2999,Z2999⟩⟩⟩,⟨⟨⟨(R u20 Z160 20),(R Z3208 u128 128),Z7507,(R u20 Z160 20)⟩,⟨Z1158,Z4211,Z1158,Z1158⟩,⟨Z1835,Z5159,Z1835,Z1835⟩,⟨(R Z2457 u16 16),Z6374,(R Z2457 u16 16),(R Z2457 u16 16)⟩⟩,⟨⟨Z357,Z3422,Z7662,Z357⟩,⟨Z1323,Z4681,Z1323,Z1323⟩,⟨Z1976,Z5572,Z1976,Z1976⟩,⟨Z2662,Z6576,Z2662,Z2662⟩⟩,⟨⟨(R Z537 u12 12),Z3679,(R Z537 u12 12),(R Z537 u12 12)⟩,⟨(R (R Z1464 u76 76) u84 84),(R (R Z4907 u12 12) u76 76),(R (R Z1464 u76 76) u84 84),(R (R Z1464 u76 76) u84 84)⟩,⟨Z2176,Z5769,Z2176,Z2176⟩,⟨(R u64 (R u56 Z2857 56) 64),Z6821,(R u64 (R u56 Z2857 56) 64),(R u64 (R u56 Z2857 56) 64)⟩⟩,⟨⟨(R (R Z931 u81 81) u84 84),Z3991,(R (R Z931 u81 81) u84 84),(R (R Z931 u81 81) u84 84)⟩,⟨Z1606,(R (R Z4999 u12 12) u76 76),Z1606,Z1606⟩,⟨(R Z2292 u76 76),Z6070,(R Z2292 u76 76),(R Z2292 u76 76)⟩,⟨Z3032,Z6994,Z3032,Z3032⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3038,Z7017,(R u1 Z8 1)⟩,⟨(R u83 Z980 83),Z4011,(R u83 Z980 83),(R u83 Z980 83)⟩,⟨Z1643,(R (R Z5005 u12 12) u76 76),Z1643,Z1643⟩,⟨(R u45 Z2300 45),Z6086,(R u45 Z2300 45),(R u45 Z2300 45)⟩⟩,⟨⟨(R Z189 u76 76),(R Z3258 u128 128),Z7514,(R Z189 u76 76)⟩,⟨Z1172,Z4244,Z1172,Z1172⟩,⟨Z1841,Z5182,Z1841,Z1841⟩,⟨(R u80 Z2479 80),Z6382,(R u80 Z2479 80),(R u80 Z2479 80)⟩⟩,⟨⟨Z366,Z3454,Z7670,Z366⟩,⟨Z1331,Z4691,Z1331,Z1331⟩,⟨(R u103 Z2010 103),Z5580,(R u103 Z2010 103),(R u103 Z2010 103)⟩,⟨(R Z2678 u84 84),Z6586,(R Z2678 u84 84),(R Z2678 u84 84)⟩⟩,⟨⟨(R Z559 u76 76),Z3712,(R Z559 u76 76),(R Z559 u76 76)⟩,⟨(R u29 Z1477 29),(R (R Z4912 u12 12) u76 76),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨Z2182,Z5788,Z2182,Z2182⟩,⟨Z2893,Z6826,Z2893,Z2893⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u81 81),(R u64 Z3059 64),Z7112,(R (R u65 Z34 65) u81 81)⟩,⟨(R u20 Z1009 20),(R (R Z4063 u12 12) u76 76),(R u20 Z1009 20),(R u20 Z1009 20)⟩,⟨Z1735,(R (R Z5026 u12 12) u76 76),Z1735,Z1735⟩,⟨(R u109 Z2325 109),Z6186,(R u109 Z2325 109),(R u109 Z2325 109)⟩⟩,⟨⟨Z267,(R u64 Z3276 64),Z7533,Z267⟩,⟨Z1203,Z4507,Z1203,Z1203⟩,⟨Z1859,Z5305,Z1859,Z1859⟩,⟨(R u113 Z2515 113),Z6470,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z391,Z3530,Z7707,Z391⟩,⟨Z1357,(R (R Z4738 u12 12) u76 76),Z1357,Z1357⟩,⟨(R u56 Z2044 56),Z5633,(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨(R u56 Z2750 56),Z6636,(R u56 Z2750 56),(R u56 Z2750 56)⟩⟩,⟨⟨(R Z695 u16 16),Z3756,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u93 Z1498 93),(R (R Z4932 u12 12) u76 76),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨Z2217,Z5868,Z2217,Z2217⟩,⟨Z2965,Z6848,Z2965,Z2965⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3087,Z7232,(R u65 Z67 65)⟩,⟨Z1116,(R (R Z4099 u12 12) u76 76),Z1116,Z1116⟩,⟨(R Z1788 u39 39),(R (R Z5055 u12 12) u76 76),(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u109 Z2358 109),Z6228,(R u109 Z2358 109),(R u109 Z2358 109)⟩⟩,⟨⟨Z296,Z3325,Z7553,Z296⟩,⟨(R u56 (R u20 Z1220 20) 56),Z4583,(R u56 (R u20 Z1220 20) 56),(R u56 (R u20 Z1220 20) 56)⟩,⟨(R u109 (R u103 Z1912 103) 109),Z5458,(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨(R u113 Z2552 113),Z6506,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R u65 Z446 65),Z3593,Z7749,(R u65 Z446 65)⟩,⟨Z1396,Z4802,Z1396,Z1396⟩,⟨(R Z2082 u120 120),Z5700,(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨(R u56 Z2792 56),Z6682,(R u56 Z2792 56),(R u56 Z2792 56)⟩⟩,⟨⟨(R u80 Z805 80),Z3830,(R u80 Z805 80),(R u80 Z805 80)⟩,⟨(R u93 Z1531 93),(R (R Z4966 u12 12) u76 76),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨Z2240,Z5990,Z2240,Z2240⟩,⟨Z2988,Z6903,Z2988,Z2988⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R u109 (R u93 Z3147 93) 109),Z7357,(R u65 Z118 65)⟩,⟨Z1138,Z4139,Z1138,Z1138⟩,⟨Z1824,Z5126,Z1824,Z1824⟩,⟨(R u109 (R u103 Z2410 103) 109),Z6284,(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩⟩,⟨⟨(R u103 Z335 103),Z3384,Z7645,(R u103 Z335 103)⟩,⟨(R u93 Z1292 93),Z4651,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z1962,Z5516,Z1962,Z1962⟩,⟨(R u113 (R u83 Z2605 83) 113),Z6548,(R u113 (R u83 Z2605 83) 113),(R u113 (R u83 Z2605 83) 113)⟩⟩,⟨⟨(R Z506 u76 76),Z3645,Z7803,(R Z506 u76 76)⟩,⟨(R u20 Z1428 20),Z4859,(R u20 Z1428 20),(R u20 Z1428 20)⟩,⟨Z2156,Z5741,Z2156,Z2156⟩,⟨(R u56 Z2846 56),Z6796,(R u56 Z2846 56),(R u56 Z2846 56)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z3868,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u29 Z1569 29),(R (R Z4985 u12 12) u76 76),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨Z2269,Z6022,Z2269,Z2269⟩,⟨Z3020,Z6971,Z3020,Z3020⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3046,Z7039,(R u1 Z15 1)⟩,⟨(R (R u83 (R Z985 u81 81) 83) u84 84),Z4024,(R (R u83 (R Z985 u81 81) 83) u84 84),(R (R u83 (R Z985 u81 81) 83) u84 84)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5010 u12 12) u76 76),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u109 Z2313 109),Z6124,(R u109 Z2313 109),(R u109 Z2313 109)⟩⟩,⟨⟨(R (R Z193 u76 76) u84 84),Z3263,Z7518,(R (R Z193 u76 76) u84 84)⟩,⟨(R u83 Z1179 83),Z4336,(R u83 Z1179 83),(R u83 Z1179 83)⟩,⟨Z1847,Z5209,Z1847,Z1847⟩,⟨(R u49 Z2493 49),Z6449,(R u49 Z2493 49),(R u49 Z2493 49)⟩⟩,⟨⟨(R Z378 u16 16),Z3460,Z7680,(R Z378 u16 16)⟩,⟨Z1336,Z4704,Z1336,Z1336⟩,⟨(R u103 Z2021 103),Z5599,(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨(R u49 Z2682 49),Z6606,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R Z563 u76 76),Z3719,(R Z563 u76 76),(R Z563 u76 76)⟩,⟨(R u93 Z1486 93),(R (R Z4918 u12 12) u76 76),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨Z2186,Z5809,Z2186,Z2186⟩,⟨(R u113 Z2927 113),Z6831,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u64 Z3063 64),Z7165,(R u1 Z38 1)⟩,⟨(R u29 Z1051 29),(R (R Z4071 u12 12) u76 76),(R u29 Z1051 29),(R u29 Z1051 29)⟩,⟨Z1750,(R (R Z5037 u12 12) u76 76),Z1750,Z1750⟩,⟨(R u45 Z2330 45),Z6196,(R u45 Z2330 45),(R u45 Z2330 45)⟩⟩,⟨⟨Z277,(R u64 Z3280 64),Z7539,Z277⟩,⟨(R u56 (R u20 Z1208 20) 56),Z4528,(R u56 (R u20 Z1208 20) 56),(R u56 (R u20 Z1208 20) 56)⟩,⟨Z1863,Z5426,Z1863,Z1863⟩,⟨Z2522,Z6478,Z2522,Z2522⟩⟩,⟨⟨Z395,Z3536,Z7719,Z395⟩,⟨Z1370,(R (R Z4742 u12 12) u76 76),Z1370,Z1370⟩,⟨(R u56 Z2049 56),Z5641,(R u56 Z2049 56),(R u56 Z2049 56)⟩,⟨Z2770,Z6648,Z2770,Z2770⟩⟩,⟨⟨(R u80 Z711 80),Z3763,(R u80 Z711 80),(R u80 Z711 80)⟩,⟨(R u29 Z1502 29),(R (R Z4952 u12 12) u76 76),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨Z2221,Z5958,Z2221,Z2221⟩,⟨Z2972,Z6853,Z2972,Z2972⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3094,Z7244,(R u65 Z71 65)⟩,⟨Z1121,(R (R Z4104 u12 12) u76 76),Z1121,Z1121⟩,⟨(R u103 Z1797 103),Z5068,(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨(R u109 Z2362 109),Z6250,(R u109 Z2362 109),(R u109 Z2362 109)⟩⟩,⟨⟨Z300,Z3335,Z7559,Z300⟩,⟨Z1235,Z4593,Z1235,Z1235⟩,⟨Z1937,Z5466,Z1937,Z1937⟩,⟨(R u113 Z2556 113),Z6514,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z459,Z3614,Z7769,Z459⟩,⟨(R u83 Z1404 83),Z4815,(R u83 Z1404 83),(R u83 Z1404 83)⟩,⟨(R u109 Z2115 109),Z5710,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2828,Z6704,Z2828,Z2828⟩⟩,⟨⟨(R u80 Z812 80),Z3843,(R u80 Z812 80),(R u80 Z812 80)⟩,⟨(R u93 Z1535 93),(R (R Z4970 u12 12) u76 76),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨Z2244,Z5998,Z2244,Z2244⟩,⟨Z2992,Z6913,Z2992,Z2992⟩⟩⟩,⟨⟨⟨(R u83 (R u65 Z128 65) 83),(R u64 Z3169 64),Z7390,(R u83 (R u65 Z128 65) 83)⟩,⟨Z1144,Z4152,Z1144,Z1144⟩,⟨Z1828,Z5141,Z1828,Z1828⟩,⟨(R u109 Z2420 109),Z6356,(R u109 Z2420 109),(R u109 Z2420 109)⟩⟩,⟨⟨(R u103 Z344 103),Z3393,Z7649,(R u103 Z344 103)⟩,⟨Z1307,Z4664,Z1307,Z1307⟩,⟨Z1968,Z5537,Z1968,Z1968⟩,⟨(R u113 Z2615 113),Z6556,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z510,Z3656,Z7825,Z510⟩,⟨Z1443,Z4874,Z1443,Z1443⟩,⟨Z2161,Z5746,Z2161,Z2161⟩,⟨(R u56 Z2850 56),Z6800,(R u56 Z2850 56),(R u56 Z2850 56)⟩⟩,⟨⟨(R u20 Z895 20),Z3881,(R u20 Z895 20),(R u20 Z895 20)⟩,⟨(R u93 Z1583 93),(R (R Z4990 u12 12) u76 76),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨Z2274,Z6038,Z2274,Z2274⟩,⟨Z3024,Z6977,Z3024,Z3024⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3050,Z7086,(R u65 Z21 65)⟩,⟨(R u20 Z1001 20),Z4039,(R u20 Z1001 20),(R u20 Z1001 20)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5015 u12 12) u76 76),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u109 Z2317 109),Z6148,(R u109 Z2317 109),(R u109 Z2317 109)⟩⟩,⟨⟨(R u65 Z226 65),(R u64 Z3268 64),Z7524,(R u65 Z226 65)⟩,⟨(R u83 Z1187 83),Z4387,(R u83 Z1187 83),(R u83 Z1187 83)⟩,⟨Z1851,Z5229,Z1851,Z1851⟩,⟨(R u49 Z2505 49),Z6454,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z382,Z3465,Z7692,Z382⟩,⟨Z1345,Z4724,Z1345,Z1345⟩,⟨(R u103 Z2026 103),Z5606,(R u103 Z2026 103),(R u103 Z2026 103)⟩,⟨(R u113 Z2719 113),Z6614,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z3729,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1490 93),(R (R Z4923 u12 12) u76 76),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨Z2197,Z5840,Z2197,Z2197⟩,⟨(R u113 Z2939 113),Z6835,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R u64 Z3069 64),Z7206,(R u1 Z42 1)⟩,⟨(R u93 Z1082 93),(R (R Z4079 u12 12) u76 76),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1759,(R (R Z5042 u12 12) u76 76),Z1759,Z1759⟩,⟨(R u45 Z2334 45),Z6208,(R u45 Z2334 45),(R u45 Z2334 45)⟩⟩,⟨⟨Z288,(R u64 (R u56 Z3284 56) 64),Z7543,Z288⟩,⟨(R u20 Z1212 20),Z4544,(R u20 Z1212 20),(R u20 Z1212 20)⟩,⟨Z1867,Z5438,Z1867,Z1867⟩,⟨(R u49 Z2527 49),Z6486,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨(R u80 Z399 80),Z3566,Z7733,(R u80 Z399 80)⟩,⟨(R Z1384 u19 19),(R (R Z4748 u12 12) u76 76),(R Z1384 u19 19),(R Z1384 u19 19)⟩,⟨(R u103 Z2058 103),Z5652,(R u103 Z2058 103),(R u103 Z2058 103)⟩,⟨Z2780,Z6660,Z2780,Z2780⟩⟩,⟨⟨(R Z747 u16 16),Z3773,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u29 Z1507 29),(R (R Z4956 u12 12) u76 76),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨Z2229,Z5966,Z2229,Z2229⟩,⟨Z2978,Z6860,Z2978,Z2978⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z3101 u128 128),Z7285,(R u1 Z90 1)⟩,⟨Z1127,(R (R Z4116 u12 12) u76 76),Z1127,Z1127⟩,⟨(R u103 Z1809 103),Z5096,(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨Z2382,Z6266,Z2382,Z2382⟩⟩,⟨⟨(R Z322 u39 39),Z3352,Z7636,(R Z322 u39 39)⟩,⟨(R Z1251 u120 120),Z4603,(R Z1251 u120 120),(R Z1251 u120 120)⟩,⟨Z1946,Z5494,Z1946,Z1946⟩,⟨(R u49 Z2576 49),Z6524,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z476,Z3632,Z7777,Z476⟩,⟨Z1414,Z4828,Z1414,Z1414⟩,⟨(R u109 Z2128 109),Z5719,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R u103 Z2832 103),Z6736,(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨(R u80 Z819 80),Z3850,(R u80 Z819 80),(R u80 Z819 80)⟩,⟨(R u29 Z1555 29),(R (R Z4976 u12 12) u76 76),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨Z2250,Z6006,Z2250,Z2250⟩,⟨Z2996,Z6949,Z2996,Z2996⟩⟩⟩,⟨⟨⟨(R u20 Z147 20),(R Z3205 u128 128),Z7504,(R u20 Z147 20)⟩,⟨Z1148,Z4180,Z1148,Z1148⟩,⟨Z1832,Z5147,Z1832,Z1832⟩,⟨(R u109 Z2424 109),Z6368,(R u109 Z2424 109),(R u109 Z2424 109)⟩⟩,⟨⟨Z353,Z3413,Z7657,Z353⟩,⟨Z1315,Z4672,Z1315,Z1315⟩,⟨Z1973,Z5545,Z1973,Z1973⟩,⟨(R u56 Z2645 56),Z6570,(R u56 Z2645 56),(R u56 Z2645 56)⟩⟩,⟨⟨Z531,Z3674,Z7846,Z531⟩,⟨(R Z1461 u84 84),Z4903,(R Z1461 u84 84),(R Z1461 u84 84)⟩,⟨Z2171,Z5754,Z2171,Z2171⟩,⟨(R u64 (R u56 Z2854 56) 64),Z6818,(R u64 (R u56 Z2854 56) 64),(R u64 (R u56 Z2854 56) 64)⟩⟩,⟨⟨Z927,(R (R Z3976 u12 12) u76 76),Z927,Z927⟩,⟨(R u93 Z1593 93),(R (R Z4995 u12 12) u76 76),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨Z2285,Z6058,Z2285,Z2285⟩,⟨Z3029,Z6985,Z3029,Z3029⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3054,Z7091,(R u65 Z27 65)⟩,⟨(R u20 Z1005 20),(R (R Z4051 u12 12) u76 76),(R u20 Z1005 20),(R u20 Z1005 20)⟩,⟨Z1712,(R (R Z5020 u12 12) u76 76),Z1712,Z1712⟩,⟨(R u109 Z2321 109),Z6158,(R u109 Z2321 109),(R u109 Z2321 109)⟩⟩,⟨⟨Z247,(R u64 (R u56 Z3272 56) 64),Z7528,Z247⟩,⟨(R u83 Z1193 83),Z4435,(R u83 Z1193 83),(R u83 Z1193 83)⟩,⟨Z1855,Z5265,Z1855,Z1855⟩,⟨(R u113 Z2509 113),Z6462,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨(R u80 Z387 80),Z3512,Z7700,(R u80 Z387 80)⟩,⟨Z1353,(R (R Z4733 u12 12) u76 76),Z1353,Z1353⟩,⟨Z2030,Z5615,Z2030,Z2030⟩,⟨Z2742,Z6622,Z2742,Z2742⟩⟩,⟨⟨Z688,Z3735,Z688,Z688⟩,⟨(R u93 Z1494 93),(R (R Z4927 u12 12) u76 76),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨Z2209,Z5861,Z2209,Z2209⟩,⟨Z2952,Z6841,Z2952,Z2952⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3080,Z7211,(R u65 Z63 65)⟩,⟨Z1107,(R (R Z4087 u12 12) u76 76),Z1107,Z1107⟩,⟨Z1763,(R (R Z5048 u12 12) u76 76),Z1763,Z1763⟩,⟨(R u45 Z2338 45),Z6216,(R u45 Z2338 45),(R u45 Z2338 45)⟩⟩,⟨⟨Z292,Z3320,Z7548,Z292⟩,⟨(R u56 Z1216 56),Z4556,(R u56 Z1216 56),(R u56 Z1216 56)⟩,⟨Z1871,Z5452,Z1871,Z1871⟩,⟨(R u49 Z2532 49),Z6498,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R u1 Z420 1),Z3585,Z7741,(R u1 Z420 1)⟩,⟨Z1390,Z4755,Z1390,Z1390⟩,⟨(R u103 Z2065 103),Z5678,(R u103 Z2065 103),(R u103 Z2065 103)⟩,⟨(R Z2784 u120 120),Z6674,(R Z2784 u120 120),(R Z2784 u120 120)⟩⟩,⟨⟨(R u80 Z756 80),Z3823,(R u80 Z756 80),(R u80 Z756 80)⟩,⟨(R u93 Z1527 93),(R (R Z4961 u12 12) u76 76),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨Z2236,Z5982,Z2236,Z2236⟩,⟨Z2984,Z6866,Z2984,Z2984⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R u45 (R u29 Z3115 29) 45),Z7313,(R u1 Z103 1)⟩,⟨Z1134,Z4123,Z1134,Z1134⟩,⟨Z1820,Z5118,Z1820,Z1820⟩,⟨(R u45 Z2394 45),Z6274,(R u45 Z2394 45),(R u45 Z2394 45)⟩⟩,⟨⟨Z329,Z3372,Z7640,Z329⟩,⟨(R u29 Z1255 29),Z4615,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z1951,Z5502,Z1951,Z1951⟩,⟨(R u49 Z2589 49),Z6538,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z491,Z3639,Z7791,Z491⟩,⟨Z1420,Z4837,Z1420,Z1420⟩,⟨Z2145,Z5735,Z2145,Z2145⟩,⟨(R u64 (R u56 Z2842 56) 64),Z6756,(R u64 (R u56 Z2842 56) 64),(R u64 (R u56 Z2842 56) 64)⟩⟩,⟨⟨(R u80 (R Z826 u76 76) 80),Z3856,(R u80 (R Z826 u76 76) 80),(R u80 (R Z826 u76 76) 80)⟩,⟨(R u29 Z1565 29),(R (R Z4980 u12 12) u76 76),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨Z2263,Z6014,Z2263,Z2263⟩,⟨Z3005,Z6953,Z3005,Z3005⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),Z3209,Z7508,(R Z163 u12 12)⟩,⟨Z1164,Z4215,Z1164,Z1164⟩,⟨Z1836,Z5160,Z1836,Z1836⟩,⟨(R u80 Z2468 80),Z6377,(R u80 Z2468 80),(R u80 Z2468 80)⟩⟩,⟨⟨Z359,Z3427,Z7663,Z359⟩,⟨Z1327,Z4683,Z1327,Z1327⟩,⟨(R u103 Z2004 103),Z5574,(R u103 Z2004 103),(R u103 Z2004 103)⟩,⟨Z2668,Z6578,Z2668,Z2668⟩⟩,⟨⟨Z551,Z3691,Z551,Z551⟩,⟨(R (R Z1465 u76 76) u84 84),(R (R Z4908 u12 12) u76 76),(R (R Z1465 u76 76) u84 84),(R (R Z1465 u76 76) u84 84)⟩,⟨Z2177,Z5772,Z2177,Z2177⟩,⟨(R u64 (R u56 Z2858 56) 64),Z6822,(R u64 (R u56 Z2858 56) 64),(R u64 (R u56 Z2858 56) 64)⟩⟩,⟨⟨(R (R Z932 u81 81) u84 84),Z3992,(R (R Z932 u81 81) u84 84),(R (R Z932 u81 81) u84 84)⟩,⟨(R u64 Z1624 64),(R (R Z5000 u12 12) u76 76),(R u64 Z1624 64),(R u64 Z1624 64)⟩,⟨(R Z2293 u76 76),Z6075,(R Z2293 u76 76),(R Z2293 u76 76)⟩,⟨Z3033,Z6996,Z3033,Z3033⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32540 ok32540)
