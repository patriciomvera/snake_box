import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1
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
private def s27186 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3408159) (lf 57349) (lf 57349)) (node (lf 1026919682631073957) (lf 7527091320773662916632) (lf 1026919682631073957) (lf 1026919682631073957)) (node (lf 12953575607) (lf 1130512370469748792) (lf 12953575607) (lf 12953575607)) (node (lf 123709958095056) (lf 140750642741316) (lf 123709958095056) (lf 123709958095056))) (node (node (lf 756688309476966532) (lf 3424597) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 90673421238057828838834188) (lf 9371729702649489375262) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 114912455614661) (lf 747672307484590088) (lf 114912455614661) (lf 114912455614661)) (lf 13282128667113555558440)) (node (node (lf 117110136283283) (lf 100065759117336) (lf 117110136283283) (lf 117110136283283)) (node (lf 134702322573477) (lf 100067235512366) (lf 134702322573477) (lf 134702322573477)) (node (lf 12322920488879407022094) (lf 90169483231246) (lf 12322920488879407022094) (lf 12322920488879407022094)) (lf 2105581)) (node (node (lf 828746454143238280) (lf 100067638165556) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 106115288703145) (lf 1130538755527983112) (lf 106115288703145) (lf 106115288703145)) (node (lf 1810643) (lf 1098992666072973344) (lf 1810643) (lf 1810643)) (lf 9445872513900345131228))) (node (node (node (lf 2483134469) (lf 3506477) (lf 2483134469) (lf 2483134469)) (node (lf 1035923583082487942) (lf 138548666662936) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 12953559225) (lf 1153059506470518852) (lf 12953559225) (lf 12953559225)) (node (lf 7315726437) (lf 9445840965605423759440) (lf 7315726437) (lf 7315726437))) (node (node (lf 24740957888517) (lf 3539297) (lf 24740957888517) (lf 24740957888517)) (node (lf 11142328850567594852390) (lf 9371909846634584522782) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 1663051) (lf 7674728314962298044424) (lf 1663051) (lf 1663051)) (lf 68726792429613)) (node (node (lf 7822230220957885309060) (lf 109961632350236) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 31339772796967) (lf 105565330604086) (lf 31339772796967) (lf 31339772796967)) (node (lf 14295916691) (lf 91269397528596) (lf 14295916691) (lf 14295916691)) (lf 9224480056519836713138)) (node (node (lf 85837127663781805736280084) (lf 116561118134336) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 516123) (lf 1130494775464869902) (lf 516123) (lf 516123)) (node (lf 8389402717) (lf 8560181053094384680996) (lf 8389402717) (lf 8389402717)) (lf 9445881521099197104318))) (node (node (node (lf 1543577607) (lf 3211577) (lf 1543577607) (lf 1543577607)) (node (lf 11342766245) (lf 95667980976156) (lf 11342766245) (lf 11342766245)) (node (lf 117111478853765) (lf 1153059507275825232) (lf 117111478853765) (lf 117111478853765)) (lf 15906676901)) (node (node (lf 1171471) (lf 3162479) (lf 1171471) (lf 1171471)) (node (lf 12953444525) (lf 7527172394363048755240) (lf 12953444525) (lf 12953444525)) (node (lf 100344827939109294114947140) (lf 78074720927756) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 139104127590605)) (node (node (lf 118207768879239) (lf 1294366) (lf 118207768879239) (lf 118207768879239)) (node (lf 135802102669479) (lf 139650862661696) (lf 135802102669479) (lf 135802102669479)) (node (lf 134704470204565) (lf 7305658333195195957270) (lf 134704470204565) (lf 134704470204565)) (lf 9298262528114529304756)) (node (node (lf 86441664369572064459407374) (lf 1835104) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 9224227824150015983770) (lf 1153002877057458196) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 14832738461) (lf 9445669805729839185958) (lf 14832738461) (lf 14832738461)) (lf 17248821441))) (node (node (node (lf 13356032135) (lf 3227973) (lf 13356032135) (lf 13356032135)) (node (lf 8560118005452542083208) (lf 9298113862040845713436) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 126458200129735) (lf 1130537662727225452) (lf 126458200129735) (lf 126458200129735)) (lf 16040927463)) (node (node (lf 12013723795) (lf 3473789) (lf 12013723795) (lf 12013723795)) (node (lf 16308936883) (lf 7084369473998944649260) (lf 16308936883) (lf 16308936883)) (node (lf 8707800064226900869260) (lf 127552744914956) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 140203773485231)) (node (node (lf 18143619768341) (lf 98967589650476) (lf 18143619768341) (lf 18143619768341)) (node (lf 31339772813337) (lf 1130480481410842632) (lf 31339772813337) (lf 31339772813337)) (node (lf 135804116066455) (lf 936839987327189024) (lf 135804116066455) (lf 135804116066455)) (lf 1112522164304265398)) (node (node (lf 1351717) (lf 7895918115857467949080) (lf 1351717) (lf 1351717)) (node (lf 16980091061) (lf 16845668388) (lf 16980091061) (lf 16980091061)) (node (lf 15101321375) (lf 8781587028970692018232) (lf 15101321375) (lf 15101321375)) (lf 3326217)))) (node (node (node (node (lf 1138821) (lf 3178789) (lf 1138821) (lf 1138821)) (node (lf 1368103) (lf 105563317338136) (lf 1368103) (lf 1368103)) (node (lf 12819292319) (lf 1130533261190987832) (lf 12819292319) (lf 12819292319)) (node (lf 140752589652176) (lf 8707800060372300988486) (lf 140752589652176) (lf 140752589652176))) (node (node (lf 900812294652502150) (lf 3424599) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 130303739125901) (lf 9297978755151535980574) (lf 130303739125901) (lf 130303739125901)) (node (lf 114912455614601) (lf 1152996279987732488) (lf 114912455614601) (lf 114912455614601)) (lf 15638241481)) (node (node (lf 99516071190661) (lf 116558433779736) (lf 99516071190661) (lf 99516071190661)) (node (lf 101716973625493) (lf 9298077843139431333934) (lf 101716973625493) (lf 101716973625493)) (node (lf 6510223433) (lf 7305739393590442262542) (lf 6510223433) (lf 6510223433)) (lf 1908945)) (node (node (lf 101165338640520) (lf 1474612) (lf 101165338640520) (lf 101165338640520)) (node (lf 7084382990303170461848) (lf 1130494775330652172) (lf 7084382990303170461848) (lf 7084382990303170461848)) (node (lf 1827027) (lf 16375513120) (lf 1827027) (lf 1827027)) (lf 9335178535360133824700))) (node (node (node (lf 4630814725) (lf 3457327) (lf 4630814725) (lf 4630814725)) (node (lf 31338833174565) (lf 7084261378811794538524) (lf 31338833174565) (lf 31338833174565)) (node (lf 1613893) (lf 1130533262130511942) (lf 1613893) (lf 1613893)) (node (lf 7852630117) (lf 130857722298476) (lf 7852630117) (lf 7852630117))) (node (node (lf 95118293049483) (lf 3309923) (lf 95118293049483) (lf 95118293049483)) (node (lf 11745452199) (lf 6641602578033813061672) (lf 11745452199) (lf 11745452199)) (node (lf 15772246155) (lf 108860778528776) (lf 15772246155) (lf 15772246155)) (lf 16980484331)) (node (node (lf 30238650343447) (lf 1277980) (lf 30238650343447) (lf 30238650343447)) (node (lf 65424633258007) (lf 139650191573046) (lf 65424633258007) (lf 65424633258007)) (node (lf 1744981) (lf 9002839851673342902292) (lf 1744981) (lf 1744981)) (lf 13724904574675183108148)) (node (node (lf 121506572181645) (lf 139650862661696) (lf 121506572181645) (lf 121506572181645)) (node (lf 1564861) (lf 1130517865209397262) (lf 1564861) (lf 1564861)) (node (lf 6241820701) (lf 130852890460196) (lf 6241820701) (lf 6241820701)) (lf 70927023841345))) (node (node (node (lf 2617434119) (lf 3440955) (lf 2617434119) (lf 2617434119)) (node (lf 11342766217) (lf 9371765730346996776988) (lf 11342766217) (lf 11342766217)) (node (lf 1026937276964864197) (lf 16846258284) (lf 1026937276964864197) (lf 1026937276964864197)) (lf 9003074085041038983332)) (node (node (lf 9961448981879698046982) (lf 3277173) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 1581231) (lf 7822338313941447966760) (lf 1581231) (lf 1581231)) (node (lf 114912724082885) (lf 90169349013516) (lf 114912724082885) (lf 114912724082885)) (lf 1957999)) (node (node (lf 118209782145171) (lf 95668786282536) (lf 118209782145171) (lf 118209782145171)) (node (lf 105015642742935) (lf 116561923440716) (lf 105015642742935) (lf 105015642742935)) (node (lf 1098995421161226388) (lf 8560181045397803286550) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 69826975031351)) (node (node (lf 999903581552459918) (lf 139654889193596) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 8389140541) (lf 16845553686) (lf 8389140541) (lf 8389140541)) (node (lf 6510338135) (lf 9445777892120896274470) (lf 6510338135) (lf 6510338135)) (lf 3195139))) (node (node (node (lf 40134926082057) (lf 3375437) (lf 40134926082057) (lf 40134926082057)) (node (lf 11611234443) (lf 6715371534432717832222) (lf 11611234443) (lf 11611234443)) (node (lf 126458200121478) (lf 5534662808028219293704) (lf 126458200121478) (lf 126458200121478)) (lf 16577847527)) (node (node (lf 29139004465171) (lf 3383707) (lf 29139004465171) (lf 29139004465171)) (node (lf 1482805) (lf 105564659515436) (lf 1482805) (lf 1482805)) (node (lf 5436432455) (lf 8707908114877520871436) (lf 5436432455) (lf 5436432455)) (lf 17248936173)) (node (node (lf 31338296188951) (lf 116559775957036) (lf 31338296188951) (lf 31338296188951)) (node (lf 35737953542185) (lf 1130493675550572552) (lf 35737953542185) (lf 35737953542185)) (node (lf 1108003719927611542) (lf 936849882931986464) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 1024123)) (node (node (lf 10773132750418941878276) (lf 6420241640352802766872) (lf 10773132750418941878276) (lf 10773132750418941878276)) (node (lf 9298023808193998979228) (lf 1130511269750145062) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 1843297) (lf 140749837434936) (lf 1843297) (lf 1843297)) (lf 3244303)))) (node (node (node (node (lf 1204363) (lf 3227943) (lf 1204363) (lf 1204363)) (node (lf 10847144912192706764806) (lf 112160387203096) (lf 10847144912192706764806) (lf 10847144912192706764806)) (node (lf 17114325151) (lf 1130517868833275972) (lf 17114325151) (lf 17114325151)) (node (lf 1892581) (lf 135253218738246) (lf 1892581) (lf 1892581))) (node (node (lf 11476770955) (lf 3440987) (lf 11476770955) (lf 11476770955)) (node (lf 12684992653) (lf 9298023791147809767454) (lf 12684992653) (lf 12684992653)) (node (lf 128106595131529) (lf 90169080578056) (lf 128106595131529) (lf 128106595131529)) (lf 16040960235)) (node (node (lf 117108525670533) (lf 139648178307096) (lf 117108525670533) (lf 117108525670533)) (node (lf 134702322458773) (lf 100067638165556) (lf 134702322458773) (lf 134702322458773)) (node (lf 15101206733) (lf 108861181181966) (lf 15101206733) (lf 15101206733)) (lf 7852679251)) (node (node (lf 221203) (lf 109963377180726) (lf 221203) (lf 221203)) (node (lf 864792845495894168) (lf 9395462156) (lf 864792845495894168) (lf 864792845495894168)) (node (lf 1728715) (lf 6789149506826970382372) (lf 1728715) (lf 1728715)) (lf 115457138711704186634616894))) (node (node (node (lf 13221568645) (lf 3375413) (lf 13221568645) (lf 13221568645)) (node (lf 57728185999399) (lf 9371657643955939688476) (lf 57728185999399) (lf 57728185999399)) (node (lf 11953940565911115726917) (lf 1153059506604736582) (lf 11953940565911115726917) (lf 11953940565911115726917)) (node (lf 7852564517) (lf 135255903092846) (lf 7852564517) (lf 7852564517))) (node (node (lf 112710479093893) (lf 3228009) (lf 112710479093893) (lf 112710479093893)) (node (lf 16040452263) (lf 95668786282536) (lf 16040452263) (lf 16040452263)) (node (lf 44535388921869) (lf 8707800026287440527368) (lf 44535388921869) (lf 44535388921869)) (lf 139104127639725)) (node (node (lf 84023517546404981246148614) (lf 94568603549726) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 93696104730989123407855638) (lf 116561118134336) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 12544200348022960848916) (lf 9002947938064399990804) (lf 12544200348022960848916) (lf 12544200348022960848916)) (lf 139104664461525)) (node (node (lf 990895282651873420) (lf 116561923440716) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 2056381) (lf 1130538755930636302) (lf 2056381) (lf 2056381)) (node (lf 15101305045) (lf 7674674288259443916838) (lf 15101305045) (lf 15101305045)) (lf 141304359002337))) (node (node (node (lf 10134560903) (lf 3375425) (lf 10134560903) (lf 10134560903)) (node (lf 11342749833) (lf 9298023790048298139676) (lf 11342749833) (lf 11342749833)) (node (lf 1026937276964839556) (lf 17180917787) (lf 1026937276964839556) (lf 1026937276964839556)) (lf 7047274567)) (node (node (lf 95667109314694) (lf 3342711) (lf 95667109314694) (lf 95667109314694)) (node (lf 1581225) (lf 6641611587432091074604) (lf 1581225) (lf 1581225)) (node (lf 130306155323589) (lf 8707691942095406694412) (lf 130306155323589) (lf 130306155323589)) (lf 69826438291503)) (node (node (lf 118209782145159) (lf 109962437656616) (lf 118209782145159) (lf 118209782145159)) (node (lf 9076653869361651925158) (lf 138552693194836) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 65426781003799) (lf 129752439291926) (lf 65426781003799) (lf 65426781003799)) (lf 140204310421687)) (node (node (lf 53328528793629) (lf 7526974227183351070744) (lf 53328528793629) (lf 53328528793629)) (node (lf 4094009373) (lf 138001863180320) (lf 4094009373) (lf 4094009373)) (node (lf 778327) (lf 8707746009480191049784) (lf 778327) (lf 778327)) (lf 3326211))) (node (node (node (lf 79791760605869319544422404) (lf 3539277) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 1053937981860438154) (lf 9371702681051725103134) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 40136939708425) (lf 78074452492296) (lf 40136939708425) (lf 40136939708425)) (lf 16577781927)) (node (node (lf 29139004465157) (lf 3506559) (lf 29139004465157) (lf 29139004465157)) (node (lf 64325255864357) (lf 116559775957036) (lf 64325255864357) (lf 64325255864357)) (node (lf 7449747471) (lf 828740400520101902) (lf 7449747471) (lf 7449747471)) (lf 1958121)) (node (node (lf 31337759285257) (lf 100067235512366) (lf 31337759285257) (lf 31337759285257)) (node (lf 11511025036863824265240) (lf 1130512367248523272) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 761939) (lf 1153022668266995744) (lf 761939) (lf 761939)) (lf 2056435)) (node (node (lf 10773348927599370608644) (lf 7895981166252251250712) (lf 10773348927599370608644) (lf 10773348927599370608644)) (node (lf 4362592287) (lf 1044926383417786406) (lf 4362592287) (lf 4362592287)) (node (lf 12987084341976450695248) (lf 8560181070686570725444) (lf 12987084341976450695248) (lf 12987084341976450695248)) (lf 3424537)))) (node (node (node (node (lf 1409359877) (lf 3457321) (lf 1409359877) (lf 1409359877)) (node (lf 100617059360903) (lf 9298113859841822457880) (lf 100617059360903) (lf 100617059360903)) (node (lf 96718788228421268288241696) (lf 1130533261996294212) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 1990887) (lf 129756331606096) (lf 1990887) (lf 1990887))) (node (node (lf 7453250302387237781643) (lf 3375457) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 1433647) (lf 116558836432926) (lf 1433647) (lf 1433647)) (node (lf 8560226109437932765320) (lf 91268592222216) (lf 8560226109437932765320) (lf 8560226109437932765320)) (lf 16040943787)) (node (node (lf 7822122132367603810436) (lf 95667980976156) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 9002839869819446395028) (lf 112162266251316) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 5839167571) (lf 9076897040647423164430) (lf 5839167571) (lf 5839167571)) (lf 16443662547)) (node (node (lf 1269907) (lf 138550679928886) (lf 1269907) (lf 1269907)) (node (lf 499755) (lf 1130533258238197772) (lf 499755) (lf 499755)) (node (lf 9224371956932425629850) (lf 101166076067876) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 141304358953151))) (node (node (node (lf 11074183301) (lf 3359031) (lf 11074183301) (lf 11074183301)) (node (lf 57727112224777) (lf 7822194192156302082076) (lf 57727112224777) (lf 57727112224777)) (node (lf 117111747322053) (lf 1130533262801600592) (lf 117111747322053) (lf 117111747322053)) (lf 15638241477)) (node (node (lf 918820095354028164) (lf 3195245) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 131403384971407) (lf 100066832859176) (lf 131403384971407) (lf 131403384971407)) (node (lf 59928820162629) (lf 135249057988616) (lf 59928820162629) (lf 59928820162629)) (lf 15906676909)) (node (node (lf 87421443301511) (lf 105563719991326) (lf 87421443301511) (lf 87421443301511)) (node (lf 105015777091751) (lf 9298122889031309770816) (lf 105015777091751) (lf 105015777091751)) (node (lf 134704470319301) (lf 9076843000750429503508) (lf 134704470319301) (lf 134704470319301)) (lf 1135041812513980628)) (node (node (lf 86440483642843358226989070) (lf 1736788) (lf 86440483642843358226989070) (lf 86440483642843358226989070)) (node (lf 1466539) (lf 16845537300) (lf 1466539) (lf 1466539)) (node (lf 14832804045) (lf 8707745999584586399782) (lf 14832804045) (lf 14832804045)) (lf 141304358772929))) (node (node (node (lf 11208351879) (lf 3522881) (lf 11208351879) (lf 11208351879)) (node (lf 128104447385737) (lf 112160655638556) (lf 128104447385737) (lf 128104447385737)) (node (lf 127008023060679) (lf 1130534363923857512) (lf 127008023060679) (lf 127008023060679)) (lf 7449927719)) (node (node (lf 5570207763) (lf 3375485) (lf 5570207763) (lf 5570207763)) (node (lf 7717953587) (lf 7084360466799689891884) (lf 7717953587) (lf 7717953587)) (node (lf 121509793800333) (lf 114358605185036) (lf 121509793800333) (lf 121509793800333)) (lf 16040943791)) (node (node (lf 7896026202252887867526) (lf 1376296) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 9076653868811560468630) (lf 138553498501216) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 12618104422856248672278) (lf 11006148640) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 135805189939383)) (node (node (lf 35736342732825) (lf 6346391613663047041048) (lf 35736342732825) (lf 35736342732825)) (node (lf 12953559197) (lf 140754333728800) (lf 12953559197) (lf 12953559197)) (node (lf 778271) (lf 8781541992974418231352) (lf 778271) (lf 778271)) (lf 3514795))) (node (node (node (lf 110511187370119) (lf 3539279) (lf 110511187370119) (lf 110511187370119)) (node (lf 11068316684945203691532) (lf 9371720695450234617886) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 57729796874309) (lf 6124994647185017716744) (lf 57729796874309) (lf 57729796874309)) (lf 57731139051561)) (node (node (lf 99516071190675) (lf 92369177608216) (lf 99516071190675) (lf 99516071190675)) (node (lf 93091568025198314593337364) (lf 138550008840236) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 7449665551) (lf 1044913185855111182) (lf 7449665551) (lf 7449665551)) (lf 17248919785)) (node (node (lf 84122774184073) (lf 116559910174766) (lf 84122774184073) (lf 84122774184073)) (node (lf 101717107974297) (lf 1044920334828765192) (lf 101717107974297) (lf 101717107974297)) (node (lf 778323) (lf 1071965570347876384) (lf 778323) (lf 778323)) (lf 114852675792889672658419804)) (node (node (lf 99517413499013) (lf 95667712540696) (lf 99517413499013) (lf 99517413499013)) (node (lf 8523341879) (lf 1130537658029604902) (lf 8523341879) (lf 8523341879)) (node (lf 12987084341976450596896) (lf 8707800059272789360708) (lf 12987084341976450596896) (lf 12987084341976450596896)) (lf 3473693))))) (node (node (node (node (node (lf 155653) (lf 3440927) (lf 155653) (lf 155653)) (node (lf 1026915284316102788) (lf 100065759117336) (lf 1026915284316102788) (lf 1026915284316102788)) (node (lf 12953575583) (lf 1130517868027969592) (lf 12953575583) (lf 12953575583)) (node (lf 140752589668572) (lf 8707908145663846449220) (lf 140752589668572) (lf 140752589668572))) (node (node (lf 900803497552822404) (lf 3539285) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 11068532865973856010252) (lf 98966650126366) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 128106595147973) (lf 828737101985218568) (lf 128106595147973) (lf 128106595147973)) (lf 1621353597059530792)) (node (node (lf 86321931657349) (lf 105563317338136) (lf 86321931657349) (lf 86321931657349)) (node (lf 134702322573461) (lf 9371765740242601426990) (lf 134702322573461) (lf 134702322573461)) (node (lf 1712209) (lf 8560027918612425900046) (lf 1712209) (lf 1712209)) (lf 1941713)) (node (node (lf 84122707067016) (lf 105565196386356) (lf 84122707067016) (lf 84122707067016)) (node (lf 106115288703129) (lf 1153059502443986952) (lf 106115288703129) (lf 106115288703129)) (node (lf 1810635) (lf 15570108448) (lf 1810635) (lf 1810635)) (lf 9445872513900345131196))) (node (node (node (lf 4630618117) (lf 3522861) (lf 4630618117) (lf 4630618117)) (node (lf 1035927981128999046) (lf 139648178307096) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 17248559293) (lf 1130517868967493702) (lf 17248559293) (lf 17248559293)) (node (lf 7852597349) (lf 129757942218856) (lf 7852597349) (lf 7852597349))) (node (node (lf 42333143932933) (lf 3162467) (lf 42333143932933) (lf 42333143932933)) (node (lf 11142328842320922066958) (lf 123155906297886) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 630859) (lf 107761266884616) (lf 630859) (lf 630859)) (lf 68726792233005)) (node (node (lf 1237015) (lf 112160655638556) (lf 1237015) (lf 1237015)) (node (lf 31339772698647) (lf 112162400469046) (lf 31339772698647) (lf 31339772698647)) (node (lf 16309215443) (lf 8560036929110215540756) (lf 16309215443) (lf 16309215443)) (lf 2007157)) (node (node (lf 85837127663781805736280076) (lf 123158187999296) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1007679) (lf 1130504671069667342) (lf 1007679) (lf 1007679)) (node (lf 6510321693) (lf 114360215797796) (lf 6510321693) (lf 6510321693)) (lf 9408965512754617893054))) (node (node (node (lf 2617319431) (lf 3277113) (lf 2617319431) (lf 2617319431)) (node (lf 101716168335525) (lf 98966515908636) (lf 101716168335525) (lf 101716168335525)) (node (lf 125908377247941) (lf 15570526312) (lf 125908377247941) (lf 125908377247941)) (lf 16443547845)) (node (node (lf 25840603750411) (lf 3211631) (lf 25840603750411) (lf 25840603750411)) (node (lf 1433773) (lf 7822320299542938452008) (lf 1433773) (lf 1433773)) (node (lf 100344237589254090412032012) (lf 9445399575458545303564) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (lf 139104127590573)) (node (node (lf 118209782161559) (lf 138549069316126) (lf 118209782161559) (lf 118209782161559)) (node (lf 135802102669463) (lf 123158724870216) (lf 135802102669463) (lf 135802102669463)) (node (lf 1098999269653364932) (lf 101165136543766) (lf 1098999269653364932) (lf 1098999269653364932)) (lf 1135041811574325428)) (node (node (lf 855771350710796430) (lf 138553498501216) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 4362575925) (lf 1153002877058244628) (lf 4362575925) (lf 4362575925)) (node (lf 16980353181) (lf 127554489745446) (lf 16980353181) (lf 16980353181)) (lf 1157564759124213952))) (node (node (node (lf 1122313) (lf 3293509) (lf 1122313) (lf 1122313)) (node (lf 3154485291) (lf 123155772080156) (lf 3154485291) (lf 3154485291)) (node (lf 117661167575174) (lf 1130537662861443182) (lf 117661167575174) (lf 117661167575174)) (lf 16577798375)) (node (node (lf 14161207443) (lf 3506557) (lf 14161207443) (lf 14161207443)) (node (lf 12282388627) (lf 100067101294636) (lf 12282388627) (lf 12282388627)) (node (lf 8707854109071898132620) (lf 129751768203276) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 140203773452463)) (node (node (lf 13745439023113) (lf 100067101294636) (lf 13745439023113) (lf 13745439023113)) (node (lf 35737953558569) (lf 1130481580922486792) (lf 35737953558569) (lf 35737953558569)) (node (lf 1108007568553951430) (lf 11140382752) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 1144050110474928310)) (node (node (lf 29140078370853) (lf 86871619387416) (lf 29140078370853) (lf 29140078370853)) (node (lf 12684992669) (lf 1044925283906158628) (lf 12684992669) (lf 12684992669)) (node (lf 17114587351) (lf 9002947957855609290808) (lf 17114587351) (lf 17114587351)) (lf 3178765)))) (node (node (node (node (lf 1204357) (lf 3195173) (lf 1204357) (lf 1204357)) (node (lf 30239724216359) (lf 9298023787849274884120) (lf 30239724216359) (lf 30239724216359)) (node (lf 17114325175) (lf 1130537659237564472) (lf 17114325175) (lf 17114325175)) (node (lf 843877) (lf 127556637229126) (lf 843877) (lf 843877))) (node (node (lf 900812294652502148) (lf 3490135) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 12684992677) (lf 7527136360068471586846) (lf 12684992677) (lf 12684992677)) (node (lf 128106595147913) (lf 6125057697579801018376) (lf 128106595147913) (lf 128106595147913)) (lf 15638012073)) (node (node (lf 117108257235077) (lf 123155503644696) (lf 117108257235077) (lf 117108257235077)) (node (lf 134702591025317) (lf 116559910174766) (lf 134702591025317) (lf 134702591025317)) (node (lf 53331750395977) (lf 7674674275065304383502) (lf 53331750395977) (lf 53331750395977)) (lf 2105553)) (node (node (lf 101165338624136) (lf 138550545711156) (lf 101165338624136) (lf 101165338624136)) (node (lf 864792845495992488) (lf 1130511268005314572) (lf 864792845495992488) (lf 864792845495992488)) (node (lf 1827019) (lf 16509747232) (lf 1827019) (lf 1827019)) (lf 2089087))) (node (node (node (lf 9463472261) (lf 3506479) (lf 9463472261) (lf 9463472261)) (node (lf 22542605918217) (lf 7822131141761518780444) (lf 22542605918217) (lf 22542605918217)) (node (lf 46734412161093) (lf 1130534361642156102) (lf 46734412161093) (lf 46734412161093)) (node (lf 7315693637) (lf 134156257230956) (lf 7315693637) (lf 7315693637))) (node (node (lf 112710479093899) (lf 3342691) (lf 112710479093899) (lf 112710479093899)) (node (lf 11745452175) (lf 7379472340983537303592) (lf 11745452175) (lf 11745452175)) (node (lf 128656552321162) (lf 8560181037701221892104) (lf 128656552321162) (lf 128656552321162)) (lf 15906726093)) (node (node (lf 47830836387863) (lf 138548935098396) (lf 47830836387863) (lf 47830836387863)) (node (lf 65424633159703) (lf 109964048269376) (lf 65424633159703) (lf 65424633159703)) (node (lf 64327135158293) (lf 108861583835156) (lf 64327135158293) (lf 64327135158293)) (lf 139104664576213)) (node (node (lf 846763051944411276) (lf 112163608428616) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 1548467) (lf 16845488142) (lf 1548467) (lf 1548467)) (node (lf 8389369933) (lf 135250937036836) (lf 8389369933) (lf 8389369933)) (lf 70927023611969))) (node (node (node (lf 4764917767) (lf 3473723) (lf 4764917767) (lf 4764917767)) (node (lf 101716168335497) (lf 7822284264148849655836) (lf 101716168335497) (lf 101716168335497)) (node (lf 954875284611965060) (lf 16846274670) (lf 954875284611965060) (lf 954875284611965060)) (lf 1892455)) (node (node (lf 96217938911371) (lf 3211639) (lf 96217938911371) (lf 96217938911371)) (node (lf 12953428137) (lf 112161460944936) (lf 12953428137) (lf 12953428137)) (node (lf 130305886871749) (lf 7231952416195958210572) (lf 130305886871749) (lf 130305886871749)) (lf 8523735147)) (node (node (lf 100615985488007) (lf 98967321215016) (lf 100615985488007) (lf 100615985488007)) (node (lf 135802505322663) (lf 9298113888429124780108) (lf 135802505322663) (lf 135802505322663)) (node (lf 9003002017000365523092) (lf 114359276273686) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 13798732086116386390070)) (node (node (lf 8191210140077751713934) (lf 5829873772398985314328) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 4094074925) (lf 1130531059885998102) (lf 4094074925) (lf 4094074925)) (node (lf 794719) (lf 9076870032243798425638) (lf 794719) (lf 794719)) (lf 3219847))) (node (node (node (lf 9740061028098481635332) (lf 3391821) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 15772000427) (lf 7084306415907579953182) (lf 15772000427) (lf 15772000427)) (node (lf 1646665) (lf 6051171642093026263048) (lf 1646665) (lf 1646665)) (lf 16040911047)) (node (node (lf 29139004497941) (lf 3408255) (lf 29139004497941) (lf 29139004497941)) (node (lf 29140480991253) (lf 9298023798844391161900) (lf 29140480991253) (lf 29140480991253)) (node (lf 7449747531) (lf 9445408583757311688718) (lf 7449747531) (lf 7449747531)) (lf 1958125)) (node (node (lf 31337759301641) (lf 1409068) (lf 31337759301641) (lf 31337759301641)) (node (lf 35737953542169) (lf 747682759421771784) (lf 35737953542169) (lf 35737953542169)) (node (lf 1108007568553853078) (lf 12348489760) (lf 1108007568553853078) (lf 1108007568553853078)) (lf 1040507)) (node (node (lf 10773348927599370633253) (lf 6715389545532692463640) (lf 10773348927599370633253) (lf 10773348927599370633253)) (node (lf 1564735) (lf 1130512369261789222) (lf 1564735) (lf 1564735)) (node (lf 70925010329633) (lf 9445777902016500924472) (lf 70925010329633) (lf 70925010329633)) (lf 3277077)))) (node (node (node (node (lf 80273610948740) (lf 3260711) (lf 80273610948740) (lf 80273610948740)) (node (lf 10847144912193109417990) (lf 9298077831044803428376) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 1581121) (lf 13154607172) (lf 1581121) (lf 1581121)) (node (lf 1925349) (lf 140750776959046) (lf 1925349) (lf 1925349))) (node (node (lf 13624254603) (lf 3473755) (lf 13624254603) (lf 13624254603)) (node (lf 15906218125) (lf 109961766567966) (lf 15906218125) (lf 15906218125)) (node (lf 128107132035209) (lf 8560027915313891016712) (lf 128107132035209) (lf 128107132035209)) (lf 15906726091)) (node (node (lf 117110136348821) (lf 86871887822876) (lf 117110136348821) (lf 117110136348821)) (node (lf 6936804533563976614036) (lf 9371765743541136310324) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 15101206729) (lf 9445669792535699652622) (lf 15101206729) (lf 15101206729)) (lf 7986896979)) (node (node (lf 221195) (lf 112162400469046) (lf 221195) (lf 221195)) (node (lf 864792845361676440) (lf 10403020812) (lf 864792845361676440) (lf 864792845361676440)) (node (lf 2056403) (lf 91270471270436) (lf 2056403) (lf 2056403)) (lf 115457138711704186097745982))) (node (node (node (lf 10000375941) (lf 3391797) (lf 10000375941) (lf 10000375941)) (node (lf 57727112241161) (lf 6715371533333206204444) (lf 57727112241161) (lf 57727112241161)) (node (lf 11953940561512800755716) (lf 13959913552) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 6778560549) (lf 140753998184566) (lf 6778560549) (lf 6778560549))) (node (node (lf 112711552835717) (lf 3260777) (lf 112711552835717) (lf 112711552835717)) (node (lf 12819226767) (lf 6715425583125804515368) (lf 12819226767) (lf 12819226767)) (node (lf 59928551710789) (lf 127552476479496) (lf 59928551710789) (lf 59928551710789)) (lf 130307900154029)) (node (node (lf 87421443301523) (lf 95668115193886) (lf 87421443301523) (lf 87421443301523)) (node (lf 101717107957927) (lf 9298113881832055013440) (lf 101717107957927) (lf 101717107957927)) (node (lf 12544308438262509879316) (lf 129752305074196) (lf 12544308438262509879316) (lf 12544308438262509879316)) (lf 139104664461493)) (node (node (lf 8117414155484147122316) (lf 1671244) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1564851) (lf 1130494775867523092) (lf 1564851) (lf 1564851)) (node (lf 15101305037) (lf 101166210285606) (lf 15101305037) (lf 15101305037)) (lf 141304359002305))) (node (node (node (lf 11208302727) (lf 3408193) (lf 11208302727) (lf 11208302727)) (node (lf 15637749925) (lf 9371810766343270563868) (lf 15637749925) (lf 15637749925)) (node (lf 1630279) (lf 17180917883) (lf 1630279) (lf 1630279)) (lf 7047274535)) (node (node (lf 95668115988618) (lf 3449251) (lf 95668115988618) (lf 95668115988618)) (node (lf 105564794618024) (lf 6715398563727063498796) (lf 105564794618024) (lf 105564794618024)) (node (lf 114912724033677) (lf 107761535320076) (lf 114912724033677) (lf 114912724033677)) (lf 8523735087)) (node (node (lf 6715326495144419672198) (lf 112161460944936) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 9076653869361651925142) (lf 139652204838996) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 65426780905495) (lf 140747555733526) (lf 65426780905495) (lf 65426780905495)) (lf 140204310323415)) (node (node (lf 35736342749209) (lf 7895909108658213191704) (lf 35736342749209) (lf 35736342749209)) (node (lf 8389107757) (lf 138001997414432) (lf 8389107757) (lf 8389107757)) (node (lf 8523604055) (lf 7674737348549831868472) (lf 8523604055) (lf 8523604055)) (lf 3416479))) (node (node (node (lf 9740205152083657170950) (lf 3359055) (lf 9740205152083657170950) (lf 9740205152083657170950)) (node (lf 1417261) (lf 6420241643651337650206) (lf 1417261) (lf 1417261)) (node (lf 57729796874311) (lf 8559928836122088685576) (lf 57729796874311) (lf 57729796874311)) (lf 15503777959)) (node (node (lf 46732801187861) (lf 3539327) (lf 46732801187861) (lf 46732801187861)) (node (lf 64325255864341) (lf 9298113870836938735660) (lf 64325255864341) (lf 64325255864341)) (node (lf 7449698375) (lf 891790796242812942) (lf 7449698375) (lf 7449698375)) (lf 17248936145)) (node (node (lf 31338296188937) (lf 105564793733166) (lf 31338296188937) (lf 31338296188937)) (node (lf 11511056563710483300376) (lf 1130517864806744072) (lf 11511056563710483300376) (lf 11511056563710483300376)) (node (lf 761931) (lf 13153894432) (lf 761931) (lf 761931)) (lf 2056427)) (node (node (lf 99517413531813) (lf 94568200896536) (lf 99517413531813) (lf 99517413531813)) (node (lf 8523358271) (lf 1130531060959739942) (lf 8523358271) (lf 8523358271)) (node (lf 12986944728738600452128) (lf 9002902928456405270596) (lf 12986944728738600452128) (lf 12986944728738600452128)) (lf 3375389)))) (node (node (node (node (lf 2483101701) (lf 3391789) (lf 2483101701) (lf 2483101701)) (node (lf 127005875364007) (lf 117657945423896) (lf 127005875364007) (lf 127005875364007)) (node (lf 11806492703664705601568) (lf 1130534361507938372) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 1990891) (lf 135253889826896) (lf 1990891) (lf 1990891))) (node (node (lf 1155085) (lf 3408225) (lf 1155085) (lf 1155085)) (node (lf 61026049810447) (lf 9298113863140357341214) (lf 61026049810447) (lf 61026049810447)) (node (lf 1044945627757707400) (lf 8560036922513145774088) (lf 1044945627757707400) (lf 1044945627757707400)) (lf 9224444023324234301610)) (node (node (lf 7822230220957885309074) (lf 98966515908636) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 9002857884217955877012) (lf 116560312827956) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 12470512451469814947858) (lf 82473304375316) (lf 12470512451469814947858) (lf 12470512451469814947858)) (lf 16443662515)) (node (node (lf 1269899) (lf 139650191573046) (lf 1269899) (lf 1269899)) (node (lf 1007677) (lf 1130537656284774412) (lf 1007677) (lf 1007677)) (node (lf 1810525) (lf 8560118002699601379364) (lf 1810525) (lf 1810525)) (lf 9445881521099734106334))) (node (node (node (lf 13221666949) (lf 3424567) (lf 13221666949) (lf 13221666949)) (node (lf 57728185999369) (lf 94568469331996) (lf 57728185999369) (lf 57728185999369)) (node (lf 125907840344261) (lf 1130534362313244752) (lf 125907840344261) (lf 125907840344261)) (lf 15638241445)) (node (node (lf 918828891447050372) (lf 3244397) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 131403384938639) (lf 9371765736944066543656) (lf 131403384938639) (lf 131403384938639)) (node (lf 44535388872717) (lf 140746616209416) (lf 44535388872717) (lf 44535388872717)) (lf 16980484301)) (node (node (lf 100615985504407) (lf 112160789856286) (lf 100615985504407) (lf 100615985504407)) (node (lf 105015777091735) (lf 123158187999296) (lf 105015777091735) (lf 105015777091735)) (node (lf 117112149942421) (lf 828744798566613014) (lf 117112149942421) (lf 117112149942421)) (lf 1135041812513980596)) (node (node (lf 86441664234464075638292494) (lf 138552693194836) (lf 86441664234464075638292494) (lf 86441664234464075638292494)) (node (lf 2056371) (lf 1130531059751780372) (lf 2056371) (lf 2056371)) (node (lf 16980353237) (lf 108862791794726) (lf 16980353237) (lf 16980353237)) (lf 17249050849))) (node (node (node (lf 13355835527) (lf 3547567) (lf 13355835527) (lf 13355835527)) (node (lf 12416524425) (lf 9298077833243826683932) (lf 12416524425) (lf 12416524425)) (node (lf 118210990497927) (lf 1130537662458789992) (lf 118210990497927) (lf 118210990497927)) (lf 7986798663)) (node (node (lf 10134659219) (lf 3391869) (lf 10134659219) (lf 10134659219)) (node (lf 11289920813158069854226) (lf 98967589650476) (lf 11289920813158069854226) (lf 11289920813158069854226)) (node (lf 130305886822541) (lf 8560226075896518934540) (lf 130305886822541) (lf 130305886822541)) (lf 17114718439)) (node (node (lf 7896026205551489900678) (lf 138549740404776) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 1515577) (lf 139653010145376) (lf 1515577) (lf 1515577)) (node (lf 135804116164807) (lf 1044925280483049504) (lf 135804116164807) (lf 135804116164807)) (lf 1144050111280365782)) (node (node (lf 53328528777241) (lf 7084261376612771282968) (lf 53328528777241) (lf 53328528777241)) (node (lf 16980123837) (lf 747687708499165220) (lf 16980123837) (lf 16980123837)) (node (lf 8523603999) (lf 114361557975096) (lf 8523603999) (lf 8523603999)) (lf 3547567))) (node (node (node (lf 92919001325701) (lf 3293523) (lf 92919001325701) (lf 92919001325701)) (node (lf 11068532865973856059428) (lf 7527055295275178770462) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 44535120437257) (lf 7305586267904576503816) (lf 44535120437257) (lf 44535120437257)) (lf 1621353597059760200)) (node (node (lf 117108257235091) (lf 94568200896536) (lf 117108257235091) (lf 117108257235091)) (node (lf 101716973740197) (lf 139649520484396) (lf 101716973740197) (lf 101716973740197)) (node (lf 12322920488879407054918) (lf 1071934784021987342) (lf 12322920488879407054918) (lf 12322920488879407054918)) (lf 15906709713)) (node (node (lf 101715094462613) (lf 1425454) (lf 101715094462613) (lf 101715094462613)) (node (lf 106115288719529) (lf 1130531058946473992) (lf 106115288719529) (lf 106115288719529)) (node (lf 680011) (lf 13959299104) (lf 680011) (lf 680011)) (lf 114852675792889672658288700)) (node (node (lf 125906229502117) (lf 9297942723055982067736) (lf 125906229502117) (lf 125906229502117)) (node (lf 4228243487) (lf 1130538757541249062) (lf 4228243487) (lf 4228243487)) (node (lf 12987084341976316379168) (lf 127556503011396) (lf 12987084341976316379168) (lf 12987084341976316379168)) (lf 3490077))))) (node (node (node (node (node (lf 1161938600137375748) (lf 3473695) (lf 1161938600137375748) (lf 1161938600137375748)) (node (lf 1026919682362613892) (lf 9297978751853001097240) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 17114341567) (lf 16845832248) (lf 17114341567) (lf 17114341567)) (node (lf 1153045214564942032) (lf 114362497499206) (lf 1153045214564942032) (lf 1153045214564942032))) (node (node (lf 900812293645844612) (lf 3359063) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 11611234469) (lf 7084369466302363254814) (lf 11611234469) (lf 11611234469)) (node (lf 110514274869385) (lf 9127067656) (lf 110514274869385) (lf 110514274869385)) (lf 1621353596925313064)) (node (node (lf 99516339658901) (lf 109961363914776) (lf 99516339658901) (lf 99516339658901)) (node (lf 103916265447589) (lf 105564793733166) (lf 103916265447589) (lf 103916265447589)) (node (lf 5436448841) (lf 9445471634152094990350) (lf 5436448841) (lf 5436448841)) (lf 17248886993)) (node (node (lf 101165338640532) (lf 112162266251316) (lf 101165338640532) (lf 101165338640532)) (node (lf 101716973658265) (lf 1130481581190922252) (lf 101716973658265) (lf 101716973658265)) (node (lf 2056413) (lf 15838576672) (lf 2056413) (lf 2056413)) (lf 9445872513900345000124))) (node (node (node (lf 2483200005) (lf 3359023) (lf 2483200005) (lf 2483200005)) (node (lf 1035927981531652230) (lf 6198817663272125448220) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 17248559289) (lf 16845946950) (lf 17248559289) (lf 17248559289)) (node (lf 7047258181) (lf 135255500439656) (lf 7047258181) (lf 7047258181))) (node (node (lf 42334217805837) (lf 3195235) (lf 42334217805837) (lf 42334217805837)) (node (lf 11142328850567594852366) (lf 138549069316126) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 15772262603) (lf 8707745983091911983112) (lf 15772262603) (lf 15772262603)) (lf 13429788191944845590604)) (node (node (lf 17044108140563) (lf 116558702215196) (lf 17044108140563) (lf 17044108140563)) (node (lf 65424767508519) (lf 116560447045686) (lf 65424767508519) (lf 65424767508519)) (node (lf 14430134419) (lf 7674674278363839266836) (lf 14430134419) (lf 14430134419)) (lf 68727329415253)) (node (node (lf 85837127663780156267462668) (lf 1572928) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 417835) (lf 1130511268139532302) (lf 417835) (lf 417835)) (node (lf 6241820749) (lf 127554355527716) (lf 6241820749) (lf 6241820749)) (lf 2105473))) (node (node (node (lf 4764803079) (lf 3359035) (lf 4764803079) (lf 4764803079)) (node (lf 92919941079177) (lf 7084369465202851627036) (lf 92919941079177) (lf 92919941079177)) (node (lf 117111747289221) (lf 16846225512) (lf 117111747289221) (lf 117111747289221)) (lf 16443547813)) (node (node (lf 2080497675) (lf 3285391) (lf 2080497675) (lf 2080497675)) (node (lf 12953444521) (lf 109962437656616) (lf 12953444521) (lf 12953444521)) (node (lf 100344827939109294114947084) (lf 1098955282677235724) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 139104127393965)) (node (node (lf 100615985488019) (lf 139648580960286) (lf 100615985488019) (lf 100615985488019)) (node (lf 100617327796375) (lf 138551887888456) (lf 100617327796375) (lf 100617327796375)) (node (lf 990909030104334484) (lf 9076626829067826954262) (lf 990909030104334484) (lf 990909030104334484)) (lf 2023543)) (node (node (lf 999886538786652302) (lf 2064508) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 4362575917) (lf 1130494776001740822) (lf 4362575917) (lf 4362575917)) (node (lf 9298167940976408625308) (lf 129753513033766) (lf 9298167940976408625308) (lf 9298167940976408625308)) (lf 3162371))) (node (node (node (lf 40133852209159) (lf 3342661) (lf 40133852209159) (lf 40133852209159)) (node (lf 7181017131) (lf 138548935098396) (lf 7181017131) (lf 7181017131)) (node (lf 126457260597382) (lf 1153059509289091182) (lf 126457260597382) (lf 126457260597382)) (lf 15638257863)) (node (node (lf 7748434236364146507923) (lf 3539325) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 16308953267) (lf 9371765739143089799212) (lf 16308953267) (lf 16308953267)) (node (lf 8707854107422429315212) (lf 134149814779916) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 1144045712696983726)) (node (node (lf 31337759301653) (lf 105564659515436) (lf 31337759301653) (lf 31337759301653)) (node (lf 35737953558553) (lf 1130484879457419272) (lf 35737953558553) (lf 35737953558553)) (node (lf 999917328870719638) (lf 1044926379994693664) (lf 999917328870719638) (lf 999917328870719638)) (lf 9372058511608756486326)) (node (node (lf 55528357437477) (lf 9297870665461944008728) (lf 55528357437477) (lf 55528357437477)) (node (lf 16980091053) (lf 1130531060825522212) (lf 16980091053) (lf 16980091053)) (node (lf 14967038111) (lf 127555697705016) (lf 14967038111) (lf 14967038111)) (lf 3244301)))) (node (node (node (node (lf 1138823) (lf 3260709) (lf 1138823) (lf 1138823)) (node (lf 25841275035655) (lf 7822338305145354944536) (lf 25841275035655) (lf 25841275035655)) (node (lf 12819226783) (lf 1153059505665212472) (lf 12819226783) (lf 12819226783)) (node (lf 942181) (lf 129755660517446) (lf 942181) (lf 942181))) (node (node (lf 1006739467) (lf 3359067) (lf 1006739467) (lf 1006739467)) (node (lf 11611185293) (lf 7896071241543333707806) (lf 11611185293) (lf 11611185293)) (node (lf 128107132035269) (lf 6789140484234552836104) (lf 128107132035269) (lf 128107132035269)) (lf 1049465172316979368)) (node (node (lf 117110136316053) (lf 1245208) (lf 117110136316053) (lf 117110136316053)) (node (lf 134702591025301) (lf 138550143057966) (lf 134702591025301) (lf 134702591025301)) (node (lf 123709085556937) (lf 8781478919489890746382) (lf 123709085556937) (lf 123709085556937)) (lf 1153052362330144976)) (node (node (lf 237595) (lf 139650057355316) (lf 237595) (lf 237595)) (node (lf 864792845495992472) (lf 1130512367516958732) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 2056415) (lf 17180917792) (lf 2056415) (lf 2056415)) (lf 70927023792239))) (node (node (node (lf 10000343173) (lf 3522863) (lf 10000343173) (lf 10000343173)) (node (lf 57727112241189) (lf 86871887822876) (lf 57727112241189) (lf 57727112241189)) (node (lf 55531042086981) (lf 1130537660177088582) (lf 55531042086981) (lf 55531042086981)) (node (lf 7315693605) (lf 135255768875116) (lf 7315693605) (lf 7315693605))) (node (node (lf 112711552835723) (lf 3178857) (lf 112711552835723) (lf 112711552835723)) (node (lf 12819226791) (lf 94569274638376) (lf 12819226791) (lf 12819226791)) (node (lf 1679437) (lf 114358336749576) (lf 1679437) (lf 1679437)) (lf 15906726061)) (node (node (lf 47832447000599) (lf 139648446742556) (lf 47832447000599) (lf 47832447000599)) (node (lf 93694038668630720082395158) (lf 112163071557696) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 64327135043605) (lf 114359142055956) (lf 64327135043605) (lf 64327135043605)) (lf 139104664576181)) (node (node (lf 990878240020267148) (lf 1638472) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 1548459) (lf 1130531059349127182) (lf 1548459) (lf 1548459)) (node (lf 6241755165) (lf 140748495257636) (lf 6241755165) (lf 6241755165)) (lf 70926889394241))) (node (node (node (lf 4765048839) (lf 3506491) (lf 4765048839) (lf 4765048839)) (node (lf 128105521160359) (lf 7896071240443822080028) (lf 128105521160359) (lf 128105521160359)) (node (lf 1026932878649892996) (lf 16846323828) (lf 1026932878649892996) (lf 1026932878649892996)) (lf 7449944167)) (node (node (lf 96217938911367) (lf 3252619) (lf 96217938911367) (lf 96217938911367)) (node (lf 1417385) (lf 138549740404776) (lf 1417385) (lf 1417385)) (node (lf 112713566560397) (lf 7674674273965792755724) (lf 112713566560397) (lf 112713566560397)) (lf 69826438324271)) (node (node (lf 118208171532423) (lf 100066832859176) (lf 118208171532423) (lf 118208171532423)) (node (lf 135801968320663) (lf 138552156323916) (lf 135801968320663) (lf 135801968320663)) (node (lf 1098999269653250196) (lf 9445669796933746163734) (lf 1098999269653250196) (lf 1098999269653250196)) (lf 13798700558169410289718)) (node (node (lf 18144022470681) (lf 6420169582758764707864) (lf 18144022470681) (lf 18144022470681)) (node (lf 4094074909) (lf 1130538756467507222) (lf 4094074909) (lf 4094074909)) (node (lf 8523620447) (lf 7674728341350577111096) (lf 8523620447) (lf 8523620447)) (lf 3260675))) (node (node (node (lf 9740205143286557491204) (lf 3457357) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 11745452171) (lf 92369580261406) (lf 11745452171) (lf 11745452171)) (node (lf 44535120453701) (lf 6124958618387998687240) (lf 44535120453701) (lf 44535120453701)) (lf 16040911015)) (node (node (lf 46731190542357) (lf 3441023) (lf 46731190542357) (lf 46731190542357)) (node (lf 64324987412501) (lf 9371810775139363586092) (lf 64324987412501) (lf 64324987412501)) (node (lf 7449747527) (lf 738668406630514702) (lf 7449747527) (lf 7449747527)) (lf 17248936169)) (node (node (lf 18143619751945) (lf 138550008840236) (lf 18143619751945) (lf 18143619751945)) (node (lf 31339638497305) (lf 1130494775062216712) (lf 31339638497305) (lf 31339638497305)) (node (lf 9076798001593970114710) (lf 1044936275599491104) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 2072827)) (node (node (lf 10773348923201055662084) (lf 7084324427007554584600) (lf 10773348923201055662084) (lf 10773348923201055662084)) (node (lf 4362592311) (lf 1130517866820010022) (lf 4362592311) (lf 4362592311)) (node (lf 70925010313297) (lf 7674737355146901635140) (lf 70925010313297) (lf 70925010313297)) (lf 3277079)))) (node (node (node (node (lf 1089541) (lf 3309863) (lf 1089541) (lf 1089541)) (node (lf 100617059377319) (lf 9371864807339775852568) (lf 100617059377319) (lf 100617059377319)) (node (lf 11806208975238779568160) (lf 16845930564) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 1990885) (lf 9003056051943247773766) (lf 1990885) (lf 1990885))) (node (node (lf 11476787339) (lf 3539291) (lf 11476787339) (lf 11476787339)) (node (lf 130303739076749) (lf 112160789856286) (lf 130303739076749) (lf 130303739076749)) (node (lf 1044949476249747652) (lf 6789149491433807593480) (lf 1044949476249747652) (lf 1044949476249747652)) (lf 15906726059)) (node (node (lf 117110136283269) (lf 92369446043676) (lf 117110136283269) (lf 117110136283269)) (node (lf 9002857885867424759972) (lf 105565196386356) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 123159329734856) (lf 127552879132686) (lf 123159329734856) (lf 123159329734856)) (lf 7986896947)) (node (node (lf 1286299) (lf 116560447045686) (lf 1286299) (lf 1286299)) (node (lf 516157) (lf 16845471756) (lf 516157) (lf 516157)) (node (lf 2056395) (lf 8560036937906308562980) (lf 2056395) (lf 2056395)) (lf 115457101795695841518534718))) (node (node (node (lf 11074117765) (lf 3424565) (lf 11074117765) (lf 11074117765)) (node (lf 31338833158153) (lf 92369446043676) (lf 31338833158153) (lf 31338833158153)) (node (lf 11953940565910847266820) (lf 16846028880) (lf 11953940565910847266820) (lf 11953940565910847266820)) (lf 15906709733)) (node (node (lf 112711552966797) (lf 3309929) (lf 112711552966797) (lf 112711552966797)) (node (lf 16040583343) (lf 7379508369780556333096) (lf 16040583343) (lf 16040583343)) (node (lf 42336231399437) (lf 129751499767816) (lf 42336231399437) (lf 42336231399437)) (lf 16980484325)) (node (node (lf 100615582834835) (lf 98966650126366) (lf 100615582834835) (lf 100615582834835)) (node (lf 101717107957911) (lf 9371900858127027437632) (lf 101717107957911) (lf 101717107957911)) (node (lf 102762974726246480931749908) (lf 134150351650836) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (lf 139104664330421)) (node (node (lf 1302559) (lf 138552156323916) (lf 1302559) (lf 1302559)) (node (lf 1564843) (lf 1130512368053829652) (lf 1564843) (lf 1564843)) (node (lf 16980386013) (lf 8560118003799113007142) (lf 16980386013) (lf 16980386013)) (lf 17249067233))) (node (node (node (lf 13355786375) (lf 3473729) (lf 13355786375) (lf 13355786375)) (node (lf 101716168319113) (lf 109961632350236) (lf 101716168319113) (lf 101716168319113)) (node (lf 5839069255) (lf 17181925504) (lf 5839069255) (lf 5839069255)) (lf 7986864231)) (node (node (lf 95668115988614) (lf 3187075) (lf 95668115988614) (lf 95668115988614)) (node (lf 1466419) (lf 95669054717996) (lf 1466419) (lf 1466419)) (node (lf 130306155323533) (lf 108861046964236) (lf 130306155323533) (lf 130306155323533)) (lf 13503584176538450182190)) (node (node (lf 7895918115861830975622) (lf 116559507521576) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 9076626847213796245654) (lf 138552827412566) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 12618104422856248672326) (lf 747687700647411744) (lf 12618104422856248672326) (lf 12618104422856248672326)) (lf 140204310323383)) (node (node (lf 53328528793625) (lf 85772107743256) (lf 53328528793625) (lf 53328528793625)) (node (lf 8389107741) (lf 2056224) (lf 8389107741) (lf 8389107741)) (node (lf 6376054815) (lf 108863999754296) (lf 6376054815) (lf 6376054815)) (lf 3449251))) (node (node (node (lf 9740205152083657170948) (lf 3440975) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 59926403964941) (lf 7084324430306089467934) (lf 59926403964941) (lf 59926403964941)) (node (lf 44535120453641) (lf 8707502788712033533960) (lf 44535120453641) (lf 44535120453641)) (lf 9076870068535266164902)) (node (node (lf 83418980840614172431630340) (lf 85772107743256) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 64324987297813) (lf 9371900847131911159852) (lf 64324987297813) (lf 64324987297813)) (node (lf 5033746447) (lf 936826793187606542) (lf 5033746447) (lf 5033746447)) (lf 2105583)) (node (node (lf 10330428900450345598996) (lf 109962840309806) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 106115288719541) (lf 10402988040) (lf 106115288719541) (lf 106115288719541)) (node (lf 1007709) (lf 936857579513495584) (lf 1007709) (lf 1007709)) (lf 2072701)) (node (node (lf 99517145063557) (lf 9297933715856727310360) (lf 99517145063557) (lf 99517145063557)) (node (lf 4228309039) (lf 1130533259983028262) (lf 4228309039) (lf 4228309039)) (node (lf 12987084341976450695200) (lf 114362363281476) (lf 12987084341976450695200) (lf 12987084341976450695200)) (lf 3391773)))) (node (node (node (node (lf 4630585349) (lf 3440941) (lf 4630585349) (lf 4630585349)) (node (lf 819750800968704134) (lf 9298122867041077215256) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 11806492703664705568800) (lf 1130537660042870852) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 133056612319460) (lf 140751448047696) (lf 133056612319460) (lf 133056612319460))) (node (node (lf 24740957888523) (lf 3490145) (lf 24740957888523) (lf 24740957888523)) (node (lf 61026049777679) (lf 9371900839435329765406) (lf 61026049777679) (lf 61026049777679)) (node (lf 1044949476249747592) (lf 101164197019656) (lf 1044949476249747592) (lf 1044949476249747592)) (lf 1941613)) (node (node (lf 7822230218758660702340) (lf 100066027552796) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 9002857885867424645268) (lf 139650057355316) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 14430150867) (lf 9932374036) (lf 14430150867) (lf 14430150867)) (lf 16577880275)) (node (node (lf 18143888187405) (lf 109964048269376) (lf 18143888187405) (lf 18143888187405)) (node (lf 516147) (lf 1130538755796418572) (lf 516147) (lf 516147)) (node (lf 6510321749) (lf 9445561718239270469668) (lf 6510321749) (lf 6510321749)) (lf 9445881521099734106302))) (node (node (node (lf 13221798021) (lf 3473719) (lf 13221798021) (lf 13221798021)) (node (lf 10920724715757726105608) (lf 9297933718055750565916) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 112713432342661) (lf 1130537660848177232) (lf 112713432342661) (lf 112713432342661)) (lf 16443613413)) (node (node (lf 918828892453707914) (lf 3260781) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 8781505959233624260750) (lf 105564391079976) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 59928820162573) (lf 8707908112678497615880) (lf 59928820162573) (lf 59928820162573)) (lf 16980484269)) (node (node (lf 118208171548823) (lf 116558836432926) (lf 118208171548823) (lf 118208171548823)) (node (lf 135802505339063) (lf 9371954901322555981888) (lf 135802505339063) (lf 135802505339063)) (node (lf 134705007206597) (lf 10066591766) (lf 134705007206597) (lf 134705007206597)) (lf 1135041812513849524)) (node (node (lf 86441664369572614550798358) (lf 139652204838996) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 2056363) (lf 1130533258775068692) (lf 2056363) (lf 2056363)) (node (lf 14832803997) (lf 8560181054193896308774) (lf 14832803997) (lf 14832803997)) (lf 17249050817))) (node (node (node (lf 11208417415) (lf 3178821) (lf 11208417415) (lf 11208417415)) (node (lf 15637749897) (lf 9371864809538799108124) (lf 15637749897) (lf 15637749897)) (node (lf 127007083520135) (lf 1130538761970434152) (lf 127007083520135) (lf 127007083520135)) (lf 7986798631)) (node (node (lf 12013707411) (lf 3416479) (lf 12013707411) (lf 12013707411)) (node (lf 12282405043) (lf 9297969755648862617644) (lf 12282405043) (lf 12282405043)) (node (lf 8707854109071898132676) (lf 8707800028486463782924) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 16040911023)) (node (node (lf 7896026205551422750854) (lf 139649252048936) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 35737953558581) (lf 139654889193596) (lf 35737953558581) (lf 35737953558581)) (node (lf 118211661586583) (lf 1153011673150554144) (lf 118211661586583) (lf 118211661586583)) (lf 1144050111280365750)) (node (node (lf 53330676293661) (lf 7526983234382605828120) (lf 53330676293661) (lf 53330676293661)) (node (lf 12685058221) (lf 1130494776941264932) (lf 12685058221) (lf 12685058221)) (node (lf 15101321431) (lf 8560226100085774745656) (lf 15101321431) (lf 15101321431)) (lf 3178761))) (node (node (node (lf 110511187370117) (lf 3375445) (lf 110511187370117) (lf 110511187370117)) (node (lf 11068532857727317475340) (lf 95668115193886) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 57729259970569) (lf 82472499068936) (lf 57729259970569) (lf 57729259970569)) (lf 1621353597059760168)) (node (node (lf 99516339626131) (lf 95667712540696) (lf 99516339626131) (lf 99516339626131)) (node (lf 101716973740181) (lf 98967723868206) (lf 101716973740181) (lf 101716973740181)) (node (lf 12322848423588385046542) (lf 1152999578522615822) (lf 12322848423588385046542) (lf 12322848423588385046542)) (lf 1941737)) (node (node (lf 101715094462601) (lf 138550143057966) (lf 101715094462601) (lf 101715094462601)) (node (lf 106115288719513) (lf 1130533257969762312) (lf 106115288719513) (lf 106115288719513)) (node (lf 104576584825608356753915930) (lf 1044949469739221024) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 114852675792889672121417788)) (node (node (lf 125906229436549) (lf 98966247473176) (lf 125906229436549) (lf 125906229436549)) (node (lf 8523341871) (lf 1153059504457252902) (lf 8523341871) (lf 8523341871)) (node (lf 141302345474257) (lf 129755526299716) (lf 141302345474257) (lf 141302345474257)) (lf 3522845))))) (node (node (node (node (node (lf 1106053) (lf 3490079) (lf 1106053) (lf 1106053)) (node (lf 1026919682631049348) (lf 7527136356769936703512) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 12819292335) (lf 1130531062167699512) (lf 12819292335) (lf 12819292335)) (node (lf 140752589668560) (lf 8560226107782356140102) (lf 140752589668560) (lf 140752589668560))) (node (node (lf 7379454317793297612932) (lf 3408215) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 11611234445) (lf 100066161770526) (lf 11611234445) (lf 11611234445)) (node (lf 128107132035271) (lf 1044909887320227848) (lf 128107132035271) (lf 128107132035271)) (lf 15638257865)) (node (node (lf 117108525703317) (lf 112160387203096) (lf 117108525703317) (lf 117108525703317)) (node (lf 103916265447573) (lf 112161863598126) (lf 103916265447573) (lf 103916265447573)) (node (lf 6510223437) (lf 8560036925811680657422) (lf 6510223437) (lf 6510223437)) (lf 2105577)) (node (node (lf 828746454143238280) (lf 116560312827956) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 106115288604825) (lf 1130484879725854732) (lf 106115288604825) (lf 106115288604825)) (node (lf 1810587) (lf 15972810784) (lf 1810587) (lf 1810587)) (lf 9445872513899808129212))) (node (node (node (lf 4630683653) (lf 3408175) (lf 4630683653) (lf 4630683653)) (node (lf 1384489) (lf 6715326497336932417564) (lf 1384489) (lf 1384489)) (node (lf 1153027620231151800) (lf 1130531063107223622) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 7047258149) (lf 140753058660456) (lf 7047258149) (lf 7047258149))) (node (node (lf 9887797121270128132100) (lf 3260771) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 11142328850567594819598) (lf 139648580960286) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 13758980235) (lf 7674737322161552801800) (lf 13758980235) (lf 13758980235)) (lf 13429720636300764741676)) (node (node (lf 30238247673875) (lf 123155772080156) (lf 30238247673875) (lf 30238247673875)) (node (lf 65424767508503) (lf 138550679928886) (lf 65424767508503) (lf 65424767508503)) (node (lf 1089988771796639890) (lf 101165002326036) (lf 1089988771796639890) (lf 1089988771796639890)) (lf 68727329169461)) (node (node (lf 103914386137229) (lf 138551351017536) (lf 103914386137229) (lf 103914386137229)) (node (lf 94905178124558540946620442) (lf 1130512367651176462) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 8389369941) (lf 129753378816036) (lf 8389369941) (lf 8389369941)) (lf 70927023841377))) (node (node (node (lf 1543626759) (lf 3391803) (lf 1543626759) (lf 1543626759)) (node (lf 12416524455) (lf 100066027552796) (lf 12416524455) (lf 12416524455)) (node (lf 125907840311429) (lf 15838961772) (lf 125907840311429) (lf 125907840311429)) (lf 15369543845)) (node (node (lf 3154370575) (lf 3482023) (lf 3154370575) (lf 3154370575)) (node (lf 1433769) (lf 9298059825442386935848) (lf 1433769) (lf 1433769)) (node (lf 100344827939107644646129676) (lf 1152998479010988044) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (lf 9298226494919463764140)) (node (node (lf 118208171532435) (lf 94569274638376) (lf 118208171532435) (lf 118208171532435)) (node (lf 135801968418967) (lf 139651399532616) (lf 135801968418967) (lf 135801968418967)) (node (lf 1098999269653364884) (lf 108861718052886) (lf 1098999269653364884) (lf 1098999269653364884)) (lf 69826975260759)) (node (node (lf 999903581552459926) (lf 2080894) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 4362575901) (lf 1130512368188047382) (lf 4362575901) (lf 4362575901)) (node (lf 1826911) (lf 140748629475366) (lf 1826911) (lf 1826911)) (lf 3187075))) (node (node (node (lf 40133852209157) (lf 3162439) (lf 40133852209157) (lf 40133852209157)) (node (lf 11745468587) (lf 139648446742556) (lf 11745468587) (lf 11745468587)) (node (lf 1035945575462789254) (lf 76974940848136) (lf 1035945575462789254) (lf 1035945575462789254)) (lf 15638257831)) (node (node (lf 1220629) (lf 3359103) (lf 1220629) (lf 1220629)) (node (lf 1089971177462849682) (lf 7896071249239915102252) (lf 1089971177462849682) (lf 1089971177462849682)) (node (lf 8707854109071898083468) (lf 140746884644876) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 16040960233)) (node (node (lf 18143619768329) (lf 112161729380396) (lf 18143619768329) (lf 18143619768329)) (node (lf 31339772715033) (lf 738675560167014408) (lf 31339772715033) (lf 31339772715033)) (node (lf 1108007568553951382) (lf 1153012772662198304) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 2056315)) (node (node (lf 55528894308389) (lf 92369177608216) (lf 55528894308389) (lf 55528894308389)) (node (lf 16980091037) (lf 1130504672680280102) (lf 16980091037) (lf 16980091037)) (node (lf 17114587295) (lf 135252279214136) (lf 17114587295) (lf 17114587295)) (lf 3211535)))) (node (node (node (node (lf 1204359) (lf 3162407) (lf 1204359) (lf 1204359)) (node (lf 10847144907794660253702) (lf 7896125281440327368728) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 17114325167) (lf 1130512371275055172) (lf 17114325167) (lf 17114325167)) (node (lf 1594336947366314084) (lf 134153707094086) (lf 1594336947366314084) (lf 1594336947366314084))) (node (node (lf 9597722763) (lf 3391835) (lf 9597722763) (lf 9597722763)) (node (lf 15906218149) (lf 105563719991326) (lf 15906218149) (lf 15906218149)) (node (lf 114912455598217) (lf 7305649318299359805448) (lf 114912455598217) (lf 114912455598217)) (lf 7449976939)) (node (node (lf 99516339626117) (lf 138548666662936) (lf 99516339626117) (lf 99516339626117)) (node (lf 103915996881045) (lf 139649654702126) (lf 103915996881045) (lf 103915996881045)) (node (lf 14027432137) (lf 107761669537806) (lf 14027432137) (lf 14027432137)) (lf 7986913395)) (node (node (lf 253979) (lf 105565330604086) (lf 253979) (lf 253979)) (node (lf 833265998702641304) (lf 1130517865075179532) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 1826971) (lf 1099008059235991584) (lf 1826971) (lf 1826971)) (lf 115457138711704186634747998))) (node (node (node (lf 11074084997) (lf 3277107) (lf 11074084997) (lf 11074084997)) (node (lf 31338833174537) (lf 9297870667660967264284) (lf 31338833174537) (lf 31338833174537)) (node (lf 46734412128261) (lf 1130538759688732742) (lf 46734412128261) (lf 46734412128261)) (node (lf 7852564549) (lf 140753327095916) (lf 7852564549) (lf 7852564549))) (node (node (lf 95118293049477) (lf 3211625) (lf 95118293049477) (lf 95118293049477)) (node (lf 11745419407) (lf 7084333443002902364200) (lf 11745419407) (lf 11745419407)) (node (lf 44535388921925) (lf 8560226073697495678984) (lf 44535388921925) (lf 44535388921925)) (lf 139104127639757)) (node (node (lf 47832447049751) (lf 92369580261406) (lf 47832447049751) (lf 47832447049751)) (node (lf 93696104730989123407855654) (lf 7896161332227578953792) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 12544308438262509879364) (lf 8560226080294565445652) (lf 12544308438262509879364) (lf 12544308438262509879364)) (lf 134706483601589)) (node (node (lf 990895282651873428) (lf 138551887888456) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 1548443) (lf 1130537656418992142) (lf 1548443) (lf 1548443)) (node (lf 8389369885) (lf 9445777891021384646692) (lf 8389369885) (lf 8389369885)) (lf 17249067261))) (node (node (node (lf 9597689991) (lf 3350935) (lf 9597689991) (lf 9597689991)) (node (lf 12416524453) (lf 105563585773596) (lf 12416524453) (lf 12416524453)) (node (lf 1026937276696404100) (lf 16846340214) (lf 1026937276696404100) (lf 1026937276696404100)) (lf 7986815079)) (node (node (lf 86871016292486) (lf 3277175) (lf 86871016292486) (lf 86871016292486)) (node (lf 1581229) (lf 139649252048936) (lf 1581229) (lf 1581229)) (node (lf 130305886871693) (lf 101164465455116) (lf 130305886871693) (lf 130305886871693)) (lf 8523735143)) (node (node (lf 118209782210711) (lf 105564391079976) (lf 118209782210711) (lf 118209782210711)) (node (lf 7010591510958326464662) (lf 139651667968076) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1761367) (lf 127553416003606) (lf 1761367) (lf 1761367)) (lf 140204310421719)) (node (node (lf 35736342749213) (lf 7084252369413516525592) (lf 35736342749213) (lf 35736342749213)) (node (lf 8389107765) (lf 137999849668640) (lf 8389107765) (lf 8389107765)) (node (lf 6510338079) (lf 107764488110136) (lf 6510338079) (lf 6510338079)) (lf 3293443))) (node (node (node (lf 9740205152082650513412) (lf 3490125) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 15772016811) (lf 9297915704756752678942) (lf 15772016811) (lf 15772016811)) (node (lf 57729259987013) (lf 7305550239107557474312) (lf 57729259987013) (lf 57729259987013)) (lf 16577781959)) (node (node (lf 46732801155093) (lf 3473791) (lf 46732801155093) (lf 46732801155093)) (node (lf 31339638464533) (lf 112161729380396) (lf 31339638464533) (lf 31339638464533)) (node (lf 5436399631) (lf 747675606019473422) (lf 5436399631) (lf 5436399631)) (lf 16040927441)) (node (node (lf 31338296188949) (lf 139649520484396) (lf 31338296188949) (lf 31338296188949)) (node (lf 35737953443865) (lf 1130511267736879112) (lf 35737953443865) (lf 35737953443865)) (node (lf 778333) (lf 1071957873766367264) (lf 778333) (lf 778333)) (lf 2089211)) (node (node (lf 10773348927599102173188) (lf 7527046284777389129752) (lf 10773348927599102173188) (lf 10773348927599102173188)) (node (lf 4362592303) (lf 16845684774) (lf 4362592303) (lf 4362592303)) (node (lf 70925010214945) (lf 108864805060676) (lf 70925010214945) (lf 70925010214945)) (lf 3408153)))) (node (node (node (node (lf 872488965) (lf 3326247) (lf 872488965) (lf 872488965)) (node (lf 100616656707719) (lf 116558433779736) (lf 100616656707719) (lf 100616656707719)) (node (lf 11806492703664705601592) (lf 1130531062973005892) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 1925351) (lf 127557308317776) (lf 1925351) (lf 1925351))) (node (node (lf 13624270987) (lf 3318163) (lf 13624270987) (lf 13624270987)) (node (lf 8707709974640019669132) (lf 9298077834343338311710) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 936859236700815496) (lf 7305658325498614562824) (lf 936859236700815496) (lf 936859236700815496)) (lf 16040943819)) (node (node (lf 6641530511650192507012) (lf 94568469331996) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 9002857885867424759956) (lf 9298023803242437673012) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1728595) (lf 129751902421006) (lf 1728595) (lf 1728595)) (lf 16577896691)) (node (node (lf 1302683) (lf 1490998) (lf 1302683) (lf 1302683)) (node (lf 499763) (lf 1130531059214909452) (lf 499763) (lf 499763)) (node (lf 1663131) (lf 9445480653445977653284) (lf 1663131) (lf 1663131)) (lf 141304358953199))) (node (node (node (lf 13221601413) (lf 3473717) (lf 13221601413) (lf 13221601413)) (node (lf 57728185999397) (lf 6715389547731715719196) (lf 57728185999397) (lf 57728185999397)) (node (lf 11953940565911115702276) (lf 1130531063778312272) (lf 11953940565911115702276) (lf 11953940565911115702276)) (lf 16443580645)) (node (node (lf 774704907278172292) (lf 3342697) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 16040452239) (lf 98967321215016) (lf 16040452239) (lf 16040452239)) (node (lf 59928551710733) (lf 130851011411976) (lf 59928551710733) (lf 59928551710733)) (lf 15906676941)) (node (node (lf 118207768879251) (lf 100066161770526) (lf 118207768879251) (lf 118207768879251)) (node (lf 135802102669491) (lf 117660629778496) (lf 135802102669491) (lf 135802102669491)) (node (lf 12544308438262509764628) (lf 135249863294996) (lf 12544308438262509764628) (lf 12544308438262509764628)) (lf 134705544077493)) (node (node (lf 18144022421519) (lf 139651667968076) (lf 18144022421519) (lf 18144022421519)) (node (lf 2056383) (lf 1130517865612050452) (lf 2056383) (lf 2056383)) (node (lf 15101304989) (lf 9445561719338782097446) (lf 15101304989) (lf 15101304989)) (lf 17249067201))) (node (node (node (lf 10134610055) (lf 3506497) (lf 10134610055) (lf 10134610055)) (node (lf 128105521160357) (lf 7822338307344378200092) (lf 128105521160357) (lf 128105521160357)) (node (lf 12027736550504451858438) (lf 1130533264412213352) (lf 12027736550504451858438) (lf 12027736550504451858438)) (lf 7449927751)) (node (node (lf 1543675923) (lf 3219847) (lf 1543675923) (lf 1543675923)) (node (lf 3691421747) (lf 9371729710346070769708) (lf 3691421747) (lf 3691421747)) (node (lf 130306960629957) (lf 8560181039900245147660) (lf 130306960629957) (lf 130306960629957)) (lf 17114718443)) (node (node (lf 7896026205551489900690) (lf 123156577386536) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 9076653869361651826838) (lf 139652339056726) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 12617996332616565440534) (lf 828752495148040224) (lf 12617996332616565440534) (lf 12617996332616565440534)) (lf 140204310192311)) (node (node (lf 53330676293663) (lf 9297861658262689251352) (lf 53330676293663) (lf 53330676293663)) (node (lf 12953559221) (lf 138004279394336) (lf 12953559221) (lf 12953559221)) (node (lf 1040479) (lf 8560181064089500958776) (lf 1040479) (lf 1040479)) (lf 3482023))) (node (node (node (lf 92919001325703) (lf 3457359) (lf 92919001325703) (lf 92919001325703)) (node (lf 59926403915789) (lf 94568603549726) (lf 59926403915789) (lf 59926403915789)) (node (lf 57729259986953) (lf 81372987424776) (lf 57729259986953) (lf 57729259986953)) (lf 1908841)) (node (node (lf 86321931657363) (lf 86871619387416) (lf 86321931657363) (lf 86321931657363)) (node (lf 93089501971846011145191444) (lf 117659287601196) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 7449698319) (lf 9529720846) (lf 7449698319) (lf 7449698319)) (lf 1958097)) (node (node (lf 10330428900450345582600) (lf 112161863598126) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 101717107974313) (lf 16845438984) (lf 101717107974313) (lf 101717107974313)) (node (lf 761883) (lf 13288128544) (lf 761883) (lf 761883)) (lf 70926889558125)) (node (node (lf 125906229469349) (lf 7527055291976643887128) (lf 125906229469349) (lf 125906229469349)) (node (lf 4228309023) (lf 1130534359494672422) (lf 4228309023) (lf 4228309023)) (node (lf 106390194929471084095471648) (lf 8560226106682844512324) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (lf 3440925)))) (node (node (node (node (lf 1409392645) (lf 3457325) (lf 1409392645) (lf 1409392645)) (node (lf 1035927981531660455) (lf 123155503644696) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 11806492703664571351072) (lf 1130538759554515012) (lf 11806492703664571351072) (lf 11806492703664571351072)) (node (lf 1876069) (lf 8707908152260916215888) (lf 1876069) (lf 1876069))) (node (node (lf 42333143932939) (lf 3514795) (lf 42333143932939) (lf 42333143932939)) (node (lf 11142112669538808283150) (lf 117658348077086) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 1044949476249731208) (lf 8560117987306438590472) (lf 1044949476249731208) (lf 1044949476249731208)) (lf 68726792478765)) (node (node (lf 7822230220957683957892) (lf 105563585773596) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 1499191) (lf 7822284278442500816950) (lf 1499191) (lf 1499191)) (node (lf 16309199059) (lf 90169885884436) (lf 16309199059) (lf 16309199059)) (lf 16577880243)) (node (node (lf 85837127537679366701088780) (lf 112163071557696) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 516139) (lf 747675611723776014) (lf 516139) (lf 516139)) (node (lf 6510321741) (lf 108862657576996) (lf 6510321741) (lf 6510321741)) (lf 9445881521099733975230))) (node (node (node (lf 1006706695) (lf 3178809) (lf 1006706695) (lf 1006706695)) (node (lf 10920940896786378440740) (lf 7527055294175667142684) (lf 10920940896786378440740) (lf 10920940896786378440740)) (node (lf 125908377215173) (lf 1130538760359821392) (lf 125908377215173) (lf 125908377215173)) (lf 15906676933)) (node (node (lf 918828892453707908) (lf 3309933) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 11745468585) (lf 9371810772940340330536) (lf 11745468585) (lf 11745468585)) (node (lf 59928551661581) (lf 8781713103371979554824) (lf 59928551661581) (lf 59928551661581)) (lf 15906480301)) (node (node (lf 100615582834823) (lf 123155906297886) (lf 100615582834823) (lf 100615582834823)) (node (lf 101717107859607) (lf 138551351017536) (lf 101717107859607) (lf 101717107859607)) (node (lf 121510330671253) (lf 1153003976569126934) (lf 121510330671253) (lf 121510330671253)) (lf 1103514964915290292)) (node (node (lf 86441664369572614550798350) (lf 1753174) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 2056347) (lf 1130538756333289492) (lf 2056347) (lf 2056347)) (node (lf 16980353229) (lf 8560226090190170095654) (lf 16980353229) (lf 16980353229)) (lf 141304224555201))) (node (node (node (lf 13355901063) (lf 3195205) (lf 13355901063) (lf 13355901063)) (node (lf 128105521160329) (lf 116558702215196) (lf 128105521160329) (lf 128105521160329)) (node (lf 127008023044231) (lf 1153059508886437992) (lf 127008023044231) (lf 127008023044231)) (lf 6912794663)) (node (node (lf 14161191059) (lf 3441021) (lf 14161191059) (lf 14161191059)) (node (lf 12148170899) (lf 9371756731943835041836) (lf 12148170899) (lf 12148170899)) (node (lf 8117504253868195217548) (lf 9445669791436188024844) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 17114718383)) (node (node (lf 1253401) (lf 95669054717996) (lf 1253401) (lf 1253401)) (node (lf 31339772813353) (lf 2056219) (lf 31339772813353) (lf 31339772813353)) (node (lf 135804653068487) (lf 828753594659684384) (lf 135804653068487) (lf 135804653068487)) (lf 1144050111280234678)) (node (node (lf 53330676293657) (lf 7822131139562495524888) (lf 53330676293657) (lf 53330676293657)) (node (lf 12685058205) (lf 1130504672546062372) (lf 12685058205) (lf 12685058205)) (node (lf 17114603743) (lf 8707800052675719594040) (lf 17114603743) (lf 17114603743)) (lf 3293449))) (node (node (node (lf 110512261243017) (lf 3391829) (lf 110512261243017) (lf 110512261243017)) (node (lf 11068532865973856059404) (lf 9297942726354516951070) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 57729796874249) (lf 738665108095631368) (lf 57729796874249) (lf 57729796874249)) (lf 13282128667113555558440)) (node (node (lf 117108525670547) (lf 98966247473176) (lf 117108525670547) (lf 117108525670547)) (node (lf 99517816152213) (lf 7084369475098456277038) (lf 99517816152213) (lf 99517816152213)) (node (lf 12322920488879407054862) (lf 6125057700878335901710) (lf 12322920488879407054862) (lf 12322920488879407054862)) (lf 17248919761)) (node (node (lf 101715094446217) (lf 139649654702126) (lf 101715094446217) (lf 101715094446217)) (node (lf 101717107875993) (lf 1130537656016338952) (lf 101717107875993) (lf 101717107875993)) (node (lf 1827037) (lf 1071971067906097184) (lf 1827037) (lf 1827037)) (lf 114852565098911132447113276)) (node (node (lf 810742502202318980) (lf 7084369463003828371480) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 8523341855) (lf 1130511270958104632) (lf 8523341855) (lf 8523341855)) (node (lf 1153045214564942032) (lf 135253084520516) (lf 1153045214564942032) (lf 1153045214564942032)) (lf 3359007))))))
set_option maxRecDepth 524288 in
private def p27186 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x197c108424d8cce09327c2c25b01113e0e20885e7038d22de45b88169f030a4414383c08ad7162c26e45698ad216242b54ebd80c23af27bfc51d0acd3df638b86430c39000e0208131000601c245bc84f116e19f27bdc65b0aa6115a7bccf59008a22d40388357912e1f7a1aac35507660d5a466c02b1e8d2046192823104223c7434147e98192204446687e89eef001c0aa4f7581ae059419182110262204c3f6c8c50fd90c7602d846486330c741d583189ee716c47b8c5dd0c013a6e0308e9a962f04f42f2856695bb041c2de854695b32b7458b83d315b12b761e483c3078a2b727b7c5850afe102c3cf4f6d8056020400680ba9ed735ac0adc1711a39055e0ad800f02ad355e7b58d571ab608d46b64d57847208ec6ab4f6b990e320c11b8c7e9ed300d40ff4f6787e2173c7804f6593fa0dbc58a4f639a3a35ac0b28d3c8e8716c4300473d8e86185439e4f61802202ac7304f5f8f7618127aec50d0b66139a7adc8e1103f231c40f482390b6208a7acc6510d013d5e32382068a7714ec2cc4f55811e02da7a9c7170e750cf638b86430e7507261d783a90bc2072219bc33d066e0f02112c409081a08927a8c407069d3d3e06d81549cb70a943b58e5a83db008413b81ec9e9b036c08e4f4b82260c5a7a4c08f01a13d1e04780ba9e8b1dbc3b687c29e770f043b1c71f05cd1d7e3af86190ec503fe07f8f3a9e8719c41124f4181a209a404782968c1316c42d984508c0f18242bf86069e7f0cc479ec8ed1077234c41d4f3b8b7a107279cc75d0eb60d342b24f37868615920d8c19503613cd62f086009e67023c05c4f318a3e1c82797c08f019d3cb613480129e5723dc47a81d112153ca604984aa9e4f0c941084f25809a115a464c8c511913c8e16e83c09e4300ec08c4f1f81aa1f7278ec0d511593c6e0078011019d3c662978f1791be220646988809e2b00c42274f138c3a1dc438e85989e2324544a78f0f839e24ba46dc3ef082d1f4e46d87d3113617d2786c8d510cd3c2e0ce89149e1323dc0e789028ef31da43bc46278ee2189a38cc62508f210ca313c7190b3100961778627004a07ba41fc371101e235441f4f078e6a1e12782c4a30b3e130a781c13d0bca072a05fc5e708221e8205ec0bd001202fa72ec4091cb93c0677885f49dff16e421c84de9dfb1dbc2f187570f3d3bee0c783f7025206f277cc18f07f6031c0df4ed187de3b4277bc7310e56187277ac3d30d461df2779c5f71de3106c777c89d113e215a0e3c197038d1e1e3b784050bbe1ee43cf866907b616d43c38eed8d220482775c5df0ede1ee4774c4050f413b9e2ac87d5100509562df878682431db43c287870e2e18f430e411b8236002c090408b805e1914185825504090226045800701111f2e01d844a8f9300143e587c89dcb1a5c2554edf80be3b7a771c5f70f263b8647388988fe3234c3f84edf8ac23aaa76ec6390891093619f824d04453b6e31381ec8a7b102c3ce45398a7214f42cc4ed985ca0f0276bc5b909c53b5633284669da70b741a84ed18792106a420c80b10813b3e46a88ac8f471dbc3d14843918a210a766c03d00253b2e28e8598918323544604ec9901622ba763c647007a1132431c89710c5202e46b880a9d8b1c5c3b04ec38cca1192156c0390622047204cc19b01310aa615682a907813b0674384349d63025c06747ff9d621ffa72cc7d7100921de72c88769d7f1dbc112866d0ce21e8a75ec67308c93aee33882229d7303840a94eb781b6054a75ac50d0c011fee2db87fa9d670f8c0d74eb191d22262757c11101fe004a085c0fb0216004a0d7c5bd035d3ab62dc85449d5719bc2344ea98ce611a2748c1951d213a9e33982249d4b16cc28684de8fcb23343f24e8f832a3a3a439c8e910e51fae46287ea9177233445d4ea38e2e1ce2750c5b309bd3a7e2da83e11d3b1db43c3485f91ae217a74dc67304453a6645d88cd10c13a5e44c888591d22212418c83111093a563fa889a8faf1f5c43b481b91ba206a749ce4b1135222e44f888a8fab1f544444e85832a3a12748c5c11d1f0f640d84e8d8b7e139271fc5c11c7d3a2e41a88d30fed3a2609e81889d0b170c742479d8ede1e72743c85f11ae22ba742c3e703613a0e41a88d311bd20c647488309d0318443ae4e7f8fb2238a73ec3591cf70ee415e4e79816206c273bc76d07ca1b143c44e5f8ed2397a73ac04f010a00240674e739cca1062738c8530feb23743fa4e6f819a0722419c8dd106539b628c85589cd702cc0fc82969cd3039c39185469ccf06342d781a09ccb392c4294e6387be041420e4e61836206b41ef811c9cbf16bc3bd4e5d832e04ec0e348a38c86113a06ac8d5101d034e069800d01a9216647984170fb71f6c42c482d8fb620b23e3c7c71146183a72dce550f25396646388ee9caf0a9472ac8ef1053231c4144e538a1a26b2412c8e91049394606d80129c9f065c0e44e4d8a3a151a725c8dd11b539264288e4791d21ffa722c8f1100f227c40348e791d2239a721c41b1c83239c47488509c7f065405a87fb87c606c23ecc7d90ff538f64b580a5136506be0ca8107035d107e30d8617032e071c09e813b0ec110760ca81ae872b107c1ca841c9c7706342d183c703ba068271cc18f0b9e0fc40de4e3780fe062a2fdc4a509b917e62fd856f0bf138d61b283ed0839) (q (ReplayFast.packedGroup 6 0xd5c82b46998d3209c2840c01d00e141fe00b803f00dd090e1218fd0a0fb093c1858204a0f700f42275079853a139a7bcc03b1ef1400601b9000909b1314436884c84af095c31d907786120812318c2f10c6141d602f8ec2a0e718cc21944878cca121a318c63103dd41c6252869aa0df0b741a9484190820dc2243c487063941b63398220a0d70f7c0d55069804e0bbc0f75067910221ea832c6450409418e2bf8566a0c31844232505f8c22080a82ec13701c9021e028817d010d416e31d8202a0b322bc33f5057916a182a82ac5890c01414e177802510820dca828c6470409413e0db893aa09b00c42478084a097191c1015049851a080a823c05102fa02027f6c0531fd9122e02a848aa08b0414821c3df0b821072273c6530466083a270c4e10b06139a469c2bb11a540de31290331cf10a2614486958d2a40da820c5f51092226a172c2e51e6140fe137861ca07b22bc33d503b8a82114281cc699206f02441385035895e212a819ce870cf536a625c87189a0336a46804fc388160f026d4cda91f8540c62da8780a05f1fd471d502d8c4219ea6d4cda91a0140ae19a81589f5b01247d64da980aa368c27884690cd636a2814c02b0101409e3358468a04b16c42a25023882240862f38e4ea03f16cc26e501d8202039273cc0231cf1406e20481caa0330ea41ac50178c72113280ac6630d193fee0298ffaa0270f6420e50118806070a7e1cfc31b45403e16f80e4a01b198c7de500b8b8206b2804c5b9200f1514802c59109bd1a162c586008493092402988d48d07113422586430a8d182e342860b0d053fa62f081c49f8713bc6cf4f798a82228a7b3c05508c5255e28489569e73179c0e54f07894e0262782c7ed000939f62038e7c9d833bd431280271d813bd6312867e9cf312ec38c4e6f8c7e1132730c40911d3178472748dd8b6e06b246ac2b111a719b411047eb8fd60012468c5a30be9233e3388f389023194c40848c788ee3de2462c1d71ecd22ae0ca8e6080e7194c03948a980863f0a453c04f1fd1205e1928816913f0134468415b82e6056a44ec7691de9225e3b68f068f0f1e1c77548958a0e3c120d0c18d034106e60c781b8837f063c0df48938b8239e23bfc7690efd068e0c681a2834b06340d2419f831a067a0e0c18f038106f60c781bc8377063c0dd485b881a39ba3cac76b0f291e463b587908f1f1dac3c7477b8ed21dea3bec7690ef91e4e3b587928ffb216c3fe486f913e2272427c89f10dd1f4642787d08fc3213c3f0451b912e146a3e7c8970f9d21b6463886c9033231c40c483591a620d2424c8dd10911f3646e87cc90d72374435484b91d2212a41cc8e910710b6e46282da9123231446747c591aa1f12307c8ab0c1d223e454860e911b229c307457d912a15f243dc8910af92136449857c909722342be4849911e15f228dc87b0a350e9e42683a6908f21241d3482f90960e9a3e6c847074d0b6e41782da800b1f3400247c58f8a00123e7c7cf00091f463e880049f6b06547da50038cd611827c3c04d1f0d3cc63b88f3083db18b40f64f03832e3c0a12ac76d04a93be62ec8ef8804b08dc0124ee98ede3ba23fdc1950ff503960cc80e48e431dc4390479b8ede1e6a3cfc76f0f3d1e863b787a09c73075c71c41ab832a06aa0d6c195035906ce0ca81b28d371dcc34d47858eda1e123c1c76d0f051e063b68780838b065c0e241cb832e072a0e1c19703851e263b687889cbf0f5472f434d80ba0d327e5c66f1f95093602e824c9dfb102c77e40bf8ede02fa753c0611d4d39de2df8e76a003134c2264fff8a3a158a7fec13300253fee12480849ff3092c7e84ff78ca63f941084ff580a6092415782209fe701542344ff18a9e118a767c66b08c9203e328880f1d9e3d627d6c2311f59219e2c08562901f203c433821108ae0c7c2a781589fdf129c271433386660f027f6c24901013fae38082969fd3096c0404fe79e5a0f02771c5cd1dc522262be88890ab101ce11880731fcb3c743404ebb81020024068434d869a3aea7f1c3411fc319c410f4f618b823d827efc89b10ff237443f4fdd848e3f427edce7108293f6645a87df912e1f7c0004ea98c4e166407185268a7f0184754453b8a7e14ea7ebc6230d01119e33984669f5b194c7d64f4380ba0d347a14fd580be119a7e9c05f08c5222644488d311213f4619f8e9a9f9f024c2cc4fcd80b611a27c8c6711f213f060bf8fc09f3f157c7cf4fcb80be15842334fc98a9e11827bac0491ee93f1e2dc85469f8b01542324817845e010c32e881691af10041a948b991ae22e27e1c22f064a20fc0394fc1805a021a7dfc7b50bbe1812422c8e9108a0e9a7dec7170eb53eee12e80889f7318bc29684349f6f1ddc5a248d186463e1a245c6650916119240bc0730e1e15363a688d1102d15262a485810a993ed62de81ac9f6716442c585629f6300ac0424faf89223e4a7d6c32304213eae18382fd07813ea634786a69f4f1c7c1e04fa58a9e1d7a7d1c0d702613e8619a83c089b3136426685989f3f156c2cc4f9d812a09c27cdc17b071d3e6638d83c091a3213c46848a591ae22943074f978f1a1b527cac66509063e4e31c868c9e4f02440094075808601ce32e8f26800301cc00080749f230d041114f8f803a10d27c6c7f510013e2e13783c09f13197419582109f0f) (ReplayFast.packedGroup 6 0x103c36f879ca3b317643cf879b07d61b2472c81be9e73104479c4321874a0fb420a8321053d1c6e01782512239135e26584d70b311b5634786d4844b08940e340dd81ba1c6a273c04309cd40ee01d903aa3af014406d817902b1475609591d3825a2a1a8e8c1cd03aa249a7f2c00708c9083e7f2820ea39f0c8c7fb51cd83ba075c4e549cf83a2273a834c63320d12fc65f888ff01da246a5f8c0f301de23d25f1c62508652f6e24084d189a23b1a14ac03505292de601c911c919300f488e472991921ca25b5c49b13592d9e5b58b6716f12dae5b58bf104562f8a5b5c23304722f6a5b3cb6b045a2d9a8e5c1430309471e03c91c6a39305e404042958c820a541014faf8cc63eba8e3c07d0025471611380889e133c2447a4f2b832e0654795511d851e447283ec64520f9470e1918936a38311f44d651bf88e226b28dec02b017146ee15b80d2a373165c0ca8587033602f405b803709b946de1848546a36b176c0df51a78c4208cc33f51a3832a065c8d38195032e468a8d9c9c12363271c3d589a4a35f16bc1ea877ca35b392420c506d80c241b28d5c81f10a938f671e8928a35325744ad87a9129d469e8d3891303ae249a8d3c1dd039e24fa3f5c1cf125103d63f580f4a34b12d442551a39c0e268a8cdc63f0062123c8cd4115822a15128b8c03922e14686052895ea33f011422b519d8ace11a28cdc4d10899466630b86c695670c94559519788d6182a8cac4bf08fa10ca8c9c5cf22a53e8e02081631f4546463338220a31f0fc420c4edb9db6202c457867c837704ac0dd48978b760f8444b518d861608028c5c0a5034546260868385030d1ade35586b70c39428e283859f014a068c8519102a30f18fc31e8542a30b1dcc8c1c6970b3146062de8097011e16641d881b0a2ff168c85a517d9d0a00cc89d517b8a1e10f424f517983ba077c47a5177828e053400951598a1e1aec2df851d087245642a185fb1ded45d62e6876b031a168c42451738a3a15128b8c3112299440e2cf9102a2df1ad4354861ca2db1cb4399861ca2d710242f2814f038d45a630c86110e7d459e204813b038545962f2813d0389458e2f2813d038d45860558012a2bf10240a581c2a2bb3a542fb515b83663de427051598d0e116424a5157816206ca8aac5910b16159a8a9c1bf05071ffc2fa427d85060e6413e4e07923e074449c4caf9bee32bc2388e06a2a30f9c3c2510b8a3214ca84ec5ab213a442a884c5c3221144ee2e1913aa29f0f14886514d8c8a081a89fc5c3227d12be2bd84af0a613ed60838fb4a23f0f7c88f489d8b3e431444e514b8a32212a8a4c7b5228f1b7c8a151298eae44a28a2c1070a89450e20787a0a28316dc731513f820a44ea89ec5b50bbe1ec4302513b87ce107226ac3e71d0a135412a5139818e1b4c1524e578da6395c3ca5137904a0a7a89ac52501c944ce16a83c0a26300b4042512f87b63a720e0c5db07fe1d240e0512d87ae0e0c213512b80b2087287fc0a504fd0a86131820b0541237e87f88dea253050c1a9512787fe176c3c951258bbe180a891c4050f66109a890c5e31dd1447e08281aaa23b1904101482d854a20b427f50cf81ce433a88dc3d1214e1c9c3fe88e52215446638e8526a22f0f5c21341c1825e1e5472281c0a22b201c15250d780ba087240ec3cb05ae0d7c0f182f7103a0a0a417c641040120ae10583f7031e211c417883b1052435a403c80710550bae17581a4a22714442d98fbea22316c4854510f8c8a19043c4510d84c609fa885c6a30b561dfa884c3e71d39441e2d5889ca20b0f9c0d7481d906a2072881c4a3098944062ee8604a1ff220429950fd84323d4287dc7cf111d43e635c86ad0c3943de1f98790a1eb0f3c393877aa1e7222c2ac50d987ca4362878c4530ac543be16e8316a1db162c27150eb8c7e113a10bc217069d43a6732877c8983128c26050e78bbe1ec43014e83879e3a0c3bd50e59076200a86cc5b521b1438e321844c843f19b410f50e18cd2048286fc8e70f25437629080e4a1b71ff444150d98f76431a86bc32d036e0a7a86ac5d9018e0702869c1f30629434628e8564a19f1c8c18b432f84160cba866c4a309fd432e34284e2a193043418b483d905220f2863c6bd1d394316471886f0be1430e186873c9cb3396427f50c18bc2397285fc2d7041620bc41482a0a17b19a43ad50bb8cde118243bc5d7094621da85cc6270e7d42de3698792a16b03ac0d04e839d060be243bc79310ee13fa859c113083942c62eb84550e9214642aa50af8b6e404a856c7490f2142ae16b8844a153177430150a78796169405290a581e6069243cc5b10c0520b64168878a14721b43fc488b911623c2850c66f1f89427e3228200a13b238443684c48fdf1fd43f7509b807207fa84cc1230e8a0d4a84bc5b71d1d35062db81b0992f10041be842698f7101c19982bc98f3350463d804d009631e263dcd41192e012463d4d418082010c0228d40a12b18ec849c02f0405210631882f1108106a6019811f032a06a42cc4e5180ae39423efc7df1029209e3e688270549424602d8ece91a70164469508f8ca61a02846c0350405422e428841aa0f7191c83d42578072095a844c5e51c9d1c6e38d82e6a10f00e432283110409421601b844aa107005c8414ee58c8e00f4228409381263b92841c06f20af))) (q (q (ReplayFast.packedGroup 6 0x1b7298dc72301ce442a98cc749215a146409690f2a62f15ec8468312a133176c1ff8e4711ce42622bdc3130c8a0c5a297c4a31059130e435887f098615ec29742178812085a915c2dd2455395e2eb8e568d2b1a541e04119805a046298ac5bf0d761e22989c8e723bd4a1e943827ea623053c977530f87e61ea420d410182020c5a986c26304f14c2e0278080a61300dc7aa5307880a4c163db912ca5870b7496153038bca053c0e552e18cde1d7264dc75720dd0d4e9708352992b3e741e04c8b992a322c11b8c9aa5b30f5c3db84269adb15fc2a24d5f8b2616142a24c83a5b2320c6af82331ad94b8e33092e2a6030c3489d4e719ce21062773c5190fdf175477341778fde05da97ec5a925f94b26814802b259122c645d88b0a5ff16a41e392fd81da068297dc13f21f943868f290e1017d4be62018426a5ef0f7439986c30f054a8e3a2812325454bd62c580a901314bce1ea8e66a5e3161436e4ca788de329a977c2dd069d490e0289242a5af026c96b52ed838e015c72752eb810240a401681aaa5d3236447390aca5cf3d240e152e580a2054a971c6630f45487e2de921e9707303462f823b17054b86338805904414b7e47590aca5bb013c7a452db8a4e1662950c5d507fe42b409792a0a5b34b64118822f190d4b666b2823b19010bfe17f83c09d77013c75d52d78fb2468a0fcc3dd03f2043c18952d59bd2354c0b58cbaa5a701440e552d180a20562967c405084d4b3610f8fe10f3949ee2f3927aa597014c11152c9801a02e2963c46b0d01085e0a58216a45b48b447252c585aa0c6a961c14f06a54b060948330a47316f491c52bf8bb63bea95ec5ab097a1df295dc3ed06ca106275fc5e708223afa95cc3c90ef54ade3ab87a297b33d145ec43998732105295ac13d03094ace34e827ea56319c491d52af876a0a5a956c21523c1095635d8254a5571b243a2923aa16f175c85b52a9809e015c0c152a7a46623ca952c14108b615a2951d1df254339140de5099a3be42640de529f8b021644272529d821a0b7c948529b8dbe02fa6e6c4bf1b994a6673f91a2a52f15fc87652958b36398a7fec1391ff94a4e0278084a4c302d49305021882203048105291826643721d2c839104a082c1b183a4a51f062c946c18500a2021256ec51d15b94a262d783d525120682934c0cd24d1455e0879156a517078418952899cfe397a943c81f0ff13d0e7a18260a50b030479c43a5865e0e9414f52839c9e023c925528187ba1ae40fd8296a4ff179c72e527d87de3b44131913710a117162e28598a4f70f047279279812a492a74cc739062d1a9e74c86a6a4ef03f40878012a4eb39c420d52738b7248fa938ce49083549be21c84e09e970f7c7a5526d9c9206fa935c4a724953afe75f8059204149a60658012a4cf0b8439052658072080a931c2df002548862dc84392442150a88acef907f64452930c5c10365497e04b808f09bd497614a831aa46f1d5491b50b38b820f7c8598893083a216c7b0925b81fa004a8dccff3000e00c4234849c9ac309b415e4cf98b0e165c8dc84e299df35f46d1822d1ac133b66778ced045a33e292ac41d24aa06c292cd03f0781416e01a905a9f2301647c8525780b2088a92ac0330175494e73883948c930b841e0443f887e1cdc32452518c2a18443b0521ba4360c6a927c3c104d61872926d1ad1df5492e0e38e4f00ae0342924ce490829491e01b8450a48b00440ac471d8e3a1872921c04f1e713fce24f8ff309294906029821ca47f10e426e523d85f60f0291dc5e708221e8a91cc11303651b8e371861ca46f1d4430e52078b7a481a91ac26b20e148ce3ed8418a4630fc40df522f8dc241c2916c7db083548ae20483c0a453207c8a7522784d61a6a824c035209148961ef90b2a44704bc2ea81bca443164426e521f87ba044c05a81b2a43b0dbc1ca521b87720a5a90cc2ff052d1c9639288a4909f09fc2628821909e208236ec3df08391b6636c86dd0c39456e2e0915a9dc71dac7715211a41e48428d3c653234d46060ca9180895f15cc25750a387a2428a7b0c0091ec1485e2e48e6ca42b19348165129881644a2901c51d2289440e2839102a2ff076c8bf41bb8baa06ea85ac3cd2169434e1ee90d2a0f3010c83c502b81c240aa8c5c3d12315477e2ed9202a15b0fe485651a387aa477a8c6c5e9234541ce0149072a24719148c650f58b4e43d2873c3db22453ee60138fb8a16716f48594f7b8b6a439a025c04b1ef5484e20188e891270654449485b832e216a8a8c3d9035d037618180dca077190c81d504b807a412a84ac5c322a1096612c909488cf01842334f57807a3d5a908c5e7017e479472e86690ec1483e2019162a31716b48c5520d8b5a3f6c8c5520b8bc2180a904c1b122fa02ea903c41d0362023c7574111822206ca902c8e50fb63b42901c3ff0f21433e1ea85af0fea392c0d090cf1cbd48062d380ed07aa06828ffc2151ea142b62e990aca3fb177c205879ea3f716cc28885fea3f30f1420a51f78f5617342fa51f58f6e3ba28f9c1291c7147c62e488d097272e545c985989dcf3b9c0de51ef87be06ba8f6c08d003e03d28f5c5d5025606f28f4c5e10f8218128f3c5f51dc21e428f2c5e708221e7a8f1c4a30b4a15f28f0c13b08120d3a8efc5af034543ae01d853b21d547763628254a3b7) (ReplayFast.packedGroup 6 0x4f4e008800b01754f462e18788a79f0fcc77153cd87aa2baa697cd2f033a336a91cc3df247147462f491d0a7973d54271501d8a4240729e4c47d1be948ae0cb922aa78f1af49a053c5a4ee10729e1c3c703454efe9df8dfb08e2382a9e0c46f19514efe23b847d1bdd4c3e1e4930ea0bb149482e53bd8b3e16744d853bb8b863a140479208a74f4e9c4d653b9821e112a9dbc639089d4ed62d0859d16654ece3a48b36a7630f1c1e28a3a94af168c2cf859d14ad486e01e921aa3a3474447b93af83b6244a8e8d1d103a223d2906c3d124194eb61f0916d0f11479e2e691e695730c9455c53ab91f20754497410f87be043c01b81aaa75324c4489918b12754e9e28589b2a03b0b7c80e505d85be41728ccc61123314e960ee8a2c94b716842d1859f14b53cc61d98f30a74726740ee8920a743253c0ee8914a73f48ec2088fcb038d04063978100a49f0f749274a618b42168c2ce8a609b9b37346ef526d965a4736574918b149d28a66c18d63046235aa4edce051c2e11dc65649cfa39a273c8e689db03b628a28e6c1df2399273e0ea89cea48f18fc224523d8c7e491a7e1c3b307520c6a6dac3c7078a0f2451e4d9b80aa00bc0424d958ffe06f2141c5cf050606f26c8c3f124d9327e017929299270c1491e4c8d8ede0b747e14c8b9926327c646822d0472322a64fcc93047608c46454c8d991a08cc6c84c939926327c11482351915327e6da822b193d324e6cd8d95045e324a9ced39d273e08b411c8c98a73f32441198d92a73b3694659822b1b8545e68bc891f03b6240a90dc3dd006e00ec90d539b87720eb418d5399827a1592977c05700b24bba703ce0703ba075c48953978b42167c5a6539590de17da9c9c6190c221ce2916c3c9245a4ae29c8c5cf07e24e3e2fb87ff037d4e366d98de5045a08cc6cc802f19394e2e8d681be865f0fd41974b4b8b42167c2ce8b4aa7134e240ea81df12714e2647b81d71205454e2e783f122a54e1e1b7836512993a662bd8e98a70b0f141e4896ca70717242aa5245801a491284ec6a307a6427299ec00f000e047a531c1d32679287e53181cd143d4e062dd8ef70f094dfe16b92c08eff0fdc3bf473b8c8a1cea901c5bd24054df62de81b0a59f0f64967533580ae0552994cf57040e190426e4f9b8022002c99a469181c20f021a3c3e70d21040e0578103035503861a380e09f0347941ec92f90822179c0e38343204602fc0ca876f01c20f0415c82cb1f023e6c0d540cf809e4ca4067532b80124caa9bdc17d038d4de60048007019d4dde01780809f17178c3d0471d8e3a1662070c0e10ec53cf61fc87491f163cf419750a5879a429298ed13b01ee4c748b350a58b5242929bac0c122cd06b62e08103035939561e4835d21ea399446d42a39caa0a8a88bc12f01e10e061c09116a6e705040278188a4c30f8c93041118b7a0f8c0578110a13f17947bf482fa13e20bc3c1537181363a129b7c00f02394db616b8e6685f30f0c17c41ad816206b298ed17d24d13c4e3378f12a4d7162c935477f900620ec3bf52c184c60f2c3e6477f85ae0d849604695879e1dfa1bdd109212a0f9c3b6819508064be4742913b06f6037416282cb0d294a8e060931ca3ff101c10a83ff0bb647fc9518350a6d710041bd8426a3bb0f948ee525386d6494c85a524986ba4922733c3cd1cce4d52870d0e11d394da6008800f01a14d9e1b08330a1c31ac48704ead9d5a0cf42a353658eae3dfa99ec3ff267943961f990e4a6c748cc3c953618022002c05c4e838e4e169c0778e829f17174c7c5535f8d3a1c8c3bf535da6aa39fc87a523387aa48ca9adc36b1ce242d2919c8eb11e63a2e17992329ccf03cc74542ed91b21fcc1e68e6705da397a0bac12b02e94d6613a8844a63b048c3a286c91cf94ade20592b6a607199430e528588124c0a79fc2151cf91a6698e87f685e70f5417942b985721a623e8c39d02464a1415240f187f21d2479f90ac81d303a407887d0a3c31edc94d4353a2ce04ec1a991e0854f18ec10242a3854e0e7c151526f8a1e49ba179c7f51c96399c1798e5ea6af1bc405f5355879a16a407981a0a6a70fb420c522387ee488a9a8c6110e7541463fa81a0906b00f482842f78fee20d417b4e8b9d160be29a7c00b001e02029a6c03520c94d2e2448564a6030f849808426a6931ebc94d53479f1a462a989d31310a11b8e1e2827a8dc31b843714c87870a321a9a2c00d000e02ea9a1c5db07fe06f29a0c3e10e6a16ec3c44ffb80563fea8dac3ff23694cfe8b382af23c14c5e1ef8105262e447a99ec4191c924afa6b0c6691ac2004a99dcb7f0eee2df299cc45909394cde13680ab1e0d4cd605d81b2a667186c30b8760a6631474997c4391d59450e8a1879d0bc619c43b050e5a54e1e4a196d0e506594ab6189857b04053d6e7ad82809f171d243ca4ecb8ee63e2a0a5c51d0b7210e42a14145829605140094c8785ba4ab2194c3f90bb6477c19481bc8c931dc43244c818b723b2a63fcc87190208b463f532d88224a0a995c00701a14ca60048080a6034c0484a4699812a1a625adcb5b16b11a462e1910921c21a4405f53278d3a1e0a8abc5c107be455a5adcb5b0f522cea992c7171d021ce2991c5250b314c861e2841a9e971cd47a5531f90064c763f881748dbb48941ef81950b8241144498f6124b6)) (q (ReplayFast.packedGroup 6 0xd5c45a908f03e901c61138c0500e211f40fb831117f23ee45d943118086205c3b241f78c4a11f47c78529044e000c60281710072036c0fa80430eca057c0b9811d03ee2f4c3b98595077e16342c28f13189d07d63b8876f17d61d2c5fd417188fa18943278681115a035403a8bee80e311f4312801d044e1dcc3b8876d0c8a22443278681115e22b445a885f01aa0d5c7c7843300ea14a4256874103ea07cc18886c717662fd40b8867d00e22e2401f8f4717412246322847d0c4a1dcc2ca8771077e16342c2876d11521874789864b0d0222bc45a885f06ae3e3c448852906221d02454c47d0c4a1dc43b68beb211e22bc42f8f8f0a521ce2448cbfb177e010c0b88764901f1dcc2ca83bf0b1a161460f8f13181d1f7e60287df0cea224400188a901b6089c5f78b81101e188c626480f802e11dc84788c7116a057c1ab880f20fe015c5d54891915215044484b81980a19d45dd8b81178b05cc5ea4bbba8461db431086231736318414684db23312e0611387df0cea2fbc23b8fd9211d22a640b8477008a089c45488b7a0ae01c2454c0191771224632387710eda1ce240bc171177120462768c628fbf09445bb9423044e1db43ef881117d630a4021828f23321c0c26d8c23171a11fc84148118fbe301432387730b2a0efc2c683b70b0a0eec789835118922f6c16887010bfe205c4088c4e902f1dbc8d98bfc90230c944cb47df844e301461294230b1a191c2c287730b2a0efc78986210c96313c5f788b700e91d2e2b0866f0eb5000e0018c048cfb005c31091948c1b12fc219400384a6094411380030cea18345f98bcb0086197403a816b102a0d5c3a58c17003a01c4235941f11520ba43ef867d229a081c62d86111f92205a3efc00700722eec7f88f748e97089c1298bf300ea20541ab816b0cfa3d5c17488a88cfb094c5f98043044e0a340358b968c1b000c30687de80d7005c035460d8c9e19d411382cd1022182c33e847f08fa11dc3068621113e0c9403a881311221d2c3c68b8118221c2c6104b819eae0ba4454816b1791227e5f68be917d62f6c5fa4811915a22cc45a80d510860d5c03a8bc500820c9c0b583710eca0ba47ab8be88fbf000c33a83bb076e0d3c16887df178a2fdc19386f5287e2ff23efc043102211f423b8c25182a312c33594228ceb09445bb400384a60eec1db834f04a2089c3b8876f000619d49708b808ceb2fbc33a866f189d1d9623e90808ceb010c3b987710ede508c30e861f0cea311444f87df0ec9227e8e78bcc8fbf1dc42c6876f0b261d742b34675988a11f460a400384a60eec1db834f04a2089c33a9423287a31e43b8876f00061d745c04003913e000c3ef489f8ee21dbc3ae8bcc80070c8c0b58003113e3eb461340038ee21dbc40988150fda0d5c00180710a9e00743b28c1e8fbf1dc43b7942c8ceb094463c825307760edc1a782270ede192c33a8bf316da2f145f58bfb08ee1f7c3ee8f0d1f4a115a3efc16b08ee000233ac25104a6089c33a866918ba2e045e68c2f08ee3eb40b587de8ceb094c1dd83b7069e19d42c685930aca50baa21c6210cf95106622847716ed50fe3b6876f16422c9c3d48b28a87b2ddc6128471182950ee60a8479186950e62b2875ea86f06c449f4aa38fd6269249fce07127e268c0e78926943f287c551543581a60262a19d43308e611e46075433984611bc6085431984a11bc60a542f8ede1d7aa16c75d17f550ae3008f44a85319ac372542782f23d32a12c6110eb5508e3b987710c8e1872a10c6510ca62faa8cdcc49233630d2a0fcc27182e11c45bd424580a600bc1228084a83b190c726541b8f5643da7acc62508de3d62a0cc3d9035540162dc90050a95505e1848f68841f194c1074d5598fe08e41198d54a82b03b434c92fca69b0fc42e78ef29f0f178420181c6917f0c2c9a6483f907e3e1a21bc437117d416e02780829e4b0a348254de3851a416a32fc65f1e4934966d18de305eb0bd469241f1805207c2a09ce3b03ba49d29cad39521ed50462c885830a85218e2ee90d0886f218c21b540f8b72150aa06c19f1d2a17caa05c3db0f053e5e32a8f96a81316742e4910b1fbe17caa03c12907ee0a0a726c5b11c9950162d785f11d26397a7c6d2f31f1a06f2864c2dd06f24322a01c40d0bce408c0e3813324d150062d18928a7ff1aec3d78780a7fb0f6c3de8254a0e3199423046af8d5e41c29fdc6c10e621e229fcc0c71cb1237e87a872711bd46461e681a0919701648c8474d91961d328a2c5bd22893d860ca8f60a79b0f1c9e653e983a64fa29fbc3d925f14a4607d9290a45f09bc91750b787fa42da905c5b1241545fe1e6917e901f013440750bf87ea42fa978c19506124bc4649526387be49dc931831aa7eb110480e801295ff0fe457f53ed878e4fb286fc5cd21be17d2581c3f307de0fb458153bfa77e276c9f9cca308f232ca9f8c3d30ef54fbe1e881a2a79b0f449e653ed9ce2068a82ec0f920b92a862e685cf0b922a829f5c5cd0b9e251273fce7f220d4fa61f891ea8e5f01747a747218e5e1c829f3d10712c94f960068007016d4f8e6ca85f6a7c319cc30e53dfa68a06c291ec4db24794f761a68562a437486c22553c1a77e4f029edc5cd1de54f0665193c119654f662c885830a8d4f5e1f08788a72b4e5447850dfa1be22629eaceef0729) (ReplayFast.packedGroup 6 0x3a1c43d47e3986e316c25c852d15911396102804d004e010426e803d000241243f184e5186d1f8e31586510cfe22bc42f8da90c1a2e3a102c04d008200f400087710eda081461c86410dce30dc3288ec10a5214b439c8c3c8dcf1dcc3b888bd15890816102804d01ce357c0208453007a00043738677092a2b0c2968c4c8dcf01340738d5f00821374229803d00021b9c3f1852d1586125444f80010ee61dc414a8641117a2e5a373c00109762b242968c6110221b9c62d487b8ca23bd23f1c00118c20a545cd44e589722b2a026c04d0082137443d84e511522e3c000803911821f8c61c48c180024472454c00100820a544548c38917b1a1c30e48a980821374229803d00021db4824828d0c7612645638ac10d462aaa272c87b009a00e402084dd000213945c7828d03fe3db4448c1050179139643d8041009a224461c84bf09c91836011860c912300045bc487b809a139425c84bb112221ea44fc63b000241245cc48918072000431d9049000244745cc487b90f61d9e020845309291d061468f6c8cf71464833910a89cb000402084dd159501360208bb7009a092626e80011595013600084b909762ef414a8b868097000433d4041807a012c27288910e8230546028c4f008208ec1188b7717de19c41248ff5189613e45d54041980a313c5af86230ca2114c3b887670b1a1dbc2c98fd7115e22b445a885f01aa3c341ab831100822ee45bb88bd009a3eb47fb865f17920c7c2a791d689e713cc42548898eda30347db8c088fc712fc56540418ca200747c78041233e10cc28c85d1094616944444073800216542c685850b261c0c03944e580961c242298c45189e19440c88c4d182a311401e87e309ca227c5dc88a916ed22f64678bee915300f400085850eda164c84383092136150c62688a904662fbc1618fe291532b1c56187271569227e60a803d000216142c9802f0116150c62684e517723f04184817f26dd139631284e48fc730546228625007a00042c285930936022c2a18c4d0cf613945dc467b805e0c240bf934f0239012e3848453009621ec62287e30935196e01e867a89cb40cc7dc407398924124272404b8cb61c24229803d000230546228c050c4a01cc33d8bef115e22b442f8f0d00962f2402e889f158a08ec1228b76913f00f4000849b26ee05e45dc8fb911233134102c645040921ee01e89ac80e7013403947e3805e3054312865b007a16142c9808b0a86313433d88af115a217c786831100962ee45e48309284d1f7e01c90768e771c3c3e346fb8ee61dc430e4075845e01d2272c4bf1725081600087710eda421c6af8738807b081423584e51d8e00f4a1e44e58e760004272904b051a1bea272c73b09ba00042ca85850e06378c27244dd800216542c284df052a137237dc0010b2a16143ef904b09be1bec27247df8b2a161435f870909c51cee39d8205007a5104613473b807a08145bb847718491ca68e88a1e854f45e448589a303b2249a102c03d000200bc39482a7106a0814a188c26840b00f40008729106a00bc15382050c8207fc1db873b009e163402881cb0b2a161414684e50fbe11bc62b8bad17962e5c25f904f17ad1f7ea188c168e531cec027803d08d61f7c3f1887b0e521bc4448846d175213e461d4891974a13e460d487b84a63b1a394d4330e511f8e3ef803d0fc618ec3239433184d1f8e01e871b18521cec0298beb009e2e9c3ef8c23005e11ac00085950b0a080c139828d09c62e3476384bd011a50cc6078c27004640543788707014e30bc6158c310fc60a7434788c11f2d1f7e2358001011200f443d87df0e12309a3efc73b00a200f45e3805317d600041db83bb0fbe0d6c1188323069e253243dc73b02be0ba402880530e821f7c5f78bc9064608c441f47df807a11ac2c285932862301483d808b236d1d063848c448e7700bc235800101091ca660b846d186d19ae6128c4508e6466a01ec46b000200f46cd8b7684a700042ca858511923c94271403d8e4a1cec235847f04a61d0411d8233007a3af45f4403d88a600043b98595077e16342c2803d2096191c41a94231d8e41ec139860b1e260ba433584ad0a52227c5f38bfb17ee41f47d48bf9117a1c3c3944741982a508c3358c4b2846192c000874128861d2e4648c488e833b1c2568001209609cc45788b91f5200043a088c918711d065ed8c4884a71cec22987730b2a0efc2c685850c3e19e4310860b1e26227c1298c110e063062129c001076e0eec41a825306160d446028ab9189d1cee392847d08d62ddc0008d9a8e4b3114340c63b02e10106020816b0ec919f624f84648ceb00746d4460b8ee61dc49f0424f91721c9435240018482093c00044578ee21dbc970431188de3ee2129c6210c46318461e8bdb185907de3b9876f285107d63fe819e83231dc43b681908327016c068419186161cea000c00104a631120b8c7730ee24c0a000c0010ce901c62568003806a0a347a340018fbe30140018123044e1d9c0388651008a11dc000801d0c4a3d6446388af115a22d40b9885f01aa3c347c7843308ae169428c84a30ba205c443d87d50ab201d45e741718322064c3e7400188ee182c23b88b506ae2f440b9800080e31f7c60a8c050006089c312847d02e201c442f88af0d02423ca108edf17f501c61138003180a05c423e862500e2)))) (q (q (q (ReplayFast.packedGroup 6 0x301411d8c4d184a2e543118017178a231a025cc050006012c2468c450002000c41a804b091e0ec41dd8317021a2ddc11d8bc513cd012e0008003106a0ec41dd8317021a00f43b684d101121c24622804b158a2d1411d933b0e162e0a025cc0b0e162222021c3d51ce646ba011c023000600043a540418b1a1614a1540238006140c12980011e4a16542c685850b2626cc25e8b92803b31942768c3080070104281802300c601d43408003093e3af2001c04d00ea1a0401180630082140c26e803d0006305c5f9801d0c5612e4021843310ba21943f0806f045e301c0c88c5b00e631640388659009501ce3b686f5136a1ddc62f4071975a13c462c404b982e18ac281805b0096316434787c70e1e3174337867c80970adc0fb4003809a008c020850309ba00f400087730ede18840258be90466469c03988ad0532035403884bd171641240018611174a41e42a540718082140c124404b80820134011803d0cea217c45791a717dd008e02580230d022dc412c8273181e18ec020850309ba00f40008641209230a45c6862b0972183443088bb0ee61dc47d482051855012e0118c250096013662480410a061f8a025c04d16ee311460a80550002012c46a8c4a8097010425c862117de010428184dd0002194c02582311595012e020803d009640cc38c404b807a009c819803d086214a4602804b17710136020803d00e22dec5b7864d014e2d840268e78814f010428184dd000613c45b14071982a01c43228c45008212e43268621007a31340538431009b217c02640a789721934310868f007a485412788ae80e33114017800104060a340178001040609cc3108041007a01c45c584bd242a22c47d44071805e000410182730c9a1884020803d09723ea445c804d915e40b2020c023186a01c402680a7184e01045bd40a78d022dc424986ef014e30aa026c071186a0134011803d0ee61dc41078c0f184e18ac31d821104ae06445da8c2d1f72217430e864b0cc2198c6158c2f0d1e1cea108c02300020edc1dd8c010422198c3338c2f17d60d441178ab8842318ec37d420f80e21c92045c051239101d60118c2480e708cc021820e80e301c461a86f7189501c661a8071048a090c326804d16ee022c42f8211009a1884011803d180a08ec33f88ad01aa01cc60e86450c16203c03a8be880e700f400e8be3189a19140394211986a0134038824316ee0004602876d04762b343bb870b18a9022e3268621007a40f2038c245048619340268621007a000418488af115a217c06a8191011601c45b78b7f0c1a3ee45b0821116c901c60c8885f009a188401e800100e241e45f48bf90c1a3ee45c48bb304230a34a0b4071809a1b2442f807103221934310803d09ca196c119804309ce084418f83108cb72fa45d0860d00b63d245c440718c4200f41de83b705320af42738be90c1a00745c4807117c513963108bf909ca0a6427344e5983a2ebc306805b1e922e6a188c2990c9a1a3c22b885f0c420c4438788a48623307c5d8860d00b63d245ce4309809a188432d4245848619340268621004600f46078b71048a40cc01e80010c1a2e3414688bf1ed230b41848fb91769091600e864d0c4200f4600823b1dea22bc45a885f06ae18345f18b8d095a000c5d3803f17a605cc3b242438046010461240a7805e1b2401e8001077a0edc122929317d62e9c15e829d12e901060008040811700042c685930ce63a6c030824306824672026c703189101062448d9a8047000402084dd009a1394363865f186e18940458c3d0c82008c0538b8f1ed219b41848bb70622217c45786510cb519b6000803504063da41d883bb180615ec11d8b7311221d02053c04109ba1394363865f186e190461c8651007a1894819860c804709cc27280410d8e197c61b8625007a30e40118c3b0d1e0a345c784bf0d4e1832011c6c70082008c1468b8e80471b1c0208c3904e6139432f8c370c4a0134229803d00021dcc3b78023097e1834430866d0fca2fb41198b730dce029c5d4408b8c4a00f400087730ede1914320904918722e3c25f860d10c222ec37282731f5230ec3368bed046608c404546e58c8a00041019123005e300c11d8b7281172dcc0458c028cbf010426e86410c761b1c272804109ba00f400087730ee230e43788c3b0cae1a3c30e86630cce30fc5f6865f1bc62e3a32fc62b0ede12fc306885d1e1a1f1c32f8747169d1b1e36386f10dca1b1c026804109ba114c00087730ede19b43b384ef1022000c5c482330dce2d82408c001077a0edc5d08b8504620a345d18f6925e202f23b3cb97006a0a347a384ef17591b9662284e5007a1d9a336c2b10cda1b923f1c4dd0c811d9e32890368d8f13b462540a7811a029a272c041182213943638c170c761dcc3b882048c831dcc3b686408dcf00bc027849501091b1e0208c11009a00042c683b709da13bc60d8ba511a62fa4118823317fe2dbc01788a726f646ea2a5c6e518350136020804d09ba1dcc3b6854b18321906320828f0d8d152e020804d1822137401e80010eda152c5638ac10d4612f4555828d1715152e3b3804d008218ec60887730ee2187433084e589da306a102c6610c390136026863b007a0004373404d840a013401380e70082137401e80010b0a164c27286450a961f8c3288811187a14b476048119b52) (ReplayFast.packedGroup 6 0xea41a74b9b85ae4d9a5ccc6a917321e842bf858b1d3a0eb434d4b9987520ed474e85830d3514f691b853c972f1d4c5af4b9586ba4db25c9c6df0f452e3e10a8ed2971b141c49d40b9801a001c05c4b8ba35a06f25c4c2dd06f20c5a5c3c7690b4e2122560cac10fe51abe1e38e4284df09bc3574b8582560a0a5c1ce491df11f4e3e9879e96df0f642db8d4116de10725c0ce4f25da481a5bfc5c90e8d2de63a9874f0c392dce720807096e31dac27484ed109223ac3c74b6f9f0e237c9094b65879243a420d4b638f562292559c7ab15652d867ef853296bf178c3cd4b47a63e06f25a2c7f51c964bcc734877a95870f843c24ac19c8e3be255bd3f91df12ace1f991e6955316dc89246458b5203cc3224a558cc61c7c30e48df811e00cc728483f9c9e0ea40d848098b6a17841f3841d1a8245f447481c7011e39423e9c6691dda3a72035c05b08c500fe01f806a8e8f16742fa46ffa5e647b48d1469383a61d1a341c43d0162137a335c5190b92155a328c5dd1ffd18c62e78d950be511f63b08c8d0eb511de01b923d08a2190c3c443bd8d263ca21ddc4650c2e12aa1d8c5a10b9a1f4a13bc51903db169c46f40d58062112a027c8d90083239c85b401b935a006c560804f00822b0400d8c0500022f8411b8ebd0cee309432894410cd6035440588af288503566128677288200045f085950b1a16142c981ed1ff62e4a027cebd2861006e5608677008231540008ac3009e09843418a5517de301400d8b7700020ef42ca83b10b1a16141dd859308fa2f846268c150c863de437f900106262ee4624829717260bbc13b8aa88037000433b826116ee00041dd83b10e460c54561847717c2309400d8ab70c622acc4048fcb01aa3eb45e44683958219dc0208001009e09845618ac4809f31540208ac1168a26b416882cd058e1c2c38083b10b1a0edc2c2943b006218045ea804f1c9e24fc0d8841d12163de441f8083035e03dc8b087ca809f16142c6860100620ec41db804f0d06242c0e38f49286d1a0e2ca83b10b0a10749e58682968b3154385804115822d144d64ac380022d1c5618bde968f000411b823117b92d16a1d8031168a242c7bc8085107f00042c6859300aa013c2b2883f1a012d16018928d01112b2e1ae9352959342842b244578b1a1dbc2c9845728712b1e39e833d0a892b0e11b822d17cd20fe6028bd5046e2adc5f78c25179205a4191883e958331543838c44956f30141788c4c95670eec1db8351180a2fbc627822915652ad623a89ac82e318e40b84a6386ca298a020cc550e160102555c001046608e45ee404198aa10940204a5596ee11fc61a4a1f8b5e4fb2341c5850b261a0a4bac7710ede198c3ad492788ee26b2485c02d00a205e404148d588f626b23a3c36b0e8d233e28e8542833f03b40cf48c787720eb418948c193ce2adc1b58abc917f002c7bb48bd969e1eac59648bb917622f466c84b919a522f625e84bf1be922ee70c8ce3097637f245cc369072922de1f88282916b42dc7228ef891630f0c9a648ad8aa2212a279c40902760de483743a18ba61dac28c859d0be2226447388850f221e3c2aa83a109e51ffe6bf87ff1ae91d962d08764915340bc44d48a587862292219ce4711ce38e4219941a914b0dac20c489f87922312038c3c700e1224620587a09113179c43248178802205a43dc3751da521963d98ee890c31e9c883485d87a24bf240bc37520dd12062408d5c902340ac1e0480f880a1e723ffc4f919e91f960ed92fc8fa71f4c3be47e389e235e23f0c4bb19d112be28c80ed095e212a3efc7ab279d1f1e762879e8eef0fc4990477386b641ba3b3d15d23151d961e48f008e97168c3404747a7d239248c7474188ee32820bbd2fd01da05da39dc1d70cfe4fa2392c1d726991c6677784188dcf141c2fb46e581e63472340c1db0d011b1e33f8ef88d4f1aec88446818be63a548bf467f8ffe17ca33ec375084d19d677c84a3018e141c72c465b8b860f9c88482550cb519b61f286bd0f0519861f290c68cbf0fbc20a465b8d7a4822322d35521b614ca320c263018e4452306c7bd0d7a44ba305c7bd112d163e1f381b28a9710448b144e78bca4e62272c3c925751376283889c89a30ff486f448d83be3c02240cc890456359a238c6f7017d10ce09187450ad110c635190a28673226c72590f486671734a0d431183b603b4a0643099dc217c212cc58f0c05095e2ee856484a7100c84442498bc216dc30142458b6a4402121c40d22c508462bf841c841f178c2cc42059ae635dc2388c8483ef173c1fb93e2832311f465340a79cfe462a03ac40d038d01ce1eb82dd06ea433a038c3f3083101be1ea87f51c964af48d1404d8e46039c944404581364a648d7403d86720cca011c51d1ada434200cc17d25a1005e39a90c8800715148718546800300040118c34800300f40008e530031000600b8001000620d402687230046412c01e8019243e01ba00cc001002e421c5dc8003106a0c2c602803d1d8e123c246848116ee31146128817003208ec02288b680df1db43b7843914aa2d0c5a38b450b9a1e9ca02404d8002000c41a80170616421c3b883b10eda0eec74c40178002000c32385850b26005c3ef8547009741ec2878ee4802f000c025907b091a3114001804b20f6123c5bb800300963b94269907b0902)) (q (ReplayFast.packedGroup 6 0x31c3698e588eff1dfc77d4bcd87ba07cc16e8bcc8f7f17843df4f998b6614448f44f9787260d52721c3f3078a390c85b4e65a046179c208876f032e1edc16791f527ee3e0494d82b91f5639927c4c5a11f113e3e28386d30fbd3e268838e930dcd0ca61ff876b031e391c473832910893dde16e837723fd3ca63d786608f4319bc79443af8bc60ea41d787a1230a2fb2398c5e30a3a16ec3b687811d3a1cc41d483af17da460c3d04c9b8816326a7bac64308913da635a940a9eb316ec77b87809e5311a476f805b1e713c661e381cf025e17545c54f17839e0fc49f64f13839e3be2786c82122192e6636b8b988acf14742f385669deb1d5c5c948df8806179446f82529ce706b405580b11ffa39ca0e5c5e522ee072a058c0ab0162004a777c1af0752458a776c8eb10d64dc444a4ee19e72346c02d809724d2034229acf170a69148628785209d83023c0c192a90056004a41fc5e50a3a16f40ca81c51c9e20fc8bb83b71f9d30f62e78c3c8d531ebc88490950d523bdc75ac6db172d3a662f2825308063a1489d88df91be071a743c5c30a3a1cd4089854689bb172c26e4e8388221d5c9614e7fa5063a4273dc525028e03f48074e7987c606aa739d2a903850cc6206926903850c8619083308a8315046b94e718b421eb42fa47d38b761f4a104c20924f918fe1ec8403170111de1f385c308ee163c01d903b08a218fc60e4e698f561062732c4110bce4a0ca0c4e5b9f063a1489d88df2045395e131882c839b07348f54e53a24e13c48da4e458b66144430047bf8b6a1efc3014bf9a04642445fc47b1a27a1ec426a4bbd9c961fd49798bbd1cbd39062ee8f7e9c6b042c00984450a8937ae00d85989bc711842318611000e11326e5c44d119d37263da8aa89b6f1594337831c9b3b16d46ce4dad8896112400390609b531c9c78c4d9d8f76180a6cac613095535fe3c5831f1afd020e01880550105307e60f844a978b07645e24d91888245ca6bfc75f0e92362a644c2dd06f244a2022c43919121c8c91094110d3a011477f4d758e461df434e92209adb1f6c3bb4d678a263dc26b2c3c9231d35862db86009abf16cc75a4d5d864636ea6adc4a7021535563ed930e9a3717948684d0187ae3c8a5adcb5b1a02309e3d68c269a032d6c653cca7167d33d693481ca99d34d0439a925c994f1e9c5a04ca185ba43bc18d83772119324e35e87af2211148621c85b9020e45142c890070a42147c35b80ab238e3236343849e991316e49448e5f01ce238c96b90068af343d40f688e30af221bc3a3436199120d841b28b14991327f41ae8a0898ff0fbc7794c7987ce4eea63bc69d0f4a44220acc3c517a9021e0ac8086813309b404c4c6598ca32741158d9898cb08a41178c90822f004c08b811d01524df2631c3e3036131861d98e7a98bf0754a03404980923e2262ecf990f0916460b38591265d316e2bf81c698b31b4c3204c558a26181a627c3fd1cb531362db8f7098971c1c9ab4c45841644da61fcb831da130f677d8e491c692f861e18be0987708a46e44c399bd636dc1168d9c986f371c6d6822b197530d62d885130bfd30c62d090c521e909262db8f350e160922617c5dd1ee21c2c3014c2d8b621784905870b0c012d962d087ad16c930ae0b58c849853412c01c8548984f1eac4e443499d364f7210fc21f1fc21e6a1a2c349068a0f02612c01304da3cb482f82208f8b035c02387c4842308440e34c2385c644d21d3c263074d3086308844c983f001c2314c1d87ce4f42193c37d0ebd0566005800702b104c606b832702ca04c260dd17f1d2a2eaa60bc3f30b9a4d8a60ac3f1114930461e38f00981f178c60743a587ea0e920b3c5b902cd2eae0ed91f08d07170434146938f762eaa2d4c3c30d25067e2d4819e832311e40c84c0f82864d92606c5b122012e663d78b98811700b40454b93881e2e4a605c1d925fd21ee200887a919f16c4467401787c2005a319c5bf27f507c631981f0899f18dc7a943bd899e0ef2359c6b324692da60008b6897cb00045f24c098ce235821cbd04521650c861cb8320980f103c8a14c05a48e486a601c3df278930060eb939097ff075c8a94bfd83b2494a5fdc7a924090b861fe8e5682030b840804bf98bce4e7a5fbd22527712fd60008c9297df0f948704bed8bc62de43cf48658bc61f4e1ed84050f661f4c4324beb8f5e09525f4c5a115992f9e9418fb48e331c642fa4be384161b4c3a48dca97c30fc4924922297bf0d7416b82f897bb172c7794bdb8b9a45725ebc3c728252f561f987ab27b52f4e203835897a30f1c2d681a0979f10249884bbd8e462ef22c3c3c724e109662c382588c8b14643224b8f86ee2e3a5e6c315009a0c4a5e5c1cf00e12f262898f34978f177c8a44b6d845a2db25d6cbad073a3a0a5e2c3c71ce24bfa5dfc5bf27fd2ef60738e4c977717343c94bb98b4248b22c7c5c30b1d2ede2d087a727e1070636980c7038105be0e8935482cf143c91f415b82b632740b78c7682b7056c0b68d2682c305840b3816d1a35058663b816118f905ce0b981671a852ed685b8e4111b52ece2d990ca9763355463f8d650456356a5d7c12301e12eb687a8e6511492e9e0c785d9174d2eae2da91fb0a221aec8764ba99b16154c69e4ba7894621325d2c3cd03b24d6a5d1c50d0c0d2e866c88394973b) (ReplayFast.packedGroup 6 0x25ec85b89c6a1b724a45f889b8829724647c78922809b052c0269330987f0fb45d24193934a064c490c509135922c628489208327022ca0086c3032622c44c4419392822624361808b125230fc0c986c30bf2433e44d87f526aa26e261fd4010b9617dc44d88a10fea30fc3ed917f0a3a2b2c8448db7218f45ac4805089a50a265a77ac5e31de9417e6e38d7a9feb167452f4fb3a0be2a9273cc5a10b462942525c5a30b3a292a6e3c70b1b19064e0cb86bd0b760f9433087890f5e371c09e82c30325371e3858dc6995f2c746578b5288e31c2c2384de98b9a4e526dbc13d0bca36dc58b4dc7a2d62c426b7c44f0bf535a62d1859f14b12b763d78adc99e326e49aa892897ab0f1c5ea4cafa6aa299a631c89b11421f6c7fa44418882126a61fc7f51c96423c49589bb26aa262a5f8d35d13892e060cc9322930f00c401d818286c3168c1e38c7e85cf32bc0568012826f2fc4492890901d6261a045c1370116152c3618c930586045e4a08111934a271461f897a81ff3be44b94093893a125c31c8450811704dc2f1876f07c6065436185e9011614742de81110b322e041618e3f244a03fc20e8c6301a62b7408b80a9012612ac95b861b04d60d841c682e71ade33c41e0879909e235a428a845b1f652e0609b8b810115346e0698d8d19ee35ec3cb84f11b0d022e09b8c930d8a022c16189ab934a25044bd88b7818e2ffa0fbc5071369022e0458f83026d022e09b85e30d86048c649808b1c7e07dc95b86f51df907de36281f7116e25023d1c7a31b0e0fac14e82831265022e68d814f0ada0b0c75f8e79059a0e4404586b90ac20b344d58dc71bd232ec117895893571c2c3838e3f093a1f2c45d93bf135539e668d8e789ddb173c9c74b1186c20e346b446978d2e025c2554add9dfa2c441b0cadd06c12e061f185e308222e021b0c36116412b761b08adc82a305440a4801296233bf41c68d7095bb280c1b58b108d73479437a923a8d5b2c9c1b28a208adb104435686b916f22fb4374923a842f2de436b869a826f271c71f90cb1c7e42244d290c720ee1cac08883f30b9a15b4901810715ba10a42c780a9026e26cc77683330f261d1436491550ad2116477b8217244d15b671f9089218e15b474385cd0d8626cc60a885710de1b9a865c59f136515b61f181af0ad9432645a897aa18f269471f93bd0d8626cc1618f8f12f543161b1890083ef24e44cf898f0a0e07da85cc507136142ce2838906a13726844d390f513052b7656e9202982b26944a0890d182a2622848c5071365418e2c09062a11f262487a89b8a11b26e44e2872713112b768718adc88db11b44d650898bd21f0c83fc6c31b193c1e3e18d8c87730ee490c4ded85ba0d62657cf0700251b162d0859d13750ab61f98b62852f1b1473b82ad052d1d0626f90eb09c50bfe00082fe832332bc0c887411bd92bfe1f983fd15fd346e054907e99eb103467a4b1386ca0dac589457981de15e20c9c76d0bca147484f8d1b0e561664337875d1dee4a142548192a1070eec2cc50818886503a783cf2d1e0d41fe0579176a0fb02a409b4acb87862b2a09bc141026d41e62cf8b4e9ca3288c4528b1c907f05042b28055030515b68b585e51c7e0f8c0ca851d0b7a489407f8111107e2e048c0841d022e39441db805b0b3215b4255861b0c2e1d7283bc6bd1839419e1b58718828f17942068e4f038e051c934506183a224a282fca990e4e2a0a82bc1d7134904de09b8012a09f271c3d389c4a07b2a9c3d38aa4a077250481bc1d512191b0e16786c2a067141c4db502f809e43d2816c3fb018e21da361c6c320572694807c1d712813fde2e5850718611b0e16182cf0d863d264d28e5583be243241fc111107d329e6138ca68547082c15146c3a2c60ecc7fb810322ca04f4777854b07c645ac2f282cd0d860e2c73d913f1cc6041488f85810152004c02d856d264a0a3418d46c3a2ca04f47fb900f22ca45ac7fb854b0bd23bbc2f286c30f863a149b98f488d8717a48d986c31caa265a807ce7b020a3b0488f4e55938a26944bd89b91caa2622361c1970b863a148849095077a1b0c85c500783ba2692800d0a11efd0a8e36982a3216d3fde7fb8fff934a3fee0ee89289fef483c6adc92917a7076c48648c7a46e476a08ec00f000e0472404c7bb0cb51e6e16e84d584362f4a1ccc4d50c0d0c86206880883730fbc0948321037220147238745105221441cc879a8b2349bc0b3859127ca356a358c3c51e0109a62d18158842f1b0c358861c83f30ddc0f982dd2456231c10b81f904d2496a7fac3c905e6463a7f8c40d04ce0f8c0818211066249a47fe92f51c9d084609980f704213f8e1e681a29fc300c40c54fdf888a1522081c3e302053a4e3db9146851716842fb8e93220d0a16142828b07810e66364839886430fc41b28129037220144018e47105220ec42883209fb3144c3a14ed98ee23b627ebc4410a911a562d387270d293f3e35f80b5252d2e6e09183f517353f2e934933687330e64152464985ae0cba23ec64908f935d61b2924c8ef735d43bd4fc991ce477c3a28e472686048c1aa821921320b8c0584fa788221db40cb83db11121ecc90882b91f4e47927e0c2dd267d0d4e16e83529f7344ac10e805d20213ede3dc8aa890ef1b4c28388769f53170c3064fa58b9a141c72cc4a31df2))) (q (q (ReplayFast.packedGroup 6 0x7ac58c8b0f0b3e05640268ad4963301340f589a51e9229662cf85cb1f1e1b9c45087db15f60d861f7932083d7396c2e581eb06c21e948f28a1114b21d4c3a785a303e245bc6a6868116310d860f585cb1cb626947a4836099eb353456e4361960e0d8452c41eb9e9204443d28efd23ca02fc3a9874f03e245bc6a681ea8223167c2e58f490dce22644398cf52046044406080bf0d9226426cbc9a70516259228dc51b111d1e561fe86d30f2a13ec3a290f09adf226c3fa926c99eb179495b92850d9233d2188c0a5062135361f087330f05236e1e288da8a5f098c2974d1b861242da67ac0c11321044661c8f49212226943d281110b96432c641cef3078a25aa632d18b12bd30ee2e5828a95b349dc2c74039840e00e401a858e83d336d40f48ad88f33178c95b87570f3130e6167804c984725fc0638944982b2fbc4a04b0987f22c225cacb9512fd2fbe063897a97ab3be44bd467d880219f25dcc03108a12e5677c894496e7361c67b84f11af52c4635986c301012c261fe897096071d8c7f347a38dae1e8a4d5ca210f4e288a291c5230ad126462e590cc8f4710145f642f59d3a1e0c2dd916885e30bc417a479985760d52107c76f041d1e5e0b58d4a8ad715fc2b547218bc64ada374c6151d01148e291875c8d8700c401685448d67014402a90d08c9f16842d18a648c3f3af485083548293052461142df8022002c9b481ca845f187c16f8235045e364a30fcc651b6515ee61c857b046208dc6cb45979b46165c11b82291b7d165e6ee822d1b6115ee61d8dae895341d42b1443f9ed6321218bce4711322342180cd1d1b1214b46b942e78b42167c50942df98ca3262135c5a10b3e2c22026c6c30bd201343d291b31dfa085c35e866d19261cc43918057134a26e44cb8929172a262210bc9a503f71eb44e241f197322de430e86db16bd07ae37b8b1083d30f3c1e68a508327128c06391d8809b01344d24117818e3bb208ac5e5027a33d2080c49500621272045c5e3228d0136161804c80af19b45cc8eb522d901363618d8d00ae013408a810101161b0c2f487c303d239dc39685bf278e1b0c09e8bd50e8a15a48aa82e70d65045604594011356013483f85e900ae1f0c36193c7011650048b58b030b9617d444d87f5138e26e486f86d31232302c47e40578202013483f808b00ae50044d540578d7e0f748118f8300ae3d040fd81930d7104461f683ef12e1040608b87450d860454080808b28020b340f5804d0d86152c4a0811125ee2e645bc41178d860454080808b009a0b3408b81e9027a30544c84117809a1b0c2a58b5f12821b5c36d811122da19b208ac1170e8a0404166808b28021b0c08a81eb9a9a07ac8b581e883d72dcc0a5c363132d045e361810103d601342f4808b022e1f0c0a581e9928243244e3414b827a2fba08bc101022b1b0c2a587af022d04063618d8d009a052c9e3851d0bd21b0c5ec808b07ba1f0c10b81010eae1d3c3cc87530f2e43e40f481f116f209ac34d859707820b7c18080b902a60452180c3dd1fd60ee418093d883e307ec344843e822b4074135869b0b0612a49fa8115002507a62f485151a3504062f4808b009a052c9e387c3042e178c28e94010d863dfc2b68563024607a422c82cd20da040416e92b70dae1ba437681f10e4218720f8c1fb087d04069e385e917b20f740a98eb71d720e440cc934f020215ec18b924f0e460fac3838bb91906256a0f4c0d31d9e3af467b87a31ac5052e04594010d86052c3a28ab303e2271a0a5c6c31b1a07ac0459401009a17a46c581f10f861af46c281e9029645ac4d5414b8722052c6b59387216507a6235822703e61a2c0f48d591b06202c316864f20b107c60459401009a085c4d541eb8d8617a428a93a71af507a61748273044e07cc6ac81f103d607a46b9861f002a11426a6c95312ba3e3c4a44bd5a8022acc4e342e7827a418c8aa86bf0a1e4a942718bd505cd1ace73b87330d7e1acc22f82e72656034422780ad1d190b9e82e83dd1e060b9c1da8e6a8d671afc30e84650d66001c3798d6e97ab02b4068414ba802271c5ea94010295305628186c323ca50044948bd5138d2dce49489c716e60cca4c8c56920da30541aa8990982b0de44c8d0911a9a3704710832b132d142e4c8850b13253016337866309392fbe35e94010d86418c8aa856927ae11648b6826b0d361b2484887df138d2c5e22486431809064e3cb81928e6f1cdc840456d8a3a158c02f8f7e842f179481184110ada4da49958f3325da492c7969281012e085c35c43378b7e4eb20c9c6b316f101364d286c313120f0c02690db0326226c45087f50fb638ec56580e7132e30544a091cb06b6463a0c9c08b2802172c36185f4809b26240c990cf0a3a022c36181970bca436c026876d07ca16ec5f7859922b2438444d88a10fea1f6c71d917f1596422407390c7012e151c8b9813d09ce2c5c255872b090a19bc135875d066e061a870c5cb28021b0c37389b2809b436c4c490cf0a3a022ca0081930d86438444c889b114221cc3fa87db1c7645fc565908901ce431c060933109ce114c871804d1369438e2e584a30a0e13f2870c5cb0d861b9c4e2804d809a26ca86dc08b12512fbe86785bb0f5e2fba867c6c30116262449490db219e172ca0086c30dce26cc8ee89b926aa1fcc47382c30f5e) (ReplayFast.packedGroup 6 0x1b2431f8ab7152d1fe613c859f18722bbc00f8d690c7e167c3fc8b4e84f326cc00f82791152178c3d28ee90d9210143cf87530e8a3bf461c8431151621942e18c3904d6172c28386750be6226444d887310721fd418793a92316030447a891d12362e6c79c443192d619d44a08e65125210c44e2427984f2271a587ce4717292c2e8c580a5250d2976283874a8ceb173c33a427984f226ca3fccc59152915f613190aa84f322a43c5801f04f215f474c904e8f2b0ff43b5937e8afb3e944a04279921a22a43c587a5003e413c61c896b12520f6c71e8263231606343f987f90ffa391c4738873103e09e44a085e50b9a1dac25185070afa145c3ca427992520f4495f899726d610044ac842706ea09e40f189888c7f179431f4a5b8b46166c52d886514b918fe74c863f16952c063a38e9510b922a645489b295bb40e47d54ad78da6142477148a9a12222a256ac7b71df922a64548a8b15a330ec4e24a8b987225aa540cb0d220e2b5253dc5f911361fd453d4a7f92c622744cc4a7ba31622744954a73938a441c4b14a599392441c4b74a4992d627140538928946321dc4e349fb982a33f24fcca4923162b924f6cef9146122a628388a9003e27b44fc91091d3229644fd897a94b3034c61187031a2527e64f68c391152167c05e89f90b9a17dc44d87f513f628fe632891893f7167c2e689e90bed27e64f78cc693ef468448c49ef925a02944b749ed8f7a007a4f4c041113127362dd8d909323172c37348a9803e30e420288650b8602f42f187b30f3e1d3c77486690dae10fc8b786cb1efa339c71784bf1c01225644c887320420c3a0b2c165115107e61f181f890ef0ff443b484187e639a23efc59f1f1d1e8e1fb8f18810f05f4043478987c233a2373c59f0dcd1e161b58bac887f1edc3d1430f8a0e26420adc15b087d07c63d781f085ff0c3c17f43b987ba0ee23b9c4011a011cee2a78d7e82d305a461542ad83be0ab2389cc39137d1b2e3de8f688107121404146b1880e2e3a356c5d716e1093e314824e8d530fc45c544338b9a10ca340c1d517090ec63d383b08b1f08dc42045378baa1cea27dc23720a50e5e0ca839689cb0f9435e878889831674358440b87de0fc453e43af87de0fcc4bf426b8f5e2e641f080c522da16043c186b522de2de4933401f803e26ca0dcc7ad169904c61b583c30e31007e283801e8223441c4f6404d809a07542838a8a818b0f848b6878480af141c596404d8a0e281a00fc01f00ae1eac0268b0f003e1e9477e8057009a04447a489f914fa2c1c58083f10b3e04a43184057960a013600f81111e92013402b8ca700ae1eb45108aa50f4a3bf42f187ad164e1ab406381b880af1eac3d28057154e22f42cf80c480af015c28e85bb0e622e6435a83af03e218649c0405780ae4ef4062c5cf0d8d015e4f18a950b3e172c77e8a8706ca17cc02b8a990d52225c51686811505015e1f7889b11421fd43ed8c0b145a324c8fc8a76809b3d2400f804d00ae2d047d288bc80af2cb400f804d1e920444504859f0f4a3bf41fd85cf0c6217cc09488991c8e1392026c111151d007e7a480570816007c08880c5160e173c0268b0d05162b52062ca7b150229fc2e6828b009a29ca00fc40b003e167c583401f84d627a456883f10b9e102c7a485f711421f6c4528afd08162c1c00f8e871e922b4413589e90262102c1f885cf0bee226472381bd024a3004023889b10fe21ac6f487df0caa1dac0c784a310921c4c0628b0a84d7102c4fc41318816015c587401f8816007c2d1859f147d007e2a78f49081627a456883f100ae2c3c00f85cf0bee226444d88a11c8e1fd43ed81bd085e290200fc3f10b9e27dc4e6859f1bd217dc60088991136228472387f50fb606f471d93c31796035c0238131003e027c78240c58b3e0314365826b0982225434e809b183a163c39180e70a6d10be1e38e3b02ca463a205c05702223d242059079116a167c54a442d987227ea135c42f085a43ea02bcf4913d22b442e783f100ae13ec13585f71132228472387db037a048c4fc91f307e222945868d6506b62c0464d8afc89f7015c9cb840b93d22b440638c0080af102c583840b15a227a47a487af1dfa015c52c86c909f630f459144fb8c8227ba205c40b1e9227a456885cf0b3e17dc48688991c8e47cc2f18b01256e1d5c36483f10b9e167c2fb88991c8e06f40918873094613ec229856888173d244f4890d15a2173c2cf85f711421f6c1b083f1114a226472391f3037a048c0268ae30eae102c1ca877315b52b460888a9502222b4453e4ad387de2c62568c59f13d204447a48c3907de29dc1e28bdc94b32e643d78b5f172e1d3c5bc916f19e927ee6cb899e93d32c145968f490222167c2e585f71132391c77c8a8e80af1ebc02b8adc89cb3be4542411787f6045a188c59f0b3a28320f5c59f062104464d281eb02221eb4586811103d617a45ad89a507de04443d687a503d602fc5a686c90b96128c0268af904c64084416411182222c1c08881eb134a3d242e58b4d0b420f2463f411183d626947a4804d022229644f4859f0b961b9c45087db161a0f2414584e515ae2b4c1f98de916c639a4204814f0e8a1dcc56849e993d230ec4fd4b198d462d920f5c9a516321eac0f589c6963307ac4d2804d16322c1c7a48b4f1c86259a58ccf49134a)) (q (ReplayFast.packedGroup 6 0x7542b9439b970a01bc145882f07361a044448e5b0b3e2c8c340cae7147e2934240caf523150e6e41786e707362a3c1458157074704ac69e439b890220bc59c839b0dce2a3c2cf8113031e1a041d1859f0b92128c82085191661044e16e811324723d2c1bb878897171ebc6c646e7851620bc59b439b905e2e142cf828b073629345468ae70b9e462c3fa86e6967320bc5c2859f05162c8c5468ae71672173c7c4482f970a01bc145882f102201bc7328a48964717242fa889b1c9610ba51fcae71cb62ce42e58f88890312044d2806f1cca20be2cf828b059225044df85c90bea22647238bd489032e14037859f051626fc05e8b8b0b9217d444c889b0fea21fc7258b23220e462c49587b30902179c3e9811b026e24945e18cc3178214648d28530890301bc2cf828b137e17242fa889b0fea2c8c8c58e4b220e24ac3d983db275204ac5458c5f21ce34fc51f891d058a0cfc45f9047122a20bc24048898b3e0e6e2e4839a9023179c20892ed1f06408c0cb876f07b6222487382b910212e363d7866d1732479405f866922d9045e2838116971726fc48f8c1b13050cd619a8988970b0b3c4d24af58fea2bd219ad17f1251067e0c6851925fa067c076833496272c4c1ca4b8184da302423e41f98cd211f2037c06f138d07ce16e837703e60c4c98d90d280df01bc0fc81df0b3e47dc45087db07e64c844b5488d85b622320fcc06f03be167c14581f9137e2acc5b8c749132d07e65c08b7100de0a2c4df81df0b3e47dc45087db15221db45c2894103f248744ac4b85a78e077c2cf91f711361fd44dc8c0b12512e0603789c503be167c8fb8d5511411b9e44d86e696e301bc4c481df0b9a0ab442b886f0dcd2276574889d167d0e6e6b785f480df269403789c6866b14c41cd91a480df0cd40374a7f81de502219aca7f0b3e0a2c4df8a911f522dc401ece850b860f6492a809127a64d1463c913b0eda0a2c4df81950f7a42548b8803d080640449fb83c1066a491201ec7bd02aa00f48e98d5296e329fc3de8d8c94ff0b3c28385cd0b3e29fc2f84b658e9243ca58cd0b712f529fe44d8e4b138a441c4b5406f80de17b42838b63059e167c2e685f5113624a43fa85cd0e96462c4b08a7f0c1625a253fc87f0fea167c28c80ed033e45d425a853080df0b3c037807383b62c62037c2cf0b9a167c2fa889b1c9601cc037891714f7441c495406f8fea01bc8c5896c80e72d8c2cf85cd0bea226447390ad059e167c2fa889b0fea29fc53d8b23122e01cc4b64b63851626fa0bac1d502e92d7e9d98b20969f141c68d4a9f83aa2a7a5a6c15723aa34f258cca3b09ba2992548c3ff0d012a2e1fd86808e9b1b4c53e473190a24c82127c70f049e1d32216c3f11ae905961e385a30b9e0fc42fa871902ca0a0a145c01f1365013e2dd91870e61007e00f804f15221e9404591b0809f2434283828b085a007c9a4804f1516077c568404f809e2692145c5070515210628b884a85170a2c61c859f1632271c0ef85cd0bee22843ed896b078a2104594c365132d2bb61e283c312c10a2e283842d003e0a2c0a38c390bda45f44b58aed09ba2722576c5cd113a2712145d09115da10b400f828b1d322692145cc3916520a2c16489a88517173414582c9167d2ca61648ae895db30e400f859f05922bb2591c917216a258258cd16b08592bd644d899095db2d045ed926c885b10b44864a97859228224f9c9f323162752216c42d0f4a007c0458a9695bf2bec3d58ae8952f10b454891b090d7226c4359102885b2504216801f0b3e3bd462f899694e71ddc4d248a987e64c8210ac21504c110be9f389a6885b1fe454b89410a0e17a45488bd91132391c2e78efb085e065461c859f003e10b42e183e71d0a49540488a7311522ca455bc4071e4522a645087db11522d02539cc3907fe173c64189a4885b226c7258c3914b22a4444c8e470b9e3bec4739343236a449c8ef812301821b243a288a10fb6226c7258c39003e10b453993851e7e21041b78958885f17a4394842f152f4fac373442f8bd230e4394889b0fea4ea42f48729003e2a5c44d87f511421f6c44c8e471c7210bc163839506de28d254bc5e90e522a4444d87f5187249b2548c2c9003d29d61f98aa694bb1db40ca83e7080e0b741e0826d1d96170c10d8219275a45b456c92770d6a3282454c1d507e2394241cca91113a29d2129c7a50b3e094c44b883914ce296c8c58aed18162bd241cc7ab15d2293c41c8b3084a7167c4548a6704a6296e3fa889b1183141c2f948a98f56293c52e8b1490ef0e4c6b8886591820db47b248398a0e07aa13cd0b523162b6a129d0b523162b7a027c5e31d25007e00f804f04f2356c73282528ff307544a042a187ea0a82027c04f1365196e5c08012809f013c4bd463f925a1e9c495404f84f2007c02782531d32356a2f6c1db1251094e81d8278807b1ef48e891091d0a196c048800d032a0f6c3b6840105a2109c9d592eb0dfa00f49ce404f803e013c12980c122d630e482782d10bda266c4b78a5912ba0fd41318c4511b1013e0278a23009e278c02789ab2059013e13c81d5154e09e40ea903d1872013a2f6c0c110ed013e55281d514ee013c8834573928624c45c6889c8adf07549d7427992f622a43d2801f04f215cc2cd856f0b3e16842f687f90f16178c774886514b6) (ReplayFast.packedGroup 6 0x3d641d486db0f3a198c38646cd9dee4c52360c3ab17390b8e17180fb21b919e69898bca847f1ebc5cc8271047d12c62ed8e58895f0ff489c432f9f4e408a194c4e109c61114253801285cb1b0419b42db84c60d848d586e280730f9c2e1910f00710a6e6db916484ff2e648ed91470afe048213cc01302162732135c2d70ed642fc423878d10760cba0f8c263106e20cc40f885304fe31dc46d404f97321ebc02781f117da2de43958f30847f2e643d78f591dee1ad4172916e847b12bc77c41f997321db42dd92510e39079e0cb90230822479405f8f9d03f103163d78eb504d5028e5cc87af018a3dbc3aa8278813f1ad439f406d85ae0d7488b4005878e176c1f9876b083617b4428885310aa12c45e88e4711ce206404f80a3268606fc89391df01ae011c3e286d10d9a0a6c14e87cf000a1f743e683290e2a223c16d81e706d208fc11e867900d91bfe1c28e368dcf0b7498b46d7839e4d1c78946cb9e1a131207cc0f90212004a027c51d009d0b9691b82e48d8f1d2450146998a0a2e9a33dc6a30cf6441a340c6d3018e395a32fc2630bb6197a33dd22911c117462e8914a8cbf1b4c0638c4e8a8f154450d44158b62151a1d2c3a510a20fbc20a45f387aa2d1220ac363082917b61f992748bd70eb413692548b7b1cb48b74573a54e43da29ec3d1161514de1ae87a2896316b49e1448187262adc1c844319446286c39d8a0287f31cf46c7439b81ae1bfa0dcc1b916590cd619a91e4854320f415040ff86da03fc85a40c58f5e2e6406282718c2209c2153d3d3268a055213cc751246e45bc6a642718db614f20f5c5cd07f21d240f5857123cd07d601e8a9483d742b40968b64833f23b43ea8e6c812326cc01ec28b007a1e9404882a70902067c28389bf068e167c29b8940833f12041538091007a0a2c5cc81df0f4a067c05f91e525361b6c4df85c903d607d41f0916d0f061ad48b7923704e107d60ef859f1182226c45087f50fb609e40fa8a3b0736290a0f5c0bf0db62e6435e866d171a3d64218419f83be1e942e589bf033e12c444b85070b3e14dc5168a7703d62a62258c5cb0b3e141c29b8a2d0e962a0a0cfcb990cc219b42dd8723033e45b497b86db0a7a2d320cfc507033d1206153803d0f4a1204884869d01221eac0ef828b16ae4dc428385c90b3e21ac2f94481854e00f404887ab0f4a167c1458a6716ae172428381df0be61d2c44d8b1d0fea225c6058b5287370dac24042a7807a024414582a70962141c3d280bf0d921eb40ef859f16aa17241cd44af9c9212061e2865e854f0244613803c81ff03ac34c4091812203fc153803d0f4a47943a280bf0d92179c0cb876f051612040ed85eb20463e0c060869702462cdc18788750faa485c2ac85170b32293c2de8b308903024407f803d0f4a02fc364859f0b96141c1cdc8950be50a9e73285ed054d0cd63b08271817e1b5c94d91e50822065c3b787170e3e19b413883c0854f0e6c5b18e65007a1e9405f86db0dae4a6c8f28411032e0a2c19a83d708fa0b3c138c2711f3a0a9a19ac59f0b92141c2f9889b0fea0cd21cdcb631cca00f43d291e5017e1b6c36b85e70ea248dc1cd87d322de1b2c6a684318e4612021cdc03d0f4a02fc364929b059e10c44bd40ff812200f43d2859f051612bc4df93890b9212c402b80ff0be60e6c8a3857f0cc2226c3fa857307ce47321cdc157073634f207fc28b095e26fc2e493890b3e015c2f988991c8e03fc49c44b1895e085c01e44af8ff20b244a084af0b3e141c31883fb12f512be14589bf025625021cdc12d02562a121c7c5070d8d0dee1ed8e930afe15ca0facafd216a2902076c35105c60552048c0ed007a1e9482781f5073646c41f385c3032a1db420193f706f64c0463c92551d0a0e3c80880911f410e6e3fc89c7051626fc2cf894102560ffc129c5070c6107d62f689c7051600f4076904f0b9a26fc129803d0b9a1dac82780bd03ea182c4b58e3d172224a42cf918b0fe61fdc3fa8881113617cc25789b883eb1734494859f14b609e2076c03d0f4a0e6c35e910901da076c1678a4e81db0a2c01e89bf07361e9433085bb0cda1c8c35e9109059e07d45298b3501da141ca0441f58b92167c3b58a4f16620634076867b2812442c25881f51105120649489b90c8a26220cfc5c90b3e17cc0cf8a5f14fe290a0cfc89b10fe1fd444c90b5033e2c6a1cdc03d0bd20b3c5ad406f8b9217d201ec06f09020e6c72d803d03be167c14589bf0b9217d444c8e4727d225022b9cb990f5e231c35a8e9c8adf141c392439b807a0e6c0ef850715a10e6e1cd803d05162bdc2b7859f03be17242fa88a10fb6226c72581df150248741638aac8adf167c0ef85c90bea22843ed8ed115f11206494803d0ade0a2c2408bab11361fd40ef918b12d512060ef848115ed15be037803d0736077c5c5439b858627142cf828b007a26fc2e481df0bea22843ed82cd072a3b441b78ab0854f491479c40738bce104493c9022809b002400380af15b100f603785e9170a0e6c01e804d00e6396c1534073873600f41458b85009a26fc28385c9113901360378e65051601bc4088072807b0e6c5c2803d0ade273c742809b0516075454685c900de1ebc884869d009a167c43585f08adf0a2c1cd81d5170a00f454685c9009a20e201ec1d50ade00f41458a9f0b92))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1fca31fcac123150e960c9897b11a60e9432089b3260e074482293fd0c7e07448229307187224b432f89168c83234c0c9897b0cfe19044d993fd209d19fe1d2897b11a6064c98389e0862f173c18b8bd4874b0e9446944278b9e3be4284867e874b0a2c0c983d712f601342f48c3927fa0e940ea87291d223cac47d890f0b82107421389110f4e197a1d2c97b074a0a2c9fe8641209d1cde28489ae8c8330e42f191f50d9219044b543a592f60e9414593fd0e6e22da21fc97b07f61d321d2c28b27fa0fec2f191f5087e0e94362874d97de464a39bc5a113991b5e2e685091a3519ee3a684d0884f0f5c3b784050f6e178c7748add084d0e9628e8736850323644708845103e0b5494582808327064c4df41b98122283a0c9c88b051625ec2f4867b134a22f43d287ad0372273c5058b5b0fee32241e38b270dae2be42f181d7018e141c0c98745074a1fe2505c7ab018a299c38980c50dae2b7a4e7c28b227e085a45ec67b134a25ec45e81d711bf167c08b48bd911626ca0dcc1b9018a22f21cdc3d50b9e464c14185f51d2a0e6a33dc04d141619ec3d588df018a2a9a33dca0b111625ec0268a3103ba273c516828b152a30e41ef81050356026c33d8a76946301344bd888b1416273c61c8a9515a629da4e7caa5139e4e940628a950fbe2a9a505c04d151d273e89f828a911726fc44587a50db6085a468c9f502ca28f245bc8b51391222e026888b12f6234c4e788b70e263be42e78e4710a222641b088d1147522de8228a0b0e2622dc28e85b9244a193c77c88011c8e21441b08a3b02ca17cc4fa48b78d8a22da515cb8306c1282e06289e1916a271a4e7c8d312f6273c4eac8b51681273e469897b018a273c9128e790b72147477c8801167e17cc52749cf818a4ed44e6c3fb018e464a47fc7a50db6237e54787ad1549234e026894091830f845f5489f8b42168c517489d8b461674515489581222782447c5a10b3a2a6a445d389208a381a444caeb14162ccc5808a5091070fbc9908a7691030fc4778487594fa075c582439b808e0e6c0d047b381f2062a34fc4050f6644b2129c12f04a5093e34f824e90d710e4937935f200921762d0889e90ab2ea46bb474991da1d243ea8352809b01344bd48478c324d42026c04d1311165e38587070b2d04767a6811d25cd20f6995905a90774b7480842558f42409c91d407391362dfa026c25500e6013420893048ee71ebc44b455595c2217458f43818b721fd472592f32346397c8d780e701361c8c34e93d909c501ce02682550f6e408c208876f032e01cc3b98ebf07ae4cac21383810aaa2fd4625939d12b1013602689a48d5b2cc459f9201149d1556453902289eb13d433543538b46063428c85550741095612a804d134a271c201912d241e26fc1c182d10dea0d4c3af8fb912b22f8c4cb45558d5a155241bc74509e62d7a36ec749148d19861e98a3a84ab198402686dd0f4a20dc12a89ab13aa20e6201930084ab0f5c3d2809104aa413a41bc04d0cc21b7441b83e1091920de0268661194e1b72417d3fd01211b7636e89a4903316842ce922516651b7636e890c8eaf06c414546dd87ae02444e3875712521b740d889bf10221d7c36986f516e238c2408c40306ea4bbc8af4757938e02441eb892927ee06c41ba89bf0ebe2dc471941b18b82404c46f81b0891b12340488a088cc31f94330904f0f4a1b6e1f082548cc3271c369890d07fa168c0ed90de81530f8405443b9a31627c219ac1dd0f990a5e20892850e423a0c3ab814f1bda0ddc46941e7878a4c32026c04d12f502a639a9314809b262420985e901520f8402687a52366123405f8347125226cc5c68b990db607744b5916d264e428a026c0a9009a44fc0f38ffb052d079e0f3804d227e3fec1dc41e787c22e6406287af03cd013620983350cc201348bc4661866a1984026c04d0fcb02444864661987226fc2e494010bea226c3fa93c7125224344dc83c70fc90cd672a8335077325ac72189c6852f30e44df85c9227e0fbc3e68928809b170c27287330e5a19849e386bd009a0f843b68197016a498416680fd07720a5c383870b076a3cb47e7915b249e117424e8ebb25a512363d282548837168c7fa40a98826085c20d8811091a411488f8e63020602a42bf8ffd265a07140608a311365123661c89bf0b92104c10b83ef138a24342d083c90919204620982171032411488f809b102120669c28413042e0fbc4e2890d0b42172c2464811938a25ac33d89b288373fec4e28413042e0fbc1e4841b10ae21bc49485cb11a11fe61668acc89832be42608b5083d728840f58b268fef1eb453247dd8e9242b444592168fa70f144fa47cd8b4630421b2c5c907da0f243d685a106ca1c623c4c1df11fd0ae60cb876f082202fc8f2902305723e0a175c5af0ed20f2c0528789220e236447188450fb20baa3e2c7a525362d6a3d1c3fb21a91e762d787690e62010c9ac93ec8f1b16e471a47898d4602947ad9106846708cc67f432d85ae082c911812f06591e0e1d590188ec30eac072469187d20f0215cc2b90d211d563758701017d1d469f98cac8e9700ec2264725996a388c1198dc48e2b017c0aa46e381b63c8219ac7af01460f8405f80c50db60cd234bc1d318b107e60cb87af009e179c8f280bf20461b6c34b81f88da31aec3d78b9917d6) (ReplayFast.packedGroup 6 0x85a0dcc6290372217431481b902ca0ba406281bb04ea4894821824f0b3a2d4c4608b50849f059413a83df18be2ffc060933724ee173c2fa88a10fb60fc41418123049e0b7487e835b061a1c6498a83c515f109d653288c114cd06ee0dc862905d203140dd83df244a410c13a859d07e22d445789315078a0c0c1868a63164a101c84c873084eb0ba40628629037206ec82183f10b9e317c2fa8ab317fe0a0c45087450182048c3ed933724ee1554127c77715c506ee0b281bb083602a453241bb82ca173c2fa88a10fb60fc49908a3a837318a42e7818f05760ba406283370ed2168462f85f51132391c44281b9049e48945a08b211dea2cc459b812b037613d42e8424f8c52173c19b85a10bea226c3fa82bb049e09d4527424f8eea1ab20dcc6290b9e0cdc2d085f51136392c44c8e4718be063c15d84ad05d203141ff8a9121be479c9a191b50e8a19540918125018206e49129043266e49dc2aa8ae1163e0f4c5db824f076106e672587f505d2293c0dc8ae8866f0aec19b8b4111822cfa19bc62905760cdc912864118be1ca219bc2bb066e168c52743378c52317c548833684eb371c1c041b98372468c13a91ae866f18a415d82e9018a0cdc0ca83df244a410c394859d276a2c7c597876d262a0b9452e840705ba1cb4186867d24b11ca682180fd22ae0ffc17480c50506464c8f3812301821d1499b8013131e155620382191bd90cde15d83370152269a19bc62907fe173c15d82e9018a222452586bb0bea0a0c86f91e71136048c36487450fea09bc2aa879b066d18a600a8940837319547258e5f0e1e392c3b483d5235e397c42286290d1e223208bc0910516045c0dc41a1948a068457045558aaa291236aca0113d6441c50246c793ba279488389d88d4b0fc41fb89fe87730244315828b154217d404888991136391c47387f50d4a0ee421381172446477c4fc43b9851606e41dc89d28d4b27744e5918b13b119f63ac8ed28c5b3a6c31692ca85cb184430982e48cf73c6c99a466b8562301a32bc5c11ec2300a316c6710ad118ae2d1859f13a115c6828889a886f3b9421b447588ea382a291ccb918fa154c65444e98386071c7aa9296891b4a5c01b856a886f00ec18d401585d2031400a87a5253610dc04889ab07c2111c164848c888f1eac511443785d2031400a87a50bd21b6c16487c4802b00546c644278d8e288a1eec9f314210e8e6a585531c090dd60298080802b0ba406280150a9e17a41ba80cd05920b1c38386f5055e0aac7a2905f1b0e0e8c91583e10f8609542768d7687470e44514895886eb1c2c37a8b7283430f442d181a086cb2534856895c853317a414c42bb85d20b24062401585d2031416480148533255c4a8428585764ac492b42538a461592120c7e90425081602f8254802b26fc2f482e9018a0a2c12987c5028e17942068e4f0196071c42d80151e0d07be315868f086e1a9200ac015001612b414c82e90f161b7c5c987530e9e158435b8d851b0e35dc91782410cae2de436a844703fa230c6b98d5910be202c83981ef08d64714102425385160f8498a82e9018a1ccc39686d904de45b436d870b1af6361c28484ed1aee11644d642418c5618b46b98ecd1ab1072e2068e7b22ae49a499b81ca83eb013481d80c483d749dc0d541938fba2402062c90d018a1e940c983d70cfa013400f854f02ae064c06283a303ea07ac9fe81fb207907ae2a78b4c818b007c0c9897b009a0f5c2a7894107f604ac54585710fde1d140f5840105ba0dd4062881710f622fc02e815503320c4c000828504824ab20f5c94102562a2c2d080910a9e055c9fe825303d62d72129c7b71aa507ee1ba840125b107ce4f18a2114460f845f580a3112e28449de82531405064e486801f12f60134048819303e61e9436d81fa83e7064c0f983dd07f604ac048922523d6200472587f50b920d941fd87a50db639e43188503149e0f547c691a301ce026c213886b16550f760f983fb0122064c3d286db06ca2cc409593b50c6247ac40187d51002063c2e485190cd613a45c343658f4a1b6c59f41f3812223fc0c9c67b0e520fbc0f98a8b23d61684723885106c248745f48193244a0b344684193859a064a0f9c67b0e520fbc2e481f3244a227c03788a10fb648743978765059a29ba0f9c67b0e520fbc04885c9111e01bc44d88a10fea21fc3ed921d0e5e38fc0f98765153507ce1ee8c0b145e28941b281f3144d1cbe33d88830e532a3c54588191cf119ee04883e1262a2fac39a87291c7e19ec20d8a8a8cf7227433d8aa68e5302441f093150e6a1ca41f7872f151647ac2ce8e4710a20d84578472f81220f8498a87350e52220c42b886f16fe2a62394ca8f151619062ce8b30874b17242ce8f0110ba1f4a0c9c3fb23d6391c44c885115162dfc2d093b506c22bca08bca0125422852062c0e707f617242a78a8b025615c45a387ef06b61d14837872f1da5007e4df819312f60e9406288d3095a007c9838117209e0f5c256801f07064c1c0e88c39022e40b4140c3fb031e24b44b78105223e098c04d8280822f0744256801f227e24a2062c193074a25ec0268941018a1904827897b0b3e013408b89408503272452c876907a61a8c14046418bc647d43648674818b2504256801f227e03147d286408cff1a2c24e4641987224b457d918b161e)) (q (ReplayFast.packedGroup 6 0xb1c14285e7083e49447c18edf0212002c06593490ede46342f481bd01864dec0c880f503fa093a07ad11901e906469d08191209610f480a939c8323064424b93a3202a4f020c8c7050a1e06ea07ac4ab0b89030e1748e07009a408c93f840d22c6500c36f923b058e0a149d092510212002c2f3885b018603d42dc84710eaa312c19490490056322a07ac2e91c0e0134811927f2536500c36f923b058e0a149d08f831dbe11c462580f500ae0d8c9c640f5a742165c8259093093206449d140c38dbe48ec9289349018502a600b82e90142381c02681b90142005c70382e9009a10348b189bf034203d43af85e901521f0c71940a985d2028400b8e07009a06e4050801703420ba4703804d081a458c4df80f5002e02840d085c905d2381c026840d037a42b4478886f0be2140c0fd86bb044602a409181e68447071c24684e883f73fec02b41e7a15a23b43ea9217137106f64c781dd123906ee9e093a283730de47e041a1925a07744d440f5906e077436e40d7884a08ba061cea30632424c10d40a185d2008c164804c8047250400b81d7134a06d4011903b002d008e983802320ae005a011c0230142005c0da903b05d20b2400f897b208a0e0c1eb80c301ae07044cb40d787060b4437340c3802e074414089b68143418400b4047825e1f72011c017206e005c89f9060802f005c174802311a5005e00a80f523de005c32781b8802f005c00a80f523de06ec9a0869d0e6a0f84011897b07f6063c08685750b46293c51d826306c20f1416d8851108a0784962401785d2005407a91ef0376005c011897b07f614a400f85c902be464c2fa82830186226444d88a1025e391c3fa87db01ae0d8452281a127de028402340d7802a03d48f7801701ae28da0ddc60b01eb0ba4011804d01ea250208bc36112d503d600a80f503724a5453040f585d2008c026811701ea005489f8a2c822f03d4011897b002a045c89f81b90b3a292c5158a388373008c21f418186c246ac0f34117804603d400a913f0d3e106c174801f12f60fec08b840105ba00541c185c9009a17d444c8e47213227b208bc41b050604bc52340d785d2008c00f897b07f6168c06b40f585d2008c02680f512810456097899681eb008c18b40d7850604bc4b14047837e06f402380d701e9044e05881b281cb35b4450402381ca005489f82c92802008c2e785f511421f6c539896a81cb039407cc2c913490396072922500460fc42e7885d098103966da9401118a008e011894080ef3a6c11186670939008e07290232692039408880150302490c2f3840d26f6032c07c8077027a0a5c08a81130ea601ec0158031005e42846db92cb022e008c751863d253e4a6c0fd85e90a2a06ea03bc0e50302490c00a80cb01f204442f3840d26f606e4643807b24a201dc7518251063106e607281812486005406580f90222179c206937b03724944142909306321c5c75186e1253a02fc934875508e200ac0189009037607ee84885968373039493f8014830303942f3840d032e00540fd81b9227e0f7c88f81af0a96041408894031f06107c0c592510f42043c01a83851d460d349cd831b08fa29542388c8d176206020dcc0e5269203940dc9022849f179c92887a1049e4b8c80a8ec51fad093e9ce84410bd20a644a893c113b6111428a41fd861630a20dcc0e5189603943b7824f002a0aec08a81110e9e1d4c0fe80cd070a3e440dc8465273a0a644a8847113b506e68bd81b883fb10340cb830505f607f492c42bb81ca312c0728111002a093c3d083851f220aec238849d05ce276c9ce829885cf4e744a842bb81ca044400a824f0f420e148258275a7822daa127c0e5002a408c10dc0cb019a1eca0fdc2dd02760de497d8f390316032c07c41818532064456241118bce2e4a072c40d002a044416e813b09e60de497d8f510436458c72e91670b12032c07c818101ca0cc40178fbd063107ce81990ad0a1506ee45d8952837329244d94115a0ba045203bd29d1ffa004c03b9188822f04240c38113193e0c62089c07d030d0446206801522c626fc062c9970e76271a00ac01505d20b0c062401585d2031408881b90122093c17480c502221e94089878b0372024400a87750146045c0dd82c90d4a07ca0ddc28b1435045e04889e2822704440dc809105d203142238a96822306e4048811702261dcc17385cb002a17d40dd889b03f61fd472586c704ea21740888a0684eb1dcc9128a1313ea462c4eb411383720a2c00a8aa1022e024408982e70bea226c3fa922501220f72089c2bb022e044c13a42bb8372005408b9225077106ee2e585f51132226c7238e4b0d8e1b549118310822f06e40488117002a06ec15d830301462824188885d07e20e9450c43118516283c50e84dd13e10c0e00a81b9022e06ec14580910b960c442fa889b1c9622647238b8b0daa488c50d41bb851602442e583110bea226c72589dd112a1b1c4ef87af0a32128c6288c532081045e0dc8091144606e404882e9018a005414581bb0576282413a831107e6278c08b8a5d21be479c8c992a30505045e14581170b3e479c2138a1a84eb06e414580151542024431585f511361fd41ee424f859228243d68a20837706ec4f18aa1031e288c3b583ff21be479c141919309ee151c82041bb8b42167450c41b9921a06e43d286db0576) (ReplayFast.packedGroup 6 0x25c13c40c58bca04f47bf81970a3a15942dd876d1f3e19bc3ae861b0956025c8b240a181f6031401180a1035e0eac94883a9020e3ed48a89105022206f4091813b01fa265c16b835d01e106f676081c282b3071c16b835d175d03f64cf842f25d2263a07dc0c50142008c7da809b220a25bc4db8a5913922384351886d01f9031601180a1035e0eac9488fb50752041c73940a18142031484840a192d6031405e8023125203ec4e38111014226cc05289c510c21a8c0de40a1831a16ec16487bd07b644bc64b87030142029466f40fb8b9224a42d180c51366401c3b340a1932602844bb40c592d603144e3815927fa008c2dc8929138a140c0f38997027639741be85890b16142407d89ac83cf008c85688eb1c9646bc34e85911241056606289c702b242dc0e5c2c912f50566a0085c9061103ee77f818901f620ea062c9a5002e271c0628fff02b21daca0085c90bd20fcc494818d138a1f0c39d89971312305c3989233027613ac19988ad1a7d05664d2940102b1031635d8fff018a04ec2048dc7044506f6470886d220506ee4f789b681f7062436180fa837319bc7e6410f82164cba07dc33101f6061207ac1dd1595030e1af8f3c8047008c061854b137e172472d80f51696043c0dd8b490372238c43790b90be106ee72d8b508373441c578410f8046030c07a8e5b021d03d67c181330822179c976854b0ede065c2e0811724d602c41028599201644640bc91e524761bcc376849d0e81030e4dc80c301ea271c2e6859d12f62d3c4d940f5818603d4087c10f034327147fb89b2821f005c4b0898509ba262a07ac023048626fc28c80c3138e17342ce913b22fa11dc98e80f5021e21f443f812302f2239c442889b0aae17c42298503092e07ca061c0c30046045c0268193938e035e4bd902f1389030e01189c701ae173408b804d1d0a026c89d80e712f625ac06186d304c6265c9ba8c4e822f06b408781331f963ff2087c40d0662071c07b82110b121d8207ed103136d03d689d80e70a661c8c84a87011839030e13183c306ba07c446d8bdf10a61c8c40d92b31839008e4dc80f501fa24a40618023009a4d543fa8853022e25ea011c92901ea008c81180c3021d064600b8ada821f04f408893550fea214c565839506b61e644cb40f5818626fc5bf889b0fea005c49493551311008e4dc80c301ea064401193550fea226c5bf89bf01fb483c4d24023821e01340d08193004604ec8b380fd0e8a17344df8b7f1d2e0d4a0d0c017241e260a011c017004626fa0c9c0171305043e087920f1351043e00b810f0fea226c5bf89be832303d44e383f30b9a0cd2088c0171311043e9aa898c81eb03d4061859d125a246436984d081eb090c4df859d0186005c06280f5149e16742e585f50276459c28c8899110a239c08780fd0e8a1e3c9c184ed074103f61be80fc821f16742e585f511361fd465740fd855e0d5207aca3b0186172c2fa88a10fb622a44e340c3818603d493f80fd12d20444026810f031a07744d8899512f2268413183f5065e0bac4dd411181fa03d408781dd23c22682087c92501fb03d47c18123204603042a580c314ae0444026892903ba03cc4df85c90a3207b4087832f01fa26d2088c0f51f06048c81180c10a96030c52b892903ba26fc8f0810f8b9203f44cf40f59372030c52b89290222043c4e3920f137e01344d985c90a0e03d2088c0c314ae24a4164810f83ba005c0d089651306267c2e690a70fea226c02b85f081fb141c25185f1113221cc44284ff2556485a07ac76b01e614640c685f11132226c42587f510fe429429884b51a362c1a061c9b9125203d42a589bf0b923e0c099812324fe408c2f381dd031a005c28c80c301fa3a4c3db804d26564794079811f0e8a07b45e1855912da26644be888705ae0fd496040fd9306269c07981ec81eb26e4494801701ea03f490789bf0a32262407981ed1389008e2e4898d0046260207ec1dd031a005c0d0909b12ca260c9e689a70ed6236407981ed0a3226fc8b58243131e2bfc2be897281eb077406bd3fd1349030e2088f830bce1dbc0cb85bf26922efc9358ea88153078c98640a18f2a4b7a011c7492159005e00b80230b4616742cf80a1018602a406b92251212075449e40d7802e008c2d1859d0b3e028406180a923a1030e04889d1244a2832054c02301524894a0040a98142005c011859d0b42166ca0083df083a02a44dd865705d207d407e91570662017440881cb25a20b1441c82e524ca035c4aa40a18046166c73194008047028401180170fca02a68bc922505d207d49c483970cae072c8ab85c70bce003c066915f137e0cc409180a9120626a44c79319134102a60ef89090326244201ad03f0d35008e0508017231a0ba405483df227e48940828e63223e41142bf93450186008c026840d22c639747279403022209549999251119a043c01a82c71d460a149cd831b08fa29542388c0527820b9a061c0a91cc615fc822911f227e02841748023009a10348b18c5b1cba393c4df85cb0ebe3d1c466810f006a0b1c06185e90f8638cc07a8e1d16e240ca07ac5e90f86140c28a85f11132239c07a8c3706c903d67e8824d0935030e05482e900460134822911f1cc615fc2068e4f119a086a054c0a101520ba400b8e07009a408c93f840d22c64a6ca0186df2476))) (q (q (ReplayFast.packedGroup 6 0xa7c13d8659041a1a3c07489c50ed21a8496082d90c1d06c6483820f11f905be09c82c91282063c4cb82d70272172c4bd83f517de06fc400816f12d64b043b489c482df250438982cb042a256209cc9a5042e1e9409c929b23ca02fc1a386690d9225ec49481dd02de265c77e823f204626fc4dc80c126aa19143f9872310e62efc18789b282df2e6416b835d02de1c8c77b8e67137105be1f78bbf0cda26cc906896a8273085c5cc87a51282075c11e89971dfa05bc11f89bf137204e44bd9147118e06c42bf86b507ce1e0449487230c8904e62e787a51df2083c40089b30fea1a9c09c423d86ba25040eb87a5049e26fc389808b12d608f44bd424f9282075c5f0424386be1922117c76b0ed22d72111c2f7232103c61e580f0842b0d7c10a421b94f2078c538421587f60cb200ac01513fa046c3728a16841f167c1c74207880a1ef41ed860d0d7a19b42bf82f50f8d07d61f881d10b4647c40fa839a840b10a42a241fd879a226c74588a083f70f9435e87af05ea06c20fcc1d72715030e16b80c283eb073c63141f382c234720f8c1d3085907b60af882e83d30f643ab41b18f5e09fa0b2c1d102c9064e1ec81b082df185c138411182be0052085c2e903e9007e174801e807b12b401e409182be0242062c4071f9102563b88c5c804725ac085811103a2031401189c5014e26ca011c0230b760254062810b022207443de912f0d3a428c4d940c5821604440e88023018a02549fe850f008a2712099c37d11ad03164d6810b022207442d18095018a072a088c095004645444944023804625aa07dc3cd0265008e4dc809501f6044400b8023131207a41e58941031e43d446c8769059225ec13183fb108a0b5c4cb8ad5032504e60b7892881f7025409c8111137e172400b859d004627144c482771862039c80985c11282063c07d89b2827304444df8023002e262409c827701e624a209cc13917e224aa0f4c9c50223025400b811113123a143de83db2276325c884869d0136039c16881e792b220744cb4191926a24bc40e89368223042c088809527fa26cc49490a703a22bd2099c59d01e604ca09cc94303a224aa099c5cf03a215c42fa40fb8a32441c46c8769206a04e204ac095134903c61318132812b025407881d701f626441e183f103ae3bc207dc0fb0321025607d809515dd03c607880fb8216075c07d81e707e2075c99041e790ae21bc4c841399b52441a07dc095136503961bf8214812b26944b581e701f6042c2e78139012a039473885f90a061b44290873683cf03ec0858139012a03942e785f50d8a070e1f38bea81f704e408583f1078a22044e3908b01f617e20dec33916fd04e64d28023201d025604a89a4826b387c6fb84bf19b504ce16b835f10550256085892903ba173c04a80c107e2161c0df410f826a0b8a050c2c714d902560118e070142025402b85cb123e168c6b785f6812b028404a80231c0e043c4c889b2821f168c44d87f51c7a4f0a04ac095002e5004576856f124502864d2810f0046381c494810b022202842e785a30266271463185f70a06142402289ac82671ebc027823f026633f44df80c70a6e25c2050c3f1014226e2099c6df081e2fac5df87af047e0eb4395866b0579043e08789a4822f21042f9410f92d624a408583f10046381c4e3826901f61cc2085c023128103f61fe8ad681f7391c4738e5281e3008c53b40c587f6031c2848eec814303cc5eb4095945a008e0508097002e0254907927f2046031475f932b0f6e479415c9251040e008c21087b718960b442bd850712a5008e04b80950f6e008c050915108e202f407840e19c7a3372062c097012a3e0c099927f002e408c208876f032e4a6c21182b705563cec91d4095812e10442f3802301c22f9c07080970822179c3b78023032e005c0629023027a303c28e856505be4cac2b3805b1dc21d8c068820f012a16ec34840c5812e03ec00b83e901c203149b4927f08221dbc0cb810f0d7103ee0508097004608fc0fc40f19c7a337a070c0970a96025c2f38b93018a033401180cb0216038400b80f124fe500c92880311ea61522078c0c5019a008c065810b0316025c00b927f058e0e2a070d349012d031681180968143025c0508f830266179c20892ed00461dbc0cb80f10a3e1edc90840a18046025c2f3841101c20284062902281c33ed408b9282814303f404b80fb002e02841f480e11f05043e999876319290386208876f032e038493d40fd812e03ec00b80a107d2008c208876f1f06065c09d813901c249441e08f5304da042c7ef8ffc81f71ae404b40a1812e3e0c04b80a1004604ec9999251269216e420885e70ede065c935871d0cd21ebc05f40a18142025a078c5b90b32129c3c640a18f5e479204bc0a101f603c401180a1137e3bbc04b801703d2179409e8f7f0e8a271c07e81f700ae0fcc19988eb11ce141c4b38985124606340ee82f305da1e7207ec0f1004602844df85e5027a3dfc3a2851d0aca114c4e385cd22ca03048b1824307d61e4447787d70a021b4c8718976812f008c05089bf01e2025a07dd20f137d03c601180a1137e4594062c0c50a3a179409e85650b7236dc02d80d10872143c92f40c58a3a179409e8565081a3c0c6db805b0196043a04bc5e5027a3dfc28e8565032e1db42dd8f9f018a4a141718db700b6) (ReplayFast.packedGroup 6 0x1cc48789bf27fa068205ac097134a070c0268121003e50048fb83c307fa3bc2039c01f00e5025e04b80b5038601340df89bf003e06f44869151137102d604b85a10242070c026801f03ea07ec0de80e901f602d435f890924de03f448240e9803e025c0e1804d024207ec0de877501d2045448187df120d03a607487df136106fe90781e8812f07bc0e181bf002a007c10380970fc9081e7d489c4837f04840e181bf03f71c4c0fa41bf8242070c0fa81bf03df03ec48641bf824206fc0f741f5802a007c04b88fb1c86240a0f7c9a70fbe26d20dfc5c309ca1f943918115037e44ea08ec4030b820f6474890131126047209cc0ef027101ce039935483bf005453341d5878607520e1c1c31281045600f811483b700545a04029805207ba0eac01f20cd070e00f90c9024106fe07381391371068e00a8910824300544e340a3879e1dea00ac01f0242070c00b82c302420054051804d2055048600a801f037e005c0ea801f037e005c1618941037e068c4608121138a007c42e41d5858601320e8c2c30045070e00a80a3003e07540e881db00461e240e141db802a013471f8ff10fc9075648d81dd1305074600a80a31306075c49a41c38146005458a41bf802a26220d9c5c9003e30c209cc59d003e2dfc28c8b60822b3acc01140ff803e269c4818579134103ee00f8e3f004503a600f89a7037a268200ac0e902720052074c01501d2028c72d902a802b005405180fb134a007c494940117f903ee00a81150121005600a801f01f5005600f801501fe1c4c00f89b919e201ce3fa8072802b06cc00f801501f703fc07485bb1e51005600f8015187203fa00ac1bf01d203ec4df8929003e00540118e770e4619144dc41bf81f604560e180e881f703a417480a3003e06849de89bf0b9206fc07d83c3022a07ec2058f0081f7007c5278a8f01f62cc20dfc0e9192604520d9ce5b01d106c62ce83c3003e1d1c38c889b073a20cc17c41a1803e0a2c61c802281d3028c07481a103be26920d0c0e9138a04841b585cb1ce2007c9ea40e9921a045400f80e902720f8c0d78e3f034226e209cc0a31ffd03a607482c3022903a608a82e90ede04e42f3841101d204844e28115187226fc00f85c90b4224a44bd83ef03fa17d209cc01f138a045461c89bf037a04e475989b8827304844e28115187204e44df41a3803e25044d988df12f504e600f81bd128207d4494412181462692074ce5d01d21ae208ac01f01ff008c48640f18582008a075c7130045028e04e80f1059203ac4c4809d01461edc0758f812076027405187b701d63e0420280ff1dfa178c3cf8745121a172c4cb877f128103fe4df890d128225ec00f8a8b0b422712051c0a327fa024404e890c81d7007c167801681471edc051809d12524a6c026818d079a03ac4df87131dfa24348bf87d9132e0b5c4bd89c512d60fd43b483a681d7007c60d890c81470b243db801f01a602748e889fa813b007c045c2cf0045007e045801f01fe250200fc01f011702748d8401f8f4a007c04589bf23b61d1409080eb1182225c051899707ee04bc08a85ef1dce42e208ac997025e0fdc3d280eb112e4ef40da809d022a4e24318401f824225ec1fd80eb1182028c00f810b022a17bc09c41158f4a03ac44b93bd227e06d404e8e07022a18c2090c217013b048404e82c911a5048607582c9021606c489f81b527fa068c49481d1024106c682781a381d64c1c164810a82df1adc28784e28273172c10789b281ff02743d2929b009903ae4c4809d82de0274075904f01e307b448640eb81d60f643d28c97013a413c884913b1d0a3ea4168869d01ce026c0f3896a81d702748d880eb01fe0244486813901e20f6c3d28c9707960b2404e897b1252098c0c681d112824be41ad8387138e2c244cb826b12b105d641890b0827304e40b7c09d236104e6164809d0bd203c409c80ff2366027404883db0f4a243490792f9192e26fc1938d8b02772dc44e3413981fe0274090c9c712f625047d289b281ff027407885e927fa46ca078c09d209d03a60cb83e325da040c1088b02815301440aa409d8f4a027405f86c923ca1d1494d81391cca02a41678f83125225ec4b581db121a04ec07440a9827202a4075c2cf12d502a63d2809d253625ec09c80bf0d9247943a280a901d3265c07482a1048502a63d2809d253625ec09c8e651252500405f86c924fe24348bf87f3104a02a4074c2d112b102a60758263079a0db40f180ff0fa2088a04ec941013a07440ea8139059e10143d2896b121a24a496782c9070e0df44bd80d317de4b344ac899704162e7c078409d827202740f6890d015202744a087a505d204e409080e9039504865cc83db0b864254884915122d21bac090880e81d304e49fe82e902de081c074416f82724ff43d291210d9219d44d940e99252500477c88010fea38f47f140a98272172c04e837b03da4ff405481b111ed02a609c85cb013a1e941bd93fd06fa4b3c167897b128202a41078922815326cc31f896a813b04e41648941031e04e40b78ad5137e172c4bd8bef07f606fc40088030fea206c3f8809d121a02448bf892907b21704168895906da05d407381b324c2026c4b583cb015102764028829100204e43d2837d259e0b4409c82cf12d624a41e687f52802068c04e82632322206c4ac81e3054a)) (q (ReplayFast.packedGroup 6 0x1dac28c914f104625040c791e2802f005c4d2803d161a005c4d2803d07b2007c3e08c9700822a2436980c305a229ba020c3d90f82325c0e08b26807b25ec89d83d90f7a325c742910905a23ea434e80e701360ba401e8191126100f61ec87bd192e44ec74291090d3a039c04d8fa905a2079c0e08962807300544e040298f761a9a011c26305c1005e00b802300524ff45ae4029a7fa00e2011cb3f002a005c1f38023167a35040558808804700543d88b3a802f008c00b80290f4a008c1ec8c97032a1db484a91091d0a44ec06e8289078210144e34029804600a400b40399f6e007a014c3d901a60ba42a781950eda3a1489d917d01ee1ef41688fa9212a442464b81ff268a0a2406e815d078210146118d0519d600a4097821a80532b940f18aba80472cfc0118f7b1351008e00a89a2803f00545ac4017802a27247db89c2802b005400b8e550051005600b802903ba24a400f8023002a3fc401c4015802e00a40ee8929008200f4026801f00463acc71f801512f23fdc4bb4015803e008c71f8eb3002a01042d08c39137e17240238b4f1361011e01e801f002a0104817804c802b010401e804d002e00a400f8023187226fc0ee8015125a3acc71f89bd206606ca020c017005207744948121003e2c6400f802318723acc71f93bd137e172447588f110fe21bc2f881f7217244ec98d9076807b005c014801f004630e44df85c903ae104c00a85e9127e21d44a28eb31c7e4ef45a7893a8073005c8078029805200e45e980168073007c5c28022805324a407c80390052042c4d2890d012200f4201804d023a49ac1e7812112f6168400f90b711d6392c3be869d02ce1b5c4d6403da076005a01cc09d0052293c00f80231d6600f47f889a11c7e30e44df8015135224e40c78047131e015c01c403d803e008c71f8c39137e17242d080151352267c5a789728073007c0118c39137e3acc4d085191c7e267c1f185c90b421da40d985f11306226444d8105223e212c7258b8901361c8c26184b30ef100a60148a650052007c01c93fd0122022c47a4039949e00a64e2801f134a3ea49fe80230fc9005e00f804100520b0c00b4029931200a404b85a3003e04842e68038805300f400f81210b9a01bc01480a30b46173400f85f511361fd48bf8a0880df00a4090806f003e01cc8f8801f134a0fcc0fe89c4805300a4090406f80de173400f80b5012e168c01cc5f511361fd48bf890c805300a4a008039123d02d6020806f003e008c04b82c1003e17344d280a387e61f3204bc029125101be0378097014602d403780970146076c2d18015003e244461f899a8147010400f802300e647c445087db0582005400f81db01ea266a04bc06f012e028c05ac1ed0345028e0ed80a3137e45ac00a801f122205944a240a3802a007c60d8910812f0104037801f00460b0400f807323e222843ed81db003e008c0208015057e22e44ae406f8052077a01cc3f3078600e201ec01f01e2010201cc5cd003e3c02014c029014604444c4402981460244020801f01d600e401e80cb02421734156885110a6215c4738e4b10de43dc3a280290b424ae40378723137e427c28e814d1d5e3f1a014c029138900f60628940807300a405180eb007217341f98413016900e600a801f01f900a605180910082007c07580cd0b9a0dac1e190e50d92025c08882c300720f9c98a86bb0eea057c01e8028812f028c07580cd07e617342098096819b028c088804101220b0c01c83e7262a1aec3ba815f007a044c051809107ce4c5439180c501d603bc0668015003e26f42e58746819b028c04880ff07ce4c54391804101d60f0c1b585c1003e226c45088330fb6106407d839d250a0be406680e701d103be1b58015153a4fac07781b081ff0f9c0518091262a1c8c0888041058600e435d877502be00f44df80ff022718cc39586d9005103fe00a813916a5032e065933681fb26f42bc89c881f7044400a801f1625031606280410146024400f85cf01d60f0c1b583f103f2030499b918f10a2239c35481230b52104c4df812121ca43dc364874501fa04440208015003e17a43e180fa81fb44ec1378eaf01fa117c21940fd87ce1b32062c01501d6007c05185cf06d60f0c8c7885710de1d1c0f889bd132a007c07580a306d60f0c8c7885111ce173c87b874521ca1b241f881f901821aa4091841302220054048815f008217a407d80c51d0a1f0a062c2c70726031207dc15f10ee35c479f838c81d72694164804081d305240894029a27614a42a08d591b0a00a46c340a3921a007c0e8804080e7007c075404192f601cc09081c3009a03ec0f680fd0122173400f9401008203a42fb8503216e23ac3fa8e4b22fe22c4051892a81d3007c4f44041803e03a48bf80410fe503f603980fb03da070c201809102be04841fe876b009a0ba40cb801f0b82064c71f83d91d1e26fc08e8e7f24d6163485b88eb11e221bc03785f90aee1684281873712da49cc9608289226503ee039812107fa070c026801f0da62eec47987db055a2692074c01f125615e449240b582be007c07f86c50261025e4dc859d03aa2692039c0b503860134090809701d201cc1fe801f280223d436990b701fa0f343f28ee311d624142818e4b0ef64ff448740738386013404b80b500e603a604e80b480e723d400f890926ba) (ReplayFast.packedGroup 6 0x8fe6bb82051ae503d603b82351ece00e411786070a2208544df807700e600e41ad892907e2271c4d980f5241a271486c896a845f01cc01c835b0f4a1ed411f8745045e24a211fc21502fa21544df423580ee00e40be8235047b42a411dc58120c6428412b42358e16085a119c5df0f6a180a07ac5d507921ea435480f50aa63d9c6bb4077842a01cc01c835b046626fc62a822d0f4a1eec4d289c7138a1dac2ea818f079201dc35480f521ca214442989290aa2391c2d7884909ee48c2119c17d007201cc1ad8d6718aa08b483187a50e8a24a44d2822f8cf2271a116c7b518a9088e2ee904d090a045c2b2421b8062112c001c5b10005085e2ee8117159203ea10ac21100e60642108c03902fa3e0c7f480c10bc2071c20682112526430462a87a512f625644e382a3132d08460be80390bc2071c206932b1fd1083e235843480cf019c4d6420d8a0a26b2105c4791359019603289ac840f11cc4d6420588de26b20ffc47f135907e62ec81f883e307c470541fd84ce17aa0f5c3df03d507ee0af8864819b18e406640f381e600e2002c18d000907e61fe868083ef3d9c838809083eb18e43a541e383c6376a0f9cf7f0a3a12a20f8cd4f0aa638920a4c5dd029107be3048f7080c319cc03085dd08d107b64d2836b131107a602892d11cc205520f3c18b02b6243200cc1830031078e3cb8cac8123024424f89ac83bf12f46e641dd8b6a00e2000c0011d8e41ec2648c8083b711544d641d7827626fa0eacf350071074672280388387178401c41bf8ad606f66af8038836747ec01c41b18a2200e2089c8e90071028608980a1218a2822089c11313cd04e609c890c80d301a44d64087893a021a0d7c05f204d06b60828ccb097233320d1c499277e26b20d0c4ef1af1067e3749014823b48341cf853c82070ddc5e640cb87e6229442888e706d6176c2d491df0d52048c3a28e41137d01de3d48d648033040c48640158032032c126833f00ba091c7ee8077023a00542ee81170691064e226941d0895032e125817d011205f47fc824d0202032a0c8caa31281021e08e89ac803314fc1268019093a021c4d64019867e05f4125934f0031021e126833f08d60474125808682eb020404480550929059e3dd824482cb1f0462a41618bb61aa2090d1d5084d04764ed811d024232a208dc8790235057630a942482b3211c7de414d9b96233c01d8e4c8293219c301413f8e7a046c09b908d1a51027e0ec809e82732ca44d24131951e2754582412f825e31cc683822b1a0504be0978c6d045a31aa097c239046504862398cb2823b11fc23a41178b02415208aca6b155e22d455f4113a70e2af2088cded1f2d043e18d82dd0721042e0858c8f04763682085c237046a32aa083c3a9255d02861b780a0820b37446ef84bb19a1040e0b081f3190a058c69e40ff99162af207ec5830d0903ee8318f7081f30d1486b40f78b5e1da40c68851022e214a07ac3f30ae503ce2da8ac281e316bc5d240ef806e405a075c3c703b25052074c5d3033e43da06ec7bf14f9035e5b78038819b124478a40cb84960dd2062cd99018737941168db2816b26940e9894081630fcc3d48a1e815702e47d840a38bba357a050c367131d027e1e38fdb181502763dc8606803f16bc3b4818d003d025e0e785d307e61dac0c685af0f521cc472388e7268646d48ef91270aa213dc425401f81e6146487a88d911c6212c3ec801f21490256269908481231d440488e1708f637ea048c47f2791005600a8b428117040c1f1841d035641f48314073807216dc00b8c2f137d01b686c803880af3bf437a8720802f005c01ed1410071005e4c48017059200f4036806f007200f43d2806d00ae315400b8321220a44ec742909522121a9c073809b0e461a744d289c700e62a1c54c8a9302ea2f7a039c76b137226cc4d685190b4a1a6202bc06d007a1e9401c801700ae01be4e289a50f52271a036c03d0f4a2aa401c4057880e16dc0ca83e7220a4254884863d0e7e3b6413383990bd500f601e82c9002d00f601c8017178e00f44d28057132e271c4a085e1081a056202bc017178e015a01ec01700724304203806d134a2714037807321ea2a64759803d14ee441c54a4073978e2a9c1f983c311ca1f6c20b8369014101be2ea818f0072005c203806d138a2f1c11785b700de041c7598fb5007a25ac04d89b3220e16ac35184a311b22384425886d0a2e0814263406f802e00e4203806d138a01bc1f885d5031e2f1c11785b71372423c28c85a711b2239c425879309420b0c4b584a3136614440d6932909d6368c0f182c712b101be5e389c6807b041c2db8e45007a1624756406d8b6e06541f3910521b200a43dd85eb012a425404f910880af265c03689c6809b322c4ac4017807245044c48017008f092401c4017928201340238017138e25ec3d480571d66197c4b54057802e011c02689c70f521dd406b89b8809b372401c40479282005c4d2915100723edc1ec87c1192e153c3af82e90eea1cf409d8047137a25e40e08994808f034c3938bef1a3101064b9899d133e268421580c71a1d00f67da81af020e043c058813f0306014c3c1401f8b4e1c9c25a84b70a6a1a5200bc97b138a00e42db801705d206547bd80290f7643648828e85212a442404d83bd0c7a1a7439f86270b8e271c4d989b912d6)))) (q (q (q (ReplayFast.packedGroup 6 0x180c12582a486070154813409d937e055c3af809c85ff04ec8ea8d4482d7253c49785a9129505a60b5816885f71fec01c42f99e3a4b1a17bcb6916da2dea0b0c7a90792058217ac007202d0bce76492c682d305a463e42ed82f24d2a0b9c05b1d6105ae0b98d6b02d634f2175c5b51ebd09b62928256847725ac4d9918b14f5085e11d870b042d08ee11d8263a22200e211dc14304da00e411790a90336060c0c4826304761d6499e846484db050c11ec23d0071085e122814304da085c0c4826305cf3dc401c42178286085c01c426d828609b430f82e586fe0102136c14304da03ee07d803884db1e9400d81430eb2157c2ad8465001a001c38380910532060c13684d709b20b8e5d9803884db1f2c226826d0a750a6614c8b7485c312e44d942dfa1b238f216dc2d7138d0b664d9850305af12c44bd42cf936a24ac052896c818f031c0dacbc70071031e16781b501a625ec0638cf6859f008c1678aa2846716c411942d5816a2432167c0390f6a08bc48681d300723edc4d2416982d23272165c6af216d0b2621b8450857f00e48a0890d057e0b160e989a4857f011c4a042bb83f6243215cce030fc2387a15bd1bf1c25038632e80e0855b37d465691bf1c090a963d285fd1bd50a8e27884ed19e50a863a5853b053f1844136800d08c9043e0878392853330cc0ff8c42852f029c59f428b87921ea45da428983a64fa47238851072a4c841b78aac85070a0c65a42859dbe14fc1a84283956a3832140c7070c0d09fe78f803e84fb388c7068927196909ee2ee8e9b0692095a13cc707012109de65a82719bfa4704711426f91aa37f20efc707010d06b604886e303cd05de0ec836f02ed041608281df035909b63098443095509ae71381ff1c3909a67008e1d11aa32ea11dc03902860de411d818884cf36342fe80771b05098e2bf858104c509962db803884c73cdc2b142559a5e35f2127c1db137d093627684ef1a19092e289803884931ea49ae42158746386a108c2ef1a610836374868c83f3070466b41e5944a29c40588a6e8397343c68882051a290706669820519a9005e00b89be81e716f407941a58e3e1d6a0c6ce25040a37fa08fc2ff023d056607a803b1fc1034601b81a2811f023c797814701a104ce2ee8c80825718447e2412180fe0102070c0490656153206ec007089d036619d8faa81af04846c5409d9a8637542a98de6804700e416782c902ca008c06c809d12be25fc7db8eeb0dd61bdc06e80d712ed036601c80d90f0e271206cc023138d02760118165059e02744b780d9136e037601c85110f82181a06cc26307a600e42d5820d09461a8c095892d212e026c365409d80723bac37b809c81af0b3c05e820d0d460382011c0d70046059416781cb1366083425181f912d5035e0118165059e0b2416880d701b225041fe803924261efc06089b512da175c369820d0a5d036601c80dd12f9035e3b58039026625244bb895f1266175c2d586a3041a128c1e980d7242627dc48c80c1213a13140c6812b10d221c4426826510e61ff4411871109fe13f40d2827d0d9e076c29580d903ca146a099c13302b2063e10689b282b300e490980c112d61b4c2eb83fd04c620b425189b2826700e449d89310b561a8c10684a307a6098c0958913212e026c427412b8d4616ac10a882102b1008e0b280390f820b3c16482d127fa16cc7cc85110c0a00e42ee89bf025608bc4a089c507fe063c3b5821112d625ec60a8263049207043698023104e048c4cb874505aa04ca095c941011200e42ee89bf01a625ec12588fb128e04ac0ed80c700d231a47e98c6e849726fc125824882eb05d4048424b82562432124c2630f46201c257424798aa00e20b2c165007109163038038846b412c80f82951d4108be2db8017215226fa111c989138a26cc49489b9223625aa0bbc06902ed08561e890fe84230f543304159814a1a8c2624041807201040b280ab808205fc01c90af02fa1f04303851101563e1c73a87c10c0e14447c382cf059238f460a8cc0808300e40bf8223008205642ee8e45045d056611180410062021402a8215007205f40bf89bf10aa091472291130a2216240ac8234808305fc01c8215044609240be8211048e0102124c5b1204a162408b851d0c063d9c38280f4842336743dd85dd0422181a123c7b50466181c11d82119ece1c2407a4041844608440208215007205f40bf824706f209246178234849305fc10a80410422091c1bc8223007205f411d8235937e3d9c3af8854844708440208215007205f40bf8c550a2608b43dd811704464094123837915320c049928d8b01f6075a111c0390a26045c62a87bb045a01e403e8211008208540be817f090a088c4df885502ba1d7c3048379158e105411a42478e7a0c0449e4243860226e20cdd063215106660cd8199238d08d67d98d8881eb08fc6c140779ae6082c6bd404180ee06d473a824700ee08d407a8215007205f40bf82431ece21547d790150c6e05742a49113178e0102123c077046a3d9c10a803902fa05fc1218d8310aa08fc01882451c8a444c28885890ebe05660ae860706f2113c3dd81591f8d0916225844d0b6208cc0ae4243846a03d459b422f8062064a07ac077042a00e40be82351ece08bc30389bf0a22215407a85df046616c406a823f1b064054377889124a1) (ReplayFast.packedGroup 6 0xe00182f51d85000e0828de306ce1e9400d851d065a0ca414c8599053e11343a580070005041676e844901aa112c3088fe5010d03360ed8e048117036c27084df0df2162c184402d855a00b4651846d195101ee19b8de303ed01de05a8f0880a34edc066803b031501063838709048900b61568ab511aa37ba015c32d0616045c24a83350dd2158a013c32d03a2009c012807f00f61134225812b05d5009e01282cd004a009c015802d00e601fc19681d10081012e60a80d30395010605e8e3d03f100b6168807f2142096c01681790e16066a016c32d00e600b403f92b506f63f149c9808a805b01fc196851d073605e4800402b804a0a0416882450f4a0cb4185807f04ce045c14d8370804f0974012c15f0082012c0158027071e045c016867700a201dc10b8085041644c414d827b005e08146ed81851a5a368c2b0802480ef01dc03e832d061607741c78959138a05940c889a51cba051c2a5899712f6271c1b1828a80ef35ec07e817f072e0b846c24051805a00ac013804b00a235cc1c78077011f05940c840778cee125422c807d01fa05fc1cb8041065a04f41129165011e334c6fa89b312b2041425e82311b710146016802b004e012c08b838f00ee0a6c061402d809600b40288dfa8187008c0c840518056009c140402d8056009c025802d050201f407e817f072e008c0289165011e26cc09a84b90571014607e817f072e26cc1c780c302fe0142061c1911af9022e0c8824280f30cfc0c840358c3a1b6401a40518972388a016c02b004e03f4025817f072e045c1c78041042e0ef4042913104f646f40178185005a15842458e2305c2368c6ee8dbf04aa066201ec2f1042100b61228117065a158c705866306420832015c04b00820cb4028937300aa01e4029825722ca085c2c0830f0056094c07a81cb1b7a35240db91c31bad00ae33b823f039637546a38dbb078206dc1188a68804f0104013807d005600bc0168217030a00f46938d990672022c6ea8e9b0cee35ac66780c31e15022e04585611ba9022e6f2848b0e0a052201ec041004e00b40c292b500560ce403e8217005e057c0458e9b0ac2122c08f8159004a00f46e18199845228cc1928e24807b360c0ce8ce0804b0bbc11b8025101a210c01e81991ac609e46c54199846e3c3c27d415982b208dc69b8ab91a41056669c8d23064a08a44a6411f8672332468f8d93023e06746ac411f9b4a36ac11883251465022e3848041005a00ac19c807d005e012c0ac8e0b038234ac6cf819d007b08dc48a4027810a1224249811f1c16012c6f7815f008205e46ea813d010a18946bb8d2b004e022c6dd8653046206648348d9f258e22bc459885f1086083c2968e0f20ca0ba401e8373082606420ccc62505e5022e0bc8085028601046ea8d2b0c4a04f41a692cb2482192c308808b1b3e08dc1798024811735dc849808b0582064208fc04b010a124c24481ef0082061417690870646047c17c8dd4823f0214244826d0ad201040c281990c5a0d2c6128073023d0c8e1918df10c5e3852191c6250c4637ca17ccdbb1c16194c1188d4705f23eb2176c0850912124c17683231c150f066ae8d46864712240208dd5046e2562176c4891b3d07be1968329066e147435986c307360bb4042404b865a012c19b86b32099012e01883230c8e012c0f74323877e367c1df80411baa03341df803102be382c1e08d2b02f2095c6a38117091e413404a88a300a6335470783231b750f061df80cd1c1608dc018804101ce0094947880b115e465a1dfc03100aa121404242538ad2198c196832104a50ef6004800d01090ee61908244876318e40f740038652000c14c800921050eae163895a874f14741cd43a584c20b1c75343799bb6373c46a8c9c86e30e3c0c8432380420c8c2c74279864a0dc20bfc70104890426116837902f604240bf80fb0dd207bc13c43a39ae635dc2368d7a840b08146fa8def040e37ea102c3a31c0a081470b43a388da082c70542eb873a14740bc800280730bac01c426d84da00e216fc2df007108ce119803884f709ec01c43a19d3e00e21cfd03100710a06140803884cf099c01c422f845e00e2116c22d00710e7643180388337066c01c4235846a00e212bc2570071000e00180388437086c01c439ba04a00e2099c1330071018603080388147028c01c41e983d200e2065c0cb00710e667508038872f407c01c4395882a00e212cc259007105260a480388327064c01c438f989a00e20b3c167007105360a680388237046c01c438da20200e21c5cd61007107be0f78038822f045c01c40fd81fa00e21c3d0a900710e0e5e48038805300a401c43819fb200e21becd6700710dee6ce803886db2ef401c436b986a00e21b4cc2d00710d9e606803886cb194401c43618d2600e21afcba300710d76726803886a747f401c43519f7e00e21a3cd4100710d168898038867f430401c433b9fd200e219cc8dd00710cde7b98038866b182401c41c9839200e2199cf5d00710cc63a18038865f3a9401c432d8bba00e2194c5b100710c9e3dd803886431ed401c431b8bbe00e218bc7c100710c462868038861f180c01c430b8c0200e2184c5ff0071036e2d9803881b3184422740a5814a247a019c0db01b200cc7934305a11a0fe20b6cd8502da32d2152c0390b0a16541df85930b1a)) (q (ReplayFast.packedGroup 6 0x1d2c22481330eb619c49ce4085802a00f413a81b101923b1c0ae875f0e9603941bf8f43030d01ee4d980a512c901464d9896b0d460b3c4958943167e16b478b403d807a072c00a8245064201440ef89bf01560b940be825f0ebe03fa028c01520e23d9c00a8245011e0244028870105c5014603d8c1e807b008c01e8051010a0054233846308c241c47b38fd3000e18441668261030e113c0868f5681ff07c410a82071c2201e407f4085810a0a0400a801701b607540844085810a00f400a8017059a38f2042c03d011e021412e8146810b336466a8ab518cd014601e801503ee081412e802c807b005401e81f7025600f601e818f022e00f400a801701b6075408f8051010a3c4407f40858062021402989bf0242076c7054121840e36ec1188dd480a3047c0188050823f023c1b08345022e021c03781270df20b8a08bc01508ce3e541df8959191641ec41a810d1fa6061a01ec015011e091408b80fd064e047c1cc8121024a06141cd928f005e368c0958fd527260c6401e8988825704ac1224125a262015409a4121805a02440c4805f1da9047e00a89bf002e047c01d8051024204940c4405181fa09140478051202e1be476b41259fa6021a090c03b077e242c949821506763ebc084411f831600c49474115804601e2047c015002e023c0208205024a075412283170213064407fc1ef1aed03ee00b844d04360574485819110a903be2b5830a81cf0a0404340e1805a03bc043408f802a005c04793e508c5023e00a8017033a036c0ea834508ce026c036824503a21e9418b85c720e23d9c7e9806b03120b34161828d06b6013c788811503ca01ce60a8ba0809f30540974015865a07440398015009e023c070870b020903863858336811f098c02780151d8e3dd43e59085248e0e7c04780e71c7a33940708fc32119039e92390851d8e041c070cf8b0dee0412047c015009e1124308844b000e119400a8217009e1124374814880fb0e141d2404f80fa013c00a808f00461c2c0398179070e160414d8190811f013c385807d002a009c22980f5045e08f409e80c280fb1c24027c04f002a01f4047802d1d8641d41c78015042e0cb4122811701f620fc0c48321267a0e140cf408f802a01f4245811f048901f6048808f0409013e1d3810d065214742a18015042e0cb403e81f3099e1c5c331804f0eb901f600a832d01c20dec03e40e1874e0e74485827480fb0e9c08683290a3a150c4238015042e0cb47e2846501c2024400681410ada06c422b8f531b2a3e7a015c14b134900561258167071e0cb40b28337045a045c0518015021200ac0c5818901ce048c0a1807d02da024477283a50692322c07f8f1114da28d45678acd07e2175c7c6407d810e125c01d83b08057092c08b8245045a01f4013845304ae050c383802a82133a24273808f88a6009a00ac0a3045a092c19b8121002a03ec047833f02da1ba4048898708a1023e1258167066e048400a8183218609140848117065a0b9c2c280a301fa05fc1c7816104960e3c047416182c24d840d44161a11a26cc1828d81097a331200ac0a304960cdc0b3838f02f6005437f82cd04450056051824b066e04840b680911dca005409e812306b608b40b3838f02ca06445d88abd14da2b3c0b08acc82db092c14041638ebe19a43ad871f069d03ce07983a0829b09941be41338a3e1c5c1ca403d807a349201bc03700760ce2070cb751886470460940d99aae2562064c0c7128102564ac808d86de2692033c06912b101261db897503b90006000804900ce2ad470c4001800201241418e0880cf0004024828319610126000870904f900fe0fa81e680030004214804104ed00060008e23007e02340008049188e41c47618007276e04cc2648336807f02340d88067007d02360008049007e311c0328e030e12019e1378df880cb378c19680950326002400384650776184422485390299012662b8171183100fe0008ca5197a18e4332803f1fca113201fc0db0cca18e45be8c4720e23b0c18e832d000e31d42278133099232c418486ed007d00060008cb4807f13c465f400183f20004032806703fe3864024832d1892311c75e8dc5011a00fc04ac2a10f950236196854f03fe38646248069188e036c26485991f3e15747168d5101c2058c3878d331ef238aa024c4671b8a194c7e98de300d6400c6a884d31a2e38a4671829d011a032201fc16d1a6500060ff86771c320004233872508ce37147e990bb1bc601ac6a88e2d09a6345c024827f19c500060ff8e191892311c19680011b4e08e401f83290a3a1664264829f089a002400383ba807f36b475e8dc5012a338c196854f1892311c06d84c90b323e7c2ae8e2d1aa20cac0248813102a1fb41ab8fa3007e34cc68b803b01b20c7206ec46308c2184406e41f98cee09c20c6c18d1c2107be6c182071af5051e0a38cd883bb0e4c6f6839083970c5c12241298006405c04341279c3a32ec55a8e12824b0ca406d9084819303240928127048103263e787c9102a1f9c10981290191070665d8e27238238020dbce01056e32ea03cc01700f2075a0cec0b908c5066e65c8e25124e38420ccc8bf003105e66428d83238235ca0accd83190a249c6bb414799aa081c6704135937e063c066412b8e0e081208fc38f022e0e8c14d83170321006e1028fbb0059) (ReplayFast.packedGroup 6 0xefc0128c8b07220e4c16e806916ce10e421d801706c21ce421e84cb0d6e19bc22e80130022149c26b81c30e2a077426a83b52869004e002822719160e4c0348b670026498c01984d703860192019c39101c6037c3c1810e805f009c00b832f062203f200bc227000a0214013800500fe01ec01780250622089c1698091087210ec26684db0db2005c67c870d0cde19cc22e8327191601a439c83910726101c0ee8033021e4e6c1ef93090579023e4d281d303b22504023892880ff089c002807f010b0154814407f80f60094013835f037a01842128c8a80fb036c03e407b804e120c332831101b601ec03ec61d0d5617ea03dc483062218d40df402f805e009c1888293037d01a617b8aab17ca08ac5f9402f844e0efc01280270906036c18880b3015a10ec266802f0a7e4e72032c077176100be196933908b61bec32d4025804e089c012831101b61994241863b0c3a12942fd8295073100960138453044e019402a8485005e4ddc01284690c2201641014065804e0c441138091087610f4824911d05c50166147828d0665009e01382271b360162013c06500d2114c1138059004e022202cc05900ca000404840699d7a3d9c9ce40658e1241c419680db00bb1c1c1844059844e3e54000822700b201743238063a0920b8a02ec227077e3af49ce4059844e0efc75e88c9273900b624b802c80770ca4184403781b61bec234861d001e129496d40218c3211a200fc0db0615002e0fa81aa8003008c12581b10016008401b801f0e16070c1bd8063061e000413a81c117f201ba000c32903860dec002890d136601a40318ec7162e112c7ba87cb248e25ac0048fc300021a8c1d5924a803f092c0d8800b0042070c1bd80630dde1c1400f80bf061e01bc1948edd036d00de00581c306f600dc002870b061e046c194873d026e423469a4037808e002a010c00b008e092c00280230e1600840448f8504a20b1c41e80050496002c0e1890d06f60c3c0e2811303920ca448583b3062601f2010c70b0046002c23881b1197600dc010807b03761ea416f82ce804300dc1258703000206c40108ec7194612fc4d94021859a0b0c139803704961c0c00087091966188437b8cb70c9a06c4648802100764cac76d939d1d7a016413a8c21044100ee38180370136041c089800a806f1bdc65b8b770e061c2400581c3032e06c463380b9017a0a3414382c305220b347a08c71006e087407c901a806f32649ce829d1291007e005824b20ea121c19d400b80460014005808f04961c2416a817880330d7419e83648017002c00c832d007500660d8800b04960014047807f0586006413281fd003e0d1c1d480370cf63d3c02e86f7057900ee1328084806f023c00589bf049600140d8890d006e378c737844d0c86307403f8bf7036a00ec163803c8077184430a80690eb6148a00fc24b000a06c4486807f17ee0b0c00c803704ca07f40ca8f47034e4d141528f4f02d21bdc63d801e803300dc0c98339054e0062005c00500ee092c0d8808f012e002c225803b0e16098a01dcde302b1002e047803b000e002c00281b1121a092c00c815b117e054c1a1870b065a09640a4830f0b0a019204bc1b1049600143828edd03ea405c1318198811f01fc002824b058e022203fc005121a01fc4a08023058901fe4a080c7138e06c416c40038122000c043405380a640a203ec1ed027d01e6002890c80bf13c4684404f89da13e4685404b80ee34ea01ed1a902d500d6030846900be0d62015c1b92616021a00fc00500460b1c1c440178d6e00d200ac3f114e900160028015137d001601e822d138e1e2c0528005009e005400b803d02ca01bc03c801f01b60e0c4a083ff134a064449489b9254209244cb89891eee0b2c4bd401f80f2013c01e81650f1601bc2e980a5000a1a2c125807f0122012c00a801713663b94015894113720cfc03e8989003e24a203cc03d000a1a2c125807f01220ca421c838313662504015c015002e24a4027803d02ca1e2c03780a5000a26940e780a7059a25aa002c04f138a005400b807900561fac4ac8079012e1ea404789b30056030c7258015002e1fd4027823b02be24a400282c312f5030e429930e815712dc07b402b812e01e401e8165002a2564015833f128100ae3d483f30ba61e2c1e481d70056216487b4097807a08b44e3408f807a05944d28345138e00f406d8383011e250405287a9039e22d44bd80970191029602789c4811f005400b892880f300f40b289a4809f00f41938246809700f4125807f0cfd00f601e8709002a00f4025806b1fa606c46f18f67002e05e419d80c2809700544df804b00f2005400b80c301e9012e01e81b1002a013c03c803100960354194802301f61624042c70b061d012e027803d0362021403c81b50095021611980d480f300f4238833f002a1d7c0428079022a03d203cc04f007a06c403c4085809e00f40d8818d00f30da406a404f802a00f4027833f004611c43af819b00f20562027c03d036209d47638015002e140c4df89b3010a066c0478959009e008c0528079125202ac0ed810b128226941f8920d01930b0c4b540ab85b62502052c32106a5013e09d831b064206d4069821f009d023e16881b11366005400b85030322250406381d7138e039416b4085810a005401e81b112b2032413a8ec702ba))) (q (q (ReplayFast.packedGroup 6 0x84004818f000a022400083e707be003c0018ec30036033408281f5003226fa007c021001200140448265001d002e010826527be002a007c0070002000c094802d03ee0cb402e400b800a002404480210002000c761801b01c2002a004c009000a003c1c983df002e0b0c010826527bd0026002800f07220e4c16e83df002e0b0c0048021008e09940a684691d56135400e8714801f00240238265001e0df4008c017080e001429f80110cf606bc6308284802314fc00b8407036a00140888f510cde0692007c0091d360044007804704ca005c0008005019e015497583ad057a1bd41c683028023002400283a9001e0154975400f800a2434023814d007100260a6801f004a003c01e8047002e06d40008005058600bc00483930576009c37882b1002205740b18201117e0204026401181da0442004c0170586007c0128021008e09940da8001000a0f7c97580090022055400ecf4f1f35004616e83df000a065400b81b50002044426a82b1055203cc037801c80130f7c0ca815d001249dc0f58ca1017640340684009801200445c0402f829a007c012800f0042011c0ca8017036a000400280cf05560abc33d8f2f022200dc0ae802f07260bf47d5830724720c341648049034500be00b81b500023d4460281a4804b065400b8001000a0ea41da83b7080e120405082b3056a009a007c007029a00840238017036a000400282c3268a00bc0079239004a0e4c15d8219022243f40b18027034a1a1c015400f8042005c161934504ca003c0038005115500be010801705864d14003800f029a0014023867b015200840008005010e024c3789239072600ba01ec001007a077a00fc9bf000a24340238017036a007a01ec707029a00140008101092a0dd437a803c804b005c0da8005004900f60238005269e02a40678021002e06d401e8e7d18c20b0c203815d069e3db45dc9239072500a600288f9125e253c1f882888043000412280290042010400b82c312b2001400087010ad6020c030858b046a01a45d84021808200a400b82c30002162c11a8021000a021c044868306ea091437a807b12b100f6000800507220284013402980020e2a010c04704ca000400280cf00420914383808702e6016c79784e28043005c15782b3008e00140679379005206d400087010dfa06cc196867b0056021c02d802103ba46a496a89e6803b0074620403b937e005c0da8005003d00e60ab8168804b0e44050809c802f000401281c3002e1e9401d8023008e001401c822d134a24a44ac890d13720f1c0bb4039800200940e180170f4a00ec011803900da01ba01cc005004600e4012804712b22694494890d13724ec40bb40398046005c3d28025008e070c002836b134a2564494890d13720ebc046809e802f008c03c8017012a009401e80470386000401c8042808b0ca428e8b108087269449489c7138a0ebc0ec8bc500e2010c05889b910a60ca4022836d137e26cc2e980aa807f269449480eb1371005e03c8017007e00140448053009e093c03390711951013e0028089004a000402c928507220284027837880b3001404480250002232c02c805f0142094c7ca837880bf0d545e7875903f63e4c1bc4059800a02240008391072610246f687591f260c740164053807e0094029916b000a02240008391014237940f181ff1939014e00080050112021c0338cad200601ac65b84f118e100fe0028089007e093c0338fd3195100fe01280050112011c0e18001029e0e44050803f06f1013e00086ed1f2a009a01fc001000a0744198803f0359005e00280890002005a01ec001000a08b41908089002d009600082450e0e0004122832706420c5c0698005121a013c37a802500ee0afc13282fb072607ec18580af051a009c196817520da26fc0418c8b007900960008245064e0c8418b87a5004a014c49c8943128a0a2c4994053826217640394025800a243419083170f4a00944ac404f8002091418b82d2803f0e44050875f003d00de0d5906b07261b02019c1e1030100be15d8027804e374c0278de0804f093402f8dd8804300840094017824e09a400b826b1975005e7619071000e0d9c9db4013802e004c00080e6803f055c17f401781b60014113802f003e4d3c00b8ebb05ce07a419d402586de04c200fc227000a007c044822d002e004c9a780a9137e008c1698e3f00ee009485e8854804b089c002802f002e02240128ebb00460b4c71f80770d7e004c01380590666014c0194027844e001401780170112009475d802305a638fc03b86bf002600c41ba82e31e4a00ca012c02f004e1a1c344807c803f0cb41138005005e007a00bc005044e00bc00b802701b61bf407740178026005c0028227005e022424a81011fda10ec012871b00c5005e1138005011200bc0098017006e0b0c38386f5092a04048258fed114e01ee0198069811e243201bc227000a00bc122403399de33b427787e2805f0c44044402789220222012c0c5004a08dc1188d92804b36941148dc2802f10941224013802e009c18880130906022a009c017004e00bc21d802508b219cc009402581b61874252816e802700140138023044e00bc1df802519160e4c1c88b67087210ec00b83610e7210f418880db00264a5c7f780370cde11749318065081205140ee4013804e008c1138005005e) (ReplayFast.packedGroup 4 0x2600083b8800f008c0028009001e0c6c005890d134a001c4bd88b50d2e01bc036896a801f0c6c4e3400d80020c9c122400b921a070c05a400983862502003c2c70007008c0038041000600240008005001e01dc005800d0022028c19b80911dca0362008c00d0016003c0208001002600440434013801200140078077002e06d401d8430801b002c0048005001e01dc00080cf0026005400886f5001900560078005269e004c05489bf0016002403b8017036a02843af80d70095004e0078005019e4d3c005800900ee0c9c3d28003002e06d4000832d008a0df4051807901fa04642cd92c901323d8c9728151006226e44d2801506021c8c91689c48017005c161800b001e1e940018009000a028c4df8029002618641c9839105ba005c20380770082000407e81d1237208d400c803510aa411c043401980060024002800f0016028c0098619008200047f991b9072201dc015834119de33b403284f109de121437a8d788017002c002835b0012003c03b83270f4a26cc4b580511252047414b400f8006002400b81c300ea01e41c08123012a00fa006c7ff0546068467d400780020912001c0050112002400b8001048a03f402080870122000c0e8832d08c60374006800705861c0405b8ed680170b0c00b4009802e0024161800a8013)) (q (ReplayFast.packedGroup 3 0x26940038005001e000c008800104ca0d444e383090f4a0f24486894103a600544dc85a70f0a26241bb8f7707be0b744bd834717f6026c95c872321a60c54019896a802b074c91280cb1311004600489c700060b444d28007001a000c168916b001201bc20481130182071c09189bf001e004c02383f30006001448689b9125203a43a280108027001c0008330802307642d78ba513120ddc08186b11da625ac104897a801f00344e2400b8046001c18f800d000200144d2890d001626fc00481d7025a01bc4e380e9066226e2005c007134a0fb4002890d063e04e4000800b071624a2005c337137226945e287a50489) (ReplayFast.packedGroup 2 0x2c4cb800305a22694002890d000a0034007800305a200440038057138e01bc1e48013000201dc4dc89290bda4802003c00d00060b44004806f137e0044002800100ee003c4e3807907e624a44a080f1039a262472381030e6225aa000c00305a2))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27186 : (runProg 6 (evenMask 217) (s27186,get4 s27186 0) p27186).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1.H2 := by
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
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
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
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
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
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
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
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
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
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
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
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
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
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
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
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
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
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
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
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
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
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
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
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
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1487 := (m.upC 28 1 [29, 12] (by decide))
  have Z1488 := (m.upC 28 1 [29, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1492 := (m.upC 28 1 [30, 60] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1495 := (m.upC 28 1 [24, 60] (by decide))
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
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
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
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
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
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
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
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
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
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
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
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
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
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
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
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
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
  have Z2435 := (m.sepC 47 (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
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
  have Z2644 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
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
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2901 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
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
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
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
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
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
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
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
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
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
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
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
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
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
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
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
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5926 := (m.poolC false [43] [12, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6073 := (m.poolC false [5, 43] [12] 0 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6119 := (m.poolC false [6, 18] [60] 0 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6229 := (m.poolC false [9, 63] [12] 0 0 (by decide))
  have Z6231 := (m.poolC false [9, 63] [60] 0 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6649 := (m.poolC false [43, 63] [12] 0 0 (by decide))
  have Z6651 := (m.poolC false [43, 63] [60] 0 0 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 43, 58] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [43, 54, 58] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  intro h8 h44 h60 h72 h80 h88 h103 h108 h120 h124
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u24 := (R u88 Z1201 88)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have u17 := (R (R (R (R Z4037 u8 8) u60 60) u72 72) u124 124)
  have u81 := (R (R (R (R Z4038 u8 8) u60 60) u72 72) u124 124)
  have u33 := (R (R (R (R Z4039 u8 8) u60 60) u72 72) u124 124)
  have u97 := (R (R (R (R Z4040 u8 8) u60 60) u72 72) u124 124)
  have u39 := (R (R (R (R (R Z4880 u8 8) u60 60) u72 72) u103 103) u124 124)
  have good : Claims4 f s27186 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3462,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z931 u81 81),Z4993,(R Z931 u81 81),(R Z931 u81 81)⟩,⟨(R u93 Z1580 93),Z6500,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R (R Z2483 u80 80) u108 108),(R (R Z7753 u44 44) u108 108),(R (R Z2483 u80 80) u108 108),(R (R Z2483 u80 80) u108 108)⟩⟩,⟨⟨(R Z188 u72 72),Z3710,(R Z188 u72 72),(R Z188 u72 72)⟩,⟨Z1120,Z5234,Z1120,Z1120⟩,⟨Z1845,(R Z6780 u80 80),Z1845,Z1845⟩,(R Z2652 u60 60)⟩,⟨⟨Z495,(R (R Z4739 u8 8) u72 72),Z495,Z495⟩,⟨Z1342,(R (R Z5529 u60 60) u124 124),Z1342,Z1342⟩,⟨(R u39 Z2002 39),(R (R Z7088 u44 44) u108 108),(R u39 Z2002 39),(R u39 Z2002 39)⟩,(R u120 (R u88 Z2881 88) 120)⟩,⟨⟨(R Z612 u80 80),(R (R Z4826 u8 8) u72 72),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨Z1450,Z6024,Z1450,Z1450⟩,⟨(R u109 Z2314 109),(R Z7465 u80 80),(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3205⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3533,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z985 u81 81),(R (R Z5054 u60 60) u124 124),(R Z985 u81 81),(R Z985 u81 81)⟩,⟨(R u88 Z1643 88),Z6568,(R u88 Z1643 88),(R u88 Z1643 88)⟩,⟨(R u49 Z2523 49),Z7817,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z264,Z3764,Z264,Z264⟩,⟨(R Z1170 u24 24),Z5302,(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨Z1871,Z6840,Z1871,Z1871⟩,Z2752⟩,⟨⟨Z511,(R (R Z4758 u8 8) u72 72),Z511,Z511⟩,⟨Z1362,(R (R Z5660 u60 60) u124 124),Z1362,Z1362⟩,⟨(R u109 Z2116 109),(R (R Z7220 u44 44) u108 108),(R u109 Z2116 109),(R u109 Z2116 109)⟩,Z2942⟩,⟨⟨Z694,(R (R Z4852 u8 8) u72 72),Z694,Z694⟩,⟨(R u29 Z1475 29),Z6120,(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u45 Z2332 45),Z7533,(R u45 Z2332 45),(R u45 Z2332 45)⟩,Z3261⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3582,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u88 Z1016 88),(R (R Z5112 u60 60) u124 124),(R u88 Z1016 88),(R u88 Z1016 88)⟩,⟨Z1753,Z6628,Z1753,Z1753⟩,(R u113 Z2555 113)⟩,⟨⟨Z300,Z3818,Z300,Z300⟩,⟨(R u88 Z1229 88),Z5373,(R u88 Z1229 88),(R u88 Z1229 88)⟩,⟨Z1945,(R (R Z6894 u44 44) u108 108),Z1945,Z1945⟩,Z2777⟩,⟨⟨Z547,(R (R (R (R Z4781 u8 8) u60 60) u72 72) u124 124),Z547,Z547⟩,⟨Z1395,(R (R Z5751 u60 60) u124 124),Z1395,Z1395⟩,⟨Z2182,Z7323,Z2182,Z2182⟩,Z2997⟩,⟨⟨Z750,(R (R (R (R Z4895 u8 8) u60 60) u72 72) u124 124),Z750,Z750⟩,⟨(R u93 Z1499 93),Z6229,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u109 Z2364 109),Z7611,(R u109 Z2364 109),(R u109 Z2364 109)⟩,(R u120 Z3310 120)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3635,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1039,Z5176,Z1039,Z1039⟩,⟨(R (R Z1812 u97 97) u103 103),Z6680,(R (R Z1812 u97 97) u103 103),(R (R Z1812 u97 97) u103 103)⟩,(R u113 Z2602 113)⟩,⟨⟨(R u65 Z446 65),Z3877,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u93 Z1287 93),Z5443,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z1973,(R (R Z7016 u44 44) u108 108),Z1973,Z1973⟩,Z2828⟩,⟨⟨Z566,(R (R Z4800 u8 8) u72 72),Z566,Z566⟩,⟨Z1416,Z5956,Z1416,Z1416⟩,⟨Z2235,(R Z7415 u80 80),Z2235,Z2235⟩,(R Z3049 u124 124)⟩,⟨⟨Z883,Z4931,Z883,Z883⟩,⟨(R u93 Z1533 93),(R (R Z6376 u44 44) u108 108),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u109 Z2412 109),Z7708,(R u109 Z2412 109),(R u109 Z2412 109)⟩,Z3359⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3488,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z936,(R (R Z5009 u60 60) u124 124),Z936,Z936⟩,⟨(R u93 Z1591 93),Z6516,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R (R Z2487 u80 80) u108 108),Z7771,(R (R Z2487 u80 80) u108 108),(R (R Z2487 u80 80) u108 108)⟩⟩,⟨⟨(R Z192 u72 72),Z3719,(R Z192 u72 72),(R Z192 u72 72)⟩,⟨Z1131,Z5256,Z1131,Z1131⟩,⟨Z1851,(R Z6792 u80 80),Z1851,Z1851⟩,(R u120 Z2666 120)⟩,⟨⟨Z499,(R (R Z4744 u8 8) u72 72),Z499,Z499⟩,⟨Z1347,Z5557,Z1347,Z1347⟩,⟨(R u39 Z2035 39),Z7119,(R u39 Z2035 39),(R u39 Z2035 39)⟩,(R u120 (R u88 Z2885 88) 120)⟩,⟨⟨(R (R Z616 u80 80) u108 108),(R (R (R (R Z4835 u8 8) u60 60) u72 72) u124 124),(R (R Z616 u80 80) u108 108),(R (R Z616 u80 80) u108 108)⟩,⟨Z1460,Z6052,Z1460,Z1460⟩,⟨(R u109 Z2318 109),(R (R (R Z7471 u44 44) u80 80) u108 108),(R u109 Z2318 109),(R u109 Z2318 109)⟩,Z3209⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3540,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z991,Z5062,Z991,Z991⟩,⟨Z1712,Z6584,Z1712,Z1712⟩,⟨(R u49 Z2527 49),(R (R Z7823 u44 44) u108 108),(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z281,Z3773,Z281,Z281⟩,⟨(R u88 Z1175 88),Z5314,(R u88 Z1175 88),(R u88 Z1175 88)⟩,⟨(R u109 Z1917 109),(R (R Z6849 u44 44) u108 108),(R u109 Z1917 109),(R u109 Z1917 109)⟩,(R u120 Z2762 120)⟩,⟨⟨Z518,(R (R (R (R Z4765 u8 8) u60 60) u72 72) u124 124),Z518,Z518⟩,⟨Z1376,(R (R Z5706 u60 60) u124 124),Z1376,Z1376⟩,⟨Z2136,Z7245,Z2136,Z2136⟩,(R Z2970 u60 60)⟩,⟨⟨Z715,(R (R Z4858 u8 8) u72 72),Z715,Z715⟩,⟨(R u93 Z1484 93),Z6140,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u45 Z2336 45),(R (R Z7548 u44 44) u108 108),(R u45 Z2336 45),(R u45 Z2336 45)⟩,Z3268⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3593,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u88 Z1021 88),Z5137,(R u88 Z1021 88),(R u88 Z1021 88)⟩,⟨(R Z1759 u97 97),(R (R Z6636 u44 44) u108 108),(R Z1759 u97 97),(R Z1759 u97 97)⟩,Z2574⟩,⟨⟨(R Z321 u8 8),Z3847,(R Z321 u8 8),(R Z321 u8 8)⟩,⟨(R u120 (R u88 Z1236 88) 120),Z5383,(R u120 (R u88 Z1236 88) 120),(R u120 (R u88 Z1236 88) 120)⟩,⟨Z1951,(R (R Z6952 u44 44) u108 108),Z1951,Z1951⟩,Z2787⟩,⟨⟨Z554,(R (R Z4785 u8 8) u72 72),Z554,Z554⟩,⟨Z1403,(R (R Z5799 u60 60) u124 124),Z1403,Z1403⟩,⟨(R Z2186 u108 108),Z7364,(R Z2186 u108 108),(R Z2186 u108 108)⟩,Z3018⟩,⟨⟨(R Z774 u80 80),(R (R Z4903 u8 8) u72 72),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u29 Z1504 29),(R (R Z6268 u44 44) u108 108),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u45 Z2383 45),Z7622,(R u45 Z2383 45),(R u45 Z2383 45)⟩,Z3319⟩⟩,⟨⟨⟨Z161,Z3671,Z161,Z161⟩,⟨(R u93 Z1076 93),Z5196,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R (R Z1817 u97 97) u103 103),Z6732,(R (R Z1817 u97 97) u103 103),(R (R Z1817 u97 97) u103 103)⟩,(R u113 Z2612 113)⟩,⟨⟨Z465,Z3881,Z465,Z465⟩,⟨Z1307,(R (R Z5461 u60 60) u124 124),Z1307,Z1307⟩,⟨(R u39 Z1978 39),Z7022,(R u39 Z1978 39),(R u39 Z1978 39)⟩,(R u120 Z2868 120)⟩,⟨⟨Z571,(R (R Z4806 u8 8) u72 72),Z571,Z571⟩,⟨Z1424,Z5976,Z1424,Z1424⟩,⟨(R Z2239 u108 108),(R Z7436 u80 80),(R Z2239 u108 108),(R Z2239 u108 108)⟩,(R u45 (R u29 Z3115 29) 45)⟩,⟨⟨(R Z904 u17 17),Z4952,(R Z904 u17 17),(R Z904 u17 17)⟩,⟨Z1552,Z6412,Z1552,Z1552⟩,⟨Z2435,(R (R Z7717 u44 44) u108 108),Z2435,Z2435⟩,Z3385⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3501,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z960 u17 17),(R (R Z5026 u60 60) u124 124),(R Z960 u17 17),(R Z960 u17 17)⟩,⟨(R u93 Z1595 93),Z6540,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u113 Z2506 113),(R (R Z7780 u44 44) u108 108),(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3737,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u88 Z1135 88),Z5266,(R u88 Z1135 88),(R u88 Z1135 88)⟩,⟨Z1860,(R (R Z6799 u44 44) u108 108),Z1860,Z1860⟩,(R u113 Z2708 113)⟩,⟨⟨Z503,(R (R Z4750 u8 8) u72 72),Z503,Z503⟩,⟨Z1353,(R (R Z5595 u60 60) u124 124),Z1353,Z1353⟩,⟨(R u120 Z2070 120),(R (R Z7138 u44 44) u108 108),(R u120 Z2070 120),(R u120 Z2070 120)⟩,(R u49 Z2901 49)⟩,⟨⟨(R u45 (R u29 Z637 29) 45),(R (R Z4839 u8 8) u72 72),(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨(R Z1464 u124 124),(R (R Z6073 u44 44) u108 108),(R Z1464 u124 124),(R Z1464 u124 124)⟩,⟨(R u109 Z2322 109),Z7490,(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3234⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3563,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z998,Z5072,Z998,Z998⟩,⟨(R Z1733 u33 33),Z6600,(R Z1733 u33 33),(R Z1733 u33 33)⟩,⟨(R u49 Z2531 49),(R (R Z7828 u44 44) u108 108),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z291,Z3795,Z291,Z291⟩,⟨(R u88 Z1181 88),(R (R Z5337 u60 60) u124 124),(R u88 Z1181 88),(R u88 Z1181 88)⟩,⟨Z1928,Z6858,Z1928,Z1928⟩,Z2769⟩,⟨⟨Z536,(R (R Z4769 u8 8) u72 72),Z536,Z536⟩,⟨Z1383,(R (R Z5735 u60 60) u124 124),Z1383,Z1383⟩,⟨(R Z2158 u44 44),Z7269,(R Z2158 u44 44),(R Z2158 u44 44)⟩,Z2989⟩,⟨⟨(R Z721 u80 80),(R (R Z4869 u8 8) u72 72),(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u93 Z1488 93),Z6164,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2356 109),Z7580,(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3293⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3614,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u88 Z1027 88),Z5146,(R u88 Z1027 88),(R u88 Z1027 88)⟩,⟨(R Z1763 u97 97),(R (R Z6649 u44 44) u108 108),(R Z1763 u97 97),(R Z1763 u97 97)⟩,(R u49 Z2578 49)⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z3857,(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨(R u120 (R u88 Z1245 88) 120),Z5418,(R u120 (R u88 Z1245 88) 120),(R u120 (R u88 Z1245 88) 120)⟩,⟨Z1962,Z6987,Z1962,Z1962⟩,Z2805⟩,⟨⟨Z558,(R (R Z4789 u8 8) u72 72),Z558,Z558⟩,⟨Z1408,(R (R Z5850 u60 60) u124 124),Z1408,Z1408⟩,⟨Z2205,(R (R Z7378 u44 44) u108 108),Z2205,Z2205⟩,Z3038⟩,⟨⟨Z781,Z4912,Z781,Z781⟩,⟨(R u29 Z1508 29),(R Z6312 u80 80),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u45 (R u39 Z2393 39) 45),Z7692,(R u45 (R u39 Z2393 39) 45),(R u45 (R u39 Z2393 39) 45)⟩,Z3327⟩⟩,⟨⟨⟨Z165,Z3679,Z165,Z165⟩,⟨(R Z1091 u81 81),Z5207,(R Z1091 u81 81),(R Z1091 u81 81)⟩,⟨Z1822,(R (R Z6741 u44 44) u108 108),Z1822,Z1822⟩,(R u113 Z2616 113)⟩,⟨⟨Z476,Z3885,Z476,Z476⟩,⟨Z1322,(R (R Z5491 u60 60) u124 124),Z1322,Z1322⟩,⟨(R u39 Z1987 39),(R Z7071 u80 80),(R u39 Z1987 39),(R u39 Z1987 39)⟩,(R u120 (R u88 Z2873 88) 120)⟩,⟨⟨Z579,(R (R Z4814 u8 8) u72 72),Z579,Z579⟩,⟨(R Z1437 u60 60),Z5996,(R Z1437 u60 60),(R Z1437 u60 60)⟩,⟨(R u45 Z2298 45),(R Z7443 u80 80),(R u45 Z2298 45),(R u45 Z2298 45)⟩,(R u109 (R u93 Z3150 93) 109)⟩,⟨⟨(R Z908 u17 17),Z4960,(R Z908 u17 17),(R Z908 u17 17)⟩,⟨(R u29 Z1556 29),Z6426,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R Z2456 u44 44),Z7735,(R Z2456 u44 44),(R Z2456 u44 44)⟩,Z3434⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3512,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z979,Z5040,Z979,Z979⟩,⟨Z1629,Z6552,Z1629,Z1629⟩,⟨(R u113 Z2512 113),(R (R Z7798 u44 44) u108 108),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z244,Z3758,Z244,Z244⟩,⟨Z1148,(R (R Z5295 u60 60) u124 124),Z1148,Z1148⟩,⟨Z1867,(R (R Z6811 u44 44) u108 108),Z1867,Z1867⟩,(R u113 Z2720 113)⟩,⟨⟨Z507,(R (R Z4754 u8 8) u72 72),Z507,Z507⟩,⟨Z1357,(R (R Z5622 u60 60) u124 124),Z1357,Z1357⟩,⟨(R u45 Z2084 45),Z7170,(R u45 Z2084 45),(R u45 Z2084 45)⟩,(R u113 Z2927 113)⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R Z4847 u8 8) u72 72),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u29 Z1470 29),Z6084,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u109 Z2328 109),(R (R Z7515 u44 44) u108 108),(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3244⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3572,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1005,Z5095,Z1005,Z1005⟩,⟨Z1749,Z6612,Z1749,Z1749⟩,(R u113 Z2551 113)⟩,⟨⟨(R Z295 u72 72),Z3811,(R Z295 u72 72),(R Z295 u72 72)⟩,⟨Z1190,(R (R Z5360 u60 60) u124 124),Z1190,Z1190⟩,⟨Z1936,(R (R Z6867 u44 44) u108 108),Z1936,Z1936⟩,(R u120 Z2773 120)⟩,⟨⟨Z543,(R (R Z4773 u8 8) u72 72),Z543,Z543⟩,⟨Z1391,Z5741,Z1391,Z1391⟩,⟨Z2170,Z7281,Z2170,Z2170⟩,(R Z2993 u124 124)⟩,⟨⟨Z745,(R (R (R (R Z4886 u8 8) u60 60) u72 72) u124 124),Z745,Z745⟩,⟨(R u93 Z1493 93),(R (R Z6208 u44 44) u108 108),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2360 109),Z7592,(R u109 Z2360 109),(R u109 Z2360 109)⟩,Z3300⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3619,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1031,(R (R Z5162 u60 60) u124 124),Z1031,Z1031⟩,⟨Z1799,Z6660,Z1799,Z1799⟩,(R u49 Z2588 49)⟩,⟨⟨(R u1 Z415 1),Z3873,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u29 Z1261 29),Z5432,(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨Z1968,(R (R Z7009 u44 44) u108 108),Z1968,Z1968⟩,(R u120 Z2817 120)⟩,⟨⟨Z562,(R (R (R (R Z4796 u8 8) u60 60) u72 72) u124 124),Z562,Z562⟩,⟨Z1412,(R (R Z5866 u60 60) u124 124),Z1412,Z1412⟩,⟨(R Z2212 u44 44),(R (R (R Z7404 u44 44) u80 80) u108 108),(R Z2212 u44 44),(R Z2212 u44 44)⟩,Z3045⟩,⟨⟨Z789,Z4922,Z789,Z789⟩,⟨(R u93 Z1529 93),(R Z6348 u80 80),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u45 (R u39 Z2397 39) 45),Z7701,(R u45 (R u39 Z2397 39) 45),(R u45 (R u39 Z2397 39) 45)⟩,Z3337⟩⟩,⟨⟨⟨Z176,Z3688,Z176,Z176⟩,⟨(R Z1116 u24 24),Z5221,(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨Z1830,Z6766,Z1830,Z1830⟩,Z2644⟩,⟨⟨Z488,(R (R Z4735 u8 8) u72 72),Z488,Z488⟩,⟨Z1330,(R (R Z5506 u60 60) u124 124),Z1330,Z1330⟩,⟨(R u39 Z1996 39),(R Z7076 u80 80),(R u39 Z1996 39),(R u39 Z1996 39)⟩,(R u120 Z2877 120)⟩,⟨⟨Z593,(R (R Z4819 u8 8) u72 72),Z593,Z593⟩,⟨Z1442,Z6006,Z1442,Z1442⟩,⟨(R u45 Z2302 45),(R Z7457 u80 80),(R u45 Z2302 45),(R u45 Z2302 45)⟩,Z3179⟩,⟨⟨Z926,(R (R Z4976 u60 60) u124 124),Z926,Z926⟩,⟨(R u29 Z1566 29),Z6440,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R Z2460 u44 44),Z7743,(R Z2460 u44 44),(R Z2460 u44 44)⟩,Z3455⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3463,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z932 u81 81),(R (R Z4999 u60 60) u124 124),(R Z932 u81 81),(R Z932 u81 81)⟩,⟨(R u93 Z1582 93),Z6504,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R (R Z2484 u80 80) u108 108),Z7754,(R (R Z2484 u80 80) u108 108),(R (R Z2484 u80 80) u108 108)⟩⟩,⟨⟨(R Z189 u72 72),Z3715,(R Z189 u72 72),(R Z189 u72 72)⟩,⟨(R Z1121 u24 24),(R (R Z5244 u60 60) u124 124),(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨Z1847,(R Z6782 u80 80),Z1847,Z1847⟩,(R (R Z2653 u56 56) u60 60)⟩,⟨⟨Z496,(R (R Z4740 u8 8) u72 72),Z496,Z496⟩,⟨Z1343,Z5531,Z1343,Z1343⟩,⟨Z2030,Z7089,Z2030,Z2030⟩,(R u120 (R u88 Z2882 88) 120)⟩,⟨⟨(R (R Z613 u80 80) u108 108),(R (R Z4827 u8 8) u72 72),(R (R Z613 u80 80) u108 108),(R (R Z613 u80 80) u108 108)⟩,⟨Z1451,Z6028,Z1451,Z1451⟩,⟨(R u109 Z2315 109),(R (R (R Z7468 u44 44) u80 80) u108 108),(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3206⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3534,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z986 u81 81),(R (R Z5055 u60 60) u124 124),(R Z986 u81 81),(R Z986 u81 81)⟩,⟨(R u88 Z1647 88),Z6572,(R u88 Z1647 88),(R u88 Z1647 88)⟩,⟨(R u49 Z2524 49),(R (R Z7818 u44 44) u108 108),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z265,Z3765,Z265,Z265⟩,⟨(R Z1171 u24 24),(R (R Z5304 u60 60) u124 124),(R Z1171 u24 24),(R Z1171 u24 24)⟩,⟨(R u45 (R u39 Z1873 39) 45),(R (R Z6841 u44 44) u108 108),(R u45 (R u39 Z1873 39) 45),(R u45 (R u39 Z1873 39) 45)⟩,Z2754⟩,⟨⟨Z512,(R (R Z4759 u8 8) u72 72),Z512,Z512⟩,⟨Z1368,(R (R Z5677 u60 60) u124 124),Z1368,Z1368⟩,⟨(R u109 Z2121 109),Z7221,(R u109 Z2121 109),(R u109 Z2121 109)⟩,Z2946⟩,⟨⟨Z695,(R (R Z4854 u8 8) u72 72),Z695,Z695⟩,⟨(R u29 Z1476 29),Z6128,(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u45 Z2333 45),(R (R Z7539 u44 44) u108 108),(R u45 Z2333 45),(R u45 Z2333 45)⟩,Z3263⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3585,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1017,(R (R Z5124 u60 60) u124 124),Z1017,Z1017⟩,⟨Z1755,(R (R Z6630 u44 44) u108 108),Z1755,Z1755⟩,(R u113 Z2556 113)⟩,⟨⟨Z314,Z3820,Z314,Z314⟩,⟨(R u120 (R u88 Z1231 88) 120),Z5375,(R u120 (R u88 Z1231 88) 120),(R u120 (R u88 Z1231 88) 120)⟩,⟨Z1946,Z6916,Z1946,Z1946⟩,Z2778⟩,⟨⟨Z548,(R (R Z4782 u8 8) u72 72),Z548,Z548⟩,⟨Z1396,(R (R Z5780 u60 60) u124 124),Z1396,Z1396⟩,⟨(R Z2183 u108 108),(R (R Z7346 u44 44) u108 108),(R Z2183 u108 108),(R Z2183 u108 108)⟩,(R Z2998 u124 124)⟩,⟨⟨(R Z771 u80 80),(R (R Z4896 u8 8) u72 72),(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u29 Z1501 29),Z6231,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 Z2365 109),(R (R Z7612 u44 44) u108 108),(R u109 Z2365 109),(R u109 Z2365 109)⟩,(R Z3313 u124 124)⟩⟩,⟨⟨⟨Z141,Z3639,Z141,Z141⟩,⟨(R u29 Z1044 29),(R (R Z5184 u60 60) u124 124),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R (R Z1813 u97 97) u103 103),Z6692,(R (R Z1813 u97 97) u103 103),(R (R Z1813 u97 97) u103 103)⟩,(R u113 Z2603 113)⟩,⟨⟨(R u65 Z447 65),Z3878,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u93 Z1292 93),(R (R Z5451 u60 60) u124 124),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z1974,(R (R Z7017 u44 44) u108 108),Z1974,Z1974⟩,Z2831⟩,⟨⟨Z567,(R (R Z4801 u8 8) u72 72),Z567,Z567⟩,⟨Z1418,Z5960,Z1418,Z1418⟩,⟨(R Z2236 u108 108),(R (R (R Z7416 u44 44) u80 80) u108 108),(R Z2236 u108 108),(R Z2236 u108 108)⟩,(R Z3050 u124 124)⟩,⟨⟨Z894,(R (R Z4934 u60 60) u124 124),Z894,Z894⟩,⟨(R u93 Z1534 93),Z6378,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u109 Z2420 109),Z7709,(R u109 Z2420 109),(R u109 Z2420 109)⟩,Z3372⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3489,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z941,Z5010,Z941,Z941⟩,⟨(R u93 Z1592 93),Z6524,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u49 Z2490 49),(R (R Z7776 u44 44) u108 108),(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨(R Z193 u72 72),Z3722,(R Z193 u72 72),(R Z193 u72 72)⟩,⟨(R u88 Z1132 88),Z5259,(R u88 Z1132 88),(R u88 Z1132 88)⟩,⟨Z1854,Z6793,Z1854,Z1854⟩,(R u120 Z2673 120)⟩,⟨⟨Z500,(R (R Z4746 u8 8) u72 72),Z500,Z500⟩,⟨Z1348,(R (R Z5569 u60 60) u124 124),Z1348,Z1348⟩,⟨Z2041,Z7120,Z2041,Z2041⟩,(R u120 (R u88 Z2886 88) 120)⟩,⟨⟨(R (R Z617 u80 80) u108 108),(R (R Z4836 u8 8) u72 72),(R (R Z617 u80 80) u108 108),(R (R Z617 u80 80) u108 108)⟩,⟨(R Z1461 u124 124),Z6064,(R Z1461 u124 124),(R Z1461 u124 124)⟩,⟨(R u109 Z2319 109),(R (R (R Z7472 u44 44) u80 80) u108 108),(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3211⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3542,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z992,Z5066,Z992,Z992⟩,⟨Z1723,Z6588,Z1723,Z1723⟩,⟨(R u49 Z2528 49),(R (R Z7824 u44 44) u108 108),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z282,Z3774,Z282,Z282⟩,⟨(R u88 Z1177 88),Z5317,(R u88 Z1177 88),(R u88 Z1177 88)⟩,⟨(R (R Z1920 u97 97) u103 103),Z6850,(R (R Z1920 u97 97) u103 103),(R (R Z1920 u97 97) u103 103)⟩,(R u120 Z2763 120)⟩,⟨⟨Z519,(R (R Z4766 u8 8) u72 72),Z519,Z519⟩,⟨Z1380,(R (R Z5714 u60 60) u124 124),Z1380,Z1380⟩,⟨Z2146,(R (R Z7258 u44 44) u108 108),Z2146,Z2146⟩,Z2978⟩,⟨⟨(R Z718 u80 80),(R (R Z4859 u8 8) u72 72),(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u93 Z1485 93),(R (R Z6144 u44 44) u108 108),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u45 Z2337 45),(R (R Z7550 u44 44) u108 108),(R u45 Z2337 45),(R u45 Z2337 45)⟩,Z3274⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3594,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1023,Z5141,Z1023,Z1023⟩,⟨(R Z1760 u97 97),(R (R Z6640 u44 44) u108 108),(R Z1760 u97 97),(R Z1760 u97 97)⟩,Z2575⟩,⟨⟨Z340,Z3852,Z340,Z340⟩,⟨(R u88 Z1238 88),(R (R Z5387 u60 60) u124 124),(R u88 Z1238 88),(R u88 Z1238 88)⟩,⟨Z1956,Z6982,Z1956,Z1956⟩,(R u39 Z2801 39)⟩,⟨⟨Z555,(R (R Z4786 u8 8) u72 72),Z555,Z555⟩,⟨Z1404,Z5800,Z1404,Z1404⟩,⟨Z2187,(R (R Z7370 u44 44) u108 108),Z2187,Z2187⟩,(R Z3021 u60 60)⟩,⟨⟨Z776,Z4904,Z776,Z776⟩,⟨(R u29 Z1505 29),Z6272,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u45 (R u39 Z2384 39) 45),Z7628,(R u45 (R u39 Z2384 39) 45),(R u45 (R u39 Z2384 39) 45)⟩,Z3320⟩⟩,⟨⟨⟨(R Z162 u8 8),Z3672,(R Z162 u8 8),(R Z162 u8 8)⟩,⟨(R u93 Z1077 93),Z5197,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1818,Z6734,Z1818,Z1818⟩,(R u113 Z2613 113)⟩,⟨⟨Z471,Z3882,Z471,Z471⟩,⟨Z1315,Z5462,Z1315,Z1315⟩,⟨(R u39 Z1980 39),Z7067,(R u39 Z1980 39),(R u39 Z1980 39)⟩,(R u120 (R u88 Z2870 88) 120)⟩,⟨⟨Z573,(R (R (R (R Z4810 u8 8) u60 60) u72 72) u124 124),Z573,Z573⟩,⟨Z1425,Z5978,Z1425,Z1425⟩,⟨(R Z2240 u108 108),(R (R (R Z7437 u44 44) u80 80) u108 108),(R Z2240 u108 108),(R Z2240 u108 108)⟩,(R u45 (R u29 Z3121 29) 45)⟩,⟨⟨(R Z905 u17 17),Z4954,(R Z905 u17 17),(R Z905 u17 17)⟩,⟨Z1553,Z6416,Z1553,Z1553⟩,⟨Z2445,Z7722,Z2445,Z2445⟩,Z3417⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),Z3503,(R (R (R u65 Z34 65) u81 81) u97 97),(R (R (R u65 Z34 65) u81 81) u97 97)⟩,⟨(R Z962 u17 17),Z5027,(R Z962 u17 17),(R Z962 u17 17)⟩,⟨Z1606,(R (R Z6542 u44 44) u108 108),Z1606,Z1606⟩,⟨(R u113 Z2507 113),(R (R Z7781 u44 44) u108 108),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3738,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u88 Z1137 88),(R (R Z5274 u60 60) u124 124),(R u88 Z1137 88),(R u88 Z1137 88)⟩,⟨Z1863,Z6800,Z1863,Z1863⟩,(R u113 Z2713 113)⟩,⟨⟨Z504,(R (R Z4751 u8 8) u72 72),Z504,Z504⟩,⟨Z1354,Z5597,Z1354,Z1354⟩,⟨(R u120 Z2073 120),Z7151,(R u120 Z2073 120),(R u120 Z2073 120)⟩,(R u49 Z2907 49)⟩,⟨⟨(R u45 (R u29 Z638 29) 45),(R (R Z4840 u8 8) u72 72),(R u45 (R u29 Z638 29) 45),(R u45 (R u29 Z638 29) 45)⟩,⟨(R Z1465 u124 124),(R (R Z6074 u44 44) u108 108),(R Z1465 u124 124),(R Z1465 u124 124)⟩,⟨(R u109 Z2323 109),(R (R Z7494 u44 44) u108 108),(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3235⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3564,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z999,Z5076,Z999,Z999⟩,⟨(R Z1735 u33 33),(R (R Z6602 u44 44) u108 108),(R Z1735 u33 33),(R Z1735 u33 33)⟩,⟨(R u49 Z2532 49),(R (R Z7832 u44 44) u108 108),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z292,Z3797,Z292,Z292⟩,⟨(R u88 Z1182 88),Z5340,(R u88 Z1182 88),(R u88 Z1182 88)⟩,⟨Z1930,(R (R Z6863 u44 44) u108 108),Z1930,Z1930⟩,Z2770⟩,⟨⟨Z539,(R (R Z4770 u8 8) u72 72),Z539,Z539⟩,⟨Z1388,Z5736,Z1388,Z1388⟩,⟨(R Z2159 u44 44),(R (R Z7273 u44 44) u108 108),(R Z2159 u44 44),(R Z2159 u44 44)⟩,Z2990⟩,⟨⟨Z722,(R (R (R (R Z4873 u8 8) u60 60) u72 72) u124 124),Z722,Z722⟩,⟨(R u93 Z1489 93),Z6184,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2357 109),(R (R Z7581 u44 44) u108 108),(R u109 Z2357 109),(R u109 Z2357 109)⟩,Z3294⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3615,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u88 Z1028 88),Z5147,(R u88 Z1028 88),(R u88 Z1028 88)⟩,⟨Z1765,(R (R Z6651 u44 44) u108 108),Z1765,Z1765⟩,(R u49 Z2579 49)⟩,⟨⟨(R (R Z350 u72 72) u103 103),Z3861,(R (R Z350 u72 72) u103 103),(R (R Z350 u72 72) u103 103)⟩,⟨(R u88 (R Z1248 u72 72) 88),Z5419,(R u88 (R Z1248 u72 72) 88),(R u88 (R Z1248 u72 72) 88)⟩,⟨Z1963,(R (R Z6994 u44 44) u108 108),Z1963,Z1963⟩,(R u39 Z2807 39)⟩,⟨⟨Z559,(R (R Z4790 u8 8) u72 72),Z559,Z559⟩,⟨Z1409,(R (R Z5851 u60 60) u124 124),Z1409,Z1409⟩,⟨Z2209,(R (R Z7382 u44 44) u108 108),Z2209,Z2209⟩,Z3042⟩,⟨⟨Z783,Z4915,Z783,Z783⟩,⟨(R u29 Z1509 29),(R Z6316 u80 80),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u45 Z2394 45),Z7697,(R u45 Z2394 45),(R u45 Z2394 45)⟩,Z3331⟩⟩,⟨⟨⟨(R Z166 u8 8),Z3680,(R Z166 u8 8),(R Z166 u8 8)⟩,⟨Z1095,Z5208,Z1095,Z1095⟩,⟨Z1824,Z6742,Z1824,Z1824⟩,(R u113 Z2617 113)⟩,⟨⟨Z478,Z3886,Z478,Z478⟩,⟨Z1323,Z5492,Z1323,Z1323⟩,⟨(R u39 Z1989 39),(R Z7073 u80 80),(R u39 Z1989 39),(R u39 Z1989 39)⟩,(R u120 Z2874 120)⟩,⟨⟨Z582,(R (R Z4815 u8 8) u72 72),Z582,Z582⟩,⟨(R Z1439 u60 60),Z6000,(R Z1439 u60 60),(R Z1439 u60 60)⟩,⟨(R u45 Z2299 45),(R (R (R Z7446 u44 44) u80 80) u108 108),(R u45 Z2299 45),(R u45 Z2299 45)⟩,(R u109 (R u93 Z3151 93) 109)⟩,⟨⟨Z920,(R (R Z4963 u60 60) u124 124),Z920,Z920⟩,⟨(R u29 Z1557 29),Z6428,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R Z2457 u44 44),Z7738,(R Z2457 u44 44),(R Z2457 u44 44)⟩,Z3451⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3528,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z980,(R (R Z5044 u60 60) u124 124),Z980,Z980⟩,⟨(R Z1630 u24 24),Z6556,(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u113 Z2515 113),(R (R Z7801 u44 44) u108 108),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z247,Z3759,Z247,Z247⟩,⟨Z1164,Z5296,Z1164,Z1164⟩,⟨(R Z1868 u108 108),Z6812,(R Z1868 u108 108),(R Z1868 u108 108)⟩,Z2731⟩,⟨⟨Z508,(R (R Z4755 u8 8) u72 72),Z508,Z508⟩,⟨Z1358,(R (R Z5635 u60 60) u124 124),Z1358,Z1358⟩,⟨(R Z2107 u33 33),(R (R Z7181 u44 44) u108 108),(R Z2107 u33 33),(R Z2107 u33 33)⟩,(R u113 Z2928 113)⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R Z4848 u8 8) u72 72),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u29 Z1472 29),Z6092,(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨Z2329,Z7516,Z2329,Z2329⟩,Z3258⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3575,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1009,(R (R Z5099 u60 60) u124 124),Z1009,Z1009⟩,⟨Z1750,Z6616,Z1750,Z1750⟩,(R u113 Z2552 113)⟩,⟨⟨(R Z296 u72 72),Z3813,(R Z296 u72 72),(R Z296 u72 72)⟩,⟨Z1193,Z5362,Z1193,Z1193⟩,⟨Z1937,(R (R Z6868 u44 44) u108 108),Z1937,Z1937⟩,(R u120 Z2774 120)⟩,⟨⟨Z544,(R (R Z4775 u8 8) u72 72),Z544,Z544⟩,⟨Z1392,(R (R Z5744 u60 60) u124 124),Z1392,Z1392⟩,⟨Z2171,(R Z7296 u80 80),Z2171,Z2171⟩,(R Z2994 u124 124)⟩,⟨⟨Z746,(R (R Z4887 u8 8) u72 72),Z746,Z746⟩,⟨(R u93 Z1495 93),Z6212,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2361 109),(R (R Z7598 u44 44) u108 108),(R u109 Z2361 109),(R u109 Z2361 109)⟩,(R u120 Z3304 120)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3620,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u88 Z1032 88),Z5163,(R u88 Z1032 88),(R u88 Z1032 88)⟩,⟨Z1800,Z6664,Z1800,Z1800⟩,(R u49 Z2589 49)⟩,⟨⟨(R u65 Z434 65),Z3874,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R Z1278 u17 17),(R (R Z5440 u60 60) u124 124),(R Z1278 u17 17),(R Z1278 u17 17)⟩,⟨Z1969,Z7010,Z1969,Z1969⟩,(R u120 Z2818 120)⟩,⟨⟨Z563,(R (R Z4797 u8 8) u72 72),Z563,Z563⟩,⟨Z1413,(R (R Z5867 u60 60) u124 124),Z1413,Z1413⟩,⟨Z2229,(R Z7405 u80 80),Z2229,Z2229⟩,(R Z3046 u124 124)⟩,⟨⟨Z790,Z4926,Z790,Z790⟩,⟨(R u93 Z1530 93),Z6350,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u45 Z2398 45),(R (R Z7705 u44 44) u108 108),(R u45 Z2398 45),(R u45 Z2398 45)⟩,Z3339⟩⟩,⟨⟨⟨Z181,Z3704,Z181,Z181⟩,⟨(R Z1117 u24 24),Z5226,(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨Z1831,Z6770,Z1831,Z1831⟩,(R (R Z2649 u56 56) u60 60)⟩,⟨⟨Z489,(R (R Z4736 u8 8) u72 72),Z489,Z489⟩,⟨Z1335,(R (R Z5507 u60 60) u124 124),Z1335,Z1335⟩,⟨(R u39 Z1998 39),(R Z7078 u80 80),(R u39 Z1998 39),(R u39 Z1998 39)⟩,(R u120 Z2878 120)⟩,⟨⟨Z594,(R (R (R (R Z4823 u8 8) u60 60) u72 72) u124 124),Z594,Z594⟩,⟨Z1444,Z6008,Z1444,Z1444⟩,⟨(R u45 Z2306 45),(R (R (R Z7461 u44 44) u80 80) u108 108),(R u45 Z2306 45),(R u45 Z2306 45)⟩,Z3181⟩,⟨⟨Z927,Z4977,Z927,Z927⟩,⟨(R u29 Z1567 29),Z6444,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R Z2461 u44 44),(R (R Z7748 u44 44) u108 108),(R Z2461 u44 44),(R Z2461 u44 44)⟩,Z3456⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),Z3464,(R (R (R u1 Z18 1) u17 17) u33 33),(R (R (R u1 Z18 1) u17 17) u33 33)⟩,⟨(R Z933 u81 81),Z5000,(R Z933 u81 81),(R Z933 u81 81)⟩,⟨(R u93 Z1583 93),(R (R Z6508 u44 44) u108 108),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R Z2485 u80 80),(R (R Z7769 u44 44) u108 108),(R Z2485 u80 80),(R Z2485 u80 80)⟩⟩,⟨⟨(R Z190 u72 72),Z3716,(R Z190 u72 72),(R Z190 u72 72)⟩,⟨(R u88 Z1122 88),Z5247,(R u88 Z1122 88),(R u88 Z1122 88)⟩,⟨Z1848,(R (R (R Z6786 u44 44) u80 80) u108 108),Z1848,Z1848⟩,(R (R Z2654 u56 56) u60 60)⟩,⟨⟨Z497,(R (R Z4741 u8 8) u72 72),Z497,Z497⟩,⟨Z1344,(R (R Z5539 u60 60) u124 124),Z1344,Z1344⟩,⟨(R u39 Z2031 39),Z7094,(R u39 Z2031 39),(R u39 Z2031 39)⟩,(R u120 Z2883 120)⟩,⟨⟨(R (R Z614 u80 80) u108 108),(R (R Z4829 u8 8) u72 72),(R (R Z614 u80 80) u108 108),(R (R Z614 u80 80) u108 108)⟩,⟨Z1453,Z6032,Z1453,Z1453⟩,⟨(R u109 Z2316 109),(R (R (R Z7469 u44 44) u80 80) u108 108),(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3207⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3536,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z988 u81 81),Z5057,(R Z988 u81 81),(R Z988 u81 81)⟩,⟨(R u88 Z1650 88),(R (R Z6576 u44 44) u108 108),(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨(R u49 Z2525 49),(R (R Z7821 u44 44) u108 108),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z267,Z3767,Z267,Z267⟩,⟨(R Z1172 u24 24),(R (R Z5310 u60 60) u124 124),(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨(R u109 Z1905 109),Z6843,(R u109 Z1905 109),(R u109 Z1905 109)⟩,(R Z2755 u56 56)⟩,⟨⟨Z513,(R (R Z4761 u8 8) u72 72),Z513,Z513⟩,⟨Z1369,(R (R Z5690 u60 60) u124 124),Z1369,Z1369⟩,⟨(R u109 Z2122 109),Z7240,(R u109 Z2122 109),(R u109 Z2122 109)⟩,Z2952⟩,⟨⟨Z696,(R (R (R (R Z4856 u8 8) u60 60) u72 72) u124 124),Z696,Z696⟩,⟨(R u29 Z1477 29),Z6132,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u45 Z2334 45),(R (R Z7546 u44 44) u108 108),(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3264⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3589,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1018,Z5127,Z1018,Z1018⟩,⟨Z1756,(R (R Z6632 u44 44) u108 108),Z1756,Z1756⟩,(R u113 Z2557 113)⟩,⟨⟨(R u39 Z315 39),Z3823,(R u39 Z315 39),(R u39 Z315 39)⟩,⟨(R u88 Z1232 88),(R (R Z5379 u60 60) u124 124),(R u88 Z1232 88),(R u88 Z1232 88)⟩,⟨Z1948,(R Z6943 u80 80),Z1948,Z1948⟩,Z2780⟩,⟨⟨Z550,(R (R Z4783 u8 8) u72 72),Z550,Z550⟩,⟨Z1400,(R (R Z5786 u60 60) u124 124),Z1400,Z1400⟩,⟨(R Z2184 u108 108),Z7351,(R Z2184 u108 108),(R Z2184 u108 108)⟩,Z2999⟩,⟨⟨(R Z772 u80 80),(R (R (R (R Z4901 u8 8) u60 60) u72 72) u124 124),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u29 Z1502 29),Z6244,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨Z2381,(R (R Z7613 u44 44) u108 108),Z2381,Z2381⟩,Z3317⟩⟩,⟨⟨⟨Z150,Z3641,Z150,Z150⟩,⟨(R u29 Z1051 29),(R (R Z5190 u60 60) u124 124),(R u29 Z1051 29),(R u29 Z1051 29)⟩,⟨(R (R Z1814 u97 97) u103 103),Z6700,(R (R Z1814 u97 97) u103 103),(R (R Z1814 u97 97) u103 103)⟩,(R u113 Z2604 113)⟩,⟨⟨Z455,Z3879,Z455,Z455⟩,⟨(R u93 Z1293 93),Z5453,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z1975,(R (R Z7019 u44 44) u108 108),Z1975,Z1975⟩,(R Z2839 u103 103)⟩,⟨⟨Z568,(R (R Z4802 u8 8) u72 72),Z568,Z568⟩,⟨Z1419,Z5964,Z1419,Z1419⟩,⟨(R Z2237 u108 108),(R Z7417 u80 80),(R Z2237 u108 108),(R Z2237 u108 108)⟩,Z3051⟩,⟨⟨Z896,Z4935,Z896,Z896⟩,⟨(R u93 Z1535 93),Z6380,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u109 Z2421 109),(R (R Z7712 u44 44) u108 108),(R u109 Z2421 109),(R u109 Z2421 109)⟩,Z3375⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3493,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z942,Z5022,Z942,Z942⟩,⟨(R u93 Z1593 93),Z6532,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u49 Z2492 49),(R (R Z7777 u44 44) u108 108),(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨(R u1 Z195 1),Z3733,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u88 Z1133 88),Z5262,(R u88 Z1133 88),(R u88 Z1133 88)⟩,⟨Z1856,Z6795,Z1856,Z1856⟩,(R Z2678 u124 124)⟩,⟨⟨Z501,(R (R (R (R Z4748 u8 8) u60 60) u72 72) u124 124),Z501,Z501⟩,⟨Z1349,(R (R Z5584 u60 60) u124 124),Z1349,Z1349⟩,⟨Z2067,Z7124,Z2067,Z2067⟩,(R u120 Z2887 120)⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R (R Z4837 u8 8) u72 72),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R Z1462 u124 124),Z6068,(R Z1462 u124 124),(R Z1462 u124 124)⟩,⟨(R u109 Z2320 109),(R (R (R Z7473 u44 44) u80 80) u108 108),(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z3216⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3543,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z993,(R (R Z5070 u60 60) u124 124),Z993,Z993⟩,⟨Z1729,Z6592,Z1729,Z1729⟩,⟨(R u49 Z2529 49),(R (R Z7825 u44 44) u108 108),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z283,Z3793,Z283,Z283⟩,⟨(R u88 Z1179 88),(R (R Z5324 u60 60) u124 124),(R u88 Z1179 88),(R u88 Z1179 88)⟩,⟨Z1924,(R (R Z6856 u44 44) u108 108),Z1924,Z1924⟩,(R u120 Z2764 120)⟩,⟨⟨Z522,(R (R Z4767 u8 8) u72 72),Z522,Z522⟩,⟨Z1381,(R (R Z5722 u60 60) u124 124),Z1381,Z1381⟩,⟨Z2156,(R (R Z7265 u44 44) u108 108),Z2156,Z2156⟩,Z2979⟩,⟨⟨(R Z719 u80 80),(R (R (R (R Z4865 u8 8) u60 60) u72 72) u124 124),(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u93 Z1486 93),Z6148,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u45 Z2338 45),(R (R Z7551 u44 44) u108 108),(R u45 Z2338 45),(R u45 Z2338 45)⟩,Z3280⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3595,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1024,Z5142,Z1024,Z1024⟩,⟨(R Z1761 u97 97),(R (R Z6644 u44 44) u108 108),(R Z1761 u97 97),(R Z1761 u97 97)⟩,(R u49 Z2576 49)⟩,⟨⟨Z343,Z3854,Z343,Z343⟩,⟨(R u120 (R u88 Z1240 88) 120),(R (R Z5415 u60 60) u124 124),(R u120 (R u88 Z1240 88) 120),(R u120 (R u88 Z1240 88) 120)⟩,⟨Z1957,Z6984,Z1957,Z1957⟩,Z2802⟩,⟨⟨Z556,(R (R Z4787 u8 8) u72 72),Z556,Z556⟩,⟨Z1406,(R (R Z5814 u60 60) u124 124),Z1406,Z1406⟩,⟨(R Z2188 u108 108),Z7376,(R Z2188 u108 108),(R Z2188 u108 108)⟩,(R Z3023 u60 60)⟩,⟨⟨Z778,Z4907,Z778,Z778⟩,⟨(R u29 Z1506 29),Z6288,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u45 Z2385 45),Z7689,(R u45 Z2385 45),(R u45 Z2385 45)⟩,Z3323⟩⟩,⟨⟨⟨(R Z163 u8 8),Z3675,(R Z163 u8 8),(R Z163 u8 8)⟩,⟨(R u93 Z1082 93),(R (R Z5205 u60 60) u124 124),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1819,Z6735,Z1819,Z1819⟩,(R u113 Z2614 113)⟩,⟨⟨Z472,Z3883,Z472,Z472⟩,⟨Z1317,Z5463,Z1317,Z1317⟩,⟨(R u39 Z1983 39),(R Z7068 u80 80),(R u39 Z1983 39),(R u39 Z1983 39)⟩,(R u120 Z2871 120)⟩,⟨⟨Z576,(R (R Z4811 u8 8) u72 72),Z576,Z576⟩,⟨Z1427,Z5980,Z1427,Z1427⟩,⟨Z2241,(R Z7438 u80 80),Z2241,Z2241⟩,(R u109 (R u93 Z3141 93) 109)⟩,⟨⟨(R Z906 u17 17),Z4955,(R Z906 u17 17),(R Z906 u17 17)⟩,⟨(R u29 Z1554 29),Z6420,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨Z2449,Z7733,Z2449,Z2449⟩,Z3427⟩⟩⟩,⟨⟨⟨⟨Z35,Z3505,Z35,Z35⟩,⟨Z967,Z5028,Z967,Z967⟩,⟨(R Z1627 u24 24),(R (R Z6544 u44 44) u108 108),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u113 Z2508 113),Z7784,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3741,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1140,(R (R Z5282 u60 60) u124 124),Z1140,Z1140⟩,⟨(R Z1865 u108 108),Z6807,(R Z1865 u108 108),(R Z1865 u108 108)⟩,(R u113 Z2714 113)⟩,⟨⟨Z505,(R (R Z4752 u8 8) u72 72),Z505,Z505⟩,⟨Z1355,(R (R Z5605 u60 60) u124 124),Z1355,Z1355⟩,⟨(R (R Z2078 u72 72) u103 103),(R (R Z7152 u44 44) u108 108),(R (R Z2078 u72 72) u103 103),(R (R Z2078 u72 72) u103 103)⟩,(R u49 Z2908 49)⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R (R Z4842 u8 8) u72 72),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u29 Z1468 29),(R (R Z6076 u44 44) u108 108),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u109 Z2325 109),Z7495,(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3237⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3566,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1003,(R (R Z5085 u60 60) u124 124),Z1003,Z1003⟩,⟨(R Z1736 u33 33),(R (R Z6604 u44 44) u108 108),(R Z1736 u33 33),(R Z1736 u33 33)⟩,(R u113 Z2549 113)⟩,⟨⟨Z293,Z3799,Z293,Z293⟩,⟨(R u88 Z1183 88),Z5342,(R u88 Z1183 88),(R u88 Z1183 88)⟩,⟨Z1931,(R (R Z6864 u44 44) u108 108),Z1931,Z1931⟩,(R u120 Z2771 120)⟩,⟨⟨Z541,(R (R Z4771 u8 8) u72 72),Z541,Z541⟩,⟨Z1389,Z5737,Z1389,Z1389⟩,⟨Z2161,(R (R Z7275 u44 44) u108 108),Z2161,Z2161⟩,Z2991⟩,⟨⟨Z724,(R (R Z4874 u8 8) u72 72),Z724,Z724⟩,⟨(R u93 Z1490 93),Z6200,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2358 109),Z7582,(R u109 Z2358 109),(R u109 Z2358 109)⟩,(R u120 Z3298 120)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3617,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1029,(R (R Z5154 u60 60) u124 124),Z1029,Z1029⟩,⟨(R u39 Z1770 39),(R (R Z6652 u44 44) u108 108),(R u39 Z1770 39),(R u39 Z1770 39)⟩,(R u49 Z2586 49)⟩,⟨⟨(R (R Z351 u72 72) u103 103),Z3866,(R (R Z351 u72 72) u103 103),(R (R Z351 u72 72) u103 103)⟩,⟨Z1254,(R (R Z5428 u60 60) u124 124),Z1254,Z1254⟩,⟨Z1966,(R (R Z7002 u44 44) u108 108),Z1966,Z1966⟩,(R Z2809 u56 56)⟩,⟨⟨Z560,(R (R Z4792 u8 8) u72 72),Z560,Z560⟩,⟨Z1410,(R (R Z5860 u60 60) u124 124),Z1410,Z1410⟩,⟨(R Z2210 u44 44),(R Z7398 u80 80),(R Z2210 u44 44),(R Z2210 u44 44)⟩,Z3043⟩,⟨⟨Z784,(R (R Z4918 u60 60) u124 124),Z784,Z784⟩,⟨(R u29 Z1510 29),(R (R (R Z6324 u44 44) u80 80) u108 108),(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u45 Z2395 45),(R (R Z7698 u44 44) u108 108),(R u45 Z2395 45),(R u45 Z2395 45)⟩,Z3333⟩⟩,⟨⟨⟨(R Z167 u8 8),Z3683,(R Z167 u8 8),(R Z167 u8 8)⟩,⟨Z1105,Z5211,Z1105,Z1105⟩,⟨Z1825,Z6743,Z1825,Z1825⟩,Z2626⟩,⟨⟨Z483,(R (R Z4733 u8 8) u72 72),Z483,Z483⟩,⟨Z1327,Z5493,Z1327,Z1327⟩,⟨(R u39 Z1990 39),(R Z7074 u80 80),(R u39 Z1990 39),(R u39 Z1990 39)⟩,(R u120 (R u88 Z2875 88) 120)⟩,⟨⟨(R Z588 u44 44),(R (R Z4816 u8 8) u72 72),(R Z588 u44 44),(R Z588 u44 44)⟩,⟨Z1440,(R (R Z6002 u44 44) u108 108),Z1440,Z1440⟩,⟨(R u45 Z2300 45),(R Z7453 u80 80),(R u45 Z2300 45),(R u45 Z2300 45)⟩,Z3158⟩,⟨⟨Z923,Z4964,Z923,Z923⟩,⟨(R u29 Z1564 29),Z6432,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R Z2458 u44 44),(R (R Z7741 u44 44) u108 108),(R Z2458 u44 44),(R Z2458 u44 44)⟩,Z3452⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3530,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z983 u81 81),Z5045,(R Z983 u81 81),(R Z983 u81 81)⟩,⟨(R Z1631 u24 24),Z6560,(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u113 (R (R Z2521 u81 81) u97 97) 113),(R (R Z7802 u44 44) u108 108),(R u113 (R (R Z2521 u81 81) u97 97) 113),(R u113 (R (R Z2521 u81 81) u97 97) 113)⟩⟩,⟨⟨Z255,Z3762,Z255,Z255⟩,⟨Z1167,Z5297,Z1167,Z1167⟩,⟨(R Z1869 u108 108),(R (R Z6832 u44 44) u108 108),(R Z1869 u108 108),(R Z1869 u108 108)⟩,Z2734⟩,⟨⟨Z509,(R (R Z4756 u8 8) u72 72),Z509,Z509⟩,⟨Z1359,(R (R Z5651 u60 60) u124 124),Z1359,Z1359⟩,⟨(R u109 Z2110 109),(R (R (R Z7195 u44 44) u80 80) u108 108),(R u109 Z2110 109),(R u109 Z2110 109)⟩,(R u113 Z2933 113)⟩,⟨⟨Z682,(R (R Z4849 u8 8) u72 72),Z682,Z682⟩,⟨(R u29 Z1473 29),Z6096,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u45 Z2330 45),Z7521,(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3259⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3577,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z1010 u24 24),Z5100,(R Z1010 u24 24),(R Z1010 u24 24)⟩,⟨Z1751,Z6620,Z1751,Z1751⟩,(R u113 Z2553 113)⟩,⟨⟨(R Z297 u72 72),Z3814,(R Z297 u72 72),(R Z297 u72 72)⟩,⟨Z1200,(R (R Z5370 u60 60) u124 124),Z1200,Z1200⟩,⟨Z1940,Z6869,Z1940,Z1940⟩,(R u120 Z2775 120)⟩,⟨⟨Z545,(R (R Z4777 u8 8) u72 72),Z545,Z545⟩,⟨Z1393,Z5746,Z1393,Z1393⟩,⟨Z2179,(R (R (R Z7300 u44 44) u80 80) u108 108),Z2179,Z2179⟩,(R Z2995 u124 124)⟩,⟨⟨Z747,(R (R Z4888 u8 8) u72 72),Z747,Z747⟩,⟨(R u93 Z1497 93),Z6216,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 Z2362 109),Z7599,(R u109 Z2362 109),(R u109 Z2362 109)⟩,(R u120 Z3305 120)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3632,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u88 Z1034 88),Z5164,(R u88 Z1034 88),(R u88 Z1034 88)⟩,⟨Z1801,Z6668,Z1801,Z1801⟩,(R u49 Z2590 49)⟩,⟨⟨(R u65 Z440 65),Z3875,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u93 Z1281 93),Z5441,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z1971,Z7011,Z1971,Z1971⟩,(R u120 Z2820 120)⟩,⟨⟨Z564,(R (R Z4798 u8 8) u72 72),Z564,Z564⟩,⟨Z1414,(R (R Z5872 u60 60) u124 124),Z1414,Z1414⟩,⟨Z2230,(R Z7410 u80 80),Z2230,Z2230⟩,(R Z3047 u124 124)⟩,⟨⟨Z793,Z4928,Z793,Z793⟩,⟨(R u93 Z1531 93),Z6352,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u109 Z2409 109),Z7706,(R u109 Z2409 109),(R u109 Z2409 109)⟩,Z3351⟩⟩,⟨⟨⟨Z182,Z3707,Z182,Z182⟩,⟨(R Z1118 u24 24),(R (R Z5232 u60 60) u124 124),(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨Z1834,(R (R Z6772 u44 44) u108 108),Z1834,Z1834⟩,(R (R Z2650 u56 56) u60 60)⟩,⟨⟨Z491,(R (R Z4737 u8 8) u72 72),Z491,Z491⟩,⟨Z1336,(R (R Z5518 u60 60) u124 124),Z1336,Z1336⟩,⟨(R u39 Z1999 39),(R Z7081 u80 80),(R u39 Z1999 39),(R u39 Z1999 39)⟩,(R u120 (R u88 Z2879 88) 120)⟩,⟨⟨Z599,(R (R Z4824 u8 8) u72 72),Z599,Z599⟩,⟨Z1445,Z6012,Z1445,Z1445⟩,⟨(R u45 Z2312 45),(R Z7462 u80 80),(R u45 Z2312 45),(R u45 Z2312 45)⟩,Z3182⟩,⟨⟨Z929,(R (R Z4988 u60 60) u124 124),Z929,Z929⟩,⟨(R u29 Z1568 29),Z6448,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨Z2475,(R (R Z7749 u44 44) u108 108),Z2475,Z2475⟩,Z3458⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3465,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z934 u81 81),Z5003,(R Z934 u81 81),(R Z934 u81 81)⟩,⟨(R u93 Z1590 93),Z6512,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R (R Z2486 u80 80) u108 108),Z7770,(R (R Z2486 u80 80) u108 108),(R (R Z2486 u80 80) u108 108)⟩⟩,⟨⟨Z191,Z3718,Z191,Z191⟩,⟨(R u88 Z1124 88),(R (R Z5255 u60 60) u124 124),(R u88 Z1124 88),(R u88 Z1124 88)⟩,⟨Z1850,(R Z6787 u80 80),Z1850,Z1850⟩,(R u120 Z2660 120)⟩,⟨⟨Z498,(R (R Z4742 u8 8) u72 72),Z498,Z498⟩,⟨Z1345,(R (R Z5556 u60 60) u124 124),Z1345,Z1345⟩,⟨(R u39 Z2032 39),Z7101,(R u39 Z2032 39),(R u39 Z2032 39)⟩,(R u120 (R u88 Z2884 88) 120)⟩,⟨⟨(R Z615 u108 108),(R (R Z4831 u8 8) u72 72),(R Z615 u108 108),(R Z615 u108 108)⟩,⟨Z1456,Z6036,Z1456,Z1456⟩,⟨(R u109 Z2317 109),(R (R (R Z7470 u44 44) u80 80) u108 108),(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3208⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3538,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z989,Z5061,Z989,Z989⟩,⟨(R Z1655 u80 80),Z6580,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u49 Z2526 49),(R (R Z7822 u44 44) u108 108),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R Z270 u8 8),Z3771,(R Z270 u8 8),(R Z270 u8 8)⟩,⟨(R Z1173 u24 24),(R (R Z5311 u60 60) u124 124),(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨(R u109 Z1906 109),Z6848,(R u109 Z1906 109),(R u109 Z1906 109)⟩,(R Z2757 u56 56)⟩,⟨⟨Z515,(R (R Z4763 u8 8) u72 72),Z515,Z515⟩,⟨Z1370,(R (R Z5705 u60 60) u124 124),Z1370,Z1370⟩,⟨(R Z2133 u97 97),(R (R Z7241 u44 44) u108 108),(R Z2133 u97 97),(R Z2133 u97 97)⟩,Z2965⟩,⟨⟨Z714,(R (R Z4857 u8 8) u72 72),Z714,Z714⟩,⟨(R u29 Z1483 29),Z6136,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u45 Z2335 45),(R (R Z7547 u44 44) u108 108),(R u45 Z2335 45),(R u45 Z2335 45)⟩,Z3267⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3591,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u88 Z1020 88),(R (R Z5135 u60 60) u124 124),(R u88 Z1020 88),(R u88 Z1020 88)⟩,⟨Z1757,(R (R Z6634 u44 44) u108 108),Z1757,Z1757⟩,(R u113 Z2558 113)⟩,⟨⟨(R u39 Z320 39),Z3830,(R u39 Z320 39),(R u39 Z320 39)⟩,⟨(R u120 (R u88 Z1234 88) 120),Z5380,(R u120 (R u88 Z1234 88) 120),(R u120 (R u88 Z1234 88) 120)⟩,⟨Z1949,(R Z6945 u80 80),Z1949,Z1949⟩,Z2785⟩,⟨⟨Z551,(R (R Z4784 u8 8) u72 72),Z551,Z551⟩,⟨Z1402,(R (R Z5787 u60 60) u124 124),Z1402,Z1402⟩,⟨(R Z2185 u108 108),(R (R Z7363 u44 44) u108 108),(R Z2185 u108 108),(R Z2185 u108 108)⟩,Z3011⟩,⟨⟨(R Z773 u80 80),(R (R (R (R Z4902 u8 8) u60 60) u72 72) u124 124),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u29 Z1503 29),Z6260,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨Z2382,(R (R Z7617 u44 44) u108 108),Z2382,Z2382⟩,Z3318⟩⟩,⟨⟨⟨Z156,Z3642,Z156,Z156⟩,⟨(R u93 Z1070 93),(R (R Z5191 u60 60) u124 124),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R Z1815 u97 97),(R (R Z6724 u44 44) u108 108),(R Z1815 u97 97),(R Z1815 u97 97)⟩,(R u113 Z2605 113)⟩,⟨⟨Z459,Z3880,Z459,Z459⟩,⟨(R Z1304 u81 81),Z5458,(R Z1304 u81 81),(R Z1304 u81 81)⟩,⟨Z1976,(R (R Z7021 u44 44) u108 108),Z1976,Z1976⟩,(R u120 Z2867 120)⟩,⟨⟨Z570,(R (R Z4804 u8 8) u72 72),Z570,Z570⟩,⟨Z1421,Z5974,Z1421,Z1421⟩,⟨(R Z2238 u108 108),(R Z7422 u80 80),(R Z2238 u108 108),(R Z2238 u108 108)⟩,Z3105⟩,⟨⟨Z898,(R (R Z4949 u60 60) u124 124),Z898,Z898⟩,⟨(R u93 Z1536 93),Z6408,(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u109 Z2424 109),(R (R Z7716 u44 44) u108 108),(R u109 Z2424 109),(R u109 Z2424 109)⟩,Z3384⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3498,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z959 u17 17),Z5023,(R Z959 u17 17),(R Z959 u17 17)⟩,⟨(R u93 Z1594 93),Z6536,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u49 (R (R Z2505 u17 17) u33 33) 49),(R (R Z7779 u44 44) u108 108),(R u49 (R (R Z2505 u17 17) u33 33) 49),(R u49 (R (R Z2505 u17 17) u33 33) 49)⟩⟩,⟨⟨(R u65 Z221 65),Z3735,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u88 Z1134 88),(R (R Z5265 u60 60) u124 124),(R u88 Z1134 88),(R u88 Z1134 88)⟩,⟨Z1857,Z6797,Z1857,Z1857⟩,(R u49 Z2682 49)⟩,⟨⟨Z502,(R (R Z4749 u8 8) u72 72),Z502,Z502⟩,⟨Z1350,(R (R Z5585 u60 60) u124 124),Z1350,Z1350⟩,⟨(R u120 Z2068 120),(R (R Z7130 u44 44) u108 108),(R u120 Z2068 120),(R u120 Z2068 120)⟩,(R u49 Z2895 49)⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R (R Z4838 u8 8) u72 72),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R Z1463 u124 124),Z6072,(R Z1463 u124 124),(R Z1463 u124 124)⟩,⟨(R u109 Z2321 109),(R Z7480 u80 80),(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3232⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3559,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z997,Z5071,Z997,Z997⟩,⟨Z1730,Z6596,Z1730,Z1730⟩,⟨(R u49 Z2530 49),(R (R Z7826 u44 44) u108 108),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z290,Z3794,Z290,Z290⟩,⟨(R u88 Z1180 88),Z5329,(R u88 Z1180 88),(R u88 Z1180 88)⟩,⟨Z1925,Z6857,Z1925,Z1925⟩,Z2768⟩,⟨⟨Z531,(R (R Z4768 u8 8) u72 72),Z531,Z531⟩,⟨Z1382,Z5732,Z1382,Z1382⟩,⟨(R Z2157 u44 44),Z7266,(R Z2157 u44 44),(R Z2157 u44 44)⟩,Z2982⟩,⟨⟨(R Z720 u80 80),(R (R Z4866 u8 8) u72 72),(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u93 Z1487 93),Z6160,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u45 Z2339 45),Z7556,(R u45 Z2339 45),(R u45 Z2339 45)⟩,(R u120 Z3292 120)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3613,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u88 Z1026 88),(R (R Z5145 u60 60) u124 124),(R u88 Z1026 88),(R u88 Z1026 88)⟩,⟨(R Z1762 u97 97),(R (R Z6648 u44 44) u108 108),(R Z1762 u97 97),(R Z1762 u97 97)⟩,(R u49 Z2577 49)⟩,⟨⟨(R (R Z348 u72 72) u103 103),Z3855,(R (R Z348 u72 72) u103 103),(R (R Z348 u72 72) u103 103)⟩,⟨(R u120 (R u88 Z1242 88) 120),(R (R Z5416 u60 60) u124 124),(R u120 (R u88 Z1242 88) 120),(R u120 (R u88 Z1242 88) 120)⟩,⟨Z1960,(R (R Z6985 u44 44) u108 108),Z1960,Z1960⟩,(R u39 Z2804 39)⟩,⟨⟨Z557,(R (R Z4788 u8 8) u72 72),Z557,Z557⟩,⟨Z1407,(R (R Z5815 u60 60) u124 124),Z1407,Z1407⟩,⟨Z2189,(R (R Z7377 u44 44) u108 108),Z2189,Z2189⟩,Z3037⟩,⟨⟨Z780,Z4910,Z780,Z780⟩,⟨(R u29 Z1507 29),(R Z6300 u80 80),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u45 Z2386 45),(R (R Z7690 u44 44) u108 108),(R u45 Z2386 45),(R u45 Z2386 45)⟩,Z3325⟩⟩,⟨⟨⟨(R Z164 u8 8),Z3677,(R Z164 u8 8),(R Z164 u8 8)⟩,⟨(R u93 Z1083 93),Z5206,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1821,Z6739,Z1821,Z1821⟩,(R u113 Z2615 113)⟩,⟨⟨Z475,Z3884,Z475,Z475⟩,⟨Z1321,(R (R Z5478 u60 60) u124 124),Z1321,Z1321⟩,⟨(R u39 Z1984 39),(R Z7069 u80 80),(R u39 Z1984 39),(R u39 Z1984 39)⟩,(R u120 Z2872 120)⟩,⟨⟨Z577,(R (R Z4812 u8 8) u72 72),Z577,Z577⟩,⟨Z1430,Z5992,Z1430,Z1430⟩,⟨(R u45 Z2297 45),(R Z7440 u80 80),(R u45 Z2297 45),(R u45 Z2297 45)⟩,(R u109 (R u93 Z3147 93) 109)⟩,⟨⟨(R Z907 u17 17),Z4957,(R Z907 u17 17),(R Z907 u17 17)⟩,⟨(R u29 Z1555 29),(R (R Z6424 u44 44) u108 108),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨Z2455,(R (R Z7734 u44 44) u108 108),Z2455,Z2455⟩,Z3433⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3506,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z970,(R (R Z5039 u60 60) u124 124),Z970,Z970⟩,⟨(R Z1628 u24 24),Z6548,(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u113 Z2511 113),(R (R Z7797 u44 44) u108 108),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3756,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1146,Z5283,Z1146,Z1146⟩,⟨(R Z1866 u108 108),Z6809,(R Z1866 u108 108),(R Z1866 u108 108)⟩,(R u113 Z2719 113)⟩,⟨⟨Z506,(R (R Z4753 u8 8) u72 72),Z506,Z506⟩,⟨Z1356,Z5606,Z1356,Z1356⟩,⟨Z2083,(R (R Z7153 u44 44) u108 108),Z2083,Z2083⟩,(R u113 Z2921 113)⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R (R (R (R Z4846 u8 8) u60 60) u72 72) u124 124),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u29 Z1469 29),Z6080,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u109 Z2326 109),Z7500,(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3242⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3568,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1004,Z5090,Z1004,Z1004⟩,⟨(R Z1737 u33 33),Z6608,(R Z1737 u33 33),(R Z1737 u33 33)⟩,(R u113 Z2550 113)⟩,⟨⟨(R Z294 u72 72),Z3800,(R Z294 u72 72),(R Z294 u72 72)⟩,⟨(R u88 Z1184 88),(R (R Z5349 u60 60) u124 124),(R u88 Z1184 88),(R u88 Z1184 88)⟩,⟨Z1934,(R (R Z6865 u44 44) u108 108),Z1934,Z1934⟩,(R u120 Z2772 120)⟩,⟨⟨Z542,(R (R Z4772 u8 8) u72 72),Z542,Z542⟩,⟨Z1390,(R (R Z5740 u60 60) u124 124),Z1390,Z1390⟩,⟨(R Z2162 u44 44),(R (R Z7276 u44 44) u108 108),(R Z2162 u44 44),(R Z2162 u44 44)⟩,Z2992⟩,⟨⟨Z729,(R (R Z4875 u8 8) u72 72),Z729,Z729⟩,⟨(R u93 Z1492 93),Z6204,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 Z2359 109),Z7587,(R u109 Z2359 109),(R u109 Z2359 109)⟩,(R u120 Z3299 120)⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3618,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1030,Z5158,Z1030,Z1030⟩,⟨(R Z1789 u33 33),Z6656,(R Z1789 u33 33),(R Z1789 u33 33)⟩,(R u49 Z2587 49)⟩,⟨⟨(R u1 Z408 1),Z3868,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u29 Z1255 29),Z5430,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z1967,Z7003,Z1967,Z1967⟩,(R u120 Z2815 120)⟩,⟨⟨Z561,(R (R Z4794 u8 8) u72 72),Z561,Z561⟩,⟨Z1411,(R (R Z5861 u60 60) u124 124),Z1411,Z1411⟩,⟨(R Z2211 u44 44),(R Z7400 u80 80),(R Z2211 u44 44),(R Z2211 u44 44)⟩,Z3044⟩,⟨⟨Z787,Z4919,Z787,Z787⟩,⟨(R u93 Z1527 93),(R Z6328 u80 80),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u45 (R u39 Z2396 39) 45),Z7699,(R u45 (R u39 Z2396 39) 45),(R u45 (R u39 Z2396 39) 45)⟩,Z3335⟩⟩,⟨⟨⟨Z175,Z3684,Z175,Z175⟩,⟨Z1114,(R (R Z5219 u60 60) u124 124),Z1114,Z1114⟩,⟨Z1828,(R (R Z6757 u44 44) u108 108),Z1828,Z1828⟩,Z2628⟩,⟨⟨Z486,(R (R Z4734 u8 8) u72 72),Z486,Z486⟩,⟨Z1328,(R (R Z5496 u60 60) u124 124),Z1328,Z1328⟩,⟨(R u39 Z1993 39),(R (R (R Z7075 u44 44) u80 80) u108 108),(R u39 Z1993 39),(R u39 Z1993 39)⟩,(R u120 (R u88 Z2876 88) 120)⟩,⟨⟨(R Z591 u44 44),(R (R Z4817 u8 8) u72 72),(R Z591 u44 44),(R Z591 u44 44)⟩,⟨Z1441,(R (R Z6004 u44 44) u108 108),Z1441,Z1441⟩,⟨(R u45 Z2301 45),(R (R (R Z7454 u44 44) u80 80) u108 108),(R u45 Z2301 45),(R u45 Z2301 45)⟩,Z3169⟩,⟨⟨Z924,Z4970,Z924,Z924⟩,⟨(R u29 Z1565 29),Z6436,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨Z2459,Z7742,Z2459,Z2459⟩,Z3454⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z3531,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z984 u81 81),(R (R Z5048 u60 60) u124 124),(R Z984 u81 81),(R Z984 u81 81)⟩,⟨(R Z1632 u24 24),Z6564,(R Z1632 u24 24),(R Z1632 u24 24)⟩,⟨Z2522,Z7803,Z2522,Z2522⟩⟩,⟨⟨Z256,Z3763,Z256,Z256⟩,⟨(R Z1169 u24 24),(R (R Z5300 u60 60) u124 124),(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨(R Z1870 u108 108),Z6833,(R Z1870 u108 108),(R Z1870 u108 108)⟩,Z2743⟩,⟨⟨Z510,(R (R Z4757 u8 8) u72 72),Z510,Z510⟩,⟨Z1360,Z5656,Z1360,Z1360⟩,⟨(R u109 Z2115 109),(R (R Z7208 u44 44) u108 108),(R u109 Z2115 109),(R u109 Z2115 109)⟩,(R u113 Z2934 113)⟩,⟨⟨Z693,(R (R Z4850 u8 8) u72 72),Z693,Z693⟩,⟨(R u29 Z1474 29),Z6119,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u45 Z2331 45),(R (R Z7532 u44 44) u108 108),(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3260⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3581,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R Z1011 u24 24),Z5106,(R Z1011 u24 24),(R Z1011 u24 24)⟩,⟨Z1752,Z6624,Z1752,Z1752⟩,(R u113 Z2554 113)⟩,⟨⟨(R Z299 u72 72),Z3816,(R Z299 u72 72),(R Z299 u72 72)⟩,⟨(R u88 Z1228 88),Z5372,(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨Z1943,Z6874,Z1943,Z1943⟩,(R u120 Z2776 120)⟩,⟨⟨Z546,(R (R Z4779 u8 8) u72 72),Z546,Z546⟩,⟨Z1394,(R (R Z5750 u60 60) u124 124),Z1394,Z1394⟩,⟨Z2180,(R Z7306 u80 80),Z2180,Z2180⟩,(R Z2996 u124 124)⟩,⟨⟨Z748,(R (R (R (R Z4891 u8 8) u60 60) u72 72) u124 124),Z748,Z748⟩,⟨(R u93 Z1498 93),Z6228,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u109 Z2363 109),Z7606,(R u109 Z2363 109),(R u109 Z2363 109)⟩,Z3306⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3633,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1035,(R (R Z5175 u60 60) u124 124),Z1035,Z1035⟩,⟨Z1811,Z6672,Z1811,Z1811⟩,(R u49 Z2591 49)⟩,⟨⟨(R u65 Z441 65),Z3876,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u93 Z1286 93),Z5442,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z1972,Z7015,Z1972,Z1972⟩,(R u120 Z2822 120)⟩,⟨⟨Z565,(R (R Z4799 u8 8) u72 72),Z565,Z565⟩,⟨Z1415,(R (R Z5926 u44 44) u108 108),Z1415,Z1415⟩,⟨Z2232,(R Z7412 u80 80),Z2232,Z2232⟩,(R Z3048 u124 124)⟩,⟨⟨Z796,Z4930,Z796,Z796⟩,⟨(R u93 Z1532 93),Z6360,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u109 Z2411 109),Z7707,(R u109 Z2411 109),(R u109 Z2411 109)⟩,Z3357⟩⟩,⟨⟨⟨Z187,Z3708,Z187,Z187⟩,⟨(R Z1119 u24 24),Z5233,(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨Z1837,(R Z6779 u80 80),Z1837,Z1837⟩,(R Z2651 u56 56)⟩,⟨⟨Z492,(R (R Z4738 u8 8) u72 72),Z492,Z492⟩,⟨Z1341,Z5521,Z1341,Z1341⟩,⟨(R u39 Z2001 39),Z7082,(R u39 Z2001 39),(R u39 Z2001 39)⟩,(R u120 Z2880 120)⟩,⟨⟨Z605,(R (R Z4825 u8 8) u72 72),Z605,Z605⟩,⟨Z1447,Z6020,Z1447,Z1447⟩,⟨(R u109 Z2313 109),(R Z7464 u80 80),(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3183⟩,⟨⟨(R Z930 u81 81),Z4991,(R Z930 u81 81),(R Z930 u81 81)⟩,⟨(R u29 Z1569 29),Z6496,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R Z2482 u108 108),(R (R Z7752 u44 44) u108 108),(R Z2482 u108 108),(R Z2482 u108 108)⟩,Z3460⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27186 ok27186)
