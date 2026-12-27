import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H3_R1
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
private def s23464 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 95667712540696) (lf 57349) (lf 57349)) (node (lf 127005875364007) (lf 9371909858729212428340) (lf 127005875364007) (lf 127005875364007)) (node (lf 57729796874311) (lf 129752439291926) (lf 57729796874311) (lf 57729796874311)) (lf 14020088513050138345532)) (node (node (lf 42334217707533) (lf 7379508363183486566428) (lf 42334217707533) (lf 42334217707533)) (node (lf 26941189349391) (lf 138552156323916) (lf 26941189349391) (lf 26941189349391)) (node (lf 14295916691) (lf 936856480001851448) (lf 14295916691) (lf 14295916691)) (lf 3506491)) (node (node (lf 936828446616682632) (lf 105563719991326) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 103366241173652) (lf 137998642249748) (lf 103366241173652) (lf 103366241173652)) (lf 6241755165) (lf 3449251)) (node (node (lf 118209782210711) (lf 9371900847131911159852) (lf 118209782210711) (lf 118209782210711)) (node (lf 12685058221) (lf 78074452492296) (lf 12685058221) (lf 12685058221)) (lf 1621353597059760200) (lf 98965710602256))) (node (node (node (lf 13221568645) (lf 7822284261949826400280) (lf 13221568645) (lf 13221568645)) (node (lf 3825606693) (lf 116560447045686) (lf 3825606693) (lf 3825606693)) (node (lf 1663051) (lf 96768163708966) (lf 1663051) (lf 1663051)) (lf 3187075)) (node (node (lf 112710479093893) (lf 109961632350236) (lf 112710479093893) (lf 112710479093893)) (node (lf 131403384971407) (lf 138552827412566) (lf 131403384971407) (lf 131403384971407)) (lf 12617996332616565440534) (lf 3293515)) (node (node (lf 29139004465171) (lf 9298113863140357341214) (lf 29139004465171) (lf 29139004465171)) (node (lf 855784546461073558) (lf 1269864) (lf 855784546461073558) (lf 855784546461073558)) (lf 6376054815) (lf 5756068777307456864272)) (node (node (lf 84122774184073) (lf 100067235512366) (lf 84122774184073) (lf 84122774184073)) (node (lf 8523341871) (lf 114358336749576) (lf 8523341871) (lf 8523341871)) (lf 130307900154029) (lf 9371810759746200797200))) (node (node (node (lf 10134610055) (lf 9298113859841822457880) (lf 10134610055) (lf 10134610055)) (node (lf 11745452171) (lf 7822338327135587500096) (lf 11745452171) (lf 11745452171)) (node (lf 100344827939109294114947084) (lf 966712) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 3391763)) (node (node (lf 87420906365063) (lf 9371900838335818137628) (lf 87420906365063) (lf 87420906365063)) (node (lf 4362477585) (lf 1130480481410842632) (lf 4362477585) (lf 4362477585)) (lf 1843353) (lf 3375457)) (node (node (lf 117108525703317) (lf 7822230229749414133804) (lf 117108525703317) (lf 117108525703317)) (node (lf 417835) (lf 96767425577008) (lf 417835) (lf 417835)) (lf 942187) (lf 7822122127965194256400)) (node (node (lf 85837127663780156267462668) (lf 139649654702126) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 1441187619047669808) (lf 891787497708126216) (lf 1441187619047669808) (lf 1441187619047669808)) (lf 140203773485231) (lf 9372080975723843518480))) (node (node (node (lf 900803497552822404) (lf 6420241642551826022428) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 97318390292645) (lf 9372081002112122585152) (lf 97318390292645) (lf 97318390292645)) (node (lf 53331750395921) (lf 966760) (lf 53331750395921) (lf 53331750395921)) (lf 3195173)) (node (node (lf 44531361882121) (lf 7822203200455068467230) (lf 44531361882121) (lf 44531361882121)) (node (lf 16308936883) (lf 137997837058056) (lf 16308936883) (lf 16308936883)) (lf 1827019) (lf 3309929)) (node (node (lf 47832447000599) (lf 7822320301741961707564) (lf 47832447000599) (lf 47832447000599)) (node (lf 2056347) (lf 16845291576) (lf 2056347) (lf 2056347)) (lf 7852564517) (lf 94567664025616)) (node (node (lf 8191210140077751713934) (lf 109963242962996) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 954875284611965060) (lf 114358739402766) (lf 954875284611965060) (lf 954875284611965060)) (lf 69826975260759) (lf 7084261376612771282968)))) (node (node (node (node (lf 1204357) (lf 7084360455804573614104) (lf 1204357) (lf 1204357)) (node (lf 126456052375686) (lf 105565330604086) (lf 126456052375686) (lf 126456052375686)) (node (lf 44535120437257) (lf 1062931982679736342) (lf 44535120437257) (lf 44535120437257)) (lf 69826975227999)) (node (node (lf 86321394720907) (lf 9297969746852769595420) (lf 86321394720907) (lf 86321394720907)) (node (lf 61026184060943) (lf 9298113888429124780108) (lf 61026184060943) (lf 61026184060943)) (node (lf 1744981) (lf 114356189265976) (lf 1744981) (lf 1744981)) (lf 3408193)) (node (node (lf 936845489248239752) (lf 112160789856286) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 1499191) (lf 1130533258909286422) (lf 1499191) (lf 1499191)) (lf 14832804045) (lf 3391869)) (node (node (lf 7896026202252887867526) (lf 139649520484396) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 16980091053) (lf 666607518621007880) (lf 16980091053) (lf 16980091053)) (lf 15906726091) (lf 7379517363785671557136))) (node (node (node (lf 11074183301) (lf 112160387203096) (lf 11074183301) (lf 11074183301)) (node (lf 7046897701) (lf 139650191573046) (lf 7046897701) (lf 7046897701)) (node (lf 15772262603) (lf 130853024677926) (lf 15772262603) (lf 15772262603)) (lf 3318163)) (node (node (lf 7526974222789667537028) (lf 7822338307344378200092) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 8781505959783715651726) (lf 2080894) (lf 8781505959783715651726) (lf 8781505959783715651726)) (lf 999917328870719638) (lf 3178833)) (node (node (lf 46732801155093) (lf 138549069316126) (lf 46732801155093) (lf 46732801155093)) (node (lf 4362543159) (lf 16846274670) (lf 4362543159) (lf 4362543159)) (lf 14967038111) (lf 7084234350616960499728)) (node (node (lf 84122707067016) (lf 105564793733166) (lf 84122707067016) (lf 84122707067016)) (node (lf 12953575583) (lf 9127772168) (lf 12953575583) (lf 12953575583)) (lf 139104127393965) (lf 7822338300747308433424))) (node (node (node (lf 13355901063) (lf 138548666662936) (lf 13355901063) (lf 13355901063)) (node (lf 26941055131661) (lf 116561118134336) (lf 26941055131661) (lf 26941055131661)) (node (lf 130306155323589) (lf 129755526299716) (lf 130306155323589) (lf 130306155323589)) (lf 3490073)) (node (node (lf 96217938911367) (lf 138548935098396) (lf 96217938911367) (lf 96217938911367)) (node (lf 106114751766673) (lf 16845438984) (lf 106114751766673) (lf 106114751766673)) (lf 761931) (lf 3490145)) (node (node (lf 117108525670533) (lf 7527091331768779194412) (lf 117108525670533) (lf 117108525670533)) (node (lf 1548459) (lf 1130517867491098672) (lf 1548459) (lf 1548459)) (lf 1990885) (lf 6641539514444890226704)) (node (node (lf 990895282651873420) (lf 9371909855430677545006) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 46734412161093) (lf 7674728314962298044424) (lf 46734412161093) (lf 46734412161093)) (lf 131407344877742) (lf 7084252369413516525592))) (node (node (node (lf 5033287691) (lf 7379472334386467536924) (lf 5033287691) (lf 5033287691)) (node (lf 97318390243469) (lf 116561655005256) (lf 97318390243469) (lf 97318390243469)) (node (lf 123709085556881) (lf 747687701855387684) (lf 123709085556881) (lf 123709085556881)) (lf 3391789)) (node (node (lf 10035389090457605750792) (lf 6715425577628246376478) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 1482805) (lf 1130511268005314572) (lf 1482805) (lf 1482805)) (lf 2056395) (lf 3285391)) (node (node (lf 87421443301523) (lf 112161729380396) (lf 87421443301523) (lf 87421443301523)) (node (lf 4362575917) (lf 1130533261996294212) (lf 4362575917) (lf 4362575917)) (lf 1892455) (lf 6641611572038928285712)) (node (node (lf 99517413499013) (lf 7896125296833490157620) (lf 99517413499013) (lf 99517413499013)) (node (lf 1630279) (lf 114359142055956) (lf 1630279) (lf 1630279)) (lf 69826975031351) (lf 6641602569237720039448)))) (node (node (node (node (lf 80273610948740) (lf 98966247473176) (lf 80273610948740) (lf 80273610948740)) (node (lf 2617548809) (lf 7896107283534492270646) (lf 2617548809) (lf 2617548809)) (node (lf 14027399367) (lf 91270471270436) (lf 14027399367) (lf 14027399367)) (lf 2089213)) (node (node (lf 112710479093899) (lf 7822239228152575868956) (lf 112710479093899) (lf 112710479093899)) (node (lf 91277957943850287122169894) (lf 138552156323916) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 12544308438262509879316) (lf 936857581124190278) (lf 12544308438262509879316) (lf 12544308438262509879316)) (lf 3522881)) (node (node (lf 10134659219) (lf 9298077834343338311710) (lf 10134659219) (lf 10134659219)) (node (lf 65424633159703) (lf 16845684774) (lf 65424633159703) (lf 65424633159703)) (lf 14832738461) (lf 3506557)) (node (node (lf 13745439023113) (lf 98967723868206) (lf 13745439023113) (lf 13745439023113)) (node (lf 4362592311) (lf 7674521149379438624776) (lf 4362592311) (lf 4362592311)) (lf 1941613) (lf 100065222246416))) (node (node (node (lf 4764803079) (lf 9298077831044803428376) (lf 4764803079) (lf 4764803079)) (node (lf 7046832137) (lf 9371900852629469298742) (lf 7046832137) (lf 7046832137)) (node (lf 44535388921925) (lf 129754184122416) (lf 44535388921925) (lf 44535388921925)) (lf 3514795)) (node (node (lf 1171471) (lf 116558702215196) (lf 1171471) (lf 1171471)) (node (lf 35737416622125) (lf 9371909876321398472788) (lf 35737416622125) (lf 35737416622125)) (lf 1843415) (lf 3424597)) (node (node (lf 83418980840614172431630340) (lf 95669054717996) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 35737953542169) (lf 137999849816102) (lf 35737953542169) (lf 35737953542169)) (lf 1585320401457348688) (lf 83572547584016)) (node (node (lf 1286299) (lf 9298059828740921819182) (lf 1286299) (lf 1286299)) (node (lf 12819226783) (lf 6494001586253917896712) (lf 12819226783) (lf 12819226783)) (lf 1135037413930401964) (lf 1179664))) (node (node (node (lf 4899086345) (lf 6715326497336932417564) (lf 4899086345) (lf 4899086345)) (node (lf 59926672416805) (lf 139650862661696) (lf 59926672416805) (lf 59926672416805)) (node (lf 8707854109071898132676) (lf 129755660517446) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 3490077)) (node (node (lf 783713206178758790) (lf 7527046288075924013086) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 105564995960976) (lf 85221278416904) (lf 105564995960976) (lf 105564995960976)) (lf 680011) (lf 3195235)) (node (node (lf 7822230220957885309074) (lf 100067101294636) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 1564843) (lf 1130534360165761072) (lf 1564843) (lf 1564843)) (lf 133056612319460) (lf 86871082516496)) (node (node (lf 10551960982613777399822) (lf 7084369478396991160372) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 11953940561512800755716) (lf 936823496263729160) (lf 11953940561512800755716) (lf 11953940561512800755716)) (lf 137455262646450) (lf 7822122132363240767512))) (node (node (node (lf 11476787339) (lf 9297933718055750565916) (lf 11476787339) (lf 11476787339)) (node (lf 130303739076749) (lf 9371900862525073948744) (lf 130303739076749) (lf 130303739076749)) (node (lf 123159329734800) (lf 90166933258276) (lf 123159329734800) (lf 123159329734800)) (lf 3277107)) (node (node (lf 97316511015049) (lf 7084369466302363254814) (lf 97316511015049) (lf 97316511015049)) (node (lf 64325255864341) (lf 1130511268139532302) (lf 64325255864341) (lf 64325255864341)) (lf 6510321749) (lf 3178869)) (node (node (lf 118208171548823) (lf 116559775957036) (lf 118208171548823) (lf 118208171548823)) (node (lf 4094074909) (lf 1130533262130511942) (lf 4094074909) (lf 4094074909)) (lf 7047274535) (lf 7527055287578597376016)) (node (node (lf 125356406571173) (lf 116560312827956) (lf 125356406571173) (lf 125356406571173)) (node (lf 117661167575174) (lf 7674737328758622568468) (lf 117661167575174) (lf 117661167575174)) (lf 1040507) (lf 7895981166252251250712)))) (node (node (node (node (lf 4630683653) (lf 7822239225953552613400) (lf 4630683653) (lf 4630683653)) (node (lf 7046832167) (lf 7896125297933001785398) (lf 7046832167) (lf 7046832167)) (node (lf 114912455598217) (lf 114360215797796) (lf 114912455598217) (lf 114912455598217)) (lf 2072769)) (node (node (lf 95118293082253) (lf 7822284264148849655836) (lf 95118293082253) (lf 95118293082253)) (node (lf 97318524477583) (lf 1736788) (lf 97318524477583) (lf 97318524477583)) (lf 990909030104334484) (lf 3162439)) (node (node (lf 14161207443) (lf 1294366) (lf 14161207443) (lf 14161207443)) (node (lf 104465887019174) (lf 2056248) (lf 104465887019174) (lf 104465887019174)) (lf 6510338135) (lf 3408255)) (node (node (lf 1261021641035644936) (lf 7527091332868290822190) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 4228309039) (lf 96766150443016) (lf 4228309039) (lf 4228309039)) (lf 13429788191944845590604) (lf 105562780467216))) (node (node (node (lf 9597689991) (lf 1245208) (lf 9597689991) (lf 9597689991)) (node (lf 3154485291) (lf 139650191573046) (lf 3154485291) (lf 3154485291)) (node (lf 44535388872717) (lf 13288128568) (lf 44535388872717) (lf 44535388872717)) (lf 3326223)) (node (node (lf 25840603750407) (lf 139648446742556) (lf 25840603750407) (lf 25840603750407)) (node (lf 35737416622097) (lf 138552827412566) (lf 35737416622097) (lf 35737416622097)) (lf 1745097) (lf 3359067)) (node (node (lf 117108525670547) (lf 7084360466799689891884) (lf 117108525670547) (lf 117108525670547)) (node (lf 499763) (lf 137999850209318) (lf 499763) (lf 499763)) (lf 193520556802128) (lf 6346382602065745772560)) (node (node (lf 1286173) (lf 116559910174766) (lf 1286173) (lf 1286173)) (node (lf 11806208975238779568176) (lf 792708304966385672) (lf 11806208975238779568176) (lf 11806208975238779568176)) (lf 69826438324271) (lf 9298113855443775946768))) (node (node (node (lf 110511187435657) (lf 7822131141761518780444) (lf 110511187435657) (lf 110511187435657)) (node (lf 90673421238059478307651620) (lf 9371900858127027437632) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 8707854107422429315212) (lf 130855843250256) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 3440927)) (node (node (lf 26939175854089) (lf 9297933719155262193694) (lf 26939175854089) (lf 26939175854089)) (node (lf 3691405331) (lf 137997836943368) (lf 3691405331) (lf 3691405331)) (lf 1810635) (lf 3342691)) (node (node (lf 17044108140563) (lf 105564659515436) (lf 17044108140563) (lf 17044108140563)) (node (lf 1466523) (lf 10402725944) (lf 1466523) (lf 1466523)) (lf 7047258181) (lf 6420241635954756255760)) (node (node (lf 855771350710796430) (lf 7896071253637961613364) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 125907840344261) (lf 114358605185036) (lf 125907840344261) (lf 125907840344261)) (lf 68727329300533) (lf 9371648634557661675544))) (node (node (node (lf 24740152582155) (lf 95667980976156) (lf 24740152582155) (lf 24740152582155)) (node (lf 8707709976289488486540) (lf 139651399532616) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 5704933395) (lf 91266444886054) (lf 5704933395) (lf 5704933395)) (lf 3359031)) (node (node (lf 114908697043081) (lf 9371765731446508404766) (lf 114908697043081) (lf 114908697043081)) (node (lf 99517816152213) (lf 1130534357884059662) (lf 99517816152213) (lf 99517816152213)) (lf 6241820749) (lf 3211639)) (node (node (lf 118208171532435) (lf 139649520484396) (lf 118208171532435) (lf 118208171532435)) (node (lf 8389107741) (lf 16845275240) (lf 8389107741) (lf 8389107741)) (lf 16040911047) (lf 9371729694952907980816)) (node (node (lf 1368103) (lf 139650057355316) (lf 1368103) (lf 1368103)) (node (lf 1646665) (lf 10066788374) (lf 1646665) (lf 1646665)) (lf 2056427) (lf 6641611576436974796824))))) (node (node (node (node (node (lf 1161938600137375748) (lf 9297942723055982067736) (lf 1161938600137375748) (lf 1161938600137375748)) (node (lf 100067236438150) (lf 138550545711156) (lf 100067236438150) (lf 100067236438150)) (node (lf 44535120453641) (lf 792716001547780118) (lf 44535120453641) (lf 44535120453641)) (lf 114852565098911132447113276)) (node (node (lf 24740957888517) (lf 98966515908636) (lf 24740957888517) (lf 24740957888517)) (node (lf 61026184060971) (lf 139651667968076) (lf 61026184060971) (lf 61026184060971)) (node (lf 16309215443) (lf 107759119401016) (lf 16309215443) (lf 16309215443)) (lf 3522875)) (node (node (lf 7674638247921714299016) (lf 9298023791147809767454) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 99517749035156) (lf 1130533258775068692) (lf 99517749035156) (lf 99517749035156)) (lf 8389369885) (lf 3187075)) (node (node (lf 118209782145159) (lf 117659287601196) (lf 118209782145159) (lf 118209782145159)) (node (lf 12685058205) (lf 81372987424776) (lf 12685058205) (lf 12685058205)) (lf 7449976939) (lf 9297969740255699828752))) (node (node (node (lf 10000375941) (lf 105563317338136) (lf 10000375941) (lf 10000375941)) (node (lf 3288637449) (lf 117659958689846) (lf 3288637449) (lf 3288637449)) (node (lf 7181279307) (lf 11140530214) (lf 7181279307) (lf 7181279307)) (lf 3227907)) (node (node (lf 112711552835717) (lf 7822320292945868685340) (lf 112711552835717) (lf 112711552835717)) (node (lf 131403384938639) (lf 139652339056726) (lf 131403384938639) (lf 131403384938639)) (lf 12618104422856248672278) (lf 3391821)) (node (node (lf 46731190509587) (lf 117658348077086) (lf 46731190509587) (lf 46731190509587)) (node (lf 35737953558581) (lf 2056296) (lf 35737953558581) (lf 35737953558581)) (lf 8523603999) (lf 6346364587667236257808)) (node (node (lf 10268893333) (lf 9297978763947629002798) (lf 10268893333) (lf 10268893333)) (node (lf 8523341855) (lf 9127657480) (lf 8523341855) (lf 8523341855)) (lf 139104127590605) (lf 109960827043856))) (node (node (node (lf 11208351879) (lf 9371900836136794882072) (lf 11208351879) (lf 11208351879)) (node (lf 15772016811) (lf 112163071557696) (lf 15772016811) (lf 15772016811)) (node (lf 130305886871749) (lf 108864805060676) (lf 130305886871749) (lf 130305886871749)) (lf 3277077)) (node (node (lf 96216999387271) (lf 117658213859356) (lf 96216999387271) (lf 96216999387271)) (node (lf 106114751783085) (lf 1130481580922486792) (lf 106114751783085) (lf 106114751783085)) (lf 1646745) (lf 3408225)) (node (node (lf 99516071190661) (lf 98967589650476) (lf 99516071190661) (lf 99516071190661)) (node (lf 94905178124558540946620442) (lf 138000520904752) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (lf 1594336947366314084) (lf 85771570872336)) (node (node (lf 846763051944411276) (lf 7896161322331974303790) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 1441187618913452080) (lf 936823494652919816) (lf 1441187618913452080) (lf 1441187618913452080)) (lf 140203773452463) (lf 6346382606463792283672))) (node (node (node (lf 900803498022609030) (lf 6641602571436743295004) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 130303739125925) (lf 112163608428616) (lf 130303739125925) (lf 130303739125925)) (node (lf 53331750363153) (lf 15838658668) (lf 53331750363153) (lf 53331750363153)) (lf 3326247)) (node (node (lf 44533509398541) (lf 95668115193886) (lf 44533509398541) (lf 44533509398541)) (node (lf 12282388627) (lf 1130484879725854732) (lf 12282388627) (lf 12282388627)) (lf 2056415) (lf 3195245)) (node (node (lf 30238650327059) (lf 7896107278036934131756) (lf 30238650327059) (lf 30238650327059)) (node (lf 9224227824150015983770) (lf 1130512371275055172) (lf 9224227824150015983770) (lf 9224227824150015983770)) (lf 15906676933) (lf 94567664025616)) (node (node (lf 1351717) (lf 7822320306140008218676) (lf 1351717) (lf 1351717)) (node (lf 1026932878649892996) (lf 9530425358) (lf 1026932878649892996) (lf 1026932878649892996)) (lf 69826975260727) (lf 86871619387416)))) (node (node (node (node (lf 1138823) (lf 7379508360984463310872) (lf 1138823) (lf 1138823)) (node (lf 1035927981531652230) (lf 7822284278442500816950) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 57729259970569) (lf 7674728322658879438870) (lf 57729259970569) (lf 57729259970569)) (lf 14093884496544902398014)) (node (node (lf 95117487743115) (lf 9371756723147742019612) (lf 95117487743115) (lf 95117487743115)) (node (lf 61026049810447) (lf 9371900864724097204300) (lf 61026049810447) (lf 61026049810447)) (node (lf 64327135043605) (lf 7674737355146901635140) (lf 64327135043605) (lf 64327135043605)) (lf 3440961)) (node (node (lf 1543675923) (lf 7822338308443889827870) (lf 1543675923) (lf 1543675923)) (node (lf 65424767508519) (lf 137998776565782) (lf 65424767508519) (lf 65424767508519)) (lf 16980353237) (lf 3416479)) (node (node (lf 7896026205551489900678) (lf 9372080991117006307372) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 16980091037) (lf 82472499068936) (lf 16980091037) (lf 16980091037)) (lf 15906726059) (lf 7527091316375616405520))) (node (node (node (lf 13221666949) (lf 7822338305145354944536) (lf 13221666949) (lf 13221666949)) (node (lf 7046733833) (lf 7896161326730020814902) (lf 7046733833) (lf 7046733833)) (node (lf 13758980235) (lf 11141038118) (lf 13758980235) (lf 13758980235)) (lf 3326211)) (node (node (lf 7527046280383705464964) (lf 112160655638556) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 8781505959233624260750) (lf 139654889193596) (lf 8781505959233624260750) (lf 8781505959233624260750)) (lf 15101255893) (lf 3211601)) (node (node (lf 29139004465157) (lf 139648580960286) (lf 29139004465157) (lf 29139004465157)) (node (lf 35737953558553) (lf 90170355810340) (lf 35737953558553) (lf 35737953558553)) (lf 17114587295) (lf 7526956208386795044880)) (node (node (lf 237595) (lf 9371810776238875213870) (lf 237595) (lf 237595)) (node (lf 12819292335) (lf 6125057697579801018376) (lf 12819292335) (lf 12819292335)) (lf 1135037413930598604) (lf 112159850332176))) (node (node (node (lf 13356032135) (lf 139648178307096) (lf 13356032135) (lf 13356032135)) (node (lf 59926672416811) (lf 117660629778496) (lf 59926672416811) (lf 59926672416811)) (node (lf 130306155323533) (lf 13154304068) (lf 130306155323533) (lf 130306155323533)) (lf 3375389)) (node (node (lf 783705509597364358) (lf 139648446742556) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 105564995961004) (lf 738675560167014408) (lf 105564995961004) (lf 105564995961004)) (lf 761883) (lf 3514795)) (node (node (lf 117110136348821) (lf 100067101294636) (lf 117110136348821) (lf 117110136348821)) (node (lf 1548443) (lf 96767425970224) (lf 1548443) (lf 1548443)) (lf 1925351) (lf 6715326490739862650896)) (node (node (lf 8117414155484147122316) (lf 138550143057966) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 55531042086981) (lf 882780300735184904) (lf 55531042086981) (lf 55531042086981)) (lf 139654017663150) (lf 7379400274593406222360))) (node (node (node (lf 9597722763) (lf 94568469331996) (lf 9597722763) (lf 9597722763)) (node (lf 130304007577765) (lf 1638472) (lf 130304007577765) (lf 130304007577765)) (node (lf 123709085524113) (lf 747687705076613156) (lf 123709085524113) (lf 123709085524113)) (lf 3457325)) (node (node (lf 10035389090457605734408) (lf 98966650126366) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 31339638579221) (lf 137998105378828) (lf 31339638579221) (lf 31339638579221)) (lf 1663131) (lf 3309935)) (node (node (lf 118207768879251) (lf 7822338316140471222316) (lf 118207768879251) (lf 118207768879251)) (node (lf 4362575901) (lf 138001863573572) (lf 4362575901) (lf 4362575901)) (lf 7449944167) (lf 6715398548333900709904)) (node (node (lf 125906229502117) (lf 112162266251316) (lf 125906229502117) (lf 125906229502117)) (node (lf 1468229558448218118) (lf 9932963860) (lf 1468229558448218118) (lf 1468229558448218118)) (lf 13798732086116386390102) (lf 7527046284777389129752)))) (node (node (node (node (lf 1409392645) (lf 9371756720948718764056) (lf 1409392645) (lf 1409392645)) (node (lf 7046750245) (lf 9298059833138968330294) (lf 7046750245) (lf 7046750245)) (node (lf 114912455614601) (lf 96768029491236) (lf 114912455614601) (lf 114912455614601)) (lf 2089185)) (node (node (lf 86321394720901) (lf 9297978754052024352796) (lf 86321394720901) (lf 86321394720901)) (node (lf 91277957880799342247591950) (lf 139651667968076) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (lf 14295916693) (lf 3547567)) (node (node (lf 12013707411) (lf 9371864810638310735902) (lf 12013707411) (lf 12013707411)) (node (lf 93694038668630720082395158) (lf 11812429872) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (lf 16980353181) (lf 3539325)) (node (node (lf 31337759301653) (lf 9297969756748374245422) (lf 31337759301653) (lf 31337759301653)) (node (lf 4362592303) (lf 675614717875765256) (lf 4362592303) (lf 4362592303)) (lf 68726792478797) (lf 9297978747454954586128))) (node (node (node (lf 1543626759) (lf 9371864807339775852568) (lf 1543626759) (lf 1543626759)) (node (lf 7046897673) (lf 117659958689846) (lf 7046897673) (lf 7046897673)) (node (lf 44535388921869) (lf 130853695766576) (lf 44535388921869) (lf 44535388921869)) (lf 3547567)) (node (node (lf 17043571204107) (lf 117658213859356) (lf 17043571204107) (lf 17043571204107)) (node (lf 26941189365777) (lf 138552693194836) (lf 26941189365777) (lf 26941189365777)) (lf 1761481) (lf 3359063)) (node (node (lf 86321931657363) (lf 95669054717996) (lf 86321931657363) (lf 86321931657363)) (node (lf 3825639449) (lf 1130511269750145062) (lf 3825639449) (lf 3825639449)) (lf 193520556818524) (lf 9297843639466133225488)) (node (node (lf 1302683) (lf 112161863598126) (lf 1302683) (lf 1302683)) (node (lf 17114325167) (lf 747672308692598792) (lf 17114325167) (lf 17114325167)) (lf 9298226494919463764140) (lf 138548129792016))) (node (node (node (lf 4899151881) (lf 7084261378811794538524) (lf 4899151881) (lf 4899151881)) (node (lf 59926672416781) (lf 7896161332227578953792) (lf 59926672416781) (lf 59926672416781)) (node (lf 8117504253868195217548) (lf 13288521798) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 3522845)) (node (node (lf 1187857) (lf 94568603549726) (lf 1187857) (lf 1187857)) (node (lf 105564995944592) (lf 137997836550152) (lf 105564995944592) (lf 105564995944592)) (lf 104576584825608356753915930) (lf 3228003)) (node (node (lf 7822230218758660702340) (lf 9297978762848117375020) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 1564827) (lf 138001863180344) (lf 1564827) (lf 1564827)) (lf 1876069) (lf 86871082516496)) (node (node (lf 86441664369572064459407374) (lf 100067638165556) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 11953940565910847266820) (lf 90169349013516) (lf 11953940565910847266820) (lf 11953940565910847266820)) (lf 68727329415253) (lf 7895909108658213191704))) (node (node (node (lf 13624270987) (lf 9371720694350722990108) (lf 13624270987) (lf 13624270987)) (node (lf 6936768500368374268044) (lf 117661166649416) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 123159329702032) (lf 792724797640802342) (lf 123159329702032) (lf 123159329702032)) (lf 3391797)) (node (node (lf 114908697059465) (lf 7527091324072197799966) (lf 114908697059465) (lf 114908697059465)) (node (lf 64324987297813) (lf 1130512367651176462) (lf 64324987297813) (lf 64324987297813)) (lf 6510321741) (lf 3195253)) (node (node (lf 100615582834823) (lf 117659287601196) (lf 100615582834823) (lf 100615582834823)) (node (lf 8389107765) (lf 138002668781648) (lf 8389107765) (lf 8389107765)) (lf 7986864231) (lf 95667175669776)) (node (node (lf 125355869642884) (lf 117659824472116) (lf 125355869642884) (lf 125355869642884)) (node (lf 126457260597382) (lf 891794097059708948) (lf 126457260597382) (lf 126457260597382)) (lf 2072827) (lf 94568200896536)))) (node (node (node (node (lf 9463472261) (lf 100065759117336) (lf 9463472261) (lf 9463472261)) (node (lf 3825524745) (lf 112162400469046) (lf 3825524745) (lf 3825524745)) (node (lf 13490495625) (lf 11006705700) (lf 13490495625) (lf 13490495625)) (lf 1843393)) (node (node (lf 112710479126669) (lf 105563585773596) (lf 112710479126669) (lf 112710479126669)) (node (lf 131403519221927) (lf 138552693194836) (lf 131403519221927) (lf 131403519221927)) (lf 1761367) (lf 3211591)) (node (node (lf 7748434236364146507923) (lf 138549069316126) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 104465887019158) (lf 16845930564) (lf 104465887019158) (lf 104465887019158)) (lf 8523620447) (lf 3441023)) (node (node (lf 1261038683667218452) (lf 100067235512366) (lf 1261038683667218452) (lf 1261038683667218452)) (node (lf 4228309023) (lf 9127264264) (lf 4228309023) (lf 4228309023)) (lf 13429720636300764741676) (lf 7822284257551779889168))) (node (node (node (lf 10134560903) (lf 138548666662936) (lf 10134560903) (lf 10134560903)) (node (lf 11745468587) (lf 9372080996614564446262) (lf 11745468587) (lf 11745468587)) (node (lf 59928820162573) (lf 13959299128) (lf 59928820162573) (lf 59928820162573)) (lf 3457297)) (node (node (lf 9961448974183116652550) (lf 7896161312436369653788) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 4362477613) (lf 139652339056726) (lf 4362477613) (lf 4362477613)) (lf 14295834777) (lf 3391835)) (node (node (lf 117110136283283) (lf 7379508371979579588652) (lf 117110136283283) (lf 117110136283283)) (node (lf 499755) (lf 1130534359494672422) (lf 499755) (lf 499755)) (lf 1843423) (lf 6641530507245635469328)) (node (node (lf 10478164980977407000588) (lf 117659421818926) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 11806208975238779568176) (lf 7674638242969750470664) (lf 11806208975238779568176) (lf 11806208975238779568176)) (lf 69826438291503) (lf 9371900831738748370960))) (node (node (node (lf 684626317392527492) (lf 86871887822876) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 90673421184014633310388236) (lf 117660629778496) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 8707854109071898083468) (lf 13959594064) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 3473695)) (node (node (lf 44531361898505) (lf 9371720695450234617886) (lf 44531361898505) (lf 44531361898505)) (node (lf 11289920813158069854226) (lf 1130533257969762312) (lf 11289920813158069854226) (lf 11289920813158069854226)) (lf 2056413) (lf 3178857)) (node (node (lf 30238247673875) (lf 9298023798844391161900) (lf 30238247673875) (lf 30238247673875)) (node (lf 2056371) (lf 16845176888) (lf 2056371) (lf 2056371)) (lf 7852630117) (lf 6641602564839673528336)) (node (node (lf 999886538786652302) (lf 105565196386356) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 125908377247941) (lf 129751768203276) (lf 125908377247941) (lf 125908377247941)) (lf 68727329169461) (lf 6346391613663047041048))) (node (node (node (lf 24740152582149) (lf 9297942725255005323292) (lf 24740152582149) (lf 24740152582149)) (node (lf 8707709974640019669132) (lf 9372081006510169096264) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 12470512451469814947858) (lf 936845484885475376) (lf 12470512451469814947858) (lf 12470512451469814947858)) (lf 3424567)) (node (node (lf 114910844559501) (lf 7527136360068471586846) (lf 114910844559501) (lf 114910844559501)) (node (lf 103915996881045) (lf 137998239694862) (lf 103915996881045) (lf 103915996881045)) (lf 8389369941) (lf 3252619)) (node (node (lf 118209782145171) (lf 7896161321232462676012) (lf 118209782145171) (lf 118209782145171)) (node (lf 12953559221) (lf 16845291624) (lf 12953559221) (lf 12953559221)) (lf 16040911015) (lf 7084360451406527102992)) (node (node (lf 3691372583) (lf 116560312827956) (lf 3691372583) (lf 3691372583)) (node (lf 44535120453701) (lf 108861718052886) (lf 44535120453701) (lf 44535120453701)) (lf 2072701) (lf 6715398552731947221016))))) (node (node (node (node (node (lf 1106053) (lf 9371729699350954491928) (lf 1106053) (lf 1106053)) (node (lf 126456052433063) (lf 139650057355316) (lf 126456052433063) (lf 126456052433063)) (node (lf 57729259986953) (lf 891795194289520662) (lf 57729259986953) (lf 57729259986953)) (lf 1139548160517701820)) (node (node (lf 42334217805837) (lf 7822230220953321111580) (lf 42334217805837) (lf 42334217805837)) (node (lf 26941189316623) (lf 7896161338824648720460) (lf 26941189316623) (lf 26941189316623)) (node (lf 14430134419) (lf 936857579513495608) (lf 14430134419) (lf 14430134419)) (lf 3350935)) (node (node (lf 936845489248256140) (lf 9371810767442782191646) (lf 936845489248256140) (lf 936845489248256140)) (node (lf 846776247694688404) (lf 10403102742) (lf 846776247694688404) (lf 846776247694688404)) (lf 15101305037) (lf 3219847)) (node (node (lf 7895918115861830975622) (lf 9298122878036193493036) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 16980091061) (lf 7305577260705321746440) (lf 16980091061) (lf 16980091061)) (lf 7449960523) (lf 9371756716550672252944))) (node (node (node (lf 11074117765) (lf 9298023787849274884120) (lf 11074117765) (lf 11074117765)) (node (lf 7046832165) (lf 1490998) (lf 7046832165) (lf 7046832165)) (node (lf 5167996939) (lf 114360350015526) (lf 5167996939) (lf 5167996939)) (lf 3260675)) (node (node (lf 112711552966797) (lf 9371846795140289593372) (lf 112711552966797) (lf 112711552966797)) (node (lf 7010555477762724118670) (lf 1835104) (lf 7010555477762724118670) (lf 7010555477762724118670)) (lf 14430134423) (lf 3440973)) (node (node (lf 29139004497941) (lf 9298122870339612098590) (lf 29139004497941) (lf 29139004497941)) (node (lf 3825655861) (lf 15838961772) (lf 3825655861) (lf 3825655861)) (lf 15101321375) (lf 6641512492847125954576)) (node (node (lf 10268893321) (lf 9371765740242601426990) (lf 10268893321) (lf 10268893321)) (node (lf 12953575607) (lf 129751499767816) (lf 12953575607) (lf 12953575607)) (lf 139104127590573) (lf 109960827043856))) (node (node (node (lf 13355835527) (lf 117657945423896) (lf 13355835527) (lf 13355835527)) (node (lf 1053937981860438154) (lf 9298077853035035983936) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 112713566560397) (lf 114362363281476) (lf 112713566560397) (lf 112713566560397)) (lf 3408153)) (node (node (lf 96217938927759) (lf 9298122869240100470812) (lf 96217938927759) (lf 96217938927759)) (node (lf 97318524526737) (lf 1130485978969063432) (lf 97318524526737) (lf 97318524526737)) (lf 778333) (lf 3440993)) (node (node (lf 117110136316053) (lf 9297969755648862617644) (lf 117110136316053) (lf 117110136316053)) (node (lf 1564861) (lf 1130511270421233712) (lf 1564861) (lf 1564861)) (lf 1892581) (lf 9297861653864642740240)) (node (node (lf 990878240020267148) (lf 9298113871936450363438) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 12953575601) (lf 74773770469384) (lf 12953575601) (lf 12953575601)) (lf 139654017663206) (lf 6641530511643681980440))) (node (node (node (lf 900803498022609028) (lf 6715389547731715719196) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 130303739125901) (lf 7822338331533634011208) (lf 130303739125901) (lf 130303739125901)) (node (lf 1513254010118275088) (lf 15972876398) (lf 1513254010118275088) (lf 1513254010118275088)) (lf 3457321)) (node (node (lf 44533509398537) (lf 9297942726354516951070) (lf 44533509398537) (lf 44533509398537)) (node (lf 16308953267) (lf 1130494775330652172) (lf 16308953267) (lf 16308953267)) (lf 1728715) (lf 3244397)) (node (node (lf 47830836371475) (lf 109962706092076) (lf 47830836371475) (lf 47830836371475)) (node (lf 1548349) (lf 1130517868833275972) (lf 1548349) (lf 1548349)) (lf 15906676901) (lf 9297933711458680799248)) (node (node (lf 3557138469) (lf 109963242962996) (lf 3557138469) (lf 3557138469)) (node (lf 1026937276696404100) (lf 7674521155976508391444) (lf 1026937276696404100) (lf 1026937276696404100)) (lf 69826975162455) (lf 7822131139562495524888)))) (node (node (node (node (lf 1204359) (lf 98966247473176) (lf 1204359) (lf 1204359)) (node (lf 3288653861) (lf 105565330604086) (lf 3288653861) (lf 3288653861)) (node (lf 57729796874249) (lf 882787997316579350) (lf 57729796874249) (lf 57729796874249)) (lf 14093884496544365527102)) (node (node (lf 112709673787531) (lf 7527091322972686172188) (lf 112709673787531) (lf 112709673787531)) (node (lf 61026049777679) (lf 117661435084876) (lf 61026049777679) (lf 61026049777679)) (node (lf 12544308438262509879364) (lf 891820485338775620) (lf 12544308438262509879364) (lf 12544308438262509879364)) (lf 3473729)) (node (node (lf 3422724115) (lf 7896125284738862252062) (lf 3422724115) (lf 3422724115)) (node (lf 65424767508503) (lf 11007123492) (lf 65424767508503) (lf 65424767508503)) (lf 14832803997) (lf 3441021)) (node (node (lf 7896026205551422750854) (lf 6715425586424339398702) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 9298023808193998979228) (lf 7231799291609604079624) (lf 9298023808193998979228) (lf 9298023808193998979228)) (lf 16040943819) (lf 100065222246416))) (node (node (node (lf 13221798021) (lf 7896125281440327368728) (lf 13221798021) (lf 13221798021)) (node (lf 3825606665) (lf 116560447045686) (lf 3825606665) (lf 3825606665)) (node (lf 128656552321162) (lf 11811618864) (lf 128656552321162) (lf 128656552321162)) (lf 3416479)) (node (node (lf 7527046286980976582794) (lf 9298077833243826683932) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 1450033) (lf 117661971955796) (lf 1450033) (lf 1450033)) (lf 14430150857) (lf 3277139)) (node (node (lf 46731190509573) (lf 9372080983420424912926) (lf 46731190509573) (lf 46731190509573)) (node (lf 3825655833) (lf 90170356203556) (lf 3825655833) (lf 3825655833)) (lf 1843297) (lf 83572547584016)) (node (node (lf 253979) (lf 7527172397661583638574) (lf 253979) (lf 253979)) (node (lf 12819292319) (lf 738665109437841416) (lf 12819292319) (lf 12819292319)) (lf 1135037413930598572) (lf 116557896908816))) (node (node (node (lf 1677860873) (lf 9372080980121890029592) (lf 1677860873) (lf 1677860873)) (node (lf 59926403964941) (lf 1572928) (lf 59926403964941) (lf 59926403964941)) (node (lf 130306960629957) (lf 114362497499206) (lf 130306960629957) (lf 130306960629957)) (lf 3391773)) (node (node (lf 783713206245908618) (lf 9372080982320913285148) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 97318457409680) (lf 1130494775062216712) (lf 97318457409680) (lf 97318457409680)) (lf 778323) (lf 3539297)) (node (node (lf 117110136283269) (lf 7822239236948668891180) (lf 117110136283269) (lf 117110136283269)) (node (lf 2056381) (lf 138000521297968) (lf 2056381) (lf 2056381)) (lf 1990887) (lf 7084261372214724771856)) (node (node (lf 1302559) (lf 139649654702126) (lf 1302559) (lf 1302559)) (node (lf 46734412128261) (lf 7674737322161552801800) (lf 46734412128261) (lf 46734412128261)) (lf 139654017630382) (lf 7526974227183351070744))) (node (node (node (lf 11476770955) (lf 7822194192156302082076) (lf 11476770955) (lf 11476770955)) (node (lf 130304007577741) (lf 138551887888456) (lf 130304007577741) (lf 130304007577741)) (node (lf 123159329734856) (lf 792723698129174564) (lf 123159329734856) (lf 123159329734856)) (lf 3359023)) (node (node (lf 79724190736521) (lf 98966650126366) (lf 79724190736521) (lf 79724190736521)) (node (lf 64325255864371) (lf 1130533258238197772) (lf 64325255864371) (lf 64325255864371)) (lf 9224371956932425629850) (lf 3342703)) (node (node (lf 87421443301511) (lf 7896125292435443646508) (lf 87421443301511) (lf 87421443301511)) (node (lf 8389140541) (lf 1130517868967493702) (lf 8389140541) (lf 8389140541)) (lf 7986815079) (lf 7084333429808762830864)) (node (node (lf 125906229436549) (lf 9298077846437966217268) (lf 125906229436549) (lf 125906229436549)) (node (lf 12027736550504451858438) (lf 129752305074196) (lf 12027736550504451858438) (lf 12027736550504451858438)) (lf 13798700558169410289718) (lf 94568200896536)))) (node (node (node (node (lf 4630618117) (lf 7084369463003828371480) (lf 4630618117) (lf 4630618117)) (node (lf 3825606695) (lf 112162400469046) (lf 3825606695) (lf 3825606695)) (node (lf 13490512009) (lf 11006312484) (lf 13490512009) (lf 13490512009)) (lf 2089153)) (node (node (lf 95117487743109) (lf 9371765730346996776988) (lf 95117487743109) (lf 95117487743109)) (node (lf 91277957943850287122169870) (lf 9372081008709192351820) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (lf 14832803989) (lf 3195205)) (node (node (lf 14161191059) (lf 116558836432926) (lf 14161191059) (lf 14161191059)) (node (lf 93696104730989123407855638) (lf 16845766704) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (lf 9298167940976408625308) (lf 3359103)) (node (node (lf 31337759301641) (lf 9371756733043346669614) (lf 31337759301641) (lf 31337759301641)) (node (lf 4362592287) (lf 90169080578056) (lf 4362592287) (lf 4362592287)) (lf 68726792429613) (lf 9371765723749927010320))) (node (node (node (lf 4764852231) (lf 116558433779736) (lf 4764852231) (lf 4764852231)) (node (lf 10920724719606016802824) (lf 9371909859828724056118) (lf 10920724719606016802824) (lf 10920724719606016802824)) (node (lf 59928551710733) (lf 11812126768) (lf 59928551710733) (lf 59928551710733)) (lf 3178765)) (node (node (lf 25840603766799) (lf 1277980) (lf 25840603766799) (lf 25840603766799)) (node (lf 4362477615) (lf 139652204838996) (lf 4362477615) (lf 4362477615)) (lf 1761433) (lf 3424599)) (node (node (lf 99516071190675) (lf 9297942734051098345516) (lf 99516071190675) (lf 99516071190675)) (node (lf 4362543129) (lf 1130512369261789222) (lf 4362543129) (lf 4362543129)) (lf 1585320401457348688) (lf 9371630615761105649680)) (node (node (lf 1269907) (lf 112161863598126) (lf 1269907) (lf 1269907)) (node (lf 17114325151) (lf 7674593206973476683784) (lf 17114325151) (lf 17114325151)) (lf 1135037413527748780) (lf 139647641436176))) (node (node (node (lf 84122371432583) (lf 7526983236581629083676) (lf 84122371432583) (lf 84122371432583)) (node (lf 59926403915789) (lf 116561118134336) (lf 59926403915789) (lf 59926403915789)) (node (lf 8707800064226900869260) (lf 13959495760) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 3359007)) (node (node (lf 26939175854093) (lf 7822194193255813709854) (lf 26939175854093) (lf 26939175854093)) (node (lf 1466419) (lf 1130511267736879112) (lf 1466419) (lf 1466419)) (lf 1827037) (lf 3260771)) (node (node (lf 7822230220957885309060) (lf 9371765739143089799212) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 2056383) (lf 138001997414456) (lf 2056383) (lf 2056383)) (lf 7315726437) (lf 9297870661063897497616)) (node (node (lf 105014031999119) (lf 9371765743541136310324) (lf 105014031999119) (lf 105014031999119)) (node (lf 11953940565911115702276) (lf 96766418878476) (lf 11953940565911115702276) (lf 11953940565911115702276)) (lf 68727329415221) (lf 85772107743256))) (node (node (node (lf 7453250302387237781643) (lf 7527055294175667142684) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 8707709976289488486564) (lf 123158724870216) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 1008921229187940496) (lf 7674638259462424887334) (lf 1008921229187940496) (lf 1008921229187940496)) (lf 3424565)) (node (node (lf 114910844559503) (lf 100066161770526) (lf 114910844559503) (lf 114910844559503)) (node (lf 93089501971846011145191444) (lf 137998239596558) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (lf 8389402717) (lf 3309941)) (node (node (lf 118207768879239) (lf 1409068) (lf 118207768879239) (lf 118207768879239)) (node (lf 4094009373) (lf 138004547862632) (lf 4094009373) (lf 4094009373)) (lf 7449927751) (lf 95667175669776)) (node (node (lf 125356406513796) (lf 1474612) (lf 125356406513796) (lf 125356406513796)) (node (lf 1035945575462789254) (lf 936830093333495828) (lf 1035945575462789254) (lf 1035945575462789254)) (lf 2089211) (lf 9297933715856727310360)))) (node (node (node (node (lf 10000343173) (lf 9371765728147973521432) (lf 10000343173) (lf 10000343173)) (node (lf 7046897703) (lf 9298077847537477845046) (lf 7046897703) (lf 7046897703)) (node (lf 14027399305) (lf 129753378816036) (lf 14027399305) (lf 14027399305)) (lf 139654889996480)) (node (node (lf 112711552868493) (lf 9298023790048298139676) (lf 112711552868493) (lf 112711552868493)) (node (lf 131403519221903) (lf 139652204838996) (lf 131403519221903) (lf 131403519221903)) (lf 65426781003799) (lf 3293511)) (node (node (lf 1220629) (lf 139648580960286) (lf 1220629) (lf 1220629)) (node (lf 100617260679318) (lf 16845946950) (lf 100617260679318) (lf 100617260679318)) (lf 6510338079) (lf 3506559)) (node (node (lf 1261038683667218440) (lf 7822239238048180518958) (lf 1261038683667218440) (lf 1261038683667218440)) (node (lf 8523341879) (lf 107761266884616) (lf 8523341879) (lf 8523341879)) (lf 139104127639757) (lf 105562780467216))) (node (node (node (lf 11208302727) (lf 139648178307096) (lf 11208302727) (lf 11208302727)) (node (lf 11611234443) (lf 109964048269376) (lf 11611234443) (lf 11611234443)) (node (lf 59928551661581) (lf 852024) (lf 59928551661581) (lf 59928551661581)) (lf 3490065)) (node (node (lf 87420906365067) (lf 116558702215196) (lf 87420906365067) (lf 87420906365067)) (node (lf 3288702993) (lf 9372081014206750490710) (lf 3288702993) (lf 3288702993)) (lf 1745049) (lf 3490139)) (node (node (lf 86321931657349) (lf 7527082324569524437036) (lf 86321931657349) (lf 86321931657349)) (node (lf 516147) (lf 137999850307622) (lf 516147) (lf 516147)) (lf 1843409) (lf 7084252365015470014480)) (node (node (lf 10478164998020038606868) (lf 1425454) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 1441187619047702584) (lf 792708308187611144) (lf 1441187619047702584) (lf 1441187619047702584)) (lf 13503584176538450182190) (lf 138548129792016))) (node (node (node (lf 7379382255801213173892) (lf 9297870667660967264284) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 90673421238059478307651596) (lf 138551351017536) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 1712209) (lf 13959610448) (lf 1712209) (lf 1712209)) (lf 3490079)) (node (node (lf 44533509398543) (lf 6641611579735509680158) (lf 44533509398543) (lf 44533509398543)) (node (lf 12282405043) (lf 1130534357481406472) (lf 12282405043) (lf 12282405043)) (lf 1810587) (lf 3211625)) (node (node (lf 30238650343447) (lf 9371810775139363586092) (lf 30238650343447) (lf 30238650343447)) (node (lf 1400987) (lf 138004547862584) (lf 1400987) (lf 1400987)) (lf 7315693637) (lf 6715389541134645952528)) (node (node (lf 999903581552459926) (lf 9298023803242437673012) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 117111747289221) (lf 9396207628) (lf 117111747289221) (lf 117111747289221)) (lf 13724936101522781798452) (lf 6420178589958019465240))) (node (node (node (lf 24740957921293) (lf 9371729701549977747484) (lf 24740957921293) (lf 24740957921293)) (node (lf 8707709976289488437388) (lf 116561923440716) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 14430150867) (lf 96764003024944) (lf 14430150867) (lf 14430150867)) (lf 3359035)) (node (node (lf 114910844559497) (lf 105563719991326) (lf 114910844559497) (lf 114910844559497)) (node (lf 846776247694688404) (lf 10403086356) (lf 846776247694688404) (lf 846776247694688404)) (lf 6241820701) (lf 3277175)) (node (node (lf 100615985488007) (lf 116559775957036) (lf 100615985488007) (lf 100615985488007)) (node (lf 12953559213) (lf 138004547928172) (lf 12953559213) (lf 12953559213)) (lf 15503777959) (lf 98965710602256)) (node (node (lf 10847144912193109417990) (lf 9371900851529957670964) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 57729259987013) (lf 114359276273686) (lf 57729259987013) (lf 57729259987013)) (lf 14020088513050675347516) (lf 95667712540696))))) (node (node (node (node (node (lf 1138821) (lf 6715425574329711493144) (lf 1138821) (lf 1138821)) (node (lf 126455515504774) (lf 9372080995515052818484) (lf 126455515504774) (lf 126455515504774)) (node (lf 57729796874309) (lf 936831191234314262) (lf 57729796874309) (lf 57729796874309)) (lf 2089087)) (node (node (lf 81000834017446539126980612) (lf 98966515908636) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 61026184060967) (lf 116561923440716) (lf 61026184060967) (lf 61026184060967)) (node (lf 1089988771796639890) (lf 108858631045176) (lf 1089988771796639890) (lf 1089988771796639890)) (lf 3375425)) (node (node (lf 936845489248256136) (lf 109961766567966) (lf 936845489248256136) (lf 936845489248256136)) (node (lf 103366241058964) (lf 137998776467478) (lf 103366241058964) (lf 103366241058964)) (lf 15101304989) (lf 3375485)) (node (node (lf 7896026205551489900690) (lf 138550008840236) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 12684992669) (lf 7674512142180183867400) (lf 12684992669) (lf 12684992669)) (lf 16040960235) (lf 7084369458605781860368))) (node (node (node (lf 13221601413) (lf 7822320290746845429784) (lf 13221601413) (lf 13221601413)) (node (lf 3825508361) (lf 138550679928886) (lf 3825508361) (lf 3825508361)) (node (lf 1486246156249423882) (lf 11140923430) (lf 1486246156249423882) (lf 1486246156249423882)) (lf 3293443)) (node (node (lf 6346382602072256233604) (lf 112160655638556) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 8781505959783715651750) (lf 2064508) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 14430036119) (lf 3457357)) (node (node (lf 46731190542357) (lf 9371909846634584522782) (lf 46731190542357) (lf 46731190542357)) (node (lf 31339772813337) (lf 16846258284) (lf 31339772813337) (lf 31339772813337)) (lf 17114587351) (lf 6715299469142098378768)) (node (node (lf 10268876937) (lf 7379562416274619760686) (lf 10268876937) (lf 10268876937)) (node (lf 12953575599) (lf 9127755784) (lf 12953575599) (lf 12953575599)) (lf 130307497500845) (lf 112159850332176))) (node (node (node (lf 11208417415) (lf 9371909843336049639448) (lf 11208417415) (lf 11208417415)) (node (lf 1417261) (lf 9371864829330008408128) (lf 1417261) (lf 1417261)) (node (lf 130305886871693) (lf 13154189380) (lf 130305886871693) (lf 130305886871693)) (lf 3424537)) (node (node (lf 96217938911371) (lf 9371909845535072895004) (lf 96217938911371) (lf 96217938911371)) (node (lf 106114751783057) (lf 10402988040) (lf 106114751783057) (lf 106114751783057)) (lf 761939) (lf 3473761)) (node (node (lf 99516339626117) (lf 9371756731943835041836) (lf 99516339626117) (lf 99516339626117)) (node (lf 1548467) (lf 1130512369932877872) (lf 1548467) (lf 1548467)) (lf 1925349) (lf 9371648630159615164432)) (node (node (lf 990895282651873428) (lf 9371900848231422787630) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 106115624304816) (lf 7305793433487435923464) (lf 106115624304816) (lf 106115624304816)) (lf 1144045712696983726) (lf 6715317487938654404632))) (node (node (node (lf 1006739467) (lf 7084324429206577840156) (lf 1006739467) (lf 1006739467)) (node (lf 103915728511141) (lf 112163608428616) (lf 103915728511141) (lf 103915728511141)) (node (lf 114912724066449) (lf 6494001601647080685604) (lf 114912724066449) (lf 114912724066449)) (lf 3375405)) (node (node (lf 10035389090457605750796) (lf 9371729702649489375262) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 1089971177462849682) (lf 1130500272888872972) (lf 1089971177462849682) (lf 1089971177462849682)) (lf 2056403) (lf 3162479)) (node (node (lf 47832447049751) (lf 9298059827641410191404) (lf 47832447049751) (lf 47832447049751)) (node (lf 4362575925) (lf 138001863475268) (lf 4362575925) (lf 4362575925)) (lf 15369543845) (lf 9371720687753653223440)) (node (node (lf 10773348927599370608644) (lf 112162266251316) (lf 10773348927599370608644) (lf 10773348927599370608644)) (node (lf 1026937276964839556) (lf 9932570644) (lf 1026937276964839556) (lf 1026937276964839556)) (lf 69826975162423) (lf 86871619387416)))) (node (node (node (node (lf 1204363) (lf 7896017195049270280216) (lf 1204363) (lf 1204363)) (node (lf 3825524773) (lf 9371810780636921724982) (lf 3825524773) (lf 3825524773)) (node (lf 114912455614661) (lf 936831192845123606) (lf 114912455614661) (lf 114912455614661)) (lf 1148555359906676926)) (node (node (lf 95118293049483) (lf 100066027552796) (lf 95118293049483) (lf 95118293049483)) (node (lf 91276186993368266130636814) (lf 9371909871923351961676) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 12544200348022960848916) (lf 936856481612562500) (lf 12544200348022960848916) (lf 12544200348022960848916)) (lf 3506497)) (node (node (lf 82814444134824463330082835) (lf 112160789856286) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 65424633258007) (lf 16845668388) (lf 65424633258007) (lf 65424633258007)) (lf 16980353229) (lf 3473789)) (node (node (lf 1253401) (lf 98967723868206) (lf 1253401) (lf 1253401)) (node (lf 1564735) (lf 7305586267904576503816) (lf 1564735) (lf 1564735)) (lf 16040943787) (lf 7822239221555506102288))) (node (node (node (lf 1105927) (lf 112160387203096) (lf 1105927) (lf 1105927)) (node (lf 7046897713) (lf 9298113876334496874550) (lf 7046897713) (lf 7046897713)) (node (lf 1679437) (lf 114361021104176) (lf 1679437) (lf 1679437)) (lf 3449251)) (node (node (lf 7527046286980976582788) (lf 9371864809538799108124) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 3288719405) (lf 9298122900026426048596) (lf 3288719405) (lf 3288719405)) (lf 1761493) (lf 3391829)) (node (node (lf 46732801187861) (lf 7084333445201925619756) (lf 46732801187861) (lf 46732801187861)) (node (lf 4362543157) (lf 1130500274633703462) (lf 4362543157) (lf 4362543157)) (lf 1585320401457348688) (lf 7822104113566684741648)) (node (node (lf 221203) (lf 109962840309806) (lf 221203) (lf 221203)) (node (lf 17114325175) (lf 738665112659066888) (lf 17114325175) (lf 17114325175)) (lf 1067481769849749676) (lf 117657408552976))) (node (node (node (lf 40133852274697) (lf 6346391615862070296604) (lf 40133852274697) (lf 40133852274697)) (node (lf 26941055082509) (lf 138551351017536) (lf 26941055082509) (lf 26941055082509)) (node (lf 121509793800333) (lf 13288407110) (lf 121509793800333) (lf 121509793800333)) (lf 3440925)) (node (node (lf 783713206245908614) (lf 7379472335485979164702) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 864788446912544912) (lf 1130500272620437512) (lf 864788446912544912) (lf 864788446912544912)) (lf 778315) (lf 3162467)) (node (node (lf 7822122132367603810436) (lf 7896026213243641315372) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 1564851) (lf 1130533260654116912) (lf 1564851) (lf 1564851)) (lf 1990891) (lf 7379409277394614468624)) (node (node (lf 10551960982613777399830) (lf 9372080992216517935150) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 11953940565911115726917) (lf 891787499989942280) (lf 11953940565911115726917) (lf 11953940565911115726917)) (lf 7986913395) (lf 85772107743256))) (node (node (node (lf 13624254603) (lf 94568469331996) (lf 13624254603) (lf 13624254603)) (node (lf 130304812884133) (lf 116561655005256) (lf 130304812884133) (lf 130304812884133)) (node (lf 1008921229187940496) (lf 792723701350400036) (lf 1008921229187940496) (lf 1008921229187940496)) (lf 3457327)) (node (node (lf 97316511015053) (lf 9297969747952281223198) (lf 97316511015053) (lf 97316511015053)) (node (lf 31339638464533) (lf 1130494775464869902) (lf 31339638464533) (lf 31339638464533)) (lf 1810525) (lf 3482023)) (node (node (lf 100615985504407) (lf 9298077842039919706156) (lf 100615985504407) (lf 100615985504407)) (node (lf 4094074925) (lf 138001997692998) (lf 4094074925) (lf 4094074925)) (lf 7047274567) (lf 7379481334988652527632)) (node (node (lf 98967590576260) (lf 9371864822732938641460) (lf 98967590576260) (lf 98967590576260)) (node (lf 126458200129735) (lf 936830091722686484) (lf 126458200129735) (lf 126458200129735)) (lf 1024123) (lf 7822194189957278826520)))) (node (node (node (node (lf 2483200005) (lf 100065759117336) (lf 2483200005) (lf 2483200005)) (node (lf 3288653833) (lf 7822338321638029361206) (lf 3288653833) (lf 3288653833)) (node (lf 14027399365) (lf 108862657576996) (lf 14027399365) (lf 14027399365)) (lf 2072801)) (node (node (lf 112709673787525) (lf 105563585773596) (lf 112709673787525) (lf 112709673787525)) (node (lf 91277957943850287122137102) (lf 117661971955796) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (lf 14295802005) (lf 3293509)) (node (node (lf 12013723795) (lf 117658348077086) (lf 12013723795) (lf 12013723795)) (node (lf 855784546461073558) (lf 1269816) (lf 855784546461073558) (lf 855784546461073558)) (lf 1826911) (lf 3383707)) (node (node (lf 31337759285257) (lf 7084369475098456277038) (lf 31337759285257) (lf 31337759285257)) (node (lf 8523358271) (lf 91268592222216) (lf 8523358271) (lf 8523358271)) (lf 68726792233005) (lf 7379562399781945344016))) (node (node (node (lf 4764917767) (lf 117657945423896) (lf 4764917767) (lf 4764917767)) (node (lf 1400875) (lf 138550679928886) (lf 1400875) (lf 1400875)) (node (lf 59928820162629) (lf 13153894456) (lf 59928820162629) (lf 59928820162629)) (lf 3244303)) (node (node (lf 25840603750411) (lf 138548935098396) (lf 25840603750411) (lf 25840603750411)) (node (lf 3288719377) (lf 9372081013107238862932) (lf 3288719377) (lf 3288719377)) (lf 1843413) (lf 3490135)) (node (node (lf 99516339626131) (lf 9371729710346070769708) (lf 99516339626131) (lf 99516339626131)) (node (lf 516157) (lf 1130517866820010022) (lf 516157) (lf 516157)) (lf 193520556818512) (lf 5829873768000938803216)) (node (node (lf 1269899) (lf 9298077843139431333934) (lf 1269899) (lf 1269899)) (node (lf 1581121) (lf 747672311913824264) (lf 1581121) (lf 1581121)) (lf 1957999) (lf 116557896908816))) (node (node (node (lf 84122371432581) (lf 86871887822876) (lf 84122371432581) (lf 84122371432581)) (node (lf 90671650296583557193433100) (lf 9298113881832055013440) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 8707854109071898132620) (lf 129756331606096) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 3408159)) (node (node (lf 44531361898509) (lf 94568603549726) (lf 44531361898509) (lf 44531361898509)) (node (lf 3691421747) (lf 85221278810120) (lf 3691421747) (lf 3691421747)) (lf 1810643) (lf 3309923)) (node (node (lf 1237015) (lf 105564659515436) (lf 1237015) (lf 1237015)) (node (lf 1466539) (lf 138002668585016) (lf 1466539) (lf 1466539)) (lf 7852597349) (lf 9371657637358869921808)) (node (node (lf 122606218043535) (lf 105565196386356) (lf 122606218043535) (lf 122606218043535)) (node (lf 117111747322053) (lf 107761535320076) (lf 117111747322053) (lf 117111747322053)) (lf 68727329300565) (lf 9297861658262689251352))) (node (node (node (lf 1155085) (lf 95667980976156) (lf 1155085) (lf 1155085)) (node (lf 8707655931444491223180) (lf 138551887888456) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 5839167571) (lf 792724800862027814) (lf 5839167571) (lf 5839167571)) (lf 3522869)) (node (node (lf 97316510998665) (lf 9297978755151535980574) (lf 97316510998665) (lf 97316510998665)) (node (lf 93091568025198314593337364) (lf 1130533258372415502) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (lf 6510321693) (lf 3162487)) (node (node (lf 100615985488019) (lf 138550008840236) (lf 100615985488019) (lf 100615985488019)) (node (lf 8389107757) (lf 138004682096744) (lf 8389107757) (lf 8389107757)) (lf 7986798663) (lf 9297942718657935556624)) (node (node (lf 1026919682631049348) (lf 138550545711156) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 126458200121478) (lf 96767089967126) (lf 126458200121478) (lf 126458200121478)) (lf 2056435) (lf 9371720692151699734552)))) (node (node (node (node (lf 11074084997) (lf 105563317338136) (lf 11074084997) (lf 11074084997)) (node (lf 7046750217) (lf 9371864823832450269238) (lf 7046750217) (lf 7046750217)) (node (lf 936859236700815496) (lf 11006820388) (lf 936859236700815496) (lf 936859236700815496)) (lf 3162371)) (node (node (lf 95118293049477) (lf 9371810766343270563868) (lf 95118293049477) (lf 95118293049477)) (node (lf 96218744414351) (lf 1753174) (lf 96218744414351) (lf 96218744414351)) (lf 65426780905495) (lf 3244363)) (node (node (lf 46730922074131) (lf 116558836432926) (lf 46730922074131) (lf 46730922074131)) (node (lf 104465886920854) (lf 16846028880) (lf 104465886920854) (lf 104465886920854)) (lf 8523604055) (lf 3539327)) (node (node (lf 1261038683667202056) (lf 7896026214343152943150) (lf 1261038683667202056) (lf 1261038683667202056)) (node (lf 4228243487) (lf 108860778528776) (lf 4228243487) (lf 4228243487)) (lf 139104127639725) (lf 9298023783451228373008))) (node (node (node (lf 13355786375) (lf 116558433779736) (lf 13355786375) (lf 13355786375)) (node (lf 15772000427) (lf 112163071557696) (lf 15772000427) (lf 15772000427)) (node (lf 100344237589254090412032012) (lf 15838576696) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (lf 3522833)) (node (node (lf 96216999387275) (lf 9298113862040845713436) (lf 96216999387275) (lf 96216999387275)) (node (lf 35737416605713) (lf 139654889193596) (lf 35737416605713) (lf 35737416605713)) (lf 1843401) (lf 3318163)) (node (node (lf 99516339658901) (lf 98967589650476) (lf 99516339658901) (lf 99516339658901)) (node (lf 516139) (lf 137999850324006) (lf 516139) (lf 516139)) (lf 843877) (lf 85771570872336)) (node (node (lf 10478164998020038606860) (lf 138550143057966) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 1441187619047702576) (lf 882780298319167496) (lf 1441187619047702576) (lf 1441187619047702576)) (lf 1648378493627318318) (lf 139647641436176))) (node (node (node (lf 900799099506311300) (lf 9371657643955939688476) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 90673421238059478307602444) (lf 139650862661696) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 53331750395977) (lf 950376) (lf 53331750395977) (lf 53331750395977)) (lf 3522847)) (node (node (lf 26939175837705) (lf 95668115193886) (lf 26939175837705) (lf 26939175837705)) (node (lf 12148170899) (lf 137997837041672) (lf 12148170899) (lf 12148170899)) (lf 1827027) (lf 3228009)) (node (node (lf 47830836387863) (lf 109962706092076) (lf 47830836387863) (lf 47830836387863)) (node (lf 2056363) (lf 16845275192) (lf 2056363) (lf 2056363)) (lf 7852564549) (lf 7084324422609508073488)) (node (node (lf 999903581552459918) (lf 9371810779537410097204) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 1026937276964864197) (lf 96766553096206) (lf 1026937276964864197) (lf 1026937276964864197)) (lf 13724904574675183108148) (lf 6641539518842936737816))) (node (node (node (lf 42333143965709) (lf 6715425576528734748700) (lf 42333143965709) (lf 42333143965709)) (node (lf 1433647) (lf 1671244) (lf 1433647) (lf 1433647)) (node (lf 16309199059) (lf 936845486496284720) (lf 16309199059) (lf 16309199059)) (lf 3391803)) (node (node (lf 792713258540826760) (lf 7822284265248361283614) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 103366241173668) (lf 1130494775867523092) (lf 103366241173668) (lf 103366241173668)) (lf 8389369933) (lf 3309943)) (node (node (lf 118208171532423) (lf 9298113870836938735660) (lf 118208171532423) (lf 118208171532423)) (node (lf 12953559197) (lf 76974940848136) (lf 12953559197) (lf 12953559197)) (lf 130857387475110) (lf 7822230214356251344912)) (node (node (lf 100617059360903) (lf 117659824472116) (lf 100617059360903) (lf 100617059360903)) (node (lf 40136939708425) (lf 10067181590) (lf 40136939708425) (lf 40136939708425)) (lf 14020088513050675216444) (lf 7822203197156533583896))))))
set_option maxRecDepth 524288 in
private def p23464 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x74235cc5111995180e2f78602837f06ac0df41c1835607020ddc1ab0375074e0d681d2839f06b40e74693876232fa305c5f10c1517fe2f785fe8c0317bc300460d8be21832329c6930ca518fe349863e8cff1b2c33f46858d961b22324c6cb0c9118ae342862a8c731a1431c46418d7e1902313c6bf0c4d1a7635f869c8d4f1bbc35346658dde199231dc6ef0c7519d638086748ce31c2c33846258e161892087c70b021d1a8e38586a289a71c5c26946798e2e19e223dc6e908f50b6e37482da8d5b1ba437e44278df6109a30fc7030c3d150e36c85428d431b5c2a1469f8daa150a340c6d30a85134e35c84d28cff1af426946718d76134a23dc6ad08f5109e34f84268c831a8421343438d020d0a312c67f06850b6e33882da821f190408740038c4a000a311c6230005187e30f80028c4f189c001462b8c56000a6aec1b11ab915d601a857488ff17dc23f415187520542668c3a719a1046e0da811a8ba317dc2e841c38362070a0e2c1b10389072e0d881ca83b706cc0ed41e1836607820ecc1b303b118162f986048b9b0de42e64cc58a1e33126bdc169002135e6078805e84fb02f4008427784ee0d2413e4d77882a0fca6bac03f0af20fca65cc3ab1971194632883430d961a026b9c57b0b89198e34286629ae310ac22b4d6f8042106c18f4d078a4e341a6b6c03d00c12846186849f142116d628885b48d5f1c2c3574d6b8ade0faa6b4c06f09d9359e02283f68927124c2764d0b8a36342a382c5ed0da21be2371c7050dc535962af848b0bbd357e0d38d5e8cfb1c5c33e83429ac7153c2e44d61834e007402e4d5f803a01826aec50d03891a5e34e86970bd9166e2c1859a889f113c22284ec8aeb15d41f546d18e0a1b442a146978d7e1bfa314c6290d2d1bde38186f69ab7161c2e44d598c9a195a121c24306c5355e1da8d558a5607726a9c497029d33ce0258cf29aa315dc24f83ec863f069401d8060863b0c741a7831e8c6f1bec31b4d4f800a0612183c04507e50c0e18383470605339e0258ce693bb35344ee8377127135361b6836706d225120c5c01b00b6002c0554187831600340c34d4b9a96353460d82271879353611582331829352e5d18b9b04522e526a4c02503dd351e1ca851d1a2120561998325065e20522dac00f012232b22d8c5b50a8e16c26a2c5ef09fe020468b859704ba350e387866b8dde19aa6a0c1c5022232b214ac239052907de2b381f683bf0d2c1a2852503bd34fe1d583169a7b04440c24d3b8222054a69cc14b060134de03580ca9a6b01ac0554cbd836632f42764683827234d233dc3430d261a0a18ac3150e361c0433d4d358a1a0f020e4c1b1039102a603580a888ff11fc2e846f38e0a1bca699c23d002134c61d383c69a5f0b741b14d2d8af6154208cc119094a121a695c48d0e1a1ac638086b09a53106c01083e48e130e4c1dd462d8e1218b4693c6c30a6534961b583bc8d331c0c34c45fd8bde17f2691c03b00b934862ac840707a1347e2e48d1d84760d8a057c111029d02b60568007015d172e1d685ca9a2334442994d1b8a120f5c2294d19835a0e6c0ae81ce8deb0e4c37a4d1786ee165c3004d1586da13d428c8d138a6a34461df8d0f8d921b2c34741dd8366077226ec4f10a5d05562f9850b0c09054626e84d503bd01960a8800902a9018e032800500c5343601583e09a1714d43068d098e2a1b02668c2c319a1191e38086469a0f0ecc3074d058afa081a681c2e506c5340616e831899ff00ac0a946f586da0efa307c5f50c1d1b9e38186e68c5318a437a4cfd8ace00b41f146618e0a1982677c11306c501d60db80748cbf15e42be82a68c67197c29a86330d991956677865499f716dc1544cf98aca16ba67bc5870b8933d62fa820b0af6183a679c57d07e533c61c381c699df1c5c3604ced829204e40084ceb84760aa20e3c50d038d1ade35b853499c706c46714ce988fa1262670c1b119c1190e37486428dcb1bec37246778c6619da34ac7050d29339e2be82088d671c5c3594ce58c9a1b0a334c70b0cd11ade65386c28d6b1b2c35b462f8c5e1ad266dc1b119b5338e2888ce186fe072266fc37d1991325e2888c9699b7144c66d4cdd8d2a1c1436e4cdb8716072266accd519b3161c2d64cd78cea1c043864cd58a8a151c2e243c387861c42669c0770b223322668c37d078d333e1908ccd86ae0aaa665c0a10391332611d8278998f1e9415f8964998b17cc1c485a90c0917362f785cc998732c41de4cc18d121936385864c8c7b32c41dd46318d1e039c318863c997f03240ef4cbd82320772339c70b0ce532ee23b84a299730b7465bc23b07020d8a65ac1ab0a0606f2659c11d033532c66538688995f0e0c09f83c0995b07240e2838302a5173628185fe8b9706cc0b781dc819f172c2a585cc819b033400580ce8d9f1c7c1dd86918c661a42310c6210d9e150a337c6ef0cdd19b638b866c995704440084ca98366077a653c70b0e1132963438ca38e2e1952650c71d0cbb1b2c32e47158e2e1c5264fc07704f132761bd83c699370e0413a4c998e2a1c5c3434c97836202941c381c8992b0e4c1b581ab05620efc03e868f037e0f0e3188650838f06c40a081c6878306c40e3433787860cdc1e04539835613dc1b581bc8a6f06b428e8395039d131629c84c50a6d324e19583910781) (q (ReplayFast.packedGroup 6 0x1a4e0d98692838f0dfc0e34d8f805a363a36ac04b0da907de01681f69d130ea47144e3b8a0238ea743c501077a330471d4e85839238dc0554e83878207240358cec829305240e54d3985ba34e2740c3a30c1537ee1bc85030c9a37ec0de4db989f6049c1bc81bc8a3f147c6dc4e7f89fa324273ec52319461c540e7830d0c152d062808b409cf7146c2994e79813237fa70ac09b1c2939de1d682dd1ceb05bc18d4e738a321b4a738c329066d39be0338131802604c2736c52102be073a735c5331cd334243054e679a1e14d2727c16f075a0c5a6e4c2a7055201ac6e44dc18702370417f4c6f8a0606fa5a5c51103912d0603f81be889b0ed463744438886113427645bd8b0616f2596c4131cb92cae01d811103420622592c5790b892b5e1468ad6964314b430e4b13851226f256bc311133511262248725024e1cea224c12f02521c82207c40f08912b1e35b86008893112467e41f1964a07c45638ad7046608c45a04ad79c9e2d2a568c02516412b2e0168e6083e32c941a5835915961594730826b00520c040f84acb96262cac5688acb15ad2cae5958b13165939960688100883300ac20c46298c5235925acc57b0536356a563cb13158d2cae5ac822b16552cb61198b2c959708a41198aca965b2b5c1138b2c9643159413881f296272c5c5908229045e2c345898e63803e39861358dfc9cbf0ffc1f54e5d81f2006c02f4e5b8a46074272cc00501a1395e02180d09cab140c1bc86009ca732941de4d0580963412728c6890771354e335868c8c87049c4dc4419836a06c46a941318c8604c21f1c563004210641f14e4f845a2d62663ccc70f2d393615887629c9700c41f64d2d8b0e34b2724c1e904e50f8e22483e29c8f0a344d94e4580ce03540434e4384a625a2720c51d1c3138fe1ca83bc9c7b06d40db80109c7702140df4e3989ee335a71bccdb0046382a71ac17902fe0042719c2bd009a03aa718c3ad0a5206040ee4e2f89ee3242716c3ad02de0762715c52902e2076a714c52902e20772713c3ad02fa0762712c4f71922388e67285329c4313dc6488e1f99ca14d270ec4c501ce18fe31f86cc80a30af402880ea9c3702840e54e1983a2097e32a853284b7097c19d825a99230dd403e81be991f11cc22a4bd1991e2f441ff8c90892311dc2484e0b8a26382a70bc13f060538461b482b11c21383e2898e0e88631344218848e9c2b05046ae4dff870637fa35dc4f30d6e1aea709c2af1c2308e412e4e0f827e382a706c09b19b5382e1c583c09c13026c0e24e0784720acc35f4e058086080a6f5cdeb0e19380e1d185230c1938061d382c7078d37fe09f81c29bfb15940f94dfb823a0c026f8c3a71be1180e1ba84f90bb6194c389860299f702c467d433986720c4a6fcc56503e137de0fd828e9beb04740e14df38136338a6f8c2c71939180e2cb84ff0c0537be27f86ba9bdb0e2c0e34deb8d62124269fc1ff1a7d37a631386a09bcf0e5c3054de586e6176c2ff44a38d4e128a04ac3870132070c099813d1b6a136402a80111a66374c0788074811702540454de384760b141d982a88117022c0084de185ba0c026efc42b08ae114c6eec56307c919fe33f87109bb70eec6ecccb10c010bde1b982f70bfd375e368869a9bab1c543064dd38132070c13c8273027a37462b281f49b9f0de428185910c01373604c8cda9b9702640e14145828a0c026e4c0430021371e04e82789b8b0e941e34dc39a8609626dbc3b11b6d335e09281bc85ef335c17b4dc186ae09d26dfc14b078136f62cb88c89b770b1c1d382a89b7317a430544f986de13e4042812f038136de06286fc8d6b031415446a78d6a1c72220c70f0d4e11026dac0990391191632686449b6709cc11f85aa9b630e9464e4daf805207ba6d6c157063536ae28381c89b5301241f84cab808232aa6d3c11305cd1aa602186a89b4b1aa4151818101a1157e245855e892b010c24a4d638a9a358a1e2c3c506c536762b38d9c9b4714a46544da1804e0f821f3c567005a0f9a2c7c58f0489367e08a84869b3b00b41f24d9b85ba0c6a691c1a51a45366616e83ab06350fce2a283f29b2f15140f94d95813a11526c9c16b023536462b381f49b1f159c0f94d8d84d207ca36bc03900b51aae09f845b870614441e0445588aa136422d46a98546082e2bd820a8ce3044413e8d3c892b0a8c36b4493875a0c6a132c495092501b6132858b00d9119600a843908c914fe29986710d85119623286ab0d521a5434c853e9b170b7417e447f85ca11fa6c4c6dd0b0101b603682449b0f10c42694cdd99ba16026c2c3af06c5360e32685389b030d240e44d7f8aaa16026bec3b51af314ac6544d458276046a385c0150e15157e2af83d28c47188c05d4d4186fe0f0268bc3a903b1333e16f811a999700f402f4c6d85c6046a374c6e918e231a410c8c6c94cb14440e2463789162992311c6370c4532fe27284528db300f436c4cad807e0fc2637c52b03c1319e21580748e2f0eac667453f87a214fc1f5470b88723482381c56307c51c0604480108dfb149465446fb8a0e0e0c0e446ef8a0e0712374c6e918de085463546e9843a08bc63346d985361b5e2bd82068c87190c00146d58afa0fd2369c4f70a651b2e0d88d408d9306c465646bf86ee351235ec0431af11aee2f78d16837b06ac0de41d1835a) (ReplayFast.packedGroup 6 0x1c5a759c3311d6606ba7d1c33117cd3dfe1c48362996b3dfc65a4f9d8a1211647ce84569f4315942d54f9f801e00340654f9d87ae11ca33ac371024a19d40d74cfb99461c5467d4f9b8bb613ec09482f69dfb0dac77e4f9989fa0f0c6df4f9786623cdc0d74e9b85423a6a7cac3a9078d3e4e0b083149f230b8c18d4f8f82be066a7c5cca30e2a396c70180b11f1518c631883369f1b11c45ec471782ae16dc38b4f8b8b6e0aaa7c4c3af0c1d3cf61d68f3c9e973d2c3274f8184720e4c147862503f20b5472742a186f23e02038c2a100e10c561ce85e9062a147a7c3c1ff05493e1617183629f07328c38a8dad06ae33ea14bc23b19a61c6432b8cfa85270a5c19f82929f0319346538cb505e217327bfc2f30b9913f61b884fd025e06f27bec3910779334e1bc85030c9a329c6694cfb874633ea74ac39b1d29334e6378cd30c013dee32681bc9b2300b46c846758c9e19d417a4f798072032a797c009001a016a61ecf2f18793dde2878f709eeb009401182fc81b7036c5cc4f7386d2096274fc5c11d3d3dc61c28ec30c093dbe05783009edb0c0401482fe9ed7002c00280aa8a47148c1d181ce82ab0e140aa4e7d874639f2665c01b1995396e1d18e5a9e370ec478d4f698a12116427284989ecf0e0c7b14f1b9e36032401d81d89ecb3d5469a4f63827e0c027b0c4df03c13d7e120809118cd34fe08e81ca82fb05f469f4d43828e07b418145fd9a8617f22d6c5650b59090e2fc82429ebb1c547ae85b71c053d762f8839b035a328c38a8e5b061e02c433e823705513d6e0be817700213d667a9804705493d5e1cd8ee6861f0e742918de5061e073a758c5f71d613d56011802506053d4e15482a50af608227a8c3b51db9163e00280ca80e301c42c74e1b8a220e0c70d4f4f86d20efa7a6c6591e97191c0cd4eb79aa20e0c0d885110d561ae42da8eb71cbd3c2e1d68f0a9e93326428f4dad8a460e8c6518dac9d2f0b7474b4f47833604747054ec385fe15947614245848a0d8a7a2c397077d3d0e11c82569e8332c41df4f3f875232a279ec5290302078278ac22918ed2eae5d98bab04522eda611cf151736308c10f8c3c9e7706a425a818c9e73055c0cd4f3799820ef2322c645033d3cc627e8f309e6b144c66d826d0c091b7e37286de9e6713f41b58f31824e06f2797c21318453cb62388c2e82e705cc69f4f0f870207a478745c78af6171a0ddc07f03753cae270808f00e93ca61bc8b409e4f08b4118821718f13c8e79186588ba30de465a4483890617425e6c3fd17993c9616e83169e47191c0ce4ea580763a92790c1dd008232a278fc381028e027c0e14f1b80b63c6c00e81c29e3b1c5428f4c3389be0772610cc2117be0a346194d379a6e076278dc01b00b53c6678b8ad3045e2b6278bcacf168608cc5a64ca1807234da608c48709d92e5e29083a30a3e059c6504b95972a089c10d8c10972b2e5c1078b949e2b3c5410e821b17453c566138233172d0be617c83629e2708a46084f1180760622787c01b04e537060f58dc09e1b0aa4152857b007a0822105c03d04153af600e830282b70ecc75e411f876232da087c15b023e043a785c18106353a862868ea09e13148c68c4eff89fe10ec3004eef85ba3bbc65c85f71dfd3c1e1c8832b07793c16147834106253c0e16f811105f93c061b685fe9dff0b7465c83ab0bf23a3a75ec5c30b823af212ec59104b93bf676b8b4099eb0ed42958cf49df70d4413d4ef986d62d02650cca1039d36b66d681ce9def193415f8ef29deb078c1814ef38d120efa776c3971dd933ee7018cfb1cb53bc62778cae847f17e411f83629ddf0e040f582fe9ddb1c1c3898eeb9cfa3a6a6bdc16d1af53ba601c805e9d77029475d4ee785aa19f2772c39f03a13b8e0da82df196d3b260648ec89dc307a40a183029c37051c70d4edf9bfe3b76654806b1d593b6e29585ca9db304dc0a380109daf33041df4ed5994a0efa769cca503a13b4671a81dc9af310ac7564cf599ea010c6bc4ecf8af63b3602382069d970d5c1a482fe9d93031c0084ec7826a0042762c1dd197a06222e8c2e10ba118a6314855e9d870bfc180802903e53b060cd86498c921a3a75fc2df00213af665b82e10aa13aee28881ca9d732b441824eb7826e0042214c2a71d6e0aa2122c4290856091275bc04304113ad60e483c1004634d2759ccc1066d1afe15f86be81c303845ea4ceb876633aa758c2e106c53a3674683049d5f394c68c4ead83ba32a402080ca9d5732941dc4ea9801e0622753c44b08e13a9601c844c840700f41014ea38a560ed43074ea18296072a74fc5c30aa13a7615c86f49d0714347414cc38722330a74dc69107793a6629081d08d7f0db46f786bf0e260cfc34883be9d2f0eb41b14d8d804a36326a8c3831aa13a560b38521039d3a4e2818c909d230cd419b4e8f8aa2080418c4e8d86ae09ea745c2f904f51b462e986d09d030b54180449385ba124a72fc3830781342e0408e32812b39e404a446587f61192264c5f11a1510c626484309b4b011c6d245b5800e16d265dc519197539362b58d7e99af0ae472640318062397a0d7c37119ad043e0d7810e9c770dd471d4de58a463a0228fc39d0a3d31be1bc8c6e965b00fc5964dbf89f637922afc0190abd36d61c38db49aa314346df4037806e354235cc1b10d71))) (q (ReplayFast.packedGroup 6 0xc1c1fc8233043e2b146798b32958b159c0728b3086432b64190855715bd0c861838ad50ace039456690230af22b745708ad907f2367424490230ad236441748adf0b9e177c37886210b062b6c10c8acb159d0c1e2fc835f0bee0d541ad8b2308160c1c07285510af22f7c0248045007e2b1419082ab15862b345708ad715b92f7e591840b060e03941fc840717be34d6566821d15a52f7e072835f09d20d6c273801f175e07cc18f8d5f02360044045807501e203cc331cb4904322cda1f9cd5f06010c1e591840b07f207f62b285450ab20c1c1f9802f0092012c01f8ac5159a2b6c56f8ac30ae22db456e8583051a2b842e783110a86198c0fe4b2d86be13a41a68baf165a018407e807504f200445dd81ee96030d7c274835b09ce03cc07c807500222f7c18f811a8da32de45b38b7b160218a62e7862881cb17e42fb80e48b331b8c36885988abf367424b8300887b0ff42af40ef804a09a40778d3487a310f41e845ad8bf217cc2d64b6d8bf217d459245ad84d616b25b2c4a71b512d8e5b28401080e2d8a5b2cb6d07fa2d92811c5f90bee159c2a84b6b8ab2155c5b54d6b806a35aa5d5c03d175515763de85970f550fae1bf81c280030fec21b855d07d600041e8462985e218a265fc509197e1262810c76305761e7280fce7b1a1e3df280ec1271e963cc280dc3950a3a344a0adc5f502b5406634786850da5158609385d103cf33947394017802e15840f34ecd804a09a40f985451d99405e04d8454a02b09a46c750139dae14e261bc3c9186d40464be8597150d1e9680787a508be1eaa807c46308c2299a806c82f0fe602143ea4e698a3639a2805c15d07362e526acc5d11ab2073a7c9c2d71f25402616e8144a00f0ec42958d7d03ba05a4764500583ca3062801c4f70e7d40062d186049bd736fc2ed8dea9fff0dc40de41d38746074a7fec3a1176d3cd634883369c730e2479a41bb8a0206ea2dac1b10b69256e1b5895a999703dc6654d39870634e21aec3711c7107c61ae81f10b220d2c13c4dd3870e374a338c0410ce12b1e27a8ac6860b0e0c76c8ebf0609265e1ce899698d70dac6354dd58a3637542994ffb872e0e4c1c889a49ff30ddc2ff4ff786ea06fa7facdef10cd256e1ba895a98eb23c428f890498d73cdc0df4bbb826a31aa108cbbb042231d27f9c51b0a3a14644934fcb816a3f2a1e1c3c31bdd3b961ca8e6c9a4b011c69e4c9f9bf631bc1ab8c9e97c30e546924b99816a3b925c0cb990a6903962be855081b71474325864d19461b0c0e880dd0a69036606d80d9170203945f04b7f96fe0f827f8c36b1a250fd62a283f49fdf0dd40de4e699cd214d26eacdd50d813fb615c82bf126d3fae63d8bbb043631d27f4c34f068a0bfa7f3c51b072e344a7f2c00f001202aa7f1c43d17b12ed608a814e844708341118bb49e33144c30244c9872e132278bcf191e2d3f867aa80a89a630dec698442986ae0b74214495b86f2256a7efc2df02760c02750c3831d4131c62408c709d2f06cc74b4fdd9b3a09a422a4fdb84e2385a78ccf19045a08c45ad4bb39db20f025d8cbb317613f6603b8fd786d606fa7eac4f309e229027a2c36d1e8931ae2428c6a9fa7366c7024fd189e613c43d44f27987631541198ba09d0b144c66d806b1d09038607083e094af13d42788a569d8f32947a74ea98ece1de415887a0915313dc27984f111512dfe0168b7e9d0f0dd47434e6b870a18125dbc51b1cd503861c18147004e070a06fc0df01c12ece7938bb7043208bc5d94bb79e4e2edc10a8bc49d1b0e0c75f8ed90601364e28884509b0b055c5ca4d45873e2e5263bc3911a21025e04b801098e30b7c6a24c6b85be364a634c395077d30f66c7849881b3036c06c80dd174122b627a84f709e622b24d3cc3d18291dbe3b782c1056e269a3b7c797056a1dba45fc4f509ee13c445f456380463b1a1efc56307bd2f7e00e8ec700c12ef61b5836906da21c25dcc16717292ebe01f8bab803e017a5ccc655039d036e5ef80db185d2e5628e825f039d08ae2fa82dd1b09089e1138b951732084c1158baa97332eb410f8c68844f2e645d7820f044e2eaa5d7cc7904222f125cccc7118d6086c5d74b7f8702009c0158e8c81bf2dfc5ec80df17412dfe07180e516fd038661780e117312ec65dc8c7318ee08cc5d84bb99d522ef410e8bb89d53087c10d8c7c808701040218f24985313d42798910857b3aa415e4a4589ea13cc522492f870606c43b6cebf06c51d7e144828518510af63af892f057a1db2754c2c11d513d061b68f411e012d2e04d8b4a9f9f14741ca8fcd8a6a19540e84fcb873e39027e4c3930dea3d3c46c4fc789ea13cc2788a889f8b135c08d4e198a3a0e5470c4fc38d0a1312754c2b505761d62005c00b1d511d7e15b82af0ebd3f062868db49f7f38ec6608f4e9f770abc7dd4fbd84f200a46e84fbb84720a427dccd491b5e070a7dbc09f027a070a2c7c0070b1d3c467978f109f6b007c02d4fab9c1604cc7d58e2c9f5b144409e8fac8d9f1b3c28f4fb386da0c8c6df8fb199621c227d7c01b03513aee1c38eba852f0df41d382c3052d05262868387013e05227c1c3ab1f0537e66fc8d4903ee36bc7b44e4f9c9e0a647164fad814207127d5ce371d913ea61b686009af313846bc4fa784720dbc3124fa59c1638dc0a947178162) (q (ReplayFast.packedGroup 6 0x2cec10c8b50802b009421b8555162215c401281a7002a337469040158032005401f84151abe2ebc07b8ae281db03b401281a715b22b7456a8555086e2b7c0778d7f0dba1b6c34a86f7079e16642a08d350af2339c025830907ee126c2f68ae081df2b642b68ae081db00940d380ed15b22b542b580f3159e03bc56081d30e1503be0128ad5086e16dc22e8307034e0d7c1aa8d8d01de15145618a6309660fdc0258acd0556391a079c1ef01db009422e8307034e007c07c818b01e60ab401f85b706be0d341aa84db03da03b41548d0503fb086459940ed81da01ac054805b002204cc1e041ed855a16441af834d04f22ba421d8e428317062c0f641d38d2a074a079c43701e507b607c801f004a117418381f303da09a410a8b4483db007c0f982470aaa00940d381ed15d210ec72686df0b3507b600f81f3048e15ac2aa8025034e10dc2cd86e303a71b746bf40f9804a2d9c21b80f8831700fc2a28d7681f3009422e8307034e03ce20a8a66804b2c8c0798b1f01f2009458e85f90bea062c5928adc8317104c6ba8b2881f303e4012823316a903e60798b6d165103ce58f80f301f23c5c58f80f303d615ac07c818b04662c620c5c18b0aaa069c6c48ad5031615540d3869503da2b040fe8d8c81f3009407c8b4701fa107400f85b7034e0d7c1aa8bab1dd22cd457982ab051a26ba07cc1d3162903ce58f818b0b2207ac0f7801f007e104c5d780f301f22cb41fa81f283fb10440fe41ef855a3c5a0f5c0251639062e012818b16e216b45a38b6f045e2d520c5c18b16ea15942d680e5169a2ce410b8ad9003e00fc2098baf160207d20c5c1eb0315074e20980fd175d062e0c580e50aca33cc20981d2804b0094103418b819a2cbc1178b30819b086410e8b4280832b9c10c8ae4806b00d406b8464804b01041838a7f00820c1c06683e9034e085414d8b7514d6107c26d843915da00941908269031603dc0f78caf01590c865a7822f16b90a6e2fc85f31f41085621b8a7e819b2d9c0208307034e15bc0668af11ad61a743708215168a08c46bf8b68846317e42f9856504d616ca066c0cd168a08561178b52819b138c5a98233043a2b54599803901e20a647da82030b9603320c5c26901ee062a103c041163d07b600a83d080031b7436d86950d3200020e9cadb04622d3a020cb2300822d84119821d045e2b8459f841d175603f458a404183a601041a683550be617d4594853d0c3a0f1c0f68b19043a2c420e9c21500820fa40d384e306aa0d6c2738b7716b6081c0e98b0709520c6c50842158082107410a8b77040f2b645ad820704362ce210ac041042a17e42fa8d731651085620e8b11043a087c56942078bf217d46b941ed8bf217d414d85c683a7007c20e831e80832c8c2db83e9008215fc2bb845d034e13a4271835509b617cc2fa853d0c3a2dac0f682070b021b6c34c80370aea085453a8a7914ee13d4304852f0d82328c0e989071e7e077407a829908ea3b3422c42158aee2dac2c086db083a08542c183d304660c845af43d38b0615dc5b585810db62b7c190c5cf0c4108565ae823315b5081e1a68355078d07b61a6835504290106020832083d716b459340418aca154c2bb81a7069a136c0f58b7516d22df42c086dd0db61a5434c843d006e15d45818b0915ee00a40d18111008200440358aed002a0f4c24481c9015d07ae2c185530aee11741f481a7069a138c2f985f506b6139c103849b095214f425984af096a29e453b8a6f14ea182427d852f0d86329c6df89e503da07ac1808f6f12ca165c7fc8a670b3216d434d8ed9005e0fb2103c5830aa615dc0d383e316f2173c5ad86d10052375c1aa835b006e15d45838af50082068c0888d3d03123b24103831887c7160c2bb85f50b021b6c34c86e7006e15d431085cf16162bec02083e30bc229e42de841d04fe2b7c103821f16790f8e5398e4b083a2b7a190c5f90bee154207cc35f069a03e2183c4e909b6114c5688450834f2c8c18381a7163a101456442158b5a0f1a0d3c307042a069c1f98b6e81f303e407e8278834f069c6c88215007a0c841fe8b2286432d9c599821d16a5069e18383f9034e0f8c20783210ad233f2207c1a7060e198c2b3840e8cc70c1c1f18e63034e007c1fc84e909b607cc134845719fa103e5b18b6e86432d8c19043e3860e08540d3835506be00e401e82a507c62bcc59a840f168d0f8e1f1835506be0a945a685f5019e198c5778b131675198e2fa80cf081e2be414389bc881f0a144de43e38802198a0d3c30707f20d7c1a681a700c603e407e8b1d16460ff458d8d8f07c609e21f9c03d166a08745aa41a7869a0d6c0d3830086432d9c1fd8b72842b0fe41a6835b07e60fe400f805f0642003c1a6835b1abe0854045830103dd085600f83f9060e13a41af805f06422b1418f835500ea03c405f840f1fa6085458d83fb163908565a48b57042a2cda562ce5d01e601d2190c01f07f20d6c27383210021103e1af834d03de07d42b2827886430c7c6af811a860f0c1c58d83f9081e0c8401f834d06b60fce1f98d90881f0c1c1fc8ac516ce33f456b8acb0ad22dd4207855b16f12b5e2b380e51672085c5a6456989d2136c565901508ad103e562830716ce408c2bc8b7716f615a41fc8d9d1b22103c5ba858316f2122417485df8b9e177c31086f0958b) (ReplayFast.packedGroup 6 0x622597c01f1ad9079e0f3835c807f00fc60c4a75875608ec15281ff0be60e2453a808b036a3e1253ac3890be60eac11d81f11a0629d2596c36b1a212ca61a783d489130c8c1ad44079cf2374a131c01504c5047e1b3848880971b6c02540ed8366047a00cc01901d907b620381ec964f0c9c7c9400f8012003a592c3a51a01111e1c29008869b143c800401785e6005a037c44700dd09d61a6827496470ac47c04b1f9e423b1258ec3df16fd2c6e1c18bb288530d3c2144b1984d63f72070cd5101c105060a08eba962b0e5434d4acf9aaa2b3c6be4041808214ca2d4c3890b52371a589c5f31efd2c461d9836284630e1c1184b0f9cb60a2470140d786d60e5428e8465077e035c7694b0b89ee2b12584c36b20252c1e1b88b4084a70dac28081bc849f093c5ed825317a609445ea4b0395da0cf47cd4b0185ae3e6a57fc51d1a312bee1b58f371e652be628e84f7077a31ac343868f00ee328c34281d10a6a02c422e810295ef13d47a04af5872634421fac51307e90a0e38a867d05061832579c51d1731194632884f895e312fc1f24aef8c9a329c1508cb518292bb66df8cb10bf12bae3128e5084ab0dc47cb424f84a630741278c3084a709541298c1295d33b246be4ae78f462b9623187b095c7020403f88728abb15743b14ae195c22e44603819717c92b865708b87032a2fba570c19303222f0a56fc2a91a5a0a92074c0e90c7e14d201bc30d006d2b7672981ce89a310fc268848e95b70e4c1588fbe95b30e5415c8ed517312b5e23184c495ab13cc230901a95a70ec406281d8879f14ac1e7470985621c22568c63f01d12b3e05e8caa959b146434b400f801e00347464acb89ee39ea564c36d1bb20efa562c36b00fa3bdc7fb4ac38a3613c4560c62d1b7d29ce11d8a7294eb08ec31082c514e70a9466486df04e502ee05d85be86b70dac1ad85988c93067c32483bc8e17328c29b45818a4a1bf465581dc8adf0e547a681ce84df0e5c5db426384c609bc1b1455985de1c2a035c56f0ab20ff42c0402380d6008c6554a6f9952299e1a281c894c7152c16e854d0a8a3a3a508c3031b1e3da234bc4f10a6516262e88e6f18dd128623b8519094100de01b849f0d2d01be2c4806f085926be24b8cfe86bf13d428d835e935b11dc4b2c4fb1bd5241e01083e08e032c8c38082291631203e348880786463df23efc2c500bd1d7e50189430b2e27aa385c193100e1f7c0b3880e8e03005458746ed880e29aa0d0c01d0076068402e46e9822a32f41a283c081b70e541b584f7037e193406d8ef289130cc424446e7875608ec16e8cb91dc606dc0f88f750022010c7c34097811a025a371c0930e011b865fc8b9b03222f9a36fc5651a591b760048d4e8097012c53346db88be29aa368c32f05760cda35ac2ad1f051a9616083368d370afc7a745c78476171a34cc0c51c59198e35886a48c8b01fc7c6463d872e146c245c4f5091518e627b8e7b1a1e166231bcd830d85188611d82c5055117e61b385f88c130ab415445f986620ef22e3c3b10d6916f61b68d468b6738646a382891ba916b629481ee8b330dac0c5457f816215fa2c3c3a51b3515fe3af8c208463026413942258a3608c2110c3751e61084e1d18e6c841b1ba41098221044a083463c42138426083c78a457d816238722bcc37f1b890d7e316860084eb0d7c13a4223880210345e342119832088c108457589f611dc0948dea8ae30054139421398e6084c63e4569818a3cf22b1ceab1dc910e6183835c83df03140f74437887210dc5ed455f87260efa2aacc451fc6315a13ac01504e9154e1ba8253037d15061bf83c689cf03146be448b86da3442208c4f7082112267728ca51c7d119627b836b2035114e2028bc888a30e4468a44179e62049c322441382be2e52020cd0f077900fe020803e882314c4672835c881f142424c43f988e2315a1fbc5110136072a1fac38b03950fce1bd8de087d30ed471443e38a2238221eac38506010f4e16e83af06350f461ff8ba2879f0ed475643c386e618f46df435b998206f2190c36d1e0d0c5e16e83a5062d0c1e67284c4854f0e846ea429b8d86329c6df4287875e3402118c4610a69087e28d8de684330b0c66f42178752368a05dc6ed0c7202ea10ac3b11c51081e26a83c083fb14741cd8b8083df0ec465441ed88162f320f5c3c31c75074e1bd81a785ba37ea0c5c397077903e621d8c4881e70de4077c64d194e3bfc63740ed89160f52072c5870b160aa2066c5450a9616ba020c2250081012e22f8a7e808300fc1148c7a807f32241108c7e802b00546c8834d06b600fc20b855e807f00546c88567069a0d6c180849707ce34a42b48f16804b158c08d401583d600542be804b19e612cc1fb4015802a009459c821b16b5009600a821f04662cc200ac1eb002a00fc0208b27004a117418385f90bee159411880e50aa215e40774041804a1174183804116d2159411880e503fa2d12020c1a70ad600942ac85810dba1a54385845d060e2c9c568856504620394020403f802a009422e8307034e17e41af85f706aa2dd45b38ad915a215941188aeb01ca15445a68439167215e45bb82a7050e10544d6401581da2c8c58d801f06aa0d6c00a8ce7082a0c7c18d4015804a10dc22e8307034e00540668b3d007e136c27384151abe2bfc24c863681df)))) (q (q (ReplayFast.packedGroup 6 0x1b043668ca30d223c242fc89d3131e0eac6294a4396761a5c53e49c595b20d9c4fa4485870e135c24288270782027c0a9426d896a032c59084af04d924262798a3e84db325c48485f303623f5473d86c11946148c4e28c971faa39ec3608ca31cb602c466d8e0b0a5a31742598b331ac211d413680d8938b207c0ae8a09197226a24dbc4611505266627884f3150d242628e8b991486328c5ea470588c220a22c9c4f31211032e25a89190a52325c52680cb1642336c71b8077011e31cc4e68a931c6a0ae4230857d03b50c9e5148a9d064e2aaa065c0cb1c6e2c82065ca4d095e14a463985930a26382c66d808f1c6a07740ed80cb18ba39ac1388fe88b27325c2578c731c62164c382868f0d0a2cec53e47058e0a31fc4e2832113391c1663d87fe8b27325c639851b1c62164c41486970d9a1a4463f89b7064226622c9cc97095e3f1c23084c9044a1b0438a821f0ae61b3434886c3194e31cc718849b18fa31fc2c989a306561a922c9c36d0bfe180419085d70ba6164c3824c7f85723a746498a2698fb1b343488c7b10060b047a24c7b9d3a20ea63cc3511e4234ca639c529076232a40ee81791d9131b62308a3e921713c4279890a98cb13cc5454c63872e146c1b382c11a2531862308908886f0c8c2ed8436862707ec1894b0188be13720b5c16b00210c9e1938b008837369c599854908353176006800502a5314e11d8b129897045c1524b3d86d62cf2620c3691a2130d604f80109863144c09f8e6b1fb60fd2585c39716151696199819c8b3f16942cf85508c6714743198af2901f0d9c407459b8ab6166a5a0cf2919ca2d02615c3b104760e1c372803516de3b246bd8f2b195100d60b48133006930861b881be983f2dbc26f813318d930761ca891688f30e5c23c46e5870e3eda2cdc6e50b350b361bf82cd1f2930562888ce31f5a350404881331af62dba609c64d193d301e28e891697df0984133836297cf17247514a33872e0e4451a45f78bee340a372c6e50d01272611e8f5a8aab0cac51940f981f21552356c1271ab1189e6d08d0d0ddd11e61c989c8821f173c2eb869f0d421ab431385ed08f2043a5f2cec91ebd278e15f89e297c71b0c36682a11e692f7e7718cb903112f7667186b90d0602447ad8b6e8c3f118435d40db86563aba06bc36d0c3d035606d80d701aa038c7e74bd799a61b0a172c0a50431098e664827314e60b941314bd58d822cea5e9c2dd1c9d2f361a38e74964b161c6928b24822f045c5e34bc99c1604cc66d8e3716de02446bd4bc7808e0622187c3a30be206b46518715061e19f2281c5030c961c1c2a98e5497670b0c6984baf82ae161a5d4c6790cda0e4415a81fb1e092e6e32586c10e0e31bc77f8534970309047ad4b7f84fa32a25b1c36b02ce148456e4b5787262d5a011c3a90a52008c10b40dd8a3a13d41b683950a6a0efc06e81d088fb0f8c04d85111f5a04cc5b1417182e238ac09e813304f90d56294847d0a1a06c40ed8ca914de38d41aa8d68966f0e1c6e5417182e238a47158b37069e0d1406083c11f8a1b8a5bdc52904fa076c5bd8a6e96fb14a410b83a919b6382c011c02303b92dee0448e3496f337bc1588fb096ef12140bc8137199d2dd608e83f696e70e1c0e14a6784fa299a5b8d0110c012d8e0e4834504fa0764537816d16c635ea13ec0c104f92dbe1d88ec903b12db65b583ad0a1a0764654817709c21b8c19f8b6696d703047134b6196c235f25b4c4f50a652d9e6768d5c96c7138419f4b6181822d82595cf5b16552cbe1d48b2f1a81198e6ab8cdb1c16008c6be443f887e198c2474b61817a33b41f14b5f8bb634aa5aec32b15f52d6e16e8f0a94eb0b1453a4b5785723bf25aac04d0666067a5a9c37b1a5d2d464de80b512312d3e76481e08c7f131431f8e32969b3ae40aa4aeb872e17c411c836915d52c3e6518715161d2d2616e83d4968f2cec5a2cce5160d2d0e1cc81fb056e0a3a5a0c4ff04492b1e1bc8ac6967f36fc4b28711099a1a1434b443786da330c780433f8dc6360403a40f981f210da125c33f049a092c59eced7037d1ba60d886e909d92cee279822496730e2c74249e386d23f9a440c0f7048201d2413c3870391202e1a78ccc8f97202c44087cb025e209a440c1250252228a405c8811016049c4f14b37838607141a28b2f89aa07723efc3671fcd119e23381088db30e0c5a546bd9a32329464946b786520eea21bc43717ad03e62aa843701f1188e1bb8def0b2e370a30fc51d15b1181627a85af8d6e36fa115c381045515ae08c84ec883b13d456442078a1e18120fac1e91d7d03f608580330c3d01ae01980670c4500d610381dc8003318407e8c61000215ac6154001806a3184620800100d500d66308035166e2ea201acc61006a307c1148c40806b1b6462985af1856318401a80fd883a30d201acbab003e07d46258ccb0d7a03f45ee8be3006a317236cc6d90b5f31842b5c21d1881106e2a785ae83eb31842b58c351882106c1198229043a2ea460f8c2b00422cbc2b38d9d03e607d401e82670fbe4024101441b9882318420d806a966f08cc62046d999e630aa2b5cc61083b08bc620406b84662ea2000c6d918ca15ac6208229183e398c631841b082a10746258c5318ba00040354b3585ca0c6a599c38b1e31299e0ed81d909aa299a598c009000a) (q (ReplayFast.packedGroup 6 0x149c7c446a988c2279a10ec6a90de1083e4d3820f043a3c4a107cc1b041e309a06cc01719a2005c25984b506fa14b43a08dc500c6308c70280d88e9f06545c14741895e12cc25a80630e8214b423a87a51e4d1d0629684731632018c6a5470b86e6221a37fc45d08791b4e65186c10da5086e61d8ba10436309237cc1b519dd036623980d88def36cc13b46f389ea13cc41846a9898a1b0465186a90a3a34644c6899d138a268a354c6a911c11bc63ff87f9100a2b0c401456584f21594139418383fe060c18e41138022044c03a46a991ca23744e287dc8cef11844da43c5802a0df413083c48adb0e542b645a785ea19dc366456d85723aac57942258c8e3ce2108c69719ca36e200bc017149903561c883930ed5005e3d884af002d00de1cb839111f1005e2b684f701aa246401b856d09ee005c10882250d9a1a445ad85a68d2b0e4451445a784da2892108c01716b60e040d983b104763ac429685f51afa341c0bf8ee30192031c14e8e9f0d5207d47648c9b04e63c3c2d38ea7169e0842112ce7b155102a61c88393133500de0548037029f331459040a9802e00dc25a8b5b198a15b4054814f06d6355c0ab8225203a19861958a24844b20ec74e87fc829f2a6c74e89b8815315b4344864d096a0dac41c8f31153100de2b6836b002e2d6c01b8ffb01521b0c366864d0d223be41df82b9136902a600b8b5b006e3fec2b684f701523bf44098a8281530ae44da8225139900de2b6852d006e35f45a784710b1e3e7c05483e917b2053c03f8be914fa049c41446078a1e39aa2f6c461114d17ae19783bc8abf0ae42af45dd916a13dc06a8918802f12cc00b45cf9f322a622b6c03711690c1e76d888e802f005c5738037002e1cfc3be84af060e1eb22abc4f701a9005e257801687db13d427b889c802f005c01b83ec85e313dc2788898803313c44584017806e005c23188a113c229a47cc8a6c802f14b401b8247093611cc30e860700020bc421784b500ca315462d8be90aae15b42e785eb0df21a543308019002e31146ce8c1885e314b401b84730c3a00043038247093612d40328c5518b630ec5f4856d0b9e0bc42f586f90cc21bcc00b8d65183233f462245c9940e2adc27e88cc87db184425a8cc507d915de5728a6a860f0c1c27e44a988c218ca224c4490f7512166268c5507fa10146228021174111be39e84fd0ef511263a387851f321f021e8c44908de0ff41e8446f989e102c5cf44499886311c2028b9c87db0194296849b0f4a11d45f4861d0f9600042fd8c5518b630ec2b685570b9e0bc42ee86f10dee17b4114830d061630645fe8c2519fa2eac2538452834311243a0872f024a1dfa0bfc5f504762c4201fc3870022044c09e81ca806f12d4257817f006e00fc64b852d08e2149c303849b000212cc5738c5b18aa30ec2e7856d0bd61be437f86950d3a08746128cf30952313424283ed163a31120bfc157006e14b40bf8c9708e215dc25984a715ce068423745778a5a325c2388001006e0e1c0e1809f0966129c5738da11a4612565f48ba1189a31141ff8c5b0c5230ea0bfc03f006e17d41c381b10a5a198c1da8179100e05fc75184b315ce11cc26286c30d9a329c3488577034212540a38d3306c60be41398bd116b2089a24ac1a1094e3a8c0bf818102f20ed44d78c35092a17242298cf50edd172611d8f5300c60ab4229833706521e222a3c5450a8d15de4038b728a8f15242a382e71a3d11be6868c4d1742311426283ff0d821e5c385874e806f12bc01b443d8a3a3f3211fcd63047e172201bc03f0c0e0e1c296849b096600dc2538c970002403c2378c4d0aee316c62a85cf0bd61be437f86950d3a0fb46228d0d1b42070a1f6c3fd087a0fb47258be9005e357c5d04495892a2f5201bc4b30a5a00dc6798c97201e11bc5eacc2518aa087461d4037896600fc5ea80a51b4214b4259846f201e2ff46228c4d000215dc62d8c551876173c1fe803697ab149c5ea84a88edf0b443b78fea8b1b0ae4400442d8b1a01cc2164c65892a3c9201fc03f0f61314e1cb86c11dd61b3261ac79b0f3e36fc3bd4bd589ae209a5e8c3571d1516862d385a10aa11ee627a84f10f712e661cb85f895a32b442624b4f88c229fa17cc01505f1114e5e881ed08a6322a4cbc3970742265a403c08f100d2cfe6df884295db0ec45a74a4386560cc44ea4327864e27e24e2c129167d08fe173823e932b13d42788a9a90272cec53f4807813e38d22d7c4d900e9167e2cf8b3284db0b0473840dd8e0e1c443898ca30d0a1a4406e417586ce201a0b5c17502d5044e0478c3481970b8c589403f8196325c25a826d14a200fc6a8884b022613cc5414113872a147454189f908c2399c2fc403f819612d41368a51192e044c2d78513007e336a2d7c0cb096a09b452881130a3a325c0d88fc7107a27143608ca315e634644e08eef1451044e28e8c970b5e17cc7058fa50226212c409869718ca2712409c3950a3a0e1c0d886c10d9a328c3488af31a3217e44ea8995075634722d7c3950a3a204c2d749c58d2e14d42308a8a90272a744fc8aed155516be7e3884d1066204c42184610b5d09b6257826c84e313d42798a8084db09b425a80cb192e2c842898cdb138a00fe7358e3904e214b425987a508ea00fa4e2ce0b1f4a044c64b81b10746147441c89c51486) (ReplayFast.packedGroup 6 0x36430c8b538b622d3e2ae8c56969b1184363863b1a1625e2591c9890d762afa3c4c3ab1a5d16ae1c38099058a33242d58387047602642b24231847608c214bc29712310f3605f80c300210a5e27987890a3a13cc2998297072a14741e680170d821b3465186910a6e07442fc81570162098c6cc89430c430aec7a74263875606c41c3823b01320b141318620852f0a5c52648938aca2b7a1e6c297002e2464279851d149a14cc28e86c10d861b34651864d0d2214dc0ab83cd169a3664591486590ca37bc4494b4d872a17e44434297802e0e9c1638541052d25160d78e3b12890a5e14b8017058e2d3430c8928969b18545a68619157d2d3645a86190a3a0e9c5a68ca319f634641ab8dad146d2d36279864b035e38ec5018bb3130d2c8e3608ca31a32289258ec6c10d86328c3268d19136d0a5e00b88b5058e24641bc81eb0c2a0e9c28e829713122c6467d8f5d06ae36b44a84b1986f213cc5cd42978c2a0a5c5544ae7835e2752572c08b0ac92b8e1cc81fb1f7529b60f28622926f11843ba48ad98de38ec4c547a39a16235a3bbc45f08c21e8a36dc37f013208c47de83ea8c57117c53642d98c3222b2087c10f05b218aa193c37d04530b246e24017802e29fa0bcc0d90ec1005e00b84b30db5005e57182290eee005c04089bf00df13cc1934017845205e406c8ae3002e18540374777845205e406c8930845305e4571801704521ddc30a89371c0e2afa49bc61501b226223bbc2290c2a1efa114c0d909e6146c29a86c3194e1ddc31982290a5225d427985350d8e18ec159808115c91dde3de8def0ec501be037877691c31314361864d11c11d763ae86bb0f25238671d86bb0e891c2e3e08def0ecd12164968def11b505e625981788873146c48e4229925237bc46b421d939e37bc49b420b93220d7443c41cd985e0a241054179839a005c242852d02f2238a0e6c017090a18544e681cd002e2b8c2428615045210e4257821d01c213cc28e85350d82328c0e6852d08da20e45358c4507922382114c4f30a3a14d43608ca30a46055c00b84850a5a0e946d68587068e10e46e282c91f7211b461d8c190452315221cc4f3039a10e2253c3d114d5121638580170a5a24640bcc3a90a52085c0ee817908da29ac253848504f91c2e38580170c2a2b8c26286c3194e1b046518b1d163228941648f0915cd2c76279875910952c6626286c1161e289473e8c2c9623271448a470b9c62246400b8ae3098a1c2c1648b038d86329c577caa71bde25d2385c017074a13cc6a2815706360d1c6e2428586f21c2a105c0b1185e0a141054ae78fe637bc4244439887220024dbc8951c76255221cc4c50d82328c43c88e3136e10e42918baf13212b9607380b11e7d2b8e30c801691c32384784899c95bb2b8c3a380850ecd2b3e71d897494df27d421c88b494c7269480588e6936f238c80589a0934f11843984637832618da4d1cc6d0f31044e699811293270ca45d4439b87362d8a4c6c385169923961988b0285f72d3c3d842f985f60be246ec3a516a500de1ca8036914f036454f48758756298a41ac369164520c61bc8aee900f0e5456e46e787021b9a401c4f118811ffe1c98397072a239a3fdc393072e1de200bc0170966012a3dac4f50f691fe636086cd161e3cd23dac36d00811e2648c8759a016289237bc9b70f69194627b836b00810d56195835481df0de407786c2802f005c4de454b89ee13cc43a4017802e13cc53f43cd86d614e40c98e3e802f293441c80170a9624621e5c3cd079637a22a5c51d0a6a151e36686910f2d110616a831a886f147447e420b820e31641058c2480df1d643b8806f0ef10c9e35d8def0b2e133c22042f785621fca07cc2390ca1005e00b8a7e80df146c35d4017802e2934037880701f21ff449889bf0d7e37bc3b987130b5e1a4471880a9064d08fe1b48f0681f3005c526806f100e03e45538789072616bc26286c30d9a329c3488def0bf224fa07cc3930fda20ec15885970839005e526806f100e13cc00b8fc10b5e38c407c8ffb047e0bdc40983278bf22634190899285ef200c3ff87f9086e1fea11fce310b5e13cc17b823f064e146c29a86cd0d2217e419089d2847f2aac4fb8a2706620d9c80f40f9802e36d426d83870132070c71885af03660ed46ab8d7d159e3a8c0bc80290056151c11f86f70a9603d42d580f8900f26f441c88b5072613cc1b58255100e204e7e1868e900f0e4c1de832b144a2d6c4fa47dd864228923cbc2b51d2101be03787968f970e4c3ee47978c2229343e588a709ee1e5a402c4af12e11f761588f4e8f9713cc308879714991eb625789b88f2f20e445a87970a362aa23d2cb09024e2a723cbc5350d8619342578f3315310d561b58f7c85ef14a441d82f706aa030405e8e8316ce0d140498ed085ef16bc71882f70e13205c191880c85ef143440b880d106a1fb42ed82d7070e02646fa82f680df14a42f9806e8dd30da4384450d86da2de21aac50d0a520d540498a6e8b5f14a45bb85af0126022413e8e3503b516be2948b77028e299c71a827d0b5d01be2898cdb1c6e1e245bd86e900de2cca328c37503560b5c32841478706051c0e147898f622d3c06c82bd01b214b41678f2c8edf293c51f8e0712ad16be65483510b5e29ba3a0c95b037d1bc66538dcf1825036606c87b08a4f))) (q (ReplayFast.packedGroup 6 0x3a40bc82dd056e1b9e2898f70856f13cc1cb8621072e146c15b89848b17162c344864d118638ec4c146a58a7204745a444a381d205e42518a9f09e609bc31fc5e91449128e25185f3062603a42798e7b0d9a1a4431f81b1197237343cb87748ccb1e5c471463f89e639ec36686910be61e5c19a83370c720ab437388788b4b13cc73d458b866a166446144a38a5a03a41db861c88632724249431381d20c4c208cb3b078b1b3434883350d490c4e0748313078a1e04218841106d224fa218cdcd08220dac44144118a3613cc1cb8234878b0e5c28d84f306620d9c020431381d213cc73d86cd0d222e644fb84f3072e146c15bc36d046b0cd4020422986ce0aec0f28f7306820bd20ddce970b1633e4765419f8d6210c2074c0e91499054669d8f9102a503ae5a48a0881d308a40bc80e9153e1464075815108c21864591415181d605e454f851909e61864316870a81d705e40dd8a9f0f7e03ac11a84f30a3214cc3628647050a28a2075c4f30a3214cc362864701d6013414282b7033e0ccc4ea40eb88c213cc28c85330d8e18ec1bf804d0626371466882ad01d62b4403b80b102a23382189c04d09e6146429986c50c8e24ac0af819d0666281215bc04d050a23e44ea815f0b490a361968312850b058414b41bb82f21efc23081bb15ba0a1431f8872850b2a7c73986c30c9a186445641bb8f7e118427988a70a3214c4363863b037622e45d9807f01d7013407582b7139906ee361864d11962c1c50240e9845203a430c81ba83a717a425141bb83a613cc28d8b030a65067e0dd819e83a71ec40bc8a9f09e6146c29986c10e2a147c51281d3046b0dfc6e281b105ba0f1417f41d388c214b423889f5066630ea0ddc19d023a055c59740ef858615e2074c619045203a428d84f30a661b0c65380ef08c206ec39c8def0e8906ee32680f31c761d92077c22913c613cc28d85330d821c5428f80e9015a03bc0dd85b103a61aec43541d396ce21c20ddc4f30a3614cc36087150a3e1b0c326894503762d04710811d07e6254a077c4f30a661b0c326875d11c21d6c39c81d30ec903a630c89e301d211843de80ef0e8503a64f1851b09e614bc36087150a3e28941be80e905863712074c4110a3613cc2978a1f169a08d407488c8846b1b14323849302ae08d408e804d033108d616e837d060103a627988790a3614bc3618ca70d821c541d0860d110e0a142ff852f0d8a191c3638665009a0adc5aa833301d20bcc1468234969b146c279852f0d8619340dd8b41168e04741f98a0288230df428d84f30a5e1b0c3a184110f7a069c3c04a1f82f22a7c27988750c32216c3a98b41125108a65548a4d143e05e411484f3144a2b1e1ce8ac7153d08a6114851b09e614cc3618ca70c322bba58ec0c5124d2b1e2f48bb684530dfc1144a639eda3d6c6cd4a1f943e278c5318a5109e6146429986c30c9a0ea446581af1c7628144c4837b05920f1a531c9e3149a146427985330d821c5428f8a25116a13cc28c85330d86193471d832712e9287e0bc8a1f1576297c7f98ac7125613cc2998503163a33445314ac79fe624ac27985330d86193428189cd11960b1c0d78db11409287e4f184f310ea24624f1c179153d249e1d68ca903b2135449349b7818a3d64569492796d62db40bb86e30d9203fc00e81c491bb147c50448758746104a433ca352016249a330c519154503be0778e728a070e7c209424b872e120c1b68eed061e092c72a44838d0e140c7a743619dde0d843734243872e0e4450f418389e201020bdc3ab03620e0c43a82dd090636640c182430aa205ec1808d4300220bfc12082f88c8b0da41b3893c81b70e5406d463786d613dc28e83950a66010431b8b948c630e541fcc36901b50a5e026832d033905e600b8a7e80df1fac3958e210f99005e41c8017136e0bea00bc017052e184430a89b700de2d8c6be80b11c621ec404082bf0cc218c2037c0d912ae1e64040806f149d005e4db82fb1552005c4db84f30a3614d43668691169a05e41b489e303160cac3c84179969a005c279851b0a6a1b3434889b702f209b406c894a802f26dc17d8297002e0fe45be8a51052e26dc00b83f90c8a219c59d86c70c76342a433cb7d0f3119165be80d912ad0fe64db80d90a5a02b41fc864501023e32322c3f9136e036405680170a5a1864322886687f3005c4db83178c321e7214fc8dd053e0c5a00bc9b7052e005c2968ac707f218741bf84711e3601345d043f981b216c4296855d07f12b1e4db80d90b6202b45638b53010201bc5b38e210a362afa5b3c0811b7a2f6a5a9c9b716c52b1e2ae8ac716a6146c56e806f0f812d4e35d87bc958f1ce43b287670a362b1a4a2cf2912891d6e39c81af0eb52d367188296936f0a5c29481ef002d1e8e32689b6852f20e43d1829701b214b45a98b4d08c2184423885b118ae2d6646b859712512d4e14b80d9169a2d4c279851d08c214d4366869112ea2c545264b538c2a1e8a5a6c29705f61e8c14b80d90a5a18442388b528f470a5c5a687a308c21d4a3d1cb4d12560a5c06c875309e6146c29a86c70c761e8a5a6c29705f60a5c5ac80d90f7e13cc28e8b4d0a692d6628e84f30a6a1b1c31d829701b22d64685897496c703644ba4b5989e6147429a829701b22d643b083a30d9a1a443ce90211e9d2d66296829708e2) (q (ReplayFast.packedGroup 6 0x6ee1c081b3075a0b746f08f6d05fe10c417c40e982f203a40f581f503762a7c27985710d86329c3318aee837705e40dd84f3153e15c43608ca3041507d6279817903ea1a3c3428571153d07d60bc80e9037607ac0fa86630a560e1c0d884f3153e146429986c3194e098c0bf8aa7070e06c427987dd1f523bbc1718591067233241568231066d0ce604f808f1eb62bb2131c4f30a3214cc19c86cc84630cc44fa41f583d606ec07481790462098c04c8cdb03e9098e0dd852d08e20bec19a8c3a84631a1c6518a9f04173b9448c41f581320e1c0d884f3153e146429986c10d86328c6538ee50f2e238c0bf82c50b5608c466485c119d6164410580c3017e3ea40fa88ef02ea23da105c2c50bea0ebc13180c30c1e135410545718a3214ca208c2bb11ad0ce63488797137908fe1c38099047d082e11d8387013208c405f81cb00521be400841eb81d2184445a820b02f207ac73986c30c9a2b3a105c0e90c22082a146c3b518961132115c3b5036617d411d8ee3058a031465c844d178e0a92105c1bb01d205e454f8aa709e6146429986c119463b9436686910d86082c14683810456193442d8ef919a60b143a9428d916a13cc28c85330d8603cc537420b89e6146429986cd0d220a34105822b8fba06fe0d9822b037e3b2a105c4f30a3214cc36186cd0d22193410583930bf227d2146c4f30a3214cc36686910d82328c772866484eb3fd444e41eb92e62a840f588b2847f355c6be8b310ce2070a11ec399051908762818900837f17d41c08e97047a0ebc0f48f5b1d46319422641bb949a1854074418b84821e22076c5130be60e0c0dd40e981d203b423083c5098903b6076818b01d213cc0bc81bf043a09d455185190a661b0436286cd1946191c3488ee5082215c419c8767047e1e5219cc3b1018a0764654815709aa397c08e83388ae3236c11f88f88823146429986cd0d223fec242832b082112164aa87cb1349104628c85330d8a191c020836906da25544c581611e8d09d61128a4309e62a8c28c8695008108d628c8040844b0da41b38946843b13cc11a821d04ea1efc11d8225058a104c4958313876226da13ac23504ea2a7c189877884eb0e1c04c82250a32104c29986c50d9a191c34882751e3e070c08e813714ce055c19cc3350335089604c8387146a219c1958dcd157a3c7c0e18321023a04dc345822514cd087611a8a43043908d61c783911ff600dc3ca823b058a26da10ec4f3043a1464020836d06ce281c6e68784843b1ebc5008dcd1f822af44728ab0837f03b40c580e909e605e40df8411043a2a8c28c85330d821b0c3668ca3194e1a447728339046a1d9a19cc2dd06721b9c2424339818a07bc5b58ad309aa13840bb833f163508760df84f31546146429986c10d861b346518ca70d223b9419c821d0ece1f2c3bc421d96d608742898cdb01122c6a10ec797043910460bc80e9031603b40df84f31546146429986c10d9a328c3488ee508221e1436887668823104449580c5124e0ab4748441193820e4c3e585f9128d0ce646d87cb11cd06fe2798aa30a3214cc36086cd19461a4477281bf0f7e06c419c8eef04e90ce604c83871e3e209c0e18b6b09b604dc6998e9684eb1e5c47341bf954613cc28c85330d82328c77281bf0f7e098c062892a837f2a8c27985190a661b3434881bf0f0a1fec2fc41bf93f217e41c98dcd1f82273c47289c681db062c07480ed08c21314361864d1df222e2076c17901d2062c07684f31546146429986cd0d2206fc439823585763a420dfc18b01d205e40768aa309e6146429986c30c9a062c71d898881db13cc07682751576146429986c10d9a328c33c86911dca0c4c0df874710be21f444a823b07620314162832b072205841528f7d03f20ce20dfc5330d8619341c0836b037e3cc403b8411046a0e3c1c88ffb006e1e54518823b018a0b140d981551d62224a11ac36b046910461b585330d860e0411a83911ff61e5451d82c519a50c4e28c858a84eb290c13a85190a661b0c326831307222b9c44a43138a661b3434885f900820dac445427594660c4a076c4f308220b7455185190a661b043618ca30c9a3b942c582750be61a9442f80ed10f909d627985190a661b046518ee50b161b0c65382dd0ae21d1c42f887d119a0b14076836d0c02164413a457186d613cc28c85330d8619340df80770d82328c772858b0d9a1a4416e8381066a0cdc15685a50ae237ec4e74571870208ec2b880ec8b4b24b466988e68b17151c29944a385ba0eb40d98b13047a0e045314411954622e427985190a661b0c32681af13f10c4e5008255118d062e074841103150ade1db8b20831703a4251818b09e639ec3668691072e18843b0418b81d213cc15b826f0bd2289407484f31cf61b3434883970c42062a0ddc1bb1cd5062e18982dd01d2128c15b818b09e639ec366869110ea0e5c2c586e7066a0ef419b836d055a236458e8934831713cc73d86cd0d2209bc2f48397031618844a5425386ae0d24180418b89e639ec3668691072e188416e84f31cf61b0c32688750b16062c2f9838516923db408e8253109e21842498b811d2d162e27985471cf5062e2798e7b0d9a1a445de83350315155616d869e856f128c0748179056e16944b983690aaa062a15bc0e902f2162c15b85a58d1e1a142d242b78626) (ReplayFast.packedGroup 6 0x1f3c250817907262114251882e824f06e411a8127192e22d2093c127056a1bd434786851ce62a7a093c8391d4616dc25782b5037e0e4c58486f5024e1a1c516866d0cf207ec149829101620d042268157047908d664b88b7037e08fc424836b09ee0e4c51b8ab9065608d211fc1bf095e20ec1c98a3716ba2aca0dcc52702f2051c25081b90f9d051e0a3823e8a4f1b6429385af0726192c2c686f50d1e1a143338b688b1b231428c858d16c222da2d7c5270b5e22d2325c2b110dd149e293864b0ccf146454f464b87260ad42a3454f8562261a293cb5b095e2a6441c8393024e2bec584832b05622542280c519106d122e0bb8c7083030ed479e852703023192076c09f056e2aa4076848b1b9a22d2245c393056a146c2a340ed81da383c28088b90a0212d425e854f13122b6c3e58a8b151e122c347454f870a0e4c10389790b220ac411c87cb16121a2408e86690e1515361b482b11e85152e512851f118514061c287391c1e153c43584b506d21532076c0ed0a96140470688b88a030e4c4bc883d05621f2c3d2868f0d0a39cc2578aa281db153c28084a102f21f540768b3319b6164403b87f31c2221145128f1d0ccd140670688b4837306e41c983b70942403417b8501105d153e28d839312ea0ac42a3454d916617b4447454b8942212a251c519056a10ee1b584f70a022b2421d8d12879f13dc54f88390ae2074c36181a714490a56250883a804b32bc6ff80930112009210fc36910d503562f4851f0d4e32ea039cd5702d235f41f4852b0bea06cc28884bd079e01cc27684870a9a153c5f3409f843e027c14a88a70a96192c3b48c31198a128c30890030ee203543b58779126e1832325c21f013e0a542a5877d1862128c308864b06d61d0a325c8a70f221efc2f6c51f0e3e1a44325454b852a229c04f821f0bda263c6188cc50946184433b854b1ff6268430689cc8bdb27d41c988a71862331425186110d7e232c45585ed144a13cc30646bf8d7e2d5c54946bf86d62d5c2af8f4914350a5614a8775052a027c10f877d1c1e1d0c1c28393076e0af43b182390c220dac0d587bf1e9e2c242f88687023a3a0433e460d8bd239a214ac09f043e0a544c78e0f10f224cc27b8ac5072e18444e64295813e087c14a89f489171a145664295852a383c45a429589ee32544ba409f813e087c4c78775091639dc45389cb13420e44160836d09ea0a52245c775139624cc27a86bf136a1aac43c8ac5072239dc4d0409f8c1a229c04f877d0a320e4c15c848b1405027e306821f011e027c3de8743056e06fc3c8836d07020edc16886f10d12192a04fc2b90c1a229c28c839309162a9a047c13f1bfe397c04f808f09aa35ec0ed8f79035118363d889f5043e0adc30685df1af918365de855f0d1219344ba8e2f1169177e3558f651bfd16365de88bf1a21107628d82b9072631021e2c3690fe9087e41c83c50942087c4fa850f05ba33147b8421f843e10741e2454789ee2cb220ec9f716b62a7c4df8547159a39cc54d8d51116d0f1610f8aa7076e12846628611057a0f144d089cd1926146c0e9868f153e1a1434b87ac878b10743478685078a2a7c51281d315510f1625783c4883b324c3e58950878b2aa428d83218d2e2a6210fc32106da13d410f88110e6220045ad858d07262a7c14ac5191a21087e190821f0eea0f144c8421f86da13d41c9821f0f022d6c54f85191a2206ec66b421f872613d415c8e9d15ee1074343868f0e2a19b43428571043e2a7c4538b5b1e7a14a44a18a0501623e242db8294878b13d45ad8a9f078a15c2190c839144a177c75185b7137a0c84343866d0b76229c57189748bbf0edc2fd8b208b7714641c8836d09ea0cac020421f8ab6146c306821f0d2e16ec2dc85de8ac70e542b1475d9dce36b23adcd5b0a8a33622fec5fd04b1046e1a3811a809301240c244ff800e001473244d7800e39621efc36d066213fa13dc3df04f500966bd84d709aa07740ed834f0182009413e473985ba38b45b580bd026a0c02390c50f0dcd1c2e77a8f728c0f168c30346f984721f2c6a98f728dcf0b747b846cf86561a5235bc35705c22b7a359c13503511a961d68e74880f0b1411d840686270b1411d83128d43026413e8a6702da044a34ec13d03891a561cb86ce8a03140459e468b85763efa189c699062513fe27f8dda8cff0154008460f85ba3d9a0a1c3af1a02366c767860e826b04d40a180108cf70ecc162823b166a0c6c74f834705c62b9216dc1e90021000e16d800288673bfc219867e8ce31cbc15f87ee8c47188c17789648ccb0ab408442f785ee208a327c32f0f89192e1c982b50d6d188637181c88b830ac419182d715d516ae1628cc884f70f9c13d40cb84760eac06545a58f92208409788088417082c040807f0f85082e39080850e45042e0858588835f082c0d7423f8bea0ed4295823f1aae3c846be800b166224bc0388ea2828f355c5b58d7d02ee1b8c0a3827c898f13d47d441d38a360e742f481d3098e2eda2c5c50b1ee1155627b8874894303a453f41d38a3e05840e9403188ee15c436186af091e1b1432386c10d663ff42f28d9b0d42055c34e84a100620662218c5f107423ff433d85e10bca155203ec78b00fa252219cc2f904c70904008420b824a3d2a0fac2af1e8507ae0ff8d3c833f192c327819f09a5))))) (q (q (q (ReplayFast.packedGroup 6 0x81a116c5190bbe0e4c2a3885f03a621420c0c1810333144c3734181937a06041cf8611002e06641fb8d5104590fde2788430845b20645cb8842833326f40c0839f0c22005c28c85031cda35442788ca30cba1a1c38e8199055a08b435e8f4f129908b646e8a588333005c4de8181073e39b40af86590c8e1284017849b030e0e145fb82bd07ee04747c7822d0331060628986111cd616441c28017137a00bc26d8d5103020b7417f81e312021be446b4181805e26f426d8181094215841678b750899060628c8180889b136c22685df144a0cac7608c928bbf23c40e989048ac326f401784db0a320604017849b030e26f426d844d18060cd419688f0889b05845124431972a059c51241818fc21f6c3f283931005005e00b8a9e82d7388c71d401782d610bc25a801682d706042f385df137a158430c8a7f097a05ac45f851d06f622d45538533086211343614431873e147429989750d8619343608ca306ea3fdc0de8077086105ae5dd813f1bfe022404986e302d601540d44561805e26f42ef85e70c5e22d41cf851d0ac21b4c0e8462f81b232bc3558e0f09de16c429682fb08e218cc5a745e78302177c31785e68b0f073c68c81570b0e28da317c1791be6185430584f50a3a14cc36086c30c5e289480588388c5f0dec1d282dd1b5a37ec45c460b8c322a9a2f3c181137a186425789950bc73f2c3d845df805e24622dec4a1105916be1c086f10d850abe11c82af1bed166e27a84f710b901860848105007201822c6c4f709e221620c0c181153d13a62508844830313a40c0458b87260efc37a836b119113a601789bd149a24642c584af132a12d42578aa706da14741c984e9172a16cc36681570d222aa441c83d31e0e28922c5c4af137a331454c84f1056a351c1b489748ac32d443d8454380ee1532293c4f509e2248228ac09d04ed006627b801889d31a5c5b48ab289b7240415888d689b30da456c446780b2119a218c11d0861128e261804a87370ca41cd449386da13d4248c2bb1a8d04b627b83950a3a1b043618ca30c9a14dc0e885391fae04b4091806a88f732bc26d813f03620dec1d282dd0af22fbc6c5410b8066042c0de443186f6073c0e88157016206a4180805500ae0d5c6338ebe82c714746518e7d0a6e0744635835b02c610c20c1c3690305113616486f08863004c035442d834e1b0a1e7c2dd1d850d560b381fc868313d42de402f805e26f2188c94313d637bc501430b979a37120e1c1b30dca0e1c01a85cb1ea231e40e183631d46358c6d342b79c4a24fa159cd3b18ba34da017c02f13e90a5e7fc85cd10c50a4e5958ca11a2d095e3618acc837f1854526410f9136297452d856114a900be0878615005d050e71288b4813f2ec41068ea51f69023e3ea8e250fe501e64588e2512e100be04f802f00f2293455483a10a36050c0ab8e89097a023c3058a9f0e3618bc65d8a9882870ea464e8d17017a030407886b2811f39dc31f8e89153d01e604f802f00f2043c55487b11d122a7c30c808f154d043e04f8a4c811f0e8427b8bb71baa17842f285b9028501e603c88b5195e023c03dc4d50bbe3cfa03cc897027e397c26a83831dbe0d3c7b140318ede1e62017c09f037e00bc45a80311be606e2021c8291bde1fb2018c81f09421b6444b402f837e027c52686190086207c02184a10526225c0188799095e295c5ad80d90742146c5278a091492255c34b823906ee3ff46ea86c10d861b141af85e70bc616e43368ca70c8e16547fc8543005e0a5c0588b42805f0acc11c8b770a22386c01780b1051e397c1858311196500be1a8866906ee0acc11c849b005e095c0f18fe8805f01dc03d807918ce0044017810e852f2d6c504852903c2055c14b4031953e293c0e984a10a22386c1c184f50ae21b0c3578d51141229241d684931eb600c40488d3f092100c61d084f51baa16e47fe85e10bae378408e803085272944021c83906f6128455488b500463adc54f804303a62892148c02302f1010e1d480431c4d008e2888d4100460722122c4e9048908fe52a84af14b508f6653864d06f231bc2e8860100ee04742c88a10837f027c0df82358c3229320fdc61914a106fe41c809f155229340df8aa70a36084454c41bf954e12bc1bd83ce837738c452541b9894220e20a1c51b09ee14cc361864d1c4a3ca40a141478d3e1a0423d84270a7d050e28d84f70a661b0c6538dd506f20d7c2cd85fe821b0e842f8823906ea13dc0d58e731baa3ff41af86c10d861b342dc85e90b2a19f43268431021a06f204fc09f13e903b659b8db50dca04cc26c86a0813f03b404f8143030206e4012852d0376051c43b41bb897a00940d985f50a5635f46ab81690c223a8c28a8d63085a30420dcc4a11001060625a8178828703b404f86d9028621dc73b81811afa355c67a80bd1af6015c6114181896a051e73b89bb1ce61b0438a89cd0a3e26820a1c09f01da050c36c8876828703b40c081470a56050c0dc8e731375051e0dd8147047a1b0a0ddc1fb03760b742c582b6830303b411a8181095e06fc11ec64d0a72190c3fe42359c6207ee0a381b98d9a1a440dc41bf8d1206e63fe83551335051e56589c0824f38ec3f840ed813e03b430881271afa355c05e8d7b1dc2355c6be80bd1af6015c76d8cf5076e0b2c5d84127824e05e40a384a1052a) (q (ReplayFast.packedGroup 6 0x2fc28786e70c32033444d8a0d09ee402a066c51d0c6e0e5451283f910dd030e8058a0c817f184400584390a1e1b9c30c86110016240442d88f5006e0cac328408d82f216f409387d280eb090405f842b011a01d2053c0c30d6d016e28c8c0680770b743c4801505fd002e29682e9030200ec00580a70942033416285df01ca032414c847100b6086a072c00b05d2060401d80a7019a0b1425085df02f206cc77783b10a5a076465484711e22138c65b8117043503360bc852d019a031411585c703663bbc11d8bb301ca1872066c1b31dde04ec06480c7019a052474640cd870208ec7f08e49019904ee0d98eef053d029e1748181001606cc777838100760ec4053813b02963f7c764414b8a5a35f40f9413b85d20604005803b076206cc77780a7019b0e0411d83b103660a7c06380c91d921db463880151e05029e28483dd029a33a424c8b311865010e27b84f30f99002e0dc800b05d206042738042813f3dec361404385d2060401d800b013e142402183dd029a126426f81ee813f00ec25c800b05d2060425780c50762027c053831f15a5029e1748181001637c4296861d05d206041d8803b00160314257809f014e05547308d4a814f002c174818109ce0ba40c0800b0a5a37c40f0861c813f14241ee814d16623d8424c406f8a361982021c0c505ba122c0be809f0021002e037800b02f212842ef86f3153e1464021400b8076354406682d300760ba40c0852d06f63f7c1468ec91afa0ba40c0803b0a5a0a34257806f06f63f7c764814b07623cfc5b784e10016062405380471f3a3b0c1ab82aa819b0334037803b05d20604296828d0276122c182413b8a5a00ec146850905d2060419c834903ae3b24240813b04590ce61748181007614b4146806f1fbe0c16574861c851b0f740a68f55097211cc65f414b86f60ec40d982dd02fa0fcc17f8f6d067103361748561030101be30c82d3007618440aa82e9030201bc750814b051a033467b842913190a360a58155070a0ec41a68e1b060a1adc180406f8a5a07840bc84a10bbe11c4280806e83c300ec28582e903021b9c2578f77070a0d34285815507620b7c35b80c91d9206241ee814d0c8501be250806e81cb0ec4152857b036617cc1c28363022e0a340f085c509aa0394735429f8476075a10bc65f1acd00ee01d81b883af0ec47ac81d8813f025c1fb403b83660ba40c0852d00763bbc16e817d1d6e027c390861d0a5635f414382a31f11027e16e83b103660dec1f98f6d05fe02bc00a829f03b100ee01d82e9030217d42738d570a561a4c0eb8d7d0c2a153c169809e80b712cc02d41d7876206cc06c8bde80770ba40c0852d00762b4c0f786d90a9616b459884d5015e37c430e8e6b1bfa0c0a01dc2e9030214b40eb803b03e73314161861c80770ba40c083b103ae07cc797803b03b22dbc14c801f041d00ee1698f110076085c7da8299041d07ce17481810762075c0f984a503b107ce0eb852905d206041d882d30c320dec0f98ec306ae0b7c59881171d920aae66a82aa83e7075c169837b05d206042948b3100160f6422c80c903e5116675b858887b314b423985771e4d07ce1748181076232a427084d500162cc40f983d908b2029c75b8047184507ce59881f31a9514a6174818105a6085c252c2991845075e29682e9030234c430e83b10a1e39ac66283851d86168c35b80c905be3b242598f5506ae17cc06386330b3a0b842a8865f03ae077429484a489673ed475e44a5953e14b417481811a621874662858b094a00a46a544a58d821c542f384438dc2110c0c9874e88872ffc1198b8a83af06cc29681d7166212cc252806308e615dc22180df185e114c66346598d2e14cc27b88a2860b031c06481f30609179e28c808f0bce1efa325cf5304c60d5c7b6406f815a01bc1058bd884c7098c7a9464398661262319ce1b125d18be22e8d1b0aed010e29a86c3194e010c14a45e78a3e1c9a2efc9a70e0a1caa146c35705ba0a322c5cacd1ce622c22c4cebf1edd112e083844b01fd15861bd83b1078d153e1518ea28a9703141d881b3058a08ec1c085c7013a3ac4539444d858a08ec1c08e4887ef09046334181830220e21e7c4f509ee1f5a116cc3d0605060600b8181137a00bc11683cf073e140c736865d0e3a13c427b84f50c3218541fb849b1aa2152c46643f7956e2e5c517422d830200bc00b822d079f126c17bcb2507e508b60c0802f002e18540e7c8f503a624aa0c0c017137a00bc0c0822d039e207c3f38849043b0ad41a041cf843a073c17b85030c6e0f1627a88b685ef166c2b886cd0d22162c42d8929055a16ba10ec1cf07da0872116c8390302331425041cf992e12820c0c0170a3226f40178181078a08b417b882307262ef41df86870d121a3c651864d0d0a2b343f38e99039e02e40b287d50b122122116c3c5045a13d427b859b07da21c42a7839f1d8e3b92116c50304590f161e783f705ee0f3c1cf8823078a354441f43c58a3213c4688834107890fde6a8839f1cda328c36086870a062b3427a8a570f9625fa1e7c22d1aa2149a116c4db0ae21b343488fc91201060600b8519137a00bc3088181045a0e7c1e782f70faa151c41143cf873e0e14250815f1cda081c5ca865d09ee1c741e785190936152c44f88950c961af2116c38509b61f9c250822d079e) (ReplayFast.packedGroup 6 0x255c4c4894b04fe049c343832917c1030e00f80c30b1a02b400f803b025a18440668ff30a661b0438a89231256147c47a40c3916a042c0618123015904b61c285f300fa2d22093c4f70aae0e540b1412389ee0da428e83850a66351c70c86c10d860ab4058864d1fde38ec08e83d50606094c1a782e105520a9467d86df040e2a4a085c2350159030e30880ad815a030c064c01f11a5030e056886b0192030c45f827f05d200ec0c78123072a0de428e85331c322e54361864d025a042a091c0ad01861d8c6f88956819325dc056c0c90159000e28e85330d8206b45ca8e410cfa00cc00140c98192232406488bf01861ef4559851d0a661b0c3268fef024637c47fb808306ea1b04651827f024e04d46a382ad04922afc7c1830f146d04d60358a60824f147429986c1194600ec25a81270a6e055c55c83d31d2a28da093cdf1149d032645f80c301921d0c6f88493113503261bb851d0a661b0c3268ca70c02154c6a38fef023a3fdc12686c1019237c452640c98bde06b43ce837b07e637ec7ab87908187032443580c9015a147445f85330d861b042ab80c3019a2a7c09382dd026a0eac6d6895c826b0b741bd83a7034e36b44c541278a3a14cc3608ca31d2a2542087c55b00d1033625a803a818702b4064855701850326056851d0285030e30a8956815b007c48c406b8a4601ac72d40a79ce62b34436407d85ba05cc012813480f7147421c4025836e062a004cd4b1846011c0c682090012365a00fc03b003e2b4c0b4816d018a01fc03e83850d320ec432582ad097a139c714806f004a01ec26181a316ca0c0c0008d8f07a2196451e86cd0d220cdc05380ad018608cc5f540c38c5208cc62340ad8466317a053cb9d170618a45d3407d803e139c03e407f95a605b40b481ef09c21a6406283b100ae35ec4408262803f00ec00f807f003e35f400f8ea3053a0a8c5d8407f834a355a00fc01f00fb01ec590401f80f6007c17d852d08e20b4c6178c3b045e315200fc07b070a081c303803b096a0ec42968f7705a60d5c16f86b7018e03247648217026a0c0c6c7801f098611cc2bb8495000101ee1d8803b193a2f4c30a803b1be201f403d8cae80fb00ec6f88e89153e14642968619014e0b6417d8471015a16c429a8bd918ae1b0c2ae8ca701862b1c03e8865111901f603f807c81872b7454940a780763a2430c84bd117e2aa4563888f007612f430c8e89153e28dc05386c3159a2882053cca70c9a00ec6f8852d1caa17446378591023a01dc1818d8f08aa130c239403b9072002e01d82e90302128406680a701b20e0400580c305ba0f4c14381eb0601030e17481810076128406680a7192e030a053c5f507663b8c1c082c5013a029c0f8817e8187002c174818100762ecc08788a701b2061c09382ad0276057c5fc833507da030a09dc59b0ae21b1436686470d223a4447882850e99049e005803b01b2061c45382e903022ecc08780cd0bea0ecc77184a1070208ec09d8077014637242e1812702be2c14758815b0b423702093c59b0ae21b0c32681271fae21742dd885082770ecc1c0823b03e209e42b2827302fe1adc0f482f90dae110a093c85319a6240a053c38104760b1404e8075089a09e42b280a70021043e30880cd894200ec66282e903022ecc59040bf9baa390438b8b9480d306b429986c119460e8c6ea8bb71cb6148c2c185730bc21274340853f00d2109a01dc00b017e00ec25080cd052a1f9c41184930fe5033605f803b0942002c174818106f620bc3f387f31092147470085df0d7500ee41c80cd0a5a043c22d81370292386c1c181b1017e0ba40c0812709ea402c01d8a24824f0334087845b026e35440a48e1b070606c405f813b024e402c51b413b85d20604296803b8076090400881ff050e1872093c51d09e2295c4bf8631145d043e41c8149019a02fc005810f153e049c27a900b05ee2892093cdf30f7a049c4ca8d390972289453b8aff0caa2b5a093c8750c2a2afa087c0cd029202fc1748181095e05ec4ca8758819b02fc00582e90302049c06683cf0fce1fcc3ea884910460ddc1ca8483194614dc0ab810f10960f4c40d851d000240641868e3e821f0e54241824b0276206a066c127017e03340aa814b09ea043c461889b072a104a087c14b09ea18dc0878a5b029a39ca0aac00b019a016c05f859b1252216c49182111ce6247c0a6c23d0d85033609380bf05d206040a4851d02960534437889b06ee03346cc8157066a201a0a6c51d093618dc108823e8297232431b8a5c8293002c48c413b87560b746d641279072002c30a837b017e049c09d814909ea052c4658abb1ce6402c36181a71471052e27a8875153d052655c88c90aaa2afa09dc92910b6248c739842d039d049e0058615017e049c28e813b157e232c10884af156904ee00580bf0c2a049c1d1813b09ea402c5ca8baf144904ee28e88c9130e161c32b864d044212bc55941279252216c495851b0422045e257891e817f002c05f81790942049c308819909d2289408b87e6824f02fc250800b0c321f9c41788230fe61f541ca868a822f2e5c42540bf9072143c37386190c2202fc6a8845b023a045c28e8127144a0574195856e824f282428e8aff19461b0434b8a48822f002c6a888fd006e2894195892b11ae247c28d818281cb23045cb8890817f))) (q (ReplayFast.packedGroup 6 0x193434486d112f1021600189f880ff13f43c28e7f128d01c603f808500e20edc0ae408580fe139c01783e9010a13f47cc864d0d862b340a684e7005e13f432686891db60fa43618acd0246292a042c07f00e218646be80b109ce00bc76d812710ed01c603f8d7d1aae05a41da8edb09ce17d40d980031d4601c46b182e706c618441c6407f80fe00bc04284f706e202b42e58e2d02de0eb428b80a70a661b0c32681bd023a06a4078830a814f02b4042807f014e03cc52481ab137238b405889710be21f2c34386890cda20d2079c0a7153902b6042807f014e02b47448a97014e01fc0428a9d015a03e453e8a2109ee0e742f4851f0c3239a438c80f3153503e6053807f010a02b40968084815b02b4524802f153a03e41918a2081f3146c714838f0ca102b60178a49035602b45588a2b12f617044e140ad953a288404bc51f193205d2042c0a7116101fe0538003042a01fc56980c50d3201bc0ab816d02d203e427b8085058e27c408380ff08ba01dc29a8ce518410216001809713e202145158a8512f6294c51980ac810b292427b81491ce61b0436187150c9a147c7eb894d010a285a0a4c98114622a2c1c880ad86463a1a04bc4f700de025c08080ff08ba0ab429a86c10d9a1c5434880ad06d63f9c0a489fc815b29640568a0a829305d43ef8a3081f32214460889111760b5c1928314814f13c4053802f116a13f41b88f990c9a1a243618acd0296052407c8e89029b186455c4149959a00bc278814d0291052e05388b5025a00bc27e864d0d861a24278814b149a0536718802f02ea39ec242414b805e13f432686c3159a1a241b88a4d029311e42f5412382ea267c3e5894e814f13c410a807f018a01bc45a80a702460524163814d020e13f422e8e1e814f22d4569816902da08540378699018a01fc2788003014e03e40bd8163029613f4326868902ea288a0b1cacd02c61b0c1cb83910f4505ee278824302c62a3c4f48a19025e12220b1c36b09e22b3468886c3055a19347ec80fe814f01bc2788003012e040407f845d055a14d405386c31fe219341cb839109fa27520aec6151491056e38a851f144105561918694829b3a240a5c00313e5052623b8149025e259430541499d1201bc001802f00fe2b4c0628699058e055c083845d029203544e941498006251c4f786bb0c32281a07cc14914a205340dd8003029628fc4ab89970be2282407c89a8829b0854525414b805e08544ec414994be000c4eb812f0be211dc28c81ab029228fc4ab819f09f1052629786c3147e255c32684f88287000c3be413b92ca1eca09ac6050f6504b630c8a99024600bc744812c82630b8c13e412d953e04bc23b8965154d049e43588b71b7e1c1c336888f07320aba091c07f15a60314163816d02d2025c07f410d949e26b4525410b85623eca072c3230dd1029e03780a701ca03ae360852e81cb1c5400f40ad8a3e292a053c00313be283c4ae82d7025e0dbc0f283250b4e137200fc8dd1495006628f878c8013059c06a4003803213c427b800305d2002401789bd0076007c61486ab0b35007e30c801f10b604fc1fa8e17097a01dc0f1810b11fd007e25e88d480330ba400f80190006002400b8519005e26f429986cd0d221f2c480401f8032000c1748009002e146424d802f137a00ec30c86150a66029c355860f003d029e494885b021a24aa00cc00305d2002401788d6800700ec0018ef105d200ec0018009137a005c30780e48007006401d8003097a22fa001c0ad0006029c1748009137a0e7c00b8519172a14cc0ab81670d9a0f4c34887cb141102b630a8003814e00641748009137a005c01d818f024e03ac18485190a661b0c3668ca70d221f2c001889d113e09d42f7837701070d7c2ca80688007146429986cd0d221f2c3618ca70c9a0e7c5ca81651c8202e405b823912b61d040918083015a29842f785cd0ba6000a056c39f172a059472080b70be202b47fe4127801203ac4de839f175e2e52075c2e90012005c4de80e5873e10c2053c009137a0e7c07280a71b0a0f4a053c0e500322c8416e801905d200ec004801706f6051405383a506f60b7436086c31b5a262c0d3887281cb0ba400489bd002e0e7c5ca816712a1006601d8e0f007603ac27b84f10c220394223801881d7049c30c82e90012005c07589bc81cb0ba40048017007612f407240eb873e14645ca853302ce1b0c366864d0d221f2c44d8fef023a03aa093c86b05d2002400b85190a661b0c32689bd073e2e540b3861912a22d2408e853912b1048e7f781311fed042e3e58d530a9903362758244815b17840014093897215da044cb150f79017e00a8d8a801300ec25e8008803f1b043618715194e007c6f788f3121a147c489401f91ee24b428f89248013007c48c803b015a183c06680091c1e2a7c4ca83950861006e5cb8a24801300ec00f80ad027e0e0c00d8dff096a183c04480931ec63afc02a80090351006e01d80ad1de2006c30a84b5153e183c085401b807602b400f80cd153e006c169805f0d82328c74a8a5f1f06289202fcacd14a9006e09f83eb0d563dac7f2860f1e76006c261805e8217147429986c119463a5450440c986d214742998d4701921ad436040c986d214742998c531449030e27a84f112fd02b606180c9015a1844061886b007602b409680c30c32) (q (ReplayFast.packedGroup 6 0xd9c039c32f008101c627e8a5480730f6c74f4035968a14d2018cf6903ee20c200cc4bd00e200641f480390cc600d40188edb153e146430a82fb156601cc35d897c80e71ea44b58a1714820afc228403980e601c400c86631db600c403f802f1aae05a46be827d027a0ed42958f210dc60fac01c8a9b14922894191850d12f901ce0388019006a00c453e403980e201fc4dc8031807201c400c80351db60fa4331861500e62a7c040851909e2000c04280311a9a0ae40548d10810b14644d989310c3e26fa040c071003201cc30a8edb0072198c01787990ee61ecc3b0810b0f1901ce00c80710c2a00e40178edb07d2198c03989bb14962a844b9810b144501ce03880191aae05a46be827d00ae0ed42958f210dc6185401c802f1db6198c28c8073010211741658108810313c429786050d9a25dc5138a4f0d220392039c9bd007301c400c83e909ce2a7c28c84f1006a198c17d852f0d86329c01c8605154d00e600c8071006a198c0018310806b11f401a807280332a640538071010200e40428019015a00bc05580d508c22b0c54040d5805e146c278852f0c0a1b0438a851f144e172c0b783ad1c5a135475a83470635006600c8071014e00e459c8e2b153e38b4705811d010a0204278861901aa11844d189b3083a25a206ac4770a3613c429786c10d861c54357851f091e28541e484c314d5006603880a700722ce47158a9f1c5a020428d84f100321c7434280c585f614ba042c0390102029c0428071042a2a7c28d84f10156031406a82fb0a5e181436087150a3e289a06ac5cb02de035426a813d1f5e0712062c51b00061aa429786c3194e0c42055c0ab0f4e130c3bb40ab818a050a042c071014e00e400180aa807312d404280710102029c54f803501ce0b3401a802f021a047401c40e7806a00bc28d84f100060e5c6a680e71586344415f82b91269039e23b8035005e00e408e813a807300d47d6851114ca0f0404883451af6076469b80390351031628d8134810b01c404080a7010902b625a8a9e810b08d401a802f0a3613c41db839706ce0af468840359f5a00d40b48be51af500d61d88b6f03ba04cc01a84df023502060538071015a02040428e891c56085452387a112ba26ac59c8e0714c1021605680a700e22a7c28c8085005e039c37b80c481cf02040fd40858a32000c37b80ab010a03163028aaa810302b40538071000608940628a9f1c5638a410a8e3101622ce41c7802f01e63fb41df86890d1a329c31d86f701ce36fc4c58081152903ce1db81230f81031605680a700e203cc28c84f1005e031407c41238ef23aa47d9879481f3146427886f7138218141c980f90f8103160178cdb167201dc7168ffb01f20312079c51900061bdc0428605015603cc3e0898b152a38b415f80810af902ae1d881b30be6382c71b8cdb1f560e2c055824108360d8a056c0a7015a01c2062c7670ef203143ca40ad896a144454f8477015a048c01781fb14a22aac6a0811d12c9048e60a8a50815b2a7c23b806f1f5a14442788003076e089405680f30b960354270802f13820e4c07c8ea90ece1f041e182391b7e176c302896505de1c3c2fe845d0cd616442a1845681f3000c1128fed1a2103ce27880f901e636fc389880f145103ce001822513161f040798a3a81f3000c1128785128e2754079c2bf18ed03562e5816f183d02b60018225076e01bc2788bc9057a2bd44e040a780e205c406a8971152e01c406a80a700fe00bc23e836f015a2a74079815b0e0d03ce0798def156503ce7e38b71151102b605680d50c32292206ac97500e205c454f80ad00e2029c03f802f08fa035411c80f314120dfc1d48619078e0ab450a8a6d144d03ce2788aa90bd23ff206ac071014e01fc4cd80ad00e201fc4d4837f075200d44e080d502ae2cbc68b813d04f902b603880ad12e2029c03f802f08fa05c40798a2b13862a1419180f90a1a2aba079c0a700fe00bc23e80f30246288415883670646055455b850d1515048e03f80a7005e336c03b80c5144103ce1b389c7133a0aec0aa40ad80e205c4056897300fe24c4053894b00fe00bc1b385ed12f102b603880a700fe00bc0b880ad01e603e451182b11f662a8207cc07f014e00bc0b88cdb00ee031451140f380fe05c44dd40ad814e01fc017847d08ee02b4158823901e603e450a8a270c46143207cc2b106ce05547d98aaa81e701fc01780a719b601dc51280c584720ac41b383230dd21a24334825d166502b603f89bc814f172c5b583ad09aa39d41a382e30c4101fe0f78ad3018a1354270816d02d21b8c19f869d002101c603f80a702ba029c03f80711db61edc45e897d09ee2b141c88a2c814f12d403f8071014e03cc54f8519159a1b0c32684fd0c2a02b2079c07f0c2a225c053c0a7153e146456686c30c9a03e427e80f2820f000c4a140f9953e2b34366869101f205d4183807e81f32a7c56686cd0d22029c03f800310c61a6c1c88edb10fd029e03887af159a1b0c653864d00fe000c05384fd0f01029e39d8dbf0c221d1203fca9900e222d4053807f09fa19343618acd153e3a24526407f80fe000c3be851b01e7000c15b40ad80061dec712893880ff01fc7448a5080ff000c03f864d0d862b3454f40a7916a13c403880a7015a04bc197835a815b000c0a18b0b127d029e001807f010a) (ReplayFast.packedGroup 6 0x42422e800900a2025425e806f072604cc262406f89ee01bc36181330c9a0e4427e899c80df14d428c89ba803f00240a78919098612d4296846d009601bc0838131012a13dc0758715003e2942098c095001201441b884f7075a38b425e852f14921b0c097864d038201dc0848057026239d2083c00900a202540838ffb00de19441918a24820f38c4037810682671b0c36680e90c9a1a4427e8175145d041e04a84f71c5a05bc29986c30c9a14e408e81a900ae04c4352409985d60262076c395065e0202074c3710d863a6c36640c9839a10f204cc3a10be20a0a04ac009012a22d41648e790a820d440744095801222d473c8dcd19e2025452a89db14ba02140834095916a002404c8db509de33c46e684071cf2025406489f5072a26f45538a990266176c22e86651e81032645a800919e2373473c80ed019212d4491413389ea17bc1ca851d035a0d9c7e7901b0a6a0a0436186cd0c4a329c3488f0105da38fa083c4b514b503e66d0827a81d30b2436d40e586fe0a42021c09f0085008e1bf8022819706d406540d1848e0022005c18f001502fe1748180802f0ba400b40ad885e03a204fc18f0941020e1c985b281030dac57c4051862600ba00cc4611c3e3ca2004c4bd001225d2008c3710021002654c84c300110046278812f00d1002625a8009013e02b4008861506fe13c400c8003153e2b343608ca30e2a020404287bd020e3a547e58051136229ec50983a30a4637947dc80bf093e079436a8c1680a3004404287bd159a1b1c31d80030a5a118c1bf8fb900a211d4802405180a2338a040cff3153e23b44f28a0306ee02040418a04813f006404f836f015a22d4278812f1f3201a4494409f801212d40018a9f0a32221c712878080d3147404f8532801312d400886150266147403484f3001218b46f74009802202b406880f9026614740d680e506de01a42798abf15722acc4e585f1001211dc5128579055a079409a8b01098629da09ac2390d821b0c269866904b210d40fa4133815a041e00c80030192248a072c003003201a405688ed01a2004407c89bd01ca27ea07cc37f1c01039628e81ad000610bc3af84f314060c444ff85ef06ee1aec3878477086619ac70940d1800601a4056801901ca03e406888bd01a214740d684f311921aec08384771185041e6f787070bde361c09a40f990b624a4301891e81cb23b444380d18a3a13cc0b5406980d202b40688003002203946f98a870a3a00446f98a8109461812072cdf313d5034600880691be600644874069815a004406880e50c2a0dbc28e88bf01f217bc45a8f990a661b0c65385ff0c022ad455685d900d103e628e88bf119214cc361864d09fa2aca072c0110c2a034428e88bf0006280c2f783770a661b0c65382970c0227fc50280690bae27ea068c019000623b442d89291246247c09789ac815b1864008408188be1aea03fc0d114a901ce2cb8a5c8023293425a84c3010203940398011020e147403f898512c6117c30284bd12f501fe04080e500e6004408384bd00061474279807f08be14d405686c280ff259c04289608023000c0398081002224f44b6896f010a12f44b54073898601cc04080f900fe0204072807302660d9c28e84f30a6a1b3434880d48267336c7058077023a37b400189410266130c49d407380fe37b400180e5072a147404080110c8a24f44b584f100e5039604080e4826b2d7c6f74081896a020203ac51b00e904ce279845f079204cc361852f099e133421f41338d461abc2684081897a04d404080110c223f1c09941358032020448b801900061844064c929123e021447640bb865e08a2040c08100fe37b459040338be20e540d68acd08ee1b0426985b31c3237541378b95084610940198573017502060408011153e0324279813386d21242064c999019203fe5668a8681931b3434887cb152603244da405180ee0142068c08514b9030e2c285bf0c821baa008ca4d002225d2053c00312ee037405340ad994e029e4bb893f1b7e25c2042c29b159900460408011162a1a3c34284bd015a2b3454c401180221ec203ac3970081004603f8e0d1c2a004452b8019086e000c5248a4f1582275a008c07f16960d241b283e302663eb4706809b1c2a144400c80850a3a0e5403a80c3002202c41e681d1087a328c22e8687077e0ab4233810900aa377c068407596960d241b283e302663eb4706809b1c2a0e5428e807509ea004405883cd03a2328c34387cb137901d61ca851d00ea265400880b103a2328c34387cb13950046633813b0022117402a8d13055a03fa03ac075079a004409d805508ba03fc15689952035021600c807f1c2a38342938b4b06920d941f18133023a3eb404d8135010a246c001891511d6176c0538f40826b00641e6813b08ba149c001891b026a1c44342891f09ba13344b288ea8277319c33f8100826b000c2ff891f0bb623b2096ca6114b23e644ef41279f32293a091c4f30951046e15f8742806b118401a40838be2020a086cfcf20360a24264410b88be278207cc45f12bd01fe03f8a4c81e7184455340e789ee13cc42a407f810201fc054c4f7116901fe28e853300fe000c054894281cb006446940d5865e38fa055c611139502a61ca80030d9a1a447a782bb1285029e1c988de810b136c47140818032246203fc3950a3a)))) (q (q (ReplayFast.packedGroup 6 0x260a028c1bf0072016427b825507260d74326868902ea18dc0f3801d0156184455c89290ad228da00ec059037e0cc402d8d5702ae007427b81ae803b007402c861100a22a7c257808880a30074296805900b635f405080c7013e18446ab8157037e0cc428c80a701aa16ec5b48a250d8a1b340288f5b08fe191c34885c3033a0cdc0518743009e046c25c886881470f7405185a10191035624d810a814f0cc42c586c50c8e066c052c1291179028600e805900b614ac1da81bf013e35e476e8611013e14b40448f9d0c5e164426286c30d9a329c34884c70bf20e4c43d40899192271445e405b837e016402d84f70c6e079c75988a701fa1d4a02dc0590c2206fc00e805b153e12bc02d88a701122714053885880b7047c42d4059907200e43088aa7097a173a020c085097a1eda01cc01d116900a66308750803b00e4025801d005227140208b61153101060df80290662007402084af00b6016460e87b480b300740df8029066213d408f80a50ae21b343488411066d010600e8029138a245400e8029037e0cc428e83950f6900a60338038803b00e402581bf014200743088b61095e049a00ec1bf01420cc401c804b003e0ba402086631aae0f8c2da8d3b003a00a401580591542355c6be8ea31b4a089a02cc04b07c604746ab811102ae14ac1da8f21192e07bc331801f093606240cd80510c8e1d6c362901708ba1312020c1bf01420cc41b38059132a246c28e83950081028601c801f1076016602c8039829203540df836701e604f419889c51532036404f84f50c2a14b42b885bb0d861b345128ca70d22014430083370b220af423f8039014104f606a813d1071052645380d5027a06fc0798839014b13d428c8367013e0cc42b88ebb014a1ed436186cd023a0cf43398ca70d220bd4300833703c61644156827681e703543318aa681bb33c400440d581ba0354079891881fb0afc46b40f3801206fc41c811f01b312bc54f40d581ba06fc06c8c97153e027c28c80f301aa12f43f340d585f613d429a86cd0d220d9c06a40dd829203640df86110112029c58880fc814f029c06e8dbf1531029e00487b711ca1cc2044c7b31236147405380890d1e1a1434b8a9a82932a7c3088aa70273021454c40a1819202840a4813915d1052620784b909ca11cc6c941438c2a1e6209ec3b50a560ba42fa80091856070a09dcc97001104d63cf80850f350336326825680db25d42bb83d708ba26f41c98fa705aa0d8c066862f00da364a08ac11502a504ce2788a98826305e406c8008825f11bc3cd41279236047c550410d948a295c0a083ec821723240f38ab8820f00240018810820b22ac3a188790246216a081cdf3009503f600487e281db3b8480340eb8a32146c42340e99a9236bc0e540d1992213f44c040cf8c9a3082064c4b9191d02561b383310ad9021e1b3832f05820ee2040c4f108be0f2429886c30d5e123c24682f318320f9c622404587e236a402281d880df0494094889880cf007c41c40599c1a012a02bcca30e2a1d740e8828b1c0501561d68b3080a314ac7c4404b8372007e004809509ee004c164837d078e0e3c025809d003e014422e810501623902028c00900260b241be86151c020f1c02889bd064e080c04a801f071e13dc21e80cf0afd014604a801f0012004c164837d078e0d44025809d04f20e3c27b844b021202c437f404b8986007c009800905920df41e3838f0a5a3804193809509ee11b402580c91379007e004801305920df47ca89188027293400f851d012a13dc004805700a210bc04e8013020e117412f83b304760b141ca851d0a6e07440ab80b100aa378a009c057003e01442178395012a0dac28e84f701a2034c02c82ad16120efc34386891946193429b81d11fae004c03380fd010d016604a801f00ae002430884bd00b22a9c24d801715323e644fa4059954e0e5454f8e7301d216bc4fa405180a201640048051076608ec162851d012a13dc2968fcf0a6a02c436086c31bc6328c32685371fae055c03b84c308da015608180550cf63c32028c0950c22014415683950a3a2a9c21d8a7e80a3184404a800900a212f4261806f01d6020400b85af1ce503ae7cc8a6908be29f202bc0090a5a03b4162823b01d6130c076801f0a5a1874004823b058a147404a84f70a5a0e24236804b1f9e14d405886c314ea19347eb853900ee04742d582730206015402b8f5316523742076c01f01da042c22e8009013a02541b584f7021a02c408282ad1a8d043627b8e18821710bc083c0950a3a13dc0688fcf08ca14d436086c31946193429b8fd70a72019c0098e4501fb03f431a4051812a014423240ed8946025427b836b137a043455440eb8b521872040c10b13cd01be3158a8080b302540258059072a0024162808101da0ca4512836113e9014615a89bc803f2464004806f00a203ac093801f001201440838d7d1aae3b6c0588157097a02541b88009058a0ab44de839316120efc0978687132628b2083c52d00de1874075ccc5001101be526801f1232130c0048051012a0b1415684f7009612f4075861107d23b6c03783931fe22c2428c812f152d03ae00482c5096a041a045c3810289007e00f80090626246200fc01f123200240288d7d1aae0fa476d8611017a03040b48d7b011603ac093c4bd1492049c04a40eb80ae) (q (ReplayFast.packedGroup 6 0x4c51c405f8082005c00483870362004c0488a05027e017c65c409180260d9c54982c115a901060048017002601040778a508083008c004801719a200ce0098a47141e11841aa402f99a20022014c0670e5a06c400b8009004630ac668802f0082024404b839700661d243aa8c971dde13d43a585e9005239a2019c4bd004602445cb8017036200246158cd1005e025c02085190f72025464b8eef0f261e2c3c7836d006502563dc8095194e17c428c87830efe0db430085ff0066043a04bc77b0e9a3bbc5cb87868123010400b800919a200bc0118c2b0362004c3c287c10eae325c77784f50f2a059c37b81fc8083005c0048cd1005e30c43be402f808200bc01c84bd0f7201b61b3804b865e01d2020c02f004612f409a402f862e12f4004801718561d440048017198a3f440118039012e0d9c28c82fb0a6a3f9c36082ad1f061e32011c009003e229a00bc9bd00fa010428d8017005e008c05c4045815214ca011c01700da0ea404c80d30082027c0c7802f05d21444011837f009635040e486b90d06024414984b9008a26bc253406d80fa010400b802f014622d400b802f00fa146c04c804101861a5c54c80d3013e17c40d98533098a132c27a8a4d154e2e642f9838b198a1a244ba806d0b820eb451240c38d9a1a445cc8a4c8133010403e851b002e00bc04c80b9916a13dc711835c81330264020809f1be61ec204cc04100fa005c0178099116a028e1d084f704aa293204cc0130082027c29687b11c1a1872020c839097a02e40698009114e005c02080c7005d01463eb84fd108101060618041107201f40698017005e00244538a4d00a21a3c3428ad7159a028c45884b91141010606180d51072005c0178009003e229c0208017005e01f404c801f0192002204cc01f2006146c39f80990189035640f801f0f3103365208b471131032666287bc813306ac1b383a10d821b0c366864d0d223ffc1df80990779030e0618839002e02fc54f802f038e031e09c860a8187030c09d8838818702e441c80d302622a7c03e8017005e037406186cd0d22014452640c3967603fa05fce8901c902e603387b080970ea4288837f19c6350435c82b28033004c02585fb02622a7c28c84f51516112400c88c0816f12bc42340b580261eec3a38083819a13f201ac0830026012c09887d910661cd407580348107004c27b84f3115d005e48c89bd002e020c00f80bf016d020e00b801f017e27d400b80b500fa0dcc45a84f50206020c52640b5802e02d40338aa70c6e08d205bc83913ea13dc1b8812500d102d645a80b7002e007c05f80b500ce02e454f84ad13ea2a9c00b804b01360fd408e839f06ce0cc453580530c9102e600f80bf023e27d205bc07d002e007c05f80b500ce27d428e83310ff20c8205ac103149902ae00f80131079029e42a885108c21832051c3a10a320ae42a340a180262aaa04ac51d1a4d022e00984f709e2230200bc017123101461b3855e802f014401d89bd002e022c25e803b02462bcc65186c1159a195c56b8095172e02840018381145a331455980d7034e295423d88bc8143000c1c08a1b20122a1a04ac03b00262ad425d8a78811701444de80170076000c00987bf172e1e4416e80950142022c3db40a180261efc5cb879105ba000c56686c10d9a2c3c6d68691198a0e943de86f50f39025600b80130f7e2e5c3c882dd007626f41cf800307021eac27981450f6e2b3423b86c10d861b347fe82a71c822e545878dad0d5e1a442f085e50b7202e405b8165074a0f2c3ce848f0dea04745a487bc8113004c590405180a226f202cc3a30be214740d684f108ee2edc7208dd50a7e179405980c280a3178c27a8aa700a21ec42f184f709ea04cc02c89f51072025411a40598012016466288c880fb004c554405b802622e202cc1410011014602889bd02622bcc65186c10246027c546882f159a12f4543405780262a4a028c7750f56007409887af00a20e7c02c851d00722e5c2f781ad0f021e441b98085074a1edc0e3810500ae2c6202cc4f50f3a0db4041803880a31dd43de83170f5613cc01c878106ce020a01cc0130f7d007604f8730802700e400e8003007603b430885f50072007400183b31dc600ec01286150026229c28c8a2500a2016464b8a4d0bba1d0c1cd875280b30bec138853480a31b3434886c119463a54480826d0ea500961c0802500fa0b746c5817305b5007600e89f480730074028801f017e00bc4758051003e02fc00e89bd00720e4c0d6851d0c22016450185ef09ea0db428180db13fe289425783af13f61a5c1a08e19172a1a14140815708820d0a02cc01f1019014600e802f00a2002c4758615003a014400589bd0072147402c861113ba2b643c04051803a00bc48c801d137a00e41c9851d00a2184402c805b0aae035c56c82b915e602d4091833b0cb6328c3378687051e07e41438089192e2322044c26d1439016e30889bd007208743de40598c2200e400e89bd0efa155c06b81231112325c4f640518a3a000c00487e909b21c9201cc01d0c2a00e400f80bf13ad00e600e86150072002c4ed40398c2a184400e802f020e014401c88fc80a313d40868824807326f47e58142803b007402c809f007213dc0f3835d0ca61c4c0df833104aa3acc19e82ad0cea078c02889c51caa16441288515100a) (ReplayFast.packedGroup 6 0x2400b8013006a13dc1b880ab06ba049432680690d8614cc33385691239002e003888e8013007400480070052006401784f706e2002c28d85330d8619341ae8c211ffe01dc08e8043007e0d7c10585910096389401887ea809719341ae8730808713dc28d85330d8619341ae80170e66389466887f48017002400e8029003200bc050803f0016036201fc017114e0b0c1be8bd71ce500be0148019001200d428d802f06e600fc27a85330d86329c0218045013e17fc36286471bf20ccc0268b5505e612e40318bac808b001c3ea4043800e1d0a017c01d005d00fe6688016805f001c45b40298112007630c801900fa146c003801d005213dc29986c30c9a0d7404784f70a3614cc361864d1ffe30841ae86cd0d221a141b881ab0be21c8c39483970c723d3c1758249068500a603e801900520074003851b00820e5c02286cd0d222e6434d87c2803b006403e8cc5013e00bc00e8b47105d00be003809f008601643e44029800e400c02c873c803312f4004400b802614640f387351c4a1fda004c007001622fc00b80190a3614cc36186cd0c9a1a44004837106ba30847ff84fd00ee00a402881a106be0a8474985910b321fbc10c85a48053001c00588bf003200241b8802f0096001c00588bf0032146c29986c30c9a01c4004c007117a002c00388bf0032002428d85330d8a191c361864d158601443a2812916a9002600388bf00da002400380170052334444c40298012001c00b8ac319a2227200cc00b000e004c224804f0032008c02d80831ce604b455b82c117c50066005804f0026006401486530e2600fc0098b3f1099016e02780170026002401182c306fa020c7398bd7156d013e0038013118223344e2808500461f62005c07d0a36001c0058023114e01bc02d804e80df229c011800709ee14cc361864d06ba3ffc27e81a11c4a1fba027c007009e1864178404f801601f428d8533009e186428d85330d8a191c01180070f9201bc5aa404f8d8619340038619025d002e03e851b0016013c1cb8cc5001201d40f380830ce2151a03ac0070012146c02dc05909e201e4801405986ce001c03a83310c9d013e30c804f01062922027c6190083001c44b40198026079c00c4035800e016a014c8a70046001c045801306ba034439a40198106210a005c007026222a40058a9f0a3214cc361864d003201b40058007115204c454f85190a661b0c3268019006a00bc014403582622a7c04f800700a202143e8872f168e20aa014c131153e0064003812f019a020c042889c8033001c00985c9010a0062005c0071152002c03680071152002c28d85330d861934014809f000e008c453808c8053002c30c8028805f00bc00b4029800e22a428d85330d86193409780cd0106225a005c013000e027c01a8023016a22a428c85330d86193429684710986002c0148b07150500a604f8007006a008c28c8013118222bc23b80808017001c00988a5010629c2003c0070052002c4fa403f8142271454e402980520edc009852d0c3a001c04f8e0d005201f40038b990d1e1a142628093000e01f428d802917321a3c3428320805301fc1b98007138a13d402c8a4d00fa146c299835f0d86329c2ff85d90baa00a454f80bf022e146c29986c10e2a328c2f8818f015a06b472d85231c06379405981590ae6160c0a340298052001c01f807c805329340148a9f095e021a014ca4d00fa016403f8007002e027c1b9835f0b220b941bf81030a22002c0c78087097200a40748063008100a600b8007013e293403f807d0a3613d429986c3194e0dcc1af859105ca01643608ca30426021c01485ff0d8a191c1bf81030a22002c0c788cf009e03a4031833316aa0bcc5d64087800e0dfc00b83a7013e1444005818f1a821ae40a8407f8c16293202cca4d02061ec2020c333009a07945d6403f964e2892014c37f17b9001e41c8029000e00fc09d8041002e0024615802300fe30a402c809108c2021c4884091872e39a42f4808711ed017e1cb8c610c7e39a202cc05f0082005c0048c2b00fe08ec1c3805911de021e160863c80b306c402c407f80fe017c0208397002e00246158c61010e12f44854087802e002461580231cd217a461888e880ff017c2f98017001230ac0d88cb911d5017e0208017001230ac630859318c5016609f8d8b002a1e2202bc01311f631d46848b3a8083005c0048c2b005e240201fc013000e005c0048c2b1239001e09d80290082008c01f8b97000e13cc50d40418052010400384f509e62a44003803f074613cc0698e0f05f6204c04389e68083005c00480ef00522424003403f800e13cc02b4007804601045cb8a25000e010400480d30362005c02c803f1dde1aa201fc03f002e0eac0118519001208ec2648fcf0a6a16dc05886c10552328c15685230682055c6cc89f680b3010400380170756008c004823b04fe12f402f846100b22a1a02fc01709923f3c3ef85b70162182201fc017001208ec1d58387036217dc58982fb09923f3c2db80b1101608042cf4007804601045cb8a250082008c28c8017001203bc63685350d82328c29181571b32275c00b800900820e8c0778c6d087a02c411d83ab0046146429a86c11f1607fc0d685f11cd2328c291849d09a6108400384bd00fd001e28980cb007e001c089404180820e54011805f1772))) (q (q (ReplayFast.packedGroup 6 0x9c0844029866a00ea005c00b153e006e258800280332e743768ba2802b2e2402a8b8480270054009805b0dda2f1200acc811786017c6444013977e01346414011981e016c606400b80620054156801b0012004400580691dca25d46518369007d002e00c8003097e12dc00a802d001200442d880310036057c24d80430016063c60086dd015e004a005c031031e010c001800b01c204dc600804900a5006600184bf002a00b400480110b6200c400d815f0936063c02180f70df600640148c0080330044004801b0062005403480191dca25d432b864d1c7629fa008c011003f12dc0014011805a1b6400d8031002a0ab40088ee500ce0102008c01f001200c400d8025149e225c524801107462942016c2ad0062006c0018015004a0024016806b096e00da035cee506da0106651803f8d0e31a201bc037004a275a01bc015055a0094018801b001200b401b8575006100de0128a48805b293c6a682310ac5006e03680410086215c2fd80370062010c00a82ad00d600b400d803f072e27d41ef8a7e807f010c00f891c805b000c02186131256000c1f1811d013600542fd806b1a9a00c402182ad072e25d44fa83310aea0eec48a8689005a19a43398591017500de021802512020024020803705ba01bc01f804310ad00fe0048043002a000c15686d91aa2002c1c186fb0036245408e807708ee13ec7d4870d0e1e1ac4335848f05fe078c12d88d1097e00fa037c043123500de004849b0062063c0218015030e00dc42e88f70db20cac0b0801b0b62302201bc0430062002400a8003055a01bc36c8d510036245427d8613006e2b22037c36d10a21b3c309885e80db010c0048928808300240358031002a00944ad8043000612dc25f8041122901ae021802511f9014e5d28c4900a63142020c3350081010e01c8025008501a6012801512b201cc53f406786d6087a028cda1120e0422027c05100ce311c0278c4e80cf1bb402a8c4280c7018c06f4051989a31140288c54807700cc40a803a800b00141f240418082105a02fc40b14d5016e2048a6a80b310145354057880629aa02ac40114d5014e1ff8a6a80a30ff4535404f87f629aa026c40d14d5012e00a8514808b29544fa8a5d1f32226a021c2cb002a0b42020c05314d5008e20f802314d500fe1e48a6a80770cb44e840399b6e000a016c469092e1152012c61b000500764fa8125003900560018015007e29fa00ac03b0a4a005400382c508d2365425884b704d612fc5358039005a009201fc2c9149a00c419a8015097e12dc5358c37153100ee01882c50592184c52689190ffe0cd425f84b114d62a7c029815f1e4639b201ac4151959005625f84b7002a00840038d9d005b35b410740158a7a005416284b71b3a00b404e85050202135c6ee8d71007500b61f08da109fd00560038525002a03ec07a846908d61bf40ed81df19fa0d4401783ad01f21c0c2558b30802b149401a8d4b0a4a06cc00a826904c2099c2b3802d1b2200d408080bd018209f43b681d518e22bc201dc1011cae089a01cc00507e2008c07886fd00aa076a01ac0f11ade076a019c709102a2022018c007107100be1a28efa80531b7418f40238046114c0f68222804b308c6a58d051b3a0f42011c453004610241fd8bce80472f2c2018c8c803f184c001401d814a27d200dcb59121d00664378dbd1155005e0af816111e9004e61f8ba5032e2fb2008c52102be1ab2005c5071cbd002630b8002800f1304001caa500fa000c1cb80090076008c01484f706d6002c003851f0bd21c6438f8e690c9a1a447eb80e3077d001e004803b000e39dc512400b800600a403e80090076008c005851f0e3e1a4419485988017002401d801f000e39dc3c640038012000c00b8bb31499001e00c80070012000c009800b198a24a2005c0090076004427b800b0046006c02f80090076007c3a9401b8016002401d8023003e000c00b8bb300ae1d32009c00900760044005801b0045004600b8009000600ec5d980130a5a004430e40078016002401d8023003e000c00b8bb3000e007442e88530e6e0044662839701ce029a00ec0090076002c0118b97144a002401d8003000e005c00888c88017002c00cc5fb0012000c00b8bb30111002e00480030016331401a80090076007c00180171766004c3e080191259002e009892b006a002401d801f0006005c5d9801300161f0400cc55714c1002e27b80090076008c00f8003002e2ecc0098011001600cc3d0400b801200ec00f800a802317cc0658024801300244fa400b8aae00e2004c009003a002c28d80308017007400880190012001c00b80670016074c01785ad10b500be00388b2803b002400b8013006a13dc00e835d0c9a1b0c299851703de01ea00ec0670011004600c800901a6001c008802f003a0f14069802f007e034c01783a30a3a007c00380170f8e0f3c3eb85331baa39041b986c118a616dc058830f0f9208dc6dd402f8a3a005c13f84f706e201a4299812b02421b04361802f019d007630c801c807f001c805888e803b002400c8011003a01045cc8687000e328c57f888e80230064004851d003e004c01a84f706e200440348533024a1b0440e884319463a5405b40198012006428d8029006313dc29986c30c9a0d74033402f994601aa014c0071169007600f80448033) (ReplayFast.packedGroup 4 0xdc00f8017000e006c023870100060f942a4801d001e0034020844500da00cc00a8838803b005c02086c9090e113a00bc0270056014a004c0070012006c54f8037000a017c000c001003a127c61c8c4d189e0c340268b9f0042017401e831d002e205a00ecbfb17fe01545fe4009801600dc00f8051005a37740048d9d00961c040238025000e012441c8975049e113c5da830313ea00747d18044808f011c0038419006e007c6ce801b0366061c1a5835905fa2c1457e8b0d0ab22c5a023c1b506a60d640d9801b000e01640c28047063101661a983590635001600d801f006e001200ac0690029015e0388057190a0134643405780b2015c644406980d22b840c8819700ae3012034c01500e22b840c98b9300aa2e3a00ac01500d22fcc02b8bf480db009c22283e51c7a15242b5405f803e017c6b78d9d1a9501a600a806d009a2fc202fcb65009d0046034801100be0134605407197862f0402a8bc480c300ec005806080df00ec01683e4800b0fc41f785450009005600a8b8680db016402a8b8680d70eb40bb8b7e80d32e445c686ed1725000e313800280cf1604001405b9b56000a029c6ef0005012629d80028087149400140418a0e000a01fc505000500ee29e8002806f12fc001403389da099408a4029805200ca016c00b0042)) (q (ReplayFast.packedGroup 3 0x2cc40ed81dd0762163a002c01f000e006c01b80470002002c004804300061c040028d9d004a0f946ee83e1060600340078f210d2600bc16780630f61003e02e802900ad003601f8549008611142278b1f0232121c1d88f9f03b5002e02187011b3a00ac68683e51bba15240058d9f089d002e01f8d7100ce0d147f4805b00c90026000803700860eb402f81dc80070004021802d00060eb403581dc800700040058037003e36740378545007208141064001806e001c00f80090006005c000809b00c1000600f80370012005c1f285490082000c3808047000a006c0038a9f00920074006805d001e1b2c000400f800a) (ReplayFast.packedGroup 1 0x76000401b800500462d940088003006100160008037003600d402740038026065400c8ba0800300ec003801b000200240218003000a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok23464 : (runProg 6 (evenMask 217) (s23464,get4 s23464 0) p23464).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H3_R1.H2 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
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
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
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
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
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
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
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
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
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
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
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
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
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
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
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
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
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
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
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
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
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
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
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
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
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
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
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
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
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
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4633 := (m.poolC true [38, 55] [16] 0 0 (by decide))
  have Z4634 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4635 := (m.poolC true [38, 55] [32] 0 0 (by decide))
  have Z4636 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6320 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 53] [60] 0 1 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 15, 53] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 27, 53] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  intro h16 h39 h56 h80 h84 h103 h108 h120 h124 h128
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := negOk (f:=f) (i:=39) (fun eq => h39 ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u29 := Z1466
  have u93 := Z1467
  have u44 := (R u108 Z2242 108)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u123 := (R u128 (R u124 (R u108 Z3084 108) 124) 128)
  have u122 := (R u128 (R u124 (R u108 Z3090 108) 124) 128)
  have u116 := (R u128 (R u124 (R u108 Z3095 108) 124) 128)
  have u92 := (R u128 (R u124 (R u108 Z3097 108) 124) 128)
  have u64 := (R u128 Z3264 128)
  have u17 := (R (R (R (R Z4633 u39 39) u56 56) u103 103) u120 120)
  have u81 := (R (R (R (R Z4634 u39 39) u56 56) u103 103) u120 120)
  have u33 := (R (R (R (R Z4635 u39 39) u56 56) u103 103) u120 120)
  have u97 := (R (R (R (R Z4636 u39 39) u56 56) u103 103) u120 120)
  have u20 := (R (R (R (R (R Z5393 u39 39) u56 56) u84 84) u103 103) u120 120)
  have good : Claims4 f s23464 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z4975 u56 56) u120 120),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z980,Z5642,Z980,Z980⟩,⟨Z1824,(R (R Z7302 u16 16) u80 80),Z1824,Z1824⟩,(R Z3182 u64 64)⟩,⟨⟨Z263,Z5117,Z263,Z263⟩,⟨Z1151,(R (R Z5794 u39 39) u103 103),Z1151,Z1151⟩,⟨(R u109 Z2116 109),(R Z7689 u92 92),(R u109 Z2116 109),(R u109 Z2116 109)⟩,Z3595⟩,⟨⟨(R Z401 u80 80),(R (R Z5264 u56 56) u120 120),(R Z401 u80 80),(R Z401 u80 80)⟩,⟨(R (R Z1356 u92 92) u122 122),(R Z6212 u116 116),(R (R Z1356 u92 92) u122 122),(R (R Z1356 u92 92) u122 122)⟩,(R u45 Z2338 45),Z3861⟩,⟨⟨Z557,Z5493,Z557,Z557⟩,⟨(R u93 Z1531 93),(R (R Z6733 u16 16) u80 80),(R u93 Z1531 93),(R u93 Z1531 93)⟩,(R (R Z2649 u56 56) u60 60),(R (R Z4834 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z5005,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u20 Z1000 20),(R (R Z5680 u39 39) u103 103),(R u20 Z1000 20),(R u20 Z1000 20)⟩,⟨Z1871,(R (R Z7411 u16 16) u80 80),Z1871,Z1871⟩,Z3318⟩,⟨⟨Z291,(R (R Z5149 u39 39) u103 103),Z291,Z291⟩,⟨Z1190,(R (R Z5826 u39 39) u103 103),Z1190,Z1190⟩,(R Z2211 u44 44),Z3668⟩,⟨⟨Z465,Z5296,Z465,Z465⟩,⟨(R Z1412 u123 123),(R (R (R Z6326 u16 16) u80 80) u116 116),(R Z1412 u123 123),(R Z1412 u123 123)⟩,(R u45 Z2395 45),Z4733⟩,⟨⟨Z593,(R (R Z5528 u56 56) u120 120),Z593,Z593⟩,⟨(R u29 Z1568 29),(R (R Z6785 u16 16) u80 80),(R u29 Z1568 29),(R u29 Z1568 29)⟩,Z2770,Z4858⟩⟩,⟨⟨⟨(R u65 Z125 65),Z5040,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u93 Z1082 93),Z5718,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1948,(R (R (R (R Z7442 u16 16) u80 80) u92 92) u123 123),Z1948,Z1948⟩,Z3403⟩,⟨⟨Z331,Z5177,Z331,Z331⟩,⟨(R u20 Z1218 20),Z5956,(R u20 Z1218 20),(R u20 Z1218 20)⟩,(R u124 (R u108 Z2287 108) 124),Z3758⟩,⟨⟨Z498,Z5436,Z498,Z498⟩,⟨(R u29 Z1477 29),(R Z6450 u92 92),(R u29 Z1477 29),(R u29 Z1477 29)⟩,(R u49 Z2499 49),Z4761⟩,⟨⟨Z696,(R (R Z5565 u39 39) u103 103),Z696,Z696⟩,⟨(R (R Z1631 u16 16) u64 64),(R Z6830 u92 92),(R (R Z1631 u16 16) u64 64),(R (R Z1631 u16 16) u64 64)⟩,Z2828,Z4903⟩⟩,⟨⟨⟨(R Z191 u84 84),Z5088,(R Z191 u84 84),(R Z191 u84 84)⟩,⟨Z1122,Z5752,Z1122,Z1122⟩,⟨Z2045,(R (R (R (R Z7477 u16 16) u80 80) u116 116) u123 123),Z2045,Z2045⟩,Z3489⟩,⟨⟨Z366,Z5228,Z366,Z366⟩,⟨(R u93 Z1287 93),(R Z6024 u123 123),(R u93 Z1287 93),(R u93 Z1287 93)⟩,(R u109 Z2319 109),Z3799⟩,⟨⟨Z522,Z5466,Z522,Z522⟩,⟨(R u93 Z1498 93),(R (R Z6528 u92 92) u123 123),(R u93 Z1498 93),(R u93 Z1498 93)⟩,(R u49 Z2531 49),(R (R Z4805 u39 39) u103 103)⟩,⟨⟨Z776,(R (R Z5609 u39 39) u103 103),Z776,Z776⟩,⟨(R Z1760 u97 97),(R (R Z7074 u16 16) u80 80),(R Z1760 u97 97),(R Z1760 u97 97)⟩,Z3011,Z4926⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4980,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R Z986 u81 81) u84 84),(R (R Z5655 u39 39) u103 103),(R (R Z986 u81 81) u84 84),(R (R Z986 u81 81) u84 84)⟩,⟨Z1831,(R Z7348 u92 92),Z1831,Z1831⟩,Z3228⟩,⟨⟨Z275,Z5125,Z275,Z275⟩,⟨Z1158,Z5800,Z1158,Z1158⟩,⟨Z2136,(R (R Z7706 u92 92) u116 116),Z2136,Z2136⟩,Z3615⟩,⟨⟨(R Z405 u80 80),(R (R Z5277 u39 39) u103 103),(R Z405 u80 80),(R Z405 u80 80)⟩,⟨Z1360,Z6276,Z1360,Z1360⟩,(R u109 Z2360 109),Z3874⟩,⟨⟨Z562,(R (R Z5505 u56 56) u120 120),Z562,Z562⟩,⟨(R u93 Z1535 93),(R Z6758 u116 116),(R u93 Z1535 93),(R u93 Z1535 93)⟩,(R u113 Z2713 113),Z4839⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z5021 u39 39) u103 103),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u20 Z1004 20),(R (R Z5686 u39 39) u103 103),(R u20 Z1004 20),(R u20 Z1004 20)⟩,⟨(R u109 Z1905 109),(R (R Z7419 u16 16) u80 80),(R u109 Z1905 109),(R u109 Z1905 109)⟩,Z3326⟩,⟨⟨Z295,Z5158,Z295,Z295⟩,⟨Z1198,(R (R (R (R Z5834 u39 39) u56 56) u103 103) u120 120),Z1198,Z1198⟩,(R Z2241 u123 123),Z3689⟩,⟨⟨Z475,(R (R Z5308 u56 56) u120 120),Z475,Z475⟩,⟨(R u20 Z1418 20),(R (R Z6336 u16 16) u80 80),(R u20 Z1418 20),(R u20 Z1418 20)⟩,(R u109 Z2421 109),Z4740⟩,⟨⟨(R (R Z612 u80 80) u92 92),(R (R Z5534 u39 39) u103 103),(R (R Z612 u80 80) u92 92),(R (R Z612 u80 80) u92 92)⟩,⟨(R u93 Z1582 93),(R (R (R Z6791 u16 16) u80 80) u123 123),(R u93 Z1582 93),(R u93 Z1582 93)⟩,Z2780,Z4869⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z5052 u56 56) u120 120),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1098,(R (R Z5725 u39 39) u103 103),Z1098,Z1098⟩,⟨Z1962,(R (R Z7448 u16 16) u80 80),Z1962,Z1962⟩,Z3437⟩,⟨⟨Z343,(R (R Z5188 u56 56) u120 120),Z343,Z343⟩,⟨Z1241,(R (R Z5972 u16 16) u80 80),Z1241,Z1241⟩,(R u45 Z2299 45),Z3762⟩,⟨⟨Z503,Z5445,Z503,Z503⟩,⟨(R u93 Z1486 93),Z6464,(R u93 Z1486 93),(R u93 Z1486 93)⟩,(R u113 Z2508 113),Z4771⟩,⟨⟨(R Z721 u80 80),Z5576,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨Z1723,Z6840,Z1723,Z1723⟩,(R (R Z2836 u103 103) u120 120),Z4910⟩⟩,⟨⟨⟨(R u1 Z207 1),Z5092,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨Z1133,(R (R Z5761 u39 39) u103 103),Z1133,Z1133⟩,⟨Z2071,(R Z7490 u92 92),Z2071,Z2071⟩,Z3528⟩,⟨⟨(R Z378 u16 16),Z5235,(R Z378 u16 16),(R Z378 u16 16)⟩,⟨Z1307,Z6064,Z1307,Z1307⟩,(R u109 Z2325 109),Z3823⟩,⟨⟨Z539,(R (R Z5473 u39 39) u103 103),Z539,Z539⟩,⟨(R u29 Z1502 29),Z6552,(R u29 Z1502 29),(R u29 Z1502 29)⟩,Z2575,Z4813⟩,⟨⟨Z926,Z5619,Z926,Z926⟩,⟨Z1765,(R (R Z7194 u16 16) u80 80),Z1765,Z1765⟩,Z3018,Z4953⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),(R (R Z4987 u56 56) u120 120),(R (R (R u65 Z34 65) u81 81) u97 97),(R (R (R u65 Z34 65) u81 81) u97 97)⟩,⟨(R u20 Z992 20),Z5666,(R u20 Z992 20),(R u20 Z992 20)⟩,⟨(R u108 Z1849 108),(R (R Z7398 u16 16) u80 80),(R u108 Z1849 108),(R u108 Z1849 108)⟩,(R u128 (R u124 Z3291 124) 128)⟩,⟨⟨Z282,Z5131,Z282,Z282⟩,⟨Z1170,(R (R Z5812 u56 56) u120 120),Z1170,Z1170⟩,⟨(R Z2159 u44 44),(R Z7770 u116 116),(R Z2159 u44 44),(R Z2159 u44 44)⟩,Z3619⟩,⟨⟨(R u65 Z434 65),Z5283,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1380,(R (R Z6300 u16 16) u80 80),Z1380,Z1380⟩,(R u109 Z2364 109),Z3878⟩,⟨⟨Z567,(R (R Z5517 u56 56) u120 120),Z567,Z567⟩,⟨(R u29 Z1554 29),Z6771,(R u29 Z1554 29),(R u29 Z1554 29)⟩,Z2734,(R (R Z4845 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u1 Z92 1),Z5027,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u20 Z1008 20),Z5692,(R u20 Z1008 20),(R u20 Z1008 20)⟩,⟨Z1925,(R (R Z7429 u16 16) u80 80),Z1925,Z1925⟩,Z3337⟩,⟨⟨Z300,(R (R Z5165 u39 39) u103 103),Z300,Z300⟩,⟨Z1203,Z5842,Z1203,Z1203⟩,(R u124 (R u108 Z2274 108) 124),Z3710⟩,⟨⟨Z483,(R (R Z5423 u39 39) u103 103),Z483,Z483⟩,⟨Z1425,(R Z6408 u92 92),Z1425,Z1425⟩,(R (R Z2457 u16 16) u44 44),(R (R Z4747 u56 56) u120 120)⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z5549,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u93 Z1593 93),Z6806,(R u93 Z1593 93),(R u93 Z1593 93)⟩,(R Z2784 u120 120),(R (R (R (R Z4879 u39 39) u56 56) u103 103) u120 120)⟩⟩,⟨⟨⟨(R u20 Z160 20),Z5061,(R u20 Z160 20),(R u20 Z160 20)⟩,⟨Z1108,(R (R Z5731 u39 39) u103 103),Z1108,Z1108⟩,⟨Z1971,(R (R Z7456 u16 16) u80 80),Z1971,Z1971⟩,Z3456⟩,⟨⟨(R Z352 u103 103),Z5213,(R Z352 u103 103),(R Z352 u103 103)⟩,⟨(R (R Z1252 u84 84) u120 120),(R Z5986 u92 92),(R (R Z1252 u84 84) u120 120),(R (R Z1252 u84 84) u120 120)⟩,(R u45 Z2306 45),Z3767⟩,⟨⟨Z508,(R (R Z5450 u56 56) u120 120),Z508,Z508⟩,⟨(R u93 Z1490 93),Z6480,(R u93 Z1490 93),(R u93 Z1490 93)⟩,(R u113 (R (R Z2521 u81 81) u97 97) 113),(R (R Z4776 u39 39) u103 103)⟩,⟨⟨(R Z748 u16 16),Z5587,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R Z1735 u33 33),(R Z6857 u116 116),(R Z1735 u33 33),(R Z1735 u33 33)⟩,(R (R Z2942 u122 122) u123 123),Z4914⟩⟩,⟨⟨⟨(R u65 Z232 65),Z5100,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1140,Z5773,Z1140,Z1140⟩,⟨(R (R Z2080 u103 103) u120 120),(R (R Z7516 u92 92) u116 116),(R (R Z2080 u103 103) u120 120),(R (R Z2080 u103 103) u120 120)⟩,Z3559⟩,⟨⟨Z385,Z5247,Z385,Z385⟩,⟨Z1323,Z6132,Z1323,Z1323⟩,(R u45 Z2330 45),Z3842⟩,⟨⟨Z545,(R (R Z5481 u39 39) u103 103),Z545,Z545⟩,⟨(R u29 Z1506 29),Z6584,(R u29 Z1506 29),(R u29 Z1506 29)⟩,(R u49 Z2579 49),Z4817⟩,⟨⟨(R (R Z931 u81 81) u84 84),(R (R Z5625 u39 39) u103 103),(R (R Z931 u81 81) u84 84),(R (R Z931 u81 81) u84 84)⟩,⟨(R (R Z1813 u97 97) u103 103),Z7257,(R (R Z1813 u97 97) u103 103),(R (R Z1813 u97 97) u103 103)⟩,(R u45 (R u29 Z3121 29) 45),Z4960⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z4995,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u20 Z996 20),Z5674,(R u20 Z996 20),(R u20 Z996 20)⟩,⟨Z1857,(R (R Z7403 u16 16) u80 80),Z1857,Z1857⟩,(R u128 (R u124 Z3303 124) 128)⟩,⟨⟨Z287,Z5141,Z287,Z287⟩,⟨Z1180,(R (R (R (R Z5819 u39 39) u56 56) u103 103) u120 120),Z1180,Z1180⟩,(R Z2187 u122 122),Z3642⟩,⟨⟨(R u65 Z447 65),(R (R (R (R Z5288 u39 39) u56 56) u103 103) u120 120),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R (R Z1408 u92 92) u123 123),(R (R (R Z6308 u16 16) u80 80) u92 92),(R (R Z1408 u92 92) u123 123),(R (R Z1408 u92 92) u123 123)⟩,(R u45 Z2383 45),Z3882⟩,⟨⟨(R (R Z587 u16 16) u44 44),Z5523,(R (R Z587 u16 16) u44 44),(R (R Z587 u16 16) u44 44)⟩,⟨(R u29 Z1564 29),(R (R Z6781 u16 16) u80 80),(R u29 Z1564 29),(R u29 Z1564 29)⟩,(R Z2755 u56 56),(R (R Z4851 u39 39) u103 103)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R (R (R Z5032 u39 39) u56 56) u103 103) u120 120),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u29 Z1044 29),(R (R Z5704 u56 56) u120 120),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1937,(R (R (R Z7435 u16 16) u80 80) u92 92),Z1937,Z1937⟩,Z3390⟩,⟨⟨Z317,(R (R Z5171 u39 39) u103 103),Z317,Z317⟩,⟨Z1209,(R (R Z5858 u56 56) u120 120),Z1209,Z1209⟩,(R u124 (R u108 Z2282 108) 124),Z3733⟩,⟨⟨Z492,Z5432,Z492,Z492⟩,⟨(R u29 Z1469 29),(R Z6428 u116 116),(R u29 Z1469 29),(R u29 Z1469 29)⟩,(R (R (R Z2461 u16 16) u44 44) u64 64),Z4753⟩,⟨⟨Z671,(R (R Z5559 u39 39) u103 103),Z671,Z671⟩,⟨(R Z1627 u16 16),(R Z6818 u92 92),(R Z1627 u16 16),(R Z1627 u16 16)⟩,Z2802,Z4887⟩⟩,⟨⟨⟨Z185,Z5066,Z185,Z185⟩,⟨Z1117,Z5737,Z1117,Z1117⟩,⟨Z1975,(R (R Z7464 u16 16) u80 80),Z1975,Z1975⟩,Z3463⟩,⟨⟨Z359,Z5220,Z359,Z359⟩,⟨(R u29 Z1266 29),(R Z6008 u116 116),(R u29 Z1266 29),(R u29 Z1266 29)⟩,(R u109 Z2315 109),Z3774⟩,⟨⟨Z513,(R (R Z5460 u56 56) u120 120),Z513,Z513⟩,⟨(R u93 Z1494 93),(R (R Z6510 u92 92) u116 116),(R u93 Z1494 93),(R u93 Z1494 93)⟩,(R u49 Z2525 49),Z4799⟩,⟨⟨(R Z771 u80 80),Z5602,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨Z1750,(R (R Z6938 u16 16) u80 80),Z1750,Z1750⟩,Z2964,Z4920⟩⟩,⟨⟨⟨Z250,(R (R Z5111 u56 56) u120 120),Z250,Z250⟩,⟨Z1145,(R (R Z5785 u56 56) u120 120),Z1145,Z1145⟩,⟨(R u45 Z2090 45),(R (R Z7582 u92 92) u116 116),(R u45 Z2090 45),(R u45 Z2090 45)⟩,Z3572⟩,⟨⟨Z392,Z5257,Z392,Z392⟩,⟨Z1341,Z6156,Z1341,Z1341⟩,(R u45 Z2334 45),Z3852⟩,⟨⟨Z551,(R (R Z5487 u39 39) u103 103),Z551,Z551⟩,⟨(R u29 Z1510 29),(R (R Z6664 u116 116) u122 122),(R u29 Z1510 29),(R u29 Z1510 29)⟩,(R u113 Z2613 113),Z4825⟩,⟨⟨Z936,(R (R Z5631 u39 39) u103 103),Z936,Z936⟩,⟨Z1818,(R (R (R Z7296 u16 16) u80 80) u92 92),Z1818,Z1818⟩,(R u109 (R u93 Z3151 93) 109),Z4966⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),Z4977,(R (R (R u1 Z18 1) u17 17) u33 33),(R (R (R u1 Z18 1) u17 17) u33 33)⟩,⟨(R (R Z983 u81 81) u84 84),(R (R Z5648 u56 56) u120 120),(R (R Z983 u81 81) u84 84),(R (R Z983 u81 81) u84 84)⟩,⟨Z1825,(R Z7332 u92 92),Z1825,Z1825⟩,Z3183⟩,⟨⟨Z264,(R (R Z5119 u39 39) u103 103),Z264,Z264⟩,⟨Z1152,(R (R Z5795 u39 39) u103 103),Z1152,Z1152⟩,⟨(R u109 Z2121 109),(R (R Z7691 u92 92) u116 116),(R u109 Z2121 109),(R u109 Z2121 109)⟩,Z3596⟩,⟨⟨Z402,Z5266,Z402,Z402⟩,⟨(R (R Z1357 u92 92) u122 122),Z6216,(R (R Z1357 u92 92) u122 122),(R (R Z1357 u92 92) u122 122)⟩,(R u45 Z2339 45),Z3866⟩,⟨⟨Z558,(R (R Z5495 u56 56) u120 120),Z558,Z558⟩,⟨(R u93 Z1532 93),(R (R Z6749 u16 16) u80 80),(R u93 Z1532 93),(R u93 Z1532 93)⟩,(R u49 Z2682 49),Z4836⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z5008 u56 56) u120 120),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u20 Z1001 20),(R (R Z5681 u39 39) u103 103),(R u20 Z1001 20),(R u20 Z1001 20)⟩,⟨(R u45 Z1879 45),(R (R (R Z7412 u16 16) u80 80) u92 92),(R u45 Z1879 45),(R u45 Z1879 45)⟩,Z3321⟩,⟨⟨Z292,Z5150,Z292,Z292⟩,⟨Z1193,(R (R Z5827 u39 39) u103 103),Z1193,Z1193⟩,(R Z2212 u44 44),Z3672⟩,⟨⟨Z466,(R (R Z5299 u56 56) u120 120),Z466,Z466⟩,⟨Z1414,(R (R (R Z6328 u16 16) u80 80) u116 116),Z1414,Z1414⟩,(R u45 Z2398 45),Z4736⟩,⟨⟨(R u108 Z595 108),Z5530,(R u108 Z595 108),(R u108 Z595 108)⟩,⟨(R u29 Z1569 29),(R (R (R Z6787 u16 16) u80 80) u116 116),(R u29 Z1569 29),(R u29 Z1569 29)⟩,Z2777,(R (R Z4860 u39 39) u103 103)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z5041,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u93 Z1083 93),(R (R Z5721 u56 56) u120 120),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1956,(R (R Z7444 u16 16) u80 80),Z1956,Z1956⟩,Z3417⟩,⟨⟨Z332,(R (R Z5179 u56 56) u120 120),Z332,Z332⟩,⟨Z1229,Z5960,Z1229,Z1229⟩,(R u124 (R u108 Z2288 108) 124),Z3759⟩,⟨⟨Z499,(R (R Z5439 u56 56) u120 120),Z499,Z499⟩,⟨(R u29 Z1483 29),(R Z6452 u92 92),(R u29 Z1483 29),(R u29 Z1483 29)⟩,(R u49 (R (R Z2505 u17 17) u33 33) 49),(R (R Z4764 u56 56) u120 120)⟩,⟨⟨(R Z718 u80 80),Z5566,(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R (R Z1632 u16 16) u64 64),(R Z6831 u92 92),(R (R Z1632 u16 16) u64 64),(R (R Z1632 u16 16) u64 64)⟩,Z2831,Z4906⟩⟩,⟨⟨⟨(R Z192 u84 84),Z5089,(R Z192 u84 84),(R Z192 u84 84)⟩,⟨Z1128,(R (R Z5753 u39 39) u103 103),Z1128,Z1128⟩,⟨Z2048,(R (R (R Z7481 u16 16) u80 80) u123 123),Z2048,Z2048⟩,Z3506⟩,⟨⟨Z369,(R (R Z5231 u56 56) u120 120),Z369,Z369⟩,⟨(R u93 Z1292 93),Z6036,(R u93 Z1292 93),(R u93 Z1292 93)⟩,(R u109 Z2320 109),Z3811⟩,⟨⟨Z524,Z5467,Z524,Z524⟩,⟨(R u93 Z1499 93),Z6536,(R u93 Z1499 93),(R u93 Z1499 93)⟩,(R u113 Z2554 113),(R (R Z4809 u56 56) u120 120)⟩,⟨⟨Z883,Z5610,Z883,Z883⟩,⟨(R Z1761 u97 97),(R (R (R Z7080 u16 16) u80 80) u123 123),(R Z1761 u97 97),(R Z1761 u97 97)⟩,Z3012,(R (R Z4929 u39 39) u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4981,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z988 u81 81),Z5656,(R Z988 u81 81),(R Z988 u81 81)⟩,⟨Z1834,Z7354,Z1834,Z1834⟩,(R Z3234 u64 64)⟩,⟨⟨Z276,Z5126,Z276,Z276⟩,⟨Z1164,Z5801,Z1164,Z1164⟩,⟨Z2156,Z7733,Z2156,Z2156⟩,Z3616⟩,⟨⟨(R u1 Z408 1),Z5278,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1369,(R Z6284 u122 122),Z1369,Z1369⟩,(R u109 Z2361 109),Z3875⟩,⟨⟨Z563,Z5508,Z563,Z563⟩,⟨(R u93 Z1536 93),(R (R Z6764 u16 16) u80 80),(R u93 Z1536 93),(R u93 Z1536 93)⟩,(R u113 Z2714 113),Z4840⟩⟩,⟨⟨⟨(R u65 Z70 65),Z5022,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u20 Z1005 20),Z5687,(R u20 Z1005 20),(R u20 Z1005 20)⟩,⟨(R u109 Z1906 109),(R (R (R Z7421 u16 16) u80 80) u123 123),(R u109 Z1906 109),(R u109 Z1906 109)⟩,Z3327⟩,⟨⟨Z296,(R (R Z5161 u56 56) u120 120),Z296,Z296⟩,⟨Z1200,(R (R Z5837 u39 39) u103 103),Z1200,Z1200⟩,(R u108 Z2269 108),Z3690⟩,⟨⟨Z476,(R (R Z5309 u56 56) u120 120),Z476,Z476⟩,⟨Z1419,(R Z6358 u92 92),Z1419,Z1419⟩,(R u109 Z2424 109),Z4742⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z5541,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u93 Z1590 93),Z6793,(R u93 Z1590 93),(R u93 Z1590 93)⟩,(R Z2781 u120 120),(R (R Z4872 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z5053 u56 56) u120 120),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1099,(R (R Z5726 u39 39) u103 103),Z1099,Z1099⟩,⟨Z1966,(R (R (R Z7451 u16 16) u80 80) u123 123),Z1966,Z1966⟩,Z3451⟩,⟨⟨(R Z349 u103 103),(R (R Z5189 u56 56) u120 120),(R Z349 u103 103),(R Z349 u103 103)⟩,⟨(R (R Z1249 u84 84) u120 120),Z5974,(R (R Z1249 u84 84) u120 120),(R (R Z1249 u84 84) u120 120)⟩,(R u45 Z2301 45),Z3763⟩,⟨⟨Z504,(R (R Z5446 u39 39) u103 103),Z504,Z504⟩,⟨(R u93 Z1487 93),(R Z6470 u116 116),(R u93 Z1487 93),(R u93 Z1487 93)⟩,(R u113 Z2511 113),Z4772⟩,⟨⟨Z722,(R (R Z5582 u56 56) u120 120),Z722,Z722⟩,⟨Z1729,(R Z6842 u116 116),Z1729,Z1729⟩,(R (R Z2837 u103 103) u120 120),Z4911⟩⟩,⟨⟨⟨(R u65 Z221 65),(R (R Z5094 u39 39) u103 103),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1134,(R (R (R (R Z5764 u39 39) u56 56) u103 103) u120 120),Z1134,Z1134⟩,⟨Z2074,(R Z7495 u116 116),Z2074,Z2074⟩,Z3531⟩,⟨⟨(R Z379 u16 16),(R (R Z5239 u39 39) u103 103),(R Z379 u16 16),(R Z379 u16 16)⟩,⟨Z1310,(R Z6080 u116 116),Z1310,Z1310⟩,(R u109 Z2326 109),Z3824⟩,⟨⟨Z542,Z5474,Z542,Z542⟩,⟨(R u29 Z1503 29),(R Z6560 u122 122),(R u29 Z1503 29),(R u29 Z1503 29)⟩,(R u49 Z2576 49),Z4814⟩,⟨⟨Z927,(R (R Z5621 u56 56) u120 120),Z927,Z927⟩,⟨(R (R Z1788 u33 33) u39 39),(R (R (R Z7196 u16 16) u80 80) u116 116),(R (R Z1788 u33 33) u39 39),(R (R Z1788 u33 33) u39 39)⟩,(R Z3020 u60 60),Z4957⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z4990,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u20 Z993 20),Z5670,(R u20 Z993 20),(R u20 Z993 20)⟩,⟨Z1851,(R (R Z7399 u16 16) u80 80),Z1851,Z1851⟩,(R u128 (R u124 Z3296 124) 128)⟩,⟨⟨Z284,Z5136,Z284,Z284⟩,⟨Z1171,(R (R Z5813 u56 56) u120 120),Z1171,Z1171⟩,(R u108 Z2166 108),Z3620⟩,⟨⟨(R u65 Z440 65),Z5284,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1381,(R (R Z6302 u16 16) u80 80),Z1381,Z1381⟩,(R u109 Z2365 109),Z3879⟩,⟨⟨Z568,Z5519,Z568,Z568⟩,⟨(R u29 Z1555 29),(R Z6773 u116 116),(R u29 Z1555 29),(R u29 Z1555 29)⟩,Z2742,Z4847⟩⟩,⟨⟨⟨(R u1 Z99 1),Z5028,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u20 Z1009 20),(R (R Z5694 u56 56) u120 120),(R u20 Z1009 20),(R u20 Z1009 20)⟩,⟨Z1928,(R (R Z7430 u16 16) u80 80),Z1928,Z1928⟩,Z3339⟩,⟨⟨Z302,(R (R Z5166 u39 39) u103 103),Z302,Z302⟩,⟨Z1204,(R (R Z5848 u56 56) u120 120),Z1204,Z1204⟩,(R u124 (R u108 Z2276 108) 124),Z3716⟩,⟨⟨Z486,(R (R Z5427 u56 56) u120 120),Z486,Z486⟩,⟨(R u20 Z1427 20),Z6412,(R u20 Z1427 20),(R u20 Z1427 20)⟩,(R (R (R Z2458 u16 16) u44 44) u64 64),Z4749⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R (R Z5551 u39 39) u103 103),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1594 93),(R Z6807 u92 92),(R u93 Z1594 93),(R u93 Z1594 93)⟩,Z2785,(R (R Z4881 u39 39) u103 103)⟩⟩,⟨⟨⟨(R u20 Z161 20),Z5062,(R u20 Z161 20),(R u20 Z161 20)⟩,⟨Z1111,Z5732,Z1111,Z1111⟩,⟨Z1972,(R (R (R Z7459 u16 16) u80 80) u123 123),Z1972,Z1972⟩,Z3458⟩,⟨⟨Z353,(R (R Z5214 u39 39) u103 103),Z353,Z353⟩,⟨(R (R Z1253 u84 84) u120 120),(R Z5988 u92 92),(R (R Z1253 u84 84) u120 120),(R (R Z1253 u84 84) u120 120)⟩,(R u45 Z2312 45),Z3769⟩,⟨⟨Z509,Z5452,Z509,Z509⟩,⟨(R u93 Z1491 93),(R Z6496 u92 92),(R u93 Z1491 93),(R u93 Z1491 93)⟩,Z2522,(R (R Z4780 u56 56) u120 120)⟩,⟨⟨Z750,(R (R Z5590 u39 39) u103 103),Z750,Z750⟩,⟨(R Z1736 u33 33),(R (R Z6932 u16 16) u80 80),(R Z1736 u33 33),(R Z1736 u33 33)⟩,Z2952,Z4915⟩⟩,⟨⟨⟨(R u65 Z233 65),Z5101,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1142,(R (R Z5775 u56 56) u120 120),Z1142,Z1142⟩,⟨(R (R Z2081 u103 103) u120 120),(R Z7567 u92 92),(R (R Z2081 u103 103) u120 120),(R (R Z2081 u103 103) u120 120)⟩,Z3564⟩,⟨⟨Z386,Z5249,Z386,Z386⟩,⟨Z1327,Z6136,Z1327,Z1327⟩,(R u45 Z2331 45),Z3843⟩,⟨⟨Z546,(R (R Z5482 u39 39) u103 103),Z546,Z546⟩,⟨(R u29 Z1507 29),(R Z6608 u116 116),(R u29 Z1507 29),(R u29 Z1507 29)⟩,(R u49 Z2586 49),(R (R Z4818 u39 39) u103 103)⟩,⟨⟨(R (R Z932 u81 81) u84 84),(R (R Z5626 u39 39) u103 103),(R (R Z932 u81 81) u84 84),(R (R Z932 u81 81) u84 84)⟩,⟨(R (R Z1814 u97 97) u103 103),(R Z7259 u116 116),(R (R Z1814 u97 97) u103 103),(R (R Z1814 u97 97) u103 103)⟩,(R u109 (R u93 Z3141 93) 109),(R (R Z4962 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),(R (R Z4998 u56 56) u120 120),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u20 Z997 20),(R (R Z5676 u56 56) u120 120),(R u20 Z997 20),(R u20 Z997 20)⟩,⟨(R u108 Z1859 108),(R (R (R Z7405 u16 16) u80 80) u116 116),(R u108 Z1859 108),(R u108 Z1859 108)⟩,(R u128 (R u124 Z3309 124) 128)⟩,⟨⟨Z288,(R (R Z5144 u56 56) u120 120),Z288,Z288⟩,⟨Z1181,(R (R Z5821 u39 39) u103 103),Z1181,Z1181⟩,Z2189,Z3644⟩,⟨⟨Z455,(R (R Z5290 u39 39) u103 103),Z455,Z455⟩,⟨(R (R Z1409 u92 92) u123 123),(R (R Z6312 u16 16) u80 80),(R (R Z1409 u92 92) u123 123),(R (R Z1409 u92 92) u123 123)⟩,(R u45 Z2385 45),Z3883⟩,⟨⟨(R (R Z588 u16 16) u44 44),(R (R Z5524 u39 39) u103 103),(R (R Z588 u16 16) u44 44),(R (R Z588 u16 16) u44 44)⟩,⟨(R u29 Z1565 29),(R (R (R Z6782 u16 16) u80 80) u92 92),(R u29 Z1565 29),(R u29 Z1565 29)⟩,(R Z2757 u56 56),Z4852⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z5034 u39 39) u103 103),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u93 Z1070 93),Z5707,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1940,(R (R (R Z7436 u16 16) u80 80) u92 92),Z1940,Z1940⟩,Z3395⟩,⟨⟨(R Z323 u39 39),Z5172,(R Z323 u39 39),(R Z323 u39 39)⟩,⟨(R u20 Z1212 20),(R (R Z5859 u56 56) u120 120),(R u20 Z1212 20),(R u20 Z1212 20)⟩,(R u108 Z2283 108),Z3735⟩,⟨⟨Z495,Z5433,Z495,Z495⟩,⟨(R u29 Z1470 29),Z6436,(R u29 Z1470 29),(R u29 Z1470 29)⟩,(R u128 (R u108 Z2467 108) 128),Z4755⟩,⟨⟨(R Z693 u16 16),(R (R Z5560 u39 39) u103 103),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R Z1628 u64 64),Z6821,(R Z1628 u64 64),(R Z1628 u64 64)⟩,Z2805,Z4888⟩⟩,⟨⟨⟨(R Z188 u84 84),(R (R Z5069 u56 56) u120 120),(R Z188 u84 84),(R Z188 u84 84)⟩,⟨Z1118,(R (R Z5739 u56 56) u120 120),Z1118,Z1118⟩,⟨Z1976,(R (R (R Z7465 u16 16) u80 80) u122 122),Z1976,Z1976⟩,Z3464⟩,⟨⟨Z360,Z5221,Z360,Z360⟩,⟨(R Z1278 u17 17),Z6012,(R Z1278 u17 17),(R Z1278 u17 17)⟩,(R u109 Z2316 109),Z3793⟩,⟨⟨Z515,Z5462,Z515,Z515⟩,⟨(R u93 Z1495 93),(R (R Z6512 u92 92) u116 116),(R u93 Z1495 93),(R u93 Z1495 93)⟩,(R u49 Z2527 49),Z4800⟩,⟨⟨(R Z772 u80 80),(R (R Z5604 u56 56) u120 120),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨Z1755,(R (R Z6941 u16 16) u80 80),Z1755,Z1755⟩,Z2965,Z4922⟩⟩,⟨⟨⟨Z259,Z5113,Z259,Z259⟩,⟨Z1146,Z5788,Z1146,Z1146⟩,⟨(R Z2107 u33 33),(R Z7635 u92 92),(R Z2107 u33 33),(R Z2107 u33 33)⟩,Z3575⟩,⟨⟨Z395,Z5259,Z395,Z395⟩,⟨Z1350,(R Z6160 u122 122),Z1350,Z1350⟩,(R u45 Z2335 45),Z3854⟩,⟨⟨Z554,Z5488,Z554,Z554⟩,⟨(R u93 Z1527 93),(R (R Z6668 u116 116) u123 123),(R u93 Z1527 93),(R u93 Z1527 93)⟩,(R u113 Z2614 113),Z4827⟩,⟨⟨(R u20 Z941 20),(R (R Z5634 u56 56) u120 120),(R u20 Z941 20),(R u20 Z941 20)⟩,⟨Z1819,(R (R Z7298 u16 16) u80 80),Z1819,Z1819⟩,Z3158,Z4967⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4978,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R (R Z984 u81 81) u84 84),(R (R Z5649 u56 56) u120 120),(R (R Z984 u81 81) u84 84),(R (R Z984 u81 81) u84 84)⟩,⟨Z1828,(R Z7344 u92 92),Z1828,Z1828⟩,(R Z3209 u122 122)⟩,⟨⟨Z267,Z5120,Z267,Z267⟩,⟨Z1154,Z5796,Z1154,Z1154⟩,⟨(R u109 Z2122 109),(R Z7697 u92 92),(R u109 Z2122 109),(R u109 Z2122 109)⟩,Z3613⟩,⟨⟨(R Z403 u80 80),Z5267,(R Z403 u80 80),(R Z403 u80 80)⟩,⟨(R Z1358 u122 122),(R (R Z6234 u16 16) u80 80),(R Z1358 u122 122),(R Z1358 u122 122)⟩,(R u109 Z2357 109),Z3868⟩,⟨⟨Z560,Z5497,Z560,Z560⟩,⟨(R u93 Z1533 93),Z6755,(R u93 Z1533 93),(R u93 Z1533 93)⟩,(R u49 Z2693 49),Z4837⟩⟩,⟨⟨⟨(R u65 Z67 65),Z5010,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u20 Z1002 20),(R (R (R (R Z5683 u39 39) u56 56) u103 103) u120 120),(R u20 Z1002 20),(R u20 Z1002 20)⟩,⟨(R u45 Z1880 45),(R (R Z7415 u16 16) u80 80),(R u45 Z1880 45),(R u45 Z1880 45)⟩,Z3323⟩,⟨⟨Z293,Z5156,Z293,Z293⟩,⟨Z1195,(R (R (R (R Z5828 u39 39) u56 56) u103 103) u120 120),Z1195,Z1195⟩,(R u108 Z2219 108),Z3674⟩,⟨⟨Z471,Z5301,Z471,Z471⟩,⟨(R u20 Z1415 20),(R (R Z6330 u16 16) u80 80),(R u20 Z1415 20),(R u20 Z1415 20)⟩,(R u109 Z2412 109),Z4738⟩,⟨⟨(R u108 Z600 108),Z5531,(R u108 Z600 108),(R u108 Z600 108)⟩,⟨(R u93 Z1580 93),(R (R Z6788 u16 16) u80 80),(R u93 Z1580 93),(R u93 Z1580 93)⟩,Z2778,(R (R Z4864 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z5043 u56 56) u120 120),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R Z1091 u81 81),Z5723,(R Z1091 u81 81),(R Z1091 u81 81)⟩,⟨Z1957,(R (R Z7445 u16 16) u80 80),Z1957,Z1957⟩,Z3433⟩,⟨⟨Z334,Z5181,Z334,Z334⟩,⟨Z1230,Z5968,Z1230,Z1230⟩,(R u45 Z2297 45),Z3760⟩,⟨⟨Z501,Z5441,Z501,Z501⟩,⟨(R u93 Z1484 93),Z6456,(R u93 Z1484 93),(R u93 Z1484 93)⟩,(R u113 Z2506 113),Z4766⟩,⟨⟨(R Z719 u80 80),Z5570,(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u128 Z1641 128),(R (R Z6833 u92 92) u116 116),(R u128 Z1641 128),(R u128 Z1641 128)⟩,(R (R Z2834 u103 103) u120 120),Z4908⟩⟩,⟨⟨⟨(R Z193 u84 84),Z5090,(R Z193 u84 84),(R Z193 u84 84)⟩,⟨Z1131,Z5754,Z1131,Z1131⟩,⟨(R (R Z2053 u39 39) u56 56),(R (R (R Z7484 u16 16) u80 80) u123 123),(R (R Z2053 u39 39) u56 56),(R (R Z2053 u39 39) u56 56)⟩,Z3512⟩,⟨⟨Z372,Z5233,Z372,Z372⟩,⟨(R u93 Z1293 93),Z6052,(R u93 Z1293 93),(R u93 Z1293 93)⟩,(R u109 Z2322 109),Z3813⟩,⟨⟨Z525,(R (R Z5469 u56 56) u120 120),Z525,Z525⟩,⟨Z1500,Z6540,Z1500,Z1500⟩,(R u113 Z2555 113),Z4811⟩,⟨⟨(R u20 Z894 20),(R (R Z5613 u56 56) u120 120),(R u20 Z894 20),(R u20 Z894 20)⟩,⟨(R Z1762 u97 97),Z7180,(R Z1762 u97 97),(R Z1762 u97 97)⟩,Z3016,Z4930⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4983 u39 39) u103 103),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u20 Z990 20),(R (R Z5659 u56 56) u120 120),(R u20 Z990 20),(R u20 Z990 20)⟩,⟨Z1837,(R Z7356 u116 116),Z1837,Z1837⟩,(R Z3235 u64 64)⟩,⟨⟨Z277,Z5129,Z277,Z277⟩,⟨Z1167,(R (R Z5803 u56 56) u120 120),Z1167,Z1167⟩,⟨(R Z2157 u44 44),(R Z7735 u116 116),(R Z2157 u44 44),(R Z2157 u44 44)⟩,Z3617⟩,⟨⟨(R u1 Z414 1),Z5279,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1370,(R (R Z6294 u16 16) u80 80),Z1370,Z1370⟩,(R u109 Z2362 109),Z3876⟩,⟨⟨Z564,Z5509,Z564,Z564⟩,⟨Z1552,Z6769,Z1552,Z1552⟩,(R u113 Z2719 113),(R (R Z4841 u39 39) u103 103)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z5023,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u20 Z1006 20),(R (R Z5689 u56 56) u120 120),(R u20 Z1006 20),(R u20 Z1006 20)⟩,⟨(R (R Z1920 u97 97) u103 103),(R (R (R Z7423 u16 16) u80 80) u92 92),(R (R Z1920 u97 97) u103 103),(R (R Z1920 u97 97) u103 103)⟩,Z3331⟩,⟨⟨Z297,Z5163,Z297,Z297⟩,⟨Z1201,(R (R Z5839 u56 56) u120 120),Z1201,Z1201⟩,(R u108 Z2270 108),Z3703⟩,⟨⟨Z477,Z5312,Z477,Z477⟩,⟨(R u20 Z1421 20),(R Z6378 u116 116),(R u20 Z1421 20),(R u20 Z1421 20)⟩,Z2435,(R (R Z4743 u39 39) u103 103)⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z5542,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u93 Z1591 93),(R Z6795 u92 92),(R u93 Z1591 93),(R u93 Z1591 93)⟩,(R Z2782 u120 120),(R (R Z4876 u39 39) u103 103)⟩⟩,⟨⟨⟨(R u20 Z158 20),Z5056,(R u20 Z158 20),(R u20 Z158 20)⟩,⟨Z1105,(R (R (R (R Z5728 u39 39) u56 56) u103 103) u120 120),Z1105,Z1105⟩,⟨Z1967,(R (R Z7453 u16 16) u80 80),Z1967,Z1967⟩,Z3452⟩,⟨⟨(R Z350 u103 103),Z5192,(R Z350 u103 103),(R Z350 u103 103)⟩,⟨(R (R Z1250 u84 84) u120 120),Z5980,(R (R Z1250 u84 84) u120 120),(R (R Z1250 u84 84) u120 120)⟩,(R u45 Z2302 45),Z3764⟩,⟨⟨Z505,Z5447,Z505,Z505⟩,⟨(R u93 Z1488 93),(R Z6472 u116 116),(R u93 Z1488 93),(R u93 Z1488 93)⟩,(R u113 Z2512 113),Z4773⟩,⟨⟨Z724,(R (R Z5583 u56 56) u120 120),Z724,Z724⟩,⟨Z1730,Z6848,Z1730,Z1730⟩,(R (R Z2838 u103 103) u120 120),Z4912⟩⟩,⟨⟨⟨(R u65 Z226 65),Z5095,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1137,(R (R Z5766 u39 39) u103 103),Z1137,Z1137⟩,⟨(R (R Z2077 u103 103) u120 120),(R Z7501 u92 92),(R (R Z2077 u103 103) u120 120),(R (R Z2077 u103 103) u120 120)⟩,Z3536⟩,⟨⟨Z380,(R (R Z5243 u56 56) u120 120),Z380,Z380⟩,⟨Z1311,Z6084,Z1311,Z1311⟩,(R u109 Z2328 109),Z3825⟩,⟨⟨Z543,Z5475,Z543,Z543⟩,⟨(R u29 Z1504 29),Z6572,(R u29 Z1504 29),(R u29 Z1504 29)⟩,(R u49 Z2577 49),Z4815⟩,⟨⟨Z929,Z5623,Z929,Z929⟩,⟨(R Z1789 u33 33),(R (R Z7197 u16 16) u80 80),(R Z1789 u33 33),(R Z1789 u33 33)⟩,(R Z3023 u60 60),(R (R Z4958 u39 39) u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z4991,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u20 Z994 20),(R (R Z5672 u39 39) u103 103),(R u20 Z994 20),(R u20 Z994 20)⟩,⟨(R u108 Z1853 108),(R (R (R Z7400 u16 16) u80 80) u92 92),(R u108 Z1853 108),(R u108 Z1853 108)⟩,(R u128 (R u124 Z3297 124) 128)⟩,⟨⟨Z285,Z5137,Z285,Z285⟩,⟨Z1172,Z5816,Z1172,Z1172⟩,(R u108 Z2175 108),Z3633⟩,⟨⟨(R u65 Z441 65),(R (R Z5285 u39 39) u103 103),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1383,(R (R Z6304 u16 16) u80 80),Z1383,Z1383⟩,Z2381,Z3880⟩,⟨⟨Z573,Z5520,Z573,Z573⟩,⟨(R u29 Z1556 29),(R (R Z6779 u16 16) u80 80),(R u29 Z1556 29),(R u29 Z1556 29)⟩,Z2752,Z4848⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R Z5029 u39 39) u103 103),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u20 Z1010 20),Z5697,(R u20 Z1010 20),(R u20 Z1010 20)⟩,⟨Z1934,(R (R (R Z7432 u16 16) u80 80) u123 123),Z1934,Z1934⟩,Z3372⟩,⟨⟨Z308,(R (R (R (R Z5168 u39 39) u56 56) u103 103) u120 120),Z308,Z308⟩,⟨(R u20 Z1206 20),(R (R Z5849 u56 56) u120 120),(R u20 Z1206 20),(R u20 Z1206 20)⟩,(R u124 (R u108 Z2278 108) 124),Z3719⟩,⟨⟨Z488,Z5429,Z488,Z488⟩,⟨(R u20 Z1430 20),Z6416,(R u20 Z1430 20),(R u20 Z1430 20)⟩,(R (R Z2459 u16 16) u64 64),Z4750⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R Z5555 u56 56) u120 120),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1595 93),Z6810,(R u93 Z1595 93),(R u93 Z1595 93)⟩,(R Z2786 u120 120),(R (R Z4882 u39 39) u103 103)⟩⟩,⟨⟨⟨Z172,Z5064,Z172,Z172⟩,⟨Z1114,(R (R Z5734 u56 56) u120 120),Z1114,Z1114⟩,⟨Z1973,(R (R (R Z7462 u16 16) u80 80) u116 116),Z1973,Z1973⟩,Z3460⟩,⟨⟨Z356,Z5215,Z356,Z356⟩,⟨Z1254,Z5992,Z1254,Z1254⟩,(R u109 Z2313 109),Z3771⟩,⟨⟨Z511,Z5453,Z511,Z511⟩,⟨(R u93 Z1492 93),(R Z6500 u92 92),(R u93 Z1492 93),(R u93 Z1492 93)⟩,(R u49 Z2523 49),Z4782⟩,⟨⟨Z767,Z5597,Z767,Z767⟩,⟨(R Z1737 u33 33),(R (R Z6934 u16 16) u80 80),(R Z1737 u33 33),(R Z1737 u33 33)⟩,Z2953,(R (R Z4917 u56 56) u120 120)⟩⟩,⟨⟨⟨Z244,Z5106,Z244,Z244⟩,⟨Z1143,(R (R Z5779 u56 56) u120 120),Z1143,Z1143⟩,⟨(R Z2082 u120 120),Z7570,(R Z2082 u120 120),(R Z2082 u120 120)⟩,Z3566⟩,⟨⟨Z389,(R (R Z5254 u56 56) u120 120),Z389,Z389⟩,⟨Z1328,(R Z6148 u116 116),Z1328,Z1328⟩,(R u45 Z2332 45),Z3848⟩,⟨⟨Z547,(R (R (R (R Z5484 u39 39) u56 56) u103 103) u120 120),Z547,Z547⟩,⟨(R u29 Z1508 29),(R Z6656 u116 116),(R u29 Z1508 29),(R u29 Z1508 29)⟩,(R u49 Z2587 49),(R (R Z4822 u56 56) u120 120)⟩,⟨⟨(R (R Z933 u81 81) u84 84),(R (R (R (R Z5628 u39 39) u56 56) u103 103) u120 120),(R (R Z933 u81 81) u84 84),(R (R Z933 u81 81) u84 84)⟩,⟨(R Z1815 u97 97),(R Z7266 u116 116),(R Z1815 u97 97),(R Z1815 u97 97)⟩,(R u109 (R u93 Z3147 93) 109),Z4964⟩⟩⟩,⟨⟨⟨⟨(R u65 Z63 65),Z5001,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u20 Z998 20),Z5678,(R u20 Z998 20),(R u20 Z998 20)⟩,⟨(R u108 Z1862 108),(R (R Z7406 u16 16) u80 80),(R u108 Z1862 108),(R u108 Z1862 108)⟩,(R u128 (R Z3314 u120 120) 128)⟩,⟨⟨Z289,Z5146,Z289,Z289⟩,⟨Z1184,(R (R Z5822 u39 39) u103 103),Z1184,Z1184⟩,Z2205,Z3649⟩,⟨⟨Z459,(R (R Z5291 u39 39) u103 103),Z459,Z459⟩,⟨(R (R Z1410 u92 92) u123 123),(R (R Z6316 u16 16) u80 80),(R (R Z1410 u92 92) u123 123),(R (R Z1410 u92 92) u123 123)⟩,(R u45 Z2386 45),Z3885⟩,⟨⟨(R (R Z590 u16 16) u44 44),Z5525,(R (R Z590 u16 16) u44 44),(R (R Z590 u16 16) u44 44)⟩,⟨(R u29 Z1566 29),(R (R Z6783 u16 16) u80 80),(R u29 Z1566 29),(R u29 Z1566 29)⟩,Z2768,(R (R Z4855 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z5035 u39 39) u103 103),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u93 Z1076 93),(R (R Z5709 u39 39) u103 103),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1943,(R (R (R (R Z7438 u16 16) u80 80) u92 92) u116 116),Z1943,Z1943⟩,Z3397⟩,⟨⟨Z328,(R (R Z5174 u56 56) u120 120),Z328,Z328⟩,⟨(R u20 Z1213 20),Z5862,(R u20 Z1213 20),(R u20 Z1213 20)⟩,(R u124 (R u108 Z2284 108) 124),Z3739⟩,⟨⟨Z496,Z5434,Z496,Z496⟩,⟨(R u29 Z1473 29),(R Z6440 u122 122),(R u29 Z1473 29),(R u29 Z1473 29)⟩,(R u128 (R u108 Z2478 108) 128),Z4757⟩,⟨⟨(R Z694 u16 16),(R (R (R (R Z5562 u39 39) u56 56) u103 103) u120 120),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R (R Z1629 u16 16) u64 64),(R Z6823 u116 116),(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,(R Z2809 u56 56),(R (R Z4899 u56 56) u120 120)⟩⟩,⟨⟨⟨Z189,Z5071,Z189,Z189⟩,⟨Z1119,(R (R Z5748 u56 56) u120 120),Z1119,Z1119⟩,⟨Z2030,(R (R (R Z7466 u16 16) u80 80) u123 123),Z2030,Z2030⟩,Z3465⟩,⟨⟨Z363,Z5222,Z363,Z363⟩,⟨(R u93 Z1281 93),Z6016,(R u93 Z1281 93),(R u93 Z1281 93)⟩,(R u109 Z2317 109),Z3794⟩,⟨⟨Z518,Z5463,Z518,Z518⟩,⟨(R u93 Z1496 93),(R Z6516 u92 92),(R u93 Z1496 93),(R u93 Z1496 93)⟩,(R u49 Z2528 49),Z4801⟩,⟨⟨(R Z773 u80 80),Z5606,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z1756,(R (R (R Z6944 u16 16) u80 80) u123 123),Z1756,Z1756⟩,(R Z2968 u60 60),Z4923⟩⟩,⟨⟨⟨Z261,Z5114,Z261,Z261⟩,⟨Z1147,(R (R Z5789 u39 39) u103 103),Z1147,Z1147⟩,⟨(R u109 Z2110 109),(R (R Z7637 u92 92) u116 116),(R u109 Z2110 109),(R u109 Z2110 109)⟩,Z3589⟩,⟨⟨Z398,(R (R Z5260 u39 39) u103 103),Z398,Z398⟩,⟨(R Z1354 u92 92),(R (R Z6174 u16 16) u80 80),(R Z1354 u92 92),(R Z1354 u92 92)⟩,(R u45 Z2336 45),Z3855⟩,⟨⟨Z555,(R (R Z5490 u56 56) u120 120),Z555,Z555⟩,⟨(R u93 Z1528 93),(R Z6680 u122 122),(R u93 Z1528 93),(R u93 Z1528 93)⟩,(R u113 Z2617 113),(R (R Z4830 u39 39) u103 103)⟩,⟨⟨(R Z962 u17 17),Z5637,(R Z962 u17 17),(R Z962 u17 17)⟩,⟨Z1821,(R (R Z7299 u16 16) u80 80),Z1821,Z1821⟩,(R Z3180 u64 64),(R (R Z4971 u39 39) u103 103)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z4979,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R (R Z985 u81 81) u84 84),Z5652,(R (R Z985 u81 81) u84 84),(R (R Z985 u81 81) u84 84)⟩,⟨Z1830,(R Z7345 u92 92),Z1830,Z1830⟩,Z3211⟩,⟨⟨Z270,(R (R Z5123 u56 56) u120 120),Z270,Z270⟩,⟨Z1155,(R (R Z5798 u56 56) u120 120),Z1155,Z1155⟩,⟨(R Z2133 u97 97),(R (R Z7699 u92 92) u116 116),(R Z2133 u97 97),(R Z2133 u97 97)⟩,Z3614⟩,⟨⟨(R Z404 u80 80),(R (R Z5273 u56 56) u120 120),(R Z404 u80 80),(R Z404 u80 80)⟩,⟨(R (R Z1359 u92 92) u122 122),(R Z6272 u116 116),(R (R Z1359 u92 92) u122 122),(R (R Z1359 u92 92) u122 122)⟩,(R u109 Z2359 109),Z3873⟩,⟨⟨Z561,(R (R Z5504 u56 56) u120 120),Z561,Z561⟩,⟨(R u93 Z1534 93),Z6756,(R u93 Z1534 93),(R u93 Z1534 93)⟩,(R u113 Z2708 113),Z4838⟩⟩,⟨⟨⟨(R u65 Z68 65),Z5014,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u20 Z1003 20),(R (R Z5685 u39 39) u103 103),(R u20 Z1003 20),(R u20 Z1003 20)⟩,⟨(R (R Z1894 u33 33) u39 39),(R (R (R Z7417 u16 16) u80 80) u116 116),(R (R Z1894 u33 33) u39 39),(R (R Z1894 u33 33) u39 39)⟩,Z3325⟩,⟨⟨Z294,(R (R Z5157 u39 39) u103 103),Z294,Z294⟩,⟨Z1196,(R (R (R (R Z5833 u39 39) u56 56) u103 103) u120 120),Z1196,Z1196⟩,(R u108 Z2224 108),Z3675⟩,⟨⟨Z472,Z5302,Z472,Z472⟩,⟨Z1416,(R (R Z6332 u16 16) u80 80),Z1416,Z1416⟩,(R u109 Z2420 109),Z4739⟩,⟨⟨(R u108 Z606 108),Z5532,(R u108 Z606 108),(R u108 Z606 108)⟩,⟨(R u93 Z1581 93),(R (R (R Z6790 u16 16) u80 80) u122 122),(R u93 Z1581 93),(R u93 Z1581 93)⟩,Z2779,(R (R Z4868 u39 39) u103 103)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z5046,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1095,Z5724,Z1095,Z1095⟩,⟨Z1960,(R (R (R Z7447 u16 16) u80 80) u116 116),Z1960,Z1960⟩,Z3434⟩,⟨⟨Z340,Z5182,Z340,Z340⟩,⟨Z1235,(R (R Z5970 u16 16) u80 80),Z1235,Z1235⟩,(R u45 Z2298 45),Z3761⟩,⟨⟨Z502,Z5442,Z502,Z502⟩,⟨(R u93 Z1485 93),Z6460,(R u93 Z1485 93),(R u93 Z1485 93)⟩,(R u113 Z2507 113),Z4767⟩,⟨⟨(R Z720 u80 80),Z5571,(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R (R Z1653 u80 80) u92 92),Z6839,(R (R Z1653 u80 80) u92 92),(R (R Z1653 u80 80) u92 92)⟩,(R Z2835 u120 120),Z4909⟩⟩,⟨⟨⟨(R u1 Z195 1),Z5091,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1132,(R (R Z5757 u56 56) u120 120),Z1132,Z1132⟩,⟨Z2069,Z7489,Z2069,Z2069⟩,Z3527⟩,⟨⟨(R Z377 u16 16),Z5234,(R Z377 u16 16),(R Z377 u16 16)⟩,⟨(R Z1304 u81 81),Z6056,(R Z1304 u81 81),(R Z1304 u81 81)⟩,(R u109 Z2323 109),Z3818⟩,⟨⟨Z531,Z5471,Z531,Z531⟩,⟨(R u29 Z1501 29),(R Z6548 u116 116),(R u29 Z1501 29),(R u29 Z1501 29)⟩,(R u113 Z2558 113),Z4812⟩,⟨⟨(R Z908 u17 17),(R (R Z5617 u39 39) u103 103),(R Z908 u17 17),(R Z908 u17 17)⟩,⟨(R Z1763 u97 97),(R (R (R Z7191 u16 16) u80 80) u92 92),(R Z1763 u97 97),(R Z1763 u97 97)⟩,Z3017,(R (R Z4933 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4985,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u20 Z991 20),Z5662,(R u20 Z991 20),(R u20 Z991 20)⟩,⟨Z1845,(R Z7371 u116 116),Z1845,Z1845⟩,(R Z3263 u123 123)⟩,⟨⟨Z281,(R (R Z5130 u39 39) u103 103),Z281,Z281⟩,⟨Z1169,Z5806,Z1169,Z1169⟩,⟨(R Z2158 u44 44),(R Z7742 u116 116),(R Z2158 u44 44),(R Z2158 u44 44)⟩,Z3618⟩,⟨⟨Z429,(R (R Z5281 u56 56) u120 120),Z429,Z429⟩,⟨Z1376,(R (R Z6296 u16 16) u80 80),Z1376,Z1376⟩,(R u109 Z2363 109),Z3877⟩,⟨⟨Z565,(R (R Z5513 u39 39) u103 103),Z565,Z565⟩,⟨Z1553,Z6770,Z1553,Z1553⟩,(R u113 Z2720 113),Z4842⟩⟩,⟨⟨⟨Z88,(R (R Z5025 u56 56) u120 120),Z88,Z88⟩,⟨(R u20 Z1007 20),Z5691,(R u20 Z1007 20),(R u20 Z1007 20)⟩,⟨Z1924,(R (R Z7426 u16 16) u80 80),Z1924,Z1924⟩,Z3333⟩,⟨⟨Z299,Z5164,Z299,Z299⟩,⟨(R u20 Z1202 20),Z5841,(R u20 Z1202 20),(R u20 Z1202 20)⟩,(R u124 (R u108 Z2271 108) 124),Z3708⟩,⟨⟨Z478,Z5420,Z478,Z478⟩,⟨(R u20 Z1424 20),Z6404,(R u20 Z1424 20),(R u20 Z1424 20)⟩,(R (R Z2456 u44 44) u64 64),Z4744⟩,⟨⟨(R u45 (R u29 Z637 29) 45),(R (R Z5543 u39 39) u103 103),(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨(R u93 Z1592 93),(R Z6800 u116 116),(R u93 Z1592 93),(R u93 Z1592 93)⟩,(R Z2783 u120 120),(R (R Z4877 u39 39) u103 103)⟩⟩,⟨⟨⟨Z159,Z5058,Z159,Z159⟩,⟨Z1107,(R (R Z5730 u39 39) u103 103),Z1107,Z1107⟩,⟨Z1968,(R (R (R Z7455 u16 16) u80 80) u116 116),Z1968,Z1968⟩,Z3454⟩,⟨⟨(R Z351 u103 103),Z5212,(R Z351 u103 103),(R Z351 u103 103)⟩,⟨(R Z1251 u120 120),Z5984,(R Z1251 u120 120),(R Z1251 u120 120)⟩,(R u45 Z2303 45),Z3765⟩,⟨⟨Z507,Z5448,Z507,Z507⟩,⟨(R u93 Z1489 93),Z6476,(R u93 Z1489 93),(R u93 Z1489 93)⟩,(R u113 Z2515 113),Z4774⟩,⟨⟨(R Z747 u16 16),Z5586,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R Z1733 u33 33),(R Z6850 u116 116),(R Z1733 u33 33),(R Z1733 u33 33)⟩,(R u49 Z2895 49),(R (R Z4913 u39 39) u103 103)⟩⟩,⟨⟨⟨(R u65 Z227 65),(R (R Z5098 u56 56) u120 120),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1139,(R (R Z5770 u56 56) u120 120),Z1139,Z1139⟩,⟨(R Z2078 u103 103),(R Z7506 u116 116),(R Z2078 u103 103),(R Z2078 u103 103)⟩,Z3540⟩,⟨⟨Z382,Z5245,Z382,Z382⟩,⟨Z1321,Z6120,Z1321,Z1321⟩,Z2329,Z3830⟩,⟨⟨Z544,Z5479,Z544,Z544⟩,⟨(R u29 Z1505 29),(R Z6580 u116 116),(R u29 Z1505 29),(R u29 Z1505 29)⟩,(R u49 Z2578 49),Z4816⟩,⟨⟨(R (R Z930 u81 81) u84 84),Z5624,(R (R Z930 u81 81) u84 84),(R (R Z930 u81 81) u84 84)⟩,⟨(R (R Z1812 u97 97) u103 103),(R Z7240 u92 92),(R (R Z1812 u97 97) u103 103),(R (R Z1812 u97 97) u103 103)⟩,(R u45 (R u29 Z3115 29) 45),Z4959⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),(R (R Z4994 u39 39) u103 103),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u20 Z995 20),Z5673,(R u20 Z995 20),(R u20 Z995 20)⟩,⟨(R u108 Z1855 108),(R (R Z7402 u16 16) u80 80),(R u108 Z1855 108),(R u108 Z1855 108)⟩,(R u128 (R u124 Z3302 124) 128)⟩,⟨⟨Z286,(R (R Z5140 u39 39) u103 103),Z286,Z286⟩,⟨Z1173,(R (R Z5817 u39 39) u103 103),Z1173,Z1173⟩,(R u108 Z2177 108),Z3639⟩,⟨⟨(R u65 Z446 65),(R (R Z5286 u39 39) u103 103),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R Z1407 u92 92),(R (R (R Z6306 u16 16) u80 80) u92 92),(R Z1407 u92 92),(R Z1407 u92 92)⟩,Z2382,Z3881⟩,⟨⟨Z579,Z5521,Z579,Z579⟩,⟨(R u29 Z1557 29),(R (R Z6780 u16 16) u80 80),(R u29 Z1557 29),(R u29 Z1557 29)⟩,Z2754,Z4849⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R Z5030 u39 39) u103 103),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1042,(R (R Z5703 u56 56) u120 120),Z1042,Z1042⟩,⟨Z1936,(R (R (R Z7434 u16 16) u80 80) u92 92),Z1936,Z1936⟩,Z3385⟩,⟨⟨Z314,(R (R Z5170 u39 39) u103 103),Z314,Z314⟩,⟨(R u20 Z1207 20),Z5852,(R u20 Z1207 20),(R u20 Z1207 20)⟩,(R u124 (R u108 Z2280 108) 124),Z3722⟩,⟨⟨Z491,Z5430,Z491,Z491⟩,⟨(R u29 Z1468 29),Z6420,(R u29 Z1468 29),(R u29 Z1468 29)⟩,(R (R (R Z2460 u16 16) u44 44) u64 64),Z4751⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z5557,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨Z1606,(R Z6812 u116 116),Z1606,Z1606⟩,Z2787,(R (R Z4885 u56 56) u120 120)⟩⟩,⟨⟨⟨Z178,(R (R Z5065 u39 39) u103 103),Z178,Z178⟩,⟨Z1116,Z5736,Z1116,Z1116⟩,⟨Z1974,(R (R Z7463 u16 16) u80 80),Z1974,Z1974⟩,Z3462⟩,⟨⟨Z357,(R (R Z5218 u56 56) u120 120),Z357,Z357⟩,⟨(R u29 Z1255 29),(R Z6006 u116 116),(R u29 Z1255 29),(R u29 Z1255 29)⟩,(R u109 Z2314 109),Z3773⟩,⟨⟨Z512,(R (R Z5456 u39 39) u103 103),Z512,Z512⟩,⟨(R u93 Z1493 93),(R Z6504 u92 92),(R u93 Z1493 93),(R u93 Z1493 93)⟩,(R u49 Z2524 49),Z4783⟩,⟨⟨Z768,(R (R Z5600 u39 39) u103 103),Z768,Z768⟩,⟨Z1749,(R (R Z6936 u16 16) u80 80),Z1749,Z1749⟩,Z2963,Z4919⟩⟩,⟨⟨⟨Z247,(R (R Z5107 u39 39) u103 103),Z247,Z247⟩,⟨Z1144,(R (R Z5784 u56 56) u120 120),Z1144,Z1144⟩,⟨(R u45 Z2084 45),(R Z7572 u116 116),(R u45 Z2084 45),(R u45 Z2084 45)⟩,Z3570⟩,⟨⟨Z391,Z5256,Z391,Z391⟩,⟨Z1330,Z6152,Z1330,Z1330⟩,(R u45 Z2333 45),Z3850⟩,⟨⟨Z550,(R (R Z5486 u39 39) u103 103),Z550,Z550⟩,⟨(R u29 Z1509 29),(R Z6660 u116 116),(R u29 Z1509 29),(R u29 Z1509 29)⟩,(R u49 Z2589 49),Z4824⟩,⟨⟨(R Z934 u81 81),(R (R Z5630 u39 39) u103 103),(R Z934 u81 81),(R Z934 u81 81)⟩,⟨(R (R Z1817 u97 97) u103 103),(R (R Z7295 u16 16) u80 80),(R (R Z1817 u97 97) u103 103),(R (R Z1817 u97 97) u103 103)⟩,(R u109 (R u93 Z3150 93) 109),Z4965⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),(R (R Z5004 u39 39) u103 103),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u20 Z999 20),Z5679,(R u20 Z999 20),(R u20 Z999 20)⟩,⟨(R Z1867 u116 116),(R (R (R Z7409 u16 16) u80 80) u123 123),(R Z1867 u116 116),(R Z1867 u116 116)⟩,Z3317⟩,⟨⟨Z290,Z5147,Z290,Z290⟩,⟨Z1186,(R (R (R (R Z5824 u39 39) u56 56) u103 103) u120 120),Z1186,Z1186⟩,Z2209,Z3665⟩,⟨⟨Z463,(R (R Z5294 u56 56) u120 120),Z463,Z463⟩,⟨(R (R Z1411 u92 92) u123 123),(R (R Z6320 u16 16) u80 80),(R (R Z1411 u92 92) u123 123),(R (R Z1411 u92 92) u123 123)⟩,(R u45 Z2394 45),Z3886⟩,⟨⟨(R (R Z591 u16 16) u44 44),Z5526,(R (R Z591 u16 16) u44 44),(R (R Z591 u16 16) u44 44)⟩,⟨(R u29 Z1567 29),(R (R Z6784 u16 16) u80 80),(R u29 Z1567 29),(R u29 Z1567 29)⟩,Z2769,Z4857⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z5038 u56 56) u120 120),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u93 Z1077 93),(R (R Z5717 u39 39) u103 103),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1946,(R (R (R Z7439 u16 16) u80 80) u92 92),Z1946,Z1946⟩,Z3399⟩,⟨⟨Z329,Z5176,Z329,Z329⟩,⟨Z1215,(R (R Z5871 u56 56) u120 120),Z1215,Z1215⟩,(R u124 (R u108 Z2285 108) 124),Z3756⟩,⟨⟨Z497,(R (R Z5435 u39 39) u103 103),Z497,Z497⟩,⟨(R u29 Z1474 29),(R Z6444 u123 123),(R u29 Z1474 29),(R u29 Z1474 29)⟩,(R u49 Z2490 49),(R (R Z4760 u39 39) u103 103)⟩,⟨⟨(R Z695 u16 16),(R (R Z5564 u39 39) u103 103),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R (R Z1630 u16 16) u64 64),(R Z6829 u92 92),(R (R Z1630 u16 16) u64 64),(R (R Z1630 u16 16) u64 64)⟩,(R (R Z2810 u39 39) u56 56),(R (R Z4900 u56 56) u120 120)⟩⟩,⟨⟨⟨(R Z190 u84 84),Z5072,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z1121,(R (R Z5749 u56 56) u120 120),Z1121,Z1121⟩,⟨Z2041,(R (R (R (R Z7476 u16 16) u80 80) u116 116) u122 122),Z2041,Z2041⟩,Z3467⟩,⟨⟨Z365,(R (R Z5227 u39 39) u103 103),Z365,Z365⟩,⟨(R u93 Z1286 93),(R Z6020 u122 122),(R u93 Z1286 93),(R u93 Z1286 93)⟩,(R u109 Z2318 109),Z3795⟩,⟨⟨Z519,(R (R Z5465 u39 39) u103 103),Z519,Z519⟩,⟨(R u93 Z1497 93),(R (R Z6524 u92 92) u122 122),(R u93 Z1497 93),(R u93 Z1497 93)⟩,(R u49 Z2530 49),Z4802⟩,⟨⟨(R Z774 u80 80),Z5607,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R Z1759 u97 97),(R (R Z7070 u16 16) u80 80),(R Z1759 u97 97),(R Z1759 u97 97)⟩,(R Z2970 u60 60),Z4924⟩⟩,⟨⟨⟨Z262,Z5115,Z262,Z262⟩,⟨Z1148,(R (R (R (R Z5792 u39 39) u56 56) u103 103) u120 120),Z1148,Z1148⟩,⟨(R u109 Z2115 109),(R Z7661 u116 116),(R u109 Z2115 109),(R u109 Z2115 109)⟩,Z3591⟩,⟨⟨(R Z400 u80 80),Z5261,(R Z400 u80 80),(R Z400 u80 80)⟩,⟨(R (R Z1355 u92 92) u122 122),Z6184,(R (R Z1355 u92 92) u122 122),(R (R Z1355 u92 92) u122 122)⟩,(R u45 Z2337 45),Z3856⟩,⟨⟨Z556,Z5492,Z556,Z556⟩,⟨(R u93 Z1529 93),(R (R Z6716 u16 16) u80 80),(R u93 Z1529 93),(R u93 Z1529 93)⟩,(R (R Z2626 u116 116) u123 123),Z4831⟩,⟨⟨Z979,(R (R Z5639 u56 56) u120 120),Z979,Z979⟩,⟨Z1822,(R (R (R Z7301 u16 16) u80 80) u116 116),Z1822,Z1822⟩,(R Z3181 u64 64),Z4972⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p23464 ok23464)
