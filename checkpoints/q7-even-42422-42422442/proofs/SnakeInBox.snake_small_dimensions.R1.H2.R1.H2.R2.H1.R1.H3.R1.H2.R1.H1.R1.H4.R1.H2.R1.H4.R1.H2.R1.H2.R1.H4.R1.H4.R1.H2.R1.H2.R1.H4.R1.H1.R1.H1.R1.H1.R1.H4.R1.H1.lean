import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H1_R1_H1_R1_H4_R1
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
private def s41329 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1153056760913526968) (lf 1044917583902015510) (lf 57349)) (node (lf 127005338443943) (lf 13087604776) (lf 127005338443943) (lf 127005338443943)) (node (lf 17248559293) (lf 8855301925681393827856) (lf 17248559293) (lf 17248559293)) (node (lf 17248821469) (lf 1008905279020564532) (lf 17248821469) (lf 17248821469))) (node (node (lf 13355901063) (lf 3293443) (lf 17181376568) (lf 13355901063)) (node (lf 846771849111306380) (lf 1135014319085289502) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 119310502125765) (lf 138550143057966) (lf 119310502125765) (lf 119310502125765)) (node (lf 16040911015) (lf 1130484879725854732) (lf 16040911015) (lf 16040911015))) (node (node (lf 11745353871) (lf 3473723) (lf 140750776565830) (lf 11745353871)) (node (lf 9002857885867424645268) (lf 105558217089088) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 14430134419) (lf 8855193846986918133790) (lf 14430134419) (lf 14430134419)) (node (lf 1135039063399366828) (lf 16846274670) (lf 1135039063399366828) (lf 1135039063399366828))) (node (node (lf 1810581) (lf 3244399) (lf 1810581) (lf 1810581)) (node (lf 1007679) (lf 1144037463741677664) (lf 1007679) (lf 1007679)) (node (lf 14564384969) (lf 9371900844932887904296) (lf 14564384969) (lf 14564384969)) (node (lf 16443662549) (lf 134149546344456) (lf 16443662549) (lf 16443662549)))) (node (node (node (lf 1597575) (lf 14020088513050138345532) (lf 135250937036836) (lf 1597575)) (node (lf 31338833174537) (lf 12886237248) (lf 31338833174537) (lf 31338833174537)) (node (lf 97926681079912863791333380) (lf 92369580261406) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1892547) (lf 9298059838636526469184) (lf 1892547) (lf 1892547))) (node (node (lf 900799099506311300) (lf 3244303) (lf 127557845188696) (lf 900799099506311300)) (node (lf 131403384971431) (lf 1135014319756378152) (lf 131403384971431) (lf 131403384971431)) (node (lf 7181279307) (lf 117659958689846) (lf 7181279307) (lf 7181279307)) (node (lf 128108608430249) (lf 1130485979774369812) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 1204243) (lf 3162439) (lf 1153051261475323992) (lf 1204243)) (node (lf 93696104703966975552176150) (lf 954873085252239432) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 134704738771141) (lf 900806791993557022) (lf 134704738771141) (lf 134704738771141)) (node (lf 17114734831) (lf 140750642700356) (lf 17114734831) (lf 17114734831))) (node (node (lf 999903581552427150) (lf 3449251) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 4362575917) (lf 9664299024) (lf 4362575917) (lf 4362575917)) (node (lf 2056413) (lf 8265042159511796252716) (lf 2056413) (lf 2056413)) (node (lf 2023543) (lf 1153030365385375752) (lf 2023543) (lf 2023543)))) (node (node (node (lf 4630683653) (lf 141304358953199) (lf 108862791794726) (lf 4630683653)) (node (lf 128104447385737) (lf 14362894422) (lf 128104447385737) (lf 128104447385737)) (node (lf 14430052551) (lf 98967321215016) (lf 14430052551) (lf 14430052551)) (node (lf 7315693605) (lf 8855392028460266979400) (lf 7315693605) (lf 7315693605))) (node (node (lf 42334217707533) (lf 3490079) (lf 1153029269094957112) (lf 42334217707533)) (node (lf 16308953267) (lf 1080958476085649452) (lf 16308953267) (lf 16308953267)) (node (lf 100344827939109294114897932) (lf 123158724870216) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 15906726091) (lf 137998776270870) (lf 15906726091) (lf 15906726091))) (node (node (lf 14295408787) (lf 3391829) (lf 14295408787) (lf 14295408787)) (node (lf 9076653869361651925158) (lf 123158389325900) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 65426781003799) (lf 774711499985092648) (lf 65426781003799) (lf 65426781003799)) (node (lf 1657386792662171752) (lf 1130534362850115672) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 1351843) (lf 3539327) (lf 1351843) (lf 1351843)) (node (lf 4362592311) (lf 7084306408210998558736) (lf 4362592311) (lf 4362592311)) (node (lf 16980386013) (lf 7822284274044454305838) (lf 16980386013) (lf 16980386013)) (node (lf 16577781975) (lf 134149814779916) (lf 16577781975) (lf 16577781975)))) (node (node (node (lf 2617319431) (lf 141304358904001) (lf 891803991053746214) (lf 2617319431)) (node (lf 11745452171) (lf 878296495940796446) (lf 11745452171) (lf 11745452171)) (node (lf 44535120453641) (lf 11543347244) (lf 44535120453641) (lf 44535120453641)) (node (lf 7449944167) (lf 9372026971011221946454) (lf 7449944167) (lf 7449944167))) (node (node (lf 25840603750407) (lf 3457325) (lf 972885277557784644) (lf 25840603750407)) (node (lf 99517816152213) (lf 1144021519413788718) (lf 99517816152213) (lf 99517816152213)) (node (lf 44535388905489) (lf 131955757547606) (lf 44535388905489) (lf 44535388905489)) (node (lf 68726792429645) (lf 1130504672680280102) (lf 68726792429645) (lf 68726792429645))) (node (node (lf 118208171532435) (lf 3440993) (lf 118208171532435) (lf 118208171532435)) (node (lf 106115288719529) (lf 1135023667417153620) (lf 106115288719529) (lf 106115288719529)) (node (lf 8191327264458147414166) (lf 864783492532666408) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 7986896979) (lf 6789140484234552836104) (lf 7986896979) (lf 7986896979))) (node (node (lf 125906229502117) (lf 954842291477438480) (lf 125906229502117) (lf 125906229502117)) (node (lf 17114325175) (lf 783705505100316688) (lf 17114325175) (lf 17114325175)) (node (lf 17114587351) (lf 9298167915131978907694) (lf 17114587351) (lf 17114587351)) (node (lf 17249001689) (lf 9932767252) (lf 17249001689) (lf 17249001689))))) (node (node (node (node (lf 548871) (lf 1153055660596461752) (lf 6789149506826970382372) (lf 548871)) (node (lf 100617059360903) (lf 11677319203) (lf 100617059360903) (lf 100617059360903)) (node (lf 581699) (lf 8855337954478412857360) (lf 581699) (lf 581699)) (node (lf 827427) (lf 9371909858729212428340) (lf 827427) (lf 827427))) (node (node (lf 22541129293831) (lf 3416479) (lf 135253084520516) (lf 22541129293831)) (node (lf 8707709974640019669132) (lf 810740302842593320) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 119310502125705) (lf 109963242962996) (lf 119310502125705) (lf 119310502125705)) (node (lf 9076870068535266164902) (lf 1130504670935449612) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 44531361898509) (lf 3375425) (lf 1044953867785797712) (lf 44531361898509)) (node (lf 65425170178103) (lf 1008911880586788928) (lf 65425170178103) (lf 65425170178103)) (node (lf 64327403610195) (lf 8264916051025648255006) (lf 64327403610195) (lf 64327403610195)) (node (lf 69826572574823) (lf 1130512370469748792) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 120958896734348) (lf 3457393) (lf 120958896734348) (lf 120958896734348)) (node (lf 1548467) (lf 1144046255204073539) (lf 1548467) (lf 1548467)) (node (lf 15101272265) (lf 9371954888128416448552) (lf 15101272265) (lf 15101272265)) (node (lf 134706483601589) (lf 828737103596027912) (lf 134706483601589) (lf 134706483601589)))) (node (node (node (lf 1335443) (lf 141304224522429) (lf 1153022670682914852) (lf 1335443)) (node (lf 57728185999397) (lf 13422362691) (lf 57728185999397) (lf 57728185999397)) (node (lf 125907571875973) (lf 100066161770526) (lf 125907571875973) (lf 125907571875973)) (node (lf 1925283) (lf 1135012667535753280) (lf 1925283) (lf 1925283))) (node (node (lf 1006739467) (lf 3490065) (lf 135254426697816) (lf 1006739467)) (node (lf 855780147877691534) (lf 819749701120606252) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 1663115) (lf 139650191573046) (lf 1663115) (lf 1663115)) (node (lf 15638241449) (lf 1130504671472320532) (lf 15638241449) (lf 15638241449))) (node (node (lf 10134659219) (lf 3342663) (lf 10134659219) (lf 10134659219)) (node (lf 105015777091751) (lf 1080973869248479299) (lf 105015777091751) (lf 105015777091751)) (node (lf 134704470204565) (lf 9298113863140357341214) (lf 134704470204565) (lf 134704470204565)) (node (lf 140203773485231) (lf 1130531063107223622) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 12953313425) (lf 3391869) (lf 12953313425) (lf 12953313425)) (node (lf 8389107757) (lf 131951059927056) (lf 8389107757) (lf 8389107757)) (node (lf 1728715) (lf 8265096202707324796972) (lf 1728715) (lf 1728715)) (node (lf 69826975162423) (lf 8560262102494514708488) (lf 69826975162423) (lf 69826975162423)))) (node (node (node (lf 11074084997) (lf 9445881521099734106302) (lf 129753513033766) (lf 11074084997)) (node (lf 8560118005452542083208) (lf 15033983072) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 118210990497927) (lf 11274911784) (lf 118210990497927) (lf 118210990497927)) (node (lf 15906709733) (lf 9372081006510169096264) (lf 15906709733) (lf 15906709733))) (node (node (lf 95117487743115) (lf 3309861) (lf 140749837041720) (lf 95117487743115)) (node (lf 31339638579237) (lf 1144008874291871788) (lf 31339638579237) (lf 31339638579237)) (node (lf 16040845511) (lf 14227767372) (lf 16040845511) (lf 16040845511)) (node (lf 9224444023324234301610) (lf 140747555692566) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 14295670933) (lf 3408215) (lf 14295670933) (lf 14295670933)) (node (lf 9076653868811560468630) (lf 138551552344140) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 103367511432038939215151126) (lf 7084333443002902364200) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 132507192107241) (lf 140754334580840) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 1351717) (lf 13087408144) (lf 1351717) (lf 1351717)) (node (lf 4228309039) (lf 8855193839290336739344) (lf 4228309039) (lf 4228309039)) (node (lf 2072797) (lf 900815588086579246) (lf 2072797) (lf 2072797)) (node (lf 140204310421687) (lf 140746884251660) (lf 140204310421687) (lf 140204310421687)))) (node (node (node (lf 4764852231) (lf 141304224686305) (lf 140748629082150) (lf 4764852231)) (node (lf 59926403964941) (lf 878301993499017246) (lf 59926403964941) (lf 59926403964941)) (node (lf 48933703852101) (lf 131952938975276) (lf 48933703852101) (lf 48933703852101)) (node (lf 7986864231) (lf 2056219) (lf 7986864231) (lf 7986864231))) (node (node (lf 9731956875) (lf 3457327) (lf 1107993268392165444) (lf 9731956875)) (node (lf 103916265447573) (lf 963869287243235380) (lf 103916265447573) (lf 103916265447573)) (node (lf 62128917192777) (lf 138553498501216) (lf 62128917192777) (lf 62128917192777)) (node (lf 139104396091627) (lf 1130533259983028262) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 118209782210711) (lf 3539297) (lf 118209782210711) (lf 118209782210711)) (node (lf 12953526453) (lf 1080981565829988419) (lf 12953526453) (lf 12953526453)) (node (lf 9076798001593970114710) (lf 900812289551695912) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16577880275) (lf 91268592222216) (lf 16577880275) (lf 16577880275))) (node (node (lf 8412526040113757855906) (lf 1008895936393117712) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 9371810785588483047582) (lf 9371729694952907980816) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 17114587295) (lf 7822239241346715402292) (lf 17114587295) (lf 17114587295)) (node (lf 16577667257) (lf 972858889278717972) (lf 16577667257) (lf 16577667257))))) (node (node (node (node (lf 1106053) (lf 2072827) (lf 101166076067876) (lf 1106053)) (node (lf 8486322024707362447522) (lf 12080930868) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 1630403) (lf 1134986279256686608) (lf 1630403) (lf 1630403)) (node (lf 106994141370981130044981282) (lf 8265006136212335362102) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 9740205152082650513412) (lf 3547567) (lf 17181491270) (lf 9740205152082650513412)) (node (lf 61026049810447) (lf 900812289283219496) (lf 61026049810447) (lf 61026049810447)) (node (lf 128106595131529) (lf 123157382692916) (lf 128106595131529) (lf 128106595131529)) (node (lf 108807456308923179341512744) (lf 1130537656284774412) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 1225023080250851340) (lf 3506497) (lf 1062977062656868432) (lf 1225023080250851340)) (node (lf 30239992635415) (lf 1080969471201927232) (lf 30239992635415) (lf 30239992635415)) (node (lf 64327403610133) (lf 7379508364282998194206) (lf 64327403610133) (lf 64327403610133)) (node (lf 69826438291503) (lf 1130538758749208632) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 10551960982613777399830) (lf 3277173) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 1564843) (lf 86871082516496) (lf 1564843) (lf 1564843)) (node (lf 778315) (lf 7379508371979579588652) (lf 778315) (lf 778315)) (node (lf 16443547861) (lf 7305793433487435923464) (lf 16443547861) (lf 16443547861)))) (node (node (node (lf 872488965) (lf 9445872513899808129212) (lf 7969885242734605287460) (lf 872488965)) (node (lf 10920940896786378440712) (lf 622659) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 1026930679425286276) (lf 116558836432926) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 8929278100447367282850) (lf 8265105220901695832128) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 11476770955) (lf 3162391) (lf 134156257230956) (lf 11476770955)) (node (lf 1071961176664227982) (lf 900827139401121836) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 59928820162629) (lf 117660629778496) (lf 59928820162629) (lf 59928820162629)) (node (lf 132506789159081) (lf 1130537656821645332) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 14161207443) (lf 3375437) (lf 14161207443) (lf 14161207443)) (node (lf 135802102669463) (lf 1144024269602144328) (lf 135802102669463) (lf 135802102669463)) (node (lf 9002984002601856041108) (lf 8855446048566051340318) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 16040911023) (lf 140750776483867) (lf 16040911023) (lf 16040911023))) (node (node (lf 1843393) (lf 3506557) (lf 1843393) (lf 1843393)) (node (lf 16980123837) (lf 6641539514444890226704) (lf 16980123837) (lf 16980123837)) (node (lf 1810525) (lf 7084360467899201519662) (lf 1810525) (lf 1810525)) (node (lf 13798700558169410289718) (lf 78074720927756) (lf 13798700558169410289718) (lf 13798700558169410289718)))) (node (node (node (lf 13221601413) (lf 17249067261) (lf 17181229094) (lf 13221601413)) (node (lf 3154485291) (lf 16107724912) (lf 3154485291) (lf 3154485291)) (node (lf 8486466154191170060422) (lf 131952670539816) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16443613413) (lf 1080981565829988428) (lf 16443613413) (lf 16443613413))) (node (node (lf 11611021453) (lf 3309863) (lf 1153051259327840312) (lf 11611021453)) (node (lf 64324987297813) (lf 878307492130979886) (lf 64324987297813) (lf 64324987297813)) (node (lf 130856783528134) (lf 16912449612) (lf 130856783528134) (lf 130856783528134)) (node (lf 68726792478797) (lf 1130504672546062372) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 47830836371475) (lf 3277145) (lf 47830836371475) (lf 47830836371475)) (node (lf 35737953558569) (lf 963886874261880899) (lf 35737953558569) (lf 35737953558569)) (node (lf 119311441649815) (lf 9371729708147047514152) (lf 119311441649815) (lf 119311441649815)) (node (lf 1153054011731837160) (lf 1130538762775740532) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 88255274414891845003001860) (lf 878301992559493136) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 8523341871) (lf 6715389541134645952528) (lf 8523341871) (lf 8523341871)) (node (lf 6510338079) (lf 954858784151928878) (lf 6510338079) (lf 6510338079)) (node (lf 140204310192311) (lf 118756785979406) (lf 140204310192311) (lf 140204310192311)))) (node (node (node (lf 9597689991) (lf 17248821441) (lf 107764488110136) (lf 9597689991)) (node (lf 11068532865973856059404) (lf 86866519416862) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 48933166948361) (lf 100067235512366) (lf 48933166948361) (lf 48933166948361)) (node (lf 7986798631) (lf 1130511267736879112) (lf 7986798631) (lf 7986798631))) (node (node (lf 10671497359) (lf 3424565) (lf 1153040265016705092) (lf 10671497359)) (node (lf 103915996881045) (lf 1135006073083625524) (lf 103915996881045) (lf 103915996881045)) (node (lf 12396716465226405969936) (lf 139654889193596) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 132507057823917) (lf 16845832248) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 963870386419851410) (lf 3309923) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 516157) (lf 1135024766928781398) (lf 516157) (lf 516157)) (node (lf 53332287348809) (lf 9298059825442386935848) (lf 53332287348809) (lf 53332287348809)) (node (lf 2007157) (lf 1153012773199069192) (lf 2007157) (lf 2007157))) (node (node (lf 1368103) (lf 1134996725959720976) (lf 1368103) (lf 1368103)) (node (lf 1441187619047702584) (lf 7379517363785671557136) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 12986944728738600517712) (lf 900818886621462580) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 16443580633) (lf 91269531746326) (lf 16443580633) (lf 16443580633))))) (node (node (node (node (lf 1597573) (lf 2072701) (lf 118758262374436) (lf 1597573)) (node (lf 1384489) (lf 12215148598) (lf 1384489) (lf 1384489)) (node (lf 46734412161093) (lf 8855446040869469945872) (lf 46734412161093) (lf 46734412161093)) (node (lf 1876163) (lf 8855446061760190873654) (lf 1876163) (lf 1876163))) (node (node (lf 92918464454789) (lf 3293449) (lf 15972810832) (lf 92918464454789)) (node (lf 11142328842320922066958) (lf 963862690173468712) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 8560262138234951729288) (lf 105565330604086) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 16175145191) (lf 1130493675953225742) (lf 16175145191) (lf 16175145191))) (node (node (lf 9731956877) (lf 3195205) (lf 1099008059235991632) (lf 9731956877)) (node (lf 65424633159703) (lf 1144019869408149568) (lf 65424633159703) (lf 65424633159703)) (node (lf 102762974726248130400632852) (lf 864777994974527518) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 132507192090799) (lf 1130522266879852612) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 12819095703) (lf 3252619) (lf 12819095703) (lf 12819095703)) (node (lf 2056363) (lf 98965710602256) (lf 2056363) (lf 2056363)) (node (lf 104576584825608356753915930) (lf 9297969755648862617644) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 139104664461493) (lf 9002893888271801679880) (lf 139104664461493) (lf 139104664461493)))) (node (node (node (lf 1409392645) (lf 14093884496544902529086) (lf 1153051257985663012) (lf 1409392645)) (node (lf 101716168335497) (lf 14228676692) (lf 101716168335497) (lf 101716168335497)) (node (lf 12027736550504451858498) (lf 138549069316126) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 7047258181) (lf 954873077803089992) (lf 7047258181) (lf 7047258181))) (node (node (lf 1155085) (lf 3359007) (lf 17181868148) (lf 1155085)) (node (lf 12282405043) (lf 963864884029186092) (lf 12282405043) (lf 12282405043)) (node (lf 100344827939109294114947140) (lf 139650862661696) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 7449976939) (lf 1130494776001740822) (lf 7449976939) (lf 7449976939))) (node (node (lf 46732801122323) (lf 3490125) (lf 46732801122323) (lf 46732801122323)) (node (lf 105015642742935) (lf 117653516156995) (lf 105015642742935) (lf 105015642742935)) (node (lf 48934106587159) (lf 9372080983420424912926) (lf 48934106587159) (lf 48934106587159)) (node (lf 62129856946281) (lf 138004682096720) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 303139) (lf 3408255) (lf 303139) (lf 303139)) (node (lf 1548461) (lf 9297870661063897497616) (lf 1548461) (lf 1548461)) (node (lf 6241820749) (lf 8264961095818015064110) (lf 6241820749) (lf 6241820749)) (node (lf 16577880247) (lf 101164465455116) (lf 16577880247) (lf 16577880247)))) (node (node (node (lf 7231862348606289805445) (lf 17249067249) (lf 1153022670817132582) (lf 7231862348606289805445)) (node (lf 90068884478223274941366282) (lf 17046986878) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 57729259987013) (lf 98967589650476) (lf 57729259987013) (lf 57729259987013)) (node (lf 16443547813) (lf 1135039055815114828) (lf 16443547813) (lf 16443547813))) (node (node (lf 17043571204107) (lf 3326251) (lf 8560181070686570725444) (lf 17043571204107)) (node (lf 93091568025196665124454420) (lf 963865983540813870) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 130856783495310) (lf 131955623329876) (lf 130856783495310) (lf 130856783495310)) (node (lf 62129722662957) (lf 1130538757407031332) (lf 62129722662957) (lf 62129722662957))) (node (node (lf 10256777044239291965458) (lf 3539291) (lf 10256777044239291965458) (lf 10256777044239291965458)) (node (lf 1405158271937314856) (lf 1080980469741125716) (lf 1405158271937314856) (lf 1405158271937314856)) (node (lf 135804116164759) (lf 8264961092519480180776) (lf 135804116164759) (lf 135804116164759)) (node (lf 140753663541480) (lf 78074452492296) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 125905692598437) (lf 900827137522073616) (lf 125905692598437) (lf 125905692598437)) (node (lf 12953575583) (lf 9297933711458680799248) (lf 12953575583) (lf 12953575583)) (node (lf 15101321431) (lf 1144009971320061998) (lf 15101321431) (lf 15101321431)) (node (lf 16577896681) (lf 1153022669206519822) (lf 16577896681) (lf 16577896681)))) (node (node (node (lf 10134610055) (lf 3219847) (lf 127555697705016) (lf 10134610055)) (node (lf 130303739125925) (lf 1008895937332641822) (lf 130303739125925) (lf 130303739125925)) (node (lf 57729796874249) (lf 116559910174766) (lf 57729796874249) (lf 57729796874249)) (node (lf 15638257863) (lf 1130531058946473992) (lf 15638257863) (lf 15638257863))) (node (node (lf 11745222795) (lf 3211577) (lf 972886377069412422) (lf 11745222795)) (node (lf 9002857885867424759972) (lf 1008906383028650038) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 14430150867) (lf 7084306415907579953182) (lf 14430150867) (lf 14430150867)) (node (lf 9298240007368016167084) (lf 16846094424) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 253979) (lf 3309929) (lf 253979) (lf 253979)) (node (lf 1007677) (lf 1080987063388209219) (lf 1007677) (lf 1007677)) (node (lf 119311441764553) (lf 1080956277062467624) (lf 119311441764553) (lf 119311441764553)) (node (lf 68727329300533) (lf 9127460872) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 88859811120682653817520134) (lf 10603749406) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 12953575609) (lf 7379562399781945344016) (lf 12953575609) (lf 12953575609)) (node (lf 1585320401323098192) (lf 8855337974269622157364) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 17248886969) (lf 129752439291926) (lf 17248886969) (lf 17248886969)))))) (node (node (node (node (node (lf 155653) (lf 1153056760913395896) (lf 140747555340310) (lf 155653)) (node (lf 100616656707719) (lf 11543085091) (lf 100616656707719) (lf 100616656707719)) (node (lf 17248559289) (lf 9298023783451228373008) (lf 17248559289) (lf 17248559289)) (node (lf 17248821465) (lf 1080962874132234292) (lf 17248821465) (lf 17248821465))) (node (node (lf 13356032135) (lf 3318163) (lf 13153992772) (lf 13356032135)) (node (lf 1062952877763674276) (lf 1144021518340046878) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 128106595147973) (lf 139649654702126) (lf 128106595147973) (lf 128106595147973)) (node (lf 16577781959) (lf 1130485979237498892) (lf 16577781959) (lf 16577781959))) (node (node (lf 6420178585566483398790) (lf 3506491) (lf 8560262136579375169606) (lf 6420178585566483398790)) (node (lf 1499191) (lf 107215269232704) (lf 1499191) (lf 1499191)) (node (lf 16309182611) (lf 9297915704756752678942) (lf 16309182611) (lf 16309182611)) (node (lf 1957999) (lf 16846323828) (lf 1957999) (lf 1957999))) (node (node (lf 1548429) (lf 3285391) (lf 1548429) (lf 1548429)) (node (lf 417835) (lf 1135039058432458864) (lf 417835) (lf 417835)) (node (lf 123709622493385) (lf 8265105207707556298792) (lf 123709622493385) (lf 123709622493385)) (node (lf 16443662517) (lf 135249057988616) (lf 16443662517) (lf 16443662517)))) (node (node (node (lf 1204363) (lf 114852565098911132447113276) (lf 17181212708) (lf 1204363)) (node (lf 57728185999399) (lf 12885450816) (lf 57728185999399) (lf 57728185999399)) (node (lf 97926681115941660810297348) (lf 94568603549726) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1892515) (lf 9371846814931498893376) (lf 1892515) (lf 1892515))) (node (node (lf 900812293645844612) (lf 3375377) (lf 129756868477016) (lf 900812293645844612)) (node (lf 131403384971407) (lf 1144021519011135528) (lf 131403384971407) (lf 131403384971407)) (node (lf 5167996939) (lf 123157516910646) (lf 5167996939) (lf 5167996939)) (node (lf 16175145189) (lf 1130493676355878932) (lf 16175145189) (lf 16175145189))) (node (node (lf 1543675923) (lf 3211591) (lf 1153055659521900632) (lf 1543675923)) (node (lf 93696104730989123407757334) (lf 963880277192015907) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 119311307415701) (lf 1080950779504328734) (lf 119311307415701) (lf 119311307415701)) (node (lf 140203907735727) (lf 140754334285892) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 1302673) (lf 3187075) (lf 1302673) (lf 1302673)) (node (lf 8389140541) (lf 116557896908816) (lf 8389140541) (lf 8389140541)) (node (lf 1827027) (lf 9298059827641410191404) (lf 1827027) (lf 1827027)) (node (lf 69826975260759) (lf 972852292208951304) (lf 69826975260759) (lf 69826975260759)))) (node (node (node (lf 4630814725) (lf 141304358887647) (lf 11140726822) (lf 4630814725)) (node (lf 828755251310133384) (lf 15033172003) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 15503794375) (lf 100066832859176) (lf 15503794375) (lf 15503794375)) (node (lf 7852564549) (lf 9298122893429356281928) (lf 7852564549) (lf 7852564549))) (node (node (lf 42334217674757) (lf 3522847) (lf 891813886658396216) (lf 42334217674757)) (node (lf 16308920467) (lf 1080971124496269356) (lf 16308920467) (lf 16308920467)) (node (lf 16040681671) (lf 131954818023496) (lf 16040681671) (lf 16040681671)) (node (lf 15906726059) (lf 1130533258909286422) (lf 15906726059) (lf 15906726059))) (node (node (lf 117110136283283) (lf 3424597) (lf 117110136283283) (lf 117110136283283)) (node (lf 9076653869361651925142) (lf 131952334995532) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 65426780905495) (lf 7895981175048344272936) (lf 65426780905495) (lf 65426780905495)) (node (lf 1657386792662171728) (lf 140751984590875) (lf 1657386792662171728) (lf 1657386792662171728))) (node (node (lf 1368227) (lf 123156241842243) (lf 1368227) (lf 1368227)) (node (lf 4362592303) (lf 7379454313390888255504) (lf 4362592303) (lf 4362592303)) (node (lf 1843421) (lf 8265006131814288850990) (lf 1843421) (lf 1843421)) (node (lf 16577781943) (lf 17181016076) (lf 16577781943) (lf 16577781943)))) (node (node (node (lf 4764803079) (lf 17249050865) (lf 972868784883367974) (lf 4764803079)) (node (lf 15772016811) (lf 783713201077731358) (lf 15772016811) (lf 15772016811)) (node (lf 57730333745223) (lf 116559775957036) (lf 57730333745223) (lf 57730333745223)) (node (lf 7986815079) (lf 9298240000213807661152) (lf 7986815079) (lf 7986815079))) (node (node (lf 9961376916589078724614) (lf 3506477) (lf 1044942872669454404) (lf 9961376916589078724614)) (node (lf 134702322573477) (lf 98966985867316) (lf 134702322573477) (lf 134702322573477)) (node (lf 62128917192781) (lf 138552827412566) (lf 62128917192781) (lf 62128917192781)) (node (lf 59930162339885) (lf 1130511269750145062) (lf 59930162339885) (lf 59930162339885))) (node (node (lf 118209782145171) (lf 3473761) (lf 118209782145171) (lf 118209782145171)) (node (lf 12953526455) (lf 1144030862041055299) (lf 12953526455) (lf 12953526455)) (node (lf 9076798002144061571222) (lf 7896071247040891846696) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 16577896691) (lf 7969732104954111623176) (lf 16577896691) (lf 16577896691))) (node (node (lf 125905692565637) (lf 954870333050617872) (lf 125905692565637) (lf 125905692565637)) (node (lf 12819226783) (lf 7822203192758487072784) (lf 12819226783) (lf 12819226783)) (node (lf 14967038111) (lf 9371954891426951331886) (lf 14967038111) (lf 14967038111)) (node (lf 17249001657) (lf 118757188632596) (lf 17249001657) (lf 17249001657))))) (node (node (node (node (lf 286739) (lf 2056315) (lf 7969741127546529169444) (lf 286739)) (node (lf 127005875364007) (lf 11678277678) (lf 127005875364007) (lf 127005875364007)) (node (lf 614467) (lf 9371846788543219826704) (lf 614467) (lf 614467)) (node (lf 942183) (lf 9298167918430513791028) (lf 942183) (lf 942183))) (node (node (lf 40133315338247) (lf 3449251) (lf 17181474884) (lf 40133315338247)) (node (lf 1062952877763625100) (lf 819747502097350696) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 128106595147913) (lf 12080218164) (lf 128106595147913) (lf 128106595147913)) (node (lf 1908841) (lf 137998105182220) (lf 1908841) (lf 1908841))) (node (node (lf 44531361898505) (lf 3408193) (lf 1062968266563715152) (lf 44531361898505)) (node (lf 31339772698647) (lf 1008911876090257472) (lf 31339772698647) (lf 31339772698647)) (node (lf 64327135158341) (lf 783713201681711134) (lf 64327135158341) (lf 64327135158341)) (node (lf 62129856897071) (lf 138001057972280) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 1302559) (lf 3482023) (lf 1302559) (lf 1302559)) (node (lf 1548459) (lf 1144046259834699888) (lf 1548459) (lf 1548459)) (node (lf 1008925627905638600) (lf 7379481350381815316524) (lf 1008925627905638600) (lf 1008925627905638600)) (node (lf 16980549861) (lf 8560117987306438590472) (lf 16980549861) (lf 16980549861)))) (node (node (node (lf 1597587) (lf 9445872513900345131228) (lf 7305793448880598712356) (lf 1597587)) (node (lf 57727112224777) (lf 13423370312) (lf 57727112224777) (lf 57727112224777)) (node (lf 125908377182341) (lf 105563719991326) (lf 125908377182341) (lf 125908377182341)) (node (lf 1990851) (lf 1144019866924712000) (lf 1990851) (lf 1990851))) (node (node (lf 2885804043) (lf 3522833) (lf 17181638744) (lf 2885804043)) (node (lf 1071961176664260774) (lf 864785697394393132) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 15772246155) (lf 109964048269376) (lf 15772246155) (lf 15772246155)) (node (lf 128108474212521) (lf 1130512368053829652) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 12013707411) (lf 3457353) (lf 12013707411) (lf 12013707411)) (node (lf 105015777091735) (lf 1080973874818842696) (lf 105015777091735) (lf 105015777091735)) (node (lf 9003002018649834406084) (lf 9371900839435329765406) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 16040943791) (lf 1130533262130511942) (lf 16040943791) (lf 16040943791))) (node (node (lf 15100797073) (lf 3416479) (lf 15100797073) (lf 15100797073)) (node (lf 12953559221) (lf 138548129792016) (lf 12953559221) (lf 12953559221)) (node (lf 2056403) (lf 8855401020266358947884) (lf 2056403) (lf 2056403)) (node (lf 69826975031351) (lf 1153040260990173192) (lf 69826975031351) (lf 69826975031351)))) (node (node (node (lf 13221568645) (lf 9445881521099733975230) (lf 130853024677926) (lf 13221568645)) (node (lf 1044936279962468488) (lf 16107044899) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 15503909063) (lf 116559507521576) (lf 15503909063) (lf 15503909063)) (node (lf 16443580645) (lf 1008922871206674508) (lf 16443580645) (lf 16443580645))) (node (node (lf 11610988683) (lf 3326245) (lf 8781623057767711047736) (lf 11610988683)) (node (lf 31339638464533) (lf 1144021519279570988) (lf 31339638464533) (lf 31339638464533)) (node (lf 14966907023) (lf 14362001484) (lf 14966907023) (lf 14966907023)) (node (lf 1941613) (lf 11006148635) (lf 1941613) (lf 1941613))) (node (node (lf 954862087049461892) (lf 3424599) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 1515577) (lf 139648916504652) (lf 1515577) (lf 1515577)) (node (lf 119311441748167) (lf 7379481348182792060968) (lf 119311441748167) (lf 119311441748167)) (node (lf 141303419363565) (lf 1130537662727225452) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 29140078370853) (lf 878288798419763216) (lf 29140078370853) (lf 29140078370853)) (node (lf 4228309023) (lf 9297915697060171284496) (lf 4228309023) (lf 4228309023)) (node (lf 1826911) (lf 7822320302841473335342) (lf 1826911) (lf 1826911)) (node (lf 135805995245751) (lf 91268994875406) (lf 135805995245751) (lf 135805995245751)))) (node (node (node (lf 2617434119) (lf 141304224686273) (lf 8560262118987189125158) (lf 2617434119)) (node (lf 59926403915789) (lf 864777994370547742) (lf 59926403915789) (lf 59926403915789)) (node (lf 57729796874309) (lf 138550008840236) (lf 57729796874309) (lf 57729796874309)) (node (lf 7449927751) (lf 138004682096667) (lf 7449927751) (lf 7449927751))) (node (node (lf 96216999387271) (lf 3506479) (lf 140750642348100) (lf 96216999387271)) (node (lf 101716973625493) (lf 1008905283517022260) (lf 101716973625493) (lf 101716973625493)) (node (lf 53331750363153) (lf 139653010145376) (lf 53331750363153) (lf 53331750363153)) (node (lf 132507057873069) (lf 1130537658029604902) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 118209782145159) (lf 3162467) (lf 118209782145159) (lf 118209782145159)) (node (lf 12416622761) (lf 1080981571400237142) (lf 12416622761) (lf 12416622761)) (node (lf 1777753) (lf 7822320299542938452008) (lf 1777753) (lf 1777753)) (node (lf 16577880243) (lf 6789149491433807593480) (lf 16577880243) (lf 16577880243))) (node (node (lf 8412490009117514285188) (lf 1080953530431176720) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1581121) (lf 6715425569931664982032) (lf 1581121) (lf 1581121)) (node (lf 1843297) (lf 7896026217641687826484) (lf 1843297) (lf 1843297)) (node (lf 17248985321) (lf 1044916484390387732) (lf 17248985321) (lf 17248985321))))) (node (node (node (node (lf 1138821) (lf 2089211) (lf 107763145932836) (lf 1138821)) (node (lf 8486285992611741450374) (lf 12080144436) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1663171) (lf 1143993478645645328) (lf 1663171) (lf 1663171)) (node (lf 1892581) (lf 900819986133090358) (lf 1892581) (lf 1892581))) (node (node (lf 92918464454791) (lf 3383707) (lf 14496235600) (lf 92918464454791)) (node (lf 61026049777679) (lf 900827139132686376) (lf 61026049777679) (lf 61026049777679)) (node (lf 1044953874296258756) (lf 131953475846196) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 13282128667113555558440) (lf 1130538755796418572) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 1225023080250851336) (lf 3522881) (lf 1099005860212703312) (lf 1225023080250851336)) (node (lf 65424633258023) (lf 1080971125838446656) (lf 65424633258023) (lf 65424633258023)) (node (lf 64327135043605) (lf 8264952079822667284510) (lf 64327135043605) (lf 64327135043605)) (node (lf 13503521126143666995246) (lf 1130512371275055172) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 10551960982613777399822) (lf 3309941) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 2056383) (lf 92368640737296) (lf 2056383) (lf 2056383)) (node (lf 1007711) (lf 810742496027377708) (lf 1007711) (lf 1007711)) (node (lf 16443547829) (lf 882780299124572168) (lf 16443547829) (lf 16443547829)))) (node (node (node (lf 1409359877) (lf 9335178535360133824700) (lf 8560262117887677497380) (lf 1409359877)) (node (lf 101716168335525) (lf 1597516) (lf 101716168335525) (lf 101716168335525)) (node (lf 8412670170696942895236) (lf 117658348077086) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1876069) (lf 9371909865326282195008) (lf 1876069) (lf 1876069))) (node (node (lf 11476787339) (lf 3277079) (lf 135255768875116) (lf 11476787339)) (node (lf 8781505959233624260750) (lf 94568939356204) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 44535388872717) (lf 123158187999296) (lf 44535388872717) (lf 44535388872717)) (node (lf 15638012073) (lf 1130538756333289492) (lf 15638012073) (lf 15638012073))) (node (node (lf 14161436819) (lf 3391821) (lf 14161436819) (lf 14161436819)) (node (lf 100617327796375) (lf 116553870311491) (lf 100617327796375) (lf 100617327796375)) (node (lf 9003002017000365523092) (lf 9298167906335885885470) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 17114718383) (lf 140754334302278) (lf 17114718383) (lf 17114718383))) (node (node (lf 15101075601) (lf 3539325) (lf 15101075601) (lf 15101075601)) (node (lf 12685058221) (lf 7084261372214724771856) (lf 12685058221) (lf 12685058221)) (node (lf 6510321749) (lf 7379508373079091216430) (lf 6510321749) (lf 6510321749)) (node (lf 13798732086115580952630) (lf 81373255860236) (lf 13798732086115580952630) (lf 13798732086115580952630)))) (node (node (node (lf 11074183301) (lf 141304359002353) (lf 7231952430489609371686) (lf 11074183301)) (node (lf 3020251147) (lf 16912769148) (lf 3020251147) (lf 3020251147)) (node (lf 1646665) (lf 138549740404776) (lf 1646665) (lf 1646665)) (node (lf 15906676933) (lf 1135024762163740748) (lf 15906676933) (lf 15906676933))) (node (node (lf 11610988677) (lf 3326247) (lf 1153055657374416952) (lf 11610988677)) (node (lf 93089501971846011145191444) (lf 900827139535339566) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 122059348295822) (lf 17046683724) (lf 122059348295822) (lf 122059348295822)) (node (lf 68726792478765) (lf 1130512369127571492) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 30238650327047) (lf 3359067) (lf 30238650327047) (lf 30238650327047)) (node (lf 35737953542185) (lf 963886881576763476) (lf 35737953542185) (lf 35737953542185)) (node (lf 135804250415255) (lf 7379508369780556333096) (lf 135804250415255) (lf 135804250415255)) (node (lf 1153054011731837160) (lf 140754334679156) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 88255274414894044026257412) (lf 864780748316999696) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 8523341855) (lf 7084324422609508073488) (lf 8523341855) (lf 8523341855)) (node (lf 8523604055) (lf 1008901980485681198) (lf 8523604055) (lf 8523604055)) (node (lf 135805189939383) (lf 127552879132686) (lf 135805189939383) (lf 135805189939383)))) (node (node (node (lf 10134560903) (lf 9482770506746634698944) (lf 108863999754296) (lf 10134560903)) (node (lf 90673421238057828838834188) (lf 107212987531294) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 57729259970569) (lf 105564793733166) (lf 57729259970569) (lf 57729259970569)) (node (lf 6912794663) (lf 1130512367248523272) (lf 6912794663) (lf 6912794663))) (node (node (lf 11745239183) (lf 3359031) (lf 1153049061109858372) (lf 11745239183)) (node (lf 134702859460773) (lf 864791194952532022) (lf 134702859460773) (lf 134702859460773)) (node (lf 1728595) (lf 6346436652957855711262) (lf 1728595) (lf 1728595)) (node (lf 139104396091565) (lf 16845930564) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 963870385950048390) (lf 3342691) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 499763) (lf 1144031961552699459) (lf 499763) (lf 499763)) (node (lf 53332287332425) (lf 9371846801737359360040) (lf 53332287332425) (lf 53332287332425)) (node (lf 68727329415253) (lf 101164197019656) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 30239724216359) (lf 1144003925214478352) (lf 30239724216359) (lf 30239724216359)) (node (lf 175926223028284) (lf 819734302119346192) (lf 175926223028284) (lf 175926223028284)) (node (lf 1585320401457348696) (lf 7822320306140008218676) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 16443580601) (lf 101165136543766) (lf 16443580601) (lf 16443580601))))) (node (node (node (node (lf 1138823) (lf 14020088513050675347548) (lf 127554355527716) (lf 1138823)) (node (lf 31338833174565) (lf 12214362166) (lf 31338833174565) (lf 31338833174565)) (node (lf 55531042086981) (lf 9298239956233342550032) (lf 55531042086981) (lf 55531042086981)) (node (lf 1876131) (lf 9298167919530025418806) (lf 1876131) (lf 1876131))) (node (node (lf 110512261111941) (lf 3326217) (lf 16375513168) (lf 110512261111941)) (node (lf 11142328850567594852366) (lf 1008913530189774888) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 1044953874296258696) (lf 109963377180726) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 132506789404873) (lf 16845488142) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 9731956873) (lf 3227973) (lf 140753326932048) (lf 9731956873)) (node (lf 93694038668630720082395158) (lf 1144021520621748288) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 102762974726246480931749908) (lf 8265006123018195828766) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 140203907735783) (lf 1130531062973005892) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 14966579351) (lf 3277175) (lf 14966579351) (lf 14966579351)) (node (lf 1126004373065187498) (lf 100065222246416) (lf 1126004373065187498) (lf 1126004373065187498)) (node (lf 1827037) (lf 8264961094718503436332) (lf 1827037) (lf 1827037)) (node (lf 139104664330421) (lf 1153029265873731592) (lf 139104664330421) (lf 139104664330421)))) (node (node (node (lf 2483134469) (lf 14093884496544902398014) (lf 1153055656032239652) (lf 2483134469)) (node (lf 128104447402121) (lf 14362001443) (lf 128104447402121) (lf 128104447402121)) (node (lf 12027736542807803314182) (lf 139648580960286) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 7047258149) (lf 1080973869248512072) (lf 7047258149) (lf 7047258149))) (node (node (lf 42332338626571) (lf 3408159) (lf 17181884534) (lf 42332338626571)) (node (lf 12148170899) (lf 1008900885470511148) (lf 12148170899) (lf 12148170899)) (node (lf 100344237589254090412032012) (lf 13422395464) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 7449960523) (lf 16845553686) (lf 7449960523) (lf 7449960523))) (node (node (lf 46732801122309) (lf 3539277) (lf 46732801122309) (lf 46732801122309)) (node (lf 135802505322663) (lf 117660831105100) (lf 135802505322663) (lf 135802505322663)) (node (lf 65426915254343) (lf 6715389554328785485864) (lf 65426915254343) (lf 65426915254343)) (node (lf 62129856946257) (lf 138005084799056) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 319523) (lf 3441023) (lf 319523) (lf 319523)) (node (lf 16980091053) (lf 9371657637358869921808) (lf 16980091053) (lf 16980091053)) (node (lf 8389369941) (lf 9371765740242601426990) (lf 8389369941) (lf 8389369941)) (node (lf 17114783975) (lf 9395896332) (lf 17114783975) (lf 17114783975)))) (node (node (node (lf 1105927) (lf 17249067233) (lf 7305793449980110340134) (lf 1105927)) (node (lf 11745468587) (lf 17046683715) (lf 11745468587) (lf 11745468587)) (node (lf 40136939708425) (lf 100067101294636) (lf 40136939708425) (lf 40136939708425)) (node (lf 15369543845) (lf 9371909876321398472788) (lf 15369543845) (lf 15369543845))) (node (node (lf 17043571204103) (lf 3375405) (lf 9002902928456405270596) (lf 17043571204103)) (node (lf 101716973740197) (lf 1008901984982138926) (lf 101716973740197) (lf 101716973740197)) (node (lf 1071978770662473870) (lf 138552693194836) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 68727060930637) (lf 140754334023716) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 10256777044238822162438) (lf 3318163) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 106115288719541) (lf 1080980466318344259) (lf 106115288719541) (lf 106115288719541)) (node (lf 135804653068487) (lf 8855256902879259574312) (lf 135804653068487) (lf 135804653068487)) (node (lf 140753663525096) (lf 81372987424776) (lf 140753663525096) (lf 140753663525096))) (node (node (lf 99517145063557) (lf 89619861962768) (lf 99517145063557) (lf 99517145063557)) (node (lf 17114341567) (lf 9371720687753653223440) (lf 17114341567) (lf 17114341567)) (node (lf 1843423) (lf 9298122879135705120814) (lf 1843423) (lf 1843423)) (node (lf 16577896665) (lf 972855590743834638) (lf 16577896665) (lf 16577896665)))) (node (node (node (lf 11208351879) (lf 3227907) (lf 129754720993336) (lf 11208351879)) (node (lf 130303739125901) (lf 1008913529518686238) (lf 130303739125901) (lf 130303739125901)) (node (lf 57730333745161) (lf 117659421818926) (lf 57730333745161) (lf 57730333745161)) (node (lf 15638257831) (lf 1130533257969762312) (lf 15638257831) (lf 15638257831))) (node (node (lf 96217938911367) (lf 3277113) (lf 1044943972181082182) (lf 96217938911367)) (node (lf 9002857885867424759956) (lf 1080963977066709046) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 16309199059) (lf 7379454321087469649950) (lf 16309199059) (lf 16309199059)) (node (lf 1080994218402152620) (lf 16846225512) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 221203) (lf 3342697) (lf 221203) (lf 221203)) (node (lf 516147) (lf 1080987068958376032) (lf 516147) (lf 516147)) (node (lf 14564384981) (lf 1134999473396219944) (lf 14564384981) (lf 14564384981)) (node (lf 68727329169461) (lf 118756383326216) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 88859811120685952352403462) (lf 13087522846) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 141300197744825) (lf 864770298393133072) (lf 141300197744825) (lf 141300197744825)) (node (lf 15101321433) (lf 9298059832039456702516) (lf 15101321433) (lf 15101321433)) (node (lf 17248755897) (lf 135249997512726) (lf 17248755897) (lf 17248755897)))))) (node (node (node (node (node (lf 548869) (lf 1108019664322756792) (lf 1153040261929697302) (lf 548869)) (node (lf 127005875314855) (lf 11544059948) (lf 127005875314855) (lf 127005875314855)) (node (lf 1153027620231151800) (lf 9371810759746200797200) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1153045214564942040) (lf 1135006070465986612) (lf 1153045214564942040) (lf 1153045214564942040))) (node (node (lf 7305658333200028598407) (lf 3326211) (lf 118760409858116) (lf 7305658333200028598407)) (node (lf 1062944631225090188) (lf 774711505823563816) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 110514274869385) (lf 100067638165556) (lf 110514274869385) (lf 110514274869385)) (node (lf 16577781927) (lf 1130494775330652172) (lf 16577781927) (lf 16577781927))) (node (node (lf 1187857) (lf 3522875) (lf 1153040265150922822) (lf 1187857)) (node (lf 31339772796967) (lf 954868685058244672) (lf 31339772796967) (lf 31339772796967)) (node (lf 8929188018558074372242) (lf 9371702681051725103134) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 69826572574827) (lf 16846340214) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 1810573) (lf 3375473) (lf 1810573) (lf 1810573)) (node (lf 94905178124558540946620442) (lf 1135039055815114819) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 15101272277) (lf 9371909852132142661672) (lf 15101272277) (lf 15101272277)) (node (lf 139104664576213) (lf 17180983304) (lf 139104664576213) (lf 139104664576213)))) (node (node (node (lf 1335435) (lf 141304224719085) (lf 7231952429390097743908) (lf 1335435)) (node (lf 57727112241161) (lf 13087801408) (lf 57727112241161) (lf 57727112241161)) (node (lf 125908377215173) (lf 95668115193886) (lf 125908377215173) (lf 125908377215173)) (node (lf 1990891) (lf 954868679756578880) (lf 1990891) (lf 1990891))) (node (node (lf 900812294115631238) (lf 3408145) (lf 130856380121176) (lf 900812294115631238)) (node (lf 105015105872015) (lf 783720904101576748) (lf 105015105872015) (lf 105015105872015)) (node (lf 12175328511995280900106) (lf 131953610063926) (lf 12175328511995280900106) (lf 12175328511995280900106)) (node (lf 132506789388457) (lf 1130494775867523092) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 5570224147) (lf 3260743) (lf 1153055660864077932) (lf 5570224147)) (node (lf 93696104730988573316399126) (lf 963880277192015939) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 134704738771093) (lf 1144001175227039774) (lf 134704738771093) (lf 134704738771093)) (node (lf 16175194287) (lf 138001997496390) (lf 16175194287) (lf 16175194287))) (node (node (lf 1581215) (lf 3219847) (lf 1581215) (lf 1581215)) (node (lf 4094074925) (lf 117657408552976) (lf 4094074925) (lf 4094074925)) (node (lf 1827019) (lf 9371846803936382615596) (lf 1827019) (lf 1827019)) (node (lf 69826975260727) (lf 1044909887320621064) (lf 69826975260727) (lf 69826975260727)))) (node (node (node (lf 9463472261) (lf 141304358887615) (lf 118758396592166) (lf 9463472261)) (node (lf 1044936279962468516) (lf 15033720928) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 13490512007) (lf 105564391079976) (lf 13490512007) (lf 13490512007)) (node (lf 7852564517) (lf 9371909869724328706120) (lf 7852564517) (lf 7852564517))) (node (node (lf 9887652990688889487364) (lf 3195173) (lf 1153030368606601272) (lf 9887652990688889487364)) (node (lf 8929043885775664726162) (lf 1135001675037114412) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 13624729743) (lf 138551887888456) (lf 13624729743) (lf 13624729743)) (node (lf 16040943819) (lf 1130537656955863062) (lf 16040943819) (lf 16040943819))) (node (node (lf 12147925125) (lf 3473749) (lf 12147925125) (lf 12147925125)) (node (lf 9076626847213796245654) (lf 131954482479180) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 103367511432038939215151174) (lf 8264916056523206393896) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 1657386792662138960) (lf 140754334449752) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 1400995) (lf 10939924496) (lf 1400995) (lf 1400995)) (node (lf 4362592287) (lf 756683907336044560) (lf 4362592287) (lf 4362592287)) (node (lf 16980353237) (lf 9298023799943902789678) (lf 16980353237) (lf 16980353237)) (node (lf 16577650871) (lf 1153022669072302092) (lf 16577650871) (lf 16577650871)))) (node (node (node (lf 1543626759) (lf 17249050849) (lf 1044926379995037734) (lf 1543626759)) (node (lf 8633859947400709554314) (lf 878297595452440606) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 48933166964745) (lf 117659287601196) (lf 48933166964745) (lf 48933166964745)) (node (lf 7047274567) (lf 9372026976508780085344) (lf 7047274567) (lf 7047274567))) (node (node (lf 9961448974183116652550) (lf 3522861) (lf 1062957271447371844) (lf 9961448974183116652550)) (node (lf 134702322573461) (lf 954862087988478004) (lf 134702322573461) (lf 134702322573461)) (node (lf 53331750395921) (lf 139652339056726) (lf 53331750395921) (lf 53331750395921)) (node (lf 68726792233005) (lf 1130512369261789222) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 100615985488007) (lf 3490145) (lf 100615985488007) (lf 100615985488007)) (node (lf 12416639145) (lf 1008923975214694486) (lf 12416639145) (lf 12416639145)) (node (lf 9076770979996205891734) (lf 9298023796645367906344) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 16443662547) (lf 8560027915313891016712) (lf 16443662547) (lf 16443662547))) (node (node (lf 125906229436549) (lf 963849490866397200) (lf 125906229436549) (lf 125906229436549)) (node (lf 17114325167) (lf 8855220860888101011472) (lf 17114325167) (lf 17114325167)) (node (lf 2089183) (lf 9372026949020989390894) (lf 2089183) (lf 2089183)) (node (lf 16577798361) (lf 129752305074196) (lf 16577798361) (lf 16577798361))))) (node (node (node (node (lf 548883) (lf 1024123) (lf 8560036937906308562980) (lf 548883)) (node (lf 127005338427527) (lf 11677491246) (lf 127005338427527) (lf 127005338427527)) (node (lf 680003) (lf 954842291477512208) (lf 680003) (lf 680003)) (node (lf 843843) (lf 9371954894725486215220) (lf 843843) (lf 843843))) (node (node (lf 40134926016521) (lf 3482023) (lf 13288210502) (lf 40134926016521)) (node (lf 1433647) (lf 864783498371137576) (lf 1433647) (lf 1433647)) (node (lf 128107668906181) (lf 116560312827956) (lf 128107668906181) (lf 128107668906181)) (node (lf 62129453998121) (lf 1130531059214909452) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 44531361882121) (lf 3440961) (lf 1071975465952673872) (lf 44531361882121)) (node (lf 65424767508519) (lf 1008913531800387648) (lf 65424767508519) (lf 65424767508519)) (node (lf 64327403610181) (lf 8855220868584682405918) (lf 64327403610181) (lf 64327403610181)) (node (lf 69826572574767) (lf 1130533261190987832) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 10551816850382935736334) (lf 3195253) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 2056381) (lf 1144052854756982908) (lf 2056381) (lf 2056381)) (node (lf 778333) (lf 8264925065921484406828) (lf 778333) (lf 778333)) (node (lf 16980549845) (lf 9002839845076273135624) (lf 16980549845) (lf 16980549845)))) (node (node (node (lf 7158066364012550996100) (lf 9445872513900345131196) (lf 7969876235535350530084) (lf 7158066364012550996100)) (node (lf 57728185999369) (lf 622627) (lf 57728185999369) (lf 57728185999369)) (node (lf 1026937276696404162) (lf 109961766567966) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 1990819) (lf 8265096213702441074752) (lf 1990819) (lf 1990819))) (node (node (lf 5033287691) (lf 3424531) (lf 129757942218856) (lf 5033287691)) (node (lf 1071952929991475342) (lf 878307491996762156) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 59928820162635) (lf 12885524544) (lf 59928820162635) (lf 59928820162635)) (node (lf 16175145161) (lf 137998642053140) (lf 16175145161) (lf 16175145161))) (node (node (lf 14161191059) (lf 3244363) (lf 14161191059) (lf 14161191059)) (node (lf 101717107859607) (lf 1135017070347386952) (lf 101717107859607) (lf 101717107859607)) (node (lf 8117540287063797563540) (lf 9298122870339612098590) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 17114718439) (lf 1130537660177088582) (lf 17114718439) (lf 17114718439))) (node (node (lf 1581201) (lf 3441021) (lf 1581201) (lf 1581201)) (node (lf 12953559213) (lf 139647641436176) (lf 12953559213) (lf 12953559213)) (node (lf 2056395) (lf 8855446056262632734764) (lf 2056395) (lf 2056395)) (node (lf 13798732086116386390070) (lf 1153049057083326472) (lf 13798732086116386390070) (lf 13798732086116386390070)))) (node (node (node (lf 10000375941) (lf 9445881521099197104318) (lf 134151559610406) (lf 10000375941)) (node (lf 1044936279962452104) (lf 16107462768) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 14430036103) (lf 117659019165736) (lf 14430036103) (lf 14430036103)) (node (lf 15638241477) (lf 1080980466318344268) (lf 15638241477) (lf 15638241477))) (node (node (lf 9731940485) (lf 3162407) (lf 1153040264211398712) (lf 9731940485)) (node (lf 64325255864357) (lf 819750800632234030) (lf 64325255864357) (lf 64325255864357)) (node (lf 16040648847) (lf 15033172044) (lf 16040648847) (lf 16040648847)) (node (lf 68727060930667) (lf 11006861348) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 1237015) (lf 3539287) (lf 1237015) (lf 1237015)) (node (lf 35737953558581) (lf 139646433067075) (lf 35737953558581) (lf 35737953558581)) (node (lf 122610110881991) (lf 783718699239850024) (lf 122610110881991) (lf 122610110881991)) (node (lf 141303419363561) (lf 140754334613612) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 55528894341157) (lf 878297594512916496) (lf 55528894341157) (lf 55528894341157)) (node (lf 8523341879) (lf 9371702673355143708688) (lf 8523341879) (lf 8523341879)) (node (lf 6510338135) (lf 8855337970971087274030) (lf 6510338135) (lf 6510338135)) (node (lf 140204310323415) (lf 101164599672846) (lf 140204310323415) (lf 140204310323415)))) (node (node (node (lf 4764917767) (lf 17248952545) (lf 1153040263003439142) (lf 4764917767)) (node (lf 11068532865973856059428) (lf 878307491057238046) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 44535120437257) (lf 139649520484396) (lf 44535120437257) (lf 44535120437257)) (node (lf 7449927719) (lf 138005084799003) (lf 7449927719) (lf 7449927719))) (node (node (lf 9731956871) (lf 3375413) (lf 8560262135479863541828) (lf 9731956871)) (node (lf 134702591025317) (lf 1080962877555081268) (lf 134702591025317) (lf 134702591025317)) (node (lf 62127843385361) (lf 138554572243056) (lf 62127843385361) (lf 62127843385361)) (node (lf 139104127639725) (lf 1130538757541249062) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 819742003734659206) (lf 3195235) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 12953526441) (lf 1135024764781297750) (lf 12953526441) (lf 12953526441)) (node (lf 53332287348821) (lf 7896107275837910876200) (lf 53332287348821) (lf 53332287348821)) (node (lf 16309182643) (lf 7969741112153366380552) (lf 16309182643) (lf 16309182643))) (node (node (lf 8412526037914533249156) (lf 1080943082922860560) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1441187619047702584) (lf 7084360451406527102992) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 53332690018385) (lf 7379562419573154644020) (lf 53332690018385) (lf 53332690018385)) (node (lf 17248985305) (lf 140747421122580) (lf 17248985305) (lf 17248985305))))) (node (node (node (node (lf 1204357) (lf 2056435) (lf 108862657576996) (lf 1204357)) (node (lf 8486322021408760414342) (lf 13087703092) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 1728707) (lf 9298113855443775946768) (lf 1728707) (lf 1728707)) (node (lf 1925349) (lf 1008906378532192310) (lf 1925349) (lf 1925349))) (node (node (lf 110510650499207) (lf 3178761) (lf 15570108496) (lf 110510650499207)) (node (lf 11142112669538808283150) (lf 107213658619944) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 972888033719779464) (lf 138550545711156) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 13282160193960348811304) (lf 140754333827084) (lf 13282160193960348811304) (lf 13282160193960348811304))) (node (node (lf 1225023080250834952) (lf 3547567) (lf 1108013059601662032) (lf 1225023080250834952)) (node (lf 65424633258007) (lf 1135012670153392192) (lf 65424633258007) (lf 65424633258007)) (node (lf 102762974726248130400632900) (lf 8855247890182446678046) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 140203907735787) (lf 107757508788251) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 86441664369572064459407374) (lf 3342709) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 1466539) (lf 94567664025616) (lf 1466539) (lf 1466539)) (node (lf 778267) (lf 7822230229749414133804) (lf 778267) (lf 778267)) (node (lf 16443416757) (lf 7969876220142187741192) (lf 16443416757) (lf 16443416757)))) (node (node (node (lf 2483101701) (lf 2089087) (lf 1153040262869221412) (lf 2483101701)) (node (lf 92919941079177) (lf 14228414548) (lf 92919941079177) (lf 92919941079177)) (node (lf 1026937276495052932) (lf 123155906297886) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 7315726437) (lf 8855446067257749012544) (lf 7315726437) (lf 7315726437))) (node (node (lf 13624270987) (lf 3293463) (lf 17181802604) (lf 13624270987)) (node (lf 1466419) (lf 107213927055404) (lf 1466419) (lf 1466419)) (node (lf 59928820162573) (lf 131954281152576) (lf 59928820162573) (lf 59928820162573)) (node (lf 8855486620552901755048) (lf 140754333892628) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 945853788350218387) (lf 3440973) (lf 945853788350218387) (lf 945853788350218387)) (node (lf 135801968418983) (lf 116561319460940) (lf 135801968418983) (lf 135801968418983)) (node (lf 9003002018649834291348) (lf 9371954882630858309662) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 9372026984762366017710) (lf 138003205521488) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 123158188507280) (lf 3359103) (lf 123158188507280) (lf 123158188507280)) (node (lf 1548469) (lf 7822131135164449013776) (lf 1548469) (lf 1548469)) (node (lf 6510321741) (lf 7084369475098456277038) (lf 6510321741) (lf 6510321741)) (node (lf 17114783987) (lf 90169349013516) (lf 17114783987) (lf 17114783987)))) (node (node (node (lf 13221666949) (lf 141304359002337) (lf 8560118003799113007142) (lf 13221666949)) (node (lf 3154468875) (lf 16912449603) (lf 3154468875) (lf 3154468875)) (node (lf 44535120453701) (lf 139649252048936) (lf 44535120453701) (lf 44535120453701)) (node (lf 15906676901) (lf 1080987063388209228) (lf 15906676901) (lf 15906676901))) (node (node (lf 774698310208405636) (lf 3457321) (lf 891820483728162884) (lf 774698310208405636)) (node (lf 93091568025198314593337380) (lf 95662612439086) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 130855441318030) (lf 117661971955796) (lf 130855441318030) (lf 130855441318030)) (node (lf 59930564993069) (lf 1130534359360454692) (lf 59930564993069) (lf 59930564993069))) (node (node (lf 47832447049751) (lf 3391835) (lf 47832447049751) (lf 47832447049751)) (node (lf 11511056563710617616424) (lf 1008922871206674499) (lf 11511056563710617616424) (lf 11511056563710617616424)) (node (lf 135804116164807) (lf 7084369471799921393704) (lf 135804116164807) (lf 135804116164807)) (node (lf 132507124990184) (lf 76974940848136) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 99517413531813) (lf 864770297789153296) (lf 99517413531813) (lf 99517413531813)) (node (lf 12953575607) (lf 774698305845559312) (lf 12953575607) (lf 12953575607)) (node (lf 6376054815) (lf 1080959575597350958) (lf 6376054815) (lf 6376054815)) (node (lf 9372058511608756486326) (lf 129751902421006) (lf 9372058511608756486326) (lf 9372058511608756486326)))) (node (node (node (lf 11208302727) (lf 3187075) (lf 12348686392) (lf 11208302727)) (node (lf 11068532865973856010252) (lf 963857187447791646) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 57730333810761) (lf 109962840309806) (lf 57730333810761) (lf 57730333810761)) (node (lf 16040927463) (lf 137997836746760) (lf 16040927463) (lf 16040927463))) (node (node (lf 96217938911371) (lf 3424567) (lf 1153051260133146692) (lf 96217938911371)) (node (lf 134702322458773) (lf 900819991971561526) (lf 134702322458773) (lf 134702322458773)) (node (lf 5839167571) (lf 6420223629252828135454) (lf 5839167571) (lf 5839167571)) (node (lf 139104127590573) (lf 16845946950) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 963870386419851398) (lf 3178857) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 499755) (lf 1144031966183538774) (lf 499755) (lf 499755)) (node (lf 1549287205854937160) (lf 954855485617045544) (lf 1549287205854937160) (lf 1549287205854937160)) (node (lf 68727329415221) (lf 107761266884616) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 88859811120685952419553314) (lf 1144021517400522768) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 175926223028280) (lf 7822239221555506102288) (lf 175926223028280) (lf 175926223028280)) (node (lf 1585320401457348688) (lf 7896107282434980642868) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 16443449529) (lf 10066984982) (lf 16443449529) (lf 16443449529))))) (node (node (node (node (lf 1204359) (lf 14020088513050675347516) (lf 129753378816036) (lf 1204359)) (node (lf 22542605918217) (lf 13087719478) (lf 22542605918217) (lf 22542605918217)) (node (lf 46734412128261) (lf 9372026932528314974224) (lf 46734412128261) (lf 46734412128261)) (node (lf 1925351) (lf 9371954895824997842998) (lf 1925351) (lf 1925351))) (node (node (lf 110512261177481) (lf 3178765) (lf 16509747280) (lf 110512261177481)) (node (lf 11142328850567594819598) (lf 1080956280485314600) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 1044953874296242312) (lf 12214435894) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 15638257865) (lf 137998239399950) (lf 15638257865) (lf 15638257865))) (node (node (lf 9731940489) (lf 3293509) (lf 140753863868496) (lf 9731940489)) (node (lf 93696104730989123407855654) (lf 109964249628744) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 117112149942421) (lf 9298023791147809767454) (lf 117112149942421) (lf 117112149942421)) (node (lf 16175194343) (lf 1130538759554515012) (lf 16175194343) (lf 16175194343))) (node (node (lf 12819095695) (lf 3309943) (lf 12819095695) (lf 12819095695)) (node (lf 1548349) (lf 105562780467216) (lf 1548349) (lf 1548349)) (node (lf 1810643) (lf 9297978762848117375020) (lf 1810643) (lf 1810643)) (node (lf 134705544077493) (lf 891787498379329544) (lf 134705544077493) (lf 134705544077493)))) (node (node (node (lf 4630618117) (lf 14093884496544365527102) (lf 101166210285606) (lf 4630618117)) (node (lf 101716168319113) (lf 14362632278) (lf 101716168319113) (lf 101716168319113)) (node (lf 98531217821732469624815622) (lf 94569274638376) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7852630117) (lf 1135017065582264392) (lf 7852630117) (lf 7852630117))) (node (node (lf 24740152582149) (lf 3440927) (lf 7305793459875714990136) (lf 24740152582149)) (node (lf 16308936883) (lf 1008913530458210348) (lf 16308936883) (lf 16308936883)) (node (lf 100344827885064449117683724) (lf 116561655005256) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 7449960491) (lf 1130504671606538262) (lf 7449960491) (lf 7449960491))) (node (node (lf 1243022085866012676) (lf 3244369) (lf 1243022085866012676) (lf 1243022085866012676)) (node (lf 135801968320663) (lf 123156241842252) (lf 135801968320663) (lf 135801968320663)) (node (lf 48934106488855) (lf 7084324435803647606824) (lf 48934106488855) (lf 48934106488855)) (node (lf 62129856913489) (lf 138005219033168) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 352291) (lf 3473791) (lf 352291) (lf 352291)) (node (lf 2072765) (lf 6346436645261274316816) (lf 2072765) (lf 2072765)) (node (lf 8389369933) (lf 7379562416274619760686) (lf 8389369933) (lf 8389369933)) (node (lf 17114783959) (lf 118756651761676) (lf 17114783959) (lf 17114783959)))) (node (node (node (lf 1006706695) (lf 17249067201) (lf 882796791798988838) (lf 1006706695)) (node (lf 11611234443) (lf 17047249022) (lf 11611234443) (lf 11611234443)) (node (lf 48933703852103) (lf 105564659515436) (lf 48933703852103) (lf 48933703852103)) (node (lf 9003074085041038983332) (lf 8855446078252865290324) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 25840603766799) (lf 3391789) (lf 9076689904751377694788) (lf 25840603766799)) (node (lf 101716973740181) (lf 1008913530592428078) (lf 101716973740181) (lf 101716973740181)) (node (lf 53331750395977) (lf 139652204838996) (lf 53331750395977) (lf 53331750395977)) (node (lf 68727060930605) (lf 11140382747) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 10256777044239291965446) (lf 3375457) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 101717107974313) (lf 1080980471888609364) (lf 101717107974313) (lf 101717107974313)) (node (lf 135804116066455) (lf 9371765736944066543656) (lf 135804116066455) (lf 135804116066455)) (node (lf 1990771) (lf 6125057697579801018376) (lf 1990771) (lf 1990771))) (node (node (lf 125906229469349) (lf 79169938022416) (lf 125906229469349) (lf 125906229469349)) (node (lf 12819292335) (lf 7084333429808762830864) (lf 12819292335) (lf 12819292335)) (node (lf 17114603743) (lf 9371909855430677545006) (lf 17114603743) (lf 17114603743)) (node (lf 16577896633) (lf 140747018469390) (lf 16577896633) (lf 16577896633)))) (node (node (node (lf 13355835527) (lf 3260675) (lf 134152767569976) (lf 13355835527)) (node (lf 130304812884133) (lf 1080950779504255006) (lf 130304812884133) (lf 130304812884133)) (node (lf 99135754527527676485877828) (lf 123156980039726) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 16577847527) (lf 1130537656016338952) (lf 16577847527) (lf 16577847527))) (node (node (lf 10671480967) (lf 3359035) (lf 1062958370958999622) (lf 10671480967)) (node (lf 9002839869819446395028) (lf 1080971125167358006) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 14295916691) (lf 756691603917439006) (lf 14295916691) (lf 14295916691)) (node (lf 1135039063399415980) (lf 15838576667) (lf 1135039063399415980) (lf 1135039063399415980))) (node (node (lf 1220749) (lf 3244397) (lf 1220749) (lf 1220749)) (node (lf 516139) (lf 1144037461594194016) (lf 516139) (lf 516139)) (node (lf 123709622509769) (lf 7896161319033439420456) (lf 123709622509769) (lf 123709622509769)) (node (lf 13724904574675183108148) (lf 127552476479496) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 100617059377319) (lf 11274616867) (lf 100617059377319) (lf 100617059377319)) (node (lf 17248559295) (lf 7822284257551779889168) (lf 17248559295) (lf 17248559295)) (node (lf 17248821471) (lf 9371846808334429126708) (lf 17248821471) (lf 17248821471)) (node (lf 15638143161) (lf 17181098006) (lf 15638143161) (lf 15638143161)))))) (node (node (node (node (node (lf 155655) (lf 1153056760108089528) (lf 91270471270436) (lf 155655)) (node (lf 127004935774343) (lf 13087637548) (lf 127004935774343) (lf 127004935774343)) (node (lf 565315) (lf 900799095412162576) (lf 565315) (lf 565315)) (node (lf 843877) (lf 8265105214304626065460) (lf 843877) (lf 843877))) (node (node (lf 1122313) (lf 3350935) (lf 129755526299716) (lf 1122313)) (node (lf 1062952877763674252) (lf 878296496611885096) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 128107668906183) (lf 105565196386356) (lf 128107668906183) (lf 128107668906183)) (node (lf 15503777959) (lf 16845471756) (lf 15503777959) (lf 15503777959))) (node (node (lf 9346855575561) (lf 3350935) (lf 1153049061244076102) (lf 9346855575561)) (node (lf 65424767508531) (lf 963875879145463872) (lf 65424767508531) (lf 65424767508531)) (node (lf 1744981) (lf 7084324430306089467934) (lf 1744981) (lf 1744981)) (node (lf 62129856929839) (lf 2097403) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 1810621) (lf 3408241) (lf 1810621) (lf 1810621)) (node (lf 1564861) (lf 1135039060579942512) (lf 1564861) (lf 1564861)) (node (lf 14564368585) (lf 8855446054063609479208) (lf 14564368585) (lf 14564368585)) (node (lf 139104664576181) (lf 7231952413996934955016) (lf 139104664576181) (lf 139104664576181)))) (node (node (node (lf 1597579) (lf 141304224653533) (lf 8560118002699601379364) (lf 1597579)) (node (lf 31338833158153) (lf 13423108168) (lf 31338833158153) (lf 31338833158153)) (node (lf 117111478853765) (lf 98966650126366) (lf 117111478853765) (lf 117111478853765)) (node (lf 1925315) (lf 1008911876090331200) (lf 1925315) (lf 1925315))) (node (node (lf 900812294115631236) (lf 3457297) (lf 134154915053656) (lf 900812294115631236)) (node (lf 131403384938639) (lf 810742501865848876) (lf 131403384938639) (lf 131403384938639)) (node (lf 1925323) (lf 138550679928886) (lf 1925323) (lf 1925323)) (node (lf 15638241481) (lf 16845537300) (lf 15638241481) (lf 15638241481))) (node (node (lf 82814444134824463330082835) (lf 3293511) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 101717107957927) (lf 963880284506996808) (lf 101717107957927) (lf 101717107957927)) (node (lf 121510330671253) (lf 8855392005370522796062) (lf 121510330671253) (lf 121510330671253)) (node (lf 17114718443) (lf 1130522267014070342) (lf 17114718443) (lf 17114718443))) (node (node (lf 1843359) (lf 3375485) (lf 1843359) (lf 1843359)) (node (lf 8389107765) (lf 123154966773776) (lf 8389107765) (lf 8389107765)) (node (lf 2056415) (lf 1008900880974053420) (lf 2056415) (lf 2056415)) (node (lf 69826975162455) (lf 140746615816200) (lf 69826975162455) (lf 69826975162455)))) (node (node (node (lf 10000343173) (lf 9445881521099734106334) (lf 127554489745446) (lf 10000343173)) (node (lf 1044928033423917192) (lf 15033172035) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 127008023060679) (lf 109962437656616) (lf 127008023060679) (lf 127008023060679)) (node (lf 6778560549) (lf 9298239987019668127816) (lf 6778560549) (lf 6778560549))) (node (node (lf 9731940491) (lf 3260709) (lf 1044936275599687736) (lf 9731940491)) (node (lf 1482805) (lf 1135014320024813612) (lf 1482805) (lf 1482805)) (node (lf 16040681615) (lf 139651399532616) (lf 16040681615) (lf 16040681615)) (node (lf 16040943787) (lf 1130538756467507222) (lf 16040943787) (lf 16040943787))) (node (node (lf 14295408773) (lf 3359063) (lf 14295408773) (lf 14295408773)) (node (lf 9076653869361651826838) (lf 138549404860492) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 103366625961301253300994070) (lf 9371720700947792756776) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 1657386792527921232) (lf 1130533264412213352) (lf 1657386792527921232) (lf 1657386792527921232))) (node (node (lf 1466531) (lf 9664225296) (lf 1466531) (lf 1466531)) (node (lf 8523358271) (lf 7895963147455695224848) (lf 8523358271) (lf 8523358271)) (node (lf 1810645) (lf 9371810776238875213870) (lf 1810645) (lf 1810645)) (node (lf 140204310421719) (lf 972854491232206860) (lf 140204310421719) (lf 140204310421719)))) (node (node (node (lf 2617368583) (lf 17249050817) (lf 1107976775717748774) (lf 2617368583)) (node (lf 1417261) (lf 819744752982736926) (lf 1417261) (lf 1417261)) (node (lf 57729259986953) (lf 123156845821996) (lf 57729259986953) (lf 57729259986953)) (node (lf 7047274535) (lf 9372081019704308629600) (lf 7047274535) (lf 7047274535))) (node (node (lf 96216999387275) (lf 3359023) (lf 1098986069003206724) (lf 96216999387275)) (node (lf 103916265447589) (lf 954870335466537012) (lf 103916265447589) (lf 103916265447589)) (node (lf 62127843418129) (lf 131956428636256) (lf 62127843418129) (lf 62127843418129)) (node (lf 110016382146554406048989228) (lf 137999850012710) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 118208171532423) (lf 3514795) (lf 118208171532423) (lf 118208171532423)) (node (lf 106115288703145) (lf 1008923970718318659) (lf 106115288703145) (lf 106115288703145)) (node (lf 9076798002144061472918) (lf 9371810772940340330536) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 16443662515) (lf 1153011673687425032) (lf 16443662515) (lf 16443662515))) (node (node (lf 6641602578041397330052) (lf 963877532305375248) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 17114325151) (lf 9297942718657935556624) (lf 17114325151) (lf 17114325151)) (node (lf 1826975) (lf 7379517383576880857140) (lf 1826975) (lf 1826975)) (node (lf 16577798329) (lf 17181081620) (lf 16577798329) (lf 16577798329))))) (node (node (node (node (lf 77978150488493595035746308) (lf 1040507) (lf 1153012775078117412) (lf 77978150488493595035746308)) (node (lf 6715398561535624495238) (lf 13087653934) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 1614019) (lf 1080943082922934288) (lf 1614019) (lf 1614019)) (node (lf 942147) (lf 9298239976024551850036) (lf 942147) (lf 942147))) (node (node (lf 79791760605864921497911300) (lf 3514795) (lf 118760544075846) (lf 79791760605864921497911300)) (node (lf 61026049810471) (lf 878307491728326696) (lf 61026049810471) (lf 61026049810471)) (node (lf 119310502109321) (lf 117659824472116) (lf 119310502109321) (lf 119310502109321)) (node (lf 13282160193960349040712) (lf 1130533258238197772) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 1224988445433233416) (lf 3473729) (lf 140751984590928) (lf 1224988445433233416)) (node (lf 65424767508503) (lf 1080969474624847936) (lf 65424767508503) (lf 65424767508503)) (node (lf 48933972254741) (lf 9371729702649489375262) (lf 48933972254741) (lf 48933972254741)) (node (lf 69826438324271) (lf 1130537659237564472) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 10551960965571011592206) (lf 3228021) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 1564851) (lf 1144052856904466556) (lf 1564851) (lf 1564851)) (node (lf 761931) (lf 9371729710346070769708) (lf 761931) (lf 761931)) (node (lf 16980549813) (lf 1153022668803866632) (lf 16980549813) (lf 16980549813)))) (node (node (node (lf 1089541) (lf 9445872513900345000124) (lf 1153029267752779812) (lf 1089541)) (node (lf 10920940896786378440740) (lf 1335372) (lf 10920940896786378440740) (lf 10920940896786378440740)) (node (lf 954873085387358340) (lf 10603823134) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 1597603) (lf 9371900858127027437632) (lf 1597603) (lf 1597603))) (node (node (lf 9597722763) (lf 3277077) (lf 17181769832) (lf 9597722763)) (node (lf 1071961176664260750) (lf 900814494413422636) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 42336231399437) (lf 116561118134336) (lf 42336231399437) (lf 42336231399437)) (node (lf 16175145129) (lf 1130533258775068692) (lf 16175145129) (lf 16175145129))) (node (node (lf 12013723795) (lf 3293515) (lf 12013723795) (lf 12013723795)) (node (lf 135802102669479) (lf 1144024264971190339) (lf 135802102669479) (lf 135802102669479)) (node (lf 9003002018649834406036) (lf 9371909846634584522782) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 140203773452463) (lf 1130538759688732742) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 1843345) (lf 3473789) (lf 1843345) (lf 1843345)) (node (lf 1581245) (lf 6420178585559972954128) (lf 1581245) (lf 1581245)) (node (lf 1126021967398977738) (lf 9371954890327439704108) (lf 1126021967398977738) (lf 1126021967398977738)) (node (lf 13798732086116386258998) (lf 1153055654153191432) (lf 13798732086116386258998) (lf 13798732086116386258998)))) (node (node (node (lf 11074117765) (lf 9408965512754617893054) (lf 135251071254566) (lf 11074117765)) (node (lf 1400875) (lf 16107044931) (lf 1400875) (lf 1400875)) (node (lf 127008023044231) (lf 123156577386536) (lf 127008023044231) (lf 127008023044231)) (node (lf 15638241445) (lf 1135023662652096588) (lf 15638241445) (lf 15638241445))) (node (node (lf 95117487743109) (lf 3260711) (lf 1153049060304551992) (lf 95117487743109)) (node (lf 64325255864341) (lf 864786796906020910) (lf 64325255864341) (lf 64325255864341)) (node (lf 16040845455) (lf 16107044940) (lf 16040845455) (lf 16040845455)) (node (lf 62129722712141) (lf 16845668388) (lf 62129722712141) (lf 62129722712141))) (node (node (lf 30238650327059) (lf 3211609) (lf 30238650327059) (lf 30238650327059)) (node (lf 31339772813353) (lf 139651063988300) (lf 31339772813353) (lf 31339772813353)) (node (lf 135804250415303) (lf 8264925063722461151272) (lf 135804250415303) (lf 135804250415303)) (node (lf 141303419347177) (lf 1130537662861443182) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 88255274378863047984037892) (lf 810737552788455440) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 4228243487) (lf 6420241635954756255760) (lf 4228243487) (lf 4228243487)) (node (lf 8523620447) (lf 9298059828740921819182) (lf 8523620447) (lf 8523620447)) (node (lf 140204310323383) (lf 9530114062) (lf 140204310323383) (lf 140204310323383)))) (node (node (node (lf 4765048839) (lf 17248952513) (lf 1153049059096592422) (lf 4765048839)) (node (lf 11068532857727317475340) (lf 900827138461597726) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 57730333745221) (lf 98967723868206) (lf 57730333745221) (lf 57730333745221)) (node (lf 7986798663) (lf 16845438984) (lf 7986798663) (lf 7986798663))) (node (node (lf 96217938927759) (lf 3391797) (lf 9076770969544670511172) (lf 96217938927759)) (node (lf 134702591025301) (lf 1080971125033140276) (lf 134702591025301) (lf 134702591025301)) (node (lf 62128917192721) (lf 139654083887216) (lf 62128917192721) (lf 62128917192721)) (node (lf 139104396091621) (lf 140754334040102) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 963857191810515078) (lf 3228003) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 864792845495992488) (lf 1135024762163740739) (lf 864792845495992488) (lf 864792845495992488)) (node (lf 48934106603593) (lf 8855337967672552390696) (lf 48934106603593) (lf 48934106603593)) (node (lf 9224480056519836713138) (lf 8560036922513145774088) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 8412526040113556504708) (lf 1080971122617221136) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1441187619047702584) (lf 7084369458605781860368) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 12986944728738600517712) (lf 864790089602433076) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 17248985273) (lf 1153040261795479572) (lf 17248985273) (lf 17248985273))))) (node (node (node (node (lf 1335429) (lf 2056427) (lf 11006509092) (lf 1335429)) (node (lf 8486322024707295297670) (lf 12214255651) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1613893) (lf 9371909838938003128336) (lf 1613893) (lf 1613893)) (node (lf 1990885) (lf 9298122883533751631926) (lf 1990885) (lf 1990885))) (node (node (lf 110512261111943) (lf 3211529) (lf 15838576720) (lf 110512261111943)) (node (lf 11142328850567594852390) (lf 954870334661230632) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 1044945627757707400) (lf 139650057355316) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 13282160193960214593576) (lf 1130484879860072462) (lf 13282160193960214593576) (lf 13282160193960214593576))) (node (node (lf 79724190736521) (lf 3178821) (lf 140753058463824) (lf 79724190736521)) (node (lf 65425170161703) (lf 1135012667535679552) (lf 65425170161703) (lf 65425170161703)) (node (lf 102762089264516544363790356) (lf 8264961087021922041886) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 16175194347) (lf 138001863278660) (lf 16175194347) (lf 16175194347))) (node (node (lf 10671546511) (lf 3211639) (lf 10671546511) (lf 10671546511)) (node (lf 2056371) (lf 95667175669776) (lf 2056371) (lf 2056371)) (node (lf 680011) (lf 8855247897879028072492) (lf 680011) (lf 680011)) (node (lf 139104664461525) (lf 8560172030501967134728) (lf 139104664461525) (lf 139104664461525)))) (node (node (node (lf 4630585349) (lf 14093884496544902529118) (lf 1153049058962374692) (lf 4630585349)) (node (lf 128104447402149) (lf 14227767363) (lf 128104447402149) (lf 128104447402149)) (node (lf 1630279) (lf 131951999451166) (lf 1630279) (lf 1630279)) (node (lf 7852597349) (lf 9371954901322555981888) (lf 7852597349) (lf 7852597349))) (node (node (lf 909820592747806859) (lf 3326231) (lf 17181818990) (lf 909820592747806859)) (node (lf 3691421747) (lf 963864889196724268) (lf 3691421747) (lf 3691421747)) (node (lf 59928551661581) (lf 138551351017536) (lf 59928551661581) (lf 59928551661581)) (node (lf 1925227) (lf 1130493676490096662) (lf 1925227) (lf 1925227))) (node (node (lf 1220629) (lf 3457357) (lf 1220629) (lf 1220629)) (node (lf 135801968418967) (lf 117658683621452) (lf 135801968418967) (lf 135801968418967)) (node (lf 1761367) (lf 9298239963929923944478) (lf 1761367) (lf 1761367)) (node (lf 1974385) (lf 138004279394384) (lf 1974385) (lf 1974385))) (node (node (lf 1335331) (lf 3383707) (lf 1335331) (lf 1335331)) (node (lf 16980091061) (lf 8855148803294062952464) (lf 16980091061) (lf 16980091061)) (node (lf 8389402717) (lf 7379517380278345973806) (lf 8389402717) (lf 8389402717)) (node (lf 16577880279) (lf 91268860657676) (lf 16577880279) (lf 16577880279)))) (node (node (node (lf 13221798021) (lf 141304359002305) (lf 8781478932684030279718) (lf 13221798021)) (node (lf 7181033515) (lf 16913031292) (lf 7181033515) (lf 7181033515)) (node (lf 48933166964805) (lf 95669054717996) (lf 48933166964805) (lf 48933166964805)) (node (lf 16443547845) (lf 1135030259721961548) (lf 16443547845) (lf 16443547845))) (node (node (lf 1171471) (lf 3309867) (lf 7969885260326791331908) (lf 1171471)) (node (lf 93091568025198314593337364) (lf 107214061273134) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 130856783528078) (lf 123159530176596) (lf 130856783528078) (lf 130856783528078)) (node (lf 62129722662989) (lf 1130537657895387172) (lf 62129722662989) (lf 62129722662989))) (node (node (lf 10256632915856606773254) (lf 3490139) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 1405154423445291048) (lf 1008922877850550356) (lf 1405154423445291048) (lf 1405154423445291048)) (node (lf 118211661586583) (lf 7379517376979811090472) (lf 118211661586583) (lf 118211661586583)) (node (lf 140753663541484) (lf 630578719991365640) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 95119098552453) (lf 900799095143686160) (lf 95119098552453) (lf 95119098552453)) (node (lf 12953575599) (lf 8855211853688846254096) (lf 12953575599) (lf 12953575599)) (node (lf 8523603999) (lf 1135002771931103278) (lf 8523603999) (lf 8523603999)) (node (lf 17249001717) (lf 17181032462) (lf 17249001717) (lf 17249001717)))) (node (node (node (lf 13355786375) (lf 3195139) (lf 118759604551736) (lf 13355786375)) (node (lf 95119232770189) (lf 963877533244899358) (lf 95119232770189) (lf 95119232770189)) (node (lf 48933703852041) (lf 11677564974) (lf 48933703852041) (lf 48933703852041)) (node (lf 16577798375) (lf 1130522262853320712) (lf 16577798375) (lf 16577798375))) (node (node (lf 10671480971) (lf 3178809) (lf 1153055658179723332) (lf 10671480971)) (node (lf 6936804533563976614036) (lf 900827140072210486) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 5704933395) (lf 6715371534432717832222) (lf 5704933395) (lf 5704933395)) (node (lf 1135039063399416036) (lf 2056272) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 7896026205551422750854) (lf 3211625) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 499739) (lf 1080987066810892384) (lf 499739) (lf 499739)) (node (lf 123709622509781) (lf 1008898681950797864) (lf 123709622509781) (lf 123709622509781)) (node (lf 68727329300565) (lf 108860778528776) (lf 68727329300565) (lf 68727329300565))) (node (node (lf 88859811084653856798556166) (lf 10940039198) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 175926223011896) (lf 9297978747454954586128) (lf 175926223011896) (lf 175926223011896)) (node (lf 1585320401457315920) (lf 8265042163909842763828) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 17248887001) (lf 118757322850326) (lf 17248887001) (lf 17248887001))))) (node (node (node (node (lf 1335431) (lf 14020088513050675216444) (lf 134151425392676) (lf 1335431)) (node (lf 57727112241189) (lf 12885426211) (lf 57727112241189) (lf 57727112241189)) (node (lf 97926681115943860034904130) (lf 9372080975723843518480) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 1990887) (lf 900825483691229248) (lf 1990887) (lf 1990887))) (node (node (lf 756683911430455428) (lf 3162383) (lf 2097232) (lf 756683911430455428)) (node (lf 96218744414351) (lf 1134999476013858856) (lf 96218744414351) (lf 96218744414351)) (node (lf 1663051) (lf 116560447045686) (lf 1663051) (lf 1663051)) (node (lf 15638257833) (lf 140754333843470) (lf 15638257833) (lf 15638257833))) (node (node (lf 79724123619464) (lf 3342661) (lf 140753998102608) (lf 79724123619464)) (node (lf 93696104730989123407855638) (lf 954873077803057219) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 134704470319253) (lf 9371810767442782191646) (lf 134704470319253) (lf 134704470319253)) (node (lf 132507192058031) (lf 140750642249755) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 14966579343) (lf 3342711) (lf 14966579343) (lf 14966579343)) (node (lf 4362575925) (lf 109960827043856) (lf 4362575925) (lf 4362575925)) (node (lf 1810635) (lf 900814488574951468) (lf 1810635) (lf 1810635)) (node (lf 9298262528114529304756) (lf 7969885227341442498568) (lf 9298262528114529304756) (lf 9298262528114529304756)))) (node (node (node (lf 2483200005) (lf 115457101795695841518534718) (lf 107763280150566) (lf 2483200005)) (node (lf 128105521160357) (lf 14362001475) (lf 128105521160357) (lf 128105521160357)) (node (lf 12027736550504384708614) (lf 95668786282536) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 7315693637) (lf 1144024264971223112) (lf 7315693637) (lf 7315693637))) (node (node (lf 42332338626565) (lf 3473695) (lf 882806687403638840) (lf 42332338626565)) (node (lf 12282388627) (lf 1080958479508570156) (lf 12282388627) (lf 12282388627)) (node (lf 100344827939109294114947084) (lf 117661166649416) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 16040960235) (lf 1130512368188047382) (lf 16040960235) (lf 16040960235))) (node (node (lf 12147925139) (lf 3375445) (lf 12147925139) (lf 12147925139)) (node (lf 7010591510958326464662) (lf 123151745384515) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 65426915254295) (lf 7379472340983537303592) (lf 65426915254295) (lf 65426915254295)) (node (lf 62129722695761) (lf 17181925456) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 417827) (lf 3506559) (lf 417827) (lf 417827)) (node (lf 1564735) (lf 6420223621556246741008) (lf 1564735) (lf 1564735)) (node (lf 15101305045) (lf 864786791067549742) (lf 15101305045) (lf 15101305045)) (node (lf 17114783927) (lf 129751768203276) (lf 17114783927) (lf 17114783927)))) (node (node (node (lf 1543577607) (lf 141304358904033) (lf 1153029267886997542) (lf 1543577607)) (node (lf 15772000427) (lf 774708756708950046) (lf 15772000427) (lf 15772000427)) (node (lf 57729796874311) (lf 109962706092076) (lf 57729796874311) (lf 57729796874311)) (node (lf 1892455) (lf 9371954912317672259668) (lf 1892455) (lf 1892455))) (node (node (lf 25840603750411) (lf 3440941) (lf 1153030369411907652) (lf 25840603750411)) (node (lf 134702591025331) (lf 1080959575597277230) (lf 134702591025331) (lf 134702591025331)) (node (lf 62127843418185) (lf 123159664394326) (lf 62127843418185) (lf 62127843418185)) (node (lf 62129722466349) (lf 16845684774) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 100615985488019) (lf 3408225) (lf 100615985488019) (lf 100615985488019)) (node (lf 12416639157) (lf 1135023662652096579) (lf 12416639157) (lf 12416639157)) (node (lf 9076798002144061571270) (lf 7379562412976084877352) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 7986913395) (lf 90169080578056) (lf 7986913395) (lf 7986913395))) (node (node (lf 99517413499013) (lf 107212048007184) (lf 99517413499013) (lf 99517413499013)) (node (lf 12819292319) (lf 7379481334988652527632) (lf 12819292319) (lf 12819292319)) (node (lf 1827031) (lf 8855446057362144362542) (lf 1827031) (lf 1827031)) (node (lf 17249001705) (lf 90169885884436) (lf 17249001705) (lf 17249001705)))) (node (node (node (lf 11208417415) (lf 3285391) (lf 135252279214136) (lf 11208417415)) (node (lf 130303739076749) (lf 1080971123556745246) (lf 130303739076749) (lf 130303739076749)) (node (lf 99135164195684672269221896) (lf 131953073193006) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 16040911047) (lf 1130538755527983112) (lf 16040911047) (lf 16040911047))) (node (node (lf 11745222791) (lf 3391803) (lf 1107994367903793222) (lf 11745222791)) (node (lf 9002857884217955877012) (lf 900827140743299136) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 16309215443) (lf 8264898036627138740254) (lf 16309215443) (lf 16309215443)) (node (lf 1135037413930598572) (lf 16846258284) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 1548437) (lf 3211631) (lf 1548437) (lf 1548437)) (node (lf 516123) (lf 1144037459110920259) (lf 516123) (lf 516123)) (node (lf 15101272279) (lf 9298113868637915480104) (lf 15101272279) (lf 15101272279)) (node (lf 16980549875) (lf 129751499767816) (lf 16980549875) (lf 16980549875))) (node (node (lf 96218610196615) (lf 11275624488) (lf 96218610196615) (lf 96218610196615)) (node (lf 12953559225) (lf 7896071233846752313360) (lf 12953559225) (lf 12953559225)) (node (lf 15101305049) (lf 963869282075770932) (lf 15101305049) (lf 15101305049)) (node (lf 1153056760913527000) (lf 1153029266813255702) (lf 1153056760913527000) (lf 1153056760913527000)))))))
set_option maxRecDepth 524288 in
private def p41329 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x260c45943018f7a1efc0b842fd86020e2417e524782f2203c2e783d3107644cc0c852458bbe11042af5177810645da921c5e50e42211a8c1c3e5230505d61d1839f074236620b8c175003a05c2920c7bf23751c060e0804f03cd1bf61e285d123b1185638086150df948fe40685bd0182475c3728271247b26bc470c98b11c148ee26c84d1016a040a472c91511c948e63328692a46f196c0f7451d8a3a16ba91ac6bf0e69085e1ef83e3042d48ce1ee833ea46304a40b7522f8c26185439a51458536203c8a2497b920e25ea0e7c6650cce418201dc1b9007609ac0e7522d8252052a915c14905f548a60578102a44f02bc06a5225a12e426439c9094a447070c910c685042d487e1eb9186920b0e1448a8904937714042f1855e863f0c7c4dd88f5934223d290ec4fb0edd486e491898d934a26328f3d1e70e6948660e2825d0059485e42087349243018c4905215861a07e2909c01f0c614846339843b881210ea4c8c8c713062642907c2b9073548360e186810c6122568a48894a41701c48f05209a29225d2490c4090876023c49089a31129481e23c845f1ce5481612d82a8a4073c3c1658eb0935b14544d689439342250a89fc80d227d4806399810309a547fe207848f23fb012c21947698c6220543b485aea3f70e1448489b711f9074e0dc88c903a526a61e183ee911326a4444895f0be547e60f99046a3ef16dc40d4421880e10828fac409087147ce4d18920a3e306e40e7481d901a20728f7c073014147b6122824d03fe028240dc80d103547ae5d28b9b02aa2e423b2c8150ec947a6203863908d610828f3c25b07351d963b285aea3cb0b2c31d803f03a1478e31c846f0d2523361ab88cd134623da8f0c25b0166040a8efc79b105d47762f483e71099476e2728110a3b3163c2f94797902617843e8884a830f0f0c0c347858f2e1e1431851d787521b9441051d5874616dc2e691d38bea163e1f984c192ca259c48844bd897a163c26051d18b6615cc2f751cf902217143c68832a39b16f436d913ea3970f6c42645498a92222c45e4831902220bc41887630ca218c2053c1c100921964176823d03d902960538011014921e602a842e90ef003c43c8876a393204c3da884b0b461dba8e3c5f5107a4716898895c929f0024000894ea3870f9442751c18c9a10b28dfc64f046e1ad28dec63b039d46ee1f0884881130224086805f1fe9022608680630112423214fc0b3053e040a044c10d00c2022482151b58b8606d28d3c0090002469a4a8c2c1073520a63ca880489070ae41a0441780aa052a0c3c3a307e5022e46288f881130434044808b020a017402d8fcf032e061c8418417067a0ce42418c47099a132c0fe9099109e31d4663870d1986254484f4483832e120c240882902061104011816e90530cb41998339067a065c77b82a7053e0e6c414880712a321b443fc86f0369105e086805d00b646d48c0440190fe25442ba4187821a01747e781971dee041402d84012302040c19c8333098a132c01180b3073605bc2ab81868803105c086805d1f9e065c77b808901160414043805b054e0a7c15291bb067a07f4199839b188e20a48de84870eb2100430181b4a37b1ab424e4829832e3bdc26284cb0882213c0b781310b5e427c2008601105221ca8ddc10d00ba016c8da51b9825205ca427c813109d23ee4c188faa36f194c21a51b59dee3f3c0cb829f054a05d48cb84c50996155c1cd8187830e16ba8d9c25b0501220e4418992a36323144bb51af8cb6015c21851ad92b624728d5c1810b5d46a60cb816d0046040a462c9a51189232e2878cbc910f221c46551a78c721a4c8b38422929f15d44a78422a34b260c4a8494b8b5e0e340c448b9929622e28d1c2e30cb21d9c3cf518fa31e22e28d0c703055d224e45c889312ba17d28cfc813042e1a04342884ea33b1a1410a519b8386085a8ccc441211d465e097816ca32b04a40b65193834e30aa8c8c101055d463e4db895ca31b051c0a0802ca317075c14051898202461e12d82aea30b45cc2fa518390261794399884ca303070c3438216a2ff1b2c13648af930622ba4bec99912f945f63a79094a2f720444185179934a24628bbc687042945d64ae8947936e251a46ec9ab11b945ce89d895e929726dc4d3488b9116252a8b8cc3b22df069465c48c9923a256c464516d875a456a8b5c6b30939253e48c89a5129d45a61b686b3100d21264098848a2cf24644d28976a2cb1afc37c49b5936a1d0a8b1c25b0555147e28f85ae936b26d44db898493131d0c446c88d1311458689889a6a2bf0d241ca82b2a2bb07140e3839aa2b7096c1435159911a229c08848a9a29a0fba447c88f1151455e0ea83b3050123be4d588eea2ab104c20a85aea2a713d42a4513da27a1d1a8a8c2b9229f096c1d9839aa29b44ec4854db787860f046db514b8cae10ca8a4c9a31199451e1fb83f492d72704489c3ef11232244489487590ea25ac3085145907a26f4474c98b11d1450e14d898511cf26dc473514189f214ba89fc743104244f64c3913b935626a289cc179078a0fcc0c99137921244d64db88b8a26726fc460c967118144c64db89b4a25f0ed417c512d87660a0a895c61112ea268c4b5512987e60fde4da89b712110fd61fb837107e917e60bc85d1078a06422fbc5f90b1a17da893c4a709a1) (q (ReplayFast.packedGroup 6 0x467e03c9252936f199c92849ab88ce497a4d0c80d2399233603088cc933711949314999875248fa4c5c0792351260e0e1919e92e701fc9734971861a471a304c06b0c1125be207926c92cf01bc94d4965881249824adc1b92379256640691d692af20448ef49558362464a0c6c1790319064e0bc81929047203441141d18372074220fc407083d06560bc8194832305e40c8418f82f2063a0fdc1bb03f510f6204843c83ef06ec0fb41f5837607d241cc80f107120fe407883e9077203c41d4837901e20da40fc80d103d10fe204843e90432034410483d901e20f248ac46f24d5230e48a88c291572454455490192ce240249cc96712c9241e4b3893890fb241c43e4885920e221244dc907113523664ad88d89103256c440492792b6249a45ac95b116924de4c589369257262c49548d593162352453c98b114d049e4d0812691e3268447848ff935623fa456c9ab115924ce4d58932920726dc48148f3936e23ca4a9c983133512964cc84a4927b266449e461192e61842497c9710c2124b64b786108b3325642cc490392a61662480c9570b3123fe4aa8598894b24b425248d9925e12921c2c9030709235e4808384915b23fc1c2425991ae096243ec8d904b1049e4568126801f21f4007487b90f6003a440c881001d2216442800ea52701cc953528380de4a0a91bc4652525085e0e18216a43b070491b4641902a487201dc6410075490e4099242a42301bc90851e58452479243cc40f10f1472e40991caa36f103c8db51c1881e47028dfc67b237d0a7e03d829e8edf20543b74265838a0992423c813108d212e409884a909b204c42642138386084a108c1c3042107be0e081ee83db07040f641e9838207a20f5c1c103d5083e0e1820e885f103c2174435881e10d2364c8170d9120be408882e905b2044416482b902220aa228c41108a10b160e382c48a0b105428241e78382079a419c811106510c62078430885b103c216519d80fe467294cc5e525314b1634192c48f2f0f843cb51dd902647728c0c083230146be20791aea5bb0e541c88340a4f300b4310821288731994204927908714a3e237928e851708e48bb41f98cce06ec96e81f8850b0a141c5828aa5e3167c26b52ef8e4a1d52935c04124d50d1e24484110a9e0d1a976c04b09254a76329929ca2a30f748a852e782524b9a975c2c702954ba603a82392511234e48388d2a547088c95152e7867a05ca972c32707354b8e20181b4916f1d7c2a18319116d4b869048690a5bf1afc89351c38bc2470a947c04123c6459c935524b8446492a45bc15b0f624a3c45b52dda4121a4a8cec1c3067a4672939d2730d214b6e2d48568a5b3070c197868504214a260e19288a5af145496ac95f128326ac4a0526b880e18e493552cb88124b2a293c4a70ded04c63b285af0262141228ec5270a39108e2038422a5a706ec0fc52a38376199c95151fd8cca47f2910c07f03860cf491052d18cca10ea8bbc1c322ed4b3e0198090a59b03e401652cb8a7a10f28bbc32d22ed49d63329274a5131a1494452c98d8216ba13dc27b07354b1e8b3923892f725ec44d52998e66470a2adc55b2531493e040924e8997132c2d752c5882202042ae8450934b1ae44b6c7130c2225fc4d2896ca49301ac92452b180aa10c28e3c22100c219c495844d98b9e471a005c6690015135626a85a509b1268e32185130ef92336110830d119a485244fc9a3113d26064cc8980a587011c051499591a61df44838994a583065c0b752bf823602824cbc5e522a923f64db88fd0709002e35c87b1132e267c4d2890712da22dc308800b02b54af63548630a577176c30252b9876a0e6a95bc907116d4ad602380a0a567070c8bb52b1a42a1d7c3d8928f11a54abe3e283448a6b011c04f45318a62167429a527d80de49f2956c3ad05014aae3e285648867103c21952a98b5216942af52a7808a047404f52a5808a047405048b1934622c2304c6090c0e4a8e18581f8a543134c94fc5a90abd4a76207805108612476493891d0f610ba617482dd073549f6940927d242b06ec90a46e78d721b9a927c6790822121c927529b88120c64930928324fb49f449352998aaa16ba94bc5df0b5d24664d2891924e14a563da8630a527018c94052918ece0e6a19dc5e5109d0cd619a833b07354a3e483899ea51b26944b68610923b256c4ce421583860852441c8831239000e001815aa51706ec03092158ce24852944c32f04294a1e203803708451ece131839a8f5f1ecc30587aea50b00dc9385283837619cc0fc5281881219bc29d843ca4970c2c16788cd249549fe1248c46924745e4491527d92b6234293dc6250e6949e69398692a4ef1a4c93ac43b24e747cc4ba5271880e190c2868422a3fb226c48389290875159e208848523f915962b285a30acd49be27c8562a4db1d8c32b8630a4d7143c21152698cae14848ff514b881e452a933c0370121499618c924aa4c714f465f52618cde150c21e525fa472018c92ec979012222664ad8898a4b701cc05143478d0601dc2284345868a0e3c1a35259808a045c91351e583724792925c1bb2495495e024925580ee028a929c17302e2005407880a0a4a306ec186822303f2482434a48a193322282927c55108a1493600a801102d9492e333806b03f149260dd8123061607e40ad88cf1167) (ReplayFast.packedGroup 6 0x173c719547f915625a2a3ec08d022951ee34d8447092551e62d485a50ac551de0c98275a31e17ca137c27506ea09baa3ad131226a0f4ca1981930e06035c26d54738bbe4b6c26d52478f4205349234d1f8b9e174468f4fa5a1c63e9422d90faa8e311b42358faca8df43ac7cd847921e551b62e388650f1a518aa35c1fd055951a6076844d09a9519e37f8754a7c720349f1512ba2561a42a32c54d09a5518e1de882ea8c31724a0854178742505aa2fc65903dd51762ef844d09b5516e39982ac85631ef42f0884a855b0ac41c882aca8b303cc39282aea8af21643de9242a8ab1ef494c49598b6a4ed44ac545383fa0d12a28c85f289f1c8ca2353e3a7c62082a26c1fd28974b74155544991221662a23c3e5109951161fb883aa8871a14108544184a22662a1fc501026950f61d8917a832b175c1e987ab032950ee03d820ea8734acc26a5437a58a47341a054358e1a50ce1e985d7107950c683d882520f950be25480b6a85b138c4da542b8caa07aa93dc61f24f550a62de8820a84f1dac9c3419582aa20fc8998194a343035c8d048eb91d60a6aa12c5e5239550361d282b7069e072c169940d04e9508e81190b5284319540f4541f8f7e212aa0ec80f101a3922475c8c111d5506e12889a7135e239c470888d052e09b410f8740a833196432a8832a82f094413854158dca504e2de8822a8230ef48bd540f8b7a2562a06c8f111bd502e0ff802ca81321643919240a80f04dc28b540590ca500e3c7882ea80312a407480b6a7ff082491953fd910224ba9fdc6f10dd618c29fcc3c710754fde1a989a8a7eb0e9c3bd881ea76726d43a185912766261a9f5c1d505760bda9e4c3bb2791033e06793eaa7e3096c079873327e14fce12d93f187ca0aba9f7c35307dd4fb6386883ca7d7032401653e983aa090a9f3c2b905f54f968a6881ea7c724044d853e18f4205341a253df84060cfa9eec3ef27b7453441053d9877621942e0882ea7af4e8425c53c98b824f229eac68104214f4e39183e5055601ec15753d1a26220f29e7c2bf279b13f409a53cb843a411a9e4c869276d4f1e14093c58caa07b29e1c1d505f14f0627c8560a77f112c31853bd80f600b29ddc70d13694ee627389a0a76f1bcc8bd53b5936224e42f749b5936a20f29d9c933097d4ec61e9883b2266064a9d7c2ff275b0e5414153ab89f214aa9d4c39105054e9e2c884bea1df10642b790eea74b1eac41d53a3856e23f29d0c90713614e7e32c81e8a73b26bc49b84bea7370a049ccc25f0ded4986295805524c14e5e31286f6a72b05343d08342a72707f415453918c9e07a28edc0c101ba064c8ed938f914e22fa9c6c3dd25ca0aca9c5c64f009207aa973c48b25cd022e9b282cd01154e260219365119249c29c3c12b05894e169b5839aa65301ec994538389ea14529c0c66700c24cbc96982b707920a6c47488d6a5ef144c97b503180f640c28f1c66723c54dfe02781ea8867196c21952eb8c8e4baa9bec01103d94dee11b81eca6f31d9c16253778426454410a537580fe0cb410a537380a6196417a81eca6e3014421752f589024bd29b7c65b00ae10d29b6c26507354dae3638264a6d300d4048443380ae10ca2a6c54d0a9616ba21dc6610875452e02a914a89971314265536785d607b29b2c2cd26c94d7632384208cdb19b4018810726b94d9632281d08cd719ac018810d12414d8e33c86b4a6c30ae41a1408b81160d5a9afc66d00c2042c9aec293011e22540fb535b8d0e084a9acc42122ce1a429abc11701414d56035830b25a54d4e32c81eca6a3010c22c81d1236248e29a7c2b907ba0d0a9a6c59b0ac54d2e02480a2a6930ecc8ad534780ea028a9a2c64f03d54a5e27c9296910f010c32393450596247c44381d0a68b143c211534380924c0a1acc08b06b14d0602280a0a67f0124050533d842a084c0f6915103d54cee32d81eca673196c0f544018802249299bc04903cd4cd62ef855ea667012404f5331822e027a975c0430846074428392eaa65f199c11281f6a65b018411292cea6571a1c0798212a58f18e4963926aa6530a9c993c681233540c61539030a64b00b40af8102a3eb0f7c1a151a5a34a47d2965c06d25954c8e36180b0a6430f54202531f8be623fc4af531d8d0a084a98dc17d05f94c661608640a62f098c31853158b4616a426b5313842e4c3a28fc1810a3e04c2988c529086949de332863924ed4c3e2f381a0a61b1b1c058c0b104c9245648a930ba2ce1a3a984c3df03694c1e25891e8a60b0f841cd51a5a34a2492981c073013d4c0631a873f0d1d4bfe1f992fd87ee20f2951c06b254549ce2b68c4c887710ec39e9272a5f70c3c29f8ca0a5f318dc349526b807a49aa97bc64308454bd6291843290f7179c1ef81a081cb21ec072525180964942979c72509a9477e15d81349143477c808487b914221ea34bc431085e195c29746958d2e181c34a514b8a52452a973c077238d4ac62f481a09da73b4c2d7515f87ba457a94dc88111a149b633f8450a4d712cc8f4526390121d8c403523fa47e4842930c6530861497e2d185a909a5494e1ee8340a4a31934218523f9252234c0fb51dfa036088c80350318d02084a816d1df2062115481651df88d2117481551d78b3646f28e6c68708a1471e33c8450a37b167c2694131a2aa04c28d4c40f2561))) (q (ReplayFast.packedGroup 6 0x4722ae3c733036a57161f29188ab870ecc0a485c7031209fc17e51c38f7a470aae0c4a70d9156fe15d802cab7b1e4c40055bb8766453c8ae82bd0c6156e62de85bb1c950c4614a8311031956deabd81b4ab6b24cc45255b381720622ab4c9a305fd1f3e3e79568ab4707fc07d82acaaeb33acaba87212b4556c62d484d0ab5f392ca078da8ab5b0aacad582aea62f457498b839aab3f0f0cacf55ab80f60852ad4c24f0511569e0be8284ab4b09fc17f55a38d5a21643ac55a190b253c2acfc3c11b71567615e839aab37103c2088492ab3303740c95597857a0bfaacad54505fd564e1cd915d04be18c2a59c413296555fe1d9957eab2301fc4c1558fa2aa4862ac6c0510869562e0118172ab1301c49585575aaea32caac3c1f320a1561603a820eab070ecc0c482dd229d56060598264aaff0a0cabec2db073555be1fa890b227655baabdc5e907ce213aabcc5bb0dba2082abbc149031155d61a583f52ae7242c89d9571874655be673956da8523332ab5c72f0c6155a63e48630aa771b94a9d556790b2460aab2c7bf2531558e1e088a8aac317540c9555f878a064aaaec7030e85556e3918752aab30e8ca07899913660df4aabc89107e555561ef839aaaa72384a0b555182aa17540c8513d8db6139c89e94298db650a2aa7c201048955360ee824caa974ce40f580490939552622284d49cbf0e8c5c08b7d0f261e0c72f89b31122061c1f98de3077e0f0470e82b92a8e205c36192b8aa8f18c4a9e820b068155161ca8288aa871b7485a4e5f8ee21e5472f881eaa831b0c1cd553f85ee0724137553d8f721f0c318553b818209c2a9cc8e7121154de0be82f6aa6b1c5c38e8630a3eb0ae48fa4e5f8b76397aa99c1d5049954c62ef84d6aa5f0ecc0f0952d84b60a0aa95c4410ac91c6638c871f0c61476e1e791daa7770f449dd44d9901e1362942c47b2509232e23888caa983199ca6053dd87464f72a4ec465293910ee22f843aa6a3191c9a852c788be4b1a336c0670cd949de22c9276a9531e54a54551d8cae10b29f6c3d127d954462e39510a2a717348a954d18c6e52829e1c64529a1478e11191e2a65b0ecc9e1532b88f64cb2960c083265505ee03c92c0824f05ec0934259837a096243ec1bd10f9129620584a491b3102c46c54f38bae54729d2c3cd274953ae1db94f2a8231794a75535d80864d729fac5c928214bde2dd93f48083010497b54158752505297ac05525e94dee327937a92cb01b44b255158bce5452a6bc65529ad4cbe172932ea623195c988533980ae4ce2a31c5c928c54e2e120938aa4a3124492851cd8106473290ec057243954a61e991352262175ca8e81910f4205342b1552787ca1cbc1009162aa4b16d427185f4aa4746bc94e8280828f051c0c454a985720524a5455219366547e4488186aa3b0f4c41d523383fa48ca9d2c5d32749546e2ee83e1109554661d083ec8dab1b7c36a55178bae44d48988191061e20eaa8ac3e302020682a89c5cf0be554460a487950a5d543e15d80aeaa1b080438f9162aa170ecc06891512a1316840c454db8d5e536aa83c72310b2477243dc16910f515262a48190aa0b44c441e88390b2a0c4c47e550386a20fd29c7c193271e044aa80c4d70b3e1812a7fc5d1101e17d426c895d0e0644d490f80d7032553f62f994fba38a20ea8a9c56d22a54e4e1ee9392a9f30f1c9dd54f78bd20f9c42554f5898217d2a79c78f105953c639091dca77b0e541c481d5050502be15582af015e4ef2a77c3b3275a0be2a76c3b306d607549d693c2a9d71cb43dd8846a9d3139c08854e780f6488aa72c7270c61538e2f581b4a9c3224c0c954df87ca1c8c42454dd8f0618c294ac7bb2529536e06883b903aa0dac8ab824d072a024c04c82f729b304fc90c52b187ce4ac2182c3050529535e027827f03dd0dee32894a4864700dc31c89aa86430c8c1bd8320a65f04ac9bc530b80c24cba942c63926164a12975d179118a4baa988c055262153562459250a9a7010c3238422a37301cc8dc54d185a20742970d2e103ed533e18581f8a99b1e3441748c98c8e2322a65c0770141532603884d2a47f01bc91f48c9808623228f8c0430c8e47c2909c0212425232621088c923e148fe339923ea36346c44ad54c78c7210828c2d1851041531603d84d29347013ca62450f8a1e327a441c8831345531632a827f03d552e603894b8a987175c0c954c18c6a089434854bf8d1e459c93554bda26e0fc29adc08326b552ee48583eca97301dc26954b781da047a335c4610cd552d63de855ea967104426854b190a220baa57c70309a152b63bf876ea9570a0430a53b18bae4ec2a54c35f05f552060299480a94f46c4a5054a58d7e4832a51c40f08221262a50c6630d25527e0ef8280a93b018c1138090a937187437f41d383a61082a4cc5d128ed525e33d8212a92b153c1a154938822136aa48c41109a5523e04e849697c70f141f849578b8a0edc4ab44018a7610049404bdf97c615cc5ef548d8ca6194429553dd8b6e4f72a08c8632821522e2f187c502d2158aa44c863077a1724a31917b0efe1e62979c44102024bca18dc3c106360fc4486c8f51219521e40b86c50b5d52160e281c30551520e0b081670059520617a945ea257098415747998dde1ba431846e38f0e1e6431846d58dc61b548954e338b9a) (q (ReplayFast.packedGroup 6 0xd0c0b2815f2bfe051490c4231876608c40ea937705720d7499682f702920e8c95c95b8a6ef57d4ae8433b820a06d2118c105058e147cafa82310696598c15c960d057204140528ce7189e33ac66083e10f7e0234346833b06823df434086b484630414afa823106be0ae48408ef110e606d41f087bf0bd2213c1a183410d0205949bb4231abea0fd448788d5020a0b1c28f8c7d19ce313c6518cc103e602343468230ad0b4934981568384b65932a97c6f12a5d57d608295f504b659f60da964d87c65932b36c0d3050157d6afa8ce8accb1f14b21c169068557d61d1966503aa0dac35795f3049a01d495c81c32cda57d48cd8145027e188401692192c8559b61ae83b303aa0ae417b8149265a56e63b895b9103d59961d183b32cca59f41e383f31212242c89a913b29520d7c63e959905720ecc5228cd70b76207c3b882f905f6077c09f8a49186a374c1ef85e72cd95a06660808d1f0955de2e39576acff01c4987567dacca33acb3dc7212bed595e2ef83e10fa2595ab3ac3e12bf159b60d0816502fa00b490c942eaccb0e8cacf966307da242489a91312cca59b4b3a8c4eacd34f54b345675820a31f4651959903e64e9461a8cdf2ce20294660808d2cea3dc4b3cd2d927aa4604107943b2cef01fca3956758ff659ac7b4567389f25442b36d6652b3e0e8cb3183ed121244c4b3656718bc61ab42c084410936124c025809f00e603f4b37d25f0ac159b60828c7d1946313c9d281f319be59b40528cc1011a3dcab36c581207a59aea219181041e01fc2b25665820a59940da5669a30250ec26a56679ece087c7d65665ab4233aab22c2b92c1a454440a9644acc7328c1a88c4eacc30234660565f93221df26cdc5e907ce366ab2ec2bb02520bdab2dc3a3103d59663e8884eacaf1c8442756558f1e594e4319462aca3238445f48eb8e1a23aab27c59510755736ae6839aac9b1c948c8564b8de6218ca7556499f86041c7eb564789ce1c343a155f1abe220e2b22c2b922a20f7440b9546ac87032c8ab56418cfa1f52a6ed5fd29ba0bf2aa2c3b32a8a0bdab1fc1071f1d58f60ea8284ac771ab424d56398e5e1ca4add56378d9609c2b1ac79303ba0bf2b0cd41707422374b0c563384c65702a3ec4e128f956c6ad88560ac63110424a562fa2aa20c2b16c1db05ed55e60ed82fc9b37366cabc957aac57209417e55f98e4257e2b14c6b31011589e130839aac4b110426a5623a5661592b10c4e1083212f2a87c38f072a543ab0fd4f32c3b44cc0c85395a9e64e540c8561b8d5e1d4ab0cc90b07e5585e0e395beac2b096c1f2872329be56b43429162ac271c8c8ee5607878e581a8d0d4332342530aae2c7332b8958461c782f6ac1f205c12f839aac1b0ecc0f0879305f10c460bc913511ce0c4447e55998bae5662b05d505052d58263818754ac0f269c4d98913aa2e244aafac3b303aa57d2b02c7bf2bb9580e474829c92e725cc6ef560183aa0a22affc3b307360bdc0ef9218abfb0784afdc79305f957e62f2884cabef21649205159a2b222fa447c111111e238a6e9c0fd1ba557d617b82fd277a1dc4365881cabe71abc0ea8244abe30e0c147831cabdf0f3c0c955eda2762082966c0ff259957ae15d914eabab03ecaea55e9a0d2400c18590c8abcf3f34a1d903cabc7091403a824caac303741e795608a3f06d467595a10a3d577e2e39154ab9b0ecc13b9536ab9301fc10955bd827e051401651c987c20ae43568859239249043df95bd0f2e1c5438d94f706820d0c909920d005605baadbd13707e556beaac8ccca4570ed491555758d9218c2a95c3b3072a0b8414052b9936622440c38c7c92e70374698451f92e633ac28f95b70f7e57426e9c0f70059366e910898300f64ac219dc3e106751b1e2c0952a8a3f25ccaba8c9119d65734420851f0d4e1e4c40285870d8e374cae446c78f260e8c1d981e105f20ae4af1451f99d63244aba89732b9a211442087030746204c28f86c72b3e0fcc487888d2b924ae434586b30e824f5436e8d8d1b36577c6a252b98746567c1f9890b227636a495c5579a652260ca9cc07f0341210e1da95ce8d8f1c0c15c8343068207c40e1868100fe084c35988430d8e4ae640285871ba70e8c6d389b31122061c6c695591ba5369ea148da72af256ba363c3a30f0636a44d98891030e2b7431886c72571210e6d68ddf078609440c39539052d147e42188451082204c28f95d0abcb38546e995df1aed147e1d982b906860d04340807f0426075499682f70fda04a4359824d01360e6c90c8415082610442af851e9cbb1dc43ca881f0b763972ae6c3a32b9a1a9cade87bf2bc7567cab955d1ab3e0e8cab9d57307e55736ae89165036a0f9ca7b91c90cfa578c85a86dd0e4e5732af1c72716ed57866ef8e191b0e577e0f9835120795746ae881b4abbb179442555d18766204c1f394f722ba472433e8727149218c24b9d5d119d63244aba929912e606d2aedc39507164c5aaecccdf02aa30d24b9d1830fae470c1f2810112e65452aebc39507160be2aeac0f50059524e209949292e70abc1568395071625cc17d4da98ee21e546d455d3857a1dba6d4c81d103e1b742dd8da8aba31ccc675488391060102ae7c2f905f6014c0f555cd95762af431855cb876a45725bbcb7716f618c2ae4ce552ab236b28e4c2bd0f06) (ReplayFast.packedGroup 6 0xd2c40883b30f1e0d7ca3188510ff21fec1fa890f111a5c0cb688d4f1aee0624abb8145086a59fc9e5918128761264b308f549aef5b7cb8086cb04621bcc08293090f1e518c4288fcd06960fd4487888d1a9e20442e497032da20ecc8ae87fb0ff20d7c37a81b501a605f406595a5057654e26a7cd4f1b0e35dcb238d88aa730414b44840f086a00b429785a32de250eca9c56f1acfe4f2ab44d68927960844107862100fe3ec29e5d6f120364f2c7be570387660e3c1c895a505020bac0c455a5876605f4ad25701846217241d9878f10655bfe06b8110ade35bc4112822b200d5a2608280a52d9601dc249558f833605940af958eabcb1cc4016820d0565573612d9689257301c403a82a89f9b3f34b6f823110220ecc08292b9036a453c8ae85c92bca0b9417181892b9a58e62f39154ab9b20442e495cd0dda096cb7495eb2baa58e4371820d05514ae67e696df2dad3f361188fcd2bca20442e495cd104a4ae2ae6c3b32d5a5734b7ec39505c60a0ab56c3b3050a0bd40c455e58b9220441d988332bca0e54b56969105f95ab61d982e12df557961d9839b04f20be295cd309020a5b7c95c55e1902253dc8ee85e90cfa58ba984d6df19653f4eb568c7c9a37370c71b8d1b2ae238d27e6d6df020a4c247e68c4e9313139c3868989121d3f361d9838f020a5b7c0da96fd04621e3c2e4883305f209fc365819d18fa3f341089585196619ecb318fd31f72041c7b94fcd9966598caf095e507ea3f3481e84e7121e0a4c4c456fdac9608c2b7dc27f03115be6909919aadef21ac37993a9a7521012b71c8112afd5b7eb7184032dbe5b8c118827b90220ecc2e4946304f65182b7ad2a72de509ee17782df04f60622b3fd3032cfe027ab79cf8520a2087481156d187660b6cb6856f19ebe087c7b456ef90d65bb63799460add710d49b7805105015ba61d981df2cd95b9e1ed8404adcb1a0439a56e384620eccb6f96e190ce1012b6fc23107fa5b763c79462adb71794426884b0e4e1f3ab6cc72d0dc5587e2eb83d305720d04b4f95878f420534b0f42318462561c1eb96d787c60ceab4bc0cb016d57fe3819432abcf110c26a5587ad2e08c41fc823107220e3c1d995ff04620f54ac381f1042250ecac2867b07aa0f6462795e718f9561e1188391071e0eccaff823107aa561c65156c189fe1edc3c195d2ad0f4fecb0ed5c10c61561e627823107fa561aaffc1d52bfd48c68ee87e32af5360e1e985d72c3a50ca118d69706d248c40e1823104b6360c0ea915703fe2924b1c4d83846248c40e196c10462069491892b304b65b5c6c182152b5a00843959686adaf0ecc0f095fd2d2305f41405687ad0e48326c1c3b3080a21bc0e1825b0c421cc43429691243e4b3415d813f2bd60bec2d585a70fda04d42af817099ff33fc6ac8d830f564ec2b60ca492c895a5603f9514ad23187430983b32d2148c6b4a923106b65b041184f9d88b23e72b60d1630e665b02918c2312d2a0ecc202885d24625b06b608ceaa2670f4c89956c199465b0461a523185720d04918969eada713342b256c1879644cab44c3b32d115a7e15c833ead2b08c412d9694846308c4b6096d32d3e32cab5ec59d03115a7e1b3835b28765a7c63e84032d7a3f5ab69c2312da632caac4c0732b115b5620c90e0ada75b04201835b06ce5b4aac3d58718f95b4e6278c7d2b0e328ab68c27907355926b248f84ad9f269cb66d13127495b2e022809ead8308c4b608cb29f63374c9874f599eb23ec40868fcead93166c2cf84daabcf5af4af356c78e9a13527e9cf591fa63f32b62ce6f1de208b477d4f559eb23d540848f78abcf3d64af38fd3845a3f4a7e5c07302d9149e29384d29f6f3da47e581071f6d5b0e7788edf044239ba918c2b9076658343e187c50f721f5c17d92312c1e484ab60cc7d034a0ecc202886f10ba33ac61a96a719cd5afe8f09229050d5af606e8c34ad771104b33c5df09a13dc6b338f70ab63177cad856b9873616b405b563f8e0613527e2d63f1f895ade1e896b5aae230d2b59c071013e5ac60098102ad5f345c63e83c92d59345e68b8db8ad5b339c61a957119d55aae28285aea9cb1794a0894e510995aa62ea83d3274a0554b0e4d179c32345c70e96a7879e55c2b52c2e107355a8e0ef82fcad4341647b88227201d5a7e107943b00fe4c3ab4ec3b303be051417b569b85721efc1a056998e062132b1cc0d32c715a5e1188cb2ad135a2404f569582020aa2b01c0dd2b321c34b0188bead2701e48f0569183be1bdc141513384b60aa48b180d70e0644cca614e63aae2398ab47c07326065a3600a8172ad17082c1555689a54e527ab43c8152b7558e61d9817d019656fc17b55ff85ee05f48ab55f59f7a3dec0838fd0ab730934122807524454c9e03a9326aae31c34acc9133a26650ca9efc16527bd08c61f5823119d155be1f29638aaaf1efca7b51edaaae26ca118c3a32b7208c272fc50d218108c6118834b074657d4ab74231820a0b1c28f823104b657d41d9957103aa0a0c8ab80d323da192437b88170c4e18a435f950f229e4cb41f28e5eaae308c4ab889b311220fd4b318a4922a259144098b7caae357d4ab855d18d961d1aadcd5f526ed55ce2e993ec846357d41d1823126ef0f1cab952b987663c1c84081b52cc629241ef82b922ba0e6cb06825f2a7a)))) (q (q (ReplayFast.packedGroup 6 0xbe49d98308918f02f471883a9021e0f5c1da840510de069411888c7038e0e5415e82bb055e0aac06b807b232e339c36e88fb2b5a24140a28149153616ec41089af114e599407c964695372d5cabc49058dba043c1eb82af01ae0ea41da840510de08c417e96350392076c48289af1042369c2d89577153602ba482c8a711c2599413780b90312167c5a086152ae923ee309861d0d0a1be4859907b1ff20c3c65148c7817a38c408783d7076a101443782312c161ecc17c8ce706120d5632a86f886131b741d482e39dfe569447089af1b4d02f671883a9021e0f5c1da840510ba21bc40681a504621e4c3c187d70fda1fac6d489a7135e26cc45388e1111a386436e80bd05ca0b8c184870322ca1d043a1907b21663f9480e84ed23ca08a431d94a686130e540e3810f04620abc15580d700f659948cb830904022d0430a96330c610c2615595ad256618742b286f9214641ec85992fb1ff102f61eb83eb076a0b1ca9f87b30df23bf477f8fbf20f642cc856839b017a093c13682290c76074446388fb06aa0c1c18489049c33386473297131a6155e6b8e839505760abc96681452af15c761da95390f660bec17c813f03ba4b34318971b84020ab2b8cc101021d5c5e15c87930f06551a3d9c8170f655c5639587310c615c4e89895ff101e0f2c0bc91352262530cace80d711fa093c15757118c2656b2b87c16502be00b2b86c3952e170404a8a936b00fe0aa2b84c2ad2e0f44ac104802cade307f4b0f5643a466065ca35559d879a175ca798315032152c640a959c809b013402782fca6d70abc154868104293d661db878f296102ce059936a821f590c991810e9eab0f9c2f4884f2562157426a42df9eaa3d64083810b1f75043e087835f18fa590c11882df0f1e518c4318c671c3a5bc467557058d161d1aaf0c5c928c2578435f91dca6471e3c428946285bf590c1db8811021e08c41fc84030b925184a3182ef05be4c8c0c45703834a32caac4d58901415b2e29a96cb031136b6085909e821f590c6d68851021d5b9e27c85330a5e15e494e562d8a0216baa9cc3b5028a58b26d6d643076a17243c78833021e218c1188dad10225b9c15c83df2a725732b80c3f72db15b9e63e8e311c3a33acb21810f10c65b9cb78c80f04a232cc6738ca307425b64386931b12115b9e0d28dacadbf189c0164dad820a36b40da56d987420fca6d6cc7d2c86043c43588571b595a663cd922aaa7f0ed405c817d2a7d5a2635980a09cbb07040e382f89b5336a472e5665818253a2b21d64319d14efe26b84d5094e4efab30c3df2cc9590e63e96431c61591e59e8b410059590e12889991999582e3ca922a9fa71e542e38fd2a6ff57949bf82f69a67497c2b44add95ba34caaf8c17901ba56649d888bb117e22b4474831305294e562eb83d3226a44c49ca541f87c2507aaf2c2f70cb20beaaf1c7711011043eb6e810eab5f1e842b4410f821e08c463395af19d1043e0878cb2aaab02040b953e5a85e00b29efc3df27bd399e15c95549c230e14acc42dda61216ec9f2410f876a384440885c928c6043c1ed915d1022265c16e410f834a31f47089461046230d40d28c6715ba1b2c06e825119d63334acc80c1117622fc46e88a711d209bc08782950392021c73381f1048538461da96e71c21569617c839b0392093c13648eb81ba23aa7e9c1491f0523ae47595989c2338440d28c7d1b5b2b747e94d8d9b5a3632708ce112b490e164608384ab9b0be432a95ceab4b38c40d295a4ab770304372826eab4b33a463e8ceb186a0ea41288add2b3222ec46e953b1999567e2cb84b8ab070914126807523354c8e991839aaa730be41cd81dd0d861beaa0ac1f106814ece32a9164a6370f44473960aa6130f1c1f9514180f205b27e6c1431ba523ce1e4913111e657c447e4f838af645027b7c5e303413dae3df83429ebb0ae4b214f5b87a21c3414d4e6799d6313c1e8821d0529398e3c987832a6938de1d49415247a54ea71ad35b09a938c61188c669c5b112c2684e1d87920f4470e4e27879e44d447381930536172cb4c42dd90ae0b74a124e1187b657e2699ce671cc634ca6d6cdaf1a125a9c6d64d358d5e1d6a182c8bb117e22b447483049a3708a48234add879e0f4469a427b87b609ea441cf6b1eba08a47b7427b90c257e2118c27b06d60ecc118825b04f607541408f5b263508c613d836b04620ecc2e48f5b106609ec0ea96df265a0bf4aeb95c3038e0e3c15e82b9057605142e488330dda1bcc37a86cb28c6204442888832b3e0cec68d8add17022dec5a091550e1a139c2e589b49a371b2c318869f1b86346c6734dc38196578c0164d1b98fa333467584e729f2174c7d88dd31f06337a441cb0d1c5a370c7138e351c2238dc2dc84e707921c344418d1b136a02e42e98e311f62374c7c1d42f29053d6e3c782309aef17a48aa4a9b882a103c299454989ea17542a4488389ce0f4438693b285bb1c9cb6c427b9f9a0d2cb6f823110220ecc0829309036a17246bb825b22a20f8c1cd95eb22ba09ecac182dd05be0b6c3f187f90ff6034c065883307ea1bd4376890f2b9a229c4418a9b2b765754af2488381720af416393cb2566220c20794a52a1d220e24c96611eb63dd47be8f831f020454235875f110535de11897010de61bd436596df020a4c242e481b51f9a) (q (ReplayFast.packedGroup 6 0x554602795438c9e07b2a9fc2c11f871e0432047019f861c048115517a26a3952a82c8612305530e89a9131272a0e548d0429d808e59fa14cc29d06fa0a62a53c64f050950de0b294368f231e4440453b387820fc28d0c3d323414e861e59550a6770f8cb8550cf8456433a8f2c05726753ede05e8c909b1300541624b5787ae1012118c015003a027a0cfc7910c61066e1438283009e4d4a087c7c108961a2205ec0bd076e2044087810523ca17240da83e322ba08c40cf82b906ba4f7c919839b2a72066c0af826122aa00b254dc3a104d9067e05e83b70b922d5c8f282311022043c08281b507c645746c48189028a04fc0cf83b70b92062409f814510220f8c8ae8fb7072a179c8aa8a9a9f6f06241b582f903ba0f8ca8a91652d8246e416f4d89817a17245ab91e50462043c08281b502fa0edc419881107c645741b5963505f601341ca82bd0576067c15782a92c7252926acc7292ad535168c8968d01a92d5e3c780bc85bb00640cf4231817a043c08291e5036a08c45ab878f06be0b725abc0bd276621440878811076e04148f281b507c645742e48231294e062409f8145033e1e3c6d695150bce5c2cb3f9155049e0e545ab93a100fe0bac3fc8cb3055a4f2c7db83f50e0635146c48d5912120e8440783c72a09529e1db85c90f1e20cc08281b507c65c34a1cc17d2ad1502e08085e722aa5c5437d93ff8d82135a9f2c3a104e14eceb6e80bca3cb0da48f253a1876e5734419537f9fb63f1c0838fa2a5e30bec02982f8833f067c8aa95d4a2cb457408085e722aa459498b51e5a3ca219c05e529382fa268c17e523d82fa4dfa8f2c10f07ae02f41db8404a323006c00880d4a2cb5c54b8d513f8bae0f4c0c84fd5876e1e6c2e288329eff0f4ca8b4e5587a6530a34dc69b0886125a71bd24d23dd38c625e93a1281d36be06a81889b5b598c6594da78882147a5c0c68d09da1d1a28fc5df2cdd02f605e835f0a3d2d0630a95431ca92af608083548a3f02f455e87e3021e4a6405e8abd0a3e0dac08281b5021e21cc586c1010e4a09ca55ec51f020a06d40878abd020236b47eb4abd817a147c08281b5021e3e14a8a836b032e4a4c7eb8fc30212427a41ac70301ae0ab228fc36901790d5639282ac84e750e415640bd99d202f4139810f07ba0ae41da8231020a0d540da82dd0ee22c34409839b049e147c55e8e371681147e08281b505720b7428f883485bb147c15c82dd07ba0ed417d8145027e06040be8b570c32573c919819703364e4c1cc915496af00b4aea82612d712c3615c851f07461dc45868b81078e4c24484890b226244ec40f858d0b7620f45ab87032c862412586c2b9106b0ed41ee87b32e2d147e1ee81c3290a065cb4f4355817a32ca16ec16527fd09ce6748daf017a043c08282dd036a09cc39983952322043a139c0bd04e638c411886151b4d0b761398daf017a0ed40878231058e04143d981b519660b7417d82f9028a04fc0c0817d0382319c1aa8b0d1b4e20d42f4851f22aa5624aea82de85bb08c408783b50f661dc41848c67161a0e6c1278e371b4e2d047bf872f0f261e0c16e4f7fa3ba392e3eb957a9b4f21cc6d390b4961b369c77f43098ca21be2139c273072a02f408781052cf907960a281e505f909ce67480bd04e6043c0829507036909ce6d780bd021e0cec1398725061125ae4b5883c861329241da82f903820bec09f8145021e575489582ad2d2a00b2139c10f076a36bc3c9878304e61c7c52482dd8f66291431842738f061e4c3b880bd0676582c08783b51b5e1ecc1188f7f0fae1fb43f58c67075209cc5868b8105ba2d5a139c3a9021e36bc5bd83b50f6618c472582f71faa0724ad19539061208041278261055a00b40cb81350b3a1d540c486cb017209ca725cb7b028a392a7eac10f076a36bc11882f7118e0054008804f031216742cd9719055a0684959855f02e53dfe5248b7b0f061e4c3188efd8d321d62725c13f2baa44ac156820d005936be05e96d7021d02f605e8ce89a130984a174b7b838a070c15542e38b364bc205ec10f076a0f5c05e82b90f6610140d2823110de2174a548e4b05f60be40a2813f02fa07045bd8f7f1dfa34249d986dd07520ed41714d09821e08c46848daf2c3e4b3410482a127c93bf6118810f1efe0ae417c81c10f663bf436e8fd5005a0984a58839b2a8e3fe632a8efe9fab08249ff807905593dfe15c861914f62e04b7895ce9b0f4b34b844b7b83820ae40878231020a2dec7328d312c3e08240fe8535005a361c9a296c52c4d3bf60878231157a34246d792cd2e0e587a725c2b90fae0d040e18a492e2d02f605e8ce89c33129c94b4da98bc2213a6d3c6dd19cd24161da957702924dfa47dc22b1ee5231e17b95e503d509ce40e923d04e50c261da94b10556080431840bd821e0f5c1da8405046221bc71880bd118e339c18481c7072a0af415d88fb120a05140be8a4915374b34154942f28152416087963514925c5247dc231021e0f5c1da840510de38c405e88c719ce0c2415d8397072a071c47d8145030205f448284cf22aa4b32482c2a926d601d416f48fb8dba1c0c1d483d7076a0bf499c88fb2aee06242d8913f0c2a139c8588fe5210e144c72548fb83921c0c05c804d134609bc0f588dd0c32261c966874305524dac7ea807502163dfa184c3b52c16) (ReplayFast.packedGroup 6 0x4140da8701077202f44b988110b92518ca3086510dda072412d83e3073645743b383e30bce54540809155025e18c4b8a968d058907264b994610d960724099870128c617244088105017a179c8aa8ce719fe0f7c14e8f85196631f41e3839f07e61c3448790b7111a49ec1bd8d4f0e8208948284cff86de36b4840429d877259fc14e8d8c92e7339c0998cb319d20f1c1cf941307e5051e2e383b901a6051a099c7011a2e07240d2946128c619442e48811075a02f408294cd12e6096c1eb839b2dd63784202937326f21fd43ee87f301a60074097813326d6027c06b84cb09321594b408cfe9a2f339c380897307ae069468b8ce892e706946738c7d07a225ca9b9c18926e60a029c7c0dd271d50861e89598a8170f74a614b4185aa0e0c54d47019f6e072405e940b0e02518436594230396319a380d40b18ce072405e81cb0e0203045a08e56a8170724627539fa73e508441653778a6a011c00e814aa4670f54b8c516587625332703c29320a1344e08081b493130e7c16b42dd81ae54c20e4cceb03920fac05e810513120b749bb88110b920ef4a31878b0efe06d41f1951522ca04bc9bc4a7b80a60a02486c5df2a510b764c481c9017a07f41ee8d13102217241de946328c245743c5877f1c0e096cb99913327260e6c15f82dd14f65c5216ec81105ba2432703ce07020a0fac0da4e0b857e48ca703d46128c61dfc3c583dd10220ef48ae85c9281524363c581fd06ca587c48687d90dda517a689c98903fa0d940e480bd2b0e382c1d193091a262424a8a913102d2381c2e993f90f42587aac3c1c9131207f41e3839f07e65c1c4849131186a0d94b0f87a10f8a20ec2e98cdeaadb05a4a8a541587464ee2700ce150f3d23ce898880f2c9e23ca4c4c1c926ee518436580bd19ce262470084e7213d26261e3839f07e631f44c48ccca6ef072467483a326ed504e485913b2ad9488e1d188209ccb12c471d4e1b89fe16ba70ac7b709fe157a6dccf7b1efa118c7bb483f8f6e1f049fd47698b8e4a5a14ac6830ed1072614a81c91965208e12883a5115907261d7967d017a5b5c1b686af03921724a3194610de620fc0c49481104520fe35794d71047093412293270eb1072667583af2cfa5b5c357836d039220043d081a51b7230d42eb9415118226fc41f87030eb10726911836d0d5e0ebc0d2967d2dae02f43b8875b0d9630d4a0a88bb11de44ec70a861f2b06535c0e481890b62324467482d9874e208a0e4c1c90ee20b6270ac105017a0ebcb3e96d706da1abcb4a83910ee21b2c732879f0b8e561c0e494d703120b6609b8c911c2a0b641d38ce89c2b0dcc15b8e1b28263852ac3c281049a0914adc80d300ea5cac403522399d60db41d781a52cfa5b5c6dc86af017a30d42eb9415118226fcac388010f4220fc38187532be256e40f780110092488c12555f18c261954ac15587875e59f4b6b836d0d5e02f47328d350dfe189430e879f2b06171ca6b9481031150566dc959918f9399630986592b050a5614a97031cca0cea919c365246539961de967d2dae339c6758db9186a175c63e870d2b32580c73288c1137e20fc1868ca29ccb0db4b864de1877a0f54b8e4ddf8b0245a26c6c0d303110a56b818295067534c606b96f095bb0f740fe83d30bae48ccac38340852b0a5467480bd15ba0f5c6738c9119d6345e1d3825b186a05744d3956c95bb0ebcb3e96ae92e733acb5a8c7c852b0ebc14a8add2dae378214ac3af2dae363440683a9052a31f4b5b8cea852b39946ef89731a620f4cacc93b104a205e43d095f11a2e0f541b088bb117e22b447482b5282a0a52486c3652a7a587a18ec2b707824ecc486831cae9f0eec3bf882eae9b44dc9d9574b87760e6aba4c36506815d1e0ec9582ae8b076412257438caa1bdaad4c1c92b515d06012801f0205545e3de9516ae7f1efc427429985320d129d1c3c927455cf62f286310f9e1cb4427476d8eda1404162573b869a4ecab9cc2c106815cde0fe83dd22655cd615b82d4ae6707f41ee916292d70f1c4b545038a061dbab98c7e12e610c6e15b831aae631fb43b7572f87c60404a425689ad12090a877c7ab21dd0c6e1a6831aae5b1e7c400572b8b0e0282b94c81505860e6ab93c49f0b5d057689a9131234105663818836800f05740038158ae4b0e9ca1457238832420a14cc0d705315c863ba928cae3f07040e18244ae3b219cb8cc363080953362e294ccae1b33342739074ad2b21bcb4a570b8c261cd2a8bc57b24dd0a660f882989c1b545c4844d13817a344cb838e0c84d309a447e57098d621d6aa2fc24528be092ab83c3c70bae44e41f980d7121244d4898819129e650ccb78c14d0f421c0c8af56d787ae5a561b68404ad1b082c159482b8f1620aab2cc3e12cb159f61ea8361080923ae1e788eaacdf19e431856658f1a20aa70ec85329e1378e06b887a9b7338746dc83cd1bc5598e89b93a0ac8f07f48af56438d66092aa25c3dd03fa0d84b2188c1137e53cca1987a10e06512ab21c36107a6175c72a819101ae0534b1cd639272558161f09604ac730e54919562787c21efc42e95dca8d71c94a354d898ed63622aabc8592aad0a8e1e0951881670a8c059545f8092517ab0fc1fd25ba514c0cb9392ab4b21748c155798b0e202218fc3cd0f560c7c9d2557586660aa2ab5c2bf0735))) (q (ReplayFast.packedGroup 6 0x21e432b82fcaf3b06048aa95bcaf3701ec1255799a0ea3de411090429fc3192c32782f891973f847bc88cb21052f060da80fd17815e5e2e79795878e4762bc5ccaf0ada32c2b8cc3c723d95aae66d856d19c52f2e0da819d06d60ae41a195390fae2f020bdc17b0d6217ac1b5886f0496093403d81db2d56125c24d840f17955aae0bd86b106d609340ed824b00f621bc2f5841117965d728dbc3d507ae46020bdc17b2c761ab43fd87ed092e5aac8db56fd881e035c9b78d63086a0be430d861305720aecad58dd3110655146aa978b0b9e0f1c8ec83a31a05565602b9594ad570ecc3aa86532dd64dbcaeb51b782f61ab424b963b0fda1fec99c82fd00aa46dc3aa55459aa2341c68254fd87665bf26a3c5b50b662cd26a1c3b70dc620ca69dc59b2e3133ce69d8d471a865aa467954678b9e53f26a6c14501a6077c02c95450fde5652243c2bb090d35063f782fe9a331bbc21a4487872e0af4b55417b80fa10442f5817b090e21bc3fd8bcb8fda2f0646680f7036923361da961705f60be40e095bc890f05ec3568755236e12720bdc3b5058e17ac0a2817b0ad6121cb2a886f0ff61f843f68d6305fa0bec0ef82b5072a0ae40da964d25663da45e58bbd09ca23325decbbf178234645de4bcb9a82353468c8d6082f721bc0a283b50d5a1d5424e936f002e1104221841110b217ac0da810126b605ecb7493fb072a1e0c17f417b876a05143aa849d201617ac0da819d002a05ec0c485c90b6216849b786cb28ce347436193cb07360ae43ea97972f2a0d2c17e8771189213945df8bc1179a2f2c1e891ecaf2b31242729794af2f4f2c22990951ef23fd480b9043213a18ec02f831903f15e565df8bc1179a2f2c1e893dcaf2707040e18248a75f07049d75791a35e0bf20c7c5d11126063abc7c6c305cd5e3644189feaf175264ba983cf18e55de66798cf91a3233d267bcf632eca355467b97791a055e2630d86290dfd526e309949aaf0f174413a818eaf0b0f141f95781a35e5e02bb7c2eb2edd5e0e2db85b518215e0629682f50a555dfe00980110205387e2728e1ea8cf519c3298754aefb0ecc17d55938766564abbdd13b2cb54036bb290a1208a424c7bd847920195d7e2b686fcab1b18c4abec02902d94ebe0e18242a6bf1ac4baf849d093646049b7835d049940ce0e0865520661bfa982c3b3275d41ae94f84d0a0ab09dcb945033876609e40ef935ea04f194c216500d844a33ea805c6532b19402602382fe8f930f843e497389f17463c0c84f6d8ba209d40c842e785ce55f27b2c81305724c127b0c5cd0be5220e7b28f6d1ec2087c11588829edb3d94116822311053d867b0822520113d967b28f6d0436089c4414f6da0aa08747c54f65a04e40341108f64978b13ac26e8bc49ec740cc7b1821f04563db27b1cf63044a402a819d0331f52087483555958766014402a9594a08f19843484f69aef640f4823822d1ed15deebbd8f7d04463dcabbdc225044241e2bbcc3c127b95dde2aa84caaeeb01e403d969eaee713744ac57718b6e596abb7d1af05da14c2bb6c5b70b6a38a271ec4eb1c795dae1da95bfa2ba4d7eadf839a9fc73f44bb08fe3214a3dec822909300664d7abb4c9390be95d9e8a683f4a3db0e8c8f6965aaecb5d94a4c48cda13a3de482188cd20e95d96ba99763879e0f2c6da5761a1263dec2369084aebf1ac4123975da6de1272690d13b281d12d68518fbd21263dec84284b508da3482badc5d1078a5382a3bd0a11ef6119c8474d1d876a1894ac094b09a330f0c1d082512db251dc8ec4d07879e5262540d75320ee41147bd8221184129865398a61281e2a025d9cd1d17663464a208d06a8ef24242c9859511f9372627584e51b91393e2728d689ac716dc2da85b31c9d35566aa8d6319f217541e59476aeb303440da5757831200b42ce8134aeab0f3ca3b57538ba20f14a3b57518bd60ceaba0c5a909b54f360cb8dd305764f32b95c3c30b9a4762b8ec3a107462f62b8cc59f09a1562e27584e5197515162e685448037006cac5570d98ba31cc65b8b9d288232b2b83cc5d196e503c65651a1a26244d412d83dd23411e062ce876e833f1e040cf56658b8a5992164c3c30bae203c1cf825127da26e44e088dd1046224454d82c907dd5666acc81a0ae0706b45d356f18ca21beab5bc5c50f0a20bab5ac20b0e620ab2ac3c1ad174e46c6ac3830182660f6c8d885e510965ad415883012bb23ff2b5ad60502655766aec8ca2ac5f1724b1756b1874644e244ad30b112a4caaa67c061299d5abe14f8334ad1b0d841b382c4a4275d049098630ad0301c4b5880a0acdb0d940fe92dd2725593e32c879eac6b4274821830d20e9587e03f919aac071a7c4035599866e0e6a7e4c1071f91561e08291b103694506a099140a70b008c15f9384a9870dacb1a53b983ae59b28d8c1a50266477467387031fb232cc67483a3277233327ecc3e710260ef48ae95e092e7199c8d88692866f0cdc4b94fc59f8a3f629a9d35303da19544164db9811a36e26c4d60f1b1207b2a11c5e11099504e011801d0205484e909802702053ede26684929b1b071c014801f02de0d226a7c2c50735345e37a8cff8f1620b24b9c12f0ed71dac16247678b8a14aa380c59d24890c7e20c90ea853b0e8c1a692f7229a26a20e4c155063d04ce6758fb70266) (q (ReplayFast.packedGroup 6 0x5c74bcb8be92e56305a25bc5ed177a1abc12693af2a9a5d7421981db0496218c43785e702f62164bd387030e4a42942698413095254d406a96c1096e0b7c97f8bacaf4f2ef4b38c6af0ea93ef62e793f8977b2ef42f685e702f60ed47de875525de1c749718f692ce21f843f697a6af5f12a426957a78bd6162c29b8bc512e341d47bc9043213a25c484d56718bda05ec2f383b51f7a1d5438e92ef25c63da43818bbd10c6216497e8c551ac62f147e79095212e3de482184d908f618d402e83cd03f14bfe2e796ab2f160e8c1e392fea5fb424c8508f7b1fa211e40858bc29f7b1a8c3f5874d2b9e524c15e8fbca14f0e3c1c382f8977b21bc35692ef0eaa218c2f6817b214e15ac3f087ed0b021c749718d6317794b8e9ea821307be05949874bbd876a179c7b492e309a6125c20984a9267243bc06a82f905be0ad45de52e38bce1044261844521de233494f80b707224b7400d930ea53f0ed40c28487247943be1da801725e20794854c2bd2a69429e35692ef0eaa126c9ad8f690d5a126c22084c3093a4ce4a5183b50bce27fc73182f905fa060424350a5a30221ec8e64bdfa53e136a5e3c5cf078e0e848e94bc18b9e33c2548c061136d2a3e2e783c723a517b63fd87e306be0dac3fc87ef10c621bc1a5817b10b22f7c381872527aa2f1c7fb85ed213a425484b909b1ef2410c5e0875f08f6198c54786d5837635a469f8a910da917b62f6958b2e1a302c1fa83c725f93fde8498f7b214241141128bc4978f114c24e967126724f2c7fb90931ef6428c85090a91fa24114853810b00ba18f40fc8bcd0f562f1a7fbd78b18aa0fd41e385cf25f92f7e3fc875497835c345ef83c317813f3615690a51ef642148508fd1208a11cc14982251a952f066b1970d2e3a0fd48e9890b0b9e44ec6788bdb281e304a547c08d1976317c63a9441198918fe7bd9085214642848548ff71fa2411402e863f08e60c6411281f893eb16d42d98cc8919717dc3cec4c107e91e26011801501a905ee0bd874b0e4a1c7438b879d119627d43c48a8f29de078490982bd24552a3e2f592e28c830af432049f582f61d2c465879d0766259c0a485c7028e3f3420a840f0f2a14ca465c86f10c605ec465874d0f3a1d2c2668d6313a205ec3a6879d2a6640c47b4874b178a35341d989670e0621642f589e31cc62f024f1ca8f2aee2a8a4e8c49b092e1fb49b794ee92cf0704bd348cb8bd606d43ce83b302f6133c38b871d099a1c943a6874b10b203f40ce819710c60d7c3f187fb0aca58ec6a68d63085e259c1cc88cb0505259e6a6842f032e1fec3f185650fde0d7c0ce80fd01ee0ecc8ae979d260a232e465896713c6279c4e889df13b243bc4fa496786d6562c4b356fd8b9220ca6dcc58709351e766dc97af0f2a231a3c4c79d0f12484a913c7b9100936e62f5886f036a05ec1da81972f5e02cc266874d0e9617acb7e824b049a076c994936f244e0ae4b308e67092e162c6dc56fdaf5e05ec266874d20623da4b7e979f178a42547bc908d0646420ab7ec3b510c621bc0bd84cd0e4a1d3442c849b092e59c42b587ed26de5bf40a282fcaf5f05ec05985eb2f5e4b8c07b80fd033a1e543fd9511076a05249e684150b5614c402895beaf634dbc24b57af8bd6100c0da817b01661334392874d10b203f40ce819710c60dac3fd90312c765eb41b584031ac62f144b357ada7960b9c77d8e6f2f47089476f5577878e1362a1cc5a70b5a13426bdc5b70b6a35ea463d761279905ee437817b29c5109e2ef94b28287005415d8143118d05ee07e80f70bce109c0bd819d0f2a0ed4b0585c7279a0e541cb804d22aa56fa9e6c3b52aed440e0e081c505013f367e693cc884f17ac21392e289fb110c344442782f6179ca59819d01fa03dc3fd83b52aee0524a8887950ff216ac27e85310eaa4574016842725394156b0b82f89c9f277c26e89d882f721bc2f5817b0369232e0f081c101fa03dc1d98bcb1ba64154318417b832e03f407b85e7119605ec2f594b322061d5481394392a66409c0cb819d01fa03dc08083b31c9e5e8c44197ab2c2e0bdc4ff95bca8730ecc1b587ef2f465eacb0b9439050207145e557ab828a034c02c57a99ec62f1484957a38382268c0ef8bcaa20721bc3fc87eb0e9e53bc0ef8bc09c5b177c71650edaf4643b422d9102af4f071414157a588b23e7abd1c46708e6435a6e8c5b50b663742bd0d0771ef6089c80c4b618b6e16cc5b0530987464c22bc7c5731745302e60984dd18155d860269226aeaf15c45d254cf8b3a166c69d856308a151de33492849b7312dc7378ebb13363bd25e5c3b52b7a585cbab48cb91960dac357886f0bd606d40cb80fd0202179c43194b31796347612587552936466a4b3c34b06be1f8c3fd820f0aca3474850908f1ef63fdc854904528ee08944b34d1daf160fd448889390bea173c2e68bad18aa36e472248cb90de17ac0da8101033a34740cb80fd01ee179c1da817b2966232cbcf8e4f1f7a3da45e28f79212a41d48418ff5208618e423994ce9f7b1a6435187eb0e9e573c0e383952c39232e431835f0fc61fe43fd820f0eaa409cbc495bd1f7a232c5e293cb0caa1bfc40b978e9f7b3fdcbb090a9208a0c6464d4e4fa8764c749b04c0d8b6a16cc6064bc5978a393c5e144b7a10a3ef48519477096e32eabcfd1af085a) (ReplayFast.packedGroup 6 0x402c24e8d191f9912d6bb284b496a715c42b98b52a4f3070c93c54a39ef20874821503f9eea40fc11090709a5f173c2e885cd1a5d524e2d384d2a8ef195c21a531381ba341a982c5cf0ba22eea97fccf51a06061c67c52fda39a1352971c0dd2bdd35f67b48d7c9f533ea424e51098b4e16b426b50a9a86e17dc7b6895f19f25dec6814ff78bbe158231fc3b312ce398c31f4d19a39a34627f1c5a32e813f4604084509ef73e2c2fa4d758d0e18c243fd36f2bf610d2336c1c70cd9050e0a185eb10fd34661248d7c93a354c4228466d872a0af4b0e4641aeae2e7a28ed78f173d13ee2b984dd199112de8ce855e85c316d42d98d7482f73dec8229019043a3f8a0a1c17b0bce050c1d984fb0e961c9438e871712ce147417086410ff61fb43f0857b29de12dc0f0925f09a6574c20986308c830b8428e84fb02860ecc3a589670e9a179c0bd85eb0ff6190492f84d32f3e104c3f687e122fa574ca9a464187661d2c4b384111cc653bc0f095352d82162a170c51d0b0e147427d874d0e96050c3fd87ed0fc22744a7781df03c20ecc4b38411088a18fca9a82e10a0600b490c80cb050d18fe1d9896729de0bec0f090a88a3b13ec0a183b30e96259c38b874d02f6147431f87950c8220a4a7781e10cda475c92f97808cdb179c20884c30b8e0a52320c7950e965dbc97f463f82f6050c27d851d07661d2c4b3871d0e4a1d342f3863f2a664b8c7b4864109a65e7c209917d1fa254d4b608d7c8c8313ec3a6863f02f61c9438e81432a664b8c7b4851d07661d2c4b384111cc653bc0f095352d8235f497e463f82f6050c27d851d07661d2c4b387170e3a1d342f387ef0fc618fc92f84d3244e574c209917d0c6118fe208817b09f61c9438e836b25c61f8c1af87ef02861474431886f07661d2c4b3874d10b2489c8be9535057a5b0428195550cda18fa28ec3b30e96259c3a685e72c76127422294a30986398c32094ef03c254d440a82bd05f6147468c464187661d2c4b38e630fc6346421286412a693466aca83b326de0a0ca6c930489f7050c1d984fb0fda1fec72e85e702f6524c2f596831a323fdc37884d527a2162c25bd0a5029212dc17d838f057644227fbc4fb1c8b1fdc3aa4d1987661fb43fd8e5d0fee524caf384d70eaa4fec2d482bd2e6119b66b1978b2d5619b42b9857119a919b61d18db71c8a173c5cf958b23a513ee0bd8d191fee050c0bd85e7262654cc27d979f0cd93f46a1b90a1210a3dec7e8908f00ba49daa1bd0a11ef608b483b4d7d9afa35ac2b68d6c9afb15cc2b88d7c9b0335cc2b98d80a7a35b04225910ca2fb1e4c8be466dad0613543aa90a51ed22f143368fcf212a3de4821909908f60a4c6a5466d978a19b413f97a8a627524c1d986990d461f7c3f5874f09ae259c2d495d322193fde0bd8d191fed4bfe0a49304a44f5654217517d83c21972886c63104be5a1a7fbc7f90fc60dac3f7834b02865a0c0bd84fb10c621bc2f3885909ae13543aa85a90b3e429436586f12ba61b546b194932f524f2c4ff8c55277e5e2cb5583a3104244ec1e394ba8dab0ecc17596fa89f7179ca4995e70d5a135c24e85a9094e13ec3aa86d51f531bc41d9900b26de10d4881805529b92416a88900b086a01540c446d58de20ecc3f787e32ba64fec0e081c7038a0bfc0a496ea842f43b410b44b785720f7ca1b969e842f3e54bd28fa8828705ec10b84b70daa24143a687950ff6050c8eb925f0292396a0a1c57b0285241636a84b7042e179c0bd87950ff6241426d81491fed241636a87fb0fee085c2bd817b096e050e8e6824b076a2414a548143071e4426aaa930e9fef16a42cf8e5baf2214ca36ac4b7042e05ec72d874d0e4a1b544148ff724be54427fbd2c5214a4c3c125838f12091b5672d871d0e4a1d343a582170f2a12dc1b5835f0fc60844bb78ff727962f1484b909d212a3de484d90430ce21d7c23d86d49cb7085c0bd8d198bce135c27dc5a92a2112de10b85e702f61e543568587093a10940a48d1909ae1d2c27d82fd03824ce425b824a89f7179c3ca85870d5a052468c84d7093a1094a51836b2a961e541da951105fe13ec0e395349a3316a42cf852e842f179c0bd82170e96135c26a9493094e12a468c88630ff61fb437f97890caa0bf4853930f010256f268cc17b042e34643a585e709ae129c26a874f1cb6218c37f87930caa201485392c5261d396e0bd85e7042e1d2c68c902709ae129c26a874f0e6e218c3f7836b06be1f8c37f92b30caa5ea49e58bc5213242748be8f79213651dc8414d198e96179c26b84a9094e524c26a874f2bce111472d8d19093a1fb443186ff2f121954ade82fc9a33194c37f88251a31396e3a585e709ae129c3a788630ff61bfc329849c9a330edc68c936f002e0154acb87989c8b2eb4ac591d51c8a15cc72d466da21a44248708fc71fb63e8c83184730cd938ce1db8832977b5da44df45eda9f617d225bc49b29461d549778e630e2e48349139180842f2ef42f686af2a9a092c0bd85eb096e085c2c596c110f62ffe3aa92ef0e3a1c5cb7c4217896e1fb43f0856b076a2ef42f686af049a076caa6824b275e218c43785810eaa4bbc38e817b10b2358c21a8497086e10442229535042e4c4cae994b1029a13cc9868bfe982f4f444ae4bff85be305c7198bff22eb17cc8ba8546982f))))) (q (q (q (ReplayFast.packedGroup 6 0x12d606b93cd27aa02cc80684b5076a0baca8482e682f702143fd835f0ff20dac3f7886302861d5431f80d1019a031c4d1978902f603b43a7417b93462414171931509aa05f4299849d256612d40bd463f810a1fe40a187550ff61f8c1af87ef10c653741da8859023e4f3407680f101d203cc1f4863f22061b54140839505fe1bacacd95bc8dd7409cbd586eb005610440b6856510fe3f3236ad6d10b421b5231fc35f06d650ec06b93cd0eaa1b2c1a58d7f2c76110424e93390c7e3d8c1708cf68c7f5e2c540863e9aff4f346ce84b5201a3d8c2d985b71afd36761da942b05d649340c4949b299d3616299852f09024a726bec3bd2bc135ee1af969a9acb0d7c8e44d6186d657ca6afc3e32311355601a949c9a2f0eec68b4d49876a52a2684c03f2785140e07c8d0885870b0c2814d3d8e5658ca68cc2252701341e1e994fe815f2dec0574d0387464f8a67ec5df28c933e62eb9474952701e499248b780de22da534c5b7230921fe24e841508223fdca5d82168e9f53ec375c3b52b7a585c17f463faf164f74b5544c9995615cc65744b5a796210a0edd7ad108502160a18859010a0ecc0ed87030e961d3439289672a6603440d1811f279a0a1414380d701da03a426684cf20624dbc1cc84972f3a3da442188630c7e35ec5a941db8286021406881db0e9e12d42e496ad1c6512d60ed8143010a034408f80ed01e61d3cb1e949707660a1c1ca828503be03a406b93cd034606b442c8d630fee1f7c3f586ad25ba233417d9195082a1044a598ff70b9652ec2f9976512ba29a454196cd14ed076e0a1808501a2047c07480ed01e64f341d991030eaa54cc37581db0ad612d41098f691086566c7d444b58eaa1bc4a9993cd07661884aca81891a764d6c9e884431af9076e04286f3028603449e68d630d9654cc08f80ed01e6035c0d181ad10b212d47b4821328760ae40ed44b5952655142f984c912be526489d8cf92446340a0edc0850de2050c06893cd2d3a10d40d686f31ac61baca99811f01d203b406b83b32206068c31095950d3623345e5818905ee1dc43f6814d0b4240cca1b9787077e33f467d84dd2151021643184b50e4a1d34381814310b20214bc9824b2a9a09340ed887f01ae03c407680e9099a133c99483b51a0e52a420a840f092e358c5a9856b29761f142af4d0785721c5c731953d182f54d4281802c96a72d4c5708d0715052d4e33683d313c70f44532487f896a1d34042954d2f26050c08f83b502fa34642088143096a1d3404297932a9a0ed408f817d035a3464a4885df049a076c125872524be21fc21889e32a22305c5a982169a33398ca9a82bd05f5305e5968b1d15a62bfc5588bffaa42503a4f1c74d0e961fb43f082fb2ba60ae45ff4085896a1d340a1808513c603b407484cd0936125c1da87ed081e4ce4877905493c7021425a874d0286047c6c283b502fa031c91e887f08221114b0b487f9b7221fc24b44c9878e0f446a44085a9ba12d4392874d0286216404280d701e2131c26684cf29de40c46b18f6910864bfa042c85929ba12d438e87250e9a050c08f8d85010a104426484c326b63da41da81a3018e48f46bd82b9057a585c040844d253e1f5468c88288cdb173c60b85f2856b15447e84085896a2164a6e8143023e3614392930d0e9a1c0c8eb925f076a068c0be80c7247a071c15a838f072e0ae49ea8f691af6278cbb58e63010a396c0a688430cda5de45408f6c9a3b177c8354d199a5e15ac3f085f3068a257c4b4913b11225c1c54091d92db20e8c67995031b392a061e383c3078236ea336cd671aca34f46af8d610b9e5dca25ac8630286537425a841110b219b43a786cb1c8a5e241da81a31a322a04220849d1a5e241406b80f301d253bcade8d6326be4dbc96082fd05ee220c3b882b91aaa3154bc597192d55241632983b505c64c544824d19876a03b4a348083262a047c1259511247a0ae468c4a81828612d4208866d03465e24a4d84510bbe5b045408119018e03349df879311992a06a6e88591c8a12d4a4d84512ce6358c1da97890e9e10440a1811f01ae03cc07495bd03121684540824b049a3474aa081db06722f2a540d35b1ed22a4c4218a811a925d5467c4843989615cc623466d8eaa1abc35187eb0d3219b442144b590c6050c26a8d3b076a04640c48145027e03a407684b51cba1e4c37f97892dbd12d6a6e814309aa03c469d83b5023206240a294ef01d203b407980d71c8a12d43aa55958c42188cade44b5876a358cb1d86af0d461fac21788cd2b9e105415c91971fee52ec25a5541a936084c8cd954d0572550437f554ba2960bda949c3a9103d39160a1929301da03a4722874f2b2a09340ed954b08221fb446655959c8a1d3c0a1929301e603c406b856b29ba552c9ad8f6910c61fb41da95cd056a0ae46bd97652ef1552e72281432526218c3f68e5d9a7603a40768119076a062472e95bd29f7186431386fea9df04649e652938fee050c26a8411023e1d543f6804d2526031c1258083119953760d68142a5ff2a4caa285f312ba25a4a3a889125fd361600c80171cc60132549c5cf0ba234124f1ca93152a13744f14d5da86635749d08d84a923104ca4854d9ac0e503aa5dcb53164e15b45904fcd964e2bdc59896a914dd35562f997651aaa257c68183a32bd934669598f691346) (q (ReplayFast.packedGroup 6 0x182423b909e8c1353546dd435786160d5c47b860b22921822305c8f911ee26348a4860a8a63114c3f287df151614c40258d7f1aba2c8a6bfc7df0fca34fc545853100aa012c3ec87e700ae004433b88c905fa114c591843708a21f146208c431b3a35fc23b8faf059a3d9a591cde91cb62c8c8824e5b88ca11dc8804de99f563e9c22e8fa091935a84110821b1ecd14c65458d3f0fce1f643f287df1a9a011c0248a8d25ce1f1417e85311192427c845845308d2448c7f790351afe0b342898de8951b23245464d4d9a9a3e6c7d584691f4d35366a6847708e243aa6a6d0f108da443a545c7df0fca42ac5458dbb08ee35326ddc7df1f092c8e230910e9193232421b845d16452a3686f910508d22c8a545c4531b7649543ef909095132a2c546834d15113916a6a90909c43086c8284dbb8fbe1f94855845d1a9b1f7c84f4d3f8fbe1f9c8404c19a186115c85f4b2588d2117486f4b23a1d6115c8804991a18243dc8178fff20be0c2c16683568c171df43059354919343c422a910e90eb26440e846cd8832145a1acc1b30c9a1f943ef908b215611a484f41d3a0fa143483841b38366192435387df03a60d64a308e2086b3074c1ac86a90c9a192435387d90fca1f7c3668d712cca345c6b58d3f119235a2366c7df0fca1f643f386a70c9219341ac81d310ea1b346fd96651a2e37cc6c88df111931b7c60c46cda9d633120e9c35903661aa432686490c9e1a9c31987e70fb21f7c6a68cab0d9a23246a981d306a2379a464c6cd0fbe1f9c353864f0c92193435481b306b232ac5918d57069a430486890290db61b744644b238fbe1f9c35381b310ea32aa366c3590fbe1f643f386a70c9e192432686a90366353465587a10f8a1efc6dd86cd1ae621d61a990808d9b1e843ef87d90fce18cc353864f0c92193435483590366353465587c50f7e36ec1d183c71c8a35b45918b2506a64fbc86090d321a240a448487750db61b34898935d1072245c38488749c8b1a9c0d98cab1c831e842d14dbb9bfa168c6fa4d4d99560b1c31981d31a9a326c15c912e9a9b0d4462341d3a182434481486db0dba010c0e945a3878e174c2b7d44526110d6635186a719861f7c3f287d90d4619346a690f106b215bc670857119b2168c673456f8ade33821acc6a30d5206cc1ac8c510f8a32d41a88ca49aff441496292b3200a0c2c8364d4d8d521a8c6a6845718a21a8c0d98359196a0d4465287df0fb21f9c353864f1b761f1415c82f91afe42425a9c35118a10d661ac87df0fb21f9c32687e50d4e1a8c8668e5b1c82397c86943599b761f643f3864f05fa1f7c35386a30c9a1aa43f290cd1cb6314466c856f19c21f145a98359008e39148604e5b9b761f643f3864f02920bf2722c45708e2431492a8f8e9b771a8c6dd8c929c67173c5de93f89b771a8c0d98cb50fbe1f943ec87e70c921a9c32786a30c9a36ec1a990cd218243447228d9c9b771aa43518c509aff0e1c1c492c5239a0cfa5a9ce3308e24acc812821d20a50d667c3850d1f1906ce32486a30fb21f7c5a981b319da0d643ef87d90c9206cc0d68b53175534e67ba8c1788ae3dda1acc7df0fb21a9c32486a906b206cc60b84ed011a06b40528fa6982f2d4c66243018ba217d48e294f283671a8c35387e50fbe34e41808507182e06cc6dc90aa982f1f7c3f287d90fce1a9c327864d0d520d6418080a5182e35fc2868faf2076089c86943019a720d6432686a30c9e1a9c3f387d90fca1f7c6dd81ad060139162348e649aff35fc7cd4301982e0c0466c4e3388e2119485e822720550c067198cc319c215c40d883009c6713e429585bf060230246618ba9011a3e9a6ddc1ad1b7538362d4859f0a55168e2df852b0b461812679d10b223214348724c0999e6302426e8c0e99e713ac2728e3a983333cc8924301860230626ddc6a90d4e02926dcccd919ce15cc66145ed8b9e17b26bfd02f044e430269cc6490c9e1f9c3ef8d7f0dba1b6c69c8c60980f13a42778c069b3b405c88e82cd219135fe32487df216935768e687c5256535363f287df2155305e8669035044e3eaa1acc6a90c9a1924351864f0fce1f643ef8359182d34e61d693a899ef0e44202435998a2312436d83eb224a434481c90f5059a010c1ac936499e7448428690f4982f1aa43ec86490fbe314c5a9c3b1105927464329462920b170c0c4487fa91a1bdc40b92c88e9f38341fa46eb8b9e0e8c1e385f512ba257c4b49131227622449fc881f07e21e843b8834b10091b5615e97152a1d18fe1d186dd27b65b62299c867287912d63c78e3285b71d0c44689628577219c8b2421187ca21220f4c72d0bca13420f3c9d109a9076e1e8946682f70844107861326f9050e0f381e90022184c10a40cd8ada30c2042c143010a2164a6e88630fde1fe43fd817b0e960b6c08c872501a24c3406380cd06d60d7c9ea834b076a05f40d183e92962076c17f81c7057612d4b1d84452b3600b225ac72527aa1c0c25a85df1fa65244217865d2a6912d669793cb188a31246798a8107420fc4484890b226a44c489d883d1aba503c69c41dba6720b9c24e853103b63be216dc17b0e961c9438180850ff61f8c1af87f906d61fbc43194dd02860ed442c811f279a035c07680f1099e03a426683e90936358c25a8d4d22060a140f082db182e10545a9855f2975) (ReplayFast.packedGroup 6 0x1411b85230cbe37a4210866300c6205c2d685a70b42070477a8f051dfe104432a82948843108439f8efa884308647798607006e12c4210917912ee1a5477d46eb8b6e1baa2a9c5530a51018e01e80631cdd21de90684d080c7001411b8efb000a086440b881508ce21dc207865b241a018c7318694916f1cf478048779de618e401b8219135514a640a88130d0a0cf43ea40059dbe00f40028e6e8a4339d423a8e76887711ac73a41219bd2048431b8f0282433bdc23c8e5b0d2100166dd8005008311e477b4005843222dc6dd80050cce01840dd8ef3006e18e421d8f030d2618e401b840712ee25e48bc8899298e4a1c020808f0a0e3a9c02982eb0296048443b80bb02fa3a1a21dc639102a204417686590f3e141c2119167087d00166dd88b70432205c2d685a70b420704207865b000a10ec14a8f0529a23c0c3f78f06887700146f480611dea10ec78191fd0a4110ee31b94d11e0a19f4780843b1ded148632d881510220bb43cf85290a423a9c9958ef8800b37a4030897523e60014780867f25a23bd2002cef712f222644bb865b081e018433381bb102e16b42d385a103823974732808f000a00c40198e871d4e535c77f86350d7210ec9468ef5052a4c44782875f1e0539966f4810d1d0e535c77f863508763bd422191ae9cbb0bac9678ea69c2f22644bc86949bd73ca42308f369b7722dc11f8efa964311b479b48b7807a22dc1254af790e6200245bc69f0382193c21985231de2205c40a8de90c6222dc77a499588da3c9245bc5a70726204c1cb85ab116e116c4ca83411e0a1acc5988af7061a1eac7778b270fee157a4cac8b708b616842d587df0fb21f94359852b16423d142868f52916f22dc78e87df1e4522de77182192516234449392371e321fdc7914523807a39ba219c817102a1044b37406388ce018c93a4347806200cc740412388e6499a035c7ab1e223bb41858ec6807b0d1c732803d00d63e343418de91e7901ae3f08f06807b3974732834708a608f411a8241043200f40358ead0b4e16ac2b4843324d2141c29181231e223bb47638eb324963d42091c38d072e0bec6dd8393067e26547708ebd1e123aa47878123116d26566dd89951d723b947528eeb061e150c1678dea932b0c3470b8ec51d423afc31b82cf0ebe26549414e17a546233c4a98e170a863cb49258eaa9c2f0c3440892491c2e37ac3d887751d6101ae6dd84531f5e3eac79384331e123b9475f8f2f0a7e49247558529100900f672e834708a601242d385ab00ee00f42b1926d257e442201ece5d1cca0d1c11e823500ee10442298049073216b41cb85ab03824a94050811b016e00b409081351e763bcc203846b1d823b9c7858e8b1d3a01ac95181bb007a02a494d4f3b8cb64bd272ec34708a608f411a8393072e01cc72e92c506823cec2a88f7524da442279ecf3d1e3211ac79a4f3d88de11d478b4f3b9df20d1c73284751ded39767328347047a08d410c8fa908a63cec75684330aa6148c72e4f3b87260e5c7c6834123723ea472e8ead9d5a117c2358f129d5b3c9422c8f169cbb36ec229843324d2141c77a845f1e7a3ddc7858e5d1dce3ab479d830d0ebe4b4c16789949f1b3e347d44faf9f5e11642318f189f5f3c9c2378f129f533ea47d5c46308be3cd27d4cf2708ea3c927c6cf8d0fc23cca7c6c45f1ded3dde31b8f3a9ccb090477d434784823bec732823d046a08641a34f638b02157a72ecee700de3c921a3d14907260e5c76f8ef10cce4a8c75d8e5d12ee45e41a383411e0a0c3490a928300ce3bd474d8f631eeb12242a8919e9ec7012477c8f631de6196c24284309ec70004024928f234e49c475385071e060bd491643479de239744bb917923e6205c2d685a70b4207041a38ef924223bd42088683052a37a432a86591de63bdc77f841f1e050d1e8f9834724223bd272ec66703823972732c23d046a090410c81c112ea3bec76f8ef10cce397697c8f031cba3c1473287db1df1399633392f91e06205c8f18ef30d2a25bc33e8e639e02397e39e8ef69cbb199c97c8f030d2a1a4c31c8ef31bd249a477c8ef724fa396e39e8ef51c8b19fc7804de9902e20540e0840f0cb618c220fc63d0a1a12c420f4dbb8cca199c7724d9d90de0da45ab4c1189c61b6c5344c0f9822306c3728c0e98231b7c36e8c109aff1434321877c9a9b14ec33787b0887f199c349406d80da150c21f4b238cea1d3435a4a8b8cce4b824c8c3952ae92636a8984c1276523e61e1829b87e60dd414d48f78e1a1362298c4ef01ba14c2458c3c50ba2474a305c3a90dba29a2304c8132add14c62e885b729c106ce0d986770d690d5e1db85c12809022e03992c2800734fc3f387d90fca1f7c29886090006022c1ab823b20d10d5e3ef86090fca3532045c7df0fca1f643f38d3f0a621824045800321d5022e3ef87e50c12114c04592c51519022e3ef87e50a6218241ab808b048235321abc7df0fca1f6469f85310c121f9c001911c81171f7c3f287d91a7e14c430487e70006443c286821901160b341ab900281171f7c3f287d91a7e14c430487e7202e000e10c84531a9a2a34120823b25ce4b1429b860b215611a487b902f13223ffc47b830b00d622c4001808a8c17417c234906c8c131f7c84f87df0fca42ac3f287df0c122c8c22e8e448c131f7c3f290ab0fbe))) (q (ReplayFast.packedGroup 6 0x184c30e86fa852b191402188751afd023e02e810b08f2023a090c63b0d21029e80593110311018e1d486dd0b6e208202bd095045241d2020c6bf2e161bda01bc043084500160028ef680671f042af4005806e001402b85ad0b4e00cc020848f2972028a020c0371bd20104341867d28710106053804100c61a2c01b800510524792053c041006600dc32d80050b4216ac0538420808300cc01b865b081e205c40a85671cf200dc32d80330ace50e401b865b006647fc77c80370cb600cc2b38de90cfa018c002804102420d1c75389950529048601b865b0066159c6f4867d00c600148f282c700820bb40904347806e196c019856700c601042888f0305db029c14acef51de23b7c2448f0482433c0c31b8ef51dbe3c14086c06f0ebe4a0490d877c80c700cc01b806309223bea031c0370066121400280570b5a169ca6480a280670d1c21d83471dea070401b865b0c0e3b7c01b8de90cfe22dc00291e51cde070432d86070d16107c08685a7081e168440b85ad052a1234176834700c6197c02080610066023c44c8979024112367378347006e37a424686871de912361a3848d087710ec77a448d868e3bd401b8de90cb6103c02088170b5a169c2d081c1052a19fc45b8ef11dbe01844db8f04868f10dc40b8037081e205432d8e791cde043403180371bd2197c00291e500823bfc4d18e8700620d1c20f8920868f19d4780866b2d86045e3fc8f06821b018c002810d1ced00ce34580370cb601040028033022e268c8598eaf136e26547864117806e196c020800500620d1c4ca811680c7018c7378005006e4ce43658399071a0a1c2428037000a015c2d685a70e92134a242c037090a46ba244c22324f9045e7468e851d262a447444063822e021c01b8de9091210ec745849b00c5122608b8087006e37a434580630886126a210c9950a5d045e01b8de9022e1a040318481091a197c00291e50082108439f8635083e1a444ba91f31dea484476f4421806e018c2468efa883f021c1cc83932f5a5b1208bc03700c61204a1c4063a35e00de24480631df60704244841f0c0e18cc00292b3006e018c08b80871dee010439f8ef31aea45e44bb86952d8a0cbc78286630d1d107e7798ef7006e010408b848900c63bec39f8d7522f225dca608ede806f3bfc01b8ef7000a268c77984b31d0d00de779848900c63bec08b8037010e12240318ef708421274020863923d2247c8bc889b12ee107c2788ea50a461cdc82344f18c72107c02084f1087e3ba2278c41f0912045c02081c10c0e19647a594d12166154c2784421808200146b4841f8912018c08b81c11df63bfc11286550841045e08b841f00c63bd220fc41f0911246e2d685a729911d2603893308913045c77a441f883e3bec73784891dfe148e2088817102a070432a8e450c61122677980410cc23bdc39e86390d1e25dc8bc926b00ee001473a89a31d0d107e3a48e6f1df63bcc0248005122e070420f86070cb23c0c0e0841f0c0e19642d585a10a563bdc258873f0d9612243aa85231e811226244850d1df11226002935b0e4a393220fcef7009210440208005102e20540e08f010cfe18c432c8edf00ee199c781841f09123be220fc41f22f225dc980491780ee122624480a28e9339bc77b8041122e196439d87030d9616842d58ef30eaa3c0c2588e3b09121d2477c49179dee1cec38186cb0822010440b8815038218c477987550962110c71d47498a56148e2868e4c89e3148c76141179dee3bcc21b8005102e16b440a85a71026070473281170c9e19d43188019268a13c43a4873509a640c40808eff0726204c2588b4f226629ca3a4c74d1e0d13c640b88110e921bda08bcef3000a045c25884b309e23d1c4d18e8c89e339947798117096639c208bcefb1d723a947328ef3086e01040028ea12062045c9358917123647cc49e8ebd010e3ac490884f10e7e3ba275eceff092e1cfc71d4eb99df6399475c8e71886e16b42d384d3022f00148188e871dbe39c400282251cde01c408b4eb99de61cdc0208efb0cca18e4a5f4eb1800a0414737807126653ab62d685a71d1d3a9640b88112e85045e08b93329d4316b4a494e9d80d24b42747d03109a53a2e33a94389ce339c47794e79a41a50e2738cef71ce212c425980051cef3a1c4d18efe9ceb4a9c7474e71800a3122732c43728713976356959a929f3b7c1118ef0880314ec4a78400935735c46b5877b1aa5265602993668083114c4d591af00822654230845b1e2d265673a84551ce101064d58453235e010473989951e2537ae6f58e789cb7481c73a84671e4926ae4d580710b4e01042d684d296433ab478d84551e6d26ae22980052695234e46989ab1e4e115479a49ab88d2115c79248d39e263c5c22e8f188083114c0208e6f000a495a020c0410877018c77d44218c0e3b7a0fdc8d303f5018e0e0864f086500f695994952399001601e8005046e108403186871bd226ac21d8b211cf110ee239843a935739c478d84791e2d148e02f812288433bdc2918005046e08640e084211356018c34386071bd218cc77d873f0d2225dc8bc8d751de536ee6628cbb0dca317a031c0631de935d601b930693573fe4031800503823bd4303c817102a10446ba44218a46018c0028237102e20540e0865f1bd210843038f291e8e104432a86308c0f) (q (ReplayFast.packedGroup 6 0x17dc4b48891003251540d191ef1db62cb40c38ad29e2f159c6044f0b88762942773c3a323b109d601580211e163c5c13a816d1e3627ec5128a1d142a2904568c34d073e5d349d04275ac0a17acab2802b004209d40b787bf1dce1884208840f15a21fec3fb834504263c64a47858a9e33204c2f295de95a3108451584110056008400c840f004e1254acd809d0ff249e41a2427590a21efc7858411082a178423685690ad60534757956513f6174413a85d10bf206441e78ad09e2f3c2c21d8f1710a2294451289fb14ae17441d18c1114653c5e785802b00423c5c1b5835f02da3c6c500ca2513f628745008a412cc6540a78bc02b00423c641f0816d1e2e3c6e20884150bc21ef42b44f1985620084015816f1af63c5e015802102de27ec5208a1d1e2705547fe489f8756227a785c1ad1dcd3bbe2db83a3116112ce25985f69ddb2144b02454982aa1522774c5b707461bf2745c3b91d153b9e2f284110042104c013920109a13b968ee87e12af5302660489ef09d62caa604c4ef09d22762603cc0909c6301a76dc411081e3b6c7d284591dc7119c7c94ee18fee1f94a7b4edb8822103c86a89b721f53b1e49b89629c8b0f947224ebf89820fc275ec8532ce93ae61f382b09d6b257489a93a09d6316d45814eaf8b6e16d45a44ea5a31e17c221dc4110826179421d4e93879e4e3a6f4c73509a92ac6b0884048a6b21aca3194610de60ef42e481ad1bd20624a4081a50c4200847528b57080a0f545588eaf1d2614d435895829d5f21aca3181ad077a17246f48189005600642928e8d02952ac66b485cb149200ac00c8ab108421494b2a814a956327645588b1d14de476c5694ea590d6518c1de85c9035a37a40c4802b00320bbca66814a9d27104420784949d1b1e3c43394629d1703448ad4e858d1a1d1a6bbc8131aed39e637993f49cef0eec379882c9ceb0eec9db49979026265a738c90b2a3139968b094329c8b1c8c1574e3b8de654b26f4c019004e21acb7680d49b3b0ef40c4435b86b64c826bfc3b705f535ee15c83e11ed535d63f8824891530e9c45492f69ad320442e491549a9b0dac0ea82fc98332c742718b2a96e313bc4ef4a9787a219b251cd1551472103c7918005071a0e5c0158019152e141c2898b711d6a052c17c80051db61044799840f1e461884010835f0ffa0dac7a4821518324d42573c3c728cd2a5e51c8a970b0e28ac2088f33081e3c8c22a8f3e952f001476d838d072e18840108b7115ce0be41af87fd06d63d2454b82151833087c7774b71800a3b6c0158019058e0b440a58eb49473103c79184150a5628e47a24b3b882610547a985ae964f257c57ed13b25ed123e24785f28d07172c2e785d10b9a1a0a565c3e11af52ad627285f495231e847de489f86d21012347c5c30d1e227c2ed86010e9a18124f3c24103d91a3e5488411081e12544f3889f004200643474a918bb6227c21084110826272c42d887110ca1f7c5988aff165a2cec26981a707462c9c06b8a6f0ba644e2546cb1d1656189c30c8413082a2cb437b86db1e9a16ba4e5c5db1395279e2ed86270c42104420984d30c0203cc39a885b1397170c30244238b86108a49ecb4f281e2b2a44fc411081e124c2fec4211455118e3cf880888bb11745a286e51585117636d86dd1569115e1eb92048843227c21084530c421864208840f1396115c2fe845d08c61fe460c893d0d6a1fac10c823b0fbe439c82e90e90ebe01bc4f345fd88ae272c44f842108a6188430c8411081e118c86a87f9217a17f449e86b50fd6090411d87df21b62dc457e905a927b115c22984211396227c49e846288af227c22b84691521272e208840f1519118e208840f08c6436423a90d488c7118c22e90e2913f103c6a689ca81c7227c0714d4da12611548424b718822103c816901688e319bc0364465a1da119423d847121b11d9e22b84631f2d11863c68766884310842304767881e10543b34b6b81e659b251cc50d14712cee208841526691d2659d8b6b0db62dc2236c5e50e911186208840f08c23e547cf84551f451186208840f1a9a118423690d69a9b104420790e108b643e2469c5d107963dea300c5db296513c62fe841108261054278889b0c0617ec2ff84551e6616ba278c4f10822103c46944f18822103c2788a8c8bfb1044209840f082a34e454686010bfa234c2d74d39881e180c2fd85ff1e46455214ac2cd05292bf686e82cd061a2bf42748a4895fb2bbc57e90a705725d22548c4112119279e90a830d119e254c6a64421884210442078d389397104484749b788e63e7249ec411127a046cb63442188e210824d1c56b0be524f60108019014124864af85f6923f06f40df88ac8a630f3c29849158756367244dc6030bf617fc79f915490eb125424684929053046c24a474988221054a5a46958822008400c840f092a124c347c6b3013d1a0e208841514ee52d45414675881e420a335c9370971159e20884130bce03c426944b3896617ca2a9c3c707e1148ea148a3289e317f430091548967173c2e685d10b9610442098a7716ea1344269872101e22dac27789e6891f29042b68a38891b1ac404f448993961394539448596623954537443b8e421342211c8130bba4552210c411081e11dc23290d4883f198c237863912290ca619492e4868f1afc36182ae85db) (ReplayFast.packedGroup 6 0x1bec244806d08221fdc24682a18c4e186437d82a0891b34eca1e41fb88aa292421d848900da189c30c84110032103c29a86ff091a125424b856b0d6207ac80b81fb0eae3de4113840320e9123600c81ad0042123431741fb83f6173c55145cba9320f4c52e4489835a104403684d501ae104c26885e70bca172c2fd856b08aa292420a84890a6a3abca4c85f307a6257c5c7913b127918be03686270c321d643aa886b0dfd17ee2078411092a124c22a8a49004200642be848d082915f6036841109aa103c41444f1911220820e7c399039d115603686008537528c80b406d853629240d8829b1492108c2788b1b0b8617ec8aa800507320e34467806d0e0611543a5857d050629b45568b0328664584a07445589e20a6c52485c30bf645543478411081e3c8c7998f3f08aa162457f44f1853629240d384f08afb0a6c0d38a4889e318bc1e388cf0bf60a6c52485c30d1e1c0c278889b0c0634e443a8771103a269c8988683286615f4537481d87461a3c40e965b096216ec58e8583166917ee14d8a490bf61a3a467ca570536292434785fb1ad121d651c8b3a8d0750cc41e85d314ed148e81e821f20f10a6e14d852288bb00ac00c8027077a1724b2a8e7910c653340a58dae85370a6c31785cf0bd601b4381845d0a6a069475786828f6315ac2108e5d1455148e512829b0c5e1c0c2918a328e9317ac75785351d611a0e5de943313c620f214dc29b0ace28cc34184dd14551a0e4fd862f00da1c0c1e9868316ea19b2341c56b1cb90a6e381862f053601b44ef8725139a0f442da866d0d0610440108019081e15ac43a429b8c5e173c03687030822104c272872515ae0f4441e89bd137e270447488c11122508424485e709a6035c3a4829b16051d26272862f00da1c9456b87030b9e0f4441e89bf118250840d284888d07393c27284eb163919d62c38e5c8ce717243c6866f82960622317c06d087629721adc3ab06b517fe38195768a4716d4abb44ed879a136222ec72500d9088e7cd82231f410b6e1e296d88543085488d422388b23eb210ac45d170e2b1c36f8b4883f72a1c54a8959154101b6036842314a107de1e183f282ef0b6c2fb406d8c42189c39a86830822104c10a806d0bb6134c15380f302ee008400c8589014207dc0fd8b2b163a139c44d41fb9db613842768b4483ef27644f789df09be3b6a0bbc6210c32008400c81f708a61ad43fe80a1048600140bb41f78c0616242e18a8c839f001414141778bfe4552036c2150c42189c39a86830e0601b43fb8a490c4e186437b862f0ad605dc20a8f3f0bee29840da825b0c3200641eb83ad080a0a0cabf823f03d905de3178411082603cc26985cb0bbe15ac0e7406d842a292431086270e6a18bc341856b0e061044209806d082a03cc26985cb0bbe05dc0e7c1ad039d07d61e9866c839f292475785f3169e25743d09131106e2c6c5c78ee9150505de20984110c4e188439a80f309a6172c2d3821514923abc30c86f70c5e1a0c2b587030056008400c862b10e61f841eb8177054207dc2f941779d5e115c53085f280db01b410a86270c421cd414686830822427c43987e10ff6148c0bb9065222a43ec863867300de484418681fb125105de1468411081e073c0bb90d521fe430c8308639061a088c21f920903e9148e31086270e6a0f5c10a8a491d5e186437b862f0d0615ac38184110056008400c84130c560a9c15084d31d42172c2f781f794c20eb4141839b267a0754b3682c482ef410c146923f044641d2036ca491402148c59886830fc21fb43fd86750822423420784111db6114c01080191642116488a90c722261d7c05186270c32085437b91110c421cd4317828d0d0610440158021082608640369065054e07f48eb8cfd0e9205dc2a1900080db19bc015802100de07dc18688cf11a2254c49387b100da14dc0b790009663104420790eb2202116488b45238d061fdc84f42158c42189c39a86830e0635a42ed821514922804317856b0a45280627484dd1689133ea38946e842b189c3108d690bb6133c2ef85cb0b361cd431786830e060854524856b035a1054291c5230bed085652482150c4e1864015802100321f843f687fb077a20cc37d81b502de03440c4811f1662161c04e814b269e2802598c02100322cc45378fcd2e6e028a10ac215077a15ac41794cd0fb6351c5a742159022189c31086190056008431583d7076250f437d825b0736101415483272d1a08525bac5b514652d3e20885f312ba44d48988d7717162d3c5ba84e3220135de33694331aed2dd65c58b1b169e2a0c5ba85f909c6150c88f4d7d876e500a6bbc3c714d92dc62e785d1150529864ae895f226244ec5309433127a2e3a569c00507320e341414a5184ea2922341c68f14921c0c313862104ea1cd43178ad314ba2dc4a1989bf127229443478a490d0654945194b718d1e2924341827514fe2a0c53683c7107a26fc49c952514e52b4e0d68ad28a472574898852295a7108434a8a2a8c5f104420985e70202134a2f4d1590325148e4fd943314b910562f489ef09ca2d1213ac275034a289420a8f0b04ea35dc2d8862f0b8e2b4c4af913b14ae0e8c2914ad3891e1734520462f8c5e21446be45e989c62dc2236c3a32851105621d827508da16042f48f17082a10443de856907ce0ac44288ee10ad6)))) (q (q (ReplayFast.packedGroup 6 0x4c2c38782571e723b54735803503a2256c04783a51a3104867838117037211e478086470b961484002812103723b7a090c0611d9e1984969914912ea397c09046479cde18662e585211e0e045c0dc84790c32001476f8ef71d9e3c0474d88b70c76087c14980671515186608d8071000a3b7c77b8ecf0cce22dc10f8121014225dc025804522f23bcc9358e868b97045c77d4521822e148477d44759dee11d477c45219e0e148477b44799df63bdc23c852188ea19d223ccef71df60014767863b1dbe087c33387030fde1f8c3498f031e0a25dc4ba88c5229234249328ea71d7604a423c8047011601cc0508365034605b223cc979113225d48a48977118a3bec0028ecf0c763b7c10f8e69101620447378247006a4c2c6b8808f12b6074412883a91a310a2e290847908f63cd20dcc1171e0e06e477d87fb051616ac77c85cb099a40c49948ef504720cb47fb8e6f13363aea2e5cef71df216b42d38e9b0b96191c26945cb88ea00147678219047239bc01a8e17011d0a2e00c80051d9e3bdc40a8817241a16b42d388130e6e1cfcb728eff054e0dec32984d31d363c0c77985cb08d6010c14586471cde08643fd808f1df2246444b41b9822e06e47318efa83733c1c08b9439000a3b3c0dc8f011df6198431d8ef70c32070c40886070c8e086411c81211cde25dc4628677006a074477986570ca63c0c77f87550d72391c59497208cef0014767863b00864d642588eff0ca23c0c94286758ff63be2323c083239a169c2d59177251217f230cc6191df63bdc2358ef28c43396c6f546199df63bdc30c847908ea39bc77c804b0472245a30ccefb08bf3bdc22f8ef48c0316842d586968bfb1fec2b145cb800a0e641c6881129550a2e2fe83990b4e0e4c2d580450b96180475082a9239a08e4974828b122e158a300c04526ad17f603b891a8b97204440980408afb001476f8ecf043a39ba2b3c04723dd14960c4852d0a5e014432b84308967061c89b9420892f13bc8e9448f87b636a2242c44b28e511861ca838b05ed117633b83590d6911560e5826e8877312c9398c4e884f5e2c659442180321954a5244158ec65ce2209c35307e910061e28f6c84eb06e4323804327f900861cf93ee8033006422a8a48803300842fe856b00321a52036c4ef119500860108a2500da09d452e406d803227241e385cf003201b450383a12db210448ec89110b6624e42fb84ef09d6104c2008b5d08c23022209cb8716c219d4596440180321172036c3c70b9e006403684011022283c209895d12d244c444893f907e60e7c6b48a150bbe454452087ab1439104e2fb8e79082910461e385cf081f16dc773406d878e173c0368401081e19b48ec870d073e39e4577440f803216d46a383bb0b9e473c23086cb0de630249dd8b4480db006403684019d5e0f1c2e791d90746295a036c5cf2c9610542fb895d226a44c4a1093ed139a29fa015c4ef0bed00662108455149200ac2b380190b8e265c1de806d0822135406b811b02320624292946310c615ac52484610fee10042fb918f081d00ae2b380191e3200ac2b5842080572dc444d80d701e63abc21385f28033104c22a8a49087600645b0889b0ace00ac3d880d701e62dc4259842792ba44d430c89fa805701b42134019882600ac00c83bd0b9259540a581890232226a211c6cb27e9103e208840f092e3b6c24244138826108c528841380da18045248d4714ba159c5248b710826257489891350ace29245b8806d0822135406b80f31caa172c3104421884215f4515441380da104ca8985fd2d76123a315c5dd108d189e356875488c3161c2304621804229fcaaf8b128c3339540c983cf15c1172e54193ed14c9009e37b8284804306b40d2806d0c4e188430c84110c5620a42e58027075a01b431386210c3200ac01080190c560f5c12d88a110ea219c37b8ad305060e6c99e9733277a0b124e6c5e71ad1254e2e793ec927b13bc494c3d111ed23467eb8e07216d22861eb91628e93034414045cb804e0eb4437923308aa292421d83eb00da1044209840f114206a43a481fb11a2134426a85df01ae3f3426e8b250b9629ca468c86f213d233e357875891431884313886f10ea18ac30c81a52426226e036841109a921d601383ad246601b431083d704b65b5cad64829a426135240ec5cf15691ac642b91ca8bfb15ac2fe468f8b6e4a4a341cf71043a08ac837462f8806406c7be822720f114d6201824c8a4708b41148f66892b2284291821b1a35123643786ad100d12260bc880f07a63842150c3db1091085607982ac83f71ab43ac402788aa29243138619004e07ec20082a108aa292401381fb080201b410a4401940230620fdc1fb212e115431386190df60a8629a86fe83f71b2c03681fb042b21bc3ab41fb8d9601b420882151a7614ca013c6270c32104400c840f091207ec37d82a1092e100480b81eb013a425c2468027212912360369098804f006401380d50e722d1456189ef01823eea200c2a109124254244806d21321004208840f0542125c0fd848900da1ce4561826b1f76496426a44018c4e18640fd86fb0912425a150c6270c3207ec37d848908a61044207848d092a4e2c80b862f042a0a8487e90e522161fac3ef864719e61004859462f83f6189c30c86fb10ce51822fdc26b212d1236313861903f6) (q (ReplayFast.packedGroup 6 0xd0c8c0868b000a0e642d685a7072616842d5824d006f0abc07992b508ee0282000c001043200dc03581a90d16023c03488051aba08642d685a71d1e50e2034c0190386205c2d688150b4e195c303887680774c741a1820e800300dc047806b03860004303865703521a2c402808f006e01ac0e180010c0e195c0028397071a0be432991cd0516169c40888130b564b1401d8dfb1bfa1f148c095152a5a34446c89529134e503c6f8403b8386181c32b83168003006477c8037051601ac0e181a90d16023c00288170b5a20542d385a10b56000476986650076031c16381170d0a18c44b78633059e48e402a897523e64b2c21e8eb700b601a4910833d02523a64aea9194822f16ac2d680050b4e1684769803b102a204440286570f3e141c8d28574818f01ac77c80010b5616b400285a70b423b4c01d808f035200dc145868b071a0e5c06387a10abe37d4aa58804818f00640358ef9000216ac2d680050b4e1684769803b03520a2c0e18817102a3b6434286310c6610e201dc0050a6e14ec29e8ed90a523ada000c019011e06a403580370516070c0028817102a0e342d38813072e16ac31d80010cae452c31882f70cbe1a14349855f12ee231401d8d531bfa37d40e88205007e379c3d58eb2807700640d4863b011e01ac1458815102e070c01b80010cae18c48a586851df200ec063853b0871031e78482cb1d5500ee0dc8f10800300640d4808f00d600dc0e1868b102e205400086530c621a144024001811e06a431d806b1df20a2c345803b1e1a3cac7a5866524720b344bb8975118a47cc40281d125960004761843d0a6e14a201dc08f035218ec0358ef9006e0a2c08b8433059e199491c805512ee25d44bc88c523e6226401d92cb018e05f474440c78032070c1668d551d223b1473e807f025200b406380a0822f00141cb838d011e0be40d4828b0d1620143d08117039e364208bc813051637f44088dfb1e0e1b746fc886d10de37dc6f685cf078e5c049fc40379df20a2c0d4808f1e0e11d408b8ef31de208a49c48521006e0c8c77a40378c7620542d388110b5639cc73e935124720b1c4bb9179118a00dc9ae91f10a0e1e7c32887d71cf6157c73f86e50a76390a290c229271218ec2908f2d0c0225dca5087d71e5d18069c48f2d008620544089179118a00dc8f881d10a0e099c163879f0ca236ec79545218452221c31d8665247225dc4ba91f32596148475386011d81148631d923912ee23148f8826712ea47cc9638e9d0a423a0c74086018252011c9754521a4b205f474b4475800a3b3c0478ef1003201ac8e686870516070c0d4868b011e001440b85a70726204440985ab045211d412692b326b635c46b9948b0f8a33ec40295292e2e067c4d38d5325ee35aa23ac1a900d6070c30391cd0d0e0a2c0478f0708ea3bcc78187930452221c00c88170b4e16ac3eb819f0ac63a9c023922c88eb00141c683970ee20b3417c8c88851711d40d4406b835201ac14585208b9749743494521811e06a44a7868b000a01ac93f408b91225cea035c1a9011e01ac025808b000a1a2c12285a70b5614842e592550ac1172e1cb804b07260cfc40a88130faa184c21845218d162014025914b0c0101ae0478f070352022c002868b048a253c29087d71e7a204c6b98393072e0cfc6ab85a70b56158c0358d6c8a43023c1c983970352022c19f80050d1609144a7838d0b4220442d582f90a5614846ab89ab1e1e3bac1858ec48a433cf40d4408b800a1a2c122808b0b5616842d685a724b611de022894a88673cb41668f0886270c4c2198d930db6365a219c6e50dba380a189ce051b321b7c70741a99df63c1c0d487f71e0e023c29087eb0b4216ac23b8815102e0c4c3ef852107260e5c21981c30c460d0435a886f03863bc4b618a888867205440b831308662c8ca1c431380324ebc18944778c9a14ac77c8f031dee0c5c7798e6f0a1a11dc6f94521800a0e341cb84798fd60be218bc0051de23b3c1668f02859f001418b8ed11dae0b3c7514317a4060b341688ea8837700147678e8704d63bfa0d4cefb0b5a169c2d085ab03760c5c0d4823b0116252a0d4cf07011e0c5c3fb8393072e06a43ef8340835300643ef8073102e20540d484790146028434f86a90356563223cc0730b4e16ac00a8017249a05cc0d5855f014a1aa421941a98fbe01cc40b88150b4e204440985ab08f2005400b924d02e6157c21986a30d5221cc0d480a488f3006403980a301421a7c35786a910e618c40d4957c862f3c1c3fb8f070fbe06ec18b80710236028402385ab0b42169c2d6894a862f169c2d5856325ce3a82189c69f257906ee2d685a7008a0474a5c80a08373001476c82cb1d6504860238188822f0014767408f800a172c047863b1d9d023e3238f070372045c23c85210b965e8c76f8061000a023c090897911321f8c9b48ed88243199c7318690811f172c0dc85210c8e5e8c76f808f12ee10fa047c3130242172c0dc8edf0cce06ec462808f25190c4e2908a2882433c1c0dc811708f214842e586472f46048476f8313062e199c1a5880b1022204c3af87a50d2639246b989750fde0db48a48e6d1e9e388c985828f074618668fd83ee811f3c1c0dc811708f214842e586472f463b7c30c80051026023c1238d72811f199c002880b0d2625d44bc91491132) (ReplayFast.packedGroup 6 0xec48ae46218dee259a2bec1c3038e494a1ffca73069606bc1ff857d074629dc5f185c314ee05e43118017003e00a4316890b2276176c53f85850afe16243fe8a350a0a28f451380a108a213d42ea86212e4e28aa53fc5c30746299453f8a4c94cb176c532457d9236294a1ffca73035e28840e18017003e0fe41b683ff13fe027c2be915c95070d341fa4a738362284448d8a5314420e9c5398a77149a0f141f9890b227629fea148a2e94e728445398a77834e27da539c86d074e070c1e28a7314b2175c9848909226a44c489f883b029a1e841a28a19069a0c6482c4a73878a21b444c8a19069a0fb448491352742515c51e4a6f87820f0c5664a6d8386005c00f81c12d125c7a532c86d0c0929861b286b31009246e0d7891b0b12005c00f80a110ca070c0e0946314c21fd43f8978c94c3162400b801f014221940e181c128c61fd46ba4a5d8832422a48dc8651235295e3c68f8294a316cc4c64a498bc2545a51cca11069a288247dc811077a4572427d1ef0689213657886dd15d91f362eb8a248f0b293436e8a528ecf1ba43b3884d0b3616948bd838b0d911d9e1c3839122f6167c364462f8a4246ea232c7cd129510861ee825b055e0ee41cd82bf0582108406580d3005908b6391884e810301e404091d6822f303c5ea8bd70db62f62057c5d118210066232822d07ae0eac2028019015e09fcb1540af87ae0eac00c8117229e53f4b7e401988ca0f5c08b914f0756457412d80af225a07840278018815f08b4232827f05fa194431783d7022e096caf586f70d7e02ba317c46507ae096c1d594b1022e4574af5952f087a02be06980ae88cb045c8a883d7229e096c1d591570502077c232878501f24daa232c3ab04b60a041eb811726921954a58915d0cea487c03d88a0845b096c08b83ab07ae05f4a95839a842f311c2328217182e1d9c7c841bb8c5e06ec11488fa83773d7c1169010822f0eac1cb8399000a0bdcb4883ab072e001417b817d072e0eac00282f905ee205c40883d7080a29243f583090f2606ec5288145027e045c0e18a38822f0e6408b86030551045e40b88150732045c30182ae94a3001440b8815048a5c7c100806a94930f5c1d5886f080929061228a39892a2a120e7c0050732073c140874b015d28cea5e8190945720342dd88fe944b0f14adb92e2943b1e6cae18fd4942b15c427585f6941f1c0c26c4a078b6a0f14372899a9403147c26a814d0e06360a4fdc41909c243aa4f7d47f0225279e2c0924493c7226c42549df8b9a21d24ecc50102c2158a4e6c023003a202a3e3c7cd0f8e01aa4e4c5db0ac6167430249ab8ba24b8a4cdc3a327b60fca444c5cf0b66222497b499788823fda4bdc7bd0efe09f44a545198ada13d42f892d50a31108612d842092f3096c8c384218552456c210828092eb096c06580f9285d253e76384b892971784423491d8b925184a3188b72de1246e2e092ba923317742e0884b1136213213ec72d0e4e01aa13cc27904fa0e6a48bc30f0616413a466cffb061a3fc2465ca99156e072c5744639905e166c425915d0a0d048e92f924480c318e40308225024625ec21f445f8c3a0d7c15c861f0c26117a45bc3bb2e9e345c8bd86ed00d5226e33e917b0d7e023a44cc7bf2a35221e35f867f00d5096646c825890ef0e8cbc248758b6617ca41fc86d119d20c627a85cd0a8d20a62e88f8b0be11b562f284a70e4e135a2a1c9650a86247232bc051201610d432b88328033006436a480b803223323e7c0192b251ec600c910c8f3300646a147858032585a3b1c01917951cfe00c95be8e330064bb546e380325ada34bc0192b79067e00c819e8d2b0064b87469380325cf2348c019107d1a1600c8d868cef0064b8b467580325c52333c0191ab1199600c93be8cc30064a9a464780325392318c0191f61182600c8dc28c0f0064b6d460380324b32300c0191ba5169e00c95d48aeb0064304454f80324c5a29ec0192bb514a600c96448a4300643e740af803202ba283c019252913c600c94a486f700641bd44778032536a23ac01927f5117e00c9546887b006438c4439803254f2219c01929050c8e00c9488859f00643cc42b580321b8a145c0192319033e00c80ce8373006454941a98032486208bc0192419024600c8784811f0064418406b803218c2016c019005900d63338061044e00d4048863b113225e4349406987562ac201ec5e10f7a211a01bc04913cd000604781a9006e253c000868b1e0e00141c983970fc20d041228edf1de2310c1868f04807716dc2e784f0806f06a4345808f000a01ac1268037007657243408068807706a4345808f000a01ac12680371e0e000401e85ad0b4e0e4c1cb94c5007501ae783808f0352000401e943900ea4a940028399071a3c1c4098817006e5b943a582830e0601ac000856b102206ec6c58d9f1b4636942de83d10cda180c6d040c78236065cb40406b9e0e023c0d48001007a117a01bc03700023c1c04781a9007a3ab40d4808f00d30004783803d287100de04781a90d1600141cc85ad0b4e0e4c2d085ab03fe093401b81a9011e07f40008f07007a4ca4750403d83861a2c0028399071a0e4c40883970d0e181c8e68083056a153c01e834323021fb40348725049a15ec95282810c2a1974025842e80d31a1c8e68083072e0e4c15a803d0a9e))) (q (q (ReplayFast.packedGroup 6 0x4eea0dbc33b07c60f7c0ce83bf14e623ec0db8a39146929ce0998a6987761bcc4b341b7826639e448d8af911f62df405e8aeb16120e7c56d834d07da242489893a516ca04cc1dd86290c461cd48d881b70b3e54c2533c39f092d23ee53383db11f5299e09983bb0fca0cea526c5a90986157a51ec1c3003e0704b7a413394d204ca505c3a114490cee48d833a938717448ed4133820a005c00f8133013e0c5c48d8105036a23ec0ce82de824711040914897949a2964505957113ed18b657983c9159d095e4088a72836f18a4311828d0e6a186c0e181b7038a18b40e088651612270c5bb8af916fa02f4386880f15d60e7c15b834d07e62424485890f11e64c6c47788a7111a1e943d4825704a22aec51e87430e8a1b2c31a883305124a343b887ed0fde02e444b82d72196415c9958114947b139c59e4a3991f60f641df8a3d14ce28e45264a67961e2c6447bc4ef11ed28f647d83d9077a16342d98a3d239e1b2c5338b0f09de4eec58c4a678b6a28e45a14a3d91f60f645828b5914730ef42e483c309de28e42c685b30b6a2d2c4a993bb13821b2c44891cf096a0fcc1cf8ae4947313bc1e188f714b128d61f18a0a938b1de43ba86108a7314e4481497fada655ea454c7e90fb60bf241ac85f29e11a3e2ee94508ce7242489a91310e7115f64bf871284d70d34134c3a32ac6207a0bfc3c107861a3c1c68acc815f070c0e080af069609a43b8817f034606bc1b583650fe6091c08e8673148a15f4347826b106919ce1de8672906b0fc4485913b2ee2294a39cce55106a50ca347c3c50782299a234c5b70be50a4e149904284d30c5c1348a20871b070c0e283e3151109a6057836b07fe0d941a586290c36007c014826902da29141358a11143227dc1e093b30ba224244858a332276055451e838d146a4bdc2348a52871b13e42bd8a49121a2962135c39f07422a9a134c1a302ff2714099c31714420414057831706d60ffc0da834b043205fc13487ef0fba1fcc3fa81330f1a0ef42e494610312402c1c641338ee253dc1358132871b3f9c85590af2176422c331928e84d75e243ad41338c52188c30d86f92e5e04cc85783f5216a1cd448590b722761ce45c1868f157d09a60bf8105015e0c5c1b583ff036a0d941a58a3911521f940c1817504d22a9c578955915c509a650c86290c3607041e082b7140a0a8c48482692b421be2134c38d04d60b447668ecb1f6a09a480e48a9815e0dac1ff8a4514722a342e388a914b12a3651c80af06d605d40bf836506962a341e388a907e23e0c484890b226244ec7de8a190f562a4a534c105002e009406a48a9815e0dac0ba8a530b9e0f1c057834b07e22424898883d0e060dac2db93dd092e1b2cb388aed11522d6251cc6290c3611a6a3183bd0b92218c234417f815e0d9450c80af06d60ffc0bf817d069628e43b8867302ea4ecc485913b140a29143478a52947302bc1b5834b14d205d49d9890b227628e2549cb6d166e503c55b4a8d95922e34aac8b4a94d302bc1b5817f002e00a40a586290c36473ca3188630df5297e42a9462948306741744a39940a294ca078a2e944f16dc8f647e590260f9c8ae457d862e28821c6ca8d216109ae7ef8fb304d63f920d5c5c91b3902beb8f86b3015e1fac3ef86af0386007c0148a6d071a15f40b68a1903562934b1a8a4509d2289a2bed71f015e1f7c35787eb062e18a430d81c3038e07041a08387214e0f841ff88730b9211a637d8832871b0c5c0e18017003e00941a2831908d22bd440583ff071a2be42749074815f02bc536446983860d1418c8afa815f4204b8f93af0d5e02bc314861b08d2518c37c4469ae3e4ebc35780af062e005c00f802508d215f4405838c8afb5c7c3f293af02361abc31486230386071cba4857d068a0f849278de888d35c7c9d786af0d6602bc401846900062aba234d71f275e4944b8f86af0432070423494630f0911a6858901d210e425c8518469271102be3ec80ae871b28e450c40af823a070c00f8029038e06bc0d180af070e0d040b68319143102be18b86290c360e340578673802e00a4339438d862e18a430d878f015f1be41c680ae922f1744466c3a918210e363c290b4815f2aac52f8ac515762afc55983a3015d0c5e18b83d907aa0e341c381c703820da417c82f7119a29040e183190fb22a6424a89fe919b007c8ca431994d20c644668ff286330c6448b903c94d341fc48b8ffa94830c5c1ea8a1891a3070c0e090231c424202426c3a90dba13a4534438d862e0f644fb838d062e0f6c52c482386da29b21c6c31710460c5c1ea884d14320efc508880f02f20e32426c5d7062e0efc0e189b91176064c06b83bf107a0ff423c482387ae282a23cc70311a10e3615b882314090c5e53b8f07080611e453b838d102218a430d840510de1be418b8a952e3e290454e8a9e862f18a430d88110df21fac5498811062e213477f4a93862e2a9a23cca77071a071c0e08a9306d211e42024a9394ee2a5454c8811153e2a4c1c686290c360da4202886f0df22a7654e86dd1dfd2a661b3971e952b070c0e08efb1d9e087c76f4a9386d2290239dc83d0e7617d2520c1c303822902546cfc104d6407a542ca851ebd2a2e80f904d043a3e02544c0ef05512a1e0e09022950b08848034a7fa0223dcc10e903c94ef0ebc8ae4a7387b2) (ReplayFast.packedGroup 6 0x87c8214029805229e40578219147900fe00b81c5003e009440983e50e3100a60e78133007e02bc10c86230c36070c00b802903820cac4c496f3021a1fcc3fe86b50922052c2e393aa865702bc4c4803f015e08640e1801f03821ab496196f285df170c53241cf91a202ba099c0af026623420b7c0af14322882099c1cf026600fc05782190386007c01481c1060605bc828898911a25bcc7fe87f30fce4b0c24590b92176114c84886710ebe150a099c0af02662342123c0af0386070480a9041043641ca099c03f048e04cc05781c3038e0f7c1a487e71311091e0578219038607040e7835f06560cc40b48f0720462624b7990bb0b7e1ff497388cb215614ec84841cf807e04ce057821906de043617782c7069602bc10c81c3003e0704811905113125bcc69f90b90c8a1ff49618491091642ec855845321164244286810c807f02bc10c81c3002e007c0e08fe72046262446896f3007e1fcc3f387fd217242ec85582d10a2219143af877d132646b40518453092249c484540af923627fc05781c503820ee43a4882314da06d41b587e5039e04cc53489e913b627ac4f989d3139e16d42718b1a839f27fc05783b9038a07043a4828102fa099c0e18017003e188435782470142114c0e78fe720464144857803f0c7625ca0e7c9ff015e07040e283b90c42246c3a48823036a1f94536836512ce1b2c00b8029148a27c41df862d039e16fa522c91b148927c64ff836b16322d1c4f88b8d162a2bc42728b1d8b6a2c6e1cf8a8e96332644510491b92360ffc58c89ff015e070c6b04b1993fe02bc310c6290c360ee43104b138f7a55ea537c3d1228918b6537862c94f307140e092ad062d294e4489308945f09447ad44cfa8de133c88b84731f4d23260d7887284af095c53c421d91924164814821d1f1d27de52289f7144228145298a07145d2c3e37286838b7a266a112c6831ee2403c11290369613174457f48f787a216dc47b4a1986a228622dfc3b922b9160e2df85830c092c162728a8e960717445124685a26244d42eb868503212bfe277860a95f716dc9da92f695eb15b48ec4af387663d9253fc14d2b5d26462db899a92df44d4898913f0d0b4f84a79457789f215dc2b144b78386070453f442b83b254b2155c19f15e905b657987250a5a177c0b682ab09f215ec156842b256612dc9e0442b855a15ec3e283dd24de0abc9ba899107160e64215452d89f215ec2ef844b006510ae1318fc30a9e067c3518804855713e42bd82ab0f8a4914000852c85572bcc39285df085614b41c983990555156e2df8a648a5b05b407c80ff09f215ec2ef85c715ea0a2c94b84cb0a5a129c2af803312dd10ae27c857b256600ccad5416d88561c9427c857b0bbe00a400f801703862dec34282ad07260f5c079816d24de158426291b50ab52be60ff80ff05592bce357872515e62be43f1875895f31abc97786af15e615ec39287b72e3e2be427c82e3291a199257cc6af0e4a1d6407f80f90d5e5c7c57987d715eb171c1458f8295e713e42ef8af3102e129c2e385ae95e710ac2ef857b24de13e42af844d15e61c9401480170d0a05b2579c4f90bbe15ec2af844b089a49bc357842b033e20141b291950b8e3e0a215c72509f215ec1f1951502024bccb41816702c22bd40578abd055e44ac0168201072a098c0cf8af30ede01ac21582e30a552bce0cf857b0bbe4b143db84db15e601aa57ad5152ada13e42bd85df096e2af2579c42b1c1912de95984b695df1d6435f875a81eb03ec07a802d0d2a382a19cc6af04960124122433386720ccc1cd40e580ca02a4072498f857e50fa4bec65b13291ee64be898e8f231ee4160834286b30d643c84aed8b3a110497991d713161582575d1b514c92ba63728e3095cb200c001880895c71e34b294ae1877a5bf256dc015002205ca56bc049268d2b3e1d4976710412b361ee948504b60aa41048acd0841015e02b9016959b096c002874895931a54a8a497987ba096c154820910220eec4bc956b019d25e61dd881107ba096c4a88978958f11049554a4d8bc21ef442883e5109526de1d195b689831304b6c45fb8bf63eea18ec39f06391a161ee86848cef0d7c33b45a58b4a2932418c56d106109e6002827888d711ac4db4991871e2642562c0d705bd1d9e429876694af171452b49d98bc62762561c3ad16ad08b61f2822c939b00544e64abb86be35ea29ec3910a79226642d8898806f193c01b430587920c12304c0d30c110c461e48310956f2044b1748f3879223ca559c80f26350b260bc82c8863b0d3418e4ab187724dca557c3b524791a165bd8684955b006c6a2467787ba19da332c5df0cc92aae1e19618954f409c91347b18cc21ec218dc39f06351a4e1f0869295471924af84aa1875254ea54fc0c128f914a61af852885cf0014173460787c2181a29ec3990a791ac61d883db0d612a7627584ef1add278e27c8579132d1ac642b89e30d612a6642894cc95270b6c61e4a8d87b621741584a899d7e17ca543c1c31b19246642a891894e72044ba5474987721d22339c67317c528e63ed8846946b18a430d862088a3114426a498983862a1c828821f215d23ee8a39434912f0d3415b898884af2be49d08b64836f0eec71d4133902204cc1dd915d11f604cc1dd81c1077e06dc12b83f907ae5bdc44b433b8b9e)) (q (ReplayFast.packedGroup 6 0x15fca0f81a713f20f1451f8a1b0baa05542cc449190be297ca3086510dd2124492148878df2293a360c8870bae05e4407856b0df2101c206840b0b0a1b044818909127e269c51b85150a2e1dc409b857f13a228fc52a96a925ee1e6c50d8a1306960ed49f346c18d82101c2dc85bd16b62c7c5af886928c2409c0d790eb09c2278237cc8c90b7228dc468888702f2175c37c946d14a9232620388d1101e102c20688870bae05e44818931119212e436589090df229542e083c507e60e74432917a8df3103420586f89233012ca6548d19192223c52a886514b6232e2ee946128c619442e1877f04fa18ac3ed8604911f101c205888e91931b040d784df09ce275a461c3e50879223e1d185bd111d226e1d185bd113522de15c96609137101c20584e7111f1b6c9eb94288d83069c3604887834e27e2438c4411fee56c428f84ff0a021d347db82b50852073a360c6c113f1208e3658ae08d831b042e0858910ca4aea2ccc179081a102c2cc88c303211f963b180d70f8f064c9d888c10f4226fcaff84410f634aa4b5d479b87462f8a3c2c6db13351cee3de92448df316f436d8d028d831b0451f8a550e7621c451186f914b616243c2479994a616623c2c5d72d62035c3b1c44114011cee2c489ca8df3162442d87bd248a167495d46c194aa1b042de8a308dc7177442d86048d8320342ea8179081a102c2cc8901118622444df93a11436226452d8e5501ae226452d858928661c0c2ed950110e221dc51146b182aa151c4a688c327411a5e2f193c08d2b0eac907469382fa29ec0a5469183b21a9412641c5838a0682341cfd50f3655a233bc2b906ba54e49ef80248c330f1c4078251074218621c4c25b07120afc141915b009e009222dc67721e6116c883467788e6119c86f46759c7a395a197c805065a0cbca3c4671857235fa333c25b02de586c0cd46658de6214ca30466182fe0a1a323c1d52b7119162de881c8c5f14b42e384410c5d18c629685df0b8e15ec27c855f248a18be2268001252e129c25480168c5b102c20688fe8c530f74a26421b8436410a311c5cf0ba234aa310c5b51039186e0608251111e2a82110cf8504424142304c2b92ef9181e4888939121244c41e385cf0b6e1cec4c8460387ca458a150c85d0541180642d862a8b7f1eac57345a7aba22b82168c6db0d050746168965f03a114ee11a8ad68a531944155c6c10051005e00b82aa81eb005c07a4521802e25e2288c0170d61143600b8ac88a0f005c31744b7802e221a13ec01704f9124600b87c68917005c44d4475802e22da22fc0171239114e00b897a887b005c48c4421802e108221cc01708bd10ce00b87b087ff005c3cc43fb802e1d8a1f7c0170dc50fa600b8696871b005c55b419f802e067a1aac0170d290cc600b86928657005c3484323802e19da18bc0170ce90b3e00b8666859b005c33242b5802e1982145c0170c8d095e00b8630848f005c304421f802e181a0e9c0170c05073e00b8600838b005c2d341c3802e14a20e0c0170a4106e600b850682ff005c23a416f802e10f2099c0170871033e00b8432815f005c19140a3802e0b3a048c0170569023e00b828a80df005c067406b802e06e201fc017012100b600b808e8053005c0354025802e00b200fd291105d005e03780af043200a40e081c3002e007c012809f0ff24f2a012c06f00521fe40d780af0382070c9e5811b007e07143a481a300de04cc01486290c361fbc123802900de1f8c3fd801f015e086400b81c103864f2c051802507c205ba01fc17f0382071401f41c78d9658220bfc1a304ce01bc099802910c627da0b7c123150d00960378029015e08640e18017003e07043fc8025013e4f2a012c06f026602bc10c836f076a02bc0e0802900de04cc3fc81c327962a548ae811b004a21640d1835507d10096057802900de086409987f906de070c00b81c5003e07049e5809f004a0ecc08e8280804b05fc014806f015e1fe4012816f03862a9455f8aa9039e07cc825873d208505fe00f80af0432005c0e0802900de1fe40e193cb013e068c014806f0266099c0bf87f9004a05bc314861b07d2214437c8785015e070c0e090ad203a087c824417f815e00a4037821902661fe454a95cb06dd05be00b801f015e08640e081c32796085404f4025805201bc05782190ff2070c00b81c5003e070401293cb013e00fe3a48a04804b1c0c014806f015e086409987e30ff21fec1a581c3002e007c0e093cb013e028c0b783a102fe0fbc4849135226200941c6803f01e6048c464886504ae34bc41e8a58807f01bc0578219026600fc1b74025803e02bc10c8017005201bc09987f9152a0dbc3148623038a009439a88450e3105be0378133144101be19580290386071c0e9834100de05bc18b886f10ce0eb451a41d3838602bc0e0849500521fac10c8017003e429c1ff806f03a605bc1ef83e1036a0cc435680a3059a2842198c1c503821d241ff81c3015e125401487eb0c52186c123c8730df62b820e9c3fd005101be0e180af0382125401487eb0fee0cac10c8017003e12dc83b9011207a41fc05184910916074c2299071048e534c037892325010cae0e180af038212543ef8028859b02bc0e181c1096e2a2c1668a84839f02bc0e191f8826700a405781330ff22a52099c02907f629da086d095202e) (ReplayFast.packedGroup 6 0x13bc24b85f506ee1272245ca370ae628a42d9837f0b9e203c2b5818b02f20f4c2cc862d0c1e053445d8a231caa219c2ef844101ae15847f1848b0ac90dfe1bf8a368d6351e4a98466b888220f441d87030f421ec2204c469081600244e381ad1446068c3074407880e102443180af00aa111c86f460f8b9e203c2b58a3713f216cc2b9856d02f228a451f862d137222ec7de8e550f42035c091446994b60024006840b08d22952306c851007a02bc35f845e893b18b44af44698ad6079a206c64b0c922b820f3c5e50b922044428946328c2504423a80550efe1e2c294827d08a616bc42385050fb2008c00a801d025a06ac06a8119023a12740f3440b801a102c52a83bd1532296a205c00d14aa173c20683bd239e1b2c5188407081616d4271894f2a4910365718a4e85570ef48e788110b8e13e4318852d252e52343db82aa870313e4318862f248e3fda1bfc56d147d055e36e8ace801b00340ab83810b6e2034206840b14b627e40d281a31446271c1d184690b9a17d44ae8969120622441bf8187092e2834a838a4e88d328fca2b8a4f111e28c21c0ca5b13f2068c4e384ef2b42293a0abc5b7101a103420581790ba2240c48488770ba220342db817908161034481895d03160bbc2fa8157036a271c2778a5b04f6293a0abc1ad144500362e785b7101a1034205800d02ae271c0d181ad13f21be4511415789ca28c2006c5cf0b6e2034206840b0bea25744b48903112205e44fc81a52612288a004c00d0c1e00242db840d0816203c2e7931f06ee18344fc81a50702288a004c009147e00343078157034a27e4518880f0b6a18320abca55001a183c0ab84688bdf51843f68ae082af173c4078407081a102c0ab8a310b6a17bc4ae895f120624cc25c86cb15c24c4478a41579462173c40785b509ca25340ab4469944600341e3860f0b9e203c206840b14ae11a498f837723b1195e3e9803e8a8f132c2b4451183561724b738ae0845b172428840a787ce1f447ae400d80120bbc0538a5b001a08b42a38b67151a2c2a2a3c80d0b6e151c583860d11a1151e546854728ae2c422a3ca8d0b6e2034206840b0cae151c53546578f7a55ec3818a8d0346275427781770db62c02116cb6f151a2c5a006ca55045a0034307c2ef148d003600686570cd6183c3de86b129ee21640d189ec8d63515c53e466b89c6223a32bc00d124629c2307ca7503462792116c22d0c1e003432b8a750cd656845b4466b801a29d4015895f12d244ec4488063030e2ae4ae28ad88caf10243de865729ee216494c866b122224e42fb802b09d62ca42c091988cd7061c56a4657820a0fac17781b48c1f0bbc59f422d91360bbc1168b6716d2003427288590bee29d44b496131122061c56c422d91360bbc116945716f108b644d800d09ca17dc4af8969227622440c3822d14fa2b7cae288c8845b1ef42f0822d10b253dc531460d881a102c2a3c1790ba24c7a240c50102c204fc8ef40a7814e12044288b4c8903029c5a680a71672518c3069460814f151c1de82ef080e102c053885116fe2e242da84e30c1e2d8c8e786cb090212e2307c5b5080e1034205848109721b2c57087710a2a4b542fb448192662482053c547077a1724177946128c653343658771014e12043078fd90c1a29d45b385d1127d183e24082ef080e10342058b7f16c62e2428a84e30cd62512306c65108a5151e1778407081a102c9fa8ae32ca602bc43186cb00aa12043b8860d0a2a251449b84b90a8e2d9c2a28b7e8c1b2d442a28b628a8f13742a3941116e5151e2a28b2f0b0251ea2a2c71b007900362e8800c89030bbc2348b550b722cfa234c5b30b6a2cca1c0c5b7101a1034205931f06fe4762006c1790816103440685b711fe257c234400985de291c00485b5146100261778a470812103400487a10019055e4fc81a3138d00261778a4708121034004800d8a8a222c4b08f608013002452a815714b62144006415785de291c2e68537081a102c407815710ce218c5118a4f078e25344fc81a3138e125c1bb931e82af0ef41778a47299a1202006c2ef148e173420684091fb227e4aee83e10d62286a004c00914360bbc52385cd081a102432b854702aa0c3c4fc81a50702288a004c6c1101a0bbc52385cd081a102c181883112ce183c00680090c1a062c0ab88b5133a1eb232bc2ef0cae291a418c2ef123a291a360c80d05de291c2e68407081a10243d58a1b12e628dc3608a13076a0d7c4bc814d106225244a085170a2a04dc3b893e692f30ae41778a4706860f7c4a689f892e70bbc52385cd1a92284c1d389732f2a288a4a6c40d081625324b9c2ef148e20342e6840d081606944b3c9f9129b05e498f43818b6e0e8c1c0493f880e10342058f211e3e4c7a1c0c40d08162a241bf8381263d248e0d189dc923b102420685cd22e9195e44589610be514462f2851080ab0ef42e486570356015498884350ca62b8248dc7f50ff620ba338c35f0ce112061778407081a1024205931f1e3e3d0c79884810b150c860f9832085df06c417748d1834a29d2464cb85281e2b02443c44d01410bbe1778a228aef17642bb42ef85de28c23edc53f29e51e6643c937112091be60bc87988d83101c20692f70ef626b2177c6f9149e0bbc3608a5b10b6221c4648a5513a202bc3ed871b0c5523262ee85bd101a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x24415a869b2bce110c92c807109a206ac25483e8862b268418a85c110ca51b402a88a5199632fc52e8cd48f7724dc154466790c60eec3798e771a2e1dfc3334315862a337a3dad65128411d9e3918767289e166ca6f87bb0f6a0844051882a93ff1c84afc924328221d9c1c387b50372028c67f49f79a2e06e22f8c5b50ae610642f88ec7097908460dc821093e70e848ec40e581820394a304315862a32c44f98ba513ee0f1c4b488912db2319218ac9a11cf20c524fcc4e5199527de3108cca93e70c544d08ce51c3a06d236cc0d30049073636c81cd04dd169e34587eb0b4d27c64b983e5077a2044991885128c651843bf878b05da0b3c2a79241265e27b61628789035525ce4288d1708ea5d3c16787bb042119762e4885112410c5666f8ba50cba32c44f6831512e636ac7308e510b6a2f1a4b9cc6519960df61d084ef0b6a030436f89732a4a164425f893b112223941be49738742257c4b488dd11220df64a7837d2db1253e06086df04e1197666f89a112e62e944f881b519620f8c18a825b1022332c67285b5151e55dc1cf8703020254544a78c8e8a1b0eec1f1825b12a220444ba81012a2a1434199814701a60acc02a81ab062e014c206878b0dea19724a7c2b300fe253a4f8c1b52b8a25ca4f4c6f50dda00a24b9ccdf13da32c45d2831519c225cc63d89f113d20e7c1f989092262254c67249f19342172425a86cb067633924f6c9a113d710240da49e586ba075415c89e51ccd27a67048dff0b6a24a24f2c46127be5a7412e813f00491b3e38386cf0e85022e4b4839f01152126a93872307ca1abc42c955b10921ed40bf47538d5e2164a0892430e421ed40bf875293c3175c50549dd935644d44ae85d10b6a2ad20d9c80315ca06cc4044973878e25ca430c861289d276e440892e93af16dc2fa9173281d27564d588b925ed274e3ef86a904fa55ea449c5d1112626aa4d0c9a119c5273e392883e93971b7c55549c7814a220a4d0cba50286268466581a718660f1451d89c718f60b44670868f19ca1b862eb83c505a216f41d1899b23da0fcc37086d1121244c49fc94330cd21d7c38949c7834e30ccaac8c65078a16f4259899b19ca1b6c670875190be1d424c0c6af10011c4e38989811259254640a895081cb1b2c5554009801203924e2c009138909d60048274801f0024007488580122212005c009001524b6004892c925f002449749ad80124a32308c0090c2122060048880934b09741aa49a1996206c40a149938e4a1d6434c95ac93130eb444743718db6139c4d0874306ea0dc48a1497f84a22a82371c7830f260ad22c4c5890dc525ee8ac8e5492f31624575496d90be57e24a6c85b230522962c492ba8b2b037408888a3114a44d449993a725c5050e66f894d02862e946718cb112da33842ca8c7b2d0625e22cac96d19c2061c48889392b421654672496d913633944b68c7b2b8a25e66329559199525b61e189910db6332a2d6c3df261e25b41aa85ad07325a5a4b9c3c31bb925b61aa958f12cf12a4b4b496181822aaa4a7d5eb22a205ca4a6c1a5028525261d38c108f7321bc44f4143828606d23bec0090b6e0f14984899b23da242431e86d322623ef4a19875f0cd225b2373c6e70f721df2476ca5312d1225600483a907a616dc2fa84d912ba257c898913b29e64a4c410875f0cd218f4369896c8c8b21643a8462b87462c0a0a1ccdf028618acad28ce48c5718ac5d28ce3186631ec2988ce08c57050c13d8ce48287050c66f431589de33820a1c143174a0c5412d83d70c8a30cc0ae862a83f721bc0fd464587ae096c6968e5302ba25743104315974a0c546198c7b284244d4315c95d0b2b19146654315974a34b46ed9421226a25743108e52860b07548ab817d00d1050e66f81430b9e2e946718c6515fe33820a1c3af02860d2c182886f16ad0c161d7880f174a223c6718c3318ca31ec650817904a20ea4a1080dd0609050e1d7831507ae0a342e7886f111e2454b6b8ce3186631946508c8f189a16dc1d481cb056e5c4c81188ed12ba050c99b939105a617cc8288f85112a42ba18ac3af174a21bc447817119c630cc6328c7b194203741d482512762122418a8ffc8b2705fc1c4440b8f7618aa16bc7710d960b5c20594168517179414542d58b2a164c47e95a905a90a2e42587b5051525161e3912927d924de0978936927f0f0c8e9493780fe05ca00cc3690031248e35691c69243504423a4751a4861c843da941102fe10cc3518750923b0f4c4078179226a44c4ace88fc921b0ae41ae8adc91a3057448446078012175c1e9839f07e62424898883d107619a451389910c0e1dd43bc89a491932574a92489b8c0e4c22447c86f2465156e2c2855a911755ec26692b090ef193413e47818ad61ac2229c4530f0209f2423c19f10021a8ca9f8028906320447ac94eb076e1e3c2ce859b0dde1ba431c81b9071e1dbc423871b01451ec63e087b700511eb613083548df313e448646c1878e5c049f6462d8762215c417460f8e2a1d9a2ccc6f510651276484848ba26219aa234c5010049102e05c8137035510264288fd8880f0ee4068818886ff1acc1b742ef8bc6033c0d0400985de0024523400d92fe4ac2004c009001a102c234840914aa0dfc1de85c90b9e203c51b85b30ae628a424589f9034a288c1e38407149e) (q (ReplayFast.packedGroup 6 0x4ad4543805305be035c01685a909fe152cb3384f10e0609244418d5111f2359a161c5010586151c2d7856909860b32036c5c90bd606d4510806d08b611d4506c44b0f82159222dc5e307720e5c226844b055627642b18a8709fe27a4570878b0052034c12f8a0d03550aae3db87d714f901b62f581b508b617ac0da81611442059c5438a9502d2015473c81090bc629e460382ab00aa29e473c8ca9192e33746778cc7069a15cc0364a798882126470a87eb0d3a29f2510c1470af618c45108a5a94ef1bc4195856309fe05fc3cf86990ffd07161f181c494430ee40b081670332065c06783370352032cb5c4a1389f20cac43f46878bee51fc08a4661858a583a22dd4610dda1bd42e48e750772533423a87b100aa276453b8565089e111c3438679150e301c54a8fa720d243ac88b84cf00c10e5e2b28e150fae1f0453e42ab942638ba111c45b044504ae7d38fc91fb9042609585b70b6a334408481358af60aaa095c109028e17ac0da812b02c2282a095c109028e171c27c85eb036a178c09581a1071e0e4c1df85af09520e5c2268025011e04d21cbc4f90bc61a5c2b4856b0f42519a095c109028e171c27c85eb036a178ca8a80f701fa073c0478135072e29e42a384cb0f421a5c2b581db18e504264fa85eb036a04ac33081690332065c0848a208297059c0b081a9029528c62f183b909b65b242548189106f034c067410982c205a42e785e3077217ac12d9683029621cc06986c906de2aa43d08d5f02121c0c51891c5106d2aa655485510882112c40188070c961ad2084c25b1abe56643818e9f1d2a0424abb4aa994da0e6c16293790c2e187c70a88010b021ad2536c5ab1ec60002330c12b0bd606d4a8a866110f62886510848a943713fcb9885628cc317ac0da95150256122c2f581b5025628841e38a1b033a178c330887314da1104550cc07213d29b63e28a6c8cc31f14069951507722a842258aa926b60d241ca82c10cc12aa653483650f2205fa550c7c5078e178c536d2ab0ad215ac2d4866d0e06599a50dc5eb036a54542f181cf14da122e2458a1a950b13ac70f448b87a232b4643848b196d29b62808a6d1442110426282bf000216bc0c08134829705841dc80cf0296032c0c4859f016d1b2612d8a62825717ac0da812b0d9229ee0b08a7782ce065c54380d3152a0b7a364c5eb036a178c364930f071e0efc527844114ee029406982de949f173c3668a3112ba44c441e8a4f107529de2268a87013e140416f817d02691b3692f8a6c8d9317ac0da95150b92178c1dc802d09fe14040e780d303561a4c029839504be0a1437a87b10052112c53d8565078e0f441e6891b2cc236d2016c811099616bc2b08547094e00b2095ce790b9217ac0da85e307722a14518895d12be44c44a086cd10f61b240b0816703322a1c06981d7152a06ac55b812b15c21bd437687b114ee2aa46f44a778aa211042648c0726fd1b262e485cf0bc64c3c1c78391077e20f441d8a7b0e061e8423a86c915c229c437a82cc8d9b172440885eb036a178c0cb810114ee2b8437a86ed0f62151c27984ff0a0200a40e7844b14f6034c2b283d1035615ac2c08dc11b7e36f409b86cc94ef04042e485e314ee11d453d83d118e52a162e485e307722a1443d8aa102c2059c0cc8a8703ae2a5455b8ae10dea1bb43d88ab515c21bd437687b1005229c41ca8a6282570ee40954ab78b920ee43bf878b26f2583c3d88029156b112c554c69f2542246c1264aa1878e17242f1930f071e0e4453d847515422b8437a86ed0f622a96538802894f71f0422592db14f52a8673c86c90fda1f5c38185652aee11046034a9581a62a2e02381aa8d930ee43f6877f0f161f5c412856528f227643648029089e2a1c06981d705112a1e0a58025019606aa542c3c70b9220442f1819714f216a427f8a7b08ea29dc53ec9e915c129ee3e0844b0aca15aca57866c94f3132c5364a7787721fb43bf878b0fae20944ec8565039e112c06981d7005229d612f8288946b16a4b5d4a21946a2882538c4ff0edd29b67fb85690ad61e845734a6b8026052c0d54a6981a6075c1424a6387724ee252fcfe31fed29764df8a28942738ac5098e2294b713e43178ff694b350bc01246d981961b6252ac2bf14e5294e2ef8ff7248e157a527c7a10e0651ca523d6c1148a1f0438e8484948b05fc21986a322f9288e6b18cf119a6325c66e84e514450e062bd8380801744c4a7991350bf25dc4911879b0ebe18f47bf800a9437358c6e28db11b82286c6df4a3f9c52389497b8dee947b320c66e8ca9053a33c2510cc8b1442325251bc3a3151d00b63e087e1005928d66b18a37146a332251bca3519a209a464e4a35873e2c12518c621195928a62c0866a94472c9c2fa4a2187462c1250dd2f722e62072134c34d0ef609a250cc7232385284e2b996d494230a041428649273128360298288891732bc27285cf25ee2bec4d3856b09161322505c1cf02ce281606789678352259a4fccbdd180a30045fe85cf12a613a48e291d082b31e840ac82ac93e3173c672458d8bd216342ca47f3a8c602bc3f9871f0eb11e1e3c3831503622e944fc8cde926f0704a6f42a1803a00440a541b983721c6c150482b8e3a1d623c3d09f1342219c18a412b84b61a4c0958a728d3717244f84023804604ac9b644438f0e) (ReplayFast.packedGroup 6 0x5af20e3cbb525ee2ec20e2c5eb036a07147e98a20838b00b42f58bad036a160417281c5005a2e741e38bab0b025e0c2f582e706fe21cc356856f078e173c484890b226244ec41e81c7244515be2f5887313b20f1c2e785e3074600b4bc183b907e20d2c402877126f2596c4d39131107a1c0c3aa86f10f3e187c50d883702ce066413c91b32336560c24a8b9286ff0e8c2b7890b22765dc43b887ff06fe200a2b7c3f10696201c3598b9306a62e62173c02d173a0f1c2e7856f175507160168bab173a071444e82e6838b00b45d58b9d0bd6071444ec3c70b9e15be3d0856e8e032e6c1a88b9288932ff460192f717d90b9e2c082e7106e0ee4493870103110b9e4ec85e3077206842b294790cee0e4422486d9031202dc1f442e582d22b1a0e2c4810bc616041dc819d032e159433b856300fa16ac36c8189028a07140d4887305ce0e6c17288028d2f519c57383cd17dd19de2ce934c8cdf20dc0da450f839e06d222dc2b90691113eb0788f881c7038c44e43fb8b6e16cc60a43978af61a5a17fd54300db479424c40598fce1592016c5eb036a00b424083b90cde01b402c818502fa032c0698025039e095c1df844d0bc60bfc6b18a4f072e11642c0851e872f113428f85e303420e3c1fd909e85ff5b043c784b50dea1bb44f4827f0f62113c17e891b0ac90ba64f785f6838b05141dc807d088e06a4a58867902fe0a2202cc06d0cde17ac0da802d0902178c1dc853705d2116c0c4859d05fe16041cb842d038a073c07b81df00b222a450280a50ad208641b5867723020bf46b087f1180e445c88f8fed200643248348663249107160e286c903be029402c442daa3a2a9a1cbc5810b3e178c0d0838f07c60e5c21683fb148e2594a9891d7014a19fc0ea8a7487f71fb43fd82fa85ff0ee422d81890b3a17ac0da802d0cde01b424085e3291615842b183fb033a28f4a8a81cf088246040ef82ff072a0a241959027180e0b9c875910f1fda57a428742e787720b9c1404a3d836a28140ef81ce87f7178c1dc81890b3a158c2b0859f03420e3c1c880b705fe11341fd42ff8772077cb4e87dd05fd116e2f581b5005a12040a281cf0cde116c2c088790bd606d42f1806d005a051417483b903420e441cb8a3d285e291c1fd8965089a149cb0080a4947b17ac0da806d0cde116c2c08879005a0ba4523887288b717ac0da802d090205140e7845a8dc70ee43c982e52c1e1bda33cc0052d49116e2f581b50bc601b40168481028a071433782e9077206841c88397086a116c1fd8a47089a15847f18041050d116e05b947909561ec21cbc39103c20a02174c4810bc60ee42e481ab0f1e051417485811236073c0d0838f265a116a174c5c9096a1bb437a87b12d8227a40d581451afa1e3c40884810bc60e5ca3c844f0cf20fa40d48805148202da036c06d0aa217ac0da8837032e178c1dc82e9237a0622235cfa508d63b8c86a42e98bd600b40da8197124d01b633785eb005a06d424081670332065c41b82e90772249c0c4859f133a01b412d96e880db12040cb8837077206242cf899d03be1674b60819902d2178c51e8a31006629d43718a4500da2a9a53ac735008229d251ec1df077206242d096c108965ba41ca82ff0f261f3a502c281072a3504230499d82ce033c0d480b6924f05140844837819620da174c5c9096a1bb437a87b12d8227a43c78811035605141f481a9016e0ba49548679100919be7e9802c824316dc2da8cd08213059c0b08a04805b04242f581b5144200b4090856b0b0211642fb895f227633c464b92f719b9048608483b90bd606d4510802d031645c40909515124e034c4ce819d147a06242ce866e947b0ee4069805305020e5411087c525560d0c1a4836526b526762f581b5024254540c58109144200b453c9170924f17ac0da81212a2a062c0848a21005a45c44938185133a000451e8a7990f6088251ec1cf0a02132c7fb499daa2a11049558220924f17ac0da81212a2a062c0848a21005a45c41dc814b0cdf522c110445989d6139471f4221947a325a0a5c59d0a0219ba090c5eb036a062c0848a21005a45c41dc816902c206640cb814b01a6116449381210312088405286c9150219843578a690d960cac403834b27ba33c2330c59f077254c48eb867f24f6198439a4221877217ac0da8a21032e052c069812103121674493802d08b205a408485e312ca5a0c1108e15006605fc21981e30509088606992c523022674357836f2bea3f141108d80933b034c3ff88072a3a0dbc0eb8058824317ac0da8a21124e065c0a580d302412596603812a924f065c0a580d3033205840b485e3077211040368e15058a583c47c8417031228c42ce85a10066479a20bc417008e126247cc69d0d4e00a222cc5eb036a28840cb814b01a605a41dc887300da11640c480d305c61d2c534845b814a0b7a22cc5eb036a065c090c56705bd01b62f1844115da0484b1d402d8bd606d45108109077214dc2e48e7900aa01b42b585810bde246c60386f50dda17dc3d8895d12d2239c4488a7b005a518c23a90c9200643ac88f87f108960c3c3d791172202267422c892712c900b62f786f50dda1ec41dc85c91236204451085e30fda1fdc161802d29ae091c02b8c54805b178c40885c90bde1bd437687b10fda0b0c3fb95150772246c2c081ab0542))) (q (ReplayFast.packedGroup 6 0x188c0bd8014840f13fc3b6960f005105ee27784e51ba9007600e807300ee15943d8876b2c1d0056013840307fa188c45b8a8d075a081c61f863b02f600547b480a500924ccc9818581088207b40388997103b48bc7f14015802a550a31dc40307fa0eb431d89212b0a06ea31dc5df092a1fdc3f587df124e583c53888f9014a0a6a103c5df004e100c1fe8a8d075a081c9b781d912ee460411a82370c7615ac2c085f712be11ac89d8dcf1b664bdc6e5463ba302177c4c194e72442147a103c5df118a24841034623916e188c27784e51cb2348c72689d51c05188e6b188b7004e2a344498d630c4618ec61d881d1252257c68a8afd1a6d282e9ad87f70cf657249554081875a100c4fc87c5151a080c10280811416028422086c714da0cca505c0d32efe011c53a82e3031102061d6840313f2080c3e283fd0a6a1fdc3598001140a0ccc1a18563057e0202199c16303520cca502c0d32efe0b7a4fcc7c513df4b74957828113cf05ac0b186d893073804402466198a224a462a4015802a034cbbf80530cc206224bbc1d903ae25dc3ef87e10f62092cb07876d0ed60cdc00e8997014125de4ad824b12ee16048f79681014211346994977900a249c3cf84ff143649148f7495b8fee1fac34f89272c1e2a92493c76d0abe158c2269196840f4604ac18681040e48ea490d1810fee1f7c33d961f0ac9231612282430fee1f7c359869f2d022314050844d25412316069924d14ea1ac2311c6230bea257489a89ab1a5624a469348b7834a009a454c4ef09ca35e244ec6a52e89114eb7f887a85630ac41c7803d0f7a345c22989209117138c49448838926012c24d48778bc2513a438c7590eae1a640bf483787460712337d62d03a5033e97680ce8c872fc426e8bf28c77348c685893d1a4916661e08c708a2715ac335433b89de0cea287c57b09f217141dd878d14ae49848e7446f90a23ae2214c61f0c261f043cf87fe8217427c7eb810b1f09105e27584dd1741033e22085df10e2033c07b97ae86ff0eec3c5859884934504abd81cf0e4e09f421488f90925078e2f585731b7230c466d853118f1038e1cf893e818b097c143402d88825aecb1888770935009e01680270f7a18c2040c6d90295009e01380810059009e2f581b5004e00b43de957b25620f9c2f083b90bd61b1c07e84cd0a2615a428086d904ae190c0238c0703c502a6143828500a606a2040c5eb1139019e603910e804f00b42f58417005a178401387bd28ae515403385eb0ace22dc0da812928aa178475c83e71dc205a40b3837f0ff6260c029824911062e4a033c5eb08de16744f385eb08de0ee4133851d180e020403385511152475c41b922880cf16742af8fe9236a06140cb818b1f8e42947ed80390152418c062806701c5009e01687bd0c62009a237c3b90cde0622227c5d129c1009e2f5844f0cde00b42f087bd089e222c28788b728ae249c60381e728aa0ee41338189236a065c75c83e702c20dfc36a90a5005e0b7c02580a500920744354802683a3405c10c81d10fde091221fc4c9087e15cc66c8cc9282a336a21fcdb7144e33120e8c1d10c76256c4628977212610fc2379082887f528421f9066924f0ee42af88a90a02497c03c86d8916f1ef42f085eb116e155c0da8913902655ec26191aa916f1ef42f0855f036a065c92f488b889e0ee42f58551111619bc454c18923ae065c8da488b889e00b428785eb036a159c094945528ae1ef429b8eb907ce3b841bf81690fda1fec0298d9b0492220c54e89708a1f17ac20bc441036a16043de85e107ce105a227c02d0f7a17841dc85eb0a26113c32180d3115215a492f85010a1d190e2f081890b3a46d444585688a2700340da444f805a1ef436385e1089e4ad422680711a65113e01687bd0d8e515c2f58c071152078e2f5802d0f7a178429b856924be16a427f85012cce06d413e8eb91dc2073c0f187ed0ff625c41269030882f05a441b89d90772157c954859d0312065c4ce81451c2a105c162844e83a344548898feb21c6144c321875f03a122a644581b4913b216475c81b48e03113436c445b89de1394667437f9416095a173d03108b5042636d8742805b04240168bac8213042409a802d02120b9c1bf94e2855717243e082ab08e90dfe6068e7917522e84271837f2aed1a5e54a930286ff1c0c73c8ba90e1a357c5cb42e7805a2e72084c02d175a17ac08481b4838b0f1c4ae891312d104260848a21005a2eac1738109038a00b4bc183b907461a5c1bf87c510f6522c0b492ab13b214742ce807d00761b64365814b050a15be029818886ff00b4bc1810905ce07141d183c70b9e1474544837f0add1a5e1d183c70b9e0ee42b58ae700762a243d086cb06960dfc2b7887b02d259841a2807b072a0afc36c82868adf2fd44448bea86ff0d345cc42e78bd606d401681090b9e5e0c5fd81c517f213742fa895f227628842244109805a2eb4a7181c51fa600b4bc182e5021214745d5951312d222444af913b078e0e8cb2d922307e21dc436594ed0e01042617281c51fa610b40168bfd17f22fec20c857309ba042487042e586be22da084c02d038a3f4c2168bfb17f22ff426e85732f062fbc34b84ed0f421c0c1728551032e04240a28a3085cb12042f196c11fa60ee4a8a89f9148a291c22580f7039e03f42b483e901a6) (q (ReplayFast.packedGroup 6 0x1ab422087590eb6385438e817e80b3000c2ef802710de26240d28a8d075a01645ab8405071e0e441c9822300ea086405282771ed21a8c34c84330f6e13fc3b7819b0fe229dc8a0958b048d09de8c0943b27aa083ca219676844713e42bd85c70a5a4a5c2538525033e05f429591af050101d66b1810b0d5e298c2178223014201d444e845d0ad60bfc13b84eb08c630e46138c3b111230c2111c6af0d22092c8c0845d0ad6088c13b44638ba23a944d5445da4c6118a17fcc7918de320c4448c8085eb354c6b98d71111235aa13bcc89198e33144448cbc848f281416f829b2aa24f143ad410b9882312c62a8c531086222202cc02706da177c001886f131206941d680010216016412d83d70e4a0e6c3b6921f114203fc94492b3232e15a2085c5df0af6171c3188a130fce1d6a02cc02706da000c4c4967910de02940d28a05085e01643fe875b099e4f141128c4680b3009c1b680a50bbe262443783ad0216450453b96bf0eb6113402c41e398f215cc63a401d888216042ef801c836716041b68ddf2c521accadc86590f6102a612f8025095602da034c0810a4e0a1a00ec1230aaa135492f87c1002b521c39a400381520074001802706d202a444f838f2c1a3f4c1c883ad2dd60694b608019002a06140be806905f60754013835b2cd60bfc0f187d909262a8200ac003004e0da4054889f071e58341c8835b00322a341d69157050e0a0400a80410dee0bd425396bb0365085e6828cf512523402054c0031fa6358c013836900320eb40d283fd015216043f687f7180e09dc0be8247014a085a13bc0031fa616042168c070002009c0d28d6306d25b0400c83ad08ba029416f82172a5658341cd87cf053e112c7b4846b1ae235bc67d85311a95085e9f3966904ed02a600180a9004e0eb41b4817d048e3f4c06995fd086a061406581a50bbe5b0400c82ff0f8a1f5c3ef94430f62202c253844d09a6124c0388f69042d0bfe2ac812300020bfa2acd22900f211342b242ff8bbe0b342d2962d0e02134a123c1d527d60bf43f582468153000c013836907fa11740d28fd31ac6177cb608019075a0bfc09f952b2c1a583c37b87b1005202a42258a0d02d64aa48a084d285ff009c0d28019075a06242aa8c07014a0bfa2aac59d0882265c92291d70f8a450217fc027075a06241fe81a506d2006416f8a0505fe1f143ef944304ef3da413b42ff8b4219dc17f914088bb07548ab828508c21b8caeb435991f2126a17fc4832eea0cca150c84300cd078e2ae855503c500560138003003259ac1b481a51fa60eb4afe81890b3a00540f191410aba475a13bcc3f112630820f1c997180e019c21680a503c611747d3911721d6018483440158bbe201c2af924508961ad2001c01500060074095c027075a48cc0d296d715860f5c12d87e10f821edc3ee87e72b5a0c5c04080d3030a05f410e8f830255087695c92a68257009c1d68aa10882126417f900b0505020614386550501000e00a8027075a48cc00a8003003b160455040038bbe005401383ad003a10141c9800309f2171c31885af06b2129c3d84003802a009c00e8a8d0256034c0c2817d04ee000cb3586610102027c98180a500e2369a040c21d2aa23da2001c7b701a6009c1d6840507260e3c45b8a8d00060a84040943f0aaa1b64038851e85431f042ef855900e616bc05084a70d665d1c3d840039ac6000c404964f0499000e3d080030d66301c6168301198d09de40188070c961e7c27f9245154104ae01383ad080a0e4445b8a8d050e0a0402086550dee1894253879f2a622024572977f13164dec0a58997180e57a464d401d8bbe009c1b6801d09f2171c318887f0fba14ac297897d2b4d0076013836d2cf20fe400a88b7151a0eb4330812b01a60a843f38277254e4c0c03b8071003a20740404277804e0eb4112800504ee0e6c3b5941302150a860138a8d06da1984b3c83ad0fc209dcb7993030d8e0292095c027151a005445b836d0cc259e41fc83ad025606241509377232a221c3f39427044a014c13c814b2d7e265c4b24887804e0eb43f086c723c22592330cd6311521982095c027151a0eb42ce859f0b4204ac3e087b7110e54c4a09898b058a3fdc1cd844d23c1221e53a922f1b121cd2095c5df004e0eb43f092450ac65a4c60380a5025519863308c3e8fc31db42ef9245124e00041cd465b841205ac957401588b6009c1d6801507ae0cdc6b1825b116e2a3432d85d10bea25740ae8a228cb7009c5468c3b0b9e196a3b6c5ab0eda0e6a32dcc371872188e6178949184d005600a8027075a0ff419b40b7804a1b6405b44158b6e16d46eb43378b8e15ec27c85df14b618c443f87d7066e14bc295960f02fa1ec432d8284848315a43f085608103265c4438ff6802b005401384030c4605ec45b8a8d0bbe020461f8241082a00dc5029542882b4dbc3e2841526b61e442c080a5140a11ac0f693c51b9a48bc9124791900a19644c14415a55e4d0c7b4424188060eb44fc8a0b00ad02062ef88b70c46009c612801508060ff40bd8d630102105411b8241255e05340b58163031e1b64562441583ae076400287c502f6009c54683ad082a15ac2fb895d226a1e4411a820306660d0c15f86d9158a320c72a8c248f231604957863ba3de092a20ac5df0f8a20144c1879f089a10541998790802b) (ReplayFast.packedGroup 6 0x2942ef840307fa069403885a500fa15747b4407d8fbe1fdc2ac8a0d041e1ad2038c4030002177c54683ad00e209dc9ad87c5141606ec699807ba6b609dc2b795c90d025b22038c5df1ed2085c3ef87f72f42193c35a844b17bd01665e18bc9177e2f3427489288083016401383ad008259f41b68ddf0366205c253858105561da4219406b902e3862034c3ad060901666038041213d015e60682bb2f05010601383ad116e015c1b080412efe0164034807b0d120014b5783330d8d01a622085df28265dfcb218071241648a4081868922ae02d400280370ed22a1c2c087c50f21016645b8041004e0eb402b83d50006301c0008059040a01ec14f96bf245202044a8833509e227a42479783260a17d44ae913501ae000c5d68e5517210166020802700ae0d8402c80c7255d01660008c07116e0104bbf80d7004e015c1b0800304961f7c1a2814d00d602d43b48c0d031e2e42020c027075a015c1b083d50082016404d8097093201a411a8281072a0e6419987c5068501a61d6836107aa025c24c809b03d201f40ec844100d21f4c1a092dd057e2962034c5df03d20314014825f00d101f6122828514221a844f440598082009c1d6805706c20f5403e8205040608d411d80a9046e4d040b58058846f0eb41ea8617245e1354a98934105020a141ca85290f8a0d0c2a8832e81532a34013407d8082009c02b836107aa01f40ec804903d20b3405487d3109d07a63e597388153015c013836100fa076405480410bbe0eb439a86bf0d8a097c14384d3089a4a92054c5df2cb21f2413e407d875a0d8412287df13dd0106013805700fa02a4020416b85020a141ca8527104a27a419e8a708153081422080a90d5608dc25585df075a215cb2c827d142213fc33b40a98882126a020c05700fa009c1d6836107aa02a48df8a8d0fbe219c3fb8a1113ce149402086b08153000402b807d0406081401383ad06c20f5429a81d903ae0ccc293867f073600a415f80a880fb009c02b83610486092c0eb807c818b05ac3e5802913d203120b5d73925ba192203ec02707aa1f7c1a092dd068a0afc4f3816b14b1015e45b8027075a0a84a09805700f60a7cb5f92290d12466c8ab861f058a0ff413c405780fa009c15088b7241601c49149157075a040c05a82472d7e2a8c2ef805706ce48ec0f488670081015e08180b5004e0eb434496bf2826112c22e80570ded01f6123824300fa092a22ec0050bbe5afc4f488271c350d9e1d696bf08d648ea03ec1d503b222dc15085df2efe009c1d687df10ce1fdc03e85650abe0ff403c845c80fb504c1d6807d2d7e0ff41b342a1854222dc0138a8d0039133e8d7952305050a862ef8661116e0a8492f8e3704810a860138661089a0a84050449b899e15e424d44ab8882177cb1284ab24be005234ac4410b02118a330c247116e009c2ef83fd0d2a46048eb925f09aa521cb7295910cc11a561fe85df075a090c12581d903aa1f7c4ad4659983a138c60943678cb209e2150c86706da0eb40eb82a11242466c29a8613008a0162150c1d704860a8402286a900b109fea86825b046607fc8d9952d0db25ca40bf421d84b64ae412d821d04fd007e40894610b92007a182c36719ee0c12348c5231f59007e00f89e88d13478491482808cef1f2c33b467f87aa254233bc9e70ad119be13b87972dc9131e2ef84c70cdd164e1048593073519862f088410ad119669cb82c48843115c10484208b270b0410585928c9720442e292968adf279c0b5856f066519264f4828684374c3c0b082ef09522672107c649294d06862f1887b0342086c0b3820f2f31086e2f1887b034256149818049202e086c83a4647832e169231dc0b902211696bbf83ad13165a4c03c86952d7e48a49e345a198a230fc4a98c548abb4d6c818807b247515562ef96590fa25b4a293c39504be0d0c3e580288a4b0d141a182372759133ebd88534895711048eb44998db205f40b1898e88c7177c26a84d32552129c231446b95461afc37b88570e69118e33e921688bb14040d4876c85131edc144403389f21d6422e867f006511763ad8aef0656067c3ff444785fe2022219c6b3100e191c403880908ba1964adc442f88820db41b483ad24660f6421782078fce081a217c4930936012cb3f42898f821f7414443938dda23e217fc49305fe126a103c6a70d3a081c92242ff809651da144c9e910590146b5d9631008210d49b7805105110a860eb824484ff4ccc14042239ed20a6c3ef864f26c61592109c0fd141a084c1118f68848f100c01342238d6a193c14d4217a45e2c8a02cd39b0509015e31282c507fa583a001c0270006219c15d94630b920154a3082ab0efe11d437680570b0223e48b4844709321a5c2b24057804e000c43385c908ea518c3bf82ab28c2345c74682bb1cf2069454683ad180e01642b587f50fe22b0c202839104462ac413f805705c2085c2318c3e84471bb42e4881114c6088ca0996812f362a1a111c5df19fa112c16685a92dca18ec2b44059804e000c43383ad2466172423a94630efe0aaca308e8d057639e40d280590446096c1eb8a730eda0b142ef812f0ac5088e0528c072cd628149e2829b054101661b696028007009c001898910de01d402c89152d823f4c1b487b9085a0e4452283050f821a6438e844b04ee1a2203ac5df0b02)))) (q (q (ReplayFast.packedGroup 6 0x134200bc5c910a2218c2ef846309aa497c2f782ed002900362f581b5003a177c00b85811c2a02c443987bd001a007c4dd82488163160435680cf2c75007e2c0945708c5005e00e805928ae17ac0da818b0bbe000c00b898b072e09046b185a909a21c0c00f80b480831f8c3fd8564802f007402c94570bd606d42ef84d309aa5b1c92f84a9094e1c0c38e82410332059c00b919b1ac602d40208061015202940d0908d212a3de4421846705e901863f187fb255101662f581b50a6e301c43987bd1b3601844c580fd001a1fec3fb87ed00b101863de853708c64ac43fd87f70fda059c02cc0a9014a25c200ed181003a133426284410002113400185eb036a262c0ce805910c617241de8c0709965ddc2a6876d2b021b0c57087ef0fd602a491280a504260c646ad4059803a13342f581b51626016201ad08521424114343847300c100762f581b5003a2c4c317844d088246042ef80030a6e135c253803510c603143aa86ff204e195405880a9092a02945e28843212a3de4841847305e902c62ef801d09ae129c01a8863000614dc8c084410bd618bc0da8b13018a1d5437f86170d96358c2548265262a00041a587fb01620e740638417008214745d68643131a2fe2063c4412126132454083f127ba244449c8bc10be9031643187f90fee1abc3ef87eb014a4e444b88bc500821474bd040358006177c00e84d7094e12a413282e3262a17ac0da8b130c5e1104000844d2302301c43983bd00aa025c41986fb0c2e103432a9017016202a4052909520ea410c7bc908308e600d2058c7e30ff6015c4ec81991a9d025e3bf878b059900762f581b5031618bc22684412302177c00187030986025c39088630e961d3438b8d63016a007405480a51ed2042a054c245267e092a00ec0411ac600041b787fb015202c40c281830b5e1db41df84d9003902d628e8b97152e2eb2054c2df212608f426490172aee17ec6364097898611042f5862f036a000422591810bbe000c603802f0812172439a80150a9a1afc2ab8ae10fde1faca2f80a5044601b64219092805f110460384c30e0617ac31781b50002112c8c085df000621cc30a87bd2562155c2a885af1226061403d82df212656240528049123200bc10c901700da1fe44e9875d087e41d414a908280db01b4ac1407b8c2a045c84b406d85be08f480b85fb03a101662f581b50316000c220862f1ac6016400fc041003e122c8b8401f9ac6007c11040598a3a2e5c5d685cf0be6257c4b4913b112211240c38baa80af1f8c2fe40418bd613942758a851b9219d46f88e39053a384a00fc175151d007611091708007009c001898900060164013801d0e4a228412d83d7075a101413f95ad0cf61d62001c02700b2000c1d692328007009c00e805900da040407f80f90bbe0eb41eb840504b60da4b6b876d00f6000c45095ad25124acc309861d0ad21bdc8cb8a728007009c0018057003a0eb41eb8059080a0da48c1930504b61cc4395801f002e2eb40958041134501ee1eb825b075a45b4569828301a60614263971103d901b602c801d0bbe009c1d683d7080a096c90f84570e620f5c1b496d70eda4dd495985690fd21582034c25b0b250166013886f00f6009c00e80190152009c00e83d704b6000c43383fb175a173c45b80410be615ac28e8b91088244cc5008a53054e28d2020c95d12be057489d806c803b007402c8041006701d429685df0af613e42e3806b033e14ac29791a90c9a00ca020c041004e016400e835b00d20eb43dc96c106d20e3c1c8960d2dd60ad4b608277148a1a640874041916e000c00e80272dde0fec020930500b20eb45d68b97016a0f4404b81db080a19b42f987a10e06257c89d806d1eda52640a680d708f246dca3940b580b2000c1fd8041175a2e5c1e880970cda1c0c85587fd0eb2007204bc059003a000c03a851c80db071c5dc4059804e21bc00e4041804e09ec00ec0270082007413b83d500b20eb420280270082007413b83d50bbe4d6c02c83ad25b20cb419385692c1e06942d5866f06520a7c7f1404b809610d200ec059004e0eb49198041012e007468b80b500da031420283d905565a1436340c5804e0eb40208059012e007468b80b50b0248cc14486c71316048a036c5df004e0eb40208059012e007468b80b50b02110470a806d1ed20e4ca30406d804e0eb40208059012e007468b80b5246601b205ac0a5180e0a6cbcc8369132a4d4c028c04f0355007602c8027075a48cc546801d0a5a2a844f1898b095500760138a8d00b20eb40208051014a02d420283d9003902d62ef804100a202942c084411c2a08c40138059075a48cc1b483f9058a583c47c8429014a1604546842f2d6612aa028c027151a025c2ef8059075a48cc02080b50882160470a806d080a3da41c886a711f2129c028406d8b0211041d6836907f2081c0368224816b0164550409b8b6a222a04bc00300822e4a02cc05900f7009c43383ad07fa01ea03ecbc9177e24a45e6407b8af613e4a88833680e31c3454b4059804e01645468041034a01c400ed6b3003901c60018041004e2e4c1fe840300b2160422085df075a01c413b87c514164aac53681bb0c8e01ea038c0030082009c5c983fd080601642c084411ed25b0c3ef86c7248a191c92f4059800601040138a8d10ce0fec02c851d0002) (q (ReplayFast.packedGroup 6 0x31acabb89290e0633b458d9625192a3f4c2168a46805f00e42e885f512d22244050802f1cf231b458d8050805f0f0c2e885f512ba44d40c8814d12d22244050802f004e01f403d8cd280fb177c1e185d10bea257489a8191029a5d6c06b89290d9a2c6c2258c932d821e3c53e407b8bea25a444880a1005e257c4a08933127e172415580d1026a0e7c36381ab19ba325c6638137083215cc25a85170d96567a01ccc3b0b9e55dc49485f50e0630dc4b488910142308c0679309187100c61cf88b0805f31a44948c6c801f00340038d1f195a287c65c8c2b0bbe16d440783d109b217b40bc85f5089e1c0c387871112ba257c4b180d701c2037cb129135126624ac98a84d52a6232ac0c89529086e127c2b588ff024a1d842bd8caf083212e425d847f08fa00c431a89da801b003c006801f005e0f142e884150bea257489a8191029a25a4448895f227631dc64083a3103e1e6ca148771069631fc3de8a4910b215143cb894b100202d438a86a32d8200a2017c01f001a003c0178eef19a100be00f800f001a0f142e885b50bea257489a8191029a00bc7778ca71576038c64a402f878a17442da85f512ba44d40c8814d14921ef44b488911dde0284635814d0d8e2a0c64a8cdb198a10b420c83f5061e422200fc02f10a2007ca08872708bd00360038c2f000e30940078007001a515c01c406d8786031201cc3c3187230dc00ac6db132100360078007001a0054017c7210c1e214c2f0894b0166508a00acc23186e0284036890e801f31cc03d976d000e003c0018bb30ba2224c03e8bfa801f01ecbb68007001e595c61583cf0ba217d44ae895f226a44ec0c8814d1576292451f8cb7196a2524643400f80f65db406383cf0ba200bc2fa80d701c2037c4ae9135032232b401c800f0e4251a484c8015052500e62e8805e801f5db40a685d10bea257c4a08933143e32dc64c8cb5029e1b6c4a48c8701a24f3465787bd0d8e32ac26484190be212e42cb8517007204f4457800e818f001c615407b8bc201ec39088530c1e57e492180b388ca0e1c1c6407b800e00346158cb50ba232b462e952512c601b6446806d0e06007e428803c801b21441584007800e007c0d18003001a1054640807b018e02cc6ec95591b1d031e5e78be1018e2fa2006c1a30006007c006807b0206061c023890b18da334c46e897e8207011c5d6407b801a068c00180070bc6040c181816910f61e5cb2c87d12cae155406b84cd05ca18542b58ee10fda3fd403d909d212a425c84d908d05d2198c189877508ce150a006c1a30006007c0038121175631ac668800d178e0df4678965719d9042e1e180ff8c7e264436d8c60803f007c63940f993ae503c37285912739017e6568cb713ae317200fc0070346000c006887b01ae32b465b8b9d0c363172003c00708de03e42f181a30006320c006816910f603dc07e80ff1ba202ca003c8110bc6062c2f581a30006040c18183df02d221ec17287c5003e17241de813500aa151c085800710c602bc309844b0d32283400e891b1ffa3e148459091215e408c840805f045249da003c6c71fea427429b800711662494238908d099a152c84c90930e1a36e2085c7c5060614dc7fa909d0f5e267c95b80068207068c00640f981f231ca07fc5c9102213e4047806b0a8e195c28840f981f211bc6568cb918ba16d42e785f512c6229c0d18b9d001a030422940f988de009c078887b195a32e464c85b5125213b465a8703019f1bcc4318756818f173c4eb40c58dca264205acc8118f231bc1348c7081672f1c62b40a187865b6203ecc0313ae2f4a036c6df0e8501861d089a880b3567c28b4057874a09c2028d65518b1013e2da8c6d07420304b6c91d3121616444998423097d011e2db8a36801b003484f4045995a31cca208cb68083429c01ad6c10f2600a200bc017299500be227975b2ec5008e1f481aa803f17241de85df002e49640e781ab2c5a129c011401d83de014c0284017808a2a2a00ad18123361c7426a400d801a00542c08441002e1ab4b1d80b10926007402089e31b4e28349b795832d65007622080b10b0258ec35696c122825a1400e962503ba0ad200bc5eb036a0054006801701fa03dc22085df131606741da848107d2090402086c704ae16743eb804d0311005e34a80158bd606d40068015002e03f400f8085005e029405094e7047208d402382fd0fda262c2b2401f802e03f407b8015001a000c4c58059076a17241f480410f1e5d840c44017802a00342ef8017003e497c120401f810a02942ef8167005e02842b380490472488499382fd09b61fb49544017802a000c00b8059002b00348c08015003e1314226802f0bd6133458988730c960edc3c780f7180e0004001819d0902172402a83e904ae15340c480b924b25d84027829b06d61fe41708843006a01f200fc015001a4604226802f2d82177c00f8f6f25621e3c1db838f15c20184a989315059a12a402b83e92bc9018691784b6802b00348c0844d005e262c00a402f810a0294357836b015100562a88557089611348c08001001a301c00f88510f1e5b042ef8fd30b922b8400a85af059a12a4206865507d20434a61806c803f17ac439802f162500762c085df09a6147c09180612b725a12006c01d000617ac0da800d077a177c00b898b033a09042d4876d0166) (ReplayFast.packedGroup 6 0x8240474247aa1607443a4424586be4d3a121c3c12db1090639981b6847f214c43b423d81e651aa04fc3dd013d088e69088ba836f03ccb12419b87622d5c1eb825b1cee06dc3798223033608fc3ad422581e61482111c6f32dc5086607987252c49085e2f088608427138c4ac40f187ae027e12d9458804f138c2728be4801b160404f800d009611042c086ad2c76111c1b696852d66369a003c02718ee009c00380f10b66048415d8cc881e303c401380071742084c66784ef1126081a109c02701e22e84003827b19a6081c1e885cf1126508427588c114ba32ea103c1a5185d027e3e28236804f001c2da80270432138c272822504ce03c404f8c0717ca088c4d389b1226a24e410981a5176d027e07882250432139401385b5000e081c5f3940f04f644ec5f4809f034a2eba103c0f1044a099c10c84e5004e16d4003823d04f6085c10389a7136244d449c8213034a2eea11ec0f1044a0864272802707a208865d585cf0752503c37289a7007644c42b5883b0cd61e84110423786c61232109c5d1079e064c0c885f301ae084a118c5cf0b6a503c4d3913b2262027c5148c2c844b086427280f1044908660138219046e08c406080f9190108e638184bf093e54c207cc5b501f108c611b821901e2009c003823117cd08de10c80f10006315a10cc007004e03c411b8219047108ee0d28c38843316d444981a5043108e611b80030b6a224c0d28c22846f08945d5823193ae1744114c1a5172108960018b948447306ca078bd6844318c428e4219a88230e210bcc1f281e2f6a109c14d0ad6369a086cc39281e308a085d65d0049040e1498fce81d3503c629407b8d02572203ccc69281e33b2035c74700cf1b6c36f8c6a804f001c03c802709ba13940d68b9e804f001c0748079004e16d400382bb00ce01ac03d888b03c501ee663857319b901ae2f58db880cf001c433807901e2000c03385df10221724a30946305da1dfc294810f0a9a4b7a01fc8110ed212a42e2806b0896113401f807a818f1c0ca9840b1998e106466e4079821a02c400388670b02009c08180d70216427c2718079018d042e67784e3213d03c60d6800681d321ac84f40b3a26244d42ef8cf9227e53cc2d48a7e81630694003407987a20f4c686402d84de09d425e4027951a001a00fc4e309ca2ea2003c0b3005a01e40588027003e001c668812119a630bc65d83a3070213ec37e40b38162007c013802d0b021104003807919a231dc66980f1185e18ac356963b0ec6294c5d08883012a03a4234402d804e001c03c80b101e2012c0594027800e02c40139457005a0312013c0b118ee007c0908cd100f2068c013810b28ae333a00fc01f041f218c057871d1df9081e22c8c0a816f06a405b41ef8af6296a0f6c3b913c907a61db86828237173408d400d8af600320e8c2f10cf1071e42889f68377066434d41b98c3a06e20d9c56d13bd0686b258666833b214c4ff419990a21d9a0c7c81913410616001878683072144418416b90b2151209ec25b272504ae1ee84388247214431c411b8b66146208bc3c51465043e057845e803f02c403c8007003e03c663b8ccf018a334c2c085cf128a1c34081837501ae29ba067c5b313e502ce65d84eb0165031665d84e9199d02ce0d18ba08163001c03c80c5016202cc067945709ba50742da8c75185a331466381790ba2027c1d195210dfa596c91184ad070223fc2848cbc816701e40588007018a033c2da84dd10c602cc6168c89073e1bf42b580af0e3a1f042258d1c8163031400384e509ba02c2067c4e309ba330a062c00700f2031401680f1021a160400680cf021e17443f285d102f216d46788c8319ba20341d18187132247b437e890b095a142447f410f819e309461d8c390b9e28a4a8f89c0821b160422086ad0926003444184350ca6218c3ad40f1819e1604271810301ae031e61b8cef0ba21f1a062c58109c6139402580c708de1ef406280f10245031e27184e5020603c40018be517ae031c32c80a10b9e1272081d625095619f409140df813a0212067c3c3078e0f1468740c787860f1c5f440c58006306c5f2806d17ad02c60d18b9e813f17444dc88bb12be53cca19913f1caa17cc3d08703029a035c3c04079995a001c03c84dd195501f6a078c5c80f3001c03e8051805a16042208051197201e4615963b0236280203cccad09ca2e72016c5df0882160470a87bd0e761b1c95481230a0213e4b5d802d00f21c9c7e588f905fe220c530802501d2027a025c58108821ab4b1d800d0162124c02586530eb502ceb6094eb1afa1bbc051859f056a38b203ec07d195902461db8091105d01f600384e503462e72028ccad09c632d2007d45719d9003627c85df08821ab49228e15092610943d882b5224d001e0038537001a003c03e8051082a02ca05ac6db244502ce6408c83184a0f1c2e795772eb617d44ae895f12d244d489d889103220194005405180fa003c00680b3078a174463b8c830b6a17d4bad95771c6625744b480d70e061e8489a8891032205340288b1b18dd01462e496c1096a5b640288c568167003c0038c2480fb003c639407b811e1442028c48513d100be20e841b13b5003e0068007001e00bc2da85b3024200e609a8cc8805f0f0c01c85d12eb63bbc2fa80d712ba25a489a8891032202840a6802f19e2))) (q (ReplayFast.packedGroup 6 0xed41af812b05725b04122865b0f6600a40b183232bca079401282f904c207420b3c2610716171c0c4824901d6023a0b0d6c1004600a418b820c81f30e841cf8d9280a301440058ccf151a334c2e781ad00062e8463084ef15fe334443382bb034a518ca308cc9185e1e2c3bf82ed0a5216cc1e986fb089e1afc16e405980b230ba04bc00b000e090406240518016001c02881ad17421c9427581fb197501464378007122a085c39b83d700160a340d681a5075e000c17a8a2d19a6322c6178c611892173c0e5889520464e7c668404f87c603bc7b7816702c221ec12d806f04360eec8c5933a8017002c0038097009e1374272801f25e62e7a027c00b000e0164003800b2ada025c0c5804f00a203e40ba8cef06fa45c20bac00b000e069402880972ada013c07c80c1020216d45e38621196a32644af89330dbe08e427640f98b6a2eb42e785f512d222440d280c717390146027800b000e54540b3956d0202025c00183e30b6a2e546348c5b18da0f3427686210e0625a4a98889109520bbc0d28c5d05a22a0c1fa8c6b18b20d2c3c7804d0045013e003800b2ada040404b80030b6a4bcc0288175018203e40d28219178e33c465483c1009d086606080f9197232ac65b862112c6229c54f80af05e231120bac5b5175a06945e38b9c80a31c94ab6810100062e5462d8c6d0c4225a444881a518ba2a0ca818c59187a0dac02840c784862e6a04bc1a30015017e1e082d080b31ccc0808f5480a30f8c157912b072a54e4177400b8016017c61585b5000e01440018b9118461394aac8bc706fa30e461d823f186d01460289455000d0146005800700be025c61b84e300a230ac61d83c70b9e16d4abb85f50e06257c4b48933128222440db96d9185a308c2878c310ae6106402c409784f2014661d8c3918560e8c2e78051182230da028cc2b00a2011a02fca8d000e002c61d85cf035a000c5c88c2300be002c0018c23186e1b7c5c880c109ca173c2da85f512be258c49988a7111a031a02fc4e5018216d41828c3910d61724a3194610bea1b2c4af8933097e127c2ef87250eca38b4051405189ba0864616400b80a217ac0da8a8d001501460058051012e001c0ba81ad149a16d42e885f512d222444af913b00be01e416d80b518d5025e04b800a82eb001c26e84e30482330a04bd3f1000d01460038a19001717ac04b81b5012e002c2e885b5000e014465c8cef09c65494bad895f12d2035c89d8891016a0b6c6788c6d0a42096c6548a83192e03448ab950318a90146005800700a2257489894330e0605d426e84e3036e330a0bac00b00a2257489894f30f4250cc38191351caa035c89f814d12d222444b1888d07a6041404b85d1000e0a340ba8221046608d436f96d9143e32640a78381036e32bc65580090be108d662e8c5b1efe0fd2119d66d048a08cc36f96d9188a06dc7428caa8467317461e802118b108c61a5940b18b508864b4889107a631a4b6c8cb482eb002c028895d226253cc3d094330e0644d472a80d7012e001c8d09187055a0e3c1c381750442096c89894f30f4250cc38191351caa035c89f814d0166121495989e92b8210ac014422189fe52b20bac05112ba44d472a80d7000e44c4a198703055a468412d94f30f4217ac43980d105360a74150862501660e040db92b3237e455c119972c812f002c2e885b5035a000c00f85f5012e257c4b18cef175a31b449988a7111a0b1204bc3d3001606b400185d10b6a17d426c85ed089e25744af87030f42035c89d817510ce025a0bad135227e053430a807900ce446c91287f70d6101462e885b5000e17d4a9285f309ba15ac66180f30ec5002e11094e3044217442da8007001632e41e281750bea01444b48cf111220684b6c8c6c82eb137410c8cc680a317442da85f513ae257c636913b24461b2c745400b800e09e41e980070016137417f8051046205d2028c0070016137417f85b504b609dc0688e8b05361b2c1958235134e488c0288caa846b44d4898815d0e720a9408f82350a76160415f41758432317a005c3d3000e17442da85370bea13642f6844f12ba257c4b487a1226a44ec448913f00ca05d4149805f001631ac65383a103890a4e29b85b50ba217d41e984d90bda113c4ae9135227e01944b4889112be44ec06b87a10e06461c745829d071e1b2c158800b194e2a0c1498c948563035c65b91f70ee229c41664175a26a44fc0a685d123420914a05805f02ea0ac2110c00707ae06b448a886f05c208841d887f316ad088600185d1061e000c2e885b5000e0f4c18982210bea275c4ae8c95194e0e94b894313972a31ac62c8c5b0c420e9cb89895c861f2eb46788c6d060b13944eb422189ca088217fc21919890bd61d7969485e31c7cb8d42e985da1e2c3bf854f270e27b2170c3af2465025e04b9462858b030436f80c7897e04443a1849f01ae031a15fd131226a44fc39c814d2c450ac61a58552854f1c94467828885430ee4068915b053a1bda14fd6c100460c5c4f4820d841a0ab214ec3b904b60344040429b84b61d2214ad407035501661de80d122b606ac365813700b10a4e23b828981e609ca140c36503fa0274b21427f8dbe030e22a80098186002213cc0af10c61c7c77e427787ba0ee412d8acd22661d240738005800a01a2134c9a7281d09261ee82ad2256) (q (ReplayFast.packedGroup 6 0x840e18c94816732dc05980b5834e30e2059cbab19a2139c65383c70bae5aa43c380b318d6019c06082db136a25ec484890b0e121c1406d80d9226a44c446e8933227e53cc13784bd029e1e9413a40b3ad4e320466884e7194e0ee412c825b114624244c2950315060fd46298c95069607548ab952d01721b2c08a8747010e1a2ca99400184be09dc0928cb30486255464c8cad173a139c05a800118ba03041d4940f15d244f44d389af0166229c220811508e632aa000ccad193202d45ce96a718e6175c1e684e70db616f41dc897504b224c44d397251036321c00089bf118244fc72a814d029e054c06b80d90db626d438187090e0a170c50f857f03de297c657844d0ee600bc1f495b3097900062ec85d719320f342e194f328661e84381857f0c6232bc33580011956106425e84b90172127c482962d028a0fa40e9945c84b344d4898913f1caa53cca19814d01ae1e84381857f0d61090e6568955173a5a9c63983dd04863174a078999134e093c0ae4243973a5a9c6398259134e5c941214259973a5a9c8d08c728487070c643412584ee097c1218ccd17424c244849131024a32749d28787052a4c2448491310746176c1e3880f02f2175c89c84b3123a50cc05980d90d7a18bc2bf8cc92a5216ec279863f04b2240a092c125052b069c617412586062e849848909226244d41d18a2d02f2175c89c84b3227e53cca1980d701b6036463b814d0f4219a4381870522be08240928cc90aee332c29f8585052a318430a86dd21450a564ba815a824b16ecb8c87770249056e0a3808f279e0092092d3091212203cb8c875f125e22d446c89030a8204940ad4293834e2e4213bc277035e32ca13bc25f048606bc666425f999e339c0d78ba904be09960d38c3684bf33b465a8a4b09661b82121c6db0b7a09061e3899a847f338c10bccf12d52329a05ad6a9196233842de83a32c0e02d2051cce719d211b46594091a8c21bbc33285c90c1e0ef440983e10122085c051417b82f62f82048c8530c1e0244309871b0a0d00e642c803880470d7c15c802315e6097cb0687830661028e283871b270a0fbc0518951261a29ac132403985720f843df95f71aca0d7ca6f87150e36211c2c58038847306b43c342358d5e0d943ac875b15de1bbc09988010efe0deca2f4233876e1e3ca75835f05721bbc37495cd026626020e8c201157901a61ef83b904b601a20b1c3b307be0d7c15c93e725e20be4b07960d03a204cc0b141ed8f2a55e203dc8130f7e07b455d8acb00f655ea110caad0355086e1d0821989c622c210bc60f10a624dc377917a841b5d649e6420389c624fa0e0c3e70f764ac2011caf306be0704aeb401390b21c8c42495f72c290046009801101a6008a0f4c1452d45078615c8149279a5a641ae81e88373215ca3085c90c5a19440dc80ae83bf128c01741238766204c428878f29d6345c376812280df204c1f295eb04b60ecc72293d301ce01bca4f873e8383075440983b31cce09741f082b92c1e07840ef81c106aa55ec17392b083f703441ae81d522ae118412e83e90126080c9f4405185720f7c539825d0766583c02841c5893e4c7a0cbc86312ad058e4d291f4827b02e42578294809f171c06883b9009d03f61cf81cb15360e0c16940f586ca07f419c80f527261eb4b1c40fb8d9203d409e406980d22544378817f02de5a2a065c35f05720f7c9b0969d02ca057c1aa81cf12cd01a612d83df0772456c56980cb00d20e6c15480fb071103de0a385c70b5a065c07e80f7039e023c9e741598f1e19c2062c95d12be44c489d93a517a2503c5fb40978b0e298202cc1fd02b259b2028c35f0f1e5834978813306aa4d82027c14703120504025808f03525002025c0ed012a047a01fc35f0c1100e640383430682002e35786992b91001e0038039009e002c0288cad0096000c63083a1174200e4003803f199e13bc45880588097001c01c804b009f2934090404b807200fc04b800b00a232b400381a3185e17441e2975b0bea035c4b488912db2318414e8acd27e632742ba8a83191500fe0038a190073002c0288cad19a6173c1e3804b0072000c5d08c6107420fcc4848911226224e47de87a102c6333c24b802b0b6615ac2ef8cc909f200fc2af40398016334c0258163009e16cc01c404f8016012c0288cad000e03cc02783a1073e318464580d1053a25d42e4829f0969013e003800b00a232b4079804b078e173c1068c9d018a30bc0278c612db224248ec81fb178d03160058051195a173c0e295130bea15ac3b180c4841b001c0058051195a03cc02583c70b9e55b42908c2f18c20b6c48488b123b207ee89885130189058e003800b19a609e4025c00b00a232b41e385cf145a001c146812119a20e8c0b180031742318424b8047199e1df42758c2f009632ea0b1c00b00a232b4668820d00160144656812119a2058c64e83a30b9e001c0fd8cc9034630bc0e2960710ea17d491192f709f61b2c6458cbb2d821ab43aa870302de25ac1a5835118920274aa641fb801601446568cd1145a001c14681a31fa607ea0b1c00b00a232b466883a302420f1c2e78a2d000e0a340b180031742318424b877d2ada30ba106c89b199d058e0058051195a33445168007051a068c0b181fb985e181c64541e599760a0462441758b6e18fa0b1c7c507ba) (ReplayFast.packedGroup 6 0xbb408786b70d7e0ef4a668cd70b7217246be8c9128c61dc40bc83a10dbe290c0168ceb101e175c16482db18fa2424485890f01e644d489888dd126625044468009227e3954a1994f31982019438481b719be14fc2a087a302a214540ef8902805b0ef4a6694630bca28e40f3402187421b7c0828a4310a233ac1e381a307e630d4484890b121e175c89a913111ba24cc446894527f220f40c9819118fa1e84381870501ae05340048cc1036e337caec8151048a0a0464880c3189d002663e91310bae1b7c26f874700121a346518059189d005e0d880010042005c65a802d113232941ab8c9310aa069ca308c3705da18345688ce0805b005c65a8cef06ae324c4328c69199e1704408946d13a2518466c87710efe1b2c1768529005a06bc5d4402d8b720f1c1d080c10bb622942d78cc309e6138420c84bd126a24ec4a1889111ca146c01683ec802f005c0358cad18e6317436f83bd011221547ec843d18560efc0d78b9d09ce0304020408998e6094465c81a7185623ac0d78b9c80d7005c0358c6118ee0d5c645808919a6226464e834d00c2242489a8899193a21940d39461185e0bb430693a11995022612883a1128a1c3405085d70ba624246178ccb11ce2acc5178de3193901ae00b806b18ae21940d38c23035e2e5446596a718d901ae43280170b8220440d3946d13a2518402a878b0efe0bb437d85290d7e01ac2ee860d0b5e141409681ab035e1e22035c1af114a1b7c03580a30dbe022485b908b0e1a106463c4089990625845d64017802e31740d78b9d195a030427386df0b8220442ed886528da27444529461195e1dc43bf8cab05da16e420c8529097a16bc49a893b126613cc4a188ab130e145408a847b0e8d005e00b81af06ae03e443285c1077a069c0dd8c2f19a6175c89c85db01ae022200bc1af002d00b6165826e802f2194a3086cb077a230ca3681a70b82005c6368c3b175a0b6c27380c1121624cc25e88a50161005e432946113a21e2c37d86bf05da1dfc29486cb28da01540d383bd06ae170440883c7005a2e546118c5918c6139c2eb839f0bb6229489c83f30b5e317c06b890b1fc610644998017097a041c7cd402d878e21942e096d91212242c499802d172230c427380c1114a12f420c8c2c805b44d472a80d710ca17042ed8088801344c4a7994330cd244d489f8e5500ca1e940a7891d037a094c01680c100110226417917b0ca21bec35f93fe8043000401080a9011232d46288c7f07860d5c6498353073e0fb44849135035e069c32e8ba9186e508467740a9804200041dd85c1102202246678cb518fe0f0c1ab886506fe4f643c68c9322f611d466c839f0d961bb434f85b9035e069c5d48c370cba33bca1088bb226a24cc48483ed06960d342ed88a5194a330c099820509c210644038345097215fc24f8130811300840008865011231dc0d781a7174230bc32e96a719a5008600083bb0b822044461825b035e02a40108ccf196a33bc6288ba9078e0d5c432837f27b25d3c3c68c9319b20d4c1cf83ed121244d40d38055186e395406b88a5062e330c052808d083202cc7c34021815206bc00083bb118617041ab886522f602243658cad19a631245d08c8b078e0084487888d114a2e0465d40a9835e00042e0886508ea1a7c10083bb2e9e02d42ed88a5062e2be4054891b0c0902d61dd86f50855022600085c1114a0222059d38d06dd028e6558c75198e30b42eb94f8811306bc84f806b89be139c5cf405f84b60f7452a40018002017c6738ccd19d21b6c044806b0c2a319ca0789af11c206b42018ba7017a03046488fbf04de41ec0be82cb1fc901ae044805f19d23334673800100d62e9c05e8c912e4a269c0518ceb034a0ff461a96a718fa096c0ae40a380022174044c05f23622e9c035c1ad0001017e0d88000808303742c640018002017c674889919da32dc0d780b5175633440208c6b00ce0304555894d19010106653894d19022eac06e83c10082242489a93a1031a02ec671404199a2320442d941107822eac2e188a501ba139c0fb8a832a060fd41ba8c9518a60d2c0ea806b017253a42f488a30baa389c67180410e4e0222035ccc50772170c6688189279a21e418f8cda80bf000403580b319ce333405189b31122061c63e956500be328a059c00100d606bc44c80b317420a541d18c9d07820fcc48491352742332c4a68c7701ba063405dc14d10b615fc3de89c8816702cc5d480bb1132329205dc26507820e8c42d894d18fe061c06e8a251212175489a8ce1031a15fc3de814d139102ce0598899017502fe0d38c228177069c02f8c2881670f14168406b800232cc0d78cad0166317444c806a81672e744a6804480d725541dc8c99196a2e7427386db0b7a253463980dd0b2a0dc405c87030e0e1c2c482813700d644d49d08cb101131ef4300406b817602fc05c83cb09ce1b6c2de8a1f114626144d381130e8e50a4b92881b011218dc1b98c87279a32bc3b9892f110213dc0a7818d024e22f2000c00119d632e46698cef19e20b441e281a71875000612f800119a232dc67481af016602d45d584e7078e175cb538c81024a31ac03380c12db226d44bd89091216243c38180d7226a44c446e88a7111a44fca79826f022a01ac0a687a10456591c629412597565a9c64083dd078e5cdc12d8c5311a2))))) (q (q (q (ReplayFast.packedGroup 6 0x242405040338622389c1f08c9c802f32b4668885f1c3a02442488c2f193a1e1c56883571915003e007801718e6315caac8b96802f003c406885f002e31745ce83a904a225fc46d94f112da30ac1f080dd0622326200bc3c3001e069c5ff889918b6308c42f8aeb2486515c2ad856b0f42063c2a48c62801f005c62e8c73196e387461583cf001d005e00b8c8110be38740488491184a31c43c38ad106ae31ba00bc835002e00cc0578c6a80670f0c007c0170e6e170c2c480af175630e466280c101ba13842f4800f0baa1e1a00bc85f0e36102a009cc3901ca2e42006c1af00130004009800d2d0600040048013001a005c0788ba7017a32441eb83ad186a5414675886f05c25b5c5ab8ca30696087415b81c919be313c6488ce904b63334392816d00ea56b466b8cc1099e187c309877b083202343cf8f98802f21ac0cd400d80120694666801719d216f44068c7d0012000400983ad186a05e41e78037174e02f406e8c91074e09ec6759421117622fc45e913b114e23d443782e119460adc456824f008600cc0068cd719821dec27082d90d9618ec1434043994630d41e78cdf2bb21eac0ca828f064900de0d68008802f002400096ef0027002400b80010012004c6668037034a319c67486e5074a0f5c61a81ad174e030443782e105ea328c62781cb04de236c46f913511e24e8466f816d19ae0d3c3bd9734806f004c004800110d60ec45ab82c707ae319c666873705765a544478c4f273e328c0e581ad015e17249fa965300aa2e9c34c891b0d961f74060901b20325034810841f2025004e0098c35034a0022009cc6718fa00246668001002e0f3c0bc8251074a004c674880d0086328c15b803711ad010e0098ce92cf606b46758ba7284259444bf4013874a09440098ca3056e06e467584892e0500de470897f2e05005e64880bd2e05004e1d2886b0762094475e967d19d6313c0e59461035a1b2c5d387b504d9002666680011966002401b8ca3002e06840098ce919d6010cb418c3480870e8c2de82671486581c911965b0d961b440218c91017a4d240688ba680870e8c146834d150619cc48481f1226a247418e8e5501561ea443e89c4802f00dc6518009196633340008c67002e010c0298ce9281e45345414053869a068c5d380c10546242c46e80af27ea1b2c22a81d1189d01061d094d8806f00246598ccd000200dcb418c67008603d462783a1281233ac1e3835303960fb448581a311ba2e9c06095bb08aa108c674403780020024a048ceb07ba32cc61a80170342096c67481c307463244b9b815d189e24241a98be2802f30d46598ccd18ce00dc00b8ce8806f0f145874017801209e40004009996633340008c7d001233a400b803718fa328cad08ceb0082010e64880bd03462e9a020c3a30b7a0d3415b8a8304d624243bd913111e6335c9d287a10c62337a01bc5bd1966555c6758bff18ce00dc64881630ee25c6201bccb32aae33ac5ff8c670b7a5c643bd80f719ad005e65983a30b7a31f461a801719462ffc63380371922191467585d72a42488cb2d86cb0ee253b46d6804112d624243a782911239010665983c31b5a0fb201bcca3186a00dc675952115065aa497b890919be335c2bd86f8806f2ffc3228c66802f30d42de8cb318fa0f0c5ff8c672cf633ac2eb95212446596c3658771002e3244a76835f030e242489a91310d0a395441e935b01ae58fa00bccb3186a16f4b3d8ceb09662e9c5ff8c672a42488c36582c725ee335c1dc80d1009e051c2e38189050a0a1c0a08395072206a4076811f00e614ec01b8349067e1f8c3ad4009996633340008009002e328c021804107420d3415b806112164fd4b2988dd11de0b5a00bc86319665bb443183c30466319c64883a104a202bc9fa8ae30346187c30986990f861b2c66b8ba701824f9447188dd056a241c485962107da33041a984fd040a313a004c001196630d40048ca3002e010e73c8c66802f05e40ce8ceb002e0106b2a8c90802f0d3415b8618801300046598e7910c608cc6338c910742094411a8c4f06a6072c030890b27ea23748bf40018002005c00488672b0d008612d83b100be19fc10582090db227a48b64009802e33346738001196600245d381b5017a46c42738c91073e102467583c707e6242c48788dd1266229c446802118ce010463e83e30202096ca8a850d14e605340978ca326f20c6c57081f10d9655741594041873e102467583c707e6243c446890b11de24244739131077a290c38689452ae61b3c41c87430e8a337c3d086cb0dae198c09a8ae10bde335c3b887ef13b20104651834d056e2acc3d2889705aa0954308813b02721b6402d8884808321ec0b482988043139c36f80c10e861d1c22a84bd04de073408881150e12010c239805d0b95002600b8ce7000200240d18cb3186a197467585c906fe034420383bb004231f44ba825b01e6089414d915b1946014c37696a919be177c155813502c21a4c648814b245a0d342b1804112364202020c5df1022209416140218bae0dfc1e288fb286a1c344a2834b137a360c1ba839f11d2053414b8c9103e20c2c25a8ca30dda04cc1a240118b92101c09f80110bca03441dd86d50042211439683ff13d252c402581a88043135c26a84a9088a0fa2004c1a30002005c6738ccd1966319c0108c3528c2) (q (ReplayFast.packedGroup 6 0x15ac3208ba30d5a1e5404cce411009002e1e19557030e242448891311272002c04c8c9680172644365955707be20642f5835f05ca050c2e691d509ca334c41e8fbd0e061e843aa93610016120a055c0ab18fe32941e480bb017b475400f8cce81772064059c5eb016502aead080ab074616dc5cd8ca9151e02d62728c9c815756840558c83016a0f041d1858e816b2e5c3108c7681570f0405a834b06a202ac05f8a2708221dc42b580bb017902fe0c287ab0b4502f661e81870d5e24244029131152102ee1a583c10746206440685eb014209444849131274a3ef40a187a1061a0c1c402880311fa248476e40b587820e8c40c85eb2766242489880ab274a02ce003814281572eb40558c6d030a47542728cd281572eb4a208cd281331884645402583fa0f741b287bf0f9259b4a2986292e920b3c07380eb025e1aa40128099049502a67dc85b9286241c41fa84af0a165122052c7250429028e82894432175024690e824c802f005c014408da2be07c411740898c3a1cbc1084075905e45ec328821e803b0ef42e49419003901ce431823280d703b40124061805e145a02ec6a903b20932021c8510085014e1f0973e805b2144a08802d0e4e043a021c3e512e6166ca23884b0e52071a01fc25b07ca0eec290811922b602044a889e9059e082c301403791724e82019c25d2801004e0de81bf11f9003e372940f2aa626ba006c859283d002665387ab19c5000600081b1001100060048001001e0034009803310da096c01f8037070e273c4c94037807e004c0c581af10da32b412d872512f22bac2ad89cf006e1d641398cab099e1ff46578c45014a187cad58419207d00fe1ee825b0772254401bc86d0e4a21c2019d6831855005e1ee81fd06ca04ccb9c40138026005c00981af0d1e334c9e48cd103164c244848911236a44d48988052802f5a0c61740138d1e4f24b418725035e21b42ad89cf12f21d5c00986cb002e16f412080331759005e5d5803719b500360048001001e003465693c919a231dc0d78ba10c8a334c2598294801b0024000800d035e464c0c5886d173a156c4bc8caf1956138420c8013210500360048001001e003400b8043007e0a4c0d3886d0772156c4bc8c310f3227ec616403fa79201742eb818b279200fc2598c5312f23314270808d1d2500fe0c583c727922eac2de9521030e47b4484890b0ee2156c4bc8aeb226a44c44a08ba3173e15ac2bf913f29e6106497b831523d6150428b8b99026e00fa021c073002e01840c58033877219140194017808601ac43681a7078e4f2400b8c38808701ac9e48075190216f44368d35107e1b2c381804280eb062c9e4807509660ee42ad897919b61e6401bc037198901d643693c9175616f41d1952110421b2c69a406b80d601ce0d38751187501ae030818b07721d4c2ad89790f3202c466384e1210501863a88bac80bb28243708c80802f16f44cd909f0d9612c4534801680b7314c1a88ca6808739949114017ae121d6c84586a50861003e0048001001e06bc0218c61139e31244368cad0d1e334c1e385c3002e33449848909122244d4898829500a7203c0bc85d729e644fc72a943301ae1c0c2ed855b14ca135c664857f093e16ec18a85411201005e1d0835728c2322c3658353002e0fb405c890b03562374477813701f9010e0218053196e06bc5ce8c5d139e311437285c310da03042ad88a5195e32acb1095b5153d014e43681af00862e7462e89cf188a0d5c64385c101825184a3686cb195e115447188a5120e5884655404380a6016c635868f008631b202dc053035e1a3c02d80c1139e55640d38c530ab625e466d8cc5014a1064270808d1eae4dc47c9403398aa156c4bc8799198e02c4052803280b72eb45d583c7161d014e0d7805306ae31645ca886d034e518c4e78c3d06a625e45758c5f014a1fd4270808d1f11014e0d7805306ae21b40d3946128c651b405786cb0dde1dc400e869900b603041e383a100ba01ac1f6834b00c2005c1a88c8512f2082c4e34061989601844bc8aeb0b7224d4623856b0afe250c20c9383062901ae060890b121e24cc4538061153e005c4bc8c8880c3312c4bc9621188d017638f883e80b70f1c1d08b991722016c1f6834b06a6553c5c9405b87422424485913511ba23bc72a80d705e22e4c1a981cb1681014e0d7868f175a03041ab868f192e21b40d3946118761b2c1e28017139e3152021c28d14061b8405f403789c25c8a019c4e1011a3e4a00bc45506a623747384013a04e47043ad400f80120004006800f002632b463b8cd317420a544f08c608027004c6398c57172e556464088690b862e5ca3688a518f201544fd8c748027003c0098c5d19722e7400b8cb712fe236c89a81a7284230aa00bcb9d18ba21a42ed80c104a25184a3189550d961bbc37480dd284225ec45d84e111ba32ac1388583074a01542218c868027003c0098bff18da2e5425980be8027069c2e1800f002631b46358c23172a5084434946111761b2c4998941257615aca3688a50afe318c62f87870b721384b10841909ea04f425c4013801e005c1d0803300260e844b086cb28c21f34678403390d233c43e68c38802f170c5d5886928c2518c37485db0c0a043c3f8882a801f003c6568c6118ee2e8400b8033106a30ba019c80d0742094442f80dd0066) (ReplayFast.packedGroup 6 0x16cc0d9856d09ea4c4c4af8ba9128203442038ccf006604dc1f485170832012e0258cc2802317ac10680470022172499184b50d9601d466e809b199101d61e781790b9217342d981b30ada13d4a4c86fd262601c44af80d706f22eb4669893312824c7c068840709c604f401984bd02ee0fa405887032a9100461e785c9076614dc2f58cb5084e32bc2d981b309ea3db4a4c931300e2257c0aa80d7173a32e44a08cad1932101c03a81370022145c20c8caa808f17ac1068c37186216cc2b68071264630ea007c0b7006a002405e8047079e173406180ab019a4f3405c80f118d2333c0078cec81e3048407f8c6b13963342055c5cd0b6615b48ec8ee90155033666d8cd902ea318a061ccb518ba32dc30584e31959011e6158c23186e011c61c40bda64602dc2e68035019a03c40f080bd19ba336463186c1195d02f62e484b5079e1b2c0d989691122030cb6c80bd18d9030e65680c3197103c601a80cd079e4c8c2e485eb096a02dc00480f1019e4f3417681b5023248d408385b501f215ac98a9510820f3274b548cd281e316cc2b680f8819f327cb548cdc819b02dc01a800901e2173406680ce81fb3364a928cc881f317342f98f6d12d205544488c9905b6316a078cfd5279a1b2c05c8c2b1556308a067cc2b184630c41e180ce816f02dc0038238816f00d400480b7000e0c5465880ed186617440bc85b50786595467183a300da31940688645279a339466a86fd2e3222c498489910a12242c2568a2a81db001c66540b7800e33840038035001230cc05b83cf196204846718785199502de2e8878f26462b846588ce50d9602dc66540cb8b6e16cc69440bf89de224a013c02702f501861d185b72ebd011626e85f0806b31bc01a8009008a309413d8c8310de001c63d96a906b631c2022cc25000e31dc63d85d118fe0da4a92895d226a4e8463883d505724e54641803d87b6217444f40358012309463980452caa320403080cb18e659546408061184a17ac01c8c71006a3f4c9e681b518f631dc06893a10446315a01ac8590ad602fc0f187bd02d600f43568715006a1ffa030c3a30b6e1bf461240458012309402280610197320c0038c7b017e5aa46a48c7080c331fc61285d118e64c8c64083a3182231da022cc7f184a17440bc8c73141201149918c83101e001c63b8c7b0b6a5494b54840103ea5d4c573895f18e201940a887090e0a15043d1894102b2352498f813718f2128c030404598e63ba4640403990b21e5c01c4009834a01140048c72808b011400481a5190d01160d181a50089028e6088c6080f707cc0514045808a002420495a107ce032c001807b030a17340908b9d196e32d422d8cad0bea1b6c4ae895f12c6251c89d888d103604243b887032af63b9491887a1139a07a40e78257029a55548a98fe32a2232ba065c4092e1901160d18044818731741e880c31969011600481a5008a2e7465c85c9096a5954365833b196901160d28cb907a232dc2db8b9d000e2684656804509ca31742f687a10f56032c64c40eba74a3262073cc5d00c632d2072c56d19b9030e2e7870d0dbe50b205fcc790ada31ea05ec5cf18c231a405bc4e329f1029e5a98ca48013068c004405b8f5617b2028c4e5178d011e031914d0141008e2e689a080170f1c2db8411008e15b427283a30b9a0fcc8f68991121244c431e85a3107a1e8c37340098012008c0058c6f00b6061402885cd18ee31c4a92895d22624e942048c8280b72e5c62b837d18ed002e01180090e6e002c02d8b991742007c2da8929175a0f9c091405b8016008c32e802300160eec004805b192e24f419d85b30d96473c646405b89de06142e680030e6e1e3c028805b19a632a42f385b52a4a24fc4ae89690b920de41bb913111220fd4a81834b0b4228749968cdd090e15b427a81c480b724f419d85b10d9612d2005c02300120fac2f589eb00162eb45ca85cf0d81002e02d800b192d016e1f5878f000e016c2e6831480b7208c1e1833b18da0e845558497017216cc9e68cdc804700240118b9717560f0c00a8ba080470024277805b190231bc44d8c83014e315c0c280230b324752053c3eb1136320c2db863f15fe055c1e085cd069631c4053831480b713bc1e1805b192a16dc31f91d5030a316202dc3c309de02dc0c280030b9a47542f38121127a24fc2fa8cf106f20ddc4b483e7004622441fa834b00b6075405d8cdb2d5613d498f849f017a0af424381812bfa0bf4145827d1c9502f60ea83b305ee4cb409b8771023502ee3ca81491a9902de1e184ef0bd6001c09081430b9a475449f80ab874231aa005c4ef0b9e24f49dd89450b661b2c1ce83a1239e3652004c00b0012324c63f8ced07860fac6678007003e16d418a85cd0812474c67783a11c6631a43d580511949002600480ab2caa2e62055d65518de0f0c1f5800719160c542da84e50b9a474c1d08e7918b100262f58c9519020f0cad08cf1101e173c00483df06be0ae417281431a92336cb5585b309ea519c8ec87a106ee0e842418343263e31ac0af807f093e5a740e780b680132eac6688007024213940048e32801702ac40c85eb0016324c63f82e5078602f40a1400b903217acaab800b18de320c172814311da06cc6a48c788017002c5cc80bb2a3e25a205dc5eb10320b940a1835f2aae2eb42db95130366))) (q (ReplayFast.packedGroup 6 0x327462d940f194d00f60868c2e8073001c6198ccb19c2319448b8ce280530f141e58c98803700a4163800f0036070c12d80bb267500a601c836b06be00a201cc01b058e003c3ca803901de231a014c0cf005100e600d8d49058e003ca8a82c7001e006c003879507c601ec91540298346007c0148121000e26842e685f512d222440d280c300720d2c1fa403980364f348c88007134217340908795058e003c1f1960b2ec2013440580b7225617fc011402980360b1c00795150292295c0ac8220804700a4636401b83460b1c007801b00465932014ccd313ae33c2011c2c7001e012400d80f506d6001c1f1838b07320984392951503a2568c56d81732caa202cb2e879301e1006e024836b000e0b1c00783e30202545400d825b0766070c0ea915700f654da00dc2c7001e001c024836b020200e4a8a83e300460abc154939303fe006c0b9812929860c5c40a871880470b1c007800700920dac08080392a2a007c1ca838b04c20d5401182fb237200a2011c0070f1e008c163800f04c61dc43c9878f0f060c8c090853d0bea25748988071007a0222038c007134204240d280c680530b1c007804906d601c413183e3000e007c01495d703ba005c08981a5018900a61b580710f261e3c3c189a10052205c078824d0fd61acc3f880ff221d01c6100869f04950126163800f07c601c404281012c9a59fc03f839507160122042c2c7001e01c4042835f16190216163800f02020212063c007062a173409085f512be44ec9498cf1178e32da042c071058e003c03f96830e4a593404281190eb101fe163800f07c61e4c3c1816f161a0abc131832280e3001c038835f058e003c03f968f2a2901fe163800f020201fa062c007062a173400f825b04c2035416f8c0d173a2e54a7a80c680ff001c0388369062a0d7c1a5801f058e003c2f5951501964cec56d801b04b6035403f80c501f2109c2b68cc919b22e8c1be8c62818b15ac3fd85f72c92518c062407f86d20c541af834b0f1e1fd406680f880e30b1c0078101000e0b1c00785eb023a545403f807103860ae41aa8aaf0a0501c6a8a80cb07c64cec03d81a50716096c08c95cd00e20bec0c084b515ed01fea8a83e30f261e0c18b8d5f055e0ab489581eb071601fc085411d800e0b1c007803987c6545456d81c3057200e41da92f080731e3c01c8d3d064503c63c182f301e101260249008819b17ac21380e50ada0f1c066407180e2573c1ca82bd2c820aba08cc3950716043a089c39507164bc2087cfe12b9d00f63c987830fae00f2084cc5b274a31b2075c0eb197103fe2b68571197903e6afa8b9d175a2e545d18b9b07422942078d1a30a9d033e1638b0d001d03165d080c51759007e00f845b1741032e94c919d28b502de1ca82b9038101ee1ca87ba807b0b3cabd4039868e0c22007c00f016e00d4004803d00f606b401c40718c2e184c3ea403980720eac44780830366257489a913100e230a49d28c3a80f7002401a80b7001e06b403d40bd8ada3322058c5cd19a603941098c6c81574e846524099998e5aa464d407b807a0da474680b100f60f5415c809912ba06cc6a480aa80f702c42e68071226a257403d8106816330dc5c88c3911ee30ea055ccd917465a9c66e4099a26a4e54ab08bac8107033c618407b8b6a007c2fa4071a74226ac5cd403990de0da41d5960b071e1012007c071001e02dc01a807b0106352405b803500e201ec004800f010617ac1068035016e01c403d8009001e020c01c8197013217ac9e680ab036a0474042409999e25aa46a48ca68073003c0048035016e01c403d80830bd6083405b8009006a003c038807b0bd600e4041819710b20264055c53702e23c4c62d806d1939026665393a1226a2424050820d18d5020e0419655015616dc774856b0ada15c407280cf197a54841af86ad2cb61dc404c40ab878614dcb558cdb19e216cc0d996a9152e076cba98f6d26261e7465387030f42035c0a68bab069602ac1a281fb1c69020e2e685eb030600e442c80830b6e0e8c774856b0ada15c464f8cbd2742055435688bb022e44ec1a595e32cb5020e29b96ab19b616cc058407b806a01c400780b7001217ac03d8c3b010630c40cb8c39017a083461140bd80da30ba041c1b30ada25a444880a11846592c2088c3880f70024038800f016e173401a85eb030600e442c8c39185202f46188795010615ac2b88c2d0d5a07b43ff836b0f4201ec61040bd874616dc1e185cd15e902c61e18f6d02aa59ec65340838786103a038c035001230ac00780b70a6e17ac038856b0ae2109c655808319725aa46a48c9881071ab43ca8c2b0072216464c804703da1ffc0aa88bd06960dac3d088f506423112038c3cf00e232dc2db85cd0a6e17ac2f98f6d29324c4c4ae815501ae2e7464c835f007232e454b86850e061354041935b239a248c04e80850eb101c6b2580730306004664c96a91971003e05b80350012003c008807080eb1acc126407180ea17ac10680b100e233b40308cd880e30f0c29b80710ada5aac00a8cc880e33ba466d85b3080201c40a6815519e22aec65340b1878617340658c3918620e8c57a4075996a30ac65b85b7079e14dc2f5820d084e3db4038814d02aa32e455d8c988023003c05b803500120042023cc2b27423262008c5eb041a1724023801119b2) (q (ReplayFast.packedGroup 6 0x17608480c9004a02dc03b80a100220e7c45886fd09ba15ac053890917c603bc1a5805d18be30f4356809d012101762b584dd000e17ac04780ff0876027402e408f806603442e3804f080e311c0478093296d01de0648025000e00d463d8c81073e030c63c8077018e315a03bc5c701a2101c0a381410066013c035811f011e31d403b84dd141e1352084c025002217440848cd3190632e464b85b5073e083c1018cee8213172401280b70022174410780fd0096041e63b8c8b199e03361cf8944809703e400880250b6a031404d80a1192631a41cf80d1080e00ccbaf88b119b21374025808e818b16d401285d1006a31fc1cf8070804b06b401240a3800e338408380ec804b004400381a3185e30cc6158c270b9a028c61280cd186e2524a928c3912d222445418c29044a308c06284131876009461040cd8346028c61280cd2ace30ea066c1a3014630940088c271856001c6198c2f00fa30a404f8279184600f461c89b3019a2244616841305023082051c0110346309c615839f000e30cc2e68c2f0b6a04240d18c2f1856028c61d810d18722ffc3228c22821b001c6198c2f0b6a0044613839f07861734571804d23b1028e0d18c2f0b6a00446138c2b000e30cc1078c3917fe030c6118c3101a20ee402785c7028e06240518c2d02822a5c26e806b00e9042e65780c3196d04261018c36820f2524671410398ee31fc4a48c8081fb32b4639809b196903e60038c7b19c2026c07640f198f631cc641807d18e101ee664807b19a101d638192fd0205017602e807522d6075c21a40ef873e4fda035c03300d500c62db8030819b173406640158ada0052072c0071961007e00f8000816f0f1405b40df93ea000200dc3b1003503260908000801f0b1c0074033819200ca06ac8630fe5033e05389a6819b13742b889588177173c05d40cb877a2a62063c0ad281d02861d080a10dfa029c48440c5878e1302061cb27036502ee1e38a88816f0f4c1e78dc6813326e445d895f013217ca058c2b7070a4e82056c6e50153269c053803a811b50cc7de87030e7a1e8404640a7a26a44c404cc7db227d00a61a68028812302448b5408983fa590a041c8dd2c6e4fd203ed3a507ee2a0a03dc56d15f501ce4ae895f226244ec9d2804880df0e8437e4055805e12f2020c8f9100900a60aa8116803721ac5ab4017802e1a447c74017802e433c8144017844e148c81b40158b6606cc27a92d68023005c163800f003200441ee825b048d004600c8017058e003c00d85eb00e6015400a806f000e0484697820d1d161b2c0208029002208fc9ee83a31042269c4d89135226224e42fc85f325f653cc0444041800e30cc615804d0081005600b82c7001e00649f8805500e6005c163800f00320ecc12d801b000e34bc06882a122ae0a1c30e86bf0d9656b41df801500fe004411f83a327ba30440534015985e30dc61c80151855015600b82c7001e006412d8073003617ac021878f01a25b74106874900aa2b848ab81ab13ea1b2c175807b010615b40d9895d226a011c02097532742035c65481f50e0609ca03dc0071a5e30cc6658cb11942339466a8c4d02f2203c1a880a880e706b400cc01700360b1c00785eb003206d2020cc3b0b7e30a200bc017058e003cab3804080c301f4656404180c2352400b8061032e0b1c0078915000e006c039856b008215c403d823f00fe004404c80ad18da32a401b940e815b005c35682c7001e1bacb5484e517361c9414480df054d01ee01e8c3b2d9e30a2020c0071866332c6728ce3008232c2039c01700c2065c0908007003634bc05685f31876339475a8ca880c3005c163800f2ace005c4fa800700360b1c007891500f630ec65c8ce5011233741e280611eda33c40aa8073195101ee00b82c7001e2454003801b13ea17ac0568427009a0ed4b2a96ab00f60f7415c835f121a1ecc19195cd021e4bba03dc007009a01fc03d804198ca010465040ad802e0b1c0078915000e006c69785f312ba257c898913b2caa00f41e98f6d29e605343d082450022012441b823e815719b4a3394991a623db2051cc330ae230b2044c0e519c901ee2b68082809b30c42b68c32807305e42f9895d226a257c1e9866d28ce395489f891f0d7219a43d18541125a4c7c05684a4802f006c00b804d0072021403d8ccf186e32d403c8061134e336489a8d49015501ee00d8017009a021401c85cd024201ec06183c5074618fc0514085807217340908ced187231ac65b8cd107420f14038c4e323a5013600b801b009a333c61b8c6919da17440d6801f13ad0136163800f2b4a005c00d80390b9a01ec0268121000e02240d68d49003e01c446980848113005c00d80390b9a01ec02682c7001e0f5c1b480b12d52021415c939512ba06cc07e40858b9a041c4668c5a809b1734163800f07ae334402688c880f730bc61c88cd184501c62e8815523d62bfc62d404d86d244d49d08ca70572589c9ca8cf0802f0b1c007801b00e2001c991801700f63384652804d186d01ee0038d2f010a01ea00bc78f15c20edc1ee82b906be0be43d98655002d0216003801100fe54944ae89692262224416d810918c901fe0038107199501ee6178c2b184630ec2da84e3178d005e095835f05721e3c1db80172b9d01c61db836907ae5b82026d6a919dd00460088cb08093) (ReplayFast.packedGroup 6 0x3400380030086568465a804300060c542e684090095013e57f8c5c809732b44a48cb68093001c18a81b30bea2ff42728e24808f1dc441184bc8087000ca7140378022325462c8b9919262c246134003ab4a08b4001402d802231646458c2713862e62001c1a5005a09ec0d680031342173401b8c7f184a32045cb85b709de17d44ae885d226a4e84b028c70806f00b40d6800313421734007827b008600dc02385310c45011e13d81ad0006268401b85cd173225245d040378b6e00dc5d44043835a09ec6768c391756032405f4037820a30dc00f8892805b069442e83db051618ccb028a8d002209ec021802d18b232546138c93191e00dc642402d82e25094381827b005a30e461b8c330b9a00fe4a48c2e805b09ec01f802d18d214c40d68b94805b0e9c40683cf0ba205e413d83db04a200b436e8063109a506c4d389af11ce389c9d1888d052e03840fc8740808731fc6128c8118e231ec62b8037806e018a016cce1005a329201fc3cf18d6338c6538251074a0554764802c803300645cc40338e3e17ac6568caf018201146558d132bcd00c62e689f0805b05e405840298e06189a012c3a7018d00360d6800d004a062c0728cad0ba200a465a952512ba44d40238011190e252465b8eed009100a600680e5009200940c58721009632dcafb8645008e22e4030400d8022012401285d1001a00b40148c8b192a0e8c6089567192500a6016800d004a01242e8839f0062028c01480332aca3272019c0250ba20e7c0168031014600a40198ca51292329a019c00d2aca0122018c0492ace0032016c00d004a0f1400885d1000e00b46458c8f0b6a00c464984e32a4a086c227895d18b2035c89a852127423212018c00d03320122016c00d004a01242e88007073e00b46658029193a00fc63082db122224e40d980cb199100b60128049001a06642e88007006233842719525011600b2018c025009200341cf81990ba200a401684e30e6617940298ca4805b16d40128049001a0e7c0cc83c50ba2113c2fa80d712ba25a489a88910bf22f8c0a6834b06a600b4652821b0086316a016c03f2c722a4a006c0250ba200b400680330062028a019c0c9002200d46458c93192a0e8c1014031801a00b40648025078a01242e8839f020600a40278cd1199e3274061863f136e00c43df8cc918c217e40c984e91dd247b4019814d01ae32ec2b5877102b61b5498c8095088a0d62027c5d1073e03241e2802902f217941018ced194a2034061803100a61efc66c84dd0e5a1c9c0cf8cc3012e314477483f313360d4c48484ad0a72045a006c02d0092001c0068c7b01da338c5ff864518c900360128011009217440068c8b073e00a4b3d8c9c801b00b40088049001a00d464a8bff0c8a3162006c02d004a01242e8839f0052013c2f2800d194e31c45ff8c5a809f1914024402d805a0122025c19d00930094008804b0092334c65c8c970b6a0e7c027821919dd013e0128cd3009e31b413c8a0719e1013e01285d1000e33940088c97073e00a404f8ca88093012c1468011004a174408283d3009232b450f80e5190e16d4b548c99009e32d42719525089e17b44ae895f0f4244d48d088dd16d6064462e8c4502a209fa027c0110092321c0728cad004a01ac65b83a700ea012401280e52d52326404f804a8093012c00880250ba2001c02780c90092322c665807f073e01c4484895d17c617cc1a9857103c9012602780110092016402ecc931136325202cc049009e032402580250ba2062c1cf80a300e60164042889b00f201744d34073ad52085c037c89b194901661cf80250ba25cdc8d0890912ba2f8ca92835318a1012602780c90096004401280070092323c64a96a90746321402c807104d23162024c04f00960a340128007009228ec3038ce280930e7c02780c9009600942e896a900b201bc0398049019e17ca037c025073e0324baf8007047a01bc0388909134e104c0744071814e502c1a580ba80df0f74a2c82630e4a03cc98a80a504125ad426a82e318c6248c0cf824902ce36149774059809e03240258025013e3a2c10b86cb0152488a027c02507a6012c00885d1000e013c6458ccb00fe0e7c0358ccf044a31841f98909121e244489a9131014e235449c80f30bf201642fb814d18920d4c0e5808c80d709e4025404f804a012c00885d1000e16d4107804f191e324cb549525190a257411280a700de3162027c5b5004a001c1cf804f04323382027c39f0b6a0094b54804f00ba0e7c2da80250ba224244ae8be32a4a17d41a98ca509ba31441408cc280bb5aa405380bb00de08c2027c025073e5aa42da83d30ba208940388ca48097004401280070212012c6698ce5190632e464b8cf117fe030c0188c6d19ba13740278cc68097042401280b70022174402e80fd020e03e400880c50096026c2e38c9319da030c66c405d8212032401280b70022017465680e5190e31cc65b80c3074e32bc035807598ba02b4030406b8b8e32b40038147009e101c655814109ba01ac03a84d880bb04240648011004a001c02e8c771916332c668839f0142030c37e8c61199215c40278cba80bb042401280b70022001c03b805d191e338c5ff95210062319497b84dd19aa013c65f405d804a02dc084807701920044050805d192a31641d188b12ebe1374646804f1911)))) (q (q (ReplayFast.packedGroup 6 0x8421088a1062e074c0698080804f47143104015805e04f40238014800b0ee44ba872504b60f744a89163041600140bf8282803300440858c86801b00340138029045200e45ca8029075e000c5d696a9173600645d182bb175616dc01a913b00c6223c5d44019803200e45ca80090052000c5d696a91736512c5c981cb06c60f4c1d780110b66030c2b68bab01561724433801d0412518c81a96cb0fe2005a01cc029045200a401c8ba305762eac2db800904b60f5c0018bad0b9e5aa40ae8b9b12ba262400f85f4807300a4004825b07ae000c5d681b312ba06940ae8b908053009c0148bab0b6e000c5d68b9d078e0064004807d173600e45ca863f175200ec5c880f517260d4c9ee86e5174100ee0148bab0b6e000c5d68039172a00d489d940f174100e65ce80391746000c5d6801900fa2e6c0148bab007603dc5c8403b80062eb400c807d173616dc1cf80092e6e2e4c1a980711212154a014c02700062eb45ce83c70b9e00a45ca803917462b8c5d496d9122224e4a928ba08073000c5d6801900fa2e6c1e3839f001216cc2b680bb15ce19b41a583530f421c0c3148b9280532e7400c8003175a00240d08ba1003e2c72013c0071749003e2c380408013003c0d18029004e00240018b97007231e40d2800718e603c457180f71902315caac8c768073003c0d2800f034600e40078009004e31cc1cf800319060f1c2d985cf15e900b62e783c714cd00a60148027001e31fc0d28027001e068c5cb84ef001231cc58d85b518ed00a60358027801e0694007803b020a009c1e885cf0012001c18a8043009216dc1d380c300a600b407b805703ee038c484899b09d6139489886cb197600a441e4057995a510462e402d820a001c18a83d10b9e00b403e80b501c500b60828007062a32b40168c9880a70414003831500b232ba024c00f0012009c01d80430b9e01940248ae30192014a024c105000e0c541e885cf01be016465b8cad0092015c62e405981be0e7c02c80e280cb00ec0078043004e00240328e79019101962e78e7900a732dc66884e501c5010e08280270b9e003c00480fd003e0e7c4a280e30b6a333a01dc03b001e068c5ce8039001e068c01380090086030c5d1807d173603dc5ca806d1741010e00781a5001e068c01c802707a2173c00780090346010c5d58b9d073e2b8c5d180df15e9010e01385cf001e00245ce80cd175100ee0d2800e804f000c0078009001a001c3c385cd19a62eb42da84e501c645ba007c00d001e009c612402d89ca016a013c00f004e00ec0218053005a30bca208c22805b009c007803b0086014c617802d1872308c310805784a203041d2808312bd014e1e8818500a616dc61784e50c4217b44b487ab112230a40c389891855015661880c3184d014e73c8c388087003c029403b801e2e4201ac5d10131003e02a8027001e2e5c01c873700d60f4c01a841518ee32043108013874e203c2e8817912ba257c89880a7002644ec41e883b0076207c3d387a3004b1ae43bc8712801f00e402a800f004e015c01289ab01ba44d44ae8a1500864ec43d089ab117644ec4ee800300fe32ec66885870c5608dc030402580ae004402a8b9900862eac5d080251729015e013800329c6262402b89dd00fd015e01394e31312010cb548b9a80ab003c57180268073001c3c3400f80aa003c00389a100ae00e401a4057800e01d44d0400f80aa001c4d0800f17462e640618baa80ab001c2e88179004e1e1c06f8043101e0f4c02b807518ee31e450484e50c4215b427a80af27ea13642f6844f1052257c98f865f0d961aec3d1806501b205444998941027a015203ac0df13ba02f4989405781be010c1e980070f0e203c00785d102f22e8c5d08b97173206cc2b684f51cf24fd454b895f29324c7c5ca86cb052223744a0813d00ad010e0018cd3190627745d64027804e010c61b4053800630ea021c003004e30ec612809b185d00e663c80c31901009e2e88179000e010c0298035004e01d440688190b6e0e9c4d085f512ba257c89d881f10421de43ba808b07a617b426c80a7123e19a435c8039135a25242be408b806a000c6ec89491bc901d60358c77000e1e1c310895d226a44fc01383d30b6a113c06c80db09b217b43348035101e17440bc87a3014e05442a0931f0942320463f8a0914ce0ef42e480fd10ce0aec4178c790ee200bc00a406b8006320a029c9dd00a65a9c667405393ba000c6694043972e000c5d68ba901362e82001c05300860024a8380028087003402140038022014c649800d00ea014c03b806b000617acae3407798b22e641be8c8a80eb000c0298c8680d7003402980090085014e00680432b42000c02980070629014e03a805300ee01ac2e6808b18d25564667408b80ea01dc035894915fe3182042c5cd0186318c57f8cd880e7001c18a85cd00e501de035807500a616dc5ca8ba902ae18fc1a683c3173655945cb406b80d601d4021840900a631ac676837d19a101d602195a1008610240298075030a16dc2e6839f003e17d44b48891150607dc0818077194a03ec2098c5080ef2a0c4a48c9d07ea03ec1a98c4880eb01ac0c285cd008610240298ced09de0e7c064893f092e17d408183c112d2329c44880fb07ea0d4c6294073818633244a48cd880d7010c2048baa80b3476427280bc80a7) (q (ReplayFast.packedGroup 5 0x304022811508aa3314043808918a5005e00a80210012096c0d2815d0022015461c4015802a0084008800d020a00240038787002e006c0d08ae301be007403e87ab19161394719401d993a014462d401b804200540068017002200240d080af15c61c7c34c87c30416037c00d8bc71636316200dc4e509d613f465d4017801a04140038787002a0084008801f002e006c2da8c8b00fa327200dc3c70b9e00442f687ab194a299c6424017801a041400f80070f0e008400a83c7077a17242e780110012006c00b801d00520e7c58d83f30b6a037c484890f1222333ca66878d2262223449c85a727f200ac50a87a10ad632eca8a8a61100a05941968c492d964f2a00bc017003500a603b8c92803700541f58028802b0054004802f01aa006a017c0150042173c0068105001206849fa80af15c631743658032804f069461340158042004400681050012001c00f8787004e321c6498c8b0b6a18844ae8963226222349d28c85034a309c683944b060250cc00e8c590f4e1c1415d886706c61b7cb828014804f003408280070f0e007c1de85c9004200240138ccf196a188415d88670a665b5c4ae895f19b2518c3658c51226223743b893a50236329409b836303562b0c05c845518d1009e0068105000e1e1c010802f0062069400180eb004e32b2018c00d020a001c3c3801f077a172440880210022002401883d70576219c29980df28c60ba443382bb00120ef42e480211586341c48d804d215500c661596a9193100be00683bd102200840178017034a00241ee8011195a317431080c1074a1b7c4af88dd08aa253c2f38101188a093cacc966c802f143400440158042173c06f85f512be2504499895d226a003408280070f0e0ef42e4880f001205e41e9896f089e0c04053913f0412036c06c87a302a21504b65931f002e312c4fe8015189100be6f08029aea20032011c1a5186d00860018021187645bc0018cd30b6a0034003803109ca17d44b48891004230ec0088c9700122a0c654802319de104c07a8c548047000c66985b5001a001c01884e50bea25a44488011192e2a0c6548021187600241be83f518da0d4c07d8c54804317440018011192e00340828009000e334c3c385b509ca17d44ae9135274232a40108cf1004625240028cee8043000c0068105000e1e1c66985b50ba213942fa895d226a4e8465489691122258c44688a712be2374008800910220ef40108c6d003a0b6c65c802919de21ac91940298006004464b83a50182139400486df129e044408a874708aa1d0c12780d7010e1a2c62a8703271a0932010c18b020a17ac0da83dd077a096c4a8805f1022) (ReplayFast.packedGroup 4 0x173c00681050046005c00e800d0042173c00a8023003633b46348305199d006e0108015001e0034277801a803f000c00f401b8b9e006c0514023801e00540108011001a04140c2802309de009c64a8c850b6e0f3402d4023801a04140c2800f004232d465296a90045009e0068105030a005401084ef0035007e10b823a8037173c06485f512ba44c49d28ca71292327200cc01100b9005e65b804f1969003e00a80210b9e004400681050192007c2fa895f2276003c58d801a801f005406480210b9e0034082801f0bea257c89d8027001e039c65b400f86c6009c00b8015019200842e7800d020a007c2fa895f2276006430a80c90b9e041400f85f512ba44c4003800907ba0f4c22794f3286625bc9ca80d70f421c0c104820b058234f4228819f001d009e0068105003e00540648021002200240148c871a0e009a014c00904b6005406480210b9e0034082801f0bea25741ee802902ba069461b803f187100a60258cb48033069401e4017802a032401085cf001a041400f85f512be44ec00387870022005c00c801b005a01cc676401b992a324c2368c8a802f005406480210b9e0034082801f0bea2574003878700120f7400b801b003b069401b401b86c60324082801f0bea258c453895f22762374004807b010a01e466d8c6b00ce))) (q (q (ReplayFast.packedGroup 3 0x140078737004200241468003274a03ac0d28c2907a6004a00cc005002a00340828cb70166005400f401780420f3400a800d020a06143d580c90bd90016010800d000a005c00c85b716361394076800d0042001400b80190b6e2c6c272800f0e6e16dc1e385cf00120a345168c612db25c644c885a312121de43ba86d30f4e44c44d6857d1079006601083c7002a003463596d9122224e43108cd0802f003c006801909ca005c6564019800a00642db80210b9e17d44af913b001e005c0304019801e005465b8017875e223a002c009000a003e00a80210b9e003c00b8019003601f4051401b80de329a00bc0150042) (ReplayFast.packedGroup 2 0x1a461340038042000c00985b7073e00140078737001a0414004828d000e1e1c03e8a17193a139431095771c66257c3d387a32276207c01288208027000c0028015004200340828ca700fa02ca001c00500260034272800300fe081c6564013803216dc00a80210b9e003408285f50166257489880190b6e)) (q (ReplayFast.packedGroup 1 0x3c39b800d020a001c64587872ab2002a002c0030022322c007800907ae00540088003192a00842e7800d09ca18844eb895d18b2096c00b815d190a) (ReplayFast.packedGroup 0 0x401080150022000c64a8005190e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok41329 : (runProg 6 (evenMask 217) (s41329,get4 s41329 0) p41329).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H1_R1_H1_R1_H4_R1.H1 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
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
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z535 := (m.lowC 10 0 [11, 8, 14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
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
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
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
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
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
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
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
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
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
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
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
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1367 := (m.upC 26 0 [27, 30, 58] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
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
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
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
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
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
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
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
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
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
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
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
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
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
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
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
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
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
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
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
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2747 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2753 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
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
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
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
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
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
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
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
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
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
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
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
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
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
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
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
  have Z3955 := (m.poolC true [47] [16, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4057 := (m.poolC true [11, 19] [16] 0 0 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4061 := (m.poolC true [11, 21] [16] 0 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4065 := (m.poolC true [11, 22] [16] 0 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4067 := (m.poolC true [11, 22] [32] 0 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4073 := (m.poolC true [11, 26] [16] 0 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4077 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4085 := (m.poolC true [11, 37] [16] 0 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4097 := (m.poolC true [11, 42] [16] 0 0 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4101 := (m.poolC true [11, 47] [16] 0 0 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4105 := (m.poolC true [11, 55] [16] 0 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4275 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4387 := (m.poolC true [22, 37] [32] 0 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4565 := (m.poolC true [35, 42] [16] 0 0 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4674 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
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
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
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
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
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
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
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
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5906 := (m.poolC false [23] [12, 60] 0 1 (by decide))
  have Z5938 := (m.poolC false [54] [12, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [57] [12, 60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [6, 9] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6291 := (m.poolC false [10, 63] [60] 0 0 (by decide))
  have Z6353 := (m.poolC false [17, 23] [12] 0 0 (by decide))
  have Z6355 := (m.poolC false [17, 23] [60] 0 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6401 := (m.poolC false [18, 23] [12] 0 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6473 := (m.poolC false [23, 53] [12] 0 0 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6537 := (m.poolC false [33, 39] [12] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6565 := (m.poolC false [33, 63] [12] 0 0 (by decide))
  have Z6567 := (m.poolC false [33, 63] [60] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6597 := (m.poolC false [34, 63] [12] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6649 := (m.poolC false [43, 63] [12] 0 0 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 39, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 58] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  intro h12 h24 h64 h76 h78 h80 h88 h102 h103 h104 h124
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u16 := (R u80 Z777 80)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u77 := (R u109 (R u93 (R u78 Z654 78) 93) 109)
  have good : Claims4 f s41329 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R u124 Z3100 124),(R Z7371 u104 104),(R u1 Z3 1)⟩,⟨Z969,(R (R Z4060 u12 12) u76 76),Z969,Z969⟩,⟨(R u80 Z1648 80),Z4855,(R u80 Z1648 80),(R u80 Z1648 80)⟩,⟨(R u80 Z2477 80),(R Z5620 u102 102),(R u80 Z2477 80),(R u80 Z2477 80)⟩⟩,⟨⟨(R u65 Z129 65),Z3325,(R (R (R Z7642 u24 24) u64 64) u88 88),(R u65 Z129 65)⟩,⟨(R Z1142 u88 88),Z4248,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z1846,(R (R Z4977 u12 12) u76 76),Z1846,Z1846⟩,⟨(R u113 Z2614 113),Z6036,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u103 Z346 103),Z3594,(R (R Z7775 u64 64) u104 104),(R u103 Z346 103)⟩,⟨Z1359,(R Z4519 u102 102),Z1359,Z1359⟩,⟨(R u109 Z2122 109),Z5204,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R Z2786 u102 102),(R (R Z6480 u24 24) u88 88),(R Z2786 u102 102),(R Z2786 u102 102)⟩⟩,⟨⟨(R u80 (R u78 Z710 78) 80),Z3821,(R u80 (R u78 Z710 78) 80),(R u80 (R u78 Z710 78) 80)⟩,⟨(R u29 Z1476 29),Z4708,(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u124 Z2276 124),Z5402,(R u124 Z2276 124),(R u124 Z2276 124)⟩,⟨(R u124 Z2975 124),(R (R Z6826 u24 24) u88 88),(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z3182 u64 64),(R (R Z7510 u24 24) u88 88),(R u65 Z27 65)⟩,⟨Z997,(R (R Z4078 u12 12) u76 76),Z997,Z997⟩,⟨Z1735,(R (R Z4921 u12 12) u76 76),Z1735,Z1735⟩,⟨(R u113 Z2513 113),Z5715,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R Z189 u76 76),Z3385,(R (R Z7667 u24 24) u88 88),(R Z189 u76 76)⟩,⟨Z1187,Z4308,Z1187,Z1187⟩,⟨(R u45 Z1879 45),(R (R Z4996 u12 12) u76 76),(R u45 Z1879 45),(R u45 Z1879 45)⟩,⟨Z2664,Z6172,Z2664,Z2664⟩⟩,⟨⟨Z406,Z3642,(R Z7826 u64 64),Z406⟩,⟨Z1384,Z4564,Z1384,Z1384⟩,⟨Z2176,(R Z5268 u102 102),Z2176,Z2176⟩,⟨(R u103 Z2821 103),(R Z6567 u64 64),(R u103 Z2821 103),(R u103 Z2821 103)⟩⟩,⟨⟨(R Z776 u77 77),Z3861,(R Z776 u77 77),(R Z776 u77 77)⟩,⟨(R u29 Z1502 29),(R (R (R Z4742 u12 12) u76 76) u102 102),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 Z2316 109),Z5468,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z2999,(R Z6855 u64 64),Z2999,Z2999⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3242,(R (R Z7569 u24 24) u88 88),(R u1 Z44 1)⟩,⟨Z1031,(R (R Z4100 u12 12) u76 76),Z1031,Z1031⟩,⟨(R u103 Z1796 103),(R (R Z4939 u12 12) u76 76),(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R u49 Z2529 49),Z5770,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z263,Z3465,(R Z7696 u64 64),Z263⟩,⟨(R u93 Z1293 93),Z4355,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z1950,(R (R Z5016 u12 12) u76 76),Z1950,Z1950⟩,⟨(R u113 Z2713 113),(R Z6264 u104 104),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u78 Z492 78),Z3708,(R u78 Z492 78),(R u78 Z492 78)⟩,⟨Z1408,(R Z4604 u102 102),Z1408,Z1408⟩,⟨Z2205,(R Z5318 u102 102),Z2205,Z2205⟩,⟨(R (R Z2862 u24 24) u64 64),Z6640,(R (R Z2862 u24 24) u64 64),(R (R Z2862 u24 24) u64 64)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z3886,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u29 Z1554 29),Z4788,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u109 Z2358 109),Z5535,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨(R u124 Z3033 124),(R (R Z6979 u24 24) u88 88),(R u124 Z3033 124),(R u124 Z3033 124)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3299,(R Z7597 u104 104),(R u1 Z91 1)⟩,⟨(R u93 Z1082 93),Z4196,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1825,(R (R (R Z4957 u12 12) u76 76) u102 102),Z1825,Z1825⟩,⟨(R u49 Z2576 49),Z5859,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z317,Z3531,(R Z7741 u104 104),Z317⟩,⟨Z1341,Z4420,Z1341,Z1341⟩,⟨Z2043,(R (R Z5043 u12 12) u76 76),Z2043,Z2043⟩,⟨Z2751,Z6408,Z2751,Z2751⟩⟩,⟨⟨Z551,Z3760,Z551,Z551⟩,⟨Z1444,Z4668,Z1444,Z1444⟩,⟨Z2237,(R Z5364 u102 102),Z2237,Z2237⟩,⟨(R u49 Z2907 49),Z6795,(R u49 Z2907 49),(R u49 Z2907 49)⟩⟩,⟨⟨Z927,Z4023,Z927,Z927⟩,⟨(R u93 Z1592 93),(R Z4817 u102 102),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u109 Z2420 109),Z5579,(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨(R u124 Z3084 124),(R (R (R Z7230 u24 24) u88 88) u104 104),(R u124 Z3084 124),(R u124 Z3084 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R u124 Z3104 124),Z7490,(R u1 Z11 1)⟩,⟨Z979,(R (R Z4065 u12 12) u76 76),Z979,Z979⟩,⟨(R u49 (R u1 Z1675 1) 49),Z4864,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2494 49),Z5642,(R u49 Z2494 49),(R u49 Z2494 49)⟩⟩,⟨⟨Z147,Z3331,(R (R Z7650 u24 24) u88 88),Z147⟩,⟨Z1146,Z4262,Z1146,Z1146⟩,⟨Z1853,(R (R Z4981 u12 12) u76 76),Z1853,Z1853⟩,⟨Z2626,Z6060,Z2626,Z2626⟩⟩,⟨⟨Z357,Z3614,(R Z7797 u104 104),Z357⟩,⟨Z1367,Z4534,Z1367,Z1367⟩,⟨Z2139,Z5217,Z2139,Z2139⟩,⟨Z2792,Z6500,Z2792,Z2792⟩⟩,⟨⟨(R u78 (R Z722 u77 77) 78),Z3829,(R u78 (R Z722 u77 77) 78),(R u78 (R Z722 u77 77) 78)⟩,⟨(R u93 Z1485 93),Z4719,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u124 Z2285 124),Z5411,(R u124 Z2285 124),(R u124 Z2285 124)⟩,⟨Z2982,(R Z6831 u104 104),Z2982,Z2982⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3200,(R Z7521 u64 64),(R u65 Z31 65)⟩,⟨Z1004,(R (R Z4083 u12 12) u76 76),Z1004,Z1004⟩,⟨Z1754,(R (R Z4925 u12 12) u76 76),Z1754,Z1754⟩,⟨(R u113 Z2517 113),(R Z5723 u102 102),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R u1 Z195 1),Z3397,(R (R Z7671 u24 24) u88 88),(R u1 Z195 1)⟩,⟨(R Z1195 u88 88),Z4322,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R u109 (R u103 Z1912 103) 109),(R (R Z5001 u12 12) u76 76),(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨(R u124 Z2669 124),Z6192,(R u124 Z2669 124),(R u124 Z2669 124)⟩⟩,⟨⟨(R u65 Z434 65),Z3651,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1391,Z4575,Z1391,Z1391⟩,⟨Z2182,Z5296,Z2182,Z2182⟩,⟨Z2828,Z6580,Z2828,Z2828⟩⟩,⟨⟨(R u80 Z811 80),Z3874,(R u80 Z811 80),(R u80 Z811 80)⟩,⟨(R u29 Z1509 29),(R (R Z4747 u12 12) u76 76),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u109 Z2322 109),Z5489,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3017,Z6863,Z3017,Z3017⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3259,(R (R Z7573 u24 24) u88 88),(R u65 Z64 65)⟩,⟨Z1039,(R (R Z4104 u12 12) u76 76),Z1039,Z1039⟩,⟨Z1800,(R (R (R Z4943 u12 12) u76 76) u102 102),Z1800,Z1800⟩,⟨(R u113 Z2549 113),Z5788,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z276,Z3495,(R (R Z7711 u64 64) u104 104),Z276⟩,⟨Z1309,Z4366,Z1309,Z1309⟩,⟨(R u103 Z2020 103),(R (R (R Z5022 u12 12) u76 76) u102 102),(R u103 Z2020 103),(R u103 Z2020 103)⟩,⟨Z2731,(R Z6291 u64 64),Z2731,Z2731⟩⟩,⟨⟨(R u78 Z504 78),Z3718,(R u78 Z504 78),(R u78 Z504 78)⟩,⟨Z1412,(R Z4616 u102 102),Z1412,Z1412⟩,⟨Z2212,Z5329,Z2212,Z2212⟩,⟨Z2867,(R Z6672 u64 64),Z2867,Z2867⟩⟩,⟨⟨Z883,(R (R Z3976 u12 12) u76 76),Z883,Z883⟩,⟨(R u29 Z1564 29),Z4795,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u109 (R u78 Z2365 78) 109),(R Z5542 u102 102),(R u109 (R u78 Z2365 78) 109),(R u109 (R u78 Z2365 78) 109)⟩,⟨Z3038,(R (R Z7015 u64 64) u104 104),Z3038,Z3038⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3304,(R (R Z7611 u64 64) u104 104),(R u1 Z101 1)⟩,⟨Z1105,Z4208,Z1105,Z1105⟩,⟨Z1829,(R (R Z4962 u12 12) u76 76),Z1829,Z1829⟩,⟨(R u49 Z2586 49),(R (R Z5906 u24 24) u88 88),(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨(R u103 Z330 103),Z3540,(R Z7746 u104 104),(R u103 Z330 103)⟩,⟨Z1345,Z4446,Z1345,Z1345⟩,⟨Z2047,(R (R Z5049 u12 12) u76 76),Z2047,Z2047⟩,⟨Z2762,Z6432,Z2762,Z2762⟩⟩,⟨⟨Z557,Z3764,Z557,Z557⟩,⟨(R u124 Z1452 124),Z4679,(R u124 Z1452 124),(R u124 Z1452 124)⟩,⟨Z2241,(R Z5373 u102 102),Z2241,Z2241⟩,⟨(R u113 Z2933 113),(R (R Z6806 u24 24) u88 88),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z931,Z4030,Z931,Z931⟩,⟨Z1604,Z4825,Z1604,Z1604⟩,⟨(R u109 Z2424 109),Z5591,(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨(R u124 Z3088 124),(R Z7265 u104 104),(R u124 Z3088 124),(R u124 Z3088 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u109 (R u93 Z3141 93) 109),(R (R Z7501 u24 24) u88 88),(R u65 Z19 65)⟩,⟨Z984,(R (R Z4070 u12 12) u76 76),Z984,Z984⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z4874 u102 102),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2505 49),Z5658,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨(R Z165 u12 12),Z3339,(R (R (R Z7659 u24 24) u64 64) u88 88),(R Z165 u12 12)⟩,⟨Z1164,Z4275,Z1164,Z1164⟩,⟨Z1860,(R (R Z4986 u12 12) u76 76),Z1860,Z1860⟩,⟨Z2651,Z6092,Z2651,Z2651⟩⟩,⟨⟨(R (R Z377 u16 16) u24 24),Z3618,(R Z7803 u104 104),(R (R Z377 u16 16) u24 24)⟩,⟨Z1374,Z4539,Z1374,Z1374⟩,⟨Z2152,Z5237,Z2152,Z2152⟩,⟨Z2805,Z6528,Z2805,Z2805⟩⟩,⟨⟨(R Z747 u16 16),Z3847,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u93 Z1490 93),(R (R Z4734 u12 12) u76 76),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u45 Z2303 45),Z5433,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨(R u124 Z2986 124),Z6839,(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3208,Z7532,(R u1 Z36 1)⟩,⟨(R Z1014 u24 24),(R (R (R Z4087 u12 12) u76 76) u102 102),(R Z1014 u24 24),(R Z1014 u24 24)⟩,⟨(R Z1761 u102 102),(R (R Z4930 u12 12) u76 76),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R u113 Z2521 113),Z5738,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3422,(R (R Z7679 u24 24) u88 88),(R u65 Z226 65)⟩,⟨(R Z1199 u88 88),Z4332,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z1936,(R (R Z5006 u12 12) u76 76),Z1936,Z1936⟩,⟨Z2673,Z6224,Z2673,Z2673⟩⟩,⟨⟨(R u65 Z447 65),Z3671,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1396,Z4588,Z1396,Z1396⟩,⟨Z2186,Z5303,Z2186,Z2186⟩,⟨(R u103 Z2832 103),(R Z6597 u64 64),(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨(R u80 (R u78 Z819 78) 80),Z3878,(R u80 (R u78 Z819 78) 80),(R u80 (R u78 Z819 78) 80)⟩,⟨(R u93 Z1530 93),Z4771,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨Z2329,Z5510,Z2329,Z2329⟩,⟨(R Z3023 u60 60),(R (R Z6889 u24 24) u88 88),(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R u124 Z3291 124),(R (R (R Z7577 u24 24) u64 64) u88 88),(R u65 Z68 65)⟩,⟨(R u29 Z1044 29),(R (R Z4108 u12 12) u76 76),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1815,(R (R Z4948 u12 12) u76 76),Z1815,Z1815⟩,⟨(R u113 Z2553 113),(R Z5803 u102 102),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R u78 Z287 78),Z3505,(R Z7726 u64 64),(R u78 Z287 78)⟩,⟨Z1327,Z4380,Z1327,Z1327⟩,⟨(R (R u103 Z2024 103) u104 104),(R (R (R Z5027 u12 12) u76 76) u102 102),(R (R u103 Z2024 103) u104 104),(R (R u103 Z2024 103) u104 104)⟩,⟨Z2742,Z6360,Z2742,Z2742⟩⟩,⟨⟨Z525,Z3729,Z525,Z525⟩,⟨Z1418,Z4651,Z1418,Z1418⟩,⟨Z2224,Z5339,Z2224,Z2224⟩,⟨(R Z2887 u104 104),Z6704,(R Z2887 u104 104),(R Z2887 u104 104)⟩⟩,⟨⟨Z907,Z4004,Z907,Z907⟩,⟨(R u29 Z1568 29),Z4801,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u45 Z2386 45),(R Z5552 u102 102),(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3044,(R (R Z7111 u24 24) u88 88),Z3044,Z3044⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R u124 Z3309 124),(R (R Z7633 u24 24) u88 88),(R u65 Z115 65)⟩,⟨(R Z1119 u24 24),(R Z4219 u102 102),(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨Z1833,(R (R Z4967 u12 12) u76 76),Z1833,Z1833⟩,⟨(R u49 Z2590 49),Z5992,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R u103 Z335 103),Z3566,(R Z7753 u64 64),(R u103 Z335 103)⟩,⟨Z1350,Z4462,Z1350,Z1350⟩,⟨(R Z2053 u39 39),(R (R Z5056 u12 12) u76 76),(R Z2053 u39 39),(R Z2053 u39 39)⟩,⟨Z2773,(R (R Z6452 u24 24) u88 88),Z2773,Z2773⟩⟩,⟨⟨(R Z561 u76 76),Z3773,(R Z561 u76 76),(R Z561 u76 76)⟩,⟨(R u29 Z1468 29),Z4688,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨Z2247,Z5380,Z2247,Z2247⟩,⟨Z2946,(R Z6817 u64 64),Z2946,Z2946⟩⟩,⟨⟨Z936,Z4042,Z936,Z936⟩,⟨(R (R Z1629 u16 16) u64 64),Z4839,(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R Z2457 u16 16),(R Z5608 u102 102),(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨(R u124 Z3092 124),(R (R Z7320 u24 24) u88 88),(R u124 Z3092 124),(R u124 Z3092 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3158,(R (R Z7505 u24 24) u88 88),(R u65 Z23 65)⟩,⟨Z989,(R (R Z4074 u12 12) u76 76),Z989,Z989⟩,⟨Z1723,Z4894,Z1723,Z1723⟩,⟨(R u113 Z2509 113),Z5698,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z179,Z3357,(R (R (R Z7663 u24 24) u88 88) u104 104),Z179⟩,⟨(R Z1171 u24 24),Z4290,(R Z1171 u24 24),(R Z1171 u24 24)⟩,⟨Z1868,(R (R Z4991 u12 12) u76 76),Z1868,Z1868⟩,⟨(R u124 Z2659 124),Z6116,(R u124 Z2659 124),(R u124 Z2659 124)⟩⟩,⟨⟨(R u80 Z381 80),Z3633,(R Z7809 u104 104),(R u80 Z381 80)⟩,⟨Z1380,Z4550,Z1380,Z1380⟩,⟨Z2159,(R Z5259 u102 102),Z2159,Z2159⟩,⟨Z2817,Z6544,Z2817,Z2817⟩⟩,⟨⟨(R u80 Z756 80),Z3854,(R u80 Z756 80),(R u80 Z756 80)⟩,⟨(R u93 Z1497 93),(R (R Z4738 u12 12) u76 76),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u45 Z2312 45),Z5441,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z2990,Z6845,Z2990,Z2990⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z3233 u64 64),(R Z7560 u64 64),(R u1 Z40 1)⟩,⟨Z1023,(R (R Z4096 u12 12) u76 76),Z1023,Z1023⟩,⟨(R Z1786 u39 39),(R (R Z4935 u12 12) u76 76),(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨(R u49 Z2525 49),(R Z5754 u102 102),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z247,Z3460,(R (R (R Z7686 u24 24) u64 64) u88 88),Z247⟩,⟨(R u93 Z1281 93),Z4347,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z1945,(R (R Z5011 u12 12) u76 76),Z1945,Z1945⟩,⟨(R u49 Z2682 49),Z6244,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z469,Z3677,Z469,Z469⟩,⟨Z1403,(R Z4599 u102 102),Z1403,Z1403⟩,⟨Z2193,Z5312,Z2193,Z2193⟩,⟨Z2841,(R Z6616 u104 104),Z2841,Z2841⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z3882,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u93 (R u78 Z1534 78) 93),Z4782,(R u93 (R u78 Z1534 78) 93),(R u93 (R u78 Z1534 78) 93)⟩,⟨(R u45 Z2334 45),Z5527,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨(R u124 Z3029 124),(R (R Z6971 u24 24) u88 88),(R u124 Z3029 124),(R u124 Z3029 124)⟩⟩⟩,⟨⟨⟨Z87,(R u124 Z3295 124),(R Z7587 u64 64),Z87⟩,⟨Z1065,(R (R Z4118 u12 12) u76 76),Z1065,Z1065⟩,⟨Z1821,(R (R Z4953 u12 12) u76 76),Z1821,Z1821⟩,⟨(R u113 Z2557 113),(R Z5812 u102 102),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z302,Z3525,Z7735,Z302⟩,⟨Z1332,Z4399,Z1332,Z1332⟩,⟨(R (R u103 Z2028 103) u104 104),(R (R Z5038 u12 12) u76 76),(R (R u103 Z2028 103) u104 104),(R (R u103 Z2028 103) u104 104)⟩,⟨Z2747,Z6396,Z2747,Z2747⟩⟩,⟨⟨(R Z535 u12 12),Z3741,(R Z535 u12 12),(R Z535 u12 12)⟩,⟨(R (R Z1439 u12 12) u60 60),Z4658,(R (R Z1439 u12 12) u60 60),(R (R Z1439 u12 12) u60 60)⟩,⟨Z2231,Z5358,Z2231,Z2231⟩,⟨(R (R Z2891 u88 88) u104 104),(R (R Z6736 u24 24) u88 88),(R (R Z2891 u88 88) u104 104),(R (R Z2891 u88 88) u104 104)⟩⟩,⟨⟨Z922,Z4012,Z922,Z922⟩,⟨(R u93 Z1582 93),Z4811,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u109 Z2409 109),(R Z5558 u102 102),(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨(R u124 Z3080 124),(R Z7127 u64 64),(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3320,(R (R Z7637 u24 24) u88 88),(R u65 Z125 65)⟩,⟨Z1128,Z4234,Z1128,Z1128⟩,⟨Z1837,(R (R Z4972 u12 12) u76 76),Z1837,Z1837⟩,⟨(R u113 Z2604 113),Z6008,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R u103 Z342 103),Z3582,(R Z7769 u104 104),(R u103 Z342 103)⟩,⟨Z1355,Z4494,Z1355,Z1355⟩,⟨(R u109 Z2110 109),Z5197,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2782,(R (R Z6468 u24 24) u88 88),Z2782,Z2782⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z3799,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u29 Z1472 29),Z4695,(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨Z2270,(R Z5386 u102 102),Z2270,Z2270⟩,⟨Z2964,(R (R (R Z6821 u24 24) u88 88) u104 104),Z2964,Z2964⟩⟩,⟨⟨Z960,(R (R Z4055 u12 12) u76 76),Z960,Z960⟩,⟨(R u80 Z1638 80),Z4849,(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨(R (R Z2461 u16 16) u64 64),Z5613,(R (R Z2461 u16 16) u64 64),(R (R Z2461 u16 16) u64 64)⟩,⟨(R u124 Z3096 124),(R (R Z7338 u24 24) u88 88),(R u124 Z3096 124),(R u124 Z3096 124)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R u124 Z3101 124),(R (R Z7376 u64 64) u104 104),(R u1 Z5 1)⟩,⟨Z970,(R (R Z4061 u12 12) u76 76),Z970,Z970⟩,⟨(R u80 Z1651 80),Z4857,(R u80 Z1651 80),(R u80 Z1651 80)⟩,⟨(R u80 Z2480 80),(R Z5621 u102 102),(R u80 Z2480 80),(R u80 Z2480 80)⟩⟩,⟨⟨(R u65 Z130 65),Z3326,(R (R (R Z7644 u24 24) u88 88) u104 104),(R u65 Z130 65)⟩,⟨(R Z1143 u88 88),Z4252,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z1847,(R (R Z4978 u12 12) u76 76),Z1847,Z1847⟩,⟨(R u113 Z2615 113),Z6040,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z347,Z3595,Z7776,Z347⟩,⟨Z1360,(R Z4520 u102 102),Z1360,Z1360⟩,⟨(R u109 Z2128 109),Z5206,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z2787,(R (R Z6484 u24 24) u88 88),Z2787,Z2787⟩⟩,⟨⟨(R u80 (R u78 Z711 78) 80),Z3823,(R u80 (R u78 Z711 78) 80),(R u80 (R u78 Z711 78) 80)⟩,⟨(R u29 Z1477 29),Z4714,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨Z2279,Z5403,Z2279,Z2279⟩,⟨(R u124 Z2976 124),(R (R Z6827 u24 24) u88 88),(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3183,(R (R (R Z7511 u24 24) u64 64) u88 88),(R u65 Z28 65)⟩,⟨Z998,(R (R Z4079 u12 12) u76 76),Z998,Z998⟩,⟨Z1736,(R (R Z4922 u12 12) u76 76),Z1736,Z1736⟩,⟨(R u113 Z2514 113),Z5716,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨(R Z191 u76 76),Z3392,(R (R Z7668 u24 24) u88 88),(R Z191 u76 76)⟩,⟨Z1190,Z4312,Z1190,Z1190⟩,⟨(R u45 Z1880 45),(R (R Z4997 u12 12) u76 76),(R u45 Z1880 45),(R u45 Z1880 45)⟩,⟨(R u124 Z2665 124),Z6180,(R u124 Z2665 124),(R u124 Z2665 124)⟩⟩,⟨⟨(R u1 Z408 1),Z3644,(R Z7831 u64 64),(R u1 Z408 1)⟩,⟨Z1385,Z4565,Z1385,Z1385⟩,⟨Z2177,(R Z5281 u102 102),Z2177,Z2177⟩,⟨Z2822,(R Z6568 u64 64),Z2822,Z2822⟩⟩,⟨⟨(R u80 (R u78 Z805 78) 80),Z3866,(R u80 (R u78 Z805 78) 80),(R u80 (R u78 Z805 78) 80)⟩,⟨(R u29 Z1504 29),(R (R Z4744 u12 12) u76 76),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u109 Z2318 109),Z5471,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3011,(R Z6856 u104 104),Z3011,Z3011⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3245,(R (R (R Z7570 u24 24) u88 88) u104 104),(R u1 Z45 1)⟩,⟨(R Z1036 u88 88),(R (R Z4101 u12 12) u76 76),(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨(R u103 Z1797 103),(R (R Z4940 u12 12) u76 76),(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨(R u49 Z2530 49),Z5777,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z266,Z3467,(R Z7697 u104 104),Z266⟩,⟨(R u93 Z1299 93),Z4356,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u103 Z2015 103),(R (R Z5017 u12 12) u76 76),(R u103 Z2015 103),(R u103 Z2015 103)⟩,⟨(R u113 Z2714 113),Z6276,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z495,Z3710,Z495,Z495⟩,⟨Z1409,(R Z4606 u102 102),Z1409,Z1409⟩,⟨Z2209,Z5321,Z2209,Z2209⟩,⟨(R (R Z2864 u24 24) u64 64),(R Z6649 u64 64),(R (R Z2864 u24 24) u64 64),(R (R Z2864 u24 24) u64 64)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z3955,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u29 Z1555 29),Z4789,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u109 (R u78 Z2359 78) 109),Z5537,(R u109 (R u78 Z2359 78) 109),(R u109 (R u78 Z2359 78) 109)⟩,⟨(R u124 Z3034 124),(R (R (R Z6981 u24 24) u64 64) u88 88),(R u124 Z3034 124),(R u124 Z3034 124)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R u124 Z3301 124),(R Z7605 u104 104),(R u1 Z92 1)⟩,⟨(R u93 Z1083 93),Z4199,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1826,(R (R Z4959 u12 12) u76 76),Z1826,Z1826⟩,⟨(R u49 Z2577 49),Z5864,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨(R Z322 u39 39),Z3533,(R Z7742 u104 104),(R Z322 u39 39)⟩,⟨Z1342,(R Z4434 u102 102),Z1342,Z1342⟩,⟨Z2044,(R (R Z5045 u12 12) u76 76),Z2044,Z2044⟩,⟨Z2753,Z6412,Z2753,Z2753⟩⟩,⟨⟨Z554,Z3761,Z554,Z554⟩,⟨(R u124 Z1446 124),Z4671,(R u124 Z1446 124),(R u124 Z1446 124)⟩,⟨Z2238,Z5367,Z2238,Z2238⟩,⟨(R u113 Z2921 113),Z6799,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z928,Z4024,Z928,Z928⟩,⟨(R u93 Z1593 93),Z4819,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u109 Z2421 109),Z5580,(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨(R u124 Z3085 124),(R (R Z7231 u24 24) u88 88),(R u124 Z3085 124),(R u124 Z3085 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3105,Z7494,(R u1 Z15 1)⟩,⟨Z980,(R (R Z4066 u12 12) u76 76),Z980,Z980⟩,⟨(R u49 (R u1 Z1678 1) 49),Z4867,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2496 49),Z5645,(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨Z148,Z3333,(R (R (R Z7651 u24 24) u64 64) u88 88),Z148⟩,⟨(R Z1147 u88 88),Z4266,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z1854,(R (R (R Z4982 u12 12) u76 76) u102 102),Z1854,Z1854⟩,⟨Z2628,(R Z6072 u104 104),Z2628,Z2628⟩⟩,⟨⟨Z360,Z3615,(R Z7798 u104 104),Z360⟩,⟨Z1368,Z4535,Z1368,Z1368⟩,⟨Z2144,(R Z5226 u102 102),Z2144,Z2144⟩,⟨Z2794,(R Z6504 u104 104),Z2794,Z2794⟩⟩,⟨⟨Z724,Z3830,Z724,Z724⟩,⟨(R u93 Z1486 93),Z4720,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R Z2290 u76 76),Z5421,(R Z2290 u76 76),(R Z2290 u76 76)⟩,⟨(R u124 Z2983 124),Z6833,(R u124 Z2983 124),(R u124 Z2983 124)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3205,Z7522,(R u65 Z32 65)⟩,⟨Z1005,(R (R Z4084 u12 12) u76 76),Z1005,Z1005⟩,⟨Z1758,(R (R Z4926 u12 12) u76 76),Z1758,Z1758⟩,⟨(R u113 Z2518 113),(R Z5724 u102 102),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R u1 Z206 1),Z3399,(R (R (R Z7672 u24 24) u64 64) u88 88),(R u1 Z206 1)⟩,⟨(R Z1196 u88 88),Z4326,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨(R u109 Z1917 109),(R (R Z5002 u12 12) u76 76),(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨Z2670,Z6200,Z2670,Z2670⟩⟩,⟨⟨(R u65 Z440 65),Z3656,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1392,Z4576,Z1392,Z1392⟩,⟨Z2183,Z5297,Z2183,Z2183⟩,⟨(R u103 Z2829 103),Z6584,(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨(R u80 Z812 80),Z3875,(R u80 Z812 80),(R u80 Z812 80)⟩,⟨(R u93 Z1527 93),(R (R Z4749 u12 12) u76 76),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u109 Z2323 109),Z5495,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3018,(R Z6868 u64 64),Z3018,Z3018⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3260,(R (R Z7574 u24 24) u88 88),(R u65 Z65 65)⟩,⟨(R Z1040 u88 88),(R (R Z4105 u12 12) u76 76),(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨(R u103 Z1808 103),(R (R Z4945 u12 12) u76 76),(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u113 Z2550 113),(R Z5797 u102 102),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R u78 Z281 78),Z3496,Z7714,(R u78 Z281 78)⟩,⟨Z1321,Z4368,Z1321,Z1321⟩,⟨(R u103 Z2021 103),(R (R (R Z5023 u12 12) u76 76) u102 102),(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨Z2734,(R (R Z6353 u24 24) u88 88),Z2734,Z2734⟩⟩,⟨⟨(R Z509 u76 76),Z3719,(R Z509 u76 76),(R Z509 u76 76)⟩,⟨Z1413,(R Z4618 u102 102),Z1413,Z1413⟩,⟨Z2217,Z5330,Z2217,Z2217⟩,⟨Z2868,Z6680,Z2868,Z2868⟩⟩,⟨⟨Z894,Z3984,Z894,Z894⟩,⟨(R u29 Z1565 29),Z4797,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨Z2382,Z5544,Z2382,Z2382⟩,⟨Z3041,(R (R Z7095 u24 24) u88 88),Z3041,Z3041⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3305,Z7612,(R u1 Z102 1)⟩,⟨Z1114,Z4211,Z1114,Z1114⟩,⟨Z1830,(R (R Z4964 u12 12) u76 76),Z1830,Z1830⟩,⟨(R u49 Z2587 49),Z5938,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z332,Z3542,(R (R Z7747 u64 64) u104 104),Z332⟩,⟨Z1347,Z4450,Z1347,Z1347⟩,⟨Z2048,(R (R Z5050 u12 12) u76 76),Z2048,Z2048⟩,⟨Z2764,Z6440,Z2764,Z2764⟩⟩,⟨⟨Z558,Z3765,Z558,Z558⟩,⟨(R u124 Z1454 124),Z4680,(R u124 Z1454 124),(R u124 Z1454 124)⟩,⟨Z2242,Z5375,Z2242,Z2242⟩,⟨(R u113 Z2934 113),Z6807,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z932,Z4034,Z932,Z932⟩,⟨Z1606,Z4826,Z1606,Z1606⟩,⟨Z2435,Z5592,Z2435,Z2435⟩,⟨(R u124 Z3089 124),(R Z7266 u104 104),(R u124 Z3089 124),(R u124 Z3089 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R u109 (R u93 Z3147 93) 109),(R (R Z7502 u24 24) u88 88),(R u65 Z20 65)⟩,⟨Z985,(R (R Z4071 u12 12) u76 76),Z985,Z985⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z4875 u102 102),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2506 113),(R Z5663 u102 102),(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z173,Z3341,(R (R (R Z7660 u24 24) u88 88) u104 104),Z173⟩,⟨Z1167,Z4276,Z1167,Z1167⟩,⟨(R Z1865 u104 104),(R (R Z4987 u12 12) u76 76),(R Z1865 u104 104),(R Z1865 u104 104)⟩,⟨(R Z2652 u60 60),Z6096,(R Z2652 u60 60),(R Z2652 u60 60)⟩⟩,⟨⟨(R (R Z378 u16 16) u24 24),Z3619,(R Z7805 u104 104),(R (R Z378 u16 16) u24 24)⟩,⟨Z1375,Z4540,Z1375,Z1375⟩,⟨Z2156,Z5242,Z2156,Z2156⟩,⟨(R Z2810 u39 39),Z6536,(R Z2810 u39 39),(R Z2810 u39 39)⟩⟩,⟨⟨(R Z748 u16 16),Z3848,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u93 Z1492 93),(R (R Z4735 u12 12) u76 76),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u45 Z2304 45),(R Z5434 u102 102),(R u45 Z2304 45),(R u45 Z2304 45)⟩,⟨(R u124 Z2987 124),(R Z6840 u104 104),(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3209,Z7546,(R u1 Z37 1)⟩,⟨Z1017,(R (R (R Z4088 u12 12) u76 76) u102 102),Z1017,Z1017⟩,⟨Z1762,(R (R Z4931 u12 12) u76 76),Z1762,Z1762⟩,⟨Z2522,Z5742,Z2522,Z2522⟩⟩,⟨⟨(R u65 Z232 65),Z3427,(R (R Z7680 u24 24) u88 88),(R u65 Z232 65)⟩,⟨Z1200,(R Z4334 u102 102),Z1200,Z1200⟩,⟨Z1937,(R (R Z5007 u12 12) u76 76),Z1937,Z1937⟩,⟨(R u124 Z2674 124),Z6228,(R u124 Z2674 124),(R u124 Z2674 124)⟩⟩,⟨⟨(R u65 Z452 65),Z3672,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1400,(R Z4595 u102 102),Z1400,Z1400⟩,⟨Z2187,Z5305,Z2187,Z2187⟩,⟨(R u103 Z2833 103),(R Z6600 u64 64),(R u103 Z2833 103),(R u103 Z2833 103)⟩⟩,⟨⟨(R u80 Z823 80),Z3879,(R u80 Z823 80),(R u80 Z823 80)⟩,⟨(R u93 Z1531 93),Z4773,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u45 Z2330 45),Z5511,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R Z3024 u60 60),(R (R Z6905 u24 24) u88 88),(R Z3024 u60 60),(R Z3024 u60 60)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3292,Z7578,(R u65 Z69 65)⟩,⟨(R u29 Z1050 29),(R (R Z4114 u12 12) u76 76),(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨Z1818,(R (R Z4950 u12 12) u76 76),Z1818,Z1818⟩,⟨(R u113 Z2554 113),(R Z5805 u102 102),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R u78 Z290 78),Z3506,(R Z7731 u64 64),(R u78 Z290 78)⟩,⟨Z1328,Z4384,Z1328,Z1328⟩,⟨(R (R u103 Z2025 103) u104 104),(R (R (R Z5028 u12 12) u76 76) u102 102),(R (R u103 Z2025 103) u104 104),(R (R u103 Z2025 103) u104 104)⟩,⟨Z2743,Z6368,Z2743,Z2743⟩⟩,⟨⟨Z529,Z3733,Z529,Z529⟩,⟨Z1424,Z4652,Z1424,Z1424⟩,⟨Z2225,Z5342,Z2225,Z2225⟩,⟨(R Z2888 u88 88),(R Z6708 u64 64),(R Z2888 u88 88),(R Z2888 u88 88)⟩⟩,⟨⟨Z908,Z4006,Z908,Z908⟩,⟨(R u29 Z1569 29),Z4802,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u45 Z2394 45),(R Z5554 u102 102),(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3045,(R (R Z7112 u24 24) u88 88),Z3045,Z3045⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3314,(R (R Z7634 u24 24) u88 88),(R u65 Z116 65)⟩,⟨Z1120,(R Z4220 u102 102),Z1120,Z1120⟩,⟨Z1834,(R (R Z4968 u12 12) u76 76),Z1834,Z1834⟩,⟨(R u49 Z2591 49),Z5996,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R u103 Z336 103),Z3572,(R Z7758 u64 64),(R u103 Z336 103)⟩,⟨Z1351,Z4470,Z1351,Z1351⟩,⟨Z2083,Z5193,Z2083,Z2083⟩,⟨Z2775,(R (R Z6456 u24 24) u88 88),Z2775,Z2775⟩⟩,⟨⟨(R Z562 u76 76),Z3774,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u29 Z1469 29),Z4691,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨Z2253,Z5381,Z2253,Z2253⟩,⟨Z2952,(R (R Z6818 u24 24) u88 88),Z2952,Z2952⟩⟩,⟨⟨Z941,Z4046,Z941,Z941⟩,⟨(R (R (R Z1630 u16 16) u24 24) u64 64),(R Z4840 u102 102),(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R (R Z1630 u16 16) u24 24) u64 64)⟩,⟨(R (R Z2458 u16 16) u64 64),Z5610,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨(R u124 Z3093 124),(R (R Z7332 u24 24) u88 88),(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z3179 u64 64),(R (R Z7506 u24 24) u88 88),(R u65 Z24 65)⟩,⟨Z991,(R (R Z4075 u12 12) u76 76),Z991,Z991⟩,⟨Z1729,Z4899,Z1729,Z1729⟩,⟨(R u113 Z2510 113),Z5700,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z183,Z3359,(R (R (R Z7664 u24 24) u88 88) u104 104),Z183⟩,⟨(R Z1172 u24 24),Z4296,(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨(R Z1869 u104 104),(R (R Z4992 u12 12) u76 76),(R Z1869 u104 104),(R Z1869 u104 104)⟩,⟨Z2660,(R (R Z6124 u24 24) u88 88),Z2660,Z2660⟩⟩,⟨⟨(R u80 Z384 80),Z3635,(R (R Z7811 u64 64) u104 104),(R u80 Z384 80)⟩,⟨Z1381,Z4552,Z1381,Z1381⟩,⟨Z2161,Z5263,Z2161,Z2161⟩,⟨Z2818,Z6548,Z2818,Z2818⟩⟩,⟨⟨(R u80 Z757 80),Z3855,(R u80 Z757 80),(R u80 Z757 80)⟩,⟨(R u93 (R Z1499 u77 77) 93),(R (R Z4739 u12 12) u76 76),(R u93 (R Z1499 u77 77) 93),(R u93 (R Z1499 u77 77) 93)⟩,⟨(R u109 Z2313 109),Z5449,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z2991,(R Z6847 u64 64),Z2991,Z2991⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z3234 u64 64),(R Z7565 u64 64),(R u1 Z41 1)⟩,⟨Z1025,(R (R Z4097 u12 12) u76 76),Z1025,Z1025⟩,⟨(R Z1788 u39 39),(R (R Z4936 u12 12) u76 76),(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u49 Z2526 49),(R Z5757 u102 102),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z251,Z3462,(R (R (R Z7687 u24 24) u64 64) u88 88),Z251⟩,⟨(R u93 Z1286 93),Z4350,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z1946,(R (R (R Z5012 u12 12) u76 76) u102 102),Z1946,Z1946⟩,⟨(R u49 Z2693 49),(R (R Z6248 u24 24) u88 88),(R u49 Z2693 49),(R u49 Z2693 49)⟩⟩,⟨⟨Z479,Z3679,Z479,Z479⟩,⟨Z1404,(R Z4600 u102 102),Z1404,Z1404⟩,⟨Z2197,Z5315,Z2197,Z2197⟩,⟨Z2843,(R Z6620 u104 104),Z2843,Z2843⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z3883,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u93 Z1535 93),Z4783,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u45 Z2335 45),Z5531,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨(R u124 Z3030 124),(R (R (R Z6974 u24 24) u88 88) u104 104),(R u124 Z3030 124),(R u124 Z3030 124)⟩⟩⟩,⟨⟨⟨Z88,(R u124 Z3296 124),Z7588,Z88⟩,⟨(R u93 Z1070 93),(R (R Z4119 u12 12) u76 76),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1822,(R (R Z4954 u12 12) u76 76),Z1822,Z1822⟩,⟨(R u113 Z2558 113),Z5842,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z305,Z3527,Z7738,Z305⟩,⟨Z1335,Z4402,Z1335,Z1335⟩,⟨(R u103 Z2029 103),(R (R Z5040 u12 12) u76 76),(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨Z2748,(R Z6400 u64 64),Z2748,Z2748⟩⟩,⟨⟨(R Z536 u12 12),Z3756,(R Z536 u12 12),(R Z536 u12 12)⟩,⟨Z1440,Z4659,Z1440,Z1440⟩,⟨Z2232,Z5359,Z2232,Z2232⟩,⟨(R (R Z2892 u88 88) u104 104),(R (R Z6752 u24 24) u88 88),(R (R Z2892 u88 88) u104 104),(R (R Z2892 u88 88) u104 104)⟩⟩,⟨⟨Z923,(R Z4014 u102 102),Z923,Z923⟩,⟨(R u93 Z1583 93),Z4812,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u109 (R u103 Z2410 103) 109),Z5575,(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,⟨(R u124 Z3081 124),(R Z7145 u104 104),(R u124 Z3081 124),(R u124 Z3081 124)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3321,(R (R Z7638 u24 24) u88 88),(R u65 Z126 65)⟩,⟨Z1131,Z4236,Z1131,Z1131⟩,⟨Z1838,(R (R Z4973 u12 12) u76 76),Z1838,Z1838⟩,⟨(R u113 Z2605 113),Z6012,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z343,Z3585,(R Z7770 u104 104),Z343⟩,⟨Z1356,Z4498,Z1356,Z1356⟩,⟨(R u109 Z2115 109),Z5198,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R Z2783 u102 102),(R (R Z6472 u24 24) u88 88),(R Z2783 u102 102),(R Z2783 u102 102)⟩⟩,⟨⟨(R u45 (R u29 Z637 29) 45),Z3800,(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨(R u29 Z1473 29),Z4696,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u124 Z2271 124),(R Z5388 u102 102),(R u124 Z2271 124),(R u124 Z2271 124)⟩,⟨Z2965,(R (R Z6822 u24 24) u88 88),Z2965,Z2965⟩⟩,⟨⟨Z962,(R (R Z4056 u12 12) u76 76),Z962,Z962⟩,⟨Z1639,(R Z4850 u102 102),Z1639,Z1639⟩,⟨(R u80 Z2468 80),Z5615,(R u80 Z2468 80),(R u80 Z2468 80)⟩,⟨(R u124 Z3097 124),(R (R Z7341 u24 24) u88 88),(R u124 Z3097 124),(R u124 Z3097 124)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R u124 Z3102 124),(R Z7382 u64 64),(R u1 Z7 1)⟩,⟨Z971,(R (R Z4062 u12 12) u76 76),Z971,Z971⟩,⟨(R Z1654 u88 88),Z4858,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R Z2482 u104 104),(R Z5623 u102 102),(R Z2482 u104 104),(R Z2482 u104 104)⟩⟩,⟨⟨Z139,Z3327,(R (R Z7645 u24 24) u88 88),Z139⟩,⟨(R Z1144 u88 88),Z4254,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z1848,(R (R Z4979 u12 12) u76 76),Z1848,Z1848⟩,⟨(R u113 Z2616 113),Z6052,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z353,Z3596,(R Z7781 u64 64),Z353⟩,⟨Z1362,Z4526,Z1362,Z1362⟩,⟨Z2133,Z5207,Z2133,Z2133⟩,⟨Z2789,(R (R Z6488 u24 24) u88 88),Z2789,Z2789⟩⟩,⟨⟨(R u80 (R u78 Z712 78) 80),Z3826,(R u80 (R u78 Z712 78) 80),(R u80 (R u78 Z712 78) 80)⟩,⟨(R u29 Z1483 29),Z4715,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u124 Z2280 124),Z5407,(R u124 Z2280 124),(R u124 Z2280 124)⟩,⟨Z2978,(R (R (R Z6828 u24 24) u64 64) u88 88),Z2978,Z2978⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3195,Z7512,(R u65 Z29 65)⟩,⟨Z999,(R (R Z4080 u12 12) u76 76),Z999,Z999⟩,⟨Z1752,(R (R Z4923 u12 12) u76 76),Z1752,Z1752⟩,⟨(R u113 Z2515 113),(R Z5718 u102 102),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R Z192 u76 76),Z3393,(R (R Z7669 u24 24) u88 88),(R Z192 u76 76)⟩,⟨Z1191,Z4314,Z1191,Z1191⟩,⟨(R Z1894 u39 39),(R (R Z4998 u12 12) u76 76),(R Z1894 u39 39),(R Z1894 u39 39)⟩,⟨Z2667,Z6184,Z2667,Z2667⟩⟩,⟨⟨(R u1 Z421 1),Z3647,(R Z7847 u64 64),(R u1 Z421 1)⟩,⟨Z1386,Z4567,Z1386,Z1386⟩,⟨Z2178,(R Z5284 u102 102),Z2178,Z2178⟩,⟨(R u103 Z2823 103),(R Z6572 u104 104),(R u103 Z2823 103),(R u103 Z2823 103)⟩⟩,⟨⟨(R u80 (R u78 Z806 78) 80),Z3868,(R u80 (R u78 Z806 78) 80),(R u80 (R u78 Z806 78) 80)⟩,⟨(R u29 Z1505 29),(R (R Z4745 u12 12) u76 76),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 Z2319 109),Z5472,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3012,(R Z6857 u104 104),Z3012,Z3012⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3246,(R (R Z7571 u24 24) u88 88),(R u65 Z62 65)⟩,⟨(R Z1037 u88 88),(R (R Z4102 u12 12) u76 76),(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨(R u103 Z1798 103),(R (R Z4941 u12 12) u76 76),(R u103 Z1798 103),(R u103 Z1798 103)⟩,⟨(R u49 Z2531 49),Z5778,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R Z268 u14 14),Z3489,(R Z7704 u64 64),(R Z268 u14 14)⟩,⟨Z1304,Z4362,Z1304,Z1304⟩,⟨(R u103 Z2016 103),(R (R Z5019 u12 12) u76 76),(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨(R u113 Z2719 113),Z6284,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u78 Z502 78),Z3712,(R u78 Z502 78),(R u78 Z502 78)⟩,⟨Z1410,(R Z4608 u102 102),Z1410,Z1410⟩,⟨Z2210,Z5322,Z2210,Z2210⟩,⟨(R (R Z2865 u24 24) u64 64),(R Z6652 u64 64),(R (R Z2865 u24 24) u64 64),(R (R Z2865 u24 24) u64 64)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z3974 u12 12) u76 76),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u29 Z1556 29),(R Z4790 u102 102),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u109 Z2361 109),Z5540,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨(R u124 Z3035 124),(R Z6991 u64 64),(R u124 Z3035 124),(R u124 Z3035 124)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R u124 Z3302 124),(R Z7606 u104 104),(R u1 Z99 1)⟩,⟨Z1091,Z4200,Z1091,Z1091⟩,⟨Z1827,(R (R Z4960 u12 12) u76 76),Z1827,Z1827⟩,⟨(R u49 Z2578 49),Z5865,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R Z323 u39 39),Z3534,(R Z7743 u104 104),(R Z323 u39 39)⟩,⟨Z1343,Z4442,Z1343,Z1343⟩,⟨Z2045,(R (R Z5046 u12 12) u76 76),Z2045,Z2045⟩,⟨Z2754,Z6416,Z2754,Z2754⟩⟩,⟨⟨Z555,Z3762,Z555,Z555⟩,⟨(R u124 Z1448 124),Z4674,(R u124 Z1448 124),(R u124 Z1448 124)⟩,⟨Z2239,Z5371,Z2239,Z2239⟩,⟨(R u113 Z2927 113),Z6800,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z929,Z4027,Z929,Z929⟩,⟨(R u93 Z1594 93),Z4822,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u109 (R u103 Z2422 103) 109),Z5583,(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩,⟨(R u124 Z3086 124),(R (R Z7233 u24 24) u88 88),(R u124 Z3086 124),(R u124 Z3086 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R u45 (R u29 Z3115 29) 45),Z7495,(R u1 Z16 1)⟩,⟨Z981,(R (R Z4067 u12 12) u76 76),Z981,Z981⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z4869 u102 102),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2497 49),Z5646,(R u49 Z2497 49),(R u49 Z2497 49)⟩⟩,⟨⟨Z160,Z3335,(R (R (R Z7652 u24 24) u88 88) u104 104),Z160⟩,⟨Z1148,Z4270,Z1148,Z1148⟩,⟨Z1858,(R (R Z4984 u12 12) u76 76),Z1858,Z1858⟩,⟨Z2647,Z6080,Z2647,Z2647⟩⟩,⟨⟨Z366,Z3616,(R Z7799 u104 104),Z366⟩,⟨Z1369,Z4536,Z1369,Z1369⟩,⟨Z2150,Z5231,Z2150,Z2150⟩,⟨Z2796,Z6516,Z2796,Z2796⟩⟩,⟨⟨(R Z745 u16 16),Z3843,(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u93 Z1488 93),Z4730,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u45 Z2297 45),Z5426,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R u124 Z2984 124),Z6836,(R u124 Z2984 124),(R u124 Z2984 124)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3206,Z7524,(R u65 Z34 65)⟩,⟨Z1009,(R (R (R Z4085 u12 12) u76 76) u102 102),Z1009,Z1009⟩,⟨(R Z1759 u102 102),(R (R Z4927 u12 12) u76 76),(R Z1759 u102 102),(R Z1759 u102 102)⟩,⟨(R u113 Z2519 113),Z5733,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R u1 Z207 1),Z3405,(R (R Z7673 u24 24) u88 88),(R u1 Z207 1)⟩,⟨(R Z1197 u88 88),Z4328,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z1927,(R (R (R Z5003 u12 12) u76 76) u102 102),Z1927,Z1927⟩,⟨(R u124 Z2671 124),(R Z6204 u104 104),(R u124 Z2671 124),(R u124 Z2671 124)⟩⟩,⟨⟨(R u65 Z441 65),Z3665,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1394,Z4584,Z1394,Z1394⟩,⟨Z2184,Z5301,Z2184,Z2184⟩,⟨(R u103 Z2830 103),Z6592,(R u103 Z2830 103),(R u103 Z2830 103)⟩⟩,⟨⟨(R u80 (R u78 Z817 78) 80),Z3876,(R u80 (R u78 Z817 78) 80),(R u80 (R u78 Z817 78) 80)⟩,⟨(R u93 Z1528 93),(R (R Z4750 u12 12) u76 76),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u109 Z2325 109),Z5499,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R Z3021 u60 60),(R Z6873 u64 64),(R Z3021 u60 60),(R Z3021 u60 60)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3261,(R (R Z7575 u24 24) u88 88),(R u65 Z66 65)⟩,⟨(R Z1041 u88 88),(R (R Z4106 u12 12) u76 76),(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨(R u103 Z1809 103),(R (R Z4946 u12 12) u76 76),(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R u113 Z2551 113),(R Z5798 u102 102),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R u78 Z284 78),Z3498,(R Z7717 u64 64),(R u78 Z284 78)⟩,⟨Z1322,Z4374,Z1322,Z1322⟩,⟨(R u103 Z2022 103),(R (R (R Z5024 u12 12) u76 76) u102 102),(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨Z2736,(R (R Z6355 u24 24) u88 88),Z2736,Z2736⟩⟩,⟨⟨Z512,Z3724,Z512,Z512⟩,⟨Z1414,(R Z4619 u102 102),Z1414,Z1414⟩,⟨Z2220,(R Z5331 u102 102),Z2220,Z2220⟩,⟨Z2871,(R Z6688 u64 64),Z2871,Z2871⟩⟩,⟨⟨Z901,Z3996,Z901,Z901⟩,⟨(R u29 Z1566 29),Z4798,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u45 Z2383 45),Z5547,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3042,(R (R Z7107 u24 24) u88 88),Z3042,Z3042⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R u124 Z3307 124),(R Z7617 u64 64),(R u1 Z103 1)⟩,⟨(R Z1117 u24 24),Z4212,(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨Z1831,(R (R Z4965 u12 12) u76 76),Z1831,Z1831⟩,⟨(R u49 Z2588 49),Z5942,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u103 Z333 103),Z3563,Z7748,(R u103 Z333 103)⟩,⟨Z1348,Z4454,Z1348,Z1348⟩,⟨Z2049,(R (R Z5052 u12 12) u76 76),Z2049,Z2049⟩,⟨Z2769,Z6444,Z2769,Z2769⟩⟩,⟨⟨(R Z559 u76 76),Z3767,(R Z559 u76 76),(R Z559 u76 76)⟩,⟨(R u124 Z1457 124),Z4686,(R u124 Z1457 124),(R u124 Z1457 124)⟩,⟨Z2243,Z5376,Z2243,Z2243⟩,⟨(R u113 Z2939 113),Z6811,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z933,Z4035,Z933,Z933⟩,⟨(R (R Z1627 u16 16) u24 24),Z4827,(R (R Z1627 u16 16) u24 24),(R (R Z1627 u16 16) u24 24)⟩,⟨Z2440,Z5598,Z2440,Z2440⟩,⟨(R u124 Z3090 124),(R (R Z7271 u64 64) u104 104),(R u124 Z3090 124),(R u124 Z3090 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u109 (R u93 Z3150 93) 109),(R (R Z7503 u24 24) u88 88),(R u65 Z21 65)⟩,⟨Z986,(R (R Z4072 u12 12) u76 76),Z986,Z986⟩,⟨(R u113 (R u65 Z1705 65) 113),Z4887,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2507 113),(R Z5675 u102 102),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z174,Z3351,(R (R (R Z7661 u24 24) u88 88) u104 104),Z174⟩,⟨(R Z1169 u24 24),(R Z4280 u102 102),(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨(R Z1866 u104 104),(R (R Z4989 u12 12) u76 76),(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨(R Z2653 u60 60),(R Z6100 u64 64),(R Z2653 u60 60),(R Z2653 u60 60)⟩⟩,⟨⟨(R (R Z379 u16 16) u24 24),Z3620,(R Z7806 u104 104),(R (R Z379 u16 16) u24 24)⟩,⟨Z1376,Z4546,Z1376,Z1376⟩,⟨Z2157,Z5243,Z2157,Z2157⟩,⟨Z2815,(R Z6537 u104 104),Z2815,Z2815⟩⟩,⟨⟨Z750,Z3849,Z750,Z750⟩,⟨(R u93 Z1493 93),(R (R Z4736 u12 12) u76 76),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 Z2305 45),Z5436,(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨(R u124 Z2988 124),Z6841,(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3211,(R Z7551 u64 64),(R u1 Z38 1)⟩,⟨Z1018,(R (R Z4094 u12 12) u76 76),Z1018,Z1018⟩,⟨(R Z1763 u102 102),(R (R Z4932 u12 12) u76 76),(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u49 Z2523 49),Z5743,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R u65 Z233 65),Z3428,(R (R (R Z7681 u24 24) u64 64) u88 88),(R u65 Z233 65)⟩,⟨Z1254,(R Z4336 u102 102),Z1254,Z1254⟩,⟨Z1940,(R (R Z5008 u12 12) u76 76),Z1940,Z1940⟩,⟨Z2677,(R Z6232 u64 64),Z2677,Z2677⟩⟩,⟨⟨(R Z455 u77 77),Z3674,(R Z455 u77 77),(R Z455 u77 77)⟩,⟨Z1401,(R Z4596 u102 102),Z1401,Z1401⟩,⟨Z2188,Z5306,Z2188,Z2188⟩,⟨Z2835,(R Z6604 u104 104),Z2835,Z2835⟩⟩,⟨⟨(R u80 (R Z828 u76 76) 80),Z3880,(R u80 (R Z828 u76 76) 80),(R u80 (R Z828 u76 76) 80)⟩,⟨(R u93 (R u78 Z1532 78) 93),Z4777,(R u93 (R u78 Z1532 78) 93),(R u93 (R u78 Z1532 78) 93)⟩,⟨(R u45 Z2331 45),Z5521,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R u124 Z3026 124),(R (R Z6947 u24 24) u88 88),(R u124 Z3026 124),(R u124 Z3026 124)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3293,Z7582,(R u65 Z70 65)⟩,⟨(R u29 Z1056 29),(R (R Z4115 u12 12) u76 76),(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨Z1819,(R (R Z4951 u12 12) u76 76),Z1819,Z1819⟩,⟨(R u113 Z2555 113),(R Z5807 u102 102),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R Z296 u102 102),Z3512,(R Z7733 u104 104),(R Z296 u102 102)⟩,⟨Z1329,(R Z4387 u102 102),Z1329,Z1329⟩,⟨(R (R u103 Z2026 103) u104 104),(R (R Z5036 u12 12) u76 76),(R (R u103 Z2026 103) u104 104),(R (R u103 Z2026 103) u104 104)⟩,⟨Z2744,Z6388,Z2744,Z2744⟩⟩,⟨⟨Z531,Z3735,Z531,Z531⟩,⟨(R Z1435 u60 60),Z4655,(R Z1435 u60 60),(R Z1435 u60 60)⟩,⟨Z2229,Z5352,Z2229,Z2229⟩,⟨(R (R Z2889 u88 88) u104 104),(R (R Z6719 u24 24) u88 88),(R (R Z2889 u88 88) u104 104),(R (R Z2889 u88 88) u104 104)⟩⟩,⟨⟨Z920,Z4007,Z920,Z920⟩,⟨(R u93 Z1580 93),(R Z4804 u102 102),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u45 Z2395 45),(R Z5555 u102 102),(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3051,(R (R Z7113 u24 24) u88 88),Z3051,Z3051⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3318,(R (R (R Z7635 u24 24) u88 88) u104 104),(R u65 Z117 65)⟩,⟨(R Z1121 u24 24),Z4231,(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨Z1835,(R (R Z4969 u12 12) u76 76),Z1835,Z1835⟩,⟨(R u113 Z2602 113),(R Z6000 u104 104),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z340,Z3575,(R Z7762 u64 64),Z340⟩,⟨Z1353,Z4474,Z1353,Z1353⟩,⟨(R u45 Z2084 45),Z5194,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2778,(R (R Z6460 u24 24) u88 88),Z2778,Z2778⟩⟩,⟨⟨(R Z563 u76 76),Z3793,(R Z563 u76 76),(R Z563 u76 76)⟩,⟨(R u29 Z1470 29),Z4692,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R (R Z2266 u12 12) u60 60),(R Z5383 u102 102),(R (R Z2266 u12 12) u60 60),(R (R Z2266 u12 12) u60 60)⟩,⟨Z2953,(R (R Z6819 u24 24) u88 88),Z2953,Z2953⟩⟩,⟨⟨Z958,Z4048,Z958,Z958⟩,⟨(R (R (R Z1631 u16 16) u24 24) u64 64),Z4842,(R (R (R Z1631 u16 16) u24 24) u64 64),(R (R (R Z1631 u16 16) u24 24) u64 64)⟩,⟨(R (R Z2459 u16 16) u64 64),Z5611,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨(R u124 Z3094 124),(R (R (R Z7335 u24 24) u88 88) u104 104),(R u124 Z3094 124),(R u124 Z3094 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z3180 u64 64),(R (R Z7507 u24 24) u88 88),(R u65 Z25 65)⟩,⟨Z992,(R (R Z4076 u12 12) u76 76),Z992,Z992⟩,⟨Z1730,Z4900,Z1730,Z1730⟩,⟨(R u113 Z2511 113),Z5701,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z186,Z3372,(R (R (R Z7665 u24 24) u88 88) u104 104),Z186⟩,⟨(R Z1173 u24 24),Z4298,(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨(R Z1870 u104 104),(R (R (R Z4993 u12 12) u76 76) u102 102),(R Z1870 u104 104),(R Z1870 u104 104)⟩,⟨(R u124 Z2662 124),(R Z6140 u104 104),(R u124 Z2662 124),(R u124 Z2662 124)⟩⟩,⟨⟨(R u80 Z390 80),Z3639,(R (R Z7816 u64 64) u104 104),(R u80 Z390 80)⟩,⟨Z1382,(R Z4556 u102 102),Z1382,Z1382⟩,⟨Z2171,Z5266,Z2171,Z2171⟩,⟨(R u103 Z2819 103),Z6564,(R u103 Z2819 103),(R u103 Z2819 103)⟩⟩,⟨⟨(R u80 Z758 80),Z3856,(R u80 Z758 80),(R u80 Z758 80)⟩,⟨Z1500,(R (R Z4740 u12 12) u76 76),Z1500,Z1500⟩,⟨(R u109 Z2314 109),Z5452,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z2992,(R Z6848 u104 104),Z2992,Z2992⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z3235 u64 64),(R (R Z7567 u24 24) u88 88),(R u1 Z42 1)⟩,⟨Z1029,(R (R Z4098 u12 12) u76 76),Z1029,Z1029⟩,⟨Z1789,(R (R Z4937 u12 12) u76 76),Z1789,Z1789⟩,⟨(R u49 Z2527 49),(R Z5759 u102 102),(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z259,Z3463,Z7688,Z259⟩,⟨(R u93 Z1287 93),Z4352,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z1947,(R (R Z5014 u12 12) u76 76),Z1947,Z1947⟩,⟨(R u49 Z2694 49),Z6252,(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨(R (R Z480 u12 12) u14 14),Z3691,(R (R Z480 u12 12) u14 14),(R (R Z480 u12 12) u14 14)⟩,⟨Z1406,(R Z4602 u102 102),Z1406,Z1406⟩,⟨Z2198,Z5316,Z2198,Z2198⟩,⟨Z2846,(R Z6624 u104 104),Z2846,Z2846⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z3884,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u93 (R u78 Z1536 78) 93),Z4784,(R u93 (R u78 Z1536 78) 93),(R u93 (R u78 Z1536 78) 93)⟩,⟨(R u45 Z2337 45),Z5532,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨(R u124 Z3031 124),(R (R Z6975 u24 24) u88 88),(R u124 Z3031 124),(R u124 Z3031 124)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R u124 Z3297 124),(R Z7589 u104 104),(R u1 Z89 1)⟩,⟨(R u93 Z1076 93),(R (R Z4120 u12 12) u76 76),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1823,(R (R Z4955 u12 12) u76 76),Z1823,Z1823⟩,⟨Z2574,Z5843,Z2574,Z2574⟩⟩,⟨⟨Z308,Z3528,Z7739,Z308⟩,⟨Z1336,Z4404,Z1336,Z1336⟩,⟨Z2041,(R (R Z5041 u12 12) u76 76),Z2041,Z2041⟩,⟨Z2749,(R (R Z6401 u24 24) u88 88),Z2749,Z2749⟩⟩,⟨⟨(R Z537 u12 12),Z3758,(R Z537 u12 12),(R Z537 u12 12)⟩,⟨Z1441,Z4660,Z1441,Z1441⟩,⟨Z2235,Z5362,Z2235,Z2235⟩,⟨Z2893,Z6793,Z2893,Z2893⟩⟩,⟨⟨Z924,(R Z4015 u102 102),Z924,Z924⟩,⟨(R u93 Z1590 93),Z4815,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u109 Z2411 109),Z5576,(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨(R u124 Z3082 124),(R (R Z7151 u64 64) u104 104),(R u124 Z3082 124),(R u124 Z3082 124)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3323,(R (R Z7640 u24 24) u88 88),(R u65 Z127 65)⟩,⟨Z1139,Z4239,Z1139,Z1139⟩,⟨Z1839,(R (R Z4974 u12 12) u76 76),Z1839,Z1839⟩,⟨(R u113 Z2612 113),Z6020,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R u103 Z344 103),Z3589,(R Z7771 u104 104),(R u103 Z344 103)⟩,⟨Z1357,Z4500,Z1357,Z1357⟩,⟨(R u109 Z2116 109),(R Z5199 u102 102),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R Z2784 u102 102),(R (R Z6473 u24 24) u88 88),(R Z2784 u102 102),(R Z2784 u102 102)⟩⟩,⟨⟨(R u80 (R u78 Z708 78) 80),Z3813,(R u80 (R u78 Z708 78) 80),(R u80 (R u78 Z708 78) 80)⟩,⟨(R u29 Z1474 29),Z4706,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨Z2273,Z5397,Z2273,Z2273⟩,⟨(R Z2970 u60 60),(R (R Z6823 u24 24) u88 88),(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨Z967,(R (R Z4057 u12 12) u76 76),Z967,Z967⟩,⟨(R u80 Z1642 80),Z4852,(R u80 Z1642 80),(R u80 Z1642 80)⟩,⟨(R u80 Z2471 80),Z5616,(R u80 Z2471 80),(R u80 Z2471 80)⟩,⟨(R u124 Z3098 124),(R (R (R Z7342 u24 24) u64 64) u88 88),(R u124 Z3098 124),(R u124 Z3098 124)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R u124 Z3103 124),(R (R Z7489 u24 24) u88 88),(R u1 Z9 1)⟩,⟨Z972,(R (R Z4064 u12 12) u76 76),Z972,Z972⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z4859 u102 102),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2490 49),Z5638,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨Z141,Z3328,(R (R Z7647 u24 24) u88 88),Z141⟩,⟨(R Z1145 u88 88),Z4256,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z1852,(R (R Z4980 u12 12) u76 76),Z1852,Z1852⟩,⟨(R u113 Z2617 113),(R (R Z6056 u24 24) u88 88),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z354,Z3613,(R Z7786 u64 64),Z354⟩,⟨Z1364,Z4531,Z1364,Z1364⟩,⟨Z2136,Z5211,Z2136,Z2136⟩,⟨Z2791,(R (R (R Z6492 u24 24) u64 64) u88 88),Z2791,Z2791⟩⟩,⟨⟨(R u80 (R u78 Z713 78) 80),Z3827,(R u80 (R u78 Z713 78) 80),(R u80 (R u78 Z713 78) 80)⟩,⟨(R u93 Z1484 93),Z4716,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u124 Z2282 124),Z5408,(R u124 Z2282 124),(R u124 Z2282 124)⟩,⟨Z2979,Z6829,Z2979,Z2979⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3198,Z7516,(R u65 Z30 65)⟩,⟨Z1003,(R (R Z4082 u12 12) u76 76),Z1003,Z1003⟩,⟨Z1753,(R (R Z4924 u12 12) u76 76),Z1753,Z1753⟩,⟨(R u113 Z2516 113),(R Z5720 u102 102),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R Z193 u76 76),Z3395,(R (R Z7670 u24 24) u88 88),(R Z193 u76 76)⟩,⟨Z1193,Z4318,Z1193,Z1193⟩,⟨(R u109 (R u103 Z1911 103) 109),(R (R Z5000 u12 12) u76 76),(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨(R u124 Z2668 124),(R (R Z6188 u24 24) u88 88),(R u124 Z2668 124),(R u124 Z2668 124)⟩⟩,⟨⟨Z429,Z3649,Z429,Z429⟩,⟨Z1388,Z4568,Z1388,Z1388⟩,⟨Z2180,Z5294,Z2180,Z2180⟩,⟨(R u103 Z2827 103),Z6576,(R u103 Z2827 103),(R u103 Z2827 103)⟩⟩,⟨⟨(R u80 (R u78 Z807 78) 80),Z3873,(R u80 (R u78 Z807 78) 80),(R u80 (R u78 Z807 78) 80)⟩,⟨(R u29 Z1507 29),(R (R Z4746 u12 12) u76 76),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u109 Z2320 109),(R Z5476 u102 102),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3016,(R (R Z6862 u64 64) u104 104),Z3016,Z3016⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3258,(R (R Z7572 u24 24) u88 88),(R u65 Z63 65)⟩,⟨(R Z1038 u88 88),(R (R Z4103 u12 12) u76 76),(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z1799,(R (R Z4942 u12 12) u76 76),Z1799,Z1799⟩,⟨(R u49 Z2532 49),Z5784,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R u78 Z275 78),Z3493,(R Z7706 u104 104),(R u78 Z275 78)⟩,⟨Z1307,Z4364,Z1307,Z1307⟩,⟨(R u103 Z2019 103),(R (R Z5020 u12 12) u76 76),(R u103 Z2019 103),(R u103 Z2019 103)⟩,⟨(R u113 Z2720 113),Z6288,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u78 Z503 78),Z3716,(R u78 Z503 78),(R u78 Z503 78)⟩,⟨Z1411,(R Z4614 u102 102),Z1411,Z1411⟩,⟨Z2211,Z5326,Z2211,Z2211⟩,⟨(R (R Z2866 u24 24) u64 64),Z6656,(R (R Z2866 u24 24) u64 64),(R (R Z2866 u24 24) u64 64)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z3975 u12 12) u76 76),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u29 Z1557 29),Z4793,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u109 (R u78 Z2362 78) 109),Z5541,(R u109 (R u78 Z2362 78) 109),(R u109 (R u78 Z2362 78) 109)⟩,⟨Z3037,(R Z7009 u104 104),Z3037,Z3037⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R u124 Z3303 124),(R Z7610 u104 104),(R u1 Z100 1)⟩,⟨Z1095,Z4206,Z1095,Z1095⟩,⟨Z1828,(R (R Z4961 u12 12) u76 76),Z1828,Z1828⟩,⟨(R u49 Z2579 49),Z5868,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z329,Z3536,(R Z7745 u104 104),Z329⟩,⟨Z1344,Z4444,Z1344,Z1344⟩,⟨Z2046,(R (R Z5047 u12 12) u76 76),Z2046,Z2046⟩,⟨Z2757,(R Z6420 u104 104),Z2757,Z2757⟩⟩,⟨⟨Z556,Z3763,Z556,Z556⟩,⟨Z1450,Z4675,Z1450,Z1450⟩,⟨Z2240,Z5372,Z2240,Z2240⟩,⟨(R u113 Z2928 113),(R Z6805 u64 64),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z930,Z4028,Z930,Z930⟩,⟨(R u93 Z1595 93),Z4824,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u109 (R u103 Z2423 103) 109),Z5588,(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩,⟨(R u124 Z3087 124),(R (R (R Z7237 u24 24) u64 64) u88 88),(R u124 Z3087 124),(R u124 Z3087 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R u45 (R u29 Z3121 29) 45),(R Z7500 u64 64),(R u1 Z18 1)⟩,⟨Z983,(R (R Z4068 u12 12) u76 76),Z983,Z983⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z4872 u102 102),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2502 49),Z5648,(R u49 Z2502 49),(R u49 Z2502 49)⟩⟩,⟨⟨Z164,Z3337,(R (R Z7653 u24 24) u88 88),Z164⟩,⟨Z1161,Z4272,Z1161,Z1161⟩,⟨Z1859,(R (R Z4985 u12 12) u76 76),Z1859,Z1859⟩,⟨(R Z2649 u60 60),Z6084,(R Z2649 u60 60),(R Z2649 u60 60)⟩⟩,⟨⟨(R (R Z374 u16 16) u24 24),Z3617,(R (R Z7802 u64 64) u104 104),(R (R Z374 u16 16) u24 24)⟩,⟨Z1370,Z4538,Z1370,Z1370⟩,⟨Z2151,Z5234,Z2151,Z2151⟩,⟨Z2802,Z6524,Z2802,Z2802⟩⟩,⟨⟨(R Z746 u16 16),Z3845,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u93 Z1489 93),Z4732,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u45 Z2299 45),Z5430,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u124 Z2985 124),(R Z6838 u64 64),(R u124 Z2985 124),(R u124 Z2985 124)⟩⟩⟩,⟨⟨⟨Z35,Z3207,(R Z7530 u64 64),Z35⟩,⟨(R Z1011 u24 24),(R (R (R Z4086 u12 12) u76 76) u102 102),(R Z1011 u24 24),(R Z1011 u24 24)⟩,⟨(R Z1760 u102 102),(R (R (R Z4928 u12 12) u76 76) u102 102),(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨(R u113 Z2520 113),Z5737,(R u113 Z2520 113),(R u113 Z2520 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3417,(R (R (R Z7677 u24 24) u64 64) u88 88),(R u65 Z221 65)⟩,⟨(R Z1198 u88 88),Z4330,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z1931,(R (R Z5005 u12 12) u76 76),Z1931,Z1931⟩,⟨(R u124 Z2672 124),Z6216,(R u124 Z2672 124),(R u124 Z2672 124)⟩⟩,⟨⟨(R u65 Z446 65),Z3668,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1395,Z4587,Z1395,Z1395⟩,⟨Z2185,Z5302,Z2185,Z2185⟩,⟨Z2831,Z6596,Z2831,Z2831⟩⟩,⟨⟨(R u80 (R u78 Z818 78) 80),Z3877,(R u80 (R u78 Z818 78) 80),(R u80 (R u78 Z818 78) 80)⟩,⟨(R u93 (R u78 Z1529 78) 93),Z4770,(R u93 (R u78 Z1529 78) 93),(R u93 (R u78 Z1529 78) 93)⟩,⟨(R u109 (R Z2328 u77 77) 109),Z5502,(R u109 (R Z2328 u77 77) 109),(R u109 (R Z2328 u77 77) 109)⟩,⟨(R Z3022 u60 60),(R Z6882 u64 64),(R Z3022 u60 60),(R Z3022 u60 60)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3263,(R (R Z7576 u24 24) u88 88),(R u65 Z67 65)⟩,⟨Z1042,(R (R Z4107 u12 12) u76 76),Z1042,Z1042⟩,⟨Z1811,(R (R Z4947 u12 12) u76 76),Z1811,Z1811⟩,⟨(R u113 Z2552 113),(R Z5800 u102 102),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z285,Z3503,(R Z7722 u64 64),Z285⟩,⟨Z1323,Z4378,Z1323,Z1323⟩,⟨(R u103 Z2023 103),(R (R (R Z5025 u12 12) u76 76) u102 102),(R u103 Z2023 103),(R u103 Z2023 103)⟩,⟨Z2737,(R (R Z6356 u24 24) u88 88),Z2737,Z2737⟩⟩,⟨⟨Z524,Z3726,Z524,Z524⟩,⟨Z1415,(R Z4620 u102 102),Z1415,Z1415⟩,⟨Z2223,Z5335,Z2223,Z2223⟩,⟨Z2877,Z6692,Z2877,Z2877⟩⟩,⟨⟨Z906,Z3998,Z906,Z906⟩,⟨(R u29 Z1567 29),Z4799,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u45 Z2385 45),Z5549,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3043,(R (R (R Z7110 u24 24) u88 88) u104 104),Z3043,Z3043⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R u124 Z3308 124),(R Z7622 u64 64),(R u1 Z104 1)⟩,⟨(R Z1118 u24 24),Z4216,(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨Z1832,(R (R Z4966 u12 12) u76 76),Z1832,Z1832⟩,⟨(R u49 Z2589 49),(R (R Z5984 u24 24) u88 88),(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z334,Z3564,Z7752,Z334⟩,⟨Z1349,Z4456,Z1349,Z1349⟩,⟨Z2050,(R (R Z5053 u12 12) u76 76),Z2050,Z2050⟩,⟨Z2771,(R Z6448 u64 64),Z2771,Z2771⟩⟩,⟨⟨(R Z560 u76 76),Z3769,(R Z560 u76 76),(R Z560 u76 76)⟩,⟨(R Z1460 u76 76),Z4687,(R Z1460 u76 76),(R Z1460 u76 76)⟩,⟨Z2244,Z5378,Z2244,Z2244⟩,⟨Z2942,Z6812,Z2942,Z2942⟩⟩,⟨⟨Z934,Z4036,Z934,Z934⟩,⟨(R (R Z1628 u24 24) u64 64),Z4838,(R (R Z1628 u24 24) u64 64),(R (R Z1628 u24 24) u64 64)⟩,⟨(R Z2456 u64 64),(R Z5599 u102 102),(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨(R u124 Z3091 124),(R Z7277 u64 64),(R u124 Z3091 124),(R u124 Z3091 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u109 (R u93 Z3151 93) 109),(R (R (R Z7504 u24 24) u88 88) u104 104),(R u65 Z22 65)⟩,⟨Z988,(R (R Z4073 u12 12) u76 76),Z988,Z988⟩,⟨Z1712,Z4893,Z1712,Z1712⟩,⟨(R u113 Z2508 113),Z5696,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z177,Z3352,(R (R (R Z7662 u24 24) u88 88) u104 104),Z177⟩,⟨(R Z1170 u24 24),Z4288,(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨(R Z1867 u104 104),(R (R Z4990 u12 12) u76 76),(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨(R Z2654 u60 60),Z6104,(R Z2654 u60 60),(R Z2654 u60 60)⟩⟩,⟨⟨Z380,Z3632,(R (R Z7807 u64 64) u104 104),Z380⟩,⟨Z1378,Z4547,Z1378,Z1378⟩,⟨Z2158,Z5253,Z2158,Z2158⟩,⟨(R u103 Z2816 103),(R Z6540 u104 104),(R u103 Z2816 103),(R u103 Z2816 103)⟩⟩,⟨⟨(R u80 Z755 80),Z3852,(R u80 Z755 80),(R u80 Z755 80)⟩,⟨(R u93 Z1495 93),(R (R Z4737 u12 12) u76 76),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u45 Z2306 45),Z5439,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z2989,Z6842,Z2989,Z2989⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z3232 u64 64),(R Z7556 u64 64),(R u1 Z39 1)⟩,⟨Z1019,(R (R Z4095 u12 12) u76 76),Z1019,Z1019⟩,⟨Z1765,(R (R Z4933 u12 12) u76 76),Z1765,Z1765⟩,⟨(R u49 Z2524 49),Z5746,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R Z244 u77 77),Z3430,(R (R (R Z7684 u24 24) u64 64) u88 88),(R Z244 u77 77)⟩,⟨(R u29 Z1255 29),Z4346,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z1943,(R (R Z5010 u12 12) u76 76),Z1943,Z1943⟩,⟨Z2681,Z6240,Z2681,Z2681⟩⟩,⟨⟨Z459,Z3675,Z459,Z459⟩,⟨Z1402,(R Z4598 u102 102),Z1402,Z1402⟩,⟨Z2189,Z5308,Z2189,Z2189⟩,⟨Z2840,(R Z6608 u104 104),Z2840,Z2840⟩⟩,⟨⟨Z830,Z3881,Z830,Z830⟩,⟨(R u93 Z1533 93),Z4780,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u45 Z2332 45),Z5522,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R u124 Z3028 124),(R (R Z6959 u24 24) u88 88),(R u124 Z3028 124),(R u124 Z3028 124)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3294,Z7584,(R u65 Z71 65)⟩,⟨(R u29 Z1057 29),(R (R Z4116 u12 12) u76 76),(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨Z1820,(R (R Z4952 u12 12) u76 76),Z1820,Z1820⟩,⟨(R u113 Z2556 113),(R Z5809 u102 102),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z300,Z3524,Z7734,Z300⟩,⟨Z1330,(R Z4388 u102 102),Z1330,Z1330⟩,⟨(R (R u103 Z2027 103) u104 104),(R (R Z5037 u12 12) u76 76),(R (R u103 Z2027 103) u104 104),(R (R u103 Z2027 103) u104 104)⟩,⟨Z2746,Z6392,Z2746,Z2746⟩⟩,⟨⟨(R Z533 u12 12),Z3739,(R Z533 u12 12),(R Z533 u12 12)⟩,⟨(R (R Z1437 u12 12) u60 60),Z4656,(R (R Z1437 u12 12) u60 60),(R (R Z1437 u12 12) u60 60)⟩,⟨Z2230,Z5353,Z2230,Z2230⟩,⟨(R (R Z2890 u88 88) u104 104),(R Z6723 u104 104),(R (R Z2890 u88 88) u104 104),(R (R Z2890 u88 88) u104 104)⟩⟩,⟨⟨Z921,Z4011,Z921,Z921⟩,⟨(R u93 Z1581 93),Z4809,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u45 Z2398 45),(R Z5557 u102 102),(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨(R u124 Z3079 124),(R (R (R Z7117 u24 24) u64 64) u88 88),(R u124 Z3079 124),(R u124 Z3079 124)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3319,(R (R Z7636 u24 24) u88 88),(R u65 Z118 65)⟩,⟨Z1127,Z4232,Z1127,Z1127⟩,⟨Z1836,(R (R (R Z4970 u12 12) u76 76) u102 102),Z1836,Z1836⟩,⟨(R u113 Z2603 113),Z6004,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u103 Z341 103),Z3581,(R Z7767 u64 64),(R u103 Z341 103)⟩,⟨Z1354,Z4476,Z1354,Z1354⟩,⟨(R u45 Z2090 45),Z5196,(R u45 Z2090 45),(R u45 Z2090 45)⟩,⟨(R Z2781 u102 102),(R (R (R Z6464 u24 24) u88 88) u104 104),(R Z2781 u102 102),(R Z2781 u102 102)⟩⟩,⟨⟨Z564,Z3794,Z564,Z564⟩,⟨(R u29 Z1471 29),Z4694,(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨Z2269,(R Z5385 u102 102),Z2269,Z2269⟩,⟨Z2963,(R (R Z6820 u24 24) u88 88),Z2963,Z2963⟩⟩,⟨⟨Z959,(R (R Z4054 u12 12) u76 76),Z959,Z959⟩,⟨(R (R (R Z1632 u16 16) u24 24) u64 64),Z4847,(R (R (R Z1632 u16 16) u24 24) u64 64),(R (R (R Z1632 u16 16) u24 24) u64 64)⟩,⟨(R (R Z2460 u16 16) u64 64),Z5612,(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,⟨(R u124 Z3095 124),(R (R Z7336 u24 24) u88 88),(R u124 Z3095 124),(R u124 Z3095 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z3181 u64 64),(R (R Z7509 u24 24) u88 88),(R u65 Z26 65)⟩,⟨Z993,(R (R Z4077 u12 12) u76 76),Z993,Z993⟩,⟨Z1733,Z4903,Z1733,Z1733⟩,⟨(R u113 Z2512 113),(R Z5708 u102 102),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R Z188 u76 76),Z3382,(R (R (R (R Z7666 u24 24) u64 64) u88 88) u104 104),(R Z188 u76 76)⟩,⟨Z1186,Z4306,Z1186,Z1186⟩,⟨Z1871,(R (R Z4995 u12 12) u76 76),Z1871,Z1871⟩,⟨(R u124 Z2663 124),(R Z6168 u64 64),(R u124 Z2663 124),(R u124 Z2663 124)⟩⟩,⟨⟨(R (R Z402 u88 88) u104 104),Z3641,(R (R Z7817 u64 64) u104 104),(R (R Z402 u88 88) u104 104)⟩,⟨Z1383,Z4563,Z1383,Z1383⟩,⟨Z2172,Z5267,Z2172,Z2172⟩,⟨Z2820,(R Z6565 u64 64),Z2820,Z2820⟩⟩,⟨⟨(R u80 Z759 80),Z3857,(R u80 Z759 80),(R u80 Z759 80)⟩,⟨(R u29 Z1501 29),(R (R Z4741 u12 12) u76 76),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 Z2315 109),(R Z5464 u102 102),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z2997,Z6849,Z2997,Z2997⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3237,(R (R Z7568 u24 24) u88 88),(R u1 Z43 1)⟩,⟨Z1030,(R (R Z4099 u12 12) u76 76),Z1030,Z1030⟩,⟨(R Z1791 u39 39),(R (R Z4938 u12 12) u76 76),(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R u49 Z2528 49),(R Z5760 u102 102),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z260,Z3464,(R Z7689 u104 104),Z260⟩,⟨(R u93 Z1292 93),Z4354,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z1948,(R (R Z5015 u12 12) u76 76),Z1948,Z1948⟩,⟨(R u113 Z2708 113),Z6260,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u78 Z491 78),Z3707,(R u78 Z491 78),(R u78 Z491 78)⟩,⟨Z1407,(R Z4603 u102 102),Z1407,Z1407⟩,⟨Z2199,Z5317,Z2199,Z2199⟩,⟨Z2852,(R (R Z6628 u64 64) u104 104),Z2852,Z2852⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z3885,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1553,Z4785,Z1553,Z1553⟩,⟨(R u109 Z2356 109),(R Z5533 u102 102),(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨(R u124 Z3032 124),(R (R Z6977 u24 24) u88 88),(R u124 Z3032 124),(R u124 Z3032 124)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3298,(R Z7596 u64 64),(R u1 Z90 1)⟩,⟨(R u93 Z1077 93),Z4194,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1824,(R (R Z4956 u12 12) u76 76),Z1824,Z1824⟩,⟨Z2575,Z5846,Z2575,Z2575⟩⟩,⟨⟨Z314,Z3530,(R Z7740 u64 64),Z314⟩,⟨Z1337,Z4407,Z1337,Z1337⟩,⟨Z2042,(R (R Z5042 u12 12) u76 76),Z2042,Z2042⟩,⟨Z2750,(R (R Z6404 u24 24) u88 88),Z2750,Z2750⟩⟩,⟨⟨Z550,Z3759,Z550,Z550⟩,⟨(R u124 Z1443 124),Z4667,(R u124 Z1443 124),(R u124 Z1443 124)⟩,⟨Z2236,Z5363,Z2236,Z2236⟩,⟨(R u49 Z2895 49),(R (R Z6794 u24 24) u88 88),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z926,(R Z4016 u102 102),Z926,Z926⟩,⟨(R u93 Z1591 93),Z4816,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u109 (R u103 Z2419 103) 109),Z5577,(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,⟨(R u124 Z3083 124),(R (R Z7203 u24 24) u88 88),(R u124 Z3083 124),(R u124 Z3083 124)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3324,(R (R Z7641 u24 24) u88 88),(R u65 Z128 65)⟩,⟨Z1140,Z4240,Z1140,Z1140⟩,⟨Z1840,(R (R Z4975 u12 12) u76 76),Z1840,Z1840⟩,⟨(R u113 Z2613 113),Z6024,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R u103 Z345 103),Z3591,(R Z7774 u104 104),(R u103 Z345 103)⟩,⟨Z1358,Z4516,Z1358,Z1358⟩,⟨(R u109 Z2121 109),Z5203,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R Z2785 u102 102),(R (R Z6476 u24 24) u88 88),(R Z2785 u102 102),(R Z2785 u102 102)⟩⟩,⟨⟨(R u80 (R u78 Z709 78) 80),Z3820,(R u80 (R u78 Z709 78) 80),(R u80 (R u78 Z709 78) 80)⟩,⟨(R u29 Z1475 29),Z4707,(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u124 Z2274 124),Z5401,(R u124 Z2274 124),(R u124 Z2274 124)⟩,⟨(R u124 Z2973 124),(R (R Z6824 u24 24) u88 88),(R u124 Z2973 124),(R u124 Z2973 124)⟩⟩,⟨⟨Z968,(R (R Z4058 u12 12) u76 76),Z968,Z968⟩,⟨(R u80 Z1644 80),Z4853,(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨(R u80 Z2474 80),(R Z5619 u102 102),(R u80 Z2474 80),(R u80 Z2474 80)⟩,⟨(R u124 Z3099 124),(R Z7361 u64 64),(R u124 Z3099 124),(R u124 Z3099 124)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p41329 ok41329)
