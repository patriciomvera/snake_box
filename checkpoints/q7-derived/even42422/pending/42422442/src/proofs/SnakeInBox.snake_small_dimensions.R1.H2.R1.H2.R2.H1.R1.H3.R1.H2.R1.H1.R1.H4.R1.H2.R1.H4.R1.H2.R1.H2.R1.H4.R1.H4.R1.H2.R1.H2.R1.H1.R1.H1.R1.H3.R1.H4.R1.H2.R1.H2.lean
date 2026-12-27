import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1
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
private def s38386 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 141303352131776) (lf 1071941932593037320) (lf 57349)) (node (lf 127005875298439) (lf 109962102112296) (lf 8707754990291166740488) (lf 127005875298439)) (node (lf 127008023044231) (lf 85770363322396) (lf 9076843033735778336848) (lf 127008023044231)) (node (lf 942147) (lf 954858784151945262) (lf 942147) (lf 942147))) (node (node (lf 13356032135) (lf 3375413) (lf 1130531059751780372) (lf 13356032135)) (node (lf 131403384971407) (lf 1008913531129298998) (lf 8781713105571002810380) (lf 131403384971407)) (node (lf 130305886871749) (lf 7527136360068471586846) (lf 130305886871749) (lf 130305886871749)) (node (lf 13282160193960349040712) (lf 864791189248278582) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 1543675923) (lf 3473755) (lf 1071957876786708536) (lf 1543675923)) (node (lf 101717107859607) (lf 639043) (lf 8560172038198548529174) (lf 101717107859607)) (node (lf 7718232147) (lf 100064014286888) (lf 7718232147) (lf 7718232147)) (node (lf 1080995317913796782) (lf 9298167925027583557696) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 221203) (lf 774708756574732316) (lf 1108019656671526939) (lf 221203)) (node (lf 16980123837) (lf 1080949679992406044) (lf 9445804913718660546598) (lf 16980123837)) (node (lf 2056413) (lf 8265006130714777223212) (lf 2056413) (lf 2056413)) (node (lf 2023543) (lf 1135039055815114830) (lf 2023543) (lf 2023543)))) (node (node (node (lf 1597575) (lf 3211529) (lf 747682759690207244) (lf 1597575)) (node (lf 10920724715757726105608) (lf 864785697394393132) (lf 9003074032256896827400) (lf 10920724715757726105608)) (node (lf 57729796874249) (lf 1134992876461064220) (lf 9445804952201567518828) (lf 57729796874249)) (node (lf 8929278100447367282850) (lf 9298167915131978907694) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 11476787339) (lf 3522875) (lf 1130534358420930582) (lf 11476787339)) (node (lf 16308936883) (lf 963875884313002048) (lf 7305649321597894688782) (lf 16308936883)) (node (lf 8707854109071898083468) (lf 9298077834343338311710) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 16040960235) (lf 112162400469046) (lf 16040960235) (lf 16040960235))) (node (node (lf 12147990677) (lf 3228009) (lf 1098986069003108379) (lf 12147990677)) (node (lf 35737953558569) (lf 1080981571400237142) (lf 9076545771971115532324) (lf 35737953558569)) (node (lf 102762974726246480931749908) (lf 112155421147176) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 13577380161132323209296) (lf 1080973869248528456) (lf 13577380161132323209296) (lf 13577380161132323209296))) (node (node (lf 2080563215) (lf 1080949679992627228) (lf 8781280757807751200776) (lf 2080563215)) (node (lf 8523341871) (lf 6715398554930970476572) (lf 8707908139066776682552) (lf 8523341871)) (node (lf 6510321693) (lf 954857684640317484) (lf 6510321693) (lf 6510321693)) (node (lf 1112522164304265398) (lf 8855446079352376918102) (lf 1112522164304265398) (lf 1112522164304265398)))) (node (node (node (lf 4630683653) (lf 3490077) (lf 1130537656284774412) (lf 4630683653)) (node (lf 11068532865973856059404) (lf 94568939765804) (lf 8781289767206029213708) (lf 11068532865973856059404)) (node (lf 15638012101) (lf 774706002561171486) (lf 15638012101) (lf 15638012101)) (node (lf 16443613413) (lf 8265006135112823734324) (lf 16443613413) (lf 16443613413))) (node (node (lf 774704907278172292) (lf 3293511) (lf 1044925283906158628) (lf 774704907278172292)) (node (lf 101716973740197) (lf 1080973874818842696) (lf 7674737325460087685134) (lf 101716973740197)) (node (lf 1712209) (lf 9298239963929923944478) (lf 1712209) (lf 1712209)) (node (lf 110016824881924623227781164) (lf 123157516910646) (lf 110016824881924623227781164) (lf 110016824881924623227781164))) (node (node (lf 10256777044239291965458) (lf 3178869) (lf 1130538759688732742) (lf 10256777044239291965458)) (node (lf 417819) (lf 123153758814275) (lf 8707800041680603316260) (lf 417819)) (node (lf 12618104422856248672278) (lf 14362001448) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 141303419314385) (lf 963882476215320652) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 6510092317) (lf 819744752982736926) (lf 6124994647185017716744) (lf 6510092317)) (node (lf 1153027620231151800) (lf 7084369465202851627036) (lf 8560226106682844512324) (lf 1153027620231151800)) (node (lf 1826911) (lf 9298167914032467279916) (lf 1826911) (lf 1826911)) (node (lf 9445872513900345131228) (lf 137997836312584) (lf 9445872513900345131228) (lf 9445872513900345131228)))) (node (node (node (lf 4764803079) (lf 3211559) (lf 1071934784021946382) (lf 4764803079)) (node (lf 61026049810471) (lf 819754099167117364) (lf 8707691942095406694412) (lf 61026049810471)) (node (lf 59928551710733) (lf 783713205037154334) (lf 59928551710733) (lf 59928551710733)) (node (lf 6912794663) (lf 12080234548) (lf 6912794663) (lf 6912794663))) (node (node (lf 95667109314694) (lf 3162451) (lf 1044926383417786406) (lf 95667109314694)) (node (lf 1499191) (lf 13691543628) (lf 9445831922122285285390) (lf 1499191)) (node (lf 7583965261) (lf 819754091852234792) (lf 7583965261) (lf 7583965261)) (node (lf 9298240007368015970476) (lf 9298077853035035983936) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 118209782210711) (lf 3391869) (lf 1099005862830047336) (lf 118209782210711)) (node (lf 1400987) (lf 7084261378811794538524) (lf 8560118003799113007142) (lf 1400987)) (node (lf 1843413) (lf 7084360466799689891884) (lf 1843413) (lf 1843413)) (node (lf 68727329169461) (lf 9298167931624653324364) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 88255274414891845003001860) (lf 1080971123556745246) (lf 9445480638052814864392) (lf 88255274414891845003001860)) (node (lf 97926681115941660810297348) (lf 7896107269240841109532) (lf 8781587036667273412678) (lf 97926681115941660810297348)) (node (lf 8657838161) (lf 8855256906177794457646) (lf 8657838161) (lf 8657838161)) (node (lf 70927023841345) (lf 1130493675550572552) (lf 70927023841345) (lf 70927023841345))))) (node (node (node (node (lf 155655) (lf 3195139) (lf 1130537656016338952) (lf 155655)) (node (lf 1035927981061849222) (lf 5234819107) (lf 8560226073697495678984) (lf 1035927981061849222)) (node (lf 8486466154191170060422) (lf 8265105201110486532124) (lf 9445795929609149972560) (lf 8486466154191170060422)) (node (lf 1990885) (lf 11677581358) (lf 1990885) (lf 1990885))) (node (node (lf 2751537157) (lf 3506485) (lf 1130538756333289492) (lf 2751537157)) (node (lf 16174669997) (lf 1135007172595253302) (lf 9076870017950147264524) (lf 16174669997)) (node (lf 130306155323589) (lf 105563719991326) (lf 130306155323589) (lf 130306155323589)) (node (lf 13282160193960348811304) (lf 9298023804341949300790) (lf 13282160193960348811304) (lf 13282160193960348811304))) (node (node (lf 14161207443) (lf 3375457) (lf 1153059505665212472) (lf 14161207443)) (node (lf 135801968418983) (lf 138551552344142) (lf 8781587010278994346006) (lf 135801968418983)) (node (lf 14295916691) (lf 1008911876090232872) (lf 14295916691) (lf 14295916691)) (node (lf 131407344877742) (lf 1080969472141819968) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 1269907) (lf 864780749122306076) (lf 1153056753127964699) (lf 1269907)) (node (lf 12684992669) (lf 6641602571436743295004) (lf 8560172056890246201400) (lf 12684992669)) (node (lf 2056415) (lf 864785694911365164) (lf 2056415) (lf 2056415)) (node (lf 69826975162455) (lf 138546921832526) (lf 69826975162455) (lf 69826975162455)))) (node (node (node (lf 1335443) (lf 3457297) (lf 882790748511567884) (lf 1335443)) (node (lf 7181033515) (lf 954857684640227372) (lf 9445804897225986129928) (lf 7181033515)) (node (lf 13490512069) (lf 864777994169024542) (lf 9076897093423981297774) (lf 13490512069)) (node (lf 7047258181) (lf 138550143057966) (lf 7047258181) (lf 7047258181))) (node (node (lf 3020005387) (lf 3522881) (lf 747687700647411739) (lf 3020005387)) (node (lf 1482805) (lf 1008913531800387648) (lf 8781388847497343172622) (lf 1482805)) (node (lf 61028331806791) (lf 1080950779504345118) (lf 61028331806791) (lf 61028331806791)) (node (lf 68727060930667) (lf 1008906378532208694) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 14295670933) (lf 3195245) (lf 1130538759554515012) (lf 14295670933)) (node (lf 106115288719541) (lf 1135024766928781398) (lf 8707691955289546227748) (lf 106115288719541)) (node (lf 16443416773) (lf 13690830888) (lf 16443416773) (lf 16443416773)) (node (lf 16175194349) (lf 8265096218100487585864) (lf 16175194349) (lf 16175194349))) (node (node (lf 999886538786652302) (lf 13087506460) (lf 6051171642093026263048) (lf 999886538786652302)) (node (lf 12953575583) (lf 8855220867485170778140) (lf 9076861034940148318264) (lf 12953575583)) (node (lf 8389369933) (lf 11543363628) (lf 8389369933) (lf 8389369933)) (node (lf 2072827) (lf 138552827412566) (lf 2072827) (lf 2072827)))) (node (node (node (lf 11074084997) (lf 3440927) (lf 1130494775464869902) (lf 11074084997)) (node (lf 15906218155) (lf 95668451000366) (lf 7674512144379207122956) (lf 15906218155)) (node (lf 14027399305) (lf 94568603549726) (lf 14027399305) (lf 14027399305)) (node (lf 16443547813) (lf 7896107282434980642868) (lf 16443547813) (lf 16443547813))) (node (node (lf 7527046286980775231620) (lf 3375437) (lf 1071946881670430756) (lf 7527046286980775231620)) (node (lf 134702859493557) (lf 13423370312) (lf 8781587005880947834894) (lf 134702859493557)) (node (lf 5436465229) (lf 1134993975972691998) (lf 5436465229) (lf 5436465229)) (node (lf 139104127639725) (lf 9298239977124063477814) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 12282159251) (lf 3309941) (lf 1130531063778312272) (lf 12282159251)) (node (lf 1564861) (lf 16107724912) (lf 9445669804630327558180) (lf 1564861)) (node (lf 14967038151) (lf 123153758814248) (lf 14967038151) (lf 14967038151)) (node (lf 9445818464107210014928) (lf 1135019264605536332) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 319523) (lf 878307491057238046) (lf 6789140484234552836104) (lf 319523)) (node (lf 680003) (lf 8264961085922410414108) (lf 9076734940747651481668) (lf 680003)) (node (lf 6510338079) (lf 11543756844) (lf 6510338079) (lf 6510338079)) (node (lf 9335178535360133824700) (lf 138004682096667) (lf 9335178535360133824700) (lf 9335178535360133824700)))) (node (node (node (lf 2617434119) (lf 3375401) (lf 1130537656418992142) (lf 2617434119)) (node (lf 11142328842320922066958) (lf 98961281540148) (lf 8707754992490189996044) (lf 11142328842320922066958)) (node (lf 59929625501773) (lf 8264952079822667284510) (lf 59929625501773) (lf 59929625501773)) (node (lf 15638257831) (lf 963869284760207412) (lf 15638257831) (lf 15638257831))) (node (node (lf 1006739465) (lf 3473749) (lf 1071947981182058534) (lf 1006739465)) (node (lf 65424633258023) (lf 1135019269370642508) (lf 9076689878363098628116) (lf 65424633258023)) (node (lf 7584096337) (lf 954862082686615592) (lf 7584096337) (lf 7584096337)) (node (lf 69826572574827) (lf 1080969471202017344) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 12416376981) (lf 3506557) (lf 1153059508886437992) (lf 12416376981)) (node (lf 4362575925) (lf 8264852999531353325596) (lf 9445561719338782097446) (lf 4362575925)) (node (lf 778333) (lf 98967589650476) (lf 778333) (lf 778333)) (node (lf 13724936101521842143284) (lf 13691240524) (lf 13724936101521842143284) (lf 13724936101521842143284))) (node (node (lf 1026915284114751620) (lf 1134996726899245086) (lf 8560117987306438590472) (lf 1026915284114751620)) (node (lf 112713432342661) (lf 7822338307344378200092) (lf 8707908146763358076998) (lf 112713432342661)) (node (lf 141302345490641) (lf 864786791201767470) (lf 141302345490641) (lf 141302345490641)) (node (lf 70926889525345) (lf 828747552714588168) (lf 70926889525345) (lf 70926889525345))))) (node (node (node (node (lf 1106053) (lf 3350935) (lf 1153059502443986952) (lf 1106053)) (node (lf 57727112241189) (lf 116561319460904) (lf 9076734907762302648328) (lf 57727112241189)) (node (lf 57729259987013) (lf 123155772080156) (lf 9445831958406169002064) (lf 57729259987013)) (node (lf 1990887) (lf 116559910174766) (lf 1990887) (lf 1990887))) (node (node (lf 13490004103) (lf 3178809) (lf 1130504671606538262) (lf 13490004103)) (node (lf 16107552940) (lf 900825483422752832) (lf 6051198666989325418510) (lf 16107552940)) (node (lf 130306960629957) (lf 109961766567966) (lf 130306960629957) (lf 130306960629957)) (node (lf 131957033582820) (lf 8265042165009354391606) (lf 131957033582820) (lf 131957033582820))) (node (node (lf 10182836931262867980292) (lf 3514795) (lf 936856485035114564) (lf 10182836931262867980292)) (node (lf 9076653869361651925158) (lf 1008922871206674499) (lf 9076897045045469675542) (lf 9076653869361651925158)) (node (lf 64327135158341) (lf 918844280247222312) (lf 64327135158341) (lf 64327135158341)) (node (lf 62129856946257) (lf 918844280381472840) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 85837127663780156267462668) (lf 89620667285532) (lf 6051162634893771505672) (lf 85837127663780156267462668)) (node (lf 4362592311) (lf 7527046286976412385308) (lf 9076689898154307928120) (lf 4362592311)) (node (lf 1728667) (lf 109962706092076) (lf 1728667) (lf 1728667)) (node (lf 13798732086116386390070) (lf 123159530176596) (lf 13798732086116386390070) (lf 13798732086116386390070)))) (node (node (node (lf 872488965) (lf 3293461) (lf 1130517865075179532) (lf 872488965)) (node (lf 15772016811) (lf 1080958479508570156) (lf 6051171644292049518604) (lf 15772016811)) (node (lf 128107132035271) (lf 1008893184392364062) (lf 128107132035271) (lf 128107132035271)) (node (lf 7315693605) (lf 7896026217641687826484) (lf 7315693605) (lf 7315693605))) (node (node (lf 5167751181) (lf 3227973) (lf 828752501791981604) (lf 5167751181)) (node (lf 64325255864357) (lf 12885450816) (lf 6789149494732342476814) (lf 64325255864357)) (node (lf 61029271330887) (lf 116558836432926) (lf 61029271330887) (lf 61029271330887)) (node (lf 68727060930637) (lf 7896161326730020814902) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 1237015) (lf 3162479) (lf 1130517868967493702) (lf 1237015)) (node (lf 105565532897460) (lf 1080987068958376032) (lf 7674728330355460833316) (lf 105565532897460)) (node (lf 9003002017000365523092) (lf 123151745400872) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 141303419363537) (lf 123158724870216) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 253981) (lf 89620667678748) (lf 8781289765007005958152) (lf 253981)) (node (lf 1581121) (lf 6715425576528734748700) (lf 9076897063737167347768) (lf 1581121)) (node (lf 16980386013) (lf 116559775957036) (lf 16980386013) (lf 16980386013)) (node (lf 70926889558125) (lf 1080987064327864416) (lf 70926889558125) (lf 70926889558125)))) (node (node (node (lf 13221601413) (lf 3293473) (lf 1130511268139532302) (lf 13221601413)) (node (lf 11611185293) (lf 1008901984982138926) (lf 7674584201973245181964) (lf 11611185293)) (node (lf 1663051) (lf 7084333437505344225310) (lf 1663051) (lf 1663051)) (node (lf 7986815079) (lf 918833285265195060) (lf 7986815079) (lf 7986815079))) (node (node (lf 3154370575) (lf 3490125) (lf 1130538757407031332) (lf 3154370575)) (node (lf 134702859460773) (lf 109964250038344) (lf 9003056021156922195982) (lf 134702859460773)) (node (lf 62128917192783) (lf 954857684640038952) (lf 62128917192783) (lf 62128917192783)) (node (lf 139104396091565) (lf 900825483825446976) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 14429708439) (lf 3252619) (lf 1098992666072973339) (lf 14429708439)) (node (lf 2056381) (lf 16912769148) (lf 9445777891021384646692) (lf 2056381)) (node (lf 135804116066455) (lf 16912449576) (lf 135804116066455) (lf 135804116066455)) (node (lf 7986896947) (lf 116561923440716) (lf 7986896947) (lf 7986896947))) (node (node (lf 1368227) (lf 107212987547678) (lf 9002749773083725561864) (lf 1368227)) (node (lf 1728707) (lf 864776895597117468) (lf 9076843027138708570180) (lf 1728707)) (node (lf 8523604047) (lf 98967723868206) (lf 8523604047) (lf 8523604047)) (node (lf 115457138711704186634747998) (lf 1130480481410842632) (lf 115457138711704186634747998) (lf 115457138711704186634747998)))) (node (node (node (lf 10134560903) (lf 3457325) (lf 1130485979774369812) (lf 10134560903)) (node (lf 11745452175) (lf 1080962877555081268) (lf 8560226075896518934540) (lf 11745452175)) (node (lf 100344827939109294114947140) (lf 7084369466302363254814) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 16577781959) (lf 1008905281033994292) (lf 16577781959) (lf 16577781959))) (node (node (lf 5435940873) (lf 3408215) (lf 1153059504457252902) (lf 5435940873)) (node (lf 93694038668630720082395158) (lf 117653516173347) (lf 9076861015148939018260) (lf 93694038668630720082395158)) (node (lf 132506252353741) (lf 900819985864507432) (lf 132506252353741) (lf 132506252353741)) (node (lf 62129856700463) (lf 8265096213702441074752) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 1515671) (lf 3408255) (lf 1108015258624950299) (lf 1515671)) (node (lf 4094074909) (lf 711654511487467548) (lf 9445669805729839185958) (lf 4094074909)) (node (lf 778323) (lf 7527091331768779194412) (lf 778323) (lf 778323)) (node (lf 139104664461493) (lf 1080981565829988430) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 30239724216359) (lf 86869874860062) (lf 7305793433487435923464) (lf 30239724216359)) (node (lf 8412634141899923931268) (lf 112160655638556) (lf 8781713137456840015942) (lf 8412634141899923931268)) (node (lf 1153045214564942032) (lf 9298023799943902789678) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 141304224686305) (lf 891797947497889800) (lf 141304224686305) (lf 141304224686305))))) (node (node (node (node (lf 1597573) (lf 3514795) (lf 675616911731638284) (lf 1597573)) (node (lf 31338833158153) (lf 1335336) (lf 9003056017858387312648) (lf 31338833158153)) (node (lf 57729259986953) (lf 9298239962830412316700) (lf 9076897090125446414440) (lf 57729259986953)) (node (lf 1925315) (lf 117659421818926) (lf 1925315) (lf 1925315))) (node (node (lf 80396297311661228071944203) (lf 3391803) (lf 1044920335768289302) (lf 80396297311661228071944203)) (node (lf 1466419) (lf 105564055650368) (lf 9445408583757311688718) (lf 1466419)) (node (lf 8117504253868195217548) (lf 7896125284738862252062) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 131957033566408) (lf 918834384776822838) (lf 131957033566408) (lf 131957033566408))) (node (node (lf 12147925139) (lf 3309923) (lf 1130531062973005892) (lf 12147925139)) (node (lf 9076653868811560468630) (lf 1135023662652096579) (lf 8560036937906308562980) (lf 9076653868811560468630)) (node (lf 12544308438262509879364) (lf 1080973869248479272) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 62129722695761) (lf 918844283602698312) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 990895282651873428) (lf 963877533110681628) (lf 7305541231908302716936) (lf 990895282651873428)) (node (lf 4228309039) (lf 8855211860285916020764) (lf 8781587028970692018232) (lf 4228309039)) (node (lf 1810525) (lf 7822338316140471222316) (lf 1810525) (lf 1810525)) (node (lf 135805928259766) (lf 1080980467258097748) (lf 135805928259766) (lf 135805928259766)))) (node (node (node (lf 1409392645) (lf 3277079) (lf 1130533258238197772) (lf 1409392645)) (node (lf 59926403915789) (lf 13087637548) (lf 7305550241306580729868) (lf 59926403915789)) (node (lf 128106595147913) (lf 6420241643651337650206) (lf 128106595147913) (lf 128106595147913)) (node (lf 15906709733) (lf 9297978767246163886132) (lf 15906709733) (lf 15906709733))) (node (node (lf 95118293049477) (lf 3162439) (lf 891802896575283236) (lf 95118293049477)) (node (lf 93091568025198314593337380) (lf 105561572532288) (lf 7305793436785970806798) (lf 93091568025198314593337380)) (node (lf 100949364581849158054887438) (lf 123155906297886) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 110016824881924623630630988) (lf 8855401025763917086774) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 47832447049751) (lf 3375473) (lf 1130533262130511942) (lf 47832447049751)) (node (lf 516147) (lf 1135030262339436640) (lf 9002902910864219226148) (lf 516147)) (node (lf 52232641372183) (lf 1080980466318344232) (lf 52232641372183) (lf 52232641372183)) (node (lf 132507057856721) (lf 1080973870188331080) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 794655) (lf 774708756708950046) (lf 7305577260705321746440) (lf 794655)) (node (lf 17248559295) (lf 8264952078723155656732) (lf 8560181070686570725444) (lf 17248559295)) (node (lf 14832803997) (lf 117659287601196) (lf 14832803997) (lf 14832803997)) (node (lf 114852675792889672121417788) (lf 138554572243056) (lf 114852675792889672121417788) (lf 114852675792889672121417788)))) (node (node (node (lf 1105927) (lf 3260709) (lf 1044920335231418382) (lf 1105927)) (node (lf 103915460010125) (lf 13087653934) (lf 9445471633052583362572) (lf 103915460010125)) (node (lf 1053954476615417994) (lf 8264925058224903012382) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 7449927751) (lf 918833288486420532) (lf 7449927751) (lf 7449927751))) (node (node (lf 96217938911371) (lf 3457359) (lf 1130511269750145062) (lf 96217938911371)) (node (lf 9002857885867424759956) (lf 954875276826345539) (lf 9445795893325266255886) (lf 9002857885867424759956)) (node (lf 62127843418185) (lf 864786790262095912) (lf 62127843418185) (lf 62127843418185)) (node (lf 139104127393965) (lf 918839882334961728) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 100615985488019) (lf 3449251) (lf 1153059507275825232) (lf 100615985488019)) (node (lf 2056383) (lf 1032259) (lf 9076897052742051069988) (lf 2056383)) (node (lf 1761493) (lf 783720898397323308) (lf 1761493) (lf 1761493)) (node (lf 16577880275) (lf 117661435084876) (lf 16577880275) (lf 16577880275))) (node (node (lf 29140078370853) (lf 1008895937332641822) (lf 7674593206973476683784) (lf 29140078370853)) (node (lf 46734412128261) (lf 105563585773596) (lf 9445831951809099235396) (lf 46734412128261)) (node (lf 15101321375) (lf 819750794927980590) (lf 15101321375) (lf 15101321375)) (node (lf 115457101795695841518534718) (lf 1130484879457419272) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))) (node (node (node (lf 11208351879) (lf 3408175) (lf 1130511268542185492) (lf 11208351879)) (node (lf 16040452263) (lf 1135006073083625524) (lf 9076734909961325903884) (lf 16040452263)) (node (lf 100344827939109294114897932) (lf 8264961087021922041886) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 1908841) (lf 12080627764) (lf 1908841) (lf 1908841))) (node (node (lf 663565) (lf 3539287) (lf 1044936279022436408) (lf 663565)) (node (lf 101717107957927) (lf 123158389325902) (lf 9076536757075279380502) (lf 101717107957927)) (node (lf 131956429430988) (lf 1008906378532012072) (lf 131956429430988) (lf 131956429430988)) (node (lf 110621361578709332567834702) (lf 117660629778496) (lf 110621361578709332567834702) (lf 110621361578709332567834702))) (node (node (lf 1515657) (lf 3539327) (lf 1153059509154873452) (lf 1515657)) (node (lf 8389107741) (lf 918820090991149084) (lf 9076843010646034153510) (lf 8389107741)) (node (lf 104576584825608356753915930) (lf 9297978762848117375020) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 1135041812513849524) (lf 15033172046) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 88859811120682653817520134) (lf 98966985670696) (lf 9076680864566774104072) (lf 88859811120682653817520134)) (node (lf 47834058006599) (lf 1008892084881047580) (lf 9445840960107865620550) (lf 47834058006599)) (node (lf 827459) (lf 7822338317239982850094) (lf 827459) (lf 827459)) (node (lf 141304157569248) (lf 1044920334828765192) (lf 141304157569248) (lf 141304157569248)))))) (node (node (node (node (node (lf 155653) (lf 1157563658807279808) (lf 1130534357481406472) (lf 155653)) (node (lf 819750800901554310) (lf 109964249595944) (lf 9002902895471056437256) (lf 819750800901554310)) (node (lf 1035945575462789314) (lf 8265096193911231774748) (lf 9445777915210640457808) (lf 1035945575462789314)) (node (lf 106994141370981130044981282) (lf 963865983540903982) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 7305658333200028598407) (lf 3391797) (lf 1130533258775068692) (lf 7305658333200028598407)) (node (lf 131403384938639) (lf 1080971125167358006) (lf 9003074034455920082956) (lf 131403384938639)) (node (lf 112713566560397) (lf 864777995108745246) (lf 112713566560397) (lf 112713566560397)) (node (lf 13282160193960349040680) (lf 7822284278442500816950) (lf 13282160193960349040680) (lf 13282160193960349040680))) (node (node (lf 5570224147) (lf 3490139) (lf 1130534360702631992) (lf 5570224147)) (node (lf 135802102669479) (lf 1597518) (lf 7674737329858134196246) (lf 135802102669479)) (node (lf 102158438002440724053245970) (lf 900825483422728232) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 1080995317913796782) (lf 1008911878103760960) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 221195) (lf 774704902311346204) (lf 1130538762775740532) (lf 221195)) (node (lf 12685058221) (lf 10469310492) (lf 9076897053841562697766) (lf 12685058221)) (node (lf 1810587) (lf 8855301941074556616748) (lf 1810587) (lf 1810587)) (node (lf 69826975260759) (lf 131949851967566) (lf 69826975260759) (lf 69826975260759)))) (node (node (node (lf 1204363) (lf 3293449) (lf 1130494775330652172) (lf 1204363)) (node (lf 1400875) (lf 864785690951942188) (lf 9076861008551869251592) (lf 1400875)) (node (lf 12101424440460528091144) (lf 774706000279437342) (lf 9076897092324469669996) (lf 12101424440460528091144)) (node (lf 1876069) (lf 1008901982499110958) (lf 1876069) (lf 1876069))) (node (node (lf 13624270987) (lf 3350935) (lf 1130537656955863062) (lf 13624270987)) (node (lf 12282388627) (lf 963877535526600768) (lf 7674584203072756809742) (lf 12282388627)) (node (lf 44535523139655) (lf 918821193858514974) (lf 44535523139655) (lf 44535523139655)) (node (lf 15906726091) (lf 9298077847537477845046) (lf 15906726091) (lf 15906726091))) (node (node (lf 14295474325) (lf 3260777) (lf 1130537660042870852) (lf 14295474325)) (node (lf 35737953542185) (lf 14362001475) (lf 9445480653445977653284) (lf 35737953542185)) (node (lf 12544308438262509764628) (lf 954875276826345512) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 13577380161132188991568) (lf 13422411848) (lf 13577380161132188991568) (lf 13577380161132188991568))) (node (node (lf 86441664369572064459407374) (lf 1080971123422527516) (lf 9002641686692668473352) (lf 86441664369572064459407374)) (node (lf 8523341855) (lf 7084333436405832597532) (lf 9003056044246666379320) (lf 8523341855)) (node (lf 6241820749) (lf 963864884029276204) (lf 6241820749) (lf 6241820749)) (node (lf 2056315) (lf 123159664394326) (lf 2056315) (lf 2056315)))) (node (node (node (lf 4630814725) (lf 3522845) (lf 1130538755796418572) (lf 4630814725)) (node (lf 11068532865973856010252) (lf 819750794189783086) (lf 9076437672385918910476) (lf 11068532865973856010252)) (node (lf 13490495625) (lf 7895981169550786134046) (lf 13490495625) (lf 13490495625)) (node (lf 15906676933) (lf 105565196386356) (lf 15906676933) (lf 15906676933))) (node (node (lf 918820095354028164) (lf 3342663) (lf 1130531060825522212) (lf 918820095354028164)) (node (lf 134702322573477) (lf 13422362659) (lf 8560181040999756775438) (lf 134702322573477)) (node (lf 44535523156041) (lf 1080950780444147742) (lf 44535523156041) (lf 44535523156041)) (node (lf 139104396091627) (lf 9298167919530025418806) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 10256777044238822162438) (lf 3195253) (lf 1153030366660919366) (lf 10256777044238822162438)) (node (lf 352283) (lf 16107044899) (lf 8781587017975575740452) (lf 352283)) (node (lf 103367511432038389123694614) (lf 1080987063388209192) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 17248952553) (lf 1008918473160114252) (lf 17248952553) (lf 17248952553))) (node (node (lf 794689) (lf 819741998096760862) (lf 7305586267904576503816) (lf 794689)) (node (lf 565315) (lf 7379517370382741323804) (lf 8707800059272789360708) (lf 565315)) (node (lf 6510338135) (lf 1008900882987483180) (lf 6510338135) (lf 6510338135)) (node (lf 9445872513900345131196) (lf 137998775836694) (lf 9445872513900345131196) (lf 9445872513900345131196)))) (node (node (node (lf 1543626759) (lf 3260711) (lf 1071941932995690510) (lf 1543626759)) (node (lf 61026049777679) (lf 864790095440904244) (lf 9002839847275296391180) (lf 61026049777679)) (node (lf 51132727140421) (lf 6715425577628246376478) (lf 51132727140421) (lf 51132727140421)) (node (lf 16040927463) (lf 98964502855732) (lf 16040927463) (lf 16040927463))) (node (node (lf 95668115988618) (lf 3375445) (lf 1130531060959739942) (lf 95668115988618)) (node (lf 31339772698647) (lf 13690830915) (lf 9445840929321540042766) (lf 31339772698647)) (node (lf 62128917192777) (lf 900818886352863272) (lf 62128917192777) (lf 62128917192777)) (node (lf 9298226494919463764140) (lf 918839885556187200) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 118209782145159) (lf 3416479) (lf 1130537662458789992) (lf 118209782145159)) (node (lf 2056363) (lf 7526983236581629083676) (lf 8707691956389057855526) (lf 2056363)) (node (lf 1745097) (lf 7527082324569524437036) (lf 1745097) (lf 1745097)) (node (lf 13724936101522781798452) (lf 1008918475173527628) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 125906229436549) (lf 10940039198) (lf 7231952413996934955016) (lf 125906229436549)) (node (lf 97926681115943859833552900) (lf 109961632350236) (lf 9002947965552190685254) (lf 97926681115943859833552900)) (node (lf 12987084341976450695248) (lf 100067235512366) (lf 12987084341976450695248) (lf 12987084341976450695248)) (node (lf 70927023743073) (lf 747672307484549128) (lf 70927023743073) (lf 70927023743073))))) (node (node (node (node (lf 548871) (lf 3219847) (lf 1107970729612066824) (lf 548871)) (node (lf 8486322024707295297670) (lf 10939383848) (lf 8707800026287440527368) (lf 8486322024707295297670)) (node (lf 1035945575395639430) (lf 117658213859356) (lf 9076870055333542608976) (lf 1035945575395639430)) (node (lf 1876163) (lf 1135002771931119662) (lf 1876163) (lf 1876163))) (node (node (lf 4899020805) (lf 3522869) (lf 1153006726691160084) (lf 4899020805)) (node (lf 16174817455) (lf 100066497904694) (lf 9076897039547911536652) (lf 16174817455)) (node (lf 114912724033677) (lf 9298023791147809767454) (lf 114912724033677) (lf 114912724033677)) (node (lf 13282160193960214593576) (lf 864791192469504054) (lf 13282160193960214593576) (lf 13282160193960214593576))) (node (node (lf 7748434236364146507923) (lf 3408225) (lf 891820488761327684) (lf 7748434236364146507923)) (node (lf 105015642742935) (lf 10939777102) (lf 9445669796933746163734) (lf 105015642742935)) (node (lf 14430134419) (lf 12885426216) (lf 14430134419) (lf 14430134419)) (node (lf 1974385) (lf 138551351017536) (lf 1974385) (lf 1974385))) (node (node (lf 1269899) (lf 878307490923020316) (lf 1153059509825962102) (lf 1269899)) (node (lf 16980091053) (lf 6715389547731715719196) (lf 9002893914660080746552) (lf 16980091053)) (node (lf 1826971) (lf 7527172396562072010796) (lf 1826971) (lf 1826971)) (node (lf 69826975162423) (lf 117661971955796) (lf 69826975162423) (lf 69826975162423)))) (node (node (node (lf 1597587) (lf 3178773) (lf 1130511268005314572) (lf 1597587)) (node (lf 11745468587) (lf 1008900885470511148) (lf 9076897037348888281096) (lf 11745468587)) (node (lf 128106595147973) (lf 900806791724859422) (lf 9445831974898843418734) (lf 128106595147973)) (node (lf 7047258149) (lf 11677974574) (lf 7047258149) (lf 7047258149))) (node (node (lf 5167489035) (lf 3547567) (lf 747687708499165220) (lf 5167489035)) (node (lf 64325255864371) (lf 1080969474624847936) (lf 9002749776382260445198) (lf 64325255864371)) (node (lf 44535523106831) (lf 10603839518) (lf 44535523106831) (lf 44535523106831)) (node (lf 62129722712141) (lf 12214452278) (lf 62129722712141) (lf 62129722712141))) (node (node (lf 99516339626117) (lf 3244397) (lf 1153029267149291588) (lf 99516339626117)) (node (lf 12416639157) (lf 117656200593475) (lf 9076626836764408348708) (lf 12416639157)) (node (lf 14295802005) (lf 1135019264605519912) (lf 14295802005) (lf 14295802005)) (node (lf 141303419363561) (lf 116561655005256) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 999903581552459926) (lf 1134996726765027356) (lf 6124958618387998687240) (lf 999903581552459926)) (node (lf 12819292335) (lf 95667980976156) (lf 9445795916415010439224) (lf 12819292335)) (node (lf 8389369885) (lf 1135001672419491884) (lf 8389369885) (lf 8389369885)) (node (lf 2056435) (lf 14362329174) (lf 2056435) (lf 2056435)))) (node (node (node (lf 13221568645) (lf 3473695) (lf 828747553117241358) (lf 13221568645)) (node (lf 95119232770189) (lf 107214061289518) (lf 8559955859918876213260) (lf 95119232770189)) (node (lf 128107132035209) (lf 9297933719155262193694) (lf 128107132035209) (lf 128107132035209)) (node (lf 15369543845) (lf 8265042163909842763828) (lf 15369543845) (lf 15369543845))) (node (node (lf 918828892453707908) (lf 3391821) (lf 1130534359360454692) (lf 918828892453707908)) (node (lf 101716973625493) (lf 1135017065582231619) (lf 9002947934765865107470) (lf 101716973625493)) (node (lf 53331750412361) (lf 810742494416699432) (lf 53331750412361) (lf 53331750412361)) (node (lf 139104396091621) (lf 138550679928886) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 14429642899) (lf 3342709) (lf 1062963871671484496) (lf 14429642899)) (node (lf 1548467) (lf 1135039060579942512) (lf 8707908128071660404772) (lf 1548467)) (node (lf 16577650887) (lf 16107044904) (lf 16577650887) (lf 16577650887)) (node (lf 1990771) (lf 112158642389068) (lf 1990771) (lf 1990771))) (node (node (lf 352291) (lf 918821190502998046) (lf 7674584199774221926408) (lf 352291)) (node (lf 1614019) (lf 100066027552796) (lf 9445669822222513602628) (lf 1614019)) (node (lf 6376054863) (lf 1135001672554086444) (lf 6376054863) (lf 6376054863)) (node (lf 70927023792239) (lf 138005084799003) (lf 70927023792239) (lf 70927023792239)))) (node (node (node (lf 4764917767) (lf 3375405) (lf 1130538755930636302) (lf 4764917767)) (node (lf 11142328850567594852366) (lf 954870335466537012) (lf 9002902897670079692812) (lf 11142328850567594852366)) (node (lf 59928820162573) (lf 8855247890182446678046) (lf 59928820162573) (lf 59928820162573)) (node (lf 16577847527) (lf 8855446060660679245876) (lf 16577847527) (lf 16577847527))) (node (node (lf 122893) (lf 3490133) (lf 1130534359494672422) (lf 122893)) (node (lf 65424633258007) (lf 112158642372675) (lf 9076734914359372414996) (lf 65424633258007)) (node (lf 101553901350691461298487368) (lf 1008905279020367912) (lf 101553901350691461298487368) (lf 101553901350691461298487368)) (node (lf 69826572574823) (lf 12885540928) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 1237141) (lf 3539325) (lf 1071986464089030764) (lf 1237141)) (node (lf 4362575917) (lf 8855148809891132719132) (lf 7674737338654227218470) (lf 4362575917)) (node (lf 761939) (lf 9297969755648862617644) (lf 761939) (lf 761939)) (node (lf 139104664576213) (lf 1135019264740130892) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 1026919682161262724) (lf 1134993975838007326) (lf 8707691939896383438856) (lf 1026919682161262724)) (node (lf 117111747289221) (lf 7896125283639350624284) (lf 9003056051943247773766) (lf 117111747289221)) (node (lf 15101305041) (lf 7822284274044454305838) (lf 15101305041) (lf 15101305041)) (node (lf 70926889525313) (lf 1130504670667014152) (lf 70926889525313) (lf 70926889525313))))) (node (node (node (node (lf 1138821) (lf 3416479) (lf 698136016963354636) (lf 1138821)) (node (lf 31338833174537) (lf 123156241842216) (lf 9445669789237164769288) (lf 31338833174537)) (node (lf 40136939708425) (lf 9298167905236374257692) (lf 9445840965605423759440) (lf 40136939708425)) (node (lf 1892547) (lf 9298113871936450363438) (lf 1892547) (lf 1892547))) (node (node (lf 13490004101) (lf 3211577) (lf 1130511268676403222) (lf 13490004101)) (node (lf 131954281660588) (lf 918839888039215168) (lf 6051207674188580175886) (lf 131954281660588)) (node (lf 121509793800333) (lf 9298059819944828796958) (lf 121509793800333) (lf 121509793800333)) (node (lf 1080992019110461640) (lf 109963377180726) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 10182981046450943836164) (lf 3162467) (lf 936856482887630916) (lf 10182981046450943836164)) (node (lf 9076653869361651925142) (lf 14228414548) (lf 9445840933719586553878) (lf 9076653869361651925142)) (node (lf 64327135158293) (lf 109956397858856) (lf 64327135158293) (lf 64327135158293)) (node (lf 70926084202601) (lf 8855355999663247949896) (lf 70926084202601) (lf 70926084202601))) (node (node (lf 103914386137229) (lf 85767142006812) (lf 6124949611188743929864) (lf 103914386137229)) (node (lf 4362592303) (lf 774704903049543708) (lf 9445624779629170049080) (lf 4362592303)) (node (lf 2056395) (lf 9298059827641410191404) (lf 2056395) (lf 2056395)) (node (lf 13798700558169410289718) (lf 9298167936022699835476) (lf 13798700558169410289718) (lf 13798700558169410289718)))) (node (node (node (lf 1409359877) (lf 3326229) (lf 1044920335097200652) (lf 1409359877)) (node (lf 8633859947400709554314) (lf 1080971124496269356) (lf 6124958620587021942796) (lf 8633859947400709554314)) (node (lf 114912455614601) (lf 10603528222) (lf 114912455614601) (lf 114912455614601)) (node (lf 7852564549) (lf 8264961099116549947444) (lf 7852564549) (lf 7852564549))) (node (node (lf 42334217805837) (lf 3260741) (lf 1130504672546062372) (lf 42334217805837)) (node (lf 64325255864341) (lf 13087801408) (lf 9445480641351349747726) (lf 64325255864341)) (node (lf 61028197523471) (lf 117658348077086) (lf 61028197523471) (lf 61028197523471)) (node (lf 68727060930605) (lf 8265096208204882935862) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 47830836371475) (lf 3244399) (lf 1044943975603830854) (lf 47830836371475)) (node (lf 516157) (lf 15033720928) (lf 8560172045895129923620) (lf 516157)) (node (lf 1761367) (lf 639016) (lf 1761367) (lf 1761367)) (node (lf 17248952559) (lf 9298167929425630068808) (lf 17248952559) (lf 17248952559))) (node (node (lf 4362330141) (lf 85770363232284) (lf 9002650693891923230728) (lf 4362330141)) (node (lf 8657575993) (lf 7084360458003596869660) (lf 9445831945212029468728) (lf 8657575993)) (node (lf 15101304989) (lf 954857687458938924) (lf 15101304989) (lf 15101304989)) (node (lf 68727329366077) (lf 138553498501216) (lf 68727329366077) (lf 68727329366077)))) (node (node (node (lf 11074183301) (lf 3178789) (lf 1130512367651176462) (lf 11074183301)) (node (lf 15906218149) (lf 1080971124630487086) (lf 8560027917512914272268) (lf 15906218149)) (node (lf 5302231115) (lf 7379481342685233922078) (lf 5302231115) (lf 5302231115)) (node (lf 7047274567) (lf 8855355988668131672116) (lf 7047274567) (lf 7047274567))) (node (node (lf 5301854223) (lf 3539277) (lf 1153059504323035172) (lf 5301854223)) (node (lf 134702322458773) (lf 112155421147171) (lf 8781713106670514438158) (lf 134702322458773)) (node (lf 6510223439) (lf 963864884028997672) (lf 6510223439) (lf 6510223439)) (node (lf 132507057627309) (lf 8265042170506912530496) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 12282159239) (lf 3277175) (lf 1130537660848177232) (lf 12282159239)) (node (lf 1564851) (lf 16912449603) (lf 9076861023945032040484) (lf 1564851)) (node (lf 9076798001593970114710) (lf 1032232) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16577896691) (lf 9298113888429124780108) (lf 16577896691) (lf 16577896691))) (node (node (lf 1400995) (lf 954849988058832926) (lf 9445471630853560107016) (lf 1400995)) (node (lf 1613893) (lf 7822284264148849655836) (lf 9445777908613570691140) (lf 1613893)) (node (lf 6375989279) (lf 7084369475098456277038) (lf 6375989279) (lf 6375989279)) (node (lf 115457138711704186634747966) (lf 698136016694919176) (lf 115457138711704186634747966) (lf 115457138711704186634747966)))) (node (node (node (lf 11208302727) (lf 3506477) (lf 1130493676355878932) (lf 11208302727)) (node (lf 16040452267) (lf 12080930868) (lf 8707800028486463782924) (lf 16040452267)) (node (lf 100344237589254090412032012) (lf 7379517371482252951582) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 16577781927) (lf 131953475846196) (lf 16577781927) (lf 16577781927))) (node (node (lf 663567) (lf 3424599) (lf 1130511270958104632) (lf 663567)) (node (lf 93696104730989123407855654) (lf 117653516173379) (lf 9445831925420820168724) (lf 93696104730989123407855654)) (node (lf 132506252353737) (lf 918834384642424872) (lf 132506252353737) (lf 132506252353737)) (node (lf 69826438324303) (lf 116561118134336) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 12416360585) (lf 3441023) (lf 1108015261108060268) (lf 12416360585)) (node (lf 8389107765) (lf 774704900767809564) (lf 8707908129171172032550) (lf 8389107765)) (node (lf 778315) (lf 7896026213243641315372) (lf 778315) (lf 778315)) (node (lf 139104664330421) (lf 14362001486) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 30239724199943) (lf 107212987940894) (lf 7674728314962298044424) (lf 30239724199943)) (node (lf 8412670170696942895236) (lf 9298077833243826683932) (lf 9076861042636729712710) (lf 8412670170696942895236)) (node (lf 843877) (lf 864786794422992942) (lf 843877) (lf 843877)) (node (lf 141304224686273) (lf 1130512367248523272) (lf 141304224686273) (lf 141304224686273))))) (node (node (node (node (lf 1138823) (lf 3547567) (lf 698140415009931276) (lf 1138823)) (node (lf 57728185999397) (lf 548904) (lf 9076842994153359736840) (lf 57728185999397)) (node (lf 57729796874309) (lf 1080949680932519964) (lf 9445831971600308535400) (lf 57729796874309)) (node (lf 1925283) (lf 963865986225324078) (lf 1925283) (lf 1925283))) (node (node (lf 9597722763) (lf 3440955) (lf 1130531059885998102) (lf 9597722763)) (node (lf 3691421747) (lf 107215269249088) (lf 6125057700878335901710) (lf 3691421747)) (node (lf 8707800064226900869260) (lf 8265060166213724373022) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 7449976939) (lf 7822338321638029361206) (lf 7449976939) (lf 7449976939))) (node (node (lf 14295408787) (lf 3342691) (lf 1062957274601717828) (lf 14295408787)) (node (lf 1515577) (lf 1135023667417153620) (lf 8707610890496253411364) (lf 1515577)) (node (lf 12544200348022960848916) (lf 13422362664) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 70926084186193) (lf 954873077803106376) (lf 70926084186193) (lf 70926084186193))) (node (node (lf 990895282651873420) (lf 1008895937198424092) (lf 7674476113383164837896) (lf 990895282651873420)) (node (lf 4228309023) (lf 94568469331996) (lf 9002947957855609290808) (lf 4228309023)) (node (lf 6510321749) (lf 7896125292435443646508) (lf 6510321749) (lf 6510321749)) (node (lf 135805928128694) (lf 138552693194836) (lf 135805928128694) (lf 135805928128694)))) (node (node (node (lf 2483134469) (lf 3326231) (lf 1071941932861472780) (lf 2483134469)) (node (lf 11068316684945203691532) (lf 1135001675037114412) (lf 7674485122781442850828) (lf 11068316684945203691532)) (node (lf 14027399365) (lf 6715389548831227346974) (lf 14027399365) (lf 14027399365)) (node (lf 16443580645) (lf 819754096684089396) (lf 16443580645) (lf 16443580645))) (node (node (lf 112710479093893) (lf 3211591) (lf 1130512369127571492) (lf 112710479093893)) (node (lf 93091568025198314593337364) (lf 107215269642304) (lf 7674728318260832927758) (lf 93091568025198314593337364)) (node (lf 100949364644900102929465358) (lf 9298167906335885885470) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 110016824881924623630630956) (lf 117659958689846) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 47832446984199) (lf 3408241) (lf 1130534361642156102) (lf 47832446984199)) (node (lf 516139) (lf 1135030259721961539) (lf 9076689887159191650340) (lf 516139)) (node (lf 65426780905495) (lf 14227767336) (lf 65426780905495) (lf 65426780905495)) (node (lf 16175177961) (lf 138551887888456) (lf 16175177961) (lf 16175177961))) (node (node (lf 6510092319) (lf 783715955963707422) (lf 8559955857719852957704) (lf 6510092319)) (node (lf 12953559225) (lf 8855247889082935050268) (lf 8707755023276515573828) (lf 12953559225)) (node (lf 16980353229) (lf 963864886713696300) (lf 16980353229) (lf 16980353229)) (node (lf 114852565098911132447113276) (lf 16107159664) (lf 114852565098911132447113276) (lf 114852565098911132447113276)))) (node (node (node (lf 1006706695) (lf 3309861) (lf 1130531059349127182) (lf 1006706695)) (node (lf 130303739076749) (lf 1135002771931029550) (lf 8707610877302113878028) (lf 130303739076749)) (node (lf 1679437) (lf 8855220868584682405918) (lf 1679437) (lf 1679437)) (node (lf 7449927719) (lf 963869282075787316) (lf 7449927719) (lf 7449927719))) (node (node (lf 96217938911367) (lf 3490127) (lf 1130512369261789222) (lf 96217938911367)) (node (lf 9002839869819446395028) (lf 954875284275494988) (lf 9003083042754686468110) (lf 9002839869819446395028)) (node (lf 5436448841) (lf 900815587817930792) (lf 5436448841) (lf 5436448841)) (node (lf 9298240007368016167116) (lf 7822338327135587500096) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 118208171532435) (lf 3187075) (lf 1062977065811017832) (lf 118208171532435)) (node (lf 1466539) (lf 1597566) (lf 9445831934216913190948) (lf 1466539)) (node (lf 1843415) (lf 7822203208151649861676) (lf 1843415) (lf 1843415)) (node (lf 16577880243) (lf 963882478899740748) (lf 16577880243) (lf 16577880243))) (node (node (lf 29140078338053) (lf 1008913529518686238) (lf 8560036922513145774088) (lf 29140078338053)) (node (lf 97926681115943860034904130) (lf 9298023790048298139676) (lf 9445840959008353992772) (lf 97926681115943860034904130)) (node (lf 14967038111) (lf 7822239238048180518958) (lf 14967038111) (lf 14967038111)) (node (lf 2105473) (lf 698140414741495816) (lf 2105473) (lf 2105473)))) (node (node (node (lf 13355835527) (lf 3457327) (lf 1130512368053829652) (lf 13355835527)) (node (lf 12819226767) (lf 864791194952532022) (lf 9445669791436188024844) (lf 12819226767)) (node (lf 114912724082885) (lf 100066161770526) (lf 114912724082885) (lf 114912724082885)) (node (lf 62129454227529) (lf 1135006070600597556) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 663561) (lf 3359067) (lf 1130531062167699512) (lf 663561)) (node (lf 135802102669491) (lf 131948912164931) (lf 7305658333195195957270) (lf 135802102669491)) (node (lf 131956429430984) (lf 1080963973643681832) (lf 131956429430984) (lf 131956429430984)) (node (lf 110621361578709332567834670) (lf 963875881829974080) (lf 110621361578709332567834670) (lf 110621361578709332567834670))) (node (node (lf 101165137297544) (lf 711654507528044572) (lf 1130537662861443182) (lf 101165137297544)) (node (lf 12953559221) (lf 85767141785628) (lf 9445777892120896274470) (lf 12953559221)) (node (lf 1827037) (lf 819749698637578284) (lf 1827037) (lf 1827037)) (node (lf 1103514964915290292) (lf 1135030259721961550) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 88859811120685952352403462) (lf 100066497314856) (lf 9445615746041636225032) (lf 88859811120685952352403462)) (node (lf 98531217821735768226848834) (lf 1080949679992717340) (lf 8707908152260916215888) (lf 98531217821735768226848834)) (node (lf 942183) (lf 8265060175009817395246) (lf 942183) (lf 942183)) (node (lf 141304157569216) (lf 1130531058946473992) (lf 141304157569216) (lf 141304157569216)))))) (node (node (node (node (node (lf 286725) (lf 3162371) (lf 1098953083653939208) (lf 286725)) (node (lf 1035927981531652258) (lf 112155286634531) (lf 9076689871766028861448) (lf 1035927981531652258)) (node (lf 963880284776317062) (lf 116558702215196) (lf 8781713142954398154832) (lf 963880284776317062)) (node (lf 1892581) (lf 1008901980485697582) (lf 1892581) (lf 1892581))) (node (node (lf 1122313) (lf 3424565) (lf 1130534358286712852) (lf 1122313)) (node (lf 8781505959233624260750) (lf 12214362166) (lf 9076861010750892507148) (lf 8781505959233624260750)) (node (lf 130305886871693) (lf 7822284265248361283614) (lf 130305886871693) (lf 130305886871693)) (node (lf 108807456308923179341512744) (lf 8265006136212335362102) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 10134659219) (lf 3539291) (lf 1130537659237564472) (lf 10134659219)) (node (lf 135802102669463) (lf 138549404860494) (lf 8560181045397803286550) (lf 135802102669463)) (node (lf 14430150867) (lf 918839882200645672) (lf 14430150867) (lf 14430150867)) (node (lf 131957436268718) (lf 131954281152576) (lf 131957436268718) (lf 131957436268718))) (node (node (lf 1286299) (lf 783715955829489692) (lf 1153055655428358260) (lf 1286299)) (node (lf 12685058205) (lf 85770363011100) (lf 9445840942515679576102) (lf 12685058205)) (node (lf 1827027) (lf 105564659515436) (lf 1827027) (lf 1827027)) (node (lf 69826975260727) (lf 16912449614) (lf 69826975260727) (lf 69826975260727)))) (node (node (node (lf 1335435) (lf 3326217) (lf 828747552983023628) (lf 1335435)) (node (lf 3154485291) (lf 918841537910636588) (lf 9445795890026731372552) (lf 3154485291)) (node (lf 12101532526851584983048) (lf 783713199668396062) (lf 9445831973799331790956) (lf 12101532526851584983048)) (node (lf 7315726437) (lf 131953073193006) (lf 7315726437) (lf 7315726437))) (node (node (lf 7453250302387237781643) (lf 3375425) (lf 1130538756467507222) (lf 7453250302387237781643)) (node (lf 16308953267) (lf 1008911880586788928) (lf 8560027918612425900046) (lf 16308953267)) (node (lf 61028331806795) (lf 963857187447881758) (lf 61028331806795) (lf 61028331806795)) (node (lf 15906726059) (lf 954863182198456374) (lf 15906726059) (lf 15906726059))) (node (node (lf 12147925125) (lf 3309929) (lf 1107993268392067099) (lf 12147925125)) (node (lf 1405154423445291048) (lf 14362894422) (lf 7674674287159932289060) (lf 1405154423445291048)) (node (lf 14295916741) (lf 1008918473160097832) (lf 14295916741) (lf 14295916741)) (node (lf 132507192107241) (lf 1135017065582280776) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 105014031999119) (lf 10940022812) (lf 9076428662987640897544) (lf 105014031999119)) (node (lf 12953575607) (lf 783712102304301084) (lf 9076843020541638803512) (lf 12953575607)) (node (lf 8389369941) (lf 1008900880974069804) (lf 8389369941) (lf 8389369941)) (node (lf 1024123) (lf 131955757547606) (lf 1024123) (lf 1024123)))) (node (node (node (lf 9463472261) (lf 3359007) (lf 1153059502712422412) (lf 9463472261)) (node (lf 11611234469) (lf 864786796906020910) (lf 6789068428839538032652) (lf 11611234469)) (node (lf 128106595131529) (lf 8264916051025648255006) (lf 128106595131529) (lf 128106595131529)) (node (lf 15906676901) (lf 864790092957876276) (lf 15906676901) (lf 15906676901))) (node (node (lf 918828891447050372) (lf 3375433) (lf 1062939682415673380) (lf 918828891447050372)) (node (lf 134702322573461) (lf 13423108168) (lf 9445624756539425865742) (lf 134702322573461)) (node (lf 53331750412365) (lf 138549069316126) (lf 53331750412365) (lf 53331750412365)) (node (lf 132507057873069) (lf 1008906380545622070) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 10256777044239291965446) (lf 3228021) (lf 1153059506604736582) (lf 10256777044239291965446)) (node (lf 1007659) (lf 16107462768) (lf 9002947946860493013028) (lf 1007659)) (node (lf 14430134471) (lf 15033172008) (lf 14430134471) (lf 14430134471)) (node (lf 16175145169) (lf 1080976068271784012) (lf 16175145169) (lf 16175145169))) (node (node (lf 1297089473536049180) (lf 864780749256523806) (lf 8707538817509052563464) (lf 1297089473536049180)) (node (lf 581699) (lf 7527091322972686172188) (lf 8781587035567761784900) (lf 581699)) (node (lf 6510338127) (lf 131952938975276) (lf 6510338127) (lf 6510338127)) (node (lf 9445872513900345000124) (lf 137999849668635) (lf 9445872513900345000124) (lf 9445872513900345000124)))) (node (node (node (lf 2617368583) (lf 3309863) (lf 1071934784895041550) (lf 2617368583)) (node (lf 11142112669538808283150) (lf 864790088998453300) (lf 9445561705045130936332) (lf 11142112669538808283150)) (node (lf 59928820162629) (lf 7084360459103108497438) (lf 59928820162629) (lf 59928820162629)) (node (lf 16577798375) (lf 116560312827956) (lf 16577798375) (lf 16577798375))) (node (node (lf 95668115988614) (lf 3391829) (lf 1062940781927301158) (lf 95668115988614)) (node (lf 65424767508519) (lf 13691805772) (lf 7674584206371291693076) (lf 65424767508519)) (node (lf 6510223433) (lf 918833285130780712) (lf 6510223433) (lf 6510223433)) (node (lf 9298240007367613317292) (lf 954868679756595264) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 7896026205551422750854) (lf 3441021) (lf 1108013062084804712) (lf 7896026205551422750854)) (node (lf 2056347) (lf 7822131141761518780444) (lf 8781478932684030279718) (lf 2056347)) (node (lf 1843401) (lf 8264952087519248678956) (lf 1843401) (lf 1843401)) (node (lf 13724936101522781667380) (lf 131955086458956) (lf 13724936101522781667380) (lf 13724936101522781667380))) (node (node (lf 810742502000967812) (lf 10603749406) (lf 7305739390291907379208) (lf 810742502000967812)) (node (lf 117111747322053) (lf 9298059818845317169180) (lf 9076734941847163109446) (lf 117111747322053)) (node (lf 15101321425) (lf 819750798149206062) (lf 15101321425) (lf 15101321425)) (node (lf 70927023743041) (lf 747682759421771784) (lf 70927023743041) (lf 70927023743041))))) (node (node (node (node (lf 548883) (lf 3293443) (lf 1130538755527983112) (lf 548883)) (node (lf 31338833174565) (lf 116553870016547) (lf 8781587002582412951560) (lf 31338833174565)) (node (lf 1646665) (lf 963856090620674076) (lf 9445804936808404729936) (lf 1646665)) (node (lf 1876131) (lf 95665967972398) (lf 1876131) (lf 1876131))) (node (node (lf 4899282953) (lf 3424567) (lf 1153059503249293332) (lf 4899282953)) (node (lf 16174817453) (lf 100064014393398) (lf 9445831921022773657612) (lf 16174817453)) (node (lf 121510062301325) (lf 864777998329970718) (lf 121510062301325) (lf 121510062301325)) (node (lf 132506789404873) (lf 900819986267308086) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 1220629) (lf 3473761) (lf 1130512371275055172) (lf 1220629)) (node (lf 135801968320663) (lf 8456355907) (lf 9003056025554968707094) (lf 135801968320663)) (node (lf 8929188018558074372242) (lf 1135012667535654952) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 62129856946281) (lf 12885934144) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 1286173) (lf 918820090991370268) (lf 5239505895649074839560) (lf 1286173)) (node (lf 16980091037) (lf 7084324429206577840156) (lf 9445615772429915291704) (lf 16980091037)) (node (lf 1728715) (lf 900814488709169196) (lf 1728715) (lf 1728715)) (node (lf 69826975031351) (lf 963886876946251860) (lf 69826975031351) (lf 69826975031351)))) (node (node (node (lf 7158066364012550996100) (lf 3195157) (lf 1130512367516958732) (lf 7158066364012550996100)) (node (lf 11611234443) (lf 1008900880973979692) (lf 9445831918823750402056) (lf 11611234443)) (node (lf 110514274869385) (lf 918821190502776862) (lf 9445840982098098176110) (lf 110514274869385)) (node (lf 7852630117) (lf 1135002772065714222) (lf 7852630117) (lf 7852630117))) (node (node (lf 3020136461) (lf 3178821) (lf 747687706351681572) (lf 3020136461)) (node (lf 64324987412517) (lf 12885426211) (lf 9076536752677232869390) (lf 64324987412517)) (node (lf 61028331806735) (lf 1134993975838097438) (lf 61028331806735) (lf 61028331806735)) (node (lf 68726792478797) (lf 1135007169977630774) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 117110136348821) (lf 3260781) (lf 1153059506470518852) (lf 117110136348821)) (node (lf 12953526455) (lf 117660831432790) (lf 9445561718239270469668) (lf 12953526455)) (node (lf 16443416725) (lf 112158642372648) (lf 16443416725) (lf 16443416725)) (node (lf 132507192074449) (lf 8855401035659521736776) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 999903581552459918) (lf 1134992876326379548) (lf 8559928836122088685576) (lf 999903581552459918)) (node (lf 12819292319) (lf 9297942725255005323292) (lf 9076870042139403075640) (lf 12819292319)) (node (lf 15101305045) (lf 94566456344620) (lf 15101305045) (lf 15101305045)) (node (lf 2056427) (lf 131956428636256) (lf 2056427) (lf 2056427)))) (node (node (node (lf 10000375941) (lf 3490079) (lf 1130504671069667342) (lf 10000375941)) (node (lf 130303739125901) (lf 954858784151855150) (lf 6125057699778824273932) (lf 130303739125901)) (node (lf 15638012041) (lf 774706005782396958) (lf 15638012041) (lf 15638012041)) (node (lf 1892455) (lf 109963242962996) (lf 1892455) (lf 1892455))) (node (node (lf 1171471) (lf 3440973) (lf 1098968476816801819) (lf 1171471)) (node (lf 134702591025317) (lf 1135017070347386952) (lf 9076734911060837531662) (lf 134702591025317)) (node (lf 62127843434569) (lf 900814488306286632) (lf 62127843434569) (lf 62127843434569)) (node (lf 132507057823917) (lf 12214845494) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 10671546503) (lf 3162487) (lf 1130533262801600592) (lf 10671546503)) (node (lf 1548459) (lf 131952335110256) (lf 8781695104366632828964) (lf 1548459)) (node (lf 14430036119) (lf 1135039055815114792) (lf 14430036119) (lf 14430036119)) (node (lf 7986913395) (lf 8265096220299510841420) (lf 7986913395) (lf 7986913395))) (node (node (lf 417827) (lf 918841536971112478) (lf 8560027915313891016712) (lf 417827)) (node (lf 1630403) (lf 819740902544556060) (lf 8707908145663846449220) (lf 1630403)) (node (lf 8523604055) (lf 7379508373079091216430) (lf 8523604055) (lf 8523604055)) (node (lf 69826975227999) (lf 140754333728795) (lf 69826975227999) (lf 69826975227999)))) (node (node (node (lf 4765048839) (lf 3391789) (lf 1152999578523361294) (lf 4765048839)) (node (lf 11142328850567594819598) (lf 1008905283517022260) (lf 9076689873965052117004) (lf 11142328850567594819598)) (node (lf 59929625468997) (lf 98966650126366) (lf 59929625468997) (lf 59929625468997)) (node (lf 16040911047) (lf 123157382692916) (lf 16040911047) (lf 16040911047))) (node (node (lf 5435940877) (lf 3539285) (lf 1130537658029604902) (lf 5435940877)) (node (lf 65425170161703) (lf 112163273293900) (lf 9003056024455457079316) (lf 65425170161703)) (node (lf 123709085556937) (lf 12080021544) (lf 123709085556937) (lf 123709085556937)) (node (lf 69826572574799) (lf 1135012667535769664) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 12416376969) (lf 3359103) (lf 1130534364192292972) (lf 12416376969)) (node (lf 8389140541) (lf 86871887822876) (lf 8560226090190170095654) (lf 8389140541)) (node (lf 761931) (lf 810742499382820908) (lf 761931) (lf 761931)) (node (lf 139104664576181) (lf 14227767374) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 8412526040113556504708) (lf 1135014319085289502) (lf 9076626821371245559816) (lf 8412526040113556504708)) (node (lf 8412670172896167502018) (lf 8265060165114212745244) (lf 9076843028238220197958) (lf 8412670172896167502018)) (node (lf 17248821469) (lf 8265006131814288850990) (lf 17248821469) (lf 17248821469)) (node (lf 70926889394241) (lf 882790748243132424) (lf 70926889394241) (lf 70926889394241))))) (node (node (node (node (lf 1204357) (lf 3449251) (lf 1130481581190922252) (lf 1204357)) (node (lf 57728185999399) (lf 123158389325864) (lf 8707908112678497615880) (lf 57728185999399)) (node (lf 57729796874311) (lf 1008892086894460956) (lf 9076861061328427384936) (lf 57729796874311)) (node (lf 1892515) (lf 954858786970566702) (lf 1892515) (lf 1892515))) (node (node (lf 109960357789828) (lf 3277113) (lf 1130512368188047382) (lf 109960357789828)) (node (lf 16107700398) (lf 918839882200670272) (lf 7674521152677973508110) (lf 16107700398)) (node (lf 130305886822541) (lf 918821190637289502) (lf 130305886822541) (lf 130305886822541)) (node (lf 128108541542600) (lf 9298059833138968330294) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 10182981059645083369476) (lf 3195235) (lf 1130517868833275972) (lf 10182981059645083369476)) (node (lf 9076626847213796245654) (lf 14227767363) (lf 6789149506826970382372) (lf 9076626847213796245654)) (node (lf 64327672045589) (lf 954873077803057192) (lf 64327672045589) (lf 64327672045589)) (node (lf 62129856913489) (lf 112163608428616) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 846763051944411276) (lf 954870333855924252) (lf 6789032397843495747592) (lf 846763051944411276)) (node (lf 4362592287) (lf 7895981168451274506268) (lf 8560226100085774745656) (lf 4362592287)) (node (lf 1663131) (lf 900814491930394668) (lf 1663131) (lf 1663131)) (node (lf 135805189939383) (lf 131955623329876) (lf 135805189939383) (lf 135805189939383)))) (node (node (node (lf 2483101701) (lf 3162391) (lf 1130531059214909452) (lf 2483101701)) (node (lf 1417261) (lf 11544059948) (lf 6789041407241773760524) (lf 1417261)) (node (lf 15638012103) (lf 1134993975837786142) (lf 15638012103) (lf 15638012103)) (node (lf 7852564517) (lf 8855256909476329340980) (lf 7852564517) (lf 7852564517))) (node (node (lf 95118293049483) (lf 3293509) (lf 882795697320525860) (lf 95118293049483)) (node (lf 64324987297813) (lf 1135012667535679552) (lf 7674674275065304383502) (lf 64324987297813)) (node (lf 100949364644900102929465414) (lf 9298122870339612098590) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 62129722466349) (lf 116560447045686) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 47832446984211) (lf 3285391) (lf 1130531063107223622) (lf 47832446984211)) (node (lf 499755) (lf 15033172035) (lf 7674737337554715590692) (lf 499755)) (node (lf 65426781003847) (lf 8456355880) (lf 65426781003847) (lf 65426781003847)) (node (lf 16175194321) (lf 131954818023496) (lf 16175194321) (lf 16175194321))) (node (node (lf 6509813789) (lf 107212853723164) (lf 9076437670186895654920) (lf 6509813789)) (node (lf 11806492703664705601592) (lf 7527082315773431414812) (lf 9445840952411284226104) (lf 11806492703664705601592)) (node (lf 14832804045) (lf 8265105209906579554348) (lf 14832804045) (lf 14832804045)) (node (lf 114852675792889672658419772) (lf 15033417824) (lf 114852675792889672658419772) (lf 114852675792889672658419772)))) (node (node (node (lf 13221666949) (lf 3195173) (lf 936833944174329870) (lf 13221666949)) (node (lf 12684992653) (lf 11678277678) (lf 8781388846397831544844) (lf 12684992653)) (node (lf 5302214667) (lf 783713201815928862) (lf 5302214667) (lf 5302214667)) (node (lf 7047274535) (lf 112162266251316) (lf 7047274535) (lf 7047274535))) (node (node (lf 5301985295) (lf 3359055) (lf 828753601303609382) (lf 5301985295)) (node (lf 6936804533563976614036) (lf 112155421147203) (lf 9003074035555431710734) (lf 6936804533563976614036)) (node (lf 7583965263) (lf 1008900880973791272) (lf 7583965263) (lf 7583965263)) (node (lf 139104127590605) (lf 8855337980866691924032) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 14429642887) (lf 3309943) (lf 1130538760359821392) (lf 14429642887)) (node (lf 1564843) (lf 16913031292) (lf 9445795905419894161444) (lf 1564843)) (node (lf 15101255893) (lf 138546921832488) (lf 15101255893) (lf 15101255893)) (node (lf 16443662547) (lf 954875279644983372) (lf 16443662547) (lf 16443662547))) (node (node (lf 1466531) (lf 954870333990141982) (lf 6789149491433807593480) (lf 1466531)) (node (lf 46734412161093) (lf 8265006121918684200988) (lf 9076861041537218084932) (lf 46734412161093)) (node (lf 8523603999) (lf 7379517380278345973806) (lf 8523603999) (lf 8523603999)) (node (lf 115457138711704186634616894) (lf 1130481580922486792) (lf 115457138711704186634616894) (lf 115457138711704186634616894)))) (node (node (node (lf 13355786375) (lf 3522861) (lf 1130494775867523092) (lf 13355786375)) (node (lf 12819226791) (lf 12080144436) (lf 8781587004781436207116) (lf 12819226791)) (node (lf 100344827885064449117683724) (lf 7527091324072197799966) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 15503777959) (lf 9298239976024551850036) (lf 15503777959) (lf 15503777959))) (node (node (lf 106505) (lf 3473751) (lf 1130512370469748792) (lf 106505)) (node (lf 93696104730989123407855638) (lf 123156241842254) (lf 9445840932620074926100) (lf 93696104730989123407855638)) (node (lf 123159329734856) (lf 100060793061416) (lf 123159329734856) (lf 123159329734856)) (node (lf 69826438324271) (lf 9298113881832055013440) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 1220745) (lf 3473791) (lf 1108015258960576620) (lf 1220745)) (node (lf 4094009373) (lf 810733698323644444) (lf 8781695105466144456742) (lf 4094009373)) (node (lf 778267) (lf 8264961094718503436332) (lf 778267) (lf 778267)) (node (lf 1135041812513980628) (lf 117656200593486) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 88859811120685952419553314) (lf 94560953106467) (lf 8560172030501967134728) (lf 88859811120685952419553314)) (node (lf 8412670172895966150788) (lf 918820094346887196) (lf 9076870049835984470086) (lf 8412670172895966150788)) (node (lf 876645) (lf 900815588220796974) (lf 876645) (lf 876645)) (node (lf 141304224555201) (lf 936833943771676680) (lf 141304224555201) (lf 141304224555201))))) (node (node (node (node (lf 1204359) (lf 3383707) (lf 738667312957390860) (lf 1204359)) (node (lf 57727112224777) (lf 1597480) (lf 9445777875628221857800) (lf 57727112224777)) (node (lf 44535120437257) (lf 138548935098396) (lf 9445840978799563292776) (lf 44535120437257)) (node (lf 1990851) (lf 8855446057362144362542) (lf 1990851) (lf 1990851))) (node (node (lf 11476770955) (lf 3473723) (lf 1062934734277804054) (lf 11476770955)) (node (lf 12282405043) (lf 954868679756505152) (lf 6789140487533087719438) (lf 12282405043)) (node (lf 8707854109071898132620) (lf 8855355976573503766558) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 7449960523) (lf 7896125297933001785398) (lf 7449960523) (lf 7449960523))) (node (node (lf 99516339626131) (lf 3178857) (lf 1130533261996294212) (lf 99516339626131)) (node (lf 35737953558581) (lf 116556688949315) (lf 8781397866791225835556) (lf 35737953558581)) (node (lf 12544308438262509879316) (lf 1135017065582231592) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 70926084153425) (lf 963880277192065096) (lf 70926084153425) (lf 70926084153425))) (node (node (lf 8117414155484147122316) (lf 1008913529384468508) (lf 8559919828922833928200) (lf 8117414155484147122316)) (node (lf 8523341879) (lf 774704906270769180) (lf 9076734934150581715000) (lf 8523341879)) (node (lf 6510321741) (lf 8265060173910305767468) (lf 6510321741) (lf 6510321741)) (node (lf 1112522164304265398) (lf 14228111444) (lf 1112522164304265398) (lf 1112522164304265398)))) (node (node (node (lf 4630618117) (lf 3391773) (lf 1130534357749841932) (lf 4630618117)) (node (lf 11068532865973856059428) (lf 1135001672419401772) (lf 8559928838321111941132) (lf 11068532865973856059428)) (node (lf 128107132035269) (lf 7084324430306089467934) (lf 128107132035269) (lf 128107132035269)) (node (lf 15638241477) (lf 7527136372163099492404) (lf 15638241477) (lf 15638241477))) (node (node (lf 112711552835717) (lf 3227975) (lf 936838892849070116) (lf 112711552835717)) (node (lf 93091568025196665124454420) (lf 918844288233209928) (lf 8560172033800502018062) (lf 93091568025196665124454420)) (node (lf 100949364644900102929432590) (lf 1008893186406088734) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 110016382146554406048989228) (lf 963870384271835190) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 10256632915856606773254) (lf 3457393) (lf 1098987168514752539) (lf 10256632915856606773254)) (node (lf 516123) (lf 1135030264486920288) (lf 9445624768634053771300) (lf 516123)) (node (lf 12618104422856248672326) (lf 1135023662652096552) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 17248952557) (lf 13422805064) (lf 17248952557) (lf 17248952557))) (node (node (lf 532509) (lf 878297595452440606) (lf 8781316786604770230280) (lf 532509)) (node (lf 17248559293) (lf 98966515908636) (lf 9076689904751377694788) (lf 17248559293)) (node (lf 14832738461) (lf 8855446056262632734764) (lf 14832738461) (lf 14832738461)) (node (lf 141304224719085) (lf 1135039055949430896) (lf 141304224719085) (lf 141304224719085)))) (node (node (node (lf 1543577607) (lf 3326245) (lf 1062934733740933134) (lf 1543577607)) (node (lf 8707709974640019669132) (lf 95668451393582) (lf 9076545758776975998988) (lf 8707709974640019669132)) (node (lf 44535388921925) (lf 95668115193886) (lf 44535388921925) (lf 44535388921925)) (node (lf 7986798663) (lf 1008905279020580916) (lf 7986798663) (lf 7986798663))) (node (node (lf 783713206178758790) (lf 3539279) (lf 936839992360697894) (lf 783713206178758790)) (node (lf 9002857884217955877012) (lf 1008918473160097859) (lf 9076870019049658892302) (lf 9002857884217955877012)) (node (lf 62128917192781) (lf 95662746484776) (lf 62128917192781) (lf 62128917192781)) (node (lf 9298240007368016167084) (lf 8265060184905422045248) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 100615985488007) (lf 3219847) (lf 1130533264412213352) (lf 100615985488007)) (node (lf 1466523) (lf 138546921832515) (lf 9445840941416167948324) (lf 1466523)) (node (lf 1761481) (lf 8264925065921484406828) (lf 1761481) (lf 1761481)) (node (lf 2007157) (lf 8855446073854818779212) (lf 2007157) (lf 2007157))) (node (node (lf 55528894341157) (lf 1080953531370700830) (lf 8707610875103090622472) (lf 55528894341157)) (node (lf 97926090784102505085681668) (lf 864776898818342940) (lf 8560226107782356140102) (lf 97926090784102505085681668)) (node (lf 123160269340830) (lf 7896026214343152943150) (lf 123160269340830) (lf 123160269340830)) (node (lf 70927023841393) (lf 1130485978969063432) (lf 70927023841393) (lf 70927023841393)))) (node (node (node (lf 11208417415) (lf 3506479) (lf 936833944576983060) (lf 11208417415)) (node (lf 16040452239) (lf 918834384642531382) (lf 8707908114877520871436) (lf 16040452239)) (node (lf 130306155323595) (lf 9297978755151535980574) (lf 130306155323595) (lf 130306155323595)) (node (lf 57731139051561) (lf 7379562420672666271798) (lf 57731139051561) (lf 57731139051561))) (node (node (lf 1225023080049508360) (lf 3391835) (lf 1062950677531951160) (lf 1225023080049508360)) (node (lf 105015777091751) (lf 131954482479182) (lf 7305793441184017317910) (lf 105015777091751)) (node (lf 1080987069898653896) (lf 12214255656) (lf 1080987069898653896) (lf 1080987069898653896)) (node (lf 110620845065368920025317422) (lf 8855446067257749012544) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 237595) (lf 878288799225069596) (lf 1130538762373087342) (lf 237595)) (node (lf 12953559213) (lf 954848888546983964) (lf 9076861025044543668262) (lf 12953559213)) (node (lf 1810643) (lf 7527136367765052981292) (lf 1810643) (lf 1810643)) (node (lf 9298262528114529304756) (lf 123153758814286) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 100617059360903) (lf 105564055535656) (lf 7674737322161552801800) (lf 100617059360903)) (node (lf 98531217785703672605851654) (lf 10469621788) (lf 8781695128555888640080) (lf 98531217785703672605851654)) (node (lf 942187) (lf 112161863598126) (lf 942187) (lf 942187)) (node (lf 141304157438144) (lf 1062934733338279944) (lf 141304157438144) (lf 141304157438144)))))) (node (node (node (node (node (lf 548869) (lf 3187075) (lf 1098963530357309448) (lf 548869)) (node (lf 1035923583015338118) (lf 112163272884264) (lf 9445624753240890982408) (lf 1035923583015338118)) (node (lf 1035937878814244998) (lf 9298113862040845713436) (lf 9076861048134287851600) (lf 1035937878814244998)) (node (lf 1925349) (lf 1080959575597367342) (lf 1925349) (lf 1925349))) (node (node (lf 2751537159) (lf 3473717) (lf 1130537656821645332) (lf 2751537159)) (node (lf 12953444525) (lf 13087719478) (lf 9445795892225754628108) (lf 12953444525)) (node (lf 121510062301381) (lf 8265006123018195828766) (lf 121510062301381) (lf 121510062301381)) (node (lf 13282128667113555558440) (lf 105565330604086) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 12013707411) (lf 3318163) (lf 1130538758749208632) (lf 12013707411)) (node (lf 100617327796375) (lf 138546787237955) (lf 8560226081394077073430) (lf 100617327796375)) (node (lf 16309199059) (lf 105558351282216) (lf 16309199059) (lf 16309199059)) (node (lf 131957436235950) (lf 9298239982621621616704) (lf 131957436235950) (lf 131957436235950))) (node (node (lf 1302683) (lf 878301993364799516) (lf 1153059509691744372) (lf 1302683)) (node (lf 16980091061) (lf 6420241642551826022428) (lf 7305793459875714990136) (lf 16980091061)) (node (lf 1827019) (lf 9298023798844391161900) (lf 1827019) (lf 1827019)) (node (lf 65428660084791) (lf 1032270) (lf 65428660084791) (lf 65428660084791)))) (node (node (node (lf 1597579) (lf 3391755) (lf 1130504670935449612) (lf 1597579)) (node (lf 3154468875) (lf 94568939372588) (lf 9076870015751124008968) (lf 3154468875)) (node (lf 114912455614661) (lf 819741997224230942) (lf 9445840980998586548332) (lf 114912455614661)) (node (lf 7852597349) (lf 9298239972726016966702) (lf 7852597349) (lf 7852597349))) (node (node (lf 1155085) (lf 3408193) (lf 1153059503383511062) (lf 1155085)) (node (lf 8929043885775664726162) (lf 1008911876090257472) (lf 8707601871202370748430) (lf 8929043885775664726162)) (node (lf 52232238784583) (lf 1008893184392675358) (lf 52232238784583) (lf 52232238784583)) (node (lf 1941613) (lf 963870381587415094) (lf 1941613) (lf 1941613))) (node (node (lf 14295408773) (lf 3342697) (lf 1107993270875504708) (lf 14295408773)) (node (lf 1405158271937331240) (lf 1135024762163740739) (lf 8560118002699601379364) (lf 1405158271937331240)) (node (lf 16443416787) (lf 1080976068271767592) (lf 16443416787) (lf 16443416787)) (node (lf 141303419363565) (lf 109959619133512) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 855771350710796430) (lf 10469531676) (lf 9445363544462503018504) (lf 855771350710796430)) (node (lf 12953575599) (lf 8264925057125391384604) (lf 9445777902016500924472) (lf 12953575599)) (node (lf 6241820701) (lf 1080958476085739564) (lf 6241820701) (lf 6241820701)) (node (lf 1040507) (lf 1080981566769725526) (lf 1040507) (lf 1040507)))) (node (node (node (lf 10000343173) (lf 3408159) (lf 738675560569667598) (lf 10000343173)) (node (lf 11611234445) (lf 918829986596020270) (lf 7305577262904345001996) (lf 11611234445)) (node (lf 15638077641) (lf 8855211861385427648542) (lf 15638077641) (lf 15638077641)) (node (lf 16443547845) (lf 900818886755680308) (lf 16443547845) (lf 16443547845))) (node (node (lf 918828892453707914) (lf 3408201) (lf 1130533259848810532) (lf 918828892453707914)) (node (lf 103916265447589) (lf 13422362691) (lf 8560226076996030562318) (lf 103916265447589)) (node (lf 62127843434573) (lf 10604232734) (lf 62127843434573) (lf 62127843434573)) (node (lf 139104127639757) (lf 131953610063926) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 10671546515) (lf 3277173) (lf 1044949473161969744) (lf 10671546515)) (node (lf 94905178124558540946620442) (lf 16107044931) (lf 9076734923155465437220) (lf 94905178124558540946620442)) (node (lf 14430134423) (lf 1135030259721961512) (lf 14430134423) (lf 14430134423)) (node (lf 17248952529) (lf 13690847308) (lf 17248952529) (lf 17248952529))) (node (node (lf 303139) (lf 864777994370547742) (lf 6125057697579801018376) (lf 303139)) (node (lf 614467) (lf 819740899323330588) (lf 9002947964452679057476) (lf 614467)) (node (lf 8523620447) (lf 138550008840236) (lf 8523620447) (lf 8523620447)) (node (lf 9445872513899808129212) (lf 138002668584987) (lf 9445872513899808129212) (lf 9445872513899808129212)))) (node (node (node (lf 4764852231) (lf 3326247) (lf 1130534357884059662) (lf 4764852231)) (node (lf 11142328850567594852390) (lf 918833285130903604) (lf 9002893890470824935436) (lf 11142328850567594852390)) (node (lf 44535388872717) (lf 810734799580200990) (lf 44535388872717) (lf 44535388872717)) (node (lf 15638257863) (lf 117659824472116) (lf 15638257863) (lf 15638257863))) (node (node (lf 783713206178758790) (lf 3424597) (lf 1130533259983028262) (lf 783713206178758790)) (node (lf 65424767508503) (lf 1135019264605519939) (lf 7674674278363839266836) (lf 65424767508503)) (node (lf 7583965257) (lf 98961281417256) (lf 7583965257) (lf 7583965257)) (node (lf 1957999) (lf 1008911876090347584) (lf 1957999) (lf 1957999))) (node (node (lf 10134659209) (lf 3473789) (lf 1130538761970434152) (lf 10134659209)) (node (lf 9224227824150015983770) (lf 7895918118056491204636) (lf 9076626837863919976486) (lf 9224227824150015983770)) (node (lf 123159665344712) (lf 8855247897879028072492) (lf 123159665344712) (lf 123159665344712)) (node (lf 13724904574675183108148) (lf 138552156323916) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 1026919682631049378) (lf 13087522846) (lf 7674674271766769500168) (lf 1026919682631049378)) (node (lf 125907840344261) (lf 918820091125661724) (lf 9445669823322025230406) (lf 125907840344261)) (node (lf 17248821471) (lf 7527136368864564609070) (lf 17248821471) (lf 17248821471)) (node (lf 70927023611969) (lf 1130494775062216712) (lf 70927023611969) (lf 70927023611969))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3318163) (lf 1153006725885853704) (lf 77978150488493595035746308)) (node (lf 22542605918217) (lf 116559171977256) (lf 9002947931467330224136) (lf 22542605918217)) (node (lf 44535120453701) (lf 8855446047466539712540) (lf 9076897076931306881104) (lf 44535120453701)) (node (lf 1925351) (lf 8265096203806836424750) (lf 1925351) (lf 1925351))) (node (node (lf 9740205152082650513412) (lf 3473719) (lf 1130494776001740822) (lf 9740205152082650513412)) (node (lf 12886327468) (lf 900825489529700416) (lf 9445840928222028414988) (lf 12886327468)) (node (lf 130306155323533) (lf 900806792127774750) (lf 130306155323533) (lf 130306155323533)) (node (lf 1080992019110461640) (lf 7822320307239519846454) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 46732801187861) (lf 3490145) (lf 936856480001851419) (lf 46732801187861)) (node (lf 7010591510958326464662) (lf 13087260750) (lf 9076861016248450646038) (lf 7010591510958326464662)) (node (lf 1744981) (lf 105561572507688) (lf 1744981) (lf 1744981)) (node (lf 70926084202605) (lf 1135012667670364224) (lf 70926084202605) (lf 70926084202605))) (node (node (lf 1946329101) (lf 918841536836894748) (lf 5460866824533992112136) (lf 1946329101)) (node (lf 1564735) (lf 7379472334386467536924) (lf 8560181064089500958776) (lf 1564735)) (node (lf 2056403) (lf 8265042159511796252716) (lf 2056403) (lf 2056403)) (node (lf 13798732086116386390102) (lf 8855446078252865290324) (lf 13798732086116386390102) (lf 13798732086116386390102)))) (node (node (node (lf 1089541) (lf 3277077) (lf 936833944040112140) (lf 1089541)) (node (lf 11745452171) (lf 1008913530458210348) (lf 9445840926023005159432) (lf 11745452171)) (node (lf 14027399367) (lf 86866653413406) (lf 9445840985396633059444) (lf 14027399367)) (node (lf 7315693637) (lf 7379517383576880857140) (lf 7315693637) (lf 7315693637))) (node (node (lf 5167620109) (lf 3195205) (lf 1130494776941264932) (lf 5167620109)) (node (lf 31339638464533) (lf 12886237248) (lf 9445471634152094990350) (lf 31339638464533)) (node (lf 61028197556295) (lf 86869874950174) (lf 61028197556295) (lf 61028197556295)) (node (lf 68726792478765) (lf 100064014483510) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 7822230220957683957892) (lf 3309933) (lf 936857584546742342) (lf 7822230220957683957892)) (node (lf 12953526453) (lf 1080987066810892384) (lf 7305793448880598712356) (lf 12953526453)) (node (lf 134704470204565) (lf 117653516173352) (lf 134704470204565) (lf 134704470204565)) (node (lf 16175194345) (lf 117661166649416) (lf 16175194345) (lf 16175194345))) (node (node (lf 8191210140077751713934) (lf 1135014318951071772) (lf 8707502788712033533960) (lf 8191210140077751713934)) (node (lf 12819226783) (lf 783712105525526556) (lf 9445804923614265196600) (lf 12819226783)) (node (lf 15101305037) (lf 8265096202707324796972) (lf 15101305037) (lf 15101305037)) (node (lf 2072701) (lf 9298240000213807661152) (lf 2072701) (lf 2072701)))) (node (node (node (lf 11074117765) (lf 3522847) (lf 882783600545136654) (lf 11074117765)) (node (lf 12684992677) (lf 963865983540813870) (lf 6789140486433576091660) (lf 12684992677)) (node (lf 8560226109437932765320) (lf 6715398556030482104350) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 7449944167) (lf 900818889976905780) (lf 7449944167) (lf 7449944167))) (node (node (lf 2080497675) (lf 3457357) (lf 1130537657895387172) (lf 2080497675)) (node (lf 134702591025301) (lf 109959619084355) (lf 8707908115977032499214) (lf 134702591025301)) (node (lf 5436465225) (lf 918828887084204072) (lf 5436465225) (lf 5436465225)) (node (lf 139104396091597) (lf 1135007170112225334) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 12282224791) (lf 3211639) (lf 1130534362313244752) (lf 12282224791)) (node (lf 1548443) (lf 131954482593904) (lf 9003056033251550101540) (lf 1548443)) (node (lf 16577650839) (lf 131949851967528) (lf 16577650839) (lf 16577650839)) (node (lf 7852679251) (lf 8855392030659290234956) (lf 7852679251) (lf 7852679251))) (node (node (lf 1351843) (lf 89620801503262) (lf 8707601867903835865096) (lf 1351843)) (node (lf 1663171) (lf 7527136358968959959068) (lf 9003056050843736145988) (lf 1663171)) (node (lf 6376054815) (lf 8264952088618760306734) (lf 6376054815) (lf 6376054815)) (node (lf 69826975227967) (lf 698134917183275016) (lf 69826975227967) (lf 69826975227967)))) (node (node (node (lf 9597689991) (lf 3440941) (lf 1153059502846640142) (lf 9597689991)) (node (lf 11745452199) (lf 1008905279020490804) (lf 9445624755439914237964) (lf 11745452199)) (node (lf 59928551661581) (lf 810734802801426462) (lf 59928551661581) (lf 59928551661581)) (node (lf 16040911015) (lf 9298167918430513791028) (lf 16040911015) (lf 16040911015))) (node (node (lf 122889) (lf 3359063) (lf 1130538757541249062) (lf 122889)) (node (lf 65424633159703) (lf 116553870327875) (lf 9076843000750429503508) (lf 65424633159703)) (node (lf 132505178579145) (lf 1135006070465789992) (lf 132505178579145) (lf 132505178579145)) (node (lf 69826572574767) (lf 105561572622400) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 1237129) (lf 3383707) (lf 1130537662727225452) (lf 1237129)) (node (lf 4094074925) (lf 9297870667660967264284) (lf 8781587019075087368230) (lf 4094074925)) (node (lf 761883) (lf 7084369473998944649260) (lf 761883) (lf 761883)) (node (lf 139104664461525) (lf 1008923970718318670) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 1368103) (lf 89620801896478) (lf 9445561702846107680776) (lf 1368103)) (node (lf 7822338331541218279556) (lf 8855355975473992138780) (lf 9445777909713082318918) (lf 7822338331541218279556)) (node (lf 17248821457) (lf 105564793733166) (lf 17248821457) (lf 17248821457)) (node (lf 70926084087873) (lf 1130511267736879112) (lf 70926084087873) (lf 70926084087873))))) (node (node (node (node (lf 1335429) (lf 3482023) (lf 1130484879725854732) (lf 1335429)) (node (lf 57727112241161) (lf 131952334995496) (lf 8781695088973470040072) (lf 57727112241161)) (node (lf 44535120453641) (lf 131951865233436) (lf 9003083092232709718120) (lf 44535120453641)) (node (lf 1990891) (lf 8855401021365870575662) (lf 1990891) (lf 1990891))) (node (node (lf 1006739467) (lf 3359035) (lf 1130517865746268182) (lf 1006739467)) (node (lf 16107700396) (lf 918841539252813888) (lf 9076473702282449567758) (lf 16107700396)) (node (lf 8707854109071898132676) (lf 7822338308443889827870) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 131957033582792) (lf 900819989488533558) (lf 131957033582792) (lf 131957033582792))) (node (node (lf 10537312403) (lf 3228003) (lf 1044942876092203076) (lf 10537312403)) (node (lf 9076653869361651826838) (lf 14228676692) (lf 7674593222366639472676) (lf 9076653869361651826838)) (node (lf 64327135043605) (lf 1008916274136809512) (lf 64327135043605) (lf 64327135043605)) (node (lf 70926084186217) (lf 9298077857433082495048) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 990878240020267148) (lf 963856087936163868) (lf 7231754255613330292744) (lf 990878240020267148)) (node (lf 8523358271) (lf 8264916049926136627228) (lf 8707800052675719594040) (lf 8523358271)) (node (lf 9224371956932425629850) (lf 918828887218683948) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 135805928259798) (lf 9298239993616737894484) (lf 135805928259798) (lf 135805928259798)))) (node (node (node (lf 4630585349) (lf 3211543) (lf 1062934733606715404) (lf 4630585349)) (node (lf 59926403964965) (lf 11543273516) (lf 7231763265011608305676) (lf 59926403964965)) (node (lf 13490512009) (lf 86869874638878) (lf 13490512009) (lf 13490512009)) (node (lf 6778560549) (lf 100067638165556) (lf 6778560549) (lf 6778560549))) (node (node (lf 112710479093899) (lf 3342661) (lf 1130511269615927332) (lf 112710479093899)) (node (lf 93089501971846011145191444) (lf 105564056043584) (lf 8560117990604973473806) (lf 93089501971846011145191444)) (node (lf 100948774286038799349235726) (lf 8855446048566051340318) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 68726792233005) (lf 9298113876334496874550) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 47830836371463) (lf 3342703) (lf 1062958374113345606) (lf 47830836371463)) (node (lf 499739) (lf 15033983072) (lf 8560181053094384680996) (lf 499739)) (node (lf 65426781003799) (lf 1008922871206674472) (lf 65426781003799) (lf 65426781003799)) (node (lf 141303419347177) (lf 9298239987019668127816) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 532511) (lf 89620801191966) (lf 9445372551661757775880) (lf 532511)) (node (lf 12953575609) (lf 810733700068573212) (lf 7674737355146901635140) (lf 12953575609)) (node (lf 16980353237) (lf 8855401020266358947884) (lf 16980353237) (lf 16980353237)) (node (lf 114852675792889672658288700) (lf 1135030259856408672) (lf 114852675792889672658288700) (lf 114852675792889672658288700)))) (node (node (node (lf 13221798021) (lf 3227941) (lf 1130517865209397262) (lf 13221798021)) (node (lf 15906218125) (lf 11677491246) (lf 9076536751577721241612) (lf 15906218125)) (node (lf 13758980235) (lf 7895990176750040891422) (lf 13758980235) (lf 13758980235)) (node (lf 7986864231) (lf 9298077846437966217268) (lf 7986864231) (lf 7986864231))) (node (node (lf 43433863667727) (lf 3408207) (lf 1130504672680280102) (lf 43433863667727)) (node (lf 9002857885867424759972) (lf 112163272900684) (lf 9076861011850404134926) (lf 9002857885867424759972)) (node (lf 53331750395977) (lf 819750793317302312) (lf 53331750395977) (lf 53331750395977)) (node (lf 139104127590573) (lf 109964048269376) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 14429905047) (lf 3342711) (lf 1153035862406725659) (lf 14429905047)) (node (lf 1564827) (lf 1335422) (lf 9076870031144286797860) (lf 1564827)) (node (lf 14430150857) (lf 6715398563727063498796) (lf 14430150857) (lf 14430150857)) (node (lf 16443662515) (lf 8855401037858544992332) (lf 16443662515) (lf 16443662515))) (node (node (lf 1351717) (lf 963857187447791646) (lf 7305658325498614562824) (lf 1351717)) (node (lf 55531042086981) (lf 8855301932278463594524) (lf 9076897070334237114436) (lf 55531042086981)) (node (lf 15101321431) (lf 7527091332868290822190) (lf 15101321431) (lf 15101321431)) (node (lf 115457138711704186097745982) (lf 698139315229851656) (lf 115457138711704186097745982) (lf 115457138711704186097745982)))) (node (node (node (lf 10134610055) (lf 3359023) (lf 1130504671472320532) (lf 10134610055)) (node (lf 11745419407) (lf 13087703092) (lf 9002947933666353479692) (lf 11745419407)) (node (lf 100344827939109294114947084) (lf 7896026205547059920926) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 9076870068535266164902) (lf 138550545711156) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 5435924489) (lf 3490135) (lf 1130517868027969592) (lf 5435924489)) (node (lf 93696104730988573316399126) (lf 123151745400899) (lf 7674584207470803320854) (lf 93696104730988573316399126)) (node (lf 131955422757064) (lf 963870381587218472) (lf 131955422757064) (lf 131955422757064)) (node (lf 69826438094895) (lf 954868682575216704) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 1515669) (lf 3506559) (lf 1130538762238869612) (lf 1515669)) (node (lf 8389107757) (lf 864776894657396764) (lf 9003056034351061729318) (lf 8389107757)) (node (lf 680011) (lf 100067101294636) (lf 680011) (lf 680011)) (node (lf 1135041812513980596) (lf 1080987063388209230) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 88859811084653856798556166) (lf 94568939094056) (lf 8707745983091911983112) (lf 88859811084653856798556166)) (node (lf 1630279) (lf 954848888547295260) (lf 9076897071433748742214) (lf 1630279)) (node (lf 942181) (lf 109962840309806) (lf 942181) (lf 942181)) (node (lf 141303419248833) (lf 1130517864806744072) (lf 141303419248833) (lf 141303419248833))))) (node (node (node (node (lf 1335431) (lf 3178761) (lf 747674506507804684) (lf 1335431)) (node (lf 57728185999369) (lf 10939777064) (lf 8781713103371979554824) (lf 57728185999369)) (node (lf 57729259970569) (lf 10470015004) (lf 9076870070726705397868) (lf 57729259970569)) (node (lf 1990819) (lf 123156980039726) (lf 1990819) (lf 1990819))) (node (node (lf 13624254603) (lf 3506491) (lf 1130533258909286422) (lf 13624254603)) (node (lf 12148170899) (lf 954870336271843392) (lf 7231862345302922264590) (lf 12148170899)) (node (lf 8707854107422429315212) (lf 112160789856286) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 7449960491) (lf 8265060179407863906358) (lf 7449960491) (lf 7449960491))) (node (node (lf 10537312389) (lf 3211625) (lf 1130534361507938372) (lf 10537312389)) (node (lf 31339772813353) (lf 1080981565829988419) (lf 9002758795676143108132) (lf 31339772813353)) (node (lf 12544308434414017740820) (lf 109959619084328) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 13577380161132323242064) (lf 1008916274136858696) (lf 13577380161132323242064) (lf 13577380161132323242064))) (node (node (lf 1302559) (lf 1080953531236483100) (lf 8707493781512778776584) (lf 1302559)) (node (lf 4228243487) (lf 6641611578635998052380) (lf 9445669815625443835960) (lf 4228243487)) (node (lf 8389402717) (lf 112161729380396) (lf 8389402717) (lf 8389402717)) (node (lf 135805122822326) (lf 1135023662786642004) (lf 135805122822326) (lf 135805122822326)))) (node (node (node (lf 2483200005) (lf 3440925) (lf 1098955282677194764) (lf 2483200005)) (node (lf 11068532857727317475340) (lf 1135014320024813612) (lf 8707502790911056789516) (lf 11068532857727317475340)) (node (lf 114912455598217) (lf 7527046288075924013086) (lf 114912455598217) (lf 114912455598217)) (node (lf 15638241445) (lf 864790089736650804) (lf 15638241445) (lf 15638241445))) (node (node (lf 112711552966797) (lf 3260743) (lf 1130517866685792292) (lf 112711552966797)) (node (lf 93091568025198314593222676) (lf 109956397858883) (lf 8707745986390446866446) (lf 93091568025198314593222676)) (node (lf 100949364644899552838074382) (lf 131951999451166) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 110016824881924623630434348) (lf 8855446061760190873654) (lf 110016824881924623630434348) (lf 110016824881924623630434348))) (node (node (lf 10256777031044682629126) (lf 3482023) (lf 1130537660177088582) (lf 10256777031044682629126)) (node (lf 417835) (lf 123156242088032) (lf 8560226089090658467876) (lf 417835)) (node (lf 12617996332616565440534) (lf 1008923970718318632) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 16175177937) (lf 954875276826361932) (lf 16175177937) (lf 16175177937))) (node (node (lf 794653) (lf 810734798842003486) (lf 9002677715489687502856) (lf 794653)) (node (lf 17248559289) (lf 810733703289798684) (lf 9445624786226239815748) (lf 17248559289)) (node (lf 16980353181) (lf 123156845821996) (lf 16980353181) (lf 16980353181)) (node (lf 141304224719037) (lf 16912466044) (lf 141304224719037) (lf 141304224719037)))) (node (node (node (lf 2617319431) (lf 3162407) (lf 1130533258372415502) (lf 2617319431)) (node (lf 1433647) (lf 107214061682734) (lf 7674674273965792755724) (lf 1433647)) (node (lf 59928551710789) (lf 9297942726354516951070) (lf 59928551710789) (lf 59928551710789)) (node (lf 7986798631) (lf 1080962874132250676) (lf 7986798631) (lf 7986798631))) (node (node (lf 86871016292486) (lf 3244369) (lf 1130517866820010022) (lf 86871016292486)) (node (lf 9002857885867424645268) (lf 1080976073842098252) (lf 9445804900524521013262) (lf 9002857885867424645268)) (node (lf 6510223437) (lf 1008901980485435432) (lf 6510223437) (lf 6510223437)) (node (lf 8855504637150434525356) (lf 112163071557696) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 118208171532423) (lf 3375485) (lf 1130534363923857512) (lf 118208171532423)) (node (lf 2056371) (lf 6346391615862070296604) (lf 7674674288259443916838) (lf 2056371)) (node (lf 15101239497) (lf 95669054717996) (lf 15101239497) (lf 15101239497)) (node (lf 68727329415253) (lf 123158993305676) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 88255274378863047984037892) (lf 1080950779504255006) (lf 9002758780282980319240) (lf 88255274378863047984037892)) (node (lf 97926681079912863791333380) (lf 900805692616146972) (lf 8707800060372300988486) (lf 97926681079912863791333380)) (node (lf 1843297) (lf 8264961095818015064110) (lf 1843297) (lf 1843297)) (node (lf 70927023841377) (lf 738675560167014408) (lf 70927023841377) (lf 70927023841377)))) (node (node (node (lf 13355901063) (lf 3522863) (lf 1130517865612050452) (lf 13355901063)) (node (lf 96218744414351) (lf 1008906383028650038) (lf 9003056020057410568204) (lf 96218744414351)) (node (lf 114912724082829) (lf 819742002056183838) (lf 114912724082829) (lf 114912724082829)) (node (lf 62129453998121) (lf 7527136373262611120182) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 1204243) (lf 3440987) (lf 1130533261190987832) (lf 1204243)) (node (lf 135802505339063) (lf 1335374) (lf 7674728322658879438870) (lf 135802505339063)) (node (lf 5839167571) (lf 1135007169977434152) (lf 5839167571) (lf 5839167571)) (node (lf 131957436268774) (lf 123158187999296) (lf 131957436268774) (lf 131957436268774))) (node (node (lf 253979) (lf 89620666974236) (lf 1153059509289091182) (lf 253979)) (node (lf 12953559197) (lf 1008892084880736284) (lf 9445795906519405789222) (lf 12953559197)) (node (lf 1810635) (lf 7822284272944942678060) (lf 1810635) (lf 1810635)) (node (lf 1135041811574325428) (lf 16107044942) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 127005875364007) (lf 109955994943523) (lf 8560181037701221892104) (lf 127005875364007)) (node (lf 98531217821732469624815622) (lf 1134992876326469660) (lf 9003056057440805912656) (lf 98531217821732469624815622)) (node (lf 876611) (lf 9298077843139431333934) (lf 876611) (lf 876611)) (node (lf 1157563658807279808) (lf 1130533257969762312) (lf 1157563658807279808) (lf 1157563658807279808)))))))
set_option maxRecDepth 524288 in
private def p38386 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x84c0fb9595aa72023aac9c65500d207e2ac8c3cd0805563e0e4810105c607e40a1958d90c6562e49a883885bf01ec20342db85be0d2c16d54a78102529aac4c54b08051e3e301878f122a25744a75587ab0e1fb43f38d54ab0f351c3f08d48ab0b1944313874d0d0224744ad894d0f211dfe0e7804f03c91de63b08c048dcb1dfc30487788dc31b9430386e0ab071fc42f855818f4a16a405884790d6e0904abfc96710e324fc4384875915621d2abec6530d0d55ee48e895b2af3217c45c81f701aa5512abbc22504d555d632581ecaae71bb426a8812aae3026c060556f8c8e1ddaab6c18f182d55ae1d5830eaacf1354ab355699196258c46b556781aa1bc49644f4389aa13a42708f42a8b709ac3d3945aa6d7194c32a936a83bf071c01d823903bd559604d80e0aac7026c06e5561813603123cfc58906cd1e6e3cd86110f3d06b60c3857b0359082e339820aaabf0384116809b04b922864bc834711562282aaec2f52ab725cc446c959111955663358798835b03840d6419b830a066aaabc3a70e0155560e19553837e2f62aa8c09b0185553e0c581850185553648f894392ba250aaa5c09b01bd552617281f8aa8f007c31055458cc2550e1e283fcaa8303ec93c553f878a01b41ff4947926a251aa9ec29d06cd49c607d80f524e146b607991acaa7707443378620aa731c1c40f45478212151c2865537869e165aa9ac707123954ce21084151fe554c688282af210d54be28c952d92ca239e4ac88e6aa570f2c221952980960fca3acc6210f561d642cb5527981e06c465b55258cc61a42a91c393076954861e183deaa3f0f141fd551d92b622e2a8dc5830b2a1262a8cc2e519e1545e0e381de8f6b1e943da55138f56544aa8ac3c30c52106c1ef55138eaa165aa88c2af0c5600fc0f0550f839201a417181f72a1b0c9442f895b1121542e3b987c4819706ac1d78704818f031c00980caa8c70eb4a3155098ede1dac310447986ee1adc3dc41ab830e06aa23ac4750ada11e2a26c5a90d625132a83c815109154167d687dd1f69540ea818f031dfa1f747805503aa063ec43f08faeaa071f943f58fb68f8f16ec3e355018f521f143e387530c821882a7fc1cf0092192416681eaa9fb01541f7480b801e202c404447f813e11fc06254fba8862422a7cc63d07d953de31581de90630744418485d879a2172418c3010411203e42d8111101e20c2a7ac54b081153ce0e88669040d53c618694d2a9df193c3898688a9db1e4c2fb8686a9d70a941b3489390aa224aa74c2b32689539e3e587131f755396a1c8bf101622e6a44ac935112953461e694d0a9c70f2c0e78057005914162828596a9c30b0c16883668923190c24883eca9bf2574416493192b624c24a4c80f1291537683390630b2d536e42a891ea9b3192c02b83f0a9af241c45a54d58e8a0a5242ac95d10a9534e3a9879ca9a315342178404886310c4a67c667299521762a6842f08112046408885c9067204441940a58316029213ac27504de0d9aa66c3cd0809532e1e68406a98b0f34a6254c9896e205c425545987022f9246cd45911b1531e35086fea98b19d420354c383a2082a420c5b3108153061c4819891ab23544b78908a97f046c093802c833316e40cc54bd879a102aa5dc3cd297319d420554a1830a5282a5bc1d10cea082aa4fc185293d52d64b788d4905f24d441754b387be529435c492b92a224aaa58c5b10b662fcaa57c7530ee9222e2d784989037206c44554ad8b620e1ca55c7a90f8d52a64ae88aea94f19d410454a59256254445848ef92de23ba440c88111dd205e40b88d890db258c43654a389de126247bc91111ed205640a88f2a92f0614a4b54a18b7a527e1bf819aa87716f4a1d549d8c0650f6a1e88aca92f16fca4b549b915e257448f5499830e062c06f5497871a066aa4ac6a10db9524ea42871ea92322144ac8964a91f19ac37f496d92da22064b788808d3318143cc46978d2e181434c548d8c22185c37f548b8c0a181c37f54898dda5204a43c721290b25b44b78938927b205c49e546986ea51a2647c1b1191d520ea21895ea9031e9c2e886ed0fa151fe18c947d86b60a12a3dc0bb033551e60e981d506cd51de3d4838b0db21f22a3ac06f012a004c06f483d92c620f2a39c81d0769364e1b6836b1b2551c606d81aca8df229c441c963110551b61e783d10b2d51ae3a98778a89713fc2a04723a8961c8a649cf2501a6324aa34c5ab0d661ee24b0c22b07060d9a40ed449114d204e3d283770d661c7c49c893b103a204c46a89610f7215a4a1f5467870a51960909434a8c7061c0a781aaa8c3191c1f9545f90a61c1e4ad885e8e0b1c14307870681c7038c00d80e4a8bb25e4489c3b51153206c454487f903621fa403c8071226180aa2dd4570fad516649f8974a8af25d443dc93f10f5515676b81b71921514e135893910ef25bc43b5451820a00b2a27c1870359513638f87b9289724eca24c96312c1511e03780de908b25bc422544592ee2136488884ca88725bc4b6544192da25d440e881712be23643dc943f8ada12eaa1ec95b122550ee0c280bf10830e240cd45c98b8a1724655481990322102a1cc0ad015e367aa1bc6170c0e0e342df943503321f24090877a833306140918198a86b06140cc5431a86250ce7b284c51efd50c626884dd1e8d) (ReplayFast.packedGroup 6 0x3bc07a92a324a2084c992933500c253cc3ad554984e20d9aa59d4b3268153ce31186652c221a549a08441296718bc998549da66a579c03080870be6023ca4e8825262e228cac994f2a93b0184047881f12b655e4951962b0136578a32bc1c92a9110d695180e924a1021e04395e285f71a6c35e408785f6021a17fc69b29390bee33384350cae1a5c397934285930bec17f8246810f5654b12931704264c94044808701de4a8c16493350eb74d1c3ad817125ed1d6e33083c503920bbc29d95ab118222fc483893510ca20e40fd814504be067cab142c9a66a084c99281712c224d043328213264a42fc85e92f72be20b241dd83b72aca09c43ad42c9ac224d04332809b0cc20f141099325217e42f4198817725ca0404aef827b04fa09c49a1869b2c4e0a5c385874326920b243adc3670eb61e62164c3850592031c060934508b601443d894b32661589e332828912c21a5c3ad855d0f39577eab1819f2bbe56baaf8c09b217e42f417082fb05fe091caf883bb06ce09c407055f18cca19841e281c9051e097c0fd886110ce2574451891511861d2caf883feabef5884103465788564cc41e183cd086a53d4acf84090d2a1a5c9a393450a6618e43a186570e9a4d049a4869b0f962b0c3c75595ab2a017c02d9631262d578e07a9250ab2b589c99a95f72bc64d1cb1293172b2a58cc97b55958cbe0724177959503f158ce33383cd2c6557de33383cd006e57dab19c4352b3158c6951962f84ee53cab16c6130c2a00b2b13c0612bc64d1cb1293172c4e4bdc0c995e3268e0184b1293170cba03bc07a92a324a2026c047962b8392208c483886503ee58a612f80e0ac4f0f1417795ab2bda574eae988c0ac4b53ccb10c2772b8d578e33295fd2bc5582601180150181580e24a83f0abc7578cb1044938926120c2cb55ef8c7a5822af1d5ef262e017c9a095e7011e208caf1890705c2580aaacd5591171588e28b9344abdf57bcb10d33529eb0f34332843529e957be0e8866500c2081caf795e7011d57be03088251146564e46195932bde4d0c32c9542ac3f09c412480a1046558761e584410a521a5c3bd94f90eea1d0c1c387c6ac37110434a56198eae0d9ab0bc8a312ad58564ae89150c05584e3788fba92ab241c4aa56118c721994afd560f83a208224a4c949116925364ad894c8857199c215863d0d2957ce3a69345217e110429486972be61dd4a7c874305921f1aaeac7cb1e791d2e304874b0d22180c39795d4ac1b1cec33386390d21582e0e4805f2a93197caa4560988561a3ab03c303041158161e1803707c11a863508702ac072194af656018f96354aaffc6692bfb18e4afdc73b0d2157961e595e4abf31cbc34b55f7a66210ac20355f58392197c17781f8abe71d2c3a693450c761deaaf8c5330f2d57beac98277268612cc95155e580aa5792af6c1c90cc207e2af5c669106157a60dd8c32abcf00bc01b803325ca4cc429583cb0c7a579622083f2abc7199433081c9078a208441288232bc6257445189070e5e245446188652686579434d874b0c0557961e281c90cc207e41ff82e10a661e72af1c66103920f144108825104625744518907122a230c43283ff03ee14cc12f879d0c2e1d2c38186032bab1a6c9a1559384f253ca9b5c279040d1aae355936b2b26472c039931702f24c9410a95bb268a01cc98b807125ee576c0ba92e4ab2703bc20c92a300f64cd29b5c0592b26472c03a807300de4cd498b936b25465754abc895b123a1a1aac9d34100b203bc951807900f601dc98b936b266a085cac9895b123a1a14385870d2686578613e8704ab270f140e492f710be22e4ac995b707fe0b849a395df8a661e6aabcc1c92af157764928686ab6b56d443355db85c60acca86959cabb3004401086470a520fcaaacc95b103e023a355d34100b24cc4aac91cb006e107c07792a300f201ec03b931726d64cd497b82172b4e1aaa123c255048e0d9aac6d4a911755566ac69558abaf228c461558da6620104972805900e601d49b5807125ee4c5c001806f25460684ac68173264956360e482e3042a04f4ac681f8aab34cc403a933500de4a8c039931700e24bdc9b5934100b25564aeac21502f24c92ae9c90710c9570e46095c30d0155ee2c38496aab30724208957b0d57072420883c30d0a1c2c38693432ab22184433895d1146245445788c307be0ffcad586ab0a664d1c301866b0e961e5aaacc1c903f256dc0fb82e1268e097c33595592ba3185c38055cf84ae031422d8495266200dc1ef55cd8022006c31293410c52095c99884950189572e3128686ab9301dcae3c0ef25455716ae08686ab87241c49255c1aa3a24720c9c03325ca041401b9331079656c401790bf217a03bc951809b005a07540e9819306ce069413d9562832709540c99570ab7f1b7430b8774aa53552c951442d879a10b4a9454c581025312aded5ab2b5b56b40a155bb8c8e14a4a95546187965182adcc05d0286000c04755b785de5672adac8a3124e1a0aad9c40d08521a1c3149330ab6300d40189250ab5f0f141ff813f2b5b562c45f55ab8cba14ec1ff55a9aafa0184ad3c9252b4b023cad1c90710450c5e338807508110c5618a8353062d56860229560ab3f18ec34a5511838e5442acec1c92b25566e0e482e5042a07e4a9a8688ab33153420455978392)) (q (ReplayFast.packedGroup 6 0xc0403e8831040619bc13b9343254612cc699419383264d1c99a8003239601841e295ab1172256c40f88b5811e00cc3c8c17725c9064e99a800303260c143cd430d84f2082a0c9d33500064bdc0c99317061a1a860e491cb00c2021c32983c5011e00bc01b80332b624cc4972852b2b2a247c48e895d12b622bc42f95792b9207dc95185f984be5592186c0871046241c432959d05c21e6a0c9c3030f35000e1869317264a472c0308003104617e4483934710ca195a001d325061a4c5c00192f723960184043865303261a8403b88ad2546256cabc46a1a39601841e28193011e0044ae495b08bf307240438653078a209441188a3120e230c493886507fa07dc12f95cb0d124d0438586f1268619ac3504003a39601840438653078a22d417180a9005e000cad8886110ce218c4ae88a3126a22bc46188392b920ff409e819f01a654a2186d325239601840438653078a0c3429983ff118222e4483895b124a207caf993472afa17e4af3430da3960184b0392f700fa0c349a395e503a2021c32983c51186249c4ab83fd2b9e55f43448207040617dc33782e12bae1e42b03d5f3268e14ec6a055f383a2472c03083c50ce657cc4518825011e00bc01b80332b624cc4972852b2b2a247c48e895d12b622bc45c95c92b9e081aaf9c67303a2021c32988c3124e573c1038079254658949a195cb0d124d0438586a0abcf4bdc03e8192abcb228c412819380c2064a186c30d0f35575e3769342841701f40e8830d0415573e13b8279254658949a155c9a396021c00d95cd2b9e1aaaacac3cb010e194cabe95cb0c4656549a054ed924e255ca7654e983a253a20c9c193011d102e33883cd081552e602c805f29724c5aad6c07f080953ce02f94f303a24c5a205c0810815563e2bc88f391e6256447f54f380be017498b92f729d30c04a53546b8c4e55f2413c6732c0d026625d809911ae258c413543d8066023a9a4c7b11f714cfea4d957ca17f1944ad94f2990ce180c451891a926f01fcb19482d879a01fc2a884088e0701a4ac74407879a101a043c82d267e199c043840d079a1c0c203c075080d1c0e8e5882d0e0620b4043840d299e4cfa48bc72f0d2520b648b91cb02f220b448b91cb00e64c5c03892f7264a0b8c99a882d122e472c03993170cc2072403792a300b2021c206933f0d2e1c2c397873b26864d04131869b03f624dca794917905a016499a8087081a4cfc20993312bb2225c9a292e5287a19a43329317268e3ca448b93249e530acc794492992ba24a285ec6330a2e1d9a794c21305ca543432b482da66a20b404389172662104c0bc91ca922f4cfc043840d0d2e1cbc9a1873b26821a6c32c874326921c2c1e290bf079618f434a86110cd21994b0e9317268e4d140e487cb2be618b43c7860307f2245c37c893392a224ca416d3351e524c94043840d267e42fc41691cb0d2e1d0c397873b26924d04a3586650d2a567c9a287b102ea4b9416d95d70566399485e8e76a8d705bc9a49343268e1f2c992931705ca0c54766482da66a021c99f84132662225c41695c6926f219c4518936912f18f444b482da66a3ca498b933f010e104c998863d264a084caf3806d081a4b94a1e86150cca4d1c32b886112ba20b4af183cb00a2026c1f9802d0a1e14a407f94e9022950f699a933f010e104c998863d081a1a52794d33f0cd2021c206962f0d2a4a8c31e93310826472c04a804501d6494244bc52b2bc90b264b78897068d021e0438f29059142f62db87c09e5301d48e5870380f6571a164c087267e1c0c0bc933f0592021a48ac60f0d211d2e3a987968593472cae4933508724c5c8e5870300b2004404192f7078a579c0bb92e5020203d492882c9268e14ecad582ef2b590b260bb92e5020219840e483c50cca0b243a585330ab2156c2ae95af0d2a06e4aeb8f288e971994a69879d268a182434a869108821cec99893410a2e18cc3a5943d07c10b2633292e50cc207241e290bf217a0b84196832b059255c4ab08297051e06342de873b04be50d49a081fb071a2184433895d1146245441688c302260ffc287853328d61e5c9a2862d0e95588e0cf80e2abaf18f431d9623266110e621c91ca8e074cd4381807300e201bc951805901221a5c98b932525ee0b8c0ba92e503421cbc080813d268620ecaeb96248e074cd48e5932500b258ac03e8077262e4a8caf3866104260f14acb808f04be098c41288232686228c483872f0cc6230c43283ff0cae57b4299934705c21c0c30b879cac57579c992805925ee22d421c9316ac4f033c00756258cb212ccaa155bdab8e472aa9cc53b05ce56f2497c7b11e7522d6109808f2a7202a221cc0792b8d02a617195ec810f4cfc04391cb08724cfc04391cb266a113405483df82de4bda054c095008e4b94080804524a2012c998802f00d60f1434b870b01d64a8c39d872f2c5e4d049a1931708de18bc34d81c907be22d4456890712b624bc40286bd0152003a21cc3cd0cce10e4203561783a2529ab08c7932c2e219ab01c3cb07e552ce2dc8196906b011404a475b92b620d2043d33f010e52cc3ad55f185ce1e4aa59c6670c4657ec21594b2abbf0b8c0fc5595892a0fd2ac9c3cb00a2580a2fcc5f90bee17cc29d95ab05ce255646089550f2553ce25986fca93b0b3c296877a8eb7021ca4e9625262e) (q (ReplayFast.packedGroup 6 0x3aa6cc7bd0c8256faa69c6170db95346330806d0956550aa59c185296552e63369590a96f019cb1254b180da57b216fc3cd05bd529e0e7957483bf18c40ef454787a2151aa3bc06d2a891f1e3d487c6a6d7086ca885347879653f29a2c07f29a112461e58490a6870f2ca7c483180fa20c242ec07f10b921060c28840a68316bca58410b8312042a119c1d30465081e0e88206840b07441024459879e11620cac1850329065e0c28196833b06140ce41ed839e07b20f5c1cf03d5079e0e781e683d3073c0f4420383a2080a1f7c3cb07dd0fd61e583f48f8b1ea43e247c38f521f0a3e0c7a90f8110261e68408854f0754153450d87a214320f2c1cf03c906a60c381a8835f061c0d741a7830e069a3e4c7a90f910fc61e583f087db0f2c1f6482d8ce220b299ac07d2bd5064e0e98192a64b01e4b175317810252da97bc3cb29b14a8e2dd9476880b122c1f843fb805a184c10342098026039613b80e0810f194c1e295c507f5000e2029335041201b498b80870006019c951807104ee0744072814f04051e460a3802c880b1e441e68003010e01c42a684048f2310dc00141f98caa07243c881f8a5cb01cc0e88277040d021e9928003010e01cc97b806b25ca4cd2992c003010e01cc10492e58cea20e621b94ca810f20e4043489f8e1a1a02448c579068e227c481485f80ea025241cc1790005021e97b9317264a0b8c04382152b3a218c49a883910be256c448806900060c9c0ba92e5020206dc09e53318cda532a18bc437079a152c18b52518c86564a44fc911113d472e03983f290cf228c433440b842a102a104c00302ea082285fc45709392bc639e825c92bb19ac3cb4927aa6a1a12104c00302f2082245ac0a301c1082699292e5010e4cd40018209081a104499895bb268a05bc97b88b5262e23ce10a95da916b000c457c04b07bf01cc04a4209800608241ef48278af223cc2a04809842a195c3c8d5350d0d10d600980e084134c949729335000604043c89347086a4c5c0398208886b021c10a843484134cd433982088f230f14a9c420983a2082410382e104ee573c95188bf034224d441c813c8d5757043424435810e000c20595db10ce4d1445195bb124e4cc4314957c880716342a94003810e472c001821f264a100c03094f32669100e00191cb010e085c98b84030102074433a95f68807021c8e58003042e4c5c0e8821f264a1aac04393350ca60f148e58419080614cc1ff88bb12ba22bc21a91cb010e000c99a8653078a1064201853307fe22fc49a8839042e4c5cae3853303a209dc10182e12c46051221ac0872396000c10b8435262d1aae97b830100fa080c13b95bc886b004403c95c90869100e20180872396000c10b931700fa074410f932506025884101440388064bda21cc1d10412081c17c82748807472c0438003043e4c943c880872396000c10b93170872472c0808033010e4cd420c8653078a000c10b931703a2087c99283f3268e56ac29d88bb117e56bc4ae8935101220e40a182e10412080c337827726864a8c2598af12c4d0fce0e888268007472c0438003081a107c20c9331266a0f2c1f9805900be017498b92f70cea56621f9d1cb010e000c20f93310796106499a840d0d5614ac02a83f30c46183430286430c8e4d049a284030a66152c2a6934725ee194445a874d0f26254c49a88631246567434193170e1a02049b593428d57472c0438003083e4cc420c9335081a1aac2a683cb2b591aae8e592e5010e000c20c9335081a4bdc08086ab0a66152c9a388b5028620e449a88632b3a531498b46ab810e472c0018419266a107c998840d217e01ecaec92a3268a189c35550bf810e472c0018419266a103420f9331079610124abc6712b111aae35580e90c86564c92848e592c62392084d5130b2e0424286483b84ee5592186c0812975082eae887968007472c0438003041614cc2a5854d268e4bdc45a830d1146209441d95b8916b0b841779617262d0c3632894ec8417000c8e5820b29e60c32411c1c904c607da186c30d25ee05c410546a18a2e0f861e183e0861b082c8e588b50006021c41288231146241c4938865061a4c5c32a95b72b3a4d1c170867129a64d141fec6270d0d0c3641288a3124e082c00183cd010e074404086750812529c18186a08417000c1e691cb2972021c992820b268e1944001830d0cea4c5c32b88671146249cad98d1a8417472c1fe805f00ba016c98b92f7254609dc10543fd800619c4186c30d00060f348e58087011e00dc01995b126624b94214852b29fa102424a95cd0d550c3600183cd2396021c412830d1146016402f805d00b6249c98b92f7254619d413b840904161a82186c003079a021c41288231146241c493886507fa01fc18693470ca2195cad993170cea1022186c0870ce220b4ad9864f0caa4d0c1869316917307240fc43fd9046241c43288251146249c00183cd010e4bdc2059317010219d41fe84090d4342fc9a3440b83921954aef43fd8816000e8e58087266a0f143298061000614cc1ff88c1120e2494abe86270c524d14998852907fa578a0c9c6a52c3d000e99a8003262e064c35043fd80a256520c9c003262e072499a91cb00c2021c32983c5104a208c45189071186249c43283fd0d1207dc385825f0de21c149a14003a66a000c0c992f703a2) (ReplayFast.packedGroup 6 0x18d4106848d282a18f44078405250956660759284a8d31c2c340533387ce03cc96b43e7a8d20f9c037917722e657249a980492666505410a937d25ca09dc302820303d207ac14e824f048a0d9c1d680e2a6670124acc844b0c7e501c0f482512665572610d820d282a4c949be559980de0f9c04a804926a65664a0a932526fa0834a345599843651a60bc93a8891b56ec0ba816f09190f9e03783e727aa012c221809487cf0f9c0178049008e01149a992f1250a18dc407c17902de4ea498782af031e040440781e0905f20bc42c43e780de025420683e6a67f012c222809487cf01bc1f39415089a02521f3c3c307ce18a4942803d02ea05e40b792f127524c3c080933f26fa0724034840b10c252a440580ab8156548299fc3e712324ccc2249406a553247c343448da61e4bc4479942287cf0114037809507ce110c9ea43e787ce4d4c0378045012a1034a34848d280e4cfc954959926fa193497243e780de011404a840d28d21234a03809b04a203140f4860507ce4b949ea92a926f951a604d804528d24d4c128877f018a0304ad7c121070a50de2de9434891b026c022943728d24d4c128877f018a03040908385091a50d2a34c06f042251a2a1bc06f008a50dc04a5599808618ac342891f29522154a90951708b608d4ad05437813601bc2068433087e4fcc9ea9437254251a641d937ca86f18a4ad7533f80de4cfa954c65525524ccc04d8095286e4cfca885437923a4a8421b93f2a67f1c54a0f827d2ac94cce07c9284a5530124023804526a64bc494294f7252622dc38a871d1022507ca13936b04fa57249d452a5a5ae03cca0344a18caa085c0fb449b893615fc25052a18cc201b4383962903ed4a7e314933f29ed0a0e141943682b300b40ac80dca5274ccca7b49638ca6247c48e94a92a3a54542649542827b040409e414392c601ccacc814329764a820a1d59912c6050c0018073081a1134221816f254a4a7c94986530c5201aca2092a928d21c54ae854f18c525734a7b46a58ce653c2126c24d0d4a573aaefc29d05a9576e339820692031e4c4808922846308c431055d7821600b2ae9c91f0d015746ae195428a5f14bc1fa55cf813a08caae6d49b0d015496a459524ab97198c31c87250d2156f62de95aca54f1194a8a496392c611340a1529b8e5e5492948c25f0521258e0a180032b7a566494d92a52542258c221929f0c521034a3895cb254e2474a8e947709925454020817525214a9eadf86812afa4a9c385871d042a095c95795c72539572ea54891f2afa08540bc929cab930efc3998294ab8f0efc14b55c58b621f02ae0c6430db556fe31287190d0156f621b8142ab7301a420555b38b5e125aad8c45b07b556be48e957ca9ef00f4a7b55758c660f8299bc52b2c054ab62c385f092c719543309336917f199434a4143ab3256240b789632aea01141ef92932536000c9508175252205e494e95af254a050cafc946882874a74171929102024a840359477117e562c0a1853b255a1994acf82db25560acc72355af8cc201ac10a840b11e655144308707255652a448e95bb253e0104a8884c72a2953f6171821529f956b61bf9434ab370ea40d3554585c653f2a85c29f0215258e00189632b1203ccaa24963aaea01140b780032b324a4c4b1950b254218f4b01856102ea05e4add9291253a4aac16d82b32b5a51a4acd55ad8c7a245a4b1c07512c625bc952929b02ea05e4add9291253a23cc95555ab9c0604e46ec55a98cca1d2aacdc4e51cb956660798002ab1b56341ff468b8b1a1262344c073288117ce34585f30d11565e2ec81a8ab2b247434055938a5e5182ac4c0752999560622b80a4a17342e485d8596a8ff0eaca3f557998f60c7c6365575a8e2000aaa2d2a1081e4a7a999d49b2a214cbe999933708364cbaa9cd5110c52010448f94a907c154d6079929caa53194caa155118c521a12a85d2a5082a4a82a7ed47729f3574ca5854f788ce5452999c415081e4ccaa26d44d28ed53ce3a18696a9db1764a27547b8b66065aa38c0f301f248c2a34c4ab09524aa2a26c8c310ce07daa20c279286f19bc103496f8cea10224b1c6670811256e3d29440821351b408449598caa566a4a9c05f2b2d254620c95a8927f1e94a2648098caa2022105c66b041524d61bb958092371eb4a1b44058796101248cc0790129245e331891692230f14ad540a980da02a2487c1c729ed11e63d28478920f1ea4a8549058b7a51ea3ddc7a50f7507860e381e0832305f40c843db87860f6a1eec3c307b90f8e1e183e2834705fc0d141fb839207ea1ffc3c507fd07de0e481f683eb07240fa4903875e51c23e9c7a70fa51f663d387d88fab1e9c3ea47d18f4e1f42455c7a528d11ede3d287b68f731e943dc47d78f4e1f5a427c8ab109d210e4558842913b244444e48eb9222243a46dc91111d5234648888da91472444468482591462092406c9071019230648388c090a3241c42848cf927e233a414c93f105122164ac88849137258c44d480592c62012465c963119523864b788e0920324d44a948df92a2237a281c95b0a05003e4ad800e8c07246c30148ff9232180a2bcc9050af123f647f857891f724042bc48e191f615e244ec9030af1226e47e85788a072384281434791360d1a44cc89d068d201644c8346801f2014007480d901a)))) (q (q (ReplayFast.packedGroup 6 0x21fc2bc40ab902e23ea04cc13f25ae0a0c9be807b27e60f9c911805f01ca01dc9879645282a1064af5886529620264055803708764f52055c4c107ce488c20c8661078a017c0e480e522e245d40478821103e52a4a8e947707fe14e409a843b10164f5422a8629015658aa04cc13f25ae0a0c9be807b27e619841f3922300be039403b930f2c8a505420c95eb10ca07dca5884c1078a072406686e722e2344cb23808f1042207ca8e83ff0a7204d44058455044e03d404c564787ce488c01b803127aa4a143258404abd703941f392232b46023c01b803127aa58c494240a9827e4b5c141937d261e0f9c911805f01ca4ea418a95eb01520b8caa288652b4615940478cf9006e134c9ea843b280d591631f929ba53604fa141c0790505590ea0a863f2535590632a8686ac7f185c3bd563d859221ac120563b809e07a2b1bc735027d0bf632582fcac4b014cb1256358eae0a9a13dc6230c96192413d93d4ac67014c32482d303d557de478853cabbb01441f7533788524cdaad3c6272b4b00cc4a855938c96015c1fa52d7ab4a4b5aa0fc037011d216e30b86070ef520be315864f0d0d1d6e13b82908a930b340f542fd80ae580a09fc13f05f909562a485450b2d04feafb941501ca0f9c911813f081a108420c841f280e4fcc9ea80510916216c97b83ef0c46181432393530a1e14ac42e9423006a4bc498782b5020220bc0f0413f87ce488c09f805b25ae017c9be8059107504feafb9415027e4d4c3158255283e193c07283e72446023c258d5a32bb9096607d9406827f095407283e7244604fc96b805b2b26023a09fc04f039e095412c93f3079a57dca0a80e507ce488c04d807b005a03fcaa5819f2b4e023c40f87070eb612c4299815b027e4c3aad3c3e72446017402f930f26fa056ca5d44b180f60f9c91180e1297a097c33a84b0ab4b0f9c0779222ab27013cad189252b25509e13184a084ab09649f983e7244600d401b935327aa192c12a885b884e101212cc3e724460184a0f95f7282a193c0728259005e0144027804d27aa4d4c978862910b6569c342485b81ca0f9c91180612b4a57dca0a941f0e26509c385862901ca216caf2890f275208d4ae344b189424df212cc3e7244612c412c5593a83e57dca0a864f01ca09440f486230d0d12c61f392230466501cb19941f07ce488c03095f7282a193cb1a9543096212bc1ff8233280e029c072917122ea564c047882129522154b1d93d509165544ab082350712243ca1a93530b72192c1fa5593a83e57dca0a864f07ce488c030963507fe550c25884af0466501c05380e522e245d4b1b959327aa58ec45b8825011d564e21d9592ac7718a4b155637a83e0f9c91180612bee505432796352a8612c425783ff046657dca0a94230c4e501c053917122ea58dc48f94a92c564f54245843b2c7314ac9a35637abee5054a118627283e193c0728686ac6b08cca0383e72446018407288c3104a023c1f392232c6700d401b935327aa58c6325843b08091aae327871509521aaa21ec63d087a1012b17c0552b2510160288404ac570f84a9085a309fe58a623b9627919e23eab12c63f2c470b2c0f5561f8562587ab10c6372a41587e31a81e0ac3b03d494242fd85fa4a12b0dc7450d2d581e3338692abf30a74189489391260c92afbd5f304a920be4178114abe71d1435052a1811e4a8440f55ed8c7a586aa26c25f289957ae0f793a9261e0c5421cc2e319e10956a03823387ce03ec91140e587ce488c8bb917304660044072941505fa4a140279353041e08649be93a90cd24c9421c92d707760954af580f1280d57ae3a282968d43111c34b42fd87ce03d491140e58022004c1f39223042e08749be9353009e4a141f3922301d2039496b427b8d42508a119c23304f64a1217cc675040d09ee1f3922322ee45cc07b940701d24b5c13d9415042e087c10e937d27524d4c03c82770406081c17c82fd0c0a07ac0f482c729ab09141b3427b87ce488c8bb9173264a4df4107821326a64ea431f81eb03d2093c12282c106ce09ec1db94d484670f9c911823326a6083c9be821d282a0f9c911932504b303bc96b423387ce488caf593a904664df410b8258abd70f9c911821f04b3505412892a4846745dc8b9825904a207a43bf86050c0e0b0421c82750036081411982fd06cd096616382588d571aacaa155e7aa42526c34255e580820abc0f055e380d20b8c45c55c991ce23f2accc64903d553f630294caa667052c08552a58c7e07a2639c855123e1a12408c8b71022078212cc25903c9123632581ea87cf123494283e701d64b5a21fc04b087e0252246c48d26fa01cc0228095089231ca746c64b03d131ce1f392a4901f09440f4448d891a0f9c96b880f086e112422693f3280e5054255817902de4ea4a7e930e906f01240f2480f891a07bc1f392d702f24ea40b7930f062a06841718c73034e0ebc74680d51ba912364079353091a4f5431b8179275208340ba92f100820abc0f088530eb60f9c96b806502de4c3c0d082e30279203e0ba92f1091a4f5402083c3081a05e49d483e725ae01940e48049012a05bc03a930f27e6040417181a1082204f4a0a88370c7e202c0f4809704a24a12246c40d2666501c1f392d7091a4d4c97b848b2b3112360ba92f1081a4ccca038179275256eca11804b007e) (q (ReplayFast.packedGroup 6 0x324c1d38dd5044a1bbc724c0d12d2e09ac43b886a99271fd4b664be186de1acc3ee85a50f72259c438824303b233c2175cbe105d5323e6478bde97c31bb479142ebac8e32441758be11c921f6c3ee81b128b2324c1c08df717c60e9cb669434a8b316ccb345341870252aa724cd910baa0e8c0d880d301e6524c35386b30d6a4d04724837f28b13926b578f2497c3156ca228f2e85d732442ea83a30f4e591c6c8817f044a156cb67944504d621e443e887b036221344ba8be103461f641bf85b3286a0bac090880506de3922b67c0d1192151162ea83a30f1a5112b66c17707815b2e1bd832f07815b2603c8202ad8f20b44b78310ad035a044b256c58dde5b0e1d185d50fad5b0644282b8ad7f5aa468d495b8dda256cb2d56bd82420652b5dc6b109ba524ab5cc64503d15ade06b96b584d621fc25d56b38fea1f14a5596b18c8258feb1f86dead5f1fd4a5556ad8b521ee2a22c1390fb251140d1423d859221ac11e56ab80fa080ab54c36f05360c7c0ec82b72d1a090ab53c64503cd59660f8839b02fe0d1c44c888d10f65962b52c88d068d5a8e0f88264ad431bdc969569f867e0ae2b4ec37f07815a2e3598377115602b4b45569b83ce5a6632486450f915a5e1128240ad2b1adc2d487baad270e34a5556918b5211e223fc6cb08fe5322b47c38d03315a36442886ead1755fc12156898ec2501ab43c45308ed5a163f283970dda5a0e2e89492ad03239c28e46cd83fa55aa362c6cd0d8a1882b3fc3970fa959f61919522acf71bdc96f565b8ba2596ab3cc3730ec21edab23d647192123de47b8540ac57524c38f85732c5624eab3bc6ef127d59761c5965caceb07c49b056738dde1f5ab38c587093959be3219602acdb22744b4566ba8e61edab34c5b117c9599e3769492accb16cc4209435009a02d408b802ca80f0dcca0387b6acc72234424565d8b625972b30c66f0409591eb2381b71dad597e284810aacbb1fc4b21565b8dda1f5ab2cc2f103420992b23d6471e79595ea4b85bf04ae52aab2ac12105b1591eb239650aca70a343fc42f383e20bcab28c1b91e61591eb23964aac9f114c25d564d82520b62b25c1b117c559263779492a2ef18248bb56478b660df447d943b051a0a1c12b964929563cd479d87dd2c8d592679a87f50fb63cecb23c5d5074637dc06886ef0fae25d443d826b066a3c54b22c4e1127d590e36894aaac6f25a447585e2a927524c3eb562b919611dab0ec5d928c557ae14d81f11132569643d8266a6fb1e9c3c6829b26f955d6338959091bb035c2e987a70dee12ec46b88dd102e226c4278975034614dc3ec54e18ba2537e22993f2a993544c3bd54518dee1f5aa11c5d302720fe4a6481a2a82b1e347d25407a9220aea9f9c7d711b212ea9eac12d2869306635b8c18a753239c28c537d91421f629a9c5d107f21e3427f853ca61f16ccad652fb8f1a1f52978c29b05914b5eb138470a5370dbc2d180b3021e064243fc87f11b923de47b8976a50b228c4b452238c92079a8e1c4590b2d47064b388cf08ed45de30b86daa2eb14b4372517380a607928b8c63f03cd23ee2d9949e9127369c7a280b317f522460f381e50c0a0044103481f8b66066a29cc07f299914561d2832d0781144e289851500da01ac8e045158a26475c03491c28a27017402f806125f5129e31f83e7809207a213dd61f0562224a12cc07728a1092e33081f6846713fc448413f820e0a9a072c65500be128445c829b073210d204cc13f25ae09f496b809900f60f9c91180e10136587204cc3e72446096413d83e7244602649a9803501ca08cc4299517046a04fc96b9637049508ce9f9813f25ae0a0c9be866107ce488c02f80e50e0e07dc12f8233280e58dc3824435900a21e413542d1ab462494abe427b81324d4c31594150c464a6a125c27d052102a603d9330813304fc1f39223013202a4206933127e6106420b9415280e198c31f81a58e5a1a4a09ac55d297902a604c80a927e604fc33694bd0aba4cc2054c13f0152590a088c5172ae902a61f3922301ca02a408892f100a658cc165942303d6189c28a4111815204fc96b828326fa19841f3922300be0394019808f1042207c38381f704be044416694230c4e2542088c3e7244600cca54827b01324b5c21a81ea815304fc96b828326fa198404c83e72446017c072917722e64ea4054813525e200cc04789531042207cad1825f2952537c383951d124a09eca5883ff05c214cc1fe94230a2618a49ea805703d607a415482c305a2044401184a7034a0592088c3e7244600cc96b917722e6039ca7181a501fe0d9c088824b031e4a12289c0e507ce488c05481352b4a4bc2253c013014253840f541358132039496b83e7244658cc08294230c4e254401b803127aa4a1404d94e281334b5c03b807b27e60f9c9119645282a1064054813f05064df4330930f00be039404c94070a720b2c9788033011e207c38381f7020252c41cc83e724461064072805f05964bc4019808f103e5474a3b84a71042537c16694230552045428981348a730f9c91192d700f64fccb229415002203940f586230a2b192c9ea84a3806e254209ac3e72446106433083c500be072407292d7019a04fc373917122ea0aa416582cd25e2508c019808f1042207ca6f880b0e0e547408a81f728ee145411384a304d6) (ReplayFast.packedGroup 6 0x1cec31c86dea0bb1cec31c9606a06f06240c597149ffb06240c586190c3600b250bc73b0d2d10c612996b885a3285c8a5843121ca40dc89b806120ba446c7fe90c5008610c42068a172296111c8ad821d011e3ff48628431142e452c223915b043a40dc89b905d223618dc20682d0a13b01dca4c50378862285c217914a9ffb42740248ffd009e03d481b509d8862285c8a5909d21cb11247fe45498c92152284ec0f52e4e40da82eca17229610ec218ca17229610c4b77909d20ba01ec03791371ffa1064872509da13a446c50b914b087a03ac81b509d830e020c50b914b213a3ff420f90e5abe6456a84ec3d30862285c8a585950b0601bc039807500e2417489b841122b64274b94849f0e8a13da84ed09d034243941ab835d030e43140bc90fd061e08341718c26886310c481b949901d641728b5c6472e0910c6218915b142e452c0c3843d223645ac0228ffd083e020a8b5c43122b6285c8a5933f226e4cc48b5864f079a10f488d8629031206140c5962d0182513401682df046a43940e7905d218a019413180430422517a99fc43122b6061c99f8082887b014421e533f942e452c20c84111ffa446c022843d8916553a218ca172296061c218933f226e3ff421e8a1722964cfc7fe9037293203a482e57258826550aaacd55928ed10f621e911b0826020a99fc5950b0620d43a2933f093e13da50bca1701e64172a26c18903160744040802c942f5cac8629725206e13042ca85830316061cb968235289a01ec50b80dd2236125c12f827d04ee010c31b954f22d64394022865b1ffa083c02f945fa8be545aa26d72b218a52640378ffd00f243941078187289a57be13e80e2a89b44dc330806d293201bc7fe8417030e45ac254944d01c5285eb92903700a20f2c260972d2e5643140c4818b030e01ec06e802d2c5a09f413b828922d64394af7915b04221c5450b572d8b2a06142c1818b018e03040288496ae575c9481b9729809e5c9e0c2818b04a20302b92d72501ee3ff282ac27720a95c96076972720b95b962b2855b2b2141f631282170d0941560c5818720f940be0c5818720aa40bc13b907d80f2039a817c73f0e7a1cec82a97250b06162c2f88185030e2d8481780f92e4e3f3a817c1850316061c817914721ba3fd4037817301ba41f4144818f2dca2dfc1088002ae4f01bca4c572581f603d481757239fea03e47e757218b560de43dc571f8dee511282ac73f2e3e40bc0759054ae3f03cc07c901285f3020417c571dae3a5c7c07480ed1fe95c7e7e780f1205d5c767e9901301ee4152b8dcff1082a5c24b7f8ff499af0b8c66b5719a9360ff2b8bd7091ff11a4e31c869298ef31dc0688ddcae2b182c306802c98e718ac6395713882a106c88556e580925b92b88c18903160f2c025802cae1f103c88b570588765c12b86c6690d21517ea2f81f6ad0b014cb42570b8cc61bfab84cff108223fb2b83d707083e108488857079fea106c7f657058a520fb2b81c06107fd5bf632196fcae03194434356ff8c8610ecb7ec48907e158b60c4818b2c595bee3e58f18adf3183c371563f88b6143c154963eadef39dcb7ac7e11cf15bce0c4835706ba061c0b2817106215bc63868682addf061c04156ed88de107ca9050b5a16a015c0258fdea16b3fb402490b4add7039c7e956e990ba5b9e2a58312adcb06240c581e9039e182c0165029adca11ac2329028adcb40bc2379110920f16dc1c3890696c3070c5b056e3859a079ab70d497009a38ba0afc15b02be00b2b42c2d32d091dc61e583cf092d1b0e36586c30c411db63b687710c415b4e11280d52da55b7e1d685db02c206aab6ec6110c0a1deab6dc3ad029e069ab6cc5db02a206a2b6bc4b711eb205c47a56d58bb605440d556d387421bdca2d415d875a05740d342438c8e58bcb0180bb033908fe1218335047d2d860df81b916c15b461d48800931306fc4c453c1a782482420993dcad9f107420d921cad7f4f2c8fd842127a55af61c687c4a38316a48e09694ad2716fcb494e2f8b7e38bab57c12105b54d2e1b59696a637473c9a5821726355246a4882bead1b190436e86170ef95a1632481eca8b316fca2c54b3824652caa2ac3852d7911e62ce963708f1020e0419454acd313fc4705651805a186c22c564b8d665a12b23c5b328cd51660908e2f871a50d2647c38d292e123c3e34ac58dee09aa041cc9101060dfcb2542eb8b625aba041cc912c96591c64882eb2ca23cd42d994350242047c08b810d11f6029c14587f70a2a038c71784f1016e17c42ad816b02ea161c56280831d1e323c3a44e8f8e76225c24b4083acc252e40414ac595922b140164e2f8b6650d4090810d11f6029c3fb85151c5e5abc647c6a7191e3642717cf3b1b22346c7268e931e2a1adcb544dd5ad1a08ea649c0a70329323e72696bf1d2524d6112893497c31d8415d42eb99220bacb284bc3874e0a42175cf3d2c8e32446c882eb17861f745f0837f033216cc47d9435014e04841bb86b31c9a3cac2d287b912ce21c412181d91a352f8664882eb1786591c6c883770d663244647895b8fba17541d180d309aa256a5e1cbe517862f825f2c3810fea14525f0c1b117c92f0e1bf85150fea3cea175cc910746591c6c882eb03622f0c1bf81990b6623eca1a8e8f014e0484717836f17c23a543fa93410d4e))) (q (ReplayFast.packedGroup 6 0x224c80386270d0a247c42a88111fda0f2c3218da71fbe44ccab6802d1ffa267c51894e90dbd4cfe7538ff90c9e411c0c5818703ee097c13196eaa2671c543278685123a1c1c00880590d563fc4a26807b1fca208e4118fd29b4f412c16848119d4e3fe482387150c9e189c342891f29520b4440892931fbe3f3c99f913291273a9c7fc90010c9e3fd438a8c73208e224c7f692932a223f3c48f94a910aa53bc6d38fdea9df06140c59685009e3f5c064804108b654526d3cea71ff218a41688641208e010ca8a83e12c7e0782449c2d10c823a9c7fc90010c9e3fd438a8c73208e14a44498d1898e73a9c7fc904705a2094c84e8c731fbd224e7fa9001030a10a47f884a91b4e2feca74818507ea224c0288fcea9d312540568fce905f3ae480082d129d2094c84e8fdf10aa3a9c7fc9047123e20baa74ceb9200253bca7481872b56571c7f6843b0105571e7538ff9200e189ca54904710223f7c0f4933f805e014c99f55ab85a240047538ff929de52a48a386e1208e1ef480787131a9555b6017805503c2551e15a8fd6a28f12248a354ef923e3a9c7fc864f208e0b440c383fd200e53bc80794d90ac6020aa74cea71ff2193c82382d10c46190c32286411fda3f7c80392a91023010c4088fd710aa587c0bb8fe8a97701fca23c54d2de54cfe0888fd6924f249c0fb51479fda116c24790c5007a3f3a84ecea71ff2411c168823504ae094c7e78fdf0076243a4abc3cd12ad07e617181f89d73531c1684ea7a28e3a9c33295fd05a13a9ea5d9001288e3f9499f8ff105a21cec2c5835706ba16440c5818720163a9c06f80771fb60c642a982ef0a763ae43768ebc9d4f511c99f909d20163f947f8858b06ae0d742c88fdb0632154c177853b1d4d52ee800933f1fe2511c7f2836106ae3f4c142826309663822a23d5ff05a14cfeb0682d0a62f06846275147ab960b42897c313262d4446b89912f08224442899c1850316096c060481182220ad440850f9830a062c06086d3018543860109546a1bb18dcaf250d580225262862c6292a41109e21396fca183109c24492f6933b013c4ce50bd8f7a42c61df87faa157014c218504b80ae10c2823c43d05a140ce4a38766a05f41547e94a17942e40cc87c4a179fd2412c7fc49158e263e5221eca170b2a160c21e902f208e19142188253009e015c24c8915213241548555099a1323fe47f282151fd142ae21e90470862013c50b971ca08f40bc50b875b208e3fa482595ff1ff1411e50b902f0eb6411caff90f8a08f285c817875b2bfe40ca3adc75b1fbe3f941068fe8a05f10f450b902f208e18e439d86910cd242c412b972301f642aa858c6392b961cec34886690d2e11041b0818506ae062c0c389150522546c14280c10022552a817c595069e160c322843104a6013cb71805703ce126485887c50dc20cbc81750b18e7a571a823d05920aa411c7fa80f31fa5411e82380f3000608748a350ab8006083c86e49158e7624548625059a182511c7fc4949929242f2823d059043a411a84cd09929751d6e3ad8219042642aa3add0d5041e42c221ec75b29d210f40088079267e404a21ed4e90eb610f4223970f21c244cc10e80ef20b144ce0779046a1f343e410e90b0a067087c819501381de03d480950e18e7e0d3c1ab835d0c8a10c412980532266079c8708296a9d31d6c21e84470e7e4304218825300a60a5c8998447218219140f3834f06ae0d74870c2d90782158ca6c50c1a9d2438410790c0a9d3085c10e90aaa97743e410b90d48eb710f4223873f142e3fe43ad8fe5042a08447f48fdf2267191412981e7065e0a5a3adc43d142e1cfc3ad8fdf2266004403c933f222d44ce21d8fed008610bc7f8840d2e1e51047e99001296e22eca54962108b6159427c475b8e7e285c2188253009e1d6c88bcfcf01d63f4a21eca1706ae0d7421e905d222e3fe4a5d91331fd208547f286752c2e5ba44b754bb942e00440408431288f3f941088fdea267061c041905d142e3fe433f873f06c20d5c99894991fa644cc7f2828504220a441298fdea267061ca748fdb034232fa88bc187011a020a21ec1870106023421e50e5a266104c88b443d830e020c39f8a17030a57ccb8b8ff92dfe10f402a867f1f9e55b47eb5099843e084c870504b8436087c7ef50339ff208648604a17869e0d5c1ae818702f2439482596ef0106285c0e880732e221a4c0ba82d5206619d433994bb0e7e5c3c0b783132af256ac82c81a1213140ce8728179142e01ccb77818701061a4c0e8971120964b94b07944729761cfc41a90332b57061c10d867f1efe411c0698cbea97743f410d9713000543f687e9146a88f01cc1ab835d288e52ea349c73b0cd21a4a50bd6ef209643940bc95ab142e581ab77d04b21ca05e4b7795ab089a581ab87c18b030e09dc06e56efa1ca412c226844920aa15740a1821b20b203cc8a354478a9a5b9a825c1790316061cb77944720955bbe0bc8185031603ac812804504ae0302554d5cb05092676322825b03d106d60da81b3037626720dac98b036a2aa24edc9c912fa07044ed5607a182083487055abab56086c10a90aaab5742c410890d4a8bf06140c38b60a67f123caa75033a06603ac82c515b933606c44ec514b966644de4d281b513c5446e13184b32b56315287ed70f226543960248430a18b) (q (ReplayFast.packedGroup 6 0x54dca554a3187525b52506c5c709a2599a4acc19b2dc2031247bc3a30fa9227e2e692fa84870fb42de824291270e24b3247d38b020672174d4430fae1f4c2ba82e9059121662ec87f70be120be47b87d49047053c1d6830e9023513c041480b8c22151a355c4fb0931154636c87c68a5f14d444d425b809e096c0f644a1810210a42a5896e891f1a6c37d44278b9613fcb6b853e881700d4315895087d3041cb1a43e380be1282193c0550a5d0c16312889e820317bc3fc40638832107c8854039856a0782007c2d10312062c7538ff9001e1cfc031840d2e0e20bc7538ff905a2003c031840d0e7e5c1c7fa84151fe249447e786430e524004327870b208e1a0c48f88550072401c1f1956d0076078499b95468073003c38590471d4e3fe416887292002193c031840d0e7e5c1c341891f10aa49447e786430312062cb1795d90a523f5ca7183ed00723f7c36781e101cf0aa437240639d4e3fe4168800f0e7e018c08090f92e45018e8238ea71ff2003c38585f3123a1c1c168873f1fea1ca480080632016039c7f295b7012e3f6ca5d8ff081cf0b44007872920021cf4807806320161f2c39f8ff520aa3f4c2568f8680c7018c8238ea71ff2003c38585f3123a547416887292002039c7f283051fe252dc81743058102152ca5e40e7a08e3a9c7fc800f0e1617cc4918895123a1c1c168872920021cfc7fa80971fe20f34899933f05a2003c39e900f208e06240c380691fb615440b282e1060a3fa41d98326812f01b43554063a08e3a9c7fc800f0e1617cc48e951d05a21cfc7fa87292002018c80586730ce23f947f884a928ed018e8238ea71ff20b44007873f1fea1ca4800861322661c2c39e900f0f021f2c03180970cea3fc42548d34812f0b4400787291d4e3f9433b8069288e3f6a031c5f3123a1c1c3558ff10cea3f94adb89591fb605c47f4400f9d4e3fe482382d1001e193430980631fe2025c00880592e360fa4abe891f123a039c383951d1fea550c89984ab20023f4c337866b00ee3f9480595b71fb50fa67538ff905a218a43158fed07c7412c7ef409780c63fc4007860f0c0a3a9c7fc82d12c5a025c08083e3081a5c242088055091242d47eb86df0db60fb4b82909d0f5e143c8038859056a251c3b443e39d4e3fe4007962d0202025c326904701ce4aa2080c6290c5642d2073c00f0c1e18147538ff905a252a442a9147213a1b7a04bcff500c63fc47538ff9082a0404007962d012e039a080c06d00ce40bc7f240978316061c25484ab2002025c7e940e7805e018c7f8800f0c1e18143268ea71ff2411c16881852a8622eca548855213a1b7c22d90c51fda42d402a83e907d618ac0f08fd717be043c78d409784fa039a031c00f012e018a064c7832c29025e336900106ae19c480586751fca0d841ae807b00fe3f4c1428fdb0632098c1778de11bca1bb46ec4063801e19c433a9447001e19b41ab8671201619d41ae8fdb0632018ca4c8fd280c73f94177900106c20d5c0c380cd04c60a1498b400f9d4e3fe41688eb92002204420684271fda5c1cb8b83c305be3f4c42e8fdb001e3f7c0e3804307c6102c03184090a96402c85e94e7201d018e0318ea71ff2193c82382d1030a062c008808102ee3f947eb8263020207dc43088551016427404b8fcf091e0322205c8111d4e109cb8b8ff92e0e21747ed840d05be3f4c75c9001208e0d841ab835d1fd2102c0408fe5050a0c3c1318cd688173fa41f184271fda003c7ef804310223a9cb8b8ff92e0e2174314840d1d724004327904705a20d5c1ae84090a960c4c2058853123a427486e81e10d063f5c15487130a5a208cb46440b9d4e3fe440884272e2e1034b83885d1fb60b7c7e980630e0e102c51843e3884e3fb40078fdf008620442068ea71ff25c1cb8b82df1fa621747ed80631d7240043279047200e0f8c7f4961f10a61c1c4a6840b1fca02044b785330a96402c3a695f08e070044a6543e3884e003c8238177200e3f7c7f6834f0b060d742c88fd70a620b74059c517056a33a2007c811081a3a9c7fc84272e0e5c5c16f8fd31fda21747ed80630c520f0c82382d1030a160c2c882530e06401c4498177086226747eb8531005e3f3c28b8101012e33445be8a0d001e02cc45683e291271c0c16882530c8a0d3c1ae90ab05b2079a381c2d104a619144088ea7084e5c5c7fc970710ba3f6c2068eb92002193c823835706ba5a147eb8893081214cc2a596e31fd20c4c3818a31ac2e3f92449c2d104a619144088ea7084e5c5c7fc970710ba3f6c20682df1fa63ae4800864f208e0044040854903da3f947f482a904c6543a213c811081a3a9c7fc81890316109c417c62b0c4e3f7c80395d929c5109e408840d1d4e3fe42139007105e3fd420a8ff12bb2532a417c2d1084e401c32184892e09208e3de900e884f204420682d124a23f3c1e98eb920023a9c7fc9047069e0d743ae8427216a015402b956d1fae0b7442a82b5123e208c7fa8489105e1c4c80785ef09f920be0c2818f1775208e32787150d05109e408840d05a249447e783cb1d4e3fe475c90010c9e411cb8d966f084e3fd438a852b1fae00e48258fd7289a3f943ae8189069e0d740c58fdf05ba0ad453881e1005a214c02c807b0e0e208a408cea71ff23ae4800864f208e0b440c48185031620bc7fa871518e6) (ReplayFast.packedGroup 6 0x5e5e3a996dd0f315e564428346af275c8c6ef839d1c4514266ba831d1b01141e2848507054d5e461cc86ef0b9a4df2aaecac51eed476e1ce878d2aba227a411d6db029e476c411578f8c7e07aa136c7dd0dde4eba134c26d067609a2bc6c88305715e2e0a382a6891b015c24657898c761ddabc3c06f01c15e16bc28e3306463a12bc2c31f06423902b3bc4e12ced56660279598af07009400b80c2859f0e1c16783c0aeeb3b04ac0cfb50f1a3e8a3b4c77302525dd4bb647659d0a3c0cac08efc8bef1da42fb8764af0319bc37f577f8c560782bbec36b04815dee4368240aef30b6402982d6aeef0e74b415775933a0b6ab10cf432c423d72bb9c01b00220312bb8c79b27695dbe013801901815db61c387732ed716dc3e45769808a0f7a2c6c5b5093e16342984f1f89ce3c7abb3d6db04ee208ab1dc3852c755d76bae804905a958ee090963b28a93d367a68f5caecb404438b8ffea3c308548f05763a0121ec47ff57618d6e3d72ac0c39d2d063b9a3dac22f016e560211bc2370f695d7e359973aacc7190436e42f1acc60bc2baec2d52e7e07a2badc6450db95d663c687d8aeaf09fcab556838dda1354b4157558c1e1b72ba9cfb5073a3b02954c7ab25515d46026804f05b514162da8504ae9f004407042cf859e2eeaba6cfb31f6a1f8477f574b8ea61a643ba574981621ad42d1962aae8f07bc187563bae7e58ec16a57459b023c0cba1cfd71dcd5d066df8fb51fae3de2b9fc2d50c920b62b9ec3a101aa1bdc2e884c908a65ad2b9dc377048255fc3dd4cd7853a335ab9ccfd306a65b2ab9bc2252e4d5cd62dd86cf0f915256322949485d30e8443b82e8ae67089411d571dae3a3bfa562c3a101aa2b12b98c7f307815cbe2328ea6ae571bbc13557298752513ab93c3771b4e55fc82a57258ce21e62b91c39907423b12b57c6730f31476eb578312a3ab0e7c1d08cbca38f47548e3821b23b55c76b288fb4859f0b3c717562b89c20e84377962aa7e717449f9571b8b7e525c12b87c8924324ac4905715814a15fc3e4571384a20b52b88c1530d995c3e30986190dfd5c261d483c0ae0f0d4c1e057058b0e02d405257018b0240bab7ec41123f959ce14e830ea36f59cc8db4383870604ac05c8194ade7257cb77d443113d5bae1078d44add355940d356678742599ab71c77505ad5b5e0688139252d3b0e76191e08fa724ac35e42c187060b0412882cb0fa502fe2dc80beada744248b4821b21a55af68849169043e4042b57c67300f2081ab56c6650f315a56037809500260372b46c06f2ac95a1e2868596ad0b1bdc7bb56798de23df2b39d1b30f6246bab38d36923c2086499156678dee174436094570fb1599603e9440acaf01ccaed565580e6583ab03c5cd1fd11b0637b86c08f171e143c59595900e5652761d1d304224872360c0d504d91afeb038ec28beb1b042fa86beaca31f947d6564982520b6a85ac383216a0b52b1fc6b51ec158b63538240ac4313247bb560d824238bc7d947c78d9e1f1ab03cd4703e23882a28c5d128a151960b881aa92c30f5423a490387060ebca2a9465016a02e42bd85811206258401655fd8af659c2ab6c3852b5e5154a32857b0b321edc3ae8fd32d5e0d4cab642e985d2099a3c8c14d0f2157c60378094abcb05ac0d555c7828e597aad5c4cf07f212daab6d44f009e55824b0c189053e258217bc265067e0bdaa26c0db28994a16b48928521f9028e051849caa8f034c7735537a9ce5152a87cd4506423b02a77c1f11a8953a6ab180112ac1539ea27809b253d538e03e8206a9ab1dd416c54a5a94a1af2a5dc73d093943f62d486b721f9529e28b9538a217115c94f4f4da17a36748858f4c86c30d6c1a683610461513606c802c92932524088544b843e2542a23c2d705b2014c0f454398d663672540c49f0876127250aca8106422852a13d43918213d367a696911b5d508e2c185952e5a127299bd435266e066a118d47904620d9a9eac04f25494cfe0279570a66f01340625317833650d40269560a5f74384310802701c14aa61508366822b1824302879c801b003408a529f8356513c03b80e085830e0c16094d4a52701441fa514780e6080a899c3e5092d44461608366a217169435987b8a1fb02c487cc4c92d0d415635b9054a1bb135438f4cd7875a0d9a407c04f101d1c8e1c28cd6825b1ac42708723217902fe1c1812d017e067285ec6b12d5942d61ad825ca13b1d7cb0a507d84ba08ac14a505581620902451c8a310e540be1c294349d1f1d14747500b8736508a803c3a12c91258e207896294e316ec5384a0d8fc6283204bc415012d400639e90bc9ffb195483e4ff9879e59427f8c415253d3fb620d92928487191c1214fe9874259ca7f2c5c328950c1632783048c6b189cb8040398c6a00e27efd11121f93f6e03097249faf1744b69406380c65c227e9c3852ca93c6e1c596569d73017ca1345038792140a47bc5d511ed227e1ce889e907701e441d4ea780865882125c06d04953a3632496e29bc31694b3c4111808204426d3c3772d29335e2dc93d48d4b153c3524cd180aa4cda488c06b122131ce1d494ec920b06144824903830e240a1f4c37f0331096e322825a858b0b141f443278c8e0c9a5efc0571d190bae1c082ea977716fcb5e496f810225ba5bec057294d29c63d4848908f6))))) (q (q (q (ReplayFast.packedGroup 6 0x35147608dbf1ef25d4c7d18e6d05360dbc376814503b25e344b846bf8f36509c063962109f25dd493c426b84d63eca136c1b7197109ae136831b04d6540c7d68bd5072e0db41da88a52886596c7bc426d84d6540c35f826d167a2ce478081bd036e0e5c6098cbb0eca3dec26a965b2d0625e445489132876240c27c8d47273e39acbc249139b8258fc1b595af076a39bc1918d468ecb09b41358f01037a304c35f83972a063884377829328763d842708f7b01aa5382136c6bf04d6540c13687650a1250ec48981b706da326cb2286ed194d244e136826b0eca1424a1d86bf2a06321c76e83a30baa1384aa38dcf1dcd1d9613686bf04d6540c0c3876504560ebcb6a8bd506da244c1c4943b2c4213e48ac939f28f20d9c6fd8a15120628bcbc286ed2fa137ee0c383af22b251e4b6d9463054609f42bd940d286a1bb408f8af92899244e35f8397037a09aca818bf916fe1354b2d8e6b12f237ec4894e6baa06053cb6d86ed04ee09f49c08315275e0854707c78129111d96136826b2a062f540de87052d0a1d946084dfb97920c845bf4bd584d63bfa3b2d43b2c4213e4a06426d84d6540c35f826d0eca06dc1cb8c450d665eda409c5bd023e5f0a3b2cc870746204a284c509037a06dc5b4450997aa06c4643426d84d61afca818dfb075e5b541368765037a0db473585091d523dbc517889f290655b2284c36d072e596cb4189790a12244a517c3971d523dbcbe28905a8ba227a3b2cd810d661d92136cdfb04d61afca8196db28c6033406c857b1c1e06f473589052ece0d2c99b81d504d92416517890515f139ae5cb890517f1383e6c095731dcd37ee13582928a131acca1c85092b5e35926e7c6ed29bd241626a964a9027360477386b32d051afe13595031dfa2cbc59881bd036e0e5c6078cb70d7e3afc409943b120a240cb1084f92f3a4e7a482d4c11f1e0e247d78efd2a06387440e8e6b02425154a3380b50af65c4c1a9929e903b0db418e8de1103a548a409cebf1f5e3bf41b695031b7a0a4c1d796d51eee5b0494289791eba22a4ad7979d07691afe1358efd036e32dc0de8c0f1f5e540c3d396df28c63e842bd85c128ce3ddc73586bf287653047ae962109f23e3c2d4845322ae378427f966c8d7f3ddcb6d8faf16622cbca818dbd1fae4a1470e8f5d2ece09b61a582a3120a5132135cfb304da09ac1438fad0d7e0cb4707943b065e204c1b994571b9e501c675481390263acc70f87dd0dde07c4b228dfb19351afe7d6826d04d60a1c1968a311c3e1e6c3ee86ef1d825604382942c84db09ac143837d1f5a0f041d483a504da32ec71086bf0dde54146fd426d86fa0f041d283a906a60a1c1368e0f28760fa4a2b8f4d280e373c090971328a9501e3ee86ef03e237ec634940719353d363ee8ceb19be34dc69294550b4a3d32a2bc7dd1c66377c74f9407a8aa16a47a6c6b1014e58aa707c7dd2f365decbe686ef03e232e46fdc0d12d860ba6a2b826884db0a1c1be83c107520e943ee837305d250ec1f4881305363acc18f826d1c1e37ec2d287610d62501c9d5810d04ae0652759c7dd19be59dc69248138fba377cb3b8e9e85d35e6cbbd97cd063e09b60f887dd04da59849b4426b9f5a204c135832f2a0a3ecc6df82e907d21b946a28e6d0d6607647c8876126b65a9ca1242e9af365f5cbee426b9f66204c7d687dd05d231140d883a30baa2e5c1bf83e9078236bc1d38d5d0dde03447f4897112ea512443d8de104d6359419a95af2c8a3d32174c8131f5a5f64b4582e9074e5b2c1e08c6906fe5f6a174c3770fba0ba41f497df1c66377c75995af2e923a7a174c3770fba5dec17497cd979206c463c568bafb23eb435987dd10260aa414883a707820dfcbcd81d92f9a5a2c18f8bc8afbf0ba470f57d990260e9428a96cb06fe5f64beecc692fb706c45dc57d98a2a0dfc7d687dd10265e6cbebc1d92d163042bead57f047d5e6e5bf81b118615dee62c81b1174d204e7d683a92d965dec7d98dbf2a0a1acc4098e33073a5e6a409d50510255e461129790aef70cb428a834b2ece0a4249dc13923b5204e1b986b31ef21bb426a968310261c7c19d80eb2ef624ea174c6ef0f4e1acc11282e910d624e4b4b80f90e3d5f4e1918efeafa35914692579faf3e0a9abe7c39d0289163691196a70efe2df48b9858c97872f0c1e057cda7565a9c99657cba4465a9c3e157c984ee5b6abe3c36905755f1672e831d1d5158fea1c963f1b815f0e05d8196af835b84a2657bf84ae0a4abced79d1cd51d663388758a217161c88557bd908e5eee112836f10095ee637b84baaf6f5a0c65357b5844a36fa2eec5dd0b2d5d86a1c8f611b821ad47d75439aec21ac4a1c5761aec236f22a8c38b0aa15ece1c58366af6305bc0d543e58b6a127c1f2849caf5f191436d5747804a007c06e4265867e0a64ba38264af5b008c00e80e087cb0f9427d52f187324bc2bd1ceff2f463b0215cc29b05715eaeb6a879aaf53185430d86feaa0b54147d957598eba0af20a2c5cd2eb105063779444801305140048140af4f248435e44bb88a6132425d5679ad0a59e47115685ad0a38743768e04ad0b1bbcb4257a585460c4abd1c31d1cd95e8626a84b4ad833ec444f8fa0868f5b041a3579fa91a0a12bcec31d1d7d551eaa38c86af375a0c72e57998cce1882b3cd6791f61) (ReplayFast.packedGroup 6 0x1ea4385870d1ffe507e129975aa14b107ca0f41f980be0f343d687ab039e5f8431086232ffe6004bfe81f9214960063d59800afff1eacbff9801affa459abffc7ab083e44a4bfec54b0f415fee20c841f22195bc631296f0aff344b42099010afef0b941779090afeb0b8c85256ad8f565ab2296c52d0ee95fce3258cd0afe306dcbf7c1b117b114265b08508afdb153429c57ebafd6105420d910cafd744c42089114afd319243ba57e7a1ea01b486b57e58c0a1e5abf1c66b0e115f863d687ab039e0f2c3258620afbf44d488c84131ff55f76314862722455e6e1c0979aa63301cc98c57dbad9604babecc629082255f2bebc37f03295f4620784650c5e550c00095208d1716d43458530af9b0b2c3bf49278caa249abe2c1ab010532de2ec83a9035530a66148cb6ace3013c12881e90c0a538aaccc2cd2b3156c62b384f50a1e56c2a86d50d2961474eb388213041a474a979c2af05624bcabe1c9fb13fa0c744fc57c184a22f7a9eac25127a954fe330953ea5cf0ad497351d9841a4762bdcc46f0472358abdbc1bf16d55e76b84837d05214eae9c78834a6ff4eac9aa820d26fd5a2e1bd968b07811f0e1c087c2af371fd43e2564d853a0cacb26579387021fcc3e3578d863a0ed2bc2c6672b215d4e36a876f0f9122863d3822511423fa2b40cde10ec25a02ba8c3a303455d3e0f281e700221814b07571b87165c6ab9cc32f2e7159463f39650881708742054ebf87363afaba4c37f2e11571e08d95c6a8a30e84a284039807e00e2072c21701c957ae1cc95eaad6716c4b59537d873a4df246ec3a311b9056603b8158ad8f01fcb635701830a0b2cb8082c69ba70e746e956c18a9a5b02ba3c2d72c5e0b52638cc71113e32321fdc1d107f55cee3cb8314a667046499956858c7a5a12b95c52905b15c4e07d80f323695be690880ef25995b0603f8408a71f006c00880c0a52719d431042d38b7e38bc16996c0a3cb125494951e3a3c610448f25389a712104c9c756e38c0a1022b60c3870f915a2e1a9834905ad008e011801501895a1e2df87c899af061c66b568580a2580ab3bc3d10c3a184c3cc8552ace716742cd8edaacdb16742cd8df8acc31914371564baea25582999c50b26655916b6495db2bf13dbe2728f6eac7f4bdc1f693470c8e0b6aaf4c5bf292e026c4ac5581a88e18443ba556d8c7618fc16b555d8c7a580aaadc78d1df1551e5ee80af1dc52fa62d0859d0b362fa256dc59d0b362b6a3b6c3870eda1f22a82c2e519f904ae1c2812b00a20652a81d2a90ee90a8614f835f05425a1aa77c5bd092d2d7e0578b5ea9bf0894b9d5333853e4ccaa6ac6052df1515e2cf85a10b3a2fcaa13c013002203725bbc1c3037e2dda603c59f0b42166c6035029a0520b42a03c64307d94a4e3219292a75f0d4c1a482dca73f01d498cc0490129472605880ad16c5444602495f0858f0b1c8884bc1837e2f028e3d31926c24724108821d238d4d8698c821f042a471a8e4d1c9042e4c5298cd31926c2083410c91c6a6c34d8410791e8a6334c9c98c821323994d2e20492b78c22143294ec29f0232042a8e0c07700f259ca8dfc59f0b3a3b828abc6110c0a1dd27d0c1cf03aa187c30696e29eef5124b484c29abd206e46144f6f89be3442179c39905e53d762cf859d0b363d4a3a9c2d90ea63d36b9f94d49e03170c29e4efd8d6e0ddc8e04ebf8b9e04e40d14eb38c3a182c3bd4e6b97be5a9c3bf849a9c933fa4a4190bc9c3b520c3dc4dfb85365eea6e7c15303fa0c5265bcd09036e30c2184c77f22e6065213ac30904e9321e0cc877a97ab19243bb4b3d84da3bfa35fd7470d7e1882598cb7d03da191424b4b2f8172047c0ca4a2f945e03e407d919495f303d49074a2fa4be03d48f34a15933606f455249138ec2043c8df488f80265d3a442c16d035521be009801101bd1afe870802701b915d6958929d04224ada135c4f924e5088e7da826b0aea3c6c11142678ba20354bdc422384d615d4b4986a71776099c1cb81b704461afc3f29683052632e4a2c838d030a1ea41d794792daa2be46d2843506d628ba35fd497014e38bc08b96e1071a06143d48b2f166232dc6de86bf1c3a10d41d797c1058a069c1b3822f0f211afe112934b10d621dcaae457584ce06f46084145873a1e340a2955b05e510d671781172f825b6a17ac1d91a11099e77f822384d6099c1118f1b12050aee101914700fa05ea111c26b0702145413382872f263eb43d48187075228c41e096cb0636088c124836705323b04ac082bb2c6a1f142bd81ab289e04c406682f5111e21ec70f86ef29de09a215dc023003a051c07081a684470e041d483c10636145451896cb030e0a1c3d493410f8615ec0d5944f0262051c066963506ce088c73697931d820a6cac082f5111e21ecb958e1e84cf09ac1c086bf1c5e099c1d396cc84cf09ac1c085152f261afc4899497014e38bc08696930d4e2eec3ae94591f5a28547368dbf1c3e0dbc14d87a70dde0894b4b843510d621bc2ba944310ee22143ec826705ca0aea50acd751bbe38cc63c86ef044a0dbc724491397760e0428a8e2f058a06143d483a92e120a441b3816904e2069a35fc6bf120730440d88cb8886b089414d836f086a03acb1e476582fa05fc5b446bf84d60e0428a8fad075228c41e096cb06361afc2dd87c50eba)) (q (ReplayFast.packedGroup 6 0x34206836306be163c09e862d1202100431f88bf122e0c642a98285125a103c82b90df212e446c8a7492d86c60d641428589035e436482890932236447a480c03125ed1006bf584008c5b04f4006862d0c7e192cbf591348c5b0034300806f20a604f4898804903d20944076902c827b003409e89010c5a44d2480c60100e2003484a80731067436c03790530b120d641af878f02f243d23c7c1af06360854171830f184e034c67a413d8c020aa40388073027a1044419831b125a24041a8835f0f1e424a496c35106be43643c7c1750f1d240617182152a1920ce1a8835f02f205d4879878fab760b6209ec60100de01c40398059001a18b482d90e321361e3c12f813d02f243ea09ec66105c607ec431958b034204f40ba90808f1f426c871905b06b216240d787ad06be163c3c787350e020a54335832f0632459c2a990fb0a760b9463b478fa136438c82d83590b1206bc8af84b304c6068462a462d881a586a300c049081a02522ffd135080344642079148801b1034006939f0bfd00362009799081a180488c92f705fa412c018915d001a18b429491628063164c2c0904b2f821272006c6012f32100488c864b081a101481a80312fc219b48af90c122ba1a6c0e7909d21c607242c483cd0b021eb42c983650eb2459c17e850f0c9a123415497f30a5242048b1874d0ece25044a5880710660032300c401081a108430086f30cfe087c10b8549298a43622a4c3cd07ee1eb42c983650b1216040e7805717be192c24697e125ee0bf411a909d0eb20aa4336845b0a1e5ffc86b90ef21d6152417d90ed125a1d3481946f3879a0fdc3d6859306ca16242c081cf0de62f7c325848d2fc24bdc17e8235213a1d64154864d0cda116c287878f1202453c8be852922f61d343b389410e0e56dc9a290a092035f8432687a912021a0cb78870b0e26412c8a6810122f1240697b845b17be08d448f891d12521c1c48086bd8d361c3435e490192022516825914c920316241e681cf0b021eb42c983650c961d6486080992b6e4d1484f478faffe43ac34d870d2f4e5bc2379d1150de6448c4a290d92c2e02044b782e1266214cc2a5911f2252193c3c7874d1201251632a805f3062447c3c7891d0e0e22e417093452e4a424c17791288f1f5bc433e46f3879a0fdc3d6859306ca16241ac858106be073c3248bd5213a1d64c07831121e6541486c460188020fdc20686250c02445433ed41f2239180617e8529302517fe2009799081a3fec7f78bdf25ee17fc33e86250cf63ffc3698d4a8bff10047f797e10cda400c20682fd0a1e4bdc22d848d05522f7c11a97991ff6253c2ff86010de63fdc38a852920121d9c4a2892b0d7a1e3a379c94f0c0210047f797e10cda400c0e7864b213a3f9c20682fd0a1e193424682a92f323fec379892d12525d6c4a3891f0d0608543b38feb059a40224a7c1cf08023fbc325909d1fce5f8433690030b120f342c087ad0b260d943ac900d0392103417e850f2fc2193424682a90a5240243a687671282201c34d878fa0963ffa379d7e10cda400c97b845b17be08d4bcc8ffb21823ffcbad82fa88030f343d683630b261eac1b2858906b216041af81cf07861e3c314841f29fa42743ac86210c9a19b44a7805900fe01ec03a84011fba0c641428fd51fce403480182ef04c607246ee8dd91bca07ec37987831e51253e3c7841f039e53f484e840d08364e7c7f381c90f561eb41e686210cda400c2c485810b260d943ac900d1fee193431483c306b20d7c9a294cd1fba0c6429982ef2eb660a410a8feb17aa40243a68793129e585434d982ba83e3ffac14cd0119f61f2c3a39010a9fb1e3c20d841f081a0d641af86490c063fdc8a9816f02ea05e484b907f2dce43dc47990de8c07192432286050c520f0c16f94fd00b201fc04080751fba3f9c7ff90091faa1954c1890030d36098c30198192019180e0e4874d05de180c433c86703f51e3ebcc878f1ff610349cf5799839e18fcbcc478f883a0f0c206914930522f54c0c916322ce18cc3a6934521360174c15961721c60724177865f3062457cc16807b299a14cc5ea91630c660f0c3c7855b09f51e3e3a687470e7e45a48ae87cb0d361e3ac18c7ad305f19b439a86feb05b416c87181c906c60d648af828504c637640fd8de510c21bccb0a582bb0320d641af94c5063160a6206934521f60d641af909b2dce438c18782e3042633f2b73d6172dce25bac13c05d21496096a4d8110a94f43ec879910520ee1c64a535293806e4a9a84ec7ad0f560f3494946b99252427435c572b85fa14acb9558238a9e6072c10d7d9303f526cc0b581d8f5619cc3cb58198f566062b92c7ab2e49606e2088110b03319c42a58796b02f18a420f9604b02b107c88a58138c4a189c8b79153218244fa5eac7ab0f522f52c08d49b2c812f561668bd4a9f31eac3cb87990a660b84a7c953eaf331eb43d583cd2f313f1622d8183809e0944ab041818302060c7e281c91019507e39f941eb01f1eb42c983650b121604894910d079a1d62c06c6290c4a44b488e873d283d602e3d587a90ee900ce0188033202d569e8bd95a72109602607d90deab6b56d4b0556ed80621894b76580788de5482c02c5290ee9600e128980181ea40d2bffd0df21b2436c86090e6affb017c404541f8f5a1ea4a0f575b8f5a) (q (ReplayFast.packedGroup 6 0x85c8388111214643b4418830100fa19bca0f8605040645eca25916ea0e3085c006907120ea20c4180807d0cde507c3028203210a420ca25c80f04ee52dcb769014a6932f54385865d122e00349a445578aae02fa9a4d1192fba1a0448e951d122205c4849455782e2155a6cac70b1267003434048bdab9a04422abc00d091f16241ac97c4817f36540198917017e123c2ab47318f0a58522abc7470e6a45a4b00915e891f1c2c48b87470e6a457c48b916921f619743e5855702de3fec109848f21c5155e87d878107ee16241ac835f0b1e426c2a983130a760b9c75e448f922e507c8ae862f006e00342ab88bb117a52a44999521091e11bc12f96712069155e8b490fb0b260d441ac8581296e416c41d9035093e066c9a440bf9b2a00cc385865d001a18a439880bf0aae1a0448f891d295254744988911212205bc7f58037042e507c39a90c521ae43fc881846f091e409c12f96708aaf1c2c32e800d0b260d441ac85810aae087c340891d2a3a24c4488911b1fba3f9cc15941f0e8e1cd48089003091e097cb38849f03363f449a4c3c10766551a05fd349043e446c3a38735017e40429a4c74722121f2c39a91028e631c2c32e800d2a222474492951d2b462444398909102de3fac03090a48e63354c006865d0e16544448e951d122218a42ab911b123e52a439887cb0e8e128c808511b801a16241ac8f29889234360b797c48e6318a46868f290e6242840b784a320053ca639a917e9a1b00341a883590f521f6c6868d1d0fc20f046814d0d8f5213cc22495871a1a0a2ca0f873522da428487590032ce25bb481e4d0d9a121f7c6864d958066245c6ca912d1e521f2c39a911e9e5344648798d53043e08547f790d91dab112498c4d958e8e00ca404c7a90ff100ce08080328aaf01b440440338066245c3d485571e5244648af941f22ba40cc8718d9508923fec76a8f1917aa4d248b14f19a1c61e041ac835f21f60c4410982e519f53b562248ffb006e18bc0068ed50d621ec4a909163115a2f54383894b21f53b563d48fbf0fc615941114d95a2ba00343d48ed51e7600342c985810fba1acc3588d951e32094424f4ed5801a0d441ac87a91e723cdc3f087b11daa458c5ea83c09e53155c0198f29223e446c998d41f22d9446e314865d001a1c5c340891f123a52a4a8e8911214205bc80180372a42116c27c90c18aca13da84fd05f223a019c31495d0a0671eb4bc04f298cba00343d6870529161bfc12f866f1e52247481990d90c521a0438b941f21cd40ce32e800d00da19f4340957d10121c5c10b982b1e5b507c0bc90fe9e533ca433ec6290c4a19f2794c00d2a3a2444383865d1e5201b440483e303f654fc3c68f2d02de05e48484f2d8b2616043d48fef1fd6507c4078bd51ffe127c7e8976308de3daa794c00d21b2423c0b78fe7283e203c87390230e2e5734b7645578066245c8b4917f225a507c8bc948b0c5200342ab880f208a11bc86288ad2952547448f89112afa429c794966521e13ca610a8217221205b48084557805e00f40f48251208900ce2ab810100661c34389941f22f100ce48b80330c0a155c080800d1e522f547dd8f351a961f2c22496bc9e53197448b800d2fba3eec79a8d4b0d021f2c224891f2d7a52a44a78de5a30e44b4c0d908c929f014cb11475fa1fe087c7ff4557922e04048b48b430f961c3c7dd4033922e1eb43d581cf0aae188400c81e90ebe00cc0809169129e2d0a019cf2917aa58cc0068de53056507c128911d21fe00cc314944a9bcb1124564475f839e1eac3d68621122e37947948b49283e1d7a794c70d1691379600c81eb055207a4006911922c61d344a4908118ef05d4c018ffa9687507c8ae4557922e19142ab875f0e1a1c3c08091688ebf245c8ae8713020245e2251c21f0945155e48b86490c8a188c32e800d0aae457488e916f0d02247c48e94a92a3a606c488908302d6427a2abc69b122e1924311865d078a003463b81010f523cd45a18fb91f76155c3e58f9522d2461c3af959482031ea40804c778c92188c48b800d0f5231dc7dd87cb020245a263bc69b0cba0f14340891d2a3a24c448894b71686201c3a690a320d201dc63b87831e72123c6a7844904be4024103821721d931de7969703089240224a7c7cb0e1e2d3a48bc447122d252e109960a925b1f2c04c49178e8a20cc27b47398e721bc437b8f388e733c9c3778f20827b112cb0d40bf8f96400a006c13d081a1ce497b800d017e57cc48b84170826445248bcff7081e3fba006c13d081a1ce497b800d017e3fcc886841d2be644c239cc0bf081a245c5ef869704a21ce248bc833017d069633181a490671e3c2c98581283e4f5424f478f8b26160424c899d092d1ce62c985810f1e2f7c24c8739093d1e3e2c985810da61d1424e40bf817e04f400697df1ff644d420b91492c626002316c3510ab259340b8879b213618b48b340bf827a003420683510b120d641af860117be123497b82fd017e04a4294856105b2519419785088c5b14ec0c78c0a8c035fec7f984111fdd1006a998ff7083244c209ec00d0092180409e978f080244d4039807110664252200c13d091a0124bc781e50c0201bc038807304a21004208905b01d640d2200c58906b20d7c88c90d920a2424c0bc878f21e504f61ac860100de162403881af00e6) (ReplayFast.packedGroup 6 0x58cc0199153001a194c855914d122a40c40ba83fc922b18ccb8c84a29187607ca3543d98d1a0f621fec0330f1e0fdc00687a9101e094431f844f1a3a344435b8ccc817f02fc0c0805300661e3c1fe9031117b09440f288278242031a1fec0bf00660604855914d08de0ff2251c03d300d02fe0c083fd08ca119c25180be8f7318fc40790388947014c1ebc63f101e0f5a1ecca1d0c410f5e2189038817f119c232800d017e1ee468a83d707b2209c25190351fa201844b197d88947267487f915d09463ffa413c00d0b120d640b397c48f7300cc1fb8175089d02feb19803307ee00343d4894f059619148b780bf02e6113a352d17b07ff12a469043fd806607ea0c0c03320fe06040fdc78f1a51060623284672106267480b406d8cca53e2019c3ff03f600cc00686a50892155c03687b90c4e194c3d483fd1aa6354448f891d124a52a4a8e874f2316060489647b98f5240446a98d510e9f1f7c3ee8d4509e6352a036c5570d4a11240fd83ff0c4e194c0368917001a1ea4b5e941f0ebe1ec438b86811f72247c48e84ef295254747b3874f1fd63fbc10a8fe7001a116c2378fd104a220ecbb98fd5288252dc801474f83f60ffc313806d001a087c10b90f321ae00dcb769521204e116c128883b2ee64134a2094b7220512be25788e083030184ad183c50f46609c41380371f86608c0c046a587fe07ec01984c1001a1e8c3d486a50bde3cc479e8f3b0fb6189c32983c50b3e171c2f189091216510ca2487d50fa20ccc19e83a10f721c3434d8305123a24c437e84af11c21d3c56188068d4b0ffc0fd806d001a0d441ac83c10d4a507c45e46a5801a1ea468d8f3d1e763b5c10f87e10d4922f63d49109125e43fa352c00d0b120d64686901087ff00cc48b9167223207ec036800d0f5616241ac835f0d4a181432287970f324574299854f21360c3c1ff8ffb08925f121ffc3ff22be219e39a903287ff00dc03586330eba00341af865907fe22eca54952108b611bc81a82510efe3f4c06346a58066245c8b3806d03f61a940298c7703d11a9687d91190eba1eb43d583510b020d7c2c781cf05b214c484081eb0566145c00c804919d218847fd86730426438a0fdc06d0066245c00687ab06b21ea41af81fb223243ec8b191670c9258cc84087750082143ca0f915d0c5e0f84456951d0d4a219c87182132a7e3fec299891490cf1ea432487ab11791a960fd891722c61924a0f915d2232164c2c0880f206a127c2378d2883f719f40368033001a1e8c2c4835910ce247c48e892529525474ad186a5220a3f2c89181fb104e3ca480448278ca600dcb0298272e063f6ca9084ff0b96114c2d188268d4b5474019800d039e1924b1986a5118644a483c8d9508923fbc030943c9b2b547438387ad0f56280c68f86210ce619ac86c911f28ee1bdc12548c3ac661924329800d0f561ea43ba850f07c2605c000804107fe3f6429984490ac256c2433c65300da003443386870d4b58cc324865300da00cc00687ab0f52230c88390f320ee01043ba850f07c222b4a8e8d950d4a6074848853300d60ffa6cac65307ee00341ac835f2fce435c1ff82170a663fac48ac79b02de0c3a461c00d0b120d6410f821511863ca47f348c38c921eac3d48ed5201a22f63ba85593039219e00691050d0e07ee10f821520123b54876406d8066245c0068bd503f6458c8c186532fba230c876806d123a219ca7c86850cd61c2c8bd81010e26461a036c8c321da01b432987072a3a0ffc299879b05c252c4433c21702f240220fdcbd50066245c00681fb22ce44a432997dd0aae462c4338681123e52a4c0d81772111219e38b941f0131155e3a3810086031c2c38b8101231507ee5ea8917001a0c0443381fb02ee42020fdd1191186438c03686610b02163c0868517022214c445687072a3a155ca9f94770cd614cc8af879b05c207ec37b8f9c90cf230c3858bd5001a194cbee886721b205dc45e907491871eac33983030f31219e385874717aa5f74329800d0f5605dc39c953f0a661e5c3cd866b05c23794a58821710ce230cae6981a918705e47f7486782f23f6239cd7dd0ca6570a180cbd5122e00343d687ab0b02163c0bb85310602194c48a87970f3214cc2a782e10606365403687392a7e1c04461825f10cd365686c9075211e0444035958c922b003448b810102ee16042c78bd50a620c04339866b1b2a436483a90f121d6145c48a4d958cd62f540068917020205dc2c0858f0a620c04bee86530e720b843cd85331b2a54fa39ccbd50202379403697dd0ca6003439c95291b2b22ec46094a9124a36526f2d7dd0ca600344308707295224746cacde50d021c5c38993308e7301b45ea97dd0ca6040418d800d296207ec10b8d950d02247ca5487391e6a04442248fee8e733f6484284490e713656378917f20061c5c7964301a23242040888517115a1c1ca8e85570c9a19cc33590e322be01b4a9f94770a660c043cd45578f561e5c3cc8533060654fc871430185c207ec37b86f11f3102fe68e8d150ec2338a019c557017e00cc385865d122e00345ea844926920c047fd90090c521a0448f94a9303605dc7ec4301817e05dc01980bf26922f5448b800d0602458c8408111115a5474488817121350c060308bd50cba00343148d95123e247449294a92a3a568c48890a5001a)))) (q (q (ReplayFast.packedGroup 6 0xf5e385800d0f5a1eac0e7863f094e0f5c255906705124bec346911087b300f41ec915f0c7e203c81e83dd01ee400a1eec63f101e40f42c985890b02163c1ee80ed29b90f76226911087b3060401e80330f1e01ac8b68465001a1c647a28f1309a61594b104041810e05e49729103042a43aa01ec03303021e3c254803d00820fcc035915d0e2a3d14019878f030212a402083f300d616042339039009e0c9612881e528ce031a035c7ad0f525eba020c0330f1e0a0c38580330f1e06041fb803d095200343d487490fb60104302880f00d6457481c846729ee3c44458844f11be012427581e90bbe0a343fe406b89520604019878f07ee003431784651e963c44569844f009201ac0f488bb046a24a417d40418fb61c2c2548659030200cc3c783f7078a00343d687ab039e0c9431784650d363d2c7888ad315ae113c310864900d622eca54952107b6010435c8175210d01ae34d862f095219641e297d12a86547c456806b0b9a24c440386fd0f0614041d0882e864b12a40c080330f1e0fdc006915d064a40e423394f71e2222b4227951d00ce51dc82f92e521cd0c9638584a90cb200cc3c7800d009e0944ab0909e807b12a43d687ab039e18fc1ec863f095200343d687ab0f5219a419286db07e6439ca3b88bb2952203c81c803d08ce0f74a90850f0c661dd48b743f388ca1c447a24325801a1a34791418180661e3c00687ad0f561ea40e791150302446431f8325223a1b6c3928737223e44b42548b030c42199434691290f963c9a192c181223200cc88a87ad064a1c2c388970b223d0c96019911507e6447c254832487e7060488c863f006644543c787ad0f56073c331862107e640ac235872f15bd0fce0c093d522310c960c091190c7e00cc88a878f001a1eb43d581cf07ae11ac19243d9960618821ebcf451e222b5c3468620864b203c8154181806644543c7800d0ca6060482880671182249414195bf22390a0e3d687a9064906060438589030243cc10f82151fde436413b914728c6038a0c0c1810ca619e4043803307ee00340bc8fef089e018410b952921b2230403c83f3050609dc4929129223e37d479386ef0f966034340418180664454043858906b212a4255911f20a20a0c86c8215042e43cc7f788852bdd02fe384911e80cf019c2559528810f02fc0c0902b010e41e402980330f1e22f20c0c0bf0302446404390792c66448c0298033222a1e3c3d48431223a11ac38c8d2b1a4e1ec4896873307fe447a0c0c0bf00661e3c00687ad0f52073c31f8181223a0ff436d4087806602fc3c787ad0f52021c88e83258c8a094c3714087806602fc88a878f001a1ea40438d1d1a221adc2358ccd04a240aa043c0bf03024464329800d006644541fb844f07ae1814324808722520c94a7c90d8864b448c88c86250e321a144918895021a472cb2a94a705c20acc1924087817e19248918605030244643128653001a00cc88a87190d0a2474a8e810d0f1e0d443d4835f12220324043909321b20a0c41890512e7e529c25582b319cd0f5e0c08033017e44643128653001a445438c8685123a1e3c3d687ab0f520f5c89480870192436450e953a8193547438383c5039252c4a9f87870f1a201c6aa86ad1a59021e3128653222a1c64342891d1262247c1e2911f09521a6c37c8087141203221ebc0bf030244643128033222a1eb43d581cf143a1884339866b21b2025c88f4181817e00cc00681cf0c7e060488a87ad0f56280c3108663223e12a468941818c7e00cc05f9115001a1eb43d581cf07fa0604388911f0cc65c3c310418187b2352a05fc0330f1e0f5c48a81810c7e0f5c31780bf008200cc3c7800d039e1a94c05850f07c222b445b951d104a1aa47fb844d02de22fc84b891122a91aa6030808e8d4b04343d687ab0b021ea42c7853122a6346c28b8d291a7a284435886210d1a34e20c0c3d7017e010408680330f1e00342c087a90b1e060432485310d4a194c35491530a2e34f469186b12a711aa6953949b11851a968a4916308ca145c691418187ae18bc05f804100661e3c1e2800d0f5a1eac3d481cf0d4a06048a484651a56281c5028d2d2a42349c3548621115a1c44326870722be201ca9d866b21c6459c3c294b083031a941eb80330f1e060423287191a4d06061eb862f0066003440790310302128a352c70b07ae02fc02080330f1e003440786a5122a4522352c62f0ca61a1448f94a9254e128c81843d7817e00cc3c7800d0f5a1eac3d481cf07ae453432286db0e160ff48a486532a72143c28b877522a50ff63d687ab07b2346a1ebc0bf00661e3c00683d707fa24bc35289170a2e345450889630f7245724b1c7ad0f561ea40e7899d0c8a40d4310868d0db51a962338d230a2e45bc35295cb22c524be05f83d707fa00347f897d9304a245a1fec7ab0f525fa21ebc0330f1e34a400683d7098a34ca1ebcd1b0abe35120c0d4a9123e5f6205fc0330f1e0ff405f84671a5102fe1fe8181017e00cc3c7891507ad230e32987192a210f5eb19891707ae143c0ba88c31ffe60848ae48c3801a26747e888c32069245e8b7899d20810f5e02983d7122b119469443fd830258cc05f805300661e3c00681cf22a60ff48a4863f0862453448a846f101e40c248ac7ad0f561ea46888d2b140e157c3d8862122b21a343fc43fd8302) (q (ReplayFast.packedGroup 6 0x5c94a5486250a021d3450d96148a0344a483584a300f6559482144eb83021894499405b8866193c0c0870d0c4a00cc006910d1fe6016cae6800d094640b412895990efe44fc165811120f5016e01b864f0e1a189400690f5043e544448f89252952568c25190c5205a116c0c1905300b64292219c033010e11241ffc0490dce00341b1858906b24c64af8809521b6414c142807104c637d40d780d318a50f8633a8081085e532a119c42f0c0506060198181283e44e20e6d70b22750606bcc8b430f5a60bc006941f0cfa44748b683c3030210bc68f81cd22de08cc17fd819013108ce68f89ff0c9e18d43a687cb123a201c8bc86e90e8e34620e6d41f079a1eb42c983650b1216040e786490aae1d6449691788303507c0438fff001a1d7c10b90e7085e19d4418848e810f10cc9cf403d8f1e00f4141914c807b00f488a803322625e648a48629001a140404390f7006644c4bcc9149007a4454314800d0f5a19b41ff81810e161c0412882792062437cc0884a2830300f401991312f32452404390f707fe4454314800d09d617ca043c03322625e648a4808722a600f411a91151f8e00343d1818121be585c04082e1060645540e69441229d0736328874d0c520f0c34d870d060a561448f891d0f9e1f3449494a92c2a253435e86bb039600140e6879308be11b43d9823307c106060199131010e454c01e911505fe0602280d14f09d60c1217fd799229218a400682ff09d7247ca5484a30c650bfeb20821702e63fda0c0c1812f32452432a8629001a41fc08894a9123e1a04182870b2916453a0c0d799229219540e4862907860f3400687ad0b261eac1b285890b02073c3ac894f0c42455483f866d0e9a044417f914e810f00cc898979922920f3488a800d0f5a164c3d583650b1216040e78649213a1d64310864d0cda453c3868bd522aa437c314835906be43dc188821505ca56d467884371fed00f688a803322625e648a486290f1e00341a887a906be073c01e90310302453423784a32952247c04391530c9258cc2758e8d244642746958ccf2eba437c3598ffd1fed0ffe10f82151fee1a2486f41818f5a1ea4b304087a22a1ea42378f67222a18a425194a9123e0c148a7846f0f6245646cf86b30e663d9201ec03322625e648a491150f1e00344ce804f0efe45340f482a90c92454c04382cb20fe145c088803d1166251c2fb86b10d66367a043c78f0d49019e0338ccf13ea1ab440340678d5e1adc5028806807b18a40888949295217ecae9403380661e3c0438181007a019c8a4862907fe454c14185010cde40c4027877f03d21a94165907f303622b4a54951d123e194c006818320ae52dc8a7946929151a9602781e90efe0d441af88272e7d19be019878f010e060401e806722920ffc1418501229a18a4329800d0f5a128ca54891f0cde45cc16590f7042a437c18283fd229d19be31484a32952247c23791530b021ea42c7907f0a62145c6cc8f530d661a02280c235030200cc01e8067229218a4006914d0a02453c34d870d04a240c42378659a94a128a319c2512061140601e803300ce452404387ad07fa437c10b82151fee05e487b43ff8c5200343d686490506203c8a6903108de128c458892b09d608d435e914f07fa437c10b821507fd13ae32481e91d1a012487b821f1fed0ffe7fb94ff21ed019e019878f050618fc01e818100661e3c00687ad0f56073c8a68067229e196434d83ff0c421994334915521be13ac9ea903089d7072431783c508de128c456951d100e54fc3c18f6887ff00f4019914d00ce453c34d81810c5e18fc3c7800d00324a9411a880f206211bc2518aed15ae22c437687d287e7145c58b40678e5e1eb4b85403d8f5a00f403386630e5e1bfa1ebc7ad0f521c9436d4067807a06041eb846508ce0fcc38580330f1e0034141915d2072203c0c1864920be1ce403343f380661e3c03590392916203a1ebc03d030200cc3c783d707e601ac8ae95e12066438c317800d20b6522ca68880f117640d4a5484a287e70f5c01e80330f1e0fdc00687ad0f560d443d4835f07fe3c4c227804907e609f40bc87010c0a158c0ba8f4d03d50fce01983d70f1e0ffc01e948b1e8a203c25583f320290ffe01e83d7206600cc3c7806b010e1ea438c871d21ce45e410a90b121fd0f5e019878f050600f439983d70e1600f40c0808700661e3c00687ad07fa0ffc27585010306408c10b82151fa205e4813450186c60d648249015042a0944826877f2e02031a275c6290ca6570c03343ff8f5245748b49035009e094440795610c92416c8b184ab0f623d221ebc70b007a060404380330f1e0fdc00687ad0f5203b41eb873307fa0fcc8ae916920b618bc251827d115a5474384866b22ce244484d83ff17aa05e48b1844f0f623c5a1ffd0e321f6084c0b78ffa87e7060400683f287fb09e41ecc66f0e110f5e01980418f1e0a0a01ec18100661e3c00687ad0f52073c01e83d90e1601048b6899d0c8a1b8c81e846707ae457c1f9c65329e10f5e3d58ae50d8a1a3478a4041807a0604006862f08ca010480180372a4252a448f83d70c7e203c1eec0f720790f5e8af86532b7d01060c0846507b200f4019878f0b2616242c0858f07ae010407994dc8083457c024808706b205e4020806f2206181410a81e903d643ac144816f2c89) (ReplayFast.packedGroup 6 0xb3401e97e117be0d941ac86710cca5f0416080a92292420489a9035087618b417e40a9800a412cbf0866b0082155c002848d059a0404054916d22fe1ec48bd40a9800a10ec97b848d059a2f7c11a800d020202a479e4101800a10ec00687a91e7502a622d80a9017f461c8bc8627034902a638987df1e6a13c47984041800a24040188040810f1e346a9406b895612a4833405ba8663eb2024c0312b2500f600284c10062001401e80418ac6564a01ec4c112020012019d29f0105001601980050cea020409a94c4800b01040199799000a00f4260878f01e203dc82d8183206901060208005007a13043c7800d0f5a1c64312804921b2085c7fe8233123a097c383805b08d640ac40781830c0a414475c80be80b700f426081fa809300f402087190066001400692932952247c7fe95bf0ca260648774041808200f4024911d08ce40e400284c10f1e03c40c1905e809300f4260878f010e00ccbcc803d09821e3c02d8005006e00f4a8a94a9123e01043148049001a01acb2090e680d718a40248033001a073c84e864922de18d417f40498066001401e84c10f1e003410b828321ce60640409441013245b432887150d0100ce01e84c10f1e00cc024828322710126019910d009244d401e84c1000a0214227878f001a1eb423292931a2252a410b891f21b60ff4182913a80930014019910d006e00f4260878f001a073c31f8049227218bc2329521116224ac0548235020201ac89d41018e220bea054c033221a00f4024913908ca001401b800d0c5e548445687070c7e0f0c3d687ab039e45c495280190c42199433483e12282436c89f894b059a43d2035c7ad0f56198c5728620809300ccbcc910d0c7e00f4260878f001a1eb43d581cf133a01ac1eb902d0e6e44ec233914515ca1884332868d2df64502002c00500665e647f984a7046a443431f803d09821e3c00687ad039e0a0c4079139205a18bc23284a3116224ac024870b0e220732024c7ad0f560bec89d86630e5e2b7c3104005807a00cc0028ff3009203e48164067895a414a002c03d09821e3c002806705063ffa024c049007a13043c785810649010601e84c10081021e141911c80b70a0c8ae400580b60014043803d09821e3c07980f920ce060c81e4087801a16241ac843701522042033c437273d001602d83cd007a13043c7800d0f5a1eac0e78ffb20063fbc31287190cda0f0c23286210c9240240808fd1010e56fc48f891d2952250c4a692a702220f6c0028fd90d7217f40c08fe704a21dfc15482cb0ec63fac10a8066830319b4b0b808105c252f4299854b0f264032043c0871ff5040638c862529ee52a448f8681010f19547f380812881016e01e800d00b63fec7f7864f010e3f4408094f6810f00f47f7846509821e3c0c18fd5095a3d1a02dc05b010d0406a548100810f021c02481e904a201240f482350c4a00f40068181205611ac0d2c30512421af20c0c04903d208d43278625007a003423286bd1252040648f95be810f012401e87110d36003488c862f08ca016c0f4880f046a196481a405b80ea181441c403d806600f402d8101030244d40438ffa830318fcbcc8ff3089606941ff913a8203016c01e8181006600343d687ab0b021ea42c781cf0202443489a83c30c5e18fc181962517aa41ec298913f0222145c45683e10c422c6c3d891450e821a421f0c64d0cc61994334913b2282436c34d874d0392201a181c03306b20d7c87a83030cca19a48a090db0622084ca824303806643d431f81810f5a1eac0e78621060618fc019910d1066203c503846f20590c0e31f80330426436c992880f20a603a48164101820200f20fcc7a90e8e42c2080c00d0b120d6421793452f89016e01e803300b604048869831223d040602d803d020200cc0fc911b1fe507e604398312005040602d803d030200cc3d481f922760c0c1f08bd5227e1cd408091450f62353410b886721b50f8601990f5043e44ec39a800d0f5234646a78d4d02021d3c8a24303830200cc3858717020245120fcc05b007a060400681f917aa60c48bd83030e161c5c080917e860700dc1e186250f520c0c87581c90caa085c02f8ffd123e2474a548707085e606486288b91a3a347c8be86ad0f150c0eb0b82e1060645f4328874d0d0224744a6842f0f2614cc4b74233842e017c49341f980b600f40c08625306210bc33c800d06b20d7c881821f04662174b73830f214243ac67882e703f108ce33a867121d65ff48be405b807a0f8402d84330c9e06043868625001a1ea411984eb295210bc280821f1a3a347c68c87470de600dc25190c50d6e3334128828d208a1f84681450183021894006858906b243cc01b84a3218a409c22d8183102113ae327870d0c4a0034ae942338302189400695d31fde0604312800d2952128c7e88233101d0f8602d84330c9e06043868625001a13ac48f891d29521c1c5ea83e10a023fbc80484a302223f442f98fd88a032f54a5481810c4a00342808eb921b243b42518111204641d42f9c2512f9914060c086e7295217ec5ea864f0c4a00342f986030392085c02f83e311720b842804603a1b24124251807b2aca408a2fdc625001a0d8c1ac825f050a0f8c86c84a3006e408c7e290c48be7189487685f304be0f8a2f9d12320d2128c03d95652081140612f864f0d36))) (q (ReplayFast.packedGroup 6 0x1864309970f0f1614bc59b84d10ac2591c75985f70cfa2eec5aa852f166e158426896471d6617dc33e8bbb09d606922fbc52f166e159456441a58a5e2cdc2b084d12c8e3acc2d9867d034a179401ec03d0bed19f6268852f166e16cc0c2970f079a0f2c395813506a218040ba9434834b06942978b370ac21344b2385651d660f2c5728b1714ee19f41ea8761278d06962978b370ac21344b238eb30b665c3c1e683cf079607ec35d84990e4e096c39c932f0e5a05e40ba81a525e629da275c68109d62aea340c7e115651346b8784d10c32184c3c5467d89b62b22297c1c30f1e1d7c3c787930a5e16e62dc81231c5e1a02297c78f0a5e19f4357452f8f0e2b6c3c787b316b6171c3c3852f0bc51ee635680028f671e1c064452d8a5a0b52373d3cb27ce104c909452f8f4e1b9c484890b288652d43eb87d1067a0e5c54b8aa31536114c29784b48b730f2c1e881230b711e4e55987e716b51e3e30c86130e120a2cb87478b85161c223c3d70f079e0f2c37f87870e5253ba3c3c7352e1d1dc670e96c28ecf2d6c3ef8b548ec71384572475f837e262a3acd1c714391d3e37f8b3686070c0c5a58a3f0d6a2ba23a0c55b0a2a1e6a392c0630e490b061608b548e730f341e593cb27ce1044a01472f8d8a1cb6b6796be8e4b4394b8b46fd866642f2300c6012fbd1abe35786fc8e3b186430583cf07965dbc24c849b0b761b7238cc1b913cd1c3e0df81b912f91bfe0df89a88dfb06e44e446f98b42166c4ca46c5879a0f2c36293c108221bce20c91f28dd30f341e593bd240a107c9f646c5879a0f2c9db81b527b91aee1e783cb0e5a1c94a7746b9919e2432357c1bb13cd1ab650e8a7703b228e2354c6cf2d2512ee06a84ba8d4b0ca41e0468d89a62c0a340c60b0c3a1ddc39187748cfb0f342ed81512dbe59da337c5bf071a5a4c32cc7c70cb1198e1c596428cb31b444ac462f8c5e4e248f446538fe6192e36893408c7f5e5415b4633871a06722dcc5b90a610fce1bd83f288eb42f43588967119e11d2317d1e30832107c9c3462d9002088a314c36d2cd5180e1b994731bc117f63d481850b7e51b21f9c29d06520b62165c4c508f100f61e582cb28da44ac1e69143069e06141ab818707e617f40ba8177201e0f04209803d0aca020a2fec3cb22560d3c0c2835d030e0f4416c908b0a620cbc28b8995153e06cc4ea43f3859651b41e5912b07a217f4845853107e517f61e5912b079a450c0c28357005600640ba816b025e403c2b184132f890b2e1af8351000a17ec2fe800521a60f2c89683d1211a14c416545fd800a434c0bb9109056229da2fdc2dd02ee0b5a2fbc3cf07a246148c385968beb261c4da889f133117ce30c860b079e0f2c24b849904ae1b72237c46f0a2e06422a4c7d50a0353ec2f144eb96b61f845aa44d19566128e0de89a885ff16c43d483cf07a20bfa233c467234203bc920446781ea03ac8d8444b88a6132446e443381d603bc8cf442fa35e03d491f4429a932404c88b43ffa80a4fc425592d287fb186430581fb07c350ec36e43258dda45b217fc18705fd0c161828021004e037c19289ed036226ba192c019004e030c19286b1139a06c44c743db93c2034452943d793e6034452f43658fba2d6a192d28701d64b62160c2c116910c164f081b113450c0e1818adf0d6e28ca181c6b10d662892180c0210032025217fc5d90b2d0bee1d796d4859b15eca1a42cb8a2e0ad453541a5879a0f2c0d242c18d622b92141c3af289d07ee2d78770839b184c305868e836b107cb7e41a5a7264e3420893a683030ebc0d541358bda179ca364111907e239c28d410182022b5c26e8afc820313142688ade81932b942628b028153181430786de80bb017405440bf8c561a12054c0350432023a02bc7732c990126b0e97aa808330cc33f8cbe807b06d44ed40319a8a3eb433f8f30801b16c4bcd4005800a12341a8835f001a010421d972a801b00f4002864b079600343d687ab006254ec0548057229e012418289448093015c01e8005091a0b348a980a92fc200c433991550c4e1d34154891f12861d9c287804880af02a400297e100621eb41e587ab0c9654ec24682cd0c9a0aa402b800d2dfe10ec2ab82fd0a1e02fc8b6917f22f618943d887170d0255342fb40bf800a10ec97b845b00ae5bfc05497e1006219cc3268bdf046a003405f80990602189435e89210d0102fe0068005091a0b3402b96ff0876155c97b845b01522f7c11a95d5017d02a600297e1006219a408040318152001424682cd2096044408080310876155c97b845b019205e400297e10c9a2f7c11a800d202260ac80497650f62189434089210be90326002848d059a02a408881010062155c21d904b063600f4bf083d3019219dc1fb98130de6085c87390eb21e21c3c2a440c9800a123416680a90222040401885570876412c00687a90e6a03248739179042e346468e87dd1a3d0326002848d059a02a4088810100621cd42ab843b001a03243d490f121da1ec438b8f36819304440808735000a5f0421d8557001a085c68c871701ea4112018c005209600f4bf0864d091a0aa400687a922a6437c4808031229a4554313874d088610a4ac98ff72262143c10b876701922502088c005088257cc4804101800a5f0401e9149206a446c07a8ffa81530014325894f091a) (q (ReplayFast.packedGroup 6 0x1486983630b260d442c0849d208a097423582391b150bfe1ad834d05a90b063708643093107ee3d487fa835b076411f41a5875a053c19595f88033184c30e81ad030a16e40fd855b0b66591c7598797003258742ec82ff09a251b40d29182803300640db89e683f72cdc0e18018835b128c00c410191ce233201bc5cd0f4e13fc2cd85e31212510c47787d50fa214f419e84ae805716042c485f080332acc0158b370dfe00ac59b8037003250ec0808019050e00ac59b943b07d200dc1be8b4916b629640d685c707421bbca4986a7058216fca2c8302804f0e9401340c98b8e3fa201bc28d0031009e19495f880433b0c107821d26f500663098021060a00641ab820680330c1451886130c3a00643cb836480330c1451880190c1607a4064802b166e009c01b83e90dfd00de2b38449088e1d62013c32f0192006430581e90c2618741828a310f4213441e78027004203841e88eb300562cdc0fd84c1079a05e40bb81710ace144c2068037034a0a2c71781ad0df2178c4849443037e17d201bc3cd00420f2c013922b27ae4fdc9ac9383006e083c95043d1804e0084070802b0ac60a2c27d43cf82e2566a1b2c32d029e0c521abc61300425f24b07430580561c6459b43039d661f22180c3a1114107ee2e385c3165907362e39006835b2d243f18b5a834b2d5453b8761162d03260d280c90c26182c1e683cb035a1c742de837f286a05d4348844e835b00ac59b83cb019206b4bb783cf093215ec013870f07520a2c94f41ad80562cdc064860b003216f4a3381ed0d1a1ee20d2cac9034a07ec0e681ad0d8907ee06481a50e3a05d4ade41ad80562cdc26584e315f906960d68ac9019200641e580270182126c0fd802b166e008400c84e5012a06920d6c1ad03f700ac59b80c92f261d9a0d6c0c915920f3c1e594ef06fe16f40158b37286a05d427281a5879a0f2c36287370dcd0326064802b0e9d04d6909820f26e1032600c8027018a032430581e90006515435640c98056032459b40638ff2145201ec3a10dee03549f940338b120d64408402b834a186430583cd00661fdc3fa85ed0bce17bc01586dd03f60c0c168946d227245b48a684a90ec62bf2015c3cd006617bc2f687f50fee1864309860b00320f2c2f986db0d2200ac09a954f20523f7c2b28abc80570a1c010802b0032009c1fd80330c26182c3fb86910fea18642f685ef0be61b6c1df837d06c6001412e80c3286a05d400283cd0796471c300844f140500ce0d280330bd616cc2d785b10c32184c305803d0066018c2d8860b0b6616bc30c828d06fa1b6c1b283c107520c12031c0330b6616bc2d886190c16008401383b700c60a3414386db06ca06b41824063834a00cc2f585b30b5e16c430c86130c1600f6371803d0e92159434a403d8c32182c37180270032030c1b28303250e03e4a04403380660bac309860b2bf6159403185d706021344309861d0f2e00f401982ff00420064041809507961ba43628417081e10548fa430197ca00ca06ec415084247c2031c5f1007b00cc17586a707020bfc3d485e528da0d5c1e085652be6020c0bc83cd0796003c03190e4806700f41ed84f3060200f41ed80dd004e006427880c30bca13cc0108033085251b2019c02706b20f44145803287b72c0c2f885d70b8200f406e86130c3a15842b2879713520f8426883db16b50f863098021074a1454196834b06220a2c10343db8f4e05f40d283cd07c22c6c5948acd0b4e0f6a1f0c7a702fa06941e685ab162e2b2459283db87f213fc9f293f50a7a1294ac743d78966415a1e8c3cd079657cc300403d8c26182c01080190c3a15842b287750d1e0d9401e85e50bb2020c04a852e86cb2d241b28b5481bb1864305837f286a10c41e880dd07c21b6a06ec3d70c16187417f85fd001a175ca4e969d074a03745a78afd14a60f6c4f08b212e3e2a0a06ec5fd0bca008401382ff01ba06941fe86af14be559c58743fd8bfa175c17f80210c161874006949d2d3a0e942f2802701ba184c30e87a1034a1344a0580f325b90f5e30c860b0c3a0e9c143969d0dba527400643d188620dfca1a88fb030a182c1e680190c3a0f2c01382eb07a20e9c143969d018a52740fd86a102ea1794276946d007a18045608acd0fba2b421e8c3ff05d610c40d28021079e0f4401380e118e60f5c5a78afd14a60f6c37b94dd0bca0ff496484c915bd0f5e013802101c231cc2fb8a5f161e0f5c378867c8bef008401380e118e61abc2fb867d01aa034c4de467d834a0f3c1e894dd25be179438d92c88bef1abc013802101c206945848a4b13a21f7406892de87ff0bac21881850042009c2fb867d01c231cc34083ff0d5f1bbc3768a4a87ff0694a10916d0fba51b458485e507fd1a06013802101c2069457e8a5307b65a8233ec43106fe50d447d8185034a182c1e680190c3a0f2c01383a7050e5a74062949d03f61a840ba85e509da51b401e916d22ba18043898ac08bef0dfca1a8431169e17dc1d384ea8bef297c0d28021004e2c3c07086f101aa4b4a1ffc1a5079a0ffc37686f714a510c6146843089a32a1c5ad878d164910c60c284d128da179447d8019004e03140fd828b00420dfca1a802b079e10c474783fb09d60edc50e8175238d14be1e5872e89d705dcb4e44d191f600640138589051a17c427880c4834b) (ReplayFast.packedGroup 6 0xfe46994043807245140599011083201c201cc00521a600e4021916904220172021c03906ae423400290d306a216041af858f0cce567c8c382dd056a57b489685310a2e399201cc043007210ac8b44039801201c401c91590842020201cc043000a434c315806d211a00e442a891f10ae24acc0c918b306245fc081848b019e4112081c651000a434c31587ad0f521a0cb78870b2b8245e2067c00521a618ac22d848922f208e435e406d800a434c31580430b261604668852b0c864d1c8bc845b00da411424e823903be215c49586bd306245fa036c0430a564d1c668860500e2122c8ac842100d900e600290d3007e1eac3d481e100720aa4ab7918680e300242c4835902e25f12021c0710086033c9a290a6819f16241ac81312f89010e8ac80b3202201c4896981923163f343d687a30f52033c8228d1d1a3e010c688846308ca11748bc825729aa1b8c370905d199a5b04320872922d25a44853918722fe25a43a686350f9a227448e81030a2214dc281404380e202cc80880cf208a0014869912d0c6e010cc0c918b0f5a164c2c087a908b6125c753825720ba52a48b4891f0ca2579c31a870b2cc6461a067c0f722b102ce0bc800880e344b4004807122d2107c040c179202101c689680712022107403fd5f322b101c6333912d000a434c1a8858106be163c0ba959f211a0b748c38531016501b6203901080bb5314878400980da4044004805d22d201c406780050816434a038d18b00ba45a4004806d20220014869840b228a585c884800521a6404410c950521e10176004805d2d5a462a02ec01922120f2c004806d000a1eb43d5835106be0d9416b8e4d1c6e29cc17282e721e2429c33496c10c42451431e97f8801301b4808800922d201740e88071228a427400290d3221200d410c82e104f6461c323912d083e25bc2c4835902ae5f12004c05d00e2451433a800906b20d7ca7a96c1062501c600c805d03a21eb43d5807122d219a40e3862080e30014869806d0816404202ec2e122120014869806d2022086401a835906be43c4188830f105a4514a58886110aa587c8c380710a9e0784ad4862b22d10026884800521a601b48088219006a0d641af800905c2017404090f1061e058c03f91452962218442a961f230e56a4038977f22d102060049109000a434c036901104321eb43d5858906b201e4040807d040207f483781af228a43840e391690832336c0688c2a838f442400290d300da404410c835106be18ec31e956d230e5fe41588ce280bb0d641af831100fa0c4a004d109000a434c0369011043216242c78009010201f48a290a700ba462c2a982e70a7633da02ec7ab2d5d0026004918b00ba033eb92914480bb00248c590f122120014869806d202208643d6866100ba219412595e304be429c03b906f04c65f8c8bf405da1e21984004918b22120014869806d2022086401a87ab29ae01748c3961f10a61c1c12595e3214e01dc2a7906f0f42098c335917e80bb1ea4ba595d92d5a143c896981722d10026878805922120014869806d2022086401a865710c22154b0f9187001201fc8a281c707a10026884800521a601b48088219006a43c402c865710c22154b0f918710ca568c431958b05ca0d8c1ac90a700ba071c8a2807b20de03c48ac80cf306214cc8bf82850012098c0698dd8838f5764bfc40cfa14e43c402c800521a600d40e383630b120d6403d906f035e03c48ac983122fe0a141318a43189e377409980cf10190d9600287ab06a21ea41af83648797001486987ab0f520aa41589789230d0d9631d852d2f1101c600290d30f520aa415882af230e45d4846406d879643c403691090b120d641af836500de01c483790a7061e06bc17181a1184d0d960369109000a434c1a8858106be20d41b28094879701b4884800521a60d442c0835f2ed20f7c1b2d045008e423416a819d055e063c5ba406d80da442400290d306c6164c1a8858106be0d5cb69820d211a0b5487882af2ed201cc3499045087e45e412e849f2f7244b2181c91f2c8101b6884800521a60d641af83cb00da5b4c8b4862b0606462c3288687123e21549b5908d06ca43c418882e51d250c0e00c91590f5a1eac1e690f103a25da434486730c424114181917f0c86193c38a8fed22590f3600290d30c561954343891f123a2154383936b2b7242340b390a680db0f2c884800521a60f3c878820d21e244241e6914507a201b48c543d186b20d7c3c083112a310f3ebb4869306050f36884835906be24dc18b90a70626462c1738cf087974564884800521a6164c1ac858106be0f2c878820d079a0f3c896840f228a24dc18b905d214e0c4c8c59179092e0b9c2328cf2879f45641e583cd2212001486990f1041a18f4884800521a60d441ac835f112e56ec0b788bf05aa4bcc853831323160b9c67043cda1e2442400290d306a20d641af9169082a106c8a2912d062e56ec8c58311230e0b5c17282b11c6d0f2e8ac835906be5da434483cb22d210548a2816f2dcd0f2e8bf904522b2001486983630b260d442c093250d2641bc8bc825d093a12b411c846b1b2d0d5e00290d306ae442410c820d202243c41b2c04707bd0d5e00c800521a61eb43d5817320220874107916921e2074499a86690c4218f4182d61b225a16241ac9159083a5f12181d17922b2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x430c00090fb00121eb43d5835906be002c7fd8219006a001c871805f00ca011c033916706220b9432b89fb1a02218442a961f22c601ac310866d22be01c48a487471e321bb467a4071883a058c88c406b8f5233fc00290c3006a188c32386412a2e44648ae841d0d6645243a38cfa80cf1eac1ac835f105a19c4187879880cb0024000800b000e438c00290fb21863fec10c835906be0f448b38065105a426c187843880cb000487d80090016001c871800521863fec10c83d122ce347c02f8035226a019426087471a325224aac40658f5a0194399948e80cb45240358d12800f16241ac80652f8a3fec0328047000e446420e85572291001e1ac835f000e4524078905b094209dc897406580ca15344b74065800a430c7fd803521f608643d4913500c2011c047882129522154b0f916300ca446431b80712c09019600287ab06a21ea41af962f0c8e0b543bb40478aae033a005c16f001200042ab9149000a430c87d859306a216041af800b0e7a457403295f1008e012c02282d5210250d488c8497206a0abc0c78465176901968a480f320b5002e00080090aae16241ac81ab2f8a002c88c804b2136452400290c321f60d442c0835f02ea0b548409435055e019489a95f120b612ac0d08c6680cb426c04290fb06b21ea41af83f7062e10948b38313118a231c17394432892318c71d8e351c722ec4b6187112e41002e84d9149000a430c87d835106b20d7c1e98103062e05d48b3831305aa420417382af09ce38d2003c0ef01ea416c81a82df0c0a1012000c00903f2002400281c7000218ac31280b32002431a000c0010012019c00381c7012e0194c04805f05c2001405f800b123a2494a8e95a301ce039486840e780be0014b92879b0a6654fc85d80e5806a023a005c6550f52002c34240bf838e019c0038001012e602418180e7017e071c0338001301219540e4885501ca5852073c00900ce001c0e38001012e0194c0482ed0caa0c6c3d48acf15960efc3438a91123a0db41da8707114a0f8ca219451157d02fe0338007038e000404b80bf00c90396004806701ce001c0e38001012e602468f8655000a1e8c343891d0e0e0f8c37a8229229e432c7e4803503c2243c078836f01c902fe3c28f3c812f001410b821d215d019600081c7000e002403380e7000a1ea403290cb21d60efc32a805f11721c1c3fd891d0e1602fa032c001038e001c00480050f52193c04b805f117201943838003123a0efc38a8ffd0ff61cf4863409780ce437c07d800080cb193c45c8707123a1ea405f800b8e1642c2000c01903f6071c003800900ce039c18d80050f463fdc7f390031fc23f041df81c90caa1c543158211017e025c48f891d1fe652a442a8707126201947ea807b03be029c04d82090016000403481e1121e3f741b78235105a40340f981f504c2092c12f95630526058439e84091ffe1854b97815900a23fba125c7a31d2e39f43e786f5076a58544528751059107ce1b7800b039207cc176829b04961cc437d424b8d3e1a6cb1e4209800a3f841088655017e247c42a81df00f618ac2fc892683bf00147f087ad0b2616043d48fd10076077c4878fff046a1cf416086dc83f7001c0fd406584c6019449341fb8b120d640b697c4838f010c0e340078086001c0e3d14902f203ec7fd41af835e108420d8fee835f60547fb400780ce001c86f842102f23f9a003c009077e039c002858906b21ea432a80070006453c31582110ff61c2c39e8683229a247c48e88550e0e077c818817908023fdc75c83e320ae097c03d94652ac5001e0218007303205e406740078842001c0bc900c800f00241df87a90ff61cf420d8421063600142c98581000e1d740b18497223a42dc1088d0b1aa63544694839708d218a20b1c7ab0f52191cc02400780120efc3d487fb0e7a039c18d80b302f240243a68655039200143d187a920063f847e08fff04221a6cb78891f123a2154b0a8707000e002c5ac8ab116a6243c0f081f70f9e0db41da82ad2f76229a073c3bf0e6607ea059c0050c56189c86740678012019c399903280cf019c38580b3001101ae8af84a92269019e004804301ce0c6c2c48359077e5314033914922be44d4254816310762042033c009008653141df80e70636001403380032262453c035821d1fee5da40d783d702c501ae68f8d130dee12cc66d827720ad019e0048043298a0efc073831b00ce01ac0e3883b0065080600290cb043a400a0e3c16309520f74801406b800a164c2c485810b1e3fcc85c913b043a347c68986f7095a336c13b905280cf5da40b181af00d6019c89d41af80e6082448c4163801200141b1859306a216043d48f271e4a3c84768873d15e2364c1cb849d1b1a0ed47888f77114d039e07394c502075fac2ff40e7a98a22bc067c40122923fec20b913481670efc0fd40819ab2034c61c407fa1c6436c20a90de80e3078428780e6808753cc00440398072010c70b86ed1c35010e37b86f11f4d00e67ba8e030dde3dc2004c0710072010c8b48009000a434c0599011041e43c499a830480e300e402191690012001486995ed0cd243c410780808073346c02191690072451403886652bda01fa038cd1b008645a401c91450b12163c03880cf0aa501fe896840f00fd033e0b79011082e01fa038cd4100724514036cd1b00bb) (ReplayFast.packedGroup 6 0x744878833904221a448b445118c3618540e881cf0e021bbc2519479220243a410690c88947128c881820d21d5095e1c2812104ae5152281c5bb0f910c2e1cb945d2cb50c1e185830706cd0b3616681aa89c7185c36f40a381460382268c5a908a615e2265c011299912ce1c6968689630cb43cd4487890e11ec2928596895f342c5c181b3186512ae6a98d510fc2342a1e8c10d03210bb62da83d0836b106c0da425985da5f0a064c7e3019106be12c81ae80af0e1c02b44858b765d4a1aac5d52ea101ae1aa806a8167121405944a9800a431a251c00521950ce600290d284cb0ce413242f787320bda250c3812d6512761b79790893317349be42a186ba0a82247c5cb2b5511ae1bb905488d30e8436042c7800a0b1a231c31b26c101ae1b1806a88bb352c3f18d5288970a8c0a4956a887f1ea4bd943cb8dde0f2a21cc7eb155d10d63ee8b56885f50ec14944078c361854aab43dd853624ea1e5c6f116150c1637781f127010c0e01283050796101ca4b842f0fb60c0c1ee838d0b7e1962217c3cb085e2aba218c3ff155613a41d78430885f101c12c83cb060a0ffc0e183af075a51645368a5114fe2cfc1b4831d2a462294a21842e88670c7414d97c6880b28540e1898887970c1401283cb080a452c3f99793070216fc3259336880b0c141e5843304b210d41d3838f0b7e0e04306861f037227bc4dd89dd0b8e1bbc3f184e903325164a4986a7080910d61dc822288670f2c182915b079644da218cab7148a07345554303ad260c0a217caf528a229421eec7db044610bc1ee8aaa885f1fbc3f18ab6880b1dec3e442ed85da298c1908a60860b00942d88407071a0c14b2e87f10f8e2562182c407071a16c421587c90d4e0c142028259071e2d145ab968315fd0c1618287f5155d0c165578407071a096447d83a71e360c14148442b8c1a187cb238c86884b14348e14407880e102e4f181b11349101e20083cb830e1ea41e5440596ae1f945a2440187ee2aba182c7f106090ffe1ff89c5038627621ffc1b9036e2a921fec985133e1bbc4d843fb8fbe227a0eac32f03a90f8e1f18b5687c31cfc12e41d583aa073c1f043f7837a26921f1c7e116a10f8616a81291f410f7e098853e87bb1f9c5a643db8b7e18ca1ecc7dd1fd10f5e37b80d728890f462779132879f2d441e6ca730ec22c4a1e5c3a907950c460e881cf06210f2e1c0947886cb259c4b5887111525df419d83b486c304c48ed43578d6626e218bc433085d0c468e389f8855b05fc2e982ac860b005c012965d0f8e0312181c017004a03042a8978285db0c7c1918a7a8583168c0e442ad88a658a213dd7a9050909660c287a9071a51e2125c24b1376034c5244257802e009406094370189092e06880d5139d08c63ef8fd6845327dc056897e84132abc3f68b508403131cb2741fb8db21fe2061c01b0022030a0fcc4730aee146a0fac3af29d907ce2e584cf03bf0fe425e41c982fe112a0e3c37f0b66207ca1a8cb7003231ca048c093012200b200cc09b009a00620d7c5b10bb20e34a1a881f2dc253b40d5809b0031068603d94cc82c35c4cb7c415f89362df4001415989fe170c29f4103922214ec4aa40e780a247941fa86470f9102ce351809f08b1006600c8258812f00643b6408f80321e4203fc019086901ce00c944c80e30064118406b80320d82033c0191125019600c815e80c30064a5f405f80321b0a025c0192a1100d600c950080670064310402d803200b2004c65500be086401a808f0c5612c2003c7f9044500060048001000e00cc025855700c25fb4030835906be0c3cb92806702c601948aa841b225101960b1806b2fee0d641af830f00ca33f2035d0df08364362033c06106b20d7c187972500ce435c87790df211e1084173806b1fcd019e030835906be0c3cb92806500ce06bc03597f72fea441a035c00506be0d4416b858906b206ac187858102ea50d40058bb10362318a033c35f06b20c3cb9285890356019c0bd852b000a0d7c1a882d70f5233b46a88cfd1a765fdc3b0918280cf00141af835105ae16040ba943500162ef40d88c6c80c300141af8351080219e408195bb05ae01fc1ac816f061e01840ba80670016105471b90f522820b9c84a40618f561e643cd86050ab254aa025c001000e01ac019c03300020d641af80730002039c04b8033000e53140ac800506be0d4416a800b1b9a393c247982300fa012ca2082010dee391a025c005009643d485d913f228241ec0388634809702cc002957d123e247442a951d00963f847f5936b1fb1012e03095290dee012cad34159800a0d7c1a882d50f5616241ac87a90eee1814a7197c481cf025c2c4835902d65f1204bc0330012000400394c5012e155c200409786b20d7c039c07302de025a025c7ad07b100ce0048007298a074433c83630b260d7c2c782770aae039c039976902ea00cc052804b0205039e2008032809700640b7804b2bad039627f80cf8b4a5a0205fc04b07dd025eaed8313040501c6a6d936a80d7346c032c00500d60194859406b800a086c10a90ae80cf454c87b909711e641fa032c21b0422435a023c005220a433c10690ec8087010c0238d630d62359a023c6b70d66394a021ce571ad61ad473a40078086001a005c005001642cc86782b320e5002ea9882b1056a41da003c019000a)) (q (ReplayFast.packedGroup 6 0x269c0be88fd0a6e10e447387810f1a04c428d8a85021e17fa261c1b30bea0f0c1e483c52b5a0dfc08685150a36238c47785f70a7a05fc3c689c28947128c2d7852d09862baa2fcc7a50f0214da296c5af09b62b52251c5b30b5e128c2ad852d0b9a147a296c5f90262269c2fa83c907860f1c3d388fd11ce146c08785fd0a6e1e040d985f50a1e156c29685ff804e29d22fec55b164517e62ad85f31645128e0be898d0986128a2fbc3c9078e1e9c2e688e08a6f0f241e285368bab156c2e685d5132e071c4eb45f58ac22c522f9c7a70b9a10e22e8c5a3020311cc080851a8b7313c42f8440b8ba6102a2bcc33922d61f022a8c3c307920f1c2d486b125ad128e0be8992836706cc558443987920f1425141b383662b8c2a885d9087213c42d785792b062d4a2bccb590ac215e458a459380a251822bcc1bd0fc216942ab89a72b5e29d221ccb47160210e45ac456bab225334302801107e1155e1e183c91bc21d84a974551836e27920d9c1b316b1153e3c0853c8a6f0f34afb41b38ab61e9c22d83c307920f1c59185cd0ac22c542d1852d2c3a27940bf81b311c2269c47196470a32146c53a810d0ec214be7178b528a5b2c5459185cd0f4e15941e183c9078a0f1c3cd8a850f1a14f447888e51136146c0be9125021a269caee947a8a3f1744579451787da501c32387c08a27572428d44cb89960fba21cc3970fca596c46c84388a23131c9f944a3879a23c429f448993e2071c4d944398ba20f141e386ed2f4110d62ec85b30be110c63fa8381075232dc0b883c08857589c239440b878a0f1c06984b6880f0f0c006875d07fa0434987898d2f262682202d3a911f910063ae800c87ff0deca9e43fd8a3e15ac29143f787ee03540688ca887ef381c0698c5a87c75d341f187ed0fce3efa1f1d74d1e161f7c78643cfa74e4874109937a879b0f1c1e4889a87971b1c01943b98e425214b6143579cda3e443b08fb286731224a034325871a57a2188c6a70fb65a4a182c2252e790c0e11290fd114611aa176c389033509662d2831f04af0a6cb44424b86a651f200cd65b09aa521a00bc0170031024600b8090838f005c0e34097802e025a047c017011d01fe00b807e80e7005c0394065802e0192030c01700c1017e00b805e80cf005c033404b802e012a01ac017006900ce00b8032805b005c016406980d257d2118d6190f8908262bd81aa83ab0e84a2d41d38b0a14c20e8c6b70131073e98d81cf26e6083c90a41cf843a08448ee40478e861cecb494029a3a64da4996820f23dd0096106937a80434e9c9b482112659007e0108ec32646085c9a84017860618340e8861f004a074c014828d003e1f6c1df83bd07721cf400b818528f216042c98001266e0bb47d0877d079e011c50c401f802e007c5ab4017802e102a00fc1d300520a2c52a802906fe1e9c18181d3002e2864146801f147627a4112817f03722ce4b238515160a29e454486f706de57aa00fc1d300520a3451a801713c600a40e980170c3e183430d828b0c2a1afc50c81b901a20dfc0e78b3307d2591c21583cd14e6076495540178052074c146828b06060ea40c3861b0c2a005c00f81cf004a038494f870929da1624a3c837b06fe03040ea8a51142628ac57a8b3f14da266c37b81d9015a49520eac1bf135626144c089b104622642014c1d30606185400f802903aa095c12c840507fe070c54c84d304120c1414483af13fa2884b6a9285154252f4549824b039e000c99e83f909de2a3a182cab71532186c30a801f004a291438480e101aa59ea13dc59f2c6e378212cc0291665095e01483030ff9092e12b81d914c500a61818b510052591c2004029955e092c557830307ee0f8cb0e85d9030e183430f83030eee074c0e880170052073c2d985610aca156c00096030a1a165c13d85f10e860c14a1a8349035651940b791c704b228041e7938b2746106c9cd430583a2073c0b5817702ea06ac8e3838f04b227f45078603062109ee00b801f005200942788ff883a72d140e981d586062d420e9c1d503a60c0c3fd424b836e278a0eac1d308020c0c0e981d50872186c3068185071250ec36d824b0446070c1118a930d6245e421894788497183430d86db2c8e092c3588ae08497183430f8777284a06641e74229875e1764a3241d5852e074e0e9837d06fe0ef41dd8303086a186c30686dd002e009406081d1039e0754125937e83ab27dc11486b3250d074e21a830504f651e42c481d503a6009494f89bb13de26dc28883bf067109ee0e9818713c507560e983030c36183414386dd03aa061c1ab82d083ab0c0c306861b050e1b740e98305086a0744a3c858903aa09ec19286b313722904b94827d144e1bb425143258952439c10690fe84f7162414389b7143e27dcb9486b304fa0c9450541d58606183430d82870dba0efc19c91790d6627da0e9c1d5060a074a125c6b31469074e0cf801f004a037c0e881d304f507560cf83050606186c30a860d0c3e1afc0ea861b0c2a1c0406881b1049651e40c283fd20c5092e1e5906683ab07540dc8a5083ab067c0d88985030a4c3c0ea8123085651e41e7824b20d10c1621a861f0c1a186c1d48615074e1afc1d284070772144c28b81d1138226dc18289ba8a2f295406886ef25bd144e0e88a8b13de297450f80d103e24aca19cc6150c1a) (q (ReplayFast.packedGroup 6 0xf141e384df08e6232446688cb11de2384473890b02b205fc28c85e302621d743b087db03665ce44df42098b86029c1e183c9078a0f1c56c84df08e6232447788e10a7e05fc09883fc810b066c21683c3078e043409181210846082405380850b860b9c56c84df08e6232c48583df0bc50b9e04285c306fe10b43d283c307920f1428d840711c6239419b834111de242c780815905ce155c2f184df14cd0b9e1e1842d0792146c476881b0fb6178428a831314fa299c1738be0810b02145888add0626132457b44238242048c0428423162229bc55384050fc22d02211c1230242108c086842d08e2070c54e44718b860f0c1e4851b11ca242c21c84df0bc510e63f687df1571108e0428add152a2b642118a6684130484091819b010a082456e8ad914ce10143ef8aea84130484091810d085a02141e183c904122c44537851b080a1d8447387db12ca088c6d3828d14590826a4f857b041206e44f24209875257920cdc08507860f241e28ae71676137c2e1859d087204340918b190a360c4c47180a7016223bc51e853f071204c40e181b903362ad410489ea8873021459d84392fae11c221cc085167616742e184df07860f241e283c7014e11cc46488ef0a7e04c40e181b9156a06cc4f5442d810a167c2d48adc879b02141e68b110b462b72211c7ed0809100604781b2879b166c2ce8ad8864f0c9c21183cd07d2035c20081c3138d10061f4808507860f140cc881329660d2c1a480b72b8e023c01681a700f601bc3fe83e3277e481c24580fb27cd0f3606b84230b7a0f344e9943b102628a40e18a9d2b5a527c08b80b715de023c2058b1d07be3f5c52643cd81ae170c21184390b3e170c2de83c307920f141e395af1026070c1e68a65137e56b4a4f810d016e10b453443cd8b3e170c29983c307920f141b9840508021d842f0851911ce25943dd86a70dca454489e9121091611ec54083cd207e03d4802443993d62c6421c847183862ad221cc8130b3616f41e183c9078a0f1cad6949f021a02dc583842d8a36023c26988e32b3652d406684b6884706e406b440b875e01cc0d344058b4a155a200c7a507860f241e385a50ec21012193c085064e1f6c35482230fb61aa42e1840115621fbc5a344018fb65a4c1e183e91c5e525c647810d092a100420584071629102e2f0911288031784887432787860f24200979307d238bc08680d70b862c542cd851b11ca242c19385e2880f0f0c1e483c70b36144a200c085166a070c55843fd8366274a1fac3f50bc508261d4820887eb1ae423943df96321f7c58e432789d2134c57d40e7871a16fc07383db00aa0c9c1fa864309650f3603a96e3085906ce1d482092b59035e59a80858ab6021459580d7010a14b425181b30aca0f1c56789b309120dfc58680d320161454546431387860f241e385d081af17f40d9808501ae173c1e68139151a0e9409885f50b4e05f4296832d0a2a2f941a58b5d0bf20c4a1e6c5f50b4e05f40d983c307920f1429f843911e21e944728b5d0802146206bc08513e2021425181b30bea0f141e38c73196e03340988427161902160d985f507860f243d383cd0b9a035c0be85a70bee238c04285f30a6e146c28c81310f1a0434087875d196e270c1f989be810b15940cf808301ae0f342fa85a702fa17dc47188c5094606cc1e183c9078a108c2f9851b010a04c4086810f02f60cbc53a40d7934e0f7c2d780d7079a1734296840b03650f7e06b83cd0b9a14b425181b307fa101c1ef898d0b66102e0e384c287bf035c1e685cd036617d41e183c9097e05fc20588c9119a23bc47383df0b6656b4086851a87bf06cc1e483c512f60f7c65b440b894606cc1e183c708e211cc358840a897f035c1e685cd0f4e128c0d983c3078e17dc2a888c908e211cc205c6b7014e23ec4d0828d1305101e0d983c3078e2b9c4d688fb038e029c4f5847302fe17dc46443fd879a128c0d9800d0eba0bac35385cd0bea0f0c1e483c5078e146447188e911de17dc467853f02fe11c40988cb71395035e1e685f50b4a168c2e681b3078a0f1c1fe870b0816147c4c68ae7038e0a2c20389cb148e238c06b86f7296a12fa28fc1b30bea168c2d283fd081616641e685cd09460f1cbc984f1135a2164a1d828b13d628f452d83a301a61bdc11296b488172c1cbc98ad487fb2c041e685cd094606cc1e283c707fa238ca5a84b7096a03343768c730816277a1fec5f50b4a16640d983c316a600343ae83fd021a56b44d343cd8f4e128c0d985f50ab60f0c28f89970baa16cc0e395ad13ae04341e685a5164e0034579840b0eba235c47283fc879b156c0d981c713ae05fc25183cd11ae102c579451f8f4e128c0d985f50ab60f141e3817d0b4e147c1e688d715e612d437686f7163e0a2c527451f8ab6147a296c55b164614b44d38b590b9a1e9c0d987f70fea1f6c2fa817d0b4e17dc1e6895f12e22d4c5a383d91156295c1438a368a5b06cc0c685b3038e56b40868b59036617542fa852d0b4a1e941e183c9078e27940bf85128a5b14f40d944a3836617d425185a50a5a14f63fa8b528a5b17d425185a50aca14b456584cf160d14b60d98381094617d42d1856515c61f1c29644a3894606cc3fb85650a5b2b1c2738b46894715945638b590982128c2f885d90b8206cc2fa83c307920f1c3d385fd0986) (ReplayFast.packedGroup 6 0x56b4b70838103c60664a33949f030a02d478d808f020a566c1df971b048e01e4b6e96350eae5cea082c02d020a041cb74822b087d147e01c85bf084e56b41d483812f261fcc32983250a170f0423ac1692b35109e2fb84270ba200e4a4b850b016e11d428cc7f10cdd11d601c85d10a3211d2285c0390ba214640d7850b0525146621380390ba206bcb2e82948a175974717832502d6565a23ac1af052510b621684b2835f0ebc0d741dd8a3e21920edc0b9005902160ed81dd010911ce37895768677171406a82018de20802166c1bf18150a860dc81bf16cd08261d7822b071217040f1840b00e6023cb82944e83c7051c08b82cc82bf51bcbe340399f5200ce019852f007104b630494d28067082419d8033078a14f2019cfa50676158419d850b0412176409685650a5a00e428c8cb70a720a1c7d58001074e012463980d9011e03340c3818d04fa09c413b86970cee51940b78473238e075c99f8bdf0066101437296a702be17bca1583cf0e1a5092019c5af06f65b2c95481e306ce17bc01982a10d46126a239ccd32ae634ba096c33b041200e42858cb718e60364047802f031a14642fc80c70dc211cc2ff818d0aae033412f83790aa25c849438967077e09f413b8f5910524984940925b025a138423a80fd0dd6107c4a945f984120a1c285c0390676082428585f9078a14ba2fcc0390a5e0cec10485652c3a31cc7d58fa51c321bbc34b96c91d76350479781f10cfe1c149ba450b8072142c297853d867608243fb8039031a0ea465b828d0ac25b2c0638557080a1b9429e873f250636e435b8f588a7b49dc07d816f2345142e01c850b0a5f06c4659450b9f4a0cec104851918e603347d58f5906663862238d27701f6468a01cc33b041200e4238850b18160a2ca1d85191f4a3eac7b98cb31b72034cab9450b98160cec104803908e216ccb23837f051614642858287262d142e1f486e5080a0a1c30085f90dc24b542a88fa480730cec104852f08e2302c1f49647261e101437280e30a1600e427892cb02ea03ec8d9452f867608242388c0b067608241f49647080a1b9429785191c323d6414697371b7114beb2383e9080a038c28592e10fee00e6382803925b511c60e38c0a84133be40de8ef9067611c4297961d0a7a302cb0e96470ac20822300cca519324a1462145ff9b6e3d5c9428f708bef11c477c42099cce3e2c1048eba8a430d24a734471836e32ca216c75d0a41109e77c81bd1815108e860843486773e8c0df8c0b0ba20ec40dc847108460cec65944238516109a19dc5d1076211c4145833a880b17dc733433b8ba20ec423885f306fe0fa41d3828709f211cc244833b0ff25b2a19dc4a30612000c216840506760e7421145d19f46070c77c45c187122cba244c37f0ba1101620292851eae1544b4144059b6e366c376840488e73dd46dd92851eb511c677c8fa3037e302c0dc8cb308e20fa41d484730c025284ad794e70b82122470c85ff1ee63f5c6dc45d1a8c61744b6d460b86265282300ce191eb224d46dc4471a8760a3423845ff9cd209ec7c6447188e213e421387f90e0a00e4a0645fda9063782200c0b5080117e60698f728bef1d847c540858a3e02122fac4f924f517ce2de94a1102656b405b8117011e102a285c50b18ae0354652424f843e4782122c245049e0d9a2eac1b9196517462bd93168aaf155c05880af1729155e6cd80ad17d5154635886b31b35150e08f80b92fad14f61cb83911d7914de3d594ea8a5f1f847d5452d89ce135478e4085810a23fa28fc0851019146e3ee957286671bbc35884e1127e1c7c19a833328a514667d287dd1f55144e35885a90fba43e446488cf2886259c37e965a8a1703440698e02898701cc3da42f385360bca25fc26711b25142251c4d309be3d0224ac4df08f112262698f7288e71f7c7d5447189d2137c7ab44398b8a3dd2216cda31a5e076472d44278fd23e92211cd731c623a7475887612e4d101e14e9766880b171c3f496ba87fb0a7441143f5ad92080c03e959a87bf1ed401643cd92da23da1e4c3af03ea06ac0a38072802f38bc00b9496878f16fc32943c58b5e13c442c43c39c5e045ca4b96e1081602dc04740d78c8e0fb2042c0d7037e02121a0c8a32d2d0cde4018222864f51bc2194243aa0e150a0adc2e70d2101561c680550486056c1ed4313816e02ec01642e78c7618e425942cb83320d24b6a4209863a180a0cdc22503a9021604289a716b2035c0cd8b230fbe171c0dc89e514625b541a481990386167c1e183c7153a101453294552b5e029c10483f51529082626f8a9480ab0154b17966f0965066e4d3852f03362ac40428b2316b21e9c06b85c7021a269c0918a31162a27940bf84068337070c06b415ba3ca12ca0acc5c505950476285815b023a542a042c9a701ae0c9c04281591c5e170c04283c307920f140868123079a2b6428d88e311ca23bc485853f02620cdc2f187db038606e454a89cb1e360c94acd4159864e021426f8e2f021a048ca4b80a706262c52042c19b010a056406b85c3085a0f0c1e381c3152a137c21c85e308f2242c51188cb0712324c239415981ae0214beb83e9033610b43d28209085a0564173833789a62b52173c2e70372272a173d5ad0af60f141e381b30752513c09880cd084e2b520acc5c32fae029c3d283c30792)))) (q (q (ReplayFast.packedGroup 6 0x43ca4842f182720bc475f414982925e92107c20f23a24d3c10b931e8e734d541df932882170d2c0854737802a00440b247318c0a079a107c20f042208748ef420fa6ee083c90c472f8e5e1cc410a821f23b91cc69b9821324291cbe9d091eb042e4d8a266cc45099a31a224cd1c70e5d0a8e1b782250931046e151811b2cbd1cbe3178d168e5b471c6a2472b99d60a6c67c47299c463b140f88d488e4f56944ba44cd83b230c20efc4cd03bd1c7634b93268e370ec438cc6fd1cd9025e36a809680a70e342df969900a51c56b6e874a89331bdc24c471183b233e2188c225110e220c43888a704820c44330470f875a208a365c6cb0ef51c2619586fe8e030e5c48246ff853a58ea37ed7d31a891bee4238ebe86830d0423b44d989b2258237cc119024a00b237ac5bf28ce5a3cb4996b117750ee637783b88de7114c247956921f916a62d887f50be111ae22985a90f4a1adc05890fd2c52234c1a1887508d51baeb7996908a23114c37685108d3f172cb34456989c215a22e9c6ef0ee111a6133887f08d1131e26385d30d3d0d361a6822f266d15a680385692c551ba6abf81ac8dcf0a2c6fe46e3815a35c234cc699183d1b7e74083f91cf91b76b4b8df28db730743ef8c1e8db30ca4aef46d7845e1ab229accbf0192317225ac0a9298d0cf63d384530dda5204b2d84b50a6a0cf444d46d1aab63a1a366c4c50cb91b263c680368d8b227c5d0945117f91b0e48494431bde3c34a288eea8d83227c63d46bf8dee2ff221cc5c308711af662e86f71955190e32186470f851a6e34d8cc68d77034c775468f9b921f8c6e2468d8d1a1a3a35ccdc90fbe371a357cc470d6e3302356c3ab2a791a960588b8a8d4739dcb488d688c37177c30d96510fde3eea350cc3303b2312226ec4dd08f11a7e112839f08a61bc4b5b469b8fc632fa34cc7e3182d1a4e2e385010fa11a4635a8c188d1f3eec3f48fbe8d1b1f8c3ef8fb88d130e843d38dfa8d0f02c40578b9a8d0b0894baf468181622d7a33ec6b10d6a312a33ac0af01622e1a339cbfb17521bdc60d44d198aa1bb4630446f8fba3922199c7dd06650ffe3d284d086171f94185436b874a0ffa0e6c7e3039900ce3d7803286cb0dac1b2446d88da11ba1c5c38b0da21f221cac393072e0e5463046718bbe0f8a335c59d0b363d3a334ce892d2235ba330c36b2a451976280945087b71bbc774405383da014c02783da8cb30e94352465785ce1a3a32acf7f1c4a1bdc7dd464f8c9e38aa328c0d101a63822327c7df1c51192e6a987df1aa118e630e8e0901a6317231ac3a50a6d188e15892e683ff07fc31141fb8da607ea319c0d5185d189e2bd957a8c4b182434c46238f2a0c5230fc4d309be39421e7c4d309d23dfa116c0d10c3d086610c80d10459086665780d518c10096001802523ce083c9af402584324762010c021004a085410d9322849f0f3c12791ef042e4da2310c0030c42086c106936c8c434e54108935e804b00949a8461f81a6382a116c0d31c19029611680a48c3b03540688caa8c373c343f18f04839b13a40e6461989d2137c5f740978b76025a30bc4df17cd12de2e28453098a12da081c65d020518562698e608c27166c602451f8a3e3312306c4d309ca13a479046019dbe02bc5ec45ffa5ee18f48e345f98d92216c25945f79c16034c62f45d59c863c2c3b08ef2854f0a9c308960e849f093c1e745d1a78206d437993b68aa70e5c1d08dd282ab134c2a9414b82aa052a0edc0b503b515f636b877a8a5b166c296455389be3d2a2a8cbbb09661b44400453d89a6137c76c452f8b36167464b452d8b3a3d52162c4d309be3d1a12ec4d309be3252032c1b9037e01945b682c5050e097228fccb10ec231b20a5c14b00590b16032825d058a0a343ed81b91e36147c66187e91991147e3ef87e319810e0e66387df19890b160dc943b00ca327c0dc8c5d03720b1466342ed8372331a162c4bf19550976032813f838606e464440b3897e320a032c1870bb65b7c1628389287602cc1d7822b289e06ac06c801700ca02e41c1819505da014c2c0825d06ce0a248bb813e816728c405942dd873a2832052c0b5014a15fc176411d897e38fa059d6d92daa0d4c0a882c50712070c08e851f0596176c2ef852f023a5b64b6f96c9019a5b541c782cb2876176c2ef82dd01661ff4a4b874304a25594037855d238e341c6878cd90a5a3412059c0b30dca3bcc7438e431a163c2c3b0831f27650476b6a83530b825b640a882cb07125b7c2ed811c8a5f1f6c05983e285bb50ec40080b31e1a3c1476f8def06663c2a08ec331023a5164a33812128aa15f405a802d00f6154cba5825105b914b67b786f729c1147e090817b05aa157488840b3830e16fca4b9693177602cc36b94c885d31bdc1749450858b28c4aaa425b8072109c3fa8105059a3e8a082c039084e0e043d481850b7e0fa4a33949f1c5e04149a08bbb0a2a096c16296dd0a3e0a2c126820506ce0edc39d8175238e350228fc039020a109c1c08e2f0a3e05dc5e1451f8072041478d44e382a61b346e782a50f2e1434b6e8247096510fe99b809d06ce041e162813f0966182427141058072109c3fa8105020d091e05985dc820f17547d14105807216fc2138381075256b4b7081e3020a05ac2054105820a147c1484105884e00e43d485bf0752) (q (ReplayFast.packedGroup 6 0x167c2ef87710f99066e00f859928ce184a014c5c303361be200fc01f28ce15ec1548693002e0ebca32801f28b21c8c1548693002e56bca2a94670af60ebca279561009e568415094630bbe1ff4bb982b922ae583c01481c31a15064e02291c6803f0aa41508b61002e101c1508b7716c20aa400b83af2daa109c0e081a50f36177c14f87fd0b861374a2f86f9113e25dc47585e30982185c00f93b50642554a00fc3af02e205e40d386ff0e76064c13b82c7003d0a7e15482a116c2005c2ef83870a920cac0a78057053d152615084dd03820aa45b08017075e5b5421381a5054207042e182a916c2005c1d785df0df2227c4bb88eb0bc6130430b86cf0dfe1dc409885488dff06ac3e187c68a93170c44f897711d6178c4b988151fca152237cc1c317810a7e1d796d5034e036406d86f902f6159cbae829f01211a4e150813e880f0cac20344dd85420a5a0e0c1bf03862f720d2c1a503821e3a150c37b05520cbc34982a1002e5c2414587af0bbe1fe224ac1bf17350a863f495af0d261ebc0dc82a9092a160415085330b861bfc26e87df0fa6178a26ecc4d0eda310224ad5af051631242e484dd092a327226ec4dd193d1a4e19782a90bbe1a4ca2c87c9002e5d243f6c28b0ff11f2634981b928b23312349c32f06f60aa43f483a9002e5b54b84825b080e0a2c3e481bf183e2ff45e584e90dda1a4a364c7c9037e307c5fe8bcb09d21b223f4c1b90f291bfe19786fe8fbf2424485944328921f7cb488c751932227c65147df98fa332444f8cb48fa7134c65546818d02472461f46d7853a5c4436b86f88fa352bca2347c9837e305a36bc18b0dad100ea7786270805008ea2a95af00465dcc0b245298a521f223cfd44f045e1e7a30bc1bf0c2d152626985488dc702bc37147cfaf261dc23e6c1bf17b5025e3028607012d0f7e13b81fd07bd1f265ef852b05b510e62e384388f8f069c0d595712bf91f0eafe80510c4d1f0603e960e8e9f134c3a747bba8264c2c29d93e68f73134c7c247b58b8613a428096068f43455c3a580268cb30dec32c42a1802e1e8401c945905411e863d081b9002e1ecc032858107061ed43dc84bf18811ee62c080170f660e0c49a806507061ed47eb8cac8f6b332449a8c4c8f6751643ca47a183721e823d6cecd0fbe3b2a3d0c0170f411a8e35186f70de2330a351c6a3195d1e8664f95af0f2b06fc5b6476d8b8e167c269865c8d471bbc6544615844a5a8a2e9c6b306ee174a26ec7e909b9160600b81b918b90916a33858102420614197837b074a0a7412295de837731740dd8dee8913134c6f4419b8a02227a00bc1c3002e37446f781bf0f2a2eaa0b4c78d1bc504d6377819a823b25c401ed4490d46395200bc135007a070c00b87a3051a390a00bc03d0f6a00f473c8135038600f40328489023a02941d4837d03c60414a1d94c1019a1c142ef84f902d2525c0ed807b00f238bc3cc801701ce3c6c3b685c30c2a1bbc06493c5261248349b793e112ee0efc128841304a64e6401295448c2b394c25f8e5e891304d401e81c3051a047223ac78d1c6d05a6a1d94c10c3e39e47ae85c30cba3982052c543014a023cacd411d9c8a1ecca1d811d1c7904d6148803d0f6a04d43ed803d0f5a0dfcba487a10f8e38bc1928474826b0a4409a803d037e1eea09ac7b907520dfc09a8e2f0fe619bca4b9709003605a4b7441358f7200f430a861f09120dfc3e183090f820fd40b983bf026905ce0b68173036504d600f81350e8a000a3e1c37f2e921d1c3a183090f820fd431047c1999633bc49a8ce48c2b1ee41bf83a903c600f42de8813294256b405b83130f32023cacd80790c2a05dc3e04135803e1d1409a47c186fe5d243a38309004a33b23ddcb89177e3f5c5db47b9807a070c7228d611fae38fa3dac1bf17791ece0df8bb28f5b00f40e18e428f4739e43f18e728f4339e43ef8e768edb13a43b6479982ce1e16b46959a82bb01e40ae424f805245c412747678cfe1c82334c1bf0ecd15260df8bf687b71bdc1ed403d838606fc01e41a58f020694368403d8a921e5401e8c1e84a723ac468943f0bc500f63ca83a92d9628c412d87db065e177c334828d0ff200f43b9976d04a6592201ec78512ee23ac2e18767007919a61d496cb0cd215b63f98290807b178c2b6859b007a2fda334c79507525b2c3ed8a3104b60cbc1fe86c512ea25dc40b88eb0cd2158c5fe86f71fae03540f98b8e8cd31d8c33447958752519c2bd95368cd3170c60385e28a93177c2a483e328b22f622a4cbd91e1a0484817857b28c65164ad791bf0b8e0e8433480650a7a1b442a44669824240bc2bd946328b256bc33494548f2703ec079922f2b424b8a334c5c7237e14f43ac96d9084e19a42f147919fae2f42334c9091216510ca24889f0cd239fa3c7c78d17951e2e1bb8b9a8d271e3434942cf87520b3a3c3c6f11ddd1e160648c168efb1f9c73c4771870e1dc2262c4c50bc51ddeb098f868eeb3e243788fbc8ee31dcc483973510011db62698e5e8ecf13a42698bfa8ec7134c5fe461789a6185a3afc0452ae1184e2d086128eb3223cab047518ffa5dc23a7c1bf17fd02e60909455205e02e405a857b011e06a4bc3817a857356bcb259454846f0a6c1b788a7046e220c15c463f85360e6431f42378f4a229445382c9289208da3a4cde10ec2) (ReplayFast.packedGroup 6 0x12cacd856309f618340d087ba8097040c14d813117060c7c0f6403f8522007c29982e1024e06941c08bbd03a60ea4014876f0ed61ea43cd85b50a1e061c2ef825f2d36042cacd81ab01b603642c3806100e2005407f80c107ca1b1c3de804b26264d7497a864d04ee04ec01f8113270a20ac38381f703b22e6a038d63506ce01c42b1828104fe068434b86768217007c1708127034a0e041d487a90052061c2ef8147021658d41f5836702aa09c4a2741eda3b6307a0aac3810ac605c427d97090f7a189a093c53305c21e6c014801f0bbe055400b8253034a0ea41c0959b03a6442c09384852ae207b415385b50ac614ac35542a78bbe158c27d860d25d6000c15a940e84a7055400b82e10a661e6c0d283a90702121409381ed03a605ac2ef856309f618340b880030c46503a0e9c78d183d049e2da8013024e0fac0e9929e82ab16d42ef83af02aa06ac0d3858501b6036403085630a620fac03995c706961f1440095f1077e05ea0aac3af0f520b840c3814d028e06941c0815500e6023c1178367054e5e7a0aac3af0b6a061c09383eb0a6216142838145aa92513a085c3af030e051c04780732c6a1e7a062c4531df900f618f8144806f0da42b34029806e05540858029007a031415c8f6c818b00dc08581550052356c6fc8e13250a380201ecf9f1b663d5449a8e14805305540148187003e1ea471796e1292e0c941c68117018a5b6c04e8253075200f2129c029006e042c0aa83251c5e0434b6d8017292e029c7ce82530572368475282c71dc90ae625f8fd71b31094e0e18dea82ab00dc7b682b90b8e00a4409810b006e134c0aa94a1016e023c129415583860552129d59b019a3844a2886f704a625da15cc0371f3905566f58fd71afd042e01b802902b2042c6d88f51250a3db2085c0370052007c7cd810782b20ebc0c387a91c5e16fc03f838d022e4cdc117803d86ce58d4083403782aa0ae401b803d002e0b142e3859b04f60c84714403d80520ae419296d9020a5b6c01b8155058a171c2cd85e31212510c44f8de30cba3aaa01bc2b902aa00a417d8105021600f40e182c50b8e166c2f1827b1212510c44f8f0b05ba00dc7c242dd8f023b2c0a782a12db500f62e3859b003e187c2f1803d1215042e0148e2f2dc205ac08542b982aa00a40ac82dd057200a40ac80170b7a055408284ff033656b408680cf1c521ee427f80cf0b8e166c190c65d1f090c466f8865d1dd90ae6014815902aa0ae408282dd9462066e0e1819a857338bc08681590386066cbc983cf09fe171c2cd85e312162434472893d0a3a1d7425986a7057219740e68f7e8573389470486ed0e3d066e7758def1fae36120acc8130216051c261808e82170ebc20581ab022e078c2c2810a82ab00a40cd81c302aa28c4b6c82fb1dc636246f98325126a3c3a0aac19b005204142e18159002e0ae42cd815505ba178c13d890b1b963dac436836f044a02c411d81d91aa90ae6014819b020a525c0538e2f021a056400b85c30b3605542f182b91215056627f85c30b36007c0aa85e31212242c43688e50622056413d8dcb1ed63e241b780b108a635540ec823b06860d1434f4159803e35b47318e5902b239ea188c3af030e1ea471785bf00fe0e3408693370a3a08bc3ae8367020f2eec259873d020d066e0e1819b14623c320cdc1c3005216f400f8105087213fc190801707860c44ad6810d03350f0e00f8321002e166c7179497021a029c15c890b0bc613a42698f832f263bba15cc4ff10da239428e8dc91c561d741b7822505710c862f983c31c8a0c4678783211ddd0b7670683211c590b1e1128369063a0c443308433114e1d7443682b9ac5a12ca14fc29f17b90a861968277062900a601481bf180900a60df85a1057200a42a481c1053f2e343c88ba280530ae42d082a117d2007c2e1802917e20a7c25182dd058e12dc30b8478896f2eb47eb8bfe89470e042b68514853f170c00b801f053e137416e429f8b8614cc00b80c70f36307c163829f0d8a1e3c3f98971251e462433a86890d4900a62e1802885730a8406385df05f60ae4251842704b6155c14585f485730bec21c85a105422fa401484b70516186415c44b785422fa42d082fb087200a414586c88207007c5de402997e213fc06381c1171a2f4429e87a70162114c01b85e300521e343c189092db6053ca5a88e1019a123c25b8103203116861d881a48acf0c7438045499462302a294c78f183d14068b98002858f2e4c5c886cd170d0a860df8c05003e177c0d28a31058e0a84a3196db065a053c2bd85870516223cbd69571025e05ec2b3844329450c86269827a85435e4c150832089bb170c362897112ee51244758de10e9e178a150ca3100721d8c3c782a0864328c4bc980390b86007c16ecbbf184209ec2698c00858f06945188c0b034a1b24334829105730cb40a796db04ee0c543c08c1f054300dc5fe429f8b8619a428086c4834b070c5ec419b819e3efa02bd4511fd23e0200fc01f0b3a166c2d0859f0b320aa42ef94670372015c2c0801716c62dbc5b2976d0f9e1a9c5b581cd16e1015e00f859928ce070c2ce85a103362fa4a2b8bcf17ce5db402b828b0d4e2f145fa82dd17dd066e00f859928ce16842cf85df03360694197828b183a04a43b985630ed213ec294868a834b007c2cc94670386))) (q (ReplayFast.packedGroup 6 0x3bbc6f98ee300e2235419d44798f1a31ea115c20904560e240c2828718ca048419595df000a1ab222ec59d0a5e0fa4640433d9212242ca2194b506790f3e2448df104f637aa1c8d6530a2909ee2e1803504f508d611a8c5e870700d4a1d801e859f00d4032801e849b00d4143801e847b17dc11ac0d501a232b2030c035051a007a01ac061046a516401a406180c211e201ac061006a1df472142358ce201860dc824d046a01843ed869b059e08f2126c0610d1908d603080350f45018611a81b900c200d414580170f6501860dc803500c231b211ac03503720a2c00b838282030cbc1bd81212d961454011817b06a65d7201ac5df006a040411a824d006a1f6c1c88f1b0d1d0e4601a823507021f6c12685150722525c0538e2f021a5a4c35396a908b9093601a823d837e1a6211ac68d006b08f411a85e105521f6c2ef83e3038606e42df838d17765a4c337968f292e198cb6e885b013600d464481072db25b6c2478427090a08c406a83ce847b08d41bf87db0a2a06640dc828b030a0aa411e85bf17765a4c3379497078e067432096dd0ef6093400d960f00520ea462e8c3318f61a840f8831f076e4c5211ec23506fe1f6c28a81b905160aa41c1864f0f5a28c414680390f360c2435c864b07ea0dbc0ec81f1264242a43c6823d1f7d08d623c8235051a125211ac4b509460a2c1c087db0a2a06fc0dc8235018e0aa45d58bf1016212dc1828bfc896f0e045b88a31181a1e6c29497cb0206495a25ac4a32f2611e2259c88126a511e60df8478894706fc36d448f9c561f9c6f744859f0e1f9c775447997b21f9c60f44398a52302a0cec77f22e606721fecfe3106e42a21f5d2cd252a14ec96043e5a58e086c95a43db89d2137c64e43cf8e7e4b321e1c6e3053d0bce18f82f2832f1dfc8b9819687371e9c3d28fbe87233b343f18ec6868f0a6c11281d903e20c7c856834682370dbc08d423d83b208943d2839905360c7c11e87b1068d0dc662681d9186d08c61188f0c86c3533429c807b034d06a604781a88223043c1ea811125350d163d3963c864f0f54041410382062e72153c6a3054e316a190c3db0f0d0bc62a98df307323a2a170c6c30bc50b761b4967c856b0a6c18f82b4807b0a6c01e413b8b4a04ea166c7dd0ba50b2e19586d6856b0e6c178428186e21d220efc5cb03bd095e1d886fc84a7169412b42318a661b42020c3ad008107e6140952680e31674038411387321852080c61b2e3903fe21d857880830cac1fe40198dda0062014c7ab0461007e0dc80ff003e0fa4080401f837200a462481b9022601042ae81f901fe00a400f80390b86094c16582b501ca09ec0dc810d09a6137cad685bd19290b2e0dc8cc484a707e400f80290372094a162c6b5016206b2153c6a309a107e607f802907020b143f99793054e525c14585152ee6080c0dc81f8858f076466e41f9803e014c63686a1186631740fc8c7a858b00a416281b9197d0b160dc84e9003e00a415382b50b36331c2e385e306de525c0538e2f021a242c436888318661a8415cc1ad04761a9c19f975909650ad60dc8c6c820300a43ca40418052020c0dc801f008213940148cc518da172413d4041837203fc1538e2f021a525c053810100520104bc98c9e80830a9c717801f00a600a463680290d2e010461986a1011a05d48e642b1af261fcc32183ec854f00a43f4429f8d4a2f12140c1b92f6d09fe66386c11965094e6368cb119662db4662810f01c907e60f8932283ef06e464041eda7b22df49ad41d3837232120e6c1b91915046e112811a8203167426b83d5039a242c2f185730ae204020e6c8cb11ca07e20d2c7611ecd066e19383912f19055628685dc81ff06e40e180fe82771d846f0952d0a45049e0bd8563025d046e14d831f2cb1044e0148cb0821731ac63780c90b01040e5df81d9170903fe0148c8880e31714262404b8082324201fc14f2f1500a6014803f00960fa451882cc809700a401f8427059606fc0e182fb053d00fe01f802907d201c4014803f07d25a3c02581c31dbe3bac9428f0a81b306ac054c29b063a0d82025c029007e0fa40ac804a80e3070c6c2404b8336070c786403f807e012c162403f837e2e6c0df804b007e00a40d28c1f00e22fc4054928517f902a614584b680e314cc2db87f307024d0428a873f0f1e1e6ca09404b837e012a030c28b002d012e5cd81bf0ec6012caaa8029007e01842cf80710ac62f8a038c5c30bc62424a2194b511de227c5e5814f2db62ff40668fd707f2123c5d585770a9e0a82030d7931839012e0df8c1e807f00a42ef803f00965a3c1f486e10ffe13e403080710386360a038c6e100c23d9426f940903861adc783406189d250240e180611afa1ac46c3406189d2502435a84e92812070c3598ee0809706fc01f94310bbe13e40638c1f182e2e6c025801f17e21ad4058927324f61b8405494c70f7a0efc93a927724be1bb45db82b305621404924404b83862f3c5c68bd717a21ad405886ed24e612d493a403f805200fc1f48159052500fe0df81a5075200fc01485df0096442c03096db111e55c41f286a7183e305c0e68baa80c32f345c58bc71fae2e82025c03f005216d42ef8bcb029e518cb6d832d0236161c06d80d9081601841f5817b0ac64eac355403f837e14cc170803f034a177c3fc879b0052) (q (ReplayFast.packedGroup 6 0x5d4b6e879b2b22074c0a0816902c1074e299879b08f205820a0c5330f3603441f581610f1a3aac26a8ec681fb00240858071287601942e680fd1f5e32ec7108dc10446034437782250fb6075207ec0090b7a56b408b94a107d214cc0a080fd1c3d05063d4818517765a4c12387550a1903f6004943b0fb632e400485cd01a23eb409a8dbe80e3042c03880fd1c52042c03880fd198a0194085807101fa0fa41bf80d103a614540a081dd288a3a8c1608eac83bb1bbc37b8f8082833e5c0a08eb683a70194085807101fa1f6c7b384bf1f0903f63fa8f1b0de901c6004810b07d201942e687a700e23d847d78cbb1c423e4c2d182230dde13840bf83a301a213fc3ed96c30772524c4b88975113620a443d846101fa09a410b8d4680e300241f48e1f001232e40048f5f001205fc11187db1c5e0434a4b80a70b9a1e9c0e984ff0b463eb4b62856912e21a9c47280711135074e0048f908217042c21781c31e1607363f886a88217019414a81cd191637c4770810b2982361c1828eec839b5a3ca4b80a7038659743f89693039a32046288c3d060a320a0e6c6a70f4e07346f38deb1bd213fc2d184c90559073676f81cd1afe0c1477241cd8b46072e0e48eea8387002477f41bba9820a4a085cee11dea168c0e48eec816f0ab4775408b81a21bbca2280d107461734b6286ef12ea25dc0ea8083105221ec49e884d0396089c273876701fa09a439081a30116567409981dc80e3117c216406580ca01c47df85bd2b5a0fa415485332f26007c3fa800d17ca323c0b580e3043215943cd96dd2b220fac05b84d5099e3ce205bcf8309ce3c9a038cf0b001201941c68f03103e50ec05b8519052501967df80650fb601c41bf851507d214cc5dd9693292e38bc07386a7014e043408b810b078e0c94bb981651f3a06ec10c8063055214ccbcb96dd297a07046268c7f2d5230da0e0cf69037f13fc26485a3055a0fac82784f3064d06ee69a8dad2d523aba085d69317760fa4154810a837300247be40719e1601943ed96930d4e01c40308eef2d1e525c0538ef71dc6362426484530b460dbc23b88a30db903260048edd1bda3bc46c084c908a6168c1b7834080e33bbcb47807081670024111406580123e1c2e580e301660dfc1f480c900ca3edc6648f6b1f3e08643fb817f08a6168c27f906d0a2a226c37d8ece80cb0fa407185cb199238b47b58fbd1f3e0864382817f0eea0192064c37f01c60aa429994971c5e5b8408b80c90fe60f1c28a81e52ee6059410c92af253206e409c8370837335ec0ec8d0081930fa407180c90fea0bac006810b9e365ac2064c0090e0a13e47d895671c4502ce78580e3292e5a3c053807101561fc4b4986a7191a3bdc771821909fe168c264906d055902ae0048f0280e3038c2e58c8d1be63bdc7718f0904321c140bf832100cb13fc2d18453040241940554063801232f471187291a923b1406882b480c30024b2e8f0280af0024773403580123eca00fcfb50013070c0df8008802f0c7c1ee4009806a007c02b828700ae00d400f800900c20a345d58c1f00c61fa400b8035003e1ebc032803900e22e0476383fb0f1a25cc44682f280e300d400f87e90f5e019401c80170b86307c1ec8973111a14a45e582f31705018e01a801f06fa1ebc2ef806280c3015c01a80090f5e007c032803929821704a1d806100e2005c059810d01ca03240858df91a463d5474d8f3f027f1bdc01e410b806a3db47ce84bf1c21032601a801f06fa177c1c840b388025f5a030c057049a00d400f943b00ae00240dc825d037200d400f94c1196200d400f828d037200d42cf87af003e019401c85c30bc62424a21827b0216091413f405780122f6401a87af003e019401c85c30b3e5304a1d80610412074c0fb81b909be015a030c035003e50eca6087af00ca00e403080b3002e14f41e7827b1dca12fc76d40b3806a1ebc00f806500725304a1d80610372320405981ba80c306e46468ef71dc6005c26f827a80af09ec2f1822b1212510c6384009801200d400f828d00c200245ec8057006a007c1468035003e50eca608f5d0b8e0734770807109be0c4202bc035003e0f1c02b8209027d015e01a801f29820f1ca1d96730b8e14f4170400980c2002460e85c7006a007ca60943b00ca3d7408280c9049a50c42f189090382510c02b8e26838300d42e385e30f6a382c19e8dfe819300d400f8065020a50eca608f5d1e0e073403887b51be1002603081c1001200d400f87e9050e00d400f8017059e4a8c3ae8c170b8e00d45d58b8317fa0e8406486ef01aa0064174897103aa084410a8883066a5a7a167c03517e22eac25f8bfc801307040308035003e0a1c01a801f00ca0414a4b8e2f022e076c1c183e901ce0b3c0528f1b0f3250c4382807900f60024b368e250b8e00d42f18dfd067a3822128c32d062a1c54b8d40098bbe13e4a1885c7006a0024335865d1efd002601a80c90dde25d490693c527c24dbc49e841304a20efc390800300124e62167c0350372171c1ed845d0bc62424a21853483832f640dc8c89052a01c601a8209003d018603882cf00c20702167cfbf006a3c341e3801e80e3307c03882cf020901c61c18071006a007c1f482ed041250c47dd80350b8614b42f18909296a3e1c7b4833b1c5501c60dc80351e12323400f82090706) (ReplayFast.packedGroup 6 0x38a401e80a5038e587402f82a9028237bc1b48e2b1bc6389418e87e50e0102960048e1f00bf00f402f961d019202dc0ae80a509e210d43ed815f9f7e00dc76540a580be02dc052815f1b8e3d9c1828f8482bf017c05b8fbe814b50eca608fbf0f4e17347b38f9b014a3e120aec05f016e00f40e387fb086a1594149943b09ed02de01e81c70552050405b40c980be00f40e3961d055208c417880c902823c3c2e68eed01aa1bdc3ec897510f6205cabb84bb1b0e50ec77041418b6617640c2968f292e5b843f8965d086a2eec23f9692819300f402f81c71e1602de217803d038e0a4c7178117292e5a3c2d987a90a66176415481850bf202d422c85970a1a1d54b8d40a589fe168c133973d08a6235c1a1889a813b3aa425f8e9e811f023cba18d80811f0024a1d80a480bf002402f8fb3076201842df808f0fb6198c147408f801200f41d8806106d20aa4299808f013a01c4bd19523114a510c00f85cd2cfd0276717810d292e5a3c1c687a906d20aa40c283ad029e5b6cb748079064a1b3cb9a891b0eba5b74ae7874b06ce0c5414c831b0139023e0048e2f021a5a3c2df83b100c20da4154853307161d74b6e819b0e963b0400483b100c216fc1c5875d2dc2525c05a808f1c5e045c0ed810d06d20aa41d6815d06321c6c14c809d82be548a030c0090c59017e004803d00b201843ed8fb300120aa40c285bf071a5a3ca4b86a90cc619bc5dd9693014e0274b6e86a700be00a41d480c91dcd01860048fb30012018405b97932e8902de717838d0b7e4c5c0e183a90fe6142a030c0090b7e50ec3298061014b3b7425f8ee680b300f4154853300b20a42032d497071a16fc0c2843e80b3002411196d1000e1c14b3c838d03c65b84a4b8e2f100250ec05a81db014a13e4047879900f201643cd8071244e03eca054059ad1e094201ec059007a01946638c5d0fc202dc65894c118923f5c65540b780ca331c2e6803d00b21f841ca8de112be510c35e87d680cb06dc02c40638f5e0cda02cc06507d2018c658803d00ca0fa4031837f00b20aa43d786e501c61d8414683090c721a84955406380c601941bf80590fee14541f480b71c223db47ce83d71d6902de01e806507d2018c02c837f0fee0aa43d786e5261e16943b084ff0a2a038c086856502ea147447188450ca246cc75f8083011a33f2032cc89051e5304779803d1bde1694a1d8f0d03963b7a031c0590386002465c800907d20aa401e87af0dca0d5c14680b70216002470f837f055214cc3cd80710612018c9ac806501fb002407e410b8012034c0688e04816f00241f4837f06e60e9419685150fb602dc4af8de11f2102de00485cf02fe1e9442288770116475406881a302620994bda82c88117002470f407180125dd2032c39f02fe0dcc3d2813905361e3475f9445108e212c424880510f6223413082f680b3016462e805900ca01c4712808b007a38ac1b98d5f0d66256c704408b807a3894a1d8e2b11f6029c6fe85131c1101c66f7805980ca01640458cbf016e23ec05383e9007a331c2e68071196102de65f943b007a0dcc66385cd08de327a045cc8900b3019405b803d037601641bf8fbb1b8a022c3ed85151d8e0f5c7bf408b9fae3dfa02cc03d03764c3c08b88fb014e0fa406885cf02160c4c02c80711f3a1bbc3ee81d50116089427680e30e0a559c6d040718ec2169434280711b91042e47d80a707d203442e7817f06e6042c0a086ef08de1f740ea8d99067e0c020ddc3e9287606ec7ca85a51eca3eec0e48f7e8377019c02c88fb2876029c08581410fba1594045414187d23e72085c5cf00e2169427f87a51ed2138435882ad1f0d02de0dd8065007a0a4c7798f050b4a13fc42080a728761e9476f84e10d6202da038c3d90fba17f2032c03d00121ebc003403d80ca042c01e406582820194038803d039a59740db8cc7195631241828c9e82d306dc662407180e2050666281b7007904fe0db8cba80e300f4038810b836e3172038c38d007a0ec4032881f021601c40db87db197e581c4bc88a905ba30ca085c03d010306dc6634071af7e5a4a032c00904da00f6032810b00e202047148065021601c4040837f006a1fdc28a813f18fa32b437b803d186904fe1bf87f70a2a0e843d3817f045a0a3476583d705363afcbde8daa81030fa41bf82a90a6616fcbc994971c5e5b8407387f3078e029c086811717765a4c28a81e5262e5dcc3538165027e0504b6e94bd0102313c61296a918710206299879b010205a409c878d026a4be406982c682d3376c6eb8dd901a606fa040c081026a355a0a0c00919be3574b548dde827f38bc1bf87f30a2a525cb499793078e5dcc08b853302ca1a9c0538141027e0dbc112824110d621dc5628caa827f310461d813f184505061bf87f30a2a14cc3cd94972d261a9c2df9793078e4c5c05380d1026a35dc1b78225048221ac43b8ac51d5504d609c878d252d03f63888d7480e3042c03282a900e203f40a08e2905520194085807101fa0504a1d837f026a1454071870503ba05a46608c4b046a31f4830849c82d3077438283a1045a51147568d791d92559c23984ed10fa3a5446881de826b0194154810b00e203f40a08cc501fa042c3ed82a900ca01c40a0943b0b9a03447dc81351b8d05062de95ad07d214cc3fa800d17ca323c071856502d6))))) (q (q (q (ReplayFast.packedGroup 6 0x27e6e3828b1f7223ec1bf85b3030a3d9c1a686e1266e138435a86350952027c001850d0bd2165a054cd51050e371c0ec836f065a02a430597111b9e0a643c083cd056d02a66e38fb91ece1b8435a8738810b4c3c1d387f509d500de0318023010a041c0db80d9026600dc10485d902b20ebc0d580a9033d04ce7668cc7063a08240ac8dc9027e3da206cc133026e331476585d9075e036209bc1af006d04ce7df81af198d041e04280231d0e3c340998c89041205640838d851dbe1bac78541339e1a3a1c44f8977109a05ca042c02300c6057cb0e83ab02c2021409981b7026e37842b08cb0826f331c1cb836912d622a41da8323186504ceb0e8168810b008c031815f075605842b0961d191205fc78683a30b9a0e6c5568f0b0b663bcc27f85a51bc2257c422944311c21f5c3ea84510d3a1e0c3c482891b0a060c76f84f110262cc477580d3094a11541aa8003026e04cc04241618b6606141c6968f2cba07343f8834d00522eec365969282bf018c011816102be1ebc3fd81a3035206ce0ac84228347057c0b080631d0e3c3444f8971289237842b08ef282bf058403181a302be008c0d781a9836e331c01bc03718f5068e0b08063004608c47858e871e1a06bcb4785cd113e32247798973027213fc40a8540833f35dc75092851d55060e9428eea82e71aec75f416182c20da4031961d02e632fc6638c3306460c2c6554173836e05860318f051e1a0a5cb0e8c8928763b7c775810187460402032c1b7197d018e0048e6d00c6008c145806482bb378435986e880ff1d842d2808e80cb002403287db04450196004815d00fe008c03183a700ca05642de94a12b5a029c086813b007a001c1b7853300e2007c47b897110da220c0aa81d905710196004822310121fe40328e2e82bb008c143806280ff008c031807f0f5e0dfc3f6851482ab00246a2407f8012008c01a815500fe32e20aac0631c5e045ca4b832d0b7e0dfc28a8023051620241f48533030a067c0aa84e30c15055603183e900460dfc1438515033e525c71781170b7e0a2c4048533030a0d3499b8635013e0552064c373076a18a42b7823680c700240e1802300c60564136406380c603240a0c7af07c5018e00481c30192018c09d82571ebe04fe35b80b106ca5a4209dc0091b7d018e09d800900c6032209dc2890045048e40180b28203034c28840cf8cc6088a064c0090046019c10481071f6502de144862c807b002465c4023807a008cb238dd1013b008cb23803d013a071c1bf80b718da39e40648e730fee398428a83d71c6d03261f48e650b4a034419982cd1caa50ec6b440b7804602740e39647007a02dc6368e791c6e0f5c73040b982ea058205bd64717ca39da04ec0232c8e00f405b809d2dea39e405c8d691fae398205bc023016e00f4b23809d1cf239dc0a08e730fca0a4c05cd6472876395425f8e60816f008cb23803d013a02960db8c6c813b008cb23803d1c85023eb7987b680bf12fc65340238012387c004803d0046017c05287af011e0ea402c95af28aa519cb65832f0af61fe405c97290e865b24ad081830e59023e0048533007a008c02f879b00e202943d783e30ffa02dcad7808f06da02746df89351ebd027600494670af65154ad785c1016a02e404e81a906365b243808729270902de00487af07c638cc73897a31c820db438040a5801200f405b405f8012518c2bd94671cd9008e004803d00be019c02c94552b5e03243d785330f3601c4003828d00460404a7487db014a5b5c65c40c9801202deb06805880bf002401e805f0f5e019c1bf85150ff20a343848e6c80cf002459e405f80be0164122870880bf00240e1805928b204fa02cc0091cd900f602f80b700b200f40b981231c21017e033805f09fe0164067803c80cf143c05b80590b6600f40e3961d0bb2017c3d782a90712019c2e09435003605340d4807900f6032409d87e11c5504ee6f0895f1c565bbc6f140b7834602dc01e805f00b258740ae8173024604ea0aec56102b902de299803d00be0164b0e81c7016e1ebc154879b0462068c0b981230dca175477b8e831afe3b948c082a2834700f402c805f016e13fc067c0cf02e5066e1a49316819f04342d981c70bb20a4c0b580cf2b2e06ac3ed8349086a13c498b41738b661764a3d8521286902de01e805f00b216cc0e3961d0bb21ebc15483892876019ca6085c1286a006c0a681a900f201ec06480b7027605763f08f9c82773ad401b8f9c816f16943b085b302761f8405b8ecc827720747668ea1097e3aaa064c5330f361b942ea823127064c449fb856502ee1b7c17193b080b3002402c8e1e816f13fc1c49435021a10cc44488db0a390276004809d1d8902960048e9f126a35d202cc05f00b200241d887af07c60e4cba0800905521c6c301800929823e4202cc00900b2017c3d7803d055214cc05287db07c60a34ba4837f07d212c419681730dca0d5c03883f5061248ac9c196eb26b10296004805f00b21c2c3d7803d033e0aa4299818d011e0dfc1f486e506ae02943cd8071285e07144288925051a1cf43998743077e0fd41848099285250649d8938326b218c432d820d0d05029600483e906fe0aa40a796db0a2a518c146873d0e861d1c0d9857b06120434a4f93170f0a20ec313820f07a604ec69b408f8012023c781405f80be) (ReplayFast.packedGroup 6 0x24607419780123e3a0c1c0091f5905ce0048ca682d3002472e416580123de20b0c0091975057e0048f6282bb00247db41518012370a09fcd511a961fac68541378abe564a09ac5b328ce0292099c13316e602c45bc4133815a02bc667412b801237b40de8ba6824700245e481bd1d09047e0048c11037a3bfa08ec5cb09fe0fe429f41078012135478f40e7801230540de8f0281cb002465e81b1182903660048902819f0024bbd40c980123042062c0091aea1e346da40b780460414b6c819b2da902a60048f611ef63edc1828e20810302042ea40a5804604142ad8054810306dc28f405580ca008c0828055014a031405b83e30ab2002404096df2f460cc405440818012129c3728357010103160ba8e2e814b01540118105014a02dc2ac800901661b941ab83e3245a00241ab86e501f61d14a0840b7814a01543a18802814b0154b4780c9019e2eecb6e80470cad015606c8179004604142ac8009014a032406c831b00aa019401181050dca0d5c1f1922d28360394b6f96d5071e03d407d928d282203149ec841f016e3b4a072d41b245a020c20f8c29043a07b2040c08126b50366004805500460414052855900ce5b7c1f197a30151029602a87fc810302140db80a480ab38bc0bb8e2f02ea01940678bbb2d1e5b740648055292e02cc354977329960204317807e819f5a3c06480551c5e045c0329497071a008c08280672dbe5b640a88801064a1b3cb9a83132f2e01ec3a384028193008c2ae8104818b122caee40b78012363c7258f3301923a42054c0090dca0d5c9d940a58012360417a8e40810b0024266408180121c6203fc0091e6101960218287004604142ad8064800f002400340658012010c1f4807f06ae1b9401181050aba0a342a1943b0046041451883e900c901fe0048043078e50ec01181051c5e157427e817500621a5cb3c8705242e03ec9fe406580120fbc27e80310d2e4ffc9e78083081e10749f5885f2431017e011804f8ab60412021c023020a156c00480b7009e0f8c00483890332013c37283572876008c08281c30ffa06dc02196df2f460cc49d9404f8b7e017c3ed804e80bf525c05a8389033217e401181052876070c22c805f036e010a02fc0090aa238bc08b949703b650ec1c4819901ce16fc0c296df0bb65b64bd1951300f601e4037855d0ef605dc17386490931013e00480ce8087002462c8c9b00be32f2011c0430046013c14583a72d965164b2387f880c70024760404f8086591c011825f0a66018c032807f2b5e51541d783e328ce1c242bd944f2ac25684095804f00c21c2c038879b0ffa1e4ca0993db245e4d7427a8637081a1d1413b941d04664e1203fc0090086591c59e406580c6010cb2380230512048a031d4590087008c031801700ca071c0218c6d287602141458e771cf20e8c6b48e730fba1accb418e608087008c0318065010a0a2c0e3801700fe31b40218e771cf235a41bb8e6112b639ca03fc023050e019603f802302b2019203fc01700c6029403f80812dee06dc73c85cd18da587423a811d2cfd02960118289002e018c011807f01021fec0d980a48103005c0318023035e029203fc0171c85019600b80a51c8500de2ec83c8802f018c01180170fb600dc1bf83a72d9a4c3a01bc0170fb6018c0118533006e1e6c2b2806500fe08242ec8159075e06ac2b0843504520d840b584c128f6029c04080a90fc23b2c7c28f3b063a1e341fc939081533efc7c38dc91ed23e742e584ff08d502067858eeb1b0a3b7c2ea80c480ff01fc04087e102d101fe743823119123c347758ed70272173c06983f9099e402c1aa85770485019603180170fb600dc0328565004614cc0d7968f1c5e525c5dd96930d5219bcb2e8055021a045c053875d2dba1a9cbb9809b2b220594054807f036e31ec6588cab192212cc219407f8a661e6c6638f8700fe3e72054c5330f363a1c6448f0d1dd6034c09a40658fb6008c0d9809f015202043f2806481535a4c3539497014e38bcb478023036614cc3cd8e8704623c146448ef30272173c27f85651dae150447888f91196213c26c8ebf1dbe033464780b8806f005c3ed80630046587401b80a901b21f8404040d980c6005c3ed8023006e027c2b285611dd63b5c1fc8d0b011a16cc29986e50baa0a246c2819703b24ce4ac491d0815333140db8f0a813f027c05487eb0fc23eea054cf050fba3c3204fcfb91f7e1f94785407f81a6070201bc3ab030a0e34b478e2f2dc22eecb4981170c821dec1528537045e00b40bb9710802f018c0118037038e0fa4987810d010a027c00b80a900fe0364abc8c7b04a632c206cc03707d2008c031809f038e021400b930f021a02a403f88fb014e0a2c1d180e501b2041c7ca8eb50d665aa2083c3730ec216946f0808f12ce3b1c43886b3035901fe1b98cfd00fe34ea072c287004502a67668f9d04b2354a00bccc51aa23b2c00b8fbe813f00dc1f4802300c60214987810d11f6029c14581c70b660a1c0cb809f015232fc6198cb102ba3122054c0a701520dcc1d180d901ca3e54359895b1ed903666e28db11bc2257ca21965b1b5102a67dd8f9d1aa605746e4409f86fe14541968023050e4c3c08b811f021a0e9c1f4828b038e14cc6628d511f7e371c0ec80a9013e182c1ef97111b9e0d6c152879712ba1994142806f08c5)) (q (ReplayFast.packedGroup 6 0x112026c02d0122054c09340458f520e9c0c583672a4a092c03980d8807f09dcaff970d04de07f431d9715005900960c4844b04ea0522007c28b016601ac04b87a9077a05140ad82870326582414580b30d2e0a1c06385bb0f520ef404b806b074e003c01280c1031608bc22b803f027a111424b95ff155100fe34b8145024e0c1ca928284804b5b6c0638145009a01140bd8447004a57fc1379423060d009601280852a69003e03580970f520a2c05983bd028a0a1c1d38271001e026cab8863506ce0244026817b007e03620c9c0d92db609dc0c9957082b7025c035828b050e008c082815703fe056c0cc93270aba00c200cc28b0032060a0eec1c5036208d20e6c22303620732042c085036207340ec81c483a713ec9ca401980d60a1c14580970166074c3ed813b00320364a2c802300b204140ec855d00621c7200cc01f00c60e7417d81650f3601c4376801926564eb4108827926cd074e14580b30fb6018c00f81af073a516406c82fb02ca1e6c03886ed0032085410d932104f24d5a0d7c063063e01620ccc13b03b201620cbc1bb05c207720cac03d05c203220a2c2cb2bbd025e14582c680d70a2c163828b050e01acb53877f22e245cc41b922301660ef41848097028a06bc10681991ce602b40ca810f032e1634bb58266835f5a9c911814501661f6c41b917322e2075c0d786b304da0734116858d04020a043b08913021e087c97641af82765a9c9118145106e45cc8b8877f0d6a05cc115826704ae16340568247021e06569259245043e463a0b9c50304a505160d781e30d6a1acc0d9850303a5025e145828700d620dc8b8877f2d4e025c0d7828b01660a1c035877f2d4e0ef441b819522e2025c3ed922302e6074c28181450365025e04b872e832b5a9c168883722e645c400281e30e5e05ecba7826f060d05ce3d78309106e45c4b5381d702e61cbc11f81ba82e75a9c41b877f012f09dc18b406b8516001c035837b050e0a2c1d3818305a6025c22d80c702760516270845b0d6a02c4135409797be05cc1298187000a025c2dd8503101e127c1618587028905ce169800501ca05cc04b8503101e07a41f382c3025a0044437842906ce1bb4139846682e709040d881c8825b068c0d8817280d70dec143828b074e2674b5c90ab078206543ed825900d60a94353812d03f101ae12c83a706f60f043ed90ab133a065414396b900221914353800503ae0a2ca4a82e700d606ea173c1b104460bdc0b0406ba08e21bc0354259874e0dec1e087db215626740ca82872d72004432286a7000a075c145818705ce525403580cd04b20dec1e0813b0fb608fc12b81a30a36072a11fc0ad047e21c44b388ab00690966106825903320bde05697d52e410b9e1d3837b07821a9c14582a503060e9c1bd83c10fb604b600f81652eee018a035c3a7025a0b9c035828506d6583a17ac8912d4e45c441b872e85e31454196834b0e1d0bb662e82e983622eaa173c6052ea90b5e5c886b317e504be33e8c3f0d663282044c6af193901e65cc869117dd003e0c3800f00f20cbc097827705161a5c1739499010601ec0378088825f061c0078083025e09dc03c800f05161a5c197855b02f24164044828700f61cc42044089a0b212343924079869e0e9c03c83c10bde0222097c185030e2e0c0d88c3281130a2c03c800f09f501e6a4c828b00de01ec03c8077001e06140448287271d02261ae801103120d3c0c2858b0b060a1c04482e70ac217c40bd8697025e0bb416b95d929b20ba2176cbdf2d720ba6a8d8fdf20523442173c185030e04e60dd81b103b9003e0c4818b030a09dc13e828705164354016957100ee003c1df85650165003e0c58189005a0a2c143835d04be5c4400740898eb64a9484c400f8312062c048834f030e2f0c2ae856504b60b9c174800f01ea022409c901a85d31034173800f01ea0ba2007c5950b06003c7fa86a709f210ec24f42e9a042409481d865b12a50b9e26080f901f63f3c00786a72e590b8e1af800505a905de0bb8e2e82bf0a34059415d82be05440dc928502b90b8651882cc85bb03d493942cfa33e03e490542cd80460412163c3bf01650b0600f825302ca12fc04542b99fae059212ec2870e0a00249cc405b9e86016a0e1c1c304ba070c15c8055037a032215cc31b056e0ad428442b7853a008c09083850e46516408295df0ea6055c18a817b0aba4c6215ac29d080e1c3a0eac1d5037a06ea156d1572b3d04e60ed813903b90a961c3829d0f7a20041949778838f071c09a4009801259e2149c0090e5509fe004835680630024018427b80121d92136c0092871099e004976084cb00248ea426180125c8a12ec0092a1d09660048fae84af0024609425380123d7a128c009179109360048e32848f00247c9424580123022121c00916d109060048c9a846f002463c4235801231a2119c0091db908b60048d64845700247374229801239c2113c0091ae9088e0048c44843b00246d2421780123672106c0091b7908060048dae83ef002469f41ed801233aa0f1c00919a907760048c3083b7002467c41d5801234220e9c0091a8d07360048b968397002460a41c980122fb20e2c009177107060048c02837f00246a441bb80122dfa0d9c0091a4906be0048d42835300247bd41a380122fe20cfc0091a61066e0048ba68333) (q (ReplayFast.packedGroup 6 0x2419583ad19ae5b6c0a780a1238207fc07040098012001c1084009a8b2047c12f80310f5e014c3859459008201c43cd80b302a2072c056811d019e1c14004888f2ae24a22067c70500124b72059c0410e1602cc3ed82b902750186a2c80d88063516407e8061019e142401880e50246046432c412380621ebc029870b016604663ed81079fae04b2030c7af14625b7c030805281fb097c17d80070a11039e1ea807e816b05dc088408ba522001a039c0fd053a0464092870f00e65b6a041c7af07021454029407f80fe022c76b407f816a3cd403f828d1b2101fe0738f3b00fe02d479a8f2301060f1478a8303051637da073c0e700fd02d603f80b51e76039e2188082816b3cf403f87dd0106176465b813128c628c47498f2f0b9a1e3444f8973102a15842a084ff1e55022e03f83b1037a04d45f1405bab221844307804da99a006c00e84248087591c0214031839a00b60aa802d0082057c3ed837d016a28c412d803101160cb414396db000e0a3406697ad111e060c004804d0036016c0f7820704d2181443d887703d625d449c955f2c0e1a9c86e81b880b75b6c44797ad009a006c0a78127062a039caaf8449089a07ec02d40e7835a07aa02dc05b0c41022e1438063016a0fd4083831f0116057c0f883bf051a002407340318062041e0208058806302d40af8031065a0a1cb6d828d0e0a002444795f1030613ec08394f304ba483410f93fc806302d40af800704be0fd4018828d030500c638586970062018c1df831f2ce9047606a81b8816b00b406c4041805a0a1c05a804101b102d600f802d016a28c406c40b580e2001c031815503e2599c0b2402d8a860b84a1d815f00ca008c0909455065e0a1c08280b52666052c2ae802d02f601bc14694f309f200c402d810b258d046e56281a282230e04b9840fd86f61b62073c70526c902be1d781ab0816161494e406b87421c9c3ec4017815e00fc7cd827f01ce147c035801703623012073c5651e5628c41468c73078a3e2c6d880cd1ea21bcc7b640af84fe159401f87611e7602bc60e85a70362147c518828d078a00e46e381a509fe0442057c0170ab63ea201fc0af177a00fc0d8851e815f09fc73b802300d7156c202403f84fe17647328e7700d60ebc17d81f50356398420280cd0262071c2e584ff177a02bc72a803f01cd02be1bc817d0b4a1e94057845307fe1324b14842b108611b201fc3c50aca39cc726803f0dda39e2035c27f1cca39dc6e880fd18e628c465b80cd080a04c408d8e55078a15947398e4d00d6398208dc0fd05c22ef40be827f196e04c473b8a31080a398473284ff1cee16943d2827f08a6172c47e8815023a159472640fd81ce02945de40e7837a1752058ce731f721d847ca40aba4ca493c91182f50f62498a02ac25103e2066a029c0350306088c023828d030600d4111822f008e01940e48183006a088c023822f00ca0754144812300a6066c0f880e708d2068a029c065037a04ac0f8805708d202aa023c22f008e07b40f1829303b606cc1b780b100aa1fcc00382250732014c0c69693032e1a9c0bf8345037d014e0f181db037605f409c8a3103ee06fc151819e808f08bc07e85bf071a0294a4f931700a6011c05b828b2ee605dc101810b035e15d207ec22f018e062c02a87f307020a2c00397cb02365c2451883f5096201c492e925703e203f4126411b839a09ec042901d0462090c128811b038908c611281b106ea08dc11a823b25e221aa117d45904221fccb65822b87520362111c183006a085ebc980552f260842085c10b0079072611981bd03910846a2c811e82c3095c0d8816083171a1c0c58216841b176c14141ff86b65d5a0fed1d7034246aa0fcc88f2be107a619582b683bf077c95e840f2585077e20d84152571074e7dd94151d8d064e0c98d50836b1de460e41ad8c125f920c9cd3b0ec233b20c5c0b1015a07220a4c7a9029106260c4921f0e2648920c4c70d0e2e48a20b9d1bd0e2646ea014c7c5295600a42be415b88e203e457c405580aa047a0abc6d50795018638580608293027c0004101886e562206ec1010ba206d406e4137826e4bda0a2c255269504f670486ed1c5504062e88101083a103c8ff4101a3ea105c9dc40c1acde0fbca308502812f15fc95640938c0a5602048c1a307f20912047c6ef0eed01ae378803e808b1b441188efa807f047447a81de8043175c3fb85af0b71003e12788370041001e0078007011500962d5889f011e25c43ae883d07a20b6a003c28b000d006611b81b104a1003e0458155051602cc3d483bd0fb6025c0358287074e00640078145004a01140c681851c5e008ca4b810d020a029c0ab803f0306007c09d8199032a02446e7831302ca0404129409186de1ea414580b3077a1f6c04b83a70f0209d447b830f12e20a644368883057a0b140d6875d0d4e05ca022c287051601ac04b80b3077a1ea402286790fb6060c00f80d92db6053c0b282a109aa383a022c1450306007c0cc8045042a0364b6d816504ee09f4376931c808b0364b6d816504fa1bb49a6403f828a0162007c0190516060c14580b30f520ef404b806b074e05140ad800f004a00fc06c96db04ee01cc8e380930062041c0e9403f812e0a2c34b803f0126111c517403f851602cc34b83a7012e0ef43d4802500d6051401f804d045e) (ReplayFast.packedGroup 6 0x1a1c063828b010a03745ef8133234e465c05a91951d1a00348d1815d233603cc232918d059e509cb5c415d8e7e038c8cf918d0f6208f205ad19702ba1d14279919d042a04ac05a919282bb465c8cd8465233e1cec8ce8031042a0be48c94133851a0374088c83700c30a3403040dd80320214027828d012a011c34380c72322043c06e8179249d043e14585652d290376027828d012a011c34380c7003202148c887f724b20a2c918947100061cd43a2925524a6086410a87cb249a595c92b4019800e09941468095008e013c09c827b0d0e031c14581cd01ca002411287a703ba0dbcb99886b25e20b2400c83a5065a04440b089352e6e1f6c15580aa819b024c0718687018e03ec91d874509e648f427a813d02da48e491b85610ab6132a05ac2f92331013e0278017808e005a042c5650119013e1468009010a011e06e837f051a013c1f480cd012a011c1d28515016a1f6c10e89350069011e1468009012a1c2c029804704fe5cdc10e40cd812a033406e828d009e078c18281be819b033406ec05f000d0336170828b01c60dfc04a828d013a0fa4082804f001203341d28515016a1f6c25f815c819b035438580530606089c100822d03e20c7c3b080cd0aba0232066c0cd228e0814b6e91b2819b46ac0bc92b0812b094c373828d009e02545bc8133019a06c461640cd9a422de414680c70aca1fdc145856118e632dc2188a31028e0ea41b08d23111e00e4b6597db008233940879246812b1b9c3fb804f0aca0a34145808d012a58742b08c73196e10c4518814707520d841fa80cd111e00e4b6597db2be2079406e804117ce365c74c8f3f1e9239440be837507321d841a340dd818e46e48cc81fd031e07c414f4095851a1b9c02780c70aca0a2c0718095192a1a0406a815f24761cd492086f719450256373804f0aca03742ad809481bb06c45f34095851a1b9c04a80d102be01040d88b9b044a2fd405dcac50dee21f446880dc812b06c45f5404f813a013a00bc28d05161594a7280c7033615846398cb7086228c40a681a1111e02ec04a83ef0dca005c8d19267025a49aa0cdc28d018e5394145819f0e6a1cfc31c80e305d648fc920819b0d7a0ba40d886be833f158414680c729ca0a2c2b2819f001a0ac403096dd0c72038c91b96e52472049c91d419f833e156c2b085650345067e3fb8561051a031ca72856517ca1964372801724ee067c0b281b117e1068e3cd828d018e539403080170dca4a2c93b84390362067e0b28c9e83373da47df86b71b9101ae2e586f70f1a01aa0cbc3790f1506561be8514831b065465f404b809606340cac1b1182d0636025807f03622e0a0c5d07d052d05ee0d8817a816706f40594183816606dc5b1417f97a606dc5b24177afe205da0bdc1bd190905de5b681bd191101fe33f807e82db107c03f408d811a01fa0b2c4db00fd057e267807e82b3139c03f414b883a01fa0a0c41b00fd04f620c807e8263105c03f412f882a01fa096c41300fd04ae208807e824f103c03f4125884201fa091c67b00fd02be22080ae82430aa40d7409d84be027208ec35105c504667b487e11ecd03f67c387e11f09037625e85730971036e2d285ab0381033e06792c701de4822067c0fb235902f612d8427268200e2059cc8103622f3a042c085027102be2b093428127024c3198c24812703440698cdc812307cc03f4089825e0222030c0092c8e0cbc3fb837b05165c2417680090fee15941bd832f07820d4c030807f2e121454145964701260bac2ad873b0e7e038c3cd80af01220be405940af8012591c06886810179024e004837b065e1fdc1e083532e1214541459647012602bc05d861d012102f60049647018e02f40ba975c817b03cc077919a81771fdc1bd832f2e120a2c0714091818e024491a923324860b945e581b118f502461e1813303e20242057c79b0c4a15543e84093840a0aec09480928123031ca729232801304ec004825280470ddc16c82d50eba075c3db957f0475002605d8023015e00240f48091000e014c26381a881230484817859928aa029c35b80910fb65ce4003875d29bd02ee01180af031a0652011c0af00ce0024011803928aa5b6417d8758815f047c197813b0012001c12f80a904a603641bd97090fb6024649a8006811f1bbc600405dadba532a02bc655011e04f2020c3f900fd00ce019807f09de1c2c02e86cf0da60a2c17d80410bb2015c3fe80710f36504c0ac80fb01e648bc3af92e280830bec145805d006601fc2b2873d03861c2c02b83af28ca010202ec09105f600cc03f84ef0e16056401b879b00e2085c02e828b00ae1ff41989413051202bc07d80f32ae205b48da409185f600cc03f84ef075e02ec05e86ff02e2159410b805d8e160a2c02b81c3019d015e0a080528067037413b828b0512036c20683af02b200cc01b85d92daa16bc2788049299a109c0d585f128ca05bc3a1803117be01448e3805d00ae47f407c919880af011407d93e4808b10e40de80448067056406e828b01b60ebc10b83e32daa085c3858053081a533401980710f361ff49fc83f9012206f402b40dd8e160ebc10694ed00a61ebc14583e3038601c43cd87fd019e4b8c07781a702da48ba067c0710ea102ce0ef92bb25821044963406197be5d1a020c0712ee100c622780dd00fd00261c387a900c2)))) (q (q (ReplayFast.packedGroup 6 0x2a49088141243502a60b6814b2801029e9e891f9024a4f22040c12f027a4842005cfbf0f1a3b2a002c009014e017c00280530b120d643d485610dca02a4005817928ca0204804400b80121ea42b086e50002002c8048feb07661752005c0090f52158437280010b120d640ba816f001606acb7b97ef18c902a600485ef014e017c029858906b20f04001817928ca57cc0258ffa814f002400280530bde156c2b080a702921d0428a808d0f521b940c980232305029e02980010f52000c04684aa80a71594004400580121594002835f014e586c05480530bf502a600485ef06b25b2c0a4405380be00141b18053051a0f842c483590512539c0bb4053801213c40b1800100be1ea4063800300a61a1c7e8903502da40aa053c17902ea047202fc05f001100ae00480010fb600aa052d30127a214ec9dc409da5fe4c0c0959306805b017c016409187ee08f43ee8218811702cc0c14079832601fc05840678ab60026016800880cb0acc01f4043800605da012d2070ac200949f3812500f24fbcaae805101ee49ba012d20700be03bc07a92c524de57cc01293ef02da4efa016c02d0006022a004c11f00ce002417095af014900261708009008616cc05b400980ca0b84004404d809a1844ac84087810e0242032d43b05c20194104945907c60b0204dc5af217d02260ac81651ec9015602a81b101110216042920c812b04d40bb40198cbe1d3400c409181224f0a042c0852789024e0bd817e81234f7c096920a810f021c093813123ed021e9dd814b24010216096814b27c1020eaba94b90a7251fa03cc079024e04c48fd4079a40e052c9df4077875625bcb63956a80e74fec0a5921480e305040b6920a80d748140b693bc80c74fb49e8812d2435018621e802322c9013e2ec80312c7e013ca3240238046350202cd39d23da04c49c8405580f22e6c35a82d680a7046476f404f826e0fb4b1c8647275d011e37b80d52f9e2364048400980120292019c09b01c200cc06f403da3f2049c9024035a7924f940969210804b014424595508047021c67e40218bae141200fc0e301c201dc65b401980d20bbcb0840178022580a003d21927fe04c49f540038032005c00384f1078a1fdcbc9828d051615942ad80970072038c2b080230006008431c802518ba312400f8caa804b30dc6578c6f02be0cbcb4582ad07c9008614586510516005c00387f7078a13c42ad828d012e008c00180e32f2600e402f8565003206c4010402397be56cc4ce888a8043075c010837b065e1964b65879b0a520d4c05c82d480432e6c5cf8bb70206007e112815f0045006600b800709e20f14bc9828d05160aa47358019003e15942ad805f0006038c01085610dca06c45cd877903b24b2c0af8b7a8043034404980d303b23562001c0e30005007e00b828d000e13c41548e6b078a0a2c01080e30d42000e001814301f603cc8d44019802e001c1e29793198a06c402f8c1c800f0a340038019044a04ea00cc155004a007c1548019000e005cbc9828d0516011c01a8053009e16f404e83e92b5a045c082803d0aba1b9413f860b01a20234955806f23a1013e00b8047006a0362023c155004a006400f80172f260a34023804f01b1014e73588372d4e0794911874709de223c046810b236d013e003804f06e61e942de83e92b5a528408680a700a6048431f82bf1baa089a029c2a904fd013e154827b0b7a0dfc1f4819d0dca09fc866404782aa009400f82a9051a0a2c17083f5008e05f402a83fd215203d43bf901e808f28c40aa8019003e0dcc3d28007051a013c113804707320a6cb5282f2809f0b840aa80250032007c1b987a5000e0a2c027805504a20e6414d831f25e25eec434886b10f20884b9980e90225013e00f801906e6001c3d28025015a08ec43592f100c500960128154808f03140a8403587520b84146828b0069009600f81d9051a04ea00fc01f002e56bc02c401f851a001c00b97930516007c0f6822d03ba08941d48a31007200941148047049a053c178873d0dfd011e11281f100d605a2012c4c109de05a411480d50047010405d401f84560cbc1bd8019051a065c00380172f260a2cb6587db0e8e1d0c39e813b044a008c0eb8047004a007c08380e4803f5b2c3ed832f06f6065c3d28a31056a1bfc01c807104c20fd400f91c70b9a059c3ea82db05aa25c43ae8299289220142b787b6804b0cbc09c81bb00e606fc51881db004a00e2023c0f9047202b49fd9397043606ea011c023014e03e424d8bdf0005008e0cb8225047621ac4388877008e008c2d5811b0395008e4b38225032e1e943db80230eba0a6414e82db04c22f7c44c849b0c4e09ec99f944e808f21cc40c810d0252036c0c880c8806b518cb6d82f12216223c2bd95710e8e52ea00cc0172f2600d200bc061012a013c0b2801700320a340238687018e0a2c518805301060bc404284b100e249e409d873f03a1020e0298095002e001c14687db126a04ea029c01700320a2c385805301061fcc178404f8ac6013a042c155033206bc0554083802e00d2027c0170e16013c3f98082809f005c003828d012a0a2c004827f02765cdc0544019803202d40878085009e0a3404a80470d0e031c1458093022248c205ac08500320a3404a80470d0e031c14580e3012603348c6408580321fdc1468095008e) (q (ReplayFast.packedGroup 6 0x5dc29d80e90f3601a203dc067059a01ec018816f000605dc074879b008a01a6034812880f7019c16680d501a60144a30960305fa06b403d8003017203340bb407b80ce035406880c9026a01649f693f7267605d40bc814b05b604749c8406b81f203d4908401b80ce014c06a80ab01a2145c0358031026a006a035c0d100a6035405585170f52019c16680db00d65fb4aba812100b604d4045809301ce449a035c0d100a60354055851700ce1cfc08b81192dba04d43a5806380d6018a038c0530e8a00d200ed28f003a49b2019c06f006501a6213813500d204bc09380a480d34ef40a093ec8037014c03380170035017e04e806900be4bf2034c141024e4c1202fc1330139017637686f1175d013e0338010809b0164001813480230044026816f01aa0b340748153009e017443783ee80bb21bcaa580df2cde026a02cc0812802486c09893ec8023019c008404f804a033a008c05d009a05bc06a82fd009e01642c38595012e0044b1780d728c2191c2408737002e05c402f82ff216a01a4147810d0f3609dc8e38023010249c490d4069821e0ea41bd950280bf1b9408987bf01a2062a008c04f00b2025c02e804d02de035417e817102d60b6c00883ef2c06181403480708023035402682fd02d605c416d804f00b2025c02e816f00221cdc02f8071238e5aac039c277021901c6039800d2546034414b405f812e0bf426583ed0c0a0454b0791c70046017c04080d101125002027c04d02de035405580a909960fbc1f680d700221cdc304860502e2013c3ce960f0bfe017a02cc02b009a035402c94610e6e061c066810880b30134015817100e205ac166816f01aa0bf416d807b001a1e6c01184af030e03340a681470b2e4d2c02c808119da506415992ee80f705c406a804d05fa05ac16d802b00e201740b780738326056a038c16f01aa0bf450b91c700fa583c30886050a8e580c2cb80cd0e6d0176026816f01aa0bf402892512bba164cb0186090c0a151cb60802b00ce017424980dd022a045c0b8816b05b6017c034c7c1238d017e0c9802302a1017606a960302de0bf40c3835d030a0d3c81b80c10bf601f40b891c7032600948b0404d82de5fb40184041811a00f60748022807702340c9400b8f62002a00dd7852aea029a00cc15f02b23dfa00ac019029e0054098921c8033500c9f3813d24250056097814e8027004c00a8019010e0354aae805100360b7409880f724d1006e0098019010e005400d805101aa557200dc013059d00560098019002a4804905812f2429005600a812502624fa200ad3fb027a4f7a009c01905a2006cb0d812b0026122c00a80f524d1005609e80f524f9004e05980db00ce03541f683ef0c12181c009801508b2143409c401b816e489405980192402586c095801b017645ac0338117000600ea00dc2d10166036c7ff80192c3604ac27b847b0b2e121c2459215016e480403380bd00823dfc0c4801b062e032caf7403b817a007602080fc803752342a340198036006400e803b242a02dc1688fff2fda02cc06d8121020a017c03380d50c1e19b402681890176063201dd7ed02da457405980db01de03d4967927d00f60484aa5401d803600640388072803753ccbc280e10cce0b7ca6782d1062e00742a280b90d2e007400d8139017611643038694803b02b405480c28033005c00c93cd007600f400c93cd0cce0b7c95f801d01e24f0a01dc01902924f34010c0672f09007600c91f7242a18f4333801d0e060fc200ec6670c7a3ffc1689785299e0b7c00891af2c06008423d8483241603b48cf4019828647dc0a4801d01b20bf48e7862b0a9a47142a580990a8a03842998fff0cf20b44249919f298a00ec8ee81cf00d2218442a81e10552006491095d900b90076168896f23ba15ac00e920b034246bcbf689572972471404c921f05de098c2568eab010638220a1c143002f019c06a8105299a181400b414981aa019c265401d8166036c23d814902721514a669591003a4ada0a1c067034203bc95f412b82564f348fb813d277504ae0a1816d025648020aac443017d052e974812f25d501ae035812b027a47e2040c081240a04949f2403d81761a5a01ac035007a052c09893bc82a34fdc0409418829f4fbc092920681fb03f477540d381a602a4aee414981a6036c292813882874fa40969214827716442c7813a826f002409b812b027a47ea09dc527021104e62cb800586a2001209bd21d025a4f4a09ac2cd02360112099c12f260104a69f2940102564f22090c18701ca06ac03d81a1075e22d412a411f83620a9a08ec2af007d00960128176823703a40bb40258006012a004c0250011026e04d8008823352b40044117ab8a0022027c04f0011025604a800880430084004401f803e0022057c0af0011044e2188008812f025c0044037806e0022088c1350011043e2d48008821b07d4004404980920022085ccb7001100360068008820f31cc0044105adca0022081cbe5001103ee175800881e7128400440e9ac3a0022072d597001103862eb800881bb179c00440db8bca002206cc555001103562b0800881a716b400440d18fe20022066c5d9001103263fb8008818b1fd400440bb89e2002205cc5f1001102de2f78008816b17b400440b38bd60022056c5b3001102ae2d88008815316bc00440a7814e) (ReplayFast.packedGroup 5 0x1c085802327560096a3a801b00a6000c025927f01d64b42011c0d50dca014c0338003001e04144ab830d0c0a079c00d804b041e008ca0c400f8dca003c245801b009649fc07a9218801f1b9400d804b27d64f3c0969218800f00ac05b80532fda05bc06a83a72d961b94033801d00061e6c01a800700160094a0c803b2435001e0b880532fda05ac0b780d5074e5b2c3728287003a019c001803700e6001c017803f007a0104007807f23d205cc0329218807f0354372803f274a50649bc921b0426064a01fc0d50dca014c001807900fe048c915895127ed00d63cd86e503a602c4a0c922b027a4fda015c02b0033000c0298018805700d400e805301aa019c008802b0f421b92015c03501d2014c015801d01aa00fc1bd82cb07e500fe012801b27fd0076029801c806b019c02980030d2e0044085879b004a002ca0040058006014c04483a700ce00d4085804902de13dc14380c729ca0014020919a806b014c00182870d2e012c37080c700aa539493e403386965c1a00fc0a104e2007a010c6392591007600186968027047c009401b8a3e00fc0d881b4802f18e496e40138ce601740478ba4801710e40d88cb308f2331a003c70504fa0432001c0530005001603595412349000e033800b0072001c00280b301b6035403382cd0176000c009801700b5004e003800300ce0b3405d8013018e0a240bb801b01d23bac7868e87008e37ba009c0070006002c03382cd0176004c30094e50512006e0bb81bd01d22ff460f8bcb008e2eaa00bc18702ed004e0038003016e019c166817701d21e6c022801c8017002c00380b301b602dc03382cd0176000c39f94ab0692006cbd8817680171d14003c067059a001c001811a800f019c166800701921cf40bb80670042005c1668007001605bc06e80b5019203540c080e5006a01bc051815480171e6c0648743008a0162003c03300ce1e6c00b80d5019a02e400180ab0152109c01a80bf092202bc06b8013002a01640058006806b019c0668017006a05bc0c080e500ce005c0fc80348067019c1668042802f019cbc2803300ce01d400b805e8067019ca664007800e00cc09e812f241d00ce901812527c5008606a804d2d0a00840338033000600d61668177026a03a43cd80348067014403382cd02de000c0bb80e900660392028c067059a030c41a804d00ce0b34063828d015e008403382cd02ee03a43cd804500e10086010804d809a005c028806700bf000c166817701d21e6c02280a680a301340338100809b0354033807b00be0144b0181ad009a014403382cd02de000c0bb95f101c9017e03382cd006205bc001805f084e))) (q (ReplayFast.packedGroup 4 0x604000800305290006002805301aa019c001800b0216041c1d4814d028e05bc00387db016e02d4000800f01121c1444781a107de0032007c0cd030e442c2cb8547028a182434b888f2c0600c2003c003000a002c003979c8017019c00b8039000e00b4002805301aa000c0058013001e00640ca8697009602dc0088027062a1b9400d82f9261a14ec9f54019800a000c14840138016005c016800501aa019c001820b035a52bc00c80e30026007c05b865900364b6c048942a803f038c010400f802e00b4002800300321c140718013003d002e01680670016008c03380050006003a011c00501c5007e96e940b012202dca164017805a001403380030206044c071800b001f1e6c3828057002d001e016800500a603540338003065e0cb40b8869702160efc1db83bb0522003c05580fb049200a40258006801f0cbc06a8003000a014c016817102161b9434b870500ae012c00d9416801b015c042400580ce0b3400e83a700a603540338003000a1ea405580c50206003407d838102260a1cb6596dd078203cc0ab81790eaa1d5c025800706ce007c06780db08fa04e2003c79b00c1001600e83a700a603540338003000a00ac05b96cb0dca001c074832d006601dcb88800f106a0092003c02b016e03541d396cb0dca0a1c002801d00a6) (q (ReplayFast.packedGroup 3 0x3540338009001e0034003400f81b602ac19c8a7108f604ec08b400d80ce014c00280e90f365fb400e800100ce002c029813500c5002600e800502d6000c71780ab00a6000400580d500ce03fc00380e92fda01143cd80628007014c0018697000a002405b8053009d0026001800f00a613dc00780db0166001406a801108f6002403e8007030e03a403981391016530a004c0d500a6004417e801d0002019c213800d000a05c40058003238e04fc036800880230074006800b00a60004001809f026d003e006800b00a60004001809f0d2e0052006c00500a65fb2005c16f0009001e0008094800b00040888177019a) (ReplayFast.packedGroup 1 0xa002c02980670002007400180b7026a001c074879b2fda0162001c0030156002405c80cd000d0026001800500a6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38386 : (runProg 6 (evenMask 217) (s38386,get4 s38386 0) p38386).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1.H2 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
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
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z535 := (m.lowC 10 0 [11, 8, 14, 26, 42] (by decide))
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
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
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
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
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
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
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
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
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
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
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
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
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
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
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
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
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
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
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
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1478 := (m.upC 28 0 [24, 12] (by decide))
  have Z1480 := (m.upC 28 0 [20, 12] (by decide))
  have Z1481 := (m.upC 28 0 [20, 60] (by decide))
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
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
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
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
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
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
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
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1938 := (m.upC 37 0 [39, 45, 53] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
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
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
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
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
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
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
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
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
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
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2851 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2854 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2857 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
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
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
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
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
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
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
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
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3363 := (m.bitC 4 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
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
  have Z3473 := (m.bitC 15 4 (by decide))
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
  have Z3508 := (m.bitC 19 0 (by decide))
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
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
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
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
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
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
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
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4253 := (m.poolC true [19, 21] [16] 0 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4273 := (m.poolC true [19, 35] [16] 0 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4277 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4281 := (m.poolC true [19, 38] [16] 0 0 (by decide))
  have Z4282 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4285 := (m.poolC true [19, 41] [16] 0 0 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4303 := (m.poolC true [19, 59] [32] 0 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4359 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4375 := (m.poolC true [22, 26] [32] 0 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4387 := (m.poolC true [22, 37] [32] 0 0 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4395 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4411 := (m.poolC true [22, 59] [32] 0 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4439 := (m.poolC true [25, 38] [32] 0 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4459 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4479 := (m.poolC true [26, 37] [32] 0 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4503 := (m.poolC true [26, 59] [32] 0 0 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4541 := (m.poolC true [31, 59] [16] 0 0 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4577 := (m.poolC true [35, 59] [16] 0 0 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4589 := (m.poolC true [37, 38] [16] 0 0 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4611 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4612 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4625 := (m.poolC true [38, 42] [16] 0 0 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4630 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4631 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4632 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4635 := (m.poolC true [38, 55] [32] 0 0 (by decide))
  have Z4636 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4639 := (m.poolC true [38, 59] [32] 0 0 (by decide))
  have Z4640 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 62] [16] 1 0 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4648 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4664 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4684 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4699 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4709 := (m.poolC true [55, 59] [16] 0 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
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
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [12, 60] 0 1 (by decide))
  have Z5890 := (m.poolC false [10] [12, 60] 0 1 (by decide))
  have Z5902 := (m.poolC false [18] [12, 60] 0 1 (by decide))
  have Z5922 := (m.poolC false [39] [12, 60] 0 1 (by decide))
  have Z5938 := (m.poolC false [54] [12, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [57] [12, 60] 0 1 (by decide))
  have Z5950 := (m.poolC false [63] [12, 60] 0 1 (by decide))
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
  have Z5977 := (m.poolC false [3, 18] [12] 0 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6017 := (m.poolC false [3, 57] [12] 0 0 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6037 := (m.poolC false [5, 10] [12] 0 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 17] [60] 0 0 (by decide))
  have Z6049 := (m.poolC false [5, 18] [12] 0 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6089 := (m.poolC false [5, 57] [12] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6131 := (m.poolC false [6, 33] [60] 0 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6153 := (m.poolC false [6, 54] [12] 0 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6155 := (m.poolC false [6, 54] [60] 0 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6167 := (m.poolC false [6, 63] [60] 0 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 63] [12] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6349 := (m.poolC false [17, 18] [12] 0 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6351 := (m.poolC false [17, 18] [60] 0 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6389 := (m.poolC false [17, 57] [12] 0 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6537 := (m.poolC false [33, 39] [12] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 39] [60] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6557 := (m.poolC false [33, 57] [12] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6561 := (m.poolC false [33, 58] [12] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6589 := (m.poolC false [34, 57] [12] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6617 := (m.poolC false [39, 57] [12] 0 0 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6625 := (m.poolC false [39, 63] [12] 0 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6681 := (m.poolC false [53, 58] [12] 0 0 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6683 := (m.poolC false [53, 58] [60] 0 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6701 := (m.poolC false [57, 58] [12] 0 0 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [57, 63] [12] 1 0 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6709 := (m.poolC false [58, 63] [12] 0 0 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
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
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 57, 58] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 54, 58] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 57, 58] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 58, 63] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 63] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 58] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 63] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [10, 51, 57] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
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
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 63] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 54, 58] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 57, 58] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 63] [] 0 0 (by decide))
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
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 54, 58] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 57, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [51, 54, 57] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [54, 57, 58] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h8 h16 h60 h72 h76 h80 h84 h88 h103 h108 h124 h127
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u24 := (R u88 Z1201 88)
  have u29 := Z1466
  have u93 := Z1467
  have u44 := (R u108 Z2242 108)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s38386 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z3315 u124 124) u127 127),Z6014,(R u1 Z3 1)⟩,⟨Z982,(R Z4274 u84 84),Z6851,Z982⟩,⟨Z1811,(R (R Z5171 u103 103) u127 127),Z7806,Z1811⟩,⟨(R u49 Z2502 49),(R Z5559 u103 103),(R u49 Z2502 49),(R u49 Z2502 49)⟩⟩,⟨⟨(R u65 Z130 65),Z3563,Z6212,(R u65 Z130 65)⟩,⟨Z1190,Z4496,Z7027,Z1190⟩,⟨Z1956,Z5259,Z1956,Z1956⟩,⟨(R Z2649 u60 60),(R Z5655 u103 103),(R Z2649 u60 60),(R Z2649 u60 60)⟩⟩,⟨⟨(R u1 Z408 1),Z3738,Z6518,(R u1 Z408 1)⟩,⟨Z1394,(R (R (R Z4639 u60 60) u103 103) u124 124),Z7356,Z1394⟩,⟨(R u45 Z2095 45),(R (R Z5362 u84 84) u127 127),(R u45 Z2095 45),(R u45 Z2095 45)⟩,⟨(R Z2835 u127 127),Z5745,(R Z2835 u127 127),(R Z2835 u127 127)⟩⟩,⟨⟨(R u45 (R u29 Z637 29) 45),Z4130,Z6701,(R u45 (R u29 Z637 29) 45)⟩,⟨(R u93 Z1530 93),(R Z5084 u84 84),Z7629,(R u93 Z1530 93)⟩,⟨(R u109 Z2316 109),Z5459,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z2999,(R Z5833 u103 103),Z2999,Z2999⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3352,Z6050,(R u65 Z27 65)⟩,⟨(R Z1010 u24 24),Z4326,Z6875,(R Z1010 u24 24)⟩,⟨Z1837,(R Z5192 u127 127),Z7845,Z1837⟩,⟨(R u113 Z2521 113),Z5579,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3596,Z6280,(R u65 Z232 65)⟩,⟨(R u93 Z1287 93),Z4530,Z7086,(R u93 Z1287 93)⟩,⟨Z1976,Z5283,Z1976,Z1976⟩,⟨(R u113 Z2708 113),(R (R Z5677 u60 60) u124 124),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u76 Z497 76),Z3795,Z6557,(R u76 Z497 76)⟩,⟨Z1418,Z4680,Z7499,Z1418⟩,⟨Z2161,(R (R Z5382 u84 84) u103 103),Z2161,Z2161⟩,⟨(R Z2865 u24 24),(R Z5764 u103 103),(R Z2865 u24 24),(R Z2865 u24 24)⟩⟩,⟨⟨(R u16 Z729 16),Z4175,Z6727,(R u16 Z729 16)⟩,⟨(R u29 Z1568 29),Z5103,Z7718,(R u29 Z1568 29)⟩,⟨(R u45 Z2333 45),(R Z5481 u103 103),(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨(R Z3051 u127 127),Z5853,(R Z3051 u127 127),(R Z3051 u127 127)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3456,Z6092,(R u1 Z44 1)⟩,⟨(R Z1119 u24 24),(R Z4366 u127 127),Z6897,(R Z1119 u24 24)⟩,⟨(R u108 Z1858 108),(R Z5214 u103 103),(R u108 Z1858 108),(R u108 Z1858 108)⟩,⟨(R u113 Z2553 113),Z5603,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R Z294 u72 72),Z3649,Z6378,(R Z294 u72 72)⟩,⟨Z1335,Z4576,Z7137,Z1335⟩,⟨Z2030,Z5308,Z2030,Z2030⟩,⟨Z2760,(R (R Z5699 u60 60) u124 124),Z2760,Z2760⟩⟩,⟨⟨(R Z535 u12 12),Z3842,Z6596,(R Z535 u12 12)⟩,⟨(R u29 Z1478 29),(R Z4707 u127 127),Z7541,(R u29 Z1478 29)⟩,⟨(R Z2212 u44 44),(R (R (R Z5405 u60 60) u84 84) u124 124),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z2883,(R Z5790 u103 103),Z2883,Z2883⟩⟩,⟨⟨(R u16 Z793 16),Z4206,Z6766,(R u16 Z793 16)⟩,⟨(R Z1655 u80 80),Z5127,Z7742,(R Z1655 u80 80)⟩,⟨Z2382,Z5501,Z2382,Z2382⟩,⟨Z3205,Z5874,Z3205,Z3205⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3500,Z6153,(R u1 Z92 1)⟩,⟨Z1161,Z4422,Z6987,Z1161⟩,⟨Z1934,(R Z5234 u127 127),Z1934,Z1934⟩,⟨(R u49 Z2591 49),(R (R (R Z5629 u60 60) u103 103) u124 124),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z3697,Z6426,(R (R Z349 u72 72) u103 103)⟩,⟨Z1360,(R (R Z4610 u60 60) u124 124),Z7171,Z1360⟩,⟨(R u8 Z2046 8),(R Z5340 u84 84),(R u8 Z2046 8),(R u8 Z2046 8)⟩,⟨Z2784,Z5723,Z2784,Z2784⟩⟩,⟨⟨Z557,Z3874,Z6662,Z557⟩,⟨(R u93 Z1496 93),Z5062,Z7582,(R u93 Z1496 93)⟩,⟨(R u108 (R u76 Z2281 76) 108),Z5432,(R u108 (R u76 Z2281 76) 108),(R u108 (R u76 Z2281 76) 108)⟩,⟨Z2965,Z5809,Z2965,Z2965⟩⟩,⟨⟨Z907,Z4240,Z6817,Z907⟩,⟨Z1736,Z5151,Z7772,Z1736⟩,⟨(R u16 Z2455 16),Z5528,(R u16 Z2455 16),(R u16 Z2455 16)⟩,⟨Z3268,Z5976,Z3268,Z3268⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3319,Z6020,(R u1 Z9 1)⟩,⟨(R Z986 u84 84),(R (R Z4281 u84 84) u103 103),Z6857,(R Z986 u84 84)⟩,⟨Z1815,Z5178,Z7811,Z1815⟩,⟨(R u113 Z2508 113),(R (R (R Z5563 u60 60) u103 103) u124 124),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨(R u8 Z153 8),Z3569,Z6228,(R u8 Z153 8)⟩,⟨(R u88 Z1231 88),Z4506,Z7032,(R u88 Z1231 88)⟩,⟨Z1962,(R (R Z5265 u60 60) u124 124),Z1962,Z1962⟩,⟨(R Z2653 u60 60),Z5661,(R Z2653 u60 60),(R Z2653 u60 60)⟩⟩,⟨⟨(R u65 Z447 65),Z3758,Z6532,(R u65 Z447 65)⟩,⟨Z1401,(R Z4644 u103 103),Z7373,Z1401⟩,⟨(R u109 Z2116 109),(R Z5368 u84 84),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R (R Z2839 u103 103) u127 127),(R Z5749 u127 127),(R (R Z2839 u103 103) u127 127),(R (R Z2839 u103 103) u127 127)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4146,Z6709,(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1534 93),Z5089,Z7691,(R u93 Z1534 93)⟩,⟨(R u109 Z2320 109),(R Z5463 u127 127),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3016,(R (R Z5837 u103 103) u127 127),Z3016,Z3016⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3395,Z6062,(R u65 Z31 65)⟩,⟨(R u29 Z1057 29),Z4343,Z6880,(R u29 Z1057 29)⟩,⟨(R u108 Z1846 108),(R Z5197 u84 84),Z7849,(R u108 Z1846 108)⟩,⟨(R u49 Z2525 49),(R (R Z5584 u60 60) u124 124),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R u8 Z250 8),Z3619,Z6349,(R u8 Z250 8)⟩,⟨Z1307,Z4536,Z7091,Z1307⟩,⟨Z1983,(R Z5288 u103 103),Z1983,Z1983⟩,⟨Z2736,(R Z5682 u103 103),Z2736,Z2736⟩⟩,⟨⟨(R u76 Z501 76),Z3811,Z6564,(R u76 Z501 76)⟩,⟨Z1440,Z4688,Z7517,Z1440⟩,⟨(R u108 Z2176 108),(R (R (R Z5387 u60 60) u84 84) u124 124),(R u108 Z2176 108),(R u108 Z2176 108)⟩,⟨(R u88 Z2870 88),Z5769,(R u88 Z2870 88),(R u88 Z2870 88)⟩⟩,⟨⟨(R Z772 u80 80),(R (R Z4180 u60 60) u124 124),Z6734,(R Z772 u80 80)⟩,⟨(R u93 Z1582 93),Z5111,Z7725,(R u93 Z1582 93)⟩,⟨(R u45 Z2337 45),(R (R (R Z5485 u60 60) u103 103) u124 124),(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨(R u109 (R u93 Z3141 93) 109),(R (R Z5860 u60 60) u124 124),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3463,Z6120,(R u65 Z64 65)⟩,⟨(R u88 Z1125 88),(R Z4390 u103 103),Z6909,(R u88 Z1125 88)⟩,⟨(R u108 Z1862 108),(R (R Z5219 u60 60) u124 124),(R u108 Z1862 108),(R u108 Z1862 108)⟩,⟨(R u113 Z2557 113),Z5611,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z298,Z3671,Z6386,Z298⟩,⟨Z1346,(R (R Z4580 u60 60) u124 124),Z7148,Z1346⟩,⟨(R u8 Z2034 8),(R Z5312 u127 127),(R u8 Z2034 8),(R u8 Z2034 8)⟩,⟨Z2769,Z5703,Z2769,Z2769⟩⟩,⟨⟨(R u76 Z541 76),Z3848,Z6608,(R u76 Z541 76)⟩,⟨(R u93 Z1484 93),(R (R Z4712 u60 60) u124 124),Z7545,(R u93 Z1484 93)⟩,⟨(R u108 Z2220 108),(R (R Z5411 u84 84) u127 127),(R u108 Z2220 108),(R u108 Z2220 108)⟩,⟨Z2887,(R Z5794 u103 103),Z2887,Z2887⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4212,Z6795,(R u49 (R u1 Z846 1) 49)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5133,Z7746,(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u45 Z2386 45),(R (R (R Z5507 u60 60) u124 124) u127 127),(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3209,Z5938,Z3209,Z3209⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3508,Z6160,(R u1 Z102 1)⟩,⟨(R Z1171 u24 24),(R Z4439 u103 103),Z7004,(R Z1171 u24 24)⟩,⟨Z1938,Z5242,Z1938,Z1938⟩,⟨(R u113 Z2605 113),(R Z5642 u127 127),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u8 Z354 8),Z3712,Z6434,(R u8 Z354 8)⟩,⟨Z1375,Z4616,Z7263,Z1375⟩,⟨(R u8 Z2050 8),(R Z5345 u84 84),(R u8 Z2050 8),(R u8 Z2050 8)⟩,⟨Z2789,(R Z5728 u103 103),Z2789,Z2789⟩⟩,⟨⟨(R u76 Z594 76),Z3878,Z6672,(R u76 Z594 76)⟩,⟨(R u29 Z1501 29),Z5068,Z7587,(R u29 Z1501 29)⟩,⟨(R u45 Z2297 45),(R (R Z5440 u60 60) u124 124),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R Z2972 u60 60),(R (R (R Z5815 u60 60) u124 124) u127 127),(R Z2972 u60 60),(R Z2972 u60 60)⟩⟩,⟨⟨(R Z932 u84 84),Z4246,Z6833,(R Z932 u84 84)⟩,⟨Z1751,Z5158,Z7782,Z1751⟩,⟨Z2469,(R Z5534 u103 103),Z2469,Z2469⟩,⟨Z3278,Z5986,Z3278,Z3278⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3328,Z6028,(R u65 Z19 65)⟩,⟨Z993,(R Z4288 u84 84),Z6861,Z993⟩,⟨Z1821,(R (R Z5184 u60 60) u124 124),Z7816,Z1821⟩,⟨(R u113 Z2512 113),(R (R Z5569 u60 60) u124 124),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R u76 Z176 76),Z3581,Z6252,(R u76 Z176 76)⟩,⟨(R u88 (R (R Z1250 u72 72) u84 84) 88),Z4515,Z7039,(R u88 (R (R Z1250 u72 72) u84 84) 88)⟩,⟨Z1967,(R (R Z5274 u60 60) u124 124),Z1967,Z1967⟩,⟨(R (R Z2676 u84 84) u124 124),Z5667,(R (R Z2676 u84 84) u124 124),(R (R Z2676 u84 84) u124 124)⟩⟩,⟨⟨(R Z480 u12 12),Z3763,Z6538,(R Z480 u12 12)⟩,⟨Z1408,Z4655,Z7395,Z1408⟩,⟨Z2144,(R Z5373 u84 84),Z2144,Z2144⟩,⟨Z2843,(R Z5753 u103 103),Z2843,Z2843⟩⟩,⟨⟨Z696,(R Z4158 u103 103),Z6717,Z696⟩,⟨(R u29 Z1554 29),Z5093,Z7703,(R u29 Z1554 29)⟩,⟨(R u109 Z2324 109),(R (R Z5470 u60 60) u124 124),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R Z3021 u60 60),(R (R Z5844 u60 60) u124 124),(R Z3021 u60 60),(R Z3021 u60 60)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3418,Z6072,(R u1 Z36 1)⟩,⟨(R u93 Z1083 93),Z4354,Z6887,(R u93 Z1083 93)⟩,⟨Z1850,(R Z5203 u84 84),Z1850,Z1850⟩,⟨(R u49 Z2529 49),Z5592,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R u8 Z263 8),Z3635,Z6358,(R u8 Z263 8)⟩,⟨Z1322,(R (R Z4543 u60 60) u124 124),Z7096,Z1322⟩,⟨Z1994,(R (R Z5295 u60 60) u124 124),Z1994,Z1994⟩,⟨Z2748,Z5687,Z2748,Z2748⟩⟩,⟨⟨Z512,Z3818,Z6572,Z512⟩,⟨(R (R Z1461 u84 84) u124 124),Z4696,Z7523,(R (R Z1461 u84 84) u124 124)⟩,⟨Z2187,(R (R Z5392 u84 84) u103 103),Z2187,Z2187⟩,⟨Z2874,(R (R Z5780 u60 60) u124 124),Z2874,Z2874⟩⟩,⟨⟨(R u16 (R u8 Z779 8) 16),(R Z4186 u127 127),Z6744,(R u16 (R u8 Z779 8) 16)⟩,⟨Z1606,Z5115,Z7730,Z1606⟩,⟨(R u109 Z2358 109),(R (R Z5491 u60 60) u124 124),(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3169,(R Z5865 u127 127),Z3169,Z3169⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3473,Z6132,(R u65 Z68 65)⟩,⟨(R u88 Z1133 88),Z4402,Z6951,(R u88 Z1133 88)⟩,⟨Z1871,Z5224,Z1871,Z1871⟩,⟨(R u49 Z2577 49),(R Z5617 u103 103),(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨(R u8 Z308 8),Z3677,Z6396,(R u8 Z308 8)⟩,⟨Z1351,(R Z4588 u127 127),Z7160,Z1351⟩,⟨Z2038,(R Z5320 u84 84),Z2038,Z2038⟩,⟨Z2775,(R Z5709 u103 103),Z2775,Z2775⟩⟩,⟨⟨(R u76 Z545 76),Z3854,Z6617,(R u76 Z545 76)⟩,⟨(R u93 Z1488 93),(R (R Z4722 u60 60) u124 124),Z7556,(R u93 Z1488 93)⟩,⟨Z2235,(R (R (R Z5415 u60 60) u84 84) u124 124),Z2235,Z2235⟩,⟨(R u49 Z2908 49),(R (R Z5799 u60 60) u124 124),(R u49 Z2908 49),(R u49 Z2908 49)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z4224 u103 103),Z6803,(R u113 (R u65 Z872 65) 113)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5140 u103 103),Z7757,(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u45 Z2396 45),(R (R Z5518 u60 60) u124 124),(R u45 Z2396 45),(R u45 Z2396 45)⟩,⟨Z3232,Z5956,Z3232,Z3232⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3531,Z6172,(R u65 Z116 65)⟩,⟨(R u88 Z1177 88),Z4454,Z7010,(R u88 Z1177 88)⟩,⟨Z1945,Z5247,Z1945,Z1945⟩,⟨(R u113 Z2615 113),(R Z5646 u127 127),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R u8 Z360 8),Z3718,Z6448,(R u8 Z360 8)⟩,⟨Z1381,(R Z4625 u103 103),Z7285,Z1381⟩,⟨Z2070,(R Z5353 u84 84),Z2070,Z2070⟩,⟨Z2797,Z5733,Z2797,Z2797⟩⟩,⟨⟨(R u108 (R u76 Z601 76) 108),Z3882,Z6681,(R u108 (R u76 Z601 76) 108)⟩,⟨(R u29 Z1506 29),(R Z5072 u127 127),Z7611,(R u29 Z1506 29)⟩,⟨(R u45 Z2302 45),Z5445,(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z2990,(R Z5824 u103 103),Z2990,Z2990⟩⟩,⟨⟨Z941,(R Z4251 u127 127),Z6839,Z941⟩,⟨Z1761,(R (R Z5162 u60 60) u124 124),Z7787,Z1761⟩,⟨(R Z2485 u80 80),Z5540,(R Z2485 u80 80),(R Z2485 u80 80)⟩,⟨Z3304,Z5994,Z3304,Z3304⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3337,Z6037,(R u65 Z23 65)⟩,⟨Z1003,(R (R (R Z4302 u60 60) u84 84) u124 124),Z6871,Z1003⟩,⟨Z1828,Z5188,Z7840,Z1828⟩,⟨(R u113 Z2516 113),(R (R Z5574 u60 60) u124 124),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z218,Z3591,Z6270,Z218⟩,⟨Z1254,(R Z4522 u103 103),Z7067,Z1254⟩,⟨Z1972,Z5279,Z1972,Z1972⟩,⟨(R (R Z2680 u84 84) u124 124),(R Z5672 u103 103),(R (R Z2680 u84 84) u124 124),(R (R Z2680 u84 84) u124 124)⟩⟩,⟨⟨(R u76 Z488 76),Z3773,Z6548,(R u76 Z488 76)⟩,⟨Z1412,Z4667,Z7495,Z1412⟩,⟨(R Z2157 u44 44),(R Z5378 u84 84),(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨Z2852,(R Z5760 u127 127),Z2852,Z2852⟩⟩,⟨⟨(R Z720 u80 80),Z4168,Z6722,(R Z720 u80 80)⟩,⟨(R u29 Z1564 29),Z5098,Z7708,(R u29 Z1564 29)⟩,⟨Z2329,Z5474,Z2329,Z2329⟩,⟨(R (R Z3047 u124 124) u127 127),(R Z5849 u127 127),(R (R Z3047 u124 124) u127 127),(R (R Z3047 u124 124) u127 127)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3427,Z6084,(R u1 Z40 1)⟩,⟨Z1114,(R (R Z4360 u60 60) u124 124),Z6892,Z1114⟩,⟨Z1854,Z5208,Z1854,Z1854⟩,⟨(R u113 Z2549 113),Z5596,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z290,Z3642,Z6366,Z290⟩,⟨Z1329,(R Z4551 u127 127),Z7128,Z1329⟩,⟨Z2000,(R (R Z5304 u60 60) u124 124),Z2000,Z2000⟩,⟨Z2755,Z5694,Z2755,Z2755⟩⟩,⟨⟨Z531,Z3826,Z6584,Z531⟩,⟨(R u29 Z1473 29),Z4702,Z7536,(R u29 Z1473 29)⟩,⟨Z2207,(R Z5399 u84 84),Z2207,Z2207⟩,⟨Z2878,(R Z5785 u127 127),Z2878,Z2878⟩⟩,⟨⟨(R u16 (R u8 Z786 8) 16),Z4194,Z6755,(R u16 (R u8 Z786 8) 16)⟩,⟨(R u88 Z1641 88),Z5122,Z7735,(R u88 Z1641 88)⟩,⟨(R u109 Z2362 109),(R (R Z5496 u60 60) u124 124),(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨Z3182,(R (R Z5869 u60 60) u124 124),Z3182,Z3182⟩⟩⟩,⟨⟨⟨Z88,Z3493,Z6146,Z88⟩,⟨Z1138,(R (R Z4412 u60 60) u124 124),Z6958,Z1138⟩,⟨(R Z1920 u103 103),Z5230,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R u49 Z2587 49),(R Z5624 u127 127),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z340,Z3684,Z6412,Z340⟩,⟨Z1356,Z4595,Z7166,Z1356⟩,⟨Z2042,(R Z5329 u84 84),Z2042,Z2042⟩,⟨Z2780,(R Z5717 u103 103),Z2780,Z2780⟩⟩,⟨⟨Z550,Z3861,Z6628,Z550⟩,⟨(R u93 Z1492 93),(R (R (R Z4727 u60 60) u124 124) u127 127),Z7564,(R u93 Z1492 93)⟩,⟨(R u108 (R u76 Z2272 76) 108),(R Z5423 u103 103),(R u108 (R u76 Z2272 76) 108),(R u108 (R u76 Z2272 76) 108)⟩,⟨(R u113 Z2933 113),(R (R Z5804 u60 60) u124 124),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z894,Z4234,Z6810,Z894⟩,⟨Z1730,(R (R Z5145 u60 60) u124 124),Z7767,Z1730⟩,⟨(R u109 Z2412 109),(R Z5524 u103 103),(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3237,Z5964,Z3237,Z3237⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3538,Z6196,(R u65 Z126 65)⟩,⟨(R u88 Z1181 88),Z4462,Z7014,(R u88 Z1181 88)⟩,⟨Z1950,Z5253,Z1950,Z1950⟩,⟨Z2628,(R (R (R Z5651 u60 60) u124 124) u127 127),Z2628,Z2628⟩⟩,⟨⟨(R u16 (R u8 Z368 8) 16),Z3724,Z6510,(R u16 (R u8 Z368 8) 16)⟩,⟨Z1388,(R Z4632 u103 103),Z7318,Z1388⟩,⟨(R (R Z2080 u72 72) u103 103),(R Z5358 u84 84),(R (R Z2080 u72 72) u103 103),(R (R Z2080 u72 72) u103 103)⟩,⟨Z2808,(R (R Z5740 u60 60) u124 124),Z2808,Z2808⟩⟩,⟨⟨(R u108 (R u76 Z611 76) 108),Z3886,Z6688,(R u108 (R u76 Z611 76) 108)⟩,⟨(R u29 Z1510 29),(R Z5079 u84 84),Z7621,(R u29 Z1510 29)⟩,⟨(R u45 Z2312 45),Z5452,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R Z2995 u124 124),(R (R (R Z5829 u60 60) u103 103) u124 124),(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩,⟨⟨Z960,(R Z4262 u84 84),Z6846,Z960⟩,⟨Z1770,(R Z5167 u103 103),Z7796,Z1770⟩,⟨(R u49 Z2493 49),Z5552,(R u49 Z2493 49),(R u49 Z2493 49)⟩,⟨(R (R Z3311 u124 124) u127 127),Z6006,(R (R Z3311 u124 124) u127 127),(R (R Z3311 u124 124) u127 127)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z3316 u124 124),Z6016,(R u1 Z5 1)⟩,⟨(R Z983 u84 84),(R Z4276 u84 84),Z6853,(R Z983 u84 84)⟩,⟨(R Z1812 u103 103),Z5173,Z7807,(R Z1812 u103 103)⟩,⟨(R u49 Z2505 49),(R Z5560 u103 103),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z139,Z3564,Z6216,Z139⟩,⟨Z1193,Z4500,Z7028,Z1193⟩,⟨Z1957,(R Z5260 u103 103),Z1957,Z1957⟩,⟨(R Z2650 u60 60),Z5656,(R Z2650 u60 60),(R Z2650 u60 60)⟩⟩,⟨⟨(R u1 Z421 1),Z3739,Z6520,(R u1 Z421 1)⟩,⟨Z1395,(R (R (R Z4640 u60 60) u103 103) u124 124),Z7362,Z1395⟩,⟨Z2107,(R Z5363 u84 84),Z2107,Z2107⟩,⟨(R Z2836 u103 103),(R Z5746 u127 127),(R Z2836 u103 103),(R Z2836 u103 103)⟩⟩,⟨⟨(R u45 (R u29 Z638 29) 45),Z4131,Z6704,(R u45 (R u29 Z638 29) 45)⟩,⟨(R u93 Z1531 93),(R (R (R Z5085 u60 60) u84 84) u124 124),Z7630,(R u93 Z1531 93)⟩,⟨(R u109 Z2317 109),Z5460,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3011,(R (R Z5834 u103 103) u127 127),Z3011,Z3011⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3357,Z6052,(R u65 Z28 65)⟩,⟨Z1042,Z4327,Z6876,Z1042⟩,⟨(R Z1840 u44 44),(R Z5193 u84 84),Z7846,(R Z1840 u44 44)⟩,⟨Z2522,(R Z5580 u127 127),Z2522,Z2522⟩⟩,⟨⟨(R u65 Z233 65),Z3613,Z6284,(R u65 Z233 65)⟩,⟨(R u93 Z1292 93),Z4532,Z7087,(R u93 Z1292 93)⟩,⟨Z1978,(R Z5284 u127 127),Z1978,Z1978⟩,⟨(R u113 Z2713 113),Z5678,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u76 Z498 76),Z3797,Z6560,(R u76 Z498 76)⟩,⟨Z1424,(R (R Z4683 u60 60) u124 124),Z7500,Z1424⟩,⟨(R Z2162 u44 44),(R Z5383 u84 84),(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨(R Z2866 u24 24),(R (R (R Z5765 u60 60) u103 103) u124 124),(R Z2866 u24 24),(R Z2866 u24 24)⟩⟩,⟨⟨Z750,Z4176,Z6728,Z750⟩,⟨(R u29 Z1569 29),Z5104,Z7720,(R u29 Z1569 29)⟩,⟨(R u45 Z2334 45),(R Z5482 u103 103),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3105,(R (R Z5854 u60 60) u124 124),Z3105,Z3105⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3458,Z6096,(R u1 Z45 1)⟩,⟨(R Z1121 u24 24),Z4375,Z6899,(R Z1121 u24 24)⟩,⟨(R u108 Z1859 108),Z5216,(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨(R u113 Z2554 113),(R (R Z5605 u60 60) u124 124),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R Z295 u72 72),Z3651,Z6380,(R Z295 u72 72)⟩,⟨Z1342,(R (R Z4577 u60 60) u124 124),Z7139,Z1342⟩,⟨Z2031,(R Z5309 u127 127),Z2031,Z2031⟩,⟨Z2762,Z5700,Z2762,Z2762⟩⟩,⟨⟨(R Z536 u12 12),Z3843,Z6598,(R Z536 u12 12)⟩,⟨(R u29 Z1480 29),(R (R Z4709 u60 60) u124 124),Z7542,(R u29 Z1480 29)⟩,⟨Z2215,(R Z5408 u84 84),Z2215,Z2215⟩,⟨(R u88 Z2884 88),(R Z5791 u103 103),(R u88 Z2884 88),(R u88 Z2884 88)⟩⟩,⟨⟨(R u16 (R u8 Z797 8) 16),Z4207,Z6770,(R u16 (R u8 Z797 8) 16)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5128,Z7743,(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u45 Z2383 45),(R Z5502 u127 127),(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3206,Z5890,Z3206,Z3206⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3503,Z6154,(R u1 Z99 1)⟩,⟨Z1167,Z4426,Z6989,Z1167⟩,⟨Z1935,Z5235,Z1935,Z1935⟩,⟨(R u113 Z2602 113),(R (R Z5631 u103 103) u127 127),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R (R Z350 u72 72) u103 103),Z3707,Z6428,(R (R Z350 u72 72) u103 103)⟩,⟨Z1368,(R (R Z4611 u60 60) u124 124),Z7172,Z1368⟩,⟨Z2047,(R Z5342 u84 84),Z2047,Z2047⟩,⟨Z2785,(R Z5724 u127 127),Z2785,Z2785⟩⟩,⟨⟨Z558,Z3875,Z6664,Z558⟩,⟨(R u93 Z1497 93),Z5064,Z7583,(R u93 Z1497 93)⟩,⟨(R u108 (R u76 Z2283 76) 108),Z5434,(R u108 (R u76 Z2283 76) 108),(R u108 (R u76 Z2283 76) 108)⟩,⟨(R Z2968 u60 60),(R Z5810 u127 127),(R Z2968 u60 60),(R Z2968 u60 60)⟩⟩,⟨⟨Z929,(R (R Z4242 u60 60) u124 124),Z6829,Z929⟩,⟨Z1737,(R (R Z5154 u60 60) u124 124),Z7773,Z1737⟩,⟨(R Z2456 u44 44),(R (R Z5529 u60 60) u124 124),(R Z2456 u44 44),(R Z2456 u44 44)⟩,⟨Z3272,Z5977,Z3272,Z3272⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3320,Z6022,(R u1 Z11 1)⟩,⟨Z988,(R (R Z4282 u84 84) u103 103),Z6858,Z988⟩,⟨(R Z1817 u103 103),(R (R Z5180 u60 60) u124 124),Z7813,(R Z1817 u103 103)⟩,⟨(R u113 Z2509 113),(R Z5564 u103 103),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨(R u8 Z154 8),Z3570,Z6230,(R u8 Z154 8)⟩,⟨(R u88 Z1236 88),(R Z4510 u127 127),Z7034,(R u88 Z1236 88)⟩,⟨Z1963,Z5266,Z1963,Z1963⟩,⟨(R Z2654 u60 60),(R Z5662 u127 127),(R Z2654 u60 60),(R Z2654 u60 60)⟩⟩,⟨⟨Z455,Z3759,Z6534,Z455⟩,⟨Z1403,(R (R Z4646 u103 103) u127 127),Z7376,Z1403⟩,⟨(R u109 Z2122 109),(R (R (R Z5370 u60 60) u84 84) u124 124),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2840,(R (R Z5750 u60 60) u124 124),Z2840,Z2840⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4148,Z6712,(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1535 93),Z5090,Z7694,(R u93 Z1535 93)⟩,⟨(R u109 Z2321 109),Z5464,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3017,(R (R Z5840 u60 60) u124 124),Z3017,Z3017⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3412,Z6064,(R u65 Z32 65)⟩,⟨(R u93 Z1070 93),Z4350,Z6881,(R u93 Z1070 93)⟩,⟨Z1847,(R Z5198 u84 84),Z7850,Z1847⟩,⟨(R u49 Z2526 49),(R (R (R Z5585 u60 60) u124 124) u127 127),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R u8 Z251 8),Z3620,Z6350,(R u8 Z251 8)⟩,⟨Z1311,Z4538,Z7092,Z1311⟩,⟨Z1984,(R (R (R Z5289 u60 60) u103 103) u124 124),Z1984,Z1984⟩,⟨Z2737,(R (R (R Z5684 u60 60) u103 103) u124 124),Z2737,Z2737⟩⟩,⟨⟨Z502,Z3813,Z6566,Z502⟩,⟨(R u76 Z1442 76),(R Z4691 u127 127),Z7520,(R u76 Z1442 76)⟩,⟨(R u108 Z2177 108),(R Z5388 u84 84),(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨Z2871,(R (R Z5771 u60 60) u124 124),Z2871,Z2871⟩⟩,⟨⟨(R Z773 u80 80),Z4182,Z6735,(R Z773 u80 80)⟩,⟨(R u93 Z1590 93),(R (R Z5112 u60 60) u124 124),Z7726,(R u93 Z1590 93)⟩,⟨(R u45 Z2339 45),(R Z5486 u103 103),(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R (R (R Z5861 u60 60) u124 124) u127 127),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3464,Z6126,(R u65 Z65 65)⟩,⟨Z1127,(R Z4392 u103 103),Z6911,Z1127⟩,⟨Z1863,Z5220,Z1863,Z1863⟩,⟨(R u113 Z2558 113),Z5612,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R Z299 u72 72),Z3672,Z6388,(R Z299 u72 72)⟩,⟨Z1347,Z4583,Z7149,Z1347⟩,⟨Z2035,(R Z5314 u84 84),Z2035,Z2035⟩,⟨Z2771,(R (R Z5705 u60 60) u124 124),Z2771,Z2771⟩⟩,⟨⟨(R u76 Z542 76),Z3849,Z6610,(R u76 Z542 76)⟩,⟨(R u93 Z1485 93),Z4716,Z7552,(R u93 Z1485 93)⟩,⟨(R u108 Z2223 108),(R (R (R Z5412 u60 60) u84 84) u124 124),(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨Z2893,(R (R Z5795 u103 103) u127 127),Z2893,Z2893⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4219,Z6798,(R u49 (R u1 Z849 1) 49)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5135 u60 60) u124 124),Z7747,(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u45 Z2393 45),(R Z5508 u127 127),(R u45 Z2393 45),(R u45 Z2393 45)⟩,⟨Z3216,Z5942,Z3216,Z3216⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3527,Z6164,(R u1 Z103 1)⟩,⟨(R Z1172 u24 24),Z4444,Z7006,(R Z1172 u24 24)⟩,⟨Z1940,Z5243,Z1940,Z1940⟩,⟨(R u113 Z2612 113),Z5643,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R u16 (R u8 Z355 8) 16),Z3713,Z6436,(R u16 (R u8 Z355 8) 16)⟩,⟨Z1376,(R Z4619 u127 127),Z7270,Z1376⟩,⟨Z2051,(R Z5347 u84 84),Z2051,Z2051⟩,⟨Z2792,(R (R (R Z5729 u60 60) u103 103) u124 124),Z2792,Z2792⟩⟩,⟨⟨(R u108 (R u76 Z595 76) 108),Z3879,Z6674,(R u108 (R u76 Z595 76) 108)⟩,⟨(R u29 Z1502 29),Z5069,Z7597,(R u29 Z1502 29)⟩,⟨(R u45 Z2298 45),Z5441,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z2978,(R Z5816 u127 127),Z2978,Z2978⟩⟩,⟨⟨(R Z933 u84 84),Z4247,Z6834,(R Z933 u84 84)⟩,⟨Z1756,Z5159,Z7784,Z1756⟩,⟨(R u108 Z2472 108),Z5535,(R u108 Z2472 108),(R u108 Z2472 108)⟩,⟨Z3279,Z5988,Z3279,Z3279⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3331,Z6030,(R u65 Z20 65)⟩,⟨Z997,(R Z4294 u84 84),Z6862,Z997⟩,⟨Z1822,Z5185,Z7817,Z1822⟩,⟨(R u113 Z2513 113),Z5570,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R u76 Z182 76),Z3582,Z6256,(R u76 Z182 76)⟩,⟨(R u88 (R Z1251 u72 72) 88),Z4518,Z7054,(R u88 (R Z1251 u72 72) 88)⟩,⟨Z1968,Z5275,Z1968,Z1968⟩,⟨(R Z2677 u84 84),(R (R Z5669 u60 60) u124 124),(R Z2677 u84 84),(R Z2677 u84 84)⟩⟩,⟨⟨(R Z481 u12 12),Z3765,Z6539,(R Z481 u12 12)⟩,⟨Z1409,(R (R Z4662 u60 60) u124 124),Z7397,Z1409⟩,⟨Z2146,(R (R Z5374 u84 84) u103 103),Z2146,Z2146⟩,⟨Z2845,Z5757,Z2845,Z2845⟩⟩,⟨⟨Z714,(R Z4159 u103 103),Z6718,Z714⟩,⟨(R u29 Z1555 29),(R Z5094 u103 103),Z7704,(R u29 Z1555 29)⟩,⟨(R u109 Z2325 109),Z5471,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R Z3023 u60 60),Z5845,(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3420,Z6078,(R u1 Z37 1)⟩,⟨Z1091,Z4356,Z6888,Z1091⟩,⟨Z1851,(R (R (R Z5205 u60 60) u84 84) u124 124),Z1851,Z1851⟩,⟨(R u49 Z2530 49),Z5593,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z267,Z3637,Z6360,Z267⟩,⟨Z1323,(R (R Z4544 u60 60) u124 124),Z7106,Z1323⟩,⟨Z1996,(R (R Z5300 u60 60) u124 124),Z1996,Z1996⟩,⟨Z2749,Z5688,Z2749,Z2749⟩⟩,⟨⟨Z525,Z3821,Z6578,Z525⟩,⟨(R u29 Z1468 29),(R (R Z4698 u60 60) u124 124),Z7525,(R u29 Z1468 29)⟩,⟨Z2189,(R (R (R (R Z5394 u60 60) u84 84) u103 103) u124 124),Z2189,Z2189⟩,⟨(R u88 Z2875 88),Z5781,(R u88 Z2875 88),(R u88 Z2875 88)⟩⟩,⟨⟨(R u16 Z780 16),(R Z4187 u127 127),Z6745,(R u16 Z780 16)⟩,⟨(R u16 Z1625 16),Z5116,Z7731,(R u16 Z1625 16)⟩,⟨(R u109 Z2359 109),(R Z5493 u127 127),(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3176,(R (R Z5866 u60 60) u124 124),Z3176,Z3176⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3488,Z6136,(R u65 Z69 65)⟩,⟨(R u88 Z1134 88),Z4408,Z6953,(R u88 Z1134 88)⟩,⟨(R u45 Z1873 45),Z5225,(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨(R u49 Z2578 49),Z5621,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R u8 Z309 8),Z3679,Z6400,(R u8 Z309 8)⟩,⟨Z1353,(R Z4589 u103 103),Z7163,Z1353⟩,⟨(R u8 Z2039 8),(R Z5321 u84 84),(R u8 Z2039 8),(R u8 Z2039 8)⟩,⟨Z2776,Z5712,Z2776,Z2776⟩⟩,⟨⟨(R u76 Z546 76),Z3855,Z6620,(R u76 Z546 76)⟩,⟨(R u93 Z1489 93),(R (R Z4723 u60 60) u124 124),Z7559,(R u93 Z1489 93)⟩,⟨Z2241,(R (R (R (R Z5416 u60 60) u84 84) u124 124) u127 127),Z2241,Z2241⟩,⟨(R u113 Z2921 113),Z5800,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4227,Z6805,(R u113 (R u65 Z875 65) 113)⟩,⟨Z1712,Z5141,Z7758,Z1712⟩,⟨(R u45 Z2397 45),Z5521,(R u45 Z2397 45),(R u45 Z2397 45)⟩,⟨Z3233,Z5958,Z3233,Z3233⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3533,Z6180,(R u65 Z117 65)⟩,⟨(R u88 Z1178 88),(R (R Z4458 u60 60) u124 124),Z7011,(R u88 Z1178 88)⟩,⟨Z1946,Z5248,Z1946,Z1946⟩,⟨(R u113 Z2616 113),(R (R Z5647 u60 60) u124 124),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u16 (R u8 Z362 8) 16),Z3719,Z6496,(R u16 (R u8 Z362 8) 16)⟩,⟨Z1382,(R Z4627 u103 103),Z7291,Z1382⟩,⟨Z2073,(R Z5354 u84 84),Z2073,Z2073⟩,⟨Z2801,(R (R Z5735 u60 60) u124 124),Z2801,Z2801⟩⟩,⟨⟨(R u76 Z605 76),Z3883,Z6682,(R u76 Z605 76)⟩,⟨(R u29 Z1507 29),(R Z5073 u84 84),Z7618,(R u29 Z1507 29)⟩,⟨(R u45 Z2303 45),Z5448,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z2991,(R (R (R Z5825 u60 60) u103 103) u124 124),Z2991,Z2991⟩⟩,⟨⟨Z953,(R Z4252 u127 127),Z6840,Z953⟩,⟨Z1762,Z5163,Z7789,Z1762⟩,⟨(R u49 Z2490 49),(R Z5541 u127 127),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3305,Z5996,Z3305,Z3305⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3339,Z6038,(R u65 Z24 65)⟩,⟨Z1004,(R (R (R Z4303 u60 60) u84 84) u124 124),Z6872,Z1004⟩,⟨Z1830,(R Z5189 u127 127),Z7841,Z1830⟩,⟨(R u113 Z2517 113),(R Z5576 u127 127),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3593,Z6272,(R u65 Z221 65)⟩,⟨(R u29 Z1255 29),(R Z4524 u103 103),Z7082,(R u29 Z1255 29)⟩,⟨Z1973,Z5280,Z1973,Z1973⟩,⟨(R u49 Z2682 49),Z5673,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u76 Z489 76),Z3774,Z6550,(R u76 Z489 76)⟩,⟨Z1413,Z4668,Z7496,Z1413⟩,⟨(R Z2158 u44 44),(R (R (R Z5379 u60 60) u84 84) u124 124),(R Z2158 u44 44),(R Z2158 u44 44)⟩,⟨Z2854,(R Z5761 u103 103),Z2854,Z2854⟩⟩,⟨⟨(R Z721 u80 80),Z4170,Z6723,(R Z721 u80 80)⟩,⟨(R u29 Z1565 29),(R (R Z5099 u60 60) u124 124),Z7709,(R u29 Z1565 29)⟩,⟨(R u45 Z2330 45),Z5475,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R (R Z3048 u124 124) u127 127),(R (R Z5850 u60 60) u124 124),(R (R Z3048 u124 124) u127 127),(R (R Z3048 u124 124) u127 127)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3430,Z6086,(R u1 Z41 1)⟩,⟨(R Z1116 u24 24),Z4362,Z6893,(R Z1116 u24 24)⟩,⟨(R u108 Z1855 108),Z5210,(R u108 Z1855 108),(R u108 Z1855 108)⟩,⟨(R u113 Z2550 113),(R Z5597 u127 127),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z291,Z3644,Z6368,Z291⟩,⟨Z1330,(R Z4552 u127 127),Z7129,Z1330⟩,⟨Z2001,Z5305,Z2001,Z2001⟩,⟨Z2756,(R (R Z5695 u60 60) u124 124),Z2756,Z2756⟩⟩,⟨⟨Z532,Z3827,Z6588,Z532⟩,⟨(R u29 Z1474 29),Z4703,Z7537,(R u29 Z1474 29)⟩,⟨Z2209,(R (R (R Z5400 u60 60) u84 84) u124 124),Z2209,Z2209⟩,⟨(R u88 Z2879 88),(R (R Z5786 u60 60) u124 124),(R u88 Z2879 88),(R u88 Z2879 88)⟩⟩,⟨⟨(R u16 Z787 16),Z4198,Z6758,(R u16 Z787 16)⟩,⟨(R u88 Z1643 88),Z5123,Z7736,(R u88 Z1643 88)⟩,⟨(R u109 Z2363 109),(R Z5498 u127 127),(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3183,(R (R (R Z5870 u60 60) u124 124) u127 127),Z3183,Z3183⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3495,Z6148,(R u1 Z89 1)⟩,⟨Z1140,Z4415,Z6966,Z1140⟩,⟨Z1924,Z5231,Z1924,Z1924⟩,⟨(R u49 Z2588 49),(R Z5626 u103 103),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z343,Z3686,Z6416,Z343⟩,⟨Z1357,Z4596,Z7167,Z1357⟩,⟨(R u8 Z2043 8),(R Z5330 u84 84),(R u8 Z2043 8),(R u8 Z2043 8)⟩,⟨Z2781,Z5718,Z2781,Z2781⟩⟩,⟨⟨Z551,Z3866,Z6654,Z551⟩,⟨(R u93 Z1493 93),(R (R (R Z4728 u60 60) u124 124) u127 127),Z7565,(R u93 Z1493 93)⟩,⟨(R u108 (R u76 Z2275 76) 108),Z5424,(R u108 (R u76 Z2275 76) 108),(R u108 (R u76 Z2275 76) 108)⟩,⟨(R u113 Z2934 113),(R Z5806 u127 127),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z900,Z4236,Z6812,Z900⟩,⟨Z1733,Z5146,Z7768,Z1733⟩,⟨(R u109 Z2421 109),Z5525,(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3264,Z5966,Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3540,Z6200,(R u65 Z127 65)⟩,⟨(R u88 Z1182 88),Z4470,Z7015,(R u88 Z1182 88)⟩,⟨Z1951,(R (R Z5255 u60 60) u124 124),Z1951,Z1951⟩,⟨Z2640,(R Z5652 u127 127),Z2640,Z2640⟩⟩,⟨⟨(R u16 (R u8 Z371 8) 16),Z3733,Z6512,(R u16 (R u8 Z371 8) 16)⟩,⟨Z1390,(R Z4635 u103 103),Z7323,Z1390⟩,⟨(R (R Z2081 u72 72) u103 103),(R Z5359 u84 84),(R (R Z2081 u72 72) u103 103),(R (R Z2081 u72 72) u103 103)⟩,⟨Z2809,(R Z5742 u127 127),Z2809,Z2809⟩⟩,⟨⟨(R (R u76 Z612 76) u80 80),Z4123,Z6692,(R (R u76 Z612 76) u80 80)⟩,⟨(R u93 Z1527 93),(R (R Z5080 u84 84) u103 103),Z7622,(R u93 Z1527 93)⟩,⟨(R u109 Z2313 109),(R Z5453 u127 127),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R Z2996 u124 124),(R Z5830 u103 103),(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨Z962,(R Z4266 u84 84),Z6847,Z962⟩,⟨Z1786,(R Z5168 u103 103),Z7803,Z1786⟩,⟨(R u49 Z2496 49),Z5554,(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨(R (R Z3312 u124 124) u127 127),Z6008,(R (R Z3312 u124 124) u127 127),(R (R Z3312 u124 124) u127 127)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3317,Z6017,(R u1 Z6 1)⟩,⟨(R Z984 u84 84),(R Z4277 u84 84),Z6854,(R Z984 u84 84)⟩,⟨(R Z1813 u103 103),(R (R Z5175 u60 60) u124 124),Z7808,(R Z1813 u103 103)⟩,⟨(R u113 Z2506 113),(R Z5561 u103 103),(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z141,Z3566,Z6220,Z141⟩,⟨Z1200,(R (R Z4503 u60 60) u124 124),Z7029,Z1200⟩,⟨Z1960,Z5261,Z1960,Z1960⟩,⟨Z2651,Z5658,Z2651,Z2651⟩⟩,⟨⟨(R u65 Z434 65),Z3741,Z6524,(R u65 Z434 65)⟩,⟨Z1396,(R Z4642 u103 103),Z7364,Z1396⟩,⟨(R u109 Z2110 109),(R Z5364 u84 84),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R (R Z2837 u103 103) u127 127),(R (R Z5747 u60 60) u124 124),(R (R Z2837 u103 103) u127 127),(R (R Z2837 u103 103) u127 127)⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z4134,Z6706,(R u109 (R u93 Z654 93) 109)⟩,⟨(R u93 Z1532 93),(R (R Z5087 u84 84) u127 127),Z7632,(R u93 Z1532 93)⟩,⟨(R u109 Z2318 109),(R (R Z5461 u60 60) u124 124),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3012,(R (R (R Z5835 u60 60) u103 103) u124 124),Z3012,Z3012⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3359,Z6058,(R u65 Z29 65)⟩,⟨(R u29 Z1044 29),Z4336,Z6877,(R u29 Z1044 29)⟩,⟨(R Z1842 u44 44),(R Z5194 u84 84),Z7847,(R Z1842 u44 44)⟩,⟨(R u49 Z2523 49),(R (R Z5581 u60 60) u124 124),(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z244,Z3614,Z6288,Z244⟩,⟨(R u93 Z1293 93),Z4534,Z7089,(R u93 Z1293 93)⟩,⟨Z1980,(R Z5286 u103 103),Z1980,Z1980⟩,⟨(R u113 Z2714 113),(R Z5680 u103 103),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u76 Z499 76),Z3799,Z6561,(R u76 Z499 76)⟩,⟨(R (R Z1437 u12 12) u60 60),(R (R Z4684 u60 60) u124 124),Z7514,(R (R Z1437 u12 12) u60 60)⟩,⟨(R u108 Z2164 108),(R Z5385 u84 84),(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨Z2867,(R Z5766 u103 103),Z2867,Z2867⟩⟩,⟨⟨Z767,(R (R Z4178 u60 60) u124 124),Z6729,Z767⟩,⟨(R u93 Z1580 93),(R Z5107 u103 103),Z7721,(R u93 Z1580 93)⟩,⟨(R u45 Z2335 45),(R Z5483 u103 103),(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨(R u45 (R u29 Z3115 29) 45),(R (R Z5857 u60 60) u124 124),(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3460,Z6100,(R u65 Z62 65)⟩,⟨(R u88 Z1122 88),Z4378,Z6906,(R u88 Z1122 88)⟩,⟨Z1860,Z5217,Z1860,Z1860⟩,⟨(R u113 Z2555 113),(R Z5607 u127 127),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R Z296 u72 72),Z3652,Z6382,(R Z296 u72 72)⟩,⟨Z1343,(R (R Z4578 u60 60) u124 124),Z7144,Z1343⟩,⟨Z2032,(R (R Z5310 u60 60) u124 124),Z2032,Z2032⟩,⟨Z2764,(R Z5701 u127 127),Z2764,Z2764⟩⟩,⟨⟨(R Z537 u12 12),Z3845,Z6600,(R Z537 u12 12)⟩,⟨(R u29 Z1481 29),(R (R Z4710 u60 60) u124 124),Z7543,(R u29 Z1481 29)⟩,⟨(R u108 Z2217 108),(R (R (R Z5409 u60 60) u84 84) u124 124),(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨(R u88 Z2885 88),(R Z5792 u103 103),(R u88 Z2885 88),(R u88 Z2885 88)⟩⟩,⟨⟨(R u16 (R Z800 u12 12) 16),Z4210,Z6774,(R u16 (R Z800 u12 12) 16)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5129,Z7744,(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u45 Z2384 45),(R (R Z5503 u60 60) u124 124),(R u45 Z2384 45),(R u45 Z2384 45)⟩,⟨Z3207,Z5902,Z3207,Z3207⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3505,Z6155,(R u1 Z100 1)⟩,⟨(R Z1169 u24 24),Z4427,Z6991,(R Z1169 u24 24)⟩,⟨Z1936,Z5236,Z1936,Z1936⟩,⟨(R u113 Z2603 113),(R (R Z5635 u60 60) u124 124),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R (R Z351 u72 72) u103 103),Z3708,Z6430,(R (R Z351 u72 72) u103 103)⟩,⟨Z1369,(R (R Z4612 u60 60) u124 124),Z7207,Z1369⟩,⟨(R u8 Z2048 8),(R Z5343 u84 84),(R u8 Z2048 8),(R u8 Z2048 8)⟩,⟨Z2786,(R Z5725 u103 103),Z2786,Z2786⟩⟩,⟨⟨Z564,Z3876,Z6666,Z564⟩,⟨(R u93 Z1498 93),Z5066,Z7584,(R u93 Z1498 93)⟩,⟨(R u108 (R u76 Z2286 76) 108),Z5438,(R u108 (R u76 Z2286 76) 108),(R u108 (R u76 Z2286 76) 108)⟩,⟨(R Z2969 u60 60),(R (R Z5811 u60 60) u124 124),(R Z2969 u60 60),(R Z2969 u60 60)⟩⟩,⟨⟨(R Z930 u84 84),(R (R Z4243 u60 60) u124 124),Z6830,(R Z930 u84 84)⟩,⟨Z1749,Z5155,Z7774,Z1749⟩,⟨(R u108 Z2466 108),(R Z5531 u127 127),(R u108 Z2466 108),(R u108 Z2466 108)⟩,⟨Z3273,Z5978,Z3273,Z3273⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3325,Z6024,(R u1 Z16 1)⟩,⟨Z991,(R Z4285 u84 84),Z6859,Z991⟩,⟨Z1818,(R Z5182 u127 127),Z7814,Z1818⟩,⟨(R u113 Z2510 113),(R (R Z5565 u103 103) u127 127),(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨(R u8 Z160 8),Z3575,Z6232,(R u8 Z160 8)⟩,⟨(R u88 Z1242 88),(R Z4511 u127 127),Z7035,(R u88 Z1242 88)⟩,⟨Z1965,(R Z5267 u127 127),Z1965,Z1965⟩,⟨Z2660,(R Z5664 u103 103),Z2660,Z2660⟩⟩,⟨⟨Z459,Z3761,Z6536,Z459⟩,⟨Z1406,(R (R Z4647 u103 103) u127 127),Z7385,Z1406⟩,⟨Z2133,(R Z5371 u84 84),Z2133,Z2133⟩,⟨Z2841,(R (R (R Z5751 u60 60) u124 124) u127 127),Z2841,Z2841⟩⟩,⟨⟨Z671,Z4155,Z6713,Z671⟩,⟨(R u93 Z1536 93),Z5091,Z7696,(R u93 Z1536 93)⟩,⟨(R u109 Z2322 109),(R Z5465 u103 103),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3018,(R Z5842 u127 127),Z3018,Z3018⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3413,Z6068,(R u65 Z34 65)⟩,⟨(R u93 Z1076 93),Z4351,Z6882,(R u93 Z1076 93)⟩,⟨Z1848,(R Z5199 u84 84),Z7851,Z1848⟩,⟨(R u49 Z2527 49),(R Z5586 u127 127),(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨(R u8 Z261 8),Z3632,Z6351,(R u8 Z261 8)⟩,⟨Z1316,(R (R Z4541 u60 60) u124 124),Z7093,Z1316⟩,⟨Z1987,(R Z5290 u103 103),Z1987,Z1987⟩,⟨Z2742,(R Z5685 u103 103),Z2742,Z2742⟩⟩,⟨⟨Z504,Z3814,Z6568,Z504⟩,⟨(R u76 Z1445 76),(R Z4692 u127 127),Z7521,(R u76 Z1445 76)⟩,⟨(R u108 Z2178 108),(R (R Z5389 u84 84) u127 127),(R u108 Z2178 108),(R u108 Z2178 108)⟩,⟨Z2872,Z5775,Z2872,Z2872⟩⟩,⟨⟨(R Z774 u80 80),Z4183,Z6742,(R Z774 u80 80)⟩,⟨(R u93 Z1591 93),Z5113,Z7728,(R u93 Z1591 93)⟩,⟨(R u109 Z2356 109),(R (R Z5487 u103 103) u127 127),(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R (R Z5863 u60 60) u124 124),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3465,Z6128,(R u65 Z66 65)⟩,⟨Z1131,Z4395,Z6946,Z1131⟩,⟨(R u108 Z1864 108),(R Z5221 u127 127),(R u108 Z1864 108),(R u108 Z1864 108)⟩,⟨Z2575,(R (R Z5614 u60 60) u124 124),Z2575,Z2575⟩⟩,⟨⟨Z300,Z3674,Z6389,Z300⟩,⟨Z1348,Z4584,Z7150,Z1348⟩,⟨Z2036,(R Z5317 u84 84),Z2036,Z2036⟩,⟨Z2773,(R (R (R Z5706 u60 60) u124 124) u127 127),Z2773,Z2773⟩⟩,⟨⟨(R u76 Z543 76),Z3850,Z6612,(R u76 Z543 76)⟩,⟨(R u93 Z1486 93),(R Z4718 u127 127),Z7553,(R u93 Z1486 93)⟩,⟨(R u108 Z2224 108),(R Z5413 u84 84),(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨(R u49 Z2895 49),Z5797,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4220,Z6800,(R u49 (R u1 Z850 1) 49)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5137 u127 127),Z7754,(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u45 Z2394 45),Z5511,(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3228,Z5950,Z3228,Z3228⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3528,Z6167,(R u1 Z104 1)⟩,⟨(R Z1173 u24 24),Z4450,Z7007,(R Z1173 u24 24)⟩,⟨Z1941,(R (R Z5244 u60 60) u124 124),Z1941,Z1941⟩,⟨(R u113 Z2613 113),(R (R Z5644 u60 60) u124 124),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R u8 Z357 8),Z3715,Z6440,(R u8 Z357 8)⟩,⟨Z1378,(R Z4620 u127 127),Z7280,Z1378⟩,⟨Z2067,(R (R (R Z5349 u60 60) u84 84) u124 124),Z2067,Z2067⟩,⟨Z2795,(R Z5730 u103 103),Z2795,Z2795⟩⟩,⟨⟨(R u76 Z599 76),Z3880,Z6676,(R u76 Z599 76)⟩,⟨(R u29 Z1504 29),(R (R Z5070 u60 60) u124 124),Z7606,(R u29 Z1504 29)⟩,⟨(R u45 Z2299 45),(R Z5442 u127 127),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z2979,(R (R (R Z5820 u60 60) u103 103) u124 124),Z2979,Z2979⟩⟩,⟨⟨Z934,Z4248,Z6837,Z934⟩,⟨Z1759,Z5160,Z7785,Z1759⟩,⟨(R u108 Z2473 108),Z5537,(R u108 Z2473 108),(R u108 Z2473 108)⟩,⟨Z3280,Z5990,Z3280,Z3280⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3333,Z6032,(R u65 Z21 65)⟩,⟨Z998,(R Z4296 u84 84),Z6869,Z998⟩,⟨Z1824,(R Z5186 u127 127),Z7835,Z1824⟩,⟨(R u113 Z2514 113),(R Z5571 u127 127),(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨(R (R Z190 u72 72) u84 84),Z3585,Z6260,(R (R Z190 u72 72) u84 84)⟩,⟨(R u88 (R (R Z1252 u72 72) u84 84) 88),Z4519,Z7060,(R u88 (R (R Z1252 u72 72) u84 84) 88)⟩,⟨Z1969,(R Z5277 u103 103),Z1969,Z1969⟩,⟨(R (R Z2678 u84 84) u124 124),Z5670,(R (R Z2678 u84 84) u124 124),(R (R Z2678 u84 84) u124 124)⟩⟩,⟨⟨(R Z483 u12 12),Z3767,Z6540,(R Z483 u12 12)⟩,⟨Z1410,(R (R Z4663 u60 60) u124 124),Z7490,Z1410⟩,⟨Z2155,(R Z5375 u84 84),Z2155,Z2155⟩,⟨Z2846,(R (R Z5758 u60 60) u124 124),Z2846,Z2846⟩⟩,⟨⟨(R Z718 u80 80),Z4164,Z6720,(R Z718 u80 80)⟩,⟨(R u29 Z1556 29),Z5096,Z7706,(R u29 Z1556 29)⟩,⟨(R u109 Z2326 109),(R Z5472 u127 127),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3045,(R (R Z5847 u60 60) u124 124),Z3045,Z3045⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3422,Z6080,(R u1 Z38 1)⟩,⟨Z1095,(R (R Z4358 u60 60) u124 124),Z6890,Z1095⟩,⟨(R u108 Z1852 108),(R Z5206 u84 84),(R u108 Z1852 108),(R u108 Z1852 108)⟩,⟨(R u49 Z2531 49),Z5594,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z281,Z3639,Z6362,Z281⟩,⟨Z1327,Z4547,Z7120,Z1327⟩,⟨Z1998,Z5301,Z1998,Z1998⟩,⟨Z2750,(R (R Z5690 u60 60) u124 124),Z2750,Z2750⟩⟩,⟨⟨Z528,Z3823,Z6580,Z528⟩,⟨(R u29 Z1470 29),(R (R Z4699 u60 60) u124 124),Z7531,(R u29 Z1470 29)⟩,⟨Z2203,(R (R (R Z5396 u84 84) u103 103) u127 127),Z2203,Z2203⟩,⟨(R u88 Z2876 88),(R (R Z5783 u60 60) u124 124),(R u88 Z2876 88),(R u88 Z2876 88)⟩⟩,⟨⟨(R u16 Z781 16),(R Z4188 u127 127),Z6746,(R u16 Z781 16)⟩,⟨(R Z1628 u24 24),Z5118,Z7732,(R Z1628 u24 24)⟩,⟨(R u109 Z2360 109),Z5494,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3180,(R (R (R Z5867 u60 60) u124 124) u127 127),Z3180,Z3180⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3489,Z6138,(R u65 Z70 65)⟩,⟨(R u88 Z1135 88),(R (R Z4410 u60 60) u124 124),Z6955,(R u88 Z1135 88)⟩,⟨(R u45 Z1886 45),(R Z5227 u103 103),(R u45 Z1886 45),(R u45 Z1886 45)⟩,⟨(R u49 Z2579 49),(R (R Z5622 u60 60) u124 124),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u8 Z310 8),Z3680,Z6406,(R u8 Z310 8)⟩,⟨Z1354,(R Z4591 u103 103),Z7164,Z1354⟩,⟨(R u8 Z2040 8),(R Z5322 u84 84),(R u8 Z2040 8),(R u8 Z2040 8)⟩,⟨Z2777,Z5713,Z2777,Z2777⟩⟩,⟨⟨(R u76 Z547 76),Z3856,Z6624,(R u76 Z547 76)⟩,⟨(R u93 Z1490 93),(R (R Z4724 u60 60) u124 124),Z7560,(R u93 Z1490 93)⟩,⟨(R u108 Z2269 108),(R (R Z5417 u84 84) u127 127),(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨(R u113 Z2927 113),(R Z5801 u127 127),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4228,Z6807,(R u113 (R u65 Z876 65) 113)⟩,⟨Z1723,Z5143,Z7761,Z1723⟩,⟨(R u45 Z2398 45),Z5522,(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨Z3234,Z5960,Z3234,Z3234⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3534,Z6184,(R u65 Z118 65)⟩,⟨(R u88 Z1179 88),(R (R Z4459 u60 60) u124 124),Z7012,(R u88 Z1179 88)⟩,⟨Z1947,Z5249,Z1947,Z1947⟩,⟨(R u113 Z2617 113),Z5648,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u16 (R u8 Z364 8) 16),Z3721,Z6500,(R u16 (R u8 Z364 8) 16)⟩,⟨Z1383,(R Z4630 u103 103),Z7292,Z1383⟩,⟨(R (R Z2078 u72 72) u103 103),(R (R Z5355 u84 84) u103 103),(R (R Z2078 u72 72) u103 103),(R (R Z2078 u72 72) u103 103)⟩,⟨Z2802,Z5736,Z2802,Z2802⟩⟩,⟨⟨(R u108 (R u76 Z606 76) 108),Z3884,Z6683,(R u108 (R u76 Z606 76) 108)⟩,⟨(R u29 Z1508 29),(R Z5075 u84 84),Z7619,(R u29 Z1508 29)⟩,⟨(R u45 Z2305 45),Z5449,(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨(R Z2993 u124 124),(R (R Z5827 u103 103) u127 127),(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩,⟨⟨Z958,(R Z4253 u84 84),Z6842,Z958⟩,⟨Z1763,(R Z5164 u127 127),Z7792,Z1763⟩,⟨(R u49 Z2491 49),(R Z5543 u103 103),(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3306,Z5998,Z3306,Z3306⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3341,Z6047,(R u65 Z25 65)⟩,⟨Z1005,(R (R (R Z4304 u60 60) u84 84) u124 124),Z6873,Z1005⟩,⟨Z1831,(R (R Z5190 u60 60) u124 124),Z7842,Z1831⟩,⟨(R u113 Z2518 113),Z5577,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3594,Z6274,(R u65 Z226 65)⟩,⟨(R u93 Z1281 93),Z4527,Z7084,(R u93 Z1281 93)⟩,⟨Z1974,Z5281,Z1974,Z1974⟩,⟨(R u49 Z2693 49),Z5674,(R u49 Z2693 49),(R u49 Z2693 49)⟩⟩,⟨⟨Z491,Z3793,Z6552,Z491⟩,⟨Z1414,(R Z4671 u127 127),Z7497,Z1414⟩,⟨(R Z2159 u44 44),(R Z5380 u84 84),(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨Z2857,(R Z5762 u103 103),Z2857,Z2857⟩⟩,⟨⟨Z722,Z4172,Z6725,Z722⟩,⟨(R u29 Z1566 29),(R Z5101 u127 127),Z7710,(R u29 Z1566 29)⟩,⟨(R u45 Z2331 45),Z5476,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R Z3049 u124 124),(R (R (R Z5851 u60 60) u124 124) u127 127),(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3452,Z6088,(R u1 Z42 1)⟩,⟨(R Z1117 u24 24),Z4363,Z6895,(R Z1117 u24 24)⟩,⟨Z1856,Z5211,Z1856,Z1856⟩,⟨(R u113 Z2551 113),Z5599,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z292,Z3645,Z6370,Z292⟩,⟨Z1332,Z4556,Z7131,Z1332⟩,⟨Z2002,(R Z5306 u127 127),Z2002,Z2002⟩,⟨Z2757,(R Z5697 u127 127),Z2757,Z2757⟩⟩,⟨⟨(R Z533 u12 12),Z3829,Z6589,(R Z533 u12 12)⟩,⟨(R u29 Z1475 29),Z4704,Z7538,(R u29 Z1475 29)⟩,⟨(R Z2210 u44 44),(R Z5401 u84 84),(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨(R u88 Z2881 88),(R (R (R Z5787 u60 60) u124 124) u127 127),(R u88 Z2881 88),(R u88 Z2881 88)⟩⟩,⟨⟨(R u16 (R u8 Z791 8) 16),Z4200,Z6760,(R u16 (R u8 Z791 8) 16)⟩,⟨(R u88 Z1647 88),(R (R Z5124 u60 60) u124 124),Z7739,(R u88 Z1647 88)⟩,⟨(R u109 Z2364 109),Z5499,(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨Z3195,(R Z5871 u127 127),Z3195,Z3195⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3496,Z6150,(R u1 Z90 1)⟩,⟨Z1146,(R Z4418 u127 127),Z6969,Z1146⟩,⟨Z1925,(R (R Z5232 u60 60) u124 124),Z1925,Z1925⟩,⟨(R u49 Z2589 49),(R Z5627 u103 103),(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨(R Z347 u72 72),Z3688,Z6418,(R Z347 u72 72)⟩,⟨Z1358,Z4603,Z7168,Z1358⟩,⟨Z2044,(R (R Z5332 u84 84) u103 103),Z2044,Z2044⟩,⟨Z2782,Z5720,Z2782,Z2782⟩⟩,⟨⟨Z555,Z3868,Z6656,Z555⟩,⟨(R u93 Z1494 93),(R Z4731 u127 127),Z7566,(R u93 Z1494 93)⟩,⟨(R u108 (R u76 Z2277 76) 108),Z5426,(R u108 (R u76 Z2277 76) 108),(R u108 (R u76 Z2277 76) 108)⟩,⟨Z2946,Z5807,Z2946,Z2946⟩⟩,⟨⟨Z901,Z4238,Z6813,Z901⟩,⟨Z1734,(R Z5147 u127 127),Z7770,Z1734⟩,⟨(R (R Z2433 u103 103) u127 127),Z5526,(R (R Z2433 u103 103) u127 127),(R (R Z2433 u103 103) u127 127)⟩,⟨Z3266,Z5968,Z3266,Z3266⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3542,Z6202,(R u65 Z128 65)⟩,⟨(R u88 Z1184 88),Z4479,Z7022,(R u88 Z1184 88)⟩,⟨Z1953,Z5256,Z1953,Z1953⟩,⟨Z2644,Z5653,Z2644,Z2644⟩⟩,⟨⟨(R (R u8 Z376 8) u24 24),Z3735,Z6514,(R (R u8 Z376 8) u24 24)⟩,⟨Z1391,(R Z4636 u103 103),Z7353,Z1391⟩,⟨(R Z2082 u72 72),(R (R (R Z5360 u60 60) u84 84) u124 124),(R Z2082 u72 72),(R Z2082 u72 72)⟩,⟨Z2810,Z5743,Z2810,Z2810⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4124,Z6696,(R u45 (R u29 Z628 29) 45)⟩,⟨(R u93 Z1528 93),(R Z5081 u84 84),Z7625,(R u93 Z1528 93)⟩,⟨(R u109 Z2314 109),Z5455,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z2997,(R (R Z5831 u103 103) u127 127),Z2997,Z2997⟩⟩,⟨⟨Z979,(R Z4270 u84 84),Z6848,Z979⟩,⟨Z1788,(R (R (R Z5169 u60 60) u103 103) u124 124),Z7804,Z1788⟩,⟨(R u49 Z2499 49),(R (R Z5556 u60 60) u124 124),(R u49 Z2499 49),(R u49 Z2499 49)⟩,⟨(R (R Z3313 u124 124) u127 127),Z6010,(R (R Z3313 u124 124) u127 127),(R (R Z3313 u124 124) u127 127)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3318,Z6018,(R u1 Z7 1)⟩,⟨(R Z985 u84 84),(R Z4280 u84 84),Z6855,(R Z985 u84 84)⟩,⟨(R Z1814 u103 103),Z5176,Z7810,(R Z1814 u103 103)⟩,⟨(R u113 Z2507 113),(R Z5562 u103 103),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨(R u8 Z147 8),Z3568,Z6224,(R u8 Z147 8)⟩,⟨(R u88 Z1229 88),(R (R Z4504 u60 60) u124 124),Z7030,(R u88 Z1229 88)⟩,⟨Z1961,Z5263,Z1961,Z1961⟩,⟨(R Z2652 u60 60),(R (R Z5660 u60 60) u124 124),(R Z2652 u60 60),(R Z2652 u60 60)⟩⟩,⟨⟨(R u65 Z440 65),Z3756,Z6528,(R u65 Z440 65)⟩,⟨Z1400,(R Z4643 u103 103),Z7371,Z1400⟩,⟨(R u109 Z2115 109),(R (R Z5365 u84 84) u103 103),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R (R Z2838 u103 103) u127 127),Z5748,(R (R Z2838 u103 103) u127 127),(R (R Z2838 u103 103) u127 127)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4144,Z6708,(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1533 93),Z5088,Z7688,(R u93 Z1533 93)⟩,⟨(R u109 Z2319 109),Z5462,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3015,(R (R (R (R Z5836 u60 60) u103 103) u124 124) u127 127),Z3015,Z3015⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3363,Z6060,(R u65 Z30 65)⟩,⟨(R u29 Z1056 29),(R Z4338 u103 103),Z6879,(R u29 Z1056 29)⟩,⟨Z1845,(R Z5196 u84 84),Z7848,Z1845⟩,⟨(R u49 Z2524 49),Z5582,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z247,Z3615,Z6292,Z247⟩,⟨Z1304,Z4535,Z7090,Z1304⟩,⟨Z1982,(R Z5287 u103 103),Z1982,Z1982⟩,⟨Z2734,(R Z5681 u103 103),Z2734,Z2734⟩⟩,⟨⟨(R u76 Z500 76),Z3800,Z6562,(R u76 Z500 76)⟩,⟨(R (R Z1438 u12 12) u60 60),Z4687,Z7516,(R (R Z1438 u12 12) u60 60)⟩,⟨(R u108 Z2165 108),(R Z5386 u84 84),(R u108 Z2165 108),(R u108 Z2165 108)⟩,⟨Z2868,(R (R Z5767 u103 103) u127 127),Z2868,Z2868⟩⟩,⟨⟨(R Z771 u80 80),(R (R Z4179 u60 60) u124 124),Z6730,(R Z771 u80 80)⟩,⟨(R u93 Z1581 93),Z5110,Z7722,(R u93 Z1581 93)⟩,⟨(R u45 Z2336 45),(R Z5484 u103 103),(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨(R u45 (R u29 Z3121 29) 45),(R Z5859 u127 127),(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3462,Z6114,(R u65 Z63 65)⟩,⟨(R u88 Z1124 88),Z4387,Z6908,(R u88 Z1124 88)⟩,⟨(R u108 Z1861 108),Z5218,(R u108 Z1861 108),(R u108 Z1861 108)⟩,⟨(R u113 Z2556 113),(R Z5609 u103 103),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R Z297 u72 72),Z3653,Z6384,(R Z297 u72 72)⟩,⟨Z1344,(R (R Z4579 u60 60) u124 124),Z7146,Z1344⟩,⟨Z2033,(R (R (R Z5311 u60 60) u124 124) u127 127),Z2033,Z2033⟩,⟨Z2768,(R (R Z5702 u60 60) u124 124),Z2768,Z2768⟩⟩,⟨⟨(R u76 Z539 76),Z3847,Z6606,(R u76 Z539 76)⟩,⟨(R u29 Z1483 29),(R (R Z4711 u60 60) u124 124),Z7544,(R u29 Z1483 29)⟩,⟨(R u108 Z2219 108),(R Z5410 u84 84),(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨(R u88 Z2886 88),(R (R (R Z5793 u60 60) u103 103) u124 124),(R u88 Z2886 88),(R u88 Z2886 88)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4211,Z6793,(R u49 (R u1 Z840 1) 49)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5130 u103 103),Z7745,(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u45 Z2385 45),(R (R Z5506 u60 60) u124 124),(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3208,Z5922,Z3208,Z3208⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3506,Z6156,(R u1 Z101 1)⟩,⟨(R Z1170 u24 24),Z4435,Z6998,(R Z1170 u24 24)⟩,⟨Z1937,(R Z5239 u103 103),Z1937,Z1937⟩,⟨(R u113 Z2604 113),(R (R Z5640 u60 60) u124 124),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R Z352 u103 103),Z3710,Z6432,(R Z352 u103 103)⟩,⟨Z1370,Z4615,Z7240,Z1370⟩,⟨(R u8 Z2049 8),(R (R Z5344 u84 84) u103 103),(R u8 Z2049 8),(R u8 Z2049 8)⟩,⟨Z2787,(R Z5727 u103 103),Z2787,Z2787⟩⟩,⟨⟨(R u76 Z593 76),Z3877,Z6668,(R u76 Z593 76)⟩,⟨(R u93 Z1499 93),Z5067,Z7586,(R u93 Z1499 93)⟩,⟨(R (R u108 Z2289 108) u124 124),Z5439,(R (R u108 Z2289 108) u124 124),(R (R u108 Z2289 108) u124 124)⟩,⟨(R Z2970 u60 60),(R (R Z5814 u60 60) u124 124),(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨(R Z931 u84 84),(R (R Z4244 u60 60) u124 124),Z6831,(R Z931 u84 84)⟩,⟨Z1750,(R Z5157 u103 103),Z7775,Z1750⟩,⟨(R u108 Z2467 108),Z5533,(R u108 Z2467 108),(R u108 Z2467 108)⟩,⟨Z3274,Z5980,Z3274,Z3274⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3326,Z6026,(R u1 Z18 1)⟩,⟨Z992,(R Z4286 u84 84),Z6860,Z992⟩,⟨Z1819,Z5183,Z7815,Z1819⟩,⟨(R u113 Z2511 113),Z5567,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R Z165 u12 12),Z3577,Z6244,(R Z165 u12 12)⟩,⟨(R u88 (R (R Z1248 u72 72) u84 84) 88),Z4514,Z7036,(R u88 (R (R Z1248 u72 72) u84 84) 88)⟩,⟨Z1966,(R Z5269 u103 103),Z1966,Z1966⟩,⟨(R Z2675 u124 124),Z5665,(R Z2675 u124 124),(R Z2675 u124 124)⟩⟩,⟨⟨Z478,Z3762,Z6537,Z478⟩,⟨Z1407,(R (R Z4648 u103 103) u127 127),Z7390,Z1407⟩,⟨Z2136,(R (R Z5372 u84 84) u127 127),Z2136,Z2136⟩,⟨Z2842,(R Z5752 u127 127),Z2842,Z2842⟩⟩,⟨⟨(R u16 Z682 16),Z4156,Z6714,(R u16 Z682 16)⟩,⟨Z1553,Z5092,Z7699,Z1553⟩,⟨(R u109 Z2323 109),Z5468,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R Z3020 u60 60),Z5843,(R Z3020 u60 60),(R Z3020 u60 60)⟩⟩⟩,⟨⟨⟨Z35,Z3417,Z6070,Z35⟩,⟨(R u93 Z1082 93),Z4352,Z6883,(R u93 Z1082 93)⟩,⟨(R u108 Z1849 108),(R (R Z5200 u84 84) u103 103),Z7852,(R u108 Z1849 108)⟩,⟨(R u49 Z2528 49),Z5588,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R u8 Z262 8),Z3633,Z6352,(R u8 Z262 8)⟩,⟨Z1321,(R (R Z4542 u60 60) u124 124),Z7094,Z1321⟩,⟨Z1989,(R (R Z5291 u103 103) u127 127),Z1989,Z1989⟩,⟨Z2743,(R (R Z5686 u103 103) u127 127),Z2743,Z2743⟩⟩,⟨⟨Z510,Z3816,Z6570,Z510⟩,⟨(R u76 Z1451 76),Z4694,Z7522,(R u76 Z1451 76)⟩,⟨Z2182,(R (R Z5391 u84 84) u103 103),Z2182,Z2182⟩,⟨(R u88 Z2873 88),(R (R Z5776 u60 60) u124 124),(R u88 Z2873 88),(R u88 Z2873 88)⟩⟩,⟨⟨Z776,Z4184,Z6743,Z776⟩,⟨(R u93 Z1593 93),(R Z5114 u127 127),Z7729,(R u93 Z1593 93)⟩,⟨(R u109 Z2357 109),Z5489,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3158,Z5864,Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3467,Z6131,(R u65 Z67 65)⟩,⟨(R u88 Z1132 88),Z4399,Z6948,(R u88 Z1132 88)⟩,⟨Z1867,Z5223,Z1867,Z1867⟩,⟨(R u49 Z2576 49),(R Z5616 u127 127),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R u8 Z302 8),Z3675,Z6392,(R u8 Z302 8)⟩,⟨Z1349,(R Z4587 u127 127),Z7158,Z1349⟩,⟨(R u8 Z2037 8),(R Z5318 u84 84),(R u8 Z2037 8),(R u8 Z2037 8)⟩,⟨Z2774,(R Z5707 u127 127),Z2774,Z2774⟩⟩,⟨⟨(R u76 Z544 76),Z3852,Z6616,(R u76 Z544 76)⟩,⟨(R u93 Z1487 93),(R Z4720 u127 127),Z7554,(R u93 Z1487 93)⟩,⟨(R u108 Z2225 108),(R (R Z5414 u84 84) u127 127),(R u108 Z2225 108),(R u108 Z2225 108)⟩,⟨(R u49 Z2901 49),Z5798,(R u49 Z2901 49),(R u49 Z2901 49)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z4222 u103 103),Z6801,(R u113 (R u65 Z866 65) 113)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5139,Z7756,(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u45 Z2395 45),Z5516,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3229,Z5954,Z3229,Z3229⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3530,Z6168,(R u65 Z115 65)⟩,⟨(R u88 Z1175 88),Z4451,Z7008,(R u88 Z1175 88)⟩,⟨Z1943,(R Z5246 u127 127),Z1943,Z1943⟩,⟨(R u113 Z2614 113),Z5645,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u16 (R u8 Z358 8) 16),Z3716,Z6444,(R u16 (R u8 Z358 8) 16)⟩,⟨Z1380,(R Z4623 u103 103),Z7281,Z1380⟩,⟨Z2068,(R Z5350 u84 84),Z2068,Z2068⟩,⟨Z2796,(R (R Z5731 u103 103) u127 127),Z2796,Z2796⟩⟩,⟨⟨(R u108 (R u76 Z600 76) 108),Z3881,Z6680,(R u108 (R u76 Z600 76) 108)⟩,⟨(R u29 Z1505 29),Z5071,Z7608,(R u29 Z1505 29)⟩,⟨(R u45 Z2301 45),Z5443,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z2989,(R Z5823 u103 103),Z2989,Z2989⟩⟩,⟨⟨Z936,(R Z4250 u127 127),Z6838,Z936⟩,⟨Z1760,Z5161,Z7786,Z1760⟩,⟨(R u108 Z2478 108),(R (R Z5539 u60 60) u124 124),(R u108 Z2478 108),(R u108 Z2478 108)⟩,⟨Z3284,Z5992,Z3284,Z3284⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3335,Z6036,(R u65 Z22 65)⟩,⟨Z999,(R Z4298 u84 84),Z6870,Z999⟩,⟨Z1825,(R (R Z5187 u60 60) u124 124),Z7837,Z1825⟩,⟨(R u113 Z2515 113),Z5573,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R u1 Z195 1),Z3589,Z6264,(R u1 Z195 1)⟩,⟨(R u88 (R (R Z1253 u72 72) u84 84) 88),Z4520,Z7066,(R u88 (R (R Z1253 u72 72) u84 84) 88)⟩,⟨Z1971,Z5278,Z1971,Z1971⟩,⟨(R (R Z2679 u84 84) u124 124),(R Z5671 u127 127),(R (R Z2679 u84 84) u124 124),(R (R Z2679 u84 84) u124 124)⟩⟩,⟨⟨(R u76 Z486 76),Z3769,Z6546,(R u76 Z486 76)⟩,⟨Z1411,(R (R Z4664 u60 60) u124 124),Z7493,Z1411⟩,⟨Z2156,(R Z5377 u84 84),Z2156,Z2156⟩,⟨Z2851,Z5759,Z2851,Z2851⟩⟩,⟨⟨(R Z719 u80 80),Z4167,Z6721,(R Z719 u80 80)⟩,⟨(R u29 Z1557 29),Z5097,Z7707,(R u29 Z1557 29)⟩,⟨(R u109 Z2328 109),(R Z5473 u103 103),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R (R Z3046 u124 124) u127 127),Z5848,(R (R Z3046 u124 124) u127 127),(R (R Z3046 u124 124) u127 127)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3424,Z6082,(R u1 Z39 1)⟩,⟨Z1102,(R (R Z4359 u60 60) u124 124),Z6891,Z1102⟩,⟨(R u108 Z1853 108),(R (R Z5207 u84 84) u127 127),(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨(R u49 Z2532 49),(R (R Z5595 u60 60) u124 124),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z282,Z3641,Z6364,Z282⟩,⟨Z1328,(R Z4550 u127 127),Z7122,Z1328⟩,⟨Z1999,Z5303,Z1999,Z1999⟩,⟨Z2754,Z5691,Z2754,Z2754⟩⟩,⟨⟨Z530,Z3825,Z6582,Z530⟩,⟨(R u29 Z1471 29),(R (R Z4700 u60 60) u124 124),Z7533,(R u29 Z1471 29)⟩,⟨Z2205,(R Z5398 u84 84),Z2205,Z2205⟩,⟨Z2877,Z5784,Z2877,Z2877⟩⟩,⟨⟨(R u16 (R u8 Z785 8) 16),(R Z4190 u84 84),Z6747,(R u16 (R u8 Z785 8) 16)⟩,⟨(R u88 Z1637 88),(R Z5119 u103 103),Z7733,(R u88 Z1637 88)⟩,⟨(R u109 Z2361 109),Z5495,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3181,(R Z5868 u127 127),Z3181,Z3181⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3491,Z6140,(R u65 Z71 65)⟩,⟨(R u88 Z1137 88),(R (R Z4411 u60 60) u124 124),Z6957,(R u88 Z1137 88)⟩,⟨(R u109 Z1906 109),Z5229,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u49 Z2586 49),Z5623,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨Z320,Z3682,Z6408,Z320⟩,⟨Z1355,(R Z4592 u103 103),Z7165,Z1355⟩,⟨Z2041,(R Z5328 u84 84),Z2041,Z2041⟩,⟨Z2778,(R (R Z5714 u60 60) u124 124),Z2778,Z2778⟩⟩,⟨⟨(R u76 Z548 76),Z3857,Z6625,(R u76 Z548 76)⟩,⟨(R u93 Z1491 93),(R (R (R Z4726 u60 60) u124 124) u127 127),Z7562,(R u93 Z1491 93)⟩,⟨(R u108 Z2270 108),Z5419,(R u108 Z2270 108),(R u108 Z2270 108)⟩,⟨(R u113 Z2928 113),Z5803,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z883,Z4231,Z6809,Z883⟩,⟨Z1729,Z5144,Z7766,Z1729⟩,⟨(R u109 Z2409 109),Z5523,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3235,Z5962,Z3235,Z3235⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3536,Z6192,(R u65 Z125 65)⟩,⟨(R u88 Z1180 88),(R (R Z4460 u60 60) u124 124),Z7013,(R u88 Z1180 88)⟩,⟨Z1948,Z5252,Z1948,Z1948⟩,⟨Z2626,(R (R Z5650 u60 60) u124 124),Z2626,Z2626⟩⟩,⟨⟨(R u8 Z366 8),Z3722,Z6504,(R u8 Z366 8)⟩,⟨Z1386,(R Z4631 u103 103),Z7312,Z1386⟩,⟨(R (R Z2079 u72 72) u103 103),(R Z5357 u84 84),(R (R Z2079 u72 72) u103 103),(R (R Z2079 u72 72) u103 103)⟩,⟨Z2807,(R Z5737 u127 127),Z2807,Z2807⟩⟩,⟨⟨(R u108 (R u76 Z607 76) 108),Z3885,Z6684,(R u108 (R u76 Z607 76) 108)⟩,⟨(R u29 Z1509 29),(R Z5077 u84 84),Z7620,(R u29 Z1509 29)⟩,⟨(R u45 Z2306 45),(R (R Z5451 u60 60) u124 124),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R Z2994 u124 124),(R Z5828 u103 103),(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨Z959,(R Z4254 u84 84),Z6843,Z959⟩,⟨Z1765,(R Z5165 u103 103),Z7794,Z1765⟩,⟨(R u49 Z2492 49),(R (R Z5548 u60 60) u124 124),(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3310,Z6000,Z3310,Z3310⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3351,Z6049,(R u65 Z26 65)⟩,⟨Z1009,(R (R Z4310 u84 84) u127 127),Z6874,Z1009⟩,⟨Z1834,(R (R (R Z5191 u60 60) u124 124) u127 127),Z7844,Z1834⟩,⟨(R u113 Z2519 113),(R (R Z5578 u60 60) u124 124),(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3595,Z6276,(R u65 Z227 65)⟩,⟨(R u93 Z1286 93),Z4528,Z7085,(R u93 Z1286 93)⟩,⟨Z1975,(R (R Z5282 u60 60) u124 124),Z1975,Z1975⟩,⟨(R u49 Z2694 49),Z5675,(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨(R u76 Z496 76),Z3794,Z6556,(R u76 Z496 76)⟩,⟨Z1415,Z4679,Z7498,Z1415⟩,⟨(R Z2160 u44 44),(R (R Z5381 u84 84) u127 127),(R Z2160 u44 44),(R Z2160 u44 44)⟩,⟨(R Z2864 u24 24),(R Z5763 u103 103),(R Z2864 u24 24),(R Z2864 u24 24)⟩⟩,⟨⟨Z724,Z4174,Z6726,Z724⟩,⟨(R u29 Z1567 29),Z5102,Z7711,(R u29 Z1567 29)⟩,⟨(R u45 Z2332 45),(R (R Z5478 u60 60) u124 124),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R (R Z3050 u124 124) u127 127),(R Z5852 u127 127),(R (R Z3050 u124 124) u127 127),(R (R Z3050 u124 124) u127 127)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3454,Z6089,(R u1 Z43 1)⟩,⟨(R Z1118 u24 24),Z4364,Z6896,(R Z1118 u24 24)⟩,⟨Z1857,Z5213,Z1857,Z1857⟩,⟨(R u113 Z2552 113),(R Z5600 u103 103),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z293,Z3647,Z6372,Z293⟩,⟨Z1333,(R Z4559 u103 103),Z7132,Z1333⟩,⟨Z2003,(R (R Z5307 u60 60) u124 124),Z2003,Z2003⟩,⟨Z2758,Z5698,Z2758,Z2758⟩⟩,⟨⟨(R Z534 u12 12),Z3830,Z6592,(R Z534 u12 12)⟩,⟨(R u29 Z1477 29),(R Z4706 u127 127),Z7540,(R u29 Z1477 29)⟩,⟨(R Z2211 u44 44),(R Z5403 u84 84),(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨(R u88 Z2882 88),(R Z5789 u103 103),(R u88 Z2882 88),(R u88 Z2882 88)⟩⟩,⟨⟨(R u16 (R u8 Z792 8) 16),Z4203,Z6761,(R u16 (R u8 Z792 8) 16)⟩,⟨(R u88 Z1650 88),(R Z5126 u127 127),Z7740,(R u88 Z1650 88)⟩,⟨(R u109 Z2365 109),(R (R Z5500 u60 60) u124 124),(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨Z3197,(R (R (R Z5872 u60 60) u124 124) u127 127),Z3197,Z3197⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3498,Z6152,(R u1 Z91 1)⟩,⟨Z1148,(R Z4420 u127 127),Z6984,Z1148⟩,⟨Z1930,Z5233,Z1930,Z1930⟩,⟨(R u49 Z2590 49),(R Z5628 u103 103),(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R (R Z348 u72 72) u103 103),Z3691,Z6420,(R (R Z348 u72 72) u103 103)⟩,⟨Z1359,Z4608,Z7169,Z1359⟩,⟨(R u8 Z2045 8),(R Z5335 u84 84),(R u8 Z2045 8),(R u8 Z2045 8)⟩,⟨Z2783,(R (R Z5722 u60 60) u124 124),Z2783,Z2783⟩⟩,⟨⟨Z556,Z3873,Z6660,Z556⟩,⟨(R u93 Z1495 93),Z5058,Z7580,(R u93 Z1495 93)⟩,⟨(R u108 Z2279 108),(R (R Z5428 u60 60) u124 124),(R u108 Z2279 108),(R u108 Z2279 108)⟩,⟨Z2952,(R (R Z5808 u60 60) u124 124),Z2952,Z2952⟩⟩,⟨⟨Z906,Z4239,Z6815,Z906⟩,⟨Z1735,(R Z5149 u103 103),Z7771,Z1735⟩,⟨Z2435,Z5527,Z2435,Z2435⟩,⟨Z3267,Z5974,Z3267,Z3267⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3543,Z6204,(R u65 Z129 65)⟩,⟨Z1186,Z4494,Z7024,Z1186⟩,⟨Z1954,(R Z5257 u127 127),Z1954,Z1954⟩,⟨Z2647,Z5654,Z2647,Z2647⟩⟩,⟨⟨Z406,Z3737,Z6516,Z406⟩,⟨Z1393,(R (R (R Z4638 u60 60) u103 103) u124 124),Z7354,Z1393⟩,⟨(R u45 Z2084 45),(R Z5361 u84 84),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R (R Z2834 u103 103) u127 127),(R (R Z5744 u60 60) u124 124),(R (R Z2834 u103 103) u127 127),(R (R Z2834 u103 103) u127 127)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R Z4126 u84 84),Z6700,(R u45 (R u29 Z634 29) 45)⟩,⟨(R u93 Z1529 93),(R Z5083 u84 84),Z7626,(R u93 Z1529 93)⟩,⟨(R u109 Z2315 109),Z5457,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R Z2998 u124 124),(R (R (R Z5832 u60 60) u103 103) u124 124),(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩,⟨⟨Z980,(R Z4273 u84 84),Z6850,Z980⟩,⟨Z1789,(R Z5170 u103 103),Z7805,Z1789⟩,⟨(R u49 Z2500 49),Z5557,(R u49 Z2500 49),(R u49 Z2500 49)⟩,⟨(R Z3314 u127 127),Z6012,(R Z3314 u127 127),(R Z3314 u127 127)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38386 ok38386)
