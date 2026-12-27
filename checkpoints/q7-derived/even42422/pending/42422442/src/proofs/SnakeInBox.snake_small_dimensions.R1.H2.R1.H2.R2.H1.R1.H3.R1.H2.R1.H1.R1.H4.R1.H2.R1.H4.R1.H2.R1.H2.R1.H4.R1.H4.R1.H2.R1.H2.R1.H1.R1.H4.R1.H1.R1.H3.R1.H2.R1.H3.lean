import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H3_R1_H2_R1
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
private def s23204 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 9371810759746200797200) (lf 57349) (lf 57349)) (node (lf 15503646887) (lf 1130538755527983112) (lf 15503646887) (lf 15503646887)) (node (lf 13490495625) (lf 127554489745446) (lf 13490495625) (lf 13490495625)) (lf 130307900154029)) (node (node (lf 110510650499207) (lf 7822230220953321111580) (lf 110510650499207) (lf 110510650499207)) (node (lf 12953428137) (lf 16846225512) (lf 12953428137) (lf 12953428137)) (node (lf 14430150867) (lf 8707908145663846449220) (lf 14430150867) (lf 14430150867)) (lf 2089211)) (node (node (lf 14026940559) (lf 9371810772940340330536) (lf 14026940559) (lf 14026940559)) (node (lf 35737953542169) (lf 1130538762373087342) (lf 35737953542169) (lf 35737953542169)) (lf 1827027) (lf 3326247)) (node (node (lf 13745439023113) (lf 109963377180726) (lf 13745439023113) (lf 13745439023113)) (node (lf 1564855) (lf 108861046964236) (lf 1564855) (lf 1564855)) (lf 7315726437) (lf 3277173))) (node (node (node (lf 2483134469) (lf 6641539518842936737816) (lf 2483134469) (lf 2483134469)) (node (lf 12416524455) (lf 1153059502712422412) (lf 12416524455) (lf 12416524455)) (node (lf 59928551661581) (lf 140750642741316) (lf 59928551661581) (lf 59928551661581)) (lf 16577880275)) (node (node (lf 1155085) (lf 116558702215196) (lf 1155085) (lf 1155085)) (node (lf 64325255864341) (lf 1130504672680280102) (lf 64325255864341) (lf 64325255864341)) (lf 16443416773) (lf 141304358772929)) (node (node (lf 46731190542357) (lf 6715425585324827770924) (lf 46731190542357) (lf 46731190542357)) (node (lf 12416622745) (lf 6124994647185017716744) (lf 12416622745) (lf 12416622745)) (lf 15101305045) (lf 3178821)) (node (node (lf 253979) (lf 9371864829330008408128) (lf 253979) (lf 253979)) (node (lf 55531042086981) (lf 7674521155976508391444) (lf 55531042086981) (lf 55531042086981)) (lf 16443547845) (lf 3506559))) (node (node (node (lf 1006706695) (lf 7084369463003828371480) (lf 1006706695) (lf 1006706695)) (node (lf 11611234443) (lf 1130512368053829652) (lf 11611234443) (lf 11611234443)) (node (lf 8707854109071898083468) (lf 140753058660456) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 69826975031351)) (node (node (lf 112710479126669) (lf 94568603549726) (lf 112710479126669) (lf 112710479126669)) (node (lf 9002857885867424759972) (lf 1130537659237564472) (lf 9002857885867424759972) (lf 9002857885867424759972)) (lf 14967038151) (lf 3293449)) (node (node (lf 117110136283269) (lf 109962706092076) (lf 117110136283269) (lf 117110136283269)) (node (lf 1564843) (lf 134149546344456) (lf 1564843) (lf 1564843)) (lf 8523603999) (lf 3490135)) (node (node (lf 10551960965571011592206) (lf 116561923440716) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 47833655336967) (lf 90170020102166) (lf 47833655336967) (lf 47833655336967)) (lf 15638257863) (lf 85771570872336))) (node (node (node (lf 13355901063) (lf 86871887822876) (lf 13355901063) (lf 13355901063)) (node (lf 1400975) (lf 1130533258909286422) (lf 1400975) (lf 1400975)) (node (lf 5436416017) (lf 8707908129171172032550) (lf 5436416017) (lf 5436416017)) (lf 9372058511608756486326)) (node (node (lf 10671497359) (lf 139648580960286) (lf 10671497359) (lf 10671497359)) (node (lf 105015642742935) (lf 1130538759688732742) (lf 105015642742935) (lf 105015642742935)) (lf 1745097) (lf 3359007)) (node (node (lf 118208171548823) (lf 109963242962996) (lf 118208171548823) (lf 118208171548823)) (node (lf 12953559221) (lf 8707691939896383438856) (lf 12953559221) (lf 12953559221)) (lf 17248821457) (lf 3342691)) (node (node (lf 99517413499013) (lf 1130484879457419272) (lf 99517413499013) (lf 99517413499013)) (node (lf 44535120437257) (lf 8560172038198548529174) (lf 44535120437257) (lf 44535120437257)) (lf 15638257865) (lf 6715425569931664982032)))) (node (node (node (node (lf 1138821) (lf 112159850332176) (lf 1138821) (lf 1138821)) (node (lf 22542605918217) (lf 1130485979237498892) (lf 22542605918217) (lf 22542605918217)) (node (lf 128107132035209) (lf 107764488110136) (lf 128107132035209) (lf 128107132035209)) (lf 1067481769849749676)) (node (node (lf 92919001391241) (lf 9371756723147742019612) (lf 92919001391241) (lf 92919001391241)) (node (lf 105564660367504) (lf 16846323828) (lf 105564660367504) (lf 105564660367504)) (lf 1089988771796639890) (lf 70927023792239)) (node (node (lf 14026940553) (lf 8265042157312772997160) (lf 14026940553) (lf 14026940553)) (node (lf 106115288719541) (lf 76974940848136) (lf 106115288719541) (lf 106115288719541)) (lf 1728715) (lf 3359031)) (node (node (lf 1261038683667218452) (lf 7896161326730020814902) (lf 1261038683667218452) (lf 1261038683667218452)) (node (lf 2089151) (lf 8707908114877520871436) (lf 2089151) (lf 2089151)) (lf 7852630117) (lf 3252619))) (node (node (node (lf 4630814725) (lf 7084306412609045069848) (lf 4630814725) (lf 4630814725)) (node (lf 128104447402121) (lf 1130504671069667342) (lf 128104447402121) (lf 128104447402121)) (node (lf 130305886871749) (lf 130855172161606) (lf 130305886871749) (lf 130305886871749)) (lf 64329148440629)) (node (node (lf 42334217805837) (lf 1277980) (lf 42334217805837) (lf 42334217805837)) (node (lf 101716973740181) (lf 1130531060959739942) (lf 101716973740181) (lf 101716973740181)) (lf 9003002017000365523092) (lf 3187075)) (node (node (lf 86321931657363) (lf 98967589650476) (lf 86321931657363) (lf 86321931657363)) (node (lf 516157) (lf 7674521149379438624776) (lf 516157) (lf 516157)) (lf 14832803997) (lf 3293509)) (node (node (lf 1302683) (lf 9371900858127027437632) (lf 1302683) (lf 1302683)) (node (lf 11953940565911115702276) (lf 108861583835156) (lf 11953940565911115702276) (lf 11953940565911115702276)) (lf 1892455) (lf 6641512492847125954576))) (node (node (node (lf 2617368583) (lf 9371765728147973521432) (lf 2617368583) (lf 2617368583)) (node (lf 1417261) (lf 1130534358286712852) (lf 1417261) (lf 1417261)) (node (lf 7449747471) (lf 135256305746036) (lf 7449747471) (lf 7449747471)) (lf 13798700558169410289718)) (node (node (lf 112711552966797) (lf 7084369466302363254814) (lf 112711552966797) (lf 112711552966797)) (node (lf 9002857885867424645268) (lf 1130517868833275972) (lf 9002857885867424645268) (lf 9002857885867424645268)) (lf 135804116164759) (lf 3457297)) (node (node (lf 7822230220957683957892) (lf 116559775957036) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 1466523) (lf 6789140484234552836104) (lf 1466523) (lf 1466523)) (lf 17114587351) (lf 3539291)) (node (node (lf 999886538786652302) (lf 1736788) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 117661167575174) (lf 108861718052886) (lf 117661167575174) (lf 117661167575174)) (lf 16040911015) (lf 7084261372214724771856))) (node (node (node (lf 13745036271621) (lf 7822176177757792567324) (lf 13745036271621) (lf 13745036271621)) (node (lf 1958055) (lf 11007123492) (lf 1958055) (lf 1958055)) (node (lf 53331750395921) (lf 8560172056890246201400) (lf 53331750395921) (lf 53331750395921)) (lf 2023657)) (node (node (lf 1187857) (lf 6715425583125804515368) (lf 1187857) (lf 1187857)) (node (lf 9076653869361651925142) (lf 1130534362313244752) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 1843353) (lf 3490079)) (node (node (lf 118208171532435) (lf 9371909858729212428340) (lf 118208171532435) (lf 118208171532435)) (node (lf 12685058205) (lf 8560172030501967134728) (lf 12685058205) (lf 12685058205)) (lf 942181) (lf 3260777)) (node (node (lf 1026919682631073957) (lf 738675560167014408) (lf 1026919682631073957) (lf 1026919682631073957)) (node (lf 13490512069) (lf 8707800033984021921814) (lf 13490512069) (lf 13490512069)) (lf 15638012073) (lf 98965710602256)))) (node (node (node (node (lf 1204363) (lf 117657408552976) (lf 1204363) (lf 1204363)) (node (lf 57727112241161) (lf 1130511268005314572) (lf 57727112241161) (lf 57727112241161)) (node (lf 876619) (lf 129754720993336) (lf 876619) (lf 876619)) (lf 1957999)) (node (node (lf 7379454313395251101828) (lf 9371765730346996776988) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 12148170899) (lf 16846340214) (lf 12148170899) (lf 12148170899)) (lf 64327135043605) (lf 9445881521099734106302)) (node (node (lf 10134659219) (lf 7822338313941447966760) (lf 10134659219) (lf 10134659219)) (node (lf 106115288719513) (lf 81372987424776) (lf 106115288719513) (lf 106115288719513)) (lf 9224371956932425629850) (lf 3277113)) (node (node (lf 10268893333) (lf 117659958689846) (lf 10268893333) (lf 10268893333)) (node (lf 11806492703664705601592) (lf 114358739402766) (lf 11806492703664705601592) (lf 11806492703664705601592)) (lf 7852564517) (lf 3449251))) (node (node (node (lf 13221568645) (lf 92369177608216) (lf 13221568645) (lf 13221568645)) (node (lf 101716168319113) (lf 1130531059349127182) (lf 101716168319113) (lf 101716168319113)) (node (lf 114912724033677) (lf 127557308317776) (lf 114912724033677) (lf 114912724033677)) (lf 1675403389523623988)) (node (node (lf 112709673787531) (lf 6715371534432717832222) (lf 112709673787531) (lf 112709673787531)) (node (lf 103916265447589) (lf 1130538757541249062) (lf 103916265447589) (lf 103916265447589)) (lf 65426781003799) (lf 3318163)) (node (node (lf 117110136283283) (lf 7822239236948668891180) (lf 117110136283283) (lf 117110136283283)) (node (lf 352283) (lf 91268592222216) (lf 352283) (lf 352283)) (lf 794719) (lf 3293511)) (node (node (lf 10478164998020038606868) (lf 139650862661696) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 117111747289221) (lf 135249863294996) (lf 117111747289221) (lf 117111747289221)) (lf 7047274535) (lf 83572547584016))) (node (node (node (lf 9597689991) (lf 116558433779736) (lf 9597689991) (lf 9597689991)) (node (lf 12684992677) (lf 10403102742) (lf 12684992677) (lf 12684992677)) (node (lf 12322920488879407054918) (lf 8560036937906308562980) (lf 12322920488879407054918) (lf 12322920488879407054918)) (lf 16577880247)) (node (node (lf 7527046286980976582794) (lf 112160789856286) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 65424767508503) (lf 1130537660042870852) (lf 65424767508503) (lf 65424767508503)) (lf 1761493) (lf 3162391)) (node (node (lf 47830836387863) (lf 139649520484396) (lf 47830836387863) (lf 47830836387863)) (node (lf 9224227824150015983770) (lf 7305658325498614562824) (lf 9224227824150015983770) (lf 9224227824150015983770)) (lf 12987084341976450695248) (lf 3440993)) (node (node (lf 1351717) (lf 1835104) (lf 1351717) (lf 1351717)) (node (lf 1646665) (lf 134150485868566) (lf 1646665) (lf 1646665)) (lf 9076870068535266164902) (lf 6715371526736136437776))) (node (node (node (lf 40134926016521) (lf 9371702679952213475356) (lf 40134926016521) (lf 40134926016521)) (node (lf 16040386703) (lf 16845832248) (lf 16040386703) (lf 16040386703)) (node (lf 1008921229187940496) (lf 8707908139066776682552) (lf 1008921229187940496) (lf 1008921229187940496)) (lf 2007225)) (node (node (lf 44531361882121) (lf 7084369471799921393704) (lf 44531361882121) (lf 44531361882121)) (node (lf 1515577) (lf 1130534363923857512) (lf 1515577) (lf 1515577)) (lf 761939) (lf 3227941)) (node (node (lf 118209782210711) (lf 7379562420672666271798) (lf 118209782210711) (lf 118209782210711)) (node (lf 8523358271) (lf 8560181037701221892104) (lf 8523358271) (lf 8523358271)) (lf 1892581) (lf 3244397)) (node (node (lf 1324087979945549830) (lf 1130511267736879112) (lf 1324087979945549830) (lf 1324087979945549830)) (node (lf 128107132035271) (lf 108862657576996) (lf 128107132035271) (lf 128107132035271)) (lf 16040943819) (lf 100065222246416)))) (node (node (node (node (lf 1409359877) (lf 6198808653873847435288) (lf 1409359877) (lf 1409359877)) (node (lf 57728185999369) (lf 1130533258238197772) (lf 57728185999369) (lf 57728185999369)) (node (lf 1679437) (lf 114362363281476) (lf 1679437) (lf 1679437)) (lf 139654017663206)) (node (node (lf 1006739467) (lf 7822338307344378200092) (lf 1006739467) (lf 1006739467)) (node (lf 1089971177462849682) (lf 828752501791981604) (lf 1089971177462849682) (lf 1089971177462849682)) (lf 14295916741) (lf 2105473)) (node (node (lf 14161207443) (lf 123156577386536) (lf 14161207443) (lf 14161207443)) (node (lf 12416639129) (lf 8559955857719852957704) (lf 12416639129) (lf 12416639129)) (lf 6510321693) (lf 3440961)) (node (node (lf 12416393365) (lf 139650191573046) (lf 12416393365) (lf 12416393365)) (node (lf 1441222253865304120) (lf 6789140487533087719438) (lf 1441222253865304120) (lf 1441222253865304120)) (lf 15638241477) (lf 3359103))) (node (node (node (lf 11074183301) (lf 9371720692151699734552) (lf 11074183301) (lf 11074183301)) (node (lf 15637881001) (lf 10403086356) (lf 15637881001) (lf 15637881001)) (node (lf 8117504253868195217548) (lf 140751448047696) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 1103514964915290292)) (node (node (lf 86321394720901) (lf 92369580261406) (lf 86321394720901) (lf 86321394720901)) (node (lf 103915996881045) (lf 1044936279022436408) (lf 103915996881045) (lf 103915996881045)) (lf 12618104422856248672278) (lf 3547567)) (node (node (lf 99516071190661) (lf 7896071249239915102252) (lf 99516071190661) (lf 99516071190661)) (node (lf 1548459) (lf 114358336749576) (lf 1548459) (lf 1548459)) (lf 8523604055) (lf 3424597)) (node (node (lf 990878240020267148) (lf 1638472) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 1026937276696404100) (lf 8560181044298291658772) (lf 1026937276696404100) (lf 1026937276696404100)) (lf 7986798631) (lf 6641530507245635469328))) (node (node (node (lf 10134610055) (lf 139648178307096) (lf 10134610055) (lf 10134610055)) (node (lf 103915460010125) (lf 1130511268676403222) (lf 103915460010125) (lf 103915460010125)) (node (lf 1712209) (lf 8560118003799113007142) (lf 1712209) (lf 1712209)) (lf 16577781975)) (node (node (lf 87420906365067) (lf 117658348077086) (lf 87420906365067) (lf 87420906365067)) (node (lf 101717107859607) (lf 1130531063107223622) (lf 101717107859607) (lf 101717107859607)) (lf 1761481) (lf 3391773)) (node (node (lf 87421443301523) (lf 9371765743541136310324) (lf 87421443301523) (lf 87421443301523)) (node (lf 4362575901) (lf 7231952413996934955016) (lf 4362575901) (lf 4362575901)) (lf 1585337444088922192) (lf 3539297)) (node (node (lf 10773348927599370608644) (lf 138001057775643) (lf 10773348927599370608644) (lf 10773348927599370608644)) (node (lf 57729796874311) (lf 7305739397988488773654) (lf 57729796874311) (lf 57729796874311)) (lf 13282128667113555558440) (lf 92368640737296))) (node (node (node (lf 79791760605869319544422404) (lf 94568469331996) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 1417361) (lf 16845946950) (lf 1417361) (lf 1417361)) (node (lf 1008921229187940496) (lf 9076689904751377694788) (lf 1008921229187940496) (lf 1008921229187940496)) (lf 1153056760913526968)) (node (node (lf 79724190736521) (lf 100066832859176) (lf 79724190736521) (lf 79724190736521)) (node (lf 35737953558569) (lf 1130534364192292972) (lf 35737953558569) (lf 35737953558569)) (lf 1827037) (lf 3162407)) (node (node (lf 7896026202252887867526) (lf 9371810780636921724982) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 12953575607) (lf 9076734907762302648328) (lf 12953575607) (lf 12953575607)) (lf 1990887) (lf 3482023)) (node (node (lf 1324114369164140550) (lf 1130531058946473992) (lf 1324114369164140550) (lf 1324114369164140550)) (node (lf 128106595147913) (lf 140748495257636) (lf 128106595147913) (lf 128106595147913)) (lf 1639370194860933196) (lf 7527136352371890192400))))) (node (node (node (node (node (lf 155653) (lf 109960827043856) (lf 155653) (lf 155653)) (node (lf 1035927981128999046) (lf 1153059502443986952) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 128106595131529) (lf 130853024677926) (lf 128106595131529) (lf 128106595131529)) (lf 130307497500845)) (node (node (lf 92919001325703) (lf 7896017197248293535772) (lf 92919001325703) (lf 92919001325703)) (node (lf 11611218065) (lf 15838961772) (lf 11611218065) (lf 11611218065)) (node (lf 14295916691) (lf 8560226107782356140102) (lf 14295916691) (lf 14295916691)) (lf 2056435)) (node (node (lf 9731940489) (lf 7527172394363048755240) (lf 9731940489) (lf 9731940489)) (node (lf 31339638497305) (lf 1130538762775740532) (lf 31339638497305) (lf 31339638497305)) (lf 1827019) (lf 3391789)) (node (node (lf 31337759301653) (lf 7822338321638029361206) (lf 31337759301653) (lf 31337759301653)) (node (lf 12819292319) (lf 114358605185036) (lf 12819292319) (lf 12819292319)) (lf 7852597349) (lf 3309941))) (node (node (node (lf 4630618117) (lf 86871619387416) (lf 4630618117) (lf 4630618117)) (node (lf 11342766217) (lf 1130485979371716622) (lf 11342766217) (lf 11342766217)) (node (lf 100344237589254090412032012) (lf 114362497499206) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (lf 16577880243)) (node (node (lf 24740957921293) (lf 9371900838335818137628) (lf 24740957921293) (lf 24740957921293)) (node (lf 64324987297813) (lf 1130511269750145062) (lf 64324987297813) (lf 64324987297813)) (lf 14295802005) (lf 17248821441)) (node (node (lf 46732801155093) (lf 7084360466799689891884) (lf 46732801155093) (lf 46732801155093)) (node (lf 12953526441) (lf 6789077433839769534472) (lf 12953526441) (lf 12953526441)) (lf 15101305037) (lf 3195205)) (node (node (lf 221203) (lf 7896161332227578953792) (lf 221203) (lf 221203)) (node (lf 46734412128261) (lf 90169885884436) (lf 46734412128261) (lf 46734412128261)) (lf 16443547813) (lf 3539327))) (node (node (node (lf 1543577607) (lf 7379517368183718068248) (lf 1543577607) (lf 1543577607)) (node (lf 15772000427) (lf 1130517865612050452) (lf 15772000427) (lf 15772000427)) (node (lf 5436432455) (lf 135255768875116) (lf 5436432455) (lf 5436432455)) (lf 13798732086116386390102)) (node (node (lf 95118293049477) (lf 9371720695450234617886) (lf 95118293049477) (lf 95118293049477)) (node (lf 9002857885867424759956) (lf 1130538758749208632) (lf 9002857885867424759956) (lf 9002857885867424759956)) (lf 16577650887) (lf 3326217)) (node (node (lf 7822122132367603810436) (lf 112161729380396) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 1564827) (lf 135249057988616) (lf 1564827) (lf 1564827)) (lf 15101321431) (lf 3359067)) (node (node (lf 10551960982613777399830) (lf 9371900864724097204300) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 12027736550504451858438) (lf 91269531746326) (lf 12027736550504451858438) (lf 12027736550504451858438)) (lf 15638257831) (lf 85771570872336))) (node (node (node (lf 13356032135) (lf 6346436651858344083484) (lf 13356032135) (lf 13356032135)) (node (lf 1958059) (lf 1130534358420930582) (lf 1958059) (lf 1958059)) (node (lf 6510223377) (lf 9445777892120896274470) (lf 6510223377) (lf 6510223377)) (lf 17249001717)) (node (node (lf 10671480971) (lf 6715389554328785485864) (lf 10671480971) (lf 10671480971)) (node (lf 135801968320663) (lf 1153059506604736582) (lf 135801968320663) (lf 135801968320663)) (lf 1745049) (lf 3408159)) (node (node (lf 100615582834823) (lf 7822338320538517733428) (lf 100615582834823) (lf 100615582834823)) (node (lf 12953559213) (lf 9445561702846107680776) (lf 12953559213) (lf 12953559213)) (lf 1153045214564942032) (lf 3178857)) (node (node (lf 125906229502117) (lf 1130485978969063432) (lf 125906229502117) (lf 125906229502117)) (node (lf 57729259970569) (lf 7674737329858134196246) (lf 57729259970569) (lf 57729259970569)) (lf 15638257833) (lf 7084360451406527102992)))) (node (node (node (node (lf 1204357) (lf 9371864802941729341456) (lf 1204357) (lf 1204357)) (node (lf 57727112241189) (lf 16845471756) (lf 57727112241189) (lf 57727112241189)) (node (lf 15638012041) (lf 108863999754296) (lf 15638012041) (lf 15638012041)) (lf 130307833036972)) (node (node (lf 110511187435657) (lf 7822239228152575868956) (lf 110511187435657) (lf 110511187435657)) (node (lf 3691421747) (lf 16509747227) (lf 3691421747) (lf 3691421747)) (lf 1744981) (lf 115457138711704186634747998)) (node (node (lf 936828446616682632) (lf 109962437656616) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 101717107974313) (lf 5460875831733246869512) (lf 101717107974313) (lf 101717107974313)) (lf 2056403) (lf 3424567)) (node (node (lf 1261038683667218440) (lf 116560447045686) (lf 1261038683667218440) (lf 1261038683667218440)) (node (lf 17114325151) (lf 82472901722126) (lf 17114325151) (lf 17114325151)) (lf 7315693637) (lf 3277175))) (node (node (node (lf 9463472261) (lf 7379454317788934766616) (lf 9463472261) (lf 9463472261)) (node (lf 12416524453) (lf 1130511268139532302) (lf 12416524453) (lf 12416524453)) (node (lf 112713566560397) (lf 134153707094086) (lf 112713566560397) (lf 112713566560397)) (lf 1675403390463279156)) (node (node (lf 81000834017446539126980612) (lf 139648446742556) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 134702591025331) (lf 1130533259983028262) (lf 134702591025331) (lf 134702591025331)) (lf 1761367) (lf 3195139)) (node (node (lf 99516071190675) (lf 9371756731943835041836) (lf 99516071190675) (lf 99516071190675)) (node (lf 516147) (lf 8559964864919107715080) (lf 516147) (lf 516147)) (lf 14832738461) (lf 3342661)) (node (node (lf 1269907) (lf 117660629778496) (lf 1269907) (lf 1269907)) (node (lf 117111747322053) (lf 114359142055956) (lf 117111747322053) (lf 117111747322053)) (lf 7449944167) (lf 7084234350616960499728))) (node (node (node (lf 2617434119) (lf 109961363914776) (lf 2617434119) (lf 2617434119)) (node (lf 59926403915789) (lf 1130537656821645332) (lf 59926403915789) (lf 59926403915789)) (node (lf 7449698375) (lf 140753863966836) (lf 7449698375) (lf 7449698375)) (lf 13798732086115580952630)) (node (node (lf 6346382602072256233604) (lf 100066161770526) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 1499191) (lf 1130531062973005892) (lf 1499191) (lf 1499191)) (lf 135804116066455) (lf 3522833)) (node (node (lf 7822230220957885309060) (lf 9371900847131911159852) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 2056371) (lf 8560027915313891016712) (lf 2056371) (lf 2056371)) (lf 14967038111) (lf 3318163)) (node (node (lf 999903581552459926) (lf 139652204838996) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 126457260597382) (lf 114359276273686) (lf 126457260597382) (lf 126457260597382)) (lf 16577781959) (lf 7379409277394614468624))) (node (node (node (lf 40134925950981) (lf 7895963154052764991516) (lf 40134925950981) (lf 40134925950981)) (node (lf 1958031) (lf 16845668388) (lf 1958031) (lf 1958031)) (node (lf 53331750363153) (lf 7674737348549831868472) (lf 53331750363153) (lf 53331750363153)) (lf 2023609)) (node (node (lf 9346855575561) (lf 7084360464600666636328) (lf 9346855575561) (lf 9346855575561)) (node (lf 9076626847213796245654) (lf 1130537660848177232) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 1646745) (lf 3522847)) (node (node (lf 118209782145171) (lf 1474612) (lf 118209782145171) (lf 118209782145171)) (node (lf 12684992669) (lf 8707745983091911983112) (lf 12684992669) (lf 12684992669)) (lf 942183) (lf 3309929)) (node (node (lf 1026915284316102788) (lf 1130494775062216712) (lf 1026915284316102788) (lf 1026915284316102788)) (node (lf 128106595147973) (lf 8707908120375079010326) (lf 128106595147973) (lf 128106595147973)) (lf 1049465172316979368) (lf 9371756716550672252944)))) (node (node (node (node (lf 80273610948740) (lf 1179664) (lf 80273610948740) (lf 80273610948740)) (node (lf 31338833158153) (lf 1130512367516958732) (lf 31338833158153) (lf 31338833158153)) (node (lf 15772262603) (lf 135252279214136) (lf 15772262603) (lf 15772262603)) (lf 1648386740300103782)) (node (node (lf 7379454317793297612932) (lf 7822284264148849655836) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 16308936883) (lf 17181139072) (lf 16308936883) (lf 16308936883)) (lf 12544308438262509879364) (lf 9445881521099733975230)) (node (node (lf 12013707411) (lf 112161460944936) (lf 12013707411) (lf 12013707411)) (node (lf 12953526455) (lf 7231790284410349322248) (lf 12953526455) (lf 12953526455)) (lf 1810525) (lf 3350935)) (node (node (lf 10268893321) (lf 9371909859828724056118) (lf 10268893321) (lf 10268893321)) (node (lf 11806492703664705601592) (lf 127552879132686) (lf 11806492703664705601592) (lf 11806492703664705601592)) (lf 6778560549) (lf 3187075))) (node (node (node (lf 10000375941) (lf 7822194189957278826520) (lf 10000375941) (lf 10000375941)) (node (lf 128105521160357) (lf 1130533258372415502) (lf 128105521160357) (lf 128105521160357)) (node (lf 130306960629957) (lf 129756331606096) (lf 130306960629957) (lf 130306960629957)) (lf 16443662517)) (node (node (lf 95118293049483) (lf 7084306415907579953182) (lf 95118293049483) (lf 95118293049483)) (node (lf 103916265447573) (lf 1130511270958104632) (lf 103916265447573) (lf 103916265447573)) (lf 65426780905495) (lf 3350935)) (node (node (lf 86321931657349) (lf 100067101294636) (lf 86321931657349) (lf 86321931657349)) (node (lf 1007659) (lf 101164197019656) (lf 1007659) (lf 1007659)) (lf 8523620447) (lf 3391821)) (node (node (lf 10478164998020038606860) (lf 139650862661696) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 1026937276964864197) (lf 140747421515796) (lf 1026937276964864197) (lf 1026937276964864197)) (lf 7986864231) (lf 83572547584016))) (node (node (node (lf 10134560903) (lf 9371900836136794882072) (lf 10134560903) (lf 10134560903)) (node (lf 11611185293) (lf 16845553686) (lf 11611185293) (lf 11611185293)) (node (lf 12322848423588385046542) (lf 8707610890496253411364) (lf 12322848423588385046542) (lf 12322848423588385046542)) (lf 17114783975)) (node (node (lf 7527046286980976582788) (lf 112160789856286) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 65424633159703) (lf 1130538759554515012) (lf 65424633159703) (lf 65424633159703)) (lf 14430150809) (lf 3277079)) (node (node (lf 47832447000599) (lf 139649520484396) (lf 47832447000599) (lf 47832447000599)) (node (lf 1548349) (lf 8560036922513145774088) (lf 1548349) (lf 1548349)) (lf 1585320401457348688) (lf 3473761)) (node (node (lf 29140078370853) (lf 2080894) (lf 29140078370853) (lf 29140078370853)) (node (lf 44535120453701) (lf 135249997512726) (lf 44535120453701) (lf 44535120453701)) (lf 1908841) (lf 7379454313390888255504))) (node (node (node (lf 40134926082057) (lf 6641602571436743295004) (lf 40134926082057) (lf 40134926082057)) (node (lf 1071961176328683662) (lf 13154607172) (lf 1071961176328683662) (lf 1071961176328683662)) (node (lf 114912656949392) (lf 9445777902016500924472) (lf 114912656949392) (lf 114912656949392)) (lf 2105577)) (node (node (lf 1225023080250851340) (lf 7379517376979811090472) (lf 1225023080250851340) (lf 1225023080250851340)) (node (lf 35737953558581) (lf 1130537662458789992) (lf 35737953558581) (lf 35737953558581)) (lf 761931) (lf 3260709)) (node (node (lf 118209782145159) (lf 7527136373262611120182) (lf 118209782145159) (lf 118209782145159)) (node (lf 4228309023) (lf 8707754990291166740488) (lf 4228309023) (lf 4228309023)) (lf 1925349) (lf 3260781)) (node (node (lf 1324114369164148775) (lf 1130512367248523272) (lf 1324114369164148775) (lf 1324114369164148775)) (node (lf 114912455614601) (lf 114360215797796) (lf 114912455614601) (lf 114912455614601)) (lf 9224444023324234301610) (lf 100065222246416)))) (node (node (node (node (lf 2483101701) (lf 7526974227183351070744) (lf 2483101701) (lf 2483101701)) (node (lf 11342766245) (lf 1130534357749841932) (lf 11342766245) (lf 11342766245)) (node (lf 59928820162629) (lf 127556503011396) (lf 59928820162629) (lf 59928820162629)) (lf 7986913395)) (node (node (lf 9597722763) (lf 112160655638556) (lf 9597722763) (lf 9597722763)) (node (lf 1482805) (lf 1130504672546062372) (lf 1482805) (lf 1482805)) (lf 14295916693) (lf 70927023611969)) (node (node (lf 7748434236364146507923) (lf 1376296) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 106115288703129) (lf 8781316786604770230280) (lf 106115288703129) (lf 106115288703129)) (lf 6241820749) (lf 3506497)) (node (node (lf 12416393353) (lf 7822338327135587500096) (lf 12416393353) (lf 12416393353)) (node (lf 1153027620231151800) (lf 8707908115977032499214) (lf 1153027620231151800) (lf 1153027620231151800)) (lf 15638241445) (lf 3383707))) (node (node (node (lf 13221666949) (lf 6715425574329711493144) (lf 13221666949) (lf 13221666949)) (node (lf 15637749897) (lf 16845537300) (lf 15637749897) (lf 15637749897)) (node (lf 8707800064226900869260) (lf 129757942218856) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 2023543)) (node (node (lf 95117487743109) (lf 6641602572536254922782) (lf 95117487743109) (lf 95117487743109)) (node (lf 134702859460773) (lf 1130531062167699512) (lf 134702859460773) (lf 134702859460773)) (lf 14430134471) (lf 3178761)) (node (node (lf 99516339626117) (lf 105564659515436) (lf 99516339626117) (lf 99516339626117)) (node (lf 1548443) (lf 127552476479496) (lf 1548443) (lf 1548443)) (lf 6376054815) (lf 3539285)) (node (node (lf 990895282651873428) (lf 139651399532616) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 1026937276964839556) (lf 8560226080294565445652) (lf 1026937276964839556) (lf 1026937276964839556)) (lf 6912794663) (lf 6715317483540607893520))) (node (node (node (lf 11208351879) (lf 139648178307096) (lf 11208351879) (lf 11208351879)) (node (lf 130303739076749) (lf 1130512368188047382) (lf 130303739076749) (lf 130303739076749)) (node (lf 6510223437) (lf 8707691956389057855526) (lf 6510223437) (lf 6510223437)) (lf 16577781943)) (node (node (lf 9731956875) (lf 9371909846634584522782) (lf 9731956875) (lf 9731956875)) (node (lf 135802102669479) (lf 1130533262130511942) (lf 135802102669479) (lf 135802102669479)) (lf 1761433) (lf 3440925)) (node (node (lf 100615582834835) (lf 7896071253637961613364) (lf 100615582834835) (lf 100615582834835)) (node (lf 4094074925) (lf 7305739390291907379208) (lf 4094074925) (lf 4094074925)) (lf 1585337444088905808) (lf 3162467)) (node (node (lf 99517413531813) (lf 138005219033115) (lf 99517413531813) (lf 99517413531813)) (node (lf 44535120453641) (lf 7674674279463350894614) (lf 44535120453641) (lf 44535120453641)) (lf 13282128667113555558440) (lf 9371702673355143708688))) (node (node (node (lf 79791760605869320014209030) (lf 94568469331996) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 1581225) (lf 13959913552) (lf 1581225) (lf 1581225)) (node (lf 1728595) (lf 8560226106682844512324) (lf 1728595) (lf 1728595)) (lf 2056315)) (node (node (lf 9731956877) (lf 7379562412976084877352) (lf 9731956877) (lf 9731956877)) (node (lf 35737953558553) (lf 1130537662727225452) (lf 35737953558553) (lf 35737953558553)) (lf 1810643) (lf 3211559)) (node (node (lf 7896026205551489900678) (lf 7527172402059630149686) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 1581247) (lf 8707908112678497615880) (lf 1581247) (lf 1581247)) (lf 1990891) (lf 3539315)) (node (node (lf 12282306727) (lf 1130533257969762312) (lf 12282306727) (lf 12282306727)) (node (lf 14027399365) (lf 101166210285606) (lf 14027399365) (lf 14027399365)) (lf 13429720636300764741676) (lf 7822284257551779889168))))) (node (node (node (node (node (lf 1161938600137375748) (lf 109960827043856) (lf 1161938600137375748) (lf 1161938600137375748)) (node (lf 1384489) (lf 1130481581190922252) (lf 1384489) (lf 1384489)) (node (lf 15638077641) (lf 135251071254566) (lf 15638077641) (lf 15638077641)) (lf 130307833233612)) (node (node (lf 84122371432581) (lf 98966515908636) (lf 84122371432581) (lf 84122371432581)) (node (lf 12953428113) (lf 16846258284) (lf 12953428113) (lf 12953428113)) (node (lf 16309215443) (lf 9076734941847163109446) (lf 16309215443) (lf 16309215443)) (lf 2056427)) (node (node (lf 114908697043081) (lf 7822320299542938452008) (lf 114908697043081) (lf 114908697043081)) (node (lf 35737953443865) (lf 1153059509691744372) (lf 35737953443865) (lf 35737953443865)) (lf 2056415) (lf 3391797)) (node (node (lf 31337759301641) (lf 112162400469046) (lf 31337759301641) (lf 31337759301641)) (node (lf 17114325175) (lf 135249326424076) (lf 17114325175) (lf 17114325175)) (lf 7047258181) (lf 3162487))) (node (node (node (lf 2483200005) (lf 6641584554839210524696) (lf 2483200005) (lf 2483200005)) (node (lf 15637749927) (lf 16845488142) (lf 15637749927) (lf 15637749927)) (node (lf 114912724082885) (lf 127556637229126) (lf 114912724082885) (lf 114912724082885)) (lf 9224480056519836713138)) (node (node (lf 42333143965709) (lf 117658213859356) (lf 42333143965709) (lf 42333143965709)) (node (lf 93089501971846011145191444) (lf 1130512369261789222) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (lf 16443416725) (lf 141304291655872)) (node (node (lf 46732801187861) (lf 7896017206044386557996) (lf 46732801187861) (lf 46732801187861)) (node (lf 12953526425) (lf 7231799291609604079624) (lf 12953526425) (lf 12953526425)) (lf 15101304989) (lf 3227973)) (node (node (lf 221195) (lf 116561118134336) (lf 221195) (lf 221195)) (node (lf 11953940561512800755716) (lf 101165002326036) (lf 11953940561512800755716) (lf 11953940561512800755716)) (lf 15369543845) (lf 5756068777307456864272))) (node (node (node (lf 2617319431) (lf 100065759117336) (lf 2617319431) (lf 2617319431)) (node (lf 1400971) (lf 1130531059751780372) (lf 1400971) (lf 1400971)) (node (lf 7449747527) (lf 135255903092846) (lf 7449747527) (lf 7449747527)) (lf 13798732086116386390070)) (node (node (lf 112710479093893) (lf 98966650126366) (lf 112710479093893) (lf 112710479093893)) (node (lf 9002839869819446395028) (lf 1153059505665212472) (lf 9002839869819446395028) (lf 9002839869819446395028)) (lf 14430036119) (lf 3178765)) (node (node (lf 7822230220957885309074) (lf 7896161321232462676012) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 2056383) (lf 140746616209416) (lf 2056383) (lf 2056383)) (lf 17114603743) (lf 3391835)) (node (node (lf 10551960982613777399822) (lf 1671244) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 127008023044231) (lf 101165136543766) (lf 127008023044231) (lf 127008023044231)) (lf 16577847527) (lf 9371648630159615164432))) (node (node (node (lf 1122313) (lf 6641584557038233780252) (lf 1122313) (lf 1122313)) (node (lf 1564839) (lf 1130538756467507222) (lf 1564839) (lf 1564839)) (node (lf 53331750395977) (lf 7305793459875714990136) (lf 53331750395977) (lf 53331750395977)) (lf 2023669)) (node (node (lf 10671480967) (lf 94569274638376) (lf 10671480967) (lf 10671480967)) (node (lf 7010591510958326464662) (lf 1130531063778312272) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 1843401) (lf 3440927)) (node (node (lf 118209782161559) (lf 7896161325630509187124) (lf 118209782161559) (lf 118209782161559)) (node (lf 12953559197) (lf 7305793433487435923464) (lf 12953559197) (lf 12953559197)) (lf 843877) (lf 3211625)) (node (node (lf 125906229436549) (lf 10402988040) (lf 125906229436549) (lf 125906229436549)) (node (lf 57729796874249) (lf 8560181045397803286550) (lf 57729796874249) (lf 57729796874249)) (lf 15638241481) (lf 7822230214356251344912)))) (node (node (node (node (lf 1138823) (lf 116557896908816) (lf 1138823) (lf 1138823)) (node (lf 31338833174537) (lf 1130494775330652172) (lf 31338833174537) (lf 31338833174537)) (node (lf 8560226109437932765320) (lf 114361557975096) (lf 8560226109437932765320) (lf 8560226109437932765320)) (lf 1067481769849749676)) (node (node (lf 6198790635083801870468) (lf 7896026204447548293148) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 7717953587) (lf 16510050422) (lf 7717953587) (lf 7717953587)) (lf 64327135158341) (lf 115457138711704186634616894)) (node (node (lf 1204243) (lf 109962437656616) (lf 1204243) (lf 1204243)) (node (lf 101717107974297) (lf 78074452492296) (lf 101717107974297) (lf 101717107974297)) (lf 2056395) (lf 3178809)) (node (node (lf 1261038683667202056) (lf 116560447045686) (lf 1261038683667202056) (lf 1261038683667202056)) (node (lf 1581121) (lf 91268994875406) (lf 1581121) (lf 1581121)) (lf 7315693605) (lf 3309943))) (node (node (node (lf 10000343173) (lf 7527028270378879615000) (lf 10000343173) (lf 10000343173)) (node (lf 11342749833) (lf 1130512367651176462) (lf 11342749833) (lf 11342749833)) (node (lf 121510062301381) (lf 135253218738246) (lf 121510062301381) (lf 121510062301381)) (lf 1675403390463148084)) (node (node (lf 86321394720907) (lf 139648446742556) (lf 86321394720907) (lf 86321394720907)) (node (lf 99517816152213) (lf 1130534359494672422) (lf 99517816152213) (lf 99517816152213)) (lf 65426781003847) (lf 3219847)) (node (node (lf 99516339626131) (lf 7084369473998944649260) (lf 99516339626131) (lf 99516339626131)) (node (lf 516123) (lf 9076473698983914684424) (lf 516123) (lf 516123)) (lf 1826911) (lf 3162439)) (node (node (lf 1269899) (lf 117660629778496) (lf 1269899) (lf 1269899)) (node (lf 125907840344261) (lf 127553281785876) (lf 125907840344261) (lf 125907840344261)) (lf 7986815079) (lf 7526956208386795044880))) (node (node (node (lf 4764917767) (lf 112160387203096) (lf 4764917767) (lf 4764917767)) (node (lf 11068316684945203691532) (lf 1130538756333289492) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 7449698319) (lf 140753998184566) (lf 7449698319) (lf 7449698319)) (lf 17114783987)) (node (node (lf 7526974222789667537028) (lf 9371765731446508404766) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 31339772698647) (lf 1130533261996294212) (lf 31339772698647) (lf 31339772698647)) (lf 9076798001593970114710) (lf 3227925)) (node (node (lf 1237015) (lf 117659287601196) (lf 1237015) (lf 1237015)) (node (lf 2056363) (lf 8707601867903835865096) (lf 2056363) (lf 2056363)) (lf 17114587295) (lf 3375457)) (node (node (lf 999903581552459918) (lf 1753174) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 1035945575462789254) (lf 127553416003606) (lf 1035945575462789254) (lf 1035945575462789254)) (lf 16577781927) (lf 86871082516496))) (node (node (node (lf 22541666230281) (lf 92369446043676) (lf 22541666230281) (lf 22541666230281)) (node (lf 11476983951) (lf 16845684774) (lf 11476983951) (lf 11476983951)) (node (lf 114912724066449) (lf 8560181064089500958776) (lf 114912724066449) (lf 114912724066449)) (lf 2105589)) (node (node (lf 44531361898509) (lf 7527082322370501181480) (lf 44531361898509) (lf 44531361898509)) (node (lf 9076653869361651826838) (lf 1130538760359821392) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 1008923978503880856) (lf 3178789)) (node (node (lf 100615985488007) (lf 139650057355316) (lf 100615985488007) (lf 100615985488007)) (node (lf 4362592311) (lf 9076680864566774104072) (lf 4362592311) (lf 4362592311)) (lf 942187) (lf 3342697)) (node (node (lf 1026919682362613892) (lf 828747552714588168) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 110514274869385) (lf 91270471270436) (lf 110514274869385) (lf 110514274869385)) (lf 7449976939) (lf 7084369458605781860368)))) (node (node (node (node (lf 1089541) (lf 139647641436176) (lf 1089541) (lf 1089541)) (node (lf 57728185999397) (lf 1130517865075179532) (lf 57728185999397) (lf 57728185999397)) (node (lf 13758980235) (lf 140749837434936) (lf 13758980235) (lf 13758980235)) (lf 17114718443)) (node (node (lf 7379454317793767399558) (lf 105563585773596) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 12282388627) (lf 17181925504) (lf 12282388627) (lf 12282388627)) (lf 12544200348022960848916) (lf 9445881521099197104318)) (node (node (lf 14161191059) (lf 116559507521576) (lf 14161191059) (lf 14161191059)) (node (lf 101717107875993) (lf 7305577260705321746440) (lf 101717107875993) (lf 101717107875993)) (lf 6510321749) (lf 3375425)) (node (node (lf 101715094446217) (lf 1490998) (lf 101715094446217) (lf 101715094446217)) (node (lf 1441222253865320508) (lf 135249460641806) (lf 1441222253865320508) (lf 1441222253865320508)) (lf 15906709733) (lf 3219847))) (node (node (node (lf 11074117765) (lf 94568200896536) (lf 11074117765) (lf 11074117765)) (node (lf 128104447385737) (lf 1130534357884059662) (lf 128104447385737) (lf 128104447385737)) (node (lf 121509793800333) (lf 134154378182736) (lf 121509793800333) (lf 121509793800333)) (lf 16443547829)) (node (node (lf 112710479093899) (lf 7822176178857304195102) (lf 112710479093899) (lf 112710479093899)) (node (lf 101716973625493) (lf 1130512370469748792) (lf 101716973625493) (lf 101716973625493)) (lf 12618104422856248672326) (lf 3449251)) (node (node (lf 99516339658901) (lf 9371765739143089799212) (lf 99516339658901) (lf 99516339658901)) (node (lf 1564861) (lf 107761266884616) (lf 1564861) (lf 1564861)) (lf 6510338079) (lf 3359055)) (node (node (lf 85837127663780156267462668) (lf 112163608428616) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 954875284611965060) (lf 7674674278363839266836) (lf 954875284611965060) (lf 954875284611965060)) (lf 7449927719) (lf 9371630615761105649680))) (node (node (node (lf 11208302727) (lf 123155503644696) (lf 11208302727) (lf 11208302727)) (node (lf 15906218149) (lf 1130494776001740822) (lf 15906218149) (lf 15906218149)) (node (lf 12322920488879407054862) (lf 8560118002699601379364) (lf 12322920488879407054862) (lf 12322920488879407054862)) (lf 17114783959)) (node (node (lf 1171471) (lf 116558836432926) (lf 1171471) (lf 1171471)) (node (lf 93696104730989123407855638) (lf 1153059506470518852) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (lf 1843415) (lf 3424537)) (node (node (lf 47832447049751) (lf 7084369478396991160372) (lf 47832447049751) (lf 47832447049751)) (node (lf 4362575925) (lf 8707610875103090622472) (lf 4362575925) (lf 4362575925)) (lf 1585337444088922204) (lf 3490145)) (node (node (lf 10773348923201055662084) (lf 137998641618964) (lf 10773348923201055662084) (lf 10773348923201055662084)) (node (lf 57729259987013) (lf 140747555733526) (lf 57729259987013) (lf 57729259987013)) (lf 1621353597059760200) (lf 7895963147455695224848))) (node (node (node (lf 79790579942186610048679940) (lf 6715389547731715719196) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 1417385) (lf 16845930564) (lf 1417385) (lf 1417385)) (node (lf 123159329734800) (lf 7674737355146901635140) (lf 123159329734800) (lf 123159329734800)) (lf 2105529)) (node (node (lf 1225023080250851336) (lf 7527091329569755938856) (lf 1225023080250851336) (lf 1225023080250851336)) (node (lf 31339772813353) (lf 1130538761970434152) (lf 31339772813353) (lf 31339772813353)) (lf 680011) (lf 3309861)) (node (node (lf 7895918115861830975622) (lf 7822284278442500816950) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 8523341879) (lf 9076689871766028861448) (lf 8523341879) (lf 8523341879)) (lf 1990885) (lf 3162479)) (node (node (lf 1324114368224616454) (lf 1130517864806744072) (lf 1324114368224616454) (lf 1324114368224616454)) (node (lf 15638012103) (lf 127554355527716) (lf 15638012103) (lf 15638012103)) (lf 59930564993069) (lf 9371765723749927010320)))) (node (node (node (node (lf 4630585349) (lf 85772107743256) (lf 4630585349) (lf 4630585349)) (node (lf 101716168335525) (lf 1130537656284774412) (lf 101716168335525) (lf 101716168335525)) (node (lf 44535388872717) (lf 129755526299716) (lf 44535388872717) (lf 44535388872717)) (lf 111830139851395719213236274)) (node (node (lf 13624254603) (lf 7896161312436369653788) (lf 13624254603) (lf 13624254603)) (node (lf 31339638464533) (lf 1044925283906158628) (lf 31339638464533) (lf 31339638464533)) (lf 14832804037) (lf 17249067233)) (node (node (lf 1220629) (lf 139649252048936) (lf 1220629) (lf 1220629)) (node (lf 12953526453) (lf 9076464691784659927048) (lf 12953526453) (lf 12953526453)) (lf 6241820701) (lf 3522881)) (node (node (lf 828746454143238280) (lf 7896125303430559924288) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 1613893) (lf 82473304375316) (lf 1613893) (lf 1613893)) (lf 15906676933) (lf 3408255))) (node (node (node (lf 13221798021) (lf 7084360455804573614104) (lf 13221798021) (lf 13221798021)) (node (lf 8560118005452542083208) (lf 1130494775867523092) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 8707854109071898132620) (lf 130857453863016) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 69826975260759)) (node (node (lf 112709673787525) (lf 7822194193255813709854) (lf 112709673787525) (lf 112709673787525)) (node (lf 134702322458773) (lf 1130533261190987832) (lf 134702322458773) (lf 134702322458773)) (lf 16577650899) (lf 3211529)) (node (node (lf 117108525670533) (lf 105564659515436) (lf 117108525670533) (lf 117108525670533)) (node (lf 2056381) (lf 129751499767816) (lf 2056381) (lf 2056381)) (lf 1040479) (lf 3359063)) (node (node (lf 990895282651873420) (lf 139651399532616) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 1630279) (lf 8707800032884510294036) (lf 1630279) (lf 1630279)) (lf 16040927463) (lf 7084252365015470014480))) (node (node (node (lf 13355835527) (lf 7822131141761518780444) (lf 13355835527) (lf 13355835527)) (node (lf 8707709974640019669132) (lf 1130517865746268182) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 5436448785) (lf 9445561719338782097446) (lf 5436448785) (lf 5436448785)) (lf 16577650871)) (node (node (lf 87420906365063) (lf 1294366) (lf 87420906365063) (lf 87420906365063)) (node (lf 135802102669463) (lf 1130534361642156102) (lf 135802102669463) (lf 135802102669463)) (lf 1843413) (lf 3473693)) (node (node (lf 87421443301511) (lf 105565196386356) (lf 87421443301511) (lf 87421443301511)) (node (lf 4094074909) (lf 7674674271766769500168) (lf 4094074909) (lf 4094074909)) (lf 15101321425) (lf 3195235)) (node (node (lf 99517145063557) (lf 1130480481410842632) (lf 99517145063557) (lf 99517145063557)) (node (lf 57729259986953) (lf 7305793441184017317910) (lf 57729259986953) (lf 57729259986953)) (lf 1621353597059530792) (lf 94567664025616))) (node (node (node (lf 79791760605869320014209028) (lf 9371720694350722990108) (lf 79791760605869320014209028) (lf 79791760605869320014209028)) (node (lf 1384593) (lf 16846028880) (lf 1384593) (lf 1384593)) (node (lf 5839167571) (lf 9076734940747651481668) (lf 5839167571) (lf 5839167571)) (lf 1040507)) (node (node (lf 9731956873) (lf 105564391079976) (lf 9731956873) (lf 9731956873)) (node (lf 31339772715033) (lf 1153059509154873452) (lf 31339772715033) (lf 31339772715033)) (lf 1810635) (lf 3260711)) (node (node (lf 7896026205551422750854) (lf 7896107283534492270646) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 12953575583) (lf 9445777875628221857800) (lf 12953575583) (lf 12953575583)) (lf 133056612319460) (lf 3178869)) (node (node (lf 100616656707719) (lf 1130534357481406472) (lf 100616656707719) (lf 100616656707719)) (node (lf 128107132035269) (lf 108862791794726) (lf 128107132035269) (lf 128107132035269)) (lf 1639370194860736556) (lf 105562780467216))))) (node (node (node (node (node (lf 1106053) (lf 112159850332176) (lf 1106053) (lf 1106053)) (node (lf 31338833174565) (lf 1130484879725854732) (lf 31338833174565) (lf 31338833174565)) (node (lf 14027399305) (lf 140748629475366) (lf 14027399305) (lf 14027399305)) (lf 130307833233580)) (node (node (lf 92919001325701) (lf 98966515908636) (lf 92919001325701) (lf 92919001325701)) (node (lf 12953395345) (lf 16846274670) (lf 12953395345) (lf 12953395345)) (node (lf 14430134419) (lf 8707908152260916215888) (lf 14430134419) (lf 14430134419)) (lf 2089087)) (node (node (lf 14026940557) (lf 7896107275837910876200) (lf 14026940557) (lf 14026940557)) (node (lf 11511025036863824265240) (lf 5460866824533992112136) (lf 11511025036863824265240) (lf 11511025036863824265240)) (lf 1826971) (lf 3522869)) (node (node (lf 31337759285257) (lf 9371864823832450269238) (lf 31337759285257) (lf 31337759285257)) (node (lf 1564831) (lf 9445669791436188024844) (lf 1564831) (lf 1564831)) (lf 7047258149) (lf 3211639))) (node (node (node (lf 4630683653) (lf 6715371531134182948888) (lf 4630683653) (lf 4630683653)) (node (lf 101716168335497) (lf 1130494775464869902) (lf 101716168335497) (lf 101716168335497)) (node (lf 114912724082829) (lf 129755660517446) (lf 114912724082829) (lf 114912724082829)) (lf 2007157)) (node (node (lf 42334217707533) (lf 9371909845535072895004) (lf 42334217707533) (lf 42334217707533)) (node (lf 101716973740197) (lf 1130517866820010022) (lf 101716973740197) (lf 101716973740197)) (lf 134704470204565) (lf 3162371)) (node (node (lf 83418980840614172431630340) (lf 98967589650476) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 7084382990303170461848) (lf 7305586267904576503816) (lf 7084382990303170461848) (lf 7084382990303170461848)) (lf 14832804045) (lf 3260741)) (node (node (lf 1286299) (lf 116561118134336) (lf 1286299) (lf 1286299)) (node (lf 11953940565910847266820) (lf 107762072190996) (lf 11953940565910847266820) (lf 11953940565910847266820)) (lf 9003074085041038983332) (lf 6198790635077291409424))) (node (node (node (lf 4764803079) (lf 100065759117336) (lf 4764803079) (lf 4764803079)) (node (lf 1925291) (lf 1130533258775068692) (lf 1925291) (lf 1925291)) (node (lf 5436399631) (lf 140753461313646) (lf 5436399631) (lf 5436399631)) (lf 13798732086116386258998)) (node (node (lf 112711552835717) (lf 98966650126366) (lf 112711552835717) (lf 112711552835717)) (node (lf 9002857884217955877012) (lf 1130512371275055172) (lf 9002857884217955877012) (lf 9002857884217955877012)) (lf 16577650839) (lf 3244301)) (node (node (lf 7822230218758660702340) (lf 116559775957036) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 1466539) (lf 6125057697579801018376) (lf 1466539) (lf 1466539)) (lf 15101321375) (lf 3440987)) (node (node (lf 855771350710796430) (lf 139651667968076) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 126458200129735) (lf 107762206408726) (lf 126458200129735) (lf 126458200129735)) (lf 16040911047) (lf 6198817656675055681552))) (node (node (node (lf 13745036271623) (lf 7527028272577902870556) (lf 13745036271623) (lf 13745036271623)) (node (lf 1368207) (lf 1153059503383511062) (lf 1368207) (lf 1368207)) (node (lf 44535388905489) (lf 7674728341350577111096) (lf 44535388905489) (lf 44535388905489)) (lf 2105591)) (node (node (lf 711647915559436422) (lf 94569274638376) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 9076653869361651925158) (lf 1130533262801600592) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 15101141145) (lf 3473695)) (node (node (lf 100615985488019) (lf 9371900851529957670964) (lf 100615985488019) (lf 100615985488019)) (node (lf 12685058221) (lf 7674728314962298044424) (lf 12685058221) (lf 12685058221)) (lf 876645) (lf 3228009)) (node (node (lf 810742502202318980) (lf 16845438984) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 114912455614661) (lf 8560226081394077073430) (lf 114912455614661) (lf 114912455614661)) (lf 15638241449) (lf 98965710602256)))) (node (node (node (node (lf 1204359) (lf 116557896908816) (lf 1204359) (lf 1204359)) (node (lf 57728185999399) (lf 1130504670935449612) (lf 57728185999399) (lf 57728185999399)) (node (lf 630859) (lf 127555697705016) (lf 630859) (lf 630859)) (lf 130307430383788)) (node (node (lf 7379382255801213173892) (lf 100066027552796) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 12282405043) (lf 16509788278) (lf 12282405043) (lf 12282405043)) (lf 64327672045637) (lf 115457138711704186097745982)) (node (node (lf 1543675923) (lf 9371846801737359360040) (lf 1543675923) (lf 1543675923)) (node (lf 12416639157) (lf 5534689829625983565832) (lf 12416639157) (lf 12416639157)) (lf 1663131) (lf 3211577)) (node (node (lf 84122774184073) (lf 9371900852629469298742) (lf 84122774184073) (lf 84122774184073)) (node (lf 1441187619047702584) (lf 108861181181966) (lf 1441187619047702584) (lf 1441187619047702584)) (lf 7852564549) (lf 3342711))) (node (node (node (lf 11074084997) (lf 92369177608216) (lf 11074084997) (lf 11074084997)) (node (lf 15637749925) (lf 1130517865209397262) (lf 15637749925) (lf 15637749925)) (node (lf 130306155323589) (lf 140750776959046) (lf 130306155323589) (lf 130306155323589)) (lf 13724904574675183108148)) (node (node (lf 95117487743115) (lf 6346436652957855711262) (lf 95117487743115) (lf 95117487743115)) (node (lf 134702322573477) (lf 1130537658029604902) (lf 134702322573477) (lf 134702322573477)) (lf 47834326425623) (lf 3293443)) (node (node (lf 117108525670547) (lf 7379517379178834346028) (lf 117108525670547) (lf 117108525670547)) (node (lf 1007679) (lf 90169080578056) (lf 1007679) (lf 1007679)) (lf 6510338135) (lf 3211591)) (node (node (lf 10478164980977407000588) (lf 1572928) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 112713432342661) (lf 129752305074196) (lf 112713432342661) (lf 112713432342661)) (lf 7047274567) (lf 7822104113566684741648))) (node (node (node (lf 4765048839) (lf 112160387203096) (lf 4765048839) (lf 4765048839)) (node (lf 11611234469) (lf 1153059503249293332) (lf 11611234469) (lf 11611234469)) (node (lf 7449665551) (lf 6789149506826970382372) (lf 7449665551) (lf 7449665551)) (lf 16577880279)) (node (node (lf 7527046280383705464964) (lf 105563719991326) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 65424767508519) (lf 1130534361507938372) (lf 65424767508519) (lf 65424767508519)) (lf 15101255893) (lf 3277077)) (node (node (lf 30238650343447) (lf 1409068) (lf 30238650343447) (lf 30238650343447)) (node (lf 2056347) (lf 6789149491433807593480) (lf 2056347) (lf 2056347)) (lf 1843297) (lf 3408225)) (node (node (lf 8191210140077751713934) (lf 139652339056726) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 126458200121478) (lf 129752439291926) (lf 126458200121478) (lf 126458200121478)) (lf 15503777959) (lf 86871082516496))) (node (node (node (lf 40133852274697) (lf 92369446043676) (lf 40133852274697) (lf 40133852274697)) (node (lf 16040419471) (lf 12349300792) (lf 16040419471) (lf 16040419471)) (node (lf 123159329734856) (lf 8560226100085774745656) (lf 123159329734856) (lf 123159329734856)) (lf 2007273)) (node (node (lf 44531361898505) (lf 7822230227550390878248) (lf 44531361898505) (lf 44531361898505)) (node (lf 9076653868811560468630) (lf 1130533264412213352) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 778333) (lf 3195173)) (node (node (lf 118208171532423) (lf 139650057355316) (lf 118208171532423) (lf 118208171532423)) (node (lf 4362592287) (lf 7674737322161552801800) (lf 4362592287) (lf 4362592287)) (lf 1594336947366314084) (lf 3195245)) (node (node (lf 1026919682631049348) (lf 1130504670667014152) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 14027399367) (lf 101166076067876) (lf 14027399367) (lf 14027399367)) (lf 16040960235) (lf 7379517363785671557136)))) (node (node (node (node (lf 872488965) (lf 139647641436176) (lf 872488965) (lf 872488965)) (node (lf 57727112224777) (lf 1130531059214909452) (lf 57727112224777) (lf 57727112224777)) (node (lf 128656552321162) (lf 108864805060676) (lf 128656552321162) (lf 128656552321162)) (lf 17114718439)) (node (node (lf 7379454317793767399556) (lf 105563585773596) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 16308953267) (lf 1130494776941264932) (lf 16308953267) (lf 16308953267)) (lf 12544308438262509879316) (lf 9408965512754617893054)) (node (node (lf 12013723795) (lf 116559507521576) (lf 12013723795) (lf 12013723795)) (node (lf 12416639145) (lf 7674512142180183867400) (lf 12416639145) (lf 12416639145)) (lf 6510321741) (lf 3408193)) (node (node (lf 10268876937) (lf 139650191573046) (lf 10268876937) (lf 10268876937)) (node (lf 1441222253865320504) (lf 140747018862606) (lf 1441222253865320504) (lf 1441222253865320504)) (lf 16443580645) (lf 3416479))) (node (node (node (lf 13221601413) (lf 94568200896536) (lf 13221601413) (lf 13221601413)) (node (lf 12416524425) (lf 1130485979774369812) (lf 12416524425) (lf 12416524425)) (node (lf 8707854109071898132676) (lf 135253889826896) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 16443416757)) (node (node (lf 112711552835723) (lf 92369580261406) (lf 112711552835723) (lf 112711552835723)) (node (lf 134702591025317) (lf 1130517868027969592) (lf 134702591025317) (lf 134702591025317)) (lf 12617996332616565440534) (lf 3482023)) (node (node (lf 117108525703317) (lf 7822284272944942678060) (lf 117108525703317) (lf 117108525703317)) (node (lf 1548467) (lf 108860778528776) (lf 1548467) (lf 1548467)) (lf 778327) (lf 3391829)) (node (node (lf 846763051944411276) (lf 117661166649416) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 1026932878649892996) (lf 7674737328758622568468) (lf 1026932878649892996) (lf 1026932878649892996)) (lf 7986798663) (lf 5829873768000938803216))) (node (node (node (lf 13355786375) (lf 1245208) (lf 13355786375) (lf 13355786375)) (node (lf 15906218125) (lf 1130504671606538262) (lf 15906218125) (lf 15906218125)) (node (lf 12322920488879407022094) (lf 8707908128071660404772) (lf 12322920488879407022094) (lf 12322920488879407022094)) (lf 17114783927)) (node (node (lf 2080514063) (lf 116558836432926) (lf 2080514063) (lf 2080514063)) (node (lf 101717107957927) (lf 1130517868967493702) (lf 101717107957927) (lf 101717107957927)) (lf 15101255833) (lf 3375389)) (node (node (lf 84023517546404981246148614) (lf 7822239241346715402292) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 4362575917) (lf 9445480638052814864392) (lf 4362575917) (lf 4362575917)) (lf 12987084341976450695248) (lf 3514795)) (node (node (lf 10773348927599102173188) (lf 137998775836694) (lf 10773348927599102173188) (lf 10773348927599102173188)) (node (lf 40136939708425) (lf 7305658333195195957270) (lf 40136939708425) (lf 40136939708425)) (lf 1621353597059760168) (lf 92368640737296))) (node (node (node (lf 79791760605864921497911300) (lf 7895981168451274506268) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 1581229) (lf 13288824902) (lf 1581229) (lf 1581229)) (node (lf 123159329702032) (lf 8560181070686570725444) (lf 123159329702032) (lf 123159329702032)) (lf 1908921)) (node (node (lf 1225023080250834952) (lf 100066832859176) (lf 1225023080250834952) (lf 1225023080250834952)) (node (lf 31339772813337) (lf 1153059508886437992) (lf 31339772813337) (lf 31339772813337)) (lf 104576584825608356753915930) (lf 3326245)) (node (node (lf 7896026205551489900690) (lf 105565330604086) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 8523341855) (lf 8560226073697495678984) (lf 8523341855) (lf 8523341855)) (lf 1925351) (lf 3285391)) (node (node (lf 10847144912192706764806) (lf 1044920334828765192) (lf 10847144912192706764806) (lf 10847144912192706764806)) (node (lf 13490512009) (lf 135250937036836) (lf 13490512009) (lf 13490512009)) (lf 59930162339885) (lf 7379562399781945344016)))) (node (node (node (node (lf 1409392645) (lf 85772107743256) (lf 1409392645) (lf 1409392645)) (node (lf 92919941079177) (lf 1130538755796418572) (lf 92919941079177) (lf 92919941079177)) (node (lf 59928820162573) (lf 135253084520516) (lf 59928820162573) (lf 59928820162573)) (lf 16443662547)) (node (node (lf 7453250302387237781643) (lf 116558702215196) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 64325255864357) (lf 1130537657895387172) (lf 64325255864357) (lf 64325255864357)) (lf 14832803989) (lf 17249067201)) (node (node (lf 29139004497941) (lf 139649252048936) (lf 29139004497941) (lf 29139004497941)) (node (lf 12416622761) (lf 82472499068936) (lf 12416622761) (lf 12416622761)) (lf 6241755165) (lf 3547567)) (node (node (lf 237595) (lf 112163071557696) (lf 237595) (lf 237595)) (node (lf 46734412161093) (lf 7305586274501646270484) (lf 46734412161093) (lf 46734412161093)) (lf 15906676901) (lf 3441023))) (node (node (node (lf 1105927) (lf 7896017195049270280216) (lf 1105927) (lf 1105927)) (node (lf 1417387) (lf 1130504671472320532) (lf 1417387) (lf 1417387)) (node (lf 8707854107422429315212) (lf 135255500439656) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 69826975162455)) (node (node (lf 95118293082253) (lf 94568603549726) (lf 95118293082253) (lf 95118293082253)) (node (lf 6936804533563976614036) (lf 1130534360702631992) (lf 6936804533563976614036) (lf 6936804533563976614036)) (lf 14430134423) (lf 3227913)) (node (node (lf 117110136348821) (lf 9371810775139363586092) (lf 117110136348821) (lf 117110136348821)) (node (lf 1564851) (lf 130851011411976) (lf 1564851) (lf 1564851)) (lf 778271) (lf 3424599)) (node (node (lf 8117414155484147122316) (lf 7896161338824648720460) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 5839069255) (lf 8707908119275567382548) (lf 5839069255) (lf 5839069255)) (lf 16577798375) (lf 7822122127965194256400))) (node (node (node (lf 11208417415) (lf 86871887822876) (lf 11208417415) (lf 11208417415)) (node (lf 1400999) (lf 1130531059885998102) (lf 1400999) (lf 1400999)) (node (lf 6510223433) (lf 8707800042780114944038) (lf 6510223433) (lf 6510223433)) (lf 140204310192311)) (node (node (lf 9731956871) (lf 139648580960286) (lf 9731956871) (lf 9731956871)) (node (lf 100617327796375) (lf 1130537660177088582) (lf 100617327796375) (lf 100617327796375)) (lf 15101239449) (lf 3522845)) (node (node (lf 100615985504407) (lf 9371810779537410097204) (lf 100615985504407) (lf 100615985504407)) (node (lf 4094009373) (lf 8560117987306438590472) (lf 4094009373) (lf 4094009373)) (lf 15101305041) (lf 3309923)) (node (node (lf 125906229469349) (lf 1130481580922486792) (lf 125906229469349) (lf 125906229469349)) (node (lf 57729796874309) (lf 7674728322658879438870) (lf 57729796874309) (lf 57729796874309)) (lf 1621353596925313064) (lf 94567664025616))) (node (node (node (lf 84122371432583) (lf 6715425576528734748700) (lf 84122371432583) (lf 84122371432583)) (node (lf 1581201) (lf 15570526312) (lf 1581201) (lf 1581201)) (node (lf 7718215763) (lf 9445669822222513602628) (lf 7718215763) (lf 7718215763)) (lf 1007731)) (node (node (lf 114908697059465) (lf 105564391079976) (lf 114908697059465) (lf 114908697059465)) (node (lf 35737953542185) (lf 1130537662861443182) (lf 35737953542185) (lf 35737953542185)) (lf 2056413) (lf 3309863)) (node (node (lf 1253401) (lf 109963377180726) (lf 1253401) (lf 1253401)) (node (lf 17114341567) (lf 78074720927756) (lf 17114341567) (lf 17114341567)) (lf 1876069) (lf 3195253)) (node (node (lf 12282290311) (lf 1130537656016338952) (lf 12282290311) (lf 12282290311)) (node (lf 15638012101) (lf 114360350015526) (lf 15638012101) (lf 15638012101)) (lf 1639370194458083372) (lf 105562780467216))))))
set_option maxRecDepth 524288 in
private def p23204 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x371e6878511023304642444dc58b62366a3c8c0eb00ed1cfe27b873f0f221d1a6e1c2d9198937062c18d4a9b7f32e46a54d438d86350c2ec4daf832a36ba6b1c0611ac5126e24d85109b7b018426583cc9ab7012c6ad4dbb8b82015c1e54d8f841a01142dc8d8e9b7316f42f54db7847617aa3cac187054236ca3b7c7950edd36d62c784910c5d36ce10682cf0e1a17ba6d8c1971b5f00b40494d878b32361a6d6c5450ac5361e2518d869b5703240a14da98b2a01f26d3c49111dd36961668d889b47065c016808e9b1f17bc30d86491b1e1c026d0c65d05d5367e0c780929b3b14a40dc46d18f261b426cdc2cd03ed36363988d8d0c910aa615982a906a136662f685fa9b2f043c0ab4d638b820fd46b14d95886a10ac2884d938c9a15f26c8c3eb0bd5363e389878e8ebb1e543ae856e9b1b1d2c3c646b18d621ca23c2c7930f0934de34486128c1301142f7c5b91a6d01f62f7860880f701ec000807c9a5300741d34723848e0d42325cd290e45191e325856b0c8d362e2dc82d303ed361e01d8d869b1316ec0fb4d8787fe0ee26c2c19b046e02526c1c38b0a9a072a3b6c76d0e01357616682a10e1a35726c0c0070b4212841dc4d7f8946050a6bccd790ba935f628184369af716042ed4d798e961daa6bbcd150ec5332e0318cca9aeb16842508d1c8007010c0ab800300f135ce1698d5c8edb1c4c3b685d69ae316dc25983c29adf352c0238d6d8ed635ae03c86c18e961b026b4c19300a6024a176c5cb00ae0f32175c2eb067e0bb26b3c02b01f234f26b2c2cf041e07dc69185dc9ac713141e64d61800e05d26afc20d03ea34b403c4d5d8b62012c0fb4d5b821e060c16681f702ae1bf4369c7770da50b2602e83ca858b0b2419b82c49ab3068433e853306ee1a3437481c2998b018c6624d5789860f1a6aac56f0c861d743ca87869aa70d541ab892882f7246434d891e82ef05ec007817699e3195c6784d519aa2354c5fa8213181d354e10b821917dd354659d8b33042a2cba6a7c03503cd35361b785351a09210618182f505fe2102307c011016a327a305c60f0ae6182a6a5c5af0bb535262d281ee9a8f0e041724d45822205d26a1c7130ed93506010824b03a934fe08881469a7b026c0674ca9835232a4288412f825e34f216ac2d50f3e1c2e3c8870a9a7b14a40dd41bd834e06f269dc09b019934e63b2877f8f2a1dfa120c241002534de16781f69a6b013c1e147818eee1e02699c28f06a134c601d81429a5f17242be4d2d8eb61aea25fc119097e1222695c0770ddf1bbc694c7950d79349e2ec8d2583ea348e3ad87629a43003c00880e69a3f0f941ec89f28e731e4439c4d1d8802346e01883b89a3315f434186210a21345e00286ed0f261a9a68ac7930e59344e16788f29a1f1a0c6874d118b0a0f7c1d24d0f8c3e1442686c29d0b0e00940eb470d860e1be43c9870c9a1704440a14695881e145c21140d38a9a0e2c34a40d181a200240694c9b8706326a682cd050aa934260d08373029e070a683c5571a0b0e54681c7550eae1c6a0e5c1a90395052e2a2814a9a0314542a8414b8d021a841bf8694828b12e435a86e4812f0514005814a812b025c003809499ff00ec1da46ad8022003c2a580e68d57001435686aa8be317c420b4cf980c233e267ec6810c9a1a4c280862499f71e643a646d58f221b5267cc4cb0b960f3a67bc3890d2d33d62cc83b299e7161c0ea4cf1870a1a42677c5ab0bb933b614782e699d700ec0a3470f99b61c3a5e1c7930ec51a5e34086968e231ddc3884b8b808601140208ced19d62e2c1338bc299db01140238041171e099c5fe4ceb99d6011401f80f119ae2ffa675c0f1008233ac1338b9099d7173c01f8ce987de0f2a673c03d002510ce2ce843307653396217847299c733842ed47758f261dd2358c6b10f05338666d876499bf169401e83b699bb1d2c3944cdb8f2a1bba66cc2f31049335e26283ef079133561f88cd38b820f2a668c4c507de0f32089c11306a11bde01c82bd028d1ace35986f6813f06b404f4cbf84ca097c1a846eb814a029c43c46b98dd6155c35c87588dc332fc3704ccf8e9a155a666c5ef0c31332e2e783ca873314941cc4cbf8f361d3209ec13d025e004a3c4c1a7197d120624084a88d8f1e243634cbd834e32f239ac79b0e691c9e09387270d9f1ddc36747718f121dc2664c52308711c1e35c8706998f1e543914cc58b9e080a661c74d0e7b1e6c39e4cc18db21d3a381c7970e051d063ab87408d6b1ad439f4cbf8a5632f61b281bc991b14ac64646918d021a4265dc5db19731c8c3ca8764996f32cc2f78606996b15e42bd8618996715c42b9861899630bbc1a38272995f03140de4cad84162fda64ec36d19391ade35b86c901e532ae38b86d98f2e1b620e6c0e5039932a608c81ca8e0b1e5c3824ca788fa12e2652c28f194708fc1b3835099430da409a81ba993f06f40dc8369028d327614582d4993706a40af81ca993316841dc475b8f261be238ec6b90e391aa6354875b0add325e0888012992b06a40e64c938e2a32463cd86e08dd31e843ab86e88f331e6c3cc4c8f8ade1d8c3c9875a991b069c064839986d606f21cbc5310aad06ee0d381ba86530e6419483969917067c28c83590361156e0d0853506de070a2acc413086d13be2ad84ef0ab1322617d836d072d) (q (ReplayFast.packedGroup 6 0x103c22a4ed18e26154265ac5c519693b3e1bc831307353afe1c38ebe9d9b172c1e34ecb823e06c2764c13f03753b1e2928e029d8b13744e44ec38c821a320dac35b0a3602a409281b49d8332cc6dc4ebf8a8e038464a47418e821e8275ec5a303d13aee20b85109d7302fc0de4eb78072079a75ac14d0c760ba265ec52519793ace29281bc97af01841e44b518d921b9a590cbd716a2013c0268b2096a32f5c5a8804b164d2f5e0218045008e2f5a758c18f1a893abe2cd8ead805e07aa6f9c3f91be536462cc8d908e1f39ac14f870e9d5704440c88178992f016464b4ea98b7607d237bc6c10ed63832252c4a50ded2e2e03c8b8b00f53a9e02e8bc29c1712447054ea5803a1e5a751c5b10bb53a8614d81d69d3f12ac1e34e9d8d761d6c2204435806e10d41db4e9b806a07aa74cc6bb0eb607c616681f09cfb169473e4e978d8201da119c03904653a562a58c949c9f169401e8e4e9d2700e42d182bd03d9215622d88549d2300dc1da4e0787d2381a747c6c10ed6379a746c58300323a2e0c387968777169401e83ba9c271b047094e89803a01e2741c0631d053a1e2888e85822a1222741c3cf09b20f2a3c8c01700821e42740c4c507d2357a73fc22b056e07b273ec03d077139ee65c83a49cf3350c03b4e77884a10b4260c4c109761442367c6cf03ad39d60c080789ce7128c67f4de38b4a0fec6f14e718b320ff46f14df7807637da6f1c0371bc508ce119859b1cdf0ad40f64e6b853e39aa736c59307490fc62e083f09cd716440eb4ded8b2637b22f9c4130be539a614782e88e1f1c3c18346cf8d9e049a733c5b503e9399617582cd11e50b5e03182d69a5b16d402280ef00ee34b40fa43f187e20b22731c5c10bd5094612882d70ae207b465fc2a7197d094612882b103cd093e127835084b30ac412c4e6199760e9272fc027053a075a72ec40b005e08d46b44d9b8096366a72dc4c51be91ce639c87449cb339043b24e2d9c5a024272bc28f07020ba272ac5710795394e2b881ea9ca3166c0f546b38e561acc0eb425984b2079a727c20303da32940f54e4d8b4a07b2725c5a503d5392612981ea9c8f00bc0f34ce39a1a161c6714e4599b61d942eb4e4380aa088c0464e4199b6075a379c41908e51b3e36786f29c7f00c420180909c230b347084e3d826a38ee1b4852b0375359e01485870bb21d946638cdb074a075420c82491acd38e62c385da888316c410881f4887710ec27e84409c6f16ec0278e358eb607d26dfc5851b7e377a719c38305d1127e3b28cc708ba344224dc49f093538862c28e209c631554353874e99d704446754e2f851e0afa123c2470af938b6275808c9c57129c1dd4e298836344265accb50cc1389e36c8c8a9c4b0ce40de4e238b021752710c7291bbd1cb6025872c9c3f1d942ea4e1d998e1d942ee4e1b871638662a68c949c2f0b2c6ed4e158a4610da709c76b0bb938462c28dda9c1f04c408d4e0d8b06176a6efc0231bbd382e2c783a69c13054c1e14e0789460ee2702c5030ac5380e1b281ba9c030df40e34dff8522046a6fec295023537ee29581b88bbf142421c45dd8bbe15942ee4df98b06376a6fbc4a7193137d602b83c89be7015c6574df18a9a073a6f7c415013d32c61c08cb09bdb10741d24deb8b2a17aa6f4cde70b0a009c3b28cc7074d379e2c285d89bbf10746884ddd8bce19a433786250af9375e05680129b97151c64a4db78a4a0da40de4db3883a008c2c28cbb1a2136960298193011d363e29281b89adf16146a54d658b02175a6afc5cf079932be2e083cc993f14642aa42d784420b5a64ec5b11ac91e6e0228d5e8f2f0f746b74795834e327a3c9c5b11b951e2e0228db28ef7016c6ef4779805637723bbc0511bad1d862de8db68ebf0b3c6c74757808a1e523aac04f1b491a5622d86948363067c0d841c5834207123a5c52b195d06ce0cf81b2836b067c0da41af833e06ba38fc2f31939070e0d081c2838306840e041cd870e0732346c67d0d191a2e33e868a8d1f19f434746df8e3e1b7a365c71f0d951c4e3ab87548d871c4c36146af8e961aba398c74b0e611b263bc86c88d4f1e5c35347338f2e1cca3a1c79b0e851c263cd87088e931ddc3c540058f26001230ec77b0c3915be3b0856e8e8f1d7c2b744f78e9213da3a2c74709ed1d0e3a184f68d4f1d1427b40058d4e0012357c6af000937962bd86069b3b069c6ce4d89809e36226a0c58d1a81343610a8d0c99af018466b4cd180c233421ccc1a70731046e0d5811a8c4b1a0c31246938d021a4a0dbc1a7036d06e60d381b8837f069c0df45f38d0a17ca0e4c1a90391073e0d481ce838f06a40e34dbd8b9636f2069c68101a5378e21883b686830d1c1a082e69bc305640094ddf844603f40484ddd846e040c0464ddb8b62348c0fb4dd987ee0f2a6ebc23701fa02326eac4ab0791374e07e8d849ba300440654dcf80ae2f0e2e383ca85db0fdc26182ec8df316bc37c8bc31a9532961c08ca49b8b172430c47018e261c02396c20f1b891be637c872d03ee0f0c16584ab02f1373620a843c9af300c42008d688e5335e43944cf78a9233da6aec20f1ab9372e10785ef1a47348c2ed497d85a212cc4be42d784060b5c65f460f8a56183a6e4c61b0c921e2c3bb87690bad355e2e58d568927124c3a787378f2e1cda6e1c2211b85) (ReplayFast.packedGroup 6 0x32941c0868504013fae30b86151f711ade06b86b69fd3077415f4f7186b23dc27edc3890a9a3f6c0694fe799223f827cfcf9f0f453f9638a8fe3992214fa7f0c36f0a7d3f7e7c386e98dd2070a75acf871d6a070a7eeca93152a32927edc26b1929144e2898ca084871a1412183509fb30d9c0f18635058137860ae8de09faf01440484fb781923eda7eac3bf184538661c580d51c311b9e0f1863505891ade35b86e69fa706ac1488ca29f8b03947e24fd183c204e41624f0f82763c3a6f8c0d51be13f3e2a68c9a9f9b04b409d80129f9732ac1ca4fc9992607127e3c4911bd136ae0198daa9f8b038c0094fc3839632a40bc429385261892358c6b11c153f0600c818704321e5a7dfc2c1058600e40f54cfd852618cc67e4cf78caa33da7dec6671f493eee14880129f33180c0f185e50c6a3e627dccca3052615f27dbc52b037d3ed60968012848f091c1a84fb3806a39427d8ccab06513ebe14983509f2f3e5c16346f18ee21bc27d6cf551a110a9e649838e849f0d9c153824e9f5700440bc4fa988ea30e229fc0d70a7e07127d3c2a706a13e962a6838b0d2d3e8e09f81be9f43185c2be4f898a523e222f9c2430be53e7e38e83929f3b1c741ca4e49806a3922764c3691d913e6e0aa853b03853e661d685a6840315f432d820105cd3e5e1a3825c9f2b0ab412e4f93847e097232dc6510cb615f2719c28f1c653e461b481ba9d33029c2fb425180963a6210ec21d04a13d5e2d88f569e3314c478c4f3b80423cea16bc5cf05ad36fe1ec8dbe9b670f7c6d9460f8012183a7a7c6371e9d3c462d08f109f1f14bc6534f658b56388a7a3c5831e8d3d0e2c88f6482cb0e140b24f318a763cc2765c0191e8537b61ae8eca9717005c5c5467f804237b230ec67f0c3935760c18d5c8e330d7c38c4f878a823e1a761c3751d8539b60148e6c9ea708947a94ea9809e3aa2705c0271c153ac60298eb09d730dac75c4ec98a523b22703c03b1c0d096601a82589d0301847404d71809a35c2757c37d1b951d2e0d3874a839b06a40e64e2b8b4238aa725c03d1c9508d611a8eae9abf018c6af4d49807a35227c6c37d02c11c6628f87189f17147c1c98cab0e313e260dd81bd013604f27a7c28f027e3d3a7c3c3770d19351e0fd8d469d8714e47614f858a8a0e143494f8386ae0e3a788c3b30a563c4263dc51d18f53dc628f8f709f031a6c29985549e0b03047824f7f8cae0ba264fc52f193d05160a281c29efb0be41944b51838a2d4407a4f7b8a7605440e14f798aaa33ee67d868c9eef15341c5869289ef103c28d84f69eeb057c1c182e49ee714ac0de4f71814a06ca6c9c6531b2537c61c58df09edf015411180909edb00bc1168e7e8c2717b43094f6b8036161c3cb4441808a1102715c03b1c5536ee2018dba9ed300a42c983a69ecf171c30c4f658546075a72fc22b058535fe1668dda8d67164c0148e0b05461aca6b5c5770c0d0756014859303a91ea63d481871ad61bd23d4c5931cbd1e963d287a902421ee23d2c12502461e9254ec5851d4510be2c283a487cf0f9c2178cde95330c3c190817684b700d412d49f7807a39fa4f6c7810c5d27a64f48a9d153127a64f689e913ed2ae601d8d7e8d631ac46da4a999572085c54c4a9d84322a724f4c215043227a254ec9f704262a72779c18f0119096e2cf825b03d5398e2ca8e629cff095477944a78b4639fa0a4c4a702911b3e2c882a30d9d3d8e33b82c29b2317046c846c78b3608bc2f546bf8d8e1afa377c6ef1a190416082802b012134ae69581d49ec3337c7afc4e107753d7610480769eb7139c26b83c69eb315040e24f578b0208442ec4f5599260e4a6bfc1ab034e35fa7a9c5c31bd53d460d581ad0062004a7a7c30f0585314e01c8c529e9b16f430c4f4b8b3a10bc03e4f49808e0f0a0a4c2bd02913d1e2d685da8def1bdc03b4f458b3a0fec21783b69e773cec6a04f438086060403a4f4187aa352a79fc5c719d13cf621083e307493cee37a86c117153c3629a8f0c9e7312ac1658d97808606046cb4f3789860ba279ace370dd93cce1b783929c6b38d43764f3182a20702193c5cf00c6393a09bc13f026e0c9a38cc0a903651c2e38587189e5f14647654f2d82d205bc0094c53857a3c2a2fbc06d01ed17d62fb85f518a53cae1c1854b02e2072a794c51918f53c9e1c1815f038d05862a5816103953c961c1816d038d3c8e28c8c7b1e4333042aa4f1f88c614c478ec51918f63c6e66085569e33035c23181c50dc213ba78bc4ef01e63c5636587589e2701c407b4f118b4237dc1dc8f0f818a06fa786c1c519071b842aa4c7b86be028c0d94b7798f62ddc1eb8c82991f0f4c1f08b5a98a7323c2ec44bd897a14425a6cb4d18ae08446294f0b8b4607ba784c3891e0f19542a486929e0b04dc6ce4ef586d23bd2781c47d0e85197e0fd82ea82cb197c0b24f018a4a328277fc0c103713bf61928ee49df70d8418d839a9df336f46af82e682cb05941744ef786ee15043474ef5826a06da779c59f03d53bc608a8eef8c4212226d6c6a11b593bb61bd8eeb863a0e6a774c59f03d13b9e32b86929dcb0d941cd4ee381821e22770c1ff1a8d1d1e35787469dbf0dc43464edd88b6154205dc741097102be05d80af00253b6e14782c29db316741dc4ed78f321a3a76ac48302351cee36f873a9da7))) (q (ReplayFast.packedGroup 6 0xdfc83045918a8e0df40e541d9804a16440ec4105880e04126cfc053005a367a867c34906860b92866c0e908e51c363868d88a197040423b4f5d80363d727d9c2531c9534d61298fb28b7716ec69a50c997de2fec1048b32a18f00a40ec47818f0215a2862c2f905f620aa3d0c7a11dbd430e861880308ca201a861c46b08d226d267dc53319f5415e0079056a183242c417806f0fad42fe0d790bd9982154a69bc5b31a6d42ee0a7837318a142e61c3854d1c36072c0ac8fc48d230e2434850b783a62fca795c5c1078d1eee79587baa16b14643e0500b86ba06c27fcc30f1ff1147e28f900a9ed7085c7b5460f834e183a49ec3591279413618a904ca01b0d948064f4f86d23d3a7a1c0251e853cbe1ae8f2ea167006c5f946f9809e1be26eec5e31bb93be60308ef89daf14cc76b8554a1630b046fb82bea15f0d7c0d9493d86be24f2856c4eb09b60f3246dc5330a6a14bc46d50ab89420b0a7bdc36f1ef542a600680070195429e2e7857ca14b0f943e945a78c6a169a7cbcf970769169e0f185a6a14714cc6834ed186b2341a3d0ced10f4133ee67d85569daf3b5c3a6433f867e0cd416050a19a060ca284fc0110016033a84ec1150285426e20683ad0af940d60058291026240d27d1c3691f45383e2418e0e9f170d7c7c55099818e3e5c21d509786b206ca84ad02b1a79424e2cb859b058142462cc83b8934f14544d3508f9d8625d244cc5190a2e145444c4f97807a3e5a7bcc5331ef142361b48fbb1f9a0b0a35cc36d1a09070629a86b9038102f605e80129c1f0a447074ead8b3e3ab2641c535190607027d3c36f0729316628c88a18a2a228262ac59d07652c361ac835710f52c265868b09170603ac59c4b0981da03bc5844b9180ae00bc0484b7f8dc2070a586cb9116fe03c45864c518a6a320c0e14c4f85623e9a5a5c52f0aa92d1e5a58c51189e082c10b8b4698a32d2c10c820f168d313e5a48211189d2d2e5a58c51040e084c5a34c5198b208245af4b4b98aa31441068b4a9f2f0d9c01b803b1f2d422e2bc848891a7145c46950899f760d427b9c0c11ee5071629a836f0aae1b840e250879eaa0712842c5b51ab5270628b85151381420e29784b49f5700347d54f839fca3e0a840cd4f1d6e06da3d4c01d0f5141fe02c81748e17030c09981b685bb0e2c7f88f0702f10a661b6870a84df3ddc1b2900d071615340e582dd1c36034c0d38681053209ba073c009000e039a83ec62d1fed2e66017808c8bcb17942be462381ae2e6214cc1170c460a6281dd03b0db9417e295813320f941360ad905e9f6f00ac0ce4ee986d63eda75ecebd1dd2353c6a48eb720993dd67ba82671e4d41f606281b89a33172c68c507b88ce03da83cc4071b4541a626c84789fbf03548344541870207ec1bb85411a8e3f7c1734fb186023ec46f6470b85e61c2a1d5c527087e0eac21e50778b3e181234bc6570d2d41d6209851087570eac23b5073852e0b9a347c3710d1d41c623b8c38a02f0c0480b8deca0df1d9c2fd445d881e117422a506d82a20622835c31705cd3cc606b8f30a0d3053431d86111961419e2e0857c969f0e0c5a7506583f632c2831c3850cae418634f8692a04b409436d505f852a351a82ec36d1f0509be137835085ab0dd432082d51d85416e1bb853e83db166c0f6434184be0d02385c71f0e160e3a82cc35d0a3a04940d84f9b86da0e4a726c3731f3518c601e8e4c8c5b002c007808c8ad318c42b4862c9cbf397c1634fa18c2a3e8282bc007028541566859034a0a70b0c01c82c0a0a3003400380cea09f15041bb81c29eb30ddc7ac5049870e4122826c527087e1424254504b86d24112824d00301ca014c0e35047a06a00bc15f5045826a3a6c77a50438a02073a5abc20f16ad41061348cf0a07f091405a8deea07b0db41c7503b8d9217da81cc59b0b2e0b1281bc6d50dc93e7e0b68ee083cb04ec0f282c48d1f3e7c3475035857e408c0f550338b3e181a818c28f0c6a18cc10047238d0a1c8a817c16d02ce004a816c3730a7d3ebe3418faea05700cc01a82c496632cec598820b165d37c60a68df09e1f14ac1b48f0e9fd30da409d8fe8a0530d5c1ca50278dca409636a81889f6b3b241b481a70a5638f43a5860f1f6a3e427f7c3831fdd3a6e8118e9b057d3ad62a0837719221e6475a4ee7870a3b9a811c2bf0b460b0a810c06102f1407e160859f1f7d407634f8efaa037106c7364b5386fa32525a7c54b02e2073a5a3cb4f168e08545a94ffb9ff62ccc5fd8211181d40660ce84db02f9405e6558392a02b11e461c414588fa14ec0a250118a3a40425a8c37316a11d9e3b88766a02714741ac9011824206c2807c1631dc140361be839a9fbf18ec0a68fdea01702940d7464f8a0602cc04f4485890a193c3198292965b19040a98b2ca013301c1678c1496df0f545b750078396016464a5003811a400c01681b6a00b14040e5500380560232800c02b011d3ffe5628af70432280a374c53b06ee3b0c0aa86e89ffb3ff4109820d17d93ff65988207165d3fee7fd820f041a2cea7fdcc0104322cc2156c2ad06a13fe6147865705cd3fde02981789feb01541014ff3805a0b127f5c3891fd53fc632b8f769fdf19740b882e89f4714a47d14fed851e3f6465286831fd917fe13482e68bfb0a4416045678bfe159c2fe4fed851e) (q (ReplayFast.packedGroup 6 0x39f450684a3002e3a2c51e46f9944607cc8748a7100062adc2e284c70cca43a42d48205067a0d2c37c8e5f1a9209541298a49193a33bc0bf8445109533be1ee804700f21b043b58e0d1eae2bea64ec0170032281a524caff1d1a2922425c3dd10963834525ce370ec5212e5758a4b07f6061c42546f987ba43a42d481110322128c73e83fb193a2ba4575844f0b0628bc02c86f8993b0f7464e87631c1a111457f4c9d8eb6362422382cb088a05e402c8a34956f07cc51183dd008e43a42d48a71040a2adc64e8b031a4a383264ec5a50d06128431c82bd149a2e2e00c81871ada177255bc3dd008e1e4c2c0858313ae2bec13a8d4918a60a6c52381870f15288e0f9822d14e227ac0278a23094239f41e88665193a2802511d0e9045a0cf41a589ff0b06288c73e84a313c2397c150896a9447013c1e883fb0f2627d450084450b8a27f20a4c03d029107ce87485a90b4a08b453882050d0a14341a7850509fe288c4f589f31a32280416789d713f635943b1875b03e5288e55b8a2313ae2b6a511cab714e214142d284ff0d0a14341a78d19067a0d2c87983e91cfa128472f8d4904aa2aac5118c42956f000c4bf8581040a29c487485a9154a28fc5708ab70eca1dbc87485c515ba17b42fc84191ec12ade87485a91ac928fe3b686089447291c3ab8afa92ff018426283e90791211600b80f100ed000e11682050d060d14340834b05ca08bc00189ef15422aec52b85b1108a2b0c4bf8a231566379c51f8307156928fe2d880450ec61dac3ad8d150d8236241e181530ea9288e11689ef045e2aec4bf85b1008a0814342850d069e141427f85a521d234642e28ab5157e288c3b1876b0eb634543608d890786054c2228b8b156e378c5074a23845a27bc1178abb12fe081451186651581288e2d88e0c92ff0f8c1ee8ab3156a172c8744845845a000c4f78aa1008a295c1178abb040a0cf41a58d730dfe1d6c3608763108a25fc1e883e307ba2acc55a90f31a9242ac73e497f9e8e2b046298a3f003239d2422c22f00062aec550820514ae35cc3ad87630b6209546b28abc8ebf005c2c08f3c83df10841d24003845e08b41028003144621145548a5f008a16e430481850dfe1b044bf8acb003a01e41e890e50f160a6c67782751e1607bc57985711d3e1d7a677c007007229146ea8d5a92ff08bc554818504ea352414d878a908b000c511834b068a0b944eb8cef14aa2aac16881850b0225fc42283d107c62a8c68fc4e31cf933be2d68a23040a18243ad87631aca2c864eb8a8494cb2a9c5518aa507ce2aaa4bfc97f14bb01143c9497f94aa0b440c2897f09d621124ebc68513ad28de34286811ecd288e117822d13f227ac4f182051ae61d6c3b1804b0b6208b464e85d707a216142c189f113fe287e2508e7c93af09548194003845e0d2c1a282e5045a081434186810006275c1838a0093af1a0c34089d715620c1e2e5830693af011430385a90b962bd4532872d030a1bfc3ad86c10ec61d5456989d707a239f425184a121e91d561f18e888c0f011434286830d0243a42be857f0c0e1d541838d7f14c91d5634186810ea9181e34186810c0e1d561838af48c0f1a0c34083e315a60c1e2618660800708bc1a5834505ca08b410286830d020c1c874800321f243dc872866121ce12ac30383dd07c62b1a303c22d0c0e27ca001cb210eaa000c4fc89eb1c2227c2001c7550006287a3aac6830d02297c5328a5b14b2439c33084ab078635dc7a04003859a061400187550e5a2b62001c6830d021bf437f86d30d82000c03c84ab003a19845694a1f955229545528aa3030a16147524307845a2c8411782050b520c1c55489eb14aa2a9455883dd0b8a2ab450f86c10ed638343328aae943f06141ee8b8b00f2283400e8aa3088a378c55343078b5208b4590822f040a0c1c2e28af51402299457083dd0e5a061437f875b0d821d8c4ebcb8b00f2383450f80191606094c6298a4c860f08b4590822f040a19ec18382cd13c6275c52f8a5b14c60f742278a2321f61d943b1876b198e345436085bb0a6e11142258a5d020233bc52c803d1a3e28dc5c58a090136094c21880ce946f061c2518a369a3f0fec73e4cef87ba161400e83a7074a11f4388cca70a361cfa303c3d1045a08144fc89e307aa356c4f889e10acf128c73e4307840a16a40fb875b0ec61bf438886fb0ede15c4117822d0d0a159c87d82750c0e0c1c87f89f91aca27ea183c5a9045a081418389f91af627ea183c5710b5206143cd90fd060d159e2b8822d040a2b6452d89f315ba0614183829b19de27cc1e88d1f07c62b5c563803d1a923d141db824915b610642b350ff845a08140c283dd060e439414d8d48a1fb0a6c00a81eea1f7278c52f8a6307ba33ba87cca0115c20f5c56950f793d62a941eb8aa2a1eb29346ae8b02a1e7169470350f18b06175a877d0ef07b20f7c56350ef95ae0f5456450ed8b96132c33050eb898a2f5a72dc3f71cb543a634286830b4a15f2873c5af0b622a92872cad915960f5c4fc50e38b0a160c56850e180aa00bc10f8090a1bf1a6c76f4f418b0a3d0286ec365036d436e15086b0a1b317b412585fa8bbf149c2ef84a8a1af0ad46a750d58b62349a5f6cb31042e08445f650d386de14d46834feb8d023faa0e2c0d708c6071280ec38b203943466608c9ea0c3) (ReplayFast.packedGroup 6 0x2a940288a2d00fe00042828345069623de386819b15691c360e782f1041e0b3417287d101ae22c22ebc0af02fe0a6c02980550bae0f544f182f113da1c3419e834b11ee29624f6c33d06962a8c47bc19711ed1c36166820f0e19278e19e834b0336065c55988f79aea0b0a2ebca81069f02bc02a805107a20d341a2859b0ec209ca177cacb07a62b92057c00107a200bc04882ef0022024c19e834b1b62066c1a780af1d36079a1a7c001005e0f44286834d012234f4177c001005e0f441a5850b002635a46d8811a83e70bbc53a83d103e623dc000802f00ae024c19e834b0c6235d469241f385de32741e8800103e62b2c66f8e7d13ee0f9c577834f0b12128457943e78002143427f89f71f6610f21a7c1f3193a0bbc56585a507a243a42e38af107ce2bbc2f680010a0a13fc342850d069e346457a8e7d091616a4318829b09422bcc30d83078c5e1aa43be41f385de0f441f281f3060e086410885d719962a8a2ebc3bd00021a14286834f0a0a13fc01e8e4b0b4a18c48748cdf1cfa09244258d190536171c20c848b14ca2a845588aad094e366455787730c3627b22e2c0631e7d0c1e1de80010d0a14341a7850509fe0c1c72585a50c6243a466f8e7d0492212c68c829b0b52171c20c848b0b8a175c5748b0109422bfc30d862f0efa1d6c6b98cd714c5175e87485a90bae337c20c80011c9609243b287630ede1d6c6cc800113c627dc57349e38a0a13fc342850d069e169468c83e7188635cc66b8a608b8b299455685ed20de3592183c001159217145688307154633140318d5f05962f0c25584c3159e2b4c2d58dc8860f16c402285d70ec61d6c0fb82cb19ae0c1c52c82d315a517161de86850d06168c338884b0afa17145598aa30b5228fa0f9c2ef077a0f442c081dd000218c473e863703e523de1778c9d07a200044fc89f10c6239f447b85830c6e27fa47bc2ef13e2169487485c713fa141427f86850a1a0d3c68c8a0107a239f424590e90b520004318829b094227fc30d862f0efa1aa42f689f713f50bbe342834d0d060d1467c884b0afa171c177805d04e50bbe67783e319f2212c1e883df1ada27ac34186850afa171c4fe850509fe14341a78d19140227d42d4858500020d141a58cd70792278c17784ab05a623dc10789ef0ce227fc30d86490f0e1d742f689d713f535b6000834d0a1a0d2c285802f172207ac6b48db10236004c0578d3d81fa027a692cdb103360b0a67cccef07c60f442b7c5a30b3e16141a2834b1caa00fc030806300ae278c4f589fb13fe16c451b89fd0bda15bc500866b05ca0c1a2b7c61b05a615bc38081f899df2a0464ec59b00050c1e3418681060d2e2e6628f371abd2ade02181850ea9293665c8e0a948b2bcc5658af5148a292630d90da947b0074714484b8d0a1a0c85345f98ede17e2263c4c71095275673e84a321551e5e34286811b89000610d80008e731e5c00e83dd0b5e19ec0c389d51e821d943b18cc71a2a1abc2178f490a3611f424b840f0a6e1ce2513cf41144732e4357484b8d061a042e682e30cc11d163358ab08df30f5470546af8b0a0f8c6944001845600020f9c5810b062bec57583e715bd06963358af4800306940008a8083b7166c03d41a58b36178c03dc6850d0615f2001c6850d06419a000ca71000608b410281f300f627ac4f885b10b0a06944f981db000201244ef85d70b621d94663822d0d5e335c4fa46af845a08146d98d1113ba182620c84cb806a094c15ec0fb1a79076e11681a513e616c410286830d02076c3b1875b0bde07dc50082cb21d9076e2c285b1040a175a0d2c2051e82013c2d88d2480f707cc5388003029a081433d807b0b5e011c1ee8a75003a16147a087650ec61dac663875b1a2a34a41d283c30a3611f4207853703461d1435a84b90c1229b20d1c1a3034a1aba03dc1f314e2000c102807b15462b1c02281db0c121d6c3b182bd07ca335c56442bd8b6235ec0eec9d71599076e56386830d022b4c2e284cb0b9636f42bf866107a2385a03dca71000608142c283e300f6076c0ee8cc70eca176c75190e719f22ac20eec205000629c403d81db07c61614694848b057a1b043b585db1d4615ac55781dd21b628f215ec205000629c403d81db07c60af437c884b155e382c51e484b87c616143418681008a376c3aa82cb030e43b452042bd8b0a0f8c694848b040a000c538807b03b604440ee80451bb61d54165817f14f2131481041dd822200e4342850d069e141427f8aa5156236f468c84eb03be051a0edc3e30b0a0d141a5863b0b5a0b9c2ed87650ec6331c3ad8609154a2abc0308e0b147a1314755407b87c6161400e82050d0a1a0c2d1884b0b5a176c3b287630ed6331c3ad86c11a520e94304848b083218e40ee81db057a183451e8aab030e1d7c03c807b141a01040748d3d144d212e2d183e30b0a1a142868683069e141427f884b0afa34642d485db0eca1dac66386c11a521be424582bd0c71212e3328ae08df32ac45268045030e1d522e2c6850a1a0d3c28284ff15a6346456341f383e6288c1ee80470b4a29c410286830df2212c2e28aaf094218e415e8b8b1479171687485c5156216a42c18e0d0c361d943bf8a491cfa0fec553844704d6289a524c48b094618bc1508a3c90970ef487485d30ba22ab43328aaf0b06111455383fb1bc6)))) (q (q (ReplayFast.packedGroup 6 0x2bc05f8081120a0e841d1804d069e285c4ee80471e821dac24f8e96869f0004273404d800202bc6cf84e7141e285c0268a088103106c20e80bf00023a4c01c80cf077a02bc2068197069e020468581430c5a1abc5078a1d142e28242c7804d809a35fc222848f141a09c450d46af8002096c07c867b888e28ca040c41d0836000401c8081011a014424784e784b62a12247c447140902060008e93007202021a7c039000213fc75b8097028e3ae431640bf8002033c1de80af0ba20ad42cf8eb7143224342068199069e02fc04b43a7819e10dc1d34081867a13fc040908d015a06f2167cac100021a1434183450696166c2be85c30b7e0b9c5578b03059e23d2225c0cf086e290c0d183a78002244a0d1c00108361074523825b140d05ee20d8912819f1d74203872f074e033c0bd89ef041e27ac13389df04d2113c4fe417b8e5e0e9c10c82111542099c5148269089e2afa067c75d09ca0e9c273872f0b0616bc0678459015e000433d85db0eca1d8c6638d1502f63d240d185371566276400e86af074a123c246840f0e861d342a9891882f71d74272844b080e0e9c000833d068a1a04501839b02f623fa0d1c5af015e176c3b18d150eca331c3b58a75008e1b0433d870d003a068a225c75d080e139c3978583074e033c057867b0cce276c5698ac3089628047a0875f8eca1d8c3b58cc71a2a1b04386475d8e5e0e9c06780af00021d74485866708972b0c10c820f1402112c558475d8eba1cbc1d380af00020cf41a28681073629c43cb875f15291e5e10c820f13ce112c536475f82f623ea3aec3a70e5e000427485d714e202bc00089e70e23086448644e789ce2a22386c5af003a34a455b8f49074a11f429b840f0e21139e06784e68a1b011c00c818700f1139e3328a908897101c08490e0874f033c3358a90869f00bc15a81950c5a051a0eec0af0ba904162258742819f02bc3428681020a033c1a781dd159e19b433a90e31b8a14320eec0cf0cea0d3c08280af150e09a4538858503ba29b21a7c4e7019e041431d834f077a02bc0008505068a0d2c2858af10cea2aec38683a714be1334174897c8e1b2aec31d8345069627e43cb8aa90b930b9c1068d1289cf033c082863b069e00041a2834b080e19d42738af113f22aec3cb8aa905ce083416788f889cf041427386850d02371454344e7819e19b48718675080e02bc273850d9546077455944e794da07744f7844104221d6c3b18f4083bb013c3c940cf8e5e04142db80af00021a140ee8acf0b0a033c57c825b0b3e18143868a1a819f16142db80af00020d142ea87650ec6331c68a8d7114c60e9c4fe8f49003a1d7c25583a51436106401a810704a611d41448473019e353c06884e71dca0c247d541dd8d0a1a0465986190b9214343b185b7015e07742ea450d8a1a07762c2858103b914360578d151ae21d6c2db875d009e1e4c22081f90b7619042868001080e0e9c52b877582123612286c0010a1a13fc34089f113ae39244fd843f13ba10844e3475d815e00045518a55074e27ac4eb8e4915562834394875e8e7303a4272841908e90e9e01784071ad104161a783a70ae21cbc3ae85b70c7602bc0008681020a438c33c85d50eca331c2e88775160a2b5437c8a4e8ba300e47374105877a0d3c1d385710e5e1d7431d86110ba216dc05780010d0a189c749867111ee2b545278ac50b0a009c2ea87650ec6331c68a83a51ae21064533860500be2bf42108a21020a3ffc39c8a0291ef1a043bac68913a51d7639780af000219b433a89d7137216dc87185d50ec6101c48d875d0bda1dd410c876115811dd62f685b721c617543b189ff0ec3186c354475d957a08644fd472f869e2a021d3c6850d060e9c2be4613880e065c2eb43a7869e168c2cf857f0b6e02bc19e84ff0c262bbc5668afb0baa1d943b18cc71a2a1be46b8844f148e298451980390322044402c80130136286401183a7091606f46854613815e184c31ec4d91371184e2f685a30afe16dc31d834f015e184c579861b0c7a1a2457b86751576291401c87610eba1cba3b0cd71089e297c5188059032204447e28d448c7b1a044e946138bda16dc2ea87631a2a1dd4354861b0ec218f43094761936e3d2420389fe8e1b1064011872907490d3e202834f0e1a11ca1a7c1010002166c6dc82ef950e113c51241f38bc215f2057c2ef015e000431883d11cfa361c1a740af815e07cc53c89e707ae29d2386c0010a1a13fc4eb8d35087d10de000850d09fe10e412d8436869f0cf41a586371ec50bbe54080af05de0f744f342ef83e629e2057c1f307a2000401780af069e07b431882ef15b243bc2eb805500a6296c5528051145a14141a2834b00fe23da177c1f300020d3c318802f03da0bbc057805100a60154084870d07aa2a02386c3d10a0a0d141a58acb154628ac52c8d850e1a2aca1a7c0af00a207cc1e8834f13c627b4177859b0ec227dc1e98a2f089e2ba24fbca2b089e2b3a4f6c3e719bd0bbe87782ee93c70d3c0f989e30b3616948778ad893c707cc7b68adb015e0144516834f15ae00bc1e880010a1a13fc0f5824904a610f45098cdf083e03b404c90ef158e2b6401186690ec219cc0558ae115ba2b8c36285ed0eea34da1a7c34f00020f442ebc10901290d3e0f985d713c60d3c56c49e3815e014c0f98a5b00aa) (q (ReplayFast.packedGroup 6 0x76c22c8437015e1a14341804d08962b34577801d083a28640678af90b8e15f42d18afb02f62aac2d88211008a132c51980ef0ded05ee22580cf04d22be2067c44b159a076c1d08c9d15de05ec555884b0b462bec0318001198a173c026841d143200d4057825303ce0f3c14d84c50986395c15a80ce82f7112c0ed804d159a107450c83a1193a2bbc011801d08b210dc05782111a5a132c519404d83b6116421b834d074232740ed8459086e0774011801d03b6116421b8d110e56331c3618765069e161402680af02f63a8c555417b8b0a01341d08023015e212c2d18afb1e8e310c33584c703e62af2026c02303b6116421b80af04320d3c55e866b02f6310a011c023009a32744f9823504922b1c2cd81db08b210dc0578001069e392456d8a130b16106c0f787250ee21a143418d9915ba16f42be4023809a29e40ed8459086e008c176834f13f5033e06781a28897076c22c8437069d0bb60ed8459086e0bb41a6c34f15990bb601781db08b210dc0578001068a0d2c1fb82ed069a112c6b48cc5083a294c4bd8a6d05a62a42225c001150a096c50541dd869e2bba011c1dd150229d40178001068a0d2c0118cc5069b015c1fb82ed012635a40cd82e885b7066c049402383b6106c2c08a6d0b62076c05780230e523442011c0270046015c00083f71b622e440818a0683bb07740ed80af00021a1434189f913fa27c42c085c7083615f42d189ff069a277416d8e230eca1dfc2fc856d04a6353c14d862a85b70b6c4fc434d8b02377c66387650baa0b6e2d8826913d507760ed80af03ba27e44f885ab05b627741a68dde85b7076c22c8437099611244ef41dd85b607721a6ccc7069907760ee802f000207ac129802f000207ac124858103b602bc2258a11083e123e7b287671b31112e017800103d609242d5858103b602bc20d84419b321dbc1a6c7651c4507760ed8acb0836077216dc0570ae237620eec1db08b210dc05783f71369076e0268a7d03ba076c16d8ad9089627e216dc0010b3632744f984091b7204242478adc83b70774590804d015e1a1434182db158e2b642c5859b03b608cc3388a4115be382c390857d0b5216f42df8add15c217b43b041db809a0d342f081da869b02bc00086c7156a0d141a585bf0b862b842e48aa485b733bc0eec1dd14fa0b6c1a643a780a63bca1a6c04d14f20d3451b89fc869b0fcc6e78a8685b70774026800105b62b7448d821104d22a9216dc1dd14fa2c840578001069a19c451b8aff0b020b6c556821107de243216dccc505960b6c58085ad0c3617543b1878507de19242558d5e8747084402290d4869b077453e8b210b0228dc1f785d3015e00041a2834b157e08641a68cd117160b945318aad11e60b44303434d8b9e172c5568a5d1601077653e81dd0742139c2d580af00020d341f7871114e10d365908581015e387c4f88b210b0202bc0008cc703de27741d18e4883bb0e8427385ab16421604057800103ba1d943b18cc70eb619c41d3834d13e227fc0f78e0b13ba278412990d6869b2c843088cc70b0202bc1a6834504e6110455181ef003a2834304842e83bb2c842c081dc89cf0424203848f805e1844000834d068a43847eb82728897000416743a78b9e018c67443a387de15ba1d0c04d14f10b3e1f98109172107ce55b8a6082f716b42ea40cf8b0a382c3588cc70ad6387a05fc72903dd01361d086850d0201347a680bf02f6106c20e80cf086e0d3c50c84cb0cf505ee026817b04d607ca0bdc0cf086e0ef40578001136a1034017817b00a203f4716417b809a00043408cb31c92111c0bd8a0483e7111c518417b817e02bc2d78e20809b111406780bf086e02bc3428683069e2be420d804d15e2166c0f989b4809b02fc22280cf086e0d3c57c841b088e28d42e980cf077a02bc21b89b5081a01340bd8267157e083c556417b805e066c3bb40bf819e2b242228447159e09ac515404d809a29d2040cd150eb636242dd8641123d01360678437015e00043428683017e02042cd804d083607cc481404d8102013406780010cde047427f850b09522bac2488914810302fc0268027023a033c21b80af000213fc28580810b4612a40bd85af059e3f1c57542cf9c5232e46b7417b95ca2bcc20d84911221020605f80cf086e0004040817b15c9020605f80cf086e00040bd80bf0b16033c05780011c92285404081ee817f033c21b8685017e41dc57340bf809a033c21b83a3074e112c167834f017e2bba167c11d00020cf427f80a1083a06fc4888867092204940908af311da20b419082ce889701340678437074e02bc6df8f41149a1aba1d3c0010b4619bc2258dbf074e392450c43a78d0a0e9a225c68515de0e9e12a860c8747033c21b80af00020e9c00080af08b6138426e89088103331c3b28f40809b033c21b80af000202041d0804d083a0e9a026c3a10002112c04080cf086e02bc2478001009a174415a859f1d6e094c50c404d80023a4c35784e70c0a122c1d184e100990e8e1d189fb144e2bba1d1c0af0002096c4ee83a3142d1abe0008afb04b62872302c5850b1e2bca273c0bf015e0004247c41b074f138448143a394463702040c0810743033c53e41ef804607ba1a7c68520ed020622580cf086e0e9c20d841d010202fe000859b1c92166c34286051431020620e841b0002) (ReplayFast.packedGroup 6 0x12cc6c642658b1e07540eb86290be9095e1f0901a83ef16c402285870426006c12b81f704ca01e417b8e591d4509962c38d4284af16c42c382131a45093e12b82bc8393011474e88fe800b337c20a84250856106472582491cfa18c42518005049e337c21288ef1a3e07246118b37184a0f9448541c99cfa128466f8413082a109421585030a1218c42d28d5721d60a4c707857d19ce0f1402e81c902162c243d387d30f8e1f540a88bcb163e0f945e6424f99be1054212842b083239f472582490c62128c12780059af2383c673803f00ae01446118b8117522f245c7801f021e026407680ab000a1b12127ce7d0942337c2098415084a10a428785090916392c318829b0b4a0004477824f1aae0c9c87582931c1e15f467385a90b8e01741328b3b167a2d045a18b3f0b02186c183426584ca084461e8b93089230c2132cc0317fe11245c6424f80022cdc61282190422302c5fe8265049d23be73e84a119be104c2148509091618c414d85a511de19a46138c2b185a0a4c2c4861b0afa16a42de8c29060f17b418348ef99be104c31885a50b8215f424283c681ff03fc7eb48ed82220644262902100c235141c18e81072e20fe1878cec8437086c19342cf845a0b3a2e9c5ad21e10e5e251819119d50bbe76c843d07690126024839711de20fc1778a950ba6158486545d394da19b45388a89122229f402e83e513ce03f472d8da314a6357451d404991de20fc1778a950cda23dc33388ed14da29c45128a910b6201243b685ee872f0bbc41f88ef152a0e5c0008a6d14d629c4512858700921e4c4b0439791de20fc17788ed0ba6000448c823d152a29b4538839712c3199c548491980a223bc000833d069603f46d182bf14d629c451d829d12c1244653c83d914f90bbe1348ccb04ce0bba484c031076923b6000890911da2a6a484c001042a083c54b490585e63e6a481c27504f20242476c21504162a8241fca810ce62a52410c183107620840aa883e8cff00ec476464b8cfe192c42248ff808a3d7247dc1031b0923de00085870b062a7a47ac05505b523be33a8a9491db128c0a34869805a014c0c7808e8def01541118db0872f0d141a5863b05ce344a0d9c463072d06be1b783590a323f2c0d9412186021bda05ec121035d02c605880bc90cf02e46eb41f3978a2ccc0c08ba483df07cc0f7486580163582425c2ff06511d1e1868e56889b1134718468d8b2600a43a3432d81c23c9a082c5390cfa11f428a85510e9a1e6439e868d0d1612d41968104904b389c3a7439386aa0c041c947a999823e0236fc65d0dbd1e5e2a5844087430d641d0476f967230340c38baa8ecf111461b476184261ea23afc4ff0a0a158a3aec5310aa51d1628c85528e570de4395473f861233b22b4c5330ad11cee78a85528e5f0d7c808472b861239a22b7c56f17f11ca62f4840c8e4f035478b42ef85de29e2392c3d907ca2d92390c73f194d0a9e1538f7a8883038422047118d3a158a386cf6b17f1182628c86088def3dec6498f328dbf0c5c32f45ff866e17fa361c51906b2434a358d0bd20b119ee1bf867a8d5f038470d46a99f7a034a344c3dd16cd1a0e33986691eed19ee34f8efc8c0f181c7bd462f9a060e4a315c4f9095118361c58f068c13154c6608f2e8c0f1b842a946058706057c7344497a0b21cec24b45a386c2168a0b0c38b02c117e62958efe8b9b0a3c1c28f7e8b970f5c59d45c983f6197c334823c8b7f32ac0d845a3851e0c2416143e78db20f9a172c28f06120de4172458b86fa3baa2b7cb450412301a2b6cffd219115ae1c28ff88ad311a42ab44f78a66437a273c121217d131e1be8e94891f0e1c0b0444b89f206ea220c387192910de1f18b6e883b0e1c0e543e78e9e0ea6298855487430dc41c9434f8dbe13da1a6c49107510bb61f185850ebd0ade6ef83df0e5107ce091811f10d107be4778865024220920eec0551b5d076e0758074834b010407783e500ed033e02180ce83471d6c68a8e0903ed05ee023801b1a55033e00d8185042601e2057c4911c160a8439340818b1607ba026c4471729008e0878d16800300040118631067a0d2c02680cf07f62752026c0cf0102008c874804d0d0a1a0c2d28d2f000218c415b85a9053600f40578f4507f639f4245817b15f22bfc2c085d51a7215a20bdc02307f6337c20c803d1e8a0204874804d0b9a00042d48e4b049202bc0bd8c430b0211020bdc0af0002008c31882b7007a3d141fd867519be10640408e4b04921a040bd8b0515fa160c247417b8d1226ea040c02321d201342e18a80809b00040118631056e19ac33b8a81009a0fec05789b8809b0004011804d0c620a6c057868115d62a9c4f683e715da160c30d840107d20eec4fa8ad70916084431780810ef9033e01183e7077613844f6404d88b2008c02683e71ebd013622c89ed00470e8401185cf1d05008e02683a1193a008c0ed80af019e2b2c554801d0b16106c02283a50e421cac361817b00ee083455d867115e628dc57881a50b6a068a0d2ca3108922bc20d1cacb0b1609ac57885ed0d52186c0d2417b8742327401181db08b210dc07780f11462132c50b40cf809a008c0578581019e0e8c55140cf83b6013401180af147a331c3b28f57019e08645508e230b5a1d12067c0af004601340ed8e1d147901361d08c9d0046))) (q (q (ReplayFast.packedGroup 6 0x30fc5d88a8d152200f42d2822b1c9207ac5c28249003e084c1e88e7d19be127420c8251168608441ee8c2d000a13042148b9521d603ac04c8bd31d961afc055425187a2066c04985d70473015c61b83d91859084e01e822b003230fc1098211168610046e9819b012608be2eb8b95044b015c07e4213807a08ac2538c49003230fc1098b430802242a109c583008a349a0fac4151cf107b62d885ab180a076e1348c4483930864709850c824f013461b40f1842a338a03acccb180901066658c2c803303c45ca8bb1024e30dc00c8b431b76076a00ccbb101e2049c61b8b95003201040ed8a8d0b8219dc609820d042630145fb8063142501065d880f1172a049c61b801900ca111c61686771ac6304c0ce81c91061006607780190082081411c8225182630140e4807504a22f4c6b181db888e30b2093c3ff172a39c433b8b851826007c0f68b430392049c102822f044a2fdc14e81da824f166409341ed87fe166411d8d1d09c6175a0edcc05172a01047388b8503b61af435d8cdb0eb6075c2b281f4824f36e46c88c45089e30b2080c44f188903f66168447186d03c65d880f100b2014402d8bd3168630140c0810f00320e8c5fb8007045e07b414d8e51049239fc62183ff1b0239f466f858d1892122c20c8c450b12049c6cc87710d9903c60788bf7007a0ffc73e8cdf0942312420c848b045e39fc2c68e5103da310c6228249053616242f685fb0f021dca078cbb101e2099c60240f181fa2d0c1048101185a0fac6578ea707e212ac6228c370b6a03c407d8b85083e310c73182391826356c1f6c4c517a5040607e8b4304120fb461b8e71170a04046218f351a8104061fe810119c90fb6222826b18890e8e07e8b430412006c2cc800700b22f4c1ff8d871b020ee45d88c490916060408786ce81e303e461f80fd16860824078823918260e8c1e883db185a32bc7538d87098a12ac6228bb1210a2f4a1d1c0f9187e03f45a180f10472304c0e482090036011403c86bd0d76336c7358c4907462ec46fb83eb1c6e30b21d1c0f9187e03c411c8c1301fa2d0c00d80450412072403c86bd19b60a740eb85650f3507260c38d87176103c607c8c3f07fe03e461f80fd168608240e48599151a2a443e980f1170a00dc04d843507720edc009842b090614443568caf185a38dc3768d8709422ec47a18c4883930f441ed8c2d1d4e32bc6b18d870cee31142558bd31762421460940fd80a203f411d8e3e81f307245c2803701f60e8c5a1805107da0f4404882371aea369407c8a4518250fb602880fb006e082c2d885870bb21d943b18cdb0eb638dc61683ed0122023c11b8c131a1a366c52143a38b0e0f941d141c9948e2d0c1f280f10391291e02880fd080200c40488237182635d46d28da3148b31245e98d5d1761290e5d8818f17a5290633b8c12947f39ac51b46b38d6628de3378c48946b08645a14a3384d228c662283f7080e1d9c6164a2f88922e52516c21517ed28ae325876114532e143148bb08be3001c1e4409d813a109c2f84a27876e0ee4216842509321442512c5110982157427646f18016001c0bc458d8b7a1b1a20fc41f0b1a350437890d8944743447974a1b86b2341250cc04b143514761878a18864f1534193412186aa048210dc001043502f628e80bc8b170d842c5434d804e0d3239fc219156d10de1ef84368d3b16ac6b243a7805a0e9a008c00b002117361bc873e844f0c3c2e641dd844e07722c9c593218d076615181d88a1f1a7428745f38c0217ca1f9c3f31b9d28868038fc2943b011474e4a1b841e35fa50cc3812061285e62a8f9685330d5414c4a15861e3fb2509d0e91c9d0876000821c8c4b00046274297852e1892508c36f2051283e1bf869f1e0d283616c82728c5f18bc2aa4a0b8096399c6228d73187928266568c04940f1b643a781b28d870db42988d0681db0d641b785350d860e540768fc8940b0dc434d90a29407122475d4a01893212fa4ffc3bf17e10b1e1638671057d278618589e093fb402462649fb8a6a34224fcc71b0e2606ca4fbc3df1cc1125e23e849693eb139423949f397da2cc4600820917e91f5629d81510fa927c61ae901693db0dbc7c149eb9f8a386a4f1c45f100527860fd8cec90ab153c42a884c93bf277c5948bdb030e2e824efc9df162e06145da49df830606045ae49dd81ea3c542ab429385a20a4a4edcf550385276610f8ff493af0a3c18682c28d6f0e1c6e5453f8a7e118c35b49d588d613ba4ddc15118a126de1c380e1038d194e32986170d2126d61c388208e231514388497da0b61b840d9497b9e2a03d2488c3650a4a3acc48881ba92c31a7c7ed479d8a5e0f12353c52f0e9e0f12008c011001e4232221c67d08861114353879d0d1524667fb800b1b4924462c886291d5d23de1ac80a31f9642ba3e3c3010fa91a8634d83928d271a6c3e345bf8a8a1a841bf869287430d642df83a091df32442ad48218a8e372c64b81ca8fab0dbc81381c28f8f0dc47bc44978a3a049424b46c5853a2082318c5af0b0a0f542ea4629813600cc64b40f980a203e46d142018aee0c3c14785790ae208022e3ce4b1d5a10ea287c6571f09142601285d91bd21d940918e40885301741e44415986e2e540778b42878b14542aa43278d020e2c654430788fa14bc25b42bd8a6a2dfc2a942939ae2) (ReplayFast.packedGroup 6 0x8ec5a1402387a200f45a1804117ee00bc0118c2d00ae17048568092804700f45a1804117ee00bc2cd83d1000a307c1e98c371b7203fc01140418cee304c1e8803d168600846028005183e07441038041185a0f4c61b866f0bae184c62482c509c62ec414f8da68083001460f802900423014103803d1686015c6b18db10cde2f4c5d88c490306043c24886ce807b29040108c05008a001460f801d15162a3c106803d17ee013402086fb0dfe331c360873100f205fc0c3818517622f4c0888d63094a30b462485bb0b1e14dc1d28d29081e146c2468720809b00f45fb8005183e0f441eb8c2d0b821b1a020c041185a01346b18bd2809b0084602820d008a07c2020c021180a0834754403d804230141068045000a307c00e803d0ec22ec402086bd0d76331c66d81d51cd609240268c371892165c1248005183e39b420c875b00423014055807d188602045c2810720a233547548c2c815730147338c44809b001460f8e6d083200846028045003a192c12b8b85188600cc6d4824f188a34b45ca4041804230140228005183e00f4106801d00ca033c03b8bd301d2010461b8a2b082901060028c1f080a28fc37a8cdd0de639b201ec021180a08340028c1f003a0f5c6168d6317a619bc0c282cd0e1e3122011c101172900861338b9500420094020402180420fd4616402184ce1014093401b986e01346164005800a008c00d802108022d0a010c0050042008e6c38c3e8043008c0108c048047287400d83d100ca008c5fb88ff07f630dc07c84148047008c00285a504561742011c21100360f440028c1303ee2fdc01e8023170a094c6a48c531892160c50c8bd30c5202ac218810707763b2406840ab972a30dc22383e9185900f62d8801b07a2001435d86c10eb61dac3968e0d17a631240888e2b18a632340a44023808a0f4442283fb186d00860ed8021185a006c1fd876680430fa400dc005007637dc6248583007a008c01080ab168603ac5fb801b1cd6336c3b281431db2310c34e8c4502f6352c6168063178505ee1ee83e5185a171461b414389460012075c567000902ae01086f7000900860028df71892008c2c18c05094639f45fb8021143207dc5e98b43031e02aa010c005094639f45fb8c05004600f46fb8c4900422d0c1ee801b185a39ac47686ed17a61d6c3964021980a00142518e7d17ee00ec76c8c43004600f40cb80ab17a61cb437d8cdb1a8200845c28103012902ae01d811100a603ac0094021800a065c2518e7d17ee00ec76c8c4319fe008c01e8df7189235040108b85011e10c411c4021845a040c5fb8b85004239aa011c0050046159c5fb40239826008c0558221180903ae01d8cff0c1e342a055cc13004608dc5a180450b6202ac01e800500762a345488199094633fc76c8c43028603ac2188425085a04540888b85144a2f4c6a08f3b185a068c37640ab804600145468a91046e2d0c1ee83e5185a30dc0cc84a301d633fc08a8425085a2892011c0ab1686008c602817b07ba01020bdc03d1219008e0028199004602ac5a1800500762a3454884a319fe0ee42b8817b07ba0f946168c371cee0f320bdc0050076128c76c8c4319fe02ac5a180450b6200f45468a911056050c0758431084a10b408a8b85144a350461686ed034604445e94143968601142d8801b007a00146fb8c490b0630dc07c81f4804702ac5a1803d000a00ec0078023185a0174251867f01d633fc0a182b3186e10547b990a481d700ec251867f19fe050c1598431085a06f2011c00f008a16c400d803d000a37dc624858307ba20ac0118c3701d62e5402c8bd303461bb4750867e81d7113c622817b0fa603ac5c2843108e505ee074810702f62e14124824b1e96310a055c0051b5e0654028822e807b001410280ab182600645fb821704162d0c0ee8c04803316942e84005803230fc0028c13039200f4055c205043208541078b4317ee301401885a503d60154481403d815630b40e4803d17a6086c0028c13003230fc5d8821318923f046ae8b43180a00c41348f6f188a04243b34213839202ac61680051826006461f8bb11aea12845a18e7d07ba14343778bf6839302ac61680051826006461f8bb107a210040e48b42807b00146098019187e086c1098a2d0079086e00c8c3f0b0e160c5fb8a1f189100f60558c2d000a304c00c8c3f1762084c5fb8d0d0dea1b0401e8c491aea2d0c1ee850c807b00146098019187e2ec41098bf71a1a336c3b280ab185a00f47e08e0d16860f640188da5021230da109c0ab185a00146098019187e2ec47e08b43045a35e2055c0051826006461f8bb1151a0fa40558bf7043639f460284a1189235740f6d0eb17a502ae01e80051826006461f8bb10b0e343410a8e44807b006400fc1ed187d001600c8c3f03da2a340028c05003e2fdc01e821b043a30b402d8b95004b09a4080401f800a301411080251686006461f8217003d0096018840111e9007e00f86711891007e0028c050442006461f8bb11e861bb4368801f004a2d0c0188250804b0f4411083dd185a370c6628d5f1e722f4a00fcbb11e86336c3b280191c7230fa002c019187e2ec40028bf70416007c5a180450ce2312471a8f42804703e4026401f9762009401884011aea08dc6e9819b1af2024c47d8c49172a2f4c01f8b851e86026401140058032)) (q (ReplayFast.packedGroup 6 0x26d207fc5f1076903f60a9829881f30a3c7f740f1851e0c340b240eb80da0c0c0c640cf86c234ca05fc1fb062e0e041a08272815f14c438a871b0e6a1c4c22a84f30aa502ae277809f9e2a17da049cc7316fa0834631408190ce389404f407d840e17ba03cc5831f8101de2a3902f039501d628b856880c70d5c502405d8206091404f405b86d606f2025c04b1b15015e27c81ca808f0d545024041969a0104630820916f5010610b820b16a900f61b48f72806b118c61c402d8cca0b02013c4bf0a2100961958390804307847dd401f9c1a3384735401b85c20b7c1a84015848a004a002c005183e008461f801507a20f541ef83e3185a30dc5a1801b19960b3c504401b804230fc0028c1f002a0f5461683d100ea16143b68021187e001460f801507c62d0c1ef8c3707aa30b400d8bf7005e0fcc02b83d1003e13145e98a0b180a173c870821f13b2024c3a382791c8d007e0108c3f000a307c00a83e316860f5461683d11be9006e00d8c13002a0f440028c1f004230fc1ef8c3707aa30b403a83e31686015c6658109180a368c5d88d0d0dda1d6c6cd81ec8037008461f8005183e00541f18b4307be30dc1e88774802b008461f801b1c2600840028015005a00d42068c37183e2d0c00e801b187e06945ca805d003e011460285cf004d007e0108005002a00d45a1801f1826307c61f873f17a6007400d8c37034a2e5403c8845030e28a200fc021005a001400a8035081a30dc60f8b43003a006c61f801f008200943b2876b198e1b042178a3d1bbe01dc20c8c43170a03c420a4035800a307c00d8021187e161401a8c2d0b5e32ec00a8b43006a30b4023801b000a307c00e803d00ee008461f802d0e7210ba01ec021187e00d461685af000a307c00d8e8e806b0fbc01640298896072a013c04307da0f3a012c01b0042177461f40158036001460f8021187e16140128c43006a30dc20d801f0bb227dc6d98763002a009c0148b850eb62ec45fb810304a608b472383a7056a2f4c609872d032e390c6024025805a009401e8c45005a0fdc616844704d62e5201ec005183e3db45fb801b004230fc2d58035186e36cc5c28d67145d00d6203802c8037006c6218035007a2d0a01ac035180a08140108c3f151a2a4410c8217182602ac5fb403d8036310c016803d146100d60108035187d00f60108c3f04d2301401ac21104162d0c7b68bf6804b101c61b401b805a008461f8025180a0844105820f16862fdc609802f03360fdc2038777003500960168005183e008461f8585007a009400f8bf7042e2d0c02a819b0ef2101c5c282b7186d0096016803d000a307c0108c3f0b0a2a340128269188a16ac10e8035017e2e1201ec021187e304c5198a34804b016c0318b95004a30b2016c005183e008461f8585151a2a4401e8b43003a00b410282190422085c6098c0517ee007c03e8c370156310c2ea8765198e10bc0408419170a00d4129810720a20872055c59f04aa07a41588cbe80fb02ac6168021187e007c0028c1f003a161415b8631170a1d9403e8cc71c52310a055c021187e0864609801f042e2fdc1088c05040a001460f8585151a2a4416b8259056e2e12016c0ab005a30b40578005183e00f45a1801d004230fc3b2876b198e1b042178419019e2e140758c371c5206946218b951d4e31142d580f1800a307c0108c3f0b0a0104265824f0eaa2fdc0198509176103ae0678b85004230fc0028c1f007a2d0c00e8765198e10bc20c810708e5033e0108c3f000a307c01e8b43003a1d94663842f08321dac360802d185a377c3c88c37172a0b242e78c05008a433403b402d800a307c01e8b43003a008461f80471e821d943b58cc70d8210bc03b841901d2127c01640af982600f45a18005183e008461f80ab0ed61b0439f8bd3151e2a2c17690eb185902ae0028c1f004230fc2c28d4b0bb630b403ac021187e16c403a407d804230fc102821704b62fda020c045008630146e18bd2803f008400f403d804230fc01e8c05008230b403e8bf7044616bc02a8db1176202ac0788c12815700f46028223008230b40cd8dd30bae049a03ed0e1005e1dec03e404180ea00f60108c3f007a2fdc0178041040a083c60980ab185a015c16d40ab804230fc020820f182636146e9807d8212049a020c03d17ee01047b68c42808300f45fb8021187e16c40028c1f0b0a17643b28cc701022e140208c2d045a040c5c84041800a307c0108c3f0b62161452585d8807b008461f820b00821d9401e4041800a307c0148021187e082c6638cdb085e33cc20c82490082182c6214041804230fc1058005183e16140148cdb03ae33cc6638f69085e16c40328e290bea10841328c3708fe0a3430e81090d9603dc401403d800a2a7460f402d88e630da011c1931231008601e8b43008202ac5d8802d004206543bb8b95004636bc2eb8224804700f45a180ab176200b401081950eee2e5420483f901f9008603e8bf7004230146098207007a2d0c0558bb1005a008c020840b1ad239945e940ab8042301403e8bf70046001460f86771826081c359407d8cee00f45a18e5d17a601f45d8810f000a307c01380231826060c0578a3680fb00f45a18e5d17a6102c11a8023008200846028233032e304c1758095059a210c4798305050a25c2026c4631019008e0118041807a) (ReplayFast.packedGroup 6 0x14640d987530d921d6438e874f0db2322c1c3854b06b214640db80f909b6325406a826b072a0ca450280f519ee0db40c38848818f00d4063889f0a2a0ac2063c1b706ce06a41c3823f1f5e152c0b480350a9e03e462c81b30eb21c7414a8c9503c2031c12e826704d60bb41948cf70cb20bc435289fd111d05a601a8899056200d444c81b30e9a1cd42988463036e153c23a8169090a33dc7d0857f0c6a0a4c61a41b789b206da158c1c510bd0a7e1b689f0852712ac34386551c363e9400280d50c22186c22a8457082216dc6aa41b7806a06dc85a82930fee1f8c3de845f0a62155c3a786d920b23cbc3fd84d30f550a4e0db89e3006a06dc14990b50a6a155c3a786d9053e0d54869429f853e1ee2149c035036e0a4c85a85310aae1d3c36c829f9916134426d80b2852742d43dc87b70a62155c3ac871d05661eea0dbc4d1036d0a3628c88968483146428a8892836f118c2a78035049212ac23b8c390d4a1a1c32a8005036e106426d86730cda025c6188c351756160c2d6861b0c861e1c6638cdb069a076460c8e7d17e506de2a7803508ee30e43528655000a1a1c12484ab09b619cc3368675012e30c461a8c0d175616b430d82a10c861e1c66d877f03b236d45f98cdf183105be29987a082d31a9461c41638a9e430c80a413b8276058c1ea85ca82c730941f18b368277305c60d83dd1669030e15b80b7002502ce3d287bf0f5e047c3f2405b88b6201a01ac4db09a202cc02d8035191a153c23a85490d0e12ac32a800509b2278c5e58c390cda19cc33a8c351862303430d85ad0c861e1c3c7878d0e92331c38087310ed21cb45ff8ccb099a308c15880c905ae3062059c14d00b6153c0598c8d08ea030c26c84c513c621a414640c38a9e323423a80350caa001402d836b036e030c26c84c513c63a446d28c3917562ce46118c190cda19d41eb8c3514923032059c0350caa016c340836b034e153c306838b02d202cc0b78fa509b21314341867513c611dc27787590e3a058c4348293027609041a882ad065609a476c8b47047a0ad43e94293898a05c40b4867f0ffe09d404a82b5065243143f741638166058a146ccff18462ce460c84ef07ae1d343fb88ef0f95016e26880350caa1a1c1b5854f0956136402d84c5191a001423184711872308c33686730b6e30d4618861b0c861e1c3c68749198e1cc43b480c9183233fc74881b681930f547a086f907863d241028bab007e36c459c405b89b200d432a86870a9e12ac02d8ccb191a0014231847117fe30e45e582d30ce619d43238c31181a1e3c380872c80b7136401a805b01923a442a784d908e2118c32a829f1796306461180050cda19cc33a85b7186a30c4606861b07aa0a4a02dc5490caa016c2664035806a205c26883a506e214cc1d184d9006a32344078809100a0a343ac871d09b60e621d2c0350ffd0e8e0d38035191a136426882d70746153c2388a1509b61ecc4078809100a1fcc1cf846505f631fc33a8c6681f30c3c07c43a38a9e00d464684d909a20b5c3fc87f70ff60e7c23284710d4a31fa1ccc7b307261fa202dc4fb00b50cae1a38f9485db180c300857c856f0adc00942e18a2a203a16fc3710d4108d611a809285b725ec27742d786d63c4450b42c38cda19d416142ad80020ab215acb77086e1a2463a40b381660ad2167c5e10bc903de2778f1501ed0b262b88638856f09046f742b581863cb2159c3551209095e059825685630dac27d848700b606ec0618146834714d40d18556853f41a461c4035991a153c23a8034853b153c23486a51f510a562a58387192a072c0b48fc4851b1194680426f88b6202a132c00f000e051a12dc1ff196109666c9869084af030c00941198c42046212ac30f1cad092e1c3823f06d6092c01481991f8a37843278c94805305640948028806b1a9401a42518aea3792127c1990a0204a46fe424b86d61c2a0d2c52b0f12417c0d28e02847306cc370902c846f223444182f510d508d610c8b5684670dc41b6899282031494080422f9ba205d2116c06f20f508ae7488cff1b1d08967878369051e0c3c76d8f9f00223f34111cfc5207d0886050839d084504be7e98ca502f102d63c4874b025e02d48178198835f0bec7d640ed81da06ba062c7991f0e18ec648904f029a0bac0ff8eb5052a031210fc37f0d3e3baa10ec28f1ee905ee34f817a82cb3b1c65e8525034e1a042a2814b0b7e36b404e81651de2144210dc5251d6606ec019809b870601dc04d8dca822f045c02f817884270a3c18585408417145c76e42098d463b3a0fbc5a1076507d632e872a83e318dc2d141db86b2055429d89da810f0df42a581db098d020e043904d0106004a0f6c30113d9073e2a58f2d039d07a631d9060818b02d4062801283bb0ddc78c41db8c52072a0eac48702d204b46ff41d18a62114a0b1c36b036d056e0ad816310cd072622d8552834b04a405a8de10331068e7f1874c83370dbc7f2902883330e1c7e281c6832f03741c18529038e32540b3850310ce02040c740dd81ba3c920cac71b0e26064e23184ee824f049c70d418f827a3672093c0dd024d015e1be80571c0505ee2c5826e82cb15742928e03197a069c340814b013a126a0a4cef708923d620a1c4130af9049e06c813d0bf104261e383c90ae2001c1db410186d60e6405981bb0186))))) (q (q (q (ReplayFast.packedGroup 6 0x22ac03a801f018e02f44e785170a5e15543a786d900ea1c644a840bd8a2e02f44e7852f02de0d64682836d04f21fd205ec0bd02da037a0b7c2790f8905b628b852f0aaa1d346488f7b11c206a450a40df84f2204205ec0bd0a2e14bc2aa874f0db225b479788aa817b145c4b488a707d637b203ac01f0a2e031c0c68469139a05bc3208995018e007c05e818d03e208b403a87590e3a082c4e6851708d2018c1478369034e145c0b7863b05ae0c3c0b680de845b145c23489cd02de19044ca81a7142907c600f818d00ea1d6438e820b0e9e1b647b880c7139a145c234816f0c8218ec03180bd03e221d41ca886284170c1419441f1803e063406389cd0a2e11a40b7864103e226520b6c3831c66059c0b687230a3a0b0476d8015a0a60054156418d803e145c0c686930c82265400f85171f021d6438e8371205202f400f820b0a2e3e043ac871d0d2618ec1948305072a23920c6c20b003e063400f80c706e240a44a6420b803e145c06381f10416273434986410fe1082e28b89cd0d263e0432087590e3a0a0c194830511f107c62a7801f071a1a947ee80bc831b145c38d87131f01062e38d8713041502f600f85171f021d6438e82df12d502ee147830b1fd240bc6a3401f87fa007c14e87fc803f007c4e9406982a608b200fc3fd003e02f2033c6410175007e06389cd06ca069c2a7881308d209dc0c5837d0c163ea413d8475209230cc59c86750ce6199c336806900de019c6068c31000a30d40c385810c7e2eac3c9801f17fe2fcc12f82ad2101015e02b818c8317031c4e685170841015e0c5811d029a015a05ec3fd04ee14cc28b85550e9e02f423487c30db21c643ef40bd87fa108c13b83ed1152145c29985550e9a1e64761874f0db202941fc851f1e3a02f408e893303e225221f6c3ed0fbd108e06389cc8843095446e4415882a114220fc45b0c82041220ac4ad0e850fc61f4871884ab0ddc4dd416b86e20db44c341638cba0e040d38369061e0804147848504aa058c391857d02d6147481181e500260b0412282ac835f0dbc0d743a580da0b6a1c9c3590a3214d41b785550c5e0e94628426d86de0d5c0d7422d80da0bf40c540c7938a031c116854b0882016a063c8570a9e08b4063826d052b1a6430683a284db153c116854b0882204c211854b0882204c01a894f11521c6436e86c9072503ce17d905c818f215c063822d19ee184470d80d50a620a5410540c788b609b420a822d0a2e107c06383f106ae1b0c4cb40c78a2e2d3c06a83f1102a029c06380f2883f09b428b8063083d09b620a805b084105c60b886de819f033c13682e488431054116854f0842204c4d7842386ca09ec23a9049167201b448d4421882a204c20f88a91e3a14cc4e9441f882a00d44a7441b8dd62e1a20ac79704590ede36c83b68823104441a422d845a215a208c7191039102e2278c2e845b2374205853504590e4e74c827b123508b61c98035129e029c2348517045a18f2205c393102510260fd823c880b0e04699439387261a647848393080309fc05b43ff85f6265206fc8af11860e5406f43938726237206fc2df1175036e06d80df00250e4e29a820b072614d41e643938a6a082c1fe836f0e9a1d64648871d0ab60e4c0a682790cba0954814892687fb09fc4d743f99bda0fd638c8928879b1d3464883cc87e71cac04b422d8e7608b21f8c03512a10fb6277874f0db21c643e143eb8a620fa6660820a852b1d3439a8294879b34244ca43c3a17626521ddc2e9066e0e6a1dbc8910e3224d21d3c4690f610e960c1882482df1a6c0b741db86e6076a00fc215003d0a5622d82948573118c4f1405b88c6016a156c2b90559033e1bc80ce80ef0e0c03b43a3816e27421ccc0351399087e1b0821e872b0e044f04201870208021a6c53d08850cae1b789da85db0c5c2e441ef82fe07ba16bc53b0c0d09be231826e85a3118c3d642c988b6267a15bcbef1a92302201ac27700690ac61648678852b14c476942938a32139a11ac4f91af9024e049823516c6084462e41b7830a2c420b9cc0d167208345ff41138356044a0b4c517109d058e0ff81731b4103d628b89c481930a943838758816f26bc03ec69b13a500d64d780350d36274c01a86991e1100d601a87fd00fa13642a780f480fb134401a87fd019213640db8cf7090a3e8431a81e30caa1a041c48fd30d0e08fc1b382490956153c231847717e6058c30190991f2602dc1348013007e001453d8c3517fe186c2dc86430f0e1e3c66d870103b201f45d582a91819058e32a8687053609242558169000a30d460c861b0b261bb43c286430b5a19cc61840c78d921d4c0d94035806a031c26c8162806b00d4064c54f0d4900d634081b707123f4c0638035090a33dc7d084db06ce134433a80c90dce3f643018dab0655058e2a789e320e1032614d84ab0a9e134426c816308f2430c0b486670cda19d433984ef186a30640028c0d18621d3c30d85ad0db20a4c3be87830efe34543c28cdd0eca03243248c2305a213145e542939b6a322c3e041698766168450b40c789a2031a07ac46320e1031e2a780f5018e03b41ac81b702d20a4c3528a93142a0e541b8836d11990a4e242823f0a320d9c67b8fa103c60a4c301825d0142281c84b42938a3203b40d9874f0db23dc446841698a3227e207ac0c708c6) (q (ReplayFast.packedGroup 6 0x342c00080cf038d00fe01f84119c360fe613586a8811b1044046412f870e06a401a812e87eb118c3eb43eb8c6a18cc33183ea807f153c01f827b0d4900fe2a7803f04fe1a9201fc54f039e0a2418e803e839f09dc352403f8ce60e1c01f862d039e071c0cc80e50cda10420e7c09509b241f201fc387007e071c07282671f6a0fe201fc1cf070e0a241b0803f0cda407c1a382910de2045c7e283ad996e09ca01fc28906c2073c4e686f11f560eb41fa80e500c200fa1facfb507e90eb62a784ec807f0e1c64a850309f23eac37883d1082a15fc2ba85710ae632cc1d6909b0cc210fc22c80050142032c2778fb50e9a00fc02f87991ff60fb478b841f0b5a176c20d8763181638dc5fd441f984a113c61e441b8f26300c2278bfc882b1bc40f58d511235073e14481cf098e099c1fccffb07f110465cc8ff2836f060c0db43ff8bc23b042e1827287f321b43ec8f1f11cd0e9e00f816910aa0b262ab82c90e9d0b461d382d087eb3eec82a43ed8fa23b0c3ed43eb9f423e921e6c2451bdd075640a88ab1e3e25420e7c38703aa3c3c7e2903f039d094e2ba85710cc104fe7d1813f04a60b121dec519103d0a7614e88ac80370d84340801a803b16147a0801d1cf50e76465805711bd0b2636c82c883eb31440aa89948387070c684814d03ea26521c7c51910c10e1628c851510b90be628a89c883b7055415e407d88d6154a00dc22720c615ac03e85070035056e17c81da81130a3c1b481351dea056c044434f88c614d42a98fe70e990d36258844c86833b0c320879f0d6a067a191ccc11e510c2e0c289dc8613118c3e042c9882221320c9c1930ff90ab6728856c833f14640cf847d020a0d3425a425989f209645a94087818e14ac701808703790a9e0b38e0e853b265476188a4850b226c4ca88a5083e227a098c13105850a0e3208ec30e823e3a140c87d1d8621d2121c367064206a41c1828f0c0a3f64121865a84b319b471e90951de908b628c8a1a844314540d9420f89c22722106c4630eb9082e0d987f483c30dbc153411b866e046a0e4c1c903c2083c10c8b5483c331841068b7a839331c45b0821118b5065e0888d30811306740449046831b11b41d78438831713c425b408b811611b408541898aee185c12c417b826606e20b7c3850d2d059603f801282730a3c825412b825604e4009414b83c2004a09ec5371e0503ee0cf81b508fa0d3a07bc38103f60c5c32d907281bf037c17c8cd881bf209c17f883a81bb0da47c8812d10ce06f2052c0a5103102762df854502961a040d38525197a05946d6809d097901d61b2807481a340dc03440bb85ee037c6f6409f860225aa03ec3090cae0d0202bc53306ea190402b84f11ef101d634c8ece80cf146412a401f803e271202bcec302a6019a00fc0c70a2e007c34c805700fa027c03a8f770c7627347f8852f132a0bec0a9845b0aa61d343a787510e121cf439986d50e3e329c25c818912d6272427a847b023a0da406e409f803e015c03e807508461a647f8852f0a2e22a44ca81c906b20bec1b687590e3a0e3a03ac057018e273428b88dd08b60b5a02bc9af00ea007c063809f0d324034178837d0a2e273422d8323062614bc2a9899500ae1d440a986d50312047470190dd09f203ec64a40578d324034178851708b6204c48d855300da1d4436a8056813f007c03a845b018e273429788a9013e1a642c580f6813f22a406389cd0a5e145c1428813050211a42a980a5013e246a03ac01f017601d409e88cf018e26b40a886990a2e03444bb837305920af209ec8dd08b6007c29a83650d32145c2a98ecf0799034632b8cf101a2001203ac0bb135e031c4e6845b00e9034630880d080eb087c28b852f00ea154a07bc5170aa61d3c36c860907e9037e08f90248177031c46d801f01be116c2a783a30a2e154c3a986c904f6246c05d8e99129d037e06f801e81e70d8476740df8a9e09dc1d140dd8c6e05ba06cc3bf12e103460d0852f0a2e103c22d8553057a1d341978735082902f606e819701b23e240c7813d066e02e4433902f1da901960ff8d44803f0344063801f017a037c0bd89cd0a9a1104032894f01e62652032c05b0a9e11d432b8fa50c22145c5a5874f0e661d3439a852f129e204c20784510416029c1de83bf123603dc34a89b900ca0e74394417b818e02f428b89cd16961d346488f7b11b9037e13c80bd003e1a1c2a7847500b630e433a86730cda199c6068c31186a001418282fb0c3616b432287490ed2174a068c531031501d63a786d900e902f64d7801f01be02f40c6869f02f603a406884690a9e11d420d418d803e02f407480df0a2e0e64234852f0aa61d3439a86a90c2203a41cc852f1c32117206fc0bd01be108c467851708d214bc2a9874d19223cc206fc0e9003e11a42a7869f1f5102f64d780bb84fe204a03ac96b1e5e22a200fc01f01be11a427787590e3a01d41ff832880eb007c06f80c7139a11a427787590e3a082c28b82d7017a069c03a8381031a0a3c1b4872311c20ca4178891f0176091420280010a3a0b020f8c2450809063600f8075031a007c06f8469214213ba0c6c30112d905be29481bf044212a20b6c35706aa24aa06fc0c7003e01d428b89cf0a5e15543ac871d102a09f41948305123902f603a801f017a11a4277874f0db23dc445540bd80ea) (ReplayFast.packedGroup 6 0x204c46e8681071233f40a88a5104ea246c0368b1f012a3e640c48fa10be63ee2034c2770079019601e80c304f200d43408367002201a41478ca51526089c2b58065058501a601e801f04f23234008803d04ee0e6401a817704ea01a40a88bd50cea2f140638393060a21ba063c28d2176320c06b87ec80d30e3c5a587510eb21b5438e80c711921f2403488b2818f0ca464483051161030e01e82770a9e1a947ee854f007a09dc3528011018e030c255815102ee2f52063c011073a030e01e839904f200f2052ced71ef23c347ef8c50812706842aa874d19220ddc76b8f791eb20d3482740678a2a214201ec0cf0022019c01e869911ba024c05b8ec91c763c2408e8857135e27344e4836f0faa05440a2830505f618ec48d83951329024e01e80670d320da4776403d90ae030c03380c71c7604b476480a51e1e0da40d3803d019a0f0a01ec0110a9e0e04147830f0e46147401e82c1048a004c0ff8ee10ad620fc0a68eb10d4a18ec32d8669012635640ef891e819b14d428a89a7129209b44c640c790ae029403380c3139a3b8c40980c705f23d3c2708995137227ec37089d4818f095485d89d30037006c4ca40c380ce0294268816305f20f0a033c01100ce1a6446e80c3016e3c2442b88a9129e26bc4e685191ef60b5c371845f0db226e4397820e81870d84776406790ae019c05288a9072626ba052c01111b9019e008821f00ce0ef442c882312fa09fc3d840678022087c05288dd139a22a403389d2814b087c4e9801111ba0ddc29a88a9129e070c37186d90e5e13444e4408d81a227ea01fc5590c310056690907e8023005400880cf04f20e1c13b80b70d023f4c0d4823f06ce3ebc0308a15006a023401f89ea811b0e1c0d4823f06ce3ebc13b8699016e1a042a680d31fd63ddc7e9860303c619a424485a71b2a097200ac08d0029028e1918744802b004434c8fdb0022005405b885710263b2413d894f1152246c79480a308c640ea00ac015011b0074008403d851e101400082c0803b09fc35780b6802b033c00a80e51f6a14c400e40158022005400886990b15007645489c91026215c4a780a308c60a4a00ace1b016d00462a78387003a18dc00a81a9142a030c063801f04ea09e4168803d01ca099c23a8207011a02947d1801104ad02960988173170620b405287a6807b005400e8279040e007400a8637027e00540618279073214bc00f82d104ea031c0d48a15070e153c01e8e1b038e32542ab84750de241f47d585050e9a033465187991612045c0b983ec826334ec0a086f1006e072c280862a818700540d48a1506ce08fc00e8637070e00fc06180e301ca3f1484481311529030e13c854f1c36073c0c6403f8a4e0ec40a0848109521bc4802403d8a32145c40d4015802a007476480c2802b005401f803c8197102c623403f803a13441c3863701c20c3c0b4827d0cea19dc270891b136e35a401f403d802a1abc1c3801d0c6e005407080cb04fa138401e816f1d820ffc139820300be26da065c52701960ec40a084a90a02110201ec01d09c2005413e84d101c218dc1c38169007a35a44db403d870e007431b801501c213440b484e104fa09fc2a786a50cf2094c6ab81eb058a128c6a8813b007905a629383b102821bc482184a8807b00f448340f99e4206c2065c0e1051e0a9c7cf82710025005600a80c7003e0b444e6852f01f23b2400e4015803a3b2400e854f002a063420886a4802b00742a78361063a09ec81a81691f8a386c00e854f063a05a4268863704f60d8481a8fc5002a0e1c5a981990a063eac0bc80cb00be0eac80f83470759081e33a818c83b31a940c6c4e1025d04c6148813082d318dc1d881412056138423b85de802b0d841c381a9051e3e7c2d180150581059e27082b880c318d403040f9803e05a4164401d803a033e00f8856818714c41d3406187d63e84069404f8c66091a01fc38703522d146208211042e301c5fc825f0c4900f6479890f00ae20aa00ec03f1fb600fc0d4854f003a285414780f9061e08047cf803d019e0f3c617804f01c226dc220816709f2140c05883cd205e0634276404f859604bc1e88289040a07ec1ca85e9180e1994620804f1bf2312a01ec28f070e06a41b4822500431c8c28e401d807e162c00e82f10042110401e852d18b215543ac871d065226ba010c01d063e00fc2c5812f05120f4418f8a95070e06a4124823f19463f4c01a862505520aac5fc8bb31896076437686f50eb633747058c21075e3f140cc80c320fa018408b856f185e3aa4603401d807e008413e8205083204bc1e885e91882204c2318c3907f6101c1f78c21168a0074617412f8a9e11dc15c8c38804300fc2c58021007a040e6468288804300fc60a8a9505360e1c0d48c59020608fc13c8399194600d4297821901aa038c0728267025e00846038bd517f20b3410387d1104e0fd41854219870e071c83e86f11a16045c5a28bb3180e09cc0c3878b196a0012081c03f18b230542c5854f051226dc22087970de2342c296855509da1d3c23686d9082a040c6208e51042b19bc1624103842a08645fc8b450206171a20ac86d122a24f4808882e84e302c41e6416f868e0ce48498fbe807f153c01f828f061e3e7c7da80cf0d4a153470d856b04e205ba067c30f051e0e1c0d483610e4614742d190530582))) (q (ReplayFast.packedGroup 6 0x140c0ae815910ce02040bd8012807301e402e803912c224dc027805d101a3c7c44f407980ba00e40278fcf101a227c4a3851911ee0db44c5405d89b600e41c5854d009e017403f89cd0a5e1e743a6874f0e7a1b6482c8079011101fe02e88950a2a00e41c5854d009e072c4e6814d0121017602e89cd0a5e1e743a786d900fe416479180838036249a03fc9cd0f3a1d6438e807f056600e47e7888e80ff27343ce87590e3a00e400d887320520db47e7887e80f3072c0a6807e80bb013c408879d0e9e1b6400d87c320b21f9a01cc05d007201e478f894680f300e4027880c80bb227c01cc04f0a2a00e403c805d20b21b643a7879d139a3e340d987fc80bb020c29980ad011202a40af8f2700ba18ec4e685330f3a330c0cf40ad80363e343f18f1f124502a600d80a9015a3c7c49240ad8a66006c7918341124102a605c88108113006c3f18f231245020e00d80830db21d3c28a80891f1a06cc40040898036020c36c874f0f3a273203cc0390a2a013c054815f011214cc0569059024a1b5c36c83a10f321d3c17f84f70aae18ec03c83f48113145400d808301121b6438b874f03661e744e6884b02e21f6a054c515015202b43d49058815b0dc428a801b019223dc49340a98a2a006c04186d90e2e1d3c04482b30415022600d87eb1e3e24aa041d0590fd631ec4954079862a197a031c9f9056500e624789cd0a2a123c29885550e9a1e6414e8039112e1454298855502be3c9c23e874d0e7a1e64456805d0c761a2c841844502090176188826705d500e643c801b009e017429885550eb21c7401c8371205100e64258f2701c6057c438904d01060c540cc819d00720bb202ec873111202b4031404f8d5e013c00d848f00ba26dc070832d029a05740ac807904fe146400d8089016202a44c489bf128a268c11980d88153146405489a901e2266a054c51901ca327c3a6874f0f321b647619097126202a44c140e59296263c4e1836d01b30bcc7c540b192ae259c4b2896306ea190422d8cfa8113146429880b1021611642ab874d0eb21e6438e808906b2281406c8966811326a4044897481b30acc023898e80f32204451888b113a0a2c16a82f304fe224a027c27f009e26dc0ac815d029a123c298832d01c2017428a807901ca03ec06c812f07d24162097c01b07e2249206cc79d01b21d3c1b8836d076d03ee0b580d986b2145468240798a62145400d80b10116042c13e84590aae01e43a78ed10db20dc41b6905912b1013e13f89b702b20574247832d01c2017428a80d90a62006c058810b04fa1164027855681e314bc22d85510e9a0cb43cc908e81cb03944d88533003603c4247899d127206d422d8f1a81e3123c4ad40e59362006c072867d0a5e26dc196814d050625cc07d892c81cb14bc196834112a9036614288aa8193006c3f340b98a5e1fac1a087e081230c242978090815b118c3dc40918aa21d3439e807f83d23e3a03cc53100f2333c3cc873d00fd022676189aa80f3006c4af890112f224fc145812506b6074c17a80c91a01013e44a874d0eb21e6438e807906ae22ac1b88391009e08da03fc9ab1d8603641834079850221da032c74d0f32013e76189948057144c62c401b807a138c03288dd007a006c01080f10056273417c836f03e9008609a8369034e0a3c1c0802113ad00ae01e806500360c8409a8369005609fc77a84db011202b405c827d208a0a447dd807f033a01e447e402b807a006c289802b09b6273407283890d020c8409a8369034e0a3c10089d72046013a015c03d0036019407889cd012200ac144409184f602443ce89a481231d346488e4d1362084c4ca402b864204d486e8e3d20a2427c09c9019005613ac04840e58a6a15543a68c911c9a2652066c3571a9901c628a89488037253c00d806511b9006e4548c590036204c13f835f1a9a26ba00dc01b10f6006c066853518b215543a6803d064203b403880f1139a0394147812f07023ad449f412f851e0dec75a895281cb14d42aa874d1922393449a80cb8cfa024a038c0cd01da006c62c893b0a6a15543a68c9101da032c4e68e4d007a09ec23180d719060b6c0a6822711c613ac038892e80370394066853518b215543ac871d14223c8c3a68c9101e2273444a8e4d003504ae4ca90410ad503c626d803c819700f450780f10195045e4be895081cb033478f8c5901a325f445540cd819a019478f885e819b019445f40cb847224b2063c4630345030e147900f010a04aa03cc17d00f2017c1564085835a07c203ccd511ff6017c0be82030016394a032c0c304fa00f4061805d0642110428289b7065a1abc1c380e100ca06a40bf854f09d6064487586a5168a30bc03c866f01961c3462040799766305462580c700f200143348c4080bb26dc220850301c2021402e8de081972e5c15d82af06a23a6c085826319ae032a063cbb3182a312c162861b0eae392c6038c21198a436c1eb8c2e8187030c0638e1a80c318cc03040c787f2030e01e80650a9e13ac352812e80d314543ce847d0925019601e831b043a00f480e803d06360e1c77d827f00ca09646504065807a3e342718c5900d201944ca406984fe0752032c9cd0c820dd47bc403d90ae004601e80650d3201a413c8011142a141c77380b6802300f400f8011006a05dc0328699007a01a40088399016e) (q (ReplayFast.packedGroup 6 0x22a41468087129e0e642a9874d192239340954087803a204c34c8f090152273203ec0750d3201f42c588dc80fb09dc00e8075102600f434c894f09c6272429a837b1dfa22a463d86d90e9e01f203ac96b00a301d402880b680db048c44f405184f602ec1b2801d1026031442b801f0536246c036805111ba323482490810162253a028c05104ee253a028c01d1026118c05d8365018a215c48d801d102614d403680510626265406b8b5080a30a6c42b801f0a560924043891b03a60c0c00e881300da2d2480180510c45031634c80bb06f63bf203ec07d09d626e205dc01d102622a428c8277129e3ca436c874f041902c60e98b2e815314bc051408b814214fa043cd4f1d6e06fa03ac0750d32153c043885701163ddc14a8ff10c76273405480fd132902a603a89ae811701d40438857019e0074409829b0d32237429a8f09139a05444d7808d011607b428c811d129e3ba4454408381062652043c0750152007434c80d30c223ddc31d8ff1102626544d78463010d02a603a88dd003a204c27182f9011b0d3c4d7407592c2237403a80a9132a09ec507867b139a02e442b808d123501d603a80a9941e1a644e680b1017622a442b80a9132902ee1bf831319e2195c2ff8ece8163283c4e680b91152146423180bb0161030e0298174817714bc35840b9803a204a057c46911a1021e14c8df105e602bc04340ad878e3b342bc82b0810f0d5481e401d84fe007434c854f07463c244e6401d84fe0072041c37303b5007605b8083003a00f44b5401d81060e2434c801d132a33c432b83190c2a25ac2b58e5719fa14746978679032240e200ec6af11ba007428c837302aa02b415e40838106007434c88571e5e047c05486db0daa26547f8827d11ba246c181906c8107007428c86990a5e021c4ca8cf11dce195c18c86150a02138c4e4849720b2189c36c82970cf21d3c16780830aa5021e35788dd003a146414d8e4d0dc61b6480584e3010d007600e88a88153146405440b189c62722056c4eb010502a60a980ba814f21ec44381d310dd022e4d787c712d5007600e852f07fa23740458857007a05447bd896b0dca0c0435a87d502462724270808313720b5c1df818a81171a642008653095609e44a780a90182417c71e85f912d604a406d827d0116246c0f389b9078e029a054c6990802194c2a789c508b613ac255846f13720f1c7ea40a783a627fa052c08910ad0246067808984f2004a043c9c9024a25aa041c45f137101fe18680c280fb145403e406986ca021a02ec57501ed00460bf8010803f05fc00f403987f6289a012c4d11399004e2718013128e017428a8013004a00e433d8089022e1f7201cc01300ba020c43c835d0071017602e8013939213ac00940398a2a0494048401389b6022405380250cf60d9428a8013003627343ce874d19221e6405480391c9a01a44de898104f60ddc8278f872102243405284b303a6357c5f84069804a0c9433d851500d2204c3ce874d192239343a986c90036153c235839f04f60d94840807f015a11e485b8912815b0dec3c480a1018a3c4c48f407f930a23e403f87888153236c4e688c5019625b2053c0250a2a022400980a706b602a450780ad10be03443e040ad8a2a049404888dc8153029c4e6879d0e9e1b6482c88a8814f022426d801b139a14bc4428f230fcd024629a80f8811309fc01240698f3a1d3c39b847d003601a424a82a105460ada012c025135d020628b81c4804b13ac0408089004a250423285170036354c8694025810200944a1408981020172032c53300c902062718039004a2704066407f81423c4a012c9af09c601fc009802500e202043a68c911fc22302038c0710389020611088bc804b01fc01287dc80ff00e40cd84e3004a203401c8515019901961b8862e8073004c46e4025935e00e40128f7306720d4c2fc812920be030478280db00ca116417c90d2804b004c46080391e0a3dcc19c83530bf204a408e905f0182004c06d806504fa116400d88c711ae22e42988d0103a60bfc3a787590e0a1c7401282a480cb37bc0b2810a80bb004c45f403980720174032889500bb00e402e807f01da204a03fc013117e3c7c3e6405d80ba01fa032c93b1e3e1ff202ec87903361f0201cc4e30072090400988cf0a6a15543a786d900ca013c02e4065912a00e601c80650072004c1c2807f07521d3c3ac86d90e3a4164425827d116901fe009885e80f332443cc814880cb14d41b7822d11420dbc29a83550aaa18bc3ac82ff0e3a019201cc013007214641ac8d4d00362312032c36f04fa40a4431405d80362572027d059134900e600d88848027138c4e480390026058435789cd0a5e145403c8d83029a386c02d85510e9a1cf47c7863b04d63e92009c9c900fe01740098039091e27342998515009e016c0328550809f326c0af8319009e13e40998fb7037101fe01c8079a0be01e40ac82231bc101e61c38199039604a4014850102350176247805d00f2004c4e6852f0a2a09bc2a8874d0e9e1c0c03f89b3102e254c4e3827b06b6029c207891f03a6093419883330279017602e848f1399017603c80130a5e09bc02e881712a6271c79380a70e4d01fe00d896e80f300e403c81a5136501e6298905f009e017628a801b02da1ae44cc404f9936057c1274013807211044db80e109f2) (ReplayFast.packedGroup 6 0xd9c015854f0d4a2a4c54a8404803f00ac46f8047003a004c01e8089003609dc015881701da26ca009c96b003a004c00f8533002214642aa874f0db23cbc0404011802222a200fc01d0026011c28c808500a1004e00e8013003e138c0108533004a14642aa874f0db23cbc299801d0a3215543a687990f66211c7918ec3073220da012c013003e00842718011003a207c44780570049008600984e30052008402340298026007c27180470a3200ac00e89b310b60a7c4cc401f806a00a400f804d0a32007429985550e9e1b6479787b31e4609dc41b404d802600d4014801f004309dc0108024803f004c01a80290022207c00f831304ee09ec43780a71d7a021a014c029006b004c00e802b0a9e0762010c02b003a14bc51187b51e4620e2009c01118b2007401a85330aaa1d3c36c80211e5e01fc0088c59003a00d429985550e9e1b64010905906ba004c014804d00ca0bfc13a8916809b00740088c59006a14cc2aa874f0db2013c010c011113e004462c80350042013400e85330aaa1d4436a874f0db201fc3e18897024603ac13d886e8043004462c801d0026016c1aa806505fe09d4010405b803a004c0088277112d00d60158047006a020c03389ca806b011c01a85310732020c008801d0a3215543a786d91e5e402c82c80b31e4620ca026c37106aa14cc00e8d04806b00ac00e8a230069011e0088060806b019c429402190de00460108035002225aa010c021006a0074015801f071a0c04026805b0a9e1a94034804711b901a605e85f9182a09f409b405b803a0084031803505be1c6c38984ef02ce01360238021006a007402680630a660b7c38d8713078a016c3cb88d480b7007401080630a6600d418083550d1e1844026838d002200ac00f817f0a9e1a9402d838701c2071c7b985f9182a044419c8265141a05e202dc01d006a018c299802105be1c6c38983c5008e2352026c01d006a018c299802105be1c6c38983c5009a13ba023c01d004200d41aa8535035e265401a801f00d2030400e802106020d5479987150f3214d402d8edf0c761a3c308836f008e421c06a903f0656053412d818e80d30074010803506020d5479987150f3214d402d8edf0c761a3c308836f210e0354195814d035e04841c68399132a4194144405b808e007401a8021024201d2023c03500420c04023801d06aa3ccc38d87130e2a01e42774047803a00d429a802106020d54799871b0e260f140384021804226bc02d8035003a011c4ca805706ea27340348f1911b9011e03e8021135e016c01a801f003a011c0ee88dc810f0c0c5f7407d935e0d941bd8035003e14ac008817f00fa380c3a581471a7e38040e5850504c2044a03ec8dd0042016c00e81dc804326bc010881280b701f402d8463005600d400f801d0f1209ec05080ab123d01f60158815005600844d9404786ca02d201ac857006a021c045807d011a0074009824b0106011c4698371003a02bc67d86411329011e023801d0026092c11f836b118e069c0484047811a0074009824b015e234c0234091826a0c3471780010809023600e8013049609dc467408b8056021c00e80130496237a043c07d006a03d400e897d003a07140d08083003a004c01580c708c6035c0d9832f03821d34043840f04ee2682043c7350a5e1d0c25781d0806b007405287b1003a004c12587cf09c6020c01a82e10cfa14bc00e8092810b0f9c7974083803a004c044839880ff207c82c885080cf007403340699f1a01a203ac4d10056273a038c02b1395019e03a905880c700ac4e94061805622aa02dc02b1361014600e80890056216201ac8150057007401a801b007a00ac3408035003a006c1c48fd3007a018c0288089073214bc4ca807100c2016c646807f0106237400e806681071f043e6815b0fad01fe00e819280b7007402d80f50aad01c613a87590e3a1d346488e4d119e3df445b4061806a007413a801a80570c84030802a80c70d9c186808500fe0a3c717900f029500d64b5801d00c600d428c8fb10105018e42b801d011201c404180350a323f3c00e881300c6265201ac035115101c60388081803a0292038c0350106237400e881300cf03b4454403580e213444e6801d010601c401a809100ce049c09088dc80e300d4357808300ce0c041aa82f911ba14d400e836f0c5d019e00e80a5006b020c4098035060200740ca8328806b00d40438856806b00d4033801d00262374041801d10ae04840124067991a020c46e8813003a02044e2403580ce00d4041881311ba00740cd807080cf2734041808b11ba0074009852f06aa04841b780671a09022e64680831382007446e81c51025021e00e824b0025020e02889ae80fb0074646801280eb1b64353405184fe2584409805104f6007446e891b08c6035c1d2405184ee007400988568053007413b8012804300747718090803b01f405b801d0042014434c896b11ba0da47bb80d300c20e1c01e864d1f4200a419081e513d500760108051003a204c4b588dd115200f403083210a62118c051894f00573f4485c402180fa02dc01084630171008605c802100fa271428b808c8043007403a8813007a00841b7802b06d214ac09a808b037d00ae00e807d102622a428c808c804301d401e8699010e3c242718021139a00ac0414087803a01d403e85350d32)))) (q (q (ReplayFast.packedGroup 6 0x10e05a8a8301b2049c016812f0956036c26184c51cfa310c5f48bf32166332c0218587042e317c169804b0df61bf466d86d303ae365c0ab829b177a043433f412f8122035e1e480d7078d00b6043802d025e0f2406bc57101ad036642b802d01b1049e06a8129084a049c09f84bb02a70f241e3800f2115053603980570223044458b40ed813e3612075c0eb01da032c0628c788297031c0608b16824f049c0948499027d052604b803e828f12fc09f4145975a2ea405d8ba682830d0c1a481a9011619a48358176827f1444000c33d000103265948b2501922caa08ec6ab0df607e2054c0a91025004608e8010808f011c00840d381a60042055c0ab002102b60568010827b3324008413b9c2a0042042c085002101f603e8010809b0134008405180a2004202dc05b0021007e00f8010827308ac008409d813a004204dc09b002101de03b8010826f208400841358d6e0042099cec7002104c62c88010825f3d6c008412d9d660042095cd8f002104a62ae8010824f148400841258a8e0042074c563002103562af8010807b149400840338022148c2de803c805b137c008402592fe10ea000c0110002009427484dd012e215c02b8a3a80030094000834b058e027c00884e909ba415c27290791026215c03789e6804b00440128f0110ae004478084ff037604b426a812509ca06f401989cd01d2237406a815114a6004426a8001068a0d2c02f8a9902ee00b441f4125802214141a2821b0396401c0bc40e99026237403780e91b4a279a012c01109ba0044272802481d305445294025802213fc0dd801b04ca13541e484ff037a00740dd8033013e006c69f826520f203a4012881281d3037c34283450696142c33486771bba0ba403680e88093004402486990ebd03a655a89ef017a2aca044c9f5002101b6044806c8173194483940b181722c9a012c0b101d2004400d8857015e022c4e6802502a209ec04a80ab163d0096008801b015e022c13d885701d2273404e80b1004a025402880ab006a265445b88df05fa2cb43358b22816300440588100819b03344094123a0ae368a090cbc9179a02ec5e340ff9abe03fa046c011013e0232058c4e500dd0236012808c811302c4044411f8ac2004208ec5231b99046e2878010819b03344e2409f8116027c4e64113966a032459d41119632030458a41078222041c06580c916bd04466338b5d019e31ba083cb59016a31a207bc0cb183503765f380cb17c1035629280dc813f12ac08082790022044404f811307fa274c07b8f7b129e14946db8c9106ae041c38a8fa70d3203542b1404789ca011a08cc011023215c427285f10771046627283c681ef0444080827907fa2c340f0830504fa246a023c43b1992011c1288413078e03dc2be41178cee0852089c3fd04f2027c08b81010022143c04881130221045e00885251b6e041c38841139ef61b8c36c8b0d1152078480982fb1319027e080811104f209fc4d78d53013e0782088c08111b9042e05e8be2820304040084105967a307405e8c26820313a442b40e581ca2ce207fc2e51b7a173207cc0f901fe306c05c8c2481ff03240608c1681fb302c60480bb181d03ee687867881f3308c60c80bb186103de2ca806081eb01bc59c40f1981630340628b32811301b404488f105ee23aa044c841011103b65b680b916e903ae63e8c85017a2de2072cc31019e306206fc0df166a2cec05d8b3681c72c7c070c4b3166d037e06f8c1b017a309206fc0c7019e305a06dc4cf0021036626d80fe81af001c1dc40d58022273427280110a8e23747bd86e50d6a054429c80a3096e11f476240d389ba139476c40d190ca42a411740cf87c626e2035c06b1371033623389b881970f844dc40c987be26e2063c3dd137103161ed89b881830f644dc40bd87ae26e205dc3d5137102e61e989b8816f0f044dc40b587ca26e2050c28f014101c60c8807080bb15ec02e40b389920462010c599004102c6182830105f623a2036c0df00da20a2057c4e5002102b626e855f0aba3a1a055c02509aa01440bb406f80de26e2054c4611371029e291801080f301e44dc40a58b3a3472051c3bf137101e603c8c8f16b20f6c63240a1861e42c2049c30f0a3a0b12039c0731371018620680611371024626e8010811b0404144408b89aa0042006c3c70af215dc1e4800d001e280a01fc1f3036e00fa044c2fd12a9021e26b8010810b133c1da40838a860042040cebf002101666c180591c35013e1c6804e80ff2f240c08ba880fb13741da405792d6047c02b407998ce31ac1eb8b5c80eb0fdc6fa40718946065a036c0df108220f2034c8651ad1018603082b5086e1c92033cbcf167a06045d74065979a06045d64063854625aa030c2b500c20f841e98b7080c32da41ed8c7680b713f4702405780da25aa028c3650411013e00886a3135d0136351858a808f15c46b5403f83e62c7c0c38b9c807b333401f403582a2054c465402b947227940c08a508053304459e8187175d009648880108043100c68d401f8a4a3e4200ec4311d21006e274801080270f1c2e080ac80232744031802106e2004c01e8083003a00441ac80250026007400d803d003e090c4ca40259d863e743d140218026007400d8277135d007e46e801d002600f4010801f01061ba44ca4021803a004c00d823f04ee) (q (ReplayFast.packedGroup 6 0x9400880d5023e02bc045801b01220ee464c83b50cf2109412983271b06016416e40118036022c01b8011024a0064012c6f108390066048801b011602bc0158037004a00440928019009a00e473e800319320b140e6808f008201b411e82670269009609280491cfa00ec6fb8cff07723b642ba80251d0a3652012c0a71b9a04dc19a833f025a025a008c037024a006405780910021006605780910ce6006467a4011802200c40928383039639f4204802480233b641da807701360042026c081006f006c04f808b139a02bc01c80911cfa00dc3398667009a21940bb80251b4a1022026c005009a12cc0548c22806f027c02780370062039c5848812809f006c04f808b139a00e405780912122013c026805190ae054446e404f815e02448488e7d0116006c012808d1b4a08f2026cbc9179a03045e5402b8056006c55c80af012239f404581a902ee0cec1a482bf14a228e453486c514dd011e0f78856805706ac0d480af012239f4045801b005621940618175212227a402f823d123500ae00d8ab906860d240578091219e0ba433480471ea200ac42b40479cfa01540fe89e9123500e604580910231000e057808b012200e406b805104fe01340238003015e013c03340518072022c0578f2a809f011c098801b0116215c4e68035015e022c01c804f012203fc009403984fe013402381310006006c0458857015e024401c80610cd203ac4e6806f009600d402883f28097012c5ef810b1651012e02580c501962f72037c07913be01bc0398187009501be0c2806e8073013c13f804d008e04c4001801b0116215c05780911cfa00e43348d87022e04cc4ef89cd00ae01cc01a8379077501ce5cf80c5161d00e605780911cfa013c13f804d008e000c00d808b10ae00e401d8df7077219e40398051013a094a039c0971a620d842fe406f8966060c58a404d815e006c06c40478006013c00d808b015e0244023804d024a0df4074839b013e029c19b80950046242477c8069847603e2026c86500d20a1c6d24047803602ac001804f015e022c048805b009a027c04b80b1014e03a409281771d9e0d8c0688047019210f2001c01b10ae02bc048809f01a602ac06d804d012e03bc19b8335067609ec001813504ce11cc02b801b015e43ac00080d50252022c03782e7144210945d38ba9017a2c42037c0d5025202bc048866901660284212813e8007022c069801b02ee2194077833b066a0cdc0558091009a025c05780db01aa04a442b800305ce19a4059813f0142109403e400381de0d8c069804d0116006c43281e7013e02ac0688177139a024404b80af01b643ac42b82e304ce07fc1348175021a037433790911ea6000c02b8ba3013201cc03787d881332c2c5a08b1b162a2c1c58e8b130c3616cc2f680b701321a3206ec0d30116006c04880af009e036c875808d01b903be069804f0116006c1cd8ecf06fa05da06ec0af01bd022604f8088809b013c045801b009a03cc0bb40db813e036613d809481a7013c00d8857015e024404f837b04f63b941cd809506c20522050c03f21d6037a038c0a300de2cda01cc07100710236432817705c6326433c40418082023463580b518d9023606380c518dd01c603889df0302061c0628bd881072cac0608b2880e300e402089df03062cac0608b26804b022c01240398222020c5dc80c51775009600d809100d600940388e7d014202340fb866d1932029c01c40b190ae03343b740a18142024403590eb004a01c404f8d79016103260698433007102c6058885681430244035802500e2027c09c8133020501c673e8071072e0da405040b1829a07bc8608110811b0c3c16240878a2202166e380b30cf1020e088814b016a2eda012c08b010e021402d866d010e021402d808300d635e40488e7d00361bc40bb83b51db2023433a804f004a01c4162806d01e1021e0358091014e0ed400d86f0810b020c035809100361bc4177408380d6024401b8e91077215d425f8049011602146ca8125010502160d48083803605da035d0eb01f1019e06480dd019e02d45ef404b81622c92022c0e5016a03da021c0c5018e2f9a020cb5d16b603045af403990ca00b609280e8805308d400cc0a701d1000e0018019005200b200bc00101aa04a4739803b094610c42128039027e15d400b8115010e1222016cc27018e30ea014c02900060412014cd87003619dc01488568033000c5b9808b0031002606a8129076a0ecc00485750ae6280420b813e8033028c4e64017807604543ca909c8007000c0848b3d019e30ea001c0850086000c0338ccb025e03646308045002e08140358041039239f400c8fb301b62efc5c483c717ae10a476685a917d62e6c62182d3021e026408e401799963184541802d21d6355c5f58c4305a6012c37d86fd19b61b4c07784ab010612ec06d8d971b2a39f45df8b8918ae381c00b857f0ae2075c1e5829b04c903be6ab8c43199631848758beb00961bfc3608a83024e321c06b842909462e6c5df80ef1d95036606c812f80863204084c08b1e55021660e8109010a001c1e5857101b60eca001caef159a166400140d98b323cac669800701b60ee2021c04300cf2dac045812e808702d460e804300ce0424541812701ae128c5de818121d62fa2033c043016a2a0c2628067024e30ca033ce7300cd) (ReplayFast.packedGroup 5 0x104c00c80df0246051400f80231b4a00bc049805710ad007e048801b015e004c04f80150012006406f8123003d006604580af0026006c048807521d60f2482b8024800729fc53980bb019e29dc03a89e48003005400680030252029c057808b012204fc00c800102a6007e00a8009015e006c0104013802a000c00681a7002637ec00f84270031004e0068003023e069c00a809f001202bc045801b01220004213812d06d2004c01a80de803f000c08f8015001202bc045801b0122007c009802181fa051401088568003000c094800d014e04fc00a8001023e022c0488030802b022c0578f2b013e273400d802710ae004603888128007006c42b809f001a029c0088673011600ac00d8003005a05da001c00303f6004400185c3015e0024339800d1bd600a2001c0af0012022c0088f2b005600dc03c8669000600541c08ced12360c14181895c802b046c004808b002200ac334800d0036179c2f18141006600e400a80be807301ec00680a7012204941c180b9097e41d42be40378022003400480af0116006c0298da5004602548008865070608a42f385e3027a02e40a1403584ca368a015c011005602bc00d8026805702bc004808b00223cac03c804b030a19a407580e11399004605780090022006c0358857006a019a008c009015e022c03a80f8801b0024057808b0036215c00880390056003406a803700ea00d6083818502262ce2006c011015e022c766803b007200ac057808b0022357c00d8857012200d40d48125001900d617580351322053c46c403d80a2273201dc0af0002012201cc0af21d6004201bc0af011600446578df30036024401e80d520ae027c058402b811600ac0578f2b002100ae0088009015e022c048802b00ce04a406a800114a20032018c0ad022a3bbc07d402b8022022c03a4027813e08ec04a402183060482008c0890021006600080d50252047c0458091010a04fa008c01b001202bc008809f00d20252008c09f0036215c05780cd01ea204a007c083164d002e0218be5016a2f8a004c02b015e022c00d80910022005c0048019001e002c0108024801f215c484803e8017004400080d50252047c015808b01221094288800f00161224777861f0cf1003e0088001005604a406a84250a22024400d808b015e002400c8017013e0ee42ba8489001e023c012c03f10ad006600080d5025221941dc83b50aea109401340098022000406a8129023e00ac057808b012200641c181cb004a00242128086804b000406a8129015e024467a8599084a144425f857900ba17aa00cc011025202bc045801b0122006401290908033006c00881290116))) (q (q (ReplayFast.packedGroup 3 0xf2002cbcd178e033c58f4003813e000433b80af0036000c00280df1572005a002c001015e006c0488095063e00d2001c0010cd6001404f8671015e022c00d80030012025418f8231139a00342598ba91856018c5f8400d973a2f440318bc08013000c000866b000a19dc057808b00362734071885700fe031c0324003813e000433b80af0116006c048800301be002406a81290de205dc1dc83b5035215d421281468013027c04589cd012202bc00086770006037c00e812b1cfa006c187831705b227cc05180471751000e00080af0116006c04a831700450006057808b00360244004800d013e005400980030002) (ReplayFast.packedGroup 2 0x2bc00086770116006c432803d0016003a003c0050006000433b80af0122029407c4005800a000405780ec800b02bc00281010116027c00889cc800b000c00086750cee02bc045809100ea035c02d80e50276027c0664003815e000433b801b000643ac048808b00ea0f2400383c70ae20ee40028129083a)) (q (ReplayFast.packedGroup 1 0x433b80af01160244002800700123b6403a80e5008a044a004c0af011617c2003c0050006000433a8677015e024400380611db210cc07481250006) (ReplayFast.packedGroup 0 0x6))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok23204 : (runProg 6 (evenMask 217) (s23204,get4 s23204 0) p23204).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H3_R1_H2_R1.H3 := by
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
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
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
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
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
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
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
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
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
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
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
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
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
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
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
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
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
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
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
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
  have Z1480 := (m.upC 28 0 [20, 12] (by decide))
  have Z1481 := (m.upC 28 0 [20, 60] (by decide))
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
  have Z1497 := (m.upC 28 1 [20, 60] (by decide))
  have Z1498 := (m.upC 28 1 [12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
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
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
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
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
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
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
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
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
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
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2753 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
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
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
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
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4713 := (m.poolC true [55, 61] [16] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5886 := (m.poolC false [9] [12, 60] 0 1 (by decide))
  have Z5890 := (m.poolC false [10] [12, 60] 0 1 (by decide))
  have Z5910 := (m.poolC false [27] [12, 60] 0 1 (by decide))
  have Z5946 := (m.poolC false [58] [12, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6236 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 53] [60] 0 1 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 57] [60] 0 1 (by decide))
  have Z6341 := (m.poolC false [15, 58] [12] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6343 := (m.poolC false [15, 58] [60] 0 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 15, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 15, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  intro h16 h39 h56 h62 h80 h87 h88 h103 h108 h120 h124 h126
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u23 := (R u87 Z1148 87)
  have u24 := (R u88 Z1201 88)
  have u29 := Z1466
  have u93 := Z1467
  have u44 := (R u108 Z2242 108)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u17 := (R (R (R (R Z4713 u56 56) u62 62) u120 120) u126 126)
  have u81 := (R (R (R (R Z4714 u56 56) u62 62) u120 120) u126 126)
  have u33 := (R (R (R (R Z4715 u56 56) u62 62) u120 120) u126 126)
  have u97 := (R (R (R (R Z4716 u56 56) u62 62) u120 120) u126 126)
  have good : Claims4 f s23204 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4858,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u87 Z980 87),Z6024,(R u87 Z980 87),(R u87 Z980 87)⟩,⟨(R u108 Z1859 108),(R (R Z7417 u16 16) u80 80),(R u108 Z1859 108),(R u108 Z1859 108)⟩,Z2770⟩,⟨⟨Z174,Z5120,Z174,Z174⟩,⟨(R u88 Z1238 88),(R (R Z6328 u16 16) u80 80),(R u88 Z1238 88),(R u88 Z1238 88)⟩,⟨(R u109 Z2110 109),Z7754,(R u109 Z2110 109),(R u109 Z2110 109)⟩,(R u109 (R u93 Z3147 93) 109)⟩,⟨⟨(R u88 Z389 88),Z5372,(R u88 Z389 88),(R u88 Z389 88)⟩,⟨Z1425,Z6696,Z1425,Z1425⟩,(R u109 Z2318 109),Z3506⟩,⟨⟨Z567,(R (R Z5670 u62 62) u126 126),Z567,Z567⟩,⟨(R u93 (R u87 Z1590 87) 93),(R (R Z6937 u16 16) u80 80),(R u93 (R u87 Z1590 87) 93),(R u93 (R u87 Z1590 87) 93)⟩,(R u49 Z2523 49),Z3847⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4924,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u88 Z1020 88),Z6100,(R u88 Z1020 88),(R u88 Z1020 88)⟩,⟨Z1943,(R (R Z7452 u16 16) u80 80),Z1943,Z1943⟩,(R u113 Z2933 113)⟩,⟨⟨Z247,(R (R Z5176 u62 62) u126 126),Z247,Z247⟩,⟨Z1323,Z6408,Z1323,Z1323⟩,(R u108 Z2176 108),Z3300⟩,⟨⟨Z472,Z5431,Z472,Z472⟩,⟨(R u124 Z1455 124),Z6766,(R u124 Z1455 124),(R u124 Z1455 124)⟩,(R u109 Z2356 109),Z3632⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z5724,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨Z1729,Z7180,Z1729,Z1729⟩,(R u113 Z2556 113),Z3885⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4991,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u93 Z1076 93),Z6200,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1976,(R (R Z7478 u16 16) u80 80),Z1976,Z1976⟩,Z3018⟩,⟨⟨Z288,(R (R Z5220 u62 62) u126 126),Z288,Z288⟩,⟨Z1355,Z6524,Z1355,Z1355⟩,(R u108 Z2220 108),Z3357⟩,⟨⟨Z505,(R (R Z5471 u62 62) u126 126),Z505,Z505⟩,⟨(R u93 Z1490 93),(R (R Z6790 u16 16) u80 80),(R u93 Z1490 93),(R u93 Z1490 93)⟩,(R u45 Z2398 45),Z3722⟩,⟨⟨(R Z746 u16 16),(R (R Z5800 u62 62) u126 126),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1774,(R (R Z7293 u16 16) u80 80),Z1774,Z1774⟩,(R u113 Z2604 113),(R (R Z4764 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z5071 u62 62) u126 126),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u88 (R u87 Z1177 87) 88),Z6276,(R u88 (R u87 Z1177 87) 88),(R u88 (R u87 Z1177 87) 88)⟩,⟨(R u39 Z2037 39),Z7618,(R u39 Z2037 39),(R u39 Z2037 39)⟩,Z3051⟩,⟨⟨(R u87 Z334 87),(R (R Z5312 u62 62) u126 126),(R u87 Z334 87),(R u87 Z334 87)⟩,⟨Z1403,Z6596,Z1403,Z1403⟩,(R u124 (R u108 Z2282 108) 124),Z3460⟩,⟨⟨Z545,(R (R Z5615 u62 62) u126 126),Z545,Z545⟩,⟨(R u93 Z1527 93),Z6834,(R u93 Z1527 93),(R u93 Z1527 93)⟩,(R u108 Z2478 108),Z3774⟩,⟨⟨Z926,Z5964,Z926,Z926⟩,⟨Z1831,Z7356,Z1831,Z1831⟩,(R u124 Z2662 124),Z4826⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4874 u62 62) u126 126),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z992,Z6040,Z992,Z992⟩,⟨Z1863,(R (R Z7434 u16 16) u80 80),Z1863,Z1863⟩,(R Z2783 u120 120)⟩,⟨⟨Z184,Z5126,Z184,Z184⟩,⟨(R (R u88 Z1253 88) u120 120),(R (R Z6340 u16 16) u80 80),(R (R u88 Z1253 88) u120 120),(R (R u88 Z1253 88) u120 120)⟩,(R Z2133 u97 97),Z3216⟩,⟨⟨(R u88 Z398 88),Z5377,(R u88 Z398 88),(R u88 Z398 88)⟩,⟨Z1440,(R (R Z6716 u16 16) u80 80),Z1440,Z1440⟩,(R u109 Z2322 109),Z3572⟩,⟨⟨(R (R Z588 u16 16) u44 44),Z5687,(R (R Z588 u16 16) u44 44),(R (R Z588 u16 16) u44 44)⟩,⟨(R u93 (R u87 Z1594 87) 93),Z7022,(R u93 (R u87 Z1594 87) 93),(R u93 (R u87 Z1594 87) 93)⟩,(R u49 Z2527 49),Z3854⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4941,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1025,Z6128,Z1025,Z1025⟩,⟨Z1956,(R (R Z7457 u16 16) u80 80),Z1956,Z1956⟩,Z2956⟩,⟨⟨Z267,(R (R (R (R Z5188 u56 56) u62 62) u120 120) u126 126),Z267,Z267⟩,⟨Z1336,Z6428,Z1336,Z1336⟩,Z2187,Z3318⟩,⟨⟨Z486,(R (R Z5441 u62 62) u126 126),Z486,Z486⟩,⟨(R u29 Z1468 29),Z6771,(R u29 Z1468 29),(R u29 Z1468 29)⟩,(R u109 Z2362 109),Z3639⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z5737,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R Z1737 u33 33),(R (R Z7193 u16 16) u80 80),(R Z1737 u33 33),(R Z1737 u33 33)⟩,Z2575,Z4738⟩⟩,⟨⟨⟨(R u1 Z100 1),Z5001,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1095,Z6220,Z1095,Z1095⟩,⟨(R u39 Z1987 39),(R (R Z7486 u16 16) u80 80),(R u39 Z1987 39),(R u39 Z1987 39)⟩,(R Z3023 u60 60)⟩,⟨⟨Z293,Z5247,Z293,Z293⟩,⟨Z1359,Z6540,Z1359,Z1359⟩,Z2231,Z3395⟩,⟨⟨Z510,(R (R Z5492 u62 62) u126 126),Z510,Z510⟩,⟨(R u93 Z1494 93),Z6795,(R u93 Z1494 93),(R u93 Z1494 93)⟩,(R u109 Z2420 109),Z3741⟩,⟨⟨(R Z772 u80 80),(R (R (R (R Z5848 u56 56) u62 62) u120 120) u126 126),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R (R Z1813 u97 97) u103 103),(R (R Z7298 u16 16) u80 80),(R (R Z1813 u97 97) u103 103),(R (R Z1813 u97 97) u103 103)⟩,(R u113 Z2614 113),Z4773⟩⟩,⟨⟨⟨Z152,Z5081,Z152,Z152⟩,⟨(R u88 (R u87 Z1181 87) 88),(R (R Z6294 u16 16) u80 80),(R u88 (R u87 Z1181 87) 88),(R u88 (R u87 Z1181 87) 88)⟩,⟨Z2045,Z7691,Z2045,Z2045⟩,(R u124 (R u108 Z3086 108) 124)⟩,⟨⟨Z353,Z5340,Z353,Z353⟩,⟨Z1409,Z6616,Z1409,Z1409⟩,(R u124 (R u108 Z2287 108) 124),Z3465⟩,⟨⟨Z551,Z5642,Z551,Z551⟩,⟨(R u93 Z1532 93),Z6842,(R u93 Z1532 93),(R u93 Z1532 93)⟩,(R u49 Z2492 49),Z3797⟩,⟨⟨(R Z931 u81 81),Z5974,(R Z931 u81 81),(R Z931 u81 81)⟩,⟨(R u108 Z1846 108),Z7372,(R u108 Z1846 108),(R u108 Z1846 108)⟩,(R u124 Z2674 124),(R (R Z4836 u62 62) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z4890 u56 56) u120 120),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z999,Z6064,Z999,Z999⟩,⟨(R u45 (R u39 Z1885 39) 45),(R (R Z7439 u16 16) u80 80),(R u45 (R u39 Z1885 39) 45),(R u45 (R u39 Z1885 39) 45)⟩,Z2787⟩,⟨⟨Z190,Z5137,Z190,Z190⟩,⟨(R u93 Z1286 93),(R (R Z6344 u16 16) u80 80),(R u93 Z1286 93),(R u93 Z1286 93)⟩,Z2156,Z3259⟩,⟨⟨(R u65 Z434 65),Z5383,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1445,(R (R Z6749 u16 16) u80 80),Z1445,Z1445⟩,(R u109 Z2328 109),Z3585⟩,⟨⟨(R u108 Z595 108),(R (R Z5694 u56 56) u120 120),(R u108 Z595 108),(R u108 Z595 108)⟩,⟨(R Z1628 u24 24),(R (R Z7074 u16 16) u80 80),(R Z1628 u24 24),(R Z1628 u24 24)⟩,(R u49 Z2531 49),Z3861⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4950 u62 62) u126 126),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1029,Z6148,Z1029,Z1029⟩,⟨Z1963,(R (R Z7462 u16 16) u80 80),Z1963,Z1963⟩,(R (R Z2972 u60 60) u62 62)⟩,⟨⟨Z277,Z5196,Z277,Z277⟩,⟨Z1344,Z6444,Z1344,Z1344⟩,Z2205,Z3326⟩,⟨⟨Z495,Z5447,Z495,Z495⟩,⟨(R u29 Z1480 29),(R (R Z6780 u16 16) u80 80),(R u29 Z1480 29),(R u29 Z1480 29)⟩,(R u45 (R u39 Z2384 39) 45),Z3649⟩,⟨⟨(R Z694 u16 16),(R (R Z5749 u56 56) u120 120),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨Z1756,(R (R Z7200 u16 16) u80 80),Z1756,Z1756⟩,(R u49 Z2579 49),(R (R Z4747 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z5040 u62 62) u126 126),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u88 Z1132 88),(R (R Z6234 u16 16) u80 80),(R u88 Z1132 88),(R u88 Z1132 88)⟩,⟨(R u39 Z1998 39),Z7495,(R u39 Z1998 39),(R u39 Z1998 39)⟩,(R u124 Z3029 124)⟩,⟨⟨Z297,(R (R Z5281 u56 56) u120 120),Z297,Z297⟩,⟨Z1370,Z6560,Z1370,Z1370⟩,(R u124 (R u108 Z2271 108) 124),Z3422⟩,⟨⟨Z519,(R (R Z5505 u56 56) u120 120),Z519,Z519⟩,⟨(R u93 Z1499 93),Z6809,(R u93 Z1499 93),(R u93 Z1499 93)⟩,(R Z2456 u44 44),Z3760⟩,⟨⟨Z883,(R (R (R (R Z5864 u56 56) u62 62) u120 120) u126 126),Z883,Z883⟩,⟨Z1818,(R (R Z7304 u16 16) u80 80),Z1818,Z1818⟩,Z2626,Z4787⟩⟩,⟨⟨⟨Z160,Z5087,Z160,Z160⟩,⟨(R u87 Z1193 87),(R (R Z6308 u16 16) u80 80),(R u87 Z1193 87),(R u87 Z1193 87)⟩,⟨(R Z2078 u103 103),Z7718,(R Z2078 u103 103),(R Z2078 u103 103)⟩,(R u124 (R u108 Z3094 108) 124)⟩,⟨⟨Z366,Z5352,Z366,Z366⟩,⟨Z1413,Z6660,Z1413,Z1413⟩,(R u45 Z2298 45),Z3491⟩,⟨⟨Z557,Z5653,Z557,Z557⟩,⟨(R u29 Z1557 29),Z6850,(R u29 Z1557 29),(R u29 Z1557 29)⟩,(R u113 Z2506 113),Z3813⟩,⟨⟨(R (R Z957 u17 17) u23 23),Z5992,(R (R Z957 u17 17) u23 23),(R (R Z957 u17 17) u23 23)⟩,⟨Z1850,(R (R Z7402 u16 16) u80 80),Z1850,Z1850⟩,(R u113 Z2719 113),(R (R Z4845 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4905,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1009,Z6084,Z1009,Z1009⟩,⟨Z1924,(R (R Z7445 u16 16) u80 80),Z1924,Z1924⟩,(R (R Z2834 u103 103) u120 120)⟩,⟨⟨(R u1 Z195 1),Z5158,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R Z1304 u81 81),Z6358,(R Z1304 u81 81),(R Z1304 u81 81)⟩,(R u108 Z2164 108),Z3264⟩,⟨⟨(R u65 Z447 65),(R (R Z5410 u62 62) u126 126),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u124 Z1449 124),Z6758,(R u124 Z1449 124),(R u124 Z1449 124)⟩,(R u45 Z2333 45),Z3616⟩,⟨⟨(R u108 Z607 108),(R (R Z5707 u62 62) u126 126),(R u108 Z607 108),(R u108 Z607 108)⟩,⟨(R (R Z1632 u16 16) u24 24),Z7084,(R (R Z1632 u16 16) u24 24),(R (R Z1632 u16 16) u24 24)⟩,(R u113 Z2551 113),Z3880⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4965,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u88 Z1033 88),(R (R Z6174 u16 16) u80 80),(R u88 Z1033 88),(R u88 Z1033 88)⟩,⟨Z1972,(R (R Z7467 u16 16) u80 80),Z1972,Z1972⟩,(R Z2997 u126 126)⟩,⟨⟨Z284,(R (R Z5206 u62 62) u126 126),Z284,Z284⟩,⟨Z1350,Z6510,Z1350,Z1350⟩,(R Z2212 u44 44),Z3339⟩,⟨⟨Z499,Z5458,Z499,Z499⟩,⟨(R u93 Z1486 93),(R (R Z6785 u16 16) u80 80),(R u93 Z1486 93),(R u93 Z1486 93)⟩,(R u45 Z2394 45),Z3710⟩,⟨⟨(R Z719 u80 80),(R (R (R (R Z5784 u56 56) u62 62) u120 120) u126 126),(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R Z1762 u97 97),Z7259,(R Z1762 u97 97),(R Z1762 u97 97)⟩,(R u49 Z2590 49),Z4755⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z5053 u56 56) u120 120),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1138,Z6256,Z1138,Z1138⟩,⟨Z2030,Z7582,Z2030,Z2030⟩,(R u124 Z3033 124)⟩,⟨⟨Z328,(R (R Z5299 u56 56) u120 120),Z328,Z328⟩,⟨Z1394,Z6580,Z1394,Z1394⟩,(R u124 (R u108 Z2276 108) 124),Z3452⟩,⟨⟨Z539,Z5597,Z539,Z539⟩,⟨(R u29 Z1503 29),Z6829,(R u29 Z1503 29),(R u29 Z1503 29)⟩,(R (R Z2460 u16 16) u44 44),Z3764⟩,⟨⟨(R Z908 u17 17),Z5910,(R Z908 u17 17),(R Z908 u17 17)⟩,⟨Z1824,Z7344,Z1824,Z1824⟩,(R Z2651 u56 56),(R (R Z4797 u62 62) u126 126)⟩⟩,⟨⟨⟨Z165,(R (R Z5098 u56 56) u120 120),Z165,Z165⟩,⟨(R u88 (R u87 Z1230 87) 88),(R (R Z6316 u16 16) u80 80),(R u88 (R u87 Z1230 87) 88),(R u88 (R u87 Z1230 87) 88)⟩,⟨(R Z2082 u120 120),Z7739,(R Z2082 u120 120),(R Z2082 u120 120)⟩,(R u124 Z3100 124)⟩,⟨⟨Z380,(R (R Z5361 u62 62) u126 126),Z380,Z380⟩,⟨Z1418,Z6676,Z1418,Z1418⟩,(R u109 Z2313 109),Z3498⟩,⟨⟨Z562,Z5662,Z562,Z562⟩,⟨(R u93 Z1580 93),Z6861,(R u93 Z1580 93),(R u93 Z1580 93)⟩,(R u113 Z2512 113),Z3830⟩,⟨⟨(R (R Z962 u17 17) u23 23),Z6008,(R (R Z962 u17 17) u23 23),(R (R Z962 u17 17) u23 23)⟩,⟨Z1854,(R (R Z7410 u16 16) u80 80),Z1854,Z1854⟩,(R (R Z2755 u56 56) u62 62),Z4850⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4864 u56 56) u120 120),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z986 u81 81),Z6028,(R Z986 u81 81),(R Z986 u81 81)⟩,⟨Z1860,(R (R Z7419 u16 16) u80 80),Z1860,Z1860⟩,Z2779⟩,⟨⟨Z175,Z5121,Z175,Z175⟩,⟨(R u88 Z1239 88),(R (R Z6330 u16 16) u80 80),(R u88 Z1239 88),(R u88 Z1239 88)⟩,⟨(R u109 Z2116 109),Z7770,(R u109 Z2116 109),(R u109 Z2116 109)⟩,(R u109 (R u93 Z3150 93) 109)⟩,⟨⟨(R u88 Z391 88),Z5373,(R u88 Z391 88),(R u88 Z391 88)⟩,⟨Z1427,Z6704,Z1427,Z1427⟩,(R u109 Z2319 109),Z3528⟩,⟨⟨Z568,Z5673,Z568,Z568⟩,⟨(R u93 Z1591 93),(R (R Z6938 u16 16) u80 80),(R u93 Z1591 93),(R u93 Z1591 93)⟩,(R u49 Z2524 49),Z3848⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4933 u56 56) u120 120),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u88 Z1021 88),Z6108,(R u88 Z1021 88),(R u88 Z1021 88)⟩,⟨Z1946,(R (R Z7453 u16 16) u80 80),Z1946,Z1946⟩,(R u113 Z2934 113)⟩,⟨⟨Z261,Z5177,Z261,Z261⟩,⟨Z1327,Z6412,Z1327,Z1327⟩,(R u108 Z2177 108),(R u124 Z3309 124)⟩,⟨⟨Z475,Z5432,Z475,Z475⟩,⟨(R u124 Z1457 124),Z6768,(R u124 Z1457 124),(R u124 Z1457 124)⟩,(R u109 Z2357 109),Z3633⟩,⟨⟨(R u45 (R u29 Z637 29) 45),Z5732,(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨Z1730,(R (R Z7188 u16 16) u80 80),Z1730,Z1730⟩,(R u113 Z2557 113),Z3886⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4992,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u93 Z1077 93),Z6204,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u39 Z1978 39),(R (R Z7481 u16 16) u80 80),(R u39 Z1978 39),(R u39 Z1978 39)⟩,(R Z3020 u60 60)⟩,⟨⟨Z290,Z5221,Z290,Z290⟩,⟨Z1356,Z6528,Z1356,Z1356⟩,(R u108 Z2223 108),Z3359⟩,⟨⟨Z507,(R (R Z5479 u62 62) u126 126),Z507,Z507⟩,⟨(R u93 Z1491 93),(R (R Z6791 u16 16) u80 80),(R u93 Z1491 93),(R u93 Z1491 93)⟩,(R u109 Z2409 109),Z3733⟩,⟨⟨(R Z747 u16 16),Z5801,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R Z1789 u33 33),(R (R Z7294 u16 16) u80 80),(R Z1789 u33 33),(R Z1789 u33 33)⟩,(R u113 Z2605 113),(R (R Z4766 u62 62) u126 126)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z5073,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u88 (R u87 Z1178 87) 88),Z6280,(R u88 (R u87 Z1178 87) 88),(R u88 (R u87 Z1178 87) 88)⟩,⟨(R u39 Z2039 39),Z7622,(R u39 Z2039 39),(R u39 Z2039 39)⟩,(R u124 Z3079 124)⟩,⟨⟨(R u87 Z340 87),Z5315,(R u87 Z340 87),(R u87 Z340 87)⟩,⟨Z1406,Z6600,Z1406,Z1406⟩,(R u124 (R u108 Z2284 108) 124),Z3462⟩,⟨⟨Z546,Z5618,Z546,Z546⟩,⟨(R u93 Z1528 93),Z6838,(R u93 Z1528 93),(R u93 Z1528 93)⟩,(R Z2485 u80 80),Z3793⟩,⟨⟨Z927,Z5968,Z927,Z927⟩,⟨Z1834,Z7362,Z1834,Z1834⟩,(R u124 Z2663 124),Z4827⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4875,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z993,(R (R Z6044 u16 16) u80 80),Z993,Z993⟩,⟨(R u108 Z1864 108),(R (R Z7435 u16 16) u80 80),(R u108 Z1864 108),(R u108 Z1864 108)⟩,(R (R Z2784 u120 120) u126 126)⟩,⟨⟨Z185,Z5131,Z185,Z185⟩,⟨(R u29 Z1255 29),(R (R Z6341 u16 16) u80 80),(R u29 Z1255 29),(R u29 Z1255 29)⟩,Z2136,Z3232⟩,⟨⟨(R Z401 u80 80),(R (R Z5378 u56 56) u120 120),(R Z401 u80 80),(R Z401 u80 80)⟩,⟨Z1441,Z6731,Z1441,Z1441⟩,(R u109 Z2323 109),Z3575⟩,⟨⟨(R (R Z590 u16 16) u44 44),(R (R Z5689 u56 56) u120 120),(R (R Z590 u16 16) u44 44),(R (R Z590 u16 16) u44 44)⟩,⟨(R u93 Z1595 93),(R (R Z7053 u16 16) u80 80),(R u93 Z1595 93),(R u93 Z1595 93)⟩,(R u49 Z2528 49),Z3855⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4942,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u88 Z1026 88),Z6132,(R u88 Z1026 88),(R u88 Z1026 88)⟩,⟨Z1957,(R (R Z7458 u16 16) u80 80),Z1957,Z1957⟩,(R (R Z2968 u60 60) u62 62)⟩,⟨⟨Z270,(R (R Z5189 u56 56) u120 120),Z270,Z270⟩,⟨Z1337,Z6432,Z1337,Z1337⟩,Z2189,Z3319⟩,⟨⟨Z488,Z5442,Z488,Z488⟩,⟨(R u29 Z1473 29),Z6773,(R u29 Z1473 29),(R u29 Z1473 29)⟩,(R u109 Z2364 109),Z3641⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R Z5739 u56 56) u120 120),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨Z1749,(R (R Z7194 u16 16) u80 80),Z1749,Z1749⟩,(R u49 Z2576 49),Z4740⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R Z5017 u56 56) u120 120),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1114,Z6224,Z1114,Z1114⟩,⟨(R u39 Z1989 39),(R (R Z7487 u16 16) u80 80),(R u39 Z1989 39),(R u39 Z1989 39)⟩,(R Z3024 u60 60)⟩,⟨⟨Z294,(R (R Z5254 u56 56) u120 120),Z294,Z294⟩,⟨Z1360,Z6548,Z1360,Z1360⟩,Z2235,Z3399⟩,⟨⟨Z511,Z5493,Z511,Z511⟩,⟨(R u93 Z1495 93),Z6800,(R u93 Z1495 93),(R u93 Z1495 93)⟩,(R u109 Z2421 109),Z3756⟩,⟨⟨(R Z773 u80 80),(R (R Z5849 u56 56) u120 120),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R (R Z1814 u97 97) u103 103),(R (R Z7299 u16 16) u80 80),(R (R Z1814 u97 97) u103 103),(R (R Z1814 u97 97) u103 103)⟩,(R u113 Z2615 113),Z4774⟩⟩,⟨⟨⟨Z157,Z5082,Z157,Z157⟩,⟨(R u88 (R u87 Z1184 87) 88),(R (R Z6296 u16 16) u80 80),(R u88 (R u87 Z1184 87) 88),(R u88 (R u87 Z1184 87) 88)⟩,⟨Z2048,Z7697,Z2048,Z2048⟩,(R u124 (R u108 Z3088 108) 124)⟩,⟨⟨Z354,Z5341,Z354,Z354⟩,⟨Z1410,Z6620,Z1410,Z1410⟩,(R u124 (R u108 Z2288 108) 124),Z3467⟩,⟨⟨Z554,(R (R (R (R Z5648 u56 56) u62 62) u120 120) u126 126),Z554,Z554⟩,⟨(R u93 Z1534 93),Z6843,(R u93 Z1534 93),(R u93 Z1534 93)⟩,(R u49 Z2496 49),Z3799⟩,⟨⟨(R Z932 u81 81),Z5980,(R Z932 u81 81),(R Z932 u81 81)⟩,⟨Z1847,Z7383,Z1847,Z1847⟩,(R Z2677 u120 120),Z4837⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),(R (R (R (R Z4899 u56 56) u62 62) u120 120) u126 126),(R (R (R u65 Z34 65) u81 81) u97 97),(R (R (R u65 Z34 65) u81 81) u97 97)⟩,⟨Z1003,Z6068,Z1003,Z1003⟩,⟨(R u109 Z1905 109),(R (R Z7442 u16 16) u80 80),(R u109 Z1905 109),(R u109 Z1905 109)⟩,(R (R Z2809 u23 23) u56 56)⟩,⟨⟨Z191,Z5141,Z191,Z191⟩,⟨(R u93 Z1287 93),(R (R Z6346 u16 16) u80 80),(R u93 Z1287 93),(R u93 Z1287 93)⟩,(R Z2157 u44 44),Z3260⟩,⟨⟨(R u65 Z440 65),(R (R Z5388 u62 62) u126 126),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u124 Z1446 124),Z6754,(R u124 Z1446 124),(R u124 Z1446 124)⟩,Z2329,Z3613⟩,⟨⟨(R u108 Z600 108),Z5697,(R u108 Z600 108),(R u108 Z600 108)⟩,⟨(R Z1629 u16 16),(R (R Z7076 u16 16) u80 80),(R Z1629 u16 16),(R Z1629 u16 16)⟩,(R u49 Z2532 49),Z3866⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4959,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1030,Z6152,Z1030,Z1030⟩,⟨Z1967,(R (R Z7463 u16 16) u80 80),Z1967,Z1967⟩,(R u124 Z2976 124)⟩,⟨⟨Z281,Z5197,Z281,Z281⟩,⟨Z1345,Z6496,Z1345,Z1345⟩,Z2209,Z3328⟩,⟨⟨Z496,(R (R Z5452 u62 62) u126 126),Z496,Z496⟩,⟨(R u29 Z1481 29),(R (R Z6782 u16 16) u80 80),(R u29 Z1481 29),(R u29 Z1481 29)⟩,(R u45 Z2385 45),Z3672⟩,⟨⟨(R Z695 u16 16),(R (R Z5752 u62 62) u126 126),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R Z1759 u97 97),(R (R Z7201 u16 16) u80 80),(R Z1759 u97 97),(R Z1759 u97 97)⟩,(R u49 Z2586 49),(R (R Z4749 u62 62) u126 126)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z5041,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u88 Z1133 88),(R (R Z6236 u16 16) u80 80),(R u88 Z1133 88),(R u88 Z1133 88)⟩,⟨(R u39 Z1999 39),Z7496,(R u39 Z1999 39),(R u39 Z1999 39)⟩,(R u124 Z3030 124)⟩,⟨⟨Z299,(R (R Z5283 u62 62) u126 126),Z299,Z299⟩,⟨Z1380,Z6564,Z1380,Z1380⟩,(R u108 Z2272 108),Z3427⟩,⟨⟨Z522,(R (R Z5508 u62 62) u126 126),Z522,Z522⟩,⟨Z1500,Z6812,Z1500,Z1500⟩,(R (R Z2457 u16 16) u44 44),Z3761⟩,⟨⟨Z894,(R (R (R (R Z5871 u56 56) u62 62) u120 120) u126 126),Z894,Z894⟩,⟨Z1819,(R (R Z7305 u16 16) u80 80),Z1819,Z1819⟩,Z2628,Z4789⟩⟩,⟨⟨⟨Z161,Z5089,Z161,Z161⟩,⟨(R u87 Z1200 87),(R (R Z6310 u16 16) u80 80),(R u87 Z1200 87),(R u87 Z1200 87)⟩,⟨(R (R Z2079 u103 103) u120 120),Z7722,(R (R Z2079 u103 103) u120 120),(R (R Z2079 u103 103) u120 120)⟩,(R u124 (R u108 Z3095 108) 124)⟩,⟨⟨(R (R Z377 u16 16) u24 24),Z5353,(R (R Z377 u16 16) u24 24),(R (R Z377 u16 16) u24 24)⟩,⟨Z1414,Z6664,Z1414,Z1414⟩,(R u45 Z2299 45),Z3493⟩,⟨⟨Z558,Z5654,Z558,Z558⟩,⟨(R u29 Z1565 29),Z6851,(R u29 Z1565 29),(R u29 Z1565 29)⟩,(R u113 Z2507 113),Z3814⟩,⟨⟨(R (R Z958 u17 17) u23 23),Z5996,(R (R Z958 u17 17) u23 23),(R (R Z958 u17 17) u23 23)⟩,⟨Z1851,(R (R Z7403 u16 16) u80 80),Z1851,Z1851⟩,Z2731,(R (R Z4847 u62 62) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4912,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u88 Z1016 88),Z6088,(R u88 Z1016 88),(R u88 Z1016 88)⟩,⟨Z1936,(R (R Z7447 u16 16) u80 80),Z1936,Z1936⟩,(R u49 Z2895 49)⟩,⟨⟨(R u65 Z221 65),(R (R Z5161 u56 56) u120 120),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1307,Z6360,Z1307,Z1307⟩,(R u108 Z2166 108),Z3274⟩,⟨⟨Z455,(R (R (R (R Z5413 u56 56) u62 62) u120 120) u126 126),Z455,Z455⟩,⟨Z1451,Z6760,Z1451,Z1451⟩,(R u45 Z2334 45),Z3618⟩,⟨⟨(R u108 Z611 108),Z5718,(R u108 Z611 108),(R u108 Z611 108)⟩,⟨(R Z1655 u80 80),Z7158,(R Z1655 u80 80),(R Z1655 u80 80)⟩,(R u113 Z2552 113),Z3881⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4979,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u88 Z1034 88),(R (R Z6176 u16 16) u80 80),(R u88 Z1034 88),(R u88 Z1034 88)⟩,⟨Z1973,(R (R Z7474 u16 16) u80 80),Z1973,Z1973⟩,Z2999⟩,⟨⟨Z285,Z5209,Z285,Z285⟩,⟨Z1351,Z6512,Z1351,Z1351⟩,(R u108 Z2217 108),Z3351⟩,⟨⟨Z502,(R (R Z5460 u56 56) u120 120),Z502,Z502⟩,⟨(R u93 Z1487 93),(R (R Z6787 u16 16) u80 80),(R u93 Z1487 93),(R u93 Z1487 93)⟩,(R u45 Z2395 45),Z3715⟩,⟨⟨(R Z720 u80 80),(R (R Z5785 u56 56) u120 120),(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R Z1763 u97 97),Z7266,(R Z1763 u97 97),(R Z1763 u97 97)⟩,(R u49 Z2591 49),Z4756⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z5056 u62 62) u126 126),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1140,Z6260,Z1140,Z1140⟩,⟨(R u39 Z2032 39),Z7583,(R u39 Z2032 39),(R u39 Z2032 39)⟩,(R u124 Z3034 124)⟩,⟨⟨(R u87 Z329 87),Z5302,(R u87 Z329 87),(R u87 Z329 87)⟩,⟨Z1395,Z6584,Z1395,Z1395⟩,(R u124 (R u108 Z2278 108) 124),Z3454⟩,⟨⟨Z541,Z5602,Z541,Z541⟩,⟨(R u29 Z1505 29),Z6830,(R u29 Z1505 29),(R u29 Z1505 29)⟩,(R (R Z2461 u16 16) u44 44),Z3765⟩,⟨⟨Z920,Z5946,Z920,Z920⟩,⟨Z1825,Z7345,Z1825,Z1825⟩,(R Z2652 u60 60),Z4798⟩⟩,⟨⟨⟨Z166,(R (R Z5100 u62 62) u126 126),Z166,Z166⟩,⟨(R u88 (R u87 Z1232 87) 88),(R (R Z6318 u16 16) u80 80),(R u88 (R u87 Z1232 87) 88),(R u88 (R u87 Z1232 87) 88)⟩,⟨Z2083,Z7742,Z2083,Z2083⟩,Z3105⟩,⟨⟨(R u88 Z382 88),Z5363,(R u88 Z382 88),(R u88 Z382 88)⟩,⟨Z1419,Z6680,Z1419,Z1419⟩,(R u109 Z2314 109),Z3500⟩,⟨⟨Z563,Z5663,Z563,Z563⟩,⟨(R u93 (R u87 Z1581 87) 93),Z6869,(R u93 (R u87 Z1581 87) 93),(R u93 (R u87 Z1581 87) 93)⟩,(R u113 Z2515 113),Z3841⟩,⟨⟨(R u87 Z967 87),Z6012,(R u87 Z967 87),(R u87 Z967 87)⟩,⟨(R u108 Z1855 108),(R (R Z7412 u16 16) u80 80),(R u108 Z1855 108),(R u108 Z1855 108)⟩,(R Z2757 u56 56),Z4852⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),(R (R Z4866 u62 62) u126 126),(R (R (R u1 Z18 1) u17 17) u33 33),(R (R (R u1 Z18 1) u17 17) u33 33)⟩,⟨Z989,Z6032,Z989,Z989⟩,⟨(R u108 Z1861 108),(R (R Z7421 u16 16) u80 80),(R u108 Z1861 108),(R u108 Z1861 108)⟩,(R (R Z2781 u120 120) u126 126)⟩,⟨⟨Z178,(R (R Z5123 u56 56) u120 120),Z178,Z178⟩,⟨(R u88 Z1241 88),(R (R Z6332 u16 16) u80 80),(R u88 Z1241 88),(R u88 Z1241 88)⟩,⟨(R u109 Z2121 109),Z7774,(R u109 Z2121 109),(R u109 Z2121 109)⟩,(R u109 (R u93 Z3151 93) 109)⟩,⟨⟨Z392,Z5375,Z392,Z392⟩,⟨Z1430,Z6708,Z1430,Z1430⟩,(R u109 Z2320 109),Z3564⟩,⟨⟨Z573,(R (R Z5678 u62 62) u126 126),Z573,Z573⟩,⟨(R u93 Z1592 93),(R (R Z6944 u16 16) u80 80),(R u93 Z1592 93),(R u93 Z1592 93)⟩,(R u49 Z2525 49),Z3850⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4939,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u88 Z1022 88),(R (R Z6112 u16 16) u80 80),(R u88 Z1022 88),(R u88 Z1022 88)⟩,⟨Z1951,(R (R Z7455 u16 16) u80 80),Z1951,Z1951⟩,Z2942⟩,⟨⟨Z262,(R (R Z5179 u56 56) u120 120),Z262,Z262⟩,⟨Z1328,Z6416,Z1328,Z1328⟩,(R u108 Z2178 108),(R (R Z3314 u120 120) u126 126)⟩,⟨⟨Z478,Z5437,Z478,Z478⟩,⟨(R u124 Z1458 124),Z6769,(R u124 Z1458 124),(R u124 Z1458 124)⟩,(R u109 Z2359 109),Z3635⟩,⟨⟨(R u45 (R u29 Z638 29) 45),(R (R Z5734 u56 56) u120 120),(R u45 (R u29 Z638 29) 45),(R u45 (R u29 Z638 29) 45)⟩,⟨(R Z1735 u33 33),(R (R Z7191 u16 16) u80 80),(R Z1735 u33 33),(R Z1735 u33 33)⟩,(R u113 Z2558 113),Z4733⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z4998 u56 56) u120 120),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u93 (R u87 Z1082 87) 93),Z6212,(R u93 (R u87 Z1082 87) 93),(R u93 (R u87 Z1082 87) 93)⟩,⟨(R u39 Z1983 39),(R (R Z7484 u16 16) u80 80),(R u39 Z1983 39),(R u39 Z1983 39)⟩,(R Z3021 u60 60)⟩,⟨⟨Z291,(R (R Z5243 u56 56) u120 120),Z291,Z291⟩,⟨Z1357,Z6532,Z1357,Z1357⟩,(R u108 Z2224 108),Z3372⟩,⟨⟨Z508,Z5488,Z508,Z508⟩,⟨(R u93 Z1492 93),(R (R Z6792 u16 16) u80 80),(R u93 Z1492 93),(R u93 Z1492 93)⟩,(R u109 Z2411 109),Z3735⟩,⟨⟨(R Z748 u16 16),(R (R (R (R Z5812 u56 56) u62 62) u120 120) u126 126),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1811,(R (R Z7296 u16 16) u80 80),Z1811,Z1811⟩,(R u113 Z2612 113),Z4767⟩⟩,⟨⟨⟨Z141,Z5075,Z141,Z141⟩,⟨(R u88 (R u87 Z1179 87) 88),Z6288,(R u88 (R u87 Z1179 87) 88),(R u88 (R u87 Z1179 87) 88)⟩,⟨Z2041,Z7688,Z2041,Z2041⟩,(R u124 (R u108 Z3081 108) 124)⟩,⟨⟨(R u87 Z343 87),(R (R Z5323 u56 56) u120 120),(R u87 Z343 87),(R u87 Z343 87)⟩,⟨Z1407,Z6608,Z1407,Z1407⟩,(R u124 (R u108 Z2285 108) 124),Z3463⟩,⟨⟨Z548,Z5632,Z548,Z548⟩,⟨(R u93 Z1529 93),Z6839,(R u93 Z1529 93),(R u93 Z1529 93)⟩,(R u49 Z2490 49),Z3794⟩,⟨⟨Z929,(R (R Z5970 u16 16) u80 80),Z929,Z929⟩,⟨Z1837,Z7364,Z1837,Z1837⟩,(R u124 Z2668 124),Z4831⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4885 u56 56) u120 120),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z997,Z6052,Z997,Z997⟩,⟨Z1867,(R (R Z7436 u16 16) u80 80),Z1867,Z1867⟩,(R Z2785 u126 126)⟩,⟨⟨Z188,Z5132,Z188,Z188⟩,⟨(R u29 Z1261 29),(R (R Z6342 u16 16) u80 80),(R u29 Z1261 29),(R u29 Z1261 29)⟩,Z2144,Z3234⟩,⟨⟨Z406,(R (R Z5380 u62 62) u126 126),Z406,Z406⟩,⟨Z1442,(R (R Z6733 u16 16) u80 80),Z1442,Z1442⟩,(R u109 Z2325 109),Z3581⟩,⟨⟨(R (R Z591 u16 16) u44 44),(R (R Z5691 u62 62) u126 126),(R (R Z591 u16 16) u44 44),(R (R Z591 u16 16) u44 44)⟩,⟨Z1606,(R (R Z7069 u16 16) u80 80),Z1606,Z1606⟩,(R u49 Z2529 49),Z3856⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4943,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u88 Z1027 88),Z6136,(R u88 Z1027 88),(R u88 Z1027 88)⟩,⟨Z1961,(R (R Z7459 u16 16) u80 80),Z1961,Z1961⟩,(R (R Z2969 u60 60) u62 62)⟩,⟨⟨Z275,(R (R Z5192 u62 62) u126 126),Z275,Z275⟩,⟨Z1341,Z6436,Z1341,Z1341⟩,Z2203,Z3320⟩,⟨⟨Z491,Z5443,Z491,Z491⟩,⟨(R u29 Z1475 29),Z6777,(R u29 Z1475 29),(R u29 Z1475 29)⟩,Z2382,Z3642⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R Z5741 u62 62) u126 126),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨Z1750,(R (R Z7196 u16 16) u80 80),Z1750,Z1750⟩,(R u49 Z2577 49),Z4742⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R Z5025 u56 56) u120 120),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R Z1116 u24 24),Z6228,(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨(R u39 Z1993 39),(R (R Z7488 u16 16) u80 80),(R u39 Z1993 39),(R u39 Z1993 39)⟩,(R u124 Z3026 124)⟩,⟨⟨Z295,Z5257,Z295,Z295⟩,⟨Z1368,Z6552,Z1368,Z1368⟩,Z2241,Z3415⟩,⟨⟨Z512,(R (R Z5497 u62 62) u126 126),Z512,Z512⟩,⟨(R u93 Z1497 93),Z6801,(R u93 Z1497 93),(R u93 Z1497 93)⟩,(R u109 Z2424 109),Z3758⟩,⟨⟨(R Z774 u80 80),(R (R (R (R Z5858 u56 56) u62 62) u120 120) u126 126),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R Z1815 u97 97),(R (R Z7301 u16 16) u80 80),(R Z1815 u97 97),(R Z1815 u97 97)⟩,(R u113 Z2616 113),(R (R Z4780 u56 56) u120 120)⟩⟩,⟨⟨⟨Z158,(R (R Z5084 u56 56) u120 120),Z158,Z158⟩,⟨(R u87 Z1186 87),(R (R Z6300 u16 16) u80 80),(R u87 Z1186 87),(R u87 Z1186 87)⟩,⟨Z2069,Z7699,Z2069,Z2069⟩,(R u124 (R u108 Z3090 108) 124)⟩,⟨⟨Z357,Z5343,Z357,Z357⟩,⟨Z1411,Z6624,Z1411,Z1411⟩,(R u108 Z2290 108),Z3488⟩,⟨⟨Z555,(R (R Z5649 u56 56) u120 120),Z555,Z555⟩,⟨(R u29 Z1554 29),Z6846,(R u29 Z1554 29),(R u29 Z1554 29)⟩,(R u49 Z2499 49),Z3800⟩,⟨⟨(R Z933 u81 81),Z5986,(R Z933 u81 81),(R Z933 u81 81)⟩,⟨Z1848,(R (R Z7398 u16 16) u80 80),Z1848,Z1848⟩,(R u49 Z2682 49),Z4838⟩⟩⟩,⟨⟨⟨⟨Z35,(R (R Z4900 u56 56) u120 120),Z35,Z35⟩,⟨Z1004,Z6072,Z1004,Z1004⟩,⟨(R u109 Z1906 109),(R (R Z7443 u16 16) u80 80),(R u109 Z1906 109),(R u109 Z1906 109)⟩,(R u87 Z2828 87)⟩,⟨⟨Z192,(R (R Z5144 u56 56) u120 120),Z192,Z192⟩,⟨(R u93 Z1292 93),(R (R Z6348 u16 16) u80 80),(R u93 Z1292 93),(R u93 Z1292 93)⟩,(R Z2158 u44 44),Z3261⟩,⟨⟨(R u65 Z441 65),(R (R Z5399 u56 56) u120 120),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1447,Z6755,Z1447,Z1447⟩,(R u45 Z2330 45),Z3614⟩,⟨⟨Z605,(R (R (R (R Z5703 u56 56) u62 62) u120 120) u126 126),Z605,Z605⟩,⟨(R (R Z1630 u16 16) u24 24),(R (R Z7080 u16 16) u80 80),(R (R Z1630 u16 16) u24 24),(R (R Z1630 u16 16) u24 24)⟩,(R u113 Z2549 113),Z3868⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4962 u56 56) u120 120),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1031,Z6156,Z1031,Z1031⟩,⟨Z1968,(R (R Z7465 u16 16) u80 80),Z1968,Z1968⟩,(R u124 Z2987 124)⟩,⟨⟨Z282,Z5201,Z282,Z282⟩,⟨Z1347,Z6500,Z1347,Z1347⟩,(R Z2210 u44 44),Z3333⟩,⟨⟨Z497,Z5453,Z497,Z497⟩,⟨(R u93 Z1484 93),(R (R Z6783 u16 16) u80 80),(R u93 Z1484 93),(R u93 Z1484 93)⟩,(R u45 Z2386 45),Z3680⟩,⟨⟨Z696,(R (R Z5757 u56 56) u120 120),Z696,Z696⟩,⟨(R Z1760 u97 97),Z7240,(R Z1760 u97 97),(R Z1760 u97 97)⟩,(R u49 Z2588 49),Z4750⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z5047 u56 56) u120 120),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u88 Z1134 88),Z6244,(R u88 Z1134 88),(R u88 Z1134 88)⟩,⟨(R u39 Z2001 39),Z7516,(R u39 Z2001 39),(R u39 Z2001 39)⟩,(R u124 Z3031 124)⟩,⟨⟨Z300,(R (R Z5294 u56 56) u120 120),Z300,Z300⟩,⟨Z1383,Z6568,Z1383,Z1383⟩,(R u124 (R u108 Z2274 108) 124),Z3434⟩,⟨⟨Z531,Z5587,Z531,Z531⟩,⟨(R u29 Z1501 29),Z6813,(R u29 Z1501 29),(R u29 Z1501 29)⟩,(R (R Z2458 u16 16) u44 44),Z3762⟩,⟨⟨(R Z906 u17 17),Z5886,(R Z906 u17 17),(R Z906 u17 17)⟩,⟨Z1821,(R (R Z7306 u16 16) u80 80),Z1821,Z1821⟩,(R (R Z2649 u56 56) u60 60),Z4793⟩⟩,⟨⟨⟨Z162,Z5090,Z162,Z162⟩,⟨(R u88 (R u87 Z1228 87) 88),(R (R Z6312 u16 16) u80 80),(R u88 (R u87 Z1228 87) 88),(R u88 (R u87 Z1228 87) 88)⟩,⟨(R (R Z2080 u103 103) u120 120),Z7733,(R (R Z2080 u103 103) u120 120),(R (R Z2080 u103 103) u120 120)⟩,(R u124 (R u108 Z3097 108) 124)⟩,⟨⟨(R (R Z378 u16 16) u24 24),Z5354,(R (R Z378 u16 16) u24 24),(R (R Z378 u16 16) u24 24)⟩,⟨Z1415,Z6668,Z1415,Z1415⟩,(R u45 Z2306 45),Z3495⟩,⟨⟨Z560,Z5656,Z560,Z560⟩,⟨(R u29 Z1566 29),Z6854,(R u29 Z1566 29),(R u29 Z1566 29)⟩,(R u113 Z2508 113),Z3818⟩,⟨⟨(R (R Z959 u17 17) u23 23),Z6000,(R (R Z959 u17 17) u23 23),(R (R Z959 u17 17) u23 23)⟩,⟨(R u108 Z1852 108),(R (R Z7405 u16 16) u80 80),(R u108 Z1852 108),(R u108 Z1852 108)⟩,Z2744,Z4848⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),(R (R Z4917 u56 56) u120 120),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1017,Z6092,Z1017,Z1017⟩,⟨Z1937,(R (R Z7448 u16 16) u80 80),Z1937,Z1937⟩,Z2916⟩,⟨⟨(R u65 Z227 65),Z5172,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1321,Z6378,Z1321,Z1321⟩,(R u108 Z2173 108),(R u124 Z3296 124)⟩,⟨⟨Z459,(R (R Z5414 u56 56) u120 120),Z459,Z459⟩,⟨(R u124 Z1452 124),Z6762,(R u124 Z1452 124),(R u124 Z1452 124)⟩,(R u45 Z2336 45),Z3619⟩,⟨⟨(R Z612 u80 80),Z5719,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨Z1712,(R (R Z7173 u16 16) u80 80),Z1712,Z1712⟩,(R u113 Z2554 113),Z3882⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4980,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1039,Z6184,Z1039,Z1039⟩,⟨Z1974,(R (R Z7475 u16 16) u80 80),Z1974,Z1974⟩,Z3011⟩,⟨⟨Z286,Z5215,Z286,Z286⟩,⟨Z1353,Z6516,Z1353,Z1353⟩,(R u108 Z2218 108),Z3352⟩,⟨⟨Z503,(R (R Z5462 u62 62) u126 126),Z503,Z503⟩,⟨(R u93 Z1488 93),(R (R Z6788 u16 16) u80 80),(R u93 Z1488 93),(R u93 Z1488 93)⟩,(R u45 (R u39 Z2396 39) 45),Z3716⟩,⟨⟨(R Z721 u80 80),(R (R Z5788 u62 62) u126 126),(R Z721 u80 80),(R Z721 u80 80)⟩,⟨Z1765,Z7267,Z1765,Z1765⟩,(R u113 Z2602 113),Z4757⟩⟩,⟨⟨⟨(R u65 Z127 65),Z5066,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1146,Z6264,Z1146,Z1146⟩,⟨(R u39 Z2034 39),Z7587,(R u39 Z2034 39),(R u39 Z2034 39)⟩,(R u124 Z3035 124)⟩,⟨⟨Z331,(R (R (R (R Z5308 u56 56) u62 62) u120 120) u126 126),Z331,Z331⟩,⟨Z1396,Z6588,Z1396,Z1396⟩,(R u124 (R u108 Z2280 108) 124),Z3455⟩,⟨⟨Z543,(R (R Z5604 u56 56) u120 120),Z543,Z543⟩,⟨(R u29 Z1506 29),Z6831,(R u29 Z1506 29),(R u29 Z1506 29)⟩,(R u108 Z2466 108),Z3767⟩,⟨⟨Z923,Z5956,Z923,Z923⟩,⟨Z1828,Z7353,Z1828,Z1828⟩,(R (R Z2653 u56 56) u60 60),(R (R Z4809 u56 56) u120 120)⟩⟩,⟨⟨⟨Z167,Z5101,Z167,Z167⟩,⟨(R u88 (R u87 Z1233 87) 88),(R (R Z6320 u16 16) u80 80),(R u88 (R u87 Z1233 87) 88),(R u88 (R u87 Z1233 87) 88)⟩,⟨(R u45 Z2084 45),Z7746,(R u45 Z2084 45),(R u45 Z2084 45)⟩,(R u45 (R u29 Z3121 29) 45)⟩,⟨⟨(R u88 Z385 88),(R (R Z5369 u56 56) u120 120),(R u88 Z385 88),(R u88 Z385 88)⟩,⟨Z1421,Z6688,Z1421,Z1421⟩,(R u109 Z2315 109),Z3503⟩,⟨⟨Z564,Z5666,Z564,Z564⟩,⟨(R u93 Z1582 93),Z6873,(R u93 Z1582 93),(R u93 Z1582 93)⟩,(R u113 (R (R Z2521 u81 81) u97 97) 113),Z3842⟩,⟨⟨Z970,Z6016,Z970,Z970⟩,⟨Z1856,(R (R Z7414 u16 16) u80 80),Z1856,Z1856⟩,(R (R Z2758 u56 56) u62 62),(R (R Z4855 u56 56) u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4872 u56 56) u120 120),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z991,Z6036,Z991,Z991⟩,⟨(R u108 Z1862 108),(R (R Z7422 u16 16) u80 80),(R u108 Z1862 108),(R u108 Z1862 108)⟩,(R (R Z2782 u120 120) u126 126)⟩,⟨⟨Z181,(R (R Z5125 u62 62) u126 126),Z181,Z181⟩,⟨(R u88 Z1244 88),(R (R Z6336 u16 16) u80 80),(R u88 Z1244 88),(R u88 Z1244 88)⟩,⟨(R u109 Z2122 109),Z7803,(R u109 Z2122 109),(R u109 Z2122 109)⟩,Z3211⟩,⟨⟨(R u88 Z395 88),Z5376,(R u88 Z395 88),(R u88 Z395 88)⟩,⟨(R Z1437 u60 60),Z6714,(R Z1437 u60 60),(R Z1437 u60 60)⟩,(R u109 Z2321 109),Z3570⟩,⟨⟨Z579,Z5679,Z579,Z579⟩,⟨(R u93 (R u87 Z1593 87) 93),Z7015,(R u93 (R u87 Z1593 87) 93),(R u93 (R u87 Z1593 87) 93)⟩,(R u49 Z2526 49),Z3852⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4940,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1023,Z6120,Z1023,Z1023⟩,⟨Z1954,(R (R Z7456 u16 16) u80 80),Z1954,Z1954⟩,Z2946⟩,⟨⟨Z263,Z5182,Z263,Z263⟩,⟨Z1335,Z6420,Z1335,Z1335⟩,Z2182,Z3317⟩,⟨⟨Z483,(R (R Z5439 u56 56) u120 120),Z483,Z483⟩,⟨Z1460,Z6770,Z1460,Z1460⟩,(R u109 Z2360 109),Z3637⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R (R Z5736 u62 62) u126 126),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R Z1736 u33 33),(R (R Z7192 u16 16) u80 80),(R Z1736 u33 33),(R Z1736 u33 33)⟩,Z2574,Z4735⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z5000 u62 62) u126 126),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u93 (R u87 Z1083 87) 93),Z6216,(R u93 (R u87 Z1083 87) 93),(R u93 (R u87 Z1083 87) 93)⟩,⟨(R u39 Z1984 39),(R (R Z7485 u16 16) u80 80),(R u39 Z1984 39),(R u39 Z1984 39)⟩,(R Z3022 u60 60)⟩,⟨⟨Z292,(R (R Z5245 u62 62) u126 126),Z292,Z292⟩,⟨Z1358,Z6536,Z1358,Z1358⟩,(R u108 Z2225 108),Z3375⟩,⟨⟨Z509,(R (R Z5490 u56 56) u120 120),Z509,Z509⟩,⟨(R u93 Z1493 93),Z6793,(R u93 Z1493 93),(R u93 Z1493 93)⟩,(R u109 Z2412 109),Z3737⟩,⟨⟨(R Z771 u80 80),(R (R Z5816 u62 62) u126 126),(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R (R Z1812 u97 97) u103 103),(R (R Z7297 u16 16) u80 80),(R (R Z1812 u97 97) u103 103),(R (R Z1812 u97 97) u103 103)⟩,(R u113 Z2613 113),Z4768⟩⟩,⟨⟨⟨Z146,Z5079,Z146,Z146⟩,⟨(R u88 (R u87 Z1180 87) 88),Z6292,(R u88 (R u87 Z1180 87) 88),(R u88 (R u87 Z1180 87) 88)⟩,⟨Z2043,Z7689,Z2043,Z2043⟩,(R u124 (R u108 Z3084 108) 124)⟩,⟨⟨(R Z348 u103 103),(R (R Z5325 u62 62) u126 126),(R Z348 u103 103),(R Z348 u103 103)⟩,⟨Z1408,Z6612,Z1408,Z1408⟩,(R u108 Z2286 108),Z3464⟩,⟨⟨Z550,Z5637,Z550,Z550⟩,⟨(R u93 Z1531 93),Z6840,(R u93 Z1531 93),(R u93 Z1531 93)⟩,(R u49 Z2491 49),Z3795⟩,⟨⟨(R Z930 u81 81),(R (R Z5972 u16 16) u80 80),(R Z930 u81 81),(R Z930 u81 81)⟩,⟨Z1845,Z7371,Z1845,Z1845⟩,(R u124 Z2669 124),(R (R Z4834 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4887 u62 62) u126 126),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z998,Z6060,Z998,Z998⟩,⟨(R u45 (R u39 Z1873 39) 45),(R (R Z7438 u16 16) u80 80),(R u45 (R u39 Z1873 39) 45),(R u45 (R u39 Z1873 39) 45)⟩,(R (R Z2786 u120 120) u126 126)⟩,⟨⟨Z189,(R (R Z5136 u62 62) u126 126),Z189,Z189⟩,⟨(R u93 Z1281 93),(R (R Z6343 u16 16) u80 80),(R u93 Z1281 93),(R u93 Z1281 93)⟩,Z2153,Z3235⟩,⟨⟨(R u1 Z408 1),Z5381,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u124 Z1443 124),Z6748,(R u124 Z1443 124),(R u124 Z1443 124)⟩,(R u109 Z2326 109),Z3582⟩,⟨⟨Z593,Z5692,Z593,Z593⟩,⟨(R (R Z1627 u16 16) u24 24),(R (R Z7073 u16 16) u80 80),(R (R Z1627 u16 16) u24 24),(R (R Z1627 u16 16) u24 24)⟩,(R u49 Z2530 49),Z3857⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4948 u56 56) u120 120),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u88 Z1028 88),Z6140,(R u88 Z1028 88),(R u88 Z1028 88)⟩,⟨Z1962,(R (R Z7460 u16 16) u80 80),Z1962,Z1962⟩,(R Z2970 u60 60)⟩,⟨⟨Z276,Z5193,Z276,Z276⟩,⟨Z1342,Z6440,Z1342,Z1342⟩,Z2204,Z3325⟩,⟨⟨Z492,Z5444,Z492,Z492⟩,⟨(R u29 Z1476 29),(R (R Z6779 u16 16) u80 80),(R u29 Z1476 29),(R u29 Z1476 29)⟩,(R u45 Z2383 45),Z3644⟩,⟨⟨(R Z693 u16 16),(R (R (R (R Z5748 u56 56) u62 62) u120 120) u126 126),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨Z1751,(R (R Z7197 u16 16) u80 80),Z1751,Z1751⟩,(R u49 Z2578 49),Z4744⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z5027 u62 62) u126 126),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u88 Z1122 88),Z6232,(R u88 Z1122 88),(R u88 Z1122 88)⟩,⟨(R u39 Z1996 39),Z7490,(R u39 Z1996 39),(R u39 Z1996 39)⟩,(R u124 Z3028 124)⟩,⟨⟨Z296,(R (R Z5264 u56 56) u120 120),Z296,Z296⟩,⟨Z1369,Z6556,Z1369,Z1369⟩,(R u108 Z2269 108),Z3417⟩,⟨⟨Z518,(R (R (R (R Z5504 u56 56) u62 62) u120 120) u126 126),Z518,Z518⟩,⟨(R u93 Z1498 93),Z6807,(R u93 Z1498 93),(R u93 Z1498 93)⟩,Z2435,Z3759⟩,⟨⟨Z776,(R (R Z5859 u56 56) u120 120),Z776,Z776⟩,⟨(R (R Z1817 u97 97) u103 103),(R (R Z7302 u16 16) u80 80),(R (R Z1817 u97 97) u103 103),(R (R Z1817 u97 97) u103 103)⟩,(R u113 Z2617 113),(R (R Z4782 u62 62) u126 126)⟩⟩,⟨⟨⟨Z159,(R (R Z5086 u62 62) u126 126),Z159,Z159⟩,⟨(R u87 Z1190 87),(R (R Z6306 u16 16) u80 80),(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨(R (R Z2077 u103 103) u120 120),Z7706,(R (R Z2077 u103 103) u120 120),(R (R Z2077 u103 103) u120 120)⟩,(R u124 (R u108 Z3092 108) 124)⟩,⟨⟨Z360,Z5345,Z360,Z360⟩,⟨Z1412,Z6656,Z1412,Z1412⟩,(R u45 Z2297 45),Z3489⟩,⟨⟨Z556,(R (R Z5652 u62 62) u126 126),Z556,Z556⟩,⟨(R u29 Z1556 29),Z6848,(R u29 Z1556 29),(R u29 Z1556 29)⟩,(R u49 (R (R Z2505 u17 17) u33 33) 49),Z3811⟩,⟨⟨(R Z934 u81 81),Z5988,(R Z934 u81 81),(R Z934 u81 81)⟩,⟨(R u108 Z1849 108),(R (R Z7400 u16 16) u80 80),(R u108 Z1849 108),(R u108 Z1849 108)⟩,(R u113 Z2708 113),Z4839⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R (R Z4903 u62 62) u126 126),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1005,Z6080,Z1005,Z1005⟩,⟨(R (R Z1920 u97 97) u103 103),(R (R Z7444 u16 16) u80 80),(R (R Z1920 u97 97) u103 103),(R (R Z1920 u97 97) u103 103)⟩,(R u87 Z2831 87)⟩,⟨⟨Z193,(R (R Z5146 u62 62) u126 126),Z193,Z193⟩,⟨(R u93 Z1293 93),Z6352,(R u93 Z1293 93),(R u93 Z1293 93)⟩,(R Z2159 u44 44),Z3263⟩,⟨⟨(R u65 Z446 65),(R (R Z5401 u62 62) u126 126),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u124 Z1448 124),Z6756,(R u124 Z1448 124),(R u124 Z1448 124)⟩,(R u45 Z2331 45),Z3615⟩,⟨⟨(R u108 Z606 108),(R (R Z5704 u56 56) u120 120),(R u108 Z606 108),(R u108 Z606 108)⟩,⟨(R (R Z1631 u16 16) u24 24),(R (R Z7081 u16 16) u80 80),(R (R Z1631 u16 16) u24 24),(R (R Z1631 u16 16) u24 24)⟩,(R u113 Z2550 113),Z3875⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4964 u62 62) u126 126),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u88 Z1032 88),Z6172,(R u88 Z1032 88),(R u88 Z1032 88)⟩,⟨Z1971,(R (R Z7466 u16 16) u80 80),Z1971,Z1971⟩,(R u124 Z2988 124)⟩,⟨⟨Z283,(R (R Z5204 u56 56) u120 120),Z283,Z283⟩,⟨Z1348,Z6504,Z1348,Z1348⟩,(R Z2211 u44 44),Z3335⟩,⟨⟨Z498,Z5457,Z498,Z498⟩,⟨(R u93 Z1485 93),(R (R Z6784 u16 16) u80 80),(R u93 Z1485 93),(R u93 Z1485 93)⟩,(R u45 (R u39 Z2393 39) 45),Z3708⟩,⟨⟨(R Z718 u80 80),(R (R Z5775 u56 56) u120 120),(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R Z1761 u97 97),Z7257,(R Z1761 u97 97),(R Z1761 u97 97)⟩,(R u49 Z2589 49),Z4751⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R (R (R Z5052 u56 56) u62 62) u120 120) u126 126),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u88 Z1137 88),Z6252,(R u88 Z1137 88),(R u88 Z1137 88)⟩,⟨(R u39 Z2002 39),Z7552,(R u39 Z2002 39),(R u39 Z2002 39)⟩,(R u124 Z3032 124)⟩,⟨⟨(R u39 Z309 39),(R (R Z5296 u62 62) u126 126),(R u39 Z309 39),(R u39 Z309 39)⟩,⟨Z1388,Z6572,Z1388,Z1388⟩,(R u108 Z2275 108),Z3451⟩,⟨⟨Z536,Z5591,Z536,Z536⟩,⟨(R u29 Z1502 29),Z6817,(R u29 Z1502 29),(R u29 Z1502 29)⟩,(R Z2459 u16 16),Z3763⟩,⟨⟨(R Z907 u17 17),Z5890,(R Z907 u17 17),(R Z907 u17 17)⟩,⟨Z1822,Z7323,Z1822,Z1822⟩,(R (R Z2650 u56 56) u60 60),(R (R Z4795 u56 56) u120 120)⟩⟩,⟨⟨⟨Z164,Z5096,Z164,Z164⟩,⟨(R u88 (R u87 Z1229 87) 88),(R (R Z6314 u16 16) u80 80),(R u88 (R u87 Z1229 87) 88),(R u88 (R u87 Z1229 87) 88)⟩,⟨(R (R Z2081 u103 103) u120 120),Z7735,(R (R Z2081 u103 103) u120 120),(R (R Z2081 u103 103) u120 120)⟩,(R u124 (R u108 Z3098 108) 124)⟩,⟨⟨(R (R Z379 u16 16) u24 24),(R (R Z5359 u56 56) u120 120),(R (R Z379 u16 16) u24 24),(R (R Z379 u16 16) u24 24)⟩,⟨Z1416,Z6672,Z1416,Z1416⟩,(R u45 Z2312 45),Z3496⟩,⟨⟨Z561,(R (R Z5659 u56 56) u120 120),Z561,Z561⟩,⟨(R u29 Z1569 29),Z6857,(R u29 Z1569 29),(R u29 Z1569 29)⟩,(R u113 Z2511 113),Z3823⟩,⟨⟨(R Z960 u17 17),Z6006,(R Z960 u17 17),(R Z960 u17 17)⟩,⟨(R u108 Z1853 108),(R (R Z7409 u16 16) u80 80),(R u108 Z1853 108),(R u108 Z1853 108)⟩,Z2753,Z4849⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),(R (R Z4919 u62 62) u126 126),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1018,Z6096,Z1018,Z1018⟩,⟨Z1940,(R (R Z7451 u16 16) u80 80),Z1940,Z1940⟩,(R u113 Z2927 113)⟩,⟨⟨Z244,(R (R Z5174 u56 56) u120 120),Z244,Z244⟩,⟨Z1322,Z6392,Z1322,Z1322⟩,(R u108 Z2175 108),(R u124 Z3297 124)⟩,⟨⟨Z471,(R (R Z5417 u62 62) u126 126),Z471,Z471⟩,⟨(R u124 Z1454 124),(R (R Z6764 u16 16) u80 80),(R u124 Z1454 124),(R u124 Z1454 124)⟩,(R u45 Z2338 45),Z3620⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R (R Z5721 u56 56) u120 120),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨Z1723,Z7179,Z1723,Z1723⟩,(R u113 Z2555 113),Z3883⟩⟩,⟨⟨⟨Z88,Z4985,Z88,Z88⟩,⟨(R u93 (R u87 Z1070 87) 93),Z6192,(R u93 (R u87 Z1070 87) 93),(R u93 (R u87 Z1070 87) 93)⟩,⟨Z1975,(R (R Z7477 u16 16) u80 80),Z1975,Z1975⟩,Z3016⟩,⟨⟨Z287,(R (R Z5218 u56 56) u120 120),Z287,Z287⟩,⟨Z1354,Z6520,Z1354,Z1354⟩,(R u108 Z2219 108),Z3353⟩,⟨⟨Z504,Z5463,Z504,Z504⟩,⟨(R u93 Z1489 93),(R (R Z6789 u16 16) u80 80),(R u93 Z1489 93),(R u93 Z1489 93)⟩,(R u45 (R u39 Z2397 39) 45),Z3719⟩,⟨⟨Z722,Z5796,Z722,Z722⟩,⟨(R u39 Z1770 39),Z7278,(R u39 Z1770 39),(R u39 Z1770 39)⟩,(R u113 Z2603 113),Z4761⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z5069 u56 56) u120 120),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u88 (R u87 Z1175 87) 88),Z6272,(R u88 (R u87 Z1175 87) 88),(R u88 (R u87 Z1175 87) 88)⟩,⟨(R u39 Z2035 39),Z7607,(R u39 Z2035 39),(R u39 Z2035 39)⟩,Z3044⟩,⟨⟨(R u87 Z332 87),(R (R Z5309 u56 56) u120 120),(R u87 Z332 87),(R u87 Z332 87)⟩,⟨Z1400,Z6592,Z1400,Z1400⟩,(R u108 Z2281 108),Z3458⟩,⟨⟨Z544,Z5607,Z544,Z544⟩,⟨(R u29 Z1508 29),Z6833,(R u29 Z1508 29),(R u29 Z1508 29)⟩,(R u108 Z2472 108),Z3773⟩,⟨⟨Z924,Z5960,Z924,Z924⟩,⟨Z1830,Z7354,Z1830,Z1830⟩,(R (R Z2654 u56 56) u60 60),(R (R Z4811 u62 62) u126 126)⟩⟩,⟨⟨⟨Z172,Z5115,Z172,Z172⟩,⟨(R u88 (R u87 Z1235 87) 88),(R (R Z6326 u16 16) u80 80),(R u88 (R u87 Z1235 87) 88),(R u88 (R u87 Z1235 87) 88)⟩,⟨(R u45 Z2089 45),Z7747,(R u45 Z2089 45),(R u45 Z2089 45)⟩,(R u45 (R u29 Z3124 29) 45)⟩,⟨⟨Z386,(R (R Z5371 u62 62) u126 126),Z386,Z386⟩,⟨Z1424,Z6692,Z1424,Z1424⟩,(R u109 Z2316 109),Z3505⟩,⟨⟨Z565,(R (R Z5668 u56 56) u120 120),Z565,Z565⟩,⟨(R u93 Z1583 93),(R (R Z6886 u16 16) u80 80),(R u93 Z1583 93),(R u93 Z1583 93)⟩,Z2522,Z3843⟩,⟨⟨(R u87 Z979 87),Z6020,(R u87 Z979 87),(R u87 Z979 87)⟩,⟨(R u108 Z1858 108),(R (R Z7415 u16 16) u80 80),(R u108 Z1858 108),(R u108 Z1858 108)⟩,(R (R Z2760 u56 56) u62 62),(R (R Z4857 u62 62) u126 126)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p23204 ok23204)
