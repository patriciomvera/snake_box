import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H1_R1_H2_R1_H3_R1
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
private def s24510 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3219847) (lf 57349) (lf 57349)) (node (lf 7046733833) (lf 1062934733338279944) (lf 7046733833) (lf 7046733833)) (node (lf 972888033719779464) (lf 1153022669609173012) (lf 972888033719779464) (lf 972888033719779464)) (lf 139104127590605)) (node (node (lf 5033287691) (lf 1277980) (lf 5033287691) (lf 5033287691)) (node (lf 1089971177462849682) (lf 1130504672546062372) (lf 1089971177462849682) (lf 1089971177462849682)) (node (lf 64327403610133) (lf 1153049058962374692) (lf 64327403610133) (lf 64327403610133)) (lf 16577650871)) (node (node (lf 44531361898505) (lf 139651667968076) (lf 44531361898505) (lf 44531361898505)) (node (lf 1548459) (lf 140754334285892) (lf 1548459) (lf 1548459)) (lf 1827019) (lf 141304224555201)) (node (node (lf 10478164998020038606860) (lf 109962840309806) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 11953940565911115726917) (lf 1153022668803866632) (lf 11953940565911115726917) (lf 11953940565911115726917)) (lf 1990887) (lf 3195205))) (node (node (node (lf 2483101701) (lf 95667175669776) (lf 2483101701) (lf 2483101701)) (node (lf 7315234853) (lf 1130494775330652172) (lf 7315234853) (lf 7315234853)) (node (lf 44535388921925) (lf 1153049058022850582) (lf 44535388921925) (lf 44535388921925)) (lf 17114718439)) (node (node (lf 112711552835723) (lf 109962706092076) (lf 112711552835723) (lf 112711552835723)) (node (lf 101716973625493) (lf 140748495478820) (lf 101716973625493) (lf 101716973625493)) (node (lf 1761367) (lf 1044936275599687736) (lf 1761367) (lf 1761367)) (lf 17248985305)) (node (node (lf 10134659219) (lf 98966515908636) (lf 10134659219) (lf 10134659219)) (node (lf 4362575901) (lf 138004279394384) (lf 4362575901) (lf 4362575901)) (lf 6241755165) (lf 3383707)) (node (node (lf 15100797085) (lf 138550679928886) (lf 15100797085) (lf 15100797085)) (node (lf 1630279) (lf 6051198665889813790732) (lf 1630279) (lf 1630279)) (lf 15906676933) (lf 3211601))) (node (node (node (lf 7231862348606289805445) (lf 7527046280379342618640) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 7449468967) (lf 738675560569667598) (lf 7449468967) (lf 7449468967)) (node (lf 1062962225558880396) (lf 8707691955289546227748) (lf 1062962225558880396) (lf 1062962225558880396)) (lf 13724936101522781798484)) (node (node (lf 1171471) (lf 109963242962996) (lf 1171471) (lf 1171471)) (node (lf 65424767508503) (lf 1130537658029604902) (lf 65424767508503) (lf 65424767508503)) (node (lf 135804116066455) (lf 1044943972181082182) (lf 135804116066455) (lf 135804116066455)) (lf 1040507)) (node (node (lf 117108525670533) (lf 9297933719155262193694) (lf 117108525670533) (lf 117108525670533)) (node (lf 16980091037) (lf 1130537662458789992) (lf 16980091037) (lf 16980091037)) (lf 8523604055) (lf 3211543)) (node (node (lf 99517413499013) (lf 117661435084876) (lf 99517413499013) (lf 99517413499013)) (node (lf 44535120453701) (lf 140746884251660) (lf 44535120453701) (lf 44535120453701)) (lf 6912794663) (lf 3514795))) (node (node (node (lf 11208417415) (lf 7896161305839299887120) (lf 11208417415) (lf 11208417415)) (node (lf 532527) (lf 1044920335634071572) (lf 532527) (lf 532527)) (node (lf 53331750395921) (lf 9002902910864219226148) (lf 53331750395921) (lf 53331750395921)) (lf 9298262528114529304756)) (node (node (lf 96217938927759) (lf 116561118134336) (lf 96217938927759) (lf 96217938927759)) (node (lf 9076653869361651925142) (lf 891820488761327684) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 14564384981) (lf 14093884496544902529118)) (node (node (lf 118208171532423) (lf 7896125292435443646508) (lf 118208171532423) (lf 118208171532423)) (node (lf 12819292335) (lf 6125057697579801018376) (lf 12819292335) (lf 12819292335)) (lf 1585320401457348688) (lf 3195187)) (node (node (lf 1035927981531652230) (lf 738675560167014408) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 57730333810761) (lf 747675608838094862) (lf 57730333810761) (lf 57730333810761)) (lf 7449976939) (lf 3162479)))) (node (node (node (node (lf 155659) (lf 3473789) (lf 155659) (lf 155659)) (node (lf 7046897673) (lf 1098963530357309448) (lf 7046897673) (lf 7046897673)) (node (lf 1044953874296242312) (lf 1153049057888632852) (lf 1044953874296242312) (lf 1044953874296242312)) (lf 1135037413930598604)) (node (node (lf 1155085) (lf 100066161770526) (lf 1155085) (lf 1155085)) (node (lf 64324987412501) (lf 1130512369127571492) (lf 64324987412501) (lf 64324987412501)) (node (lf 117112149942421) (lf 8560118003799113007142) (lf 117112149942421) (lf 117112149942421)) (lf 9372058511608756486326)) (node (node (lf 5435957261) (lf 1753174) (lf 5435957261) (lf 5435957261)) (node (lf 1564843) (lf 1130522267014070342) (lf 1564843) (lf 1564843)) (lf 2056403) (lf 3187075)) (node (node (lf 14832345229) (lf 138550143057966) (lf 14832345229) (lf 14832345229)) (node (lf 11953940565911115702276) (lf 1153029265873731592) (lf 11953940565911115702276) (lf 11953940565911115702276)) (lf 7315726437) (lf 3342661))) (node (node (node (lf 2483200005) (lf 109960827043856) (lf 2483200005) (lf 2483200005)) (node (lf 130304812884133) (lf 891797947766325260) (lf 130304812884133) (lf 130304812884133)) (node (lf 44535388872717) (lf 747687703466000420) (lf 44535388872717) (lf 44535388872717)) (lf 1144045712696983726)) (node (node (lf 112710479126669) (lf 1409068) (lf 112710479126669) (lf 112710479126669)) (node (lf 134702322458773) (lf 882796796832153638) (lf 134702322458773) (lf 134702322458773)) (node (lf 65426781003847) (lf 1153052358839484472) (lf 65426781003847) (lf 65426781003847)) (lf 16443449529)) (node (node (lf 14161207443) (lf 109961632350236) (lf 14161207443) (lf 14161207443)) (node (lf 8389107765) (lf 138005084799056) (lf 8389107765) (lf 8389107765)) (lf 16980386013) (lf 3326217)) (node (node (lf 12953297041) (lf 117660629778496) (lf 12953297041) (lf 12953297041)) (node (lf 12027736550504451858438) (lf 6789140486433576091660) (lf 12027736550504451858438) (lf 12027736550504451858438)) (lf 15369543845) (lf 3178841))) (node (node (node (lf 1543626759) (lf 95667175669776) (lf 1543626759) (lf 1543626759)) (node (lf 96218744414351) (lf 1130522263255973902) (lf 96218744414351) (lf 96218744414351)) (node (lf 16040681671) (lf 7305793448880598712356) (lf 16040681671) (lf 16040681671)) (lf 16443662517)) (node (node (lf 25840603750407) (lf 1474612) (lf 25840603750407) (lf 25840603750407)) (node (lf 93696104730989123407855638) (lf 882806692436803640) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 9076770979996205891734) (lf 140751984590928) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 2056427)) (node (node (lf 954848892909928580) (lf 9371810767442782191646) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 4362592287) (lf 1130537662727225452) (lf 4362592287) (lf 4362592287)) (lf 17114603743) (lf 3391773)) (node (node (lf 125355869642884) (lf 138552693194836) (lf 125355869642884) (lf 125355869642884)) (node (lf 48933703852103) (lf 6051198666989325418510) (lf 48933703852103) (lf 48933703852103)) (lf 15638257831) (lf 3260771))) (node (node (node (lf 1122313) (lf 117657408552976) (lf 1122313) (lf 1122313)) (node (lf 368657) (lf 1130493676490096662) (lf 368657) (lf 368657)) (node (lf 1513262256791027728) (lf 1044925280483409956) (lf 1513262256791027728) (lf 1513262256791027728)) (lf 69826975031351)) (node (node (lf 10671480971) (lf 138551351017536) (lf 10671480971) (lf 10671480971)) (node (lf 35737953558581) (lf 972885282054144068) (lf 35737953558581) (lf 35737953558581)) (lf 14564368585) (lf 9445881521099734106334)) (node (node (lf 963857191810515078) (lf 123156845821996) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 17114325167) (lf 8707601867903835865096) (lf 17114325167) (lf 17114325167)) (lf 1153045214564942040) (lf 3424567)) (node (node (lf 7046750245) (lf 828747552714588168) (lf 7046750245) (lf 7046750245)) (node (lf 99135164195684672269221896) (lf 972855590743834638) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (lf 16040943819) (lf 3309935)))) (node (node (node (node (lf 1204357) (lf 3383707) (lf 1204357) (lf 1204357)) (node (lf 11611234443) (lf 140747891343368) (lf 11611234443) (lf 11611234443)) (node (lf 1486246156249423882) (lf 7305649325995941199894) (lf 1486246156249423882) (lf 1486246156249423882)) (lf 1135037413527748780)) (node (node (lf 42334217707533) (lf 117658348077086) (lf 42334217707533) (lf 42334217707533)) (node (lf 93091568025198314593337380) (lf 1044925280483049499) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 121510330671253) (lf 1153040263003439142) (lf 121510330671253) (lf 121510330671253)) (lf 16577896633)) (node (node (lf 9731956873) (lf 2064508) (lf 9731956873) (lf 9731956873)) (node (lf 1466523) (lf 1130534361642156102) (lf 1466523) (lf 1466523)) (lf 9224371956932425629850) (lf 3260675)) (node (node (lf 10551960982613777399830) (lf 112162266251316) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 125908377247941) (lf 1044909887320621064) (lf 125908377247941) (lf 125908377247941)) (lf 7315693637) (lf 3260743))) (node (node (node (lf 11074084997) (lf 1179664) (lf 11074084997) (lf 11074084997)) (node (lf 1062944631225090188) (lf 1044920335097200652) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 100344237589254090412032012) (lf 8781397866791225835556) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (lf 16577896691)) (node (node (lf 112711552835717) (lf 100067235512366) (lf 112711552835717) (lf 112711552835717)) (node (lf 9002839869819446395028) (lf 137999850012710) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 119311441748119) (lf 1153030369411907652) (lf 119311441748119) (lf 119311441748119)) (lf 15638143161)) (node (node (lf 46731190509587) (lf 116558702215196) (lf 46731190509587) (lf 46731190509587)) (node (lf 12953559221) (lf 17181925456) (lf 12953559221) (lf 12953559221)) (lf 14832803997) (lf 3211535)) (node (node (lf 105563720745104) (lf 9371864833728054919240) (lf 105563720745104) (lf 105563720745104)) (node (lf 127008023060679) (lf 7969732107153134878732) (lf 127008023060679) (lf 127008023060679)) (lf 7986815079) (lf 3342681))) (node (node (node (lf 4765048839) (lf 7896026197850478526480) (lf 4765048839) (lf 4765048839)) (node (lf 855780147877691534) (lf 1130537656418992142) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 16040648847) (lf 8781532974780047196196) (lf 16040648847) (lf 16040648847)) (lf 16980549813)) (node (node (lf 9961448981879765196810) (lf 109963377180726) (lf 9961448981879765196810) (lf 9961448981879765196810)) (node (lf 135802102669479) (lf 138001057972280) (lf 135802102669479) (lf 135802102669479)) (node (lf 53332287348821) (lf 1153055659521900632) (lf 53332287348821) (lf 53332287348821)) (lf 141304224719085)) (node (node (lf 954862087519248516) (lf 9371900839435329765406) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 8523341879) (lf 5239505895649074839560) (lf 8523341879) (lf 8523341879)) (lf 2089183) (lf 3359007)) (node (node (lf 10847144912193109417990) (lf 138553498501216) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 48933166964745) (lf 7231862345302922264590) (lf 48933166964745) (lf 48933166964745)) (lf 16577781959) (lf 3228009))) (node (node (node (lf 110510650499205) (lf 94568469331996) (lf 110510650499205) (lf 110510650499205)) (node (lf 3691421747) (lf 137998776270870) (lf 3691421747) (lf 3691421747)) (node (lf 14295916691) (lf 8560262117887677497380) (lf 14295916691) (lf 14295916691)) (lf 17114783987)) (node (node (lf 11745222791) (lf 117661166649416) (lf 11745222791) (lf 11745222791)) (node (lf 106115288719541) (lf 1062957274601717828) (lf 106115288719541) (lf 106115288719541)) (lf 778315) (lf 9408965512754617893054)) (node (node (lf 237595) (lf 7084369475098456277038) (lf 237595) (lf 237595)) (node (lf 12953575609) (lf 747672310303211528) (lf 12953575609) (lf 12953575609)) (lf 876647) (lf 3522875)) (node (node (lf 3825524745) (lf 891797947497889800) (lf 3825524745) (lf 3825524745)) (node (lf 128107668906183) (lf 1153055654555844622) (lf 128107668906183) (lf 128107668906183)) (lf 68726792478797) (lf 3277173)))) (node (node (node (node (lf 80273610948740) (lf 3539327) (lf 80273610948740) (lf 80273610948740)) (node (lf 1053937981860438154) (lf 738675560435449868) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 1925323) (lf 9002749780780306956310) (lf 1925323) (lf 1925323)) (lf 1648378493627318318)) (node (node (lf 95117487743115) (lf 95669054717996) (lf 95117487743115) (lf 95117487743115)) (node (lf 134702591025331) (lf 1062939682415673380) (lf 134702591025331) (lf 134702591025331)) (node (lf 9003002018649834406036) (lf 7969876246530466807864) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 16577798361)) (node (node (lf 1543675923) (lf 86871887822876) (lf 1543675923) (lf 1543675923)) (node (lf 2056347) (lf 140754334302278) (lf 2056347) (lf 2056347)) (lf 6510321693) (lf 3350935)) (node (node (lf 12819095695) (lf 105565330604086) (lf 12819095695) (lf 12819095695)) (node (lf 954875284611965060) (lf 1153055654153191432) (lf 954875284611965060) (lf 954875284611965060)) (lf 16443580645) (lf 3293515))) (node (node (node (lf 13221601413) (lf 85771570872336) (lf 13221601413) (lf 13221601413)) (node (lf 1433647) (lf 1071941932861472780) (lf 1433647) (lf 1433647)) (node (lf 130306960629957) (lf 7305739405685070168100) (lf 130306960629957) (lf 130306960629957)) (lf 16309182643)) (node (node (lf 7527046280383705464964) (lf 138550143057966) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 31339772796951) (lf 1130531060959739942) (lf 31339772796951) (lf 31339772796951)) (node (lf 135804250415255) (lf 8707836088069808390212) (lf 135804250415255) (lf 135804250415255)) (lf 1108019664322756792)) (node (node (lf 99516339626131) (lf 9372080982320913285148) (lf 99516339626131) (lf 99516339626131)) (node (lf 12685058205) (lf 140754334449752) (lf 12685058205) (lf 12685058205)) (lf 9298167940976408625308) (lf 3326223)) (node (node (lf 123158188490896) (lf 139651399532616) (lf 123158188490896) (lf 123158188490896)) (node (lf 15503777927) (lf 1153011673955860492) (lf 15503777927) (lf 15503777927)) (lf 7449927751) (lf 3375457))) (node (node (node (lf 13355786375) (lf 105562780467216) (lf 13355786375) (lf 13355786375)) (node (lf 1071961176664227982) (lf 747682760227078164) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 130856783528078) (lf 891802891542118436) (lf 130856783528078) (lf 130856783528078)) (lf 139104664461525)) (node (node (lf 9731956875) (lf 138550679928886) (lf 9731956875) (lf 9731956875)) (node (lf 105015642742935) (lf 1062950677531951160) (lf 105015642742935) (lf 105015642742935)) (lf 1549287205854937160) (lf 9445872513900345000124)) (node (node (lf 100615985488019) (lf 7896026213243641315372) (lf 100615985488019) (lf 100615985488019)) (node (lf 12953575607) (lf 6124958618387998687240) (lf 12953575607) (lf 12953575607)) (lf 53332690018385) (lf 3326245)) (node (node (lf 100067236438150) (lf 698136016694919176) (lf 100067236438150) (lf 100067236438150)) (node (lf 44535120437257) (lf 8560027918612425900046) (lf 44535120437257) (lf 44535120437257)) (lf 1621353597059760200) (lf 3195245))) (node (node (node (lf 109960357789828) (lf 109961632350236) (lf 109960357789828) (lf 109960357789828)) (node (lf 16308936883) (lf 140754333909014) (lf 16308936883) (lf 16308936883)) (node (lf 1744981) (lf 8707908128071660404772) (lf 1744981) (lf 1744981)) (lf 17114783959)) (node (node (lf 9346855575561) (lf 116561923440716) (lf 9346855575561) (lf 9346855575561)) (node (lf 105565532897460) (lf 1130537660042870852) (lf 105565532897460) (lf 105565532897460)) (lf 1810635) (lf 17249067201)) (node (node (lf 1269907) (lf 7822284274044454305838) (lf 1269907) (lf 1269907)) (node (lf 17248559289) (lf 7231952413996934955016) (lf 17248559289) (lf 17248559289)) (lf 1892581) (lf 3506497)) (node (node (lf 303113) (lf 972862740790706184) (lf 303113) (lf 303113)) (node (lf 119310502109321) (lf 7305649324896429572116) (lf 119310502109321) (lf 119310502109321)) (lf 13429720636300764741676) (lf 3277175))))) (node (node (node (node (node (lf 90117) (lf 3375485) (lf 90117) (lf 90117)) (node (lf 466953) (lf 1130533257969762312) (lf 466953) (lf 466953)) (node (lf 1044945627757707400) (lf 1153030366190682132) (lf 1044945627757707400) (lf 1044945627757707400)) (lf 139104127590573)) (node (node (lf 9597722763) (lf 138548935098396) (lf 9597722763) (lf 9597722763)) (node (lf 1482805) (lf 882795697320525860) (lf 1482805) (lf 1482805)) (node (lf 64327135043605) (lf 9076870031144286797860) (lf 64327135043605) (lf 64327135043605)) (lf 140204310421719)) (node (node (lf 5435957263) (lf 1736788) (lf 5435957263) (lf 5435957263)) (node (lf 1548443) (lf 108862053679174) (lf 1548443) (lf 1548443)) (lf 2056415) (lf 17248821441)) (node (node (lf 10537312397) (lf 7822338317239982850094) (lf 10537312397) (lf 10537312397)) (node (lf 11953868503918762827780) (lf 7305793433487435923464) (lf 11953868503918762827780) (lf 11953868503918762827780)) (lf 1990891) (lf 3227973))) (node (node (node (lf 4630585349) (lf 98965710602256) (lf 4630585349) (lf 4630585349)) (node (lf 7315234829) (lf 828747552983023628) (lf 7315234829) (lf 7315234829)) (node (lf 59928551710733) (lf 6789149506826970382372) (lf 59928551710733) (lf 59928551710733)) (lf 140203773452463)) (node (node (lf 95117487743109) (lf 112161729380396) (lf 95117487743109) (lf 95117487743109)) (node (lf 134702591025317) (lf 140754334023716) (lf 134702591025317) (lf 134702591025317)) (node (lf 65426915254343) (lf 140749837041720) (lf 65426915254343) (lf 65426915254343)) (lf 17248985273)) (node (node (lf 12013707411) (lf 7084369465202851627036) (lf 12013707411) (lf 12013707411)) (node (lf 8389140541) (lf 129752774836304) (lf 8389140541) (lf 8389140541)) (lf 8389369885) (lf 3178761)) (node (node (lf 12953313425) (lf 109964048269376) (lf 12953313425) (lf 12953313425)) (node (lf 1468229559387750471) (lf 666609716033650700) (lf 1468229559387750471) (lf 1468229559387750471)) (lf 15906676901) (lf 3244369))) (node (node (node (lf 1105927) (lf 7895981161854204739600) (lf 1105927) (lf 1105927)) (node (lf 7449468943) (lf 1130493675953225742) (lf 7449468943) (lf 7449468943)) (node (lf 1062970472097464460) (lf 8781478931584518651940) (lf 1062970472097464460) (lf 1062970472097464460)) (lf 13724904574675183108148)) (node (node (lf 17043571204107) (lf 112162266251316) (lf 17043571204107) (lf 17043571204107)) (node (lf 65424633258007) (lf 1130538757541249062) (lf 65424633258007) (lf 65424633258007)) (node (lf 9076798002144061571270) (lf 1153049061244076102) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 2072827)) (node (node (lf 117110136348821) (lf 95668115193886) (lf 117110136348821) (lf 117110136348821)) (node (lf 1564735) (lf 1130538761970434152) (lf 1564735) (lf 1564735)) (lf 6376054815) (lf 3277079)) (node (node (lf 125906229502117) (lf 123158993305676) (lf 125906229502117) (lf 125906229502117)) (node (lf 48933166964805) (lf 8707836057283482812428) (lf 48933166964805) (lf 48933166964805)) (lf 16040927463) (lf 3539297))) (node (node (node (lf 13355901063) (lf 116557896908816) (lf 13355901063) (lf 13355901063)) (node (lf 385041) (lf 1130531059751780372) (lf 385041) (lf 385041)) (node (lf 53331750363153) (lf 9076689887159191650340) (lf 53331750363153) (lf 53331750363153)) (lf 2023543)) (node (node (lf 10671497359) (lf 117660629778496) (lf 10671497359) (lf 10671497359)) (node (lf 9076626847213796245654) (lf 1130512371275055172) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 15101272279) (lf 14093884496544902398014)) (node (node (lf 118209782210711) (lf 112161729380396) (lf 118209782210711) (lf 118209782210711)) (node (lf 12819292319) (lf 6789140484234552836104) (lf 12819292319) (lf 12819292319)) (lf 1585320401457315920) (lf 3277107)) (node (node (lf 319525) (lf 1130493675550572552) (lf 319525) (lf 319525)) (node (lf 48933703852041) (lf 8560036925811680657422) (lf 48933703852041) (lf 48933703852041)) (lf 16040960235) (lf 3211631)))) (node (node (node (node (lf 1161938600137375748) (lf 3506557) (lf 1161938600137375748) (lf 1161938600137375748)) (node (lf 1400875) (lf 1130537656016338952) (lf 1400875) (lf 1400875)) (node (lf 1663051) (lf 6125057705276382412822) (lf 1663051) (lf 1663051)) (lf 1135037413930598572)) (node (node (lf 24740957888523) (lf 105563719991326) (lf 24740957888523) (lf 24740957888523)) (node (lf 64325255864357) (lf 90170356006948) (lf 64325255864357) (lf 64325255864357)) (node (lf 134704738771141) (lf 1153022670817132582) (lf 134704738771141) (lf 134704738771141)) (lf 17249001717)) (node (node (lf 5435957257) (lf 138552827412566) (lf 5435957257) (lf 5435957257)) (node (lf 1564827) (lf 1044943975603830854) (lf 1564827) (lf 1564827)) (lf 1728667) (lf 3195139)) (node (node (lf 103914386137229) (lf 105565196386356) (lf 103914386137229) (lf 103914386137229)) (node (lf 117111747322053) (lf 891787498379329544) (lf 117111747322053) (lf 117111747322053)) (lf 7852597349) (lf 3162439))) (node (node (node (lf 4630683653) (lf 112159850332176) (lf 4630683653) (lf 4630683653)) (node (lf 130303739076749) (lf 85221547048972) (lf 130303739076749) (lf 130303739076749)) (node (lf 59928820162573) (lf 7969741127546529169444) (lf 59928820162573) (lf 59928820162573)) (lf 7986913395)) (node (node (lf 112711552868493) (lf 138550008840236) (lf 112711552868493) (lf 112711552868493)) (node (lf 6936804533563976614036) (lf 1130511269750145062) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 65427317907527) (lf 1153055657374416952) (lf 65427317907527) (lf 65427317907527)) (lf 17248887001)) (node (node (lf 7748434236364146507923) (lf 7822338307344378200092) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 4094009373) (lf 135250333057104) (lf 4094009373) (lf 4094009373)) (lf 15101304989) (lf 3178765)) (node (node (lf 15100780689) (lf 123158187999296) (lf 15100780689) (lf 15100780689)) (node (lf 1468229559387742214) (lf 7231862344203410636812) (lf 1468229559387742214) (lf 1468229559387742214)) (lf 9003074085041038983332) (lf 3211609))) (node (node (node (lf 2617368583) (lf 9297942718657935556624) (lf 2617368583) (lf 2617368583)) (node (lf 131403384971431) (lf 1044920335231418382) (lf 131403384971431) (lf 131403384971431)) (node (lf 13624729743) (lf 882795692287361060) (lf 13624729743) (lf 13624729743)) (lf 139104664576181)) (node (node (lf 81604190059559036492267526) (lf 138550545711156) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 101717107957927) (lf 1130511270958104632) (lf 101717107957927) (lf 101717107957927)) (node (lf 9076798002144061472918) (lf 140753058463824) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 2072701)) (node (node (lf 954862087519248530) (lf 109961766567966) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 8523358271) (lf 1130537662861443182) (lf 8523358271) (lf 8523358271)) (lf 1827031) (lf 3440925)) (node (node (lf 125356406513796) (lf 139652204838996) (lf 125356406513796) (lf 125356406513796)) (node (lf 57729796874311) (lf 6051207674188580175886) (lf 57729796874311) (lf 57729796874311)) (lf 16577847527) (lf 3309923))) (node (node (node (lf 4899086345) (lf 138548129792016) (lf 4899086345) (lf 4899086345)) (node (lf 4362444817) (lf 882790749182656534) (lf 4362444817) (lf 4362444817)) (node (lf 5839167571) (lf 1098968476817162276) (lf 5839167571) (lf 5839167571)) (lf 13798732086116386258998)) (node (node (lf 11745222795) (lf 139650862661696) (lf 11745222795) (lf 11745222795)) (node (lf 3825655861) (lf 1130522266879852612) (lf 3825655861) (lf 3825655861)) (lf 15101272265) (lf 9445881521099734106302)) (node (node (lf 963870386419851410) (lf 138550008840236) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 17114325151) (lf 9002749773083725561864) (lf 17114325151) (lf 17114325151)) (lf 843877) (lf 3359035)) (node (node (lf 466983) (lf 1130504670667014152) (lf 466983) (lf 466983)) (node (lf 119310502125765) (lf 140747018469390) (lf 119310502125765) (lf 119310502125765)) (lf 16040943787) (lf 3342703)))) (node (node (node (node (lf 1138823) (lf 3408255) (lf 1138823) (lf 1138823)) (node (lf 15772000427) (lf 140754333794312) (lf 15772000427) (lf 15772000427)) (node (lf 1679563) (lf 738672807629848598) (lf 1679563) (lf 1679563)) (lf 1957999)) (node (node (lf 42334217805837) (lf 1294366) (lf 42334217805837) (lf 42334217805837)) (node (lf 93091568025198314593337364) (lf 1044925283906158628) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 134704470204565) (lf 1153049059096592422) (lf 134704470204565) (lf 134704470204565)) (lf 17249001705)) (node (node (lf 9731940489) (lf 2080894) (lf 9731940489) (lf 9731940489)) (node (lf 2056371) (lf 1130537660177088582) (lf 2056371) (lf 2056371)) (lf 6510321749) (lf 3293443)) (node (node (lf 10551960982613777399822) (lf 116560312827956) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 117111747289221) (lf 140746615816200) (lf 117111747289221) (lf 117111747289221)) (lf 7852564549) (lf 3293511))) (node (node (node (lf 13221568645) (lf 138548129792016) (lf 13221568645) (lf 13221568645)) (node (lf 1062952877763674252) (lf 1130531059214909452) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 100344827939109294114947084) (lf 9002758795676143108132) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 16443662515)) (node (node (lf 112711552966797) (lf 105564793733166) (lf 112711552966797) (lf 112711552966797)) (node (lf 9002857884217955877012) (lf 972868789379727398) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 122610110881991) (lf 972885277557784644) (lf 122610110881991) (lf 122610110881991)) (lf 1153056760913527000)) (node (node (lf 29139004465157) (lf 9298113862040845713436) (lf 29139004465157) (lf 29139004465157)) (node (lf 12953559213) (lf 1130531064315183192) (lf 12953559213) (lf 12953559213)) (lf 16980353229) (lf 3244303)) (node (node (lf 123155906789520) (lf 7896161336625625464904) (lf 123155906789520) (lf 123155906789520)) (node (lf 118210990497927) (lf 8560027917512914272268) (lf 118210990497927) (lf 118210990497927)) (lf 7047274567) (lf 3359067))) (node (node (node (lf 9597689991) (lf 9297978747454954586128) (lf 9597689991) (lf 9597689991)) (node (lf 1071961176664260774) (lf 140747018035214) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 130856783528134) (lf 9002893903664964468772) (lf 130856783528134) (lf 130856783528134)) (lf 16443547861)) (node (node (lf 9961448981879765196806) (lf 112162400469046) (lf 9961448981879765196806) (lf 9961448981879765196806)) (node (lf 135802102669463) (lf 972878684984377400) (lf 135802102669463) (lf 135802102669463)) (node (lf 48934106603593) (lf 1153056759033544792) (lf 48934106603593) (lf 48934106603593)) (lf 141304224653501)) (node (node (lf 1237015) (lf 138549069316126) (lf 1237015) (lf 1237015)) (node (lf 4228243487) (lf 630578719991365640) (lf 4228243487) (lf 4228243487)) (lf 1826975) (lf 3408159)) (node (node (lf 100617059360903) (lf 139654889193596) (lf 100617059360903) (lf 100617059360903)) (node (lf 57729259986953) (lf 7305649321597894688782) (lf 57729259986953) (lf 57729259986953)) (lf 16577781927) (lf 3260777))) (node (node (node (lf 79174032212100) (lf 95667980976156) (lf 79174032212100) (lf 79174032212100)) (node (lf 11289920813158069854226) (lf 1044920335768289302) (lf 11289920813158069854226) (lf 11289920813158069854226)) (node (lf 16309215443) (lf 8781623046772594769956) (lf 16309215443) (lf 16309215443)) (lf 16577880279)) (node (node (lf 11745353871) (lf 1638472) (lf 11745353871) (lf 11745353871)) (node (lf 12416639157) (lf 1130533261996294212) (lf 12416639157) (lf 12416639157)) (lf 104576584825608356753915930) (lf 17249067261)) (node (node (lf 253979) (lf 7896026214343152943150) (lf 253979) (lf 253979)) (node (lf 17248559295) (lf 8560036922513145774088) (lf 17248559295) (lf 17248559295)) (lf 942183) (lf 3350935)) (node (node (lf 7046897703) (lf 1130512367248523272) (lf 7046897703) (lf 7046897703)) (node (lf 119310502125705) (lf 6125057704176870785044) (lf 119310502125705) (lf 119310502125705)) (lf 68726792478765) (lf 3309941)))) (node (node (node (node (lf 1089541) (lf 85771570872336) (lf 1089541) (lf 1089541)) (node (lf 1417261) (lf 738667312957390860) (lf 1417261) (lf 1417261)) (node (lf 1663115) (lf 1153011674626949142) (lf 1663115) (lf 1663115)) (lf 17114718443)) (node (node (lf 112709673787531) (lf 98967589650476) (lf 112709673787531) (lf 112709673787531)) (node (lf 99517816152213) (lf 1130533259848810532) (lf 99517816152213) (lf 99517816152213)) (node (lf 9002984002601856041108) (lf 9002893914660080746552) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 16577798329)) (node (node (lf 3422724115) (lf 7527046286976412385308) (lf 3422724115) (lf 3422724115)) (node (lf 9224227824150015983770) (lf 118757658394704) (lf 9224227824150015983770) (lf 9224227824150015983770)) (lf 8389369941) (lf 3416479)) (node (node (lf 8191210140077751713934) (lf 109963377180726) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 1026932878649892996) (lf 6051171644292049518604) (lf 1026932878649892996) (lf 1026932878649892996)) (lf 15638241477) (lf 3391821))) (node (node (node (lf 11074183301) (lf 9371648630159615164432) (lf 11074183301) (lf 11074183301)) (node (lf 3154468879) (lf 1130537656284774412) (lf 3154468879) (lf 3154468879)) (node (lf 130305886822541) (lf 828752496758816804) (lf 130305886822541) (lf 130305886822541)) (lf 9224480056519836713138)) (node (node (lf 7527046286980976582794) (lf 139649654702126) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 65424767508531) (lf 1062940781927301158) (lf 65424767508531) (lf 65424767508531)) (node (lf 135804116164807) (lf 1153040265016705092) (lf 135804116164807) (lf 135804116164807)) (lf 1153056760108089528)) (node (node (lf 117108525670547) (lf 6641602572536254922782) (lf 117108525670547) (lf 117108525670547)) (node (lf 16980091061) (lf 1062977065811017832) (lf 16980091061) (lf 16980091061)) (lf 6510338135) (lf 3195157)) (node (node (lf 1351717) (lf 116561923440716) (lf 1351717) (lf 1351717)) (node (lf 127008023044231) (lf 1153022669072302092) (lf 127008023044231) (lf 127008023044231)) (lf 7449927719) (lf 3408225))) (node (node (node (lf 10134610055) (lf 109960827043856) (lf 10134610055) (lf 10134610055)) (node (lf 8781505959233624260750) (lf 1130494775867523092) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 130856783495310) (lf 7969885242734605287460) (lf 130856783495310) (lf 130856783495310)) (lf 139104664461493)) (node (node (lf 87420906365063) (lf 139650191573046) (lf 87420906365063) (lf 87420906365063)) (node (lf 135801968320663) (lf 1098979474550980664) (lf 135801968320663) (lf 135801968320663)) (lf 1549291054346960968) (lf 9445872513899808129212)) (node (node (lf 118208171532435) (lf 105564659515436) (lf 118208171532435) (lf 118208171532435)) (node (lf 12953575599) (lf 639585919246123016) (lf 12953575599) (lf 12953575599)) (lf 53332555800657) (lf 3227943)) (node (node (lf 126456052433063) (lf 1130481580922486792) (lf 126456052433063) (lf 126456052433063)) (node (lf 57730333745221) (lf 9002749776382260445198) (lf 57730333745221) (lf 57730333745221)) (lf 15638257865) (lf 3244397))) (node (node (node (lf 109960827576454) (lf 112160655638556) (lf 109960827576454) (lf 109960827576454)) (node (lf 12282388627) (lf 747687708499165220) (lf 12282388627) (lf 12282388627)) (node (lf 64327135158293) (lf 8781695104366632828964) (lf 64327135158293) (lf 64327135158293)) (lf 17114783927)) (node (node (lf 1140973581) (lf 117661435084876) (lf 1140973581) (lf 1140973581)) (node (lf 94905178124558540946620442) (lf 1107993270875504708) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (lf 2056413) (lf 141304358772929)) (node (node (lf 1269899) (lf 9298023799943902789678) (lf 1269899) (lf 1269899)) (node (lf 1153027620231151800) (lf 8560117987306438590472) (lf 1153027620231151800) (lf 1153027620231151800)) (lf 1925349) (lf 3522881)) (node (node (lf 860197) (lf 1130522262853320712) (lf 860197) (lf 860197)) (node (lf 128106595131529) (lf 738671708118220820) (lf 128106595131529) (lf 128106595131529)) (lf 139104127639757) (lf 3309943))))) (node (node (node (node (node (lf 155653) (lf 3391869) (lf 155653) (lf 155653)) (node (lf 860217) (lf 1071941932593037320) (lf 860217) (lf 860217)) (node (lf 8560262138234951729288) (lf 972858889278717972) (lf 8560262138234951729288) (lf 8560262138234951729288)) (lf 130307497500845)) (node (node (lf 11476787339) (lf 139648446742556) (lf 11476787339) (lf 11476787339)) (node (lf 31339638579221) (lf 1130511269615927332) (lf 31339638579221) (lf 31339638579221)) (node (lf 102762089264516544363790356) (lf 1153055656032239652) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 135805995245751)) (node (node (lf 1140957193) (lf 138552693194836) (lf 1140957193) (lf 1140957193)) (node (lf 2056381) (lf 138001997496390) (lf 2056381) (lf 2056381)) (lf 1826971) (lf 1157564759124213952)) (node (node (lf 12684861589) (lf 112161863598126) (lf 12684861589) (lf 12684861589)) (node (lf 11953940561512800755716) (lf 882780299124572168) (lf 11953940561512800755716) (lf 11953940561512800755716)) (lf 133056612319460) (lf 3260741))) (node (node (node (lf 1409392645) (lf 100065222246416) (lf 1409392645) (lf 1409392645)) (node (lf 95119232770189) (lf 882790748511567884) (lf 95119232770189) (lf 95119232770189)) (node (lf 51132727140421) (lf 7231871364596804927524) (lf 51132727140421) (lf 51132727140421)) (lf 16040911023)) (node (node (lf 112709673787525) (lf 116559775957036) (lf 112709673787525) (lf 112709673787525)) (node (lf 103915996881045) (lf 828753601303609382) (lf 103915996881045) (lf 103915996881045)) (node (lf 48934106488855) (lf 1153040264211398712) (lf 48934106488855) (lf 48934106488855)) (lf 16443580633)) (node (node (lf 14161191059) (lf 9297978754052024352796) (lf 14161191059) (lf 14161191059)) (node (lf 4094074925) (lf 138004547862608) (lf 4094074925) (lf 4094074925)) (lf 15101305045) (lf 3211529)) (node (node (lf 15100797073) (lf 112163071557696) (lf 15100797073) (lf 15100797073)) (node (lf 1468220762355195910) (lf 6051207673089068548108) (lf 1468220762355195910) (lf 1468220762355195910)) (lf 16443547845) (lf 3293521))) (node (node (node (lf 1543577607) (lf 94567664025616) (lf 1543577607) (lf 1543577607)) (node (lf 61026049810447) (lf 1130494775464869902) (lf 61026049810447) (lf 61026049810447)) (node (lf 8707854107422429315212) (lf 9002839860469435924516) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 16980549875)) (node (node (lf 25840603766799) (lf 116560312827956) (lf 25840603766799) (lf 25840603766799)) (node (lf 65424633159703) (lf 140748629696550) (lf 65424633159703) (lf 65424633159703)) (node (lf 8191327264458147414166) (lf 1153055658313941062) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 2089211)) (node (node (lf 117110136283269) (lf 9371729702649489375262) (lf 117110136283269) (lf 117110136283269)) (node (lf 4362592311) (lf 140754334580840) (lf 4362592311) (lf 4362592311)) (lf 8523603999) (lf 3326231)) (node (node (lf 98967590576260) (lf 138552156323916) (lf 98967590576260) (lf 98967590576260)) (node (lf 57729259987013) (lf 1153040261258608652) (lf 57729259987013) (lf 57729259987013)) (lf 16577798375) (lf 3162467))) (node (node (node (lf 13356032135) (lf 9298113855443775946768) (lf 13356032135) (lf 13356032135)) (node (lf 4362461201) (lf 1107970730417373204) (lf 4362461201) (lf 4362461201)) (node (lf 12396644407632368042000) (lf 1153030367264423972) (lf 12396644407632368042000) (lf 12396644407632368042000)) (lf 69826975260759)) (node (node (lf 11745239183) (lf 123158187999296) (lf 11745239183) (lf 11745239183)) (node (lf 9076653869361651826838) (lf 107762542051396) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 14564384969) (lf 14093884496544365527102)) (node (node (lf 118209782145159) (lf 116559775957036) (lf 118209782145159) (lf 118209782145159)) (node (lf 17114325175) (lf 738665111048454152) (lf 17114325175) (lf 17114325175)) (lf 1585320401323098192) (lf 3391797)) (node (node (lf 3825524773) (lf 747682759421771784) (lf 3825524773) (lf 3825524773)) (node (lf 57729796874249) (lf 1153012773601722382) (lf 57729796874249) (lf 57729796874249)) (lf 15906726091) (lf 3244399)))) (node (node (node (node (lf 1106053) (lf 3539325) (lf 1106053) (lf 1106053)) (node (lf 3154485291) (lf 1107970729612066824) (lf 3154485291) (lf 3154485291)) (node (lf 7181279307) (lf 6789140491931134230550) (lf 7181279307) (lf 7181279307)) (lf 1067481769849749676)) (node (node (lf 24740957921293) (lf 112160789856286) (lf 24740957921293) (lf 24740957921293)) (node (lf 64325255864341) (lf 137999715794980) (lf 64325255864341) (lf 64325255864341)) (node (lf 119311307415701) (lf 972868784883367974) (lf 119311307415701) (lf 119311307415701)) (lf 16577896681)) (node (node (lf 79724190736521) (lf 139652339056726) (lf 79724190736521) (lf 79724190736521)) (node (lf 2056383) (lf 1130531063107223622) (lf 2056383) (lf 2056383)) (lf 2056395) (lf 3219847)) (node (node (lf 8117414155484147122316) (lf 7527172400960118521908) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 125907840344261) (lf 8560181037701221892104) (lf 125907840344261) (lf 125907840344261)) (lf 7047258181) (lf 3211591))) (node (node (node (lf 9463472261) (lf 116557896908816) (lf 9463472261) (lf 9463472261)) (node (lf 846771849111306380) (lf 972862741059141644) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 59928551661581) (lf 8560036937906308562980) (lf 59928551661581) (lf 59928551661581)) (lf 7852679219)) (node (node (lf 95118293049477) (lf 139649520484396) (lf 95118293049477) (lf 95118293049477)) (node (lf 9002857885867424759972) (lf 1130512369261789222) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 65426780905495) (lf 891820483728162884) (lf 65426780905495) (lf 65426780905495)) (lf 17248886969)) (node (node (lf 1220629) (lf 9298077833243826683932) (lf 1220629) (lf 1220629)) (node (lf 8389107757) (lf 138005219033168) (lf 8389107757) (lf 8389107757)) (lf 14832804045) (lf 3244301)) (node (node (lf 15101075613) (lf 7822338331533634011208) (lf 15101075613) (lf 15101075613)) (node (lf 14430052551) (lf 7305649320498383061004) (lf 14430052551) (lf 14430052551)) (lf 1892455) (lf 3277145))) (node (node (node (lf 4764852231) (lf 7084360451406527102992) (lf 4764852231) (lf 4764852231)) (node (lf 131404458746023) (lf 1130531059349127182) (lf 131404458746023) (lf 131404458746023)) (node (lf 16040845511) (lf 7969876235535350530084) (lf 16040845511) (lf 16040845511)) (lf 16980549861)) (node (node (lf 9961376916589078724614) (lf 139650057355316) (lf 9961376916589078724614) (lf 9961376916589078724614)) (node (lf 105015777091751) (lf 1130512370469748792) (lf 105015777091751) (lf 105015777091751)) (node (lf 9076798001593970114710) (lf 140753863868496) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 14020088513050675216444)) (node (node (lf 954862087049461892) (lf 112160789856286) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 4228309039) (lf 140754334679156) (lf 4228309039) (lf 4228309039)) (lf 17114587351) (lf 3490077)) (node (node (lf 1026919682631049348) (lf 9372081013107238862932) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 44535120453641) (lf 6125057700878335901710) (lf 44535120453641) (lf 44535120453641)) (lf 16040911047) (lf 3178857))) (node (node (node (lf 9740205138888510980100) (lf 9372080975723843518480) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 532497) (lf 1130511268676403222) (lf 532497) (lf 532497)) (node (lf 14430150867) (lf 1107975676206120996) (lf 14430150867) (lf 14430150867)) (lf 13798700558169410289718)) (node (node (lf 96217938911367) (lf 112163608428616) (lf 96217938911367) (lf 96217938911367)) (node (lf 4362543159) (lf 1044942876092203076) (lf 4362543159) (lf 4362543159)) (lf 1008925627905638600) (lf 9445881521099733975230)) (node (node (lf 963870385950048390) (lf 7084360467899201519662) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 1581121) (lf 1153011673687425032) (lf 1581121) (lf 1581121)) (lf 876645) (lf 3391803)) (node (node (lf 319497) (lf 882790748243132424) (lf 319497) (lf 319497)) (node (lf 128106595147973) (lf 1153040261392826382) (lf 128106595147973) (lf 128106595147973)) (lf 9224444023324234301610) (lf 3482023)))) (node (node (node (node (lf 1204359) (lf 3441023) (lf 1204359) (lf 1204359)) (node (lf 11745452171) (lf 698140415009931276) (lf 11745452171) (lf 11745452171)) (node (lf 15772262603) (lf 7969732112650693017622) (lf 15772262603) (lf 15772262603)) (lf 69826438324271)) (node (node (lf 80999653353768227677749252) (lf 138549069316126) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 101716973740197) (lf 1044925281758674980) (lf 101716973740197) (lf 101716973740197)) (node (lf 9003002018649834406084) (lf 1153055656166457382) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 17249001689)) (node (node (lf 79724123619464) (lf 139654889193596) (lf 79724123619464) (lf 79724123619464)) (node (lf 1400987) (lf 1130538759688732742) (lf 1400987) (lf 1400987)) (lf 6510321741) (lf 3318163)) (node (node (lf 10671546511) (lf 123157382692916) (lf 10671546511) (lf 10671546511)) (node (lf 125908377182341) (lf 1153040260990173192) (lf 125908377182341) (lf 125908377182341)) (lf 6778560549) (lf 3342663))) (node (node (node (lf 10000375941) (lf 139647641436176) (lf 10000375941) (lf 10000375941)) (node (lf 8707709974640019669132) (lf 1062934733606715404) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 130305886871749) (lf 1153012775078117412) (lf 130305886871749) (lf 130305886871749)) (lf 16577880275)) (node (node (lf 6346382602072256233604) (lf 116559910174766) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 9002857885867424645268) (lf 1130522264866586662) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 122610110881943) (lf 1044942872669454404) (lf 122610110881943) (lf 122610110881943)) (lf 1153056760913526968)) (node (node (lf 46732801187861) (lf 9371900838335818137628) (lf 46732801187861) (lf 46732801187861)) (node (lf 16980123837) (lf 1130533263338471512) (lf 16980123837) (lf 16980123837)) (lf 14832738461) (lf 3260687)) (node (node (lf 123158188507292) (lf 116561655005256) (lf 123158188507292) (lf 123158188507292)) (node (lf 15503909063) (lf 8781388846397831544844) (lf 15503909063) (lf 15503909063)) (lf 7047274535) (lf 3391835))) (node (node (node (lf 10134560903) (lf 7379562399781945344016) (lf 10134560903) (lf 10134560903)) (node (lf 1071952929991475342) (lf 140754333843470) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 122059348295822) (lf 9076680879959936892964) (lf 122059348295822) (lf 122059348295822)) (lf 16443547829)) (node (node (lf 87420906365067) (lf 116560447045686) (lf 87420906365067) (lf 87420906365067)) (node (lf 100617327796375) (lf 1044936279022436408) (lf 100617327796375) (lf 100617327796375)) (node (lf 53332287348809) (lf 1153056760107286632) (lf 53332287348809) (lf 53332287348809)) (lf 9445872513900345131228)) (node (node (lf 47832447049751) (lf 139648580960286) (lf 47832447049751) (lf 47832447049751)) (node (lf 8523341871) (lf 7969624018563054534664) (lf 8523341871) (lf 8523341871)) (lf 17114587295) (lf 3440927)) (node (node (lf 127005875364007) (lf 698134917183275016) (lf 127005875364007) (lf 127005875364007)) (node (lf 48933703852101) (lf 738668409583337486) (lf 48933703852101) (lf 48933703852101)) (lf 15503777959) (lf 3309929))) (node (node (node (lf 900799099506311300) (lf 100066027552796) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 12282405043) (lf 1107970730551590934) (lf 12282405043) (lf 12282405043)) (node (lf 14430134419) (lf 9076770951952484466724) (lf 14430134419) (lf 14430134419)) (lf 16577880247)) (node (node (lf 6420178585566483398790) (lf 138551887888456) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 12953526455) (lf 1071964473856475204) (lf 12953526455) (lf 12953526455)) (lf 1827037) (lf 141304359002305)) (node (node (lf 1286299) (lf 7379562416274619760686) (lf 1286299) (lf 1286299)) (node (lf 12953559225) (lf 9002758780282980319240) (lf 12953559225) (lf 12953559225)) (lf 942187) (lf 3375425)) (node (node (lf 7046750217) (lf 85221278613512) (lf 7046750217) (lf 7046750217)) (node (lf 128106595147913) (lf 6789140490831622602772) (lf 128106595147913) (lf 128106595147913)) (lf 68726792429613) (lf 3162487)))) (node (node (node (node (lf 872488965) (lf 86871082516496) (lf 872488965) (lf 872488965)) (node (lf 59926403964941) (lf 1130493675819008012) (lf 59926403964941) (lf 59926403964941)) (node (lf 15772246155) (lf 1153022669743390742) (lf 15772246155) (lf 15772246155)) (lf 140203773485231)) (node (node (lf 95118293049483) (lf 100067101294636) (lf 95118293049483) (lf 95118293049483)) (node (lf 103916265447589) (lf 1130537657895387172) (lf 103916265447589) (lf 103916265447589)) (node (lf 9003002017000365523092) (lf 1153029269094957112) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 16577667257)) (node (node (lf 3422740499) (lf 7895981168451274506268) (lf 3422740499) (lf 3422740499)) (node (lf 4362575925) (lf 138003205521488) (lf 4362575925) (lf 4362575925)) (lf 6241820701) (lf 3514795)) (node (node (lf 10671595665) (lf 116560447045686) (lf 10671595665) (lf 10671595665)) (node (lf 1026937276696404100) (lf 639588118269378572) (lf 1026937276696404100) (lf 1026937276696404100)) (lf 15638241445) (lf 3457357))) (node (node (node (lf 13221666949) (lf 86871082516496) (lf 13221666949) (lf 13221666949)) (node (lf 7449468971) (lf 1107970729880502284) (lf 7449468971) (lf 7449468971)) (node (lf 1062970472097464516) (lf 7969822192339821985828) (lf 1062970472097464516) (lf 1062970472097464516)) (lf 2007157)) (node (node (lf 7527046286980775231620) (lf 100067638165556) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 31339772698647) (lf 1130533259983028262) (lf 31339772698647) (lf 31339772698647)) (node (lf 118211661586583) (lf 1153049061109858372) (lf 118211661586583) (lf 118211661586583)) (lf 1153055660596461752)) (node (node (lf 117110136283283) (lf 7822194193255813709854) (lf 117110136283283) (lf 117110136283283)) (node (lf 12684992669) (lf 1130533264412213352) (lf 12684992669) (lf 12684992669)) (lf 8523620447) (lf 3277077)) (node (node (lf 3557138469) (lf 9298113888429124780108) (lf 3557138469) (lf 3557138469)) (node (lf 1035945575462789254) (lf 7969876222341210996748) (lf 1035945575462789254) (lf 1035945575462789254)) (lf 7986798663) (lf 3473761))) (node (node (node (lf 11208351879) (lf 7896125277042280857616) (lf 11208351879) (lf 11208351879)) (node (lf 4362461229) (lf 828747553519894548) (lf 4362461229) (lf 4362461229)) (node (lf 1071978770662473870) (lf 8560181053094384680996) (lf 1071978770662473870) (lf 1071978770662473870)) (lf 139104664330421)) (node (node (lf 96216999387271) (lf 109964048269376) (lf 96216999387271) (lf 96216999387271)) (node (lf 7010591510958326464662) (lf 140749837656120) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 123709622509781) (lf 9335178535360133824700)) (node (node (lf 118209782145171) (lf 7527172396562072010796) (lf 118209782145171) (lf 118209782145171)) (node (lf 12953575583) (lf 8559928836122088685576) (lf 12953575583) (lf 12953575583)) (lf 12986944728738600517712) (lf 3309863)) (node (node (lf 126455515504774) (lf 698139315229851656) (lf 126455515504774) (lf 126455515504774)) (node (lf 48933166948361) (lf 9076536752677232869390) (lf 48933166948361) (lf 48933166948361)) (lf 15638241481) (lf 3309933))) (node (node (node (lf 109960827576452) (lf 116558702215196) (lf 109960827576452) (lf 109960827576452)) (node (lf 16308953267) (lf 1130494776941264932) (lf 16308953267) (lf 16308953267)) (node (lf 64327403610181) (lf 9003056033251550101540) (lf 64327403610181) (lf 64327403610181)) (lf 16577781975)) (node (node (lf 44531361898509) (lf 1671244) (lf 44531361898509) (lf 44531361898509)) (node (lf 1564861) (lf 1130538759554515012) (lf 1564861) (lf 1564861)) (lf 1810587) (lf 17249050849)) (node (node (lf 1286173) (lf 9371810776238875213870) (lf 1286173) (lf 1286173)) (node (lf 1613893) (lf 8707691939896383438856) (lf 1613893) (lf 1613893)) (lf 1990885) (lf 3547567)) (node (node (lf 3825508361) (lf 1044920334828765192) (lf 3825508361) (lf 3825508361)) (node (lf 128107668906121) (lf 8560027921910960783380) (lf 128107668906121) (lf 128107668906121)) (lf 139104127639725) (lf 3449251))))) (node (node (node (node (node (lf 90119) (lf 3416479) (lf 90119) (lf 90119)) (node (lf 860169) (lf 1130534357481406472) (lf 860169) (lf 860169)) (node (lf 1044953874296258696) (lf 140747421122580) (lf 1044953874296258696) (lf 1044953874296258696)) (lf 139104127393965)) (node (node (lf 7453250302387237781643) (lf 95668115193886) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 64325255864371) (lf 891802896575283236) (lf 64325255864371) (lf 64325255864371)) (node (lf 134704470319301) (lf 7231952430489609371686) (lf 134704470319301) (lf 134704470319301)) (lf 140204310323415)) (node (node (lf 44531361882121) (lf 139652204838996) (lf 44531361882121) (lf 44531361882121)) (node (lf 1564851) (lf 972886381565771846) (lf 1564851) (lf 1564851)) (lf 1728715) (lf 3162371)) (node (node (lf 14832345237) (lf 116559910174766) (lf 14832345237) (lf 14832345237)) (node (lf 11953940565910847266820) (lf 8560172030501967134728) (lf 11953940565910847266820) (lf 11953940565910847266820)) (lf 1876069) (lf 3293509))) (node (node (node (lf 4630618117) (lf 105562780467216) (lf 4630618117) (lf 4630618117)) (node (lf 130303739125925) (lf 1130511268005314572) (lf 130303739125925) (lf 130303739125925)) (node (lf 59928820162629) (lf 7305658340891777351716) (lf 59928820162629) (lf 59928820162629)) (lf 17114718383)) (node (node (lf 95118293082253) (lf 117659287601196) (lf 95118293082253) (lf 95118293082253)) (node (lf 134702859460757) (lf 1130504672680280102) (lf 134702859460757) (lf 134702859460757)) (node (lf 65426915254295) (lf 1153051259327840312) (lf 65426915254295) (lf 65426915254295)) (lf 16443580601)) (node (node (lf 12013723795) (lf 7527172387765978988572) (lf 12013723795) (lf 12013723795)) (node (lf 4094074909) (lf 138004682096720) (lf 4094074909) (lf 4094074909)) (lf 15101305037) (lf 3227913)) (node (node (lf 15101075615) (lf 116561118134336) (lf 15101075615) (lf 15101075615)) (node (lf 1468229558448218118) (lf 6125057699778824273932) (lf 1468229558448218118) (lf 1468229558448218118)) (lf 16443547813) (lf 3391829))) (node (node (node (lf 4764803079) (lf 7379481334988652527632) (lf 4764803079) (lf 4764803079)) (node (lf 61026049777679) (lf 1130511268139532302) (lf 61026049777679) (lf 61026049777679)) (node (lf 1062970472097415308) (lf 1153022670682914852) (lf 1062970472097415308) (lf 1062970472097415308)) (lf 16443662549)) (node (node (lf 25840603750411) (lf 117659824472116) (lf 25840603750411) (lf 25840603750411)) (node (lf 93694038668630720082395158) (lf 140754334040102) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 9076798002144061571222) (lf 1062968266563715152) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 2056435)) (node (node (lf 810733704834072708) (lf 98966650126366) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 4362592303) (lf 1130534364192292972) (lf 4362592303) (lf 4362592303)) (lf 1843423) (lf 3375389)) (node (node (lf 125356406571173) (lf 117661971955796) (lf 125356406571173) (lf 125356406571173)) (node (lf 40136939708425) (lf 1153055654421626892) (lf 40136939708425) (lf 40136939708425)) (lf 15638257863) (lf 3195235))) (node (node (node (lf 7305658333200028598407) (lf 9371900831738748370960) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 532525) (lf 140754333892628) (lf 532525) (lf 532525)) (node (lf 1513254010118275088) (lf 972867685371740196) (lf 1513254010118275088) (lf 1513254010118275088)) (lf 69826975162455)) (node (node (lf 96217938911371) (lf 1572928) (lf 96217938911371) (lf 96217938911371)) (node (lf 1515577) (lf 138001863278660) (lf 1515577) (lf 1515577)) (lf 15101272277) (lf 141304358953199)) (node (node (lf 819742003734659206) (lf 9371900847131911159852) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 12819226783) (lf 8560027915313891016712) (lf 12819226783) (lf 12819226783)) (lf 15101321433) (lf 3424565)) (node (node (lf 2617548809) (lf 1130494775062216712) (lf 2617548809) (lf 2617548809)) (node (lf 99135754527527676485877828) (lf 1153022669206519822) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (lf 15906726059) (lf 3285391)))) (node (node (node (node (lf 1138821) (lf 3359103) (lf 1138821) (lf 1138821)) (node (lf 11745468587) (lf 1130538755527983112) (lf 11745468587) (lf 11745468587)) (node (lf 5167996939) (lf 7231862349700968775702) (lf 5167996939) (lf 5167996939)) (lf 1135037413930401964)) (node (node (lf 42333143965709) (lf 116558836432926) (lf 42333143965709) (lf 42333143965709)) (node (lf 64324987297813) (lf 1130522264732368932) (lf 64324987297813) (lf 64324987297813)) (node (lf 134704738771093) (lf 140748629082150) (lf 134704738771093) (lf 134704738771093)) (lf 16577896665)) (node (node (lf 9731956877) (lf 1835104) (lf 9731956877) (lf 9731956877)) (node (lf 1466539) (lf 1130533262130511942) (lf 1466539) (lf 1466539)) (lf 1663131) (lf 3227907)) (node (node (lf 1302559) (lf 109963242962996) (lf 1302559) (lf 1302559)) (node (lf 112713432342661) (lf 972852292208951304) (lf 112713432342661) (lf 112713432342661)) (lf 7852630117) (lf 3227975))) (node (node (node (lf 10000343173) (lf 117657408552976) (lf 10000343173) (lf 10000343173)) (node (lf 1062952877763674276) (lf 1130522263121756172) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 100344827939109294114947140) (lf 8707610890496253411364) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 7986896979)) (node (node (lf 112710479093893) (lf 98967723868206) (lf 112710479093893) (lf 112710479093893)) (node (lf 9002857885867424759956) (lf 91269867634726) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 119311441748167) (lf 8560181070686570725444) (lf 119311441748167) (lf 119311441748167)) (lf 17248755897)) (node (node (lf 29139004465171) (lf 9371864809538799108124) (lf 29139004465171) (lf 29139004465171)) (node (lf 8389107741) (lf 17181139024) (lf 8389107741) (lf 8389107741)) (lf 16980353237) (lf 3162383)) (node (node (lf 15101075601) (lf 112163608428616) (lf 15101075601) (lf 15101075601)) (node (lf 15503794375) (lf 738667310071709708) (lf 15503794375) (lf 15503794375)) (lf 7449944167) (lf 3293529))) (node (node (node (lf 4764917767) (lf 9371756716550672252944) (lf 4764917767) (lf 4764917767)) (node (lf 131403384938639) (lf 1062934733740933134) (lf 131403384938639) (lf 131403384938639)) (node (lf 14966907023) (lf 8560172045895129923620) (lf 14966907023) (lf 14966907023)) (lf 16980549845)) (node (node (lf 9961448974183116652550) (lf 105565330604086) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 101717107859607) (lf 101165472284728) (lf 101717107859607) (lf 101717107859607)) (node (lf 1777753) (lf 1153049062452035672) (lf 1777753) (lf 1777753)) (lf 14020088513050138345532)) (node (node (lf 7822230220957683957892) (lf 116558836432926) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 4228309023) (lf 140754334695542) (lf 4228309023) (lf 4228309023)) (lf 14967038111) (lf 3522845)) (node (node (lf 3691372583) (lf 139652339056726) (lf 3691372583) (lf 3691372583)) (node (lf 57730333745223) (lf 6789140487533087719438) (lf 57730333745223) (lf 57730333745223)) (lf 16040911015) (lf 3211625))) (node (node (node (lf 110510650499207) (lf 86871887822876) (lf 110510650499207) (lf 110510650499207)) (node (lf 1466419) (lf 85222218137622) (lf 1466419) (lf 1466419)) (node (lf 16309199059) (lf 140748494864420) (lf 16309199059) (lf 16309199059)) (lf 13798732086115580952630)) (node (node (lf 10671480967) (lf 116561655005256) (lf 10671480967) (lf 10671480967)) (node (lf 4362543157) (lf 1130531062973005892) (lf 4362543157) (lf 4362543157)) (lf 778333) (lf 9445881521099197104318)) (node (node (lf 963870386419851398) (lf 98967723868206) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 1441187619047702584) (lf 6789149491433807593480) (lf 1441187619047702584) (lf 1441187619047702584)) (lf 942181) (lf 3506491)) (node (node (lf 860199) (lf 1130511267736879112) (lf 860199) (lf 860199)) (node (lf 110514274869385) (lf 1153049057485979662) (lf 110514274869385) (lf 110514274869385)) (lf 1941613) (lf 3195253)))) (node (node (node (node (lf 1204363) (lf 3506559) (lf 1204363) (lf 1204363)) (node (lf 15772016811) (lf 738667307118845964) (lf 15772016811) (lf 15772016811)) (node (lf 13758980235) (lf 8560027923010472411158) (lf 13758980235) (lf 13758980235)) (lf 69826438291503)) (node (node (lf 81000834017446539126980612) (lf 139648580960286) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 101716973740181) (lf 1130531060825522212) (lf 101716973740181) (lf 101716973740181)) (node (lf 8117540287063797563540) (lf 7305793459875714990136) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 17249001657)) (node (node (lf 1204243) (lf 6346391615862070296604) (lf 1204243) (lf 1204243)) (node (lf 2056363) (lf 140750777180230) (lf 2056363) (lf 2056363)) (lf 8389402717) (lf 3326211)) (node (node (lf 12819095703) (lf 9372080995515052818484) (lf 12819095703) (lf 12819095703)) (node (lf 1026937276964864197) (lf 1153049057083326472) (lf 1026937276964864197) (lf 1026937276964864197)) (lf 15906709733) (lf 3457353))) (node (node (node (lf 11074117765) (lf 7084252365015470014480) (lf 11074117765) (lf 11074117765)) (node (lf 1062952877763625100) (lf 1130533258238197772) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 112713566560397) (lf 7231952429390097743908) (lf 112713566560397) (lf 112713566560397)) (lf 16577880243)) (node (node (lf 7526974222789667537028) (lf 1425454) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 1499191) (lf 1044926383417786406) (lf 1499191) (lf 1499191)) (node (lf 119311441649815) (lf 140750642348100) (lf 119311441649815) (lf 119311441649815)) (lf 1153056760913395896)) (node (node (lf 10182981059645083369476) (lf 139648446742556) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 12685058221) (lf 1130534362850115672) (lf 12685058221) (lf 12685058221)) (lf 16980353181) (lf 3293455)) (node (node (lf 123158188507280) (lf 117661166649416) (lf 123158188507280) (lf 123158188507280)) (node (lf 14430036103) (lf 9076536751577721241612) (lf 14430036103) (lf 14430036103)) (lf 7986864231) (lf 3318163))) (node (node (node (lf 11208302727) (lf 7822284257551779889168) (lf 11208302727) (lf 11208302727)) (node (lf 1071961176664260750) (lf 1130493676355878932) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 130855441318030) (lf 1153029267752779812) (lf 130855441318030) (lf 130855441318030)) (lf 16443416757)) (node (node (lf 96216999387275) (lf 1490998) (lf 96216999387275) (lf 96216999387275)) (node (lf 135801968418967) (lf 1130531062167699512) (lf 135801968418967) (lf 135801968418967)) (node (lf 53332287332425) (lf 1153055660864077932) (lf 53332287332425) (lf 53332287332425)) (lf 9445872513900345131196)) (node (node (lf 10256777044238822162438) (lf 9297969755648862617644) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 8523341855) (lf 1152998479547695112) (lf 8523341855) (lf 8523341855)) (lf 1843297) (lf 3490079)) (node (node (lf 127005338427527) (lf 1130480481410842632) (lf 127005338427527) (lf 127005338427527)) (node (lf 57729796874309) (lf 7969732108252646506510) (lf 57729796874309) (lf 57729796874309)) (lf 1908841) (lf 3178861))) (node (node (node (lf 900799099506311300) (lf 105563585773596) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 12148170899) (lf 140747555692566) (lf 12148170899) (lf 12148170899)) (node (lf 1089988771796639890) (lf 1153040262869221412) (lf 1089988771796639890) (lf 1089988771796639890)) (lf 17114783975)) (node (node (lf 1187857) (lf 139651399532616) (lf 1187857) (lf 1187857)) (node (lf 12953526453) (lf 1130534361507938372) (lf 12953526453) (lf 12953526453)) (lf 1810643) (lf 17249067233)) (node (node (lf 1302683) (lf 7527136368864564609070) (lf 1302683) (lf 1302683)) (node (lf 17248559293) (lf 1153012773199069192) (lf 17248559293) (lf 17248559293)) (lf 1594336947366314084) (lf 3408193)) (node (node (lf 466981) (lf 137997836746760) (lf 466981) (lf 466981)) (node (lf 128107668906181) (lf 7231862348601457147924) (lf 128107668906181) (lf 128107668906181)) (lf 68726792233005) (lf 3252619)))) (node (node (node (node (lf 1409359877) (lf 94567664025616) (lf 1409359877) (lf 1409359877)) (node (lf 3020201997) (lf 747682759690207244) (lf 3020201997) (lf 3020201997)) (node (lf 1679437) (lf 140747555340310) (lf 1679437) (lf 1679437)) (lf 16040943791)) (node (node (lf 112710479093899) (lf 105564659515436) (lf 112710479093899) (lf 112710479093899)) (node (lf 103916265447573) (lf 1130538757407031332) (lf 103916265447573) (lf 103916265447573)) (node (lf 9003002018649834291348) (lf 1153030368606601272) (lf 9003002018649834291348) (lf 9003002018649834291348)) (lf 17248985321)) (node (node (lf 5570224147) (lf 94568469331996) (lf 5570224147) (lf 5570224147)) (node (lf 4362575917) (lf 127553751547984) (lf 4362575917) (lf 4362575917)) (lf 8389369933) (lf 3547567)) (node (node (lf 12953313437) (lf 9371909859828724056118) (lf 12953313437) (lf 12953313437)) (node (lf 1026937276964839556) (lf 1152999579327774732) (lf 1026937276964839556) (lf 1026937276964839556)) (lf 16443613413) (lf 3178833))) (node (node (node (lf 13221798021) (lf 6715389541134645952528) (lf 13221798021) (lf 13221798021)) (node (lf 3154436111) (lf 140754333827084) (lf 3154436111) (lf 3154436111)) (node (lf 990904631520952460) (lf 8560118002699601379364) (lf 990904631520952460) (lf 990904631520952460)) (lf 68727329169461)) (node (node (lf 7527046286980976582788) (lf 105565196386356) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 65424767508519) (lf 1130534359494672422) (lf 65424767508519) (lf 65424767508519)) (node (lf 135804653068487) (lf 1153055658179723332) (lf 135804653068487) (lf 135804653068487)) (lf 1024123)) (node (node (lf 99516339626117) (lf 94568603549726) (lf 99516339626117) (lf 99516339626117)) (node (lf 16980091053) (lf 1130534363923857512) (lf 16980091053) (lf 16980091053)) (lf 6510338079) (lf 3162391)) (node (node (lf 10773348927599370608644) (lf 9371900864724097204300) (lf 10773348927599370608644) (lf 10773348927599370608644)) (node (lf 1646665) (lf 972854491232206860) (lf 1646665) (lf 1646665)) (lf 7986798631) (lf 3490145))) (node (node (node (lf 13355835527) (lf 112159850332176) (lf 13355835527) (lf 13355835527)) (node (lf 3154485265) (lf 137998642053140) (lf 3154485265) (lf 3154485265)) (node (lf 53331750395977) (lf 8707755005684329529380) (lf 53331750395977) (lf 53331750395977)) (lf 134705544077493)) (node (node (lf 9731956871) (lf 112163071557696) (lf 9731956871) (lf 9731956871)) (node (lf 9076653869361651925158) (lf 140754334187576) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 119311441764553) (lf 2089087)) (node (node (lf 100615985488007) (lf 109962706092076) (lf 100615985488007) (lf 100615985488007)) (node (lf 17114341567) (lf 1152999579059339272) (lf 17114341567) (lf 17114341567)) (lf 1585320401457348696) (lf 3326247)) (node (node (lf 126456052375686) (lf 698140414741495816) (lf 126456052375686) (lf 126456052375686)) (node (lf 57729259970569) (lf 1153011674090078222) (lf 57729259970569) (lf 57729259970569)) (lf 128108541542600) (lf 3342701))) (node (node (node (lf 1006739467) (lf 117658213859356) (lf 1006739467) (lf 1006739467)) (node (lf 16308920467) (lf 828752501791981604) (lf 16308920467) (lf 16308920467)) (node (lf 48933972254741) (lf 9076843009546522525732) (lf 48933972254741) (lf 48933972254741)) (lf 16577781943)) (node (node (lf 1140973577) (lf 138552156323916) (lf 1140973577) (lf 1140973577)) (node (lf 1548467) (lf 140750642962500) (lf 1548467) (lf 1548467)) (lf 1827027) (lf 17249050817)) (node (node (lf 10478164998020038606868) (lf 7527172397661583638574) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 46734412161093) (lf 9002839845076273135624) (lf 46734412161093) (lf 46734412161093)) (lf 1925351) (lf 3178821)) (node (node (lf 7046897701) (lf 1130531058946473992) (lf 7046897701) (lf 7046897701)) (node (lf 1044953874296258756) (lf 9076536755975767752724) (lf 1044953874296258756) (lf 1044953874296258756)) (lf 130307900154029) (lf 3187075))))))
set_option maxRecDepth 524288 in
private def p24510 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1e045fd802f00e6077411c8e1702222ebc5ea804d0f5f01fc711478188fe00ac26c87ab0f5e20043db87810ff60e1c2b7866c9c57372c61d8e2b1c52319c62c85c903be01e416d8033005e31b46258bfb094611fc47788f108da125c27a84c29c571a643528c6d18d618ac03c801b006600bc6258bfb0b260a3424183870e2a190a6e5cc3b1b9638a60f58c289b9731646098dcb07fa319c25285db03be389448447b1823211fc3a2c15709b21d143b987b09b97304c61d8c591c5230a415e88d105c61a643408dcb18cd38a66098c590b92077c03c802f1c4e1a946338e251b95389e5fd8c3b18d60ac414688c09c4b1a042644e239c3e377a710c3a71c3f033c70ec7330f1d1d763ae81d09c37141c28084c29c33088c4514e17805a044c0394e15805611fc08c838702ae1dfc39fc7ff0e7d0a5e14f82970635384e20984589c2317842fc4e0f830602da706c11902ad36ee2e383f11b75382e25d85109c13152c2884e078b721862702c5b9074d380e33885849c03011c6ef4dff8c660c6a6f6cded18d137f61f685de8f0f20043e385768e2b1c543c347f58ffe1fd26fdc72500d937e61018c3a9bdb080c6f64df78d5631ba6f1c0471bc601b26fac017017937ce34f8c6e9be30b440ef4def80460e1a6f6cc3b1bd71ab46374d8f8e921d4a337c217063519ae6c78780829f062c0a745738cde15cc3354de9804637526f2c03d1bc9379e2e48d549bcb0fdc1ce4de38e521dcc3ca8d9c9bc3060c01a8d789bbf16f425183a89bbb18ac3364dd99bb217623aec7b70eb9376e3578c6e8f171e2c3bf44b58b0618a2258c4b5096214426ecc3a71baf360c3e64dd58b2611f41c34805830a1842265c3ef1009132626484ff0995374e23684c68c6318c42d285849ba311fc1c34dcf8b4a122c6c34dcd806a060c6d14dcb894a23c26e4c5bd095a0ea26e3c05500f10b962e8805907790b8e171830705c93716024807f0015370e0188dc180b201e26dfc0cb1b7b1d6c399c7f70e6536ee25b83bc9b73004400681668e871f9c3a142b587fa01f2158c2b505fe0ac268fc54b075a130a68ac0651a29255e1b48d1e82df0c8c18e831f12ad05ae0b7801502d536de20984548c2304840a3460f8c2215ec30741cd8b5207326dac4890a2136ce04180b49b630d8c1b381e09b5f0d8416e4dad824205a26d5c5790af618a26d4c5a11a0d1e2e3ff878b074d369e0a182ae9b4b020c07a48158ba607823fec35b1a491dc617d877d0ee10b2616488150ed31ff43b44da3810602da6d0c46f0c751fbe40087ee9b3f084400c46e78dce18a26cec5c1074d366e02883a88fe31f9c3f84d9984ea0c6a6cbc03d029136562e785849b2704a425884769b23173c02b81dc9b1f200439247a58f6e1e926c6c78b0ffe1c8a6c5c3e5079627ca6c4c20f04a1361e1fc880580660e7231ac5850d8e18d4288471b900a1c6c6c2c7bb0abd360e3ff878a9b0313f4287843e9aff015403a4d7d8b1a0f5c1c24085841e021407a4d7b8cba1b626bcc121029102fe2aa836b0ddd02ee05d800f017d35de296838b087d35d619685f70d9d1de63df87c10ef11b6e362835f0a921bec37685cb066a14a436d8d738bc635926b7c5491add35c6361852f0c9e1b726b7c6c50df635b61af86ee9ad705c42af848102fd35a629986da9acf106436485510c361bbc18485ec9acb1b0c36c86db0c62167c2c2414b829600440a84d638062169c15181ca80fb01f4006807a9ac3015403d4d5f807a0e62386c00b0e1a1c2a6aec5610dca1d9e40787b8800300043b34d5b86d21bc26acc59b072d355e2ce85de9aab0b3c0ef4d538b92077a6a8c085049203d2295c1b70a5606c26a7c27d0635353629684429a97195c35c4d4984ea0b7a6a3c03d0299343e0ba8d0e8de31b143784d45807e00623f9c52d0a211cee400873a8fc31ffc3f047158e2a1fca6a1c5a9007e0e6a6a0c7b70f0d34fe0c385109a7b06540b3801701e91d66091831a8e331c643ac408782f6021a3b3c4d90ece0e1a48fc08f0122247a3d6c7e70f59343e288830503191d4668787509a77149c6904d2b9a561d4269cc61304ad1c863a887210f72158269bc5a30c1934d636281e10b9e174c3784d338ba6077a698c12702cd34be09081669a5b189c07982569a5720443dc4d29828204ec00c4d2781e6349610782569a4714b424b4d21882610fa68fc6c50aa2189c3774d1d8baa078268dc7830e5b1fdc396473d8fce1cf23edc7f70fb5346636186da9a2f20043c04d158baa077a689c7490f75344667287ba9a1f20444014d0d912e23ac0cf88849a170ccc67d47678f0220043d5474b8ece1ff43a546eb8d8a1baa684c78110021f3a683c5e30c15341610782529a0715944054d01811217bc67d4cff828a0e4c24f4cfd901e200a67dc20f046533e6361833f0c0e1b723e2c6bf0f8933de675836e99eb1ddc3a4c8070e911d96403876499e704b431e849899e309d4677c20f066e0c6a676c1710a4605fa675cce50eed1f1629186cc8ef716941ce471f8e3e1dea384c7090f8a15da674c1210031339e236849899cb201c4024ce38eea3386408875099bf205c3abc7c10ead203e408880e99bb0224119474d866e08ba38ec80f10221dd22b2c71d0e99158e0b88519064205fa277c56509de158a66dc5ed062a144266cc41908a5) (q (ReplayFast.packedGroup 6 0x2a3fcc3e1079231723fbc5d507791fb62e383bc8fcf13e422a47cb8a3235aa3e4c06110091f0602d8d3c8f7f1b2466d47b780c2390a3dac6bf1ae91ece3618d7a8db71b6c6b747a38a5a33fa0bfc17102fd064e0b98192830305c40c0419182e60642371c6c10dc51b8636086e08d9b1afc36646cf8d7e1b3a372c6c10dc91df61ed8db48e9f1df43a747738f821efa38bc7730e2d1ce63b987388e531dcc39444118f6e1042389c7b70e251e4e3db87928e6f1edc39b479d8fda1e723cbc7ed0f2d1d8e40387628ec3201c3b0479b900e1e6a279c81109e51c463f387108f331f9c3fc476f8fee1e8a139c80104e51c1e3ff87068aef1f2c2bb476d8f9215da279c7b309e51d8e3da84f288231e6420842fb8ede0bea3b0c76d05f509ce3b082728e231d8c139400b8e22002a387c70f00151c1e383800a8e271c4c00547178e2e002a633c04d1c09316602a8e1698970f447004c3b8d8e3682614c0511b39304e3618d6897f71b146b64bd58b92355a5d7c05d1aa104ae0bc812a8c771b1c31d46e98d8a1ba2376c6c50dd91bbe36286ee831b05d40c645ed8d9217b236cc6c30db11b5e36186d68dab1b0c36a419b82ee066a36ec6c30db91f1619787c496cb01846994a8d8aa2356a3f1c5d10fc52a2e0308de6817f1b1405f47b180ca347239fc53319f108de0268051179901ee187830905bd00065b2823718b231ac0268bd502221cfc11b8b650002015403d85d71ac21ec4039473f846e31646358051185201345ea8b650002015403d873f100a0b3c61d473f846e31646358b6500020154026873f17a920160b580e103b11ec601984e507fd1cfe0ca8073002205a2153c2a710091c2e397877e853f063c06942379bb630a403d80011be230ea118c231060208da000ce3916ca391c02b8c130002319c14f8c6b0baa0fcc0ee8e2b00f201f411c8df917f6006c01680f717aa04645d7807f019e1cc4400870b1b890a7e5b2800118ce391c02b8c13009e012462c8bd50baa0fcc713400180f6304c14f804917aa391c5b28057009e31642ea81dd151a2a2c68a82cb059a092418d82b71c8a31b42538df9077e0fbc39f8c4b17f61634000802f08f2054239fc07b0b622d941df83ef0f02312a14fce4716ca015c63585d503ba345416682cb056e39146368c13094e01ec2d88a8b151a38541df83ef189616343d88bfb005e01cc39f8bd51c2e0a7c5d7831b00fe009c10a80190bb2045c724473f96ca391c02b8c1300f6035c00c81170bb21cfc0ab4e479bb630a270acc6b1c8e2d9402c807b1c5601e45fd8033189616341ed8e149c8f391c5b24e498e1a1f3a723c4a1094e0b946364e4180fe033a6dac02b1b6933c61b08cf0849b015c6c885cf049609347204e438242390a722c05718d11d7e3b9875e98d731ac6edc1ef00f531ae5b28c2900ae01ec62c8ddb18ce0f3c2d98e3918d231b46ef87930f6e1f542ec8c6b00f5390e16d816c9c7700bc71d4e4183be0b2c18d4e3f8826110a66cc5e319b1376e6ed8e389c7b00cc71dc05700f134ce16d8d329c7301ec61dc20518751cfe39f87cc8e8b141c266429f853e06140a8814708f2045c3a24e318cda15bc2ec4e2985a2174e2e981da9c17154c209845282a30a7c0c281508f4f201c3d34db58b1a3742248c4911b69205603082db102931be2d983a698d7162c63586a318dd37de07580189be30b3c68a4c698ba637c25b2cc6916c937ce2f285109bd71b443044d5b8c4e356a634c20700f731a46f5807a9bdb12fc7054dbb80c636ea227c44f0a211f8e03184c107791f1e30c85770fc620043e3407b987601ec71448c78a5a126224fc6190aea19b203dcc3b118e01ec1df80651bee37b46f98c6b1c622fec158828d1c6631ac6338c4b08fa127a718c0651c55357629e8d5c9be737cc63448c798d2316471c8043118e2d9402a8057182630a42e08e3b18761ac434d86a718ce31b463584a5058a38c271dc8c71c762d92718c62b0cda38c43fc48c79c72003462c807b077e31a41e883c718ce312c35886990d4a166c6f2839d187631b46358bfb0562138414681f1118e30a42568061182538ee71c80571c511f6640087d89c7331646fb807b18ce0f0c62583bf07a238cc5b2445b8826144222bc4570a02116a6fbcdf718d138de2c984830c8538d60c781689c6700cc03c4e318fce1e441d54e2f819e1cbe3ff872e8fcb1fdc3f24e2d844616442168e109c5700bc03c4de58b363792713c1dd1bf3039403e4de5891a37923b5c8110ed60bea462c3bf00f101ee634807b1bd637b402b88c49bdb37e45b24d538b2e178c30647fb8ad60e9a03dcc691bda2d943fd807b01ee0fd403e475d805e01d203dcded16ca31a43fd8deb18b203dc61d8d53182601ec03983fd07f600bc6338c4b17f6389c61485c100a203dc0078011005a2ebc07d8bd5032a03d40b38d9d04720adc3ae87929aa703dc027807b00e6354c1fe83fb005e319c6258bfb094a1ec2713c5c903be0adc16d8c6d0b7a128c3c04d53856e0af46a947fb9bda2d9463487fb1bd60fd403c802f1be6389a6decdbd019d372e34082e28ff737b45b28c691bd61fea6a9cd5318511fee62c8dcb1c56176c1fe83fb18ce312c3fd88c5918a30a2711c02f00e523160f58c3a893f231424dc49b09ee127a3fdc1df056e0b6c63685bd0946) (ReplayFast.packedGroup 6 0x1cf46a883fb0f1a345c6068c0f1baa1a9c60c4d5181960efc428800118521e543af878f0e6617040268103047e033c06981d10e7a07bc03f8e551766346e0aa8c27822620ba39ec73d01a5214606583bf00022144613810307ea01641f78c2d1c2e30946b58ba7100f119c403880099ff164403f80270446025c68d838490a300040658d511af60fec62483fd18b6040c1df8cff175a044c62c885099ff08fc081804b19fd35461df83f500b20fbc70b810303de08fc0258c4f176633fe03f8429019e1cbc3cf846697ef063c3fdc55703691cf60c7873d03a11fe668b804d17ee2eac08c807f1ac21c323d5c7ab07e633fa3d5cc5b07de31323d4c7f90d4e2f6a26dc47f09b10e1e015847f09b61eac3d48d171b061fec1c34c39882610f2428cd51182230e415e88510d263192428c2e31c7221426dec17d1adb155c0d94d61900200945fb4d5780aa01ca6a8cc1118ca20bc34b8e389a7b16242ec4d338efa34ca383c0fd00fe10a408b877f0705045e3978707019a045c71a4d3390022e8268ec4a5105d33fe1fc8c4899f3104c6bb4c6b890220b2385c0cf0e160e0a60dcc11181e2e94026807f08521d6e3ad80ce97bf12b463f897f8d2a3202400c02719fd1fe634d8bdd058a37721f0c593070d0b960f78bd88197032c47941698aa60d8c0cd40cb8002032c0b48bcd00ae1fdc7198d6c82d3032c1f0800102d21ac406581eb179d05a66a88e571a79032e1f080cb000205a402b87f705ca01e471586a5003600cc0168e490d561ac47288dc500922eb45fc8c61189201fc08c828d0906002a172c16900ae1fdc0008e3319f105a61f081690d6200041f082e502d2032c03e86ab0226306c3fc83c1009220046118c25174e373c2cd8de500fe30cc6c38bf308f20464012828d0017002c09b480180020f841728169019601f407b86ab0226306c40081eb1ca120066f28049047e07ac5d48bf500fe0464012870f8e1e033a3fcc6ab18c90eae019859b073505a617283e1019600040b48049100225fc03e80f718d6355c08987f91af601fc11f81ef019e1ccc3c783ab095a1a7463f497f8b6a170462e4801984e0f2c61647f997660f2c5d642e58196000402c82e50fda356c1de85ad0ff2012403c807d006600b407b8d331ac201fc4bf8247100231fc1eb8c5492ff31ec1eb8c508ff338cc72343e180020f843fc8d1d17ae38141e48bd287c338f41f047f98002032c5ef8e590ff225fc024807d01ee044c6de807f0d36396c1e48c2b18ea170411f84ad019e38741d54e5b8d360124613823f1cb6318c400c2c51001396e2df869b18c52f7e0008bdf1cb30f8472bc0331b81303660681eb1815395660581ef182d394e13b812a9ca330e41e08c369c9f015c03b4e4d8b9e077c00c827b0255392e6358c3f03de308a4d6c4831359392660883c1181d1c3e399870e9c8f305c1eb8c0e9c87125c283843e8f172e9460b8c11181e16cc02680270f1633fa71cc4a5094e318a403c76f0f050f8640380590fda0f8462683d718e1389e5d284a5176138562d08e3e8ef7124c3bd4e0580b21fb26decbad07922ec25efcbdf1b7a0f240f58c2a9bb715540cd4bdf98720f2461e497f982a0f2460848f1882e021a38bca87151214420b4cc1707963042065c00100aa371c008801b006600b438b8ddb02d2063c03e80f7019636745cd8bd1085225fc5b28bdd11e22f5c3558bde92ff2f34614897f0f1d36760268d9d1c022d942e481dd0472034c39887331a2e1e3c1d3856b0b7a31545db8429070938060268ba7184a35ac03f80cd0eb71cc43998d170f1e0b4e3fd8384819701f407b8dc7002201540b4818f02da376c38b87ed005e00b4019801b00022f4c5d68c4917f201fc21481a5019617240ee823905a60e0c3bf872f01a10b4e23c847f09da316a065cbd3175a01fc15b8c271b7a012c11f82d30196318c39985bf0eb5379e2a98db69bb7015438b87ed1b8e00cc00088070d5600046328dc58782315a6decc2703d630e26dac6a5093935b65e983c117a11c5e03e80f70002371c0088033005a35b400d871717b22e6c5e8842919fe36863c1897f8ede119a38bc07d01ee01546e3801102da05a40c7897f000200cc0168d6d005e006c22b8da116ca0b3c2e781dd047231b4026871701a616cc399878f074d31b66368c389b4335ec0268d9d174e3094616807f19fe1c2c0664d9d809a30a43c78733047e034a6bdcc5d03de309a4bfc0011b8e0044019802d1ada01543fb8d5b02d205b41b1855308b20964209897f17b235d60f78bcc92ff35d46b58c31048625fa6bac1ef047e313c5d9842912fd35b602a8d3d1ac233e407e807f077a1fdc2d68d33009605a40b6818f056e0334399823f0eb71d6c0e84d6b974e10a46124d69986e10a45d44cf999f231741eb8c489ac32ecc1eb8baa87c30f841ea8c4e9ab717341de4d57987e0f2c61c4d5197b20f2c5e94d3d97b20f5c5e84d33985a0f5c6124d1d97ae0f845ec4cff885235f267cc3cb0782313a38bcbd918fe2ecc5fe804d0b7a01fc01283a70f1e1e5439980cd031e05a408b871691e3128c4784cdb89fe141c22a4c6d840a31723fcc7f918b60f2c6384c6b840a07ac61648118b9e0772403c80718b60f04626480787aa0f24624480589ea1f9a400cdbd03a11ffe2a38db68e7b0adc0b5400b8e7a))) (q (ReplayFast.packedGroup 6 0x9c000842900fe175c38385c903ba08e41df8457049633fc62f85e3012e304402482cb08fa318434f8c64812f165c02b8e1707ea2eb41fd8c4915122a1c2eb87070b9207740ef836107fa0efc0008a8b16ca0b5418d815100e2025c1538121030a1adc0a386d319e2182a04bc02708522fe423f83830f06319439686d3012e086c30541518002312470b8bad08522014690882a822f31342528c0e81a708dc02b80cb077e000406983a1009a045c7228e1702a231fc5d985bd01fa01fc1d3878f0e66033c11c8d9108ad054600081030002034c02680cb077e16cc1d38d830f9a1e3c3f287330f1a045c11b80571c2e0e8414f82db07f21e2c2ec85b300ae385c2b6858b0b1a15646298a8515061fe4628824d005e123c0a842db800201341df85b3074e1e3c3b780571c2e0e841ff8467083e00cc02685b3074e360c3e687910f321e3c3f287331c8a015c2ec856d0ade161c2ac839f08f20b6c2e78d9103be08e415b80cf00fe2edc713866c85b701341d387910f5a320c63984a309b10b2e03f84290e15045e00080cb077e08dc02b80d305960fe416d8103189e01341698bb3005a044c08b437586b20dea169c02708520b4a08bc0010206313c54a8a91099e01341d083bf100a045c1ba8bfd00560b4c212842112fe31fc2de83a70f1e1dbc2348869095612a41bbc55f0ec61eea169c4670f421e7c68b8d8305a50dd623285730ace115208bc0010206313c0268bb31a4201fc013842910ba119c5ef879f022e305a16dc04d0b660e9c6c187cd0bb216341028c368597000408180d3009a08dc02b80cb077e0dd463882cb02262ecc03f837718f6173c0ee81df0472033c399878f074a377c2528c7f05b6305a1bbc04d18ce090c70f42cb86ea034c1d080cb07fe08dc1658c711a3a305c1d0880519b60ddc63f84a310d10dde2e788150c3e31c431887b718fa12646358bfc85970b2c069437581a60e8406583ff009a08dc02b83bf0b660e9c3c787330596173c1ba811303ba08e4067807f040a2ea21bac2370066015c03942cb8742115a069c23700ae032c1df800101a6133c1f987ab0e0e385c5d680fd05c9034e1bb80d318ba0b2c62d42cd8bb219b43cc87d2859708dc02b8e17175a01fc000810301960efc22b8e4518c616c402b85cf1b22077c11c82b7059e30440248e39019e1cd439787990f9a38c2069c0cb0e7a01c4000823706ee015c70b81030baa37c40ee8239179a08dc02b85d51c8a077468a82cb059a0adc6f880d301960fbc0008e1702060efc24f8449089a092c043801902f21cdc26d812506e9136e0008e4d0ad6136c27b8bb31a4210a447e4737800213ec50e8a9f14d22a146908429094e27021bac31b0a220dd40c281510a4a06d226dc56b1a661e0c3c2876f0f5a119c2148ba5176e2e8425384da8ad7315460784a71211127e11c800100ae385c081849f189e2ecc013856a893f015c70b8e450e6e2ee42c6875f0f9e1f3468b87e10fea20045d28bb7176a129c2d8849e979b1eac3838bb1182a01fc40080491c5e1dfa2b5cbb3085215aa403c27d18750dde1bb8c6c88cb060c2b981b30aa611521bbc2371a2a015c2ea81dd06c208e406583ef077e000439e80f700e2044c4038a971526313c5d98027085233fc63c856b0892092c30f8627010e006413d831b19020ddc36987050aae34ec23286090f42161c68b83848ad731ec23387a10f3e345c3f083850ada15ac30c480781960efc0008205186e35a44038ba89773303c5d580491c812e9e125831a90a3085c2c2473d8002040c41847378e5e1cdc3e687e90e791ea627f850708b115ce209841b1c1d034e6d8877c81a3129c417400781a6001c068429f859e07640b58239053d156e282850f08a9156612186188927124c1cf40818ab2156c02685bd1bbe128c3c787910e661f943cc80d3019e19b42b980810aea18bc1ab87631026381c372477d8aa6066a39ec73d0b1a1d7e2ec82050b5e16c46218e4519051cf662885af0c3215b42ec47078e0e31741fe8c5a8e0f0fcc1fa8c7085cb20042148da0847f1df468485d8846f032c11f8bcd05ca08fc000873d02122e6c62c8bcb179a032c3838bd30b8208dc1df84a507521e443cc875f17b207ac3d48bce8ebf08fc6ba473d847e2f34065873d05cb2f5c1fe82e48e7b08fc5e6800101961c1c5e983bf03de2f641fd8bd118521e3c3b7846708522e6c0898c5910d212945e5470787ea0b9211fc0cb077e2144026823f0e0e30ac1fe83f9185a30942d9858d1bb11c1e000823f0206214402680cb077e1c1c60584a5074a1e3c3b7873d07f6309c0818d6b08cd1cf606583bf10a2000411f87071816129402683a5185a30d42d98d830f9a1764725858b0d4630ca383c103077e015462c8ba700fe1c1c1fd873d18591c1e5d3804d184a009c700818f1b5a2fcc23f87068e7b040c02685b3074e1e3c6c187330ede1f3406784671a7a1764121841f185e161c2c58c31186a178c6f58c32847f2144026800101960efc2e08c290f1e1e54399875f1aa20ff4081823f019e034c0e8873d00fe2ee460a8d1b17612ee6428804d01960efc0008c290f2a1d7c2e0823f03a2040c3c78733019e01fc0f580d3181a0554162882f02262ee45d48697176d3036428804d01960efc0008c290f2a1d7c2e0823f02061e3c39980cf0006) (q (ReplayFast.packedGroup 6 0xc541858c5d04ae04446218031186213f42878033088a0c0c18a8233061631741298a3902ea141428581bf18c228940fd81f715da2b247228a8b056a2bec5358ae9098e129c48e8961011e210a0dfc315061631746218031186213f42878033088a00bc129823900360c0c11981bf143210b46368840837f07dc62885910bc205d448d85f90fae1f743ef87e11a821c6430c8389037e16b42db813503be29741688a649473143c27e8a39140a088c0198af498e3275408489f498db04240004c6198c200fc01989e098c327b40188a8298bf042c0828a2a98bb317462f8c6118cf0c0c18a823318cd31ae29f8c0a98cf30c428784fd08860004631c42b1145317e62f8c5d14f607e40fd81dd0b9227f2630cc5f18ba28640fc89d498bf317462f8a1903f6078c5188c61143d317e27e850f188600cc2228303062a08cc62e8c310066318c62f8a8298c700cc0fd81e3114610b45768c6115512bd62228c5f15e931862e481dc98bb13f4287817b02f235142228c4300620c0c18a823318ba27540f68a1f03ba17241038a3098bb088c62e8c5f885a258a62ec9ed03da2aa40ee85c9040e2bb262dc3e515c930c662d8c311469316e10f82231531315655781e30001314e1a4836e98a33144215842714493146515842d15c929ee53d81e303f2279253dca7b03da2782627cc4f03f607bc53d4c4f9526078c55b4c4382f205ec00c4c31844228623d9c52f06761eca617c2a3038d30ae0498180984f16842cf8494984b153c3408163098d17a636485e90a2105160a286570935306e0ad81610031196e10a82568c97192c32d8584983314640464c178a320234689855e982b14640468c119a2615822dcc5a50b720e74607c0af031930362838501098d302e0c98bff9a56157a5fec80f19c20d5c5e681930c26030422e4bf98a961d1422e408d865602340c049498a7a14fc4a44bf3996a2e441e38cc097bf12cc22a4bdd86821b625d9c53717652f6e313825484b319e42a686ec84ab0964184825497b319e45464bd786d21bba5dcc52917712f4e1db8db697a301740ec4bcf8fc61fdc16f4bcd86ae15143724bcb8836021a5e4c5a303912046096881097731c0468c44b58b0212d25dbc63702452ed60608d3897670d0468c47b58a3e1ed25d8c3b908ad2eb637e8bab8ca21b625d3c41b01b2021a5d2c1d31b5d2e861a586e297370ca431f86cc9523028c5484a95841e0394313836904ad2a4604c8018951309d41574a878b420e723b4c66302a60b8a3aac7690ea929a62e781da9487203c3724a41845a286e2d181ca942f0cbc291897f8bde1b3a462c46d098921a61da8584902318f4157480980ba00622aec80b0ee615723fcc0ab04651f961ab86e319be064a3e9c30f045d1ebe184822e8f5b0d6c12b47ab8cd21b8a3d0c2710ed51e760708256886720243ce84328f3f08b410986088f33054c33182e08f1b16740e3478b8b3a1e0601881c88ef70fd4702475f8b3637f23adc05b19d1048e091828081a70174069473d824a051a39bc5490dd90f8624183e0819701740654735806e0722318c5a90c6115b601d856c8e5b00340e546338c660a020a7c035029d0b2e2d4803f05951c9e0308d548e1700ec2d382a903951c1e42d83ad10d11b4e2d4803f073d18c601f839c896712cc25785108b7300f43bd444f8b360e6a225c44b089d15ce0c1810f1b6515be3b787268adb16742b5c2a10395159e20a85ec8ab3171c2ef44db84ea0b8226cc07f048e033a1cdc3ed07350e9e2ea81dc820f16e4023801d020e0e9c6c6806c8957015c70b44a9822201f224fc10905c9123e2d381ca88d313d42634465866e33ea223c031118911062ce81c8884b11b470444218062355a1fec05300e50e1e016807485b712941e483a88597077c0ee81cb19e20722153c5a903950a7e12e881e849f16a40e4424d8a96384a125c03100e508de0868072830b110427c8446822f175407281dc81a7093c2e781e08197093c408408186c60b82004c08101ee002411b8057000201cc01681091735025e3228584810300240698bd3012e2f2c0408bd7094a2422040c00901960fe45e883fd17b2000411b83bf0101025e00480d317a6290c520823700ae032c1df800116ca385c5ee8b9b0b7a025c5eb84a3022e17241fd81dd03be2f4415b836105aa009c417807104962f6c3c08bc9030a0a9c5d3424b8c56375433687990f09045e004823701a6015c22b8bd90b9e077c1678205179d025e1df83fd07f2025a069c009046e032c1df800107ea0fbc04bcbd917a2020602b8e1705ca2e6a004c001020608dc06980571c2e17240ee823901960fec1fa83fd077e000404b804d0102045c0048bb100fe10a4013875a8013015c2e481dd0472385c08b804d03be0adc1258e27174a0e943c787910e661d0c067800902ad092e026807f004e033c60d8733094a1e3c1d24117809a045c5dc8e1d0749020604b804d000208dc06980571c2e17240ef82b703ba08e406583fb07fa0efc5b28081176231d403f85bd1c410206026824b010236b40c780071b3a1ccc013878f1bbe2eda040c04d049a285c50d8ba1176e02041c3424d809a01fc01380cf05961ccc23f878f1bbe2ffa125c04d17561ebc62a418580ae00bc090825702a3085400c4097846e034c06583fb07ea312402b8e17175a) (ReplayFast.packedGroup 6 0x28c2098c50f0042022c18a8505061617240ee82570262114a24fca2b043e00021c1c49f144904c61fa8df881171c343358303062a0e0c11681310f7e022c5148717021221123dfc70d0222008238bc50f0a0a13f42858a29043e1c5a386c0210e1a1d7e0bc817b00660062386c31506060e0c11681bf0a1e141427e843f189e354c22c47078de61b62335c3a10706258462781bf06060c541c1822d0e0d127e10f8a82838f143c1d081c6870700840ddc17902f60342098c02102f205ec62a80d180620062045c315061605ec0bb80f508a2094a010c13113ea0344581802118be143c282845308aa022c6f180cb155d022e0688131160627d424f808b037e0c540bc830302f61f5c1e3866b15ca35141164131837e127c068808b0a1e0c540bc83030a0a05ec0dd841f0262317c010845308aa354c1168d450fba032c1c1842915c2378c55443839452378c50f402182f205ec0108d4514c904c60dd841f093e034404581bf0a1e0c540bc83030a0a05ec4ea842913da35141168130837706fc24f80d10116165c28781790a0a13f40bd838313aa27c40dd89e11a8a10fc4f68027078225842f1860908aa28443688a090b260e143bf8d831852032c4f241bb81a2143c282845306060c540dd822d037e127c068808b0e0f165c0bc817b0b86354c6c085df071e0062335c5970bc61efc30543f18c26114a1c1c49f01a2022c0f682030a1e1414229845501962a943568ac48263354c229408b8a1e05e40ba84fd02f628c44fe8b1f1616007462f83cd008e0fc4335821f1526351421f840315da249c0458019007629846fd8d170e1a04c41c1466b946227f458f8b0b18be0fc402383cd003a143c0bc817509fa05ec0fc8a931a8a10fc2018aed124e257400c803b038229844c6813500da19ac1c143f182f205ec214870715d9034624f817902f603444fe83f10e0f35142b7c1f915250fc624f80d1163e27f462f8a3102f605e44c1801900362bb41ec842907e215bc53943f19be229fa068c983037e034408bc5970bc636542ea850f09fa0c442858d150ebe19d421f863b0c8a1822068c17b02f2260c00c801b0a1e0c54282830b09fa142c502843f07e237c41d386b118d2095c26387ed022e1f7c62f8707163629bc0688b2a8e0f0efc42e8ae915f61c1c535485d90ba28b4214885e90bb0efc42e8a3d14ea10a42b7c04508ce15bc036485d877e217c2148a150e0f129c38347df8a0a142c263850f09fa10fc4ea89f513da277c63889f9141a10a4253885c87e328141f88a230d561f7c4fc89f507aa27b2511ca0507e2284457f83d9165d1f7e3ef8ae907b22c6a3efc3dd07c62b921f8ca5907e20c0c18587df06f613f4282856902ea05dc0da47df95a61f7c1018a228fbf2b4c3ef8203159d1f7e5698a5907e2143c27e8a05087e1f7c1018ac88fbf1f7c21484fd0a161a7c24a8203137611f456d4ad38a1e13f4502843f130627544fa89ed021210a442f81170229296628784fd140a10fc52c89d513ea27b421489ae94b3260c5ea8a388fcb15143f24a05930617543af498394b227944fa89d515a6171c0df850f062a05e418584fd0a1605ec0f58a7b13d235142b686b1087e27b44ee849713f210a423f8ab304a6281412089829567165c188850b0bc61614353869b0c752966569850f02f213f4285817b03da080c53d8a1f155e2a946a2856d0d6210fc554849714b22acc214847f11f12b4e24f89fd03da2ada53fc20315a9299600e802314491c0e38181b294bb212414f8858947307e41018a7e92370bcc15747bf860613f43df40218042007450c47df84061f7a3eec91b078e0f7458587dd160d246e5708aed07a22ba43558afe893f127c0bc817b1236351451c83df18b528e64fa83d713d9246e1038842893f081c48d89ed13aa127c4fa49618a1e1414229491d8212368248dc17902f63514421c1fb13c1184601e86109083178c6ca47bf8d4a1efa3f0c5c30b8e114a3dfc6ab0db10e2608484291081071e2828454837f06fc62181c7140200c4181831504660e245788a3518622c8c27e850f088a10a445141c7837e0c0c18a8233038e081c59d41c783f22a642ce81ed0406071c55d8ad90b920bcc0ef4389807e00cc54c81f9140106fe6218303062a08cc0df838906060c541198c43037e1efc1118303062a08cc28784fd0886318c4fa43898f7e143c27e8033088a00cc11183888f7f143c27e89d5006600c42228c31071106fe3df81bf040e28c42e18a3106060c5411981ed03f2080c50f8a191446077c2ce82f3038d1efe0fc87be8fbf1ab456947dd8d562c5a3ebc7d716060f8c58347d7879a0f4458d47bf84460c0c18a82330a1e05e427e817b18ce3514222838998a2228a15ac42d19fd06fe18183150466143c282830b09fa142c3df8c5d04a606fc0fc820704060ad4188850b143228c4511859d0b9231a41c442b589fa143c62185050a161efc18a830b18ba094c0df81f9040e080c15a844504ae0c0c119810518a2088c07288408e331f746a0838487131614617863a856b0c44285803f15260e2453f41bf862a0c2c62e825309fa1414287850b0f7e310c18881bf056a0df463081fb03ee27f44f483898b92166c63485850d4e18ea15ac1bf13aa088c181831504660c2c62e82570a1e13f422289ed085a03946388840837f)))) (q (q (ReplayFast.packedGroup 6 0x5c0b64aa980ae0762552c29506352a862aa836b0de12a660a1818c8c47188c2c24a938426159a51ec4e914792a1e33d8a8c95070d1467b4a7f8e3e0dba53dc543032529d60598e3e94e70cf4059823294df0d8c18d4a6b82aa150c0c84a658a0e10f2530c337028602cc0c64a5989d2050c51e4a4f8a460232525c24f039200c4204438d871a16aa51ec38b093528e62c2867503aa0b7a51ac30f046919d633a867f0b09020613a80809463152c22c4a2d875a1322169c3c105a5062e3608d5c805300a40c5491b8cae246a2dcc5a50b7127b620989ec8e2f16bc69e439b8e2e0e6a15ac0fb0569041e1e6810685b7013c16d402b80563742506c32b141920462a288108a830d442a04a2b8a8e384a4ecc54713b1249e19d892690bb0cbc42e48438aa2210a514c5271c7d146e28d8b9a944b0f746f443e180560f82511c59d0395287e0278dc893eb154c4fa44938b4a124a127c03f049d286619a8bb8942b14dc5ee43ab87f60eaa3fbc0650fed073601f81cc94230d5c670880f0a8a20440c8866302a6131a506c521185528260a0818c923709d40a1891a940b15144018ce1101e064c500c243179920461ab86e28f570cbc291874919ca05fc40887c48a8315043d549f98a920d9437645b9872e14d42dc42c18a8a3384407819105821b8a386c5210e1927d61b380f3033527c629e855e93db385421f49e584ee20224f0c33702ea029c67884fb0319277e29d85190abd27765178a2d0a2105a60b1816893b3149c2b4400b80fe002a4eac4130a66181c221498d8abe260e3b386e292c315541b586ec924f194436b480984a6095c04188088fa70cdc3e982ac90bb148c0c048438c4219dc374482383021d3c40686ce8cd719ac22c47ed807a124454347e18c0e304a3efc61b0b091f762ab81b68faf1c840c9470d811e0602335cda500be114a2b7c6771c0510e61b58dda886b10d421c85108a1f043c6e6418b89020a3c09b414f806a062c6fa814e892700f424943f58ef6152c1fa859b09960eac296846d08b50e6e2cd83ed073601941ce87ed0a0b14b4209842486170c2c10381ed17c50c2e5ac81ef16b90b9632786d8837f02ac304413180a61152045c823026a206a023c50506160c44285863b0da21bb2021c1bf0116010c09882e50ebe006c032808b00860b943af801b0262017402342e5840e15ba023c0430a1e1414023845c8087022c335804313fa1d7c42140478bc6022c188850b0262173c0688727040e07e45858a4b14e62a4c02380ff0b461d7c00d8a31001a007403f8d9503960a841518a610c76046471482390e1d03461038a7e811719ac28785050fae1d7c00d804301a21c3404540d18d360b9433587d70ebe010c00d80610116034400d80630a1e141402d845c85cb143c28287e10fae1d7c00d800d0b2e072c33580430fba1ab406882f305ca0c54185805d04ae076a3eec5970fae1d7c00d800d039619ac021831506160c4428582e1011601740ed82570bc61614324863a811707b4045475f806e1d7a3ebc66b0fae27840fb89e90d5a28423ebc1f914721ab455047bf88fe235238ac7151c6d1d7e2d1822b039119ae335800d005a006a335c66b00e6044c00d466b8a1e141408bc053022d13f618a830302ea05ec05b80bb006e08ba0dfc75f037e28d43358315060608bc08984fc8ebf280433581f915311c5e0bc817b00ca006227ec50f02ea13f40bd80bb016a00e421e466b837e28d40bc817b006e006438b850f0a0a1154029866a8e2f0164335ca010cd6143c28287170e1b01743864717837e28d424fc037188506fe04481bf149e1c5c24f81ed14011c5e55d805d0035127e0df8a4f0112127a0dfc7171402030428780890a0a115402c81be8e2f030428780890a0a19ac00d870d80ca1152335c1ed157515b62a28192893f014c0df43a78bb2342440043898a460cbc36742e583da2b120e3cce306dd06ee03283a6826307b41038ab6822f016422a408b84062a92021c01b001a010c4ec805d01160c0c18a81170116006c02189d900be01744f2850f0a0a07ac4f4845301a3170c559408b8036010c4ec805d01a22792021c01b011627c403289e5008603460f789fc8087006c04589f100ca018c18a81c713be275403f8043001a0c0c098859701a208b40dd81ca838f27940f589e883770a0c358856d054627e44ee8a0909020464005c025001504c600d808b13e2019418a800d0606045e11980d1888229ea045c0c1038d00860ba81770365006e0df808b003603440108117163d0086010808b01a2006c2e781bf03be04c42d18031039608141798ace82630e0c068c131037e022c010875f0036045c068810902f205ec00c803107120b9401881ba87130f5c0dd4131837e022c28784fd00421d7c21f801b022e034418a8179060605ec5768429003200c41168a93043e228a08bc0cb0a1e141408b40d18116006c0df850f0a0a032c0688a31022f045c22a40d1804205e40bd80d103f6286200dc131004205e40bd801b163e0064018838383f6000200dc02102f205ec0688021011604c400d850f09fa1d7c21f831506060c2c1168961074e095c33581bb01ca0e220ddcaed03f62a0a00dc1bb093e1d7c1c1801b07ae28c410f8a9280371d7c1c1817902f6006400d866b0212087c2148a931b4235f2335ca1903f6) (q (ReplayFast.packedGroup 6 0xd6c1998e5e852309c41484c5586963152743c8190dc93a0e741810902162d5a742c0ff17253a0e5e08105172509fe363827f063502de00b8011016d3a06670880f176939fe25b84549cfb193c39f4e6b99da1f140968e6a9cf71d2428e4e798a3a340c28d4819865e204c40c8a7f9ca229fa73bc6ff1ceb0bd41bd42e58a5e0b92149c135052539ce2bc86289ce315bc609c5330c02193436a40978a66304c36c85fb0c02025a737c5c70b0939b632786d49cd718f46e64bdd86ca2f7257ac3650cf61be457a4e4d8c6e3932728c32f1ca139a637c895685930d4433482c90a81399e0e982509ccb09ec18d4e63806e288a61dc64718753986670880f0f320c3c5da4e5f841e340440987531769397614787c48ca7194c35e451d864e147409a817e9cb71ddc72cc34506dd340619785230e9233946804bb586ae2ed2535c34f14d5340642e8d010d9d395e1078e0386ce380a72ac74902fd0a9e01f82a69ca31d246728ced051b0a343e24e4d80220a023a5c35b06f50a4e3a582929c93194c2c2448f806e123a723c1fb03f22dea718c037006a0aaa696c3671a59188e30e8622990738c464180b89c8300340a44e3d8676375436e4e399af2378a71bc2af00760ab271acd7913e91cd60c187349c63004c00680b885830d4416087469c5f15141ab81909c530cec32e852f0db915b61ab856c9c4f14b42228507093938866f180310555270e2fb89c29c3f15540798e1d8826189c22c409f842a027c4784e15875a31c62a58c709c1f184c06082549a470e2c6914ba582be2e92704c59f0c15315662a86e4979708545e5475588321092163c755058d378e1558de3039128e613a86550c9228e2337c6c90cdd381e30f86250b0938160af81590031380e07989f51c03077c03082509bfb14b46e64dfb86a2151440882c303211fa636387e883bf095c12885cf03bd1c1e19d86510e0d37e61b585550de210e426084569b2314dc5d98d910bc602fa6fbc6510de62852595c53506722caa6fac4750a2137ae2a58d3890d3116422b841910d131e61b18c789bb3195c2988dd88e6b378c39a82aa9bd3336c26647998a8a0d5c670880f0f31378e15585a7055d377e33184cc9bbb018c0b64ddb8bde38fa537c27514dd37660a18dcc85f71d5c17d4dd5855a168c572421984320c6a6e8c37b06ba06ca0b3c05b02cd373e37c8c7c9b9b13846734db3807236ca6e4c54f03350b8633d82e09b8b36940068db299d733ac3e24ba3811e2e8a5b0c52d087907fe5b78b6103fe2dca6d8c50909f6125a6d7ccf506dd36b60af81591b3d369e3ed87d084b72f2c312801903ae096a6cec05300ae09426c8c961017e172c6b247af8f5e0dea6c6c5cb099931d66ab8c7500e535f61cf86d3007208b263dc337038231ea6bdce23005e00540a44d758b9e18a26b5c09d010d35a6197870c9ac3080c10381ed1911313e3098bcc972f0cbc6764ae988e619cc3248ae89717104c69949fd86ae15146278bcc93d32e5c0fd8b6c81a303444fe820513d10f161e28b8a9abb11442644b7796ee07bc5cb4d5584ea0b7267bc08919ed208e19785231045354e01680729aa32bfc3be4d4593d608144ff4d4189ea13e422e4d398826117269ac0851b4a08ca699c3ad1a3b152c2294c6398c62dda530c53114c1346e30984569a13003c07a46ef8aa2210c3ef86ee8a87150c1ab854102aa313a67fc29b063530d66458b7703fa30d267bc56510b933a619b81c1027e0aaa671c05502d9337e02d80848fa7070c3e94cc180aa014c0cd4cb580aa355c641c01102d931fe02b81de98fb19ec4b0448588fa32721bec37d090931ee056822c98f31a040b182e0953314c454c4c7580a61df2633ca6918cd31ce28f842b0d9d2f467148a690f6207645e8806117f131c666d84c498db174c3d881d900c21322633c7b117a2115a631cb6d03d22e5a630c0f70371316e13a8c2b19e21b1c62d40d38aaa0dac0694c5f84ee04841554c5d86461b3262dc27519e20d843648a389763172c34448158c4a00640788bb08bdb085c2f64401875a1002069c81501a62a8262aca7f103131461d6845693cb0c1c18789e4989f337c0c8479990221e640c84c438c6230c627b85070889307e1a58c1e976b2f345da856c95c3189c5704c2f8d92084c18d4c2b866e070c614c65505592b162a28ac4983f200c4068be3858229fa5eec67b15e92b560598ad497ab070c32a82b095ff03bc57f4bb98a461b3a5cdc26f0ed52d761a9819281e303c46fb4b5982f209dc6774b238a460cbc591817e9677177432a86b895db03b457642bd991e307c15e8ca2965704fc6074a7b818a0d4c53d4b239a061f1238ac62b0e292c7e03081dc963704e409f8018962f093c24d4b0b8672369a583c337061e0a6c1164b03828606e257fc0e90031205640a8d3500ba10e2516c4e51459034e0698d3500c2066a57dc5351c7d2bd62a886ec95e30c3c18082ac95db039c00c4ae984f218ea38ac71507c12b9615682af00760722570c3691a4d17b620c85ec95b709dc00c4ad999de09e42c24a658a5a0e2c532849495ab14d40c64acf84a62b3c12b4219882a105c10c4ad3806e1102567c05d03bd2b260c182308fd309e418d47a58f4a1fa2562c0c5032528d651a82b295770c6c1098584956f101c1ff80331aad2ace01c839e955f) (ReplayFast.packedGroup 6 0x11f4133896496d3326461e8a69037a25941bf896294d3264c1bf899092d325a44ca47e3837a25a426b896485ff0bf417f87e30fee0b724e1cc4907ba345461b81e7190d1ebe5bc847d16fd07f6349868d0b2e07f4778891083fb16742ee869b0d321a4c3d7847903fa06bc6208ef683fb1a4c34c868d0d3617742ce859b0f5e01f40fe49c199a232146558cbf09a607941bf83c31382325477d8cc483fb3be45c4847d173232140fe8caa8f5f2da42cd85970b3a177434d868d0d321a4c5348c9712061ebc7788f031d2606bc4e14f0396fa2d82749c49b025a2df477c8f0317123c1c666cb6107aa3a4a5c4cccd17113c1e28b85610f761d245cb8f0583522202781c53f1dff068c4494c979df23bfc4814c4987ba0f4464b81fd18913bfe24d812d0cc63bfc479890909aa243c0d681a71102224c291832f02fe1d1c670880f14d6235c33d881112253bfe23684950a4a14b4487885f11e620c40358b9294d3166c2ce85dd0d361a3434c86931dfe240c24d802f00f2005401781a914d2051a5bec50709f212525b4c6930d1a1a6c2ee859d0b2e166c5be8b6890bf3c0c42d845f10bd3c0e2318461135d3bfe2ee807c96d301f45b44b7d96fa1ebc0d78eff119229a61988a6906f53c0647e88a90126220277fc90f11fa22a447981bd08be0002620c903121e135c4794b7d9dfe2da65b4820303f231025b4cb6903ee2df277fc1130309260e29e89829dfb14b424a4ccd98ae07f464e428b800233341458ca29df71a0468a4ef9994a31dc0fe8b949def31dc0fb8ca49c83005472047af86661eba77ac0ab04613bce26b8cba98cb31941e18c569de30cd436b4ce78e021b6226ec52509ba339a6f9cc270c121b246f949e584f2381c4f24ed78ca23b5a6b3c6f31acd3a7e37f8e9e8dd70da437545678bf6159a32cc6010cb21b72777c4e303653ad6193817e9d573ad422b472d86aa26320edc1db03b215e43964d2786ce349a52cc65714b12f2e19f8eaa92370ce448d45ed81d62f2a18ac61f0bd90c0e18a80430bde0c0c1194bdf8a962f7a5fec54517f92f3e0318bce9ddb0ce458d8adb05653bae46e84d711c136be1908dae84ff05e413f47d38b321f4a502c34714093b5629e8ed50abd3ba62a980e31c253b9e19686cc9dcb06ec5b74ee38e923b126d7cdaf03013b8628184548917122c1574eb7818a3ada6c2c53f1b09340e68187b499bb1eac42e830f19b93b7e121856c9dbb1fdc22b4b5d818a2d725a9c0ff01f6040c5a94edb8a9613125a8c10b02122d42759c4ff1d6502d603183bc8027004c00680b4840308042b045d58baa161275aca3107792a9621d8aa4905f20bc4144a359d6a20a21ccca3507313b6628384f909313b5e19d86dc9d773aec40b49839306158276aca430f7129a618382fd0559077653481dd06c6057c3be4ed38f6205a43fb4ed18a2a144c47c4ecf83c607e45b84ecd8a6e1b72765c34b03153b26281850d08a53b1e1878275159d2a6619c8a9894df05dc5374d459a8a080c1038ad69d8b0c840c04eb589ae20b2417c4d5105d2e3e19c8b1b15b63ad25aacb55171e04145df4b7b840a2dea761c5990b3a0ab25aac10b02122d526b0c8e109a2238a695c90509a2242a616c5170a262412495c5190a2a144c4954a35807e28d2611c0f30365192e19d864b0db9263629e898c96df35845bd81ef040a2dba5bdcd6116e607ac5bd4bff8d460aca55dc33915b62c6c15748db86ae0d3c46d497586a607fa496c0a500311e062d187808f4b1e9423348558a2e146428a892c801f003c00680f4908f211c136826312e9211e42a8261108d2ace19b8aba9267145c28c851312651bc617e86f0872f16841cb4aa58b422aca104c02f056501de02c803100ed0806695819083ff14fc5ff819083eb0a7455241e9985a08240fa81e9040207fa104cc2d041207cc0ff41f596c607d46114c2d985a3b0c0f281fd03fd3b0e64481e716f530b661f8c2d03e22d9a51ac337007200f451a4ec1861e3afe18082b29aab016c02e8d549d7b155c0dc4ebb8ee6158275cc53f06921f5a75bc35318d526f628b85150a2626f275ac18d003213dc0954c0b8a7e0d246054eb38a0e1172758c26504d62262557c013155d2ed64078ce1041e0d845da4e4989ee18ea6c7c51d1b1e29aa323c6471c9139c620980ab1a9939b62978e6c9acf210c2a88e710bf6359a738c0971ce20bf43764eaf82ee3abc0cd4bb98b3e18323d0c32f0e92339442e8bb901121e8267eccfd0d9d34260298d0900e9078603081e09d5f0b5c18d4ea981f22f020b3cead02cd36461a08d9085af0b5c7544e4d985e39340e54ead802e005407a4eab8c06193436b4ea9824e18de31b828095ab0cf456a4a098a620cf40568a089d4f0634385822c958b0d545624ea58a9e374a730c3611cc125a60de89689d47388c0178015029939d61ac8e749a0f0cd46834ea184e20a4a74fc33505c93a7601d822c9d37152c5084e9982c627d274bce770cc1019e0b083b700cd3a5619186ce9d27109c4d74e778ce611cc26146358ba218d2683c3591ced274668385e31ce5270e4e889c312d11f8619f87e09d230cfc32286d89cbb0cfc18d4ced9cba33b2747c5a30c110a4e19382930a393a3633d86f08f4317bc118434d869a1e82745cd010eed18e631c847505013a261748e589cbf))) (q (ReplayFast.packedGroup 6 0xe8c50f84a114da355c16787c889b3013463744ab81961152244c5c31d9112163508b30889f3654764444d9c2e28da223c3a11d9110d61518db10cc10f8e0f78205154d0f762518ac28703163431585d90f9e345c3f78485070219042448a02879300ec2b543c7877e111c1e48d4307ba0f8c1e683c715cd0f8e4fb83c113dd0f7622383bf0792350c22689f3086a2b8a1e4c3bf079218c41e8c50d09f60f421e4c50d09f60f241e8c43f0ebe10f21e4c3dd089e111c2268de5079227cc58283e316110f261e889f7079227ea1e8c3cd07a22c721eec44f088e113427d850909560a9c6da83dc89570c1427d83130a12195c24c86b1055d113e2558447089a113c4ff44ab889a111c6c589f707a62c12223c44700a6140c226850d08a911361df844d1b8612aa0e2c317060a07140e585a30465113622683f5040e2bbc269c3f50b52123c25fc1ed157112ae22689ef0b52129624789e707ea07bc4ff449183de279a226c44d07ae0f7c1df8dc313ed11361fa844d13fe0efc6e143f58b3a0fd2247c6c90d8e1752245c023084e0e143c1876f0216119a244c5f10f0d12162c683df1bdd113e58683cd164111361ec8b2088771abc59944378e0a1ad221ac3d916090fd636486c71cdd0fb6245863087bb0f744fd8b09078e2baa1eec3dd13de0f4457143dd87860f744f943ab89ca130a1d2c6c90d8e16a42c2439b8b1e11f4213838085ff16342c58af885970cd4673428b8b86177a123c84504ce21620fec9f10ef239620f2c14f0b8a177a09bc33b0a522eb2080c74919ca1dcc3e587c480db104c3f940458546123a014c0551c55007e61a81f103ca2db2002c1ed191d000e00181fd0d361a4c34c8ca5000a2e041f18ca2800b2b7456f83f5193e0f24651400383fa1a6c34980031702001460e805507f638ca002c0050d261a6c56f81fd15ba000c5c083f5193e1a6465283fb0756107c01984a500f2015c64582db0f1e1dbc2338ca2800b1a4c34d81fd00062e041fd80f700f9000e34c86930d3632941458c1d003e327c2528045005204045f383a50f1e1e443ca87330e861ca40368003000a033c0ab81ed04720adc2e98c8a82031a4c34d81fd15ba2b7c2e281ed1916017416581f9188d00a6349869b05fd007e349869b03fa2b7456f814f0d1a17141f684ab073a113c00f8ca302022f9c02f85050779007e349869b15be07f434683ed09560e6c6458ca30d261a642e2868d0d36053c0fe828b07da12ac227801f083e0e7456e8adf005210ec21b8ca7092212fc1de805f089a2f9c65485bb0bc2091c3d28618805307f40a783ed0d261a64346869b05163074255839d0b8a113c00f84890a5a011456e8adf177638fc00e843500da12fc39183bd0e5e017c2268be709b232a200fcca5183a12ac1ce852d195612140228add1802231c76c8dcd1052007c08c84ff077a01b431a805f0e4a1ea439d85e3026e00a47388283039a311a255ccab007a00fc1588c01188e0a3c460448588f212041ce803d18010a2e349869b16ca07b464541fd8d361a4c0fe8b8105160bfe0858ca285171a4c34d8c9d0d3232943468cab03fa2e0451287890e52008c14581ed191601b40228b65183907f6145869b0d1a1a4c6558c9d0b261a646528485194607f45dd8429021236841c042db8b82366a0fec6930d3600b40fe8ca70ebe311c0f184ab191507f6349869b19460a2c3468cab193a164c34c8ca5090a109c1c087830f0a1f6c3f882ff0bf215d4321828303fa288c62341fd8d261a3434d8699194a12146558c9d0b260a2c651842707021e0c3ed82ff0bf215c43bf8d830b8a078c6458b6518fe307434082db03f90bfe10d82210f16311a013c42d004e1c64716428b8d361a4c64e869912c907f63bd8c9e829f177447981fd029e239c17688d70d261a640a7868103ee1f8a0a7c28b0d261a6434d85dd0b3607f46528c9d029e0bfc26989a7028a257a269cc9d06fe25a44d2414f8d261a3434d859b0d3217740fe8ca51346053c4da8485890a32aa17fc28b0d1a1a6c2ce82b10d2617742cd8699194a053c48184d312121a044e187af005e257c64e414f8d32166c14581450d1a1a6c2ce82b102861a4c2cb85dd03fa053c4888ca50b8a327419182b1025a257c49482ff1cb233d45cb42ff85fe266c34089b692bf0f0c1ee8c9f1b822e0217fc2ff122619ec46b42ff894215f436f868904ea30ac15682ff193e099c1e1895e851723242ee828b11e51b5629e8ebb17410a2e0fe86d511ce1a4c34c868d0d36165c2ee859d0b360bbc6528b7d193a329c666828a8fc7166c2ce8c7718ae31941ee877b16d91b563f186930d321a3434d85dd0b3a165c2cd81fd029e244436a89a70c7e25a417589990d0226a42698cd092d3329426b89d913551b5634986990d1a1a6c2cb859b03fa17742ce814f12221b54177896592ca329236ac6d5134e0bbc64e47e38d261a64346869b0bba16742cb859b03fa053c48887e3134e0bbc6528c9d0d361a4c4b2c3d519451f8e31f89c08dab18fc65d8c9b09a60bbc17589a90d0226620a7cbb3124e39b45e586d718261b54294814f135626944c5895b1346269c1bf81bd09ae31320a7c7e31252263c4da895f135e0bbc09a81bd01262fd40a78ba88fc71f8c1778995132629a477947e396d225943f1896909ae264a4b2cc45186e) (q (ReplayFast.packedGroup 6 0x17c01f850d0a0604c403c405f80460fbc6e140458046011402f806909a6008c1d28b0d0b9207b45564069840e017e01180450b5212944f9404587421b2401186c70b52113c01183a5008a017c03485c3097d01a601381ed157a2afc3af81071441017e1d0848913fd01161038490804f008c1d285a90a1a140c0138065008a27fc02f84530b9e124202fc1f313fd0116011824f0bde0c5c1828233008a008c01f850d0a0608dc22a40458046093c1f780770156350a013c02700d217bc01183a500be134c24484070089017e01380690bde008c1d285d7008a0ebc2034045804616a428684fb0a12350c31884431a8a01141e488c6809b0f2424c4027840e008c1d2804d0b9e009c1fb84be809b008c01383eb1d91009e011850d0bde350c12784fb088602ac1e3810b10b5008e011805f091e161c02683f5004e07141e381f109162bba0f8c207004d017e013802307ea081c25f404d80460fd401383d1040e164c59e4023804e013401182071619008e013804d15c6008c0e283c70d921b1c2ce805f161e164421383850f061f6c0f8821b1c2215ac58841f1809a2b8c0e2805f161e109c0138023078e16441c2877f0b3a1b24363878d0b0a17241d18aad162607c41518acc804f009c032c59d07ea15c4764405f87a2164a013c027009a2c34032805e846f014c11b406589563b2202fc1ef1559009e013805f00ca280c2d181f3891e1242032c059056e0a8422682b705a201941508b350d8e1b245a385cd0b0a169c5a4847d03e607141e8842913750a8636486c70b46123c2c285cd05410b4636486c715e62bdc2d182cd8b9a161215bc2b715e6168c24785c4856f0f1c2d781c50b1a17643e78d1710020164226875f0b46123c16941f389f614246d8870b0929019602c803100c9017e01381c507a21b2418b86c7061a2cf4577875f0b4628cc247858508522ae42e68b3f04a60e9a013c3c7004e017c018805903e62bbc0398111149a044c15a8a3283e7016401881f315ee01942e286c70d9217342c285a715d62be42c48059078e345415b82d11be231a45368afd0b6218ac25382cc85a3081456541f3806207cc168848f0b4e01641e383811696032c52882b51c2e28ea1c0c2d1091e169c28484fb092a071421383d10702111c59b438180b20f1c286850309f6142406589bb08fa292415a8e1713b90b460e2842707a20f1c36486c709f6142415085cd0b0a169c0f78ac105a215d455a42d19582016427d850907e638ac52d849d13590b3e1cd8d170b150a860f78abe83e70164032c3f300f1017e01381c5078e27fc50389ef084e017c69e87d10ede124406589db0206119a02fc9ff0b6a16c44f38a0f00ca31a46a24027838a0b444f7842713fe16bc2c486130bde0f441e38317061a1b0c1898509059e009c4c289d7138a16ec12980371a8a017c6f88c69101207cc0958a0f14160a841c0863f13210b460e283d1078e00c402c84350b1217042138027135e0fcc2dd82370b6628bc2d382d1147516ee3098317061a095c0dd8985048616ea2e0c0590c260c5c18685c1046e095c0dd85c583de2aaa2e0c5ef062e0c141198a2708563862168c2d1073516ce01881c9043616240e283c70b66289c21587171b4e38422d9c0310392086c2d78589038a0f1c2138e110fb2162e3e78d3c886b0714577842715de0f441e384fb0a1226bc1f98b33086a169c5a08575892a111e23e89ba886b0f1c1e889af0c260c342478a4b157234141d3c24113090e8e2d685c30b8a2c4458a85e10c561c220f9c6c70d86169c38581f285a3345c3e78716859f08e412081bb13cd07160268b0507ea2c840e28b250b46123c0f78ab0838b013458283f51642162c0268b0507ea2c840e28b2915ce16341e382cf156234540328df1056e0b445388b2d0c5616c41d18b270bb21f343fa866d0942129c6ad8b1d07e6081c4fb43a38b6218ac2c685e10ae90b3e0268b0507ea07bc59041c5809a2c141fa8b210d8e1b0c2d3870b091e07140f9c6a90869071655881f315a10136167804d07462c841d38b29038a111a2c5c20515a107161e3875f0b46081c10281ef13ee2b4455880311c8a0f240e28b2d0b16297a223c04d164a0e8c5908447164e178416783a7165216342d983c7040e08140f789f715a22ac47228b2d0c5615d638b87870f9d111e02682cf07462c842c685b3078e081c10281ef13ee2b445588e450b9e2cb43938a710bb2375c50f43a7840e08144fb8d6315a10e8e1d085751d91013636486c7088e01342ce856a821b04346a9404d859e0134213842907462cf43af8a328747111c167804d08520e9a026c447059e0f441d083c70b260e8c17f89af0806014c125810d168a013451943a3888e0b3c1d083c705fe0e8c48e8800874f0e84286850308aa0e8e06582d303de081c4f3805307450b4e0f78a20809b022418b8305046601341d082d3167a293411180cb12ba2ae41ff81eb0d5e2b5a169c5b30b1a0e9a026c04d01fa0b4a2ddca4d03de2912255c50d0a0612aa2c9c6c90d863a3a2c5c2830e290b3e22382cf15de15d62ce85718d921b1c2b5c5c30b090e8e086824a85ff143477042cf878e16cc1678a4709b21e4c3ea83c7040a081c56589ef1ac60bfc2ec42cf8b660f1c102820703de2b2c4f78aab0062014c6b18c6905fe2bf42ec87cd1b06) (ReplayFast.packedGroup 6 0x31fc014859b0b2e3b0c088849704ae184c17f87f702c6087c18b8305004608b4362802b1159087e27d850d088a0c5c1828023045a27f410f874f101a2534361822100562502110c7b5127d087e27d850d0a12140c6878317060a008c116802b0ad624ea03cc003009e01a4186831300f21a4c16f407980aa087c03c8db9034a01f210fc6c30d8a371c6dc8705034601f2034c0030d56000c3498068822f172463f40698952140c28484c70ef60bfa016c50d0a0600b4089811700e901460278023152e07dc56b404f809e1434281811700a238cc027c04f059e008c1478a968057008c034802b153501a6110821f146d0146027802300d22a5c0288223051f07e44ff4223862e0c14011822d152e0b140f18ab880a3013c0348aef1642000c111804f00d2014400186af15de2ccc36484fb0d8614243058e09184e2d0423e89b480d3000c14782cf004607ec0f78a7d1c76391452b8a9f00d20ea2167c023040e07ec4f142c5805a0c4c2848e3b00ae393c6e3812b15210146027805115de0a3e01181fb1509014627d850d087a013c001802300a20a3c2d582c505b60e0c16d802307ae07ec54e82cf07531abc54742db80460c5c182822f152e2c84110842712c50b1636486c70b5a1612147c6a30005088e1ea843a80a3008c54d81fb1679013e35680028057088c50e400380462a8c2d7828f1632120c5a2858d14ce013c580859500a22ce41e1802b0efe360c0018ac7093a0b6a001c5af051e2c642418b4500a22ce42c68a6700462a8c0278b010b2a0f0c015877f1b06000c509847f0a1213ec24b8a8b0752391453c84ab1365000e1738c4b00062d3a028c4830b622d12027c483168a16bc358828f1632120c5a285af0b361a6c5a785bd0b1a299c0118aa30d921b1c59c84a3079e013c3c885850e86172456381e700a2284c0198dc714f20b1470643cf96720a3c58c802315460f3c0f18ac6893b1a6c3588b4f09462ce21d4c5030a122a2c266869d0989013e16d83a9158e013c5458a788907008c0fd8aa2851f008c551828f03f62d12147c58d14ce16bc0118aa3060a13ec18985090b8e1a9c5a682b3051e164c580849d0906264a2c9c6c90d8e164a2d8c6b10b5f2b7c01181f715450f3e36486c7079e0f0c5a28b010b92164e2cd85848b2300bc6bf458d80462a8c0fc81e3142638ec563458b86c2083c13a8cf116b205ec1818e31003235547334587861e0c041554575813624b22b8cd6111c910ae2d18840885310a42158bbf084e2ef2215c42b085a32ca214ccc7178610a465c456b922e147449e44d385ce3982265c51913e21de424644bf81c20d9c69244ab895a2d3a252c3670f39124660582431da9123e2a486e8891b0c84084448b8dfe1f82229c35908a512261ad8d04890b029c1164005800a2e4a21acc63086a081c64044818a7a08fa23dc6f517f5119e37f892688a70bc426d444f9c9607dc0fd81e31911113638d86ce87db0c5c1f643e587960f945c144479d9e000221ac1f903c607ec5b943fb862e008c11643f981c205a21fbc14d03190dd6198837487eb33f45e6401b821e006a1f9c0ab1a750fbe28c8ed487db008c11743eb86762eaa1f1c32b044606021efc023062e0c141174201866208021e2c33d07890f4e1e98b8487bb1aac34c896087b71de41b743d186d60962026c1fb00990f1e32886ff14290f160538cfa875f02a454c43a78a6a02a40c643a5868206321bac2f106e90e8e0e482b085bb0cc416e439b8a661c1a1c2c33b055d0b8613a836505c10e0661981ed16d50d3e67a817e85bb09d417882ae85a709d4178835905b90b461aa8ed485970d2c4c642b79006146a150c7bb04a7339428d423f88c2158211bc6ff066a080617b837a83e70d6c6c440cf8fd61ce406740cd8e5e03320f8c54d0a2107ae29f834f040107161ef83c48263340c506410b88f613ca084c34b06dd041e197874919ca31cc42e40778112208a034c5b107b6163411f40658bc6179c12b405f8af215fc306404d83ee328201fc5e31ce61822013c5290595008e013802315a201941028b20804700fc0138b1d00460a9c2d4824f09f6142415183c91652126452f86d309022b5417383050d860bdc17989c91262269c4ce8261065e39647458986808b19f4261403f807e009c0228b20807f00fc01182a7060a0c4c1fb8de507d90116013804d008a2ca2026c027090901162eb803f00460a9c2d48305062618f4157848d1b0e351201fc6af1662009e011803f0a1a140c022802707f2045c03c402780460e9401385d10b963b22013c04d00be009c2eb80231a960a9a026c05f008a008c2d484fb0a12358c026405f808a008c2d486c90d8e132c22780230b5201142658ec9004616a40228d87004e017c0f78ab480bf008c2d480451b0e0e942e580270bae017c03480770e160f2435c405f8a06008c2d480450996361c28483a50b96130c02f802680d30114013848100d2358c1f1407783de296a034c1ef1581017e4e381ef07ba2ab2013c045004e008c1d285a90a0613ec284805f00d20fec1fc8b3d161a2ccc3af8a33021201dc6b183c9168212645318481020e042c2e582ff1686130c251811110c1042e55c8317061a094c59f8241130d041e36486c7089d01de022802300d20fec02f85a90d921b1c56b81eb089e2ae2034c023008a))))) (q (q (q (ReplayFast.packedGroup 6 0x10f40ba852f0d8614442378e07095211c42c280f1013e34e41dc80188e8705d428284130aa603cc4fa851108de027c2388e070b26377469c438584ea0e123a0c7250e77344c2c647398a3e1202347c6990a6205d41d6868e8e6b1a642a5853102ea138423684c31a3e1a3e1db8003084a106420d868e8e5f14b459187c5025a202c67b8e428e5314f429f89508e4b1454240428f86be0cd4299828e8e470bdc74f814a8e3719b46e34719854e195c318471781c20952247c6f7091d1c564608879026a23ba387c59f0bcb17942c2470d9bfe1b62385c0e303711c2633c8aa08e0f02a457d41e78d260b3200fc01f1916311c0f38b808e07184c521455d8a2e157428d46dd82a6377a351cce1101e38bc3b488108d1f191c347449b8076126a34cc46d09c2152c1da80448d1f14c46948dcc812f1bfc19a809685b314cc36e42d585b20b5418d4687809201fc38746838b520f22237c46f00d9194e0a786528cf70d04766466d802200340b64659869614f474345e184620a9c0c2404d809a00022c9ce0513e90f3e1b0820f04a2074c361833f079e2a440bc8e64879f0cfc3618361041e0c0c6a783ce8a03153433c86f306d21bb21ebc2f30bc1089e280859283bb008c11340af8a6a02ba0e2c3d70389032e06581dc83ef14bc0fb44878a9e121a26cc3330e95120e008848285c30bcc17043cb87961362320c5330cb109ce37b8272809f167402746358bfe2a4a30cc32f1cd518461938cec8bf30cf475345f186721cd22f1caaf190517861b08a388bb3152c4344399872e0e620eec5cf03b9175e1798c5a8bab0b9c5bd45978b2e1f4a0fac02303e9019e07780668ba314142ad817b02f20edc2ba8019072636022e2c33506be0a3a2e0c27d0c7511ee23684df07a90a3e37a828f08f516f637982e48b77155c74f81b68b6b0d7c37c825887b70f6c2af45b3867e181c3fc45b18d8639722d7c24104862f82101c3210405121619e84848ad715ac62945ad940215b22d5c68f0dd10ef61de84568b4b356c6db45958a4236ba2c9c5070892130a2c6c3270e190b361d682cc8aff357455044dd8c7a13722b9c71f091915ae3ba8ce1101e143a2b3c32315061b32292cceb06dd143e2b68e0f1799139e28b855e89bb04b426e449f8a7a1b92232c38b16fa35da1f6c199052d0e9629b83a48703203c3b5823d0dc908161c081f903c62dd2101c2e90f42396a0fec52509ce15a20fbc64f1b9906fe28981fc81d70274056801881a32d4c5a88b5b020a2e72015c05b00c62012014c02906060d6c107833106220dec01582af05561a7c24f8d9d01a1017612b884104a100a61ad833106f61bfc02e835b005233bc10780eb0e9a070c01b89e481d701741ad820f06621fa4014802b16b208ac158859f01d602c42ff880915b221042e1844e81d700ac02e822b0562167c1ad802919de18242bf85e31d8d01760148cf106b633bc1078331045a070402e8adb01d6077a02ec331041e08b41ad84650b461fa470387fd00ba1222015c20f00520cc41ad802b160e0c0c18d402b80520d6c107833106f6060c015874d05360c6c0bb81bf01561c0a0dfc35b041e00ac3a6833100520a6c18d858b0a1e094468a855a8057083c1ad802b0c0a143c12885970af200a42f7804319e208ac63f8035806a06fc102820316cd06fe01a8c3f040e2d8a01ac1f71c8d00ae1ad80290bde010c677803513c900a601483130662008c15682ab06b60dec34f86550cae00ac09f8139062e06fc0788250837f1b2436383171b2a05260788256805735ec6a2402986620c4c01182ad0cae0d6c198837b0352159c1898023055a1b2418b86c30d1600a41f681bf045900a61898023055604b415686c9062e1b0c704856b005638c46f080290292136c00a81de8ad718f43618871164622aa2b3c313004630a2281c54b075a36da0e3c1c70321023e290808f1b5d12ae3038a728953085c2b344a398e2115c0a9861313f912762728d1e851f0a3c37644978a76088a243c47502b6131a241c017002a2aea23fc6870d06161223ec51913e1113629f8b5c887714cc32c86c302ee154c036846f082611646db843b02ae121c36e443d868214dc0a08c0e8877104c22c8db702ae2d82215c5370c0e29d2213c53d0a261c6c28d43d5875a3b6a16fc6790c8a08a416f43c3841e0f0a1e7c20f1a4a0f0e1288cfb085608b21d4c5490df60d7c37640cf819e18621a7c321069e12321c1c74919ca39aa182c4990c22125216fc54d0dd10b6e29b8bb3142a0afc5dc42cf8e9233945cb8cf30d9908a631087de844f089c114831a859b336c68f4083810600d43ad42c5849e1e040c242bf867e3a445e58d19057317f42c2428f8b9635cc68c42738cf627e20abc5e30599047608e82b904e61d040ab42238a26157a005cb9700162172088c5450221087e3a38803043d02be1c780af087d087e42e8389011217bc514411186ae3384407856d0dca03043098a2a80f3329466982bf192101a62a884190c36116201cc039154a0e7c2d286dc80a3153433c86e8809f00c40e5402d8a2e14f42264029806a15ca001c003009e00a40118205150100a60fd80038006013c011802913d607dc4f14029804607e41018a808007014402780030d920c5c3638305061a13ec1898509005a01a40a986ab00f217242c28b1f00fa) (q (ReplayFast.packedGroup 6 0x5840ad87ca8e9b146c483474588c611844d843f789ee11d41fb444b89f20cf40ba8a31100a173425a844b0c5103a62ab81b702fa063c074826d1a190fc642f83f08dc3351c01784048c6b176c2ee85848c6701f40684599876a19f4264455d8ce61a2c472452f86ce14ba225c281185d0e462648e770d1619f447240e98aae06dc2a7817501d214d40598ad50826112c4fa855d08ea0e44288800317160eb46c686288abb10943f7444b884a056c3f744258a0a33e400143f197263aa45f543918bd218d2189c46d0c8e1e24095c3911df903f60b081951836367c47840e981d2145c28a88ff01fa138421240e981fa28242ab81b701d2056c3fc40e981fa2824298846d0aae06dc2a7817501d2066c183830d0686144420d8313076e0064694812a862711b42a7874d099a133c331898c81d303f4504853108da155c0db854f02ea27d407480ef15fe34a40958313118a174422586630e9a133c39688b281fb3b442ab81b707e2208c0b18197032a03f42ae45678a9e0cf422e8d410836063417cc0ad183503f60ad81630a7a153c19e81750aae083c3a28705015a0be42b386631a4e03f430988150ece1b822b3c567096e0eb41da86b70d7616642ef40fd841e349c757861314aa28fc07e8eca8acf0eac18d82810c6615f42c08e770d6a13942ef43ab8a120eac001455d8ace1572411c557036e27d41f8855d0aae06dc4fa880184ca22da2aec80106aa237c45f855d11d11d160ad833d1836053404e818d09f2021a1f8c557036e0fc40ad8161032a245c056891d01a10fc62ab81b70a9e0fc43be830706861b8c1d6882300fa02b406846e38a7a1d1440a87b9101e1b9442d86e290470edc48b807308ea03440c1812a8e8b336c43443f18aae06dc4fa85370a9e0cf40ba874508e611d457f80ad074a16b401d830f042608c430187890b0a0ed41f884c906960d541a884dd18f225c23a2c6c30896144426285d10832208a1f8c67d076a1d141f8491d815a00bc1d24917829a006404e83a491cb0ae433d43f18cfa0ed426484cf07e23b52462c44b10d120a610982348acf159c414463b88e618ea434cedb099a133c33182ca90c30c74744468f88da1a3c76d485b8cc6184c5fc4809937a245448088cd120e1184404485986c216c2400c9bd12f625b44bc880112ed20a613288ae904719f434a8d648acf26f4414882311fe159c469482984ca22d2411c4810f760994672851b1171205639288de90130a842b048018a363444240456785d218fc2b3455d91c2118429e851b0aba200c267876f1dd51fe657f81610f97306c6cf87ca8feb14f448647f3802a00340a647f18b8609523f7cd471a411fae5df80fb17d11f8e6d98c388f5f20542c246eb8f5e094233bcbcb0add188e3798bcb057e3a4431186770dd51f7e21c809f1c0904a60948ddc8573180c15c47db8646394462945738f761f0c72885728e7335a468987388aef0c9c0c0423f889a33843dc853f0a2a08fa0f2c6b703ca1af2249c6c50aaa11bc2494411882215da389c7130aed1f6628b85611a221ed23a8c44d0ea2146a3eac74919b91c8629f8721089904960928d468c870d2c1a2899e8b1f163c32187f10ed91f4e3638d4e8fa3149c27585688f9f1b1c70347cd8dee255a241cb2b067209d41798a89174a120c58d8aed013d1f2e20d8d6a8f8f13a403b47818f021b32315c32d06ae145c2b0818b0f721eec4078ce510223b9c367862b0b6e163c2f987c68f9334043dd47a384ea1eaa1f1c2f107c519c62a886708ddf1bcc5e586718dda19c4377443b8cba0cec3d18aff08751ebe09387ae8deb1bd46c847af80c205b23d2c2f700511e7603b882e8b2b210c15f45238df6255a290c3570d8205cc670880f1bf61daa1f1c33104ea1eac3ca43898a461d1c40183e3071112ae10784aa858314841ab859505823b123cac75310262044717866302a6114a3c8c79115411c2e38581688f271d1c3dc880310ba31cc2b0479188a210e23c6c4df00ed166e2cd822888ef133c23b478b8cae0b7216fc2df1c9208a23c4c67d0ce616123c3c46d1d35124e1c883930452124c709476f901e1022057c53502ea104c2a58503015e144406c80df08ea0062374c33d014e06322f2c54f1836066a2bfc57f0871020e23685030826348c0418d7688ef30345184409875a1b9437186130cc61dba00bc5510a6e1b0c0ba86f31ace28545d98843057e00e4322864d0e1e08a416f85110dd211dc34680170022005409283a50172043c08984091d5510961a08d710d8614c40ba846d0e6a1a642128c270ce617922e8c44b09990e7e29b839e81b711d40ad81391ca5035606d80d5003117161d381b6892701b42388afe851f1544147439f8aa2171201cc3410a6e00e41d2803d09260e7c2d0867a89bb1aa435786d8870b0bcc1c24075876e01d210fcce50e922e5c26e87c48223044410f401b8a0a174406f801a894f129c40847858dfa1f823c1c5230f051cbe13a8c7880ef0e2c397863d14ca2df42f780771aed1e0e1a58323069e137429247818c7a1b3c2f78a648eff128c3bdc0c10ef3064c3f287570cc6205c62783ad0edf386c69947698646314a3afc6791a3d128e1d684a28ad3152437b85688e9b153c462474b866236622d6c1831d3a0532297caed033512a6670880f0b590ee620983410c82) (ReplayFast.packedGroup 6 0x11cc31c8c2f0b09076e23089848397005402a805909921e2431b8c2e806b00941bc837304b205d42da8333006a076c0f08b6f00fa00c41258d5709ca0eb40e5805307aa0b7e6d58eb283c3112c511403586f20dcc19982df03c22aa401a42df8a96113c355869f0d2614ac617863b0c6a01f4223425384b2094c23089c5129a26ec3a8899084a726f412c80250b6a1c844de82df129a225c24087bb128e094c4a9456783761aac2e48b1f1c4905760ae8d9f05a903ae056800f01a101ee340807b1b9608b40b2815d01d5157674b86b888970044056800f0076112c0c6452b8c72130c26383b71a6107863d886ab0d2617240f084c885bf1ca42b087b919c211344a74259833e0092028c259060e014433c8bcb05be1652080c32f1026040440b449d87fe00cc2034451827e03c2222c061099910065ea822887bb0ae4493412b8cbe04aa031c46d0986018c6e943918a66192a189c4e11d4a138433e831285f3265c4e6851d12710a6e37983d0806f00dc6d1416382c6219a0f4c0b10bc105f641b851d1099058e41d884f1cf221b207ccb9501f22f1209fc1791be900960128ebc81fb18d41ff408b811620b2069c55718810336109823280830eb469984010b36101a017c0fd15a9009602080250cf21cd2012c557036e00940208679154210e41b5854d067a155c51680ef08a215fc26684f708e611d411480eb1aa227b42c3802f007a217c14d4095846608c401d8d9e8057217c66440258082155c09f80410a9a058c33c8bd9004a155c2c883dd01a606da012c557072213dc24e855707222b5419e821b146a217c0158025096e07a440282f91b49009627b817d098630142958189032a063c5df8ed317d2009403f8c8d012a012c0664163808219e439a816287230cf41c8818c857b14fc3eb41638aae0af41c88041057a058c2ae83dd15aa217c5ec833d031a14ac0ca87eb10023baa1eec6790a9a155c1ee84bd036e1b140ba8aa1089234fa1eec6790a9a130c0db819519b5058e15e833d0aae12dc0b1839103d3063440281950a55058e15e80410aba155c0db859101a704845ec83d106d60f7422281630d5e00ec06981e88abb155c09fc3ad036e139433c854d06d604fa15ec0410cf2153419e85570afe159c2c380ad0aba133466d84750579161e2a6818d09ee14ac3c884cc8aff15fc0db4567808219e4516854d0ace1d741db80531bd1159e0208679145a1b142a6855701fa217c6af855d0537155c0208679145a2f640db83dd052e211a09fc16305f2121c19e81750986386c27b818d032a205409f8e770dc20a0414d455d8f2206da297c3b701d511a623088fc888b1fe46a84041808220c21ddc5370cfa157415f43b3923a355a1cec34b0f722f8c3e1439985e61cba1cbc4f708d10e4617c81b6857b2bfc0db42a78c0a17fc2c2429b985e18d2066c0cd0e55070e28b851310c9040e00180fd816614d40ba8413008903a651182a70809019e08180fb178101062ab81b70a9e010405980e901b62cac07e8a6115aa14d419e8ae90386066c184839111e22c6c03383b307760e742c285ff082a1112033c04115aa03a405981c30aae06dc2a780db165603f40cd830911e22c6c19e8391061a2ba4530853502ea104c2818d390a220e74618884100fa019a0e1c0e900822cac2ab81b701b62bfa0ccc6510e7d065e5308ad501660cf40ba81c3053607746178789099213342728c42808b10fc3f684428083155c0db80e901b60cf43f78045008206240c1809d015a006457f8d5106860edc2a78197137a1b8c0cc874509ca31c20ccc3b718e2153c272819b060e08d45f5807d1d09065e57486511dae180c2fe82b904561e241dd82b109ba1322020c0450fde155c0db80e901b60cf40cb819909ca0af41cb8aff038201f40204397867a16e41cc42bd89ca153c0cd8307083a08d635086af055d066619e8197031a13dc2ab81b701d21fbc02280db0a9e309426284c70ace06642c389f515fe0eb43d881c10a5e0c3c11a839710be171c65b8cc9180e0af43df45c7867a05d40fa822c8b0f06dc2c381c115fd159e2a7833d031a13dc26384c509f2066c1838309010e14bc1db8b8e8a5f0cf40e08ce90d220aca1e9c68b0d2e0aba0cbc557036e03a406d813f15fe0f4c2728197083b01f41f841978aae06dc02280e9032e1c121e9c557036e03a406d813f15fe0f4a1f6c02319fd0f4e2ab81b70a9e011407480db027e14bc0cb833d03360c241c883d3171e0edc2628eb3007e08ca1e9c087181a10743c443918612070c116419781b60e9409f819709ca2bfc31941978a6e3b5c2fe86030f122ba415c83a5027e0fac32886c301b6153c0ba8391181a0eec2e38b1b1b3e1ae41f68086808b011425b8557036e0be40ca854f067a065c3f3818c852f2fcc0e283d31959065e2ab80e9036e06543b340458aae03a40db80db02c2065c0ca82f9052e0cf43b3818d09f22054022820f18f5011606d819505f20cf40c684f9102a070427b81970a9e208c2b38045105318a401f88289047070419e818d09f62ba40ba83b518f60c3c15986551565161e116830f17fe161a40ac1611836367c0434767827e1d9a17cc09d05f10a5e29b8ed70bfa180c3c48ae9057219443618175074a04fc58d8d9f010e0a5c70d85c70d711fbe6ec80e88f97145c28a88fe8ecf))) (q (ReplayFast.packedGroup 6 0x3c2ab81b300ce0094199804d0a060eb42a586ff0b6a0d740cd816118b2092c01c8dab08ad019e033804c810b1ce44884067875a079c203404d804a0134001800f0aae308c107833303e600840d9806705aa380a026c07d009a003c2ab8085013a0254056c46311e502760ca81b2812b025463681bb1c4902565b784470d2616742ac84c8810b0de4012404d804a003c2ab807d009a155c007802500fa06cc0b48c6d06f2217c042809515d2165c14585d8812b03447318446810b155c007802500fa06cc1bc816918da2dba033c1b306e6372202ac1790eb1013606880b1014206cc1b985e480731e7c118400f804a003c37f8e9f0fc2285429b803917660eec32282bf0bfa01342728635076210141d984c8809b009400786ff0a6e28545d987e10666217c02a86a90d4a0dec18485f90456013202ac025001e1bfc1998e75142a19141dd8bb30fc20f1c0cf817500aa083c1ad85b104a60a042a58127098d015603e885f18da03ac50d844680a7098c45a88af1176109c45c403f807e2d7c0828b9e807f03fc07d8b56806b2dc40f78b90803f17a4314400f804a003c17b805304020c1c1848c2b003e02cc29a8ad514e617fc2fc87890d6a1adc6f28d20803f003c01282f700a608041838375033e1e94199801f09ca217c0338ca303060abc352807d18ce175200fc00f004a0bdc0298201060e30ac6ec8309066635f40cf8ae90f4a007c0c48183055e03a401a868d07fe01f4042401f801e009417b805304020c1c615830906ea1e942da8333046608b400f803f0c120aa420c8d3303c9014e2a58025001e0bdc57481750666014c059853515aa2cac209837302722c1c6158c2f0f1216141da83ab063608446cf80550d4212c40cb82ac80ab0ed42a585990eb601540308d390b862dba029c00f004a0bdc3d2833306e6014c27286a10d5602740c1807d0129027600784e5000600940cf82f70f4a05d4199807d01a20254583831b175e2dba04aca8918ce2dba029c00f012a009417b8183015a2f540c4809d033e152c57487a501d21a0434586930ba61e2455d8419076e11540298b6e81d3040c166800301d1040e6d2805b076e1322074c54b0bb2089c09f852f08a90256007802505ee0dcc0cf854b15d21e940ba833301d204e45838c2b185e18243c48585012a0ed42cc81651c36059c22a40e9804a067c3d28333031a040c03e80e8820713dc1d683d51a3e2014340816681d30094199818d06e6067c17b87a502ea034407580e90d021a4c2e98b6e81d313ec1cb81671a9235540ae4035898212ec01a401f804a003c3d282f7033e37641998bd5031a13dc00f803502ce1304402403587aa034c015401f8a961aec2618d1f076a177a007c025066600d400f80b315aa003c10784d9019b08b402783c8801f007c56a80b3004a067c0ba854b084a003c2818102801f3ab4007814c803f00d4012801f09b20334272807d0d620212066c025066639d40cf84d906b6083c0ba84210cfa19cc348869b159e381c02780ad0312060c0748dcd019903a66ce8e16819b00941998085075a10140748aa5045d021642f8ccb040e2e4a027c2330b4608b200fc035004a0ccc73a803504b20094199801f099e138427289bd10be013c1bd8343010a01f45c9408581fe31ac44940679d06019c6848bea809f139442f8bd1000b01f4002401f8a9600d40ba80250666013c1bd830d003e11b429887350a22194c20c8788803f00d40278085015a31b400f80731aae01f40298e14803f007c7318b6e810b0094199837b061209642da8233045a00fc2d186090b0610643308a310d7a003c511404f8a9605d4027846d0a621cd46f98691092a12643418ac8809f00945e88371006a09640ba85b50666021405680cd0d36048c70b8d5700b2014c0e582df009d048e0128333086a008c112825306360b5c31b83d51d5a217c742830a819b00945e88333084208940668d57145a01f2066c4350d4e098c102898712de18fc4c44085804a00d412c8bd106e205d419980cd031a1fcc7518d2f010a1a6c5db8435007607741fb8d3507aa0fc2042c02506661084516808507e1033601285b5066613dc27c84fb019a19f4339812314623ab43e082811db60c6c1db8084824720a46d58e4d0c5103362a580250666108468f84c719be107201ac025006a0de41b98535016605d42da83330a96104c2128123089603341078d0b0c4a09fe3e982a6819b1a046d584b50cc203342e685c30b9e0eac35c84b11b95033625a8629054e0332091c025006a2b540598175084a0dcc199844b024618941078d0b0b5a09fc1534123804a0ccc01a819f15aa02cc0ba84250fe634bc225854b06e616d46d584b5024630bc31487890b9a28b41d5802e8897152c5c58003005d1086129854b1a3e14ac001831a80f714f444b403588d20094199803506b601ec4de820f04b216d4449853f0ac21ee4740880884a7142431c831a83b714346998002806b00d4012833306e601ee29884e108da05d42a5868f0e6a37cc34582d70932125461781830f1216a41184075899a1a54262404f87aa01d476d4035806a00941bc825303b609642a5807b0842013c0758a2288431b4c34084210376112c272807d052e2602225c6b90b4e1572210cdcb08422dba03dc379066601ec2b3804c806b094c0ed803483c3) (q (ReplayFast.packedGroup 6 0xb0c46b4051801e068c449800f0d020bd428a897502a6372c1a982bd018206ec02841cb89de1ee43608ed5048a1dac48880e9865e03a2082c2211129040662f801880bf22a43da8910805704140078e9f01a60414080800f0dfe041427787bb0e92072c002802b165e017c05d8bc1123e078202fc54b0d8614dc5d98a1500be191438782db096633620e5c00f03961bfc0d184ef1d3e06a40ee88bb0a961eec3a487b919c2225c48388850a7e0d4c506851d032222b4466815315d20fac1ee84f7076a19f426641dd83521bfc0d184ef0f761d243dc8e9f1102240c4498a0d0a3a078c45488c9076a2ba41ee410583ce13940e5801f0182244c0ee810483cf003c0e5819f0346001448981c70a7a14542b087bb0e9222040f08c151151078e4078ce10a962ff471788110a0e1b720f0c839141a21120eec35506ae250a0ecc1a91231072e2da800e838f11844184095867a0252041c4df010503fe25a80fe83830a941f641978de619da0c4c1770925059e2a886ee82cb134424b415d86b21d2a0a6c6c708dd0516002890882470cbc1c1411f8642149208ec349038d0436078825a81a30cdc2c5400f91fa0344007810188be23ca068c00f11ce034402084e50202043429f877f04c222ea086c261110d041644989130a7e1de2068c4e508c2041433c80d101c60b32082c461003e038c068401f98a2007c2e582cc82030d1c1a5834912890346002829f109103261a288d6818f0d1c24840a38a2e0c8c1ed4073820e1dda033c53f10261d4c3dd8811179a38bc2b6855f0cc6184c0a980c108ed016e3da889e8083152c1d684e51cee19e43af8a2d1c360b3423a8d330082016c30d8635093a006406c807280a3152c6f4400f801e22da00ec2ef18a5003e1308051001e252446f88eb1116152c28a86c106aa062c4c181730ac20af430986150c2e1ee43dd87bd018203240638c5119c21e6c3cb87a908ae28c446e819114220e8420584cf0ec6047c31784e111c20dfc217843107d20f9c00e85890e25014645b805100ce239c25080d10f96028c47f40d180a2239c033851509422444051c3490a7e15843dc8ce103221f0c38f87bb19ca3ae406481730d7e0c8c366876904761dc431682870239014645b88e704ba01444544067801e224a028c6f300a1003e033800f0201019e007800511ce099414f400f916e003c01bc14d11cd003e0078105021a239c0718169006e0c8c35f83470aae1c1448988d70a7a3b2c36a8561047a090c3dc87c314a61c7c3b582bb06dd00de071816902462452007c8e702ba038c1b580a3006e05a40ce810511020f4433c87090c36188446b800f08da13843238d1f00ce034410188c881a313845748145072a08a2033cd430935003e2ab80670382034427784cf001e3102068c0d10f7505760828910824f1f643da85f709e210ca082c1270536239c0ae800502090576071819d02d222ec29e88731162146419085610f861c7c0abc2ed1cb104060808820824f049c00288e702020a7a093c29b11ce06740938880829b097445441278a32038c0b4891302473b2c30982410486115c3d88be0821b067442a41059d622082051c36b0146026408785e4820304140028100820b0014758410394ba3ac4080c89f04be22ca07fcdab02ad03f6322864d0bb101ae021806b060503ae67280ea806b330401a40fb9922078c63b40ef866639d2075ca170fa900963648754800b0014418401f875a156c1d6854b18a2009466d801e819b081c0f68c92815b081c0fc8c80812b2b5405980cc8067083c199803280d717bc27e405383a607ca01cc6c503e100de3be815b0bca106c40a40359c46092c158400f875a003a012c3ad1009003e2a5845708aa386c20c85cb0dcd001601283330aae003c01c8005041e39d470181b28067342c01b822e800b00e400780250666155c6e8800509ca0094007803909c2014c3f0833305ea0bdc26e86a90e4600cc35884f709ea1b5c01a81bb088a076201ac85f00fa111c115803500d623b438a8ba310f1014e012855700720ccc0078dd1000a009417b84e1099e16d4029407591ae240c75088c8806719cc03a40058072009419980050aae003c6e84005804a00e40078557000a06cc1d682f7066639d41ae8032800b00e401283331cea31b40568004806700cc34d809480670ffc203803318e901d633e869100e9032e0808408812b17742ed8d1f0a16078203ac2b90dad019e4818911119239e44404039801e00e40338eef1d32395a033c00f00723bbc03380250a9e00e435586af09ca138426786ff001e16d42ab80cb013a01f404a8aff08ea3b9403a409581d6025470583b5054e2ba402940eb816208c40e081e881d30ca449040d191021e8448840cb80ce104c012835d0a9e00e473f819a80cf00e427280250dfe13842ab800f0a72153c0bb80030d561abc34a8067013a174428384af1a3a01f404ac0cb16dd019e01286ff007213842ab800f0a7213941ae854f02ee000c35586af0b6a066c5ef84b70832115c6ba807d16dd00e60078557007206ca026c20f066629046854039807203cc012803906b6153c0b48333041e05dc3d28253009a0eb468f82ff1d5d00e601c800f1ad900e6012804d0a9e00e419983ad01de39dc033810d049601cc1168033042603f2033c3ad080e06543498a2c8073) (ReplayFast.packedGroup 6 0x210c00b861b05b5055e1b4862309ea2f5c376861d032d02de1088ba680d7184c1fa404d865e0b3a021c25d11350106455825d117100763ba801c8067030468d40118022243a013c6eb0b61005e1a082e5142a15442d580168023010402186db02ae00440d68913110222dc09b8e9f1192240c28e874719c2069c0d78893158a20c2008c0271432167c38083350a521b0c0d7835b041e136403585b10e1a06b414c8e0700660a0400880b70099055e4548157116e097c0d7883082af1b6c48988fd1432009c2cf860d0bce160c1ad81ad04061d1c67081a7112615b4060805c8087010c103412785d221d2021c04300eb042c47340438576010437e8041067e14a468c85ef00861b6431e81ab041e239c440813705ca232448182ef052601d41378858823321dc4708135117d023e1d884048083243c47e8041011e04644884093923e024a08cc8a9026206b444040939036024c40f408f91fa06bc48881ad106222046b4874719c2023c083c1a71125023e418808f1226397c56288b6811f20c41d486fb12ae22dc53d867912110106488890f008223f2005c119001501060478273011e239c160826105820b0c46b82c10356220428f83230082200c405880d19c2159438f8a6b02fe39644308909025a0b9c46482bf15d21002020c2c10356220428f812718ba18f40ab86f70a3e0c8c3ba877719c21d240838a6b03022424216821f09c619e465b86b3008235620abc32302ad0b0e454813103562202160c8310f9a200215fc679091d023e047890f03560aee41880d184da239a047c913011e23f4473890f01a20ae6136883081a30344130c1a5112503464888881026222a4473826101a22322130c261116e0aa4254877485530d2c40c8bcd0fb61d4c76f4261976a1dd4177876881a30344085c261116d023e47e89130216239c418888111ae0d2c176808e8217042c0d2890e821723f4449810b05490a7e14f8914854b224c14d8912853f150c46c429b91ae150c484410b91ae244448985450a3e1afc0b988e7121e220419182c1183e1b34093842305da12341a787830eea042c481428b8a2e3a52115c6c106aa1cb43b886650cce08aa12dc1510381096617987a282cf0d740b34081866e05dc1b182f304ea2a2471b82ad185e30ac0e086750101094e2f183a48497099c49f424186d61bac21c423d873e06ca0fcc1f918ed08be37c8e7483b309d41b181770b62084419b8c2f03b108ae388876c810336b4040418d8a62029c19e818c844f29bc17985e71a6e2bc2112c651070908863dc87bb101e33942a0883f0f6a214a0f4c4670ca23752019c7fd091200cc0ea82b883b30bcc3288c2b1c6e19d470284da831b28240c6813b039634a46cf8ba68397037c07ec06f022903462eb831901a1003e00788fc81931bfc1f5400f8192071c07e800f044203f40ec819f03960324418826b11cd076648981cb019220c429e8c151101072e0f480c981fa003c1b380e102d237240d1819d02c2089c22f822503b2239c4798203122603240e587470a7a1c0a112c0e106ce0892113c0fd001e0d9c0708dc902c206740b4822517b2145411385610a7a244a113c7bb0e92080a112c20f03bd088631380f31bf106ee2a780f3076a117207ec8930376155c0db85b501f906ee07e81d9001e06ec28085150a7e15843dd8ce500bd06ee0dd80fc83b3003c22f81d911e506ee54a800e81fb155c07e81b7122603f40dd820684370b9c730889c840f22a413388e6840b0e7446b42039152283444041bb84061ee4670856d0182003c4078bcd0c2609545da81ba824f244474a88e681fb049c0e3891306ae049c002853f0a2a155c2b0818b057a1eec30980c119ca017c37f80fd0365049e48982030f72203c007835b1d020c3c670850f024e06ea101c53f0a2a003c2b0855f08be133c47980e5094507ce23087d883e30f1c0d940fd81fa28520f6ce231c41079e10784848283050409d80d701ba00620f1c36102ea0cf410780a7078a1f4c027805c83c327840e0848481a30bcc06841d98c4e072e0728c50837734540f1419181ca0f3a093c2f50f31024619785150f2501ee1788028803f007c42a400f801e23f2028c817081100ae3b78746803f3a7c495400f801e1454015805108c2024410d801f10be21ac424807b0262200c405883919c21dcc093819f1079049e29f8353032606442af80c10375024602884610396007e45b805108be00ac00785b5012226e44e984e50346007c4aa80c10a7e0d4c0c98753020e06a449b409180a200ac007891103460d5429e845f0122252c27284091026041c0ec40918a2a019c0838f0480a300ac0f381ed00a2024445c8515024d01460f681e700a200ac00781e1109507b60f38051000a22620f3c00f005601440f3825f03d3001445441e7839620cc0f0c1310fb214fc40e819f1035072e002881e80f721ac3da884480a322dc00785b5039601440d184e50a2a078403d856083c31ee440789550a7a0d5420441dd875a078a0e5c8b70a2a14fc2b087b919c201441a982bd032203040a984e51c2906ee0a984cf1c29014645b800f0b6a014477f8515122614fc2b087b9099e1e1c069405180a23bfc007405180a2003c2da802b03760bdc0d4833109de1eec672888100be03ac48841bb8352244c28a8353057a25d40b9872d0396)))) (q (q (ReplayFast.packedGroup 6 0x3c045e240db8d86036a0e3c1c708d220aa10eca8d16ca2f6a0f8c30f04ea09020e8c02906620d9c0cf81898cda38e403fc30f0dd501e6070836702ee083c19b84bf01561fa41e1406580ca3822025cbed178a334c648807900fe012c2df8dbf03a1036e299808182d2062203ac21511e101161b380db16562bb404f85e4803f15f42bc8688800b00ac45b800500ea0b4c0f8801f008a06a404040ef920208ac44240818662224c4888913043a2202022c53b03520c340408893053e011444084cf09aa03bc03b81c3012233840f4ca6b11ad03be47b854311a1007e06483c70dfe3a7c00f808101de07a2040c08109a2011444941f185a60bdc2ab81f111260bb41ac827506321d1c3dc816512061e2c48d812d12222e5c44042ed912614ec25082ed053e338428b87b9008a059417f84d50102070c19182f111010c8e52c88f2863333843cc8a7b10690c3628b851911050c2e2af83078a2e2442040c081111d01161a9804485ff14540e38560847b155c11e42ed94d6113441242938a5a104c06f80d90aea0a4c00c42e58d8a154422d4219919e150c47541db867217120e5c1cb11e5070e4698543120103ae28984d10089020646a8543120d01160ff815511ad00160028908804333940334005808e001402288b7001e006c04081c301a60d4c00785b505ee133c0d4853f0662140c06081930ea633843ab88170042102445680eb1109070e0408517001e16d400d81a900a20304126861305a2244a040c00f01922442028c35318d61464289893080430e244404005808a22dc0158557004216d400783530106001402884cf001e14fc41a8a350ef6140a028c4cf06a614fc5ae875701a6014448940058aae008400785b505ca020c1a980050a26070c0ed8218800b16d42ab81b305ca003c29a8021000a0d4c29f8eb718d6157c0ff80c10f72054c281800310d6020440f8835041a0cb429088d685cb032400742198a7e2d7467087b909de118c4da41db8a7e140c5c580c10c26064c3ab8817179a272a023c02b1125002e197853f18d607fc2af8d130015006e0418319003500e62a586c30a6600e40234045805608643fd81db1212029c19c800f0a6a0e9c1fd80448577152c5e941db92120aec19c800f074e14d402287070d8a27440ed42bb86721b0c29b82bb001d09663c38746843b09643ca417f8a7e145c016855f0f721eec2908749043a2172061c5170a7e07cc1ab81730d7e1344235802d131a31ac1bb85f50be6199433380c30821002e024800b02fd0b6e29a86c306820aea169c35f04031be4100406f80de04520aec3af036d0206060833106b209d40ae845305a602043428ded1bd636ac2f58d9484331f74015c02b116d032629980c8805700ac46442038f7605920eccadb1bc502be36281770a0a02ba015c02b00ea0cc41b582f70df20dea08dc20311f902164408c17115100ae015810b11ce067c44040818a1a0862036c541119d00ae015810b0346239a015c02b00da0d5429e800f0a3223f441889090102118460a8983115219a40ec88d6810323f4042883080db098c41a402b821600ac489806d0102046c0cc88a8823714f428c890903361cb42af86690f76239c198891104b2235a040c06d0102197439f8e9f12b5020623c83550a7a146448482f11daa1cb42af86150c2e199433487bb19ca0204197802d0b1e1b32040c96b1342195c040406d8a7a01b408d853305ca155c06485708237242416d811b03371344481406d8a7a066c3d9806d182e0bb2036c55302ee1b0c0368471099e10ea0cdc53d12120bc408d819a85e3242426784d51222032e03b88f2805705dc04180cb122614cc002802b07d61bfc44f402b8a7a0b94299802b07d60bb637f88268197244c0028911115214f406582e5982e20c2065c3550a7a133c0158a350196218a015c4cf06aa14f460c802b01a5020e2828003010611ea16fc4d1120d08ae26784d500ee23da08dc3550d820834195851902e2277c76a872d005a1ee43dd87c30c2a19a42fa876b0e9208ac08d817e85b7242429d8d2b0337305c4194129941a229a057c36b0d8a14b4057812881ab035408a8ce3033508d632b8471027a08d446342d78a5a186216ac4e90f010b3e6728780859b195c6fe42c78a660faa161cb9b0f310b06738814d054d084e209852d1a9a36a469041cf84e2073c5358155058d065e274838b1aee10540c28e0908c901be038806f003104860908d96821f1bcc19f86c306d615544b081970bfa084c757810f04650afe05589d4853303942a5829883130d9c07081770aa627d42098189025102be1b580e30efa02bc0af81590ae907a617b827503d108de1ad823683d30cd40f442bb808a0e9a14cc413049a14442398e0681ff038c2a98e1301fe36da0b4c0e102d2154c4fa841308b2057c0ac8db70aea356c2f68d21071e164a034c2f300d10a4e1c9843e808f104c02341898a2212f46db41298aa605dc20980e30efa14440948cda815f062469040698ca209d471e4047827e152c1268db701fe0edc05740398a9a14cc36184131c2636dc09f8069076e15d422189ed045211fc239804700710a062a880e51c3902be2ba8e3e808b152c0548175082602bc02242738c020e42137c30f04c309e402e421f81be0062108c6d11ba9055e379815683030d9474640178de6) (q (ReplayFast.packedGroup 6 0xee40fb822504a500360078908800f0a0c0028177000e002610785d71c05001e1418005002a0384004800f06ce155c00384a504a2173c0ce81a30c3e34b44fa836704a2380c3938b6504ea0f5c06d833b0e0a1ad435b84ed1b7618d466d85c0800f00540d18553050600144fa819d042a0c5c180830f01c203dc004800f031e05dc11c8557043a003406d82f30cda048405e8d790afa15e400f8ec10e4e1b4c2208bc90e2e00a429c87050d6613b46c983bf0a221124120803f000e2f940f78bee800f001c39887331a2e1e3c02283e1197a0f2c658404598120f2c601403f97e232fc5e382b519ad00a600781a30aae249c35780290ae200c613388a8805310a447e400d8506001400a80e113ea08740d1819d042a0c04004800f06ce155c31e8651001a1c140c4866d05ce1aa405e80e704550056004800f002a0bcc1418005005232d44fa4029850600140798009001e005417b890905e60b9c0e38283000a155c4fa821d1c0606e43368aaf041e02e40148031037e00d42b84031899e1abc277803f142a03e2014c2f712120bcc17386a9033606fa00ac283000a03cc004800f050600142ab801502ee27d401480310bae09d470285ed0be202ea018c9f5043a0d9c701807f03a20c0410781990372375407682af030e3b5c21b402993ea0d9c32a86491c0e349c12b82550cb60724180806102010056004800f050600142ab836702ee27d433685d704ea003471b8339066206e2006c65100ca0c541eb40098506001400a8957050600142ab8367002a0024014800d01c209d41798ba5073227d42a98db702b22f3c2ba807500dd00a613a836702ee0ce4241866f07ad0036179818280130a0c002800d008a24245958029002a00c40cd80090d62110407d811703f1002600a8029001a0674141800500622cac1b3817700120ff405680cd049207d2018c20f01290026014800d00620a0c002809f008a06744848b2b002a066c0388eed015a355c02c800900ae012c34e80fa809707ec0254071801a2cac29a824f179230e2025ccd5198612b46104031850600140228909002a1aa4151819b02190036014800d02a20a0c002855705ee06e403c80e1002a0b1c1b3815b006227d4701807f0cda35e475f403186ce05dc14a829d049e1674569866f022500360a88283000a155c01482f7037201e400a80710d6600c400f800d176227d4701827906020482006c0e1094a0954187830118d20034720808e80631acc07083671b92012c7008b65061e0c0401880cc80e3054414180050aae00a417b81b901c200540b084ed00e234546f341138c160612056c0ad13d101c603c80e106ce09441878301019a044c16280711c6a0aca0b0c283000a056e07083671b9205840ad804b1c0215d41878301022a00c60188208819b03345bb4151850600142ab802905ee091c0dc410d999e07ec63b40e78aae15c4695819b10fe190c08f404b81c20d9c6e4816102b617942ba807480530a0c002836702ee00a419c8b2b0096083c0598ad50fd2070409c8231021a0a9a025c029165606741418005008a0ce400a836701ce012c07686b50332380a076c01f15ca0c3c13c8bb104ad012e141800501ce0d9c0c786550c92054434686a513ea08e47008cb500fe085c42885f10c6a172401f882f0095039e19c80e701da2c6c0ec41518506001432a81c913ea0ce462f816c80530a0c002855702a201e401481b882a300541418005032a09840a889f483330c3c180819882a305440ef866d1af207b20efc0e106ce05840ad857500ea17940ef830f060238da0a8c6bd0d6a12e400f866d02a109861418005032a091e32a86490443381c77441ed88820ac20cccec315c90656141800506ce00542ab818383720cc41bd41519af20e8a00ac283000a387c00a40db9c6e38e200ac283000a00540d1855701b61c12090c66d1af2023e0e482b2802b0a0c0028557002a023c6e782e10372065459587de811f023c0cf84830ca21c12047c2f304ea05dc1b381b9066219bc1eb82dd1c6e38d203ec89d0a8222b2036c06d11d5005614180051c3e005201ac26d048d0056141800506ce155c01a84a1002a13b4090819f0a6a2cac38286511dae0664300815103da0a0c002826f067201f404781c905ce0acc0c181be83db134426a88ee837f2d544138835103e20b4412831f037d005601a8283000a155c090819f0a6a2cac38286511dae0664300801502a3039c07681c91dd900562ab819f0e0a14d476b86010332194459584a1050600141b3809f0029048601a853b050600142ab81b90f4a0cc417b80c903360c2c3dd812101e612841b3807f13e90486090881b0f5620ca090c8810e9230643d588aa802b048435786ad03923bb400a89f51bba2ada090c6510672023e0e4821115e2098201ac0350506001407985570506001448480450372032417b8331028a0d9c6e4816102b6077c0a8808f061e019471881850e320484155408f83be05441878e36806b242427285570506001402281b905ee0cc42a7814506ce023c3458693006a03cc1b38dc902c2056c2608151071e1012047c0f309ca121c59d8ae906ce37240b081df02a20c3c10b8851071e07b431a808e83f307e45ca415182a2077a0b6c66d1aae05b40308b6e81f320ac110883480972fb407c804a8483332c0f78c8e8457) (ReplayFast.packedGroup 6 0x22b4483845f031a23da037c0db1205016e02480b7008e005406680070216237c07d88bf116623a406d832911c201bc44f80c300b501be29888df001e28240c686e911ba04ec22f8101022e062a024c913008e14dc47388fd001a005429f80f70a2a22dc12e88a9014e1ba404c8049017a240c22f81cb1a51010e0038043116d011e5fb80159126068c449819d0029009e47080db11d100562ab81b5000e011c46488e700622b8444084bf0c260054013811b00de3b2c489402786ce03840bb800f004e27d2023c04700e6042601b88b680e704244738015001e2204484853b021e047447e806f80de21840398910821f001c087411d916e15841a3811c821300344738913002a042208ec10d1221042629d808f021223f4037c09901c6117c46b806f11e5042618e85610f861c7c17781088237240432c88fe80df0d8c3be815f02b22a440374027841e0f3c01341178c263b742d7403386ae338440786a303262f343fb803281bb031c06e82a8822b1544055852d1ce201ec4f685ff052615bc709862104520b041888c3a82270c840b88113020a1d1c401828d0ac5044e14282871645043619387bb14fe1f0a082c3550d820e02080c099043d03f628b86bf069214fc0b9831d1d72158411d87bb0f861d84672871f18ba0a1c62940fb801e238a07cc1c7002103ce31281ba80f714b403d40cd8692033206fc0df0575005e6b38016816f1f2c00840058506001204cc099016d03c62a2862a81db16b40a540eb88c230446b440e7864e144c09a80298a7e00a42af40d5864a06f406a40d78a7a035a067c3410b790126360834902e6059423584d10f7213cc2488c0b1daa0b2c0ff840d081e01242db80ce81bb02e43ba40218042146a06dc2a102c9035e1a583da81ab0bac14840cd86ae0d4c4be409588c20252056c8130ea61eec056855e819309c417d8a6a818717dc40180b9005902f675c82431d9502ee0448ee3102502e6670880f015b129c717400985d2002204fc0890aed026e13882e90591025639d8560811f150438e8860810f21844b9825d12b101fe1498e1280f705e423882e480f3381c0a4407586920c7c29f855f07b601d426987b880eb0c7c29f82050abd01c631a86b8806b38bc343856c8013055408e400780120a0c002807f000e155c01a807b036a0d84107817503c100d60048283000a01fc54a800700ea155c04780870e0a0024141800500fe0cdc107800701560114119804f0bfe00d4530853515aa01c404a85f91636079406e84ed15d21e2403c82a6806b155c0438034811f0024141800500fe083c2d9800702ae01d603a800c80cb019446b408780120a0c3d2800480ff00240038283000a155c3d281b680f31ad40eb87f080b7016c46f4071808a076c0548b1b01ba03f201ac0070369002610380350012001c03888fd112622a4488853f0352071c3ec4071806a002447e8061910222a40988910801300241034059807e23d2004c07100b200d40d480091212018428b8831115201e4481891b14b2235c479815508c607aa03cc32d02ca030c3dc891319c22bd40f4406192120a0c002835b0a7e01843dc830b1a56135452c88f480c30bdc6708a6b11b209d457a87991229002602c81a900e214fc5958535006a0a0c002823915d216d46ec8831115224444898c2d0c560cb4231806711e633945c585030d9e1b3470380090bde18f42ee8023071901660038557036a00d40038283000a018444988a911022444489832d07c6235c2a1817f1212133c02c82cd025a09645cb40599226224c2a189090aae0164620406186b6080202cc03f036500d60038035001e01846fb8059054901d646b806511250166328867b067609d417982ad0b460162034c00f038623ea030c283000a001c11b87fa80b30bcc13a865106762b9201ac6510676001c2ab839b019214cc01a82d90bf601a402c815d00e201d414d806106922434075890680eb155c00381db02722cac141800515d2161420980f1076a152c703845c80e3001c44940658a86244a030c21911c5016606480070ff5015e082888c8097003c47d812910fd011610a80d7082e026c043403f81ca140a01ac5790af609ca00fc269115100262a5841308a1001e0038283000a05dc00440158a32145443d4007803e0a0c0028015001e038400381f10872255c6968a8d17b60c043db83d2800f007c1418005002a001c0ce800f01c2195c1b389f50aa600d41798e030cda2abc05e80d5022a04f438d8ec109d22c5a01ac283000a27d40038015003e003c0d180e10aae00fc32b8367006a1c1435e86b703322d9412840358d8600d201fc00709d2000c2678283000a27d400f8015033a003429d800f01c200d43e5855f0f761d2408d40358cae0d9c19d87b31c520844113807e803f0a0c0028015003e001a014ce550f75007e29681770aa6053404082210a12000c274812a802b005400f800f038e1f2c484853b0ac21eec3a4811b033e00d4473401f802a05dc0038083050600144fa80f31c3e14b432b83670aae007c19c819f0286246c52c8b2b0e0a01fc001874316160acc2bc859d1b8e1c9c066401f82ee020c4fa80f30cae0d9c0dc833105ee0dec014801f1bba379a014c2770469007e198836702ee09d45d282dd055a38dc12d4015800e0a0c00285571d3e27d42a98b030372))) (q (q (ReplayFast.packedGroup 6 0x20b426780830f390036194851706aa14f400b800d1056206c413809102e2044c082834f0512047a01cc047010e14f4002802b002e155c0288039063a20c400a8ee90c26315417489090e16235a01cc02b002e209c474801501c600e44714051802e00344184047800a067c023826511cd011e002819d106100ce00b800d0d96003c484853b0a2e26fc0b180eb12690086064851c8017002c00b800d001e22144808835014e0252005c0170a3214544974005912622dc0238033010e0084002800900a2006c23c832f0a2e0d4c0048909015a017c672800b05aa1354460405f865e145c0048543015a018446b8ce511ce0d6417a82d500be01ea028c0051192010e73c89028043021c0198047000a23240108043110200240ba80831211010e1948517001202b4440803799ca25fc38340218a2e0ca4037803710fa008443f40378012145c0d487070bde1b3c6728a0500ce26a2019c047006e033404380510066244400480c5121100ce488800500120afc01980431d3e22fa019c0090a3202b43a48577011233e4019805f89aa23ca019c5190a86128429f89df018e1ee446b88e705ea00ca028c00500be014428c890b120a232c73d806680a3002420985330d86155c48480df0a9600e409f80c101b215d400c80511a420e3c620405f9192017c48140cd806e2202062c083007205e41494037808e00240d48911085600da056c53f015902be00b85190a2624d2023c047112501ce00b8896808f001c45b80470a2e244402385bb00c7144c4814047906211343ab8817010e2f3430980c50fca198c0238eb70e42133c23180af00e624242a58083049a018c0bd80f480e714b4267807311e624443278413071635dc24a84ff0cd502be75b84cf089a1d5c40b8ce10f720d4c29f80d3015e102448440af82ca240a043c017122501fe00b888480f71b041a9853f02e6157c1688c6b0f72091416140618a2e0372023c831116e08fc47e4017800e232403080171cf2011c03d8009015e240a00bc01711010186030807b802e01fa02fc4d101cd011e03d8017802e1b2c07780090152011c06780170d9603bc00485350152017c0ba82830502154438380cd1a4217bc56a8da9051603b40c0880d0cf21c7c04340cf802e1b2c07780090152011c037801680830cf407486e8802f03bc00480a9019e03bc004805f01fa0a0400b804081fb03bc0048535015205d414180cd0dd103ee007806f121103be15c805e81db14d405481750e0e033469083a71b521bc2067c0cf008f154408a804680bf017c47340e9841e015407640c98e92080a05ec0c901790386418826b11510336690812505c9032643b858d11bd030e44f8c1710ed02f60be8856816b1ba40a081e280ff017c75e407b8ff6017e734805e80cb083c1998d0b060609fa02fc06500f61bd402f888080f701ec03f806480f708f4032405f80ca017c0d1816700f620c202fc06500be36f203fc28f0011019603281a300fe20c2039c517119220c4194807280cb019445b407381ee232444980db0e42113475b890301f2118c3a984cf059e23ca032c00500e60ccc46485b5045e242403288d680e701cc0cf88b700e600ac488800701d222a444080b50177068c41840b582e2083435f8c190e8e0d3437c8c7d11ad01ce37c8bdd0b6a001c45b88c902d6224c05a88a906521afc1a9820d121201cc46b40b586a622ac48588d9041a0c940aa8a7700e5029e29d87f4814b004c1c3408d811a14744b3409b8e9215da012c1770a5a009434c846d09c20c4c323830480ff098c45b407b9152097c45b407382e60322034c0810369019644982eb06a6073a023c21300f601fa00ec031002a011c00480af00dd00560ce81a311ce011c00480db1dd2154c0718db70b9a184c250801d13ea02d400a86590f8e241a00ac9f502a6068c43e80150a5a05a200ec0db0d9614ec004841f003a0d1c4408659021a241c07784e6808f011c030c91100bf359c004405b8156181c19f8cfa808f06740d1891105060024299805b11d6221402f84cf09aa0b7c02388f680bf002429986c313be1eec3a4851d120e39f4456825d010222ea02dc0090a660a0c250805b099e135402f8d6111ba011e327804680bf002429986c30a760d2c774808101fe184c4408e3f0dca146405d405b91ce00241a58ee90c260fbc440404788ca0e2c51e80a50e7a125200ec8bb10e6196445c401590ee221404d88748013003c48488fd001a007400480150a7e1be44888bdd11ae29ac67080911e09003600689130012011c0d48009003a005447e80611222397c4404047800e23244898009116e3c1400a8543003a002419388fd0d820d4c29f81731222235c048835905ea338440782c3032609145e6401d801e24240238009066a16f40d48015003a001c46488d71102363c4814047802a0034032801d9a0e002647380071192005429f831d001a002446b810b150e0072018c0071191007648988e7008e001c00a800f006202dc02f88c311f601a418e805b0039017e00388c9006202dc0238015063a003404c807300be012440140998a86235a039c31d002a2ed400e405b8172398417380d68063011c0078031121101262a180b901ae01d410d4031806200542a1819111ad011e0038015001e011c024805b1202243445d88eb119a245412e80db01fa) (ReplayFast.packedGroup 6 0x146419380290abe04cc09787bb11b61d2463581ff0d0e15da016c009111e22542968ddb0059009e44585731129008e0028239000203dc043853d007e14642af87b90f761d242bb8eb5026604bc00c8005002e224c00a83f91211006667080348017007c005400d80360022005c1a310dd000600580230002003429e80190a32157c3dc87bb101e1d240198037008a00f448480270a5a048a01ec0170a8201f460c8824806f14f428c855f0f72203c41988d9182e15040a288aa806714f428c855f0f761f0c38f87b9101e007c00b80330042394426580c300da0512010c8e911b20ba42654019801a14f40058023003e00dc28b83290abe1eec3a48ce50d9a18f400c8909004e11b429684e11b9a3bf401e814702f2020a00cc0230002003401b85170a7a157c3dc880f003e0082006c00b0046007c01d80310a32010402280191212003c23684e10a5a01343dd855f0a7e009403940018046002c00f803b007e146419380470a7a157c3dd874919ca15dc75a8089025a0034022802d0c221f1404985ef0c7a20c460b88a31c4e28f40e688a108c60002006c5190a7a157c3dd87490aee022417a800506c2007c2ab88330e82305c47f88ab001a083c03286050b0219fc0ea805d013a0b8a023c00b004600ec01f85190082011400c8909001e11b4270852d184a01346c28072808b00140a283330f92277a020c017122900fe00f8880806f007c441400d87be0032019c82710c22092011c00b1d3e00ea00cc0170a7620d460b88ac801b00640d9400b803e002c4998005004614f42af87bb0f861d2438f8033064e15dc75a851d01120034045802d1ca2293c2f7848d114a342c08c4033803e002c011803310f900660bb8361041e0ccc685831b0162028413d8aed00a60062019c01f126614f42af87bb0e92109c0064023801600c401180330e9e203400b874d122900ae29e855f0f761d9400f887510ee21c419a86ff0db218f406a40218a8221d2005c02b0a7a002c01f8145003e14642af87bb0e923ad428e808b182e2292005c037005614f4005803f004220b44708c170916229201fc03b0016122c00f802b103614f400f8084806f0db401d4023802e008a015c01f015e002c0028017005600ec01b87490f76157c29f8413012e273c07989548077007c75e4037805600c4019c145003e02bc00b808d106900c600f807e8057007c00b888500470084483400b803e003c495800b121214ec2af87bb0e92008c0078909003e003406d887d105a1d0447c4023803e005c17c80db0065002e00f892b0016008c18e80468047007c495800b0a7a157c3dd87490046009e00f81450095008e00f892b001614f42af87b9101e15040118875104a1d0446940238016341c00f892b0a7a157c3dd87490179002e005801f810e009c07b801f004600c446b808f028a0382011c031004e021c29e803f0046239c00f8175122222a446b81f311fa00ac23188f3033e224c2a189090106077415b8902805700fc48880231152021c4738005047203c401b4023804e03dc0a2801f010e239c46b8543006d007e013801f005600141b0833d02ea083c3e98ad5016608b402780230076015403c402b804e09b447382f50092010401f80b7010e14f401380f701f215843dd8ce5008a183c05b853d01ee03e42b087b9101e003c002836106ae0af44088bcd0d461e6406086630c26074c0ea827d062a0ef4323802a80930014107803f016e021c29e802701ee03e42b087b906c2239c7408036808b067c02b4041807e001c46480fb122100fe01f826d004d00fe0138005007e12ac00f403f804e003c4848087000a23f447387250dfe1ee4407854111ae0bd426c801e806f067c4494027800a20c40138037001214d40548175033a03944f68891049a1f3c14c4037808a00dc0138831001200fc28b8038807f00fc01b8027010e20c4003800900820012022c087007e00dc01388310012001c0028c2d00831c1c07285ef11922424488831d00d6093201fc037004e021c4188009035223a4471801b000e22fc004800511c2109c01f8eea806f20c4004802705b62422013c831003a224c0228831010e002429a8007015200140138037013202d40b7819711e613541838048806f01144188087000e06a400488bf11d2145c19480370159009e0228831010e002429a800703520014616802701320d84020816f00be240a020c1e700460102013c007004e22fa022c831003a00240d4800500b60114125888a808b20c40038005001202a41d28341010e01142a180510c9e35c421e8641027617ec03180611179018e41880090152021c00280510c9e06a42a1843d0682190402283a51a5204ec6b885fb00c60c7446b81d305de15aa031c06300110126002804913e1018e02288cf00c319d440387ae80a3021c418800901520e94096800500b614d40d48063000e001405687a700a2240c268805f00ea0c7444d405f800a0594024c0490f71014625080090aae23842b8846b06fa3482023c2ef01ad00e600d890a805713a40384005916e098c002400d910614744824005801a02ec002400d808e155c6308047010e0d54002802b02ee005c01c800d00a200547748613093e204c672851b00be1964440405f91c6020c4704051800a00ac0438047007200341aa81771036209c73c810d08fa)) (q (ReplayFast.packedGroup 5 0x4449891102222202004c913001600143e6800d035e042400685490dee00040fe87d1015600242ff86050ade1cdc17e8309045a18c41f9400d8a921bdc00087d10d8a00344ec802f03620d7c1d483330d3a0dea006c00102060d7c0d68d6f0a921bdc3e88527001a19c44f68dc500261692005c913000a002c57081a5034e20c440088e6801700141b586f70e6e00040d2800f0fa2149c00681a1002a002c4f6814f0b42004c0528d5b0021001e00286fd002e006474f8d07035a235c4648903000e220200cc0010f0a081a00bc1370009003600680048023100c00888f2801b138c00b400b801a38fc0058a2a802f15a42938000802b1bdc338401180220a5c0e283e480230a5c00883d907822e32008cb87079a32ba003c0071212363c0834007800a001c000400f8dee02fa006c5270fc628a2005c0131ab61ffa004c0ab030a18c477a400789c62762000c001002100164878001800e232401f8005001e002400084cf001601dc00d88f309aa2422005c03f0086001601f800f001a00040048005001623d426a80388017002400280390a32001400b8915001200740058894800b00240028d2b120a135c02c400f801a0004043800f007e244441880151212146429e801f008614b43c681230f761584231802500ce252a00ac4d5099e032c0cd400f810e00fc418874111f9002e05c800b19f1003600680011d3e00540078097001e00040028557188218945c5401583362422006c03b001214cc361801f000a155c034400b8e8e027a000c0050002008c00680870d8214f400581710a320c9c2af87b90f761d242bb851d0112006400a802906a209c476a876b0c26082c252802c802b14f428c855f0f761d2428e8ce50012005c01080271ca2005426588e105ae238a00cc00b0a32021c29e855f0f761d2428e87b9064e05c4360800d00460004002801900520d441388ed50ed6184c10584a51d3e223a014c1a3111100660058519010e14f42af87bb0e923ad4096851d0f861c7c3dc880f0046235c2a0886111c207dc471400b801a000400580010046003404380190a7a00ac1a8801f110600a443b402b8a7a007c4928923069600a609380a28033002429980050d86007c040886e801b008c00080f70062006400680f700320d5c29f801f000a21d418688830abe3b5463583290f720e7430980c10a4221dc10587ac803314fc00282390a320c9c014855f026604bc3dc87bb0032026a006c0010062008c0048533000a016c00f8875001a21dc01585131d3e21f2006c01f0a8621fc002800900b621c4192853f073a0034111887c8063008c000853f01ee001411c80170062) (ReplayFast.packedGroup 2 0xa00240038003001606ac0004003800a0694000c83101a2000c00281ad0002001c0054003834e0012000c0051226069c00281af10621bec00088a904be148c45b400180021b7c0044001922600043f0854713b213ac001802f0017))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24510 : (runProg 6 (evenMask 217) (s24510,get4 s24510 0) p24510).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H1_R1_H2_R1_H3_R1.H3 := by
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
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
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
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
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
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
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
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
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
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
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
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
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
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
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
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
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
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
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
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
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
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
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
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
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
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
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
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
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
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
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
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
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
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
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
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
  have Z2628 := (m.sepC 51 (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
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
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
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
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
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
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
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
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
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
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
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
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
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
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4105 := (m.poolC true [11, 55] [16] 0 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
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
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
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
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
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
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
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
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6045 := (m.poolC false [5, 17] [12] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 17] [60] 0 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6165 := (m.poolC false [6, 63] [12] 0 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 58] [12] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6291 := (m.poolC false [10, 63] [60] 0 0 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6377 := (m.poolC false [17, 51] [12] 0 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6379 := (m.poolC false [17, 51] [60] 0 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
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
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6522 := (m.poolC false [27, 57] [12] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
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
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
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
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  intro h12 h20 h24 h56 h64 h76 h80 h88 h103 h104 h120 h124
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u84 := (R u20 Z989 20)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u17 := (R (R (R (R Z4105 u12 12) u56 56) u76 76) u120 120)
  have u81 := (R (R (R (R Z4106 u12 12) u56 56) u76 76) u120 120)
  have u33 := (R (R (R (R Z4107 u12 12) u56 56) u76 76) u120 120)
  have u97 := (R (R (R (R Z4108 u12 12) u56 56) u76 76) u120 120)
  have good : Claims4 f s24510 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3868,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u20 Z1005 20),Z6010,(R u20 Z1005 20),(R u20 Z1005 20)⟩,⟨(R Z1866 u104 104),(R Z7247 u64 64),(R Z1866 u104 104),(R Z1866 u104 104)⟩,Z2777⟩,⟨⟨(R u1 Z207 1),(R (R (R (R Z4917 u12 12) u56 56) u76 76) u120 120),(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R Z1304 u81 81),Z6360,(R Z1304 u81 81),(R Z1304 u81 81)⟩,⟨Z2152,(R Z7556 u64 64),Z2152,Z2152⟩,(R u124 Z3035 124)⟩,⟨⟨Z360,(R (R Z5028 u12 12) u76 76),Z360,Z360⟩,⟨(R u93 Z1486 93),(R Z6568 u64 64),(R u93 Z1486 93),(R u93 Z1486 93)⟩,(R u109 Z2319 109),Z3306⟩,⟨⟨(R Z695 u16 16),(R (R Z5547 u56 56) u120 120),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R Z1733 u33 33),(R Z6838 u64 64),(R Z1733 u33 33),(R Z1733 u33 33)⟩,(R u113 Z2512 113),Z3633⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4737 u12 12) u76 76),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u24 Z1108 24),Z6052,(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨Z1925,(R Z7387 u64 64),Z1925,Z1925⟩,(R u103 Z2830 103)⟩,⟨⟨Z283,(R (R Z4956 u12 12) u76 76),Z283,Z283⟩,⟨Z1347,(R Z6398 u64 64),Z1347,Z1347⟩,⟨Z2189,(R Z7706 u104 104),Z2189,Z2189⟩,(R u124 Z3090 124)⟩,⟨⟨(R u65 Z434 65),(R (R Z5123 u56 56) u120 120),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u29 Z1503 29),(R Z6608 u104 104),(R u29 Z1503 29),(R u29 Z1503 29)⟩,(R u45 Z2338 45),Z3341⟩,⟨⟨(R u80 Z807 80),(R (R Z5703 u56 56) u120 120),(R u80 Z807 80),(R u80 Z807 80)⟩,⟨Z1765,Z6903,Z1765,Z1765⟩,(R u113 Z2554 113),Z3690⟩⟩,⟨⟨⟨Z87,Z4804,Z87,Z87⟩,⟨(R u24 Z1155 24),Z6114,(R u24 Z1155 24),(R u24 Z1155 24)⟩,⟨(R Z1973 u104 104),Z7517,(R Z1973 u104 104),(R Z1973 u104 104)⟩,(R Z2967 u60 60)⟩,⟨⟨Z300,(R (R Z4981 u12 12) u76 76),Z300,Z300⟩,⟨Z1370,Z6440,Z1370,Z1370⟩,⟨Z2235,(R Z7770 u104 104),Z2235,Z2235⟩,(R u45 (R u29 Z3121 29) 45)⟩,⟨⟨Z503,Z5220,Z503,Z503⟩,⟨(R u93 Z1536 93),Z6664,(R u93 Z1536 93),(R u93 Z1536 93)⟩,(R u45 Z2394 45),Z3424⟩,⟨⟨Z926,(R (R Z5803 u56 56) u120 120),Z926,Z926⟩,⟨Z1819,(R (R Z7015 u64 64) u104 104),Z1819,Z1819⟩,(R u49 Z2591 49),Z3763⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4883,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u24 (R u20 Z1206 20) 24),Z6210,(R u24 (R u20 Z1206 20) 24),(R u24 (R u20 Z1206 20) 24)⟩,⟨Z2045,Z7536,Z2045,Z2045⟩,Z2997⟩,⟨⟨Z334,(R (R Z5005 u12 12) u76 76),Z334,Z334⟩,⟨Z1409,Z6534,Z1409,Z1409⟩,(R u124 Z2271 124),(R Z3232 u64 64)⟩,⟨⟨Z556,Z5475,Z556,Z556⟩,⟨(R u93 Z1590 93),Z6793,(R u93 Z1590 93),(R u93 Z1590 93)⟩,(R (R Z2459 u16 16) u64 64),Z3555⟩,⟨⟨(R Z988 u81 81),Z5974,(R Z988 u81 81),(R Z988 u81 81)⟩,⟨Z1835,(R Z7099 u104 104),Z1835,Z1835⟩,(R u49 Z2682 49),Z3818⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3877,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u20 Z1009 20),Z6018,(R u20 Z1009 20),(R u20 Z1009 20)⟩,⟨(R Z1870 u104 104),(R Z7282 u64 64),(R Z1870 u104 104),(R Z1870 u104 104)⟩,(R Z2781 u120 120)⟩,⟨⟨Z247,(R (R Z4925 u12 12) u76 76),Z247,Z247⟩,⟨Z1317,Z6368,Z1317,Z1317⟩,⟨Z2171,Z7582,Z2171,Z2171⟩,Z3051⟩,⟨⟨(R u24 Z369 24),(R (R (R (R Z5043 u12 12) u56 56) u76 76) u120 120),(R u24 Z369 24),(R u24 Z369 24)⟩,⟨(R u93 Z1490 93),Z6576,(R u93 Z1490 93),(R u93 Z1490 93)⟩,(R u109 Z2323 109),Z3318⟩,⟨⟨(R u80 Z712 80),(R (R Z5582 u56 56) u120 120),(R u80 Z712 80),(R u80 Z712 80)⟩,⟨(R Z1737 u33 33),(R Z6847 u64 64),(R Z1737 u33 33),(R Z1737 u33 33)⟩,(R u49 Z2523 49),Z3641⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4741 u12 12) u76 76),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1139,Z6066,Z1139,Z1139⟩,⟨Z1937,(R Z7493 u104 104),Z1937,Z1937⟩,(R Z2835 u120 120)⟩,⟨⟨Z288,(R (R (R (R Z4962 u12 12) u56 56) u76 76) u120 120),Z288,Z288⟩,⟨Z1353,Z6410,Z1353,Z1353⟩,⟨Z2203,(R Z7729 u64 64),Z2203,Z2203⟩,(R u124 Z3094 124)⟩,⟨⟨(R u65 Z447 65),(R (R Z5153 u56 56) u120 120),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u29 Z1507 29),(R Z6620 u104 104),(R u29 Z1507 29),(R u29 Z1507 29)⟩,(R u109 Z2358 109),Z3359⟩,⟨⟨(R u80 Z817 80),(R (R Z5739 u56 56) u120 120),(R u80 Z817 80),(R u80 Z817 80)⟩,⟨(R Z1789 u33 33),Z6948,(R Z1789 u33 33),(R Z1789 u33 33)⟩,(R u113 Z2558 113),Z3725⟩⟩,⟨⟨⟨(R u1 Z99 1),(R (R Z4822 u56 56) u120 120),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1186,Z6144,Z1186,Z1186⟩,⟨(R u103 Z2015 103),Z7522,(R u103 Z2015 103),(R u103 Z2015 103)⟩,(R u124 Z2976 124)⟩,⟨⟨Z317,(R (R (R (R Z4987 u12 12) u56 56) u76 76) u120 120),Z317,Z317⟩,⟨Z1383,Z6494,Z1383,Z1383⟩,⟨Z2239,(R (R Z7802 u64 64) u104 104),Z2239,Z2239⟩,(R u109 (R u93 Z3151 93) 109)⟩,⟨⟨(R Z507 u76 76),Z5267,(R Z507 u76 76),(R Z507 u76 76)⟩,⟨(R u29 Z1556 29),Z6680,(R u29 Z1556 29),(R u29 Z1556 29)⟩,(R u109 Z2411 109),Z3452⟩,⟨⟨(R (R Z932 u81 81) u84 84),(R (R Z5848 u56 56) u120 120),(R (R Z932 u81 81) u84 84),(R (R Z932 u81 81) u84 84)⟩,⟨Z1823,Z7039,Z1823,Z1823⟩,(R u113 Z2605 113),Z3771⟩⟩,⟨⟨⟨Z141,(R (R Z4890 u56 56) u120 120),Z141,Z141⟩,⟨(R u24 (R u20 Z1213 20) 24),Z6240,(R u24 (R u20 Z1213 20) 24),(R u24 (R u20 Z1213 20) 24)⟩,⟨(R (R Z2055 u39 39) u56 56),(R Z7540 u104 104),(R (R Z2055 u39 39) u56 56),(R (R Z2055 u39 39) u56 56)⟩,Z3018⟩,⟨⟨(R u103 Z341 103),(R (R Z5010 u12 12) u76 76),(R u103 Z341 103),(R u103 Z341 103)⟩,⟨Z1414,Z6542,Z1414,Z1414⟩,(R u124 Z2282 124),Z3258⟩,⟨⟨(R Z560 u76 76),(R (R Z5499 u56 56) u120 120),(R Z560 u76 76),(R Z560 u76 76)⟩,⟨(R u93 Z1594 93),Z6801,(R u93 Z1594 93),(R u93 Z1594 93)⟩,(R Z2482 u104 104),Z3575⟩,⟨⟨(R u20 Z993 20),Z5986,(R u20 Z993 20),(R u20 Z993 20)⟩,⟨Z1840,(R Z7145 u104 104),Z1840,Z1840⟩,(R u113 Z2719 113),Z3824⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3881,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u93 Z1076 93),(R Z6026 u64 64),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R (R Z1894 u33 33) u39 39),Z7311,(R (R Z1894 u33 33) u39 39),(R (R Z1894 u33 33) u39 39)⟩,(R Z2786 u120 120)⟩,⟨⟨Z263,(R (R Z4931 u12 12) u76 76),Z263,Z263⟩,⟨Z1329,Z6377,Z1329,Z1329⟩,⟨Z2180,(R Z7617 u64 64),Z2180,Z2180⟩,(R u124 Z3082 124)⟩,⟨⟨(R u80 Z384 80),(R (R (R (R Z5052 u12 12) u56 56) u76 76) u120 120),(R u80 Z384 80),(R u80 Z384 80)⟩,⟨(R u93 Z1494 93),Z6588,(R u93 Z1494 93),(R u93 Z1494 93)⟩,(R u109 Z2328 109),Z3323⟩,⟨⟨(R Z747 u16 16),(R (R Z5621 u56 56) u120 120),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1755,(R Z6857 u104 104),Z1755,Z1755⟩,(R u49 Z2528 49),Z3647⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R (R (R Z4747 u12 12) u56 56) u76 76) u120 120),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z1144 u88 88),Z6078,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z1946,Z7497,Z1946,Z1946⟩,(R u113 Z2921 113)⟩,⟨⟨Z292,(R (R Z4967 u12 12) u76 76),Z292,Z292⟩,⟨Z1357,(R Z6420 u104 104),Z1357,Z1357⟩,⟨Z2219,(R Z7740 u64 64),Z2219,Z2219⟩,(R u124 Z3098 124)⟩,⟨⟨Z466,(R (R Z5174 u56 56) u120 120),Z466,Z466⟩,⟨(R u93 Z1527 93),(R (R Z6628 u64 64) u104 104),(R u93 Z1527 93),(R u93 Z1527 93)⟩,(R u109 Z2362 109),Z3384⟩,⟨⟨(R u80 (R Z824 u76 76) 80),Z5760,(R u80 (R Z824 u76 76) 80),(R u80 (R Z824 u76 76) 80)⟩,⟨Z1799,Z6952,Z1799,Z1799⟩,(R u49 Z2577 49),Z3732⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4843,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R Z1195 u88 88),Z6160,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R u103 Z2022 103),Z7527,(R u103 Z2022 103),(R u103 Z2022 103)⟩,(R u124 Z2985 124)⟩,⟨⟨(R Z324 u39 39),(R (R Z4992 u12 12) u76 76),(R Z324 u39 39),(R Z324 u39 39)⟩,⟨Z1395,(R Z6504 u104 104),Z1395,Z1395⟩,⟨Z2243,(R Z7831 u64 64),Z2243,Z2243⟩,Z3195⟩,⟨⟨(R Z511 u76 76),Z5297,(R Z511 u76 76),(R Z511 u76 76)⟩,⟨(R u29 Z1566 29),Z6713,(R u29 Z1566 29),(R u29 Z1566 29)⟩,(R u109 (R u103 Z2422 103) 109),Z3460⟩,⟨⟨(R Z962 u17 17),(R (R Z5864 u56 56) u120 120),(R Z962 u17 17),(R Z962 u17 17)⟩,⟨Z1827,Z7085,Z1827,Z1827⟩,(R u113 Z2615 113),Z3795⟩⟩,⟨⟨⟨Z180,(R (R Z4906 u12 12) u76 76),Z180,Z180⟩,⟨(R u29 Z1255 29),(R Z6264 u104 104),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u109 Z2116 109),Z7546,(R u109 Z2116 109),(R u109 Z2116 109)⟩,(R u124 Z3026 124)⟩,⟨⟨(R u103 Z345 103),(R (R Z5015 u12 12) u76 76),(R u103 Z345 103),(R u103 Z345 103)⟩,⟨Z1440,Z6550,Z1440,Z1440⟩,(R u45 Z2303 45),Z3263⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z5521,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u80 Z1638 80),(R Z6810 u104 104),(R u80 Z1638 80),(R u80 Z1638 80)⟩,(R u49 Z2495 49),Z3596⟩,⟨⟨(R u20 Z997 20),Z5994,(R u20 Z997 20),(R u20 Z997 20)⟩,⟨Z1852,(R Z7171 u64 64),Z1852,Z1852⟩,Z2742,Z3847⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),Z3886,(R (R (R u65 Z34 65) u81 81) u97 97),(R (R (R u65 Z34 65) u81 81) u97 97)⟩,⟨(R Z1091 u81 81),Z6046,(R Z1091 u81 81),(R Z1091 u81 81)⟩,⟨(R u109 (R u103 Z1911 103) 109),Z7317,(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,(R (R Z2810 u39 39) u56 56)⟩,⟨⟨Z276,(R (R Z4952 u12 12) u76 76),Z276,Z276⟩,⟨Z1337,Z6382,Z1337,Z1337⟩,⟨Z2185,Z7690,Z2185,Z2185⟩,(R u124 Z3086 124)⟩,⟨⟨(R u1 Z408 1),(R (R Z5069 u56 56) u120 120),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u93 Z1498 93),(R Z6600 u64 64),(R u93 Z1498 93),(R u93 Z1498 93)⟩,(R u45 Z2333 45),Z3328⟩,⟨⟨(R u80 Z758 80),(R (R Z5659 u56 56) u120 120),(R u80 Z758 80),(R u80 Z758 80)⟩,⟨(R Z1760 u97 97),(R Z6882 u64 64),(R Z1760 u97 97),(R Z1760 u97 97)⟩,(R u113 Z2550 113),Z3668⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4764 u56 56) u120 120),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1148,Z6086,Z1148,Z1148⟩,⟨Z1967,Z7513,Z1967,Z1967⟩,(R u113 Z2939 113)⟩,⟨⟨Z296,(R (R Z4977 u12 12) u76 76),Z296,Z296⟩,⟨Z1363,Z6428,Z1363,Z1363⟩,⟨Z2225,Z7749,Z2225,Z2225⟩,(R u124 Z3102 124)⟩,⟨⟨Z491,Z5192,Z491,Z491⟩,⟨(R u93 Z1532 93),(R Z6652 u64 64),(R u93 Z1532 93),(R u93 Z1532 93)⟩,Z2381,Z3390⟩,⟨⟨(R u80 (R Z829 u76 76) 80),(R (R Z5785 u56 56) u120 120),(R u80 (R Z829 u76 76) 80),(R u80 (R Z829 u76 76) 80)⟩,⟨(R u103 Z1810 103),(R Z6958 u64 64),(R u103 Z1810 103),(R u103 Z1810 103)⟩,(R u49 Z2587 49),Z3758⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z4855 u56 56) u120 120),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R Z1199 u88 88),Z6182,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R (R u103 Z2027 103) u104 104),(R Z7531 u104 104),(R (R u103 Z2027 103) u104 104),(R (R u103 Z2027 103) u104 104)⟩,Z2989⟩,⟨⟨(R u103 Z330 103),(R (R Z5000 u12 12) u76 76),(R u103 Z330 103),(R u103 Z330 103)⟩,⟨Z1403,Z6514,Z1403,Z1403⟩,(R (R Z2266 u12 12) u60 60),Z3207⟩,⟨⟨Z550,Z5448,Z550,Z550⟩,⟨(R u93 Z1580 93),Z6735,(R u93 Z1580 93),(R u93 Z1580 93)⟩,Z2440,Z3496⟩,⟨⟨(R (R Z983 u81 81) u84 84),Z5958,(R (R Z983 u81 81) u84 84),(R (R Z983 u81 81) u84 84)⟩,⟨Z1831,Z7089,Z1831,Z1831⟩,(R (R Z2649 u56 56) u60 60),Z3811⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u84 84),(R (R Z4911 u12 12) u76 76),(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,⟨(R u93 Z1287 93),(R Z6292 u64 64),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2136,Z7552,Z2136,Z2136⟩,(R u124 Z3031 124)⟩,⟨⟨Z354,(R (R Z5022 u12 12) u76 76),Z354,Z354⟩,⟨(R (R Z1460 u76 76) u84 84),Z6560,(R (R Z1460 u76 76) u84 84),(R (R Z1460 u76 76) u84 84)⟩,(R u109 Z2315 109),(R u124 Z3297 124)⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z5535,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u80 Z1651 80),Z6829,(R u80 Z1651 80),(R u80 Z1651 80)⟩,(R u113 Z2506 113),Z3618⟩,⟨⟨(R u24 (R u20 Z1001 20) 24),Z6002,(R u24 (R u20 Z1001 20) 24),(R u24 (R u20 Z1001 20) 24)⟩,⟨Z1859,Z7206,Z1859,Z1859⟩,(R Z2757 u56 56),Z3855⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3873,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u24 (R u20 Z1006 20) 24),Z6012,(R u24 (R u20 Z1006 20) 24),(R u24 (R u20 Z1006 20) 24)⟩,⟨(R Z1867 u104 104),(R Z7264 u64 64),(R Z1867 u104 104),(R Z1867 u104 104)⟩,Z2778⟩,⟨⟨(R u65 Z221 65),(R (R Z4919 u12 12) u76 76),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1307,Z6362,Z1307,Z1307⟩,⟨Z2156,Z7562,Z2156,Z2156⟩,Z3037⟩,⟨⟨(R u24 Z363 24),(R (R (R (R Z5038 u12 12) u56 56) u76 76) u120 120),(R u24 Z363 24),(R u24 Z363 24)⟩,⟨(R u93 Z1487 93),(R Z6570 u104 104),(R u93 Z1487 93),(R u93 Z1487 93)⟩,(R u109 Z2320 109),(R u124 Z3309 124)⟩,⟨⟨(R u80 Z708 80),Z5552,(R u80 Z708 80),(R u80 Z708 80)⟩,⟨(R Z1734 u33 33),Z6839,(R Z1734 u33 33),(R Z1734 u33 33)⟩,(R u113 Z2515 113),Z3635⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4738 u12 12) u76 76),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u24 Z1111 24),Z6058,(R u24 Z1111 24),(R u24 Z1111 24)⟩,⟨Z1934,Z7490,Z1934,Z1934⟩,Z2831⟩,⟨⟨Z285,(R (R Z4957 u12 12) u76 76),Z285,Z285⟩,⟨Z1348,(R Z6400 u64 64),Z1348,Z1348⟩,⟨Z2197,(R (R Z7711 u64 64) u104 104),Z2197,Z2197⟩,(R u124 Z3091 124)⟩,⟨⟨(R u65 Z440 65),Z5127,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u29 Z1504 29),(R Z6610 u104 104),(R u29 Z1504 29),(R u29 Z1504 29)⟩,(R u45 Z2339 45),Z3351⟩,⟨⟨(R u80 Z811 80),(R (R Z5713 u56 56) u120 120),(R u80 Z811 80),(R u80 Z811 80)⟩,⟨(R (R Z1786 u33 33) u39 39),(R Z6909 u104 104),(R (R Z1786 u33 33) u39 39),(R (R Z1786 u33 33) u39 39)⟩,(R u113 Z2555 113),Z3691⟩⟩,⟨⟨⟨Z88,Z4807,Z88,Z88⟩,⟨(R u24 Z1158 24),Z6116,(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨(R Z1974 u104 104),Z7518,(R Z1974 u104 104),(R Z1974 u104 104)⟩,(R Z2970 u60 60)⟩,⟨⟨Z302,(R (R Z4982 u12 12) u76 76),Z302,Z302⟩,⟨Z1376,Z6444,Z1376,Z1376⟩,⟨Z2236,(R Z7786 u64 64),Z2236,Z2236⟩,(R u109 (R u93 Z3141 93) 109)⟩,⟨⟨Z504,(R (R Z5231 u56 56) u120 120),Z504,Z504⟩,⟨Z1553,Z6668,Z1553,Z1553⟩,(R u45 Z2395 45),Z3427⟩,⟨⟨Z927,(R (R Z5807 u56 56) u120 120),Z927,Z927⟩,⟨Z1820,Z7017,Z1820,Z1820⟩,(R u113 Z2602 113),Z3764⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z4885 u56 56) u120 120),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u24 (R u20 Z1207 20) 24),Z6212,(R u24 (R u20 Z1207 20) 24),(R u24 (R u20 Z1207 20) 24)⟩,⟨Z2048,Z7537,Z2048,Z2048⟩,Z2999⟩,⟨⟨(R u103 Z335 103),(R (R Z5006 u12 12) u76 76),(R u103 Z335 103),(R u103 Z335 103)⟩,⟨Z1410,Z6536,Z1410,Z1410⟩,(R u124 Z2274 124),(R Z3234 u64 64)⟩,⟨⟨Z557,(R (R Z5477 u56 56) u120 120),Z557,Z557⟩,⟨(R u93 Z1591 93),Z6795,(R u93 Z1591 93),(R u93 Z1591 93)⟩,(R (R Z2460 u16 16) u64 64),Z3559⟩,⟨⟨(R u24 (R u20 Z990 20) 24),Z5976,(R u24 (R u20 Z990 20) 24),(R u24 (R u20 Z990 20) 24)⟩,⟨Z1836,Z7101,Z1836,Z1836⟩,(R u113 Z2708 113),Z3820⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),Z3878,(R (R (R u1 Z18 1) u17 17) u33 33),(R (R (R u1 Z18 1) u17 17) u33 33)⟩,⟨Z1042,Z6020,Z1042,Z1042⟩,⟨Z1871,Z7307,Z1871,Z1871⟩,(R Z2782 u120 120)⟩,⟨⟨Z255,(R (R Z4926 u12 12) u76 76),Z255,Z255⟩,⟨Z1322,(R Z6370 u104 104),Z1322,Z1322⟩,⟨Z2176,(R Z7587 u64 64),Z2176,Z2176⟩,(R u124 Z3079 124)⟩,⟨⟨(R u24 Z372 24),(R (R Z5045 u12 12) u76 76),(R u24 Z372 24),(R u24 Z372 24)⟩,⟨(R u93 Z1491 93),Z6578,(R u93 Z1491 93),(R u93 Z1491 93)⟩,(R u109 Z2324 109),Z3319⟩,⟨⟨Z714,(R (R Z5604 u56 56) u120 120),Z714,Z714⟩,⟨Z1749,(R Z6848 u104 104),Z1749,Z1749⟩,(R u49 Z2524 49),Z3642⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4742 u12 12) u76 76),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1140,(R Z6070 u104 104),Z1140,Z1140⟩,⟨Z1940,Z7494,Z1940,Z1940⟩,(R u49 Z2895 49)⟩,⟨⟨Z289,(R (R Z4964 u12 12) u76 76),Z289,Z289⟩,⟨Z1354,Z6412,Z1354,Z1354⟩,⟨Z2206,(R Z7731 u64 64),Z2206,Z2206⟩,(R u124 Z3095 124)⟩,⟨⟨Z455,Z5158,Z455,Z455⟩,⟨(R u29 Z1508 29),(R Z6622 u104 104),(R u29 Z1508 29),(R u29 Z1508 29)⟩,(R u109 Z2359 109),Z3372⟩,⟨⟨(R u80 Z818 80),(R (R Z5743 u56 56) u120 120),(R u80 Z818 80),(R u80 Z818 80)⟩,⟨(R (R Z1791 u33 33) u39 39),Z6949,(R (R Z1791 u33 33) u39 39),(R (R Z1791 u33 33) u39 39)⟩,Z2574,Z3726⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4824,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1187,Z6146,Z1187,Z1187⟩,⟨(R u103 Z2016 103),(R Z7523 u104 104),(R u103 Z2016 103),(R u103 Z2016 103)⟩,Z2979⟩,⟨⟨Z321,(R (R Z4989 u12 12) u76 76),Z321,Z321⟩,⟨Z1388,Z6496,Z1388,Z1388⟩,⟨Z2240,(R (R Z7807 u64 64) u104 104),Z2240,Z2240⟩,Z3158⟩,⟨⟨(R Z508 u76 76),(R (R Z5273 u56 56) u120 120),(R Z508 u76 76),(R Z508 u76 76)⟩,⟨(R u29 Z1557 29),Z6692,(R u29 Z1557 29),(R u29 Z1557 29)⟩,(R u109 (R u103 Z2419 103) 109),Z3454⟩,⟨⟨(R (R Z933 u81 81) u84 84),(R (R Z5849 u56 56) u120 120),(R (R Z933 u81 81) u84 84),(R (R Z933 u81 81) u84 84)⟩,⟨Z1824,Z7054,Z1824,Z1824⟩,(R u113 Z2612 113),Z3773⟩⟩,⟨⟨⟨(R u20 Z160 20),(R (R Z4899 u56 56) u120 120),(R u20 Z160 20),(R u20 Z160 20)⟩,⟨(R u24 Z1215 24),Z6254,(R u24 Z1215 24),(R u24 Z1215 24)⟩,⟨(R u45 Z2084 45),(R Z7543 u104 104),(R u45 Z2084 45),(R u45 Z2084 45)⟩,(R Z3022 u60 60)⟩,⟨⟨(R u103 Z342 103),(R (R Z5011 u12 12) u76 76),(R u103 Z342 103),(R u103 Z342 103)⟩,⟨(R u20 Z1415 20),Z6544,(R u20 Z1415 20),(R u20 Z1415 20)⟩,(R u124 Z2285 124),Z3259⟩,⟨⟨(R Z561 u76 76),(R (R Z5504 u56 56) u120 120),(R Z561 u76 76),(R Z561 u76 76)⟩,⟨(R u93 Z1595 93),Z6803,(R u93 Z1595 93),(R u93 Z1595 93)⟩,(R u49 Z2490 49),Z3589⟩,⟨⟨(R u24 (R u20 Z994 20) 24),Z5988,(R u24 (R u20 Z994 20) 24),(R u24 (R u20 Z994 20) 24)⟩,⟨Z1846,(R (R Z7151 u64 64) u104 104),Z1846,Z1846⟩,(R u113 Z2720 113),Z3825⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3882,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u93 Z1077 93),(R Z6028 u64 64),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u109 (R u103 Z1899 103) 109),(R Z7312 u104 104),(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,Z2787⟩,⟨⟨Z267,(R (R (R (R Z4933 u12 12) u56 56) u76 76) u120 120),Z267,Z267⟩,⟨Z1330,Z6378,Z1330,Z1330⟩,⟨Z2182,(R Z7622 u64 64),Z2182,Z2182⟩,(R u124 Z3083 124)⟩,⟨⟨(R u80 Z390 80),(R (R (R (R Z5053 u12 12) u56 56) u76 76) u120 120),(R u80 Z390 80),(R u80 Z390 80)⟩,⟨(R u93 Z1495 93),Z6592,(R u93 Z1495 93),(R u93 Z1495 93)⟩,(R u45 Z2330 45),Z3325⟩,⟨⟨(R Z748 u16 16),(R (R Z5634 u56 56) u120 120),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1756,(R (R Z6862 u64 64) u104 104),Z1756,Z1756⟩,(R u49 Z2530 49),Z3649⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4749 u12 12) u76 76),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z1145 u88 88),Z6080,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z1948,Z7498,Z1948,Z1948⟩,(R u113 Z2928 113)⟩,⟨⟨Z293,(R (R Z4968 u12 12) u76 76),Z293,Z293⟩,⟨Z1358,Z6422,Z1358,Z1358⟩,⟨Z2220,(R Z7741 u104 104),Z2220,Z2220⟩,(R u124 Z3099 124)⟩,⟨⟨Z476,Z5176,Z476,Z476⟩,⟨(R u93 Z1528 93),Z6632,(R u93 Z1528 93),(R u93 Z1528 93)⟩,(R u109 Z2363 109),Z3385⟩,⟨⟨(R u80 (R Z825 u76 76) 80),Z5768,(R u80 (R Z825 u76 76) 80),(R u80 (R Z825 u76 76) 80)⟩,⟨Z1800,Z6953,Z1800,Z1800⟩,(R u49 Z2578 49),Z3733⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4847,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R Z1196 u88 88),(R Z6165 u64 64),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨(R (R u103 Z2024 103) u104 104),Z7528,(R (R u103 Z2024 103) u104 104),(R (R u103 Z2024 103) u104 104)⟩,(R u124 Z2986 124)⟩,⟨⟨(R Z325 u39 39),(R (R Z4993 u12 12) u76 76),(R Z325 u39 39),(R Z325 u39 39)⟩,⟨Z1396,Z6506,Z1396,Z1396⟩,⟨Z2244,(R Z7832 u64 64),Z2244,Z2244⟩,Z3199⟩,⟨⟨Z512,(R (R Z5308 u56 56) u120 120),Z512,Z512⟩,⟨(R u29 Z1567 29),(R Z6723 u104 104),(R u29 Z1567 29),(R u29 Z1567 29)⟩,(R u109 (R u103 Z2423 103) 109),Z3462⟩,⟨⟨Z979,(R (R Z5871 u56 56) u120 120),Z979,Z979⟩,⟨Z1828,Z7086,Z1828,Z1828⟩,(R u113 Z2616 113),Z3797⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),(R (R Z4907 u12 12) u76 76),(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨(R Z1278 u17 17),Z6270,(R Z1278 u17 17),(R Z1278 u17 17)⟩,⟨(R u109 Z2121 109),Z7548,(R u109 Z2121 109),(R u109 Z2121 109)⟩,(R u124 Z3028 124)⟩,⟨⟨(R u103 Z346 103),(R (R (R (R Z5017 u12 12) u56 56) u76 76) u120 120),(R u103 Z346 103),(R u103 Z346 103)⟩,⟨(R u124 Z1443 124),Z6552,(R u124 Z1443 124),(R u124 Z1443 124)⟩,(R u45 Z2312 45),(R u124 Z3291 124)⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z5526,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u80 Z1642 80),Z6812,(R u80 Z1642 80),(R u80 Z1642 80)⟩,(R u49 Z2496 49),Z3613⟩,⟨⟨(R u20 Z998 20),Z5996,(R u20 Z998 20),(R u20 Z998 20)⟩,⟨Z1853,Z7202,Z1853,Z1853⟩,Z2743,Z3848⟩⟩⟩,⟨⟨⟨⟨Z35,(R (R Z4733 u12 12) u76 76),Z35,Z35⟩,⟨Z1095,Z6047,Z1095,Z1095⟩,⟨(R u109 (R u103 Z1912 103) 109),(R Z7319 u64 64),(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,(R u103 Z2827 103)⟩,⟨⟨Z277,(R (R Z4953 u12 12) u76 76),Z277,Z277⟩,⟨Z1341,Z6384,Z1341,Z1341⟩,⟨Z2186,Z7694,Z2186,Z2186⟩,(R u124 Z3087 124)⟩,⟨⟨(R u1 Z414 1),Z5093,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u93 Z1499 93),(R Z6602 u104 104),(R u93 Z1499 93),(R u93 Z1499 93)⟩,(R u45 Z2335 45),Z3331⟩,⟨⟨Z776,(R (R Z5668 u56 56) u120 120),Z776,Z776⟩,⟨(R Z1761 u97 97),Z6887,(R Z1761 u97 97),(R Z1761 u97 97)⟩,(R u113 Z2551 113),Z3672⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4767,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u24 Z1151 24),Z6092,(R u24 Z1151 24),(R u24 Z1151 24)⟩,⟨Z1969,(R Z7514 u104 104),Z1969,Z1969⟩,Z2942⟩,⟨⟨Z297,(R (R Z4978 u12 12) u76 76),Z297,Z297⟩,⟨Z1364,Z6430,Z1364,Z1364⟩,⟨Z2229,(R Z7753 u64 64),Z2229,Z2229⟩,(R u124 Z3103 124)⟩,⟨⟨Z492,Z5209,Z492,Z492⟩,⟨(R u93 Z1533 93),Z6654,(R u93 Z1533 93),(R u93 Z1533 93)⟩,(R u45 Z2383 45),Z3413⟩,⟨⟨Z883,(R (R Z5798 u56 56) u120 120),Z883,Z883⟩,⟨Z1811,(R Z6991 u64 64),Z1811,Z1811⟩,(R u49 Z2588 49),Z3759⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z4864 u56 56) u120 120),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1200,Z6184,Z1200,Z1200⟩,⟨(R (R u103 Z2028 103) u104 104),Z7532,(R (R u103 Z2028 103) u104 104),(R (R u103 Z2028 103) u104 104)⟩,Z2990⟩,⟨⟨Z331,(R (R Z5001 u12 12) u76 76),Z331,Z331⟩,⟨Z1406,Z6522,Z1406,Z1406⟩,(R (R Z2268 u12 12) u60 60),Z3208⟩,⟨⟨Z551,(R (R Z5460 u56 56) u120 120),Z551,Z551⟩,⟨(R u93 Z1581 93),(R Z6740 u104 104),(R u93 Z1581 93),(R u93 Z1581 93)⟩,Z2446,Z3501⟩,⟨⟨(R (R Z984 u81 81) u84 84),Z5960,(R (R Z984 u81 81) u84 84),(R (R Z984 u81 81) u84 84)⟩,⟨Z1832,Z7092,Z1832,Z1832⟩,(R u124 Z2662 124),Z3813⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u84 84),(R (R Z4912 u12 12) u76 76),(R (R Z192 u76 76) u84 84),(R (R Z192 u76 76) u84 84)⟩,⟨(R u93 Z1292 93),Z6350,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2146,Z7553,Z2146,Z2146⟩,(R u124 Z3032 124)⟩,⟨⟨(R u24 Z356 24),(R (R Z5023 u12 12) u76 76),(R u24 Z356 24),(R u24 Z356 24)⟩,⟨(R u29 Z1483 29),Z6562,(R u29 Z1483 29),(R u29 Z1483 29)⟩,(R u109 Z2316 109),Z3300⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z5540,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R Z1654 u88 88),Z6833,(R Z1654 u88 88),(R Z1654 u88 88)⟩,(R u113 Z2507 113),Z3619⟩,⟨⟨(R u24 (R u20 Z1002 20) 24),Z6004,(R u24 (R u20 Z1002 20) 24),(R u24 (R u20 Z1002 20) 24)⟩,⟨Z1860,(R Z7207 u104 104),Z1860,Z1860⟩,Z2768,Z3856⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3874,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u24 (R u20 Z1007 20) 24),Z6014,(R u24 (R u20 Z1007 20) 24),(R u24 (R u20 Z1007 20) 24)⟩,⟨Z1868,(R Z7265 u104 104),Z1868,Z1868⟩,Z2779⟩,⟨⟨(R u65 Z232 65),(R (R Z4920 u12 12) u76 76),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1310,Z6364,Z1310,Z1310⟩,⟨Z2158,(R Z7565 u64 64),Z2158,Z2158⟩,Z3041⟩,⟨⟨(R u24 Z365 24),(R (R Z5040 u12 12) u76 76),(R u24 Z365 24),(R u24 Z365 24)⟩,⟨(R u93 Z1488 93),(R Z6572 u104 104),(R u93 Z1488 93),(R u93 Z1488 93)⟩,(R u109 Z2321 109),(R Z3314 u120 120)⟩,⟨⟨(R u80 Z709 80),(R (R Z5555 u56 56) u120 120),(R u80 Z709 80),(R u80 Z709 80)⟩,⟨(R Z1735 u33 33),(R Z6840 u104 104),(R Z1735 u33 33),(R Z1735 u33 33)⟩,(R u113 (R (R Z2521 u81 81) u97 97) 113),Z3637⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4739 u12 12) u76 76),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1127,Z6062,Z1127,Z1127⟩,⟨Z1935,Z7491,Z1935,Z1935⟩,(R u103 Z2832 103)⟩,⟨⟨Z286,(R (R Z4959 u12 12) u76 76),Z286,Z286⟩,⟨Z1350,Z6406,Z1350,Z1350⟩,⟨Z2198,(R Z7717 u64 64),Z2198,Z2198⟩,(R u124 Z3092 124)⟩,⟨⟨(R u65 Z441 65),Z5136,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u29 Z1505 29),(R Z6612 u104 104),(R u29 Z1505 29),(R u29 Z1505 29)⟩,(R u109 Z2356 109),Z3352⟩,⟨⟨(R u80 Z812 80),(R (R Z5721 u56 56) u120 120),(R u80 Z812 80),(R u80 Z812 80)⟩,⟨(R (R Z1787 u33 33) u39 39),Z6918,(R (R Z1787 u33 33) u39 39),(R (R Z1787 u33 33) u39 39)⟩,(R u113 Z2556 113),Z3694⟩⟩,⟨⟨⟨(R u1 Z90 1),(R (R Z4809 u56 56) u120 120),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1164,Z6120,Z1164,Z1164⟩,⟨Z1975,Z7519,Z1975,Z1975⟩,(R u124 Z2973 124)⟩,⟨⟨Z308,(R (R Z4984 u12 12) u76 76),Z308,Z308⟩,⟨Z1380,(R Z6446 u64 64),Z1380,Z1380⟩,⟨Z2237,(R Z7795 u64 64),Z2237,Z2237⟩,(R u109 (R u93 Z3147 93) 109)⟩,⟨⟨Z505,Z5234,Z505,Z505⟩,⟨(R u29 Z1554 29),(R Z6672 u64 64),(R u29 Z1554 29),(R u29 Z1554 29)⟩,(R u45 Z2398 45),Z3430⟩,⟨⟨(R (R Z930 u81 81) u84 84),(R (R Z5812 u56 56) u120 120),(R (R Z930 u81 81) u84 84),(R (R Z930 u81 81) u84 84)⟩,⟨Z1821,(R Z7021 u64 64),Z1821,Z1821⟩,(R u113 Z2603 113),Z3765⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4887,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u24 Z1209 24),Z6226,(R u24 Z1209 24),(R u24 Z1209 24)⟩,⟨(R Z2052 u39 39),(R Z7538 u64 64),(R Z2052 u39 39),(R Z2052 u39 39)⟩,Z3011⟩,⟨⟨(R u103 Z336 103),(R (R Z5007 u12 12) u76 76),(R u103 Z336 103),(R u103 Z336 103)⟩,⟨Z1411,(R Z6538 u104 104),Z1411,Z1411⟩,(R u124 Z2276 124),(R Z3235 u64 64)⟩,⟨⟨Z558,(R (R Z5490 u56 56) u120 120),Z558,Z558⟩,⟨(R u93 Z1592 93),(R Z6798 u104 104),(R u93 Z1592 93),(R u93 Z1592 93)⟩,(R (R Z2461 u16 16) u64 64),Z3564⟩,⟨⟨(R u20 Z991 20),Z5978,(R u20 Z991 20),(R u20 Z991 20)⟩,⟨Z1837,(R Z7106 u64 64),Z1837,Z1837⟩,(R u113 Z2713 113),Z3821⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3879,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u29 Z1044 29),Z6022,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u45 Z1879 45),Z7309,(R u45 Z1879 45),(R u45 Z1879 45)⟩,(R Z2783 u120 120)⟩,⟨⟨Z261,(R (R Z4928 u12 12) u76 76),Z261,Z261⟩,⟨Z1323,(R Z6372 u104 104),Z1323,Z1323⟩,⟨Z2177,(R Z7605 u104 104),Z2177,Z2177⟩,(R u124 Z3080 124)⟩,⟨⟨Z380,(R (R Z5046 u12 12) u76 76),Z380,Z380⟩,⟨(R u93 Z1492 93),Z6580,(R u93 Z1492 93),(R u93 Z1492 93)⟩,(R u109 Z2325 109),Z3320⟩,⟨⟨Z722,Z5608,Z722,Z722⟩,⟨Z1750,Z6850,Z1750,Z1750⟩,(R u49 Z2525 49),Z3644⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4744 u12 12) u76 76),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z1142 u88 88),Z6074,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z1943,Z7495,Z1943,Z1943⟩,(R u49 Z2902 49)⟩,⟨⟨Z290,(R (R Z4965 u12 12) u76 76),Z290,Z290⟩,⟨Z1355,Z6416,Z1355,Z1355⟩,⟨Z2209,(R Z7733 u104 104),Z2209,Z2209⟩,(R u124 Z3096 124)⟩,⟨⟨Z459,Z5163,Z459,Z459⟩,⟨(R u29 Z1509 29),(R Z6624 u104 104),(R u29 Z1509 29),(R u29 Z1509 29)⟩,(R u109 Z2360 109),Z3375⟩,⟨⟨(R u80 Z819 80),Z5754,(R u80 Z819 80),(R u80 Z819 80)⟩,⟨(R u103 Z1796 103),Z6950,(R u103 Z1796 103),(R u103 Z1796 103)⟩,Z2575,Z3729⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4827,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1192,Z6148,Z1192,Z1192⟩,⟨(R u103 Z2020 103),Z7524,(R u103 Z2020 103),(R u103 Z2020 103)⟩,(R u124 Z2983 124)⟩,⟨⟨(R Z322 u39 39),(R (R Z4990 u12 12) u76 76),(R Z322 u39 39),(R Z322 u39 39)⟩,⟨Z1391,Z6500,Z1391,Z1391⟩,⟨Z2241,(R (R Z7816 u64 64) u104 104),Z2241,Z2241⟩,(R Z3181 u64 64)⟩,⟨⟨(R Z509 u76 76),(R (R Z5281 u56 56) u120 120),(R Z509 u76 76),(R Z509 u76 76)⟩,⟨(R u29 Z1564 29),(R Z6708 u64 64),(R u29 Z1564 29),(R u29 Z1564 29)⟩,(R u109 Z2420 109),Z3456⟩,⟨⟨(R Z934 u81 81),Z5852,(R Z934 u81 81),(R Z934 u81 81)⟩,⟨Z1825,Z7082,Z1825,Z1825⟩,(R u113 Z2613 113),Z3793⟩⟩,⟨⟨⟨(R Z163 u12 12),Z4903,(R Z163 u12 12),(R Z163 u12 12)⟩,⟨(R u24 (R u20 Z1218 20) 24),Z6256,(R u24 (R u20 Z1218 20) 24),(R u24 (R u20 Z1218 20) 24)⟩,⟨(R u109 Z2110 109),(R Z7544 u104 104),(R u109 Z2110 109),(R u109 Z2110 109)⟩,(R Z3023 u60 60)⟩,⟨⟨Z343,(R (R Z5012 u12 12) u76 76),Z343,Z343⟩,⟨(R u20 Z1418 20),Z6546,(R u20 Z1418 20),(R u20 Z1418 20)⟩,(R Z2290 u76 76),Z3260⟩,⟨⟨(R Z562 u76 76),Z5510,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨Z1606,(R Z6805 u64 64),Z1606,Z1606⟩,(R u49 Z2491 49),Z3591⟩,⟨⟨(R u24 (R u20 Z995 20) 24),Z5990,(R u24 (R u20 Z995 20) 24),(R u24 (R u20 Z995 20) 24)⟩,⟨Z1847,(R Z7157 u64 64),Z1847,Z1847⟩,Z2731,Z3830⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3883,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u93 Z1082 93),Z6038,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u109 Z1905 109),Z7313,(R u109 Z1905 109),(R u109 Z1905 109)⟩,Z2802⟩,⟨⟨Z268,(R (R Z4935 u12 12) u76 76),Z268,Z268⟩,⟨Z1335,Z6379,Z1335,Z1335⟩,⟨Z2183,(R Z7631 u64 64),Z2183,Z2183⟩,(R u124 Z3084 124)⟩,⟨⟨(R (R Z402 u88 88) u104 104),(R (R Z5056 u12 12) u76 76),(R (R Z402 u88 88) u104 104),(R (R Z402 u88 88) u104 104)⟩,⟨(R u93 Z1496 93),Z6596,(R u93 Z1496 93),(R u93 Z1496 93)⟩,(R u45 Z2331 45),Z3326⟩,⟨⟨(R u80 Z755 80),(R (R Z5643 u56 56) u120 120),(R u80 Z755 80),(R u80 Z755 80)⟩,⟨Z1758,(R Z6868 u64 64),Z1758,Z1758⟩,(R u49 Z2532 49),Z3651⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4750 u12 12) u76 76),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1146,Z6082,Z1146,Z1146⟩,⟨Z1956,(R Z7500 u64 64),Z1956,Z1956⟩,(R u113 Z2933 113)⟩,⟨⟨Z294,(R (R Z4972 u12 12) u76 76),Z294,Z294⟩,⟨Z1359,Z6424,Z1359,Z1359⟩,⟨Z2222,(R Z7742 u104 104),Z2222,Z2222⟩,(R u124 Z3100 124)⟩,⟨⟨Z478,Z5177,Z478,Z478⟩,⟨(R u93 Z1530 93),Z6636,(R u93 Z1530 93),(R u93 Z1530 93)⟩,(R u109 Z2364 109),Z3386⟩,⟨⟨(R u80 (R Z826 u76 76) 80),(R (R Z5770 u56 56) u120 120),(R u80 (R Z826 u76 76) 80),(R u80 (R Z826 u76 76) 80)⟩,⟨(R u103 Z1808 103),Z6955,(R u103 Z1808 103),(R u103 Z1808 103)⟩,(R u49 Z2579 49),Z3735⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4849,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R Z1197 u88 88),(R Z6168 u64 64),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R (R u103 Z2025 103) u104 104),Z7529,(R (R u103 Z2025 103) u104 104),(R (R u103 Z2025 103) u104 104)⟩,(R u124 Z2987 124)⟩,⟨⟨Z328,(R (R Z4995 u12 12) u76 76),Z328,Z328⟩,⟨Z1400,Z6510,Z1400,Z1400⟩,⟨Z2247,(R Z7842 u64 64),Z2247,Z2247⟩,Z3205⟩,⟨⟨Z531,(R (R Z5309 u56 56) u120 120),Z531,Z531⟩,⟨(R u29 Z1568 29),Z6724,(R u29 Z1568 29),(R u29 Z1568 29)⟩,(R u109 Z2424 109),Z3463⟩,⟨⟨Z980,Z5954,Z980,Z980⟩,⟨Z1829,(R Z7087 u104 104),Z1829,Z1829⟩,(R u113 Z2617 113),Z3799⟩⟩,⟨⟨⟨(R Z189 u76 76),(R (R Z4909 u12 12) u76 76),(R Z189 u76 76),(R Z189 u76 76)⟩,⟨(R u93 Z1281 93),Z6286,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u109 Z2122 109),Z7550,(R u109 Z2122 109),(R u109 Z2122 109)⟩,(R u124 Z3029 124)⟩,⟨⟨Z347,(R (R Z5019 u12 12) u76 76),Z347,Z347⟩,⟨(R u124 Z1446 124),Z6554,(R u124 Z1446 124),(R u124 Z1446 124)⟩,(R u109 Z2313 109),Z3294⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z5532,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u80 Z1644 80),Z6815,(R u80 Z1644 80),(R u80 Z1644 80)⟩,(R u49 Z2499 49),Z3614⟩,⟨⟨(R u20 Z999 20),(R Z5998 u104 104),(R u20 Z999 20),(R u20 Z999 20)⟩,⟨Z1854,Z7204,Z1854,Z1854⟩,Z2752,Z3850⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R (R Z4734 u12 12) u76 76),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1105,Z6048,Z1105,Z1105⟩,⟨(R u109 Z1917 109),(R Z7352 u64 64),(R u109 Z1917 109),(R u109 Z1917 109)⟩,Z2828⟩,⟨⟨Z281,(R (R Z4954 u12 12) u76 76),Z281,Z281⟩,⟨Z1344,Z6392,Z1344,Z1344⟩,⟨Z2187,(R Z7696 u64 64),Z2187,Z2187⟩,(R u124 Z3088 124)⟩,⟨⟨(R u1 Z420 1),Z5096,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨(R u29 Z1501 29),(R Z6604 u104 104),(R u29 Z1501 29),(R u29 Z1501 29)⟩,(R u45 Z2336 45),Z3337⟩,⟨⟨(R u80 Z805 80),(R (R Z5689 u56 56) u120 120),(R u80 Z805 80),(R u80 Z805 80)⟩,⟨(R Z1762 u97 97),(R Z6893 u104 104),(R Z1762 u97 97),(R Z1762 u97 97)⟩,(R u113 Z2552 113),Z3675⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4780 u56 56) u120 120),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u24 Z1152 24),Z6094,(R u24 Z1152 24),(R u24 Z1152 24)⟩,⟨(R Z1971 u104 104),Z7515,(R Z1971 u104 104),(R Z1971 u104 104)⟩,Z2946⟩,⟨⟨Z298,(R (R Z4979 u12 12) u76 76),Z298,Z298⟩,⟨Z1368,Z6432,Z1368,Z1368⟩,⟨Z2230,(R Z7758 u64 64),Z2230,Z2230⟩,(R u124 Z3104 124)⟩,⟨⟨Z495,Z5215,Z495,Z495⟩,⟨(R u93 Z1534 93),Z6656,(R u93 Z1534 93),(R u93 Z1534 93)⟩,(R u45 Z2385 45),Z3417⟩,⟨⟨(R u20 Z894 20),Z5800,(R u20 Z894 20),(R u20 Z894 20)⟩,⟨(R Z1815 u97 97),Z6994,(R Z1815 u97 97),(R Z1815 u97 97)⟩,(R u49 Z2589 49),Z3761⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4870,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u24 Z1203 24),Z6190,(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨(R u103 Z2029 103),Z7533,(R u103 Z2029 103),(R u103 Z2029 103)⟩,Z2991⟩,⟨⟨Z332,(R (R Z5002 u12 12) u76 76),Z332,Z332⟩,⟨Z1407,(R Z6530 u64 64),Z1407,Z1407⟩,Z2269,Z3209⟩,⟨⟨Z554,Z5464,Z554,Z554⟩,⟨(R u93 Z1582 93),Z6742,(R u93 Z1582 93),(R u93 Z1582 93)⟩,(R Z2456 u64 64),Z3505⟩,⟨⟨(R (R Z985 u81 81) u84 84),Z5962,(R (R Z985 u81 81) u84 84),(R (R Z985 u81 81) u84 84)⟩,⟨Z1833,Z7093,Z1833,Z1833⟩,(R u124 Z2668 124),Z3816⟩⟩,⟨⟨⟨(R (R Z193 u76 76) u84 84),(R (R Z4914 u12 12) u76 76),(R (R Z193 u76 76) u84 84),(R (R Z193 u76 76) u84 84)⟩,⟨(R u93 Z1293 93),Z6352,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2150,Z7554,Z2150,Z2150⟩,(R u124 Z3033 124)⟩,⟨⟨Z357,(R (R (R (R Z5025 u12 12) u56 56) u76 76) u120 120),Z357,Z357⟩,⟨(R u93 Z1484 93),Z6564,(R u93 Z1484 93),(R u93 Z1484 93)⟩,(R u109 Z2317 109),(R u124 Z3302 124)⟩,⟨⟨Z671,Z5541,Z671,Z671⟩,⟨Z1712,Z6834,Z1712,Z1712⟩,(R u113 Z2508 113),Z3620⟩,⟨⟨(R u20 Z1003 20),Z6006,(R u20 Z1003 20),(R u20 Z1003 20)⟩,⟨Z1864,Z7209,Z1864,Z1864⟩,Z2769,Z3861⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3875,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u24 (R u20 Z1008 20) 24),Z6016,(R u24 (R u20 Z1008 20) 24),(R u24 (R u20 Z1008 20) 24)⟩,⟨(R Z1869 u104 104),(R (R Z7271 u64 64) u104 104),(R Z1869 u104 104),(R Z1869 u104 104)⟩,Z2780⟩,⟨⟨Z244,(R (R Z4923 u12 12) u76 76),Z244,Z244⟩,⟨Z1311,Z6366,Z1311,Z1311⟩,⟨Z2170,Z7578,Z2170,Z2170⟩,Z3042⟩,⟨⟨Z366,(R (R Z5041 u12 12) u76 76),Z366,Z366⟩,⟨(R u93 Z1489 93),Z6574,(R u93 Z1489 93),(R u93 Z1489 93)⟩,(R u109 Z2322 109),Z3317⟩,⟨⟨(R u80 Z710 80),(R (R Z5568 u56 56) u120 120),(R u80 Z710 80),(R u80 Z710 80)⟩,⟨(R Z1736 u33 33),Z6842,(R Z1736 u33 33),(R Z1736 u33 33)⟩,Z2522,Z3639⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4740 u12 12) u76 76),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1128,Z6064,Z1128,Z1128⟩,⟨Z1936,Z7492,Z1936,Z1936⟩,(R u103 Z2833 103)⟩,⟨⟨Z287,(R (R Z4960 u12 12) u76 76),Z287,Z287⟩,⟨Z1352,Z6408,Z1352,Z1352⟩,⟨Z2199,(R Z7726 u64 64),Z2199,Z2199⟩,(R u124 Z3093 124)⟩,⟨⟨(R u65 Z446 65),Z5148,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u29 Z1506 29),(R Z6616 u104 104),(R u29 Z1506 29),(R u29 Z1506 29)⟩,(R u109 Z2357 109),Z3353⟩,⟨⟨(R u80 Z813 80),(R (R Z5734 u56 56) u120 120),(R u80 Z813 80),(R u80 Z813 80)⟩,⟨(R (R Z1788 u33 33) u39 39),Z6946,(R (R Z1788 u33 33) u39 39),(R (R Z1788 u33 33) u39 39)⟩,(R u113 Z2557 113),Z3708⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4816,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1167,Z6132,Z1167,Z1167⟩,⟨(R Z1976 u104 104),(R Z7521 u64 64),(R Z1976 u104 104),(R Z1976 u104 104)⟩,(R u124 Z2975 124)⟩,⟨⟨Z314,(R (R Z4985 u12 12) u76 76),Z314,Z314⟩,⟨Z1381,(R Z6448 u64 64),Z1381,Z1381⟩,⟨Z2238,(R Z7798 u104 104),Z2238,Z2238⟩,(R u109 (R u93 Z3150 93) 109)⟩,⟨⟨(R Z506 u76 76),(R (R Z5243 u56 56) u120 120),(R Z506 u76 76),(R Z506 u76 76)⟩,⟨(R u29 Z1555 29),Z6676,(R u29 Z1555 29),(R u29 Z1555 29)⟩,(R u109 (R u103 Z2410 103) 109),Z3451⟩,⟨⟨(R (R Z931 u81 81) u84 84),(R (R Z5839 u56 56) u120 120),(R (R Z931 u81 81) u84 84),(R (R Z931 u81 81) u84 84)⟩,⟨Z1822,(R Z7035 u64 64),Z1822,Z1822⟩,(R u113 Z2604 113),Z3767⟩⟩,⟨⟨⟨Z139,Z4888,Z139,Z139⟩,⟨(R u24 (R u20 Z1212 20) 24),(R Z6232 u64 64),(R u24 (R u20 Z1212 20) 24),(R u24 (R u20 Z1212 20) 24)⟩,⟨(R (R Z2053 u39 39) u56 56),(R Z7539 u104 104),(R (R Z2053 u39 39) u56 56),(R (R Z2053 u39 39) u56 56)⟩,Z3016⟩,⟨⟨Z340,(R (R (R (R Z5008 u12 12) u56 56) u76 76) u120 120),Z340,Z340⟩,⟨Z1413,(R Z6540 u104 104),Z1413,Z1413⟩,(R u124 Z2280 124),Z3242⟩,⟨⟨(R Z559 u76 76),Z5493,(R Z559 u76 76),(R Z559 u76 76)⟩,⟨(R u93 Z1593 93),Z6800,(R u93 Z1593 93),(R u93 Z1593 93)⟩,(R u80 Z2468 80),Z3566⟩,⟨⟨(R u20 Z992 20),Z5980,(R u20 Z992 20),(R u20 Z992 20)⟩,⟨Z1839,(R Z7127 u64 64),Z1839,Z1839⟩,(R u113 Z2714 113),Z3823⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3880,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u93 Z1070 93),Z6024,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u45 Z1880 45),Z7310,(R u45 Z1880 45),(R u45 Z1880 45)⟩,(R Z2784 u120 120)⟩,⟨⟨Z262,(R (R Z4930 u12 12) u76 76),Z262,Z262⟩,⟨Z1327,Z6376,Z1327,Z1327⟩,⟨Z2178,(R (R Z7611 u64 64) u104 104),Z2178,Z2178⟩,(R u124 Z3081 124)⟩,⟨⟨(R u80 Z381 80),(R (R (R (R Z5047 u12 12) u56 56) u76 76) u120 120),(R u80 Z381 80),(R u80 Z381 80)⟩,⟨(R u93 Z1493 93),Z6584,(R u93 Z1493 93),(R u93 Z1493 93)⟩,(R u109 Z2326 109),Z3321⟩,⟨⟨Z724,(R (R Z5613 u56 56) u120 120),Z724,Z724⟩,⟨Z1751,(R Z6856 u104 104),Z1751,Z1751⟩,(R u49 Z2527 49),Z3645⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4745 u12 12) u76 76),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z1143 u88 88),Z6076,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z1945,Z7496,Z1945,Z1945⟩,(R u49 Z2907 49)⟩,⟨⟨Z291,(R (R Z4966 u12 12) u76 76),Z291,Z291⟩,⟨Z1356,(R Z6418 u104 104),Z1356,Z1356⟩,⟨Z2217,Z7735,Z2217,Z2217⟩,(R u124 Z3097 124)⟩,⟨⟨Z465,Z5164,Z465,Z465⟩,⟨(R u29 Z1510 29),(R (R Z6626 u64 64) u104 104),(R u29 Z1510 29),(R u29 Z1510 29)⟩,(R u109 Z2361 109),Z3382⟩,⟨⟨(R u80 Z823 80),(R (R Z5757 u56 56) u120 120),(R u80 Z823 80),(R u80 Z823 80)⟩,⟨(R u103 Z1797 103),(R Z6951 u104 104),(R u103 Z1797 103),(R u103 Z1797 103)⟩,(R u49 Z2576 49),Z3730⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4837,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1193,Z6150,Z1193,Z1193⟩,⟨(R u103 Z2021 103),Z7525,(R u103 Z2021 103),(R u103 Z2021 103)⟩,(R u124 Z2984 124)⟩,⟨⟨(R Z323 u39 39),(R (R Z4991 u12 12) u76 76),(R Z323 u39 39),(R Z323 u39 39)⟩,⟨Z1394,(R Z6502 u104 104),Z1394,Z1394⟩,⟨Z2242,(R Z7822 u64 64),Z2242,Z2242⟩,(R Z3182 u64 64)⟩,⟨⟨Z510,(R (R Z5294 u56 56) u120 120),Z510,Z510⟩,⟨(R u29 Z1565 29),(R Z6712 u64 64),(R u29 Z1565 29),(R u29 Z1565 29)⟩,(R u109 Z2421 109),Z3458⟩,⟨⟨(R u20 Z941 20),(R (R Z5859 u56 56) u120 120),(R u20 Z941 20),(R u20 Z941 20)⟩,⟨Z1826,Z7084,Z1826,Z1826⟩,(R u113 Z2614 113),Z3794⟩⟩,⟨⟨⟨Z174,(R (R Z4904 u12 12) u76 76),Z174,Z174⟩,⟨Z1254,(R Z6262 u104 104),Z1254,Z1254⟩,⟨(R u109 Z2115 109),(R (R Z7545 u64 64) u104 104),(R u109 Z2115 109),(R u109 Z2115 109)⟩,(R Z3024 u60 60)⟩,⟨⟨(R u103 Z344 103),(R (R Z5014 u12 12) u76 76),(R u103 Z344 103),(R u103 Z344 103)⟩,⟨(R u20 Z1424 20),Z6548,(R u20 Z1424 20),(R u20 Z1424 20)⟩,(R u45 Z2297 45),Z3261⟩,⟨⟨(R Z563 u76 76),(R (R Z5517 u56 56) u120 120),(R Z563 u76 76),(R Z563 u76 76)⟩,⟨(R (R Z1629 u16 16) u64 64),Z6807,(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,(R u49 Z2492 49),Z3595⟩,⟨⟨(R u24 (R u20 Z996 20) 24),Z5992,(R u24 (R u20 Z996 20) 24),(R u24 (R u20 Z996 20) 24)⟩,⟨Z1848,(R Z7162 u64 64),Z1848,Z1848⟩,Z2734,Z3843⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3885,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u93 Z1083 93),Z6045,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u109 Z1906 109),Z7314,(R u109 Z1906 109),(R u109 Z1906 109)⟩,Z2805⟩,⟨⟨Z270,(R (R Z4936 u12 12) u76 76),Z270,Z270⟩,⟨Z1336,Z6380,Z1336,Z1336⟩,⟨Z2184,Z7688,Z2184,Z2184⟩,(R u124 Z3085 124)⟩,⟨⟨Z406,Z5058,Z406,Z406⟩,⟨(R u93 Z1497 93),(R Z6598 u64 64),(R u93 Z1497 93),(R u93 Z1497 93)⟩,(R u45 Z2332 45),Z3327⟩,⟨⟨(R u80 Z756 80),Z5652,(R u80 Z756 80),(R u80 Z756 80)⟩,⟨(R Z1759 u97 97),(R Z6873 u64 64),(R Z1759 u97 97),(R Z1759 u97 97)⟩,(R u113 Z2549 113),Z3656⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4757,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z1147 u88 88),Z6084,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z1957,Z7512,Z1957,Z1957⟩,(R u113 Z2934 113)⟩,⟨⟨Z295,(R (R (R (R Z4975 u12 12) u56 56) u76 76) u120 120),Z295,Z295⟩,⟨Z1360,Z6426,Z1360,Z1360⟩,⟨Z2224,(R (R Z7747 u64 64) u104 104),Z2224,Z2224⟩,(R u124 Z3101 124)⟩,⟨⟨(R Z483 u12 12),(R (R Z5189 u56 56) u120 120),(R Z483 u12 12),(R Z483 u12 12)⟩,⟨(R u93 Z1531 93),Z6640,(R u93 Z1531 93),(R u93 Z1531 93)⟩,(R u109 Z2365 109),Z3388⟩,⟨⟨(R u80 (R Z828 u76 76) 80),(R (R Z5775 u56 56) u120 120),(R u80 (R Z828 u76 76) 80),(R u80 (R Z828 u76 76) 80)⟩,⟨(R u103 Z1809 103),Z6957,(R u103 Z1809 103),(R u103 Z1809 103)⟩,(R u49 Z2586 49),Z3756⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4852,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R Z1198 u88 88),Z6180,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R (R u103 Z2026 103) u104 104),(R Z7530 u64 64),(R (R u103 Z2026 103) u104 104),(R (R u103 Z2026 103) u104 104)⟩,(R u124 Z2988 124)⟩,⟨⟨Z329,(R (R (R (R Z4998 u12 12) u56 56) u76 76) u120 120),Z329,Z329⟩,⟨Z1402,Z6512,Z1402,Z1402⟩,⟨Z2253,(R Z7847 u64 64),Z2253,Z2253⟩,Z3206⟩,⟨⟨(R Z536 u12 12),Z5441,(R Z536 u12 12),(R Z536 u12 12)⟩,⟨(R u29 Z1569 29),(R Z6730 u64 64),(R u29 Z1569 29),(R u29 Z1569 29)⟩,Z2435,Z3465⟩,⟨⟨Z981,Z5956,Z981,Z981⟩,⟨Z1830,Z7088,Z1830,Z1830⟩,Z2628,Z3810⟩⟩,⟨⟨⟨(R Z190 u84 84),(R (R Z4910 u12 12) u76 76),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R u93 Z1286 93),(R Z6291 u64 64),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R Z2133 u97 97),(R Z7551 u64 64),(R Z2133 u97 97),(R Z2133 u97 97)⟩,(R u124 Z3030 124)⟩,⟨⟨Z353,(R (R Z5020 u12 12) u76 76),Z353,Z353⟩,⟨(R u124 Z1452 124),Z6556,(R u124 Z1452 124),(R u124 Z1452 124)⟩,(R u109 Z2314 109),(R u124 Z3296 124)⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z5533,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u80 Z1648 80),(R Z6817 u64 64),(R u80 Z1648 80),(R u80 Z1648 80)⟩,(R u49 (R (R Z2505 u17 17) u33 33) 49),Z3615⟩,⟨⟨(R u24 (R u20 Z1000 20) 24),(R Z6000 u104 104),(R u24 (R u20 Z1000 20) 24),(R u24 (R u20 Z1000 20) 24)⟩,⟨Z1858,Z7205,Z1858,Z1858⟩,Z2754,Z3854⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R (R Z4736 u12 12) u76 76),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u24 Z1107 24),Z6050,(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨Z1924,(R (R Z7376 u64 64) u104 104),Z1924,Z1924⟩,(R u103 Z2829 103)⟩,⟨⟨Z282,(R (R Z4955 u12 12) u76 76),Z282,Z282⟩,⟨Z1345,Z6396,Z1345,Z1345⟩,⟨Z2188,(R Z7704 u64 64),Z2188,Z2188⟩,(R u124 Z3089 124)⟩,⟨⟨(R u1 Z421 1),(R (R Z5098 u56 56) u120 120),(R u1 Z421 1),(R u1 Z421 1)⟩,⟨(R u29 Z1502 29),(R Z6606 u104 104),(R u29 Z1502 29),(R u29 Z1502 29)⟩,(R u45 Z2337 45),Z3339⟩,⟨⟨(R u80 Z806 80),Z5697,(R u80 Z806 80),(R u80 Z806 80)⟩,⟨(R Z1763 u97 97),(R Z6900 u64 64),(R Z1763 u97 97),(R Z1763 u97 97)⟩,(R u113 Z2553 113),Z3689⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4801,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u24 Z1154 24),(R Z6100 u64 64),(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨(R Z1972 u104 104),Z7516,(R Z1972 u104 104),(R Z1972 u104 104)⟩,Z2965⟩,⟨⟨Z299,(R (R Z4980 u12 12) u76 76),Z299,Z299⟩,⟨Z1369,Z6436,Z1369,Z1369⟩,⟨Z2232,(R Z7767 u64 64),Z2232,Z2232⟩,(R u45 (R u29 Z3115 29) 45)⟩,⟨⟨Z502,(R (R Z5218 u56 56) u120 120),Z502,Z502⟩,⟨(R u93 Z1535 93),Z6660,(R u93 Z1535 93),(R u93 Z1535 93)⟩,(R u45 Z2386 45),Z3422⟩,⟨⟨(R Z908 u17 17),Z5801,(R Z908 u17 17),(R Z908 u17 17)⟩,⟨Z1818,(R Z7009 u104 104),Z1818,Z1818⟩,(R u49 Z2590 49),Z3762⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z4872 u56 56) u120 120),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u24 Z1204 24),(R Z6204 u104 104),(R u24 Z1204 24),(R u24 Z1204 24)⟩,⟨Z2041,Z7534,Z2041,Z2041⟩,Z2992⟩,⟨⟨(R u103 Z333 103),(R (R Z5003 u12 12) u76 76),(R u103 Z333 103),(R u103 Z333 103)⟩,⟨Z1408,(R Z6532 u64 64),Z1408,Z1408⟩,Z2270,Z3211⟩,⟨⟨Z555,(R (R Z5469 u56 56) u120 120),Z555,Z555⟩,⟨(R u93 Z1583 93),(R Z6747 u64 64),(R u93 Z1583 93),(R u93 Z1583 93)⟩,(R (R Z2458 u16 16) u64 64),Z3506⟩,⟨⟨(R (R Z986 u81 81) u84 84),Z5966,(R (R Z986 u81 81) u84 84),(R (R Z986 u81 81) u84 84)⟩,⟨Z1834,(R Z7094 u64 64),Z1834,Z1834⟩,(R (R Z2677 u84 84) u120 120),Z3817⟩⟩,⟨⟨⟨(R u1 Z195 1),(R (R Z4915 u12 12) u76 76),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u93 Z1299 93),Z6358,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2151,Z7555,Z2151,Z2151⟩,(R u124 Z3034 124)⟩,⟨⟨(R u24 Z359 24),(R (R Z5027 u12 12) u76 76),(R u24 Z359 24),(R u24 Z359 24)⟩,⟨(R u93 Z1485 93),(R Z6566 u64 64),(R u93 Z1485 93),(R u93 Z1485 93)⟩,(R u109 Z2318 109),(R u124 Z3303 124)⟩,⟨⟨(R Z694 u16 16),Z5542,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨Z1723,Z6836,Z1723,Z1723⟩,(R u113 Z2511 113),Z3632⟩,⟨⟨(R u20 Z1004 20),Z6008,(R u20 Z1004 20),(R u20 Z1004 20)⟩,⟨(R Z1865 u104 104),Z7213,(R Z1865 u104 104),(R Z1865 u104 104)⟩,Z2770,Z3866⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24510 ok24510)
