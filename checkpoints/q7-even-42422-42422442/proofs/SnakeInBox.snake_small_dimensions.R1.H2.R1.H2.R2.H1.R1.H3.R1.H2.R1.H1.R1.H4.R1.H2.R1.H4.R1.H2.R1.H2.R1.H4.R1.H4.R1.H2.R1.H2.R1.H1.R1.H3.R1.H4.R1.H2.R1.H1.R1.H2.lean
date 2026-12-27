import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1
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
private def s39406 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3350935) (lf 91269867700262) (lf 57349)) (node (lf 15637815463) (lf 878307491996762156) (lf 8560081973902582349860) (lf 15637815463)) (node (lf 12819292319) (lf 7526983236581629083676) (lf 12819292319) (lf 12819292319)) (node (lf 843843) (lf 7527172400960118521908) (lf 843843) (lf 843843))) (node (node (lf 11476770955) (lf 3424567) (lf 127553751547972) (lf 11476770955)) (node (lf 91277957943850287122169894) (lf 954870335600754742) (lf 891813885987291192) (lf 91277957943850287122169894)) (node (lf 44535120437257) (lf 7896125283639350624284) (lf 44535120437257) (lf 44535120437257)) (node (lf 7449960523) (lf 8265096213702441074752) (lf 7449960523) (lf 7449960523))) (node (node (lf 99516339626131) (lf 3260777) (lf 1108015258624950299) (lf 99516339626131)) (node (lf 101716973625493) (lf 16912449603) (lf 1071986461069115480) (lf 101716973625493)) (node (lf 64327135158341) (lf 117658348077086) (lf 64327135158341) (lf 64327135158341)) (node (lf 7852679219) (lf 137998775795720) (lf 7852679219) (lf 7852679219))) (node (node (lf 846763051944411276) (lf 138551552573564) (lf 936857579513495560) (lf 846763051944411276)) (node (lf 12953526425) (lf 1008900884732313644) (lf 12953526425) (lf 12953526425)) (node (lf 2056415) (lf 8265096202707324796972) (lf 2056415) (lf 2056415)) (node (lf 1024123) (lf 738675560972320788) (lf 1024123) (lf 1024123)))) (node (node (node (lf 1335435) (lf 3244303) (lf 828759096714264624) (lf 1335435)) (node (lf 7181033515) (lf 810743601377476654) (lf 9076734923155465437220) (lf 7181033515)) (node (lf 869299194305118384) (lf 9297933718055750565916) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 8929278100447367282850) (lf 9298122882434240004148) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 112710479093899) (lf 3506497) (lf 1130531063107223622) (lf 112710479093899)) (node (lf 8781505959783715651726) (lf 963875879145463872) (lf 936857579513495620) (lf 8781505959783715651726)) (node (lf 15772262603) (lf 9371954881531346681884) (lf 15772262603) (lf 15772262603)) (node (lf 139104127639725) (lf 139651399532616) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 7822230220957683957892) (lf 3342711) (lf 1153056754939986038) (lf 7822230220957683957892)) (node (lf 34638441930791) (lf 1135024764781297750) (lf 34638441930791) (lf 34638441930791)) (node (lf 1098999269653364884) (lf 7084333445201925619756) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 112434676543674628493180980) (lf 10402594824) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 6510092319) (lf 918820090991370268) (lf 135247849783304) (lf 6510092319)) (node (lf 1564843) (lf 12080840756) (lf 1564843) (lf 1564843)) (node (lf 8389369933) (lf 7822239238048180518958) (lf 8389369933) (lf 8389369933)) (node (lf 9445872513900345131228) (lf 747682760361295894) (lf 9445872513900345131228) (lf 9445872513900345131228)))) (node (node (node (lf 10000375941) (lf 3277089) (lf 1130534360165761072) (lf 10000375941)) (node (lf 59926403915789) (lf 864790088998453300) (lf 9445804913718660546598) (lf 59926403915789)) (node (lf 55531042086981) (lf 7527082315773431414812) (lf 55531042086981) (lf 55531042086981)) (node (lf 16443547813) (lf 7822338321638029361206) (lf 16443547813) (lf 16443547813))) (node (node (lf 1215997189164187654) (lf 3490125) (lf 1071971070926241872) (lf 1215997189164187654)) (node (lf 1450157) (lf 954873085252239432) (lf 135247849783364) (lf 1450157)) (node (lf 100344827885064449117683724) (lf 7895990176750040891422) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 7449927727) (lf 8265096220299510841420) (lf 7449927727) (lf 7449927727))) (node (node (lf 118207768879239) (lf 3506559) (lf 1062939679260966920) (lf 118207768879239)) (node (lf 105015642742935) (lf 819740904289386524) (lf 105015642742935) (lf 105015642742935)) (node (lf 135804653068487) (lf 7527091331768779194412) (lf 135804653068487) (lf 135804653068487)) (node (lf 13798732086116386390070) (lf 666609718919331852) (lf 13798732086116386390070) (lf 13798732086116386390070))) (node (node (lf 55528894341157) (lf 810734798842003486) (lf 891790797451083790) (lf 55528894341157)) (node (lf 4094074909) (lf 12886147136) (lf 4094074909) (lf 4094074909)) (node (lf 8523620447) (lf 7896107279136445759534) (lf 8523620447) (lf 8523620447)) (node (lf 9445881521099734106302) (lf 1153059503383511062) (lf 9445881521099734106302) (lf 9445881521099734106302)))) (node (node (node (lf 11208351879) (lf 3457325) (lf 1062950675384467512) (lf 11208351879)) (node (lf 8707709976289488486564) (lf 1008913530995081268) (lf 8560181059691454447664) (lf 8707709976289488486564)) (node (lf 1035937878814244998) (lf 7527136358968959959068) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 15638257831) (lf 109964048269376) (lf 15638257831) (lf 15638257831))) (node (node (lf 1204243) (lf 3391835) (lf 140754333728856) (lf 1204243)) (node (lf 31339638579221) (lf 1135019267223158860) (lf 1098987168514900038) (lf 31339638579221)) (node (lf 6510223437) (lf 8264961087021922041886) (lf 6510223437) (lf 6510223437)) (node (lf 8657952817) (lf 139654889193596) (lf 8657952817) (lf 8657952817))) (node (node (lf 101165338640532) (lf 105563317362752) (lf 101159633616904) (lf 101165338640532)) (node (lf 101717107974297) (lf 918821195603345438) (lf 101717107974297) (lf 101717107974297)) (node (lf 761931) (lf 7822320301741961707564) (lf 761931) (lf 761931)) (node (lf 17249001717) (lf 698139315632504846) (lf 17249001717) (lf 17249001717))) (node (node (lf 56628540203047) (lf 963857187447791646) (lf 7305658333195195957270) (lf 56628540203047)) (node (lf 1564735) (lf 1144026465739718732) (lf 1564735) (lf 1564735)) (node (lf 70925010280529) (lf 9371900848231422787630) (lf 70925010280529) (lf 70925010280529)) (node (lf 141304359002337) (lf 1062939682415673380) (lf 141304359002337) (lf 141304359002337))))) (node (node (node (node (lf 548871) (lf 3482023) (lf 1062940781927301158) (lf 548871)) (node (lf 15637880997) (lf 11544059948) (lf 7674674287159932289060) (lf 15637880997)) (node (lf 17114325151) (lf 8264852999531353325596) (lf 17114325151) (lf 17114325151)) (node (lf 1990885) (lf 9371846808334429126708) (lf 1990885) (lf 1990885))) (node (node (lf 13624500363) (lf 3277113) (lf 130852286480452) (lf 13624500363)) (node (lf 97318524510375) (lf 1135007169977540662) (lf 1153022668267094072) (lf 97318524510375)) (node (lf 57730333810761) (lf 116558702215196) (lf 57730333810761) (lf 57730333810761)) (node (lf 15906726059) (lf 9371909865326282195008) (lf 15906726059) (lf 15906726059))) (node (node (lf 117108525703317) (lf 3285391) (lf 1153051255569743899) (lf 117108525703317)) (node (lf 134702859460757) (lf 17047249022) (lf 1153052355081388120) (lf 134702859460757)) (node (lf 48933972254741) (lf 7896161313535881281566) (lf 48933972254741) (lf 48933972254741)) (node (lf 16443662515) (lf 137999849668616) (lf 16443662515) (lf 16443662515))) (node (node (lf 8117414155484147122316) (lf 711654507528044572) (lf 1071965570347876360) (lf 8117414155484147122316)) (node (lf 1007677) (lf 864786796167823406) (lf 1007677) (lf 1007677)) (node (lf 1728667) (lf 9298167914032467279916) (lf 1728667) (lf 1728667)) (node (lf 2089211) (lf 85222083821588) (lf 2089211) (lf 2089211)))) (node (node (node (lf 7158066364012550996100) (lf 3326231) (lf 891809493645049904) (lf 7158066364012550996100)) (node (lf 11745452171) (lf 900815593925050414) (lf 9445831934216913190948) (lf 11745452171)) (node (lf 1153027620231119024) (lf 7084333436405832597532) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 7047258181) (lf 7527136373262611120182) (lf 7047258181) (lf 7047258181))) (node (node (lf 11611119757) (lf 3227973) (lf 1130534361642156102) (lf 11611119757)) (node (lf 35737416622125) (lf 1008913531800387648) (lf 1071965570347876420) (lf 35737416622125)) (node (lf 1679437) (lf 7084324430306089467934) (lf 1679437) (lf 1679437)) (node (lf 130307497500845) (lf 9371900862525073948744) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 47832446984211) (lf 3375485) (lf 76971719622664) (lf 47832446984211)) (node (lf 30239992635415) (lf 1135030259721961539) (lf 30239992635415) (lf 30239992635415)) (node (lf 48934106488855) (lf 7895990184446622285868) (lf 48934106488855) (lf 48934106488855)) (node (lf 16980549861) (lf 138004279394312) (lf 16980549861) (lf 16980549861))) (node (node (lf 158336117375004) (lf 963856087936163868) (lf 1153049056546455560) (lf 158336117375004)) (node (lf 1466523) (lf 1135006072345428020) (lf 1466523) (lf 1466523)) (node (lf 15101305037) (lf 9371765740242601426990) (lf 15101305037) (lf 15101305037)) (node (lf 9335178535360133824700) (lf 137998776172566) (lf 9335178535360133824700) (lf 9335178535360133824700)))) (node (node (node (lf 1105927) (lf 3260709) (lf 1153018272033013808) (lf 1105927)) (node (lf 90673421238059478307651596) (lf 918833290969448500) (lf 8707691961886615994416) (lf 90673421238059478307651596)) (node (lf 97926681115941660810297348) (lf 8264952078723155656732) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7986815079) (lf 116560447045686) (lf 7986815079) (lf 7986815079))) (node (node (lf 11745222791) (lf 3473749) (lf 138004279394392) (lf 11745222791)) (node (lf 3691421747) (lf 1144024264971190339) (lf 1153049056546455620) (lf 3691421747)) (node (lf 114912724082829) (lf 7084360459103108497438) (lf 114912724082829) (lf 114912724082829)) (node (lf 139654017663206) (lf 9371909871923351961676) (lf 139654017663206) (lf 139654017663206))) (node (node (lf 100615985488007) (lf 89620667891740) (lf 91265370996744) (lf 100615985488007)) (node (lf 9076653869361651925142) (lf 10470227996) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1108007568553951382) (lf 9297978762848117375020) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 16577880247) (lf 792718755963994124) (lf 16577880247) (lf 16577880247))) (node (node (lf 88255274414894044026257412) (lf 878307491057238046) (lf 6493992585651732906004) (lf 88255274414894044026257412)) (node (lf 8389107741) (lf 1135012669415194688) (lf 8389107741) (lf 8389107741)) (node (lf 8523603999) (lf 7822338317239982850094) (lf 8523603999) (lf 8523603999)) (node (lf 2105473) (lf 792723704772952100) (lf 2105473) (lf 2105473)))) (node (node (node (lf 13356032135) (lf 3457327) (lf 1130537659237564472) (lf 13356032135)) (node (lf 8707709976289488437388) (lf 1144013269854871604) (lf 936845485422542896) (lf 8707709976289488437388)) (node (lf 44535120453701) (lf 8265006121918684200988) (lf 44535120453701) (lf 44535120453701)) (node (lf 16577781959) (lf 112163071557696) (lf 16577781959) (lf 16577781959))) (node (node (lf 12013707411) (lf 3318163) (lf 1130534363923857512) (lf 12013707411)) (node (lf 31339638464533) (lf 1144026463994478659) (lf 8781713137456840015942) (lf 31339638464533)) (node (lf 15101206733) (lf 8265006123018195828766) (lf 15101206733) (lf 15101206733)) (node (lf 8657936433) (lf 9372081013107238862932) (lf 8657936433) (lf 8657936433))) (node (node (lf 237595) (lf 112160387203139) (lf 1062950674377408520) (lf 237595)) (node (lf 12953526455) (lf 1008893188150919198) (lf 12953526455) (lf 12953526455)) (node (lf 778315) (lf 112161729380396) (lf 778315) (lf 778315)) (node (lf 17249001657) (lf 85221681168398) (lf 17249001657) (lf 17249001657))) (node (node (lf 12282355879) (lf 1134993975838007326) (lf 1153003976569421846) (lf 12282355879)) (node (lf 8523358271) (lf 16912679036) (lf 8523358271) (lf 8523358271)) (node (lf 141302345490641) (lf 9298167915131978907694) (lf 141302345490641) (lf 141302345490641)) (node (lf 141304358772929) (lf 1130537657895387172) (lf 141304358772929) (lf 141304358772929))))) (node (node (node (node (lf 1204357) (lf 3211529) (lf 1098969578946330662) (lf 1204357)) (node (lf 127555161342116) (lf 963864889196724268) (lf 1153011673150816292) (lf 127555161342116)) (node (lf 4362575929) (lf 6715389547731715719196) (lf 4362575929) (lf 4362575929)) (node (lf 1990887) (lf 9371864822732938641460) (lf 1990887) (lf 1990887))) (node (node (lf 42334217674757) (lf 3440955) (lf 135250333057092) (lf 42334217674757)) (node (lf 131403519221903) (lf 918839888039215168) (lf 9445624779629170049080) (lf 131403519221903)) (node (lf 128107132035271) (lf 139648446742556) (lf 128107132035271) (lf 128107132035271)) (node (lf 1941613) (lf 112163608428616) (lf 1941613) (lf 1941613))) (node (node (lf 99516339626117) (lf 3482023) (lf 1108016360619688046) (lf 99516339626117)) (node (lf 9002857885867424759956) (lf 1008922871206674499) (lf 9445804950002544263272) (lf 9002857885867424759956)) (node (lf 102762089264516544363790356) (lf 8265105202209998159902) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 2007157) (lf 138001057775624) (lf 2007157) (lf 2007157))) (node (node (lf 86441664369572064459407374) (lf 878297595318222876) (lf 114355115524104) (lf 86441664369572064459407374)) (node (lf 417835) (lf 954858788715397166) (lf 417835) (lf 417835)) (node (lf 1810525) (lf 98967723868206) (lf 1810525) (lf 1810525)) (node (lf 70926889558125) (lf 85222083985428) (lf 70926889558125) (lf 70926889558125)))) (node (node (node (lf 2483101701) (lf 3473693) (lf 96767425839152) (lf 2483101701)) (node (lf 1417261) (lf 11677491246) (lf 891803990382641190) (lf 1417261)) (node (lf 581699) (lf 7822203199355556839452) (lf 581699) (lf 581699)) (node (lf 7852564549) (lf 8265006136212335362102) (lf 7852564549) (lf 7852564549))) (node (node (lf 112710479093893) (lf 3227975) (lf 1130538759688732742) (lf 112710479093893)) (node (lf 1369129474381430828) (lf 1144019869408149568) (lf 114355115524164) (lf 1369129474381430828)) (node (lf 59928551710733) (lf 8264916051025648255006) (lf 59928551710733) (lf 59928551710733)) (node (lf 1067481769849749676) (lf 9371954905720602493000) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 10256777044238822162438) (lf 3473789) (lf 747680004065902600) (lf 10256777044238822162438)) (node (lf 93696104730989123407855638) (lf 1144037463741677664) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 65426780905495) (lf 7084360466799689891884) (lf 65426780905495) (lf 65426780905495)) (node (lf 16443547829) (lf 138004682096648) (lf 16443547829) (lf 16443547829))) (node (node (lf 352291) (lf 1134992876326379548) (lf 1153051255569743880) (lf 352291)) (node (lf 2056347) (lf 12215058486) (lf 2056347) (lf 2056347)) (node (lf 16980353237) (lf 7822284274044454305838) (lf 16980353237) (lf 16980353237)) (node (lf 115457138711704186634747966) (lf 85222218203158) (lf 115457138711704186634747966) (lf 115457138711704186634747966)))) (node (node (node (lf 4764803079) (lf 3211559) (lf 891813891691561016) (lf 4764803079)) (node (lf 130303739125925) (lf 12080144436) (lf 891809487940780080) (lf 130303739125925)) (node (lf 47833655336967) (lf 7527091322972686172188) (lf 47833655336967) (lf 47833655336967)) (node (lf 7449927751) (lf 139650191573046) (lf 7449927751) (lf 7449927751))) (node (node (lf 14026924173) (lf 3408215) (lf 130852286480472) (lf 14026924173)) (node (lf 12148170899) (lf 13691805772) (lf 1153055653616320580) (lf 12148170899)) (node (lf 990906280989769868) (lf 7822230222052832739358) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 139654017630382) (lf 117661971955796) (lf 139654017630382) (lf 139654017630382))) (node (node (lf 7895918115861830975622) (lf 94568939978796) (lf 828759092217905160) (lf 7895918115861830975622)) (node (lf 1515577) (lf 1134992878205894684) (lf 1515577) (lf 1515577)) (node (lf 53332287348821) (lf 105564659515436) (lf 53332287348821) (lf 53332287348821)) (node (lf 16577781975) (lf 85221547114508) (lf 16577781975) (lf 16577781975))) (node (node (lf 12148056197) (lf 918821190502998046) (lf 8707655917696434176020) (lf 12148056197)) (node (lf 16980123837) (lf 963880281621315656) (lf 16980123837) (lf 16980123837)) (node (lf 17114587351) (lf 116559910174766) (lf 17114587351) (lf 17114587351)) (node (lf 8658083937) (lf 137999715696676) (lf 8658083937) (lf 8658083937)))) (node (node (node (lf 1188989884648439812) (lf 3260721) (lf 108862053597252) (lf 1188989884648439812)) (node (lf 61026184060971) (lf 900819985864613942) (lf 1153018270220746800) (lf 61026184060971)) (node (lf 48933703852103) (lf 109961632350236) (lf 48933703852103) (lf 48933703852103)) (node (lf 1908841) (lf 9298077853035035983936) (lf 1908841) (lf 1908841))) (node (node (lf 7748434236364146507923) (lf 3514795) (lf 1130538761970434152) (lf 7748434236364146507923)) (node (lf 93089501971846011145191444) (lf 14362632278) (lf 1062963868517204048) (lf 93089501971846011145191444)) (node (lf 14430150867) (lf 109961766567966) (lf 14430150867) (lf 14430150867)) (node (lf 8657707057) (lf 10402881604) (lf 8657707057) (lf 8657707057))) (node (node (lf 1286299) (lf 116558433779779) (lf 114354578554888) (lf 1286299)) (node (lf 12953526453) (lf 810742501127651372) (lf 12953526453) (lf 12953526453)) (node (lf 104576584825608356753915930) (lf 9298077842039919706156) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 16443580601) (lf 936833944174329870) (lf 16443580601) (lf 16443580601))) (node (node (lf 15503646887) (lf 783720897659125804) (lf 9445795897723312766998) (lf 15503646887)) (node (lf 4228243487) (lf 1144030863786229844) (lf 4228243487) (lf 4228243487)) (node (lf 140752589668572) (lf 100067638165556) (lf 140752589668572) (lf 140752589668572)) (node (lf 17248821441) (lf 792724804284579878) (lf 17248821441) (lf 17248821441))))) (node (node (node (node (lf 1204359) (lf 3326217) (lf 1153012774474874918) (lf 1204359)) (node (lf 1400875) (lf 1135001675037114412) (lf 8560226089090658467876) (lf 1400875)) (node (lf 8657575985) (lf 94568469331996) (lf 8657575985) (lf 8657575985)) (node (lf 1925315) (lf 138550545711156) (lf 1925315) (lf 1925315))) (node (node (lf 10537246859) (lf 3350935) (lf 936857584546742342) (lf 10537246859)) (node (lf 131403384938639) (lf 12885450816) (lf 9445795916415010439224) (lf 131403384938639)) (node (lf 127557309112518) (lf 8265105201110486532124) (lf 127557309112518) (lf 127557309112518)) (node (lf 8389500973) (lf 116561655005256) (lf 8389500973) (lf 8389500973))) (node (node (lf 6641530511650192507012) (lf 3342709) (lf 1108019659154571380) (lf 6641530511650192507012)) (node (lf 1499191) (lf 1144030862041055299) (lf 9445831973799331790956) (lf 1499191)) (node (lf 134155184283858) (lf 9371954882630858309662) (lf 134155184283858) (lf 134155184283858)) (node (lf 68727329169461) (lf 138001997414408) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 999903581552459918) (lf 864776894858919964) (lf 127550328864776) (lf 999903581552459918)) (node (lf 1548459) (lf 1144009973065302062) (lf 1548459) (lf 1548459)) (node (lf 6510321693) (lf 7084369475098456277038) (lf 6510321693) (lf 6510321693)) (node (lf 114852675792889672658288700) (lf 1071941933398343700) (lf 114852675792889672658288700) (lf 114852675792889672658288700)))) (node (node (node (lf 2483200005) (lf 3473695) (lf 1062946276330831899) (lf 2483200005)) (node (lf 26941055082509) (lf 1135002774548742190) (lf 8781541983078813581350) (lf 26941055082509)) (node (lf 1663171) (lf 9371729701549977747484) (lf 1663171) (lf 1663171)) (node (lf 16443580645) (lf 7896107283534492270646) (lf 16443580645) (lf 16443580645))) (node (node (lf 1171471) (lf 3293515) (lf 138002668650576) (lf 1171471)) (node (lf 12953460911) (lf 13422362659) (lf 127550328864836) (lf 12953460911)) (node (lf 59928820162573) (lf 7084333437505344225310) (lf 59928820162573) (lf 59928820162573)) (node (lf 1957999) (lf 123158993305676) (lf 1957999) (lf 1957999))) (node (node (lf 87421443301511) (lf 3383707) (lf 90164517175304) (lf 87421443301511)) (node (lf 101717107859607) (lf 711654513232298012) (lf 101717107859607) (lf 101717107859607)) (node (lf 103367511405016791359471638) (lf 8264952087519248678956) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 2023543) (lf 138005219033096) (lf 2023543) (lf 2023543))) (node (node (lf 1400995) (lf 774706001822973982) (lf 8781478918390379118604) (lf 1400995)) (node (lf 4362575917) (lf 1135007171857055798) (lf 4362575917) (lf 4362575917)) (node (lf 16980353181) (lf 9371810776238875213870) (lf 16980353181) (lf 16980353181)) (node (lf 141304358953199) (lf 1062934734277804054) (lf 141304358953199) (lf 141304358953199)))) (node (node (node (lf 2617434119) (lf 3326247) (lf 138001058037816) (lf 2617434119)) (node (lf 103915728511117) (lf 963869287243235380) (lf 1062946276330995760) (lf 103915728511117)) (node (lf 98531217821732469624815622) (lf 8264961085922410414108) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 6912794663) (lf 9371909859828724056118) (lf 6912794663) (lf 6912794663))) (node (node (lf 13959807116) (lf 3211609) (lf 135250333057112) (lf 13959807116)) (node (lf 16308920467) (lf 963882483530252364) (lf 9445669823322025230406) (lf 16308920467)) (node (lf 1062970472298815628) (lf 9371756724247253647390) (lf 1062970472298815628) (lf 1062970472298815628)) (node (lf 7449976881) (lf 138552827412566) (lf 7449976881) (lf 7449976881))) (node (node (lf 7896026205551422750854) (lf 98966247596084) (lf 96762929217544) (lf 7896026205551422750854)) (node (lf 171528109367350) (lf 810734804546256926) (lf 171528109367350) (lf 171528109367350)) (node (lf 1549287205854937160) (lf 9298023798844391161900) (lf 1549287205854937160) (lf 1549287205854937160)) (node (lf 140204310421687) (lf 1071941932861472780) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 125906229502117) (lf 954852741804097566) (lf 9076897043945958047764) (lf 125906229502117)) (node (lf 12684992669) (lf 13691453516) (lf 12684992669) (lf 12684992669)) (node (lf 1843297) (lf 139649654702126) (lf 1843297) (lf 1843297)) (node (lf 8658067521) (lf 90170356072484) (lf 8658067521) (lf 8658067521)))) (node (node (node (lf 1006739467) (lf 3473717) (lf 138002668585028) (lf 1006739467)) (node (lf 25841409253391) (lf 12215148598) (lf 9076861030542101807152) (lf 25841409253391)) (node (lf 48933166964745) (lf 9298059818845317169180) (lf 48933166964745) (lf 48933166964745)) (node (lf 1908937) (lf 123158187999296) (lf 1908937) (lf 1908937))) (node (node (lf 46732801122309) (lf 3309923) (lf 1071986464089030764) (lf 46732801122309)) (node (lf 93091568025198314593222676) (lf 15033172035) (lf 9445795929609149972560) (lf 93091568025198314593222676)) (node (lf 14430134419) (lf 8265060166213724373022) (lf 14430134419) (lf 14430134419)) (node (lf 13577380159482921353264) (lf 137998238859272) (lf 13577380159482921353264) (lf 13577380159482921353264))) (node (node (lf 1286173) (lf 123156242301024) (lf 130849266237448) (lf 1286173)) (node (lf 1515701) (lf 918828892184739884) (lf 1515701) (lf 1515701)) (node (lf 2056413) (lf 123156845821996) (lf 2056413) (lf 2056413)) (node (lf 140753999134904) (lf 1062934733740933134) (lf 140753999134904) (lf 140753999134904))) (node (node (lf 11879637157) (lf 819749701120606252) (lf 792723698934480932) (lf 11879637157)) (node (lf 12953575599) (lf 1144037460855996512) (lf 12953575599) (lf 12953575599)) (node (lf 843877) (lf 7822284277342989189172) (lf 843877) (lf 843877)) (node (lf 3195139) (lf 137999849914406) (lf 3195139) (lf 3195139)))))) (node (node (node (node (node (lf 90117) (lf 3416479) (lf 137999850078246) (lf 90117)) (node (lf 15637880999) (lf 918828892922937388) (lf 8707655926492527198244) (lf 15637880999)) (node (lf 17114325175) (lf 86871887822876) (lf 17114325175) (lf 17114325175)) (node (lf 106994141370981130044981282) (lf 109963242962996) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 13624254603) (lf 3178809) (lf 138004279394372) (lf 13624254603)) (node (lf 91277957880799342247591950) (lf 1008906383028650038) (lf 101160975892536) (lf 91277957880799342247591950)) (node (lf 57730333745221) (lf 8265060165114212745244) (lf 57730333745221) (lf 57730333745221)) (node (lf 109412288176133265261412394) (lf 9298113881832055013440) (lf 109412288176133265261412394) (lf 109412288176133265261412394))) (node (node (lf 117108525670547) (lf 3309929) (lf 1108015261108060268) (lf 117108525670547)) (node (lf 134702591025317) (lf 16913031292) (lf 1099008059235991640) (lf 134702591025317)) (node (lf 46734814781461) (lf 123155906297886) (lf 46734814781461) (lf 46734814781461)) (node (lf 7986896947) (lf 90170355646472) (lf 7986896947) (lf 7986896947))) (node (node (lf 990878240020267148) (lf 139648916717694) (lf 108857557303304) (lf 990878240020267148)) (node (lf 1515673) (lf 1135001674298916908) (lf 1515673) (lf 1515673)) (node (lf 1826971) (lf 8265105209906579554348) (lf 1826971) (lf 1826971)) (node (lf 1040507) (lf 747682760227078164) (lf 1040507) (lf 1040507)))) (node (node (node (lf 1597579) (lf 3424531) (lf 1130504673351368752) (lf 1597579)) (node (lf 11745468587) (lf 819750800632234030) (lf 9445669804630327558180) (lf 11745468587)) (node (lf 9445602264933595545776) (lf 9371720694350722990108) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 1876069) (lf 9298167918430513791028) (lf 1876069) (lf 1876069))) (node (node (lf 10537246853) (lf 3522881) (lf 1062958374113345606) (lf 10537246853)) (node (lf 8781505959783715618958) (lf 963877535526600768) (lf 108857557303364) (lf 8781505959783715618958)) (node (lf 13758980235) (lf 9372080982320913285148) (lf 13758980235) (lf 13758980235)) (node (lf 130307900154029) (lf 7896161336625625464904) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 7822230220957885309060) (lf 3449251) (lf 1153059509825962102) (lf 7822230220957885309060)) (node (lf 31339772698647) (lf 1135024766928781398) (lf 31339772698647) (lf 31339772698647)) (node (lf 134155184283796) (lf 7527055302971760164908) (lf 134155184283796) (lf 134155184283796)) (node (lf 16980549875) (lf 8255111176) (lf 16980549875) (lf 16980549875))) (node (node (lf 6510092317) (lf 10940022812) (lf 140746079010824) (lf 6510092317)) (node (lf 1564827) (lf 954862087250280500) (lf 1564827) (lf 1564827)) (node (lf 6241755165) (lf 7896026214343152943150) (lf 6241755165) (lf 6241755165)) (node (lf 9445872513900345131196) (lf 1130494776001740822) (lf 9445872513900345131196) (lf 9445872513900345131196)))) (node (node (node (lf 11074117765) (lf 3178789) (lf 1098975076504469552) (lf 11074117765)) (node (lf 90671650296583557193433100) (lf 878307492533633076) (lf 828759093023277104) (lf 90671650296583557193433100)) (node (lf 46734412128261) (lf 98966515908636) (lf 46734412128261) (lf 46734412128261)) (node (lf 1099008067021611172) (lf 7896125297933001785398) (lf 1099008067021611172) (lf 1099008067021611172))) (node (node (lf 10671480971) (lf 3375445) (lf 1130537660848177232) (lf 10671480971)) (node (lf 12953460909) (lf 963880284506996808) (lf 140746079010884) (lf 12953460909)) (node (lf 100344827939109294114947084) (lf 8264925058224903012382) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 8523735087) (lf 9298113888429124780108) (lf 8523735087) (lf 8523735087))) (node (node (lf 118209782161559) (lf 3539327) (lf 1153011673150554120) (lf 118209782161559)) (node (lf 135801968320663) (lf 864776900563173404) (lf 135801968320663) (lf 135801968320663)) (node (lf 135804116066455) (lf 100067101294636) (lf 135804116066455) (lf 135804116066455)) (node (lf 13798700558169410289718) (lf 698140415009931276) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 10773348927599370608674) (lf 819744752982736926) (lf 1152999578523074574) (lf 10773348927599370608674)) (node (lf 8389107765) (lf 954868684320047168) (lf 8389107765) (lf 8389107765)) (node (lf 6510338079) (lf 8265042160611307880494) (lf 6510338079) (lf 6510338079)) (node (lf 9445881521099733975230) (lf 747687708499165220) (lf 9445881521099733975230) (lf 9445881521099733975230)))) (node (node (node (lf 13355835527) (lf 3506477) (lf 1130533261190987832) (lf 13355835527)) (node (lf 8707655931444491223180) (lf 1135006073083625524) (lf 8707755012281399296048) (lf 8707655931444491223180)) (node (lf 8486466154191170060422) (lf 105563585773596) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16577847527) (lf 7822320312737077985344) (lf 16577847527) (lf 16577847527))) (node (node (lf 1543675923) (lf 3440987) (lf 1062977065811017832) (lf 1543675923)) (node (lf 64325255864371) (lf 1135019264605519939) (lf 1107994367903858758) (lf 64325255864371)) (node (lf 6510223433) (lf 9371765731446508404766) (lf 6510223433) (lf 6510223433)) (node (lf 7449747505) (lf 9298122900026426048596) (lf 7449747505) (lf 7449747505))) (node (node (lf 12349284502) (lf 107215269855296) (lf 891813885987192840) (lf 12349284502)) (node (lf 12416639157) (lf 10604445726) (lf 12416639157) (lf 12416639157)) (node (lf 1007709) (lf 8265042159511796252716) (lf 1007709) (lf 1007709)) (node (lf 16577896681) (lf 738675560569667598) (lf 16577896681) (lf 16577896681))) (node (node (lf 10846928735012479320070) (lf 1008895937332641822) (lf 9445525681745670045718) (lf 10846928735012479320070)) (node (lf 4362592311) (lf 14228324436) (lf 4362592311) (lf 4362592311)) (node (lf 6510288977) (lf 8265105211006091182126) (lf 6510288977) (lf 6510288977)) (node (lf 141304359002305) (lf 1130533259848810532) (lf 141304359002305) (lf 141304359002305))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3514795) (lf 1130533259983028262) (lf 77978150488493595035746308)) (node (lf 15637881009) (lf 11543273516) (lf 891802890871013412) (lf 15637881009)) (node (lf 9371810785588483047582) (lf 9297870667660967264284) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 1876163) (lf 112162266251316) (lf 1876163) (lf 1876163))) (node (node (lf 7453250302387237781643) (lf 3309881) (lf 138004682096708) (lf 7453250302387237781643)) (node (lf 97318524477583) (lf 1144014371850010678) (lf 891813887195267128) (lf 97318524477583)) (node (lf 48933703852041) (lf 117658213859356) (lf 48933703852041) (lf 48933703852041)) (node (lf 16040943819) (lf 9298167925027583557696) (lf 16040943819) (lf 16040943819))) (node (node (lf 99516071190661) (lf 3375473) (lf 1153051255569866860) (lf 99516071190661)) (node (lf 134702322458773) (lf 963886874261880899) (lf 1153055653616320600) (lf 134702322458773)) (node (lf 64327672045637) (lf 8265096195010743402526) (lf 64327672045637) (lf 64327672045637)) (node (lf 16577880275) (lf 96767425511432) (lf 16577880275) (lf 16577880275))) (node (node (lf 1302559) (lf 878288799225069596) (lf 1098987168514752520) (lf 1302559)) (node (lf 516147) (lf 900815593186852910) (lf 516147) (lf 516147)) (node (lf 2056395) (lf 9371954890327439704108) (lf 2056395) (lf 2056395)) (node (lf 2056435) (lf 137998641954836) (lf 2056435) (lf 2056435)))) (node (node (node (lf 1089541) (lf 3375389) (lf 1130512369932877872) (lf 1089541)) (node (lf 15772016811) (lf 900827139535339566) (lf 6789194543922755797030) (lf 15772016811)) (node (lf 1153027620096901296) (lf 7379481341585722294300) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 7047258149) (lf 105565330604086) (lf 7047258149) (lf 7047258149))) (node (node (lf 13758603405) (lf 3293509) (lf 1098987171132375110) (lf 13758603405)) (node (lf 3288719405) (lf 1135012670153392192) (lf 1098987168514752580) (lf 3288719405)) (node (lf 44535388921925) (lf 7527046288075924013086) (lf 44535388921925) (lf 44535388921925)) (node (lf 139104127393965) (lf 8265105225299742343240) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 47832447049751) (lf 3391869) (lf 1152998479010824200) (lf 47832447049751)) (node (lf 65424633258023) (lf 1135030264486920288) (lf 65424633258023) (lf 65424633258023)) (node (lf 65426915254295) (lf 8264925065921484406828) (lf 65426915254295) (lf 65426915254295)) (node (lf 16980549845) (lf 129752774836232) (lf 16980549845) (lf 16980549845))) (node (node (lf 1335331) (lf 1008895937198424092) (lf 1071986461069115400) (lf 1335331)) (node (lf 2056371) (lf 1144013271600185396) (lf 2056371) (lf 2056371)) (node (lf 16980386013) (lf 7379562416274619760686) (lf 16980386013) (lf 16980386013)) (node (lf 2089087) (lf 891797948437413910) (lf 2089087) (lf 2089087)))) (node (node (node (lf 1006706695) (lf 3309861) (lf 1153059505128341552) (lf 1006706695)) (node (lf 90673421238057828838834188) (lf 918833285130903604) (lf 8781478938181588418608) (lf 90673421238057828838834188)) (node (lf 97926681115943859833552900) (lf 9297969746852769595420) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 7047274567) (lf 117659958689846) (lf 7047274567) (lf 7047274567))) (node (node (lf 11745353871) (lf 3490133) (lf 129752774836312) (lf 11745353871)) (node (lf 3691405331) (lf 1144024269602144328) (lf 1108015258624950340) (lf 3691405331)) (node (lf 130305886871693) (lf 7379508364282998194206) (lf 130305886871693) (lf 130305886871693)) (node (lf 1144045712696983726) (lf 9298167931624653324364) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 118208171532423) (lf 85772108062748) (lf 1062940778772611080) (lf 118208171532423)) (node (lf 9076626847213796245654) (lf 954848893110747164) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1108003719927611542) (lf 9371765739143089799212) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 17114783975) (lf 85221546950668) (lf 17114783975) (lf 17114783975))) (node (node (lf 12148121765) (lf 900809546275553310) (lf 7674584206371291693076) (lf 12148121765)) (node (lf 12953559221) (lf 1144019868669952064) (lf 12953559221) (lf 12953559221)) (node (lf 15101321431) (lf 7896125293534955274286) (lf 15101321431) (lf 15101321431)) (node (lf 8658083965) (lf 1130500274499485732) (lf 8658083965) (lf 8658083965)))) (node (node (node (lf 891803995751956615) (lf 3506479) (lf 1130538758749208632) (lf 891803995751956615)) (node (lf 1433647) (lf 1144021519816441908) (lf 1044931877553242160) (lf 1433647)) (node (lf 48933166964805) (lf 9298023790048298139676) (lf 48933166964805) (lf 48933166964805)) (node (lf 16577781927) (lf 7822338327135587500096) (lf 16577781927) (lf 16577781927))) (node (node (lf 14161191059) (lf 3375457) (lf 1099005862830047336) (lf 14161191059)) (node (lf 64325255864357) (lf 14228414548) (lf 9076861042636729712710) (lf 64325255864357)) (node (lf 15101206729) (lf 9298023791147809767454) (lf 15101206729) (lf 15101206729)) (node (lf 7315529777) (lf 9298167937122211463254) (lf 7315529777) (lf 7315529777))) (node (node (lf 253979) (lf 1335448) (lf 1071957873766367240) (lf 253979)) (node (lf 12416639129) (lf 1134993977717522462) (lf 12416639129) (lf 12416639129)) (node (lf 778267) (lf 7822338316140471222316) (lf 778267) (lf 778267)) (node (lf 16577798329) (lf 78073580519438) (lf 16577798329) (lf 16577798329))) (node (node (lf 11745419399) (lf 1144003926154002462) (lf 891795195497594902) (lf 11745419399)) (node (lf 4228309039) (lf 17046896766) (lf 4228309039) (lf 4228309039)) (node (lf 141302345474257) (lf 9371954891426951331886) (lf 141302345474257) (lf 141302345474257)) (node (lf 17249050849) (lf 1153011674963247140) (lf 17249050849) (lf 17249050849))))) (node (node (node (node (lf 1335429) (lf 3227913) (lf 1130537658029604902) (lf 1335429)) (node (lf 127555698213028) (lf 1008900885470511148) (lf 7674737337554715590692) (lf 127555698213028)) (node (lf 4362543153) (lf 7084324429206577840156) (lf 4362543153) (lf 4362543153)) (node (lf 1892547) (lf 116560312827956) (lf 1892547) (lf 1892547))) (node (node (lf 42334217805837) (lf 3473723) (lf 138005219033156) (lf 42334217805837)) (node (lf 131403384971431) (lf 918839882200670272) (lf 8781587028970692018232) (lf 131403384971431)) (node (lf 13960290502) (lf 8265096193911231774748) (lf 13960290502) (lf 13960290502)) (node (lf 7315742797) (lf 8265060189303468556360) (lf 7315742797) (lf 7315742797))) (node (node (lf 117108525670533) (lf 3539313) (lf 1130538762373087342) (lf 117108525670533)) (node (lf 9002839869819446395028) (lf 1008922877850550356) (lf 9003083094431732973676) (lf 9002839869819446395028)) (node (lf 102762974726248130400632852) (lf 9298122870339612098590) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 68727329415253) (lf 10402430984) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 855771350710796430) (lf 810737553593761820) (lf 1044949469739221000) (lf 855771350710796430)) (node (lf 94905178124558540946620442) (lf 963865987970154542) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 6510321749) (lf 7822230230848925761582) (lf 6510321749) (lf 6510321749)) (node (lf 68727329366109) (lf 1044920335634071572) (lf 68727329366109) (lf 68727329366109)))) (node (node (node (lf 4630585349) (lf 3490077) (lf 138000521166896) (lf 4630585349)) (node (lf 24741897609229) (lf 13087653934) (lf 91265371242534) (lf 24741897609229)) (node (lf 614467) (lf 7895990175650529263644) (lf 614467) (lf 614467)) (node (lf 7852564517) (lf 9298023804341949300790) (lf 7852564517) (lf 7852564517))) (node (node (lf 112711552835717) (lf 3260743) (lf 1153030366660919366) (lf 112711552835717)) (node (lf 11879702701) (lf 1144019866924638272) (lf 1044949469739221060) (lf 11879702701)) (node (lf 51132727140421) (lf 9297933719155262193694) (lf 51132727140421) (lf 51132727140421)) (node (lf 1135037413930401964) (lf 9372081006510169096264) (lf 1135037413930401964) (lf 1135037413930401964))) (node (node (lf 87421443301523) (lf 3506557) (lf 891795194289242120) (lf 87421443301523)) (node (lf 93696104730988573316399126) (lf 1144052854756982908) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 103367511432038939215151174) (lf 7379508371979579588652) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 16443416757) (lf 134150821412872) (lf 16443416757) (lf 16443416757))) (node (node (lf 417827) (lf 1144003926019784732) (lf 1153052355081388040) (lf 417827)) (node (lf 9224227824150015983770) (lf 954863186761908278) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 14832803997) (lf 7896071250339426730030) (lf 14832803997) (lf 14832803997)) (node (lf 115457138711704186634616894) (lf 137998776336406) (lf 115457138711704186634616894) (lf 115457138711704186634616894)))) (node (node (node (lf 1543626759) (lf 3227943) (lf 1130512370469748792) (lf 1543626759)) (node (lf 130303739125901) (lf 13087703092) (lf 936845484885573680) (lf 130303739125901)) (node (lf 12027736550504451858498) (lf 100066027552796) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 7449927719) (lf 7896161326730020814902) (lf 7449927719) (lf 7449927719))) (node (node (lf 14027202703) (lf 3424599) (lf 138004682096728) (lf 14027202703)) (node (lf 16308936883) (lf 954875276826345539) (lf 936857580050448454) (lf 16308936883)) (node (lf 1062963875027697804) (lf 7896017198347805163550) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 1144045712696983726) (lf 123159530176596) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 7896026205551489900690) (lf 94568201084972) (lf 96761587040264) (lf 7896026205551489900690)) (node (lf 35737953558581) (lf 1144000077460652060) (lf 35737953558581) (lf 35737953558581)) (node (lf 48934106603593) (lf 7822284272944942678060) (lf 48934106603593) (lf 48934106603593)) (node (lf 16577781943) (lf 1044920335097200652) (lf 16577781943) (lf 16577781943))) (node (node (lf 15369412773) (lf 10940039198) (lf 81369766592532) (lf 15369412773)) (node (lf 12685058221) (lf 1008916277895102536) (lf 12685058221) (lf 12685058221)) (node (lf 14967038111) (lf 117659421818926) (lf 14967038111) (lf 14967038111)) (node (lf 8658083905) (lf 891802896575283236) (lf 8658083905) (lf 8658083905)))) (node (node (node (lf 1188989884648439812) (lf 3309873) (lf 108859906113604) (lf 1188989884648439812)) (node (lf 26941189316623) (lf 900827140072210486) (lf 8707908134668730171440) (lf 26941189316623)) (node (lf 57729796874311) (lf 7822320292945868685340) (lf 57729796874311) (lf 57729796874311)) (node (lf 1621353597059760200) (lf 9371864829330008408128) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 1220629) (lf 3539297) (lf 1153049058358591592) (lf 1220629)) (node (lf 93091568025198314593337380) (lf 14362001475) (lf 1153035862406791248) (lf 93091568025198314593337380)) (node (lf 16309199059) (lf 112160789856286) (lf 16309199059) (lf 16309199059)) (node (lf 13577380159482921549904) (lf 129752774959212) (lf 13577380159482921549904) (lf 13577380159482921549904))) (node (node (lf 1302683) (lf 116561320018004) (lf 5906137096) (lf 1302683)) (node (lf 106115288703129) (lf 819749700382408748) (lf 106115288703129) (lf 106115288703129)) (node (lf 1827037) (lf 9371864818334892130348) (lf 1827037) (lf 1827037)) (node (lf 17248886969) (lf 85221681332238) (lf 17248886969) (lf 17248886969))) (node (node (lf 15503515783) (lf 878297596391964716) (lf 7674593222366639472676) (lf 15503515783)) (node (lf 8523341871) (lf 1135024764043100246) (lf 8523341871) (lf 8523341871)) (node (lf 1153045214564942032) (lf 8264961099116549947444) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 1157564759124213952) (lf 1130500274633703462) (lf 1157564759124213952) (lf 1157564759124213952))))) (node (node (node (node (lf 1335431) (lf 3244301) (lf 1153059504457252902) (lf 1335431)) (node (lf 3154485291) (lf 1135014320024813612) (lf 8707800041680603316260) (lf 3154485291)) (node (lf 96718788228421268288241712) (lf 7822194192156302082076) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 1925283) (lf 139650057355316) (lf 1925283) (lf 1925283))) (node (node (lf 11610988683) (lf 3375425) (lf 108862053744710) (lf 11610988683)) (node (lf 7010555477762724118670) (lf 13087801408) (lf 9076870042139403075640) (lf 7010555477762724118670)) (node (lf 15570960585) (lf 9298122869240100470812) (lf 15570960585) (lf 15570960585)) (node (lf 7315497005) (lf 117661166649416) (lf 7315497005) (lf 7315497005))) (node (node (lf 7822122132367603810436) (lf 3162487) (lf 1130538762775740532) (lf 7822122132367603810436)) (node (lf 31339772796967) (lf 1144030866671910996) (lf 9445840980998586548332) (lf 31339772796967)) (node (lf 120960574963860) (lf 9372080983420424912926) (lf 120960574963860) (lf 120960574963860)) (node (lf 13724936101522781798484) (lf 114359611817992) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 8191210140077751713934) (lf 878307490923020316) (lf 129749620555784) (lf 8191210140077751713934)) (node (lf 1548443) (lf 819754098428919860) (lf 1548443) (lf 1548443)) (node (lf 6241820749) (lf 7379517380278345973806) (lf 6241820749) (lf 6241820749)) (node (lf 114852675792889672121417788) (lf 1098963531162615828) (lf 114852675792889672121417788) (lf 114852675792889672121417788)))) (node (node (node (lf 4630683653) (lf 3490079) (lf 1062946279485440048) (lf 4630683653)) (node (lf 59926672416805) (lf 1144009973803499566) (lf 1153012772662607910) (lf 59926672416805)) (node (lf 1728707) (lf 6715425576528734748700) (lf 1728707) (lf 1728707)) (node (lf 15638241445) (lf 8265042165009354391606) (lf 15638241445) (lf 15638241445))) (node (node (lf 25840603750411) (lf 3375437) (lf 1130531063778312272) (lf 25840603750411)) (node (lf 1450159) (lf 13423108168) (lf 129749620555844) (lf 1450159)) (node (lf 59928551661581) (lf 7527055295275178770462) (lf 59928551661581) (lf 59928551661581)) (node (lf 8523735147) (lf 138552156323916) (lf 8523735147) (lf 8523735147))) (node (node (lf 100615985504407) (lf 3408255) (lf 891802890870751240) (lf 100615985504407)) (node (lf 135802102669479) (lf 774704908015599644) (lf 135802102669479) (lf 135802102669479)) (node (lf 103367511432038389123694614) (lf 9297969755648862617644) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 69826975260759) (lf 140747891277832) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 1466531) (lf 783715955963707422) (lf 9076861010750892507148) (lf 1466531)) (node (lf 4362575901) (lf 1144014371111813174) (lf 4362575901) (lf 4362575901)) (node (lf 9298167940976408625308) (lf 7527172397661583638574) (lf 9298167940976408625308) (lf 9298167940976408625308)) (node (lf 141304358887615) (lf 1130534358420930582) (lf 141304358887615) (lf 141304358887615)))) (node (node (node (lf 4764917767) (lf 3375405) (lf 1130531062167699512) (lf 4764917767)) (node (lf 130304812884133) (lf 963869282075697204) (lf 1071953475719954480) (lf 130304812884133)) (node (lf 118210990497927) (lf 9297978754052024352796) (lf 118210990497927) (lf 118210990497927)) (node (lf 16040927463) (lf 9298167919530025418806) (lf 16040927463) (lf 16040927463))) (node (node (lf 114361021612172) (lf 3277145) (lf 138005219033176) (lf 114361021612172)) (node (lf 8929043885775664726162) (lf 1008918477656555596) (lf 1044943972181147718) (lf 8929043885775664726162)) (node (lf 1712209) (lf 7527091324072197799966) (lf 1712209) (lf 1712209)) (node (lf 8657952873) (lf 139652339056726) (lf 8657952873) (lf 8657952873))) (node (node (lf 101715094462613) (lf 100066498117686) (lf 1044931877552914440) (lf 101715094462613)) (node (lf 171528109367348) (lf 819742003801014302) (lf 171528109367348) (lf 171528109367348)) (node (lf 1549291054346977352) (lf 9371810775139363586092) (lf 1549291054346977352) (lf 1549291054346977352)) (node (lf 140204310323415) (lf 1107970729880502284) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 8412526040113556504708) (lf 954849988058832926) (lf 9445831925420820168724) (lf 8412526040113556504708)) (node (lf 16980091053) (lf 954875281389813836) (lf 16980091053) (lf 16980091053)) (node (lf 6510338137) (lf 7896161322331974303790) (lf 6510338137) (lf 6510338137)) (node (lf 70926889394241) (lf 137999715860516) (lf 70926889394241) (lf 70926889394241)))) (node (node (node (lf 2885804043) (lf 3522869) (lf 5906137115) (lf 2885804043)) (node (lf 34637770711055) (lf 12214362166) (lf 9445795912016963928112) (lf 34637770711055)) (node (lf 57729259986953) (lf 9371846795140289593372) (lf 57729259986953) (lf 57729259986953)) (node (lf 1925227) (lf 138551351017536) (lf 1925227) (lf 1925227))) (node (node (lf 86321931657363) (lf 3342691) (lf 1130534364192292972) (lf 86321931657363)) (node (lf 99517816152213) (lf 15033983072) (lf 1062977062656868440) (lf 99517816152213)) (node (lf 8929188018558074372242) (lf 9298077834343338311710) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 13577380159482652917808) (lf 85222083428360) (lf 13577380159482652917808) (lf 13577380159482652917808))) (node (node (lf 85837127663780156267462668) (lf 123158389784672) (lf 134148203773960) (lf 85837127663780156267462668)) (node (lf 12416622745) (lf 11543969836) (lf 12416622745) (lf 12416622745)) (node (lf 1810587) (lf 138550008840236) (lf 1810587) (lf 1810587)) (node (lf 135256306679992) (lf 1071941932995690510) (lf 135256306679992) (lf 135256306679992))) (node (node (lf 12416508069) (lf 819749694678155308) (lf 7305703376888051138596) (lf 12416508069)) (node (lf 12953575583) (lf 1144052854018785404) (lf 12953575583) (lf 12953575583)) (node (lf 942181) (lf 7896071253637961613364) (lf 942181) (lf 942181)) (node (lf 3219847) (lf 891803996086911014) (lf 3219847) (lf 3219847)))))) (node (node (node (node (node (lf 155653) (lf 3449251) (lf 1044926383417786406) (lf 155653)) (node (lf 12416589989) (lf 918828887084392492) (lf 9002803831672416895012) (lf 12416589989)) (node (lf 12819226783) (lf 7822131141761518780444) (lf 12819226783) (lf 12819226783)) (node (lf 1892581) (lf 7896107282434980642868) (lf 1892581) (lf 1892581))) (node (node (lf 11476787339) (lf 3211577) (lf 129752774836292) (lf 11476787339)) (node (lf 91277957943850287122169870) (lf 1008906378532118582) (lf 1044936275599589432) (lf 91277957943850287122169870)) (node (lf 48933166948361) (lf 9298077833243826683932) (lf 48933166948361) (lf 48933166948361)) (node (lf 16040960235) (lf 9371900858127027437632) (lf 16040960235) (lf 16040960235))) (node (node (lf 86321931657349) (lf 3342697) (lf 1108015258960576620) (lf 86321931657349)) (node (lf 134702591025301) (lf 17046986878) (lf 1108015258624950360) (lf 134702591025301)) (node (lf 51133264076869) (lf 138549069316126) (lf 51133264076869) (lf 51133264076869)) (node (lf 16577896691) (lf 137999715434504) (lf 16577896691) (lf 16577896691))) (node (node (lf 990895282651873428) (lf 139648178307139) (lf 1044943972181000200) (lf 990895282651873428)) (node (lf 499755) (lf 1144008873553674284) (lf 499755) (lf 499755)) (node (lf 1728715) (lf 9298122878036193493036) (lf 1728715) (lf 1728715)) (node (lf 1007723) (lf 1130494775867523092) (lf 1007723) (lf 1007723)))) (node (node (node (lf 1335443) (lf 3162391) (lf 96767425675312) (lf 1335443)) (node (lf 11611234443) (lf 864786796906020910) (lf 1153011673150980132) (lf 11611234443)) (node (lf 1153027620231151800) (lf 6641611578635998052380) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 7315726437) (lf 9371954894725486215220) (lf 7315726437) (lf 7315726437))) (node (node (lf 11610988677) (lf 3547567) (lf 1130533262130511942) (lf 11610988677)) (node (lf 8781505959233624260750) (lf 1008911880586788928) (lf 1044943972181000260) (lf 8781505959233624260750)) (node (lf 15772246155) (lf 6420241643651337650206) (lf 15772246155) (lf 15772246155)) (node (lf 139104127590605) (lf 8265096218100487585864) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 1237015) (lf 3187075) (lf 76970377445384) (lf 1237015)) (node (lf 65424767508519) (lf 1144031961552699459) (lf 65424767508519) (lf 65424767508519)) (node (lf 1761367) (lf 95669054717996) (lf 1761367) (lf 1761367)) (node (lf 16443662549) (lf 16845045768) (lf 16443662549) (lf 16443662549))) (node (node (lf 158333969612828) (lf 10469531676) (lf 1062977062656868360) (lf 158333969612828)) (node (lf 2056383) (lf 963869286505037876) (lf 2056383) (lf 2056383)) (node (lf 8389369885) (lf 8264961095818015064110) (lf 8389369885) (lf 8389369885)) (node (lf 9445872513900345000124) (lf 792718756635082774) (lf 9445872513900345000124) (lf 9445872513900345000124)))) (node (node (node (lf 11074183301) (lf 3195173) (lf 1107982275759226928) (lf 11074183301)) (node (lf 90673421238059478307651620) (lf 900818892459933748) (lf 7305739412282139934768) (lf 90673421238059478307651620)) (node (lf 97926090784102505085681668) (lf 7822230220953321111580) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1892455) (lf 9298077847537477845046) (lf 1892455) (lf 1892455))) (node (node (lf 11745222795) (lf 3391829) (lf 1130538760359821392) (lf 11745222795)) (node (lf 1581233) (lf 1008916280780783688) (lf 1062977062656868420) (lf 1581233)) (node (lf 100344827939107644646129676) (lf 9297942726354516951070) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 140203773485231) (lf 9371900864724097204300) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 100615985488019) (lf 10939990083) (lf 91264028819464) (lf 100615985488019)) (node (lf 7010591510958326464662) (lf 900805697582202908) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1108007568553951430) (lf 7896026213243641315372) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 17114783987) (lf 738675560435449868) (lf 17114783987) (lf 17114783987))) (node (node (lf 10773348923200854310916) (lf 819741998096760862) (lf 9076861011850404134926) (lf 10773348923200854310916)) (node (lf 4094009373) (lf 963875883574804544) (lf 4094009373) (lf 4094009373)) (node (lf 8523604055) (lf 9298059828740921819182) (lf 8523604055) (lf 8523604055)) (node (lf 9445881521099197104318) (lf 1130494776941264932) (lf 9445881521099197104318) (lf 9445881521099197104318)))) (node (node (node (lf 11208417415) (lf 3359023) (lf 1071957876786708536) (lf 11208417415)) (node (lf 8707709976289488486540) (lf 1135006070465912884) (lf 8781541988576371720240) (lf 8707709976289488486540)) (node (lf 1035945575395639430) (lf 7822284264148849655836) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16040911047) (lf 7896107289032050409536) (lf 16040911047) (lf 16040911047))) (node (node (lf 82814444134824463330082835) (lf 3473755) (lf 1130533264412213352) (lf 82814444134824463330082835)) (node (lf 29140480991253) (lf 1135019269370642508) (lf 1153030364848652358) (lf 29140480991253)) (node (lf 123709085556937) (lf 7527136360068471586846) (lf 123709085556937) (lf 123709085556937)) (node (lf 7315726417) (lf 9298167936022699835476) (lf 7315726417) (lf 7315726417))) (node (node (lf 12349284500) (lf 109961363914819) (lf 101160975794184) (lf 12349284500)) (node (lf 12953526455) (lf 954849992622374942) (lf 12953526455) (lf 12953526455)) (node (lf 761883) (lf 9298059827641410191404) (lf 761883) (lf 761883)) (node (lf 16577896633) (lf 747682759824424974) (lf 16577896633) (lf 16577896633))) (node (node (lf 10847144907794593103878) (lf 1008893184392585246) (lf 9445561710542689075222) (lf 10847144907794593103878)) (node (lf 4362592303) (lf 14362542166) (lf 4362592303) (lf 4362592303)) (node (lf 8657838169) (lf 9298122879135705120814) (lf 8657838169) (lf 8657838169)) (node (lf 17249067233) (lf 1071946881670430756) (lf 17249067233) (lf 17249067233))))) (node (node (node (node (lf 1106053) (lf 3547567) (lf 1071947981182058534) (lf 1106053)) (node (lf 101166882275492) (lf 13087637548) (lf 936838887815807012) (lf 101166882275492)) (node (lf 1581121) (lf 9371657643955939688476) (lf 1581121) (lf 1581121)) (node (lf 1876131) (lf 7822338320538517733428) (lf 1876131) (lf 1876131))) (node (node (lf 1155085) (lf 3359035) (lf 134150821412932) (lf 1155085)) (node (lf 131403519221927) (lf 1144014369366499382) (lf 8560181064089500958776) (lf 131403519221927)) (node (lf 57729796874249) (lf 123155772080156) (lf 57729796874249) (lf 57729796874249)) (node (lf 16040943787) (lf 9371954901322555981888) (lf 16040943787) (lf 16040943787))) (node (node (lf 117108257235077) (lf 3408241) (lf 1153059509154873452) (lf 117108257235077)) (node (lf 6936804533563976614036) (lf 963886881576763476) (lf 9003074085033454960744) (lf 6936804533563976614036)) (node (lf 64327135043605) (lf 9298113863140357341214) (lf 64327135043605) (lf 64327135043605)) (node (lf 16577880243) (lf 138000520839176) (lf 16577880243) (lf 16577880243))) (node (node (lf 2080563215) (lf 774708756574732316) (lf 1107994367903711240) (lf 2080563215)) (node (lf 516139) (lf 918829991696367662) (lf 516139) (lf 516139)) (node (lf 1663131) (lf 9372080991117006307372) (lf 1663131) (lf 1663131)) (node (lf 2056427) (lf 891797948303196180) (lf 2056427) (lf 2056427)))) (node (node (node (lf 872488965) (lf 3391773) (lf 936845489918836784) (lf 872488965)) (node (lf 15771984011) (lf 918841538044854318) (lf 8707655927592038826022) (lf 15771984011)) (node (lf 1597507) (lf 7527055294175667142684) (lf 1597507) (lf 1597507)) (node (lf 7315693637) (lf 7822284278442500816950) (lf 7315693637) (lf 7315693637))) (node (node (lf 13758734477) (lf 3342661) (lf 1130537660177088582) (lf 13758734477)) (node (lf 4362477615) (lf 1135012667535679552) (lf 1107994367903711300) (lf 4362477615)) (node (lf 44535388921869) (lf 94568603549726) (lf 44535388921869) (lf 44535388921869)) (node (lf 1135037413930598604) (lf 9298122893429356281928) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 47832446984199) (lf 3416479) (lf 1152999578522468360) (lf 47832446984199)) (node (lf 65424633159703) (lf 1144037461594194016) (lf 65424633159703) (lf 65424633159703)) (node (lf 65426781003847) (lf 9297942734051098345516) (lf 65426781003847) (lf 65426781003847)) (node (lf 16980549813) (lf 138004547862536) (lf 16980549813) (lf 16980549813))) (node (node (lf 303139) (lf 1008913529384468508) (lf 1099008059235991560) (lf 303139)) (node (lf 1400987) (lf 864791194214334518) (lf 1400987) (lf 1400987)) (node (lf 15101304989) (lf 7527136368864564609070) (lf 15101304989) (lf 15101304989)) (node (lf 70927023792239) (lf 1130512368188047382) (lf 70927023792239) (lf 70927023792239)))) (node (node (node (lf 1543577607) (lf 3326245) (lf 101165472186424) (lf 1543577607)) (node (lf 90673421238059478307602444) (lf 918841538447507508) (lf 9002839867066505691184) (lf 90673421238059478307602444)) (node (lf 1630279) (lf 9371756723147742019612) (lf 1630279) (lf 1630279)) (node (lf 7047274535) (lf 123157516910646) (lf 7047274535) (lf 7047274535))) (node (node (lf 783713206178758790) (lf 3539285) (lf 138004547862616) (lf 783713206178758790)) (node (lf 7717969971) (lf 13691543628) (lf 1153051255569743940) (lf 7717969971)) (node (lf 130306155323533) (lf 7527082316872943042590) (lf 130306155323533) (lf 130306155323533)) (node (lf 131407344877742) (lf 9371954907919625748556) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 118209782210711) (lf 89620802109470) (lf 1071947978161569800) (lf 118209782210711)) (node (lf 9076653869361651826838) (lf 963856092365504540) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1108007568553853078) (lf 7379562415175108132908) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 17114783959) (lf 891797947766325260) (lf 17114783959) (lf 17114783959))) (node (node (lf 11611185285) (lf 900806791725080606) (lf 9002758786880050085908) (lf 11611185285)) (node (lf 12953559213) (lf 918844285347528776) (lf 12953559213) (lf 12953559213)) (node (lf 17114603743) (lf 8265060175009817395246) (lf 17114603743) (lf 17114603743)) (node (lf 70927023841377) (lf 828752501791981604) (lf 70927023841377) (lf 70927023841377)))) (node (node (node (lf 145136138895364) (lf 3211569) (lf 1153059505665212472) (lf 145136138895364)) (node (lf 26941189349415) (lf 878307492667850806) (lf 1062946276331159600) (lf 26941189349415)) (node (lf 57729259987013) (lf 9371810766343270563868) (lf 57729259987013) (lf 57729259987013)) (node (lf 15503777959) (lf 7896125303430559924288) (lf 15503777959) (lf 15503777959))) (node (node (lf 12013723795) (lf 3408225) (lf 1130537662458789992) (lf 12013723795)) (node (lf 64325255864341) (lf 14227767363) (lf 9445804931310846591046) (lf 64325255864341)) (node (lf 123159329734856) (lf 9371810767442782191646) (lf 123159329734856) (lf 123159329734856)) (node (lf 8657903665) (lf 9372081014206750490710) (lf 8657903665) (lf 8657903665))) (node (node (lf 221203) (lf 1245251) (lf 1153022668266995720) (lf 221203)) (node (lf 1515703) (lf 1144001176972279838) (lf 1515703) (lf 1515703)) (node (lf 680011) (lf 7896125292435443646508) (lf 680011) (lf 680011)) (node (lf 17248985321) (lf 137998239301646) (lf 17248985321) (lf 17248985321))) (node (node (lf 15503581351) (lf 1144001175226966046) (lf 1153003976569585686) (lf 15503581351)) (node (lf 4228309023) (lf 1008922874964869204) (lf 4228309023) (lf 4228309023)) (node (lf 1153045214564942032) (lf 9372080992216517935150) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 17249050817) (lf 1153059504323035172) (lf 17249050817) (lf 17249050817))))) (node (node (node (node (lf 1597573) (lf 3260681) (lf 1107976778201088038) (lf 1597573)) (node (lf 127555698294950) (lf 1008900880973979692) (lf 891802892078989348) (lf 127555698294950)) (node (lf 70922862534705) (lf 7379472334386467536924) (lf 70922862534705) (lf 70922862534705)) (node (lf 1892515) (lf 117659824472116) (lf 1892515) (lf 1892515))) (node (node (lf 9887797112474035109892) (lf 3506491) (lf 140747891277892) (lf 9887797112474035109892)) (node (lf 131403384971407) (lf 918841539252813888) (lf 1153022668267257912) (lf 131403384971407)) (node (lf 127557309112518) (lf 9298113862040845713436) (lf 127557309112518) (lf 127557309112518)) (node (lf 68726792478765) (lf 9298077857433082495048) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 117110136348821) (lf 3195253) (lf 1153052356893474926) (lf 117110136348821)) (node (lf 9002857884217955877012) (lf 1135023662652096579) (lf 9076870070726705397868) (lf 9002857884217955877012)) (node (lf 102762974726246480931749908) (lf 9371909846634584522782) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 68727329415221) (lf 16844881928) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 999886538786652302) (lf 819744752848519196) (lf 1062963868517138440) (lf 999886538786652302)) (node (lf 1564861) (lf 1008901984243941422) (lf 1564861) (lf 1564861)) (node (lf 6510321741) (lf 8264952088618760306734) (lf 6510321741) (lf 6510321741)) (node (lf 114852675792889672658419804) (lf 1130531059751780372) (lf 114852675792889672658419804) (lf 114852675792889672658419804)))) (node (node (node (lf 2483134469) (lf 3522845) (lf 1044931880975925296) (lf 2483134469)) (node (lf 59926403964965) (lf 1008901984982138926) (lf 1153012772662444070) (lf 59926403964965)) (node (lf 680003) (lf 8264925057125391384604) (lf 680003) (lf 680003)) (node (lf 6778560549) (lf 9371810780636921724982) (lf 6778560549) (lf 6778560549))) (node (node (lf 112711552966797) (lf 3293511) (lf 1153059506604736582) (lf 112711552966797)) (node (lf 106114751783085) (lf 1144021520621748288) (lf 1062963868517138500) (lf 106114751783085)) (node (lf 59928820162629) (lf 9371720695450234617886) (lf 59928820162629) (lf 59928820162629)) (node (lf 9298226494919463764140) (lf 116561923440716) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 100615582834835) (lf 3539325) (lf 1153003976569045000) (lf 100615582834835)) (node (lf 101717107957911) (lf 1144052852273938499) (lf 101717107957911) (lf 101717107957911)) (node (lf 103366625961301253300994070) (lf 7527082324569524437036) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 139104664330421) (lf 138005084798984) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 1351843) (lf 1144000075715338268) (lf 1153055653616320520) (lf 1351843)) (node (lf 1548349) (lf 963870386016665654) (lf 1548349) (lf 1548349)) (node (lf 16980353229) (lf 8265006131814288850990) (lf 16980353229) (lf 16980353229)) (node (lf 115457138711704186097745982) (lf 1044920335768289302) (lf 115457138711704186097745982) (lf 115457138711704186097745982)))) (node (node (node (lf 2617368583) (lf 3260711) (lf 936849887965347896) (lf 2617368583)) (node (lf 97318390243469) (lf 954862087988478004) (lf 96762929381424) (lf 97318390243469)) (node (lf 12027664485213765386246) (lf 7822239228152575868956) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 7986798663) (lf 9298113876334496874550) (lf 7986798663) (lf 7986798663))) (node (node (lf 14027202701) (lf 3490135) (lf 134150821412952) (lf 14027202701)) (node (lf 12282388627) (lf 963882481382768716) (lf 8560226107782356140102) (lf 12282388627)) (node (lf 8707854109071898132620) (lf 8264952079822667284510) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 7449976937) (lf 139652204838996) (lf 7449976937) (lf 7449976937))) (node (node (lf 7896026202252887867526) (lf 95668451606574) (lf 891809487940616200) (lf 7896026202252887867526)) (node (lf 1405158271937331252) (lf 774706007527227422) (lf 1405158271937331252) (lf 1405158271937331252)) (node (lf 53332287348809) (lf 7896071249239915102252) (lf 53332287348809) (lf 53332287348809)) (node (lf 16577650871) (lf 1130531059214909452) (lf 16577650871) (lf 16577650871))) (node (node (lf 15369281669) (lf 10603749406) (lf 891794095985967124) (lf 15369281669)) (node (lf 12685058205) (lf 1135017067461705800) (lf 12685058205) (lf 12685058205)) (node (lf 17114587295) (lf 123156980039726) (lf 17114587295) (lf 17114587295)) (node (lf 70927023611969) (lf 1130512369127571492) (lf 70927023611969) (lf 70927023611969)))) (node (node (node (lf 145140366778374) (lf 3391797) (lf 138001997414468) (lf 145140366778374)) (node (lf 61026184060967) (lf 918834390481076278) (lf 8781713125362212110384) (lf 61026184060967)) (node (lf 44535120453641) (lf 7896107269240841109532) (lf 44535120453641) (lf 44535120453641)) (node (lf 1908967) (lf 116561118134336) (lf 1908967) (lf 1908967))) (node (node (lf 46732801122323) (lf 3162467) (lf 1153059508886437992) (lf 46732801122323)) (node (lf 93091568025198314593337364) (lf 14362894422) (lf 8781713142954398154832) (lf 93091568025198314593337364)) (node (lf 14295916691) (lf 7822338308443889827870) (lf 14295916691) (lf 14295916691)) (node (lf 13577380159482921549872) (lf 85221546491912) (lf 13577380159482921549872) (lf 13577380159482921549872))) (node (node (lf 1269907) (lf 117658684162134) (lf 127550328700936) (lf 1269907)) (node (lf 12953526453) (lf 864785696656195628) (lf 12953526453) (lf 12953526453)) (node (lf 1810643) (lf 116559775957036) (lf 1810643) (lf 1810643)) (node (lf 140753999134952) (lf 1044920335231418382) (lf 140753999134952) (lf 140753999134952))) (node (node (lf 100617059360903) (lf 810742501865848876) (lf 9445480653445977653284) (lf 100617059360903)) (node (lf 8523341855) (lf 1144031963297857622) (lf 8523341855) (lf 8523341855)) (node (lf 140752589668560) (lf 7527136372163099492404) (lf 140752589668560) (lf 140752589668560)) (node (lf 3162371) (lf 1130504672680280102) (lf 3162371) (lf 3162371))))) (node (node (node (node (lf 1597575) (lf 3260685) (lf 828759092217905179) (lf 1597575)) (node (lf 3020251147) (lf 1144008874291871788) (lf 8781587017975575740452) (lf 3020251147)) (node (lf 141300197728441) (lf 7895981168451274506268) (lf 141300197728441) (lf 141300197728441)) (node (lf 1990851) (lf 8265096207105371308084) (lf 1990851) (lf 1990851))) (node (node (lf 13758472331) (lf 3408193) (lf 138001997561926) (lf 13758472331)) (node (lf 8781505959783715651750) (lf 954868679756505152) (lf 9445804923614265196600) (lf 8781505959783715651750)) (node (lf 7181279307) (lf 9371909845535072895004) (lf 7181279307) (lf 7181279307)) (node (lf 68726792233005) (lf 123158724870216) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 7822230220957885309074) (lf 3252619) (lf 1153055655428358260) (lf 7822230220957885309074)) (node (lf 31339772796951) (lf 1008923970718318659) (lf 9445831974898843418734) (lf 31339772796951)) (node (lf 1098999269653364884) (lf 6641611587432091074604) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 13724936101522781798452) (lf 138002668584968) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 4362330141) (lf 900805692213452828) (lf 130849266401288) (lf 4362330141)) (node (lf 2056381) (lf 864790094702706740) (lf 2056381) (lf 2056381)) (node (lf 8389369941) (lf 7527091332868290822190) (lf 8389369941) (lf 8389369941)) (node (lf 114852565098911132447113276) (lf 1107970730417373204) (lf 114852565098911132447113276) (lf 114852565098911132447113276)))) (node (node (node (lf 4630814725) (lf 3211553) (lf 1130533260654116912) (lf 4630814725)) (node (lf 59926672416781) (lf 1144009971319988270) (lf 9076861025044543668262) (lf 59926672416781)) (node (lf 46734412161093) (lf 7084360458003596869660) (lf 46734412161093) (lf 46734412161093)) (node (lf 16443613413) (lf 9371846809433940754486) (lf 16443613413) (lf 16443613413))) (node (node (lf 25840603750407) (lf 3440973) (lf 1062963871671484496) (lf 25840603750407)) (node (lf 12953460911) (lf 13422362691) (lf 130849266401348) (lf 12953460911)) (node (lf 100344827939109294114947140) (lf 95668115193886) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 7449960495) (lf 139651667968076) (lf 7449960495) (lf 7449960495))) (node (node (lf 118208171548823) (lf 3441023) (lf 936838887815544840) (lf 118208171548823)) (node (lf 135802102669463) (lf 783712107270357020) (lf 135802102669463) (lf 135802102669463)) (node (lf 135804116164807) (lf 9371756731943835041836) (lf 135804116164807) (lf 135804116164807)) (node (lf 69826975031351) (lf 140754333728776) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 1351717) (lf 783713201077731358) (lf 7674584203072756809742) (lf 1351717)) (node (lf 8389140541) (lf 900825488791502912) (lf 8389140541) (lf 8389140541)) (node (lf 1826911) (lf 109962840309806) (lf 1826911) (lf 1826911)) (node (lf 140204310388959) (lf 1130537656955863062) (lf 140204310388959) (lf 140204310388959)))) (node (node (node (lf 4765048839) (lf 3391789) (lf 1062950674377408539) (lf 4765048839)) (node (lf 130303739076749) (lf 1008905283517022260) (lf 1153018270220582960) (lf 130303739076749)) (node (lf 1035945575462789314) (lf 9371765730346996776988) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 16577798375) (lf 9371954895824997842998) (lf 16577798375) (lf 16577798375))) (node (node (lf 13960085646) (lf 3342681) (lf 140747891277912) (lf 13960085646)) (node (lf 1482805) (lf 1008918473160097859) (lf 1062958370959065158) (lf 1482805)) (node (lf 53331750395977) (lf 100066161770526) (lf 53331750395977) (lf 53331750395977)) (node (lf 7449944145) (lf 138553498501216) (lf 7449944145) (lf 7449944145))) (node (node (lf 101165338640532) (lf 100065759223862) (lf 1062946276330831880) (lf 101165338640532)) (node (lf 106115288719541) (lf 864778000074801182) (lf 106115288719541) (lf 106115288719541)) (node (lf 1549291054346960968) (lf 7527172396562072010796) (lf 1549291054346960968) (lf 1549291054346960968)) (node (lf 140204310192311) (lf 1153006726154289164) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 1368103) (lf 954870333990141982) (lf 6493992586751244533782) (lf 1368103)) (node (lf 16980091037) (lf 963882480644571212) (lf 16980091037) (lf 16980091037)) (node (lf 6510338129) (lf 8265096203806836424750) (lf 6510338129) (lf 6510338129)) (node (lf 8657838145) (lf 1044925283906158628) (lf 8657838145) (lf 8657838145)))) (node (node (node (lf 5033287691) (lf 3359031) (lf 10402594884) (lf 5033287691)) (node (lf 61026049777679) (lf 954863187500105782) (lf 9003083061446384140336) (lf 61026049777679)) (node (lf 48933703852101) (lf 112160655638556) (lf 48933703852101) (lf 48933703852101)) (node (lf 7449976939) (lf 139650862661696) (lf 7449976939) (lf 7449976939))) (node (node (lf 99516071190675) (lf 3178857) (lf 1099008061853302892) (lf 99516071190675)) (node (lf 134702322573477) (lf 16912449571) (lf 1071984262045827160) (lf 134702322573477)) (node (lf 1744981) (lf 9371864810638310735902) (lf 1744981) (lf 1744981)) (node (lf 13577380158383141290032) (lf 137998641561608) (lf 13577380158383141290032) (lf 13577380158383141290032))) (node (node (lf 103914386137229) (lf 138549405089916) (lf 135247849619464) (lf 103914386137229)) (node (lf 12953526425) (lf 954857689203769388) (lf 12953526425) (lf 12953526425)) (node (lf 1827027) (lf 139649520484396) (lf 1827027) (lf 1827027)) (node (lf 140753999036600) (lf 1130534357884059662) (lf 140753999036600) (lf 140753999036600))) (node (node (lf 15637733541) (lf 864785697394393132) (lf 7674638258362913259556) (lf 15637733541)) (node (lf 17114341567) (lf 6346391615862070296604) (lf 17114341567) (lf 17114341567)) (node (lf 827427) (lf 9298023803242437673012) (lf 827427) (lf 827427)) (node (lf 3285391) (lf 1130512369261789222) (lf 3285391) (lf 3285391)))))) (node (node (node (node (node (lf 90119) (lf 3457285) (lf 1130531060959739942) (lf 90119)) (node (lf 15637815461) (lf 918841537910636588) (lf 9076590807967389319204) (lf 15637815461)) (node (lf 17114325167) (lf 7895918118056491204636) (lf 17114325167) (lf 17114325167)) (node (lf 1925349) (lf 8265042163909842763828) (lf 1925349) (lf 1925349))) (node (node (lf 13624270987) (lf 3227961) (lf 138004547862596) (lf 13624270987)) (node (lf 91277957943850287122137102) (lf 1135007172595253302) (lf 1062950674377506872) (lf 91277957943850287122137102)) (node (lf 57729259970569) (lf 9371864809538799108124) (lf 57729259970569) (lf 57729259970569)) (node (lf 15906726091) (lf 8265105220901695832128) (lf 15906726091) (lf 15906726091))) (node (node (lf 99516339658901) (lf 3359083) (lf 1130538762238869612) (lf 99516339658901)) (node (lf 103915996881045) (lf 17046683715) (lf 1153051255569743960) (lf 103915996881045)) (node (lf 64327403610181) (lf 139648580960286) (lf 64327403610181) (lf 64327403610181)) (node (lf 16443662547) (lf 91269867290632) (lf 16443662547) (lf 16443662547))) (node (node (lf 990895282651873420) (lf 734173611149213724) (lf 1062958370958917640) (lf 990895282651873420)) (node (lf 499739) (lf 819750799894036526) (lf 499739) (lf 499739)) (node (lf 2056403) (lf 9371909854331165917228) (lf 2056403) (lf 2056403)) (node (lf 2072827) (lf 792718756500865044) (lf 2072827) (lf 2072827)))) (node (node (node (lf 1597587) (lf 3277079) (lf 138000521003056) (lf 1597587)) (node (lf 15772000427) (lf 878307492130979886) (lf 9076861023945032040484) (lf 15772000427)) (node (lf 1153027620231151792) (lf 6715398554930970476572) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 7852597349) (lf 9372080995515052818484) (lf 7852597349) (lf 7852597349))) (node (node (lf 13758472325) (lf 3195205) (lf 1071965573368102982) (lf 13758472325)) (node (lf 1450033) (lf 1008911876090257472) (lf 1062958370958917700) (lf 1450033)) (node (lf 1053954476615417994) (lf 6715389548831227346974) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 139104127590573) (lf 9298113886230101524552) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 30238650327059) (lf 3219847) (lf 891789696731021320) (lf 30238650327059)) (node (lf 65424767508503) (lf 1135030262339436640) (lf 65424767508503) (lf 65424767508503)) (node (lf 65426915254343) (lf 7822203208151649861676) (lf 65426915254343) (lf 65426915254343)) (node (lf 16443662517) (lf 127553751547912) (lf 16443662517) (lf 16443662517))) (node (node (lf 158336117096476) (lf 954870333855924252) (lf 1071984262045827080) (lf 158336117096476)) (node (lf 1466539) (lf 1008905282778824756) (lf 1466539) (lf 1466539)) (node (lf 15101305045) (lf 9297978763947629002798) (lf 15101305045) (lf 15101305045)) (node (lf 9445872513899808129212) (lf 85222218039318) (lf 9445872513899808129212) (lf 9445872513899808129212)))) (node (node (node (lf 90169886736517) (lf 3227941) (lf 1130538758212337712) (lf 90169886736517)) (node (lf 90673421184014633310388236) (lf 900827139937992756) (lf 828759094365454384) (lf 90673421184014633310388236)) (node (lf 97926681079912863791333380) (lf 7896017197248293535772) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7449944167) (lf 9371864823832450269238) (lf 7449944167) (lf 7449944167))) (node (node (lf 10671480967) (lf 3424597) (lf 127553751547992) (lf 10671480967)) (node (lf 1466419) (lf 1135017070347386952) (lf 1071984262045827140) (lf 1466419)) (node (lf 100344827939109294114897932) (lf 9371729702649489375262) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 140203773452463) (lf 9298122895628379537484) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 118208171532435) (lf 1597475) (lf 891803990382395400) (lf 118208171532435)) (node (lf 9076653869361651925158) (lf 918820096091717660) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 999917328870719638) (lf 8264961094718503436332) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 16577880279) (lf 747682759690207244) (lf 16577880279) (lf 16577880279))) (node (node (lf 10773348927598900822020) (lf 864777994370547742) (lf 9445804900524521013262) (lf 10773348927598900822020)) (node (lf 8389107757) (lf 1008911879848591424) (lf 8389107757) (lf 8389107757)) (node (lf 6376054815) (lf 112161863598126) (lf 6376054815) (lf 6376054815)) (node (lf 9408965512754617893054) (lf 792723697592205339) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 13355901063) (lf 3408175) (lf 1130534360702631992) (lf 13355901063)) (node (lf 8707709974640019669132) (lf 1144013272338382900) (lf 9445624775231123537968) (lf 8707709974640019669132)) (node (lf 1646665) (lf 7896071240443822080028) (lf 1646665) (lf 1646665)) (node (lf 16040911015) (lf 8265042170506912530496) (lf 16040911015) (lf 16040911015))) (node (node (lf 10134659219) (lf 3490139) (lf 1071984265065775208) (lf 10134659219)) (node (lf 64324987412517) (lf 1144026466477916236) (lf 8781695123058330501190) (lf 64324987412517)) (node (lf 14027432137) (lf 105563719991326) (lf 14027432137) (lf 14027432137)) (node (lf 7315726385) (lf 9371954912317672259668) (lf 7315726385) (lf 7315726385))) (node (node (lf 1269787) (lf 112161126023244) (lf 1044936275599491080) (lf 1269787)) (node (lf 106115288719513) (lf 963857191877132318) (lf 106115288719513) (lf 106115288719513)) (node (lf 778323) (lf 9371846803936382615596) (lf 778323) (lf 778323)) (node (lf 17249001705) (lf 792718756098211854) (lf 17249001705) (lf 17249001705))) (node (node (lf 10847144912192639614982) (lf 1134996726899245086) (lf 82469278220310) (lf 10847144912192639614982)) (node (lf 4362592287) (lf 15033630816) (lf 4362592287) (lf 4362592287)) (node (lf 106390194929471084095537232) (lf 9371909855430677545006) (lf 106390194929471084095537232) (lf 106390194929471084095537232)) (node (lf 17249067201) (lf 1098968479434702884) (lf 17249067201) (lf 17249067201))))) (node (node (node (node (lf 1138821) (lf 3178761) (lf 1130534359494672422) (lf 1138821)) (node (lf 1044936280432230564) (lf 954857684640227372) (lf 90165859614756) (lf 1044936280432230564)) (node (lf 4362592313) (lf 6420241642551826022428) (lf 4362592313) (lf 4362592313)) (node (lf 1925351) (lf 9298077846437966217268) (lf 1925351) (lf 1925351))) (node (node (lf 42334217674763) (lf 3391803) (lf 138005084799044) (lf 42334217674763)) (node (lf 131404458762415) (lf 900827140743299136) (lf 8781541992974418231352) (lf 131404458762415)) (node (lf 57730333745161) (lf 138548935098396) (lf 57730333745161) (lf 57730333745161)) (node (lf 9224444023324234301610) (lf 9372081002112122585152) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 117110136316053) (lf 3457393) (lf 1099009161364930670) (lf 117110136316053)) (node (lf 9002857885867424759972) (lf 1008922875703066708) (lf 9076861061328427384936) (lf 9002857885867424759972)) (node (lf 102762974726248130400632900) (lf 9371900839435329765406) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 9224480056519836713138) (lf 101165472088072) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 4228112399) (lf 783715955829489692) (lf 1153030364848504840) (lf 4228112399)) (node (lf 516123) (lf 11678187566) (lf 516123) (lf 516123)) (node (lf 9224371956932425629850) (lf 7379508373079091216430) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 2072701) (lf 936833944576983060) (lf 2072701) (lf 2072701)))) (node (node (node (lf 1409359877) (lf 3440925) (lf 1130517867491098672) (lf 1409359877)) (node (lf 8633859947400709554314) (lf 11678277678) (lf 9445525690541763067942) (lf 8633859947400709554314)) (node (lf 565315) (lf 95667980976156) (lf 565315) (lf 565315)) (node (lf 7315693605) (lf 7896071254737473241142) (lf 7315693605) (lf 7315693605))) (node (node (lf 95118293049477) (lf 3162439) (lf 1107994370387132486) (lf 95118293049477)) (node (lf 4362477613) (lf 1135014321366990912) (lf 1153030364848504900) (lf 4362477613)) (node (lf 42336231399437) (lf 7822194193255813709854) (lf 42336231399437) (lf 42336231399437)) (node (lf 1135037413930598572) (lf 9298167929425630068808) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 10256777031044682629126) (lf 3441021) (lf 81369766199304) (lf 10256777031044682629126)) (node (lf 93696104730989123407855654) (lf 1144037459110920259) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 65427317907527) (lf 9371729710346070769708) (lf 65427317907527) (lf 65427317907527)) (node (lf 16443547861) (lf 130852286480392) (lf 16443547861) (lf 16443547861))) (node (node (lf 319523) (lf 1134996726765027356) (lf 1108015258624950280) (lf 319523)) (node (lf 2056363) (lf 918834389742878774) (lf 2056363) (lf 2056363)) (node (lf 14832804045) (lf 105564793733166) (lf 14832804045) (lf 14832804045)) (node (lf 115457138711704186634747998) (lf 936833944711200790) (lf 115457138711704186634747998) (lf 115457138711704186634747998)))) (node (node (node (lf 2617319431) (lf 3162407) (lf 138001057873976) (lf 2617319431)) (node (lf 97318390292621) (lf 12080930868) (lf 9076626843361478115376) (lf 97318390292621)) (node (lf 56630687899719) (lf 7084369465202851627036) (lf 56630687899719) (lf 56630687899719)) (node (lf 7986864231) (lf 138550679928886) (lf 7986864231) (lf 7986864231))) (node (node (lf 11879440525) (lf 3359063) (lf 130849266401307) (lf 11879440525)) (node (lf 12282405043) (lf 13690830915) (lf 1153052355081388100) (lf 12282405043)) (node (lf 1062970472298815690) (lf 98966650126366) (lf 1062970472298815690) (lf 1062970472298815690)) (node (lf 139654017663150) (lf 9372081008709192351820) (lf 139654017663150) (lf 139654017663150))) (node (node (lf 6715326495144419672198) (lf 86871619690526) (lf 1153012772662198280) (lf 6715326495144419672198)) (node (lf 9076653868811560468630) (lf 1008892088639291420) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 9076798001593970114710) (lf 7527136367765052981292) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 17114783927) (lf 936833944040112140) (lf 17114783927) (lf 17114783927))) (node (node (lf 15369347237) (lf 918823944785068062) (lf 6789194534027151147028) (lf 15369347237)) (node (lf 12953559197) (lf 13423018056) (lf 12953559197) (lf 12953559197)) (node (lf 15101321375) (lf 9298077843139431333934) (lf 15101321375) (lf 15101321375)) (node (lf 70927023841345) (lf 90170355908644) (lf 70927023841345) (lf 70927023841345)))) (node (node (node (lf 1188989884648439812) (lf 3244337) (lf 108856349327387) (lf 1188989884648439812)) (node (lf 26941189349391) (lf 900819991971561526) (lf 1071953475720118320) (lf 26941189349391)) (node (lf 40136939708425) (lf 7527172387765978988572) (lf 40136939708425) (lf 40136939708425)) (node (lf 9076870068535266164902) (lf 8265060184905422045248) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 14161207443) (lf 3490145) (lf 1108013062084804712) (lf 14161207443)) (node (lf 64324987297813) (lf 14228676692) (lf 1044949469739286608) (lf 64324987297813)) (node (lf 5839167571) (lf 7527172388865490616350) (lf 5839167571) (lf 5839167571)) (node (lf 7047094321) (lf 9372081019704308629600) (lf 7047094321) (lf 7047094321))) (node (node (lf 221195) (lf 116559172534356) (lf 108856349327368) (lf 221195)) (node (lf 12416639129) (lf 783720903363379244) (lf 12416639129) (lf 12416639129)) (node (lf 1007691) (lf 8265060173910305767468) (lf 1007691) (lf 1007691)) (node (lf 17248985273) (lf 891797947900542990) (lf 17248985273) (lf 17248985273))) (node (node (lf 12282290311) (lf 783720904101576748) (lf 9076861016248450646038) (lf 12282290311)) (node (lf 8523341879) (lf 1135023664531472468) (lf 8523341879) (lf 8523341879)) (node (lf 123709958095056) (lf 7379517383576880857140) (lf 123709958095056) (lf 123709958095056)) (node (lf 141304224555201) (lf 792724797103849499) (lf 141304224555201) (lf 141304224555201))))) (node (node (node (node (lf 1138823) (lf 3293449) (lf 1130538757541249062) (lf 1138823)) (node (lf 127555698294948) (lf 1008913530458210348) (lf 936838888352776228) (lf 127555698294948)) (node (lf 8657575993) (lf 7527046286976412385308) (lf 8657575993) (lf 8657575993)) (node (lf 1990891) (lf 123157382692916) (lf 1990891) (lf 1990891))) (node (node (lf 9887797121270128132100) (lf 3522875) (lf 140754333728836) (lf 9887797121270128132100)) (node (lf 131404458746023) (lf 12886237248) (lf 9076861034940148318264) (lf 131404458746023)) (node (lf 15570903238) (lf 9371900838335818137628) (lf 15570903238) (lf 15570903238)) (node (lf 8389501005) (lf 9371864833728054919240) (lf 8389501005) (lf 8389501005))) (node (node (lf 117110136283269) (lf 3277173) (lf 1153059509289091182) (lf 117110136283269)) (node (lf 9002857885867424645268) (lf 1144030864524427348) (lf 9076897092324469669996) (lf 9002857885867424645268)) (node (lf 134704470319253) (lf 9298167906335885885470) (lf 134704470319253) (lf 134704470319253)) (node (lf 68727329300533) (lf 108862053597192) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 999903581552459926) (lf 864780749122306076) (lf 1153035862406725640) (lf 999903581552459926)) (node (lf 1548467) (lf 1135002773810544686) (lf 1548467) (lf 1548467)) (node (lf 8389402717) (lf 9371756733043346669614) (lf 8389402717) (lf 8389402717)) (node (lf 114852675792889672658419772) (lf 1062934734143586324) (lf 114852675792889672658419772) (lf 114852675792889672658419772)))) (node (node (node (lf 4630618117) (lf 3359007) (lf 1130531061630828592) (lf 4630618117)) (node (lf 59926403964941) (lf 1008901980485607470) (lf 891803991590617126) (lf 59926403964941)) (node (lf 1630403) (lf 9297942725255005323292) (lf 1630403) (lf 1630403)) (node (lf 15906709733) (lf 109963377180726) (lf 15906709733) (lf 15906709733))) (node (node (lf 7527046286980775231620) (lf 3342663) (lf 114359611883600) (lf 7527046286980775231620)) (node (lf 11879702701) (lf 918844280247222339) (lf 1153035862406725700) (lf 11879702701)) (node (lf 44535388872717) (lf 6715398556030482104350) (lf 44535388872717) (lf 44535388872717)) (node (lf 1135037413527748780) (lf 117661435084876) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 118207768879251) (lf 3359103) (lf 792723697592205320) (lf 118207768879251)) (node (lf 105015777091751) (lf 1144052856904466556) (lf 105015777091751) (lf 105015777091751)) (node (lf 103367511432038939215151126) (lf 98967589650476) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 9298262528114529304756) (lf 135250333057032) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 1368227) (lf 774708756708950046) (lf 9445525676248111906828) (lf 1368227)) (node (lf 4362575925) (lf 1008906382290452534) (lf 4362575925) (lf 4362575925)) (node (lf 14832738461) (lf 9298023799943902789678) (lf 14832738461) (lf 14832738461)) (node (lf 115457101795695841518534718) (lf 1130531059885998102) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))) (node (node (node (lf 4764852231) (lf 3309863) (lf 101165472350264) (lf 4764852231)) (node (lf 130304007577765) (lf 954862082686738484) (lf 1044931877553078320) (lf 130304007577765)) (node (lf 12027736542807803314182) (lf 7896026204447548293148) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 7986798631) (lf 9298122883533751631926) (lf 7986798631) (lf 7986798631))) (node (node (lf 11812323468) (lf 3178841) (lf 138005084799064) (lf 11812323468)) (node (lf 16308953267) (lf 963882476215304259) (lf 8707800060372300988486) (lf 16308953267)) (node (lf 1062970472097464460) (lf 9297969747952281223198) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 8657952877) (lf 123159664394326) (lf 8657952877) (lf 8657952877))) (node (node (lf 7896026205551489900678) (lf 98966986489908) (lf 936845484885409800) (lf 7896026205551489900678)) (node (lf 171527639580724) (lf 783713206781984798) (lf 171527639580724) (lf 171527639580724)) (node (lf 53332287332425) (lf 8265006130714777223212) (lf 53332287332425) (lf 53332287332425)) (node (lf 140204310421719) (lf 1062934733606715404) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 99517413499013) (lf 13087522846) (lf 9076861015148939018260) (lf 99517413499013)) (node (lf 16980091061) (lf 1144024266716463176) (lf 16980091061) (lf 16980091061)) (node (lf 1144037465621446814) (lf 138550143057966) (lf 1144037465621446814) (lf 1144037465621446814)) (node (lf 8658067553) (lf 1130517866685792292) (lf 8658067553) (lf 8658067553)))) (node (node (node (lf 145140366778372) (lf 3424565) (lf 114359611818052) (lf 145140366778372)) (node (lf 61026184060943) (lf 918834384642531382) (lf 9003074054247129382960) (lf 61026184060943)) (node (lf 57730333745223) (lf 8265042150715703230492) (lf 57730333745223) (lf 57730333745223)) (node (lf 1908965) (lf 117660629778496) (lf 1908965) (lf 1908965))) (node (node (lf 46732801187861) (lf 3195235) (lf 1071986461069115419) (lf 46732801187861)) (node (lf 93091568025196665124454420) (lf 15033720928) (lf 9076861048134287851600) (lf 93091568025196665124454420)) (node (lf 16309215443) (lf 7896125284738862252062) (lf 16309215443) (lf 16309215443)) (node (lf 13577299093589848621104) (lf 85221680726024) (lf 13577299093589848621104) (lf 13577299093589848621104))) (node (node (lf 1269899) (lf 117657945423939) (lf 129749620391944) (lf 1269899)) (node (lf 12416622745) (lf 900814493675225132) (lf 12416622745) (lf 12416622745)) (node (lf 1810635) (lf 117659287601196) (lf 1810635) (lf 1810635)) (node (lf 1153056760913526968) (lf 1130531059349127182) (lf 1153056760913526968) (lf 1153056760913526968))) (node (node (lf 8486322024707295297670) (lf 810742495423397932) (lf 6789194542823244169252) (lf 8486322024707295297670)) (node (lf 12953575607) (lf 1135030261601239136) (lf 12953575607) (lf 12953575607)) (node (lf 140752589652176) (lf 105565196386356) (lf 140752589652176) (lf 140752589652176)) (node (lf 3187075) (lf 91269867536422) (lf 3187075) (lf 3187075))))) (node (node (node (node (lf 1204363) (lf 3162383) (lf 828759098861748272) (lf 1204363)) (node (lf 7181017131) (lf 1144008871808360492) (lf 9002947946860493013028) (lf 7181017131)) (node (lf 141300197695665) (lf 8264916049926136627228) (lf 141300197695665) (lf 141300197695665)) (node (lf 1990819) (lf 9371900851529957670964) (lf 1990819) (lf 1990819))) (node (node (lf 95118293049483) (lf 3473729) (lf 1044943975603830854) (lf 95118293049483)) (node (lf 8781442908838841073806) (lf 954870336271843392) (lf 9445831945212029468728) (lf 8781442908838841073806)) (node (lf 12175328511995280900106) (lf 9298167905236374257692) (lf 12175328511995280900106) (lf 12175328511995280900106)) (node (lf 139104127639757) (lf 138551887888456) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 7822230218758660702340) (lf 3277175) (lf 1153059509691744372) (lf 7822230218758660702340)) (node (lf 65424767508531) (lf 1008923977362178134) (lf 9445840982098098176110) (lf 65424767508531)) (node (lf 134154714497172) (lf 6715398563727063498796) (lf 134154714497172) (lf 134154714497172)) (node (lf 13724904574675183108148) (lf 5905801224) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 6509813789) (lf 900827138327379996) (lf 134148203937800) (lf 6509813789)) (node (lf 1564851) (lf 918833290231250996) (lf 1564851) (lf 1564851)) (node (lf 6241820701) (lf 100067235512366) (lf 6241820701) (lf 6241820701)) (node (lf 141304224719085) (lf 1153059503249293332) (lf 141304224719085) (lf 141304224719085)))) (node (node (node (lf 78582687194285503361908741) (lf 3244321) (lf 1071953478740197424) (lf 78582687194285503361908741)) (node (lf 33538124849165) (lf 819754099167117364) (lf 9445795906519405789222) (lf 33538124849165)) (node (lf 46734143692805) (lf 7379508363183486566428) (lf 46734143692805) (lf 46734143692805)) (node (lf 15906676901) (lf 112162400469046) (lf 15906676901) (lf 15906676901))) (node (node (lf 9961448981879698046982) (lf 3457357) (lf 1130533262801600592) (lf 9961448981879698046982)) (node (lf 12953460909) (lf 13423370312) (lf 134148203937860) (lf 12953460909)) (node (lf 100344237589254090412032012) (lf 7822203200455068467230) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 8523735143) (lf 7896161338824648720460) (lf 8523735143) (lf 8523735143))) (node (node (lf 100615582834823) (lf 3473791) (lf 90165859352584) (lf 100615582834823)) (node (lf 135801968418967) (lf 810733705034629148) (lf 135801968418967) (lf 135801968418967)) (node (lf 135804116164759) (lf 7084369473998944649260) (lf 135804116164759) (lf 135804116164759)) (node (lf 13798732086116386390102) (lf 698139315498287116) (lf 13798732086116386390102) (lf 13798732086116386390102))) (node (node (lf 29140078338053) (lf 810737553727979550) (lf 1152999578522910734) (lf 29140078338053)) (node (lf 4094074925) (lf 918839887301017664) (lf 4094074925) (lf 4094074925)) (node (lf 6510338135) (lf 7822320302841473335342) (lf 6510338135) (lf 6510338135)) (node (lf 9445881521099734106334) (lf 1130538756467507222) (lf 9445881521099734106334) (lf 9445881521099734106334)))) (node (node (node (lf 10134610055) (lf 3440941) (lf 1062950677531951160) (lf 10134610055)) (node (lf 6936768500368374268044) (lf 1008905279020490804) (lf 891809489148756016) (lf 6936768500368374268044)) (node (lf 963880284776317062) (lf 7379562406379015110684) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 15638257863) (lf 9372080996614564446262) (lf 15638257863) (lf 15638257863))) (node (node (lf 13960085644) (lf 3359067) (lf 140746079297624) (lf 13960085644)) (node (lf 31339638579237) (lf 1008918479804039244) (lf 1071965570348023878) (lf 31339638579237)) (node (lf 5436448841) (lf 7822239229252087496734) (lf 5436448841) (lf 5436448841)) (node (lf 7449944113) (lf 139653010145376) (lf 7449944113) (lf 7449944113))) (node (node (lf 10268885140) (lf 105564056256576) (lf 1153018270220419080) (lf 10268885140)) (node (lf 12416639157) (lf 900806797093830686) (lf 12416639157) (lf 12416639157)) (node (lf 778333) (lf 109962706092076) (lf 778333) (lf 778333)) (node (lf 9372058511608756486326) (lf 1153059502712422412) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 30239724199943) (lf 963859941058854942) (lf 7674584207470803320854) (lf 30239724199943)) (node (lf 9298023808193998979228) (lf 1135019266484961356) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 6510321753) (lf 9298113871936450363438) (lf 6510321753) (lf 6510321753)) (node (lf 17249067261) (lf 1130531060825522212) (lf 17249067261) (lf 17249067261)))) (node (node (node (lf 9597722763) (lf 3408183) (lf 16845045828) (lf 9597722763)) (node (lf 91276186993368266130636814) (lf 954863182198366262) (lf 9445804919216218685488) (lf 91276186993368266130636814)) (node (lf 57729796874309) (lf 7822338307344378200092) (lf 57729796874309) (lf 57729796874309)) (node (lf 7315742795) (lf 7896161332227578953792) (lf 7315742795) (lf 7315742795))) (node (node (lf 117108257235091) (lf 3211625) (lf 1130537662727225452) (lf 117108257235091)) (node (lf 134702322573461) (lf 16912769148) (lf 1153049056546455640) (lf 134702322573461)) (node (lf 48933972369477) (lf 116558836432926) (lf 48933972369477) (lf 48933972369477)) (node (lf 7986913395) (lf 85222217662472) (lf 7986913395) (lf 7986913395))) (node (node (lf 121506572181645) (lf 138548666662979) (lf 140746078846984) (lf 121506572181645)) (node (lf 1581241) (lf 963864888458526764) (lf 1581241) (lf 1581241)) (node (lf 1827019) (lf 7896161321232462676012) (lf 1827019) (lf 1827019)) (node (lf 140753864818872) (lf 1153059502846640142) (lf 140753864818872) (lf 140753864818872))) (node (node (lf 12416589991) (lf 864785690951942188) (lf 792723700276658212) (lf 12416589991)) (node (lf 12819292335) (lf 6641539521041959993372) (lf 12819292335) (lf 12819292335)) (node (lf 942183) (lf 9371810779537410097204) (lf 942183) (lf 942183)) (node (lf 3293443) (lf 936839992360697894) (lf 3293443) (lf 3293443)))))))
set_option maxRecDepth 524288 in
private def p39406 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1522a51c50908915286026949f826200140395495865a5252a4ec6550a621162a4dd47f00a20d364818073069723a440b412f86960e7c1a6405380a606340975495835e5252429c853104324744105499835e0794a4bd43900e55256326805903cd524e21b845c81c706bc071832303ce04c442a94919212209a18bc06308c10c4e18b83970625523e2e585eea91b04f42e98548a91704242d9851ca9130ef41db83b91a75055e2bc857308061f0a0a9c1570032054aa43c74f27d952160738118a69b169c2f746b7803e02849a646b38d6e181c359548384925206498886192222182a3fc64b0ce551f610d828483330e6c1ca85cf033151ee1ff8344a8f3039c0a8533d850a1e0c99e546f9132241242ed46f10b951de339947591fa24944578456838b06b401a8241038951ce073811ea8e30b24a12c393284a24a2a37c92d12754d8e0b993630b1d517e081945ea8db06dca35c66b03ed51a63f885f4898f0fe4263546786fe10a22fbc2bf084d17d62fb85730be951964a188978726229444b54638662518649e888192462202a2fc5b32641061e0b88186a8bb0dfc210545b8f760fe436554598b9e17baa2bc4f30e1d51564938914a8a71ee4364545183720894014544f88ae5136a168074a8970144a185449864a079aa23c3f90841511600d8620a887196422bc43108ad1c86218805d08b1072631981c90e42510642489179212245aa1fc39b075a097aa1ec1b70cce1882a1dc1e728731b44407543780e221164229435924e2042437c91d10dd50ce36888fca86310c422b942f80e250b64578925101d50ae111829aa853143ca13c92f118f248c46353358f024cd2385c6210f161c2c2c7542592722232a11c3e5083550861de8796a83f165c3ca4447885e111aa0ec43108a5506e49288aea83315ec2c684d0a82f06b40e247978f021e5aa0ac29b0d991e563c087948e0f1e2c3835413885e18a423f8446a8231b3411183b28e0f1c1c2c7540f8c52120c339540d86ae213c4928882a817175420487c4a68710049a154098b5e1342a03c7890ba21d743e1540587fa1e243a287e70f85500e1e3869d0f35065e0b98196898f088c15a82a0898313042b084c6a803164c2ab85e6a7ff1e1c2d8872b0f514ff62d0869726691fee1fe87c48f4f1e9c74687cb1d151e9e3e987d91ddd10ae2da87a682471e1c3d287a70e0a18f4310411d823a0044091442988560e5421447f980161fec3fc53fb8d16129a9fac06727e94fe63c487450f8615f438753f7a65a23aa9bbc2b526ed4fd621b85430cd211929f9c4070f8d4fc603b855927a620529f7c62b03894fb620187c0a7ab1d0c2fd86728013002400093d4a7d70b5c1d953e9886e124432f8462a7cf0b3c1a348dba7be22123fec7fd11b615629f2c0e702a91f1e3c487c69113242444453e389e2163a9f0c22304bd3df67be8f7b0b1d22ae47488aaa7bf249c42253dd8a4a15629edc49127b3197c9e753d781d20eca426c0450616047a400c8011099022e0bb808aa7ab18a4339938b08914f4e48488daa7a310dc22f53cf886e11829e6c665279719b414e53bf886e4efa17ec2fd0c821c2439b53c9839a00a29e3c39905414f1600f814ea7871a1436453c18f1207dc333866b0f8d4efe3368460a77b06dc0fb44e589ca17ba9ddc3d903094ee6089810300514ede07f810d005106162d98184a76b16bc28d53b3820a00a29d8c43708c94ebe1be93ad879a0afc21053ab886e4ea63368464a72f05c49cb53a7836e19b40fb53a58fca1f9c3ef8e8a915322a440dc91d10354e561e8842690f705c49ca480d901a21ea9d1c7870f4d4e8649388a6919f24e4467539f905a23b29cec92d10b94e6e99888eca733233c49c892891ab23c446a4805900a234a9c4c17127114e5e2db9395879e061a9c9c8ab11d2212a9c8c67909354e3e453892711b102d62db80b4a71b04f40b153898b724e223e0c7890f814e2e453892711fd4e261ee8186a70f24ac9c2c6850d5d4e0e15c9374a703243c37c537f90ee248c497537d8cc61b229bdc223053924de30886170d9124ae30286070d91200e49586991006243437e490f926e24e448548099012243a9abc3c526ad4de69968928a6ef0f34210537586fa1082994c37326514dce0588186a6e306e40dd83b2a6df088c132536d8f0e0f6c35587a8a68b1e049a2534987c64d22416c92d10594dae9a8841aa6d30f4c11182b303964d9c2668260a6cf072c1e9825ea6cb0ef41dc8d64a6c703bc0cb5361913a21d64968874a6bf10e421d858ea6bb13bc29b5333a6661bf29adc4370cca019c23053598d3209229abc5a50d321e6a9aac3bd077631e29a9c22307a60eca9a8d33111394d3e1ea810726414d360c3818307aa047a9a5c28507220cc29a4c2c906614d1e1b58162a68b16943cc534382e604ec0cb534190861b46492884e8d9f1b3c30786d091eb250c20d88a3901a228a3fbc7f711ea180a99ed33d0f694cfe1b5813f02c54cf649f8869922221a2432c93910c94cee0738028a67305cc0cc533789e2147299ac6f90f364cce4869331925a24aa41bc939106d4cbe4a0883b91e220ea996c939126d4cae1b8932987961082993c3d304c14c9630188fd124a23d2991c9371272226a05ac171016a0f640c3480b901620ca0c2c17102120612990c1710309) (ReplayFast.packedGroup 6 0x51bea8a9517242e44f419e946f23961c6c024806700ca484ca5991f2a8df545c90d91fd227a11543b281ff243e47cc313864d009e19cca379510aa2b477c89e95172a2a47cc03a84550c9a206440b889911d2241442b8673292a189c9108765243d542e218950a869b00cc1a6940eaa331c1c2c780ef09f5545e22a86712a2a084a193c52b064d545641493ab80d24eaaa84c0eb0b1d20a689e921300a2542403a4327864e4ea444c8828a75319249d44449885e1122a89d21b03fe47f2a87c1af03cd539e0d7864d29cd53160d7943b04fa5312a84c4552963192ca58546b8cc63f5a9eac065036e0d0ca3553a9920a24849ea4829903220a4a50521baa1244f490b93a908aa0a9c338921b042153c644c881900e9486e22a848f00ea115424788191132241490d92210c9219cc31386ed2a1d486e29294f1242619b490d54f188aa123c218864b00a253c422c54ffa81e48329d4d4ff086e11541538671042201a49d45511805e01caa87d21f24471dbc911550d8ce2085aa7fc455227a485c1538671242608440288455091e53c4a5f94ff2441542e2948458aa13115433882a7042d52a60d794a891a715c4469892311c5541e32694c6aa0b020c2c7550380c64ec2a80c62728fd53fe335921b88aa1b9c37686df2436488c90e94fd8d0a514aa7dc6870b1d53e6342879f0d5951bea378818a9e3115423d94e28a8350e4036453d8a8214f2a4fc65f289b119c9e75219886e019c2a1846281c701640714455a27a115490b84852419249e0278657124d118621b806908c122be176888d864a5034a24481f924a207a427c01f0199209e42789251106229a22ec939111a0e4a22ad21908aa0124413806900ce47cc8ef913d08ba1dac3b892172442487c19686570a561bfc3a1891f1242242444c88151052527a22ec06923e606bc89e806723be01249048323115e019c03491f3227a482402491df003a532c32b92210ca6487413586cf0e9a19e432f845c91af19dc31048af80ea50e40f14827a43211544139213227a1dcc3b5921724464884a6b8527115e249446b944ca98f06bca634827904e47cc9099217227a0124a594827a4120124032806123be46f490992170a5244f441392210ece488ca7c800500a6179441494f10ab553e6294806f1032226446e944ca9ef18dc03b54f58c2e1b32413c327104d53ce19194cc88ab115489e4927a8921bfc3a1892710b1148e3aa812e8a3f147c2ba8522a9e3226446e54ef8eaa152a458c4571043030441088b0a9db16cc0c154eb8c0e1b32a74c5850afe1512412c925104917f62fe85f929cf0c8c0f353e580a24f940395449835e5122a70c6130c2a00a2a6fc431065a5274a6694b9a97222d229ec53d0b1d50ee328845688ab4864a1d8454a89b17942ad543b8bfa17e4a709221289a47cca1d92090ee2537aa1dc04f064a50eaa68c84f124a203c03a544da9c25134909921700ea206444c88dd12425342a72c14302c5534691084370cc217ec2fc867908c65344292921f0ab61cfc3b687d124455136a70944ca9c750b403a54e18ec6537e90f86312419537634294db8d9253663a28620a9af0144a5f48278caa209a493c899124123de49388f70c05246e492891aa9ab50d4037482780a210c42948459115e22cc4928909101e209ca4f54c3803e02da22ad21929861152a68c43708c653549ee54c3a42e01d440c889911ba197c21b867908c614942ac855b29aa487c3b685e5244553060d7804f2893195ca2440778d0a1ac203ac075000201da9f8c42f0066112222ad21300a211548f9807527cb206444c88b728853f5e34286cc8e37056c9f244558e364864a6b8661036e484c02886371fae485c03a8819102e226447488b710e652fc91087670ec6488c22a81f7040219e413591fd082a0ac411886e1243a1a1435886af0b6a1e941e894c288ab52fc91084310686477c2948454922b023406f48a788260d6238dd2192436530490b93f123e6013c453920900ea204449389150ee61dac3b892232442487c37f871a914f013c90b80751022205c49388e9114e245442b94d9064a534491054d9835e079c2ff865724421d9c3b19223243e1c6e3c894d50e35535e1019208a7e3486c90b865f086e08048fe867908c614949f8803324194fc69f886e924461db490f94d58a0e4832a69c22b076550d6a1a88a682fb05f409054d18ec6487c90694cf80661532a60d4c1243153360d7865903cd532e0d78323287750ec03a54c784e60792a60d4c10ed6531aa64c26b0199531e909944da42e0144910944d297d531645a94b903c95306909921b298247cc32c81af242e014421880751032205c44c88e9116e215ca5f845903ce07949108525063209aca6291fd04ea4874a5787b90dd2488aa62d209058a1d9c33c94c3a446485c2fa85e5082e399aa60c661036e485c909805100ea206444c88b711ba52fc91094c123be0d0c0fb820123fa037436c8299243953069099217297e4884294855b0bca1d9c91154bf886219542938458a97b1024a5dc5d5032d09664818672849f096412783b2a97323a442b54b78afe133aa5ac6250ce552ce32c8479289d52c640c8899116e115aa57c6630ebe185c36954ad8ce652aea0d88fca95309d40f2454d885e18c428384488a97152c2be854ca94f01a49df54a589e2)) (q (ReplayFast.packedGroup 6 0x8e4a0b556d80760ba40e3556b80b20c8ca87547780ba1934314846d28ed55a64638570aacf104c1ad5561807a11b4ab081c6aacb15cc2a45563826e03c2ab0d3df11fe51faaafc57d0bdd557626d92cb037a49e48dd826309a608e425b8b78aab700f431a955105d255664568801038d555e20981a8aaab08e4aa4555391120d6aaa8c5090891553e27e811eaa9b4de43da554b8a5211c422c55498c6a505c9c98448aa8f0f34210954587420992459d4650f611ff63fe88b2aa8708049875541864609a2a9fc10707aa16dc99051df807a11240e384fd23bd21fe408880f27be1b440e3941703ca543c1df82e504360fac3fa887f06611366027951089a7134c2bb84d8a6b3196402e827526b154b601d952ca8f30a6433393bca41b039c9069478a8eb192ca3a550b80b6542aa9ec7230c41094e1b384208103094c3448080aa772184403482180ae502c13b8820aa730b3c186553784561882a9ac60f0d590206040822eaa671d9c2fa553187f6109aa97c65b1fad22a63168079006e08f404b88a9088d54b62848444a9ff52fc29394feaa5716ac3d055298732061a19ac33502a9539e02c94e6aa4f19949d85525a8364e9aa91c4092a43175499c551f8c5219caa8ec31903cd546e9d088ff281d54663138672a82700dca0955178c621122a8ad1ff0a56481aa89c18d16b5541e1e79320aa030fec0c954ff91664f4c2ad549b8646526aa79c2d101e153b62fc8446a9bf146c2c284d0a9af16a426894cd8afe17baa62c19d1cc152e62e78194833717540cd54b38946022a7eacfd31faa163aa56c4b7088d528e02a9506a93b19340f2549ba74e52e49fd5413896e504a9acd359274d51be1ff8346a8af0264014544392764cc447054038b9e4ce29fec7f108514fbe32d93c2903b210440e53c18fca17d29b9c27d10a7030442981e4a6b322dc42c81e4a6af2f1c5b4819d169d4d263b6842888c719b423151fd8cbe118a49cd35f2a3124b60279498924f11eca4d41c9835a0722492c78127f9231632688c492471944a62488d809e223248fc1b7278124761e39358922311dca8049098096541a483c325124d22be02788ae91f7013ca6345fd80b217f247cc05d29bd23c6218949c91df0174a7948e9835a4fba473c781280523962db93728f3b1e043ce41c3835a070a0e3c1ad038d05ee0b4817a888b10bc222444b885e112a471c353269106460b5819083c706bc0f14459886211620f2c1af03c91ec63c187b08f6f1e0c3db47b38f061eca3d7c7830f5d23863c093568f331e043cc479b8f021e6a3dac7830f69229624191fc906b229441a488f91e2223a465c8f111dd230647888ca913323c446048199132206224fc8e9093d1ffe47487fe916b23a445a403f922200fa45fc911117d039649180e490ef248c43b4823925a208a3fac92d0fe91a0e49c8682912324e4448487d927221f246fc909123d21064848840907f247441f400b924a002a341c9070d05180e47d8602917323e4301457191c615c2449c8e50ae1224646f8570911f239c2b8482391c215c224fc8b9093d0e4e4488392900f224c1c947f5911e0e4a072c82301c900fe403803e80171fd400547ff8ffe002aa1dc6170d5d50ce0b894eca817015ca1d54078b5a51629fdc05d29994fce23c94d6862f10dc18b53a98f16515a0e2c62f03894e9e02e9442a6ef10e49fd442b8f0e10aa9b6c3f926ed1fee3c487fa81e305d4078470f8f161c3a117c1b9045d1efe3c487be8f871e243e147c58f121f12253c439094d06060b88180830705c40c1418982e206220edc1b503b51a3e3c6868e8f4b1e1c3d247a38f0e1e8a3d0c7870f41118e21b846285b706ec16d44fb887613ea0cac1730329066e0b9819a832705cc0c947a98f0e1ea29a2c3c9268948663349218a447100ca0352218f12502a90fc069274d48762da936ca4370e9c1d0834688a7192c21894ad08a5485e0998028a41b030c014513d890644f2414c72b0fe509a631481e78c9a06bc41481e684c7098c1cc8268864f120c193445f886e149422f520980f203028fec03b064d47ce33293ce912b1a14356483390660e4c4788894a3bf0b7408f48599132216239fc5750a8917ee2fd873ea39717449f951bd8d0a188289ec03b281e4e2c19348c5a89220a6a1986728d6f18a4325947688ab16dc35b41f7a27a11540fb848f242d1196476834d925a23120fbd13d03ee47cc027913d242e07dc8f984550c9a0d320fbd51303ed0c9e2178629294507de2328525243647f489e845510520c9c024804f009a012c8f991df237a06dc3368543051648840fb831929e24ea2193c829242e44f422a8465064e150c910864906990c9e41484550ce20c9c0348212864f119422a9217241220a489e91df064e48848e58669243647f490686470c9a48748f9828d03ee1d74367520d88aa0d361a6920ca427240c40bc8e9102e01d28e5c4550ce224160db821288cb485c90d91fd227a1154a8b951528de488432484652396019c0ff871b23e60c640d7804f03ce216444c890529fd472e22a946f2442192490b913d24260144a5f88b511d2240ca7f4465aa2e486c8fe913d03fe47cc0279515227a485ca379221239652cc9098067086e115432495172a22206444c89050ce6189c90f84650cca487436d9222a9670144a5f942d2a21) (q (ReplayFast.packedGroup 6 0x4c5c1c99579052e1eecaa181a9034e105c0c5931b051e0c64134876d261d550e26c81792b3a0482147d3150352555c20b927926360a3caa147bba35e4b2c0199573238a012c03888112742153498b880f0da2014c91e93150bca4c6c3dd86cf04d61db4a4e930eab3f4c5c2a69304aaf30e4cab991af238a012c965803300e220449ef84d905ba55e2aced1af259600ccab991c5009601c440893a1088e4f7c26c80450082489c8dd8093282d565e94b9573235e471402592cb006601c440786d100a648f4162927901ba09cca5188a7261d0e4eab991af238a012c965803300e2203c3688053247a17e431a8629298e489c987820724f103961c980e50ff155e60e3830b244d55ceacf91ae84f718ac018864d0096204440793df0da223a40e38909293a543c16483bf04f209eca7ac45d10b60922308c61129e913668d791c50096475c017806d10224e8426c85f9260a4b2ca58c02f090a554226cc053247a46bc26c929723ae00bc8e2804b00da203c36894c724f255cc987881127be081c913958d262e52c4abbc76d082e4c6aab9d2cb235e475c01791c5009601b41a589032985550e3dd840aa987121ca8f54b1902a2224174835a914f014c91e91af238a012c0f281e30cb20c8c97591ef0922564a26cd1af23ae229c98794b124f2014c91e9305091e1364326834b120619cc3158205244d52c6029923d235e00bc8e2804b0a82528a8efc34b00d9229e8d78209244e00bc8e2804b2aee209631982ef00da21140e342938c6a477a0e0c5d32671014e9658053261e46bc8e2804b03824c5c14991af006655cc40893df2b1a565a0e0c053261e4714aa192790ee24a5c0fe9227114e46bc01991c50096550c93c8053261e5674037881127be07f491386352ade46ec029930f038218d4acb41c185ba46bc01991c50096014c987959d00de204c41f881127be4e84224844709fa12a4982955123ae01040fe9227282e08c40e094c302410a5e8d7803309fa55e422441c1aa8649e4029930f038247bc8e28179031a0694209829384064a5a0e0c053261e46bc8e2954324f24c54333804b220e440c0328203252e20949de81fd04d60a5c1499227006201b4408881327424f7c437958d262e229c16e82e923ae039c98284130562070411c91bb2596121422484fd02fa0ecc384c70905b5229e8d78031009601b440893df2b1a4c5c40a88890eda4c6c426c41506b5209618c91af2a8649e4029930f238a012c965803300da20544448203114e4a5a230c8151112229a0bec04102f9038698a866708c246ba029d1af2a8649e48e293150cce012ca5892eb00d25134965803300e2204440793a127be20949d88525260a0c9c2a691d7262e56ec42680e101ce014c8f7484d8c5246bc019844909fa213491395b723be01048dd55bba38a46bcaa194b125d601a498a8667289a012c965803300e220449d093b1260a0c9c8eb854d262e10dc33881b72b7647bc09b815b042e035c0228641061600a404d81daab7704940b192cb262a199ca5892eb00d251348d78033238a012caa1927900e220449d093050dda4c6c2a6876f262d56e64688532a96346bc8e2804b08f652c49b955b78c5655baadac3f7265156be0419376845f1a341175543aa864c5433391c5235e56bcada846188ce11ec23092eaab6b46bc02581f9244e56ce0188070ab6300cc03955afab5e07e491355afa62a199c31595ad25d601a4a269315051a46bc333862b006220449ef81c705ba07fc94b958d262e56b4975921f00d22054911d3d30ab34c549d886cd0d9e149430b860724464c142ac84fd0fbe1cdaad6c34b120646bc23d947eab5300b40258070a62b4c1498a95a926e701d48d75315a5960d2c481931526e64c3c323940eab57203ca0d950b260956a68d79373261e123c98255a784b201caad2c4a9088d09661a58258ab4756648d755918c6a55429b9d1af2b224bacac293152b224bac9b992792b464d6491e55a3a62a56449758651235e07f4913803128955686019944aab3722fc449559783fa489aa54c653295156469b99279262a565cabe9590ab2f4dcc93c9315235e4714acb92972b361b44aca82032479566eacb92972b3646bc025880f00d9567eabc92caab3b55e48d7559ba35e00c41049226ab2f46bcacb959980664b2aacbd1af26e649e498a804b2ae6204440793df0da2565491e86e103fa4c6c913876d2b1a4c5aacac65311f55636175958cab231b8c97b55818eda4c6aab9c06d235d4dce98a95832b0246ec100923d0ca655ccac891c500f24dcaac9c06727b156468d7959125d655f497b848b260956468d7958588f24c12ab9d315040248f48d79581237600b4ac1957325ee55ec8e2957d2b0a4baaac7c4a92b1718d42235585a62a194ca18d431235d55f632f9574aaf7194c016957aaae74c54100923d0ca6081c91391af2b0246ec016958b2afa55ccac2558d8c66071aac5c467235e56048dd802d2b0601c440893a1259652b631a94acab1312843475587859e0d22ac2d2eb238a197c18b48db91b60d5aac1d1af009e080491e5581a62a080491e8653235e013c10392272b02079413e80cf238956068d780310a8155fe3199576aafb194c027957b84fa5262abcc485260955de3b89316aaeb124418b557380a200b4a185571809650bca05556f806a) (ReplayFast.packedGroup 6 0x4e043da4bbd87ee0da42104b5f968a2ef40ce8b5eab7b173c9a14e67833e067473355bb8f961a6447095b7a9020912ad6c869050155ce3c1873d059255caad5c3f706d21092ad1c3d12ab94c562029314ab3f19a4a49559d837a097a9bfd37f05e9566e1d38260ab3302340bd5597a6f24d12ac2c1152641560e9bc8798ab031cb43d2557f911e2502abcc8c70a1d48f6049923caaef1cac3d25573a8ca1edaaaec2bd07f2109aaabc3f90541550e39e87b2aa4b1fc498255178afa1462a18c2c908b950b62e585f0a47b10f499d923d09814dceacd84bca6770efc2cd8093262f03dc0bd53158196500a982c5a70be14bae1be82c508514b2e16287f128cd4a5e9bc87b2a4f3032c150523d917e20c2913c8d51281488e44c8932a3df02a40c351e184be475e11386aca38b185c35651bb87ea06443d981250e720d228d7c1e9053544ce2d6887aa26316b40c3510580ce4f42880c3f706ce109246dc8db2202017402d9130a203236c8a380592265236e026804f00a2478243fc04f08f21964039942d08b1156631a956e8a2f563417588da8727012c036423f902e55b20bfc03d2b1a4e4c2a640e58aea145c49c40e1808204840b8817f0b1d014e98a805301c2488c27f92eb047e196491e8201040649e41c980e4847f55ccad1931500a6488c27f92eb047e50c2072c053235e08fcab995a3220203948f7887f24f211848dd807f037a4c5410680610ab121fe98a8053244613fc97580e10402082c43f923d252e203c36888ee87274c54029922309fe4bac43f880f0da24c1440893df27420e4c8eb80e700be4404ab980e5037a568c11f91af054e11848dd807f00820334965829302b604ec98d820ca203039431a92ca90ff55cc9b9439381ca568c98a8053244613fc975823f01c246bc88091052ae6471494b8203247a19641c9922710fe01ca913d1c5252e0394abf80e087274c54029922309fe4bac07091c5252e080c91e86592ae6568c11f8393235d4716ab980e52b4608fc07091af05d201cc408881527be2224ac693172aee0d6a072d31500a6488c27f92eb235e56140709227262a014c91184ff25d607f491e95a3047e03948e2530f80be4cea982c23f00a64c541358299247a4bde32c81e4a44719e4070455985324c6c36780cd080652ea230d4372add08fe98a80e10cb6014c8d78049009a013c028958323de48f4975829903fa487c27f8491244e4ec488392f7028601fcaae40e180a64c548d7930f047e489c2ac804f00a248f497581fb053207e4070921f252e49e418c846100e9156691192eb261e4c54332805300c651348d7855923ae4b2c1939304aa2703a416d4559a61e488c97593150cca014c031944d235e4c1496580330c5201cc408881506964e849e989030a9a4c5c11f922706164c3c98a866500a6018ca2686730c9a48f414c8559243d488e8d79599244551e623d9212a6370184a3c5223a61e192c8d7847b2861213e02f884f02b1471603891ae914f18ac0188811101e4f7c36888e9038e52741df821b114d08fe987823f25d646bc23d80750c5656b219bc031286e56da11fc1bd00a64c543328063276208fc8dd807f019e085c10894790532441c19b80cd0ba6065a883d47905320534066423fa61e4c54332805300c651348d78031037a08fc15395b7042e0844425947906960ce4038804d23dd08fe98a866500a6018ca2691af047e205e40b884a8523013c038423fa62a014c93c930f0cca018ca26862b235e00c40e382dd047e48f40ff92972b1a4c5c148881500e90a46029931500c651e41488665289a488a11fd30f235e00c44748233047e18ac0e3931500a602e435c9101220a013ca4b88a78c9a013ca4e950f05920fac403c28510d2201a27fc06323e5136601994d50a990c9e0179511286a0c9a1c9d5ab00e50c8602180de852f1434a8b42698066249a072d525101d02ee326867280a755cc8d791c500964b2c01980710696240c02980bb2a3e4c3a05dd1af238a012cab992cb006601c405d881127420392029c0bb2ae646bc8e2804b259600cc03888112742014c91e864d261e03968d780330ee2567a05dc05301760c64134812e8177136498d80e7024a4a5cab991af238a012c965803300e220449d08053247a4c142a69317072655e414b954304d20c8418d80bb2ae646bc8e2804b259600cc0388813107e20449d0854d262e0e4c26c80e7052e55e4aa18053247a0d2c481828f261e20549e9880f0da219640f092eb114e019c97b85e3034e156c0c5852502b102ee029923d259655cc8d791c5009600cc038834b12060a3c98788112742153498b8393089213fc409883f101e1b4421784d901e606bc880910503ca09e405d85e52b0102ee0d381a901761044072428f8c9a503a134c4d92ae646bc8e2804b259600cc038881127424c142a6931707260a5cabc80e7051e203c3688053247a441c88193fb04d24bac987843700ce05f49ed80d882fb01040be812126e2515a98dc163252e014c91e91ef06460a3c8e281932a250a3e94b9573235e471402592cb006601c440786d100a648f498a931b2aae0a3c8f78323031a078c5ad826b08121b3aaabd31507fe100c367531b851e058a3ddc52529250a3eacb92972ae646bc8e2804b259600cc0388813107e20449d084d900a648f407393050a9a)))) (q (q (ReplayFast.packedGroup 6 0x380caeb82af126a228c20d835329ca38dab28c7cf0b3a4a5caeb564f8282058ab26c63b03b5592e2e687e52c93101c3e256478b5a4d3ab22c93d0f65590e083963eac8302ac9c4563f87ba4c82b1ec3dd27121334215563b8156060ab1cc3fd0fd257bab16c5ab2c5958de1fc829cac6b041c0b2563187021fb4212538387f24e0a6dfc7e907a216ac6df87a4ac3f0f443f79100ac2b0e04b0a4b8b8b920fd439e8b8aabdf0f2c1b98424abcf0aac10d869b28e3024c1244eb3abde24ba758c6c31d2f0fd42e487b49d2b17342f84d6785be11725a2c3fd0fc6109248acb4519e20bdcb1889151ace31c40cf8e9c9acf0e041e78dbd1acb0fe415e8420922b588c3f387ed0f920e04b1a9611079e06141f882c504a610841cf89151ac6359c6b28d611aba170c2cb86c30d2e1ed449d93310f2a575c38895e71a652456b0886b307e2587c206816b0556086c48a8eb11d663a5c71e85972492457403a881511120d6c1e394710f35245610d82ab07e217243618e950f6a1a6449d9461273a136c48a891cac6b0fc4b1187e70fda1f241c096352c6e172436182ab04361ed449d893f273a21a4140828503ba02e4b1c82c5041a035c0de808d048558e61e383c518f158ce08381809d5f13849c04e959d5e3a543e8869b2c6558de6b1819f182958d663d819f1d6158ce2709460ac632d14b17c2c527f958361fc960c906b0f1499d8719106a24d4b04562d8fde4e8ab15c3f7084158a62d0879aab97086ca7a4e979ace584434d8e96a8c30aacae5532f8e1a544a5ebd4610f6d2e2e09587b7265e06425a2ccf105ee2d14b1187c90fda1fc43f38b8a97a7117442d824497170f3c5bb8bd517a62f5c1e385970d32170c1fa837f0f3624a4162932d08421ed41fc86c31715589e1ba8424ac4b13b497c4b4599e24b2c5a25623858a519a5a2cb45033e2f4ab10c74f0f85587e3c187811d655876172817aac37169ca164569898615a42f3561981e60602b0bc1e9053958561e78424ac27190431f87a8ac2302ac9cb53118d9e4c42b07c4e10bcd583615e9328ac17086c1558248ac131a742d0879cac0f0f749d156058b9a1f942f856038b42239ab00c3dd030957d61dc95f5113a106c1c6838b04920bd442fc87710bd57d69ce88752be957fe38c8e92abfb076c320877aa7670e0c0b180d702ca039c02f80c5276557ee20d838b05e957e60798510abef0ddc0b255f584920e4417a55f38fd65602af8c63d00ed57be4638512abdb07d4a3d55dd8ffe22e2aecc3e90f65094e1fb8252a7fb0e049fe55d787861c643cc42f785ee33c2acec6c312493a960e582d1061931be3f6842885ef31bc17b8e609c77019c0b14e0789d216a42f74c77814a31da6e1c6c30f6931de04d802896bf0b040e5820c85ef067417b8c6f2bba31da562c88f12650bde5af8c6f1b8a0bda17cd36b0f310bde1ec81a107ce06740b58ac52bb22f4c0c3938903024eec2bc85911d5e03cc083810501f63a943c083bd1c0e1c64aeb8799125224bc41b932d10ca21dc17c841306a638ec16080d70172370c22e82f7043256726e1c3d902e20e4416395ed07660ffc2018dc31d6209fc2e487b303ba064439c8125025d0be61de8799126a228c49788771d260be420d82c7059206f41538e3b04be57b61d09451027e07bc1a255d78fb23aba5afd5d703422d7c1c18bd296bf31bc1c18dc516bd57a634b95e188364d443cd55dd9b8a31c2aebcc6f1cc157561ed87eb0b561e929bfd22309794ccea3087b29d5302b406f451d821e1472753c5cd0fc217c2749c3c326fe1e626e2c3d91b89399e2e685ee9c1313d40784e0181920a6a6e2c5ad23dd31de7338c5f034231da562ca8f03422b12637c3cd179e0b0c63783fd26e931be6378bcf1b8a57547584dc59b8a3acc16183cd033e165c63d818501523aa40c080f3020e38241e187192b8e1f243cc892f10ee380421083a107ee097c71e81bd05920bda700c35106ce0bd41648e3c9b8b0b0c6e28eb1033e577c63d4dc58fde571a6dfc3fd0b9a10943b287c29b770df40b14d8fa6661e52637cbcf2bae5784161936d079a10a421087c90fda0e841fb8c6f1b36370c6e2819f0b2e30ac0c280b5015236fc6dd818104be1a5c0798107037a363c16483c30e3257743cd4c6f88521f243f683cd08420e7c2e483f50d861ed449d893f12824cc440488cb1d26067caf48c6f1c021a4405495469c030f340c284290fda3a4c21083f707421f249b68e011d2a3a9c05484e10b2a551c12f86f30bce18fc33885510d5a3ab43078163042a05049de4e01879a10841cf84290f924db42cb941f0f361c441e195e71c02138437986710ef6058c9ea821498df1b0c3da893b266231e463785970d2e1e6ca0f83c30e22578c61f55e9833e0f3421083a108521f2405a8c79015a165caa386910f360f0c9b38c3e9d270f34210839f08521f2475795e91d2602d40568c772a8e0f242d295eb8d221e6aaf4c5a10d2e1e6c3ca83c907861c4463b8e072bcf041c18855e58f3e0982af1c1cb061d57861c08bceabbf02a49c455dd925e21dc17b55db81520602aecc0a918ed575e5e795d58fe2574e1c095d1857e10a2ae7c5ab28595736a6684d4ab971b0c9c055c98d8636f28e2c6092389571e1c08428ab8b24ccae1c8cb0bcd57060568264ab7f0ff43f38426a703) (q (ReplayFast.packedGroup 6 0x305c2759694800f001c3179684915353c4456462f800e18bc7a693db0dd63d3a317c007132218bc23c8f508c5f00ac028807110224e849ef8f3f1e8a18bc4544f3f808a3cfa454d681282e3d12003d687132200ac1cd83ad04ca001c06f8f9100a222a43738f752d3a0a64802865929325a26237908091531b9c4549080a3bf477c42548a988de22a27c8c02b1f221b9c84f4f91847a16340b8857b02ee05cc33293cf08ce135c7c89689019a0a6427596910976305c6559695833e35bab48d081096a3fdab44c6e71ee93e464549688896b013c3269498800f5a1c4c8802b1f2218bcab7884b06965a44b4c802b000e119c06d84ff2d29001e317956f108e206c11e8461000e12d404b56919f2218bcab7884b06965a1c4c8802b02ee05cc9ed96a108c256a4028804f1ede5a447fd56a18c5e55bc425834b00565a54b4cc05100d95a5684d848520e13e4611e899100560e6c1d682650b1a15ecb4a9699008a074410484d72d423e4425d904d1fee013c036880f0da251243b19090ad4715ec2c496a29f2305c460b8d350af616247c896a381ee146c6b54f919f1219e46ae84851f215a862bd858d09ae0e6c0b885890f521484b508d35182e35c46b58f9b8e3203dc7cd56a1897641348468f8905da1a5c69d5699841a1dcc3748feaad2b5a1c06b969382ee05ccb48c299019922a625d88a8ad0f5a1c36c8f2ead1b4f7c4365687875a0e8c51682a1132200acb4696870c5e1b9c36c86eb21ce3d64860957d214e0144230847921a15a361d683a3145a0a7436c81fd0dce439a79fcf4b1e7e18b4a588f50ad0f1b647f24a2d82ee05cc50dc0cd01ad26460ba817714365a1c0da968d00525a4c4c8823d2d4926462bd858d09ae0eb40b883a31eae43e4b48829d201209d4516809313215a460fe86df21c55a1e50d839b075a09940ba83a302ee5a64b5196812d2a5a4414e81b700525a1cb5096a58db23d62b50c4bb2d415a1e7ab96871fc15a46b4089f302ee05cc066817502ee5a7c0db9690ad431b648445681ad425a047ab56a38b1a15ec26b56a1847208f47f0569fad3e09dc139900cad3f16342c1857b0b123d9413a8f7cad3b05dc0b980ccad330e6c1d682650b1a15ec81d96991e915a6e0668f6694370e6c1d682650b1a15ec50d903b1e925a34b4cc4d71f920904b4a84bb20495a367a4903b02ea05dc0da8029204a10dc25d862d006e40a4b469697888e22b478588191eb95a362378f0a94375a341cd83ad04ca286c0ba81772d2608ec11e8f45036a00a411e84371e9a3d2c7a3969700ba196477a803308de5262b4bc6190c260eb41d19414a93305dc0b980cd04d65262b49c39b075a0994b49569582ea05dc5018a07005112d6b4a84b9096a3d2ab4acf4f097641dab49c17502ee2824b48ca0d00515a361cd83ad04ca05d40bb8f572d1a00a40da8fe104722822b47c76d0f855a361cd83ad04ca286c7ab9009086e428c02e8659210a00dc0bb81731e5611bc038880f0da2531ca64c1e529923de250dc17502ee06dc014843714363d5c84290a3006e5a1c7f081fd1e56438cb45c4872b4f014432586292b4d5a1e8428635006e10dc8518f2b08de5a2a7aec05100e1286e2bd858d09ae5a1c11d8a072d1a5a142bd858d09ae08ec503968d07361ba434b8a1b1eb95a3611d839b0af612ec37390810dd21a5c84a8a1b94361db43d4568b80a21182b43d687047a281c25d8fcf03fa5a263739080ad0f3d140fe96858dce3d4ab41cf590dbe3d224f9c17502ee27cc4f78028ad0308ec7a247fd8a4e1ff4a5f567f83d20dac10a567d887610dc2a3567b8c7a1462b3cc78d0d16163ab3bd389008258fab3ac147029600a2b39c5c10f0605a42cc8822ace30c2cb28566f84520a820a6c4010ba605340cb566d8b7e1704744566b8936124c32f93b0acd3100409d8192accf174c09e8194accb174c09e8196870b10040a48192849b16142bf8548848f09341c28246a5ab4acc8c9846f25a9598e2d987eb0e56596ab30c3d5011a44c217bc2f7179d357e3c087d91abd597e34384a6acbb0aec06e565b87ba1e92b2bc2ab122b1b0c93a42f7922a33c417b9656ac0f16e4b03563f8b7258fab2bd6571cc159661c182bb2c65595e0d08e9ca64b0ee415493249c030e641ca81eb1c01595631e86af2ca7185c39b56518c82076ab21c5b92c8558ce0f5820c83df0dac0f7820c8adb15b42558510ab93101c151c74d0ba21f0a14fc2a307420a7aa62c10928654d961ea963291cf1654ae288e685ef245467894c505ed4c9610d82489c0705ec04680d885ef245473082f718e1357e562879a85ef0bdc2d696051d411cee05c81908883042428d42f785ee33c41c185c907ce16b4b2984410bde17d42bf87c90fd64d9439d8d5f1d223a7c34d85a10f3624a499687b31d2e1ce439e86b92b9238dc55dc3ff05762ae60f4921b05391cee2d686bf81561342220cd5f09d2059408480fb020a03cc26d96530b920f9cb238e0315722aec55e8abf1d223a6434d82af0fa651849c086bf08823a7c9c487eb01320354014816324ba457c0328443125a48ba220c2af0d361f4c9c086bb0d7e13bc2cd87192ca2239c39d892f1262231c40485130a2a1bf42209325281d594e2d696530fd650b474d56539d364d942d69647285a1f240b281091abe3a6474f83e70b3a) (ReplayFast.packedGroup 6 0xd2c9df84612b52013c7ba969320094efe233846f23e6427a79fd3bf0c7e3cfc03b4f9b808a59c279fc17309ce0bda4cfc6d111f63dd2317c0070bf60eb41cd825f0c5e267c7a986850c7e4efc01681b502e63cfc7cd9043892e0bda7cdc663086e4ec431087570d913cfe863817702ea06d48778a47213e10dc9e44a4780a250bc9f9499f8cb6001c34293bf0b060e8c5238f3f0b12196c1cd83ad04be001c31f81b50d0a15ec1d4876d0a321c3c31086c9002a1db41d687df26ce267a523c65b000e1a141cd83ad04be18fc9df817702ea06d42bd83a90b1205cc3b3876b0ec614643d293cb0052267c18890430d92058c3a6874f02b1267e0ba8171024219e45608ac7148e3e6c4cf53cb8cb606d400a94da8c5f17ec9df8f270cf218ba9dfc46723e6448478b8f13237b11ac7905121a24211bc242909aa24341c423c907ca23b3c5c2368f12a233446478d847f1e254466247848d216d445636f90a6a2231b7c79745fb8bf6436478984831e414366247848720f941261d683a302ee05cc06693cb062d22c6408806c8bf722c43d685fb1ea31b7c86848b1800e17ec45890491ea2444483e862921361994a7e90d904b3192412c8074a2231a1431f81b50b060e8c84d84370cca18849d886c90eae1f0a7a8c5fb20fa22c42fd8f51005a569a824c7ad116217ec7a890491fb1443e9df8210a1f3125417b50b3805a42ae325944aa0930cdc36f804f0096434480096931ee522c62fd8f20904301e4410405780ae22c279fc7c30d9117ee79f8f130f5a001c90986df0dda422484a868500ea203ca0d891b209241c433293b129fa1b2429290910f5619242fd8a54a0934fcc48890910ec2423279fc7ad1e7e001a822c05108b1410e0ba8171008a046a79fc62902ea05c479f8673227a23fc48193a127be0d2c03a8ef51df600dc2ac84490a9a3c0c27e8f33008a3e9618581209e7f191432386491e7e20447d280750d0a3cdc37694531e753cfe9d08f3e9f4b01d47974f3f8c9a192c32486470c8a18a43768f3f1f4a3cbc79b94fd1e753e9601994cf088e12a47d2910f223253f488e4fa58c7a3e9488894f922413e9631e87050ec2445480c8f918d0a50f279fc4371e2e42bc85994cf0ec242aa3d6c0071e921eb481a90311e1600b4247807510220d2c9d089031e7e10dc81290290c96503a79fd0250c521534147940f14aa410c7f886450c8e411431e8705036e46f481f420f836a06dc1074a558c9219ca3d6cf4902ee05d43d68a550052409401b8437205218640038637075a0e6c818846b1e7e097c7e486b10c6a12a4b4b4f3f886e40a48129031006e11ac0fe8ff11e1601744c8c99100e5295681887ad000e06dc7f881b51f920e6c1d6825f0c3618dc0ba8171074615ec1d486af14aa1e943b887630e561cb480f8347208a04841928f8705d228fa52ad025036a3f241cd857b075216243b687732086146480f830f0a0e0bac52a4d6b82ea05dca704991890a204440793a12836533c9f990430ec6411240bc7452d1e1c3a3d6cf0b0f5a196c003863700260054342862120624094242881727b640a403a8051090a204440793a12836533ca5f90430e0a411240bd031204a3d2481694191322205a3d6d031204a3d2478584850f5a40b425b89911f0e22a4a964991890a00ac0228fc9115252b23d6d02520623c2c242903f0056001c7a483ad073605c42c183a31322011412f8fc90c6a01d440893a127be533c2239417208612a404986b30f3e41243e28763208a1eb433c8c7a9323001c81290311e16121481f802b0c6e3d241d683a31f0e011c03a8811274252c4a9685f9095207f40e68ff1053a1ac449689910c1e09f481495751ecd264602e817702e611bcabd969a902f011c0e686b0822f149c43f4007800e045c81244b5902e071208bc0071e9240ec4c8862d022e09047e480451e163e1c8188485115252c208bc57b0b1a135c0038f49207612ec4c8839b075a099408b8045096a074469a44b59f0e05c4b518c16822f15ec2c684d7000e3d2481d84bb132200ac1cd83ad04ca3f2478580471e7e12d408b83051ad6410c28390309e7f3c2c7e484bb0c5a071442582171156111c233846f27b240a225ac4bb0c5a12d40ad90311f4a12140268c73a9aa111a25ac4bb0c5a05c408e84fd089622b440081c4800f001c25a8f2a8c5f05cc17b44b5800e0e6c1d68265132242147ab802b1e7e3f84022862f21c6121c63984b50dbe43e225ad69d053212d48044c73800e0e6c1d68265132242140158f571e7e3f84022862f21c6121c7cb8f7900960c9c865462fa10a18bc233846f27b2428a317d0851e7e3f843178811101e4e8436894f118e6428c7c894c982ee05cc32c88fb299131ce7cb908502e215ec2c490cb0a3654b428484b7217a12446b0809318e553c60278f9183fa402279fc55910960d2c7c890e31e7e428c028846f00e13e462ac884b0696121cad480710dbe3de402790f92d3a0a648044f3f8ab2212c455834b293e56a4a568f792afa42f2317d0cb00ea0e4c23c848b091e3de485190bd2afa438a003c0071dea18bc25d8f128c5f001cb43839b075a099477a862f23e63c5c790823d1e7e3c4a04bc079012d3cfe2c6857b08d6135c6ae462f800e3bd42c6857b1e2612ec26b800707360eb41328ef501be08f40b98cab02e2))) (q (ReplayFast.packedGroup 6 0x2dcac58449038e010425984ab077e3e5c28182e501ee03d43fc807b01ba0a9ca7a8249031e216c0d385dd1121229e31a803d0a4350dca0b4337847a3d5c290828b047a3d5c26d858d075a0e6c0b8857b02ee0a9c130833705163f8411e8f571e5601048428f97090218d403a8811274252c48654337899e02da145c23d1eae05d40bb81b500860a2c80494ad066e00a484284372146017432c88a71e5600cca4c48a7847a3d5c0bb804302e2136c2bd858d02ea0cdc26780b704aa40ec0da8029051640241d683a31ef20a6c8244337a95a0a2c804833721463caca7193a68a43033c81d4337809252b41459009047a3d5c02184db0b1a05c42bd817700c6019c7958f791f7242142678033016e095481d82730dde01c4871880f0da207940f186570646440c3b5905e85173cacaba828b009201a479590a303fa438c325944e851708f47ab8043036a136c0ba8177005210dc55f81fd092908f6046956f1ef252b411e828b201108f619b8f2b2ade3de426d808d0a42438c11e8207000d08f602781dd00c6017c104823c8a433cac016804f00e220449d0941321090cde795802d2ade3bcc0b38fe10a42438c24694532012013c36e8071066e229aa29d56f1ef20234145c061000e0a2ca2945219fc2148484254adaaea3caa290cf2b005a120429094ad207622b4100881905224022abac48b219555be05c8853811a180626d80d8824f09f43298852817f06bc40f86d103ca078c05f8601024e002aaaacbc1033a2d8aa7cc0632d3953c600680cca9b7067c672545382ee05cca26c0610199447681690c129523ffa77ac5a507921e6a69fd03508f640a268fc9d3152e068457b489f90c2227a11ed0091f72428c82f90bd0cb211d4a6541c5806e513477b80611e0e017c77f911d038a082478783231dea3c2ca298f2b047a0e6c1d6826507520e8c1a280c91a3e0ab42108d3e838b00dca268ef700c24474a298f2b1dea018c78b8f0700be3bfc781820d038a210c36893fb065a1dac79b5453a23a00dca268ef700c60184783805f1e160eb41d194db1e5e0a7413a86e128a61d9c79d54dba23a00dca2694db1ded5386a7e8122a9b7196c34280c90d99447601b944d1dee01847838f0b29b609d4797826b1e4e017c77f8063223a1b9c795511d9e2e447434288f90d9a198c79b54db9dee01847838f2700c63c5c32c805f1dfe01240f28857116a4474a858f20a8a73bfc7838f170b060e8c1d485891e6e0d3c2a78531065a368aa26c0b901ad50d63a68544a85f14a443f4a8f882a2a3aa0cc7ed084d4f761b781430eab1d541a453cb8b1a160c2bd85891e9a08e47ea51bd9f8609cc7b150f38fbe1e92824c27314653d2e1bb820c90370e6c2bd881b04193cfe038881127423cfa01bc03701bd3cfe6b584469b2707f47fd4445a86a11126b5c5f9289528b639187a48a43120429047ad8e461c3a389c71320fa120485b4713890a122c83b462f80e250e4a5445fb809e1504a5445218ab24e4ca5640378bf61eb431780371ea6439c793802d0a421c4c6c99005009e52a4428885727be0d2c038846720923dd45168d6b008a42042ac8fdc9b2710dc0ba8177036e19b4014804521023f742ac884b069628b47ba90491a3b119c03a4a2da89a56a2389c5210bf600dc793862f0e26412406b4a27890a431a389cf930af6162428d87ad1ea6119c84090c70a12289c7ee802d21ce001c03a8811102a4e849e982972a5a43ac2548a2d04621acc3cf8712945b05dc0ba8437036a00a4863846721ce1eb4516969d1eea09dc0e68d26945b0eb41d1829d0cda4f749d84a27805a5552290c5fb006e3d4c31785208e271b848794521a1ce427c3288f27005a4204237944a88973d1c8068ffb10423d9201bc03701ad025e01680331e9500de1cd83ad006e097c3178177075a0e8c0b980cd03fa0a7201bc62f006e19e41d683a3145a025c15041d19aae304c0cf8ca883931944a25409782e655f489082f6806f1eb431780070c6e3bd404b86b30d5e19ec0bb81750c36186401480371e5e1eb43b693be806f3c4c79783ad0746072401b8ef7054209dc0e84037895255f478b8651040607f47878f330c6200dc217839b07523c0c18781ad04720bacab78d3b1086212c3fb88ab0e26112a0e8cf3307360ea40fe82031e063c3c187823905d634720e4cf131e6618c479783ad07360e8c2bd83a90b123c1c14e82752d3a3bdc02a81c9008a082477d85210622289c78741c99e0e3c0cab793412951025e7898f2f075a0e8c04b81fd053a08240fe8f0704ea4efc3cf8f0f036a3c4c1cd857b0b123ccc3d281c9008a074477d8521144f14344f9c2ed1b2507260ba8177005227cc15787ed144d025e7978f3f0c6e3c0c04b84a90d6219ec31a8239035a1e3c01b842f07360ea42ac884304063c3c9df879f237a3ccc18787f705d619440e48f17087a124469953bf8dc23cea8dec79f1e661bfc3b38f369e7f3c0c11c8f2f075a05c41d181731e0e0a7413a8559194a303c423886f033a0ac204bc635012e55ba40dc7730ee21e9204bc635047200dc423884b103622ac04b84471dee55f48de8f168c5f001c342862f277e3cfa7a2c031005a3d129dfc6370d5e196c1cd8583074615ec36487df0f4a1d8c3e14f3f800e18bc2fd87ad1ea63c9c840802d1e7e3f742ac86351096) (q (ReplayFast.packedGroup 6 0xcde840828b8c6a00cc0b8817704f701c4453881104624e84ad280b682cf00b40038337086e059c0158033006200bc07a864682cf3d1c19b802d000e0a2c0b3827b114a059c003881f086e03d4b49804100863da47c48fcf009601c4408882527be3d44846427b8516140c8124167800e207c046816702e205dc006804900d2018c05b825d1f9e01c47788ff704f63da2145cf47066e00b400383ad02e20e8c0bb828b1042003402480630536242426687fd016e08c412e8071114e3f248de899a921340b44848ffe90430a2c7a38337005a001c41088a59e923ffc02788a49e930eb41d187fd01a20a6a452c64d114924267b894971211229600383ad07461ff4a4c829a90430a2c7a38337086e00b44108ff1205a013c45280430421229600384cd02ea05c40bb8029016e06d411888a71f912086452969f1042012c038899b901e1b44a4e899a914b02e4410c6df1e910a2e0168337086e03d402180410cda01a43148f47000e484c4108f871f023e3c36f84cd1f321a14b498f61009629544538f9d046253f41454821866e10dc07a802d00863d1c003807510224e849ef8821052e22947a780071fb243547a8c8e90c7a08c403b4f4f9ea240c27a4c58d0b0615ec2c48f7d01a243027a3c4db02e6126c17b4f43837a0842323cfcf1f1218fc12e81db0602085219bc02d02e60cdc323802b006600c47a184db21f13d0e003817102ee207c05b825d1f9d191e7a1864721563d1a410c4a91042207a7a3c00702e205dc84c84cd01a202dc7b7823104ba012c7e98071108a23a27a1c4db02e643e2323c0070d0a029405380430082191c40880748c8f001c9ef86471f123f3c31581c70d620bbc31e908c8c8f4e848558f8d114a426a19bc3370c8e42ac88a4f2b846202da40fc4cd20ed191e01985038dbe422219bc647018300cc812407984ba02da035c04f001a00aca4c402d806e0124281806b00c2017c03c8f4901820cdc7a38ffb1f4200b43258071101e506ca859000866f00dc035806100f2140c7a480c1066e00b4b4143378c9a00dc0248071101e1b44a4e833704ea512c81443378c9a512c85340c1806e012481a8f53200a439c016862e80f3140c7a4806b000e1a1401b805f00c2140c02480c100f23d347fd8fab005a01c440786d1293a5254135807b215d01e601b80490a0601ac030805f000e1a1406090b300f2032403d40c1a13e3d4c8028fb5005a196447c807121de203c19b807a80f33d4c7a18f471eb611ec47c406b8a0600dc024800700d6427c8148f6f1e9a01e479595a9101e1b4440f94a31ff603041358277064e429a7a2cef30f72048a779c58307460ea42c4870f0f3e1f0a035c037009201ac325847b289d2086314844680d700dc02490351ea63dd40168ef300e2203c368806b1f6a0194802865911f501ae00390351eea3d4c01b8ef31042439c3428049005a01c4407941b1e8a18fc281801d024a23c403590ef0cce50f47a7826b0e8a1b4a3dcc6850f721b2a7a7cef3009200b4038880f103e48227a2c503006e01247a28f4900e220449ef8f4f1ead3d8e0f5829a9eaf427c81493cb11d23f4a7a7cf450a063d24855803700923d142818f4900e220449ef90351fba3d4c2ac90809e933bcc84f8f2b890e41c2779c47b2d1134fe7b1940b1fc9191e69f9029206a40fc323944a944f40d42439024935b194ca5481e504fa3d9a281c3a3006e018c1d680690536012400387fd0a0640fc8128ff11ece40d47a484872af5140e28189ad1ef61b7c7ba49ad80ea203c368899b12125654873499ba00a1b7c80647fd8d0a177633286cc8a074364259ca27210112ae03180da817f3dc47d78f4f1ffe01d4016807904e602fa225c44b1fe10c9e3338fd685cb0b940ce81a113590b964cd819f15510a2e1cd857b0d661ac431e87a4831f05d40bb86190c3600a203dc6630d99001e79590850516119c0c788112742203ca0d80072146432c03d8496831f001c8518051210a0b947f0803d09560a2a03dd4cf27e6063a003d08505ca3f8401e828b08ce001c03983271f2e0b947f0807b217a0a2c24890e32196421431a803d08ce05c4408834b27424f7c48194cf0892071c52a90fd09fa0b74881811d27ea1d940b14007864e3e5c21b807b217a0124027804b20123de407a804101a6001a193c2e51fc20a2c86590850c6a00f423388a92aa10b96842828b08ce01ec85e82e5008a3cac7cb83272146124486590e311522292193c327219512ae2338070864f0b94795805100560a2c233806f05ca0a2c2268497210a01147cb85091e560144015846710224e8414b84ab21f90b96842828b08ce01ec85e832721c6124479590cb214600cc028820703fa01cc81d9009101e0b9436894c889571d8c3fe8052864f3cac8428629036a0a2c233817502e205dc01984ab214610dc01490cb00920c9c7cb807310224e8422494cf09fa3e9487e44ab8516192c2559084866f09ac19b44ab88ce5682145c28b21090cde36881e4817f02fc40742e580921964a178fb900be3de4a4b88fa851705cc17b8f2b090a432a11ec27306460e4ca1c81e2831f43f43b1910281eb05d40bb81b700d200a203dc28b1fc2421431a803d085e136c2bd858d099e0cdc7bc81ad047a3d5c779816702e205dc7958481009601c44538811102608c49d093df107e) (ReplayFast.packedGroup 6 0x6741be8aa4866f10dc03580f5066e013c0258f64866f0e8c21b806b01ea0eb414d80c102ee05d42598029036a063c05f802d0cbe1b34225423f82e205dc7e18337047e229a259c0bf005a001c21b806b01ea03041d68171074605dc024806700c60a6c255969f0896097410480b70952194401980711022203c9d086d1088e447425985f90eda079437890188ca33e9c7fb9089209a194ca6544b38066111c2fc863103ca4042255c65f1fad112e22586e320ee447422bc033292d112e0b881771fca422401888a700e208c440880b72742563a19bcfc31fee00c4a6a958a817f01ac0608097006e0cdc024801d213203d40338063017d0cde01b84ab006e025c060802d000e0cdc37190a6812f001c035844b00f2113440b4079806200cc0b88177012e3f3c266807888970144035800702e205dc225870508ae133406880b704620974038880f283634fc4538f692816422222bc70508960144035802d096607f440f8071101e506c69f805100e220449d0817102ee512c22b8651046202dc254958b2111207e0db844d02ea05dc030802909262afa382c44b000e00b431b86850e0a1ab435784a90462097440f80511e7e3f3a382c02d0cb6001c342844b089a18dc1d683a30e0a1b3447d829b287a19e455f481f80a201c440893df1ad6505a40bc1731149205600e94448e0b196c342861d0c3e1c12281c685073615ec281444b806e001c016844b08c2017c030801b0c6e196c00e86850c420144038880f28361b4436686c904d64bdc7d088f10e8a4052230c65b0d0a0eb41d19415006e006c31b865b003a1a1431083a90b121184387872303fa50fc3574461803618dc32d801d29b9112e0288071101e506c36880c1005a2054225944b0bf219447ac846103fa34fa40ac03700c212ca225c44d08965a7c97b44b3a7ca12ca19bc01b003a18dc342865b0c421b242c183a30752162440b427b888e4e4ca0b40c1818240a413d802d204a40c4019902900a2264213dc46f204903060609031090a4092060c27b074610dc03580f5075a018c14d8ff1009e00b432f8007018201cc40786d1135a3f5c81f427b886e01ac07a8ff1009e05d40b88177006e00a406081b5204a3f2431a833704f508fe2548f2a80d701ac812823f066f1214818423f801a00dc020806b1f0e010c7e49025005a08fc101901f2ab640c211fc06b001a00dc81280431f9218d40208f8700563fc4027807110224e84a5890308393197c00680370026005431b8685103d01ae006803700860104015802d00d60cdc40a91211212080c11f8051133e072451380731336203ca0d8d3e944f4224ab88f688393003401b8041005607247cc499f839241924cdd4370c8d08fe8388f8d1fa608fc82844579022203c9ef941b08ae17e432894171fc92426006803700d6448447dc17301a2229624982f6909b068c0d08b38904b067c5a14815805a0cdc330800d006e005400386370d0a2054a1e4337866e01ac006803700260054003802d0c6e20947fb8ffb08de00ac259c1c920190cde006803700d644840ee8043000e00b431b83370d0a206c25948258d0a196c40fc621102b12cc3428013002a1c161cd857b0d92140ea708ef2866f00ac0278071101e1b44a0d94a9274e429a035c00d006e00b403581dd02ce013c32f8043008200ac009800d002a001c31b8713066e140c7c08071114e2044407823127421b44ac594a9095253dc7cc45038e26013c021802b000e01c4408880f27421b44a5485032962111c7ec90d10952229c11894f68a07010c00385f90c6a07947f2826b0026005431b839b0af61a1431086cb1e8a12ce35680b30d5d0cde389804f000e3e247e795110bf620944079089211a1b4434286210e0a424432b88fb29323da2035c02d001a4f6c016800d006e010c03583370056140c101881f00ea204440a93a127be2224259904d2b223f32259c00d006e010402184b30b1215ec28d802b109a3f3c28482971fce1db41cd8583074615ec21185ed1fd610542f08e80909b0ba4323958d211a1db44269094903f41f47ec9057047f18d411f46478c6a55b2281c06b001a00dc02180411f023e2431a8f8f005600b4003807510224e849ef958b282e12a411894f7001a00dc02086e31f3112ce83b8f8f03ee4154aad90b6866f01ac0068037008601040158ff71f063f0c31a807510224e84aa8900082cf003401b804302ea160c2c4817327d208341c1876b06da053c2a4406b801a527c016c007005a01ac2338a2702ce11ec24684872232207c8388337001a010c8874337886e001c0b8817701ea02dc7fb80d1046209743268f691f9e23ec018934111d1059e259806b82ce40d484080330a064014323909f066e1964027807100d6267c407433782ce140c802804f005a42040198007066e01c47ee88110c7e09740ed93a1042a0c041818f93052e43aa323c1670a064014027802d206a4204019800702e205dc323800d00c60cdc7ba80711fba2044407825d27421b4405b94c7104312a4a764647886e059c016817502ee191c7ee87fd836a010c01446479e86140e0b3802d2102140c21b80f50082010c7c98fdd0c6a01d48638811274252c2281c00702e205dc0b9909f0a063f7412e8043016e133487c450380a2420419b80411f2618d4028803300e220449d09551218d))))) (q (q (q (ReplayFast.packedGroup 6 0x4c92484c3d512113bfe2c284ce9df71a5cb144ef7821e147a779c2cf0f091d4e3a487530c413bc644c88629d570f549904ea78396085a700c3f328c103962c280e48bf70f24add456d8fa617ea11ec04f047915862b0856c9b8711e47ae4a4788f2291a6c9c065220d35ae31a95608d6f11b435b4455801e115269fc3f31b852d161fd85f68de316fc3784a338c4e295206dc63301b5289e1e89630888313c4220478587a6578a19ac0ed06691a0e3c28682893f10cc24f41ed856607b240fc5c9103d205e1f788168a070f5c28149f3807a562a4d6c05d25ed267e15d8e0093371674aeb499187a22d1214bc485299d00ee01d8296924f0f1cb04492387b247ba484c5b32b0923c62d58ea680b7016c47848fb87f6500a472c17111c90bfe1e78184851718fc14541c585fe0712452c3d12c59118e2dc965a80d301a4231489387f659920f6c4070d8e07b49bd486f8b9e17c2410d321030e01fc9dc481f87ea1eca40dc1e928f5205e2e295428ffb173420187c28f7302a49b2479f81565312389c74f069115ae99687b50f6215ac195c32b08b91c161d0839505820982378c55126b919461ff91ae8bf70fa436182ad270117b62ea84090f8517862b9857d0a3b1ccc28e458d827610041a245038e5a1e8a259c3d107f658c2255d33905ed11861d38397039609821d4c3d30751112e1e9837903960ea6acd95e287471d343bc438980c251b21c3c5b7030d0cde355842a864f1d2ca6c429383960de410b419b8812066a145c04304ba076a13dc63d1f2109de019968a847f0e241c38892839300c43158926838b03a4384418f809e52720b3d3a127be0a4a093c17502ee1ff207ac6650d91036e17781c681830c8c0f3406b80be0332024c19d1cdd000e06080dd0182000c1d683a30092036c14d82a1024e3c9c0b38f17086e03d48f9806b1e25059e00181271e4e3c840b9844d08ee410a093c00701820eb41d180db05421a1414d8049000607142668f21076216340ba85830b1218dc0fe93db29ee1ab47818f131e2e08c401e846b2a9213f428385091e663bec39680e081b701240608003000e036c093866103fa3f5c1018f0f038a3c4c78181b71dee3c84785817502ee3cbc13b93bf02ce3c5c2358a332ab600a40208efa82cf3c3c7898f21073615ec1d48589086e03d4020876d1df6146c1868f330a1227ca093c0031e163c9c88880db064e001a06dc0490006030477b8f211e16001c783827300aa036c78b92f710ae22d40938f2708ee248ca5f8f2f28d63cda093c003000e3c8402480c11dee3c1c02a80db1e2e3c4c23589232a5e3cba06dc1c5099a3c2c7a48f2f0dbe3c9c21b817502ee18dc0b3818f00521ab40da881a8093000c0e28007099a03047908f0b075a05c41d18177003a003402480b70462097478180db1e2611ac241802d1e2e3c9c42180f50da23c1c14d94a909563cba06dc003038a001c0068177099a05c405b825d003a05cc17b80db1e2e03d4248821081b703041d683a31ec6001c0018f0b01823bdc06d80491e42049c0328f0712464bdc79788570d0a22d403d94bf1e6d049e2268f210b0616240b98eff0a8e14a40c68cc081b709ac13b82731e5e0c9c78340c18006071406880030182018c78b8f2100be3bfc29480611e0e19642c185890a8e012478580070af63c6c23893592a9623e479788b7116a3cdc42c89030cc64bdc477826b1e1e1ee43b285ed1e763ccc2f089111d5619e479340c180063c840e280070b0615ec0b980d11e3617bc789847d05ee124c24d8437018203d40fe820300823c0c787955b1df5030621b81731e42178c0ba817102ee036c01489ab13c60674060897881b73c2c0e486e31e5d03060da8aa5017f0df410640798c6a01e204bc0ad0d5901e601e827a80d7000c0e28629000e133478584670056010402180a51df63c0c359806b1e661e7c3768f3a80d70a5c1779558805b00f431a94168007025c8908003006e018c06d843700d603d404b802d1fee1214800402d805a030404b843700d603d4001803700ce018c00383a3075a0a6c25580790cbe119c05f80490b061624093876b0a92524a093c127090a08fa093cfb1047a415a05fcf69090a3dca001c09708ce00b4001804927b1000e04b802d000655f43894003800e10dc03580f5005a0eb41d1829b095610dc03580f5017e000c0198ff71ed2049c84440bf812e1c4c04b8007086e01ac07a802d018205c40bb84cd016e097410687730516121405f428b9fee08fe2fd9088817f434437090dc812f00b40b980bf012e124417b4097800e00b403580bf00f2025c060863720e208fc01b801d003601240388811101e4e84368828b00c23feca5490a70d0a196c36486210d9a140c13586ad10420792145c583012e15ec2c68589000e00b403580bf20e208fc7a680c100f200dc024807110224f7c2ac8fd5101e1b4423090a7135a364a11fc00702e205dc26680d1016e3dbc12e804b05163f4a05fc817017e0304035817502e2160c2bd817702e610dc07a84b3005206d419b8651047e41dc225907c847f10dc07a817702ea00a40da823f02e2160c2bd8173006601c44088813274221bca4c94f90bf209ac2f78447095202dc11882b1081a347a11fc23f1fed19460da81710b0615ec0b9804f1ffe4004225c5ef0bc625e44d589e3041a) (q (ReplayFast.packedGroup 6 0x852a9ec637270911062d98440aa7716cc0c3521b86da07a490d8650aa6f190439b55318c7e076aa97c065277954861e795be899f076c31f84ceaa230e0c3be4425879e0ff42124fd3839a3f4a81ac40902e21e241ee9371206953f60578105030153b63ec8aa88f4710247f082a302a90cfe19f94ec849f17b41e7902d081217540cb833d2022548c91081710f1253b41d98085049e0604151871a884f0ff421346a78d4e1ca43d154f98c76076c0228164a9eb1744b2454ed81da1c3638682daa62f0f0498b54eb8706058a98bc59f262d53860b4816b181153762d88518a9b318f439b54d383021c640798e92816316dc08280b0903704d440d48f591ea205aa67c3bd06a6266ca65d35128455326a408246a98f086c88750f9a01a23827b8c12b220520c62e98f70848705a4418824302f542461f7909084670efc11982eb05be43e2a56c08d2711527e1e8939285eb0edc17a549d808a097aa4cd3e91c2d02c60588182a92f36541a98da4a8db0ef43cd47478e8e13dc2a2470b8cd21c2aa35c3ed07ea3972a31c21b077e1fd2a30c3cf2a611e761e1879ca8a718fc10b45d78bae163aa27d63f2cee047aa25d3310f2e0b9e9ce87f505ce0912a22c5650f3550fe9c2868526e93d3e4958894884b0dfc2124ecb9e9e3b2c34d8d889e9f1a5c7a7433787b60cda516c3db145950e60e7825ea86f0f6c1d9458d86d61632a18c74d2949505e3a787c691bf237c3a05415879a0afcadf541387d650c23aec75d29494fa61a98e4ca7cb0b5c1a342f385920bca9f1c2b303d20ffc9bd4bd787de2f5c19942d98f160b641d953cb86fe31ba848c5c521214efe1b683cd057e58aa875d3450e7243aa9d4c3c31df54e9e0e68216a147428c59353938b6255da888c391058e44429c0d3811dbd02ce0e680b304c54e063618dd4a6eb1814365535d87f64dd29a5c3cd28b94d0616a8348884f0f3421352f787c60fa472e522386da0d1a909c5b52425485e3958778a4271a9439487a09f93100c7e4442b8b6a10ac3d2869f0d4a54f2904c3f706ca108a8f7c65f0c41472e39587a0a37b1ae43ef922085c31f7c7f0424385d20b84a9d824290630efc41851af86fe1fb41e8902ca23b19e410a51198fce1f0a88ac3531cb9206e16a881a89eb13d427982da852b0ecc042c2950109443e1f586c30b8a55ca418c82b10621174430910ea2230d1c0ee8280a21f0e4416f8242a20f06f410b510387de1cf4a318816a1fb0ae421450f9912e24d43cb50f385aa0eca877c2d705131c949d442878512486a141c287071a0a0a875c7110ef11cbe39787251e1d439e31c8736a1c7169407b95fea1bb1cbc31050d98876146286ac3d72b0143462bf9338a1970ee41224f0f8d8a3c3a863c6670d9143061dc8248a17b0c44022830e8e6b0f5c39a85b10f51130626092232c0542de1e58d64a16724a49a250af846a1e5a855c63d0d5d429e032829ea1472a943e78b2ca13f202437a509ba9021e5a84cd4810495425631f86aea1231cf43db508d8f1a534a844c60f0d5d42169968e96829305240a280289e671e2c79950818b6a41f61eb872d21e508be2d793e2810b021411750358b7205c4b0390350d0a48827a1c72d0fbe118a472c90907aa05c42db953f11ca11547a18eaa822b1ccc2d98114a0ef100cb10507188020d1a832c5c51dad417e079963e822b045499b50578b421a5c3ce50558b8a136c70044c39132130a2b5c63f270907861f988650ad5077e0f081df2bb941463f38fe0a09b19849de428587e61b0c142504987f64ce2821c5af099d40fe1fd9328a07705a441950058cb640127a3c2231e8d40d63c385ed244217543318fb0a063184c30c86c8a05b0fec21250298cce1b2a812c4f70e8e1c9c169501f827a152a80cd2210ed23c9a80ac46d230140460cb805f267140364949009a65a205a802c65d0f8d22ce18d88b2a0030e9c12f4fff9276205a7fdc4fb0b1d22ce1f5832504f222ca7fbc2cf0e9e0d1a7f8c67904253fae27d967883b307641d44fe7857e4caa7f2d26f24d61b549364fe18e9e17b27eec50725113f662e28d3e9fa702bc12f44b98b4212e43cd4fcfa8821c7a7b3c5d508123d9a7e6c5d5244217b40cb93390d721ce409280b926953f263ae87c69f870eec1dc8c1e821f1ccc08783129f731f7c3a781570f493ed634882489f634d7c0914faf8282116c2a54fab8aea161426b4fa783763d127d2d3312bd53e863c6822707653e761e981d90e620c3a7ccc899098115ae2b582809f2f04e490b4f938d323e3e10d82449f1b04cc7044f8989e2522a7c3d3310f353e0e3e496029f0306f41864f7d90c220c27bdc5d526853de62dd858e9eeb040408880289ee70f941f38cc29ee359d40cb42fb87a60e9c17d825e9edf084c7b4d3d502c53d9e48f80612a413d9630294ea9ec7089c3664f61874e0e641d68f3e9ebb0e9c1cc830e9eb703f40144f59832e4d8c0aa4f57859e3d4a169c2d30e1d3d4e0f483469ea319e43bd4f4f8d3235ba7a6c1cb06253d263a691ca9e8f0acc1304f4585a200a277fc5af1dfe14627a1c10100513cfe9b8953707653cee1f383e319c13cde1f283e31b493cce16983b29e5f007c0aa4f2b8bda01ec9104f278baa10243e34f1b8b3a1a643cd4f0f8d8e1882410c5b310413c2e11395889e0f1b14ac44f0390c2) (ReplayFast.packedGroup 6 0x48ee2949235a19211ec792454f842a19d42a75211a12e11bc79e454f836a0eac1d28345042a18ec908878d0f16188421b92250cf216042c384370a9e0eac1d283450f1229cc5618acb0e7a41ac80b83231f7d48969128f25213a11bc83f5225a44a3c5423c9074a44b11ac2428f18a4231e343c585810f1219743af967d0c4147b64129356a3871d442a251bf8cd2150c3af47958e221a443ca51b58cca1b4a36ed0410dba40ba01dc78d0f1606d431090830c8200ec87651978cc61b4a8a7c64b0c9a3ff2847d0a1210611bc79446278c52189c847514387a259ea89ac7d52bb144b6314846d28fd44661e781808bff141c318871e8bfb065c17b439387ae16acaf9427387fa4462098c5cf07f6065a02cc3d326a63e8436640058ece08f48cb929f000a22b43b180590262080491d8485229d08f694f96b3231d04c63b38763115a001494f919700b255f409885ff236a457c8a1803d281904c6019848523864c2c91d839303fa204491293df2b190166968923522fe4abc0fe957d242246fc0188393108a5632002c7670ec622b4233805925a20014103929f22fe48449578031243217f428b4005aace4adc233925d225a46fc02a8273253e45fc957921923d20c8c11e81e3000a2154a4881310a4a567a896d57d253e4aba2fec32323d101663b38763115a559c8f68467090a11ac02c9219231d01663b38763115a559c8f6846b090a4bcc2fe8207232e44d48c7915f2afa0c8c02c912d04e6078c42a888906b2104c8af52f38ece1d8c456956723da12148da45fd8ece1d8c456956723da141c24292f305d617f489a52f38ece450a8f6c1dd08ce4b0c98592f3253e468c9728033243255f48f691c306465afc28b82072449559e26d91968bff07f48a745fd86460d5c44185ff0da217f22ffc8851106515436885fea81b0bacac688491112559a96cd40d27f54a5694a92d9255e11f497251db85d20bac8ed56bf890a00cc91d9271047a47b2b59d2af090a4b928e1d1c3090a46fa8cbd6b322fe468c23e9196ad675acc2458485256d5ace961848125e555ae0188516a53f4a7c8d1846f25854a7e235847922fd4a5694a92c308d24bca94ac44d08e255aa8f2c0ab09a522b63b3876b25124a543b1929f22da0a5c456881900665acc0388051009a4a448f286792431234e469853a8e43196439056b38ed61d9c94496b3252955ae95b846b25b117fe38f85ff2ad55106a2081c6ad7b1f2c73e56bba30e1b5c8c456b9a5164a042429162a4534844914850724493f767ee9294ad6f10240cb56b5a62a1b327eecfdd253d5ace242916cad63169c28c56afa2a611ac8aa56ada2c211ac8b156aba2f60bac8b056a9a27211ac89d56a788de483aa9dc3cf2a755a962c285770a314b3698c93070a0e4b32b51d19b23461e448cf56a18b4e14642be85f090630fec418569f8fd6118ab3dc7ef0f4953eeb3d86ad0f1a53eab38c72d2ce15a76157841aad370d4c20d549f8fda527ab4bc4070f815a5632f9492a8cb1e0c10d94651a7d3ace4cd87191d6549861fa8190a1bb4984243847b24a13fde1b18ff69b8700c46e1445582e21152353c3db0d4d41961f690dc90370dac40d502d8b8241927c6c3cf20593c1e07f8f8c968b08ac78340db8b4e21ba01cc03901b50eb61e68b4487370eb40018691073609928ddc5c92375357e1de8d5eaae70fbcab9520d80be4832b49c3ef1b310b660ba82d883b318e40ec569187d20f941f18da8ad1f45cc23f9198ab3706844af54ef828653ba172c5d905c9075e0eb959a9f0f0ef47c3410f86f6043a586c017001a02da4c5c5550aae2c32168c0fd05a10b9617289c90346262ab45c5c10b8616fc68a4e639cc65a262a88e64ad0f19b431056859bbe15446f256839a261544686422d845a1a3a946d16108da458a930d25708de4982942d28508de4a32b40c89d0835588696d91732c424662b3cd15b22a611b48aa567187ae1ea2b2dc5551cfd594e1cf8395061d58ae0da962aac6316e43d454478796511ab16c487256158267ba9320a5b7582495c846f25b558ae0dc8260ac5358248b9962188da460ab04c47b090e4a8aaf8c5950b2639aaaf5c69100050b4627c82d0abc718e431d830ea6670fbc9998332abbb2f0c2a88bc497df2fbc2a88bf2abaf16642ca859318fd56fe1ea8fa706220c3c0da8f74920b06d448254db836a536aaddc0a70051558e306861b0d690b461689562ab53165c2cc85951909569e79384092432065aad2c5970b32164c64a4f5b80823d6aa6dc1b70419213642694db18c121360d081a3180120964268825109a2d72ad0c4030eb24f92acdc10b008d357625d8d5cab2b0eec1dc83bd18413d162cb859519f536c61ea817126e23d141d94dab9b5636b421e8db09e97072c7a5438781560e1aac8c5970b2a164c761558f8b7e14ca797c0171e5d562e2d9892283e30dbc33a81f0ab0b00640068120a1bb171c09581908e4b1c9486e485dac16217469f51cb8b62472aac0c3e50b921f4c3c182af076e086c69f893b12864e74a3188a321960b7c20d557b872a1f0a2fbc3fd079a17daabbd09f127d55d623195f12c0d55c631e86b0aadb4edc0b254618d36024c123424f849e5182ab0cd3f26f23beaaacd3790f355546b2986acaa970b24a315549827e07d409755438c6e18f43bb41f183e2))) (q (ReplayFast.packedGroup 6 0x506c0f2872104d61494a5790f127e6432202dd007009e40dc31790e8809b013402d825901820c8c10a900703c6420c01990f12982215c1a5804f0db601ca12acf9b0ef5078e84181e3006612ec22b90c9052220449d0825721ca18b412a94b11f363e5212bc78d0f0e095c35a8f9b095254b47ca445788ae12ee2339219211d115e876803308ae0a5c8644457809e535212ac033009e09547aa84bb18e5078e027878b0f121814841803303c64284847865908ae543c18c875f0a4a21fc86441e3a106013c3c6878b0f1248642a184670ebe0c6422b950f03c6194c13586cb21d119f685080710c4b11e486443238cea06d431d828f040e030402d878d0f161884191907500664894312902b073a0e943b3867908462a3c85a46259ffa42c422fd4c110ae0d2c14843238b020e943c483ab0b0e117c2378625068e0c8c33c8acb14e61cf42a28ac28647405c82383af074a19e4191829d222609d4515462588be11bc2bc87870f12161c3b387630cf214645638acb15821f2c8708507223d117e22f9093204e0e741d287670cf2108c84b9225151d117e7fc94c110ae22d40d7d3f320fd030612c81b51e52081c31d8675051e1e343c586211e1a3c243c68789244a06bc060428f8f1a1e2c21b91ee84b3016c0268671042a09647848f150c5251dc78c828f0002015477c93f51e720c9422f80bb08ce24b427f8f3088bf3ce4314864d0f161e1c47f88fd2742246c22f85250e863c9437f8483227a3cd42248efd0c8223da22fc0670c4a4ec2147d4771e3219343c58789051e23f436894492a1e3ce418c91be851f0a3c79242598ce2085412c80510d6e11ec32594790cf90966338821500b601340da82591ff2013c22f94c10da223f447c864d0cfb52d4477908688bf41d43c58789212619f42a186692432188c3af84672a39096602d804d0c52121c12c88db08be4e8447f86730176453c9fa901688bf096424386290f760d2c48180bb08bd1eee12c87bb08bd236e24386290c9219cc47f88fd27421b44a60845fa0260a5c8014259890e18a412c8641090e18a43c6858b0f160ec42c08579036a117c21b86210e16191433989030696236a47bc4fd06161cda22fc4870c5200cc7fe80bb12060d2c22f909c91b7405c3ddc04f11b519f63c6858b076216042bc909320ea10dc38546258cca24b4798445f891e0a4202dd04f00b6414c22f905b0a9f09dc788445f9e22016c829846f1fea06d4103863b2046153c32d845e8a9f408c7fa878d0f161884191845fa6b2419a191c789206106be1d783a50d7209d414e86791455016e3c6878b036a10dc02d905b0c7647ba02dcff5036a0134788804f00b641ac21b8671042a06bc33290670daa23bc83141af8c52195c788842f009e06bc3c6878b0f1206d4310863f0c82418c83494c30dfe23fc47e88f70da219f40f2906704d61b2a02dc4370f1a162c3c583b10b0215e43c492190a8619a438584670ebe188c33b831903ce416a026c54f040e01347888ff520b6013c326805b209e038ea8f89030696236a02dc48f20b101362a78207009a0c8c02d90071f6e013c32b94c110ae0d2c841803300e6119c847888d05ba038c160965103b643b430287bb120d038e00680451f2a117c071405b8a9e013402d88ef0c4a1b54805462591de0c8c02794c110ae0d2c36a88db210d016e026854f064619244778e3d20163e8c80786251f5a19cc47e941b00b63c027d6c47b1e0303d47fe48ef8f1a1e1c4774e3d809e512442b834b00ea013ca2488570696236c47cc48f20fd03d63c6878901e90c8e1038f291e123c04191892d1e62199478c88f91b3711dc792492d8f1a1e1c36a8f2d11df095c84a4323a92a1b4447e878d0f161e240da8f15225a3c6421b86210c7e3cb436a80c18d923cc2026c54f040e0c8c0268f291e123c0432694e70da223f478a940f1e49013621b878d0b160ec42c08579036a03048038fa3202e013438586411ff2404c46d900311de2042060c0c10cd243c47df94e710ae0d2c03a848f21b5236e24395b08183013c21b878d0f1606d431086230c82236c496864d009e03043398fa91f7a3ecc47788fe925b236c84190ed006601cc40890c911df4e8414b48db8cde420c36dc485219119be247848720fd0c8e2a7820707560e941a2866f244a236c47783231e523c24aa08f14864723bc19186da91df1e2c3c48fb71f7e3eb47d4914f0ebe149422c94ab22590c8e191892d11de539c850492d8f161e2442a885729220d2ca5080730a4a00cc3af90928db7401c7fe82771ff119be2a782070c8a19bc8038f091f463ff423d892d0db6203a496c47b00e91b6ea0d950b200519be2a782070cde198c8788f391f7e42c423d94d129cd19be32288db0a9e081c1d583a5068a19bc36d83231e023edc7d6847b28ea38f236dc5810b0e151c322950f0da223f442a88890c0a081c3c687870db6366c13582b30d5e24b491d8f291e621b54796492d8c8a24b479494b51e5924b63028645125a3eec1ab46db8c8a428485492b70db6546485a876121594ade78c929f891e42726cdc6452a1e1b4447e82071b3638f291dc47b211d3eee16e802b03b538f67808fb71f7611ec36d95191f821d847de4d9b9b36119ca4d4d9b8b020e946cd8e3d1e6243a423d85fc9c7b1e243618e59247638f26cdcd9b1b46) (q (ReplayFast.packedGroup 6 0x2c8a3ddc6190c2610dc21d85450ba21b2437091788ddb45cc20c86ed0e17155c57d46ed854e182c8b9843722de11dc8ba82e506fe186421d84290ece1fb48be8aef0c4a1464356857322ee151429384bb95b21a5c59142e5a2e610dc8b7847722ea106417291730976454c21b86ed047a45bc23b91750ee6104c33546ed8976454c233917308ae10643e486ed15521f641578b2b142e0cdc27646eda2e61b6e2aa87dd0cdb2a8c3e88ab50a43174431744bba2e610dc8b7847722ea081cb548201228a082c8b0841905ca105c11e80050eda45f4b55832525b10b9621d8aa912c615542ab85e515462a7c002948d08820b9220cc437244a186430584bb08ae1484235847708f23c4c8ba866d047a1b6c274841922a6082c10382c101aa4584b5486b1224a105c8bb82411401106625d84570db614842358479086e4894789866d047a106454d46db897614842358479086e489422b8f130cda588a36bc48323091b5621b91211e2d148621b86d5244a12ec22b8f170cda08f436d91550c1645bc36b861909d2588c54a843d0dd22a7c8c385210e561ab236dc43708ae182c309861909d20b0415d86cd0d625aea36bc43722de120c8c2841708325ab410591548dab12ec22b8437244a448424784850cda4abc95286d5082e1064b5c820b24a11b5621b92af0c32182c013801509d2588c54a89630706059436a92a70d5a1ac4aea83930e56371409046d5886e1a6c3748a010582494225dc437244a186430586b70da619b411e86d525b612ec95184e92c461b5c54a843d153e148439586ad155e1a5c96e46d7882e1064945820b24bd12ee23784bb0b5216ac30c860b0d5a4aec30c86130dae1ba495e925505761b3225dc66d0976588c58487d315351b5621b9173244a1adc369866d047a13a4b1186d5087a2b4236acaef1536148439587d916051b4e21b86d322e6460c23491908da710dc369847509024a8a369c437256211bc96946b7886e448479042fb85f61e1235ac405267119b621c843b0bd217ac2c7445788ae10dc336467d890e4052336c66d22de11c48b8466d88fa11ac8c04457890a115a335c4372d5a459232cc5a526fe3bd2329c8090de5190616081cb04c518be21b843b286918b657786258b5e4362311c4370bff19e424b4529917e12f2290c43b2d6112ee3c485cd26bd115e21b848b08f24a82224c6050c1e1ac2211c633007a51042ff434380a200c42904323a1ba59e2181c3c70d32165c3cd4301a73e179a146c7bd0d91096634293750d59095e01e8448840b16ac8a141f98bde1fca0d7d0a92226149c869418faa361532026c78d0f120a34814403b8d863a82004c009009a119ca53804d007600240fe8f19253e4282026c03b009a00240fc902b03fa42843c687890dbe431c854404d836a002402d863f0cda07e40fe804d206e40f43c687890daa1b24820404d801207f402681b500b618fc320818f0cda1e343c481af0dce1b7c36490fa835f00cc87690c9115215320c7c03b001207e40fe81b520ea420c813805b0c7e1b9c84340e397aa2f3434e8b7680b71e343c584372d0d00ee01d804d801207f479481f91e1a1e343c486df218e3cc201dc00903fa00ec312844d00a200ec00481fd210600cc026880f283620449d081f903f640dc82d878d0f160e741d281b52192125c14b93f321da43c432087610cd618842118a8f21e9013600481fd0cf900ee02886b708f6192ca7190450a4a002401d8fa9009a06bc849404d8f161e2433583430ebd00ee294907e80130134102803b00123fcc7848ff900b609dc7fe405ba00610dc3c6858b076216042bc81b500b6405c385863f0dce402a02dc4870c5200cc3c587870c92295489e88ff1f0a4e84180818f0a9a13f4a9b9012801300ec07180091e32366c071805b11fa1b4402682051e1a002478c805d29523cc44d6826b04ae198c79c941b297e3c9212bc78d0f121b4a004c0e30076016c47e86d10c9a1e343c581b5086e095c79282590cca115c310826b1e2a19040f280090a0e3cd212cc0e31e6201341028f0d0dbe00ea12bc0e30076078e79284831e29016e0718f15009a08140718f0d00761934314912d0ce63c6423386df00b63cc2071c0e30da223f442893a10076013410281e30c4e19bc05d41e38f161e1c18186410e6e13f43b7818f04ae409a0c7c629090e4fc2071c03b0cde00ec026820501c6063c3b781e304af1bb484b41e38066078a0c7c03b04ae240c1a58259009e0134102803b01c6240c1a588fd283652a4a51864d2a1e0c640c7826b21163db419194951f52017c22b90750e42149438d8071005e3e2a22bc78d0f1246d2191d08b0f1a1e248cb909284b300cc14842578c4e02ea071c64d009e038c81341e38c521e2c3c383030c821cdc27e8449271602ea02dc78d075e0e943c4866509fe0a6c369403b809a0824803803b1f6e016c060d0830db63ca202dc2091e52013c10290370f1a1e2c0da9083006601c4408880f27421b44a5490e900b6428421b86650c42188c32093f121da141c864405ba85e432201dc04d06da0de41c18209200e3ca41029037210600cc02d86db052210dc794804f0f1a1e2c0da8811101e4e8436894a921d21994310803b0c4607547ca93f101ce553a02dcf29210600cc80390a1211e016c32c8033009e1e24148880f0da2) (ReplayFast.packedGroup 6 0x4b043b692bf0dfe10fc20c803100ab5634175835910921e3c44487f3081a0d6a011c43700fa10b423384230eda0b9420c80230c4a13b2011c43700fa10b421187670eda1f24146843f0872105420c80230fe61e3c02a82ed006611bc97192e10dfe0d6490a81fd246e013c2a094c085db105421b807d085a0b9426d92a325824afc37f8359241e07f4227923305da0c944838a810b7e14b42c9940108ca14421acc0312b1a18cc1758849122e1c7202ac43700fa10b421187670eda0a3421f84150632015495f83592ad6483a1acd2bf0c16009c00a81fd089e0b7417681db23a6577c0904055863210dc03e842d08461d9c3b6828d087e1054019846f25c64b8428b9215040e07f492f9237104e5302011c43700fa10b421187670eda0a3421f8415081a008c18c8359110a220c9ef86d100aa00cc23792e325c25304ac6923703fa485202ac43725464afc9fd923303fa483c018958c8047119c14682e50832059401183fb004e005427682c52c224cac0904023881a10dc03e842d0c26119c2118767051a10fc20a82e50832009c00e8015004613b4162961102420b74a23835b277a0334445834b00aa113e960888d24650156019846f00da48dc02a91c08847588c21b823d051a10e403e846722420b9420c92250fba1f5c228866d155e148424f8457089e1754211935e889f009c00e8159139204ac227449f8c32184c30580150e9e4fb40ab84ed0d9a41f419b82bb03d2076c106428d887210dc03e842d0ee60dfc11e828d08a31f7422844578fba29b2146c43700fa10b43b9823d07060dfc3b8876b087217b441284630519113e20a807d086e47ac23791e6887f105403e8437251611bc941443988322bea20ac43700fa10b420c8479090a10e4b5c8415047a00143b692ad25562bec37f848508f210dc2aa8557120e48c40fe920b006218ccac682eb1f9d105603e843708f210e4b5c84190f9210fc2aa85570db64bac4b9949f082910fe3e4897b25d6105c5544439886e01f421684190ee60dfc1c1823d0db625ea216d2db08f2123c24292a4860f11ac23b917485f714642d9811885cb115c369428d87060dfc4c087db12c501f620c843700fa0a34b1491990eda08f417284bb15f50b9614686d308ce106421b82e52c52466403e876d047a1dc48b2872b0e5a0bec276860b002a0cdc0ed913f060e44bc174864710921f74aa94307804e0054b1e812085f701f4305828d086e58a48cc872d0e561dc48b2876d05ca106401380151626298421e8adf066e076c89f82e9225e5904090428d80fa0b9420c8437244a10e421d846b09061b548c2876d047a0a3417d872b0b6a1eec2c785d10e1618ba17dc43700fa0b942358483230a1db411e876308320bec2f28306882b1f443eb8b370a422c8a183c43708762c7c59585450f96174459842fb8aaa25ec59592eb29d90a36233830708ad01f617284190c32182c21b807d0a4a0a3423585550f76189417d8adf0d5a2cac34b9186851b0a3431684670da60c1e20c84ec85f710eca6e428d88ce1b4c20c84ed05f6467c172850d225e10fc27e8613086e58a48cc86b700fa149420c92250c32009c00a84390c3a10ec216823d060e048408f85b70706163c8b28779051a1d7c8ce83190a2e44fc10386e122b10c1e309861d06f245943bc875f0632113c103830722b2482420a8aa908a31f4455a444fa2ca467c28b913e885b0bec8cf82e50a1a44bc2858501087e13f430984372c524664318807d2306114422786d309b63c7c79184190c3210b43e487730ece19ac8d086ff0a5e2beca0088eb1122127c16e86ed227e06b4ac6867f10864da43fb86cb0d024672376c20703fa45648a4832528922154444841306a919fe305842d035a563442188490fee245c340867f0e3a46748cd878f2709127e3058027002a048405a81db227e0bac28b873d14d50bee20c8afb05ca467c286843d0c1610dcb14919900fa1b4c26d86190b7e127c11e94010ee61f7c476933105f61ab457287190606293450386bb8582112a17dd12f233e2c0c38c830314a6283416080ad05f5127e8cf82e50a1a44bc27e84670da610643e4849f09771f5c581449f804e0054231812120fa108e2da84ec80fb2bd425d8613084610dc36984db233e460c78f8f2305ca106430c843b0dda12a43c891a10a8a152c2de85d10ba60494364919d15f62bbc37f86550c6214042858b09085a1f4435d9401128e275c45c88eb106e2244930807d093d1e4620c84230da610dcb1491990dda1d9c002874d15f61f743e887d70cda2cdc1e885b50f491bb623384ec8c5f2c4c3e88b1a8977182c21184372c52466420c86190876189428c85730b621ab48cd84bb0a8a18bc3b380052d461bb2211c2e5083218643058437087611ac21187bb0c4a14642d886ad0976461a211c60b086e0b942358483230a462c20c86190876108c31285190ae616c42a2862f0d5a00148c387910ddb2cac3e88b368847119c21b82e508d6141c22b8419162625cc1c194ef22c62a042118a9f0dda13b2211c43708d6120c8c287dd06a600148c686ff064a108c8a381fd2d511bb6172850708322c4c4b9889313ba58440cf89a685cb0b9437682c522a51eee4c58b1f0aa62c4a376c2e522e610dc8b7847722ea1064376876d0ec608f48be85270f762c7c4c5949f0fae)))) (q (q (ReplayFast.packedGroup 6 0x1da48624079890e00240fb803d0f1a1e1c03c88e90952212c35688ab0c7a430c14b90b883cf1e1c0f38e9e84cf0a9c0c7c0090421059e08b816721061bbc83c4167822e00e40b386e70dd642ea0b3d0bf21ca11fc3b7801521ca00243c6878b0c8643fc0b386450c9a18840db900a82cf00247f1803d031e433208bc773007102ee76d86c31ba500ee01d8dbc8073059c85a9211007243d40b390b5022e02ec3b591230a4e438205dc03921ea059c85a80bb022d079e01e93a127be095c38c81c6817700247f6820320363cf43908031116e2064148403982ce42d40048fed0c56438423b80392246149c22940398176445c0b390b521c2045c23b864b00123fb431587650ce6447c47f88fd27be506c01c950b28163e7c7e08f7f02b6039c19e805f02aa14948228f3c8177059c85a90e108ee192c08b878b0f1202ec80d866703ce0cec3b2875f1e7a447c2929045295624420f3c0150f161e340b390b521c202ec80d943d0cce06dc23b8671022e0d442c087870b0e448c2a285271d5a1dd439887110e4a381475190970a0a142474982c906da38e205dc47700123fb4315805d0176448c52a94ab297d02ee02e80091fda11dc325862b0176079c47e8319283611620b3d0e1068a448c2c083a50756161c84b81671f821524295806920360d3c1968e39090a3cf20b3c3452246059cac990f482cf00247f690970c6a00f408b878b0f0e1924241818f227a503c88f8f9f11fe0c14073815b2742059c12b804109fa53641334639902a4f3a1a2c581074a48642fe90e10eaa3cf208bc0091fda045c87a8f3d068a529c0e490b4868b045c147c0090425045e32e8779002a19748918f3d21c200247f680310f1a1e2c31c83450c420a3c33090b5022e406a1a2c65d22463cf483690e1068a06dc80d832514de1d5624290968cbb005483680091fda1e343c5839d0756197433b8763000a188488f830f05d629121a2c8a9068a215c85a8069074a0eac3aa92190ef922a61a281b710ae42d402d906d00123fb479e80310c72447c84b958d109622ac14b90e090af00541a281b720da00247f6878d075e1e2c1ce83ab10ae43d433086210c7218dcaf18201223e4844886904b04c20bac11d8d3290af00247f681c91e790d1618c80091fda3cf41d283ab20360d1c1a29219216a4fec42b834b1b86438222cc6630f161e243af852508b211dc00290f484cf425c88680091fda0ebc2c5839d0af23d7c13384d704823572445c0eb26c60e549904889802a0994130807f2791209e1d383990619074641381d1183e21fe0ce8cb090ab005404e95ba90a300540519456888b57745e34127802a18fc7c84037802a049c01b4071806611140384049909a33e40248c8290931a6c60f4827904e067c0d08c12904f2ff40d18ca8904b2d540cf8b3a8fef088c38947bdabf258fa3ddc0cb2cd11e4646388bc8e3b088c15b82a08e27101493c470b89c60d6c69f46ed8ba6187236dc5cd0f7d1b561e4817a857f0afc9ae435d87ee0d72369c5c11a7d1ade1e693828d6b02a412f46818f9a580a1aec35d2b0d0ae615c860a8cff0dd485b466d87e65192335c37d18dd191e34c8e008c631a6c700462f88e612348b742ed85da1ab2316c5510bcd18963e496228c47076c10b461d81961ad230cd5591d2d184e3f1939485cb0ad4172460b879e10822c1c0cb2a4515663f3962286b30d64910452f87fa14ba2a0c7e725d514c623d91708a5f1f9cb0a452d8f465ada290c409054514361e894188a171dc428f45018e5a1fb423144bb8e72100409d9586893f1ccc77b4465870e577c232444f889e4a148b3429585b60a52232c6b12c0d06261ee818888730f2c21c44618812599222bc5b72c75114616784030e25113e946847b090e4a02225c38102c90be61de82f8887f0f0c9b5899a887711843c24439859e0d74188443787f6589a211c3791e99005600a8623157d10662018ff6882b170489a435ba7ee179a1acc7671e4d0d562c185f085f721bc17b42ed816a1aba0e0c3fb038108e61b99446803b08e400e855885cb0fe4a15428d8b5a17c203ec1090e6d01562029664804f15cc990401dad1a0ac200ac415086e01f4216828d087e108c3b68767002a1eac00e81fd004e015417592e108de4afa02ac41500fa10dcb539214804f10dc03e842d051a10fc211876d0ece00543d5801d0402009c3ef87e700aa104c5574055886e01f4216828d087e108c3b68767002a1eac00e8201004e14843f387c90872105417284db0b2e015449988cb0bce104c2df8aa280ab10e421b807d085a119c146843f08461db43b380150f560074100802705ca1f243f381fd0832104c52183031eba28049b3844b099a13b2013c41500fa10dc011d25508de497a00ec41500fa10dc01192e325c248dc37f94c1064a195c00e402388de4b0495f92330caa1bfca608325003b237c42a4015886e01f421684230ece1db4146843f082a1064011801d006611bc97192e10c621bfc00a923703fa015490a4015886e4b8437f94c1064a22bc428885523aa5154444801505ba1c741aa878f081a1fca00ac027002a10ec17d401d886e01f421687670eda10fc20a8027003a005421d92a325824afc176920f03fa48cc48388af0a4a14c48e991e702aa054420093e705f70bec08f42ed882a10dc03e842d0ece) (q (ReplayFast.packedGroup 6 0xd4c4af46ef802600940dd81b5061e0c34399811a8dc705c43c383dd26e11b7634c8a628da3170c2e48ede8d431a644be4695839a0832339c4e117b119be183916e8ccf0b3caf64635802e003431a465d8b9e0eaa326c4050196064a325c74b0d8e5a5a322c2a92845190e3f2854e8c731fac2f846358b9e09ec06381948c4f030c00a45fd879e16b489885fd26410ae61bf82b88c431d6c3ab805a8bfb04c428288fa824f088c09345f384461c7415b812785364dbc093825e8b1717343f483fd0f8515e62dc960708c611ccab8406d8b9a16ac3e1806d0f89153e2d68e948a9b094412d83b28a571dac1064527ab1a1bfc421891b0e8514262e686ce8a0b01fc020801489b34ce425ac395030d12ae2d585cf07ba4c8489896772806065c03f801488e70f6c51686a727461a8402d406d8cc64e8c342806c88bf1d3c3fe445980c64f42229c6850cca016a215c78908124d8a20fc4ef0b7e14d21d5c5a909d217ca1cec135027e21521a7c6870106129a00ac015261d0d1600a883086870054b04433d802a56fa19dc0151f4d0ce600a956c864f00546d84305802a3d6a148c0151ee90a3e00a8724829300540a4427b802a3e5a134c0150855099e00a8f0e84af0054397421f802a23920ffc0151e7d07e600a8f6083cf005441041e5802a0c9a0f1c0151f21072600a827a831f00543a9417f802a59d20bec015276d059e00a93b8824700540be4117802a31da07ac0152765030600a920c80e70054a28406d802a048a02dc0150c4100a600a802880a34f3c30784a6809717443a687be807b13bc01cc59d1d6500c61c391ec805b01b402d8031009600e483f94a700123f6c315878b0f0e42746b5947f05ba014447f93a127be095c4f9802d09fa1cdc31e869b219900e60368031009600e403980c10c5600f483a947f12060d2c6e18f14807b00f42a79052807b18ac0bf811704ee42b407a803d0c561e2c3c393a127be095c4f9802d038e13f416e87370c7a1a6c85241178c561e2c2c087870b0e3c6479a8d6b28fe0b7447f93a127be095c4f9802d09fa1cdc31e87611e5a151479c869d0a4e3ab207ac8ff14aa1d8485840c18012162c2c085790b0e3f447ea8629001209a47824073a94e016a036c03100b601b4a538671246a4272036c48f08ee529c78c405b806219c4025828e80a3416417590d6809f013c34c86971a69013e707869b1a7500c602d80390182012c0188201009e1db479a404f9e1200247828f110f1a1e2c1ce83a507561c44175830f009e1d9c79c404f802a1ce41928347147e01b2018c05b0182080400480311fb6014407a804f1fd1014600484851fa1013e0048fc5009e13647e8403180b6030401c804b040200c402880f50ece063c039906b022e405a039c0310ece063c1d583a5068e00241ce830f00e6416480182eb064a37ba039c07302ce0bac446418fa0d2404c22f911a82cf404c0bf8ff880e700c48348ff5009e059c408807282cf4e842a6904e822f5634422829081eb016c3b6803880a3016c06080390096080407a876d0062045c82c90d7213a563402891de822f00c423c90ad20a63ff4ac6804f23bd03d602d86770f16197c3c686388183016c3c5804b0f1a0054a6d806d8cea235a02dc009009600e41098581074a016c06085fc80b706dc794806501ea016c864806d090a420a036d05b2192420c00a80091fbe16041d2955b02fe3e5487680e70c7a439425a806c81eb00247ef8f290062416c8508051211e01cc408880f27be506cac690ed21921d84a5f90f080db3d54020802900fe12aa025c039022e012c0b38f2900123f7c3c387890062063c81b841f0fe643243b485d921e206bc85080f521d2193c0ff9007009e01b440786d103ca09f40698f76835f014423c94fe831f099c3b490f1294e428486480091fbe00c4523416782ce063c08b8266831f00e40048769294e063c7828f391e3218ac32481c928fe3c9447e8527283650720c7d4a7031e00e43b481af0b02161c1c1854517a106be1d285810bfa0ce4255931b02ce00e43b486df035d07266cd8f18831f123c23d909c82cf045c01c818f03923fcc786876902ce411c819848f14aa23f4a0d93f3294e40aa0e4c00903ba08420c7c0390096063c0b3876f0392079c33781e283cf193433988ff12060d2c0fc8f3503ce3c520fcc04f2b65072601c841f0f0e1e2402587f30bb21da40c78167039207e40ff900283f3123c0ff8f08839316041d284ab0bfa07fc02f9003202e3c240e48a551ffa24049e993d10a4a156a0c7c0091f963f6c0c78009091e3c120c7c581074a034c25541678ede189a026c21f0d2a511422e404b8072045c025804c80f3518c44e404d82ce063a025c04b022e07e40268581074a40dc81780790956123478640798b020e9427f931b00f20ce42fe41f98096045c0fc86dd206d07e601c81678b0215e43c38789083e07e203cd037205e11cc8154071a94e0842025c117001201e47ef90bb210618d402582311e5212044538343009e4284a5390068097045c03c90832176012c23e90c88097045c03c90832176059c02586e321d1012e8648009054e1e343c38789287e1acc85584a921da141c794821100e20a640258f7680f3059c01c86ef20f200240fb878d0f0e3c74243807904621acc85584a9218627cc9d088ff1466) (ReplayFast.packedGroup 6 0x1340df81de84e31ccc012944f04e20d441b6897d12ae256c4a8897912de0f8c0d0843f129a0aa4407895484e30094a278013023e22bc22b88310c36183410786af017e1ccc0da87670fe622d413882eb249249348e791f705de013a45ac1b70376100c91148afa9b61dc40db81b5042122a6092853490af0f9c1f189c2901f06dc0dc840510ad1d4e1db83b913e91c862e087b48dbb1e0c10d86c303c110763ed87d5166506262dc818885d7257c157895084eb49dc90182eb249109c6390895a8477053c4f782af1449053e15582ad13f902fe0dd81b5083a0e5405f8375061e4d2445740bf84761e3c20e83f907ee0ff430d86150c1a02fc4fc8a8b14461b2c44686af2cad02fe138827502d608ec3c7814f083a0fe41fb83fd07c21ccc3a985c9017e0aac4fa88a914260f0c69f85972b0502fe20e83f9017e2552138c27502d608ec0a7841d07f20fdc1fe83e10c361854399837f0d96083c33886790ea61b744f78a351452165c3e682708ea72cb45338a1d0fae237a36ec61b0c1a1e3c357873302d6172440787530dba24523a9c2c90ea5203e10788a90d8649fc3b6927c8ea71e04a31893b065b1f2c69f42758476053c20e83f907fa0fec4db89eb13760aac399837f13c6083c2cb87cd0ce219e44e5827189c61a646c7423b883a0fec11d89e70cd6253211dc23b017e10741fe8982847710741fc8271147219ac11d427184e21e0c0b5841d07ee0f8413a832d2b8e1fb450c954b150d0cb60b5895b2a96254213aca630fda2392138c5c91276189469f414f883a0fe41fb83fd07f622d446b814f14322ccc53189e7150e28e42e083bf02d60b244be88b72b8d053e20e83fd0ea6053cae38982829f1d4c20e814f2b8e08ee1fc8954829f235c3e6880f0b861d4c2cb841d07ee0fec1f0801b004a236c3d98e9711d2571c0a7895b078606dc164823b245e0cb48f1423b82d61e040db81b504ea09c48fa8897126a254411d879a91d31d4c47248db901e1d4c46d88e5ab8e255a46dc781083a0fdc46d95c712b5236e49d816b083a0f8416494632b8e2542407c41d07f6274a3a9c8b5083a0fe41fe83fb0c361854306945b0d5e1d4c4db89eb13760aac4074753883a1f2446b8597116a0fe41fe85c311b628744fa89ef078634fc49d93310f363bec5019611033e1d4a46dc61b0c1a22d43578615083a516c46b83f907fa236c5338a210dba595a46dc16b0f9210741fc83f707fa0f8446d88df878e1e045458a3b05920c0c10d942491b7186c30686af0c2a1074a2d83f907ee236c44696571445236e2e1816b083a1f241fc8a2f05920f1c33648d7916a1ccc20e83f907ee0ff41fd8a13165a278c5418a3514ba2c9c0b585c905920f0cb1188b78f9219b245ac7330e2210741fc83f707fa0fec1f083950fda527c3d284630b6a22d45098b2d150628d452e89ab29c22c3c56d87830592086c1df883390664cea45ac7110fda118c0098021083a0e543d285b5016e0094a4f812107f20fdc1fe83fb07c222d445b8a67151627ac51d8ae713662c5c1df82c902d6086c99d809301ee20ac7a0845c916f22dc4df819f132522de3c183bf116e273c4ec89c31376261c99d82c9043640ea45bc19f2b8e252245ac41d07f626dc0cf898c915f0dc410748ab914e286434b8a02915328643eb8a12914f1a6434d8ae0911b1a64543441da8ce517420e94da90af032c14d40bf836e06d405f484b89d651a20a8c1b7003600940dd815120e205521c6c931126a218445190c1071a106a422d323284514b63f2852c8e671ccc4b5483192a225f44ab860d0026009430f8737023e25bc22b871912ce558c34e93188eab186c30a87548a5b006c01285cf0a591d563e187550f7d208641087d915fd208655587cb156120562d495cc9023186c30680b507b21ab4b15480f8d861a6493a47fd836e06eca374753935e1a644c6473387061ccca6d82c5152d1cce3a987328f170e0c0b247338e662bfa3a9c78b0fb2274c98a95bd0e661ff43f296910b9e05cc1de861b00421f143a985a7269a13a427584a7005a163c2788a4f101e106c44d889d265a4cc477d8a7515ce205c56a480f86a629e23a9d3150c36185436595bd2d220ef4206860d0c3e1cdc407841b06a220441a98753144629f4a6d86c30e320b0435789f90d324c4a408c351262a004c0128a671442536c0b18165058204f409089f514b2501c34c9054901f22749988aeb1336293a3fed3152b7a173c30d86150c1a004c012861f036a197414680db0d9a1ab439b812124425a4457592cd24521a5c52491db0e3210fc96686d926391fa62c186cd24411e2e3c58a4f033a1fa4582819d0fd21ff41a88dc529b60aec504816b0d32560451747fd86a205ac4c989b329b60aec160898f131a1a64ac047e98fca117c2a7899306a626523c5c7d9033a0f9c3e283bd083622749988efb149e10fc3c547c5854e1e361c194da8f17268c575879f15991dae2d396048eb71f94290475786da3d423aac4070d991cce3f585ab0e660f74b0385f5030e13343f596070c361834aef86b08e6725ac3aa87332c3e1d5a399c7eb0b5650b4437960507061cca3abca97033a268a3aac7eb0b5621bc4e9475395620d4c54547338c2a004c00d80250c3e05643af8161242e0482291c1430a451cbe3f595ce8e4b1744a18472192ae))) (q (ReplayFast.packedGroup 6 0x53c4838902821f01f4206861f021e163230fc40d00fa119219ec91113c6566c4bc430d87aa0e1a03ec2c500f905b620388e880fb01f454b416187ba1ea203ec96b061a25ac03e8d1f0c3618541aa85830d9a3c9c3b3890480fb25ac54b807d1346068c1868af680fb0c3457b830d0342274c1c1890502da1fcc03e81610c2a187c0b18779027a1d7a03ec60d0c3e0594b1a807c82db0cf43b6816c861b0c343999647021d0a1610d828491f323e455287d9164d0cf61ee833c922b2184498946c920b0e0c4824911ab362532483c9fd132e024c5484903944a27f45558a9104360f1c34e94832c0524061e396030d3a56da47fd12b048246c247ec699266923e63ee87d71555107620e90a28ddf1bbc39948f78b2e57144cd48ef85921fd2474c3270e65237e497893510ee228cafd441d883a2ac43e68aaa851f0a3c46f48e5808a147a46fc5b302ce4cda46dc7eb2a55235e31e812127125542013c027032d22dea538214916b185c35848b38e920b5c1a4477f8b3e03dc28944c18d3a1302002c779000a1dfa457c3dd2c6112d60ca81930ae612d2456c48100e92046008800d02a917ce1608ea8873705d408b839a83eb0ffc111829b03ea1e1c1ed85f3022e05d487945f387b61e1c1ff822307364fac2f9475d8ba21d7233ec1bb1021107e2a8841e8a9b00242a6442b8baa10aa15cc3f9057110de1e58436860f11e4183447f88fe19f23aec1430eb91f1615587c481cb15f407246d38fa21b4a291c36f0a4512ae37184aa88a30d8c22844cb8b9249820fcc3a103f1117e3f2845e869f132c1a748a78d463c2a181c7d7060522361f58fcc85cf0efc1734233848208ca121c3c5048509f613e88b290af40447ac48318f0e3ec21c5c38b222107863c181e081eb0aec07a47fd82d656023f4c3bf298d1f862e2957286870f541a147cf8c6e514a3e2c3c71f2503962c480e4875f1754ad341d98c6e07620fcc3af03f118862e886210f851ea63ef93928eab0ff43f382a28c4f52ec313952285ab0b5409a947a80db1f84036427587b61aacae041bb87b609d40dc81bb03be1d4e3c394368e3f16847c3889c8e2f101c1d946b587b21ad204bc61b0c1a06e40da825f012e58aa38ac3790e651a86275945883bf0d7c0ef8465861a16320efc465072a186c30685b92bbe0e1c35881df0f5116363c681c282a3257c0a8894888cb0e543c6830d067a0d7c0e1c1c312bd05b62dc95df02d90d7e3f6962286ab186c30a87e8867b186c306846485eb0d4c16482f486571cb490e430d87261cca184c5ab28b10bbeabb8e9685d71f3440b42718e9e22d20b0c1b703761632087c96b134606744e9873306f64e340874151833a2532087c1510b9a268c00d80250fca41dc1778159061a09c40a887e50b9a268c57f82ef061a1ccc83b8789036a0dec087832b004a006c0ac819d02c2276417587d906123f72195d3710af60d52186c733004a006c3f285cd20ee0564186831586f6058a186c3950e661f942e68013004a06ec0da86ef061a1d9418a930502350c363f285cd0ea90bbe0a886150fca488430d96b484eb57acb15420f86be3d5a0a8c27512fa0bbc3e783e90e66083c1a882750dde0f4c1ca89a304e22544350897502a23bd42e28739252d0bbe4c18275960a268c1078aff06a21ccc1dd83e90f9e06741778275061a24ea177c9a3041e0d4457f819d05de1f3c39983bb262a0c3449d8af11fb228ba186c5a5037606d441693310f323bd4388869106260c3c07983d302f6023418688a71df6280a186c4e910290bbe3e783510e6606dc0dd81b513be171417583470ffa594c4dd87112b2e0cb2175c351003600940ac816284eb185430f87390ebe1eccade85c513bd083e39989a30c36185430f896b06f606741078b211666279cade93150ebe2a1c51c86cb0e7a1b0c94d420f934625ac0ce873306f60eec13a83e90f9e0bac10795bd136e1f149b588e0841f268c399896b06f6067413a83e90f9e083c175c5a5077606e40dd81b507a60c3c186871101e61e6417c8933054e202cacc825e841f1f3c1f483bb041e1f1420d420f9136227499693311dea083c40b88e1142109d62d2873306f60eec0dd81b513d656f498a969114761f64156942305f222743889331061e23841e98a1c84e306744a685cf032d08d62e78e06841f22344fc41aba69a169ca8b404d8f1a01340d587330385077e3b6876f041d070e4a481a312f106ae0268379041e077c30d860d0dde0f5c35783b5072a0b740db8013004a06d413a876d0ece0c4c9f3811b035613f4138924d2492106c80e91f724564084927863311361bfc38f89191002070c4468235065509c630d860d0d5e06dc1388053245a0c944ad42758c36183437783d70d5e49ec138c6a112a1077e30d86ef072a02fc30a81b7037208ec407829d0d9247b420987e50b9a22b43e1404d8026006c010804d06f20f54107833d070e1db439682712ac6104c0ef929884e3558c93d81df914e25420d5c3e307ca215c4078a22809b09c42d988af0e661d4c0b6897d009a255a0b6c61b0c1a0f743d483870d6101363c7804d017e186c30681b50d5e254435082eb04e901361a8836d0f0206dc0d581b512b625444a2897907c60b240d08597129a203c4aa82a90436508c17c889b113a1c5c38a845d266205b40b78fef1f8e) (q (ReplayFast.packedGroup 6 0x136c2f887c9129a12ac5498dc513fe1a6c37187eb15591b8e21784330b424dfcb01465989562a642e5894d0cb21c543aa8ae9136a1b8c3f78b348dc705a42728ac909be10bc21a84330f021a5c37183c9097a1f2445d88bf2c3622444988b190e4e415c4f68719086e29a232cc5cb129a1c54255895115321eac3c1894d0b961394217843508662b3c55e84df12ae12f445d88910b9219643f7c5ab0fde17c24abc6910d2e229458049558d2e4dca4a8c16913491c562c885f109561c543f789990b462a4a38ac7151362168c571494d8b9616a42f8890589561fc454c44ff886a10c448243afaa4613fc1d749498186030422b4947912242ca483c0f50a3512ae2558947120e013456749478956251c2d48ace928f241ca2c89a5033a27524a2c387101e0f5452d492d8b3a1a647c3893a920f12ac2748ace909700b42c7480f885e10d44cd87918e3250a23a8d48d0a8e1d4418b478d8aa60bda3afc6532b711b6ea5e88571e5e4dda350d5690a2112ae36d84ab02d617243c68b010f22166c2d186a10ebe58fa3c8c4ab02d61b6c2e4878d16021e0c21784350866224445d8791097e02349c486a08f2312ac0c584e509be0bda3c6c4350866203a36dc84b11162c04496878d120e212c272842f08621facb31969f0e46581c388863d0d224abc18287910db6012cacf47918b5a2c643c8942d164924b63c687c92c0e1a442318711109610bc21a84332cc62bb42cd84bd117a231c82f85148f2310bc21a84330b36154c25e87910a1d241e2728abc911710bc21989068f1b1a84255c88b134a1e349c4808d13aa12ac2028401081213946e2842f125a2b2451e8a1f09be1a6c1dc960b1f32218a496c7d3146229ec50582ad04361b0c34d83b92c1624660f0885a8f1b1e3458049178d721f94910478d89ca10bc21986970fb216841de8efb126222fc3c684bc9117275444585a302d22464478931514620ab498a86cf0b56173c2178b0712da1b0c9a18a7b122e2bccb33948f01a6496a48bc783086a10cc48b49199116212c3718b0091171f6444588f11601245e2e2957f102d222e3e487d30fb227b44458b34922316ac2f8484b89ca1e3626f8abc8dc710bc21986e28d4306744d246418d221902272c78d0b9e1394275945911d21a844258435086616442d685ab160e171456789a516021a5c0b48d5e8d4313ac350857515e617d44b6890f827a52343b48162920f0ef42d086970fb24dfc77d478d8f1a2752482c65311a214d2481d6030d3a23e649888bf098923a627593c091571fbc445c5ab10dd1966217843316022c1c56789d50f961a5c1388659134907d615b81f490432b5cb2089a88f1b20843f5878c9113258454e96011331153e2a789a48a7710d4218873d0a7521562d685ee8f1b1e34425c84b153121463c0842f086a10cc2d0889111761a5c262483195321d54579478d8f1a208627585f4901f168434b8d5e89cb16a4272478d8fca1c9c4b6819d160205ac21a8433134a371450586991abe16842ce8acf0f3e2bb23afc96d15da04244d2473381e60592393c5c9160d1c562d285a113411bbe34b8ef48dc71a5c32c4571aaf215c235fc71104090a1e0f4836d07fe486c14382a48cfb0f5c3968fb88ca710cc21a88228c6b0ffc55c44f38b5e1cacb528519208613cc34f805a8c4f1bec4878e968c43018c8fe461f84ce54a4045461b81f6099a1d4c2b30ca1076633a81cb264e07641d482270e4e016a30ac3b92d3918362e085c31a1d17f609d966902ba030c06380f48b1b05c4445858e8af31a443e496068a5b0b24aff4505880e0adc9bd4473abbe5904224960688cb032c14f44538ca624c220ec7e50db50e767e781c6851f18f4343805a8027004c14741f5802607d21cdc01307350d560098620868b004c31343438026141219ec0130c690ce6009839c860b004c2294291802611ca13dc0130af101b6009806c84e3004c2fe426980262222133c01310a1095e0098854802b004c00a423b80260d1210fc0130685079e009833883cb004c18241df80260a420a4c0130291070e009827a8377004c13441b98026099a0dbc01304ad06d6009821e831f004c418417f8026079a0bec01303c9059e009818e822f004c0bf40f5802605f2060c01302cd02fe0098116812f004c07a407d8026030202dc01300b500a60098028809b16a42f7857f0d7d00960c08183072a00862b9819680371dc4902401380fa06e404b81b50d6a01340108013017e006c1aa85d900fa10740dd401b8bb202fc3f9807d0f1a203c30d861500360094a5e827102aa1b340b6c74d1e4d053e1f9933c809b008404b804d00fa06dc0da87150419013605f8aa5017e01f433e88f9009900860a780968027025c0a7801300fa06e404b81b50d6a186c30a860d00360084357816d09d613a445593cf24b2498c17b846b24d905b604b81c3004216b4733402183be025c05f833c8027025c0e181df017e0cf403e81b9036a1ad43c480bf0026006c010816d0475077e03e878c838701f404b867d029e02fc41081bb809a1e344af415189ce037a0a7c07d03be1b8a087c5ad291d02fe03e867d017d025e03e8097037602fc232409780fa043c04b878d02a1025e03e8096821f01f40878097817e0f3404b410f80fa203c0878a250f1a070c2968733046a1c5437783d31042) (ReplayFast.packedGroup 6 0x41c07d810501e610c420f8125096a22a43ed87cd138e14bc4f644b591f612d21aec0051622276c47d89052a4629fc2c58b190e7a0e3a139c005086a10c41398b11162a276c56985bf06ba44640c08025153a0f6409287db141e14d49cc960286bb028c04c835d0ae109ce002827316522b744f2888901460264428835d154d2226002842f086a4d940c08a5f07b21c6450a850f284e249a428c005085e10cc04680a3013202a40e18a150c9a1a7451b84c51de24c92139c273160216fc21a84310ae24d940c083d910a2234429a8125004a271c4e087db0f1921462178435069a4cc42878719149629044fb87db2c0515c604680a3013202a427f81c3297a2b3c505842f08661a7426288bf1262580c34087db156513fe2178433138e26e44e887db120509ce2178435086210cca8391190ae60234051809901520d744f489b913a21a7426288bb117e233c498958f0d021ce413989ec86bb070c010418d92da1afc1ae8571160213fc3af842f086a4e24b1f80f30c3614440c688c28ae315c435f896d09fe1d7c1ae842f08662c5438a93892c7e023430d818d1176138425f418d8b8e05ac21a84310866233c448818d0a6915c635f896d09fe15c43afc5930b2a2b4a2b8c96d0d7e13fc1ae857111862c0421784352c7e03cc28881a1111115c627f835d0b8e05ac21a84310866233c44885350ae24e2440745718ae258fc40745718c3606362178431031913fe1ae85c702d600142178435086210cc5948b1115ba4e24b1f859b0c3603cc28888c3119e224429a818da0e606340318f6a86bb171c0b58005085e10d421987810ae24d3c9b287b90b220234448875f09fe22ec4948739024a04ac1ae87ef034228542a78adc8fdf10bc21989ff0a9e2a4a1aec35d25d629dc7c189fa8ae31e3c3c085c702d610bc21a8433104656443f7889109fe0f3c46189290256251c288857101e6292c0c0808d10a1251e1e78a570e2a0f0c53f91010f923bea411c005162215c452f46bf92da16dc3cf961101564d3c0c3938908ae02c41cb839501f612ac10280f310461afc4e387db115112ae0c3839511f6064c26c81390956070a47dc0c711f52416b34838511f7030c01448a9886a276c01c89c08d7f16fc079842f086a10c44f48b15155a0d142c98511166a1afc4618783071e233c39c873d0a6a2a24092836f0691208e2df87ef101f068455647ef82d6068454e857114811e362ce880e8ae31e0421784350866167438c85708d4310bc21a84330b261a823b5c1c329791c9e1c284010b66064c99c81450afe099c30f84e4870b031c1c2438f8b7e10d4218958f0ebe20141c796448d7f1f6c3ea8b348cb3033c5de458b962a1f3458c454f8d3a131229dcae9102e29da29cc4392a4513960609432895715fc30f4439818e2522010c3fb0042541a17dc437049d08160028af8826352f49c4963f0686548a002c205160e0014482854e800b1964102813105f610e44c28727040a04c417d84390b8e12ac0958a8d07ee0494002859f02d224141b391012c3e0e5c59a876b069112ae002859f02d21c9c2178435086214d427f88d10f020d3459a86bf0a1d10e62e380050b3e05a4393842f086a10c46df858b0e7214cc3af88d10f020d344bf85112c7203dc53242fb83160014272878c8263241439384e50262273447d85f512a22592098c0050aa627541028b070e4e00142188131024a167c21784350b161ce429c88d1069a144407b896d2c722942102c727000a10bc21a87830cb2171410281690b3e12ac46182fb0a76154c4a6875f0a22143c092873d01e603dc3888131138a10e44e0453b8b8a1e0c32988d10e4e13944e68131024a14ec53895bd12c90bee272818b05ee081432c85c50f0600142cf81690956230c0bc8727085e10d42a9894d0ebe1444092812b0e7203cc411838102b908164d282052c221c9a102c9550cb2171448289470e4e0014272820505f61fbc55b89a10aa616b4138894b12d11fbe4aa86590b8a1c9c00284e5085e10d43f7816b12ae22ec45e88cf118e22a42d682712a0e273407985530a2122a6393800509ca10d4218899d1312154c454813092af251c2178433114b1a5c25e47ef8cb217143c189470fdd0bee393842f08662b8c4d8913304e202344f484bf02d612ac45d42058cb224144a3800509ca16ac102855305f5081639382050e22229434885c5000a10bc21a84310866143c46188c9119e12ac45f853502d612f4092813113a12556002859d0b3624143938b01159e2694b1e9468928f1c9c3f8894692971c9c002842f086a10c4a8383cf01e6440428888c3119e12ac299816b0e7a27124a3c4db0be9208e39380051296257407b835d12b11dae3c087390ebd12ae21a84330f0617144484005904612ac0028ab30ed62a72411c00515da2c1c2e695248ebf10d4218875e800b1c9c4b6800505fe2bb2002c0051349196632c8af2800b196439380050b7a1714a928b0a800b25b4393838112aa2bb43f8878309ca527c4ab800507ea2c040b48783086a10cc2d28823111e24ec49990eb0f6500160b48435086627344f480050b4a1c444a349578f962c024aac72711f625b4a34895181a64ff24a6c7830b8a13fa3f7c42f086a10cc2d089548e4f12ac54c471595a60bfc4b446598b9619642d685f10fe2172c32c85ad0bde)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x6d44a98959055e054e1a9843e8227179408983cf121210bc4c287550fce25dc12795ab129e25740a9812b23d1044e2f1898512c206844a7958b0a72254c0898968814312f42cb8781004a10d421985db0bca08fc0508929112205ac38a85152a7e1ef4255850e8e2b165c21984350f0200942ed84bd014224a4448816b047e13f438a40a18bca165c050818502120ed43cc87110a3d1c563cf878c814308fc2f280a103421454a9f87bd13361c5453447bd8956276a38ac5511336296c23089c08a2b2ba44e88ad308c2154456b423f8bc617942ed8597047d0d16204834489ff509c28a40a189fe028423087150b861d544e3471588c217442cb8781085e10d42198755153a2a4c4e385b7016a54fc0b589ff148222443a683c70e32230c49485150f3203cc3e4957b2641028627f8ae9156616dc05893972a0e028407d83810dc7593c01444ff8a5214bc5928551163112f601284ff09791afe579855115d912f657984bd12da15443e685c10b2e178c37187150d7d1e3656989d104e70614a628397072a028c04c82728e2b157c56746e38e2a08fe34b823e8d7f2a7454993bb022627fa25ecaf30aaa1544b0880ab0d7e12f40d08a9d298a258235fc387072a02ac255897112ca10e427390d1281112ae22b80ab0b6e12aa25ec6a1298a253a255c0b101f612aa11fc42f086a10cc25e88bf126208fc3cd46a193c215444ed45299542154454e44ff92da1f342e085970f0210d421984ff030a3e241ca83b50e225994294879889ff25b40128aed0b3613fa294c929112205ac4ea44ff8f9a17042cb85e309fe14a42c5c10705a24d940af814104cd14a63e685c10b2e1e0421a84330a1e2244494899b148206844e0450f885e10d40b589c113361c6449788c70a2a03cc3c544ff8f0210d421983cf2c220e9427f932d112205ac1c08d65065a26f227fc42f086622ec494899b114a292a1d2c3732c690c160d0859b13b508ee2e984f10b6605c40ca933909b2045c1d29504831b086c0a741138d3a1b8a012c18d134a0c1410286a1004a2bca081c3d92bb50096081896d08ae165c3e685c10f0610d42198025022605ac0d08891125208ec1da83d9079e1e6c4ff869d152508ee01281130b2e10cc21a85c10f0605ac448892908ae0604054823b0606281211dc6811415044e22b85970f9a044c0c0808d015208ec27f411388ae0f3c1ea850f13821e344ed4025827a5994b338025073e0e5435f41038b821e0c29480f30b161ef42d984410206044c4b081a1129e15c62e988fb032a15c426c458b885e41ec2c547bd953a25c40d0810501f6276c47d96668a5303cc2cb87cd0b821e0c21a84332c2208ec0b588910b1623acb0787148477165c21784332c2214a488c808d0152028c11d4529ac22165c21784330a52023402080a90477026411d89d113721a7447c86808a5321ec4ea85b30ae61f341fd81c12022030c0ef85288d4325b41828205134a063457987bd0fde042407985c10f0605ac3508aec8fdf58fc58047bd8b821e0c217859b13d258fcb0080f313b641ec350459b827a5994b33839f072a166c01286bfa642028c2ba80f111f5166e08280fb11f5162e21a84330b3a55a421784350b3a14422b8c099022d143e2d985972b16060c04684fe860b26940c68305160e20c4580800515f2143c2afc4e11115143e0d087db0b2e143c4ea8acf0fb652f429c814b036a14a6528878d15d9143e56b89e10a72251458544c5ac060aa4a65435d89f2051c08094f2860b0c143ef8b06860b0d74182964115d10c160029035098a14a423183052c0d13161ae84c50eaa2a62262caa12c222b5a1aec3dd000a10bc21a84330952157c2b8960708c64e4c348871106ba143c1828b1d098a2c2a2b8c7ed0fbe2aca2afc0050abe1f7c5978b2509c215c458c84f10e56522c4c245718b2a10bc2198571295a12fa2b8c42f086a22f446387bc8abf0f74002960708c64e4c34887110a1e40d4182852993c2068458e450f89520d74002842f086a10cc5978b19098b143c270852911910c16391863d085e10c4025830525450e3e1fd850c831b269435f896d000a063417f960127760614a628397072a028c04c8273071e131457185951651131600285970b422b721c7c08d000a10bc21a8433071e2ca456e89e5142a1e040b585c70d3a224445d84c4871f023421a84330b7e0e3c0b5880f0f02068444888bb0fdd153e0ae8533826a04fc133438f8ae227a2139cf0711f6070c0c9418d92da1afc0c68273271258fcb3b809901f60d74299854f13b604c447d890503862c64a808a7f0f062a7439e87d5071d153eb1f80f3085e10d421885111186233cac789d50a6b58fc07d967702622414583873d14f514ceb1f80fb01e659dc002842f086a10c458889e50a2204c448288c3165e2a1446785c50e7a14ca1aec0050ebe2c442cd8adc84e7001413985910abe1594ac8934f10462ca2139c005085e10d4218827301e6041407d835d13d22ca458a88fb120a1444a918a8911862cd4467873d2b1d0d7613980fb020a03cc217843508661e041ae85111186232446688cf117e203429a808d0152162c4e8854f1371162e0548099011a001447d81c32a0215c43f7885115b914d608380fb020a03cc002853513ca297c48284b50f1a1c64542815b0f920bd47c68aa68a6b) (ReplayFast.packedGroup 6 0x1a5ca36404b8fbe012a4bac5c319cd25ce2ca859317b520ce10d883292e31a6c4b8496f8d3615b22b8c2c929a5045e5e081a116c62e3c5ec8bc10e1e15c44b7894d0ba62fa44b9823b018e030c0bf84e5072a028c08b819692e70d740a6897317620d4c5d04973898a2ec45d08be316f61c6416483d901525864749496f8f921f543ed852117f515c62e987870ae11c3e5e0864583462d222c6c3b90c8913161de84c489b302fc9b3423b8b66174c11d80a309b10d762e9835d0b1a028c04c88fb022e06522c6c5d306ba044425a811711f61c3a2b8c5b9271259dc4b780990ae2045c2c684f9069e22bc3b0854890670f140b482c9106504461ea8111030125c615586f892df174c3c396070b724e24b3b834f0b1a15c2398c6971b191c3e99c83a10e1e1362252d0250e62016a116c4a5045906260ed8045008606224b6c76929d125ae039825e8d971a1432d86ca92d30df410a49678ae652da366cfd70d9922fe2e88fc88d9b22fc3664965a7aa151a189c1cb0625258e32f821484d301cc134496198f6155c64b495f8cca470a4aec0610429256e2b9857f09ad2566302953492af0104a4e49558e121c343bd495382ea4f5a4a8d1e104c5253e0e58f5d26cd25362cb859517bd252e3b384968e0f1c1c87340af805202bc0454949a43e1d9c330952f0a95251e1e183c118d52516247848322e123e63ee88f8924f113424949038fa239f247cc7d10fae3a3a127c4f10a8a019ca52418f849e063a469c5990b263192466c5990b263222464c5490a8a05048f94751827a174c3a848c38fbe148245fc22704c91c5e3c482230e2d182630287370ef5181e1328263008a01ca16dc6050c12181c16d94108d171a2c04384a6917b53bca538522917715d4ab2468f8d1e016a354c6a90d46016a188c7610ed20c42298d2d508fe14c495048b987d20fccb4948b597760d4c5d5470f8aee022a27bc4f70e1d22a61ec8fd2813f027c44542b386ee0acc0e596329117050444540af813e02ba452c2230566097a447c5930b2a33d228ec4f10b5e147226ec4dd2801222e09b802891131f443eb8d1a90a3097c131863723ad21163e887d717f520c635c816c904f1b4c270835a90031b4c15683b706a62112301c8010c05208e2e086d309c64fdca004313904e57941894821838a544c457860911690a2eb28828b115d203e0f4836b27c920361ed939282ab055414d46a78d4e05f23ffc8a700b502be05780288ff31f7c35392210ff217b2148c7df0d4e0a4451681b90e965a5a3fcc74503711fbe1b6872d1de51ef61ff9616804f04cc07d80268f5b16a4b02479d8c1250ea3c6c8e11afd189e36186268a770fa429d475fa99e392a3acc3d929f91c56a40891c8d7f1b0c0a746a18da60ad69bc899a84730ad411c46638d2e1a646b6400b8b3a51b2002c0050015194e00288b88c0700143014613800a1ffa2f2c0050ff1177e2ce87190f39157e1e38f1a85cf4cc43c0946d28421594173453b87ca379a29ac3fd0fce589a17dc7e705f514a62d587eb10dd145647093510c29143e049932489830ff430944358fce571a219c3f706ca182a036c3db00d90556076806502a910be3318fd70a050f461de87d9055a24921d6c5af04ae537a0cdc66903350b4e169805a840b139c9c841b587b64ffa002c005040a068c54c81b507a20eb458084b312d90eb60da83d112da1e041fd83ad000a08142cc8169086a10ccb328381085e130444789411266238428782bf879a0afa287c3ad143e34fc4f844c1840a16fc2e08b24885f0fecb328781075a0014102859902d210bc21a8433057a1874326936d01961eec2de81390266223c4a0965d09b6035c046825715e6282c260853a87a3001410281a3033e0eb42cc8169086a10cc4e389ed129e0e043c185c12ce6223c49d89331a7e26f41fc936d144e26e447089e8836b001410281a3033e2a644ea896d07fa1d543f38a27297a2bcc2f68b01024a16fc39c81b4875b08141d687d10a1d0eb600282050346067c1d689c7129e0ff451387d713d10eb63e48205000a068c3c485ed08124884a5e952307a22a6421b8b01067e0eb21e8c7d704090eb60b983d107660eb4042450f800a08140d1819f156627b44c284b30fae2cd225fc2bd2b8d066e9d893f500c6066a16bc2d70f5912f615d967e8863100c3ac87c6860b024cb0542d389ee0b4a127c687274506d600285a50f0205a421a84310866234a012c14903250016002802515f102869b082f4804b26940508b0112da06d401283052c7e4e2425e85290c361fb41c08e3b049d12f69c4845bac7e186c0a094ea860b06d401284bd0d7e58fc9c4859b0c36116c18244bd897a17043c181b5004a10bc21a84310866143c9c49641011a1d7c83786531122178c0d0893b117612fc35084150a6a2082287d389011a0f742ef85e303420e1c2e08783085e10d4218843320de194c448893b1176105425f8739203e274225ecb07004a02840da8b01097a1afc3ef804b2c0e1994287445b8aae116c17b450f87ba1f7c02581bb0d0a09ea25ec7df049f10bc21885e5255d08fe1339388836b0284580960112d9044e27396a509a1028601284bd0142044c0da898512e21d542a88976836b044c4c2896112e215444bb81b50342253a0dac5d10fb610240a6901112ba0f8c2af8969016a)) (q (ReplayFast.packedGroup 6 0x23bc3a58dc501d91d2e3f582c124fd01b66e285cf02e605342009403032e030c03680ed97d62f942e289aa80db1e1c2d583db2baa1fac40689392cbe4e8a02ccbe7262a05cc3c49523297a10243f2845f018e01b491085ed0f461d2c03d80ed00b2089c1d983b5171e0ab45d88ba106a61e543ec8be88f2b508c44d886510fa2232382cdc5067755545a440e997822f645f380e9130e1e3c359833b16f64c543ca83bd0fb23bec49888610d2e4c542d686cf171e0f9426288ef21ee1c1219dcb7b17ce4c5419d8795971e0ef43ec8efb1262218434b879526490cee22f833a930f14a45f4479581262d22182c7952c1503a60748bd882031b0c30c40e9978203a44ff8b6281d303a43c78be7060a1acc4f08b630f1e261c5bd87d90b4225dc494932d103e1ce41de86190d720fa42d6893511460abc30a8351171e2aec5d8832506a62e8415d810103d648b24f0c30516f61f641de82af13c2136c49286b9171e592c5f549e18b5a399c5f5430593f22f043c789870b420f941de87d912ee24c449a88611146508c182878f130e16b44f08b62860b0c144ffc19d16910c165aa8305167127860b58b7b0e0b582c3e2808d0466061c1ea8ba081d32f9c4f08705177e2de45c68bdf16c20abc3c3819d168e05c41ee93892c7e23c404680f317c21f4c3f583932cc65a7cb038473173e513c38887290e461a4407495f503fe0d4c1ff8bae8e0b2fa45f38bc116c62dec0ce8b49055e1c1434d87d30f0e27840b883dd271258fc04680f30fd60e4cb31969f08e62e84a2787110e521c8c5c780e92bea07fc1a983ff176127f606a927a93c327845ec49fb8d3627de1dc885c93c31c144fb8bc917062dac4f08987033a0ee42e487fd16a22174b308ba893ef2d8c4fb87d3178127e615682ab16e927de4fb869b16f527de5bd8eb112764e745e09555264a52b45a4489f8d361ff23cac89f0b191c165f588f117d10dc60e583711fce1c143ca965293eb2e1c39e8b9293e72ec439e8be493e32d0439e8b4c93df173ca9249e587fe07a41b6816727c923564f2949282030f54755810104ce061a435c8d510d51d4e38c82f282ab05543a949ed856e4dba328c2bb0ca127ae95992ef090a464a4f4c31701b9279622c89e48cdf5884216866e93cf2d0c5e180f71739279633294a7053d197e24d865f092523be3618bea8eb70f0c477433b8fca48843ad85ad06751c5e0b883d90e2d10763a6841c93c727845e587d917f527863e587d317911fe69bc86ee8db716844bb433b8baa10243c486da864f1f247f043119b9e0c0c691408587aa1e2420485d513ae52f480895231e5e204419d832703be021491083111e4d0446a5e83852a460514133811111f510be2cb946c867f1fe420492210bda52f4217807b067e3e82417c82b119e1bc2393c7d71cf510963e4842482ff0f3caae4149870a1c9c061817f09ca03041cb80a304ce05247044561905620bc2b0889093bf23ec06b49dd819e4e224edc2af1949275e1ec80a913ad276627095c483ab07540dc49d7a97a548c408807d0301274e065861d070a19342b9857f028a187c10f49d1859e10040b98753044a0f4c7d089d28ac3231c2b0411fa8e64d0408f471b93a23792305c3fb0152248c16191190ae6182c808871b032d275615e80cb139910ce162843293a70d8c3968f9d217a059c0a49586898f4cb44e742e590223cbc05b80d683f7205c6cf41e381960f349b684c705ca24dc49581e303f63d1a4e8d49f1bb5273620089cd0325273e40b8c52939b0e140a2826701ad272e2df8eda93931fb486a49c7a7360c0a4e2c7dd0fa22f2a4e1c7c90a421e9a38ec2b70e3a02fc1ed8937024d27062e08e7c822f27042e9861d022d27065b181a11782045c15c87ae937f06845e047cd8f9a1f6c65149bd8d2e35ea4ddc3d901520adc9b786ad07b2088c05494389373088c35a49b7818a032401449b586da0aec0f4911c8f9b31ac3e68c6c93673044b018c5a93631bbc73d46c984561b224d6c3cf2a76517c13349a98fa2328a4bfc3971ea5070627088e6822f045c3aa81c092e31a6c44cc4e10ad2218cb0541c197b22e3c5f587d103822264aef84e10da61b0c49f880912e22dea44cc4e10da61b0c49f880912e22dec0e08117058602a4ac586d312764cc45f48be30d2e266ca0f8ba10e2225fa2b4c595119622642b441c197d626c44d68117038202e41fd86d3127e21a414289a916f526c64d787af167126be0cf8b62935b2fac2e089ab97d22d241e480ae93530b0c28649a7878602ba4d2c55711ed268e0cf8b5093432d4c0cf8b6c8f5f067c5a4435b8b820d6c3d7499d8fae3b3a4ccc3f30f06552a4cbd5a9293e575a4cac08d2a75264e1fd898f86fe182a4c6c5c11a0d262e1628bbc93130f241e18bfe930f1a5c34d8b82930b1a5c34d8cb293071a5c34d8d4893030b14995497f86ea253a4b2c9650a8917de3f185f68a2b138c67740af8f965582039c073015d0de63ec8514822716bc08941d986f207624bbc7d912ed0a2e021828a8d4f1f7c353480f87fe203a4a3c3d31d490a1615582848f4f23e43d34587876e251a16bc74905ad14d61e585348753088c1d4420f87fe083a072c58701c92236204888c84671e04119427d8f0609f21c6c3b9071925f61f283e907ce331a4bdc1a116c525e62708e6892ef) (q (ReplayFast.packedGroup 6 0x16413d8005063a03b21d4c37b0582184a18ec6971db903b60768ede83e319340658133027202fc16b41d5856e07a440d83a906d62232076c1d50b06340c0ea80ed0d060f643dc89bb0e2e02a430b95130301075616681d5070607c468142698806505a0f8c2c12a4652f47bd8f67018e030c099885e83ab0c740ea82ad1bd216840f886531b4a562c1ec87b901523774a4b85711b2907c616084030e9e07c42d1865283ab0b040ce8383249210440ea8efb126220242fc826918b20d4c624861383b23a9a134c2c112460f643ac80a90ae6099406b81810c260e8407d900512ba09a22fcc2c108061d3c0f88c8d0b470b042d141d58582075464f84030e9e07c42d1c92307b202a42b982651ec61f1a18ec2c10b460ef477d892f10ee17e41568383063a1f3c35682270ca636941de958b0f721ad46ee94971b2a06f43a9431d8582100c3a781f1063a194e0ce8c348bf30ef477d8931101216841f382c12bc20d440ce85f90f9e1ab4307861301523232309c0d701be136c37e8671042a25749de45f98582100c3a781f1063a32322d1c2c11bd20ab41c185f91cb61f3c35682270b460f643dc80a90d6a060471181bd01e60edc1a982c905e24d84a1145f98582100c3a781f1063a168e0ce8c9e863b248c2b98fd70f8d001613d80590d663b2c0028eef0f4e1fcc6c59109055e49ec18e82bb1bd50c761de8efb12622184494878107ca086c262960b0f8a1174046809305be32849b28e24859b1f6476e415785760e0c0ab927b082e49220abc2af1b121f642099298800b00140ab85831a05055e6bc805904f6001415781571d961acc15d83832492067472683531c2e088464641d58706492464f8e5b06a60884711415780b20014076c36f0e9e552415d921b03d2206c106880f0c6a03140ea8028800b375400280ed1e6e016413d86b31d960b343c083bd0b421f64a368157126224d41c18861253235e4b0580932212086cb058897011a168c18e831f063647c402993d5247d0b3613d8edc800b03b479b805904f63b2c3e480051a5637a41dc85a128da24d4451871f06a2525c1668cc32a46031c061869302c90b360ce8221186900163e480ed1e6e016413d86b31d96055c76e80051af20ab41de87c90b4251b449a88a3284624c4430960b0f8a024c04881a7107a20fc9ef8813038e56343158d8f09be01d48d6876d234900160ce8005183e34e4110c1070f15001615687c90b4206740b583bd28da24d4451942312622184494822110ca1e0410d960b0f8a11740468091011e06b42d1831f05960b3418d8053050209fc3b387610d8202f400286131086194cac6862b2619168e6f9936518b111463b38f6e871702349b24157855a0edc0ab85a128da24d445193e92845055e79b8e5b06a60e0c830905d116103b602c827b08061d3c7bd80ed290e055c35c8dd51a063b743ec838b1c2e06749a78c8c87173b2c359805306de4a64885838a81db01647bd827b1d961f2407681790b4607440ce80931986345c48a932481db09ec76586b30f921d3c029831900b203b422885a128da24a449888610e061d041f284c506ae2214441888727be246c41f85f902d6069a3a0c36f186a58d46ca470386de307cb1a8d388bf31e041de821b264a1f1422e8091038e1c0c2fc87408e3f185420d82ad1a55114664f8e2326ca14cc22840ed80b23dec68187c90e3e37541f3816b076e1f2415688c11dba35e42d080ed28d90e2e15683b706de0e2c6c485a1266a136c26f93911ac50e2e15683e702d60edc10d88ef10ce2434a3e828107161be437a80bd17a6137c31588c491df0edc9ce87f505be432a460c7811db91c7e1f388c11a5637a438f861491830edc1569423113a4cc477d8edc91630edc1569423113a4cc477d8d892a96396a076c21b01d909ee13d87a18f423b7a38ec64d080a032c09981390e39223606480c510bf1a540144291880e1f7c14844d9856e088c26c47a1abbe0cfc384c6831a051a9e33c84ec867f1f7c1ed8173067d1a0e0ce8c8c85af0aec06b427b8d0609ec2c18ede84f71a0c02c86a704f63284145c5b9271258fc9a7861b0516596213dc407191a05c42dc963f269e0f7407d87df05ae11cc231827b0e124232341c0590d061e8476f85d52a464d0c6bc8dd501723cdc04982af0d364c9442d8865237a51f23d0cedf02623232341c6830d4f067468146839dbe016434186a719191af62f288b08d4f16e49c4963f269e023407987df2c0e118c6bc8dd51c2e39343488711264a217c17a46838d063232349c0fd021600a2341c7df08e6581c7eb948685230a442b996490f861b1435344d98566136216bd0770e9e521c1b7857d0ae61b1c36282d700b61ca4aa187a0893b44547124221893a1af434982210d0506ce6ab809318d106c60d881b308b920362e28be480b301649658be689731f24a1644ad897212b456247b18d3a052cb01474b9182218a382d00d2c05180648082e90071052e781893081db24046b3892880b32f6402c8bc081d30f24036c5c5015d01660748be70e0a4c5402c8b8f0e0a173c03680ed0f9224444f140ed91de4c5436783e5055a37143a58bb117d603b40a580b916920eec5f486ef125224d4996886511461ec414183252845052ea5c814b028e02fc1568dc516922fa41dd86012b3903b615693150d9e) (ReplayFast.packedGroup 6 0x90ea7087811986302410d85a5048608cc12246bf9ee60edc20d889d0d320de435f82e68e6f1e7c5ca42e38e6e3602166c0b3059908ee21c823a848b1e045e982e32136091239bc79f17011c7e173889c8e3b02cc76e446da312469c23691788e0712243814011802200340ac471781a6548a002c2c500091226244894513d5122623e8489091645d2381d68f23211bee3088f650e6d17e600794f085a3360c2a98d8084eb0b043594225819e548a0f0c13f03c107ce09a934683c304d405f40b385a21bec5f381e1243a1ca439183db015a1aac4f687ab0d9e229c02d83370eda1dbc16080b3042a09d40f982250bf207841608275044a0f6c05686ab13da286a37ec2ad05011bee0f080590bee0012168c2d10df607845fc8e8d0bef0b0c33542d18df607843c793a5066e17dc00241e58586094a0cad66705a223ea078c1c30aea15cc0cb8195073e031c47d81e501e11bee3d081e082af59a409d838506c2055a360c0c52cdd1afe10d8c348d07266449d465384360aac0a780b91c02214c42e465186de539230bc3c52bcd15e615595ca804b100401244d993ca016a25ac4e71dfd083e2da89c883c307849e582c503c3078473c407b8bda48843a2807b041e3faa0f0c1e11af108ae2c180cb057607a4328921b08ca08ac9be41e1881a00140f086170ca50b8627380d883c30b8425a82e1081a001426c85b50af21afc0f08fc30d0652643608dd48deb4fd43bd46c187ae0b7420680050b6a2f9c3418351055e086c76f86c30d82216c48596710e5a1a4499290cb0dea00d40de862b2ca60c3c0e39665058e211c816883f0cda05a40d34683855e1a0c44d8dd51dbe1b0615786dd1c99078697b82af1f86538468c8cc319c21e0c3e986c303c2086c36e83d710b6226c485868306a259c43968691264a432c37c808d037a136c18780d9058e02e440346bf85c22f9c32984b50d3f37549a185bd2cd202e4157821b0d7e3b7a341c41b28460fa46f542e18ca60b8446194bd0baa05cc20680050b6a1a0c09987df041e484c2f692210e8a3fac0be4683881217542da878710ae12843ef921302fa17b2329c5791a05185e065840517ce064c309c139026617f612b82d688631844218420f8fbe484c3d4872b23960e5c1ca93f90d3e05f402d87c10cb61dd20b3c167041d15e626c86828a6703fc07a8257296513661ee83871d721034254800483c3078467044b58fa63b7a182c3b9060906261ee85b92c2606220f7c1ef044a1a4a211c7512ccd0bc610d82a910f221d4430889d049215e42c6415781861a4c0ae40ed86d617f203ac3bd06a60b9cb4040059d7239e400287ab01da1fcc3d3805902ae01d417881f11a050bc63598ecb05e20aec93d42f1855e35e2145c38304b3104c94e4075800a1eac07687f30f4e01d4160828b0d2e37543d582ad04f6096493d428b85821eac2118de8850702a447d84b5027201ca03ac157000a1eac07687f30f4e01643598ecb236201d4aca828309b216844bb8929265a0bc414544d9ab2a327c6f48d89012614cc42e8e5b0b7a4d0a03acecb0d6605e40d3883f102601d423384df2c49055e00280ed00b21364309815681fb0ddc07e46138d0615c61ec87590152060416b80fb136d055e3d587f30d663b2c0ab4183820a060a26cc00501da172476e83bd015e375207ec4d901fa251a291c3bd015d143e04d832f9116058a18ec5c907e604ac39e909117ae24fc1c895ac81db03b473c42f1a68616f469f8dd485670fa447a428b991a15c46ea42838a1e148a076c00500b20a2c3d582830e3a07541ed95df05760fa43e98383056603b418e8ce11812335468883bb05920d4c39e8817220624ec49e812510ea22040ae832f01e6077417881bd04190c760ce8c5918923264189c2c906a63dc2076c3830576058c0b28141026e02fc45280ed039a0482145c059000a0a0c15d83830516340c02a80cb2cba13b433c911d2756125a123c2470dfa06f4a86428b85060a2c3414283863a577c3418dd507061f4c16083db0f560ab436182831a061b3c13d924b0c26031c0618e4d06a6385c34983128c27035c052809b0bf3070c0b1428387061fbca7282830b4704ec0b1428399aa3444aef8c090d860ab43e982c107b63f6449f88691012168c05c828303ba447410a82f70ce2137c37d45a38fa63f6449d882d0b8a037406b84db011a15b498b869127fe342a211c6cf04f50c76211831d0a1e37547e18c8d0ae339346bc85338d860ab43e985708a471f4c7e18cc31962302467082ad0d8615c2287c50f268659a42de80b90a663752287c7d31f860fa46618cb118120ab4361869b0436024c287885d10b617144328d1105020774291457184362464287c69b0a1d14ce3e982ad0d86053c10d8d78863b4e2418e9389011a590c1f487d30a6607842cd902d0ae20edc1a9871f11364cb440b8ed683c31f4c1f48cc31962335415686c30772086c1a981e111361c7a299c7d31a8e369467083b90d36166c816885c88471f4c0ce85c90316108c7e18c3503a2212415686c3043625bc42e956f029d108e2e483e92712590c04684230a6615c41db83530e3e226c9968eb11ba915c669c89fb1b2914ce6a38da5113e37ca211d389063b0e0c299816285671cb415984d90846007c349427b8d860ab493f40ed81ae03140f340059cf2)))) (q (q (ReplayFast.packedGroup 6 0x300a49cc4e119e5246e2c58116923306840d1830d1805245659c8b5511c22daa488c5970b263432429c08519ce214c08b858b120f067c6314905a8020bda429c08519ce067c42948f58d860bba080c699078e0402477c0ad04c522661e2869b01262262462c2ad055632a2460c8a51b2122c6221802f0a2122965c78085197a067c1108c2e913f155c40741c18fae0702446c5510aae370243acd2d293e349a421cc37293e30c22a7c1070a9e4d92407c5970606138cae247fb8b32164c618422d845a016a3a8c2af181d0a064ec86ee810b02141408d91101e36ba345d4bd0266175420490112a461e240b982fb0fce50141c084b30ff6079c34585bb1ff50afe3eb86ee80f717540b9807a85030a042ac875085030a0470d875110ea0a043e88843057e0fcc69b87ef1c15210e3a88875057e0a043a88875108634dc3e886d312764cc447084b31c31221e162935c90eb0a045d04867879a0fec161945c8ea30a040428df685030a043a888668337066ca938f2690cf0a040428535178120762718e60900b04941994281810a20744078e7d10ea1f240ca966d0502127caf8897910ce1b4c4a088cb0bce0ca62a88e748503176443a87f30f920654b36815710a60cac24f8e771cea1b4c49f8869127a20140b483f31c56354439e86c3078a086c15586f10cda0ca4140488387e6304c63088798fa21fbe15587ee90eb065424f86cf1cee39d43e886c30aa24c22433c1951ced217e2aa85e690bb2f64b018b7a90b72dd41f989f90fdd214e1868c62909316fc2da85e6908f205c5d6481d810a2f04407c3fb13011f560a68e768b6b15445f84085810a364404287d5103a1f740d1880f297a04cc20485d5202211847058c431c2a04c4141826709c216fc70c8d37298a239c2a88e1280f71f7c2da807a908712ac621481d8faa0214407881c8f831a6c3e0481d8fba068c7058e1b18860f941418d3705521fba141c10312461d6407d85770505203e3ea84ab010a068c62143ad818e030c78380f50759201e26b83af0e2e25b410647ef8b821b0c34d8eae8fab2e84042c085171e03c40d18c2e8f9f138463e442f8b823242042c42f010a1d46a9180c30812175480881118d2657da042c751022e191408880848e6b139c063825709a512ee2df8be4885f10bc3ee84bb0e6a577c3ba473589761cd40d185c12bbe0cac0ca849f0da6575c4a088cb18fa13842f387cd991615446444735abbe068c2e0832b13a2045c5a389f1169a165427086c30ada0d6c34885510e6a2d2a25dc4bb0fba590c3ba87cf0346590c60c87cd0d3631f23e7d6430b6a59c434881a318321f362e083b90ca71b0c32944bb881a271425d464183462d4a25dc4bb0346190408b8be1170a2d4c5fa83b912121a6c9c48bf1011a1f062a888988c83068cb208c908977068c2e0872d0976190445793890d2202344fb85c116f213842b646418b822d1c59d84e112dd12eeb208b48885f103447c84bb034610bc0788c91081a17643f986cf058209ea217c1a3085e2fec5a98597077a0d74484830d17ea2fc45f084e10b7e1544ae28efa885f12ec5f4842f077a17040578bd8885f02b4369893b266219042174753939e322a25dc40d034612ec3ea87db0f9a03c45fd44bb83461d4c07884bb19211dd60d18c9089771d4c0d184bb01e2306225dc1a30ea61dd40ca837b01e2068c64584bb12761e8699883028977105425d89ce8eeb03c4647475397d62fa45bd87510c8a0f54484811704360aa41dc85970b822f645f28be32c061a7426289010aa213bc494892f12620d440de88e7265a231c4308415049227cc25b95f92a711d46186864481e34d3c9b280a3013203c20cac19502161d3e09e815e8e8b0ee460c47418e7a205c91386f08d031a049bc82ea8e6f308c40b8c108dcb1d2487746c7ab8a25da35fc6e524d51a7ea4286358082035a2ffc64d0196597416b813304ae17fc276443f85ce4ef406381392a01103e1df83f104890db60f4836d0e9e568431a81b90cee0852009c5d11e921d34363824f00250bce2e4812b0e7a4cca173c37d12d253e410642d18b4a1e041df809305a2580c494893308ba202cb0e42e38276057407d810512090b3616483bf113a0b3443a82f2853b07e414e42df8b5e241a168c69d01264264b0142cd8f02226c44e845d266242ba002c2c500090ad67eb86052709090e1e187812895044e430893111c100160028e78812b0254a0440059c2e001438e40958942134c8558112800b0b0415d8095059a0014153824306a6103c15a82d109562f9a15acb811a8e3dec07693432702362c6c085bd056a1ed2168c40f06a60edc16f824502d231641688b4e85bf525c5ca82d19ef61a7a121c3b71baa0f94a11889d05ce35e204ac2cd000a0a9c16082bb04860e1c22b8397072a03cc1718353012a351c5c0879f27ba36046c184ef00720b441028d62812b001422b80f3070e0e541cb817905763dcc1db84a9054e1a6416f899b1262218421f82450f8a4c940b5816f037e069c40e8094887f525c5ca93dd1bc613bc01c8553040a0bda16fcf73076e0b7c122816b1a161e7c5b4424584361a643c0824485c7090c7b983b7087e106c44e82df05c60b9e34c821b05cd0b7e39b8ddc84873dcc3c083b729c2074435f86990486067461a821b048b091416f82330af1) (q (ReplayFast.packedGroup 6 0x1b2424b414f822e23b499885b506b6053a071c6b309da4a5407192f888cb0b74107861d0ae6160cb38844927860aec23245fd814e0b821ebc30b022a0c34387430b85ba0f5c042864d019604e409985fd0bb20f5c16e80850196597418584ec8c5b1cdc60e4537982a068c6a643d784420f5a29ac5bf113d140e67584dd0d360abc4fe92f889bb138467d430b86f6058c0b282bb0cf2085c18586d687af015c08a8944874b33ac0d18c0a874713b4b2e4375894e3de208ac2dd022a19fc107435b91d623b499693310fda205c1818bb8829f2fec5c289c7109104561e582dd022a4e0c042411584420f2c4c5849f0a6a0b74b068115114a053c02b82c506b616fc18182c7125224cc046932d1196037c19684db0c5a343a1adc5bf17fa32d46538caf065a1b0c39e855112760d6c385933105ee3bd433c86eb0d7d092e1f7954c843b0f1c47e414f86e658d416e814f0cfe02120a7c53506e6015c16e960d06be127c45281151966302c68d88230b7e086c15583c507e61fbc69f86c305ee053c67d893b02ca139c05c882d01e6380a02bc1a100ae2f0411081a1033e318c02bc53503420dd45e083a512120dd418683a30342015c1b0858b043a354c7358e831c5a1a0473f421d874a0e8c1ba80570b160d840d08e7713e238aa02bd365011a0dec0838909061a0f540d085c302d63a3c6ad8e731d0a1e041b0858b2c0638d4744892912660fb4095855109de20dc46788cb130e092c0c8841f0a6e137410e865500ad0e960d0819f18c60dd616e83cb06ea140c1d283cb05ba0dd41eb85039aca083a1ebc3a3033e0b74b06849f114a0f5c60d8c97020232521ebc2dd2c1a229408a849f07960e8c4c5819f07ae140c4f08c5d12524cb436945038aa2067c2e1818b13e2328c4e882f706060b1c0e08929011a321c41b82e1017241921ebcc2313e230421d1c9e51e86062c4f287e307ae06840cf85c30bb247b4396907d0f521f7c840867d0a060dec2b98c65074621346278c6709c204ac2a885e711d6233c37887390eee53dc3df47e385ba26443f183732b46083a4f2c1a105ba0d7c4f2830d2c8624241078bcb022e2f0c0b38bc5175a27c6095874093cb0d7c0d0890693c7138c63849e18606316a398c6631b09153e3988d7286c30d842a749cb89ce59aa4d9c55119fd26ae02f90a6922b170c4c6485d9caa205c77446f58cf2058c36bc6f5092d18fe4d98c508b6b2f745f9960316fd0d8e2da8bf4859f2d942a88b6682cf1cb4457817107ae0ffc1678363061e423431f81668cdf08a406284a3013a022a064c0dd01be032412b442d89ce5022183d6210cde10b418386d6908f17044e545038fbe140a280d3310a011fde9e69502882b4de420a46c981961014232829b0cb61b223f6cb73102e2e1236fc8471795140642e8be883f34eac0fc829e899b3f9426686d90dbe4bea266d3010dce4bf21b8c0dd099a035a0fcc29b126e24ac33281f8824f032c2028173056e088c1e987f7015a3ccc093419b80ce066a107c115118202144f1835f041e067c29a850116a61f447ec893b266226ac5a8830306e22cea280c9e3041e0fc429a85250a022424b088845129a1fb42a88bef0b6a2f6c7ec87ef12762df499883708fdb278c2808535108a2454b0885bf129a1fb248ac5350a022114475932d1fb214d45f547ed8ce6179a107c53516da27841ba8fd9127625049ce93311196279459c820f16c21bbc30b8b6b16aa1fb4ae8420f96720dd41078b6b122a3bd416180ad0d22551a4f2c53513c216fc28089092c222d944888b610aa2583a4f1c9bf12f62d72363c7db09c21b1a4f0c7d116d927665ad881716d927262df8be10b6a07045c249ab8b2e16645a849a98cf2085a444c55117c5216e3ee87d71791214e5df885b179514765b3819f1699045608a8853010a34040cf8be5074a322a08ac8531182021408a84a9022e0dcc1e5851d03ca0b0c44495d08a3b12a408b83730a3a1d541af84a9022e26ac0cf89a90b2a27224c3c21b04951476254811706e61474ae883cb05860794444cb5f12923a9a28ec35f0952045c1b989ab0eaa222428e89d9130e0f844c049d9996632d41e4899d8b8202ba4c3c88901261fbc1638d1a8497580c1e3869d049514765fe8c0d07530fcc3f7411590a6230408a8987033e0ea43e495ef07fa2674a9f820f13510ea60cf8755075214746438eb112764cc41af95a9190a0c0c1b88c168a3b0dcc4d543a9a04a0ea4a9f835f0a3a56940cf89c893a3325c44f8ca2933b0d7c3e8899c93531f5c4d449c9991e32440808c189357041c9b280990146222c0ae4987822a214c08b96110f5d25de3698bea822b214c4608085022a25dc3aa8cfd0da61f4449d933106be3d1467d830306e232aa4bbd0250752083c3aa888912ed208e4448d1b104634324bbc20f0eaa25b46828d0707e61c8449d9331060632b2401c80306050ea616183a892db1b0c683496582ca139c0a880dd0e2b0d0c0b1411590a623040428117041e04543aa961116d62db43eb86d312764cc4181837110490456488811512350b1e10d82ab0e2a0c0a125c9291262117443082c71f02092a4aed21f12c925164a28ce69237165c2cc8c0a92331f5c3ee8e7a90a7214c0428d01034239da1d4c37b07522d7c75386610d51214e04288531232068448d89458346) (ReplayFast.packedGroup 6 0x60c04283b71afa180615682b28b0300f41718183010a166c2c085a30b6a392c15494cf1db116d60c182e3010a166cb1f938901e602341788e4a8b47060c2cd8dd28b030b8c0c180850956154427785810552086c2d185b51c7e393c30084c48b6b0aa41db82b3299e3b822d1c183010a0edc17184ab2c7e4e24079808d05e225c471f42f184360aa41db835305e2163417a889d0e224e747da88ae8b030b8c0c1846501090b8e1b782e288cb0edc1578dd90566367a0c1c61d0c9a032c2b9857f027204cc133861f030600a2185c8931cf9092e2598c8e824731b440b8c4e807b00f4091952308c2030c125830b034617643458e7485a3086c1f582d086173224125c1232a46030c230803d0bb2092c0d1830b0d1639da185c5832a46030c23085d906161a2c2a88d51113236ba185cf7b297a1764345808501ee1544277803902d204947148d4f1b5a39c416483eb0fbe17b439c86f111a2437ca31424b8246548c061858308c200f4aeb8c8b0b6a3dec2ec824b0d16318a125c551010a0edc1258c1918a630bc1a982a9098a1e543ef8c8e849702142068c17050a0c2c450412388ca068c125803d00ae3b5475a8e75024635d41d48dd08ac34cb440b8e4888cb092c64443d785520ace1a982b2849700f4aeb80570496068c1eb889308ca15842c085a3024612cc31688351aed18b66f283a91b09168e4498eb68b03224c6c38ec9106a12cc77645619126144602b8e1488cb224c42384650ac2144427080f709de154401c85808a231e0c07b84ef0aa200e40b485e711d623b4448882d069a4c5c28884af0b0312cc75d456188ca03dc27785510072224c423856111da179c2708ebc8ac30fec41685612676289c6c6456189663b3a232c5511126211c1fd8057010a193406587bb057a049406e84db08ca1d046f8446580ae34f470888e7144e389a1ebc3d71cfa15843ea805708ca39a46a888b90f0638ac4198dae8ac3015473b4465810a01546fd43d787ae015c6fb80f70f0613bc2a885bf02d211947348d510ac24cea232c5e711da39a46a8882d26750f5e2a885bf00ae39cc6ad8dff267620b4476960e849700f4aeb80570496224c09187cf191610bc64885510bce23ac1add32d043d0c2e46587cf0bcd048e1fd81730c3a193406582bd0b0204e409980d70246112a125c24b08ca092c1854285877e30b46308c5105520d4ca11424b80ae00f462180550f76322c2a8842f2bae1f3c2f388eb11e64cb4451862d139e3174636811586a60f8c30a403d919a04542a0811507ae12cc4498847007a0d6c1258ed5050a04ec0b4889300ae34fc49d93310b461e3477145a386b602142aa85a30fd20c0c72a45a3912635841c0816509ce5614b3542859daa224c42385a32cd202e469f893f10d20a146ba45a39daa224c42380571a7e1c2c4a082c51196179c173843f09b6487c33a84991d31092e01e835b010a224c125813b82764d1a125c0f70496211c0b48d3f12764cc44cd8ed91af61fa4727424b8496154476d424b9dc200e42778eda807b0d6c042889307f6092c2ea84b32022374401e89cb1119092e1ad8dd109660d6c04288931bb2092c1b385a28497211c01e85512d0a368c05d824b133500f607b8dd7007a374a1ebc11506b6021444983fb07ae1afc2ea94bd096640440998257191216d4647899b1266232c36b89cb01c51b5e26d82c501bd1afe1ad889309663244369893b26621afc60d830319291afe64886d3127e21a449d9331010a1afcb3480b913360a1461046bf8ea624ec998899b191d0f5e617835b8c9a032c15e81390266095c06b411582ce02141ad83d70346045423086bf1ce904560b383d70346045235fc1a301ee184673d8e770b0f154401e43d798c6059c2c396691ef60f5a2c3c35b02ce015c1ef80850b0e05cc18587892a4652f42048125026630bc1f282ad18a60b241a9841b113621f419887391e4e0a5630882948bc3154447b435b82ce0d6c0d185e102291a062df8e768cfb38ac73b89991ffd04564e081152cd202e46d78e7d07e619f208ac9c1010a36bc08a96672cca02e41f08e7d0cfb1b0c3da893f10d21a0208ace7d1b5e27040b48613127624fc4a0882d10d2232c33e9317011a045405c8681850a354208ac2e101b2136c08a467d9aa626647164613938234fa1adc16706b61786a5e8461026601ea2dac5bf19150d6e0b3835b08cb59a41ebc0b91922087c49f8869185e0a1460c435b82ce0c2e63180852d22324410f894311460c2c156875086170edc20d835318a5087e3698c2e82cf19340658612822b179ca00968881c7179ca00855118e9015e02b85990b2616540718115168e24245ed411585ba038c107867f01c6045448480570b3219145a1411581c6015c18685930b322d2a071c2dd01c6021402b8591269e164c2cc8115093e015c2c8934f2b4a0d7c469411583420452071c0572c1a038c2c8934f0b26166408a81a1093e234a08ac49f1809038e2c8934f0c3a1784466405786160f5c08b82dd041e045402b85d901c62d545b38b6123da13842df8909059e179c47388eb16d64cb40b38f4313b1038e18582dd041e045407189d30e1d038e185811517820b74185820f0c9a0f5c08b8f2f0c3a15cc3398583022a176432283d5043e061c032806708ca1fcc071835b01aa124a1adc06700ca))) (q (ReplayFast.packedGroup 6 0x5a43fa878f0622086c6b44229a7520c0c60b41f982ce01e401e802704e6324475e8d7d02df024c1638dd882cf059c0b7802701da176401f8e7c82df0c6403c803d004e09cc206816f010a07e440b893b1286068c99888a327520a1460b41f986a6068c6118c87098a30e20b7c02700f2165c01e827300ae059c0d183e3077a31346118c870d360d4c15795e081db599c06380c301ea1d3a03cc03d004e176403c813b01da05bc114833106160b8c1d481f885c71bb4171433183460cc2114c13b1a9208a46a2433181da009c03c813b04e6315c1148c5a82df04ec72840ed827601e46a1803d00f203b40b78525004e04ec2ec81a305c60c2c1d48da7293e3662185ce2909663912171c13b007e38aa0b7c027027609cc608816f18b6527c627416f804e09cc2068129010a04ec21f8c26825309cc3dd8c5281db01e401382730276397c62e949f075901e601380ed00f204a4221949f04523552094c1a3004e09cc60c407981da01e42e0816f0592009c1df812902d2068c125866d03f313f417188932cca13c448781f91b6d0b8e38d8db284971764376803f1ced04a6076802704e604a4185949f18ce08a6b3284f1121e07e61ca9392825303b403c816f004e09cc1a981f9025216341ad889a83f309cc0c7412984e605cc6198129186d063e3768c8a82df0214376851080f303b4013817300f2361c0948d8c80f3009c076816f045207e407680790dda063a114c02701da068c0b7c27302e6327465181298ba6599409e84f10a8e523448787870b620e540b7858e81db009c13980ed04d6021409482290496068c6a883fb144e35ea125cc21293e06946094229804e09cc07683eb04d602141648129102e24ec3c1946302d20efc1eb803d0496220a094cd7d004e09cc076812903f309ac04283bf05920fac01e81a303f20fec5138ee083f316640b48e7301261a6c27086170af2218c2b784c2825309cc64840ed81da059c01384fd0252303c43a81a31a4104a607681670252009c0fc80ed0346059c6d783fb144e375a0fcc3bf09fa210c61487510565059e09482c9102e24f4440873d07de009c2df84050c9a032c092813906624ccc1a881dd03ce08a415d829a8253149402b85d9010a060c01f8c43034637da076c52500f3009c03c8ded293e58046dc81a3187101e60c18c910bb20b8c01fc64d0272032c20282bd03f217fa01ec129004e059c076803d00f200fc76d83f301761c8449d87a11aed04a6013803f00f2059c6e9403f8252139c01f443f98a605a429281a30cf901e601380ed007a01e46a1802701da06fc1028e36837f16fc2aa880e80f3009c255805702ce03b401e8085078606fc2328597102e24ec99893450f361c4434884b500f210fc279c381058a3da4173443f87021dec33a82c5087d11962df85250b2e1d4c49d89412662232c3cd87990d221c4425a89e30606217c60a43ad834638d2171c1a31cf906fe01380ed1ca2009c076803d037e059c04282e31afa0fac164816907861e0410d845d12520c0a171c4ab192106fe0b38dd8834b0edc300418f9b72224c6f3416f8cd2063a01fd6652cce0e7c1d6403d804e00fc0b7803d010a12ac0d281bf05c6170469f893b061605a422189991cae224c71944439b0a224c6ac430b98d6224c64d42e386163b6a0dfc05729120ab477085c11a7e250c451942306a6068c62d41a5804e00f401f816f010a12ac0d28e4f102e24ec6478169133235ea0d2c03f1dc105be01e8dd6807f009c01e80850956527c01f8079025202ec6e9816f18ae068c717416f908e0b240b78e891aaa319c1df81690cd905be1f583b706a63b6c390894311460ab4a11412989e2108a03cc027007a1b3c04284ab025201e40b7859918a505be2df8e51037e38da03cc16f0ac615942cc807918da048c3418c1280f30fac16483b706a60ab4159942300f2308a0b7c5bf02de06946ad8d4d037f155438541a5834a155473041a584360efc73e86c3219e1f820b7c5bf02de06942aa8536834b068c29b870b184505be1db82a905661dd2096c3b7056504a6013803d010a12ac6d784650346303a01fc72b096a139c32f86a509e500f630e864d0cde15f409c82de804f00f401394bd0266548c47d81050f15009e01e859b004e35d4768803d004e00fc17184ab02523b540968561125104b61f987ef06063b0a094c581004e12cc73a403f83063742013c581007a060c2cd88470956009c6bb80850aa235441fd8a271ad235ec27088f6804f160401e8183010a166c42384ab004e168c01f8edb01f2266c494932d1a7d03e63168ec6807f166c2598e76804f160401e82e3004e00fc71583cf110d00fe27785510b26060c042859b108e12ac0bc818b0b6a1a2c40b8741127624fc0968129069a4cc44cc81a5133605bc41e8afd1d7617940df80f908860244458803e8d173af40e08ee08b6b15442c9859b108e12ac2598e7d102e250446589790bcd009e01e82e30306367c2c0803d030636bc1e783fb004e37643a081250042540408288fa8b0300f42c08d7505c6060c04284ab0b361a2c7298ddb1d7e0d4c2da84c51dc51a2e1718183010a12ac34586bf1c920aa41db835305663ba42628ec48d7f060c17180852c7e4e24079808d05e23922345c3b71bc2368415782b28b0300f42cd85811aee060c69282e31a86) (q (ReplayFast.packedGroup 6 0x335a071c3012675028601c80a12c220624ac880e3026a3b1c1e796110a5e0e047648d650202372a09ac057007204d4b089591079e0814761852f07023b146b281011b91081601c852f0072584410283671d761ccc2c3420580720f3cb0883811aca08146ce8e4702023912102c9f11d7904d6b0895911c1e0f3cb08852f070238446b281011181038e0c48039014258440138057199a33d467d8cf70e32161c2df80f309a223da050c1890072009c02b832d01420d6c2a095a501c6067c2e18381026a31fc64b8101083e116c61841358702266c4948837040a059407981630b0e049409a8c81193a132c09080b90bf908162e1841e81c7067c1c095a5190a328c64a820507ea0fdc2e18c7909c61c2c0718c3711d60af46b28837265a0e5c1cc91bb0e4202e435c9556883f203c17b40a18072150419695a50072015c050841f033e170c1c08c41189a3114080889f118230fc22dc2bd0966054220fc19f1895028602b819f01410cb601c8541083e0d6c01c83812b4a009c02b968b08b60bdc0b280f302c604d4090804109aa0c0c4948933265a232c29a85e70b0e136c68780df065a0af465f453599ee34540a8832d057a330226ac20519f5116e013968b101e341220fc0390702009c02b8ccd19a6335c668845b0606139c4948163119e0494493841e86b700e4013805706b5119607b858688b7334c66b8cd10a6a332a1adc38102ca56140b1831181ce05620c4c35f007102866268c45188e27c461d4039807202846a8403986220d6c22080a10072009c02b81891cea1944a75878b028203cc22d861b012d116e2ca8df719ce05ac7158daf0a5a0aac20741898312028473d435b862213540508e77014239d42df8551014200e40c481c11cf5062618893892cee02642a383112c7e4e2430d960100ae062401c80a11cee0234b2c8df7077e39d43e08dae8073028401c8e68814306840504115824a53aa050c443034253ac02b802706220d6c232845b199e04dc0a08267298a02846869603126a228c08a40a186b60504188813704ce050c02b802708ca333c1dc85370e32158c262878b012e03cc1d680a1196d158e02b802706b6333c0a1835319b914de22d8536822b050c08a8cde8ac31e44b01445b86224e2422d835a8a8f222ca7544658342119228ac04b0fbe55d2050c0a10a050d6e188835b09ab04243c5435b83420d6c0138d0086b70d6c01389b309aa11942df802709c2239c682450387c65a6a26ac4650072009c188963f271202343ef96070d2216e41ee87a50e521c44079878902e2015c27095750d62521c34488210766101c1d684d50aa2334466f83532be913562b48863264a32f2232c03908c9134626d8cfb0d66145434c849b02ca1dc498144a389f6175a24ac6991d9d0d6e0d08311004e00e42ec835b02125804a1987f30d661254157869924f64c1c06a85e325f112562818cfa86b70684013803906b6223c27a8933119612521adc1a10072009c18880570312223c1ad849599fe5a2c49c85e70aa234021adccff11da0d349ce963f2712186c04680f3111e340427785510a261c444578691264a596465e4039862259043cf8039004e25d422b80fb016202ac2db80570a8e39ec73a835b1bee13548f284d10946128401486af00c618dc24a881c89ab0c443cf80391cea009cb20897506b6269417b838309a90d6e26d84e705ee26941ad45478072009c18889752c8202ac3cf82e101b20bdc26d835b1cf6269473a4537804e341201cc1a1004e32b418880270f3e59040d08911070e0ed422b80fb01e602c40558057007226dc1d6851f060633fc49788c7199e1c6446f85370ace176c289453786a2009c188879f19fe0c0c49988cb0a6e227c17b84d5862202c422b80fb136e02acb20879f0b6e009c02b816300d6128c26a96550de914de26d84e71209147e0d08d048073009c0d0805705c2036417b84db1a0a0c0c49988cb19fe155ca0085670072333a288c96d197913d61818d04898f0fd41f88db88987058c25ac0e70241032615d881b019112ce19c8162845305dc1144465804e33ca221c027195910fe99d8f7d0c2d0fbe02b8d36875b23144ed43a9833e339a1adc0571bf237f444f8d308623009c1884331824205d4a8442e385c606840d18bfe86230b8c185c1a112890b8e63182d1833e2512142cccf033e310a125cfab276908a62d7858f09460b7a0fcc2c906a6440a0e2c89b265a087c648418f89ea07149da4167a7ea252a094c10d0a3d01e6a9180c308121754808803e807b1f7c9108f2b0d0a472a013c03d2a46030c20485d52022009c01fc38303cd00f6094816700f200f401380ed04e604ec7218e5918ae170401f82288253063c03c81290b7e059c01e813b03f238fc114c085078602bc6cf41f99a96391c6d48093058d063e03c8167007a009c3c782730276317431f84c7125104a6094803f8f76059c01380ed0bb200fc0d18e2a8253059c094802682cf009c076803d00f2059c0c7808504e6322c0fc85c1078608a46b680af1a5108a61f785c102d202141e182c90452580c494932d01761ed2114c66d1b9507e60b48d871d920b446f3418f82ce009c139818f0346092a0b3c07902ce02141e1859703f2205c49d93310f360fbc164878f0452580c4de422980f21e0404283c3004e09cc01e93310452) (ReplayFast.packedGroup 6 0x316a09ac00f03e20a0c01383b701c604d409d8229027a058c1a88c2f055a0714a1142299ba6315c4008c9c826b16540078283085e1f3c0f88027027604d42f385511862325c0d28c54831f138c4d241298f1217442788725028208a416f40e3801e02d4631800f016a0c2c254800f016a00e40568173004e038c16e9523297a10247bd80c30386011c631800f016a009c0f883a2808f043409480470496063c2a643a3985e0ab464494cf18a504063e58100873b1684363437d822e2f121b6c3e50df909ee3e9827a86cf1674296435b8506275a142c01705090cde1db8502865b045c5ee432b85760db2180c67300b10bfe1f384c685cf25cc02c41e5879a0792171c2b713710b864a68058841f0b7410742d18f965672159c63307390a1600f861e809b13a402640e398c6003c0f88039004e0f0c07180ed027630bc1568c9119160acc62940e3801e009c0f88039050a00e4007802703e2165c09d80e309ce17ca142c8eb11da4cb4998821f1336325a01cc039034639a4050c1a31cf6068c168800f067e003c35580ad07b627b419b921d0b321764414876f050a06244e0881d1b5e02842f38e632802596a0c4c13d29d50286475932d0da639f201cc03918fa323c05081a118c5028600780a1180606242c9800f015a0f6c35589ed066e4ffc3ef87fb192e04ec10f932305c5062600786ab015a0f6c4f68337243a4ffc3ef876f031204ec071828582ca0b840b180e70e69038e21789e30bce258414286d31286228c171855718be038c71b42e398ca038c62a42859862155c6154189801e1aac05683db13da0cdc3ef813b026b23cc45188eb265a087c07fc0ff18d9038e1db80e281ff0edc61c8c5d01c70ab428140a1804e0b8a01cc00f05ba009c426832b18d606841d2402783e20212007c00f004e067c2214027801e00e405082ff1831003e007819f007215040c480e3078e00e405082ff004e527c1c0816302ca03fc09a8997024a003c142869b2c06186449486b9106e4cb426586d3017230bc1fc82bd278e4e0a142c03901420bfc63e4189814200e417f8c90826b139c04a849300ce095a071c03901420bfca4f8c8e804f00e42a0800f033e028401c837d0bb2062402b82c505ce53ac03281e70f1603fc0868027026a0e6400782ff18e20c0410b86710cea038c9de8651058a0bfc27e84e3050a0cb41558626865b210c0df8c32860308140fe9219060d0a16a7581250f16170c2ec8ca3060606fc4948c9d106e194462e83ed032202e40e0c0dd0a6613b2071c9b70cde0e8a007c0390a8200e405082ff004e062448d8057001e0b141be82e729d61e2c2798065040a070410b82f70ce219d427193bd0ca25a2c14280e30aaa33043238d12850b331c68d82ab100508160fe8254801f08141ca80a10072015c2ec82bd06fa267c0f3800f0cde0314b37965d050a070427642859256076a102c0390142009c02b8135a7064bac162837d13160b9ca75878b00ca043407f8159277a2524302862281c7170417b80e3101e3312050c135014235d209ac0a1026a081414285c307de00e41c083cf1aca0624b0883011af60f0c0578d24860335c43508d22850b028410280390a5e35f2102c0a1026a067c60c41358142110a07cc71502c902860138039026a14bc050860d070258440c49591079e359414283bf06020cb476a40a1826a00e41c08165020a03ec1e78d6500ae0fdc0508135031200e4b0895910aa214bc1e783811aca0d6c1028367077e03e433180bb0c310d9e01c838102ca041407d83cf1aca015c1b383f78dc6194404c887b0aea15cc4ae82c505cd0d9e01c852f1db5081601c81352c2214bc1e783811aca06240138205060624a49968d070da632f21adc02700ae013c460835b0b86386c2f18e0086b723041558205199a33641e384e12b390cb61fa832d02023742196cec30fde377a180c60d040a33d468780af197d0a1602b804f1c1a387c46084e11c0104d609a8285033e3222142c02719fe04d601380a10aae0bdc09a803900ae0e040b28dbb026e048402281c1858a26a209ac1350142067c3e6413580721504013813501420624b4183031266202c494932d007207046848d0f0aaa3f6417582f7197e26d466f41c1ad165a0c0e085570aa220d498b82f7011a14d20e0cc070aa2301209ac02700ae0a12050c03901421d5401c81c1026a028402b838108664bac16282e70f1613cc4a48255042d081667d8d1b0b8208120e0c0a10072015c2ec81c107020b14a75878b026e0484020804501be1a9c10b41c1807202841c081892b4a009c0e085c3058a53ac4b28125026e050412b80df01ae136c05c85e711d60c0441b84ca8603170c0cf89d105ed070605081892b4a00e401382c529d604dc0a08257131a037c26d85e711da4cc427a40e38b821c2c17b40a18072038c29783010b8602842ca84e10bce23ac99681c100720624071813508660d6c196885c86b718b4776432d8072170c09a869b09c20704219832d1c023b82196cda713e237b2180c0e30312028401c80270a5e5a2c09a81c1040904d61e7938281c7015c0508189004e04d4071819f0b86070464740e381c616fc6038d09106a344a071c0e30382302a071c5950952070426e80e31a1908162548d1b09ba18c46624135826a170c0cf81c1189504d666985bf0382))))) (q (q (q (ReplayFast.packedGroup 6 0x204b0388af0ede1d8408f42118496084215fcb8d177e2ebc1788b788497045c2ec84450aa20d8c1db8b9116fa0f5c5d942118ad2250443187ed0dbe4c945c740c18072092c0608b630b06193415f958b121254ec4d680a31356019449586c903b6084215fc64d019600e408b822b844608ac17242238b06078a060c24b00722d8c01c85830c9a0494060826f2b1624240a48ba102ab1acc2ec87f3022e088c0fa83030d3224a493d932d055e0cc2060c61d0afe15cc32680cb080a160c0b98039022e055402b826f02920a141ee963f1042030484689ab12561ac49ff424b8072045c140824b16c22d9c5ab85bf057e527c5b593a9126221841c483c3015e2ce4a908b6c87130f040578b6d0fce109c30b8b54857f00e41258b5716c20a042ec91ed16ba562c1f283b7075a2d5434d887916da05843598b6b20720914262424b80720a0412583fb131e092c2ac803907f6527c0b7c2bf07122f845a98bfb02de4d2c5c2438980724d2c369850112750afe01c8b8e849700e408b82bf0f12548c2ea84090186031c38785b3029203041258856857f00e415f958b02920d542ec87f306fa1b3c5f5827b05d70bac5c643558072562c1be8149022e4e24b1f808d01e60d545c98b7f05e22ed21aad389011a0f7401c958b06fa052410785bf27fe1a441aa8b99170a22d4182437d90a62e221aac3010ada2e3a15fc039022e0c2c1aa83f307120e8c43c82bf06fa2dd40d18b3a857f17643f9830b0d9e1b4c49d933104f62f2415f8b4287472f140d18b4c86fb0f6c01c837d06150e265a381a3177d0df62df835506024ffc348856d17810d563208bca86631b7c1be422397722fec5e481f917e507d65c28b7f16ea07e45b94155844607d40aa430b967a068c5c442f597062ee45e483b907ad0bae08b8b89172e2dbc4fa84152c050b7e08b8b93178a2dfc5f9832d0a762ed410d869d055201d2140c20f010a2d62137c70f0073009c00782c3086a0f349ae8039033e112c0798d07004e003c1618435079a4d7433593830a2224541c0842107c200e42cc87b512763414998882d07923bd40bd8691011a551a013c027033e00e2125c5850aee146a050c5990501009e0508026831f1b0c73e40a18582003a023c3831ea1009e007802703e20cc2013c24b0662003c0b980272a4652f423084091ef60b7419f80c3018e04cc0e180bf01be0b7c137804702a239d4340803902f203dc050818f0b0e3992137c68109b652f40cd85d909da09bc73d832911ee39d2137c0f503ce142c24b424b8662003c12580ad007205e401382dd02a200b417a884705be36bc73e800f007205e401382dd005a0bd42cc8e6106161c2a125c0390496062416f813b0072003c01383c10d9e05a42ec83550fe60e8c1758e731c5239b4361910f0e7a49fc137826d263e471c1c4924085d739f401c82eb12764cc44d843a39b7236dc6d687f905d50d5616f89c112f200e42cc83a306aa179c194c3291ced0d561aa88ea8747003c1ed813b05be0c8c01393ff0d2236bc73e897900720f040b486c30c2624f449f8881101239dc71586f9221e0b2439e826d100a53aa1aad32d1b5e184c73e433185be339a191c8b91b720fac71a430b9cc2155473b42f588465994b3385d301da1d3c2ba858509f20e541d080c7066202fca4e42eb9cf639dc1758e2a85bf068c01c424b8346339a071c01f01c508a6a7a86c506a906d63618dae81ff070c03540e386ee1a4c4a34073889e104c191403980e600e400782c30bb2038c07f96110152037c27682c30152035cb0881e50702551c0b1895900be04f69de911c81ff06d403980ff05ba003c01c83cd05864d7421a813d0496170c11483c304f302bc648424b981630344c4899c836b03fc16e8073001e00e40f283cd05860e049ae8435027a06d41258c5d18a2316c36180ad0b2e0f0caa386910c31092e007803900e603fc16e8381079a0b0c9ae8435027a06d411485970786092c361821f0c321a44aa380ad014a026c640888b1b75092e1618435192108a60398c8e843f1b0c164816b221e0bcc13c8b8a836b0b0c605891b180230344c480ad0da6551c7d2893a827b038c61740ff9886003c01c82c3079a0e04210839f2b8e1e143b68ea681c7003c35b803880e7003c2fb803981c600e407f813d00e606d20e2c2c10d6901ce00795df01521ee42b8892307b2060407d8df701e639a46d783f109c2170c2c885770ae615d400793bb0eb239ec1e193a9015e24a449988371196179c73a8e7d0aae184417b874d0a923ebc092873b00e506d601c8ce7027b03fc01c80e3001e577c05487b90ae24eec1ec818101e6068409e81b50342071410f82290ca23402114c2ad07ca06846828cdd02a633fa10fc1a10b7e26cc1ce8d04838b32fc662899b0e32161c4978cc110ee194417a8cb6836b33ec65d8cf50b0e0ab4a678cf70ca2336a09ec1a1199d04d61de95e881ff318c1858039801e0a0c631800f050603fc7bd81f1004e00e419f8c8f185e00fe36d893511460ab419b8c528073548c06180c71ef6003c14181f1004e038c616803918a20ab4a67803f18fd03fe00781f10506009c0718135027a1b6c4948935265a228c10f813b01fd04f6007828318f904d60078283007210bc07187cf03e2009c09a80ed027608a461782ad192215b40968691036a) (q (ReplayFast.packedGroup 6 0x1e63ee8057120e01e4673407b802212d203cc7d1123201e419f8e7c80f31f4448c80570f9239f429294bd00f204cc03d808505ba04bc6314063a7a244140318192829f015c631414989de1dfa0a2c6f110d651f2097ce6919ce354473a8df70bda52f499d8739024a20ba093c12f11660d240e48397074e0bf4130411f80c6035a02bc7c92c4605144e2811f2c82047c0b08057028a083caef8126828b047caef80572c825804b218127ac7e03cc3e496072712023434884630e221f74af88daf0a4a0ca46fb8e751aa213bc155821b077e144c3a58248823f047c422811f084a216a08fc7c9023e4bac47c411f8a5e246202bc11f00ae59043e4960708c618f41ee84070f1205c47a1864b05221c8c0ff95752d2e521c997963e80af049c3ed80570a3d049e3e4817f0e4d047e08f87c902fe23e208fc7c92c0e118c1ee85b90f0e015c0bf81710a4a17644e281850e4611ccb1f828f01f6128a02bc7c902fe060c2c189c4807700e401d80851742020409380568077020401c814f0076051429c845701e6047a0a2c03b0b06053c125814508ca00e45f14145810216bc119803b081217543c4852500722f040a290510075051642b84a10fce3caa01dc08100720514b088bc1029e0514040845701e6161c01c803b17c60514040866f070e02ac4cf84e48077053c0a2808108ae03cc2c38387072a02d4b088525007205bc0aa84db09ce064c092803b16fa05240fa403b8b2e06fc157803b04390516119814f05ba00e4125846504ca032c30e864d0afa089415e82230d3e05141378b7b04d22ec2137c08100724ed45f84269a01a0c0a0a2c78f0102088c15e861d0afe15cc3268385177a05141cc82570e264e1c26b4265829e08cc12581690786165c040803917822fac5c7897712764cc4181879b16f61a441e682c3277e02b41328bb10432443a125c0391691053e0408039029e09bc01c835f17d108ce01c864484575904040422580722f0210fc20f0502067c59f4211807225ea0f1cb6503422f0a0b7c08108ae03cc0558039029e161c06c815588722f8a0a7d64117d104c65e481a116d503065aa81a116e902060608559029e030404085c3031600e408b8131065a14745fa8bf30572083c5c989a7174904c6060816f057205bc01c814f05c202042e1820f02622e7c5d588c107ea1384758887912822dc4465958b0bce15445d141318072053c17080c1010204c45c68be117be0f0c080821f16f24efc5d7413182de053c0608039026205545fd8b99170a27244ca82c682ab053c04085c300720fd40aa83c303c602bc5b78705170d078e21980c082ab2e5c43c8b82826305bc0a780c1010200e49df958b015204c488c80f302aa2fec2c38bf082ab0b842e18fd909c225040aa95c282df020401c87ae829f0d7c060413197322e1c4f88b90818300e44df808181020b1404082bb04de02041538039022e0a04060814f02622d845b38b5d059e2d5c2df83b705c904c601c8117026212ec180816f06622f720b7c039060204c408b8be907120f0c01c811706b609a435c8924829f030401c826f01022d8ca9182250186031c27240c180720a041378081022e0304173814f16c20b3c5ab8b6d2d16209a0a7c2a70072045c160814f02de2f745ed8bdf0b7e154418088f682df00e41be83b7022e05bc0f185e306c60b445f741e38072045c25d830105e22fa20b7cb9117262e5c2a885bf0739053e01c82c106fa0edc173820f054e045c9c4963f2cee2774046809901e6009415f84bb06022e3c0a785e706c6092c108414f91d623cc99688a30da622d4a1140c180720a0413780812b160df40608b6116aa2d5c5b6897d10f1030601c958b06fa0a9c2ec814906aa0b7c060814f02de0bd4b4887f304ea086c34e84c50f624424119890082df2e145ba812d16e5053e5f08bbf025a2eba060c2eb173102865a881a3179102060608081014200e45b18039022e053c2c1861d0c9a27542b981e31022541c02b9472829f00e414082fb00720fec2868301022e12ec1e782e7177a182c0a785e706c62fbc1e18155172602bc1964155822e2fbc1e183310aa202bc5c840a180722d8c04080c10072045c1fd84bb02aa0214286867f167e2e8c5cf8ba51752154405041558072045c0aa80cb045619320aac039022e0fec2ec81550982548ca5e80c3018e05bc1c483fb02e60f347d08335084105be2dd85d50f1205cc253837510ae10ac21884fa82ab00e41fd838f02dd0206040815485cb0e745b593892bbe02344b88b5482ab00e45b14081818200e408b80810b061874065864d0ae6049413789cd1246204402b94732c7e055408b8ba3174a2eac3a08b9a8103030401c8117050209bc0409523297a04c406382e507132f94180811709760cc45f4888905e10b96098810306b6039c172826886632f6c2f08bde85cb099c08183d90d9a256430342698baa09a2040c039022e2f9401c828101020b9419842f585ea2fea198c03917b200e408b84bb05ce2fa419882f1171e2dec5f18bc10f6213bc25b8560866300e444442f191ee239c5be42e58072040c0798be9023f161c5f140818072083c08b944f271258fcb3b95df011a03cc25d830106fa020415f811f17262fd4108c96f16fd047e15f86cf0602092c10886912c0e22bc3b684cc81030f743c3840112a6) (ReplayFast.packedGroup 6 0x336419b8ce301921f641578169077225f407b8cc682df1f644708935114624c443086990b4a0abc0c2816f066e33f409d8e46830b336470893150c2e365a08ac03f033a02ba042c03f015e1f4c08a819d030a3884689813b262a08d472b8de51d8e0d4c0498084830b1f4c1f485a50d320de44708d011c2a04ec11a835302de390a08ac19d022a1f4c1578e19025a341409d8e4e822b17143e983e90b4a1a644708929265a3f6440b87b5022a05bc0c184e9046a14440648cdc8307371c98a8cf2822b333c09d8df0815f324464580af022a08d46014115980604ec98a8184815f0abc3e980af09d2310c09681150192314a08acc8f185e1a643fe40af8fa60abc2e283b9188604b40578c8f18fa314c34c86db0b420dbc4948619265a1ae440f8739157502be1dc8c8f18fa09e4617403f807e04540578529033a3402057cedb015e06740d087d31c2a3b646808dd31da204ec156875e815f0eec2d3819d030602bc0d0d3151a0102be05d80ae830708d468040af815e136c76c8dd307a23ada057d4590bde344c67b8cc10b7a02ba08ac03f022a06842948182834316ac3f585f50be213ac2de85290342068a0d2d10527a256140af41a18fa6136c1ed93a30d2215b40d082b711aa067411e8cf08343067465e4115807e0eec08a8e1b034236342d287d9033a32d409d9315046a5a446a58d2f0a9e0d4c15695e0834300fc08a818302ff4c5419e813b0f160b04a75838302fe04cc0908695209a4e9a0c1c19d1a0d045601f8183034208d498a813b0fa606fc49d93310376069437781151a9106963e98d41034a348a0ddc7d302764c540df81bb1c9e04563e98114837f3f640fd41bb8fa624ec99886db1336045411a813b02fe39020d0c1830776386411a93150b8a36440578e0a830706840ce8183195906860d081a3833a32b20d0c19d034606843e98929265a205c0ea8cdc83470fa42e287d3033a14443da893b2662068667986db1a09067e395851883271e2c03d94ea82ff0cf43c582c129d6039c08680bf13bd00fe0bf852902764c5411a8193193a311c64d8c3319021f4c01f4193846a04ec2949315030a31346518c8718721f6401f41858b8a1f4c0c283b70326067c36d80af12524024613419f8fa6316c0d28c3683271f4c62881a5185906166258c410a46309208ac11503f105fe6458c0302fe32443f585f509b616ac0c28c190fa61fac2fa84eb056e235411e8c70830b171c60c83db27461a442b68c2e82ff05fc60c818389d217ca0bfcc4302fe323c3ec8c91062630640ea8c5282ff31f46218c8f185e0edc2e3827882df24cc405893110c20abc1dc809328c205ec174838c82c305ac20740f7848a0de203cc0f709de266c49489331122202c03c931682ab1c0c244815513d6120495c4155891a58b20a2c00f1d3904c607d813702bd027e3ac83d92642060404f88ba825f0f8c1e1841b05f21594166411d801e385a08bcd99102e36e2060c00f1da502860078d78812b003c72640858d360c12040c00f1a0501e62ce8719095e12c427f85de80af1a6434b8d4e807b003c76e403b801e375201cc00f1dbd009e73c800f801e068c01c8b49004e00f40408039001e0684186803b050204745ac403b804e00e400781a1014200f40408057007602d40138039001e2e3c5f28b7b055208ec0a68be3299e2ec202bc03912f6003a01dc12f00722fa2013c03d010200e400781a1081a176401d91ed061a04bc0558457016a2d6407980950181003e0078039007a009c01d8084804f00e44d78056801f00e45c780270072015c007807902f2087c1e48169022e2dea03cc14510ce009e01c805702f2067c5ab8145004e00f4040800f0da624ec9988ef511c21a440988824804f009c01c805702f226845e583fb1732087c00783c902d2045c0a78b84801f015c01c8079028a219c8d7800e829f0b0c9a5407982f217648f6835f00f1015e01c8057169104c605682c306fe551a02bc057028900e601e8038823b1bb45d240a196c602163768be4804f009c09885830109009e0a785590f1200f409881730baa548c01380810c3a00ec18583a30e9a05b4461814d263602840aa811d03460ab45a094cf1695047608e8bac82ab08bc25085dd29d104761648b4301420b7401e89e71786047437d871921c6476419291cc804f156401e8026829f00f401c8081015616dc22b812f070e02d41ca81310baa14e430e94bd0076548c808834508aa039c02287a317ca05b46c982b50e6a201c2694131829e00f41084095807a00e409880810b0e06fc0f1809505ed053e2ac8144812b139c04a4145807a0892097c03d0455045e01e803b0f020c0c10d892928262f940a68bb0801f00f40078be880af00f4b088080809707747f8403d8c4a1f74481803d0f92176429082a3072a012c0188116809700f43e482a3072a1d3448c804b00ae06ec32d951080af00f43e4891900ae318c29083a880af16e44918514807b1f7473b87c92c4600f43ee8902807b00f43e480572b4604bc3eb8be8825f00f43e484bf00af00f42c180570fba0ea202bc03d0f92015c3ee87d7025e2d0cad18c8e825f00f43e484bf0fba053a03cc9a316d500f631280791232015c3e485d923da1f744e28b89067e3f842f692212a4652f401e8b7513f22eb439c86b9017204945e183eb0289))) (q (ReplayFast.packedGroup 6 0xfec4c0808501da0fec09d838100da018c00a800526ba0e643c594eb01ce04e40888123024223ec0e04123808a0c1c826820c8223032c16b80ffacba095c27640ed80da021405987a70fe603fc0d1828309560f0c35984ed01da4be207fc08501661fcc3d3806d06f6058c882823c81db137c1c6408580da4b2c07f833d01da048c9e88111280606641d0817f01aa44c4042837b02ca0c1c349808b0aee04cc437417f82460444a0185f5280e02141bd81550267081c3b6965282230cf406180d3280e04440424123acce108c069857528b103b607f8079055a0cf403680ed27b2008e01196af22b1008e011848508f24942076c0ed00d903fe091806d2a46030ca5e931501fe56f47b383af0fca17b42fa8717060e14ac022878a8247062411a8123067a4b2c03c931500da063c36793d10a5239ec359805725d24c0423c91aa824708d46e2833d262a048ca9194bd018604cc07f80bf03ae05fa091c123259614a4b5e8e7a824701b40c192cb00f2063c6e295bd03f2242c486932d266239a42948e7b02464ea43778195187907e60368183259601e40c781f90de609c434b85291cf509c69658e6883f3137c73441239cd2137c34b86f3121a4cc4377812318cd05163d6805880db05140368bce828b05149658e6080db06240a282350a5201e403684db1d3e3a441de82ad05a20f4448b8ea080db051403c94070bea4d543f28e911d423a7c0368e9a830719c4076c33d07064e349e8830680f301e498a8b8e80f307e498a8dd9046a060cade93151b3e4c5407680791b5e1f4c1398dd30b3606546178d9106a60b24871827084e74c5407680791b5e1f4cade81bf12764cc436d82718a52375a03cc893115600546e98dd7185e17143e5807904e23642076d315070a03b413989ef093e02146d74385a62a37420fcc1f9262a23a46de41838316060a0fcc1f903161f9432e818283f307e498a85cf0fca4c146e841f98a5252f4230819b262a10f46eb86970fca48847958685254e07e495d42c781660a3a138c7f1086d07be00a80da83bf0b0c2af82c6832f0f8c30c41878c0a4222063c54f0d361252012cc170d323212010c98519561a6467d4015802a09c41ae8005132500561e78015004a077c0c385732092034c5de4015802a07bca808021018e186c0cb41ef802a026405181c3032f584402c401587f60f3c0c081870ae641240cb80c3002a041440841df84e20f3c1c280250302061c2b990490186077c00280de804b0f3c05180990cb200920f0c1e103dd0b4e0ce824a83a7074c16942e184460b840ce838e87ef02940eb43f5a9d61e2c4ab888a87df1a5c11d43ed872e40021f5c00f077a5782192d49300d2258a000c3250dfe149c3a1800112422164a24400f801e3dca1f3c00f09390f8e0079380800b003c00240b3801e02ca02cc00f00b106ce00781b2835f003c0d743dd801e53821ebc00f28d50f0e0078eca877f003c97b43b7801e525a1d6c00f1e6d0ea60078b80874f003c69543a5801e330a1d1c00f17290e760078de8871f003c64f438d801e3ae21c4c00f0ab50df6007855c86eb003c6d24363801e31621afc00f1be50d660078e3086ab003c72d4349801e397219fc00f1d810cd60078d0a8663003c5f6432d801e3a02194c00f1bb90c4e0078ee48617003c7734303801e360a180c00f1dad0bf60078c9885f7003c74342f9801e3baa0d3c00f034d0bd60078c0885e3003c67c42eb801e3382174c00f19a90b9e0078ce885cb003c5e342e1801e3a2a16fc00f1cdd0b3e0078d38859b003c5d342c7801e3872161c00f1c450afe0078e248353003c0d442b7801e2eda15ac00f17f10a8e0078b4e852b003c5fb4291801e351a147c00f1b110a2e0078cb08503003c6b74279801e355a137c00f1b0109a60078c6884cb003c6504259801e320a125c00f189109160078c928477003c6e64233801e30d2117c00f1bc508ae0078db4844b003c5f34223801e345a10fc00f1d1908760078d188423003c766420f801e3bba0ffc00f1bd507ee0078d8a83ab003c0ea805883f311e48bb406b81be036415d806a83eb18dc44a41ef83960f4c9b381ef2a71078e1ca954483934ef40328dba8377017c6dd40798b4a1e040b480788347067c01341a1801e3cec0d08353033a33820d0c00f06f221fa0cfc00f030a02143844193801e067466141858192021400794bd0b06548c06180ff1ef63d9c002818507061a520c2c00f297a160ca9181331ef63d9c20481730f12001405983df052a0d6480c821482df003c6888d191fb2330a064c00f010a02cc3f987a70192045600787088193003c002811502de385c00780b303e219340658125026604e406b82571d961acc93d82af0192362a0b7c00f27021b3c145927e822b003c1b787bb27021b3c12c927e80e701cc17b40db801e3232064c00f1b0607e46a340af801e1c72042c03f0fca58142d3857b11e2117c3c48193262a1024a5e85ed24423cac099870d0d1a0ecc0bf83de807f00fc04285ab0fd614a42fa85f109d213ac2be819f015e17d427584e909b60674679869b199e33c491e8cfe815f32446458c7d0fa631c4644843d0aa64b0a042c03f015e021408a80c91c4e346c09d9315046a397c6f68ecf06a610fc049869b1dd20c143e480da81930abc3ec88e1126a228c0b784e9046a) (q (ReplayFast.packedGroup 6 0x12c01781070eaa00c48f64107abee012c3aa802f03ca041c08a802683cb012c3aa802f23da012c3aa8031805e0f540188058809710743f2874d285a012c474935b1175075e3aa8026837313ac24d404b8b96012a089c1130f8905fe1ed80b302fe06e20ddc9b7053d06e60f280b3037213a46e283db03ae173c0f881bb0726130c02c41f182ca01620f2c0b303ca5752075c0eb01de073a0f2c0b307b605fc0f241bb858201140dd863483cb02cc0dc84eb09d237140eb85cb00da0e4c3b88307034a01620ebc0c10c7202ca0e9c7eb0165073e0af805883930d3c253808701ad070e05f896a83770b0405293e10bf105560aa849b00d906e605987eb0be906ce26f806c834f58bc6a8419b856e0d4c1664185893206120cad315005d06160eb806c83070c1c0364173887a01b207bc69901ed05b627894fa80db01b417b41518ef21c1c3be414f8b56236c9d1872307321a3a0a6c57f0be1051e3f5872b2d4104f601791ec818708ac119819f033a11841d2409b8b4a08cc2ce85a106521e7c11d40638582018c99483a1207e08e41b982c103964d9c7a589a9015a13b404d406387024eb41fe83cd1aca0f8c36795d3028e0fec1cf81e5058204f40e681cf018625a490f809b029a139c03182f6829b125c276409b8582037c06e809b2899030e16086750cf21d9c0b2816301ce0484144805b114e13b406180de828f0e049d683a1079a35940f280b30582097c13080ad12b20724106413d87020b0405480d701be07942b880b3016a551c2768959037604f2074c4eb01d104ee0d982de80eb05e403a4111877a0f1c13c410b86a60472044c0890765040e20381b9053903b625281d3061d03a613980c381f2037202ac05506ca43f202ac36503d2015415e8767042903062d580b280ab0da402a406f8d320b0a02ac3ff12fe3592000c6570001012e39f85f080731e0c3c0820e805f0304112814f005e005402a80af00de030c3ec80e911c224c443087c5037a24a443283e506f20d4410d803907c6012c1b640c38186028202ac0552bed03a606d802f01e201d60c182a280df00bc01c806f046603c41d1406f807201bc11780c3074e02bc3ec802f029e2384494932d00ea0de41d1835102ae0dd440b81ff00aa059203ac039005e0eb40ab83a280df02bc0378699005e06541ae87d9077a053c01c80c3010a1e0415183a302d2169447083e504365784494845d10ca053415b86dd06360ad4418836c80df00bc0ca80c3075100be061806f075202bc34c806f029e02cc01789c30072030c04282e507460b340a683e5043601d415b406f805e00140618039029e02cc23080ca805f02bc0a7802f00de1f6417284ab034501be057806f029e00e4061808501d2068c07640f787ca086c38f858c81db0f1c1d182a3059a0b941f2816901ed03a601784ab044901be017814f018601bc25583a880df09e40c283a880bb02cc065402f8166030c35983c3000a053c01c80850316016400a81a308ce45740bc81a7107e204c06584090baa3dec02a94bd0336404448f91d124c648b4017805d00dd032e3f987a707c61b3c07640c3807202bc0a780cb0206044408580c301d2067c02c40c38196016416096652cce0e541d080c307e9042e065813b0136029408581c300b103a611582df043e0bec07482688217053c05981030f4e1fcc160803907c61b3c93f8315021504ee1e9814f0166040c3d387f301960b0401c83e30d9e49fc0e5810b10a20dec10b41118506032c02c410381960b0405981730f121024088813b297a0d6c1ec80a90206051c1ae895105b605b209dc0cb029e016423080552bee068a088c0cb1ef60162081c13b0205032e16080ad044a054400a40398072028406581f1022202b402c41118582035a060c14f004d00e60a780270c3a15fc2c18111015e1a641e3814f01661e9c06582af0072030413282110f3624d4451827b2cd203c41df83e7083509ee2c182b4842316742d0830b042202ac21640c1807218742de857f0b06044437680af0d320f1c0a780b30f4e032c1f480db06020304494932d2bb21ed440b87390d720a1c04a40c18db61e6c1c6859d015610b406040398dda053c05985830f4e032c05788e112524cb401c8225060259a440b80948073160c01c414f8166053c01e41ef88a63bd20a7c1ef04f60fec0a780a084f70b4404a827b0f960c9c01c42d187f60f240b4878105a200ec19e89290272238219ec21b2826260408e42d18dda160c18080390f9643e213dc27b00761eec112427b829a0c044708929265a3f64828803884e713ac06f427188321fca12bc5752abd08f637f860283af075c298847f0c5d07e69ec9593003200340b1815f06f604820ebc53103ae1204234918483af45d423a92a4836b0f8c988418f836a063c6dc41c185fe06420ccc57729990626b238183861a01620bfc7eb272502160428279055a0e9a09dc045068904e6059803d0fb21894013413380760aac050412387460aac1d44111802a0892076d27f010a03b2085c027055a0e8a076c3a703f609ec13c408585560abc115406388da018c23d846f258d018e973848725510056042801500c61f9c20495ef000a10d2031c78b00ab548c061876b08c2042c08281a2802b01b404280b3002a224c02a89c30fe60f8c367930923661214967401581da) (ReplayFast.packedGroup 6 0x9a0d8d65d01ae136c0468246835f4974933815122bd062e9658224828b2fac0a2822482e70e0c3be816327ea125a0adcc6502e631820a5d1a903be45fa09dd125224e050c89440f1810613242534033806606dc01891528067455c03692528037006c4d4913701e247fa00dd137027647748ff801b240204bc8fc80330c52052ca8a824b11b24e8411c84a902af0e0c02c414b803648048ff9137025e47e40a58156803747fc89b80f1226e47fc8fc814b003504ee89b813b23fe44dc8fc806700da056c900849103ee59ac292824b11ba2064456413b827647ea0adc15b095244dc8ff812f23f2062c0198629281e4e2c11c415ba3fe47e40c5913d239219c40ad8216831719c489b91ff025e125c32493f5240d056e0ad8058827747fc0cf813b23f1055e3b29204827747fc09d844d092e47fc3b192050297141c14b938f042104ee0d7920681e301b48fc40e388b20372048c3d30396038c1fb81c2806b024401a40bd80b2026600281b9002902460028059002a023e33c81b8806b3af467982c11ad20a9c2e482c5006a023c3fe8e68811f194c1dc8e7b013e37d201ac21b0d863a5c49d9331273a05ac1f98783078e040412187c5123a1fd43cb859d006a1c0415940759afa23d4656404b8d860c72005c3c528e10016059803d05760014005804b06c2055c138826f081a098403a869d009101d609c826f048a1674a36893110c2103400580050096055c1b08261054e0124138831905ba194403a819d0c2e0e9203ac59d07d60d5c44293df28da24c443083dd0f020ee411982f505fa1ec43e284ef0b8e02440e380990a2e18ac6c7404b84c20162005c2610272001416082a7058a002c057811100960b7c13c82e70d3a580c0ca89310456218410d8249027603c403a404b801602bc1308139000a0b0401782f10516580c15d893100b20e9443086170f620e2c17a400b858a098412284fd0272001405982c1031609c411083f10786097c0258615060a227404693310016093c170404b854e0b040028139048a098416282710442097c059803d077202cc35983c304360fc4135816b09fa1e042ce819d0016052c4948931011a016443281b108ba21849b287c506c609640de803505960c7c18d808f00a609fc02580bd0d7a23fa12fc0b3078639ec16f859d078e1e6c49888610c2e582c12f826884430b1400282bb0456067411982210745052e0a5879a84e30b04050426184c209be162802684c3098408a4265833a036a130c30d0009091600282c5005e0984132832d061a0912132c2c5004e00144848115805e0452130c2c5057604e400282c104c2242424f813c84c300bc059831304de0ca4196833f048a1ec412fc08d049f4d9402c4093ac061a7404994c8848b09140ce8334829b15dc0a641c38582070a125c467071108e623384468423119c1be406d890a01b20f2c48700d9077e241806c83af120403641b7891601b20d0c55300d9067e23c806c833711dc036416188ea01b20a9c47100d90546237806c828711ac036413188d201b2097c48f00d904a60598270824f13a4a6b411d881a067a085c3831fe1041e16088ee81c7006407140f7ad220c8a03cc079005d028e160839a813f0e4c05940998b4212b204bc0a50a1d012e3b48450808f0034b35403b9cfa0bbc6734023804601b2009c04b002500c623e806c802700ec1958755002600bc8f6803b1e9217443a68031036e13c402388c880631d540138031012e042c04a4097805e0e0c0578013007657243e480310132025c12283630e660d9a04bc02f015e067404b81a081330b4c1744097824e0baa009c0af00763d24ae487c90d8a00bc0188755013e004c07b80990146025a04cc0310076027c3aa802f1e921b14ae487c9015e004c07b8383065e026404b40f781660b9407b80b5137503de0cd82cd07520cc415b82af0e3204ba061d5fd042d004e7a486c50ba21d3422094a5049e4f14009409f865600ee059803d007600c400285d10e9a027c3e380c307b202a449186cd0aea257a061c031025204e40838143005e075c00780c3055a067412581530489030e0ce8232813f00c401d80f7025204e4083814303ae00bc3aa874d0186027c08e8048813f0e0c1d08005015222a40f1809f0262037c46b8f5109d9030e00280ad03c61a4405a815102c20ab4061416187d60d4c16941518b3a1694122410780620014059803b01ee041c04a412980620014059803b01ee041c0eb8755088204a408e8094825303dc0948441005e1d54024411d81861b6c49a88a302720ab419b811c828700bc0404127805e00c4174835305921d3419a813906ce438c079809f05e9041e3a68403117e050c1b7875d117a049c3ab40f78eaa00bc01d91ed016a016201dc755004e00ec112406f81660a5201dc0b300760a3c037865106a900ee3aa8085070600c4002874d00760b3c328810706a60a4201dc03b005e01bc07b865105d503de1548139006205840a880f682c319441af415182720582037c03b04360aa41c180310166522401780050ba21d3418c810706a601bc174844105a501be1c180b300de487c4ae87470a9653a42ba8589028205449de89490c1101be1c180b3000a083409c81df00de06f4adb4107a48e493c8a881af248a487c88e806d090a490a005c6db02720f0c005833e8063)))) (q (q (ReplayFast.packedGroup 6 0x72c10483b72539031e05987f3015e009c112802f018e020409c80010166067406d857101421a6493d86b3030e02c41c3845727860e541cc80fb136e0a82063c02f0102009c1578225014215c413240bd8ae203f408e40bb8b4204e409a40a781720f040b482c922061cf440b93331276077413e933105360e7447083a6813f083410a80452c9900ee367803a813b04bc03692c88133052c8d14031836e054c018916e811f064c115408ba522070c9444089800206ea00ac413082e06ba002c0050029021e00080de80a74c249768143259d013e029804e80ff499492d814324dd01ee043807f09ad01e68b2928302a24a2a03ac075033e01b49574075a31e050c8bf405380a645ec0a1918a80d705449724053833e01b4955404fa57e4b840a8919e808f011c9589171033e4a82023c04700da05449694047a302050c8c84015802a4ad201dc13907c649fa01ac7c90bd6212a00ad2d702a24652005d14d02a248e2004d65313010016002813102c245da002d2a703ae461a000c01500122d8c0048005000200d43d68beb001613a405588150d2206241608b7b17421ff415d8b8e806b00540048b6300122d240ce800b858a2f04004c005000200240c4800509d2381c4b3800509d21eb42fa849f008e055431b82c10eda081c3388691019e023401a87c90b52523c00a82c5054e0dec04f81632ca63d749c2820106720a94005893b273a4cc401d8053185d00ee0ce8ef51cf5002e162816501e6005416082a70016013c0ce8c2e8017014c431880b007607dc0058c8b037e3242029c075264a00ee0c7803a809f045c73b4047824e001201ac005006a049a01fc84f02c500d6002808d013a00d42d484e9291e1eb42fa87c90582005415d95f706ee03cc3498163027e34040fb803f0016300a01fc82b265a06fc6834035802a0b146734009800a00042d484e905820664004948f008e133c33c81852756042a004c00509d217d42d4948f009a047400486710576082c0b18165024a039c01a80a702421db40d54035858a00143d6818f09d217d43e48e070b7a005416082a7102a036434880b9006a070484f8838806b32e4654818d19d9002600285a909d2523c0c2910529d500060008009000a062402c808f268e1944882809f00a5002e0bd819d0b3e33fa004c0050002117c02c800100120dac002933f03e64d1c32881f1007e099c082800b226200a48828397072a0e640c18201068e54cc069808b0ece0532004c0090017023c00240098ca24d1c0049105030500261b581f10ca207cc99f82bb001203d43678005028e19d433b86e504ea08b2004d1fd057619d433b800904ea08440d94009a3fa00143388015058a0b0415385ab0fd608fc2fa814d0be21b3c0c781a709b6053c2de86910dee242c4868913265a20b49ce834d002e056c0048cff19ca4cec664400982b605ac17f8e7d0f061edc39c87790e2200241c8800b1cda39ac6fa81a10291005e95e92a9033e45e2004c15b078a225c10d8daa8003055c0028059000200242758017092500260008059002e0022008c011020a057200bc01502c607c403383108013000402c82bb000a0054160816303e2039c0ac8017006a17d403587c9161a06243f5800510aa14242e682c1054e1acc0d980090422031c0278353025a02ec05e403580b2001400082bb058201ec35980530312190c0d98211018e1f4c01a405385821acc00a8079036500d636782c501ee035400a82c1054e031c1088021009e1e0ca44816b00120d4c0968337059202ec398889b08ba08dc8dc400180020162003c007233645dc0ef91a4800f001c95d812f2589001e0f2806d25f50006002801505821cbc0038211006a0b0400a80050e5e001c0108013018e1724108800101a60b1415d80f702c6050409281f10b9616b4146858b020a12e4027888b050a16144ae809904263e6c3bd87390f6624f444088e30013260c71f40078002034c00284eb05821cbc3598163028207c42e582bb000e16b4146810511160a142c2895d0132084c7cd877b0a86014c8c3919b03364692003c2c1000a1cbc3598007000213ac00a82bb058a004c2058163026e05042e5810f0b4e127c0f3961b09e20f7c4ae80990426255400480890b1d043e0f8810f0367014c8c3919b028645da087c1f9243e4fd412a821280a7014c95d819f254d014e036815125b9000616080050e5e1acc2e585250576043c2fa825712ba023c0aa82070ece1db40d9805300024654978806d2569000611082332296450400091ac8467075c0db92ba844345a40eb928683670054160807881334f6c3b3854480f7001400a87eb013e17d406a814702c607c49c4807a80f3084401ac021033a009200ac005002a06cc9e04015806a02643e98015036601e400285cf05824d3402c85a90756523c3f5880d1a7e2dec5f1892d17d102665f58015813200520d9c1b3000900d60028035036713a4275801500b1026633c8098817b45ac9498161251d00d600280bd0cf2005401a865d00b100d600282c5032a19e41848221031e1b3c03c87c9046a00d205ec005046a02f201ac2c10d66084401a81b325e908869e08004804b306434d802484230b14160805780ae39ea0fbc3bb0e89071e16295b4806700cc92a926903ae45620e1c15122d906e609c83c30d66021493d4115822a) (q (ReplayFast.packedGroup 6 0x204c68e400f800a001a005c00b044a04541b780db000a04e400080b300aa194421a8063001e083c0ff81fb220e044a007c0b3007a018c000843500aa04e4017800f02de510c145400f8b4a000412983b500c610d402a8139001e0e9c34c8196801f0404050400b8072002c0a2818b0f5600ea005c0db000a00041c18215042e07740de803f001e10d40318133001604e40178033074a08bc1d3837503fe0bcc1c885fa806704e4017811305160a440fd804b0605002e01780b304460d5410782f90016012c1ce400f807e00041c18005042e06f40d18293001e036c09c802f006500fe00080050706085c0aa81bd01b604e4017803f0076003c203804305ce02f414588e10d320abc498809310c2202402490cb0362139c10c87f700e5010e06d803f0346036c01f8043001e0014000829300a6016c15780a080b700fc0008005052616941c1813905f609e44708929126620dc405906501720b5c04687330da9014e0008005052600fc1c18139033a0bec13c88e10d3224a4498883710c2202483280b90361010e06d802f05d606741ac403f812a0c040008005070608540ee84352c1a014c6b2839907f2018c10b8139005e00fc10e81fb057e0f5c09588e1059224a441b887d20ca0ccc05c873905ae010c0614053827200bc059822306aa083c17c82c305920bca01fc139005e000405988170b8a24ec4a0933110762384145803f059e029c8324039844a006e009803b070200040318005089653ac00d8217040a150c013c4970305006e002800112d100160028224801306b4319823d2b190016004800503d200241b794e5000a009c33c806903fa0184338802f00024d1c1a080cd00724ebc00d81e1034500e6000836f01f2037c276802f0bf2136c3c581f300a61a4401c8085004500e60008433086a036c1f1803880a701ec2db85af01a6071c090402780120dbc33c800101ae037425984ec80130014330802707021e2ca75867901ce01949de800901f203fa004c005004e0e0433080530cee1db401794eb00ca1e2c07381590ece4ef49c1839709ee016c15c80db073207f400481250cf2000421a813901ae037c05c8317018a0a6427681e72b12013c34880af1dea24a441b805d05d21c6467f405d87ae1b440c84053a5d6009a01fc02f05160a440958302804f001401381eb01aa00bc01f815901ce1e2a01fc0050406058a013c005040619849de806502c5006e00080b307b202a405a8850802b000402e400f805e02cc1704005807e0012005c0b3058e0aac1ce40058016001400080b30ee6003c0dc8085002a0e0c09e4015827200048af80ab01be035cabe84e724ce067c938400f800a003c1c1806e801f00140058351001e1a4400a80db004e169409c802f07d60ab404740158c6e0824063400f8002003c054820904c5003e1a8800f0412041a007c0db005e009c0078049011e0ab405d400b800a002c33b8209002a041c1718f4703aa0f3401d877300a604f405e8026802b0014104800b027200bc00080b3002a0b1c01f8e7b055e006c3b9927b0786090417080ab236d00fe1bf8004802b001400a803e80a7101c114403f87060ea200ac005001604e40008699002a49ec157838306fe0b9200ac7730009002e31b8001016608240058407002a07b42828103112a02b41f687730ee24fe200ac0010166061c3ce8102801718dc00080b3001654f435786892c6e00fa005c00b06fe00ea005d3ef27c5001600a800b0002083400286370cf219d4029825d04a2096c0e680df01ae26dc27686a30d52136416c84070075014e00080b30ad642543ce8689020600fe3de803a802b002c000820d000a02cc01f8679002a097406540158d9602cc3f981390002037c06b957d00a6022c00a822b0d86087a01fc00b00020834002803f04ba2d7c06f867901b213b201fc00b000208340028139005e02cc359808506e219e400986210bf206bcb268129007e0892019c1d10226023a005c001041a00140598429001615ac84a86892c6e1f9c05986b32c22036c00083710d2219c433c83e30072136c06f80f9024600ca01cc139005e02cc37981ef1216088c842820e8017000410680050d2219c49b693ad04ba2d7ca0a93bf07c219e406f80d70d96136cabe83e3016600e409c802f000201fc379801712162434005932d0102087410782bf03fe0d240b5826d0eb5020609c802f1d2e0202063c0b305da089c0e240058002083400080cf03b200140678001015a035c076954703c602d431d81cd0cea031c4db80f5168a05f44ad87c281eb00ec16a813c818f036401d86cf018e1ffa06cc0b500260362076c001015a551c05a80b30fe61db400986bb01b3068c09e40cf8cf2000406780df01ba03e411240cf800a033c18680010166036407680cb01a6004c19240ed800202cc21483cb0ece10841cf83a107fa0f8c36795890cea03b4a4981b300fe028415586990739036600280cf061a0004a2380d327b6564c46a866701ab004c01d40d3805e02cc0d982e10d320742067c0050c76000405981db013e003419084e727b605940d982950d320ea2002c0010cf219d435380dd062e001401986eb008d031e3a493e48137000405480de807702bc01383bd044a00bc00080b302721fcc06380cb0d9e00ec1f182ad03fe0e9404d86190d221b9c1f78107036a) (ReplayFast.packedGroup 5 0x495c935806d22b500260e987c9005a011c01f800d00121dcc0c1400983a6471402386910002000c01e8029000a00d400f800909f61f24016803f001a01347a784db0d66018400a81f101ca009c338801d03fa23940e580890056046200ec0270ce207c40308001041a019405f80d7129e007403e89b70057047473d818f03de318a00ec10d00b1002602386910002000c01e8029000a00d400f87c9005a074c01f800d009a3d3c3598061046201fc29f8023004e18dc3b9876d0d5a07c4027867b00b24e340a080970122035c09085f90056073413580790102021400e806d255a4a04905864f0011007609d916f22c644ec209801c8103067c0a1917d2272458432a800880f301e420982b110da21cc9ef834b2b1a4854b4c913e803f00f400f80ef2cbe001201ac7c9005a074c023803f001a009c3b9816300b10036348800100061acc030895929264f3c014807f001a019c29e805902c6057c1bd8034808f074c000895913d200c60238031008e02048b981312305023e000862101b9022e0a8919c810b4b7c00b806d23110206023816103ae4a8a03fc05f00ba05b203dc0270706000445b4035834a048402f80eb0a91001601a800480e70534002406f81d20012034c2570009018e22f800480c33714002405f8b96001202ec5a70009016e2e6800480ab13ac002405389d20012026c7e50009012e2fa8004809317c400240438bde001201fc5eb000900f62f48004807716b400240398b520012019c03324aa07948ac4033825e077c8a9402f889205fc4ac40298d0e072200dc01b000a013402c401b800a016411a818b067500563f880048027581400240118d2e3392007c66500174f3c000811e800b0894005800f08ae03ec05580b50b6e02c4a9f8001000a00bc1c180d7042e08544db944d2a6201ea007c3830002001410a8033016600e435983c30016003c0178013097a07ac01d801b080e0044360802901f61e2a009c001000a08540078085002a49648ae9273002609dc9d592628073002c0028001016615c43dc83d90152562c04d875909da060406b80fb0706058c02f860712b2235c10a817302ce1d5c9de40338016001400080330ae20f6405486cd013613b43328496806702cc35983c30d72003c0028139000200e41c19249042e00cc0de815509b61be4486939d007a39ec163839d08223e3a01ec0b3078604e437c890d273a044449282810f8a08ea01cc00f010a0e0c019c005097a002c000821503d64c6c16b861b0f15003e00580b32c22016403183c30d66003c005961100b20f3c1c08d65000210d405980630d660f0c20681790d9e0f8c8d581a9107e))) (q (ReplayFast.packedGroup 4 0x1a001c003007e017401d805300aa001400a801f00390056001800500ba00ec0298055002a007e0fc8058802b005402a800100461ba40d940158182014c002805503ea000400a9593004600663708016802b53ac00d4005807e017401d80c100a601540138013000a00bc3599493279e029400c8067039e046cac2837b012d004e04c809d25fe0794961400580aa001c00086e90019000e00180532b5e00040148055000a00460d98055002e000436c8022800b01cc078860f00a6020c02a80512926019c126876700f60162001c055004201243b980032b26058c00d400380060014010804900260154000802303661b643b68055009e000401180530ee607c400a81d30ece1f2407580d1002e1b3c49b826b032a486c02c94eb0022050404b8267003d0046029805901e6023400084fb02b2127c0848065013e03241188e7b00220ac43c98871108206a436a882b265a3a5c34b8e72802f021400b81430115008600d805500f5001602a805300120122001c05500020014001869100aa00140b8805300020094013802b161a0082015c0530146019ca758058804b012402a8005076205d40b8817700a600043b9876d03e2146402080e1087602da010c03700e2009a00fc0250042067402b4005800a012200ec075258601ac8d1400d8066) (q (ReplayFast.packedGroup 3 0xd0c0f8400780060552002c0030002010c02f80e28007000c02a800100160014006801b29d60e0c3c580070046039c06b80130012013410686cf008a26da004d31b0532018c367400580a6003c017800500aa00040118053001e00bc00280550012006400e400f8042003c02a8010802706cc374801c801f000c000957d01ad0036029889502fe01da005c677004e1814002400780060154007400580060154005400380aa0004001805b00be00f400296950046007400386e90dc206cc9e18016800f0154001805f000a5a5401e801d0002008c32d8018800b000c01e805f00a60154000800d004e004ca49802f0dd2) (ReplayFast.packedGroup 1 0xd8383000201bc0018001000e012c034803101ba021c047800500be00e43b387730a92)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39406 : (runProg 6 (evenMask 217) (s39406,get4 s39406 0) p39406).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1.H2 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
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
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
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
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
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
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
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
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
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
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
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
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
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
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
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
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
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
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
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
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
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
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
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
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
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
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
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
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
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
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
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
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2842 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2849 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2855 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2858 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2860 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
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
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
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
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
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
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3334 := (m.bitC 1 3 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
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
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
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
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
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
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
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
  have Z3899 := (m.poolC true [11] [16, 32] 1 0 (by decide))
  have Z3942 := (m.poolC true [38] [16, 32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4091 := (m.poolC true [11, 38] [32] 0 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4315 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4323 := (m.poolC true [21, 26] [32] 0 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4335 := (m.poolC true [21, 37] [32] 0 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4339 := (m.poolC true [21, 38] [32] 0 0 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4391 := (m.poolC true [22, 38] [32] 0 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4439 := (m.poolC true [25, 38] [32] 0 0 (by decide))
  have Z4440 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4475 := (m.poolC true [26, 35] [32] 0 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4479 := (m.poolC true [26, 37] [32] 0 0 (by decide))
  have Z4482 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4483 := (m.poolC true [26, 38] [32] 0 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4488 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4557 := (m.poolC true [35, 38] [16] 0 0 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4631 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4632 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4641 := (m.poolC true [38, 61] [16] 0 0 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 62] [16] 1 0 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4648 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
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
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5915 := (m.poolC false [33] [12, 60] 1 0 (by decide))
  have Z5935 := (m.poolC false [53] [12, 60] 1 0 (by decide))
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
  have Z6001 := (m.poolC false [3, 43] [12] 0 0 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6003 := (m.poolC false [3, 43] [60] 0 0 (by decide))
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
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6131 := (m.poolC false [6, 33] [60] 0 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 57] [12] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 58] [12] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6353 := (m.poolC false [17, 23] [12] 0 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6401 := (m.poolC false [18, 23] [12] 0 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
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
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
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
  have Z6473 := (m.poolC false [23, 53] [12] 0 0 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6513 := (m.poolC false [27, 53] [12] 0 0 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6515 := (m.poolC false [27, 53] [60] 0 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6533 := (m.poolC false [33, 34] [12] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [60] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 43] [12] 0 0 (by decide))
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
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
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
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6637 := (m.poolC false [43, 54] [12] 0 0 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6642 := (m.poolC false [43, 57] [12] 1 0 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [43, 58] [12] 1 0 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [43, 63] [12] 1 0 (by decide))
  have Z6651 := (m.poolC false [43, 63] [60] 0 0 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 63] [12] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6673 := (m.poolC false [53, 54] [12] 0 0 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6681 := (m.poolC false [53, 58] [12] 0 0 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6683 := (m.poolC false [53, 58] [60] 0 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6685 := (m.poolC false [53, 63] [12] 0 0 (by decide))
  have Z6687 := (m.poolC false [53, 63] [60] 0 0 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 63] [12] 1 0 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [57, 58] [12] 1 0 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [57, 63] [12] 1 0 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 63] [12] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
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
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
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
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 54, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 54, 58] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [53, 54, 57] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 63] [] 0 0 (by decide))
  intro h12 h16 h39 h56 h68 h72 h80 h84 h98 h103 h108 h124
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u39 := negOk (f:=f) (i:=39) (fun eq => h39 ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u20 := (R u84 Z989 84)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u120 := (R u56 Z2840 56)
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s39406 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3328,(R Z6422 u108 108),(R u1 Z3 1)⟩,⟨(R u84 Z1022 84),Z4328,Z7506,(R u84 Z1022 84)⟩,⟨(R u93 Z1591 93),Z5064,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u49 Z2497 49),Z5608,(R u49 Z2497 49),(R u49 Z2497 49)⟩⟩,⟨⟨(R u65 Z226 65),Z3575,(R Z6546 u98 98),(R u65 Z226 65)⟩,⟨Z1170,Z4488,(R Z7688 u98 98),Z1170⟩,⟨Z1831,Z5159,Z1831,Z1831⟩,⟨(R u49 Z2693 49),Z5733,(R u49 Z2693 49),(R u49 Z2693 49)⟩⟩,⟨⟨Z491,Z3797,Z6681,Z491⟩,⟨Z1347,(R (R Z4643 u39 39) u103 103),(R Z7823 u108 108),Z1347⟩,⟨Z2144,(R (R Z5286 u39 39) u103 103),Z2144,Z2144⟩,⟨(R u49 Z2902 49),(R Z5968 u68 68),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R Z718 u80 80),(R Z4116 u12 12),(R Z6848 u68 68),(R Z718 u80 80)⟩,⟨(R u124 Z1458 124),(R Z4961 u12 12),(R u124 Z1458 124),(R u124 Z1458 124)⟩,⟨(R u109 Z2320 109),Z5489,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R u45 (R u29 Z3115 29) 45),Z6178,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3385,Z6451,(R u65 Z29 65)⟩,⟨(R u29 Z1057 29),Z4370,Z7544,(R u29 Z1057 29)⟩,⟨(R Z1653 u80 80),Z5100,(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R u113 Z2521 113),Z5641,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z282,Z3618,Z6580,Z282⟩,⟨Z1198,Z4531,(R Z7733 u98 98),Z1198⟩,⟨(R u109 Z1905 109),Z5186,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2769,(R (R Z5767 u39 39) u103 103),Z2769,Z2769⟩⟩,⟨⟨Z510,Z3857,Z6710,Z510⟩,⟨Z1365,Z4686,Z1365,Z1365⟩,⟨(R Z2187 u98 98),Z5420,(R Z2187 u98 98),(R Z2187 u98 98)⟩,⟨Z2971,(R (R Z6002 u68 68) u108 108),Z2971,Z2971⟩⟩,⟨⟨(R u16 Z787 16),Z4155,(R (R Z6867 u68 68) u108 108),(R u16 Z787 16)⟩,⟨(R u93 Z1490 93),(R (R (R Z4983 u12 12) u39 39) u103 103),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u45 Z2337 45),Z5525,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3205,Z6242,Z3205,Z3205⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3472,Z6480,(R u65 Z66 65)⟩,⟨Z1114,Z4427,Z7629,Z1114⟩,⟨Z1729,Z5118,Z1729,Z1729⟩,⟨(R u113 Z2557 113),Z5673,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R (R Z323 u8 8) u39 39),Z3677,Z6614,(R (R Z323 u8 8) u39 39)⟩,⟨(R u84 (R u72 Z1239 72) 84),Z4564,(R (R Z7752 u98 98) u108 108),(R u84 (R u72 Z1239 72) 84)⟩,⟨Z1947,Z5229,Z1947,Z1947⟩,⟨(R u56 Z2794 56),Z5797,(R u56 Z2794 56),(R u56 Z2794 56)⟩⟩,⟨⟨Z547,Z3885,(R Z6801 u68 68),Z547⟩,⟨Z1403,(R Z4909 u12 12),Z1403,Z1403⟩,⟨Z2232,Z5445,Z2232,Z2232⟩,⟨(R Z3021 u60 60),Z6035,(R Z3021 u60 60),(R Z3021 u60 60)⟩⟩,⟨⟨Z901,Z4203,(R Z7138 u108 108),Z901⟩,⟨(R u29 Z1506 29),(R (R (R Z5004 u12 12) u39 39) u103 103),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u45 Z2385 45),Z5545,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3259,Z6292,Z3259,Z3259⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3531,Z6515,(R u65 Z126 65)⟩,⟨Z1143,Z4452,Z7654,Z1143⟩,⟨(R Z1814 u103 103),Z5139,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u113 Z2605 113),(R (R Z5709 u39 39) u103 103),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z406,Z3735,(R Z6652 u108 108),Z406⟩,⟨Z1310,Z4614,(R Z7779 u108 108),Z1310⟩,⟨(R u56 Z2044 56),Z5253,(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨(R u56 Z2849 56),(R (R Z5837 u39 39) u103 103),(R u56 Z2849 56),(R u56 Z2849 56)⟩⟩,⟨⟨(R (R Z614 u80 80) u108 108),(R Z4079 u12 12),(R (R Z6829 u68 68) u98 98),(R (R Z614 u80 80) u108 108)⟩,⟨Z1442,(R Z4928 u12 12),Z1442,Z1442⟩,⟨(R u45 Z2299 45),Z5466,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u124 Z3079 124),Z6102,(R u124 Z3079 124),(R u124 Z3079 124)⟩⟩,⟨⟨Z954,Z4231,Z7323,Z954⟩,⟨Z1553,(R Z5028 u12 12),Z1553,Z1553⟩,⟨Z2452,Z5571,Z2452,Z2452⟩,⟨Z3293,Z6382,Z3293,Z3293⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3335,Z6430,(R u1 Z11 1)⟩,⟨(R u84 Z1030 84),(R (R Z4338 u39 39) u103 103),Z7514,(R u84 Z1030 84)⟩,⟨(R u93 Z1595 93),Z5068,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u113 Z2508 113),Z5616,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨(R u65 Z239 65),Z3585,(R Z6554 u98 98),(R u65 Z239 65)⟩,⟨Z1175,Z4507,(R Z7696 u98 98),Z1175⟩,⟨Z1835,(R (R Z5165 u39 39) u103 103),Z1835,Z1835⟩,⟨(R u113 Z2714 113),Z5742,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z498,Z3823,Z6685,Z498⟩,⟨Z1352,(R (R Z4648 u39 39) u103 103),(R Z7829 u108 108),Z1352⟩,⟨Z2151,Z5292,Z2151,Z2151⟩,⟨(R u113 Z2928 113),(R Z5980 u68 68),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z722,Z4123,(R Z6852 u68 68),Z722⟩,⟨(R u29 Z1472 29),(R Z4968 u12 12),(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u109 Z2324 109),Z5501,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R u109 (R u93 Z3147 93) 109),(R Z6194 u98 98),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3430,Z6458,(R u65 Z34 65)⟩,⟨(R u93 Z1082 93),Z4382,Z7565,(R u93 Z1082 93)⟩,⟨(R Z1657 u80 80),Z5104,(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨(R u49 Z2525 49),Z5654,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R u72 Z287 72),Z3635,Z6588,(R u72 Z287 72)⟩,⟨Z1203,Z4536,(R Z7737 u98 98),Z1203⟩,⟨Z1924,Z5211,Z1924,Z1924⟩,⟨Z2779,Z5773,Z2779,Z2779⟩⟩,⟨⟨Z528,Z3873,(R (R Z6724 u68 68) u108 108),Z528⟩,⟨Z1374,Z4703,Z1374,Z1374⟩,⟨Z2198,Z5425,Z2198,Z2198⟩,⟨(R u124 Z2983 124),(R Z6008 u68 68),(R u124 Z2983 124),(R u124 Z2983 124)⟩⟩,⟨⟨(R u16 (R (R Z803 u8 8) u12 12) 16),Z4167,(R Z6873 u68 68),(R u16 (R (R Z803 u8 8) u12 12) 16)⟩,⟨(R u93 Z1494 93),(R Z4989 u12 12),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2357 109),Z5531,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3209,(R Z6256 u98 98),Z3209,Z3209⟩⟩⟩,⟨⟨⟨Z88,Z3493,Z6490,Z88⟩,⟨Z1119,Z4434,Z7638,Z1119⟩,⟨Z1736,Z5122,Z1736,Z1736⟩,⟨(R u49 Z2577 49),(R (R Z5680 u39 39) u103 103),(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨(R u72 Z332 72),Z3712,(R Z6632 u108 108),(R u72 Z332 72)⟩,⟨(R u29 Z1255 29),Z4587,(R Z7758 u98 98),(R u29 Z1255 29)⟩,⟨Z1954,Z5236,Z1954,Z1954⟩,⟨(R (R Z2834 u103 103) u120 120),Z5806,(R (R Z2834 u103 103) u120 120),(R (R Z2834 u103 103) u120 120)⟩⟩,⟨⟨Z555,(R Z4050 u12 12),(R (R Z6811 u68 68) u108 108),Z555⟩,⟨Z1409,(R (R (R Z4913 u12 12) u39 39) u103 103),Z1409,Z1409⟩,⟨(R Z2238 u108 108),Z5452,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u124 Z3029 124),Z6054,(R u124 Z3029 124),(R u124 Z3029 124)⟩⟩,⟨⟨Z908,Z4212,Z7203,Z908⟩,⟨(R u29 Z1510 29),(R Z5010 u12 12),(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u45 Z2398 45),Z5552,(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨Z3264,Z6354,Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3540,Z6524,(R u65 Z130 65)⟩,⟨Z1147,Z4467,(R Z7660 u108 108),Z1147⟩,⟨Z1819,Z5143,Z1819,Z1819⟩,⟨(R u113 Z2615 113),(R (R Z5717 u39 39) u103 103),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R u65 Z440 65),Z3756,Z6660,(R u65 Z440 65)⟩,⟨Z1321,Z4619,Z7787,Z1321⟩,⟨(R u72 Z2071 72),Z5263,(R u72 Z2071 72),(R u72 Z2071 72)⟩,⟨(R u56 Z2855 56),Z5852,(R u56 Z2855 56),(R u56 Z2855 56)⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R Z4087 u12 12),(R Z6834 u68 68),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u124 Z1446 124),(R Z4932 u12 12),(R u124 Z1446 124),(R u124 Z1446 124)⟩,⟨(R u45 Z2303 45),(R (R Z5473 u39 39) u103 103),(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨(R u124 Z3085 124),(R Z6130 u98 98),(R u124 Z3085 124),(R u124 Z3085 124)⟩⟩,⟨⟨(R u84 Z967 84),Z4247,(R Z7361 u98 98),(R u84 Z967 84)⟩,⟨(R u29 Z1557 29),(R (R (R Z5034 u12 12) u39 39) u103 103),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨Z2469,Z5579,Z2469,Z2469⟩,⟨Z3300,Z6392,Z3300,Z3300⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3352,Z6438,(R u65 Z21 65)⟩,⟨(R u84 (R Z1038 u68 68) 84),Z4346,(R Z7530 u98 98),(R u84 (R Z1038 u68 68) 84)⟩,⟨(R u16 Z1618 16),Z5090,(R u16 Z1618 16),(R u16 Z1618 16)⟩,⟨(R u113 Z2512 113),Z5624,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z266,Z3593,(R Z6562 u98 98),Z266⟩,⟨Z1184,Z4518,Z7704,Z1184⟩,⟨Z1850,(R (R Z5171 u39 39) u103 103),Z1850,Z1850⟩,⟨Z2734,(R (R Z5753 u39 39) u103 103),Z2734,Z2734⟩⟩,⟨⟨Z502,Z3830,Z6694,Z502⟩,⟨Z1356,Z4655,Z7839,Z1356⟩,⟨Z2158,Z5298,Z2158,Z2158⟩,⟨Z2946,(R Z5988 u68 68),Z2946,Z2946⟩⟩,⟨⟨Z750,Z4136,(R (R Z6856 u68 68) u108 108),Z750⟩,⟨(R u29 Z1477 29),(R Z4972 u12 12),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨Z2329,(R (R Z5513 u39 39) u103 103),Z2329,Z2329⟩,⟨Z3169,(R Z6206 u108 108),Z3169,Z3169⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3455,(R Z6466 u108 108),(R u1 Z38 1)⟩,⟨Z1095,(R (R Z4391 u39 39) u103 103),(R Z7588 u98 98),Z1095⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5108,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2530 49),Z5658,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z291,Z3645,Z6596,Z291⟩,⟨(R (R Z1222 u8 8) u20 20),Z4550,(R (R Z7741 u98 98) u108 108),(R (R Z1222 u8 8) u20 20)⟩,⟨Z1934,Z5217,Z1934,Z1934⟩,⟨(R Z2783 u120 120),Z5782,(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨(R Z536 u12 12),Z3877,(R Z6766 u68 68),(R Z536 u12 12)⟩,⟨Z1383,Z4708,Z1383,Z1383⟩,⟨Z2209,Z5432,Z2209,Z2209⟩,⟨(R u124 Z2987 124),(R Z6016 u68 68),(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4183,(R Z6877 u68 68),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u93 Z1498 93),(R (R (R Z4994 u12 12) u39 39) u103 103),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u109 Z2361 109),Z5535,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3233,(R Z6266 u108 108),Z3233,Z3233⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3500,Z6498,(R u1 Z92 1)⟩,⟨Z1128,(R (R Z4439 u39 39) u103 103),(R Z7643 u98 98),Z1128⟩,⟨Z1774,Z5129,Z1774,Z1774⟩,⟨(R u49 Z2587 49),(R (R Z5686 u39 39) u103 103),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R u72 Z383 72),Z3718,(R Z6638 u108 108),(R u72 Z383 72)⟩,⟨(R u93 Z1286 93),(R (R Z4592 u39 39) u103 103),(R Z7767 u98 98),(R u93 Z1286 93)⟩,⟨(R Z1972 u98 98),Z5240,(R Z1972 u98 98),(R Z1972 u98 98)⟩,⟨(R (R Z2838 u103 103) u120 120),(R (R Z5817 u39 39) u103 103),(R (R Z2838 u103 103) u120 120),(R (R Z2838 u103 103) u120 120)⟩⟩,⟨⟨Z560,(R Z4062 u12 12),(R Z6818 u68 68),Z560⟩,⟨Z1413,(R Z4919 u12 12),Z1413,Z1413⟩,⟨Z2243,(R (R Z5456 u39 39) u103 103),Z2243,Z2243⟩,⟨(R u124 Z3033 124),(R Z6074 u108 108),(R u124 Z3033 124),(R u124 Z3033 124)⟩⟩,⟨⟨(R u84 Z923 84),Z4219,Z7233,(R u84 Z923 84)⟩,⟨(R u93 Z1530 93),(R Z5015 u12 12),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u109 Z2420 109),(R (R Z5559 u39 39) u103 103),(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨(R u56 Z3272 56),(R Z6364 u98 98),(R u56 Z3272 56),(R u56 Z3272 56)⟩⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u20 20),Z3548,(R Z6534 u98 98),(R (R Z164 u8 8) u20 20)⟩,⟨Z1152,Z4475,(R Z7672 u108 108),Z1152⟩,⟨Z1823,(R (R Z5149 u39 39) u103 103),Z1823,Z1823⟩,⟨Z2628,Z5723,Z2628,Z2628⟩⟩,⟨⟨Z455,Z3763,Z6668,Z455⟩,⟨Z1328,(R (R Z4626 u39 39) u103 103),(R Z7798 u108 108),Z1328⟩,⟨(R u109 Z2110 109),(R (R Z5269 u39 39) u103 103),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R u56 Z2860 56),(R Z5915 u98 98),(R u56 Z2860 56),(R u56 Z2860 56)⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R Z4095 u12 12),(R (R Z6840 u68 68) u98 98),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u84 Z1450 84),(R Z4953 u12 12),(R u84 Z1450 84),(R u84 Z1450 84)⟩,⟨(R u45 Z2312 45),Z5479,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R u124 Z3093 124),Z6138,(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩,⟨⟨(R u84 Z971 84),Z4315,Z7391,(R u84 Z971 84)⟩,⟨(R u29 Z1567 29),(R Z5041 u12 12),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R (R Z2484 u80 80) u108 108),(R (R Z5590 u39 39) u103 103),(R (R Z2484 u80 80) u108 108),(R (R Z2484 u80 80) u108 108)⟩,⟨(R u124 Z3309 124),Z6402,(R u124 Z3309 124),(R u124 Z3309 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3359,Z6446,(R u65 Z25 65)⟩,⟨Z1042,Z4362,Z7540,Z1042⟩,⟨(R u16 Z1626 16),(R (R Z5094 u39 39) u103 103),(R u16 Z1626 16),(R u16 Z1626 16)⟩,⟨(R u113 Z2516 113),(R (R Z5630 u39 39) u103 103),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R u72 Z275 72),Z3613,Z6570,(R u72 Z275 72)⟩,⟨Z1193,(R (R Z4523 u39 39) u103 103),Z7726,Z1193⟩,⟨(R (R Z1869 u68 68) u108 108),Z5178,(R (R Z1869 u68 68) u108 108),(R (R Z1869 u68 68) u108 108)⟩,⟨(R u56 Z2749 56),(R (R Z5761 u39 39) u103 103),(R u56 Z2749 56),(R u56 Z2749 56)⟩⟩,⟨⟨Z506,Z3849,Z6702,Z506⟩,⟨Z1360,Z4671,Z7847,Z1360⟩,⟨(R (R Z2183 u98 98) u108 108),Z5306,(R (R Z2183 u98 98) u108 108),(R (R Z2183 u98 98) u108 108)⟩,⟨Z2965,(R Z5996 u68 68),Z2965,Z2965⟩⟩,⟨⟨(R Z774 u80 80),Z4147,(R (R Z6863 u68 68) u108 108),(R Z774 u80 80)⟩,⟨(R u93 Z1486 93),(R Z4978 u12 12),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u45 Z2333 45),Z5521,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3181,Z6218,Z3181,Z3181⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3464,Z6473,(R u1 Z43 1)⟩,⟨Z1107,Z4414,Z7601,Z1107⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5114,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2550 113),Z5666,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z300,Z3668,(R Z6604 u108 108),Z300⟩,⟨(R u84 Z1232 84),(R (R Z4557 u39 39) u103 103),(R (R Z7748 u98 98) u108 108),(R u84 Z1232 84)⟩,⟨Z1940,Z5224,Z1940,Z1940⟩,⟨Z2787,(R (R Z5791 u39 39) u103 103),Z2787,Z2787⟩⟩,⟨⟨Z543,Z3881,(R (R Z6796 u68 68) u98 98),Z543⟩,⟨Z1394,(R Z4904 u12 12),Z1394,Z1394⟩,⟨Z2213,Z5438,Z2213,Z2213⟩,⟨Z2999,(R Z6024 u68 68),Z2999,Z2999⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4195,Z6988,(R u113 (R u65 Z875 65) 113)⟩,⟨(R u29 Z1502 29),(R Z5000 u12 12),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 Z2365 109),Z5541,(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨Z3242,Z6274,Z3242,Z3242⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3506,(R Z6508 u108 108),(R u1 Z102 1)⟩,⟨Z1135,Z4446,(R Z7647 u98 98),Z1135⟩,⟨Z1789,Z5133,Z1789,Z1789⟩,⟨(R u49 Z2591 49),Z5697,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R (R u72 (R Z401 u68 68) 72) u80 80),Z3726,(R Z6646 u108 108),(R (R u72 (R Z401 u68 68) 72) u80 80)⟩,⟨(R u93 Z1299 93),Z4600,Z7775,(R u93 Z1299 93)⟩,⟨(R Z1976 u98 98),Z5246,(R Z1976 u98 98),(R Z1976 u98 98)⟩,⟨(R u56 Z2844 56),(R (R Z5826 u39 39) u103 103),(R u56 Z2844 56),(R u56 Z2844 56)⟩⟩,⟨⟨Z564,(R Z4071 u12 12),(R (R Z6822 u68 68) u108 108),Z564⟩,⟨(R (R (R Z1438 u12 12) u20 20) u60 60),(R Z4924 u12 12),(R (R (R Z1438 u12 12) u20 20) u60 60),(R (R (R Z1438 u12 12) u20 20) u60 60)⟩,⟨(R (R Z2266 u12 12) u60 60),Z5462,(R (R Z2266 u12 12) u60 60),(R (R Z2266 u12 12) u60 60)⟩,⟨Z3038,Z6086,Z3038,Z3038⟩⟩,⟨⟨Z927,Z4226,Z7290,Z927⟩,⟨(R u93 Z1534 93),(R (R (R Z5021 u12 12) u39 39) u103 103),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨Z2435,(R (R Z5565 u39 39) u103 103),Z2435,Z2435⟩,⟨(R u56 Z3279 56),(R Z6374 u108 108),(R u56 Z3279 56),(R u56 Z3279 56)⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3568,(R Z6540 u98 98),(R u1 Z195 1)⟩,⟨Z1160,(R (R Z4482 u39 39) u103 103),Z7680,Z1160⟩,⟨Z1827,Z5155,Z1827,Z1827⟩,⟨(R u124 (R u84 Z2674 84) 124),(R (R Z5727 u39 39) u103 103),(R u124 (R u84 Z2674 84) 124),(R u124 (R u84 Z2674 84) 124)⟩⟩,⟨⟨Z479,Z3773,Z6674,Z479⟩,⟨Z1333,(R (R Z4631 u39 39) u103 103),Z7811,Z1333⟩,⟨(R u109 Z2122 109),Z5280,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u56 Z2864 56),(R Z5960 u68 68),(R u56 Z2864 56),(R u56 Z2864 56)⟩⟩,⟨⟨Z671,(R Z4102 u12 12),(R (R Z6844 u68 68) u98 98),Z671⟩,⟨(R u124 (R u84 Z1454 84) 124),(R Z4957 u12 12),(R u124 (R u84 Z1454 84) 124),(R u124 (R u84 Z1454 84) 124)⟩,⟨(R u109 Z2316 109),(R (R Z5483 u39 39) u103 103),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R u124 (R Z3101 u108 108) 124),Z6150,(R u124 (R Z3101 u108 108) 124),(R u124 (R Z3101 u108 108) 124)⟩⟩,⟨⟨(R u84 Z1016 84),Z4322,(R Z7502 u98 98),(R u84 Z1016 84)⟩,⟨(R u93 Z1581 93),(R Z5050 u12 12),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u49 Z2490 49),Z5601,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3319,(R Z6412 u98 98),Z3319,Z3319⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3331,(R Z6424 u108 108),(R u1 Z4 1)⟩,⟨(R u84 Z1024 84),Z4334,Z7507,(R u84 Z1024 84)⟩,⟨(R u93 Z1592 93),(R (R Z5065 u39 39) u103 103),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u49 Z2505 49),(R (R Z5609 u39 39) u103 103),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨(R u65 Z227 65),Z3581,(R Z6548 u98 98),(R u65 Z227 65)⟩,⟨Z1171,Z4494,(R (R Z7690 u98 98) u108 108),Z1171⟩,⟨Z1832,Z5160,Z1832,Z1832⟩,⟨Z2705,Z5736,Z2705,Z2705⟩⟩,⟨⟨Z492,Z3799,Z6682,Z492⟩,⟨Z1348,(R (R Z4644 u39 39) u103 103),(R Z7824 u108 108),Z1348⟩,⟨Z2145,(R (R Z5287 u39 39) u103 103),Z2145,Z2145⟩,⟨(R u49 Z2908 49),(R Z5974 u68 68),(R u49 Z2908 49),(R u49 Z2908 49)⟩⟩,⟨⟨(R Z719 u80 80),(R Z4118 u12 12),(R (R Z6849 u68 68) u108 108),(R Z719 u80 80)⟩,⟨(R u124 (R u84 Z1459 84) 124),(R Z4964 u12 12),(R u124 (R u84 Z1459 84) 124),(R u124 (R u84 Z1459 84) 124)⟩,⟨(R u109 Z2321 109),Z5494,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R u45 (R u29 Z3121 29) 45),Z6182,(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3405,Z6452,(R u65 Z30 65)⟩,⟨(R u93 Z1070 93),Z4374,Z7545,(R u93 Z1070 93)⟩,⟨Z1654,Z5101,Z1654,Z1654⟩,⟨Z2522,Z5645,Z2522,Z2522⟩⟩,⟨⟨(R u72 Z284 72),Z3619,Z6582,(R u72 Z284 72)⟩,⟨Z1199,Z4532,(R (R Z7734 u98 98) u108 108),Z1199⟩,⟨(R u109 Z1906 109),Z5192,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2770,Z5768,Z2770,Z2770⟩⟩,⟨⟨Z511,Z3861,Z6712,Z511⟩,⟨Z1368,Z4688,Z1368,Z1368⟩,⟨(R (R Z2188 u98 98) u108 108),Z5422,(R (R Z2188 u98 98) u108 108),(R (R Z2188 u98 98) u108 108)⟩,⟨(R u124 Z2973 124),(R (R Z6003 u68 68) u108 108),(R u124 Z2973 124),(R u124 Z2973 124)⟩⟩,⟨⟨(R u16 Z793 16),(R (R Z4158 u39 39) u103 103),(R (R Z6868 u68 68) u108 108),(R u16 Z793 16)⟩,⟨(R u93 Z1491 93),(R Z4984 u12 12),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u45 Z2338 45),Z5526,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3206,Z6244,Z3206,Z3206⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3488,Z6482,(R u65 Z67 65)⟩,⟨Z1116,Z4428,(R Z7633 u98 98),Z1116⟩,⟨Z1730,(R (R Z5119 u39 39) u103 103),Z1730,Z1730⟩,⟨(R Z2574 u98 98),Z5674,(R Z2574 u98 98),(R Z2574 u98 98)⟩⟩,⟨⟨(R u72 Z328 72),Z3707,Z6620,(R u72 Z328 72)⟩,⟨(R u72 Z1241 72),Z4568,(R (R Z7753 u98 98) u108 108),(R u72 Z1241 72)⟩,⟨Z1948,Z5230,Z1948,Z1948⟩,⟨(R u56 Z2796 56),Z5800,(R u56 Z2796 56),(R u56 Z2796 56)⟩⟩,⟨⟨Z548,Z3886,(R Z6805 u68 68),Z548⟩,⟨Z1406,(R Z4910 u12 12),Z1406,Z1406⟩,⟨Z2235,(R (R Z5446 u39 39) u103 103),Z2235,Z2235⟩,⟨(R Z3023 u60 60),Z6038,(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨(R Z905 u20 20),Z4206,(R Z7157 u108 108),(R Z905 u20 20)⟩,⟨(R u29 Z1507 29),(R Z5005 u12 12),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u45 Z2386 45),Z5546,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3260,Z6350,Z3260,Z3260⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3533,Z6516,(R u65 Z127 65)⟩,⟨Z1144,Z4462,Z7655,Z1144⟩,⟨Z1815,(R (R Z5140 u39 39) u103 103),Z1815,Z1815⟩,⟨(R u113 Z2612 113),Z5710,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R u1 Z408 1),Z3737,Z6654,(R u1 Z408 1)⟩,⟨Z1311,Z4615,(R Z7780 u108 108),Z1311⟩,⟨(R u56 Z2047 56),Z5257,(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨(R u56 Z2850 56),Z5841,(R u56 Z2850 56),(R u56 Z2850 56)⟩⟩,⟨⟨(R (R (R Z616 u68 68) u80 80) u108 108),(R Z4080 u12 12),(R Z6830 u68 68),(R (R (R Z616 u68 68) u80 80) u108 108)⟩,⟨(R u124 Z1443 124),(R (R (R Z4929 u12 12) u39 39) u103 103),(R u124 Z1443 124),(R u124 Z1443 124)⟩,⟨(R u45 Z2300 45),Z5468,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R u124 Z3080 124),Z6114,(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩,⟨⟨(R Z957 u20 20),Z4234,Z7342,(R Z957 u20 20)⟩,⟨(R u29 Z1554 29),(R (R (R Z5029 u12 12) u39 39) u103 103),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u16 Z2453 16),Z5572,(R u16 Z2453 16),(R u16 Z2453 16)⟩,⟨Z3294,Z6384,Z3294,Z3294⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3337,Z6432,(R u1 Z18 1)⟩,⟨(R u84 Z1033 84),(R (R Z4339 u39 39) u103 103),(R Z7522 u98 98),(R u84 Z1033 84)⟩,⟨Z1604,Z5071,Z1604,Z1604⟩,⟨(R u113 Z2509 113),(R (R Z5617 u39 39) u103 103),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z244,Z3586,(R Z6556 u98 98),Z244⟩,⟨Z1180,Z4510,(R Z7698 u108 108),Z1180⟩,⟨Z1836,(R (R Z5166 u39 39) u103 103),Z1836,Z1836⟩,⟨(R u113 Z2719 113),Z5745,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z499,Z3826,Z6687,Z499⟩,⟨Z1353,Z4651,(R Z7831 u108 108),Z1353⟩,⟨Z2153,Z5293,Z2153,Z2153⟩,⟨(R u113 Z2933 113),(R Z5982 u68 68),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z724,Z4124,(R Z6853 u68 68),Z724⟩,⟨(R u29 Z1473 29),(R Z4969 u12 12),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 Z2325 109),Z5502,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R Z6196 u98 98),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩⟩,⟨⟨⟨Z35,Z3451,Z6460,Z35⟩,⟨(R u93 Z1083 93),Z4384,Z7567,(R u93 Z1083 93)⟩,⟨(R Z1658 u80 80),Z5105,(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨(R u49 Z2526 49),(R (R Z5655 u39 39) u103 103),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R u72 Z288 72),Z3639,Z6590,(R u72 Z288 72)⟩,⟨(R u56 Z1205 56),Z4546,(R Z7738 u98 98),(R u56 Z1205 56)⟩,⟨Z1925,Z5213,Z1925,Z1925⟩,⟨Z2780,Z5774,Z2780,Z2780⟩⟩,⟨⟨Z531,Z3874,(R Z6730 u68 68),Z531⟩,⟨Z1375,Z4704,Z1375,Z1375⟩,⟨Z2199,Z5426,Z2199,Z2199⟩,⟨(R u124 Z2984 124),(R Z6010 u68 68),(R u124 Z2984 124),(R u124 Z2984 124)⟩⟩,⟨⟨Z830,Z4170,(R Z6874 u68 68),Z830⟩,⟨(R u93 Z1495 93),(R Z4990 u12 12),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2358 109),Z5532,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3211,Z6258,Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3495,Z6492,(R u1 Z89 1)⟩,⟨Z1120,Z4435,Z7639,Z1120⟩,⟨Z1737,Z5125,Z1737,Z1737⟩,⟨(R u49 Z2578 49),(R (R Z5681 u39 39) u103 103),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R u72 Z334 72),Z3713,(R Z6634 u108 108),(R u72 Z334 72)⟩,⟨(R u29 Z1266 29),Z4588,(R Z7761 u98 98),(R u29 Z1266 29)⟩,⟨Z1960,Z5237,Z1960,Z1960⟩,⟨(R Z2835 u120 120),Z5809,(R Z2835 u120 120),(R Z2835 u120 120)⟩⟩,⟨⟨Z556,(R Z4051 u12 12),(R Z6813 u68 68),Z556⟩,⟨Z1410,(R Z4914 u12 12),Z1410,Z1410⟩,⟨(R Z2239 u108 108),Z5453,(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨(R u124 Z3030 124),(R Z6062 u98 98),(R u124 Z3030 124),(R u124 Z3030 124)⟩⟩,⟨⟨(R u84 Z920 84),Z4214,Z7207,(R u84 Z920 84)⟩,⟨(R u93 Z1527 93),(R Z5011 u12 12),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u109 Z2409 109),Z5553,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨(R u56 Z3266 56),Z6356,(R u56 Z3266 56),(R u56 Z3266 56)⟩⟩⟩,⟨⟨⟨(R Z139 u68 68),Z3542,Z6528,(R Z139 u68 68)⟩,⟨Z1148,Z4468,(R Z7667 u108 108),Z1148⟩,⟨Z1820,Z5146,Z1820,Z1820⟩,⟨(R u113 Z2616 113),Z5718,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u65 Z441 65),Z3758,Z6662,(R u65 Z441 65)⟩,⟨Z1322,(R (R Z4622 u39 39) u103 103),Z7789,Z1322⟩,⟨(R u72 Z2074 72),Z5266,(R u72 Z2074 72),(R u72 Z2074 72)⟩,⟨(R u56 Z2856 56),Z5855,(R u56 Z2856 56),(R u56 Z2856 56)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R (R (R Z4090 u12 12) u39 39) u103 103),(R Z6835 u68 68),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u84 Z1447 84),(R Z4935 u12 12),(R u84 Z1447 84),(R u84 Z1447 84)⟩,⟨(R u45 Z2305 45),Z5474,(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨(R u124 Z3087 124),(R Z6131 u98 98),(R u124 Z3087 124),(R u124 Z3087 124)⟩⟩,⟨⟨(R u84 Z968 84),Z4250,(R Z7363 u108 108),(R u84 Z968 84)⟩,⟨(R u29 Z1564 29),(R (R (R Z5035 u12 12) u39 39) u103 103),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨Z2475,Z5580,Z2475,Z2475⟩,⟨(R u124 Z3302 124),Z6398,(R u124 Z3302 124),(R u124 Z3302 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3353,Z6440,(R u65 Z22 65)⟩,⟨(R u84 (R Z1039 u68 68) 84),Z4350,Z7531,(R u84 (R Z1039 u68 68) 84)⟩,⟨(R u16 Z1623 16),Z5091,(R u16 Z1623 16),(R u16 Z1623 16)⟩,⟨(R u113 Z2513 113),(R (R Z5625 u39 39) u103 103),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z267,Z3594,(R Z6564 u98 98),Z267⟩,⟨Z1187,Z4519,Z7708,Z1187⟩,⟨(R (R (R Z1866 u68 68) u98 98) u108 108),Z5173,(R (R (R Z1866 u68 68) u98 98) u108 108),(R (R (R Z1866 u68 68) u98 98) u108 108)⟩,⟨(R u56 Z2737 56),Z5756,(R u56 Z2737 56),(R u56 Z2737 56)⟩⟩,⟨⟨Z503,Z3832,Z6696,Z503⟩,⟨Z1357,Z4656,Z7843,Z1357⟩,⟨Z2159,Z5301,Z2159,Z2159⟩,⟨Z2952,(R (R Z5990 u68 68) u98 98),Z2952,Z2952⟩⟩,⟨⟨(R Z771 u80 80),Z4138,(R Z6857 u68 68),(R Z771 u80 80)⟩,⟨(R u29 Z1483 29),(R Z4973 u12 12),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u45 Z2330 45),Z5514,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3175,Z6210,Z3175,Z3175⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3456,(R Z6468 u108 108),(R u1 Z39 1)⟩,⟨Z1101,(R (R Z4392 u39 39) u103 103),(R (R Z7590 u98 98) u108 108),Z1101⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5109,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2531 49),Z5661,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z292,Z3647,Z6598,Z292⟩,⟨(R u84 Z1228 84),Z4551,(R Z7742 u98 98),(R u84 Z1228 84)⟩,⟨Z1935,Z5220,Z1935,Z1935⟩,⟨(R Z2784 u120 120),Z5788,(R Z2784 u120 120),(R Z2784 u120 120)⟩⟩,⟨⟨Z539,Z3878,(R Z6770 u68 68),Z539⟩,⟨Z1386,Z4730,Z1386,Z1386⟩,⟨Z2210,Z5433,Z2210,Z2210⟩,⟨(R u124 Z2988 124),(R Z6018 u68 68),(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4186,(R Z6880 u68 68),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u93 Z1499 93),(R Z4995 u12 12),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u109 Z2362 109),Z5536,(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨Z3234,(R Z6268 u108 108),Z3234,Z3234⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3501,Z6500,(R u1 Z99 1)⟩,⟨Z1131,(R (R Z4440 u39 39) u103 103),(R Z7644 u98 98),Z1131⟩,⟨(R Z1786 u39 39),(R (R Z5130 u39 39) u103 103),(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨(R u49 Z2588 49),Z5687,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u72 Z389 72),Z3719,(R Z6640 u108 108),(R u72 Z389 72)⟩,⟨(R u93 Z1287 93),Z4595,(R Z7769 u108 108),(R u93 Z1287 93)⟩,⟨(R Z1973 u98 98),Z5241,(R Z1973 u98 98),(R Z1973 u98 98)⟩,⟨(R Z2839 u103 103),(R (R Z5818 u39 39) u103 103),(R Z2839 u103 103),(R Z2839 u103 103)⟩⟩,⟨⟨Z561,(R Z4063 u12 12),(R (R Z6819 u68 68) u98 98),Z561⟩,⟨Z1414,(R Z4920 u12 12),Z1414,Z1414⟩,⟨Z2244,Z5457,Z2244,Z2244⟩,⟨(R u124 Z3034 124),Z6078,(R u124 Z3034 124),(R u124 Z3034 124)⟩⟩,⟨⟨(R u84 Z924 84),(R (R Z4222 u39 39) u103 103),(R (R Z7250 u98 98) u108 108),(R u84 Z924 84)⟩,⟨(R u93 Z1531 93),(R Z5016 u12 12),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u109 Z2421 109),(R (R Z5560 u39 39) u103 103),(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨(R u56 Z3273 56),Z6366,(R u56 Z3273 56),(R u56 Z3273 56)⟩⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u20 20),Z3550,(R Z6535 u98 98),(R (R Z165 u12 12) u20 20)⟩,⟨Z1154,Z4476,Z7673,Z1154⟩,⟨Z1824,Z5150,Z1824,Z1824⟩,⟨(R (R Z2652 u20 20) u60 60),Z5724,(R (R Z2652 u20 20) u60 60),(R (R Z2652 u20 20) u60 60)⟩⟩,⟨⟨Z459,Z3764,Z6670,Z459⟩,⟨Z1329,(R (R Z4627 u39 39) u103 103),(R Z7802 u108 108),Z1329⟩,⟨(R u109 Z2115 109),(R (R Z5277 u39 39) u103 103),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R u56 Z2861 56),Z5935,(R u56 Z2861 56),(R u56 Z2861 56)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R Z4096 u12 12),(R (R (R Z6841 u68 68) u98 98) u108 108),(R u109 (R u93 Z660 93) 109)⟩,⟨Z1451,(R Z4954 u12 12),Z1451,Z1451⟩,⟨(R u109 Z2313 109),Z5480,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R u124 Z3096 124),(R Z6142 u108 108),(R u124 Z3096 124),(R u124 Z3096 124)⟩⟩,⟨⟨(R u84 Z972 84),Z4316,Z7493,(R u84 Z972 84)⟩,⟨(R u29 Z1568 29),(R Z5045 u12 12),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R Z2485 u80 80),Z5593,(R Z2485 u80 80),(R Z2485 u80 80)⟩,⟨(R Z3314 u120 120),Z6404,(R Z3314 u120 120),(R Z3314 u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3375,Z6448,(R u65 Z26 65)⟩,⟨(R u29 Z1044 29),Z4364,Z7541,(R u29 Z1044 29)⟩,⟨Z1628,Z5095,Z1628,Z1628⟩,⟨(R u113 Z2517 113),(R (R Z5631 u39 39) u103 103),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R u72 Z276 72),Z3614,(R Z6574 u108 108),(R u72 Z276 72)⟩,⟨Z1195,(R (R Z4524 u39 39) u103 103),Z7728,Z1195⟩,⟨(R (R (R Z1870 u68 68) u98 98) u108 108),Z5181,(R (R (R Z1870 u68 68) u98 98) u108 108),(R (R (R Z1870 u68 68) u98 98) u108 108)⟩,⟨(R u56 Z2750 56),(R (R Z5762 u39 39) u103 103),(R u56 Z2750 56),(R u56 Z2750 56)⟩⟩,⟨⟨Z507,Z3850,Z6704,Z507⟩,⟨Z1362,Z4672,Z7848,Z1362⟩,⟨(R (R Z2184 u98 98) u108 108),Z5312,(R (R Z2184 u98 98) u108 108),(R (R Z2184 u98 98) u108 108)⟩,⟨(R Z2967 u60 60),(R Z5998 u68 68),(R Z2967 u60 60),(R Z2967 u60 60)⟩⟩,⟨⟨Z776,Z4148,(R (R Z6864 u68 68) u108 108),Z776⟩,⟨(R u93 Z1487 93),(R Z4979 u12 12),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u45 Z2334 45),Z5522,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3182,Z6222,Z3182,Z3182⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3465,Z6474,(R u1 Z44 1)⟩,⟨Z1108,Z4418,(R Z7617 u108 108),Z1108⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5115,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2552 113),Z5667,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z314,Z3671,Z6608,Z314⟩,⟨(R u84 (R u72 Z1233 72) 84),(R (R Z4558 u39 39) u103 103),(R (R Z7749 u98 98) u108 108),(R u84 (R u72 Z1233 72) 84)⟩,⟨Z1943,Z5226,Z1943,Z1943⟩,⟨(R u56 Z2789 56),(R (R Z5794 u39 39) u103 103),(R u56 Z2789 56),(R u56 Z2789 56)⟩⟩,⟨⟨Z544,Z3882,(R Z6797 u68 68),Z544⟩,⟨Z1395,(R Z4906 u12 12),Z1395,Z1395⟩,⟨Z2215,Z5441,Z2215,Z2215⟩,⟨Z3011,(R Z6026 u68 68),Z3011,Z3011⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4198,Z7029,(R u113 (R u65 Z876 65) 113)⟩,⟨(R u29 Z1503 29),(R Z5001 u12 12),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨Z2381,Z5542,Z2381,Z2381⟩,⟨Z3246,Z6280,Z3246,Z3246⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3527,Z6512,(R u1 Z103 1)⟩,⟨Z1139,Z4447,(R Z7648 u98 98),Z1139⟩,⟨Z1800,Z5136,Z1800,Z1800⟩,⟨(R u113 Z2602 113),Z5700,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u72 (R Z402 u68 68) 72),Z3729,(R Z6648 u108 108),(R u72 (R Z402 u68 68) 72)⟩,⟨Z1304,Z4602,(R Z7776 u108 108),Z1304⟩,⟨Z2030,Z5249,Z2030,Z2030⟩,⟨(R u56 Z2845 56),(R (R Z5827 u39 39) u103 103),(R u56 Z2845 56),(R u56 Z2845 56)⟩⟩,⟨⟨Z594,(R Z4074 u12 12),(R Z6823 u68 68),Z594⟩,⟨(R (R (R Z1439 u12 12) u20 20) u60 60),(R Z4925 u12 12),(R (R (R Z1439 u12 12) u20 20) u60 60),(R (R (R Z1439 u12 12) u20 20) u60 60)⟩,⟨(R (R Z2267 u12 12) u60 60),Z5463,(R (R Z2267 u12 12) u60 60),(R (R Z2267 u12 12) u60 60)⟩,⟨Z3042,Z6094,Z3042,Z3042⟩⟩,⟨⟨Z934,Z4227,Z7291,Z934⟩,⟨(R u93 Z1535 93),(R Z5022 u12 12),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u16 Z2442 16),Z5566,(R u16 Z2442 16),(R u16 Z2442 16)⟩,⟨Z3280,(R Z6376 u108 108),Z3280,Z3280⟩⟩⟩,⟨⟨⟨(R u1 Z206 1),Z3570,(R (R Z6541 u98 98) u108 108),(R u1 Z206 1)⟩,⟨Z1165,(R (R Z4483 u39 39) u103 103),Z7681,Z1165⟩,⟨Z1828,Z5156,Z1828,Z1828⟩,⟨Z2681,(R (R Z5730 u39 39) u103 103),Z2681,Z2681⟩⟩,⟨⟨Z486,Z3774,Z6676,Z486⟩,⟨Z1341,(R (R Z4632 u39 39) u103 103),(R Z7818 u108 108),Z1341⟩,⟨Z2133,Z5283,Z2133,Z2133⟩,⟨(R u56 Z2865 56),(R Z5962 u68 68),(R u56 Z2865 56),(R u56 Z2865 56)⟩⟩,⟨⟨Z696,(R Z4104 u12 12),(R (R Z6845 u68 68) u98 98),Z696⟩,⟨(R u124 Z1455 124),(R (R (R Z4958 u12 12) u39 39) u103 103),(R u124 Z1455 124),(R u124 Z1455 124)⟩,⟨(R u109 Z2317 109),(R (R Z5486 u39 39) u103 103),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R u124 (R Z3102 u108 108) 124),Z6154,(R u124 (R Z3102 u108 108) 124),(R u124 (R Z3102 u108 108) 124)⟩⟩,⟨⟨(R u84 Z1017 84),Z4323,Z7503,(R u84 Z1017 84)⟩,⟨(R u93 Z1582 93),(R Z5056 u12 12),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u49 Z2492 49),Z5602,(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3320,Z6414,Z3320,Z3320⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3333,Z6426,(R u1 Z5 1)⟩,⟨(R u84 Z1026 84),Z4335,Z7509,(R u84 Z1026 84)⟩,⟨(R u93 Z1593 93),Z5066,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u113 Z2506 113),Z5611,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3582,(R Z6550 u98 98),(R u65 Z232 65)⟩,⟨Z1172,Z4495,(R Z7691 u98 98),Z1172⟩,⟨Z1833,Z5163,Z1833,Z1833⟩,⟨(R u113 Z2708 113),Z5737,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z496,Z3800,Z6683,Z496⟩,⟨Z1349,(R (R Z4646 u39 39) u103 103),(R Z7825 u108 108),Z1349⟩,⟨Z2147,(R (R Z5290 u39 39) u103 103),Z2147,Z2147⟩,⟨(R u113 Z2921 113),(R Z5976 u68 68),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R Z720 u80 80),(R Z4119 u12 12),(R Z6850 u68 68),(R Z720 u80 80)⟩,⟨(R u29 Z1470 29),(R Z4965 u12 12),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u109 Z2322 109),Z5497,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R u45 (R u29 Z3125 29) 45),Z6184,(R u45 (R u29 Z3125 29) 45),(R u45 (R u29 Z3125 29) 45)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3422,(R Z6454 u98 98),(R u65 Z31 65)⟩,⟨(R u93 Z1076 93),Z4378,(R Z7551 u108 108),(R u93 Z1076 93)⟩,⟨(R Z1655 u80 80),Z5102,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u49 Z2523 49),Z5646,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R u72 Z285 72),Z3620,Z6584,(R u72 Z285 72)⟩,⟨Z1200,Z4534,(R Z7735 u98 98),Z1200⟩,⟨(R u109 Z1917 109),Z5208,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨Z2777,Z5769,Z2777,Z2777⟩⟩,⟨⟨Z512,Z3866,(R (R Z6721 u68 68) u98 98),Z512⟩,⟨Z1369,Z4691,Z1369,Z1369⟩,⟨Z2189,(R (R Z5423 u39 39) u103 103),Z2189,Z2189⟩,⟨(R u124 Z2975 124),(R (R Z6004 u68 68) u108 108),(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩,⟨⟨(R u16 (R (R Z798 u8 8) u12 12) 16),(R (R Z4159 u39 39) u103 103),(R Z6869 u68 68),(R u16 (R (R Z798 u8 8) u12 12) 16)⟩,⟨(R u93 Z1492 93),(R Z4985 u12 12),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u45 Z2339 45),Z5527,(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨Z3207,Z6246,Z3207,Z3207⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3489,Z6486,(R u65 Z69 65)⟩,⟨Z1117,Z4430,Z7634,Z1117⟩,⟨Z1734,Z5120,Z1734,Z1734⟩,⟨Z2575,Z5678,Z2575,Z2575⟩⟩,⟨⟨(R u72 Z329 72),Z3708,Z6624,(R u72 Z329 72)⟩,⟨(R u84 (R u72 Z1244 72) 84),Z4572,(R Z7754 u98 98),(R u84 (R u72 Z1244 72) 84)⟩,⟨Z1949,Z5233,Z1949,Z1949⟩,⟨Z2828,Z5801,Z2828,Z2828⟩⟩,⟨⟨Z550,(R Z3899 u12 12),(R (R Z6808 u68 68) u98 98),Z550⟩,⟨Z1407,(R Z4911 u12 12),Z1407,Z1407⟩,⟨(R Z2236 u108 108),Z5448,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u124 Z3026 124),Z6046,(R u124 Z3026 124),(R u124 Z3026 124)⟩⟩,⟨⟨(R Z906 u20 20),Z4207,Z7165,(R Z906 u20 20)⟩,⟨(R u29 Z1508 29),(R Z5006 u12 12),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u45 Z2394 45),Z5549,(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3261,Z6352,Z3261,Z3261⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3536,Z6518,(R u65 Z128 65)⟩,⟨Z1145,Z4463,Z7656,Z1145⟩,⟨(R Z1817 u103 103),Z5141,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u113 Z2613 113),Z5711,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z429,Z3738,Z6656,Z429⟩,⟨Z1315,Z4616,(R Z7781 u108 108),Z1315⟩,⟨Z2067,Z5259,Z2067,Z2067⟩,⟨(R u56 Z2852 56),Z5845,(R u56 Z2852 56),(R u56 Z2852 56)⟩⟩,⟨⟨(R (R (R Z617 u68 68) u80 80) u108 108),(R Z4083 u12 12),(R (R Z6832 u68 68) u108 108),(R (R (R Z617 u68 68) u80 80) u108 108)⟩,⟨(R u84 Z1444 84),(R Z4930 u12 12),(R u84 Z1444 84),(R u84 Z1444 84)⟩,⟨(R u45 Z2301 45),Z5471,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R u124 Z3082 124),Z6118,(R u124 Z3082 124),(R u124 Z3082 124)⟩⟩,⟨⟨(R Z959 u20 20),Z4235,Z7352,(R Z959 u20 20)⟩,⟨(R u29 Z1555 29),(R (R (R Z5030 u12 12) u39 39) u103 103),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u16 Z2454 16),Z5575,(R u16 Z2454 16),(R u16 Z2454 16)⟩,⟨(R u124 Z3296 124),Z6386,(R u124 Z3296 124),(R u124 Z3296 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3339,Z6434,(R u65 Z19 65)⟩,⟨(R u84 (R Z1036 u68 68) 84),(R (R Z4340 u39 39) u103 103),(R Z7523 u98 98),(R u84 (R Z1036 u68 68) 84)⟩,⟨Z1606,Z5072,Z1606,Z1606⟩,⟨(R u113 Z2510 113),Z5618,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z247,Z3589,(R Z6558 u98 98),Z247⟩,⟨Z1181,Z4511,Z7699,Z1181⟩,⟨Z1837,(R (R Z5167 u39 39) u103 103),Z1837,Z1837⟩,⟨(R u113 Z2720 113),Z5746,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z500,Z3827,Z6688,Z500⟩,⟨Z1354,Z4652,Z7834,Z1354⟩,⟨Z2156,Z5296,Z2156,Z2156⟩,⟨(R u113 Z2934 113),(R Z5984 u68 68),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u16 Z729 16),Z4130,(R Z6854 u68 68),(R u16 Z729 16)⟩,⟨(R u29 Z1474 29),(R Z4970 u12 12),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u109 Z2326 109),Z5508,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z6198,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3452,Z6462,(R u1 Z36 1)⟩,⟨(R u93 Z1088 93),Z4388,Z7573,(R u93 Z1088 93)⟩,⟨Z1659,Z5106,Z1659,Z1659⟩,⟨(R u49 Z2528 49),Z5656,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R u72 Z289 72),Z3641,Z6592,(R u72 Z289 72)⟩,⟨(R u56 Z1210 56),Z4547,(R Z7739 u98 98),(R u56 Z1210 56)⟩,⟨Z1928,(R (R Z5214 u39 39) u103 103),Z1928,Z1928⟩,⟨(R Z2781 u120 120),Z5777,(R Z2781 u120 120),(R Z2781 u120 120)⟩⟩,⟨⟨Z532,Z3875,(R Z6747 u68 68),Z532⟩,⟨Z1380,Z4706,Z1380,Z1380⟩,⟨Z2203,Z5429,Z2203,Z2203⟩,⟨(R u124 Z2985 124),(R Z6012 u68 68),(R u124 Z2985 124),(R u124 Z2985 124)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4172,(R Z6875 u68 68),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u93 Z1496 93),(R Z4991 u12 12),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 Z2359 109),Z5533,(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3216,Z6260,Z3216,Z3216⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3496,(R Z6494 u98 98),(R u1 Z90 1)⟩,⟨Z1121,Z4436,Z7640,Z1121⟩,⟨Z1765,Z5126,Z1765,Z1765⟩,⟨(R u49 Z2579 49),(R (R Z5682 u39 39) u103 103),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R Z352 u103 103),Z3715,(R Z6636 u108 108),(R Z352 u103 103)⟩,⟨(R u29 Z1267 29),(R (R Z4590 u39 39) u103 103),(R Z7762 u98 98),(R u29 Z1267 29)⟩,⟨Z1966,Z5238,Z1966,Z1966⟩,⟨(R (R Z2836 u103 103) u120 120),Z5810,(R (R Z2836 u103 103) u120 120),(R (R Z2836 u103 103) u120 120)⟩⟩,⟨⟨Z557,(R Z4054 u12 12),(R Z6814 u68 68),Z557⟩,⟨Z1411,(R Z4915 u12 12),Z1411,Z1411⟩,⟨(R Z2240 u108 108),Z5454,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u124 Z3031 124),Z6066,(R u124 Z3031 124),(R u124 Z3031 124)⟩⟩,⟨⟨(R u84 Z921 84),Z4215,Z7224,(R u84 Z921 84)⟩,⟨(R u93 Z1528 93),(R Z5012 u12 12),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u109 Z2411 109),Z5554,(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3267,Z6358,Z3267,Z3267⟩⟩⟩,⟨⟨⟨(R (R (R Z162 u8 8) u12 12) u20 20),Z3546,Z6532,(R (R (R Z162 u8 8) u12 12) u20 20)⟩,⟨Z1149,Z4472,(R Z7668 u108 108),Z1149⟩,⟨Z1821,Z5147,Z1821,Z1821⟩,⟨(R u113 Z2617 113),Z5719,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u65 Z446 65),Z3759,Z6664,(R u65 Z446 65)⟩,⟨Z1323,(R (R Z4623 u39 39) u103 103),Z7793,Z1323⟩,⟨(R (R Z2077 u103 103) u120 120),Z5267,(R (R Z2077 u103 103) u120 120),(R (R Z2077 u103 103) u120 120)⟩,⟨(R u56 Z2858 56),Z5862,(R u56 Z2858 56),(R u56 Z2858 56)⟩⟩,⟨⟨(R u45 (R u29 Z637 29) 45),(R (R (R Z4091 u12 12) u39 39) u103 103),(R Z6838 u68 68),(R u45 (R u29 Z637 29) 45)⟩,⟨(R u124 (R u84 Z1448 84) 124),(R Z4936 u12 12),(R u124 (R u84 Z1448 84) 124),(R u124 (R u84 Z1448 84) 124)⟩,⟨(R u45 Z2306 45),Z5475,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R u124 Z3089 124),(R Z6132 u98 98),(R u124 Z3089 124),(R u124 Z3089 124)⟩⟩,⟨⟨(R u84 Z969 84),Z4251,(R Z7382 u108 108),(R u84 Z969 84)⟩,⟨(R u29 Z1565 29),(R Z5037 u12 12),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R Z2482 u108 108),Z5586,(R Z2482 u108 108),(R Z2482 u108 108)⟩,⟨(R u124 Z3303 124),Z6400,(R u124 Z3303 124),(R u124 Z3303 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3355,Z6442,(R u65 Z23 65)⟩,⟨(R u84 (R Z1040 u68 68) 84),Z4351,(R Z7532 u108 108),(R u84 (R Z1040 u68 68) 84)⟩,⟨Z1624,Z5092,Z1624,Z1624⟩,⟨(R u113 Z2514 113),(R (R Z5626 u39 39) u103 103),(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨(R Z269 u8 8),Z3595,(R Z6566 u98 98),(R Z269 u8 8)⟩,⟨Z1190,Z4520,(R Z7717 u108 108),Z1190⟩,⟨(R (R Z1867 u68 68) u98 98),Z5176,(R (R Z1867 u68 68) u98 98),(R (R Z1867 u68 68) u98 98)⟩,⟨Z2743,Z5759,Z2743,Z2743⟩⟩,⟨⟨Z504,Z3843,Z6698,Z504⟩,⟨Z1358,Z4667,Z7844,Z1358⟩,⟨Z2161,Z5302,Z2161,Z2161⟩,⟨Z2953,(R (R Z5992 u68 68) u98 98),Z2953,Z2953⟩⟩,⟨⟨(R Z772 u80 80),Z4142,(R Z6858 u68 68),(R Z772 u80 80)⟩,⟨(R u93 Z1484 93),(R Z4974 u12 12),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u45 Z2331 45),Z5516,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3179,Z6212,Z3179,Z3179⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3458,Z6470,(R u1 Z41 1)⟩,⟨Z1102,Z4402,(R Z7596 u98 98),Z1102⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5110,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2532 49),Z5662,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z293,Z3649,Z6600,Z293⟩,⟨Z1229,Z4552,(R Z7743 u98 98),Z1229⟩,⟨Z1936,Z5221,Z1936,Z1936⟩,⟨Z2785,(R (R Z5789 u39 39) u103 103),Z2785,Z2785⟩⟩,⟨⟨Z541,Z3879,(R Z6778 u68 68),Z541⟩,⟨Z1389,Z4731,Z1389,Z1389⟩,⟨Z2211,Z5434,Z2211,Z2211⟩,⟨Z2991,(R Z6020 u68 68),Z2991,Z2991⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4187,(R Z6882 u68 68),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1500,(R Z4996 u12 12),Z1500,Z1500⟩,⟨(R u109 Z2363 109),Z5537,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3235,Z6270,Z3235,Z3235⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3503,Z6502,(R u1 Z100 1)⟩,⟨Z1133,Z4442,(R (R Z7645 u98 98) u108 108),Z1133⟩,⟨(R Z1787 u39 39),Z5131,(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u49 Z2589 49),Z5691,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨(R u72 Z395 72),Z3722,(R Z6642 u108 108),(R u72 Z395 72)⟩,⟨(R u93 Z1292 93),Z4598,Z7770,(R u93 Z1292 93)⟩,⟨Z1974,Z5242,Z1974,Z1974⟩,⟨(R u56 Z2841 56),(R (R Z5822 u39 39) u103 103),(R u56 Z2841 56),(R u56 Z2841 56)⟩⟩,⟨⟨Z562,(R Z4066 u12 12),(R Z6820 u68 68),Z562⟩,⟨(R (R Z1435 u20 20) u60 60),(R Z4922 u12 12),(R (R Z1435 u20 20) u60 60),(R (R Z1435 u20 20) u60 60)⟩,⟨Z2247,Z5458,Z2247,Z2247⟩,⟨(R u124 Z3035 124),Z6080,(R u124 Z3035 124),(R u124 Z3035 124)⟩⟩,⟨⟨(R u84 Z925 84),(R (R Z4223 u39 39) u103 103),(R Z7258 u108 108),(R u84 Z925 84)⟩,⟨(R u93 Z1532 93),(R Z5019 u12 12),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u109 Z2424 109),(R (R Z5561 u39 39) u103 103),(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨Z3274,Z6368,Z3274,Z3274⟩⟩⟩,⟨⟨⟨(R (R (R Z166 u8 8) u12 12) u20 20),Z3564,(R Z6536 u98 98),(R (R (R Z166 u8 8) u12 12) u20 20)⟩,⟨Z1155,Z4478,Z7678,Z1155⟩,⟨Z1825,Z5151,Z1825,Z1825⟩,⟨(R u124 (R u84 Z2663 84) 124),(R (R Z5725 u39 39) u103 103),(R u124 (R u84 Z2663 84) 124),(R u124 (R u84 Z2663 84) 124)⟩⟩,⟨⟨Z469,Z3765,Z6672,Z469⟩,⟨Z1330,(R (R Z4628 u39 39) u103 103),Z7808,Z1330⟩,⟨(R u109 Z2116 109),Z5278,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R u56 Z2862 56),(R Z5954 u68 68),(R u56 Z2862 56),(R u56 Z2862 56)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R Z4098 u12 12),(R (R Z6842 u68 68) u98 98),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u124 Z1452 124),(R Z4955 u12 12),(R u124 Z1452 124),(R u124 Z1452 124)⟩,⟨(R u109 Z2314 109),(R (R Z5481 u39 39) u103 103),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R u124 (R Z3099 u108 108) 124),Z6146,(R u124 (R Z3099 u108 108) 124),(R u124 (R Z3099 u108 108) 124)⟩⟩,⟨⟨Z979,Z4318,Z7500,Z979⟩,⟨(R u29 Z1569 29),(R Z5046 u12 12),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R (R Z2486 u80 80) u108 108),Z5599,(R (R Z2486 u80 80) u108 108),(R (R Z2486 u80 80) u108 108)⟩,⟨Z3317,Z6408,Z3317,Z3317⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3376,Z6449,(R u65 Z27 65)⟩,⟨(R u29 Z1050 29),Z4366,Z7542,(R u29 Z1050 29)⟩,⟨Z1645,Z5096,Z1645,Z1645⟩,⟨(R u113 Z2518 113),Z5633,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R u72 Z277 72),Z3615,(R Z6576 u108 108),(R u72 Z277 72)⟩,⟨Z1196,Z4527,Z7729,Z1196⟩,⟨(R u45 Z1879 45),Z5182,(R u45 Z1879 45),(R u45 Z1879 45)⟩,⟨Z2754,(R (R Z5763 u39 39) u103 103),Z2754,Z2754⟩⟩,⟨⟨Z508,Z3854,Z6706,Z508⟩,⟨Z1363,Z4675,Z7850,Z1363⟩,⟨(R Z2185 u108 108),Z5418,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨(R Z2968 u60 60),(R Z6000 u68 68),(R Z2968 u60 60),(R Z2968 u60 60)⟩⟩,⟨⟨(R u16 Z780 16),Z4151,(R (R Z6865 u68 68) u108 108),(R u16 Z780 16)⟩,⟨(R u93 Z1488 93),(R Z4980 u12 12),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u45 Z2335 45),Z5523,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3183,Z6226,Z3183,Z3183⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3470,Z6476,(R u1 Z45 1)⟩,⟨Z1111,Z4419,Z7625,Z1111⟩,⟨Z1723,Z5116,Z1723,Z1723⟩,⟨(R u113 Z2553 113),Z5671,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z317,Z3674,Z6610,Z317⟩,⟨(R u72 Z1235 72),(R (R Z4559 u39 39) u103 103),(R (R Z7750 u98 98) u108 108),(R u72 Z1235 72)⟩,⟨Z1945,(R (R Z5227 u39 39) u103 103),Z1945,Z1945⟩,⟨(R u56 Z2791 56),(R (R Z5795 u39 39) u103 103),(R u56 Z2791 56),(R u56 Z2791 56)⟩⟩,⟨⟨Z545,Z3883,(R Z6798 u68 68),Z545⟩,⟨Z1396,(R Z4907 u12 12),Z1396,Z1396⟩,⟨Z2229,Z5442,Z2229,Z2229⟩,⟨Z3018,(R Z6028 u68 68),Z3018,Z3018⟩⟩,⟨⟨Z883,Z4199,Z7087,Z883⟩,⟨(R u29 Z1504 29),(R Z5002 u12 12),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨Z2382,(R (R Z5543 u39 39) u103 103),Z2382,Z2382⟩,⟨Z3254,Z6284,Z3254,Z3254⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3528,Z6513,(R u1 Z104 1)⟩,⟨Z1140,Z4450,(R Z7651 u98 98),Z1140⟩,⟨(R Z1812 u103 103),Z5137,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u113 Z2603 113),Z5701,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R (R u72 (R Z404 u68 68) 72) u80 80),Z3732,(R Z6650 u108 108),(R (R u72 (R Z404 u68 68) 72) u80 80)⟩,⟨Z1307,Z4603,(R Z7777 u108 108),Z1307⟩,⟨Z2041,(R (R Z5250 u39 39) u103 103),Z2041,Z2041⟩,⟨(R u56 Z2846 56),(R (R Z5830 u39 39) u103 103),(R u56 Z2846 56),(R u56 Z2846 56)⟩⟩,⟨⟨(R (R Z612 u68 68) u80 80),(R Z4075 u12 12),(R Z6824 u68 68),(R (R Z612 u68 68) u80 80)⟩,⟨Z1440,(R Z4926 u12 12),Z1440,Z1440⟩,⟨(R (R Z2268 u12 12) u60 60),Z5464,(R (R Z2268 u12 12) u60 60),(R (R Z2268 u12 12) u60 60)⟩,⟨Z3044,Z6098,Z3044,Z3044⟩⟩,⟨⟨Z936,Z4228,Z7308,Z936⟩,⟨(R u93 Z1536 93),(R Z5023 u12 12),(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u16 Z2444 16),Z5567,(R u16 Z2444 16),(R u16 Z2444 16)⟩,⟨(R u56 Z3284 56),Z6378,(R u56 Z3284 56),(R u56 Z3284 56)⟩⟩⟩,⟨⟨⟨(R u1 Z207 1),Z3572,(R (R Z6542 u98 98) u108 108),(R u1 Z207 1)⟩,⟨Z1167,Z4486,Z7682,Z1167⟩,⟨Z1829,(R (R Z5157 u39 39) u103 103),Z1829,Z1829⟩,⟨(R u49 Z2682 49),(R (R Z5731 u39 39) u103 103),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z488,Z3793,Z6678,Z488⟩,⟨Z1342,(R (R Z4641 u39 39) u103 103),(R Z7819 u108 108),Z1342⟩,⟨Z2136,Z5284,Z2136,Z2136⟩,⟨(R u56 Z2866 56),(R Z5964 u68 68),(R u56 Z2866 56),(R u56 Z2866 56)⟩⟩,⟨⟨Z714,(R Z4114 u12 12),(R (R Z6846 u68 68) u98 98),Z714⟩,⟨(R u84 Z1456 84),(R Z4959 u12 12),(R u84 Z1456 84),(R u84 Z1456 84)⟩,⟨(R u109 Z2318 109),(R (R Z5487 u39 39) u103 103),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨(R u124 (R Z3103 u108 108) 124),Z6156,(R u124 (R Z3103 u108 108) 124),(R u124 (R Z3103 u108 108) 124)⟩⟩,⟨⟨(R u84 Z1019 84),Z4326,Z7504,(R u84 Z1019 84)⟩,⟨(R u93 Z1583 93),Z5058,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u49 Z2494 49),Z5606,(R u49 Z2494 49),(R u49 Z2494 49)⟩,⟨Z3324,Z6416,Z3324,Z3324⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3334,Z6428,(R u1 Z8 1)⟩,⟨(R u84 Z1028 84),Z4336,Z7510,(R u84 Z1028 84)⟩,⟨(R u93 Z1594 93),Z5067,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u113 Z2507 113),Z5612,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3583,(R Z6552 u98 98),(R u65 Z233 65)⟩,⟨Z1173,Z4506,(R Z7692 u98 98),Z1173⟩,⟨Z1834,Z5164,Z1834,Z1834⟩,⟨(R u113 Z2713 113),Z5738,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z497,Z3801,Z6684,Z497⟩,⟨Z1350,(R (R Z4647 u39 39) u103 103),(R Z7826 u108 108),Z1350⟩,⟨Z2150,(R (R Z5291 u39 39) u103 103),Z2150,Z2150⟩,⟨(R u113 Z2927 113),(R Z5978 u68 68),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R Z721 u80 80),Z4122,(R Z6851 u68 68),(R Z721 u80 80)⟩,⟨(R u29 Z1471 29),(R Z4967 u12 12),(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u109 Z2323 109),Z5498,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R u109 (R u93 Z3141 93) 109),Z6186,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3427,(R Z6456 u98 98),(R u65 Z32 65)⟩,⟨(R u93 Z1077 93),Z4380,Z7559,(R u93 Z1077 93)⟩,⟨(R Z1656 u80 80),Z5103,(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨(R u49 Z2524 49),Z5652,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R u72 Z286 72),Z3633,Z6586,(R u72 Z286 72)⟩,⟨Z1201,Z4535,(R Z7736 u98 98),Z1201⟩,⟨(R Z1920 u103 103),Z5210,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨Z2778,Z5772,Z2778,Z2778⟩⟩,⟨⟨Z524,Z3868,(R Z6722 u68 68),Z524⟩,⟨Z1370,Z4702,Z1370,Z1370⟩,⟨Z2197,Z5424,Z2197,Z2197⟩,⟨(R u124 Z2976 124),(R Z6006 u68 68),(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨(R u16 (R (R Z799 u8 8) u12 12) 16),Z4164,(R Z6870 u68 68),(R u16 (R (R Z799 u8 8) u12 12) 16)⟩,⟨(R u93 Z1493 93),(R Z4986 u12 12),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2356 109),Z5530,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3208,(R Z6254 u98 98),Z3208,Z3208⟩⟩⟩,⟨⟨⟨(R (R Z87 u68 68) u98 98),Z3491,Z6488,(R (R Z87 u68 68) u98 98)⟩,⟨Z1118,Z4432,(R Z7636 u108 108),Z1118⟩,⟨Z1735,Z5121,Z1735,Z1735⟩,⟨(R u49 Z2576 49),Z5679,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R u72 Z331 72),Z3710,(R Z6630 u108 108),(R u72 Z331 72)⟩,⟨Z1254,Z4584,(R Z7755 u98 98),Z1254⟩,⟨Z1950,Z5234,Z1950,Z1950⟩,⟨Z2831,Z5805,Z2831,Z2831⟩⟩,⟨⟨Z551,(R (R Z3942 u39 39) u103 103),(R Z6809 u68 68),Z551⟩,⟨Z1408,(R Z4912 u12 12),Z1408,Z1408⟩,⟨(R Z2237 u108 108),Z5449,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u124 Z3028 124),Z6050,(R u124 Z3028 124),(R u124 Z3028 124)⟩⟩,⟨⟨(R Z907 u20 20),Z4211,Z7169,(R Z907 u20 20)⟩,⟨(R u29 Z1509 29),(R Z5007 u12 12),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u45 Z2395 45),(R (R Z5551 u39 39) u103 103),(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3263,Z6353,Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3538,Z6520,(R u65 Z129 65)⟩,⟨Z1146,Z4466,Z7659,Z1146⟩,⟨Z1818,Z5142,Z1818,Z1818⟩,⟨(R u113 Z2614 113),Z5712,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u65 Z434 65),Z3739,Z6658,(R u65 Z434 65)⟩,⟨Z1316,Z4618,Z7783,Z1316⟩,⟨(R u72 Z2069 72),(R (R Z5260 u39 39) u103 103),(R u72 Z2069 72),(R u72 Z2069 72)⟩,⟨(R u56 Z2853 56),Z5846,(R u56 Z2853 56),(R u56 Z2853 56)⟩⟩,⟨⟨Z618,(R Z4086 u12 12),(R Z6833 u68 68),Z618⟩,⟨Z1445,(R Z4931 u12 12),Z1445,Z1445⟩,⟨(R u45 Z2302 45),Z5472,(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨(R u124 Z3083 124),Z6122,(R u124 Z3083 124),(R u124 Z3083 124)⟩⟩,⟨⟨(R Z960 u20 20),Z4246,(R (R Z7355 u98 98) u108 108),(R Z960 u20 20)⟩,⟨(R u29 Z1556 29),(R (R (R Z5031 u12 12) u39 39) u103 103),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨Z2456,Z5576,Z2456,Z2456⟩,⟨(R u124 Z3297 124),Z6390,(R u124 Z3297 124),(R u124 Z3297 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3351,Z6436,(R u65 Z20 65)⟩,⟨(R u84 Z1037 84),Z4343,(R (R Z7524 u98 98) u108 108),(R u84 Z1037 84)⟩,⟨(R u16 Z1612 16),Z5088,(R u16 Z1612 16),(R u16 Z1612 16)⟩,⟨(R u113 Z2511 113),Z5623,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z257,Z3591,(R Z6560 u98 98),Z257⟩,⟨Z1183,Z4516,Z7701,Z1183⟩,⟨Z1838,(R (R Z5170 u39 39) u103 103),Z1838,Z1838⟩,⟨Z2731,Z5752,Z2731,Z2731⟩⟩,⟨⟨Z501,Z3829,Z6690,Z501⟩,⟨Z1355,Z4654,Z7835,Z1355⟩,⟨Z2157,Z5297,Z2157,Z2157⟩,⟨Z2942,(R Z5986 u68 68),Z2942,Z2942⟩⟩,⟨⟨(R u16 Z732 16),Z4134,(R Z6855 u68 68),(R u16 Z732 16)⟩,⟨(R u29 Z1475 29),(R (R (R Z4971 u12 12) u39 39) u103 103),(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u109 Z2328 109),Z5511,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3158,Z6202,Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3454,Z6464,(R u1 Z37 1)⟩,⟨Z1091,(R (R Z4390 u39 39) u103 103),Z7577,Z1091⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5107 u39 39) u103 103),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2529 49),Z5657,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z290,Z3642,Z6594,Z290⟩,⟨(R u56 Z1216 56),Z4548,(R Z7740 u98 98),(R u56 Z1216 56)⟩,⟨Z1931,Z5215,Z1931,Z1931⟩,⟨(R Z2782 u120 120),Z5781,(R Z2782 u120 120),(R Z2782 u120 120)⟩⟩,⟨⟨(R Z534 u12 12),Z3876,(R (R Z6757 u68 68) u108 108),(R Z534 u12 12)⟩,⟨Z1382,Z4707,Z1382,Z1382⟩,⟨Z2206,Z5430,Z2206,Z2206⟩,⟨(R u124 Z2986 124),(R Z6014 u68 68),(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4182,(R Z6876 u68 68),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u93 Z1497 93),(R Z4993 u12 12),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 Z2360 109),(R (R Z5534 u39 39) u103 103),(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3232,Z6262,Z3232,Z3232⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3498,(R Z6496 u98 98),(R u1 Z91 1)⟩,⟨Z1124,(R (R Z4438 u39 39) u103 103),Z7641,Z1124⟩,⟨Z1773,Z5127,Z1773,Z1773⟩,⟨(R u49 Z2586 49),(R (R Z5685 u39 39) u103 103),(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨(R u72 Z382 72),Z3716,(R Z6637 u108 108),(R u72 Z382 72)⟩,⟨(R u93 Z1281 93),(R (R Z4591 u39 39) u103 103),(R Z7765 u98 98),(R u93 Z1281 93)⟩,⟨(R Z1971 u98 98),(R (R Z5239 u39 39) u103 103),(R Z1971 u98 98),(R Z1971 u98 98)⟩,⟨(R (R Z2837 u103 103) u120 120),Z5816,(R (R Z2837 u103 103) u120 120),(R (R Z2837 u103 103) u120 120)⟩⟩,⟨⟨Z559,(R Z4055 u12 12),(R Z6817 u68 68),Z559⟩,⟨Z1412,(R Z4916 u12 12),Z1412,Z1412⟩,⟨Z2241,Z5455,Z2241,Z2241⟩,⟨(R u124 Z3032 124),Z6070,(R u124 Z3032 124),(R u124 Z3032 124)⟩⟩,⟨⟨(R u84 Z922 84),Z4218,Z7227,(R u84 Z922 84)⟩,⟨(R u93 Z1529 93),(R (R (R Z5013 u12 12) u39 39) u103 103),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u109 Z2412 109),Z5557,(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3268,(R Z6362 u98 98),Z3268,Z3268⟩⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u12 12),Z3547,(R Z6533 u98 98),(R (R Z163 u8 8) u12 12)⟩,⟨Z1151,Z4474,(R Z7669 u108 108),Z1151⟩,⟨Z1822,Z5148,Z1822,Z1822⟩,⟨Z2626,Z5720,Z2626,Z2626⟩⟩,⟨⟨(R u65 Z447 65),Z3762,Z6666,(R u65 Z447 65)⟩,⟨Z1327,(R (R Z4624 u39 39) u103 103),(R Z7797 u108 108),Z1327⟩,⟨(R u45 Z2084 45),Z5268,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u56 Z2859 56),Z5868,(R u56 Z2859 56),(R u56 Z2859 56)⟩⟩,⟨⟨(R u45 (R u29 Z638 29) 45),(R Z4094 u12 12),(R (R Z6839 u68 68) u98 98),(R u45 (R u29 Z638 29) 45)⟩,⟨(R u124 Z1449 124),(R Z4952 u12 12),(R u124 Z1449 124),(R u124 Z1449 124)⟩,⟨(R u45 Z2309 45),Z5476,(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨(R u124 Z3091 124),Z6134,(R u124 Z3091 124),(R u124 Z3091 124)⟩⟩,⟨⟨(R u84 Z970 84),Z4314,Z7390,(R u84 Z970 84)⟩,⟨(R u29 Z1566 29),(R Z5040 u12 12),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R (R Z2483 u80 80) u108 108),Z5588,(R (R Z2483 u80 80) u108 108),(R (R Z2483 u80 80) u108 108)⟩,⟨Z3306,Z6401,Z3306,Z3306⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3357,Z6444,(R u65 Z24 65)⟩,⟨(R u84 (R Z1041 u68 68) 84),Z4352,(R Z7539 u108 108),(R u84 (R Z1041 u68 68) 84)⟩,⟨(R u16 Z1625 16),Z5093,(R u16 Z1625 16),(R u16 Z1625 16)⟩,⟨(R u113 Z2515 113),(R (R Z5627 u39 39) u103 103),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R Z270 u8 8),Z3596,(R Z6568 u98 98),(R Z270 u8 8)⟩,⟨Z1192,(R (R Z4522 u39 39) u103 103),Z7725,Z1192⟩,⟨(R (R (R Z1868 u68 68) u98 98) u108 108),Z5177,(R (R (R Z1868 u68 68) u98 98) u108 108),(R (R (R Z1868 u68 68) u98 98) u108 108)⟩,⟨(R u56 Z2748 56),Z5760,(R u56 Z2748 56),(R u56 Z2748 56)⟩⟩,⟨⟨Z505,Z3847,Z6700,Z505⟩,⟨Z1359,Z4670,Z7846,Z1359⟩,⟨Z2172,Z5305,Z2172,Z2172⟩,⟨Z2964,(R Z5994 u68 68),Z2964,Z2964⟩⟩,⟨⟨(R Z773 u80 80),Z4146,(R Z6862 u68 68),(R Z773 u80 80)⟩,⟨(R u93 Z1485 93),(R Z4977 u12 12),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u45 Z2332 45),Z5520,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3180,Z6214,Z3180,Z3180⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3460,Z6472,(R u1 Z42 1)⟩,⟨Z1105,Z4403,(R Z7598 u108 108),Z1105⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5113,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2549 113),(R (R Z5664 u39 39) u103 103),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z298,Z3651,(R Z6602 u108 108),Z298⟩,⟨(R u72 Z1230 72),Z4555,(R Z7747 u98 98),(R u72 Z1230 72)⟩,⟨Z1937,Z5223,Z1937,Z1937⟩,⟨(R Z2786 u120 120),(R (R Z5790 u39 39) u103 103),(R Z2786 u120 120),(R Z2786 u120 120)⟩⟩,⟨⟨Z542,Z3880,(R Z6794 u68 68),Z542⟩,⟨Z1391,Z4732,Z1391,Z1391⟩,⟨Z2212,(R (R Z5435 u39 39) u103 103),Z2212,Z2212⟩,⟨Z2997,(R Z6022 u68 68),Z2997,Z2997⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4194,Z6981,(R u113 (R u65 Z872 65) 113)⟩,⟨(R u29 Z1501 29),(R Z4997 u12 12),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 Z2364 109),Z5540,(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨Z3237,Z6272,Z3237,Z3237⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3505,(R Z6506 u108 108),(R u1 Z101 1)⟩,⟨Z1134,Z4443,(R Z7646 u98 98),Z1134⟩,⟨(R Z1788 u39 39),Z5132,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u49 Z2590 49),Z5696,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R (R u72 (R Z400 u68 68) 72) u80 80),Z3725,(R Z6644 u108 108),(R (R u72 (R Z400 u68 68) 72) u80 80)⟩,⟨(R u93 Z1293 93),Z4599,Z7771,(R u93 Z1293 93)⟩,⟨(R Z1975 u98 98),Z5245,(R Z1975 u98 98),(R Z1975 u98 98)⟩,⟨(R u56 Z2842 56),(R (R Z5823 u39 39) u103 103),(R u56 Z2842 56),(R u56 Z2842 56)⟩⟩,⟨⟨Z563,(R Z4070 u12 12),(R Z6821 u68 68),Z563⟩,⟨(R (R (R Z1437 u12 12) u20 20) u60 60),(R Z4923 u12 12),(R (R (R Z1437 u12 12) u20 20) u60 60),(R (R (R Z1437 u12 12) u20 20) u60 60)⟩,⟨Z2253,Z5459,Z2253,Z2253⟩,⟨Z3037,Z6082,Z3037,Z3037⟩⟩,⟨⟨Z926,(R (R Z4224 u39 39) u103 103),Z7285,Z926⟩,⟨(R u93 Z1533 93),(R Z5020 u12 12),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R Z2433 u103 103),(R (R Z5564 u39 39) u103 103),(R Z2433 u103 103),(R Z2433 u103 103)⟩,⟨(R u56 Z3278 56),Z6372,(R u56 Z3278 56),(R u56 Z3278 56)⟩⟩⟩,⟨⟨⟨(R (R (R Z167 u8 8) u12 12) u20 20),Z3566,(R Z6538 u98 98),(R (R (R Z167 u8 8) u12 12) u20 20)⟩,⟨Z1158,Z4479,Z7679,Z1158⟩,⟨Z1826,Z5152,Z1826,Z1826⟩,⟨(R u124 (R u84 Z2669 84) 124),(R (R Z5726 u39 39) u103 103),(R u124 (R u84 Z2669 84) 124),(R u124 (R u84 Z2669 84) 124)⟩⟩,⟨⟨Z478,Z3767,Z6673,Z478⟩,⟨Z1332,(R (R Z4630 u39 39) u103 103),Z7810,Z1332⟩,⟨(R u109 Z2121 109),Z5279,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u56 Z2863 56),(R Z5958 u68 68),(R u56 Z2863 56),(R u56 Z2863 56)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R Z4099 u12 12),(R (R Z6843 u68 68) u98 98),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u84 Z1453 84),(R Z4956 u12 12),(R u84 Z1453 84),(R u84 Z1453 84)⟩,⟨(R u109 Z2315 109),(R (R Z5482 u39 39) u103 103),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R u124 Z3100 124),Z6148,(R u124 Z3100 124),(R u124 Z3100 124)⟩⟩,⟨⟨Z988,Z4319,Z7501,Z988⟩,⟨(R u93 Z1580 93),(R Z5049 u12 12),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R (R Z2487 u80 80) u108 108),(R (R Z5600 u39 39) u103 103),(R (R Z2487 u80 80) u108 108),(R (R Z2487 u80 80) u108 108)⟩,⟨Z3318,(R Z6410 u98 98),Z3318,Z3318⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3382,Z6450,(R u65 Z28 65)⟩,⟨(R u29 Z1051 29),Z4367,Z7543,(R u29 Z1051 29)⟩,⟨Z1650,Z5097,Z1650,Z1650⟩,⟨(R u113 Z2519 113),Z5637,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z281,Z3617,Z6578,Z281⟩,⟨Z1197,Z4528,Z7731,Z1197⟩,⟨(R Z1894 u39 39),Z5185,(R Z1894 u39 39),(R Z1894 u39 39)⟩,⟨Z2768,(R (R Z5766 u39 39) u103 103),Z2768,Z2768⟩⟩,⟨⟨Z509,Z3855,Z6708,Z509⟩,⟨Z1364,Z4676,Z7851,Z1364⟩,⟨(R (R Z2186 u98 98) u108 108),Z5419,(R (R Z2186 u98 98) u108 108),(R (R Z2186 u98 98) u108 108)⟩,⟨(R Z2970 u60 60),(R (R Z6001 u68 68) u108 108),(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨(R u16 Z781 16),Z4152,(R (R Z6866 u68 68) u108 108),(R u16 Z781 16)⟩,⟨(R u93 Z1489 93),(R Z4982 u12 12),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u45 Z2336 45),(R (R Z5524 u39 39) u103 103),(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3195,Z6232,Z3195,Z3195⟩⟩⟩,⟨⟨⟨Z61,Z3471,Z6478,Z61⟩,⟨Z1112,Z4422,Z7626,Z1112⟩,⟨Z1727,Z5117,Z1727,Z1727⟩,⟨(R u113 Z2555 113),(R (R Z5672 u39 39) u103 103),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R Z321 u8 8),Z3675,Z6612,(R Z321 u8 8)⟩,⟨(R u84 Z1238 84),(R (R Z4560 u39 39) u103 103),(R (R Z7751 u98 98) u108 108),(R u84 Z1238 84)⟩,⟨Z1946,Z5228,Z1946,Z1946⟩,⟨(R u56 Z2792 56),Z5796,(R u56 Z2792 56),(R u56 Z2792 56)⟩⟩,⟨⟨Z546,Z3884,(R (R Z6799 u68 68) u108 108),Z546⟩,⟨Z1402,(R Z4908 u12 12),Z1402,Z1402⟩,⟨Z2231,Z5443,Z2231,Z2231⟩,⟨(R Z3020 u60 60),Z6034,(R Z3020 u60 60),(R Z3020 u60 60)⟩⟩,⟨⟨Z900,Z4202,(R Z7136 u98 98),Z900⟩,⟨(R u29 Z1505 29),(R Z5003 u12 12),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u45 Z2383 45),Z5544,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3258,Z6288,Z3258,Z3258⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3530,Z6514,(R u65 Z125 65)⟩,⟨Z1142,Z4451,(R Z7653 u108 108),Z1142⟩,⟨(R Z1813 u103 103),Z5138,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u113 Z2604 113),Z5707,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R (R u72 (R Z405 u68 68) 72) u80 80),Z3733,(R Z6651 u108 108),(R (R u72 (R Z405 u68 68) 72) u80 80)⟩,⟨Z1309,Z4604,(R Z7778 u108 108),Z1309⟩,⟨(R u56 Z2042 56),Z5251,(R u56 Z2042 56),(R u56 Z2042 56)⟩,⟨(R u56 Z2847 56),(R (R Z5831 u39 39) u103 103),(R u56 Z2847 56),(R u56 Z2847 56)⟩⟩,⟨⟨(R (R (R Z613 u68 68) u80 80) u108 108),(R Z4078 u12 12),(R Z6828 u68 68),(R (R (R Z613 u68 68) u80 80) u108 108)⟩,⟨(R u84 Z1441 84),(R Z4927 u12 12),(R u84 Z1441 84),(R u84 Z1441 84)⟩,⟨(R u45 Z2297 45),(R (R Z5465 u39 39) u103 103),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3051,Z6100,Z3051,Z3051⟩⟩,⟨⟨Z953,Z4230,Z7312,Z953⟩,⟨Z1552,(R Z5027 u12 12),Z1552,Z1552⟩,⟨(R u16 Z2448 16),Z5570,(R u16 Z2448 16),(R u16 Z2448 16)⟩,⟨(R u124 Z3291 124),Z6380,(R u124 Z3291 124),(R u124 Z3291 124)⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3574,(R (R Z6544 u98 98) u108 108),(R u65 Z221 65)⟩,⟨Z1169,Z4487,Z7684,Z1169⟩,⟨Z1830,Z5158,Z1830,Z1830⟩,⟨(R u49 Z2687 49),Z5732,(R u49 Z2687 49),(R u49 Z2687 49)⟩⟩,⟨⟨Z489,Z3794,Z6680,Z489⟩,⟨Z1343,(R (R Z4642 u39 39) u103 103),(R Z7822 u108 108),Z1343⟩,⟨Z2138,(R (R Z5285 u39 39) u103 103),Z2138,Z2138⟩,⟨(R u49 Z2895 49),(R Z5966 u68 68),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z715,(R Z4115 u12 12),(R (R Z6847 u68 68) u98 98),Z715⟩,⟨(R u124 (R u84 Z1457 84) 124),(R Z4960 u12 12),(R u124 (R u84 Z1457 84) 124),(R u124 (R u84 Z1457 84) 124)⟩,⟨(R u109 Z2319 109),Z5488,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R u124 (R Z3104 u108 108) 124),Z6168,(R u124 (R Z3104 u108 108) 124),(R u124 (R Z3104 u108 108) 124)⟩⟩,⟨⟨(R u84 Z1020 84),Z4327,(R Z7505 u108 108),(R u84 Z1020 84)⟩,⟨(R u93 Z1590 93),Z5060,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u49 Z2496 49),Z5607,(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3325,Z6418,Z3325,Z3325⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39406 ok39406)
