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
private def s37326 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 68727329366077) (lf 1153052357631524902) (lf 57349)) (node (lf 125906229436549) (lf 12215148598) (lf 125906229436549) (lf 125906229436549)) (node (lf 1663171) (lf 139650057355316) (lf 1663171) (lf 1663171)) (node (lf 9298167940976408625308) (lf 140748629696550) (lf 9298167940976408625308) (lf 9298167940976408625308))) (node (node (lf 7305658333200028598407) (lf 3244303) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 1062952877763625100) (lf 819749701120606252) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 119310502125765) (lf 9372080982320913285148) (lf 119310502125765) (lf 119310502125765)) (node (lf 7047258181) (lf 140754334449752) (lf 7047258181) (lf 7047258181))) (node (node (lf 96217938927759) (lf 3178833) (lf 96217938927759) (lf 96217938927759)) (node (lf 103915996881045) (lf 1144026468625399884) (lf 103915996881045) (lf 103915996881045)) (node (lf 130856783495310) (lf 9371846814931498893376) (lf 130856783495310) (lf 130856783495310)) (node (lf 15906726061) (lf 738667310071709708) (lf 15906726061) (lf 15906726061))) (node (node (lf 118208171532435) (lf 3252619) (lf 118208171532435) (lf 118208171532435)) (node (lf 1466539) (lf 7822284257551779889168) (lf 1466539) (lf 1466539)) (node (lf 8191327264458147414166) (lf 1071941932861472780) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 16443547861) (lf 1153022669743390742) (lf 16443547861) (lf 16443547861)))) (node (node (node (lf 1597573) (lf 14093884496544365527102) (lf 972885277557784644) (lf 1597573)) (node (lf 319525) (lf 14362001475) (lf 319525) (lf 319525)) (node (lf 125907571875973) (lf 112163608428616) (lf 125907571875973) (lf 125907571875973)) (node (lf 1826975) (lf 107762542051396) (lf 1826975) (lf 1826975))) (node (node (lf 5033287691) (lf 3522845) (lf 5033287691) (lf 5033287691)) (node (lf 131404458746023) (lf 963865983540813870) (lf 131404458746023) (lf 131404458746023)) (node (lf 1663051) (lf 9371909846634584522782) (lf 1663051) (lf 1663051)) (node (lf 1892455) (lf 7969633025762309292040) (lf 1892455) (lf 1892455))) (node (node (lf 5435957263) (lf 3277145) (lf 5435957263) (lf 5435957263)) (node (lf 93694038668630720082395158) (lf 1144052852273938499) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 1744981) (lf 9298122900026426048596) (lf 1744981) (lf 1744981)) (node (lf 69826438324271) (lf 7231862345302922264590) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 1269899) (lf 3408255) (lf 1269899) (lf 1269899)) (node (lf 8389107757) (lf 109961632350236) (lf 8389107757) (lf 8389107757)) (node (lf 123709622509769) (lf 1130531059751780372) (lf 123709622509769) (lf 123709622509769)) (node (lf 17114783987) (lf 7969822192339821985828) (lf 17114783987) (lf 17114783987)))) (node (node (node (lf 4630618117) (lf 17249050849) (lf 1062968266563715152) (lf 4630618117)) (node (lf 466953) (lf 878301993364799516) (lf 466953) (lf 466953)) (node (lf 15503794375) (lf 138552827412566) (lf 15503794375) (lf 15503794375)) (node (lf 1153045214564942040) (lf 140754334285892) (lf 1153045214564942040) (lf 1153045214564942040))) (node (node (lf 112710479093899) (lf 3359031) (lf 112710479093899) (lf 112710479093899)) (node (lf 532497) (lf 954868679756505152) (lf 532497) (lf 532497)) (node (lf 44535388872717) (lf 9371900847131911159852) (lf 44535388872717) (lf 44535388872717)) (node (lf 16040911047) (lf 8560036922513145774088) (lf 16040911047) (lf 16040911047))) (node (node (lf 14161191059) (lf 3539297) (lf 14161191059) (lf 14161191059)) (node (lf 9076653869361651925158) (lf 6420169578360718196752) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 134705007206597) (lf 891797947497889800) (lf 134705007206597) (lf 134705007206597)) (node (lf 16040960233) (lf 140747018469390) (lf 16040960233) (lf 16040960233))) (node (node (lf 12819095703) (lf 878301992559493136) (lf 12819095703) (lf 12819095703)) (node (lf 8523358271) (lf 123155906297886) (lf 8523358271) (lf 8523358271)) (node (lf 1810587) (lf 891802896575283236) (lf 1810587) (lf 1810587)) (node (lf 16577896665) (lf 8707755005684329529380) (lf 16577896665) (lf 16577896665)))) (node (node (node (lf 4764803079) (lf 3318163) (lf 4764803079) (lf 4764803079)) (node (lf 3020251173) (lf 878297595452440606) (lf 3020251173) (lf 3020251173)) (node (lf 44535120453641) (lf 7895990175650529263644) (lf 44535120453641) (lf 44535120453641)) (node (lf 1892581) (lf 118757658394704) (lf 1892581) (lf 1892581))) (node (node (lf 7527046286980775231620) (lf 3260741) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 31339638464533) (lf 1135017070347386952) (lf 31339638464533) (lf 31339638464533)) (node (lf 1062970472097464516) (lf 9298059828740921819182) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 7449960523) (lf 972852292208951304) (lf 7449960523) (lf 7449960523))) (node (node (lf 117110136348821) (lf 3342701) (lf 117110136348821) (lf 117110136348821)) (node (lf 499739) (lf 6641611572038928285712) (lf 499739) (lf 499739)) (node (lf 65426781003847) (lf 1130481581190922252) (lf 65426781003847) (lf 65426781003847)) (node (lf 16577880243) (lf 7305793440084505690132) (lf 16577880243) (lf 16577880243))) (node (node (lf 123158188507292) (lf 10469531676) (lf 123158188507292) (lf 123158188507292)) (node (lf 17114325151) (lf 105564793733166) (lf 17114325151) (lf 17114325151)) (node (lf 6241820749) (lf 828753601303609382) (lf 6241820749) (lf 6241820749)) (node (lf 17248755897) (lf 9076843009546522525732) (lf 17248755897) (lf 17248755897))))) (node (node (node (node (lf 548869) (lf 114852565098911132447113276) (lf 1153030368606601272) (lf 548869)) (node (lf 1026919682161262724) (lf 12885450816) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 55531042086981) (lf 116560447045686) (lf 55531042086981) (lf 55531042086981)) (node (lf 6510338079) (lf 1130512370469748792) (lf 6510338079) (lf 6510338079))) (node (node (lf 9740205138888510980100) (lf 3457297) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 7449468971) (lf 918828892922937388) (lf 7449468971) (lf 7449468971)) (node (lf 119310502125705) (lf 7527046288075924013086) (lf 119310502125705) (lf 119310502125705)) (node (lf 6778560549) (lf 1130534363923857512) (lf 6778560549) (lf 6778560549))) (node (node (lf 10671480971) (lf 3375445) (lf 10671480971) (lf 10671480971)) (node (lf 9002857885867424759972) (lf 1135023662652096579) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 53331750395921) (lf 9371909865326282195008) (lf 53331750395921) (lf 53331750395921)) (node (lf 16980484325) (lf 9076536751577721241612) (lf 16980484325) (lf 16980484325))) (node (node (lf 118209782210711) (lf 3449251) (lf 118209782210711) (lf 118209782210711)) (node (lf 2056363) (lf 7896125277042280857616) (lf 2056363) (lf 2056363)) (node (lf 9076798001593970114710) (lf 1130511268139532302) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 134705544077493) (lf 7305658340891777351716) (lf 134705544077493) (lf 134705544077493)))) (node (node (node (lf 1597575) (lf 9445881521099733975230) (lf 140750642348100) (lf 1597575)) (node (lf 466983) (lf 15033983072) (lf 466983) (lf 466983)) (node (lf 8412670172896167502018) (lf 138551887888456) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 53332555800657) (lf 1044942876092203076) (lf 53332555800657) (lf 53332555800657))) (node (node (lf 7453250302387237781643) (lf 3473695) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 1071952929991475342) (lf 1144021519413788718) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 1679563) (lf 9371729710346070769708) (lf 1679563) (lf 1679563)) (node (lf 7047274535) (lf 666607517010395144) (lf 7047274535) (lf 7047274535))) (node (node (lf 5435957257) (lf 3391835) (lf 5435957257) (lf 5435957257)) (node (lf 93696104730989123407757334) (lf 94567664025616) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 48933972254741) (lf 698136016694919176) (lf 48933972254741) (lf 48933972254741)) (node (lf 1958123) (lf 8560027918612425900046) (lf 1958123) (lf 1958123))) (node (node (lf 10478164998020038606860) (lf 10939924496) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 12953559197) (lf 123155772080156) (lf 12953559197) (lf 12953559197)) (node (lf 15101272277) (lf 828747553654112278) (lf 15101272277) (lf 15101272277)) (node (lf 17114783959) (lf 1153022670682914852) (lf 17114783959) (lf 17114783959)))) (node (node (node (lf 10000343173) (lf 141304224555201) (lf 1153055659521900632) (lf 10000343173)) (node (lf 1400875) (lf 900827138327379996) (lf 1400875) (lf 1400875)) (node (lf 15503909063) (lf 139654889193596) (lf 15503909063) (lf 15503909063)) (node (lf 827459) (lf 1130522267014070342) (lf 827459) (lf 827459))) (node (node (lf 112709673787525) (lf 3506491) (lf 112709673787525) (lf 112709673787525)) (node (lf 92487031301390908245950482) (lf 1135014321366990912) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 100344827939109294114947140) (lf 7084369475098456277038) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 15503777959) (lf 8781478916191355863048) (lf 15503777959) (lf 15503777959))) (node (node (lf 1220629) (lf 3260771) (lf 1220629) (lf 1220629)) (node (lf 9076653868811560468630) (lf 9371648630159615164432) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 9003002018649834406084) (lf 972862740790706184) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 140753462198504) (lf 6789140490831622602772) (lf 140753462198504) (lf 140753462198504))) (node (node (lf 10671595665) (lf 954842291477438480) (lf 10671595665) (lf 10671595665)) (node (lf 4228243487) (lf 98967589650476) (lf 4228243487) (lf 4228243487)) (node (lf 1826971) (lf 1130522264732368932) (lf 1826971) (lf 1826971)) (node (lf 17249001657) (lf 972867685371740196) (lf 17249001657) (lf 17249001657)))) (node (node (node (lf 4764917767) (lf 3449251) (lf 4764917767) (lf 4764917767)) (node (lf 7315234853) (lf 900827138461597726) (lf 7315234853) (lf 7315234853)) (node (lf 48933703852101) (lf 9371765730346996776988) (lf 48933703852101) (lf 48933703852101)) (node (lf 1925351) (lf 129752774836304) (lf 1925351) (lf 1925351))) (node (node (lf 25840603766799) (lf 3211591) (lf 25840603766799) (lf 25840603766799)) (node (lf 93089501971846011145191444) (lf 954875276826345539) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 8707854107422429315212) (lf 8265105211006091182126) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 16040943787) (lf 140746615816200) (lf 16040943787) (lf 16040943787))) (node (node (lf 954862087519248530) (lf 3285391) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 1007679) (lf 9297942718657935556624) (lf 1007679) (lf 1007679)) (node (lf 103367511432038939215151174) (lf 747682759690207244) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 68727329415221) (lf 1153040261795479572) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 319523) (lf 10603749406) (lf 319523) (lf 319523)) (node (lf 1441187619047702584) (lf 117659421818926) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 6241755165) (lf 1130512369261789222) (lf 6241755165) (lf 6241755165)) (node (lf 1153056760913395896) (lf 828753596270444582) (lf 1153056760913395896) (lf 1153056760913395896))))) (node (node (node (node (lf 548875) (lf 9445872513900345000124) (lf 1153040264211398712) (lf 548875)) (node (lf 88859811120685952352403462) (lf 13423370312) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 97926681079912863791333380) (lf 139650191573046) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15101321431) (lf 1130531062167699512) (lf 15101321431) (lf 15101321431))) (node (node (lf 900799099506311300) (lf 3277079) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 4228243471) (lf 1135014320024813612) (lf 4228243471) (lf 4228243471)) (node (lf 128106595131529) (lf 9371729702649489375262) (lf 128106595131529) (lf 128106595131529)) (node (lf 15638241445) (lf 140754334679156) (lf 15638241445) (lf 15638241445))) (node (node (lf 11745222791) (lf 3539285) (lf 11745222791) (lf 11745222791)) (node (lf 9002857885867424645268) (lf 1008923970718318659) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 5839167571) (lf 7896161336625625464904) (lf 5839167571) (lf 5839167571)) (node (lf 16980484269) (lf 1153022669072302092) (lf 16980484269) (lf 16980484269))) (node (node (lf 963870386419851410) (lf 3391869) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 4362575925) (lf 9371900831738748370960) (lf 4362575925) (lf 4362575925)) (node (lf 53332287348809) (lf 140754333843470) (lf 53332287348809) (lf 53332287348809)) (node (lf 69826975260727) (lf 8707610890496253411364) (lf 69826975260727) (lf 69826975260727)))) (node (node (node (lf 1335443) (lf 17249067261) (lf 1153049061109858372) (lf 1335443)) (node (lf 7046897703) (lf 17046683683) (lf 7046897703) (lf 7046897703)) (node (lf 8412670172895966150788) (lf 123158993305676) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1585320401457348688) (lf 1071964473856475204) (lf 1585320401457348688) (lf 1585320401457348688))) (node (node (lf 42333143965709) (lf 3227943) (lf 42333143965709) (lf 42333143965709)) (node (lf 4362461229) (lf 1144013272338382900) (lf 4362461229) (lf 4362461229)) (node (lf 1663115) (lf 9371810775139363586092) (lf 1663115) (lf 1663115)) (node (lf 7986798663) (lf 738665111048454152) (lf 7986798663) (lf 7986798663))) (node (node (lf 9731956873) (lf 3539291) (lf 9731956873) (lf 9731956873)) (node (lf 105015777091751) (lf 105562780467216) (lf 105015777091751) (lf 105015777091751)) (node (lf 102762089264516544363790356) (lf 738675560167014408) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 16040911023) (lf 1153011674090078222) (lf 16040911023) (lf 16040911023))) (node (node (lf 14832345237) (lf 878287698908119056) (lf 14832345237) (lf 14832345237)) (node (lf 16980091061) (lf 95668115193886) (lf 16980091061) (lf 16980091061)) (node (lf 778333) (lf 1044920335768289302) (lf 778333) (lf 778333)) (node (lf 16577650871) (lf 8560172045895129923620) (lf 16577650871) (lf 16577650871)))) (node (node (node (lf 11074117765) (lf 17248821441) (lf 11074117765) (lf 11074117765)) (node (lf 90068884478223274941366282) (lf 954870333855924252) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 8486466154191170060422) (lf 9371657643955939688476) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 843843) (lf 1130533262130511942) (lf 843843) (lf 843843))) (node (node (lf 95118293049477) (lf 3408193) (lf 95118293049477) (lf 95118293049477)) (node (lf 12282388627) (lf 918844288233209928) (lf 12282388627) (lf 12282388627)) (node (lf 100344827939107644646129676) (lf 7379562416274619760686) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 1908967) (lf 7969876220142187741192) (lf 1908967) (lf 1908967))) (node (node (lf 29139004465157) (lf 3211625) (lf 29139004465157) (lf 29139004465157)) (node (lf 4362543159) (lf 9297870661063897497616) (lf 4362543159) (lf 4362543159)) (node (lf 9003002017000365523092) (lf 1062934733338279944) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 17181819112) (lf 8560027921910960783380) (lf 17181819112) (lf 17181819112))) (node (node (lf 15100797073) (lf 1008895936393117712) (lf 15100797073) (lf 15100797073)) (node (lf 12953575599) (lf 112161729380396) (lf 12953575599) (lf 12953575599)) (node (lf 2056395) (lf 1130531060825522212) (lf 2056395) (lf 2056395)) (node (lf 17248985321) (lf 140748494864420) (lf 17248985321) (lf 17248985321)))) (node (node (node (lf 11208302727) (lf 3178761) (lf 11208302727) (lf 11208302727)) (node (lf 130303739125901) (lf 963877533244899358) (lf 130303739125901) (lf 130303739125901)) (node (lf 48933166948361) (lf 7822338307344378200092) (lf 48933166948361) (lf 48933166948361)) (node (lf 1925315) (lf 138005219033168) (lf 1925315) (lf 1925315))) (node (node (lf 9961376916589078724614) (lf 3342663) (lf 9961376916589078724614) (lf 9961376916589078724614)) (node (lf 101716973740197) (lf 1008918477656555596) (lf 101716973740197) (lf 101716973740197)) (node (lf 16040845511) (lf 9372080992216517935150) (lf 16040845511) (lf 16040845511)) (node (lf 68726792478765) (lf 6051171644292049518604) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 30238650327059) (lf 3178869) (lf 30238650327059) (lf 30238650327059)) (node (lf 1548467) (lf 7822230214356251344912) (lf 1548467) (lf 1548467)) (node (lf 122610110881991) (lf 1130511268005314572) (lf 122610110881991) (lf 122610110881991)) (node (lf 13724904574675183108148) (lf 7231862349700968775702) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 1368227) (lf 13087637548) (lf 1368227) (lf 1368227)) (node (lf 17248559289) (lf 100067638165556) (lf 17248559289) (lf 17248559289)) (node (lf 16980386013) (lf 1130522264866586662) (lf 16980386013) (lf 16980386013)) (node (lf 2056315) (lf 9076626837863919976486) (lf 2056315) (lf 2056315))))) (node (node (node (node (lf 1106053) (lf 69826975227999) (lf 891820483728162884) (lf 1106053)) (node (lf 1035927981531652258) (lf 14228414548) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 125907840344261) (lf 117660629778496) (lf 125907840344261) (lf 125907840344261)) (node (lf 1827031) (lf 140749837656120) (lf 1827031) (lf 1827031))) (node (node (lf 109960827576452) (lf 3391773) (lf 109960827576452) (lf 109960827576452)) (node (lf 61026049777679) (lf 878307492130979886) (lf 61026049777679) (lf 61026049777679)) (node (lf 1044945627757707400) (lf 9298059819944828796958) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 16443547845) (lf 630578719991365640) (lf 16443547845) (lf 16443547845))) (node (node (lf 1140973581) (lf 3490135) (lf 1140973581) (lf 1140973581)) (node (lf 31339772698647) (lf 1144031966183538774) (lf 31339772698647) (lf 31339772698647)) (node (lf 16309215443) (lf 8265096220299510841420) (lf 16309215443) (lf 16309215443)) (node (lf 130307497500845) (lf 6051198666989325418510) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 253979) (lf 3506557) (lf 253979) (lf 253979)) (node (lf 4094074925) (lf 95667980976156) (lf 4094074925) (lf 4094074925)) (node (lf 1549291054346960968) (lf 1130494775867523092) (lf 1549291054346960968) (lf 1549291054346960968)) (node (lf 13798732086116386390070) (lf 1153012775078117412) (lf 13798732086116386390070) (lf 13798732086116386390070)))) (node (node (node (lf 872488965) (lf 17249067233) (lf 8560262136579375169606) (lf 872488965)) (node (lf 860197) (lf 878288799225069596) (lf 860197) (lf 860197)) (node (lf 12027736542807803314182) (lf 123159530176596) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 17248821471) (lf 1130538759554515012) (lf 17248821471) (lf 17248821471))) (node (node (lf 86321394720907) (lf 3244337) (lf 86321394720907) (lf 86321394720907)) (node (lf 4362461201) (lf 1008906383028650038) (lf 4362461201) (lf 4362461201)) (node (lf 59928551710789) (lf 7896125292435443646508) (lf 59928551710789) (lf 59928551710789)) (node (lf 16577798375) (lf 6789149491433807593480) (lf 16577798375) (lf 16577798375))) (node (node (lf 1543675923) (lf 3440993) (lf 1543675923) (lf 1543675923)) (node (lf 100617327796375) (lf 117657408552976) (lf 100617327796375) (lf 100617327796375)) (node (lf 134704470319253) (lf 828747552714588168) (lf 134704470319253) (lf 134704470319253)) (node (lf 17114718443) (lf 828740402130911246) (lf 17114718443) (lf 17114718443))) (node (node (lf 10551960982613777399830) (lf 878296495001272336) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 1564735) (lf 109961766567966) (lf 1564735) (lf 1564735)) (node (lf 1827037) (lf 828752501791981604) (lf 1827037) (lf 1827037)) (node (lf 140204310192311) (lf 1153029267752779812) (lf 140204310192311) (lf 140204310192311)))) (node (node (node (lf 13221798021) (lf 3219847) (lf 13221798021) (lf 13221798021)) (node (lf 11745452171) (lf 1144021518205829148) (lf 11745452171) (lf 11745452171)) (node (lf 57729259987013) (lf 7895981168451274506268) (lf 57729259987013) (lf 57729259987013)) (node (lf 942147) (lf 140750776483867) (lf 942147) (lf 942147))) (node (node (lf 6346382602072256233604) (lf 3547567) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 1482805) (lf 963880282359513160) (lf 1482805) (lf 1482805)) (node (lf 130306960629957) (lf 9298023799943902789678) (lf 130306960629957) (lf 130306960629957)) (node (lf 15638241481) (lf 891787498379329544) (lf 15638241481) (lf 15638241481))) (node (node (lf 117108525670547) (lf 3178861) (lf 117108525670547) (lf 117108525670547)) (node (lf 12953526455) (lf 7527046280379342618640) (lf 12953526455) (lf 12953526455)) (node (lf 48934106587159) (lf 1098963530357309448) (lf 48934106587159) (lf 48934106587159)) (node (lf 16577896691) (lf 7231871355800711905300) (lf 16577896691) (lf 16577896691))) (node (node (lf 15101075613) (lf 1144003925214478352) (lf 15101075613) (lf 15101075613)) (node (lf 12819292319) (lf 138550008840236) (lf 12819292319) (lf 12819292319)) (node (lf 6510321749) (lf 1130537657895387172) (lf 6510321749) (lf 6510321749)) (node (lf 16443580601) (lf 1153040262869221412) (lf 16443580601) (lf 16443580601)))) (node (node (node (lf 13355835527) (lf 3195149) (lf 13355835527) (lf 13355835527)) (node (lf 1062952877763674276) (lf 1144001175226966046) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 57729796874249) (lf 9298113862040845713436) (lf 57729796874249) (lf 57729796874249)) (node (lf 8929278100447367282850) (lf 1062968269717995608) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 96216999387275) (lf 3293515) (lf 96216999387275) (lf 96216999387275)) (node (lf 134702859493557) (lf 1135019264605519939) (lf 134702859493557) (lf 134702859493557)) (node (lf 130856783528134) (lf 8265006136212335362102) (lf 130856783528134) (lf 130856783528134)) (node (lf 13429788191944845590572) (lf 6125057699778824273932) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 10256632915856606773254) (lf 3309941) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 1564851) (lf 7896026197850478526480) (lf 1564851) (lf 1564851)) (node (lf 118211661586583) (lf 1044920335097200652) (lf 118211661586583) (lf 118211661586583)) (node (lf 134706483601589) (lf 8560027923010472411158) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 3557138469) (lf 12080021539) (lf 3557138469) (lf 3557138469)) (node (lf 614467) (lf 116560312827956) (lf 614467) (lf 614467)) (node (lf 14832803997) (lf 1130533259983028262) (lf 14832803997) (lf 14832803997)) (node (lf 2089211) (lf 1153029267886997542) (lf 2089211) (lf 2089211)))))) (node (node (node (node (node (lf 90117) (lf 14020088513050675347516) (lf 7305793459875714990136) (lf 90117)) (node (lf 810742502000967812) (lf 12214362166) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 1728707) (lf 105565330604086) (lf 1728707) (lf 1728707)) (node (lf 1826911) (lf 140754334040102) (lf 1826911) (lf 1826911))) (node (node (lf 1122313) (lf 3260687) (lf 1122313) (lf 1122313)) (node (lf 1433647) (lf 864785697394393132) (lf 1433647) (lf 1433647)) (node (lf 128106595147973) (lf 6420241643651337650206) (lf 128106595147973) (lf 128106595147973)) (node (lf 7852630117) (lf 1062977065811017832) (lf 7852630117) (lf 7852630117))) (node (node (lf 10671497359) (lf 3211601) (lf 10671497359) (lf 10671497359)) (node (lf 134702859460757) (lf 963886874261880899) (lf 134702859460757) (lf 134702859460757)) (node (lf 1071978770662473870) (lf 7822338327135587500096) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 139104127639757) (lf 7969732107153134878732) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 118209782145171) (lf 3277175) (lf 118209782145171) (lf 118209782145171)) (node (lf 1466523) (lf 8265006115321614434320) (lf 1466523) (lf 1466523)) (node (lf 9076798002144061571222) (lf 738675560569667598) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 16443547829) (lf 1153040261929697302) (lf 16443547829) (lf 16443547829)))) (node (node (node (lf 1138823) (lf 115457101795695841518534718) (lf 1044942872669454404) (lf 1138823)) (node (lf 3825524773) (lf 15033172003) (lf 3825524773) (lf 3825524773)) (node (lf 125908377247941) (lf 116561655005256) (lf 125908377247941) (lf 125908377247941)) (node (lf 17114587295) (lf 138001863278660) (lf 17114587295) (lf 17114587295))) (node (node (lf 9597722763) (lf 3359007) (lf 9597722763) (lf 9597722763)) (node (lf 131403384938639) (lf 1008901984982138926) (lf 131403384938639) (lf 131403384938639)) (node (lf 7181279307) (lf 7379481350381815316524) (lf 7181279307) (lf 7181279307)) (node (lf 7449944167) (lf 8559928836122088685576) (lf 7449944167) (lf 7449944167))) (node (node (lf 1140957193) (lf 3293529) (lf 1140957193) (lf 1140957193)) (node (lf 93696104730989123407855654) (lf 1144052856904466556) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 64327403610195) (lf 9372081013107238862932) (lf 64327403610195) (lf 64327403610195)) (node (lf 69826438291503) (lf 7305649321597894688782) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 1286173) (lf 3441023) (lf 1286173) (lf 1286173)) (node (lf 8389107741) (lf 112160655638556) (lf 8389107741) (lf 8389107741)) (node (lf 15101272279) (lf 1107970730417373204) (lf 15101272279) (lf 15101272279)) (node (lf 16577880279) (lf 8560118002699601379364) (lf 16577880279) (lf 16577880279)))) (node (node (node (lf 2483200005) (lf 17249050817) (lf 140751984590928) (lf 2483200005)) (node (lf 860217) (lf 878307490923020316) (lf 860217) (lf 860217)) (node (lf 13490512007) (lf 139652339056726) (lf 13490512007) (lf 13490512007)) (node (lf 843877) (lf 108862053679174) (lf 843877) (lf 843877))) (node (node (lf 112711552835723) (lf 3424567) (lf 112711552835723) (lf 112711552835723)) (node (lf 1369129474180087824) (lf 963875879145463872) (lf 1369129474180087824) (lf 1369129474180087824)) (node (lf 59928820162573) (lf 9371909854331165917228) (lf 59928820162573) (lf 59928820162573)) (node (lf 16040911015) (lf 1153012773199069192) (lf 16040911015) (lf 16040911015))) (node (node (lf 12013723795) (lf 3162467) (lf 12013723795) (lf 12013723795)) (node (lf 9076653869361651925142) (lf 7084252365015470014480) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 121510330671253) (lf 1130512367248523272) (lf 121510330671253) (lf 121510330671253)) (node (lf 17248936173) (lf 1153052356020912142) (lf 17248936173) (lf 17248936173))) (node (node (lf 14966579351) (lf 900827137522073616) (lf 14966579351) (lf 14966579351)) (node (lf 4228309039) (lf 138549069316126) (lf 4228309039) (lf 4228309039)) (node (lf 1827027) (lf 1130512369127571492) (lf 1827027) (lf 1827027)) (node (lf 16577896633) (lf 9002902910864219226148) (lf 16577896633) (lf 16577896633)))) (node (node (node (lf 1543626759) (lf 3326211) (lf 1543626759) (lf 1543626759)) (node (lf 7315234859) (lf 878301993499017246) (lf 7315234859) (lf 7315234859)) (node (lf 57730333745223) (lf 9371729701549977747484) (lf 57730333745223) (lf 57730333745223)) (node (lf 1990885) (lf 138003205521488) (lf 1990885) (lf 1990885))) (node (node (lf 7527046286980976582788) (lf 3293509) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 64325255864357) (lf 1144024264971190339) (lf 64325255864357) (lf 64325255864357)) (node (lf 990904631520952460) (lf 7822338317239982850094) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 16040960235) (lf 1044909887320621064) (lf 16040960235) (lf 16040960235))) (node (node (lf 117110136283269) (lf 3162479) (lf 117110136283269) (lf 117110136283269)) (node (lf 1007677) (lf 7379481334988652527632) (lf 1007677) (lf 1007677)) (node (lf 65426781003799) (lf 738667307118845964) (lf 65426781003799) (lf 65426781003799)) (node (lf 16309182643) (lf 882786896194338836) (lf 16309182643) (lf 16309182643))) (node (node (lf 123158188507280) (lf 13087506460) (lf 123158188507280) (lf 123158188507280)) (node (lf 9371810785588483047582) (lf 109962840309806) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 8389369941) (lf 1130504672680280102) (lf 8389369941) (lf 8389369941)) (node (lf 15638143161) (lf 1153049058962374692) (lf 15638143161) (lf 15638143161))))) (node (node (node (node (lf 90119) (lf 141304224719085) (lf 1071957873766563896) (lf 90119)) (node (lf 8412526040113556504708) (lf 13087801408) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 46734412128261) (lf 117659958689846) (lf 46734412128261) (lf 46734412128261)) (node (lf 8523604055) (lf 101165472284728) (lf 8523604055) (lf 8523604055))) (node (node (lf 110510650499207) (lf 3195157) (lf 110510650499207) (lf 110510650499207)) (node (lf 4228243495) (lf 918841537910636588) (lf 4228243495) (lf 4228243495)) (node (lf 128106595147913) (lf 7084333437505344225310) (lf 128106595147913) (lf 128106595147913)) (node (lf 15906709733) (lf 140754334580840) (lf 15906709733) (lf 15906709733))) (node (node (lf 11745222795) (lf 3391829) (lf 11745222795) (lf 11745222795)) (node (lf 9002857885867424759956) (lf 1135023667417153620) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 53331750363153) (lf 9371954901322555981888) (lf 53331750363153) (lf 53331750363153)) (node (lf 15906676941) (lf 1153011673955860492) (lf 15906676941) (lf 15906676941))) (node (node (lf 118209782145159) (lf 3187075) (lf 118209782145159) (lf 118209782145159)) (node (lf 2056347) (lf 9298077826646756917264) (lf 2056347) (lf 2056347)) (node (lf 1777753) (lf 1044920335231418382) (lf 1777753) (lf 1777753)) (node (lf 9298262528114529304756) (lf 747687703466000420) (lf 9298262528114529304756) (lf 9298262528114529304756)))) (node (node (node (lf 1204363) (lf 9445881521099197104318) (lf 8560262135479863541828) (lf 1204363)) (node (lf 319497) (lf 16912769148) (lf 319497) (lf 319497)) (node (lf 7822338331541218279556) (lf 139651399532616) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 12986944728738600517712) (lf 1130531062973005892) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 1155085) (lf 3490079) (lf 1155085) (lf 1155085)) (node (lf 1071961176664260750) (lf 954862087988478004) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 15772262603) (lf 9297969755648862617644) (lf 15772262603) (lf 15772262603)) (node (lf 7986864231) (lf 1153002877594271752) (lf 7986864231) (lf 7986864231))) (node (node (lf 10035389073414974177288) (lf 3440987) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 93696104730988573316399126) (lf 95667175669776) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 64327403610133) (lf 1130481580922486792) (lf 64327403610133) (lf 64327403610133)) (node (lf 16040943791) (lf 8707601871202370748430) (lf 16040943791) (lf 16040943791))) (node (node (lf 85837127663780156267462668) (lf 9664225296) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 16980123837) (lf 138548935098396) (lf 16980123837) (lf 16980123837)) (node (lf 14564368585) (lf 882790749182656534) (lf 14564368585) (lf 14564368585)) (node (lf 17114783927) (lf 7305793448880598712356) (lf 17114783927) (lf 17114783927)))) (node (node (node (lf 11074084997) (lf 2105569) (lf 11074084997) (lf 11074084997)) (node (lf 3154485291) (lf 918820090991370268) (lf 3154485291) (lf 3154485291)) (node (lf 14430036103) (lf 6346391615862070296604) (lf 14430036103) (lf 14430036103)) (node (lf 827427) (lf 1044943975603830854) (lf 827427) (lf 827427))) (node (node (lf 95118293082253) (lf 3522875) (lf 95118293082253) (lf 95118293082253)) (node (lf 12282405043) (lf 1144021520621748288) (lf 12282405043) (lf 12282405043)) (node (lf 100344237589254090412032012) (lf 7822239238048180518958) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 9076870068535266164902) (lf 1153022668803866632) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 29139004465171) (lf 3309923) (lf 29139004465171) (lf 29139004465171)) (node (lf 1515577) (lf 6420178585559972954128) (lf 1515577) (lf 1515577)) (node (lf 8117540287063797563540) (lf 1130522262853320712) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 140753462198504) (lf 7231862348601457147924) (lf 140753462198504) (lf 140753462198504))) (node (node (lf 12953313437) (lf 954870333050617872) (lf 12953313437) (lf 12953313437)) (node (lf 8523341871) (lf 100067101294636) (lf 8523341871) (lf 8523341871)) (node (lf 1728715) (lf 1044925280483049499) (lf 1728715) (lf 1728715)) (node (lf 16577798361) (lf 1044925280483409956) (lf 16577798361) (lf 16577798361)))) (node (node (node (lf 4765048839) (lf 3514795) (lf 4765048839) (lf 4765048839)) (node (lf 7315234829) (lf 918841536971112478) (lf 7315234829) (lf 7315234829)) (node (lf 57729796874309) (lf 9298023790048298139676) (lf 57729796874309) (lf 57729796874309)) (node (lf 1990887) (lf 138004547862608) (lf 1990887) (lf 1990887))) (node (node (lf 25840603750411) (lf 3227975) (lf 25840603750411) (lf 25840603750411)) (node (lf 93091568025198314593337380) (lf 954875284275494988) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 1062970472097415308) (lf 9298122879135705120814) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 9224444023324234301610) (lf 8560262102494514708488) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 954862087049461892) (lf 3309935) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 417835) (lf 9371729694952907980816) (lf 417835) (lf 417835)) (node (lf 103366625961301253300994070) (lf 1130494775330652172) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 68727329300533) (lf 1153049057888632852) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 352291) (lf 13087522846) (lf 352291) (lf 352291)) (node (lf 12953575609) (lf 123156980039726) (lf 12953575609) (lf 12953575609)) (node (lf 8389369885) (lf 91269867634726) (lf 8389369885) (lf 8389369885)) (node (lf 1108019664322756792) (lf 7969822193439333613606) (lf 1108019664322756792) (lf 1108019664322756792))))) (node (node (node (node (lf 286739) (lf 9445872513899808129212) (lf 1153051259327840312) (lf 286739)) (node (lf 100617059360903) (lf 13691543628) (lf 100617059360903) (lf 100617059360903)) (node (lf 97926681115941660810297348) (lf 109964048269376) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1843423) (lf 1062950677531951160) (lf 1843423) (lf 1843423))) (node (node (lf 900799099506311300) (lf 3293463) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 7449468943) (lf 1144008874291871788) (lf 7449468943) (lf 7449468943)) (node (lf 128107668906121) (lf 8264961087021922041886) (lf 128107668906121) (lf 128107668906121)) (node (lf 16443613413) (lf 140753998405750) (lf 16443613413) (lf 16443613413))) (node (node (lf 11745353871) (lf 3359063) (lf 11745353871) (lf 11745353871)) (node (lf 1499191) (lf 1008923977362178134) (lf 1499191) (lf 1499191)) (node (lf 14430150867) (lf 9298113886230101524552) (lf 14430150867) (lf 14430150867)) (node (lf 15906480301) (lf 972854491232206860) (lf 15906480301) (lf 15906480301))) (node (node (lf 963870385950048390) (lf 3416479) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 4362575917) (lf 9372080975723843518480) (lf 4362575917) (lf 4362575917)) (node (lf 53332287332425) (lf 698140415546802196) (lf 53332287332425) (lf 53332287332425)) (node (lf 69826975162455) (lf 8781397866791225835556) (lf 69826975162455) (lf 69826975162455)))) (node (node (node (lf 1597587) (lf 2105599) (lf 972886377069412422) (lf 1597587)) (node (lf 7046750217) (lf 17046986878) (lf 7046750217) (lf 7046750217)) (node (lf 1630279) (lf 138552156323916) (lf 1630279) (lf 1630279)) (node (lf 1585320401457315920) (lf 1130534361507938372) (lf 1585320401457315920) (lf 1585320401457315920))) (node (node (lf 42334217707533) (lf 3309863) (lf 42334217707533) (lf 42334217707533)) (node (lf 3154485265) (lf 900827140072210486) (lf 3154485265) (lf 3154485265)) (node (lf 1679437) (lf 7527172396562072010796) (lf 1679437) (lf 1679437)) (node (lf 7986798631) (lf 7969732104954111623176) (lf 7986798631) (lf 7986798631))) (node (node (lf 9731940489) (lf 3318163) (lf 9731940489) (lf 9731940489)) (node (lf 101717107859607) (lf 109960827043856) (lf 101717107859607) (lf 101717107859607)) (node (lf 102762974726248130400632852) (lf 1130493675550572552) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 2089199) (lf 747675608838094862) (lf 2089199) (lf 2089199))) (node (node (lf 14832345229) (lf 711647910458277904) (lf 14832345229) (lf 14832345229)) (node (lf 12684992669) (lf 98966650126366) (lf 12684992669) (lf 12684992669)) (node (lf 761931) (lf 140754333909014) (lf 761931) (lf 761931)) (node (lf 140204310421687) (lf 8781532974780047196196) (lf 140204310421687) (lf 140204310421687)))) (node (node (node (lf 13221601413) (lf 3162371) (lf 13221601413) (lf 13221601413)) (node (lf 11745468587) (lf 1134992876326379548) (lf 11745468587) (lf 11745468587)) (node (lf 1646665) (lf 7084324429206577840156) (lf 1646665) (lf 1646665)) (node (lf 843811) (lf 1130534361642156102) (lf 843811) (lf 843811))) (node (node (lf 112710479093893) (lf 3440961) (lf 112710479093893) (lf 112710479093893)) (node (lf 16308953267) (lf 954873077803057219) (lf 16308953267) (lf 16308953267)) (node (lf 100344827939109294114897932) (lf 7527136368864564609070) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 15638257865) (lf 8560172030501967134728) (lf 15638257865) (lf 15638257865))) (node (node (lf 46732801187861) (lf 3228009) (lf 46732801187861) (lf 46732801187861)) (node (lf 4362543157) (lf 9371657637358869921808) (lf 4362543157) (lf 4362543157)) (node (lf 9003002018649834291348) (lf 1130533257969762312) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 17181802728) (lf 9076536755975767752724) (lf 17181802728) (lf 17181802728))) (node (node (lf 15101075615) (lf 1134996725959720976) (lf 15101075615) (lf 15101075615)) (node (lf 12953575583) (lf 116559775957036) (lf 12953575583) (lf 12953575583)) (node (lf 1663131) (lf 1062939682415673380) (lf 1663131) (lf 1663131)) (node (lf 17248985305) (lf 8560262117887677497380) (lf 17248985305) (lf 17248985305)))) (node (node (node (lf 13355786375) (lf 3211529) (lf 13355786375) (lf 13355786375)) (node (lf 130304812884133) (lf 1134993975838007326) (lf 130304812884133) (lf 130304812884133)) (node (lf 57729259970569) (lf 9298077833243826683932) (lf 57729259970569) (lf 57729259970569)) (node (lf 1925283) (lf 17181139024) (lf 1925283) (lf 1925283))) (node (node (lf 9961448974183116652550) (lf 3457353) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 99517816152213) (lf 1008918473160097859) (lf 99517816152213) (lf 99517816152213)) (node (lf 14966907023) (lf 7822239241346715402292) (lf 14966907023) (lf 14966907023)) (node (lf 68726792429645) (lf 639588118269378572) (lf 68726792429645) (lf 68726792429645))) (node (node (lf 47830836371475) (lf 3195253) (lf 47830836371475) (lf 47830836371475)) (node (lf 1548459) (lf 9371756716550672252944) (lf 1548459) (lf 1548459)) (node (lf 135804250415303) (lf 891797947766325260) (lf 135804250415303) (lf 135804250415303)) (node (lf 16980549875) (lf 7305649325995941199894) (lf 16980549875) (lf 16980549875))) (node (node (lf 1400995) (lf 11677319203) (lf 1400995) (lf 1400995)) (node (lf 1153027620231151800) (lf 105565196386356) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 15101304989) (lf 1044926383417786406) (lf 15101304989) (lf 15101304989)) (node (lf 1024123) (lf 1153022670817132582) (lf 1024123) (lf 1024123))))) (node (node (node (node (lf 1138821) (lf 69826975227967) (lf 7969885260326791331908) (lf 1138821)) (node (lf 1035923583015338118) (lf 14227767363) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 112713432342661) (lf 123158187999296) (lf 112713432342661) (lf 112713432342661)) (node (lf 17114587351) (lf 140754334187576) (lf 17114587351) (lf 17114587351))) (node (node (lf 1006739467) (lf 3440925) (lf 1006739467) (lf 1006739467)) (node (lf 96218744414351) (lf 900827139535339566) (lf 96218744414351) (lf 96218744414351)) (node (lf 8560262138234951729288) (lf 9298077834343338311710) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 16443547813) (lf 7969624018563054534664) (lf 16443547813) (lf 16443547813))) (node (node (lf 44531361898509) (lf 3539287) (lf 44531361898509) (lf 44531361898509)) (node (lf 65424767508503) (lf 1135030262339436640) (lf 65424767508503) (lf 65424767508503)) (node (lf 14430134419) (lf 9298113888429124780108) (lf 14430134419) (lf 14430134419)) (node (lf 139104127393965) (lf 6051207674188580175886) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 1286299) (lf 3539325) (lf 1286299) (lf 1286299)) (node (lf 4094074909) (lf 98966515908636) (lf 4094074909) (lf 4094074909)) (node (lf 123709622509781) (lf 828747553519894548) (lf 123709622509781) (lf 123709622509781)) (node (lf 13798732086116386258998) (lf 7231952429390097743908) (lf 13798732086116386258998) (lf 13798732086116386258998)))) (node (node (node (lf 1409359877) (lf 17249067201) (lf 1153040265150922822) (lf 1409359877)) (node (lf 3825508361) (lf 878296495806578716) (lf 3825508361) (lf 3825508361)) (node (lf 98531217821732469624815622) (lf 138552693194836) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 15101305049) (lf 140750642249755) (lf 15101305049) (lf 15101305049))) (node (node (lf 95117487743115) (lf 3277107) (lf 95117487743115) (lf 95117487743115)) (node (lf 532525) (lf 1144014371850010678) (lf 532525) (lf 532525)) (node (lf 42336231399437) (lf 8265060173910305767468) (lf 42336231399437) (lf 42336231399437)) (node (lf 15638257863) (lf 7231871349203642138632) (lf 15638257863) (lf 15638257863))) (node (node (lf 3422724115) (lf 3473761) (lf 3422724115) (lf 3422724115)) (node (lf 135801968418967) (lf 123154966773776) (lf 135801968418967) (lf 135801968418967)) (node (lf 134704738771141) (lf 1130504670667014152) (lf 134704738771141) (lf 134704738771141)) (node (lf 17114718439) (lf 1153022669206519822) (lf 17114718439) (lf 17114718439))) (node (node (lf 10551960982613777399822) (lf 783715955024183312) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 4362592311) (lf 112160789856286) (lf 4362592311) (lf 4362592311)) (node (lf 1810643) (lf 1130504672546062372) (lf 1810643) (lf 1810643)) (node (lf 9372058511608756486326) (lf 891802891542118436) (lf 9372058511608756486326) (lf 9372058511608756486326)))) (node (node (node (lf 7231862348606289805445) (lf 3227907) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 15772016811) (lf 774706001822973982) (lf 15772016811) (lf 15772016811)) (node (lf 40136939708425) (lf 9297933718055750565916) (lf 40136939708425) (lf 40136939708425)) (node (lf 942115) (lf 140750777180230) (lf 942115) (lf 942115))) (node (node (lf 7526974222789667537028) (lf 3178821) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 31339638579221) (lf 963880277192015939) (lf 31339638579221) (lf 31339638579221)) (node (lf 121509793800333) (lf 9371810776238875213870) (lf 121509793800333) (lf 121509793800333)) (node (lf 1908937) (lf 7969885227341442498568) (lf 1908937) (lf 1908937))) (node (node (lf 117110136283283) (lf 3195245) (lf 117110136283283) (lf 117110136283283)) (node (lf 12953526453) (lf 7895981161854204739600) (lf 12953526453) (lf 12953526453)) (node (lf 65426915254343) (lf 1130538755527983112) (lf 65426915254343) (lf 65426915254343)) (node (lf 16443662547) (lf 1153012774004375572) (lf 16443662547) (lf 16443662547))) (node (node (lf 15101075601) (lf 1143993478645571600) (lf 15101075601) (lf 15101075601)) (node (lf 17114325175) (lf 139649520484396) (lf 17114325175) (lf 17114325175)) (node (lf 6510321741) (lf 1130538757407031332) (lf 6510321741) (lf 6510321741)) (node (lf 16443449529) (lf 8707908128071660404772) (lf 16443449529) (lf 16443449529)))) (node (node (node (lf 11208417415) (lf 3244301) (lf 11208417415) (lf 11208417415)) (node (lf 1062944631225090188) (lf 1144021518340046878) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 57730333745161) (lf 9371900838335818137628) (lf 57730333745161) (lf 57730333745161)) (node (lf 1876069) (lf 140751984590875) (lf 1876069) (lf 1876069))) (node (node (lf 9731956875) (lf 3391821) (lf 9731956875) (lf 9731956875)) (node (lf 101716973625493) (lf 1135019269370642508) (lf 101716973625493) (lf 101716973625493)) (node (lf 122059348295822) (lf 9298059833138968330294) (lf 122059348295822) (lf 122059348295822)) (node (lf 13429720636300764741676) (lf 6789140486433576091660) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 10256777044238822162438) (lf 3162487) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 1564843) (lf 9297978747454954586128) (lf 1564843) (lf 1564843)) (node (lf 135804653068487) (lf 1130531059214909452) (lf 135804653068487) (lf 135804653068487)) (node (lf 16980549861) (lf 9002749780780306956310) (lf 16980549861) (lf 16980549861))) (node (node (lf 88255274414894044026257412) (lf 12080930868) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 680003) (lf 117659824472116) (lf 680003) (lf 680003)) (node (lf 16980353229) (lf 1071947981182058534) (lf 16980353229) (lf 16980353229)) (node (lf 2056435) (lf 140748629082150) (lf 2056435) (lf 2056435)))))) (node (node (node (node (node (lf 155653) (lf 14020088513050675216444) (lf 1153029269094957112) (lf 155653)) (node (lf 1026919682631049378) (lf 12885426211) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 1613893) (lf 109963377180726) (lf 1613893) (lf 1613893)) (node (lf 6510338135) (lf 882806692436803640) (lf 6510338135) (lf 6510338135))) (node (node (lf 40133315338247) (lf 3293455) (lf 40133315338247) (lf 40133315338247)) (node (lf 3154468903) (lf 878307491996762156) (lf 3154468903) (lf 3154468903)) (node (lf 110514274869385) (lf 7084324430306089467934) (lf 110514274869385) (lf 110514274869385)) (node (lf 7315693637) (lf 1130533264412213352) (lf 7315693637) (lf 7315693637))) (node (node (lf 11745239183) (lf 3244369) (lf 11745239183) (lf 11745239183)) (node (lf 134702322458773) (lf 963886881576763476) (lf 134702322458773) (lf 134702322458773)) (node (lf 53331750395977) (lf 9298077853035035983936) (lf 53331750395977) (lf 53331750395977)) (node (lf 139104127639725) (lf 8560027917512914272268) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 100615985488007) (lf 3309943) (lf 100615985488007) (lf 100615985488007)) (node (lf 2056371) (lf 9298023783451228373008) (lf 2056371) (lf 2056371)) (node (lf 9076770979996205891734) (lf 1130493675953225742) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 16443416757) (lf 6789149506826970382372) (lf 16443416757) (lf 16443416757)))) (node (node (node (lf 1204359) (lf 9445881521099734106334) (lf 1062957271447371844) (lf 1204359)) (node (lf 2617548809) (lf 15033720928) (lf 2617548809) (lf 2617548809)) (node (lf 117111747289221) (lf 117661166649416) (lf 117111747289221) (lf 117111747289221)) (node (lf 1843297) (lf 972885282054144068) (lf 1843297) (lf 1843297))) (node (node (lf 11476770955) (lf 3408159) (lf 11476770955) (lf 11476770955)) (node (lf 855780147877691534) (lf 1135002774548742190) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 5167996939) (lf 7527055302971760164908) (lf 5167996939) (lf 5167996939)) (node (lf 7986815079) (lf 7231790284410349322248) (lf 7986815079) (lf 7986815079))) (node (node (lf 44531361882121) (lf 3342681) (lf 44531361882121) (lf 44531361882121)) (node (lf 93696104730989123407855638) (lf 85771570872336) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 64327135158293) (lf 16844980251) (lf 64327135158293) (lf 64327135158293)) (node (lf 1648378493627318318) (lf 738668409583337486) (lf 1648378493627318318) (lf 1648378493627318318))) (node (node (lf 33537050976269) (lf 3506559) (lf 33537050976269) (lf 33537050976269)) (node (lf 12953559221) (lf 116558702215196) (lf 12953559221) (lf 12953559221)) (node (lf 14564384969) (lf 140754333892628) (lf 14564384969) (lf 14564384969)) (node (lf 16577880247) (lf 8707691955289546227748) (lf 16577880247) (lf 16577880247)))) (node (node (node (lf 4630683653) (lf 17249050849) (lf 140753058463824) (lf 4630683653)) (node (lf 860169) (lf 900805692213190684) (lf 860169) (lf 860169)) (node (lf 127008023060679) (lf 138553498501216) (lf 127008023060679) (lf 127008023060679)) (node (lf 876645) (lf 138001997496390) (lf 876645) (lf 876645))) (node (node (lf 86321394720901) (lf 3359035) (lf 86321394720901) (lf 86321394720901)) (node (lf 1466419) (lf 1008911876090257472) (lf 1466419) (lf 1466419)) (node (lf 59929625468997) (lf 9372080991117006307372) (lf 59929625468997) (lf 59929625468997)) (node (lf 16577781959) (lf 7231952413996934955016) (lf 16577781959) (lf 16577781959))) (node (node (lf 14161207443) (lf 3195235) (lf 14161207443) (lf 14161207443)) (node (lf 9076626847213796245654) (lf 7379400270195359711248) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 134705007206549) (lf 85221278613512) (lf 134705007206549) (lf 134705007206549)) (node (lf 17248936169) (lf 6789077440436839301140) (lf 17248936169) (lf 17248936169))) (node (node (lf 12819095695) (lf 918813493921341456) (lf 12819095695) (lf 12819095695)) (node (lf 4228309023) (lf 139648580960286) (lf 4228309023) (lf 4228309023)) (node (lf 1827019) (lf 90170356006948) (lf 1827019) (lf 1827019)) (node (lf 17249001705) (lf 9076689887159191650340) (lf 17249001705) (lf 17249001705)))) (node (node (node (lf 2617368583) (lf 3350935) (lf 2617368583) (lf 2617368583)) (node (lf 59926403964941) (lf 878307491057238046) (lf 59926403964941) (lf 59926403964941)) (node (lf 48933166964745) (lf 7084369465202851627036) (lf 48933166964745) (lf 48933166964745)) (node (lf 1876163) (lf 127553751547984) (lf 1876163) (lf 1876163))) (node (node (lf 1171471) (lf 3342661) (lf 1171471) (lf 1171471)) (node (lf 64325255864341) (lf 1144024269602144328) (lf 64325255864341) (lf 64325255864341)) (node (lf 1062962225558880396) (lf 9298077843139431333934) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 15906726091) (lf 1062924286098538504) (lf 15906726091) (lf 15906726091))) (node (node (lf 810733704834072708) (lf 3211631) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 516147) (lf 7527055287578597376016) (lf 516147) (lf 516147)) (node (lf 65427317907527) (lf 738675560435449868) (lf 65427317907527) (lf 65427317907527)) (node (lf 9224480056519836713138) (lf 891794095449096212) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 123158188490896) (lf 10603487262) (lf 123158188490896) (lf 123158188490896)) (node (lf 1581121) (lf 112161863598126) (lf 1581121) (lf 1581121)) (node (lf 6241820701) (lf 882796796832153638) (lf 6241820701) (lf 6241820701)) (node (lf 1153056760913527000) (lf 9076870031144286797860) (lf 1153056760913527000) (lf 1153056760913527000))))) (node (node (node (node (lf 548871) (lf 9445872513900345131228) (lf 140749837041720) (lf 548871)) (node (lf 1368103) (lf 13423108168) (lf 1368103) (lf 1368103)) (node (lf 97926681115943860034904130) (lf 123157516910646) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 6376054815) (lf 138001057972280) (lf 6376054815) (lf 6376054815))) (node (node (lf 110510650499205) (lf 3277077) (lf 110510650499205) (lf 110510650499205)) (node (lf 3154436111) (lf 954857689941966892) (lf 3154436111) (lf 3154436111)) (node (lf 128107668906181) (lf 7379481342685233922078) (lf 128107668906181) (lf 128107668906181)) (node (lf 16443580645) (lf 1130534364192292972) (lf 16443580645) (lf 16443580645))) (node (node (lf 96217938911367) (lf 3424597) (lf 96217938911367) (lf 96217938911367)) (node (lf 9002839869819446395028) (lf 1144030862041055299) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1513254010118275088) (lf 7822338331533634011208) (lf 1513254010118275088) (lf 1513254010118275088)) (node (lf 15906676909) (lf 1153012773467504652) (lf 15906676909) (lf 15906676909))) (node (node (lf 819742003734659206) (lf 3219847) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 9224227824150015983770) (lf 9371864802941729341456) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 53332287348821) (lf 1130531059349127182) (lf 53332287348821) (lf 53332287348821)) (node (lf 2023543) (lf 7969741127546529169444) (lf 2023543) (lf 2023543)))) (node (node (node (lf 1335435) (lf 9408965512754617893054) (lf 9076770969544670511172) (lf 1335435)) (node (lf 860199) (lf 16912449603) (lf 860199) (lf 860199)) (node (lf 8412634141899923931268) (lf 116561923440716) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 12986944728738600517712) (lf 1062957274601717828) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 24740957888523) (lf 3522847) (lf 24740957888523) (lf 24740957888523)) (node (lf 1071961176664227982) (lf 954870335466537012) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 13758980235) (lf 9371765739143089799212) (lf 13758980235) (lf 13758980235)) (node (lf 7449927751) (lf 6125057697579801018376) (lf 7449927751) (lf 7449927751))) (node (node (lf 79724190736521) (lf 3473755) (lf 79724190736521) (lf 79724190736521)) (node (lf 101717107957927) (lf 98965710602256) (lf 101717107957927) (lf 101717107957927)) (node (lf 64327135043605) (lf 698139315229851656) (lf 64327135043605) (lf 64327135043605)) (node (lf 17114718439) (lf 9002749776382260445198) (lf 17114718439) (lf 17114718439))) (node (node (lf 10537312397) (lf 13087408144) (lf 10537312397) (lf 10537312397)) (node (lf 12685058221) (lf 139648446742556) (lf 12685058221) (lf 12685058221)) (node (lf 15101272265) (lf 1130511268676403222) (lf 15101272265) (lf 15101272265)) (node (lf 16577781975) (lf 882795692287361060) (lf 16577781975) (lf 16577781975)))) (node (node (node (lf 13221568645) (lf 2105537) (lf 13221568645) (lf 13221568645)) (node (lf 3154468875) (lf 918841536836894748) (lf 3154468875) (lf 3154468875)) (node (lf 15503777927) (lf 8264852999531353325596) (lf 15503777927) (lf 15503777927)) (node (lf 876647) (lf 1130531063107223622) (lf 876647) (lf 876647))) (node (node (lf 112710479126669) (lf 3350935) (lf 112710479126669) (lf 112710479126669)) (node (lf 12148170899) (lf 918844280247222307) (lf 12148170899) (lf 12148170899)) (node (lf 100344827885064449117683724) (lf 8264961095818015064110) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 1908841) (lf 7305793433487435923464) (lf 1908841) (lf 1908841))) (node (node (lf 46731190509587) (lf 3342691) (lf 46731190509587) (lf 46731190509587)) (node (lf 35737953558581) (lf 6641539514444890226704) (lf 35737953558581) (lf 35737953558581)) (node (lf 9003002018649834406036) (lf 1044920334828765192) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 15973843176) (lf 7305649324896429572116) (lf 15973843176) (lf 15973843176))) (node (node (lf 15100797085) (lf 963849490866397200) (lf 15100797085) (lf 15100797085)) (node (lf 8523341855) (lf 105564659515436) (lf 8523341855) (lf 8523341855)) (node (lf 2056403) (lf 1044925283906158628) (lf 2056403) (lf 2056403)) (node (lf 16577798329) (lf 1098968476817162276) (lf 16577798329) (lf 16577798329)))) (node (node (node (lf 9597689991) (lf 3547567) (lf 9597689991) (lf 9597689991)) (node (lf 95119232770189) (lf 954870333990141982) (lf 95119232770189) (lf 95119232770189)) (node (lf 44535120437257) (lf 7527172387765978988572) (lf 44535120437257) (lf 44535120437257)) (node (lf 1892547) (lf 138004682096720) (lf 1892547) (lf 1892547))) (node (node (lf 25840603750407) (lf 3260743) (lf 25840603750407) (lf 25840603750407)) (node (lf 93091568025198314593337364) (lf 963882476215304259) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 16040681671) (lf 9371909855430677545006) (lf 16040681671) (lf 16040681671)) (node (lf 1941613) (lf 1153040260990173192) (lf 1941613) (lf 1941613))) (node (node (lf 954862087519248516) (lf 3342703) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 94905178124558540946620442) (lf 6715425569931664982032) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 103367511432038939215151126) (lf 828747552983023628) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 68727329169461) (lf 6125057705276382412822) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 417827) (lf 11544059948) (lf 417827) (lf 417827)) (node (lf 17248559295) (lf 138550143057966) (lf 17248559295) (lf 17248559295)) (node (lf 15101305045) (lf 137999850012710) (lf 15101305045) (lf 15101305045)) (node (lf 1153056760108089528) (lf 8560118003799113007142) (lf 1153056760108089528) (lf 1153056760108089528))))) (node (node (node (node (lf 548883) (lf 9335178535360133824700) (lf 1153052358839484472) (lf 548883)) (node (lf 127005875364007) (lf 13690830915) (lf 127005875364007) (lf 127005875364007)) (node (lf 97926681115943859833552900) (lf 112163071557696) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 17114603743) (lf 1098979474550980664) (lf 17114603743) (lf 17114603743))) (node (node (lf 109960357789828) (lf 3326231) (lf 109960357789828) (lf 109960357789828)) (node (lf 61026049810471) (lf 1144021519279570988) (lf 61026049810471) (lf 61026049810471)) (node (lf 1044953874296258756) (lf 7896071241543333707806) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 15906676933) (lf 140754334695542) (lf 15906676933) (lf 15906676933))) (node (node (lf 6420178585566483398790) (lf 3408215) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 31339772796951) (lf 1135024762163740739) (lf 31339772796951) (lf 31339772796951)) (node (lf 16309199059) (lf 9298122893429356281928) (lf 16309199059) (lf 16309199059)) (node (lf 139104127590605) (lf 1062926485121794060) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 963870386419851398) (lf 3441021) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 4362575901) (lf 86871887822876) (lf 4362575901) (lf 4362575901)) (node (lf 12691792317210438565960) (lf 1130493676355878932) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 69826975162423) (lf 9002758795676143108132) (lf 69826975162423) (lf 69826975162423)))) (node (node (node (lf 7158066364012550996100) (lf 17249067233) (lf 1044943972181082182) (lf 7158066364012550996100)) (node (lf 466981) (lf 17046683715) (lf 466981) (lf 466981)) (node (lf 12027736550504451858498) (lf 139651667968076) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 1585320401323098192) (lf 1130537660042870852) (lf 1585320401323098192) (lf 1585320401323098192))) (node (node (lf 42334217805837) (lf 3326247) (lf 42334217805837) (lf 42334217805837)) (node (lf 532527) (lf 918834390481076278) (lf 532527) (lf 532527)) (node (lf 59928820162635) (lf 7822320301741961707564) (lf 59928820162635) (lf 59928820162635)) (node (lf 6912794663) (lf 8560027915313891016712) (lf 6912794663) (lf 6912794663))) (node (node (lf 79724123619464) (lf 3375457) (lf 79724123619464) (lf 79724123619464)) (node (lf 135802102669479) (lf 112159850332176) (lf 135802102669479) (lf 135802102669479)) (node (lf 134704470319301) (lf 747682759421771784) (lf 134704470319301) (lf 134704470319301)) (node (lf 17114718383) (lf 8560036925811680657422) (lf 17114718383) (lf 17114718383))) (node (node (lf 8117414155484147122316) (lf 878288798419763216) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 16980091053) (lf 100066161770526) (lf 16980091053) (lf 16980091053)) (node (lf 778315) (lf 747687708499165220) (lf 778315) (lf 778315)) (node (lf 140204310323415) (lf 9002893903664964468772) (lf 140204310323415) (lf 140204310323415)))) (node (node (node (lf 11074183301) (lf 3187075) (lf 11074183301) (lf 11074183301)) (node (lf 11611234443) (lf 1135014318951071772) (lf 11611234443) (lf 11611234443)) (node (lf 44535120453701) (lf 7379472334386467536924) (lf 44535120453701) (lf 44535120453701)) (node (lf 942187) (lf 1130537660177088582) (lf 942187) (lf 942187))) (node (node (lf 112711552835717) (lf 3506497) (lf 112711552835717) (lf 112711552835717)) (node (lf 16308920467) (lf 954873085252239432) (lf 16308920467) (lf 16308920467)) (node (lf 130305886871749) (lf 7822284274044454305838) (lf 130305886871749) (lf 130305886871749)) (node (lf 15638257865) (lf 9002893888271801679880) (lf 15638257865) (lf 15638257865))) (node (node (lf 10182981059645083369476) (lf 3260777) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 106115288719541) (lf 6420241635954756255760) (lf 106115288719541) (lf 106115288719541)) (node (lf 1761367) (lf 1071941932593037320) (lf 1761367) (lf 1761367)) (node (lf 7986913395) (lf 1153011674492731412) (lf 7986913395) (lf 7986913395))) (node (node (lf 12953297041) (lf 1134986279256612880) (lf 12953297041) (lf 12953297041)) (node (lf 17114341567) (lf 117659287601196) (lf 17114341567) (lf 17114341567)) (node (lf 9224371956932425629850) (lf 1130533259848810532) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 17248985273) (lf 8781623046772594769956) (lf 17248985273) (lf 17248985273)))) (node (node (node (lf 10134610055) (lf 3227913) (lf 10134610055) (lf 10134610055)) (node (lf 130303739076749) (lf 1135014319085289502) (lf 130303739076749) (lf 130303739076749)) (node (lf 57730333810761) (lf 9371864809538799108124) (lf 57730333810761) (lf 57730333810761)) (node (lf 1990851) (lf 17181925456) (lf 1990851) (lf 1990851))) (node (node (lf 9961448981879765196810) (lf 3195211) (lf 9961448981879765196810) (lf 9961448981879765196810)) (node (lf 103916265447589) (lf 1008918479804039244) (lf 103916265447589) (lf 103916265447589)) (node (lf 16040648847) (lf 7527172400960118521908) (lf 16040648847) (lf 16040648847)) (node (lf 68726792429613) (lf 6051198665889813790732) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 47830836371463) (lf 3228021) (lf 47830836371463) (lf 47830836371463)) (node (lf 1548443) (lf 7084369458605781860368) (lf 1548443) (lf 1548443)) (node (lf 119311441649815) (lf 85221547048972) (lf 119311441649815) (lf 119311441649815)) (node (lf 16443662549) (lf 738672807629848598) (lf 16443662549) (lf 16443662549))) (node (node (lf 1466531) (lf 11678277678) (lf 1466531) (lf 1466531)) (node (lf 565315) (lf 109963242962996) (lf 565315) (lf 565315)) (node (lf 14832804045) (lf 1130531060959739942) (lf 14832804045) (lf 14832804045)) (node (lf 1040507) (lf 882796791798988838) (lf 1040507) (lf 1040507))))) (node (node (node (node (lf 1204357) (lf 14093884496544902529086) (lf 8560181070686570725444) (lf 1204357)) (node (lf 1035927981061849222) (lf 14228676692) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 125908377215173) (lf 138551351017536) (lf 125908377215173) (lf 125908377215173)) (node (lf 14967038111) (lf 891820488761327684) (lf 14967038111) (lf 14967038111))) (node (node (lf 5033271307) (lf 3473693) (lf 5033271307) (lf 5033271307)) (node (lf 131403384971431) (lf 918841538044854318) (lf 131403384971431) (lf 131403384971431)) (node (lf 1044953874296258696) (lf 9298113863140357341214) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 15369543845) (lf 6124958618387998687240) (lf 15369543845) (lf 15369543845))) (node (node (lf 1140973577) (lf 3178841) (lf 1140973577) (lf 1140973577)) (node (lf 65424633258007) (lf 1144037459110920259) (lf 65424633258007) (lf 65424633258007)) (node (lf 16309182611) (lf 9371900864724097204300) (lf 16309182611) (lf 16309182611)) (node (lf 9298226494919463764140) (lf 6125057700878335901710) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 1302683) (lf 3359103) (lf 1302683) (lf 1302683)) (node (lf 8389107765) (lf 100066027552796) (lf 8389107765) (lf 8389107765)) (node (lf 119311441764553) (lf 137998642053140) (lf 119311441764553) (lf 119311441764553)) (node (lf 13798700558169410289718) (lf 7305739405685070168100) (lf 13798700558169410289718) (lf 13798700558169410289718)))) (node (node (node (lf 4630585349) (lf 141304358772929) (lf 1153049061244076102) (lf 4630585349)) (node (lf 7046897701) (lf 878297595318222876) (lf 7046897701) (lf 7046897701)) (node (lf 12027736550504384708614) (lf 139652204838996) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 17248821469) (lf 140750642962500) (lf 17248821469) (lf 17248821469))) (node (node (lf 112709673787531) (lf 3391797) (lf 112709673787531) (lf 112709673787531)) (node (lf 368657) (lf 900827140743299136) (lf 368657) (lf 368657)) (node (lf 59928551710733) (lf 9371864818334892130348) (lf 59928551710733) (lf 59928551710733)) (node (lf 15638257831) (lf 747672310303211528) (lf 15638257831) (lf 15638257831))) (node (node (lf 5570224147) (lf 3490145) (lf 5570224147) (lf 5570224147)) (node (lf 135801968320663) (lf 138548129792016) (lf 135801968320663) (lf 135801968320663)) (node (lf 119311307415701) (lf 882790748243132424) (lf 119311307415701) (lf 119311307415701)) (node (lf 16040911023) (lf 882783597659455502) (lf 16040911023) (lf 16040911023))) (node (node (lf 86441664369572064459407374) (lf 878297594512916496) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 4362592303) (lf 116558836432926) (lf 4362592303) (lf 4362592303)) (node (lf 1810635) (lf 882795697320525860) (lf 1810635) (lf 1810635)) (node (lf 17249001717) (lf 7969885242734605287460) (lf 17249001717) (lf 17249001717)))) (node (node (node (lf 1105927) (lf 3260675) (lf 1105927) (lf 1105927)) (node (lf 8633859947400709554314) (lf 878296495940796446) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 48933703852103) (lf 9371720694350722990108) (lf 48933703852103) (lf 48933703852103)) (node (lf 548899) (lf 140750776918086) (lf 548899) (lf 548899))) (node (node (lf 7527046280383705464964) (lf 3195205) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 64325255864371) (lf 963880284506996808) (lf 64325255864371) (lf 64325255864371)) (node (lf 130305886822541) (lf 7527172397661583638574) (lf 130305886822541) (lf 130305886822541)) (node (lf 7449976939) (lf 8560181037701221892104) (lf 7449976939) (lf 7449976939))) (node (node (lf 99516339626117) (lf 3244397) (lf 99516339626117) (lf 99516339626117)) (node (lf 105565532897460) (lf 8264916043329066860560) (lf 105565532897460) (lf 105565532897460)) (node (lf 48934106488855) (lf 140747891343368) (lf 48934106488855) (lf 48934106488855)) (node (lf 16443662515) (lf 9076626827968315326484) (lf 16443662515) (lf 16443662515))) (node (node (lf 105563720745104) (lf 1144021517400522768) (lf 105563720745104) (lf 105563720745104)) (node (lf 12819226783) (lf 98967723868206) (lf 12819226783) (lf 12819226783)) (node (lf 8389402717) (lf 140748495478820) (lf 8389402717) (lf 8389402717)) (node (lf 17248887001) (lf 8781695104366632828964) (lf 17248887001) (lf 17248887001)))) (node (node (node (lf 13355901063) (lf 3162383) (lf 13355901063) (lf 13355901063)) (node (lf 1062952877763674252) (lf 783720904101576748) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 99135754527527676485877828) (lf 9298122869240100470812) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 7315726437) (lf 140751985139800) (lf 7315726437) (lf 7315726437))) (node (node (lf 96216999387271) (lf 3457357) (lf 96216999387271) (lf 96216999387271)) (node (lf 134702591025317) (lf 1144026466477916236) (lf 134702591025317) (lf 134702591025317)) (node (lf 130855441318030) (lf 7896107289032050409536) (lf 130855441318030) (lf 130855441318030)) (node (lf 16980484331) (lf 7231862344203410636812) (lf 16980484331) (lf 16980484331))) (node (node (lf 84023517546408279781031942) (lf 3211639) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 1564827) (lf 7379562399781945344016) (lf 1564827) (lf 1564827)) (node (lf 135804116066455) (lf 1062934733606715404) (lf 135804116066455) (lf 135804116066455)) (node (lf 16980549845) (lf 1153011674626949142) (lf 16980549845) (lf 16980549845))) (node (node (lf 99517413499013) (lf 12080144436) (lf 99517413499013) (lf 99517413499013)) (node (lf 1614019) (lf 123157382692916) (lf 1614019) (lf 1614019)) (node (lf 14832738461) (lf 1130534359494672422) (lf 14832738461) (lf 14832738461)) (node (lf 2056427) (lf 8560262118987189125158) (lf 2056427) (lf 2056427)))))) (node (node (node (node (node (lf 286725) (lf 14020088513050138345532) (lf 8560181064089500958776) (lf 286725)) (node (lf 1026915284114751620) (lf 12886237248) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 46734412161093) (lf 112162400469046) (lf 46734412161093) (lf 46734412161093)) (node (lf 8523620447) (lf 1130511270958104632) (lf 8523620447) (lf 8523620447))) (node (node (lf 4899086345) (lf 3326223) (lf 4899086345) (lf 4899086345)) (node (lf 3154468879) (lf 900827139401121836) (lf 3154468879) (lf 3154468879)) (node (lf 128107668906183) (lf 7379472335485979164702) (lf 128107668906183) (lf 128107668906183)) (node (lf 7852564549) (lf 1071984265065775208) (lf 7852564549) (lf 7852564549))) (node (node (lf 96217938911371) (lf 3293521) (lf 96217938911371) (lf 96217938911371)) (node (lf 6936804533563976614036) (lf 1008922871206674499) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 44535388905489) (lf 8265105220901695832128) (lf 44535388905489) (lf 44535388905489)) (node (lf 130307900154029) (lf 8781388846397831544844) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 118208171532423) (lf 3342711) (lf 118208171532423) (lf 118208171532423)) (node (lf 1400987) (lf 9371846788543219826704) (lf 1400987) (lf 1400987)) (node (lf 9076798002144061472918) (lf 882790748645785614) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 139104664330421) (lf 7231871364596804927524) (lf 139104664330421) (lf 139104664330421)))) (node (node (node (lf 1335431) (lf 9445881521099734106302) (lf 1107993268392165444) (lf 1335431)) (node (lf 7046750245) (lf 15033172035) (lf 7046750245) (lf 7046750245)) (node (lf 125907840311429) (lf 123158724870216) (lf 125907840311429) (lf 125907840311429)) (node (lf 53332690018385) (lf 1130522266879852612) (lf 53332690018385) (lf 53332690018385))) (node (node (lf 11476787339) (lf 3440927) (lf 11476787339) (lf 11476787339)) (node (lf 1071961176664260774) (lf 1135014320159031342) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 12175328511995280900106) (lf 8264925065921484406828) (lf 12175328511995280900106) (lf 12175328511995280900106)) (node (lf 7047274567) (lf 7305577260705321746440) (lf 7047274567) (lf 7047274567))) (node (node (lf 5435957261) (lf 3359067) (lf 5435957261) (lf 5435957261)) (node (lf 93696104703966975552176150) (lf 86871082516496) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 64327403610181) (lf 698134917183275016) (lf 64327403610181) (lf 64327403610181)) (node (lf 17114718443) (lf 7969732108252646506510) (lf 17114718443) (lf 17114718443))) (node (node (lf 10478164998020038606868) (lf 3539327) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 12953559213) (lf 117658213859356) (lf 12953559213) (lf 12953559213)) (node (lf 123709622493385) (lf 738675561106538518) (lf 123709622493385) (lf 123709622493385)) (node (lf 17114783975) (lf 8781478931584518651940) (lf 17114783975) (lf 17114783975)))) (node (node (node (lf 9463472261) (lf 17249050817) (lf 140753461166160) (lf 9463472261)) (node (lf 7046897673) (lf 900805692213452828) (lf 7046897673) (lf 7046897673)) (node (lf 118210990497927) (lf 139653010145376) (lf 118210990497927) (lf 118210990497927)) (node (lf 942181) (lf 972886381565771846) (lf 942181) (lf 942181))) (node (node (lf 95117487743109) (lf 3391803) (lf 95117487743109) (lf 95117487743109)) (node (lf 3691421747) (lf 1135012667535679552) (lf 3691421747) (lf 3691421747)) (node (lf 59928551661581) (lf 7084360467899201519662) (lf 59928551661581) (lf 59928551661581)) (node (lf 16577781927) (lf 8560117987306438590472) (lf 16577781927) (lf 16577781927))) (node (node (lf 7748434236364146507923) (lf 3228003) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 9076653869361651826838) (lf 9297861653864642740240) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 134704470204565) (lf 137997836746760) (lf 134704470204565) (lf 134704470204565)) (node (lf 17248919785) (lf 6125057704176870785044) (lf 17248919785) (lf 17248919785))) (node (node (lf 8191210140077751713934) (lf 918841536031588368) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 8523341879) (lf 95669054717996) (lf 8523341879) (lf 8523341879)) (node (lf 2056415) (lf 137999715794980) (lf 2056415) (lf 2056415)) (node (lf 17249001689) (lf 1153030367264423972) (lf 17249001689) (lf 17249001689)))) (node (node (node (lf 4764852231) (lf 3416479) (lf 4764852231) (lf 4764852231)) (node (lf 3020201997) (lf 900806791725080606) (lf 3020201997) (lf 3020201997)) (node (lf 57729259986953) (lf 9297978754052024352796) (lf 57729259986953) (lf 57729259986953)) (node (lf 1876131) (lf 138004279394384) (lf 1876131) (lf 1876131))) (node (node (lf 17043571204107) (lf 3162439) (lf 17043571204107) (lf 17043571204107)) (node (lf 64324987297813) (lf 954875282128011340) (lf 64324987297813) (lf 64324987297813)) (node (lf 1062970472097464460) (lf 9371864819434403758126) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 15906726059) (lf 1071931485487497224) (lf 15906726059) (lf 15906726059))) (node (node (lf 954848892909928580) (lf 3244399) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 516123) (lf 8264925050528321617936) (lf 516123) (lf 516123)) (node (lf 65426780905495) (lf 738667312957390860) (lf 65426780905495) (lf 65426780905495)) (node (lf 2007157) (lf 140747421122580) (lf 2007157) (lf 2007157))) (node (node (lf 303139) (lf 10940039198) (lf 303139) (lf 303139)) (node (lf 4362575929) (lf 116559910174766) (lf 4362575929) (lf 4362575929)) (node (lf 8389369933) (lf 1130511269750145062) (lf 8389369933) (lf 8389369933)) (node (lf 1153056760913526968) (lf 7231952430489609371686) (lf 1153056760913526968) (lf 1153056760913526968))))) (node (node (node (node (lf 155659) (lf 9445872513900345131196) (lf 8781623057767711047736) (lf 155659)) (node (lf 3691372583) (lf 13422362691) (lf 3691372583) (lf 3691372583)) (node (lf 97926090784102505085681668) (lf 138550679928886) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 8523603999) (lf 1044936279022436408) (lf 8523603999) (lf 8523603999))) (node (node (lf 79174032212100) (lf 3162391) (lf 79174032212100) (lf 79174032212100)) (node (lf 7449468967) (lf 1135001675037114412) (lf 7449468967) (lf 7449468967)) (node (lf 119310502109321) (lf 8264925058224903012382) (lf 119310502109321) (lf 119310502109321)) (node (lf 15638241477) (lf 140753864188020) (lf 15638241477) (lf 15638241477))) (node (node (lf 10671480967) (lf 3473749) (lf 10671480967) (lf 10671480967)) (node (lf 9002857884217955877012) (lf 1144030866671910996) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 12396644407632368042000) (lf 9371864833728054919240) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 16980484301) (lf 8707691942095406694412) (lf 16980484301) (lf 16980484301))) (node (node (lf 963857191810515078) (lf 3375485) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 1548349) (lf 9298113855443775946768) (lf 1548349) (lf 1548349)) (node (lf 48934106603593) (lf 1062934733740933134) (lf 48934106603593) (lf 48934106603593)) (node (lf 69826975260759) (lf 8560036937906308562980) (lf 69826975260759) (lf 69826975260759)))) (node (node (node (lf 1597579) (lf 17249067261) (lf 1153040265016705092) (lf 1597579)) (node (lf 3825524745) (lf 16913031292) (lf 3825524745) (lf 3825524745)) (node (lf 8412670170696942895236) (lf 117661435084876) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1585320401457348696) (lf 1130533261996294212) (lf 1585320401457348696) (lf 1585320401457348696))) (node (node (lf 24740957921293) (lf 3326245) (lf 24740957921293) (lf 24740957921293)) (node (lf 385069) (lf 963869282075697204) (lf 385069) (lf 385069)) (node (lf 1925323) (lf 8265006130714777223212) (lf 1925323) (lf 1925323)) (node (lf 7449927719) (lf 6789140484234552836104) (lf 7449927719) (lf 7449927719))) (node (node (lf 9731956877) (lf 3490139) (lf 9731956877) (lf 9731956877)) (node (lf 101717107957911) (lf 100065222246416) (lf 101717107957911) (lf 101717107957911)) (node (lf 102762974726248130400632900) (lf 698140414741495816) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 1958119) (lf 9076536752677232869390) (lf 1958119) (lf 1958119))) (node (node (lf 12684861589) (lf 702640711203520528) (lf 12684861589) (lf 12684861589)) (node (lf 12685058205) (lf 94568603549726) (lf 12685058205) (lf 12685058205)) (node (lf 1008925627905638600) (lf 137998776270870) (lf 1008925627905638600) (lf 1008925627905638600)) (node (lf 16577781943) (lf 7969876235535350530084) (lf 16577781943) (lf 16577781943)))) (node (node (node (lf 10000375941) (lf 17248821441) (lf 10000375941) (lf 10000375941)) (node (lf 7181033515) (lf 954848888547205148) (lf 7181033515) (lf 7181033515)) (node (lf 127008023044231) (lf 9297870667660967264284) (lf 127008023044231) (lf 127008023044231)) (node (lf 942183) (lf 1062958374113345606) (lf 942183) (lf 942183))) (node (node (lf 112711552868493) (lf 3375425) (lf 112711552868493) (lf 112711552868493)) (node (lf 16308936883) (lf 918844286085726280) (lf 16308936883) (lf 16308936883)) (node (lf 100344827939109294114947084) (lf 9371765740242601426990) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 1621353597059760200) (lf 882780299124572168) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 46732801122323) (lf 3178857) (lf 46732801122323) (lf 46732801122323)) (node (lf 3825655861) (lf 7822131135164449013776) (lf 3825655861) (lf 3825655861)) (node (lf 9002984002601856041108) (lf 1130531058946473992) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 17181819116) (lf 738671708118220820) (lf 17181819116) (lf 17181819116))) (node (node (lf 12953313425) (lf 963877532305375248) (lf 12953313425) (lf 12953313425)) (node (lf 12953575607) (lf 109962706092076) (lf 12953575607) (lf 12953575607)) (node (lf 1728667) (lf 1044925281758674980) (lf 1728667) (lf 1728667)) (node (lf 16577667257) (lf 1107975676206120996) (lf 16577667257) (lf 16577667257)))) (node (node (node (lf 10134560903) (lf 3383707) (lf 10134560903) (lf 10134560903)) (node (lf 130303739125925) (lf 963857187447791646) (lf 130303739125925) (lf 130303739125925)) (node (lf 57730333745221) (lf 9298059818845317169180) (lf 57730333745221) (lf 57730333745221)) (node (lf 1892515) (lf 138005084799056) (lf 1892515) (lf 1892515))) (node (node (lf 81604190059559036492267526) (lf 3293511) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 93091568025196665124454420) (lf 963882483530252364) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 13624729743) (lf 9371954891426951331886) (lf 13624729743) (lf 13624729743)) (node (lf 68726792478797) (lf 1153049057083326472) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 1237015) (lf 3482023) (lf 1237015) (lf 1237015)) (node (lf 1564861) (lf 7084360451406527102992) (lf 1564861) (lf 1564861)) (node (lf 119311441748167) (lf 882790748511567884) (lf 119311441748167) (lf 119311441748167)) (node (lf 13724936101522781798452) (lf 6789140491931134230550) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 1351843) (lf 11543273516) (lf 1351843) (lf 1351843)) (node (lf 12953559225) (lf 139649654702126) (lf 12953559225) (lf 12953559225)) (node (lf 15101305037) (lf 972868789379727398) (lf 15101305037) (lf 15101305037)) (node (lf 1153055660596461752) (lf 9002839861568947552294) (lf 1153055660596461752) (lf 1153055660596461752))))) (node (node (node (node (lf 77978150488493595035746308) (lf 2089087) (lf 1153055657374416952) (lf 77978150488493595035746308)) (node (lf 819750800901554310) (lf 13691805772) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 117111747322053) (lf 116561118134336) (lf 117111747322053) (lf 117111747322053)) (node (lf 15101321375) (lf 1107986673805738040) (lf 15101321375) (lf 15101321375))) (node (node (lf 109960827576454) (lf 3375389) (lf 109960827576454) (lf 109960827576454)) (node (lf 61026049810447) (lf 819750800632234030) (lf 61026049810447) (lf 61026049810447)) (node (lf 972888033719779464) (lf 9371810767442782191646) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 15906676901) (lf 5239505895649074839560) (lf 15906676901) (lf 15906676901))) (node (node (lf 1187857) (lf 3424599) (lf 1187857) (lf 1187857)) (node (lf 65424767508531) (lf 1144031961552699459) (lf 65424767508531) (lf 65424767508531)) (node (lf 14295916691) (lf 9372081006510169096264) (lf 14295916691) (lf 14295916691)) (node (lf 139104127590573) (lf 140746884251660) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 237595) (lf 3473789) (lf 237595) (lf 237595)) (node (lf 8389140541) (lf 94568469331996) (lf 8389140541) (lf 8389140541)) (node (lf 1549287205854937160) (lf 747682760227078164) (lf 1549287205854937160) (lf 1549287205854937160)) (node (lf 69826975031351) (lf 9076545771971115532324) (lf 69826975031351) (lf 69826975031351)))) (node (node (node (lf 1089541) (lf 17249067201) (lf 140750776565830) (lf 1089541)) (node (lf 303113) (lf 17047249022) (lf 303113) (lf 303113)) (node (lf 12027664485213765386246) (lf 117661971955796) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 15101321433) (lf 1107993270875504708) (lf 15101321433) (lf 15101321433))) (node (node (lf 81000834017446539126980612) (lf 3326251) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 385041) (lf 954863182198366262) (lf 385041) (lf 385041)) (node (lf 44535388921869) (lf 7822338316140471222316) (lf 44535388921869) (lf 44535388921869)) (node (lf 16040927463) (lf 1153011673687425032) (lf 16040927463) (lf 16040927463))) (node (node (lf 1204243) (lf 3408225) (lf 1204243) (lf 1204243)) (node (lf 135802102669463) (lf 116557896908816) (lf 135802102669463) (lf 135802102669463)) (node (lf 117112149942421) (lf 1130494775062216712) (lf 117112149942421) (lf 117112149942421)) (node (lf 1958063) (lf 1153012773601722382) (lf 1958063) (lf 1958063))) (node (node (lf 1302559) (lf 774698305241579536) (lf 1302559) (lf 1302559)) (node (lf 16980091037) (lf 105563719991326) (lf 16980091037) (lf 16980091037)) (node (lf 104576584825608356753915930) (lf 1130494776941264932) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 140204310323383) (lf 9076680879959936892964) (lf 140204310323383) (lf 140204310323383)))) (node (node (node (lf 13221666949) (lf 3195139) (lf 13221666949) (lf 13221666949)) (node (lf 15772000427) (lf 1144003926019784732) (lf 15772000427) (lf 15772000427)) (node (lf 48933166964805) (lf 7527046286976412385308) (lf 48933166964805) (lf 48933166964805)) (node (lf 876611) (lf 1130538759688732742) (lf 876611) (lf 876611))) (node (node (lf 112711552966797) (lf 3522881) (lf 112711552966797) (lf 112711552966797)) (node (lf 8929043885775664726162) (lf 963880277192015907) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 112713566560397) (lf 8265006131814288850990) (lf 112713566560397) (lf 112713566560397)) (node (lf 1908965) (lf 1153029265873731592) (lf 1908965) (lf 1908965))) (node (node (lf 99516339626131) (lf 3309929) (lf 99516339626131) (lf 99516339626131)) (node (lf 12416639157) (lf 6641602564839673528336) (lf 12416639157) (lf 12416639157)) (node (lf 65426915254355) (lf 1130534357481406472) (lf 65426915254355) (lf 65426915254355)) (node (lf 7986896979) (lf 6789149498030877360148) (lf 7986896979) (lf 7986896979))) (node (node (lf 15100780689) (lf 1135014318145765392) (lf 15100780689) (lf 15100780689)) (node (lf 12819292335) (lf 123156845821996) (lf 12819292335) (lf 12819292335)) (node (lf 1810525) (lf 1071946881670430756) (lf 1810525) (lf 1810525)) (node (lf 16443580633) (lf 9076770951952484466724) (lf 16443580633) (lf 16443580633)))) (node (node (node (lf 11208351879) (lf 3326217) (lf 11208351879) (lf 11208351879)) (node (lf 846771849111306380) (lf 1144003926154002462) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 48933703852041) (lf 8265096193911231774748) (lf 48933703852041) (lf 48933703852041)) (node (lf 1990819) (lf 1130531064315183192) (lf 1990819) (lf 1990819))) (node (node (lf 9961448981879765196806) (lf 3244363) (lf 9961448981879765196806) (lf 9961448981879765196806)) (node (lf 103916265447573) (lf 1135019267223158860) (lf 103916265447573) (lf 103916265447573)) (node (lf 16040845455) (lf 9372080995515052818484) (lf 16040845455) (lf 16040845455)) (node (lf 68726792233005) (lf 6051207673089068548108) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 47832447049751) (lf 3277173) (lf 47832447049751) (lf 47832447049751)) (node (lf 2056381) (lf 7822239221555506102288) (lf 2056381) (lf 2056381)) (node (lf 135804116164807) (lf 137998105182220) (lf 135804116164807) (lf 135804116164807)) (node (lf 16443662517) (lf 7969732112650693017622) (lf 16443662517) (lf 16443662517))) (node (node (lf 1351717) (lf 11677491246) (lf 1351717) (lf 1351717)) (node (lf 581699) (lf 112162266251316) (lf 581699) (lf 581699)) (node (lf 16980353237) (lf 1062940781927301158) (lf 16980353237) (lf 16980353237)) (node (lf 2072827) (lf 7969876236634862157862) (lf 2072827) (lf 2072827))))) (node (node (node (node (lf 1335429) (lf 14093884496544902398014) (lf 1153030369411907652) (lf 1335429)) (node (lf 8486322024707295297670) (lf 14362632278) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 117111478853765) (lf 139650862661696) (lf 117111478853765) (lf 117111478853765)) (node (lf 2089183) (lf 1130512371275055172) (lf 2089183) (lf 2089183))) (node (node (lf 2885804043) (lf 3490077) (lf 2885804043) (lf 2885804043)) (node (lf 105015105872015) (lf 954858784151855150) (lf 105015105872015) (lf 105015105872015)) (node (lf 1044953874296242312) (lf 9298122870339612098590) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 9003074085041038983332) (lf 639585919246123016) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 44531361898505) (lf 3211609) (lf 44531361898505) (lf 44531361898505)) (node (lf 65424633159703) (lf 1144052854756982908) (lf 65424633159703) (lf 65424633159703)) (node (lf 8929188018558074372242) (lf 9298122895628379537484) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 1957999) (lf 6789140487533087719438) (lf 1957999) (lf 1957999))) (node (node (lf 1269907) (lf 3383707) (lf 1269907) (lf 1269907)) (node (lf 4094009373) (lf 105563585773596) (lf 4094009373) (lf 4094009373)) (node (lf 14564384981) (lf 1044920335634071572) (lf 14564384981) (lf 14564384981)) (node (lf 13798732086115580952630) (lf 828752496758816804) (lf 13798732086115580952630) (lf 13798732086115580952630)))) (node (node (node (lf 1409392645) (lf 2105597) (lf 1044953867785797712) (lf 1409392645)) (node (lf 7046733833) (lf 878300893853155356) (lf 7046733833) (lf 7046733833)) (node (lf 14430052551) (lf 123159664394326) (lf 14430052551) (lf 14430052551)) (node (lf 17248821465) (lf 140750642700356) (lf 17248821465) (lf 17248821465))) (node (node (lf 95118293049483) (lf 3424565) (lf 95118293049483) (lf 95118293049483)) (node (lf 4362444817) (lf 918841539252813888) (lf 4362444817) (lf 4362444817)) (node (lf 59928820162629) (lf 8265096202707324796972) (lf 59928820162629) (lf 59928820162629)) (node (lf 16577847527) (lf 7969741112153366380552) (lf 16577847527) (lf 16577847527))) (node (node (lf 10134659219) (lf 3514795) (lf 10134659219) (lf 10134659219)) (node (lf 7010591510958326464662) (lf 139647641436176) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 134704738771093) (lf 1130511267736879112) (lf 134704738771093) (lf 134704738771093)) (node (lf 17114718383) (lf 972855590743834638) (lf 17114718383) (lf 17114718383))) (node (node (lf 10671546511) (lf 819744752043212816) (lf 10671546511) (lf 10671546511)) (node (lf 4362592287) (lf 117658348077086) (lf 4362592287) (lf 4362592287)) (node (lf 2056413) (lf 1130511269615927332) (lf 2056413) (lf 2056413)) (node (lf 16577896681) (lf 8560181053094384680996) (lf 16577896681) (lf 16577896681)))) (node (node (node (lf 1543577607) (lf 3293443) (lf 1543577607) (lf 1543577607)) (node (lf 1417261) (lf 783713201077731358) (lf 1417261) (lf 1417261)) (node (lf 57729796874311) (lf 7379481341585722294300) (lf 57729796874311) (lf 57729796874311)) (node (lf 106994141370981130044981282) (lf 140754334302278) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 7527046286980976582794) (lf 3227973) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 64324987412501) (lf 1135017065582231619) (lf 64324987412501) (lf 64324987412501)) (node (lf 130306960629901) (lf 7822320302841473335342) (lf 130306960629901) (lf 130306960629901)) (node (lf 7315742795) (lf 1153030365385375752) (lf 7315742795) (lf 7315742795))) (node (node (lf 117108525670533) (lf 3309933) (lf 117108525670533) (lf 117108525670533)) (node (lf 516157) (lf 9371720687753653223440) (lf 516157) (lf 516157)) (node (lf 65426915254295) (lf 140754333794312) (lf 65426915254295) (lf 65426915254295)) (node (lf 16577880275) (lf 1153022669609173012) (lf 16577880275) (lf 16577880275))) (node (node (lf 123155906789520) (lf 10940022812) (lf 123155906789520) (lf 123155906789520)) (node (lf 17114325167) (lf 100067235512366) (lf 17114325167) (lf 17114325167)) (node (lf 6510321693) (lf 140754334023716) (lf 6510321693) (lf 6510321693)) (node (lf 17248886969) (lf 9003056033251550101540) (lf 17248886969) (lf 17248886969)))) (node (node (node (lf 13356032135) (lf 3211535) (lf 13356032135) (lf 13356032135)) (node (lf 8707709974640019669132) (lf 878297596391964716) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 99135164195684672269221896) (lf 9371909845535072895004) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 7852597349) (lf 140751984877656) (lf 7852597349) (lf 7852597349))) (node (node (lf 9731956871) (lf 3539277) (lf 9731956871) (lf 9731956871)) (node (lf 134702591025301) (lf 1144026463994478659) (lf 134702591025301) (lf 134702591025301)) (node (lf 130856783528078) (lf 9298059838636526469184) (lf 130856783528078) (lf 130856783528078)) (node (lf 15906726093) (lf 7305649320498383061004) (lf 15906726093) (lf 15906726093))) (node (node (lf 100615985488019) (lf 3228023) (lf 100615985488019) (lf 100615985488019)) (node (lf 2056383) (lf 7527136352371890192400) (lf 2056383) (lf 2056383)) (node (lf 9076798002144061571270) (lf 1130533258238197772) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 16980549813) (lf 6789149499130388987926) (lf 16980549813) (lf 16980549813))) (node (node (lf 125906229502117) (lf 12214255651) (lf 125906229502117) (lf 125906229502117)) (node (lf 1630403) (lf 138550545711156) (lf 1630403) (lf 1630403)) (node (lf 16980353181) (lf 1130537658029604902) (lf 16980353181) (lf 16980353181)) (node (lf 2072701) (lf 1153040263003439142) (lf 2072701) (lf 2072701)))))))
set_option maxRecDepth 524288 in
private def p37326 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1f2c3d891551f9146de7ba8fbb03e21af410e8095009246d43eb8fc9236645528dacf4f1f3e3f3418682e517e946ce3d88584a3630ff421751afa35645aa8d6c439235703cc8d4c88111d522ce4598210a34f172c2e2857ea34b131c1358bd0a347011c099808ea343011c0998090a33f01142948139082605ec46d888f9316223a8cec31b0f39466e2e5857ea3230ff40299190a33312a427f51978dba1bea8cac1ad01b5464e09c817aa323137421645778aee17528c7c6190ba946363568724a3171ab421c51898f4219e28c3c06122d545de8bb8fcaa30b26344a2865e91c707c410e486190c2238a8c1c98b12f546064398088a2ff09047cf5177848245da8bec7dd1fa145b6030916d011145ee3e88fd0a2f30cd410e516f87fa45ba8bbcf9f22eb1f7c7e85111913222923cfc25b07191e6e88888dc8c9f1e7c327879aa2e700f48af516f80ae45ba8b8c6bd21a945be246842ea2db21dc46688f1223145ae1fb86b10ab610ea8b4c7550f39458e8b186cea2cf006401486990a7610ba459c933116545963f08fd091cf239c46d516388724586881894ea2bf0fd43438527082526460d79136886f0fdc21b458787fe12144c845858b0a170c2c3515d8a26160a8adc7590d3219e28acc5290825455e34c853b2211235e1fe88d6a2ab157461251538d62159c21d5151838644ba8a7c06f01290d1e362807308a10d161a28379068d4536031809b002d452e025914980e602528a3c8b1110326044405145803a00640c651438032063a448c96911210c462498098861b0c441b8830ca28306643fa8607079a207c82a81b8a27f186421f857ea12b01fc84a509f8c3e1ccc4124cab87be427a0cac39707220e4c6554191832a00940c845418f56150289ec6a50cfe1d54367894f131625ec3cc513b83de01441015139895213ea89bc13f02c944d634e820aa26714dc2ea40a381460362898c3d7067d44be09f818e91cf262c4738438a25b0584185512b81460452894c0a301b9087e363821ea24f0f4485248cb86da236446549a3864a268c461c9891185449613c828104aa036a891c1a10336036a890c5150ec9447e4748973931a25ca88ec1f304aa00d288dc0270cf1446635a843987ee10e288bc3f700d610ea4bbc96912ed44560f886c30cf1444e3618071043544464c688729173260445c49079266241a887c8e7131621c2886c47908be350a885c253054926562978995121b2624486510987fa123c4c8c04d085d1d7e33c87fb0ebe1752433c99110ce441e49b862ea20b0e5c401441187ea104221ac3f70869440e4c588e6a20317042e984e290071fcc40150ff96722cbc0bb8b268eb71fec3ad50fd87ea1a0423584108eb71d6c2ea40a784a6029c08a50fb8f0e204287cc13f02cd038e31183e11055037e06f801b01c543de2fa841709c543d63fc861b0f7220a2879c6db0ea543c61ea87f90f4220dc41450ed87421bdc4034813927a24fc46a45b38ff20f5430a883d10521afc1d585f110261b8c87344d38c2a43b2266c4cd0b66134a877c7f70bee1df440a50ed8ff220f41ea882a8adb15b443488a6a1d7065c317852b034d43a62fd8812a1cf1fdc40888130eb21a4c33c416982d200740b650e583de012c34d82fd0411026604c8019012d438e0378096a1c3015c2154859802e216442b50df8ff21e8441485c30ec94376318882121b7267449a4921801a000449050d987be20b286bc68f085143560f88333043915061ed88268a6b14d42a085d4a1a71af410e50d18752077a867c1e30be60772866c2d30719432e2fa84e6a1931e143f550c780ae05aa862c84d03c520b63fc882ca1870ff40f780590069430628985d4a17f1a5426c8428a17b17d42ea497984a609da445c98d1115258e4c5896290c321844bc50bb8d3a016421650899266238a457c1bf031a00ac08a486590ca22ba054c1a1015124862cb9089082524664b489209147246445150b98bde4282854d0a9114542de38f82aa90df228c43789350c6142d63fc821f0d861b1c41650b38d8e0872858c1f1043d42be0a1818ca15b04fc0c650ab82260aaa854c99f1269429e0af81590069429612982aaa14717d42a550a18952138a84fc7f90c3e1cfc415509d83e21b2410f509b91be21ee4c0887a911b25a4446495d9302257284cc7f71025425e4c688dca12b1b2410e5093926a244e4cf8912a123226449b508fa0b624da48cc99f131d245e49f891890d321a448b508d978a307c0e58baca1170e9c839508991ba263448f5087917e262444d48278ff2209a842c8dd131a2542841c3c107963342840c8bf1312265283fc253054d14e629c85d4a0fb21ac4cc507b81561bb4839507982c610942a95077933a263a83ac1f303ea0e32839c25304f941c63fb83b50e3620524a1c7f3128541be82f83e8a0db234444cc993113141ae46888bd932622f2834c40108061752833c1490ece1532832c2cb20c7094c1d6838ca0c3065c2f581a6a0bf416c46849438bd6201246bc699085d21b643688d690ab21544a1865ea0bb144c2a6505b9326264282cc8cf20af267c4515055934a22ae49f88aa933b267c4ce5053815609f2828c3ad04f1413e4ce899f119d21ae435889e8c6b065c2ef8395034d18ce0cc8609077e06e22d8c6350b6218ca826c6eb070e1752825c4af09f1) (ReplayFast.packedGroup 6 0x250e1d18942885b0ff4216442987fa10a2758c07b2165371e30f90d89b8b1b148bd499180f645c24c3c3db21e9038e3fc80e292f701fc84e492187fa42ea46ec5fb20e10a6e033806b1e390a061c0837b0681025e75882811f763f340338f25026223741408eb1053601bc04b86cd21c6248404748dd85023eec7e6806b1f16019c7928eb1053601bc04b88dd124a0ccc7cf48dd85023eec7e68eb1053601bc03388dd1e4924960f881910202085a490c04d0b4a125246ec1bf011e00740c74303860626422a2c1b10a8a43e2447c87d11b5215e0db80f6850345947c5809705363f447cf427b84f60dcc140465b8b7a13fa14dc29b23b10cb639b874c85373ac48f8807103e23dd404b91e91f9e1a9414d8fc9065a3f341ff86c9212a122410d83132386025404c8451050645bc7a78037009a011c08b85551e4a04e47d68f0101360fd4079887f110e26344668857130e196c8a6432d9d620a6c7e491f100e207c47ba806900c63eec79286c9091246f214dc0971eea223c0318f2523e23ac40f8807100d23eec364821b1b8e371484a832d06620a6c1c68313001a47a47e7855f22de114c24288dd1f5a3d3c3408921009214840b648dd812e1a947588453090a23747d6488fa3e23ac40f880711f9a1b2410d909506620cb418983ff23d23f3c7ba855f012e1a946e28dc7233e114c2428fad07ea1a048db8f4f0092023c4478f2523462494780838d0136010412c80350d9e04dc4bd488f9f9a0ffc75891f100e207c47ba809701f200d409b86cf111e05ea8f8d1651f150a862db836d054224ba8cfcfcd23e23ac40398097238602547a7804d1f5a0fd4340846f233d47c61ff91f11d6125ee4a8894f131a262c42b897b002e196e32d879ca3e315542af83471f9d47be04d80f2a3db1cdc3a85159808a45628f5c04d0929464634a9190a0cb0f5c832489f913e0db4150c93f1191087603881f122261b0c14e82a10439479e09f91e6a3d301c47e548b5919a22d27e6cfcd22cb08b404b4fcd9d623e2c03880971f7645947e484630d4e47647e58fcf22d623bc49989570d9e3f3404b51e7867a064a8f2c04923b5087610e91e3865a0e328f0c3f103c5477e25484e6a2cb45948ec51dd809a476e0388094a16707c419e90b2a3b3025c7cfc2431f3d223e447894ea3af172c2c4492585ee06bc0b681650a4204dc49251d58f3a191c36751d183e20cd43638218a39318848dcc4a909f105b617b81af02d93f2e0f88fca9217264c485515987ea1a048ac517d8eb617540a2851ea26705042ea45438a8644ca209c3f50825087e03d81f1067a087a8bac6a708713f460f891749f9b19fc7e687d51fa145e60858034a2eb0ccc84a4fcb8d8e45e2758cfcb1d61436639f90d89f97091404bcfcb22ea025a2bbc57b0aed13ce27985d4a2f70ffc03e857d08a12516392865f12ca26344a240979f3e025c8dc51558bea15322a9c7250caa1e72217c057085e10b42a18500812f3e7c8e4809708a601fc8be915522f63f348e88f4f061a0b948e58fcd1f923eb42938552a3a301fc8e150dd8c0e43728bdd17b1f95004e3558012a3933f2c7dd83f723a201748eb8eb100de01c47ba8f8b0d6a47547cf87e30f9a1f647e48fcf1f9a157418f91c8a3ab475c8ea8eb0a3931d543ce91c91305475e8e8801900523eec04b84531f96119422d8fc91f5a1f8c3e587d70d1e23142178f9f1f9e3f347a7830d0b3e0b941178bfb1f16159c03d8f74a3ab474403891b8a3a70f940ee495b931a256a8e8cfbb22fa025c7e484571f5a114c23291cb1d61140625485d489fb13f42e28500a2fb45f47e551cf8d0e14b43b851cd836e063a8e5c04d012947264b488ed0879471e079887d931621f24b3c98112cd47161358685098e465a8e1c0490129231634788c4a38304c404851bd843645be0828098918b14f48b74895933e23141b640138dba1e744be8987131a23344a288950cbe004c0bd517788a6025204bcfcb012e45d48bb51b5875a0c3a8bfc6130c8145de8aa8071237945568bf8eb09167190c21c40979f9645dc75891551166025a869c3f511b922ce08b848b0131025e8bb8eb11f9645548ba8fbb022e3e7c8698f75012e023c249849100923f247d68f4f236a3e2c35a806b03d2045c00d801d008e3c0408c8f25037e04540c6911905060c4c45988eea1a7045c0348097011e434c249849100923f247d68f4f0aba46da8dac3f703e21af410e8313067a3f3c358855b11b9434e189831921a545568bb8eb11f9645548ba848b012a01248bd91b4a37707c484a5147a28e03ca8d7c7b1068945568bb8eb11f9645d48aa50d39f1607c486951559f7645548dd86d5092612447e48fad235e46f68de8f8aa37f012404751bd84523e7a2a9cbf90a9f153c2dd8552a35f0fdc0f8821d06260cf47e786b10ab623747a78049011e086c14191a302623c0479280671247026c8d748dd8a5201142cb891f1246263449988dd130a104c323879ca3773eec8aa8f9f237646e47e48fbb03e21af410e8095067a01340248fcf1f5a3d3c2ad852918463094289854b0b7215fa8ddc3f70f961f5c7e78fcd0eaa025401b804d00923eb47a7868705ca14b420988610ee146e61148f8aa2ab1b6c8aa51b7827214a4492c17b0b2e22544668924a2ab3dd47cf8fbb236e3e2c18c8c05068a)) (q (ReplayFast.packedGroup 6 0x3cc44088eb087a159c3e78fe095af1aa435a8fbe93273e2422f8f8e93173c1422f8efe930303bc04b8073068e25a485d84510d42260403180950132013402381171b96435c04d89930532262c7f0846b1f6d264e7ee846b1f6526068e5918a8d67025c4c086b315ae3c9c8ad845d1e4526068ee89928d67025c077913523ea260484e80630132045c099915901361f34359845d1f1a3f5c35a828d0ace03cc8d4843c8d671f340318f89051a1acc7e2898b863e262a359c6b30f9a3f1289ac097226a47d64c991f3809a45227b7cf6f04523db28f8cf6d045a3de28f3c2cd028d47667ce84551f3546f60388092a36f41347d1822d1f0934362968d0ca33f3dcc22a8f7090b7220442d518b9ef211ac7b851878a96172c271517d9dee3de47b98f710d4e019c02088e7148945ee2ae855f1f8942fe48288de9327264c0398969217e3ebc2358fd2a2e33bdc2ae8f02a2cb151c46b515b80e625a28acceff08ba3c0a89ad135224211741148f8ca2a7188c0e351359f3a11747d0509d9eee11747b94dc3895a02a266ecdc11b8617520d2cf7908be3dca077c09700de453c00e8037009a011c0d29135031e06dc04c811701de45347788f21098233747588f2f213a3c9c3ee8f3099bb3c747c58cdd11d5453603390fb228e3ac435e821b050603dc43f8881212e23ac21c86430d623edc78484c10821451e0338ef91f0e438c04d80f1116321fc440909711d60cde459841081df026408b914f003a01bc0c781b7032644d40d289690092011c0268037012e3c8c77f8fab1e9a026c26081d101de1af410d8283066e103c46d887d01e90cde29085290b5e3ef2077cf231dfe026c1898f8922420194146833701de3f1444086b3116144d603781a512d2453c026809713261f7404b8fc71f7311547dc51219f1208a47ce51198fae1542874cf2308aa3c820d2c099022e025c8a7801d009a011c8748037034a3ca47788f2109822914889c8df19bb241428641a58132045c037914f003a064c0c781b719ba025c026804721d2012401b84fd131a444c75883330d86086c141907900ce069407b86a7110223ac21c5079a0f23e72889d0f500ce43ec77c8f871f1e026c522888f01e143ee0338f8b11d6220414680f6a1eb3efc1168f8899bb025c8a7801d009a011c874806f12de42ec0c7819307b2188427f82ad09523374876cf2921d708b478e4cdda1d6438c7c9829319b943ae116828d1f623c142608cdca1d301bc6e790d70aca046c04d845112de1a846e58065031e064c0db831301e2220414688b191620842871cef909823e1a870cf9b09823bea2b2c5651f7e11ac7d550d79e0a11ac77e50bf88ea11a47d850bb8d82114285acfa308be3e72859cf2908be3c8a6e7cf2908d63c826e5cf8f08d63e1a56bcf2708ea3ca2522c4c121f91d663f787590fd9159622f84551f6106961fb816f1e52372c6e78fe11e0a3d4403386b1013600fc21c88eb11e2220407980f1050e0a440db818f026e218c0f68ad70aca06e4452885d071e06940da8a44a13f1a54216509d8ab6309284ac5c30b9613ea83cc2431f7d26064c08fbd08be3f4a826c24304523e3a4cfc6c30435264e4c98fbd08aa3eba4c9c46908ba3eaa4c6c5b91299262e8a382109313184c89c498386260642446c88d002d260623a845d1f7d25be364845092d31aec228494d8b7a13ea4a5c5df21d52526834917c885f0ff4217492580f62492457c075115d251e0f890b4927f1ff4826493d80f6479a499c3fd22b524c61fb9152925f1fcc87645b38fee43ea269c5b309a520262fa9078834f065c0d341bb833206ea0fdc7f31011079e0f381fa8353065c0d441ab832e06aa206c3f50819103e1fa840e882b0fd420a41bd833206f20dcc199037108460f4821088770fdc21d481d8fea2072411c7f51045207e3fa881e900b1fcc402443d87ee10f2403c7f3100d20863fa882091b311bc8ac48ad91b222b2450c8d91141232649f88c8919b24fc49e4251919a0942431c8cd10c5221e466888690ef233443b48b7926622da42fc93310bd23be49988ee912724cc44948859266221247ec96f11f923ce4b788f2911325bc44448bf931222fa463c993118d21764c9885c91f7264c47d48f5933e23d2460c99f11810b264b482c8925b25a44c144a79302129a482c981120922ee4c688ba90f3263443c48539316214a32fc94d0cbd24ae4a5865e9253252432f4927928e197a2dbc9310b6d23e649585b691ef24b42db48f5924e16da464c92f0b6d231e49485b6894f23dc25348bb91ea129a45bc8f9094d0db6464836c90bb231c1b642c991760b22128c8b704a1005e42e801690b7216c00b485390a6005a42fc85f002d218e4318016a0e3019c8c54fcf80de468a1a3c3ff068d3f3623291869f9307bc89a4fbb83e2444a7d6c7fb22413e7e3fc909e9f1701ac88c4f758fee43a27a7c3fd21c13c961fe90be9e030ff486b4147833e051a3b2c7fb0ec909760f9825c904b1fe441248298ff220a2415c7f91055086e0f8821a843307c410c41b5833606d2105c1ef041508260f78208840b07bc102420783de081a10bc1f1042d10ae1fe842a88630ff421846eb8ffa1baa408c7f71021203e3fb880e901b1fdc406445187fe114216bc1f505ad147e201851e840707bc10141c7833a071a40ac7f71029) (q (ReplayFast.packedGroup 6 0x3bc07a829b04863e8207ac06500e21b2410d828301de1214229809701ea045c09986e91f623c1402084c10e6e190e7ee850d1206240484b89630822191432187248dd303bc229809704863e6c8708f7d1df51ace7b88efd00c647ba14ec29d071903d603291bb00e21b2410d83d701de12141ff8097237e1acc7d88f51024214a43748f511f6214a404b812100ca07c459b80f50f021dd4155885784b619e2374cf511f463f7c2a7830d0dd11ace032807104360194038828301de114c04b91a302421cdc1218fa721c21acc286485390fa22144a7896b10a515162e185cb09fd14e625484b1232903de2a28539129103d67d88f510a522cdc2a787810eea1ca488a400b81ee002c07a41918666085c0c8828310ad247e4b386288c9f17242e984fa8c530a4c39245478a8e10c2313c6270c52019c358916b0ab623ac476888112ce24b407b80f30f3a193c05086550eae0f3446389a1231a2082473c621038d1ace3518901120a258c4a986b28dd30b945b8425d8dd20296052825c90a7214c34088d98d9e090c35186a51f4e47a47f248539f661a8c359c7250c8a1b3a14dc29b1f7e124c7de429b8912122c7e94211868e130488941a591b24214367406581de019478e86b300ca025c42981271de23f3c78d8f1d01de084479186b50536114c2ae843b11da24b44738f290452069478f48e780ca43aa359cf2709261aca429c0651e3a025c07782111e46114c1168f2909223c847c588eb120a3cc428684bf0e8e3caa108c48b0d650196077845300ca019c10888531f1a124c2478f8f1f0e1a9c340916290a7025c108812100ca019c077845310a63db42ae843711d6241447384911f12247a77cc7850a91247e09090e30a19239e077845300ca025c10888531eda157403384371f1e3e643539103129e1b3c8db867f0faa3e52429c12108a601bc7e78ef90136214c248891f1f1d214e77c80671f0e438c0209147036e44bc7a3852910a6103c32988e6923f048403386a7087223ac8818881129e03cc7e182931f2222d67c987431f3108460328067012e03bc22986b51f1623ac4788881116a42742498121051a03cc07b8211123e026c7858f7721363c0a785c06500ce03bc22980971f1623c445a86b5051a084409088eb110203cc04d822901ee3dbc0bb831f167204cc7858efb0f923c227b7c06500ce03bc22980971f1623c445a86b5051a0484475888101e6000c48f909d092223a484b8f6f1ee2457c3ec8f7aa13b03bc2298065012e3e2c47888b511d6220435a806702420a3407980f70422247c116809b23e23c1484dc1771f1304cc59c491f923e03da032c0ef08a6025c0328f890242122c03984851f1e468c7c390e31df23df628690bf068d2de6342809b008209ac05b909b0821019604b80ef213a43d42488fab09263ef4090845300ca3bfc0998fcf16f10196146812100ca3df284ec453091601cc24291a3024208b414680651f623c147bec09b098203cc43e89010a193d2e0db89838c4a078248fc1b71306084248ed09700ce0fdc7a58efd0272026c86b8858916722cc2448f7c91673ef42428fae834b06943ec8f2c8b3301142948599123e247484b91031166104a7cec4a909c12de684e8f731f3a0c645bc87c51f8d2de61a2917b16f143a631281dea1af0d1c01f8f4aa16b01bc04750b38be2203284ecf731f8e2ce43e4917aa09b226431a4fc38cfa1b3a197c32f0325214e1fa811b0136130407888529f7323d444b485391b6103a078c87d10a603c409b91cc9f2f157459c4f7d891e3eaa7a6c31b0abe302a7a4c4a921ed372e2958b3695af1cdc3a7488f81e6223c2074a459ee63dc477b806701361304458c8b101e503be077807112de13f43618737043526062b389809327056c0a349819fc21f1c7f14347808229120d2c7cd1e5e0c7c8b440ef93020d1c8ad8f1d01de3c6c0d282291e3e3c8c61285670f9a3cba4c0c347034a03bc56b89811eda30942ae89931f19260607781a50132045c56b8dcb21f63e2c47888b5184a1ad403381771301373e34384129b973e2c475888100ce026408b828d01e6026c0998ef695af0d1c8ad91210fbe3f1a4c9c7dd1f310d1e1a390ec8d6708b47944347834a03bc1a391f10132045c87a91b7184a159c2ae89930d663e324c9cc2500c62b5c7c590fb11e205dc45a8981851a0842359c7cf1f2d0d1e0d280ef00e60d1c85d91f1184a46dc4c08993045a1aca4c9cfd30abe3f824c0c7e10ea11ace7c6855f1f2d159631083d9038d069604b81a50aca3c74038896f239643a22b2c1a50d66025c2b287e3034a08a478f4565a16647cc6e741a58d6603bc04b81a500e225bc2b2809523861f5c01b804d008e467c3ee87e3061a47647dc80631dfe3d347e18fab013604e4172852d07ea3d222b2c1a500e225bc04b91cb0ac9069635981a50fc6025c3598981034a03bc04c87dd02663df44c9845507ee018c6e58f851f0e3be48ab868f118a026c7ca91091e8e0c342908139007e0b947a4c15513f222326e5c0970d6626040d280ef0132045c3ee81331efa264c6e5822923b1372e1fb88c503d2018c14682291df63d2404d8139007e216e42d80f293271f747e3498b809a1a3c216443d8e6e13f20d2c9810d6603bc04b81a500c6264c56b8099022e413485a8133131643d404d828d045a) (ReplayFast.packedGroup 6 0x427a78dc16f0f1a0d0a78cc691040922a644488a89e171a44784c04b040d3c1e245915a9e0b1a3c21742a18a220a82078c07701e1373e2968dce80cb01dc0324f0380a2081a2b8c69d0ae12dc602a8b708ebb1d7416b44e58d3a01642724eff80f6435277ec0550d360c141044ef7922a15a277ac05308553bc634e80590861372e46883e88ae301648d8456f8ae215bc2ea4d8580ae45926c1c4cf1acf23f447b4d638d1e24f2279c4ef09e52e26482887496e31a44522c2fb0411271622d8438930312ac375495585960d0a4a4c09b053203ca49ec483085924b6364821a8d5b1ab40308039024a10e48878088924701c48d1491d8262026248cc127042122ce096809091631a6c104488f85960f5c1a146b38b72160a325c3ad20e5191e067816c8c8b012c8bb44eb809601c427546438f0a3eb2313c691040d1666289918e8b2f17d48ef45958a52104a2a9c55d08ba10ea275c6bd0d221396471821b0412419410344938d3a0822181cb3105ef0ac459442a386f609f214ec69d040d08760258202835f18648cc41918096023a0bec12d011d05b627285bd09d504de3648105043503de389874c81eb428425485b909f103c615186c321610196151899e801f0f641a1400b801e045c005806500e2025c0478047024e3bc2077c7730cf1003e005806501de114c07a8f2301e23c6c034800f1e4e157407b91e91e5e24c44768891123213f46c28d8300e21b0c10e88e30626464c78c804905ee0fbc0b681af0a4205942ca81370c4a05f40db81e081ef002c07a84fd1e3e090c79487451e61003e00580ef091e3c842498f29012e0194229800e81e3002c07a8f231b0a360c032807101de114c04b8eb123463cbc77886b101e23c9c2ad81910d7a12444c8821b11c63c8418983d70672010459c808d0aa63cb48698f1901ee0c0c14e45538eaa457c3ce892d11c10646005806501ea01c427e8f290d86238c19982431e3d03c62298493091e03c207ac00b00ca03bc229809709161214078cf291e42003e03891a304223bc2005c09702420194078807123461af410d828301de1244245849308a6025c0c88067001603d40078f030136130402088b0801f01c435e821b0506468c07a806711c60c4c2a991711dee10dc47588ed11022244079800f02f5154e033809b008203cc52288810aba23ac21b40f580ce03d435991a9086d002e0c88067012e0194078807123461af4471831304360a0c07784910926114c758800b1e063f5c04d86b12359002e03385970aa644bc0db800b229a220402088eb22d63c222a9c0670aa6358c6b38ef51e12189c2cc455380ce026c02080f30aa6220429488eb22d63d4a2cbc0671dfa248c7db40f780e207c402491bf027e4544897819d03920aac89b8373071209641848035080203da0c8c06501e203bc248848b1f5601c48d18eff012e130422984fd16f21d047e040f59f5e15747b840f180ca01c40778453012e03d4219806701e247a48d181911fc23c14358811b013610e4475888101e60a0c7dd84fc8323025c090809701ea019c07784530d4e10e4881894f11d6259c44088e901e2019403891a3086606442cb848f22fa1b3c353807123461914325867f0d0218a47da8dbf1b7a24747d9821d009214fc0b64597812e019c22986a7087223ac4828071234610cc24a850d0966013403386a70872440c4a788ed125a23ac4b3888123d201c436786450c8e19ec31484310a42165c3618fbb11c60a0c18980f301363c248b8879c8b2f019c21c88ed12323f947ea855b0b2d029613886e70149154e04d84c1111d03c604b80ef08a6019403880f50aa6123c32181211f62019c29c8f05008e04cc21980f109f922161e783f28a730104260833681e3025c0908fb100ce10cc229898d01e214e47a88045066e12fc7ed87431fc5220e31788c7126d0cde28689031202425c88183368a73221429c863709f503c604b81211f62019c1fb8f052142026c02084c1138a2e242868981120203c47bc464380ce1a9c21c9103129e1b3c34082431f35154e04b812101ea019c032807101de114c4418fd30aa604cc782809b0c863f74361821b11c60a0c079888111d610dc8b5855d1fc20cf47bc464380ce41c414991aa8aa7220c07a843301de125403285531fa63e5c7bc86c30866263484a87291fa622cc3218fe091b304fc86348b39fa607c4499893d1fbe15346e58f508aa7154c07a488381ea10cc077849500ce019403884530d4e10e447588810aa61b0c441813304360a0c079809b04863bea441c065009a01c404746438ab62ce22a9c43309f90a6e363821a81eb019403880ef08a6025c07a858b091222cc14d91a31dfe046c10840f581ea154c7df86431f79214e367879d125a2552321c06500e2468c77f809b012e0484077845309fa47a47e286a500e21b0c7dd88e305060c4c1998f7300c645ec079888310fa24b44a791d48aa703bc04b806501ea01c48d181210d923f4410d82831292019403886c9043646ec1898fd101de121422987370506025c03891a30242154c7d88f050082190a2a9c071234647a442986b30d0223644a8894f212e258c8c183471dee3c24783855f0d4a154a4a4c8b305363c0c7bb809b068e018c8e388da8c873c14260864281eb03d483c4885835a14e40ef862109f51ba64d0882081eb)))) (q (q (ReplayFast.packedGroup 6 0x35e46b686910d7a3f2c20a44058b82174c90285c90b9e24fc1c3837d1bae0a9c0f38237048a090420284e905560dd413e8123241a09ac0828b5890cb257c8448410882b19e49008764880b007c01083830b9e01646e688651b71079e1c3837d1bae0a9c2e085c90ba6173c49f9205003e00841c181e7082a10147438239046a353469c88658d7a1a3c7e586790fb21d9220ac1e71a4e09ac1ba838704fa0df46eb82ab0ba617042748d3d098e04149108b5883cf0e1c1be8dd7055604c4902804b240617042e9804d09d20dd41c3827d06fa375c1538d81033617242e781e71d0e35bc11c82351c5238148f48991062238dc6d58e250b06157c62c8cb901622d6a0f3c38706fa375c902804b240617042e9804d09d201241538283006e0dd413e81e71aca131c90d8b5883cf08d490686850dba066c62b86fb12b2257c4b0896321122194392841503ce1a84355815311c6366c19a8da29b03174c2e08d811aaa09ac02691a4a443349c0938d44a437049c04b4e879d0e01640268d309d0f34f40258dbc9bf704a40918d749baf3a1c6eb8dfb06ea0e1c13e921aa43f18248be521ba406174c2e084e7012e48662618bd09baf375c743920b046e08e410d86bd1a9937ee6eb8e871aca08dc6934dd79d0e375c6b28239044235e490e8d689baf17042e99205009a13a41ba838704fa3a1c6eb9203009a37ec6de84c7194a0a3c90d8db49bf7013411c822117a2131c714921d1bc9375e6eb8239044237ea8d2c4e91c62131c5e84e8786ea0e1c13e85d3033e17040d090c309d2486471891a51b0137ee6fd8e87243b1af410d52198b82174c0d0819f218613a4902804b006e0dd41c3827d2432349c1158d6904361af41228d78a43309ac90c84c70d0a4714652895f051e4224208921b1a6a11b46f5521b84361af43a652199a7a08ac6f2821b0d7a0914714521788f2388290ac3ff0a05480e90a92031af94856133826b1ba5484e2e4920f87fe13ea903c19f0342484a902d20706ea0e1c13e92050ba61704273920f1ad208841168d650c4e35e2907c19f034209ac907920d0986430c6f58221012d484e10381ef0cca00d2908c3bf07d1483e0cf81a115122a2c01a520da41a130c25f8d6ea41b35d42638e20a417482c11082371a69482e6da822b1a6148269048239045a36d2904cdcd044237ca903c375070e09f4902819f034237dc903803503de08846e9520786ea0e1c13e8d7d0ba617041fe84e91c5a48249038dd2a413199410352058ba6067c2e081a103e200d41fe866509d248146be9209040e374a904c3fd1c5a481e1338a8b098239a2902c5c10ba60ff427492050b82174c1fe84e904d22a2c9038d6f097e35d2903c3fd240d481633283fd240a09ac5459207898e130c7105205840e3592901c2691ac916ce2fb83b10b65480617e8204a3ff02d40d446ff8dfe1c2c33c51fd8d2a1a4c2a451fb8bba41bc403509b907e426a8fcc61d0f6206242c151f7907e0edc2ff915921321dcc8e6443d887e044c21e51f587760c841f488d39186234a8f9c1f303e20a928f8c1630f0a153a8f7c181030e00d28eec6070fea065c2ef88c6a3b3096415551d587fa100427051cd8e121bf433c51c78c0a181c68451ab8bbe458a8d4c5df22c6467e848862ea32b177c8b1918fa12218c2369c6d3088a12526c2c6991b0a46c48c6c0d30369462e2e585c50b0545f60dd917ba15218ba8bbc99d20ae0f3487081bb0e3e039428151718c32475c28151698a26186421f859d227e16048b2c78d02de45028b1c39f015e06a264bc6070c12325a8afd0231dc6116c81a515b81fe112c27e5159876e20428abc5ff21350ab63d4861b10510aa6156837b0551454608287370555453641987a91f3d371e3d48dc6a28f01e4228492f8bb618ac49751358e1e1382898c83922431cd41ef882a85d317c4174510f8d8e086287dc44b227143d61d59098837b183c1e68797037943b603b8216a1d746ec27e50e39b8a25bc1a050e1879a183c41050d7896202a286ac697040d3dee0a48f7aa13b0e7c0d5876d1142266c84e42e990924262130c26105d106f60bb882320aa06f285bc0e5216d434e34b8204a17f1eac4144d178fea1fcc68b509d8dee179c0fd509b876e4262840c5e7125d3d4e3b68f52a0f320cc39a8540a05b1cdc08284fe9fcb05242984fe190823f7e3bf88109fbb1c7c4104fdb896203ec0544fd7842644c27eac70d0e0219e27e7c3c1103d3f161ce876d10093e461da8f909f7b031c7de4fc184a604147dfc73f07be0aaa7dec0bb00693eee25088f49f6f0b2c1854fb58b8a139a7d9c69523613ec63c6816f06893ebe2a685cb09cd3eae2f888109ea70e747a988049f4f230c4534f918be23e427d0c6c304313e6e39a83df054e01dc1554f97933a20827cac2d11f27145c0a34911914224427c8c8451eed3e2e34b82089f130e8c2f586ed100d3e1e28985809efb112433c4f7b8ece0c2a7bcc14906193dde38890988c572664466862a9ee71c4c067827c991b0f2c1e68c8c9ee30f3440f8f6fa0aa06ea7b6c0ab0dda09f27a9d08105d93d461878f47870209e2798c8c913493cbe203858f20593cb61e882aa9e571e5c40f4f239e46132a0d5c3990bc202d40a981aa9e5304041554f278d7a0862791c8fd1139245e48b89a49e431a6c1024f1f80ae) (ReplayFast.packedGroup 6 0xa435b8d6c840b002c02e8d2900ee084469a405d801608146a0807f1a6a0174108c22d1a99017600582051a8201fc03e837d01ca0e1c1528d35051a22340f48d2f1a4e026c02e801906ea103c345821104ee1e6c104488d9a6a08a469c479b85b217042e787e316e20bf46a48d2d0a9a35642958139007e2a7c287c88d02a9103e00582051a8201fc1c3801906ea0b0e13e82118c4e482a102c0e50409082e0cd819d03bd00de3d4857e8017079c01b800b04161d04732420b881e2d6400580370d86079c471820b0d2e012c104824306ae382a105c4150017103c5ac81f11aaa31b4644800b08be11ac70e400b991231b45ac80370d86086c1418b89024e1c7c20781f11aaa08340058e1d0f361a9c0338c58801706840cf8b5903e2084401a8665191231b401b86c304360a0c47180651712049c20781e706ea066c2e4837d0b9e0674260834711be1d0c11c88b9120a143c31281e107ca0fcc1618fcb1dfe0d5412f85890416002a108cc6d03ce2d6420781f11aaa00dc3a08b89024e0842644cc6d03ce2d6420781f11aaa00dc3a08b89024e067c0d083ff006a012c64482118422012c66e4c8988d63372636c1e716b2174c2e0840f03e2355427180370e8201945c48387033e0dd40d08e290982193c1ff8035009609dc6e6826717a12e2601b81e717121d046bc4b8996b200dc032840f03e2174c0cf85c903422e24025920f00692e2611c8d64806f2e242078b5903e2067c0d080371cca32241ff80350096105611c8096806f103c5ac81f10ba6067c2e481a1006e012c6364037881e2d645c480370ba617040f88d5509c60e1c1ba837d04ee322449682ab1ade3374082841499bb38a411c8dbc98db00d448cc3ff09f100de12f8919006e35a248cc04b240d00de0f88d5518da00dc2358d7904ce373201bc1f11aaa31b40cf81a1123233741ff8035006e35bc09382670982373488990fc9adf359411c8d789713174c2078b59070e17241be86bd04360aac5c484f89ad335d4133809698db31b46b74b89891645ba5acc40f070e0df40d0819d171235a41538b589ad32e240d0819d1ad21cdc08a4d69971204c42074cdd8ba617242e085cf1ae6099c66e4d55833e06841fe804d00692e265c481e70ba61724904874109fd33d6417881099c71cdc1534c6d84ce36f2102c5d3086608125c4c40f0ba6067c2e481a103de012c01a83ff09f6103c0988190923310cc644440f9712174c2e484f903ce24645c48741081d2b3638f84f88f3738c46c380651bc9103e2e9819f033617040d08d791a9a399472580391bf611841fb806119c61e6c1338dcd03de430c27184991c5231b45668ad1015a00d402a8d9f2302425c42c814d081d1e6e6bc8d4d1cca392c6fd8ce300c2118401c85d3033e066c2e081a1046e37340f790c309c612647148c6d19662b4401a805503fa367c67a815301121e6c2074ce3833e06842608d551c512e2648c819f0342338c6a68b891aab430c65ec2371b992e2648c8ce31cca35346fd8d790342067c1ff8cbd03e200d401b8e2908da13046aa8b891b6135567e88cba99c732f42e485cf19c63f443f18fcb0b06351636d89689713017c2868b890111338e0f38ce30e8e090470c4ce399c6079a69ec60f1ee1338e3a38d5c997b35a469a8d451a4e32f435d81e707fe174c1c3819f06fa17042e781a10452482c69c81ef21862dc43f184e31a7a34b42a58d49098214a46b682a71aaa0a3c6714d6d8d160e0c2e786e30cf21f643e687649ad332f42e9819f0b82173c0d0822b0482482c6b48deb1bc2430c5b887e309c637942a58d971bde13042948c2c997b24646a6822b1be532ee1208e0e997308dc1208db8996f0d5c1854c59813646b248cc919033e068462c90c3196e11cc90b4cb79a8a11ac69e4c59848a315a48cc24518b234f469389191a8932262e985c909f131660cf81a12186315e11c8d3096f3015c89b4b5b8dc6445224dc3fd07fe126a5acc1310229258e0fe827692bf1adc35d84f892b319a438e4415824e13045ac42058b9213ea0f3c1e7240a08146a8804b06ea0e1c13e84151c5a35f49018e690b82174c27484c117a108160f38375070e09f410282451d05081611b8dd30d2208ac12082051bee384c35e835711c5105602c804d1ba608dc6a841e7a40a0dd41c3827d03ce25641ba838704fa48140f3895f0829258604d8119016d257e1358375070e09f42e985c109ce48646a24959882a174c2e0804d09d201341358958882b174c2e08d27009a012c274920312b1079e20a81e7048a35e435b8d7906ea0e1c13e822b046e09046b48d651ada238c34883570409105620a896312c2174c2e084e7082a048c135808303ce48141ba838704fa2d6409a895f04d6020c5bc8cb316b613d424c4b7988f213d47254b5b80b213d411b8dc092c3174c2e084e7082a048c135808303ce48141ba838704fa066c0ce843312c6315c6448b59026a03944b0846119661d4c24c841f093a18fc65b858b19761794304917d07920f3465287351979258e2618961848a399220ac2370829257e27a8e42882b079c1358375070e09f42e9819f0b82068420a90c309d225669068bd0882b1d146ee4405898e2de20f3d205003e00841ba838704fa174c2e4837d0b82173c49f8dd7054e079c11b8245048210141c185cf1aca)) (q (ReplayFast.packedGroup 6 0x393e2d58e4e9f930eec8374fc590da0fa27bdc94302921d9c2a74f718c1a06ea7a3c89918ad3cd61d980d704f93cae20b8f9c9d4705dc30681b89d3b172c2704e87875a058406b81b49d0716ac0b08e4e9cf317ac8b14e69853a081c025849e9ccb106434f4e4f882e153a725c6791c8608541a04e47870209fa721c7a50f5e19e271bc7290e5e19e2007c2cb001d38c630c84fe9c5b0eb40ff8e2984a609e2712c43f0b091cae39587310cf114e622a85389c3b1fd486e4dcd8bf237322a3c6131ab9010e02185469c270e5c8fd4cb78f0a32da6c2c6991b0935ce2fc8d72927b1a8c7e146ad991224f2202c1190809165623086ac8aa701a42a9413780fe04da022c0450b290cbe0a1832e859307b4164425183d60942253c3f9094d22ee1fc88ba916f0fe445b4dd7873e375a6d5c60f1b55367e1e38d9e9c1f184c8cc4e0b8c2635926a4c3b11a9134d61d18d348f4f187c3d34e058bde477a700c5ff213537ee2f18fc49bef11c48b94dcf808a373a6f9c691041124c603489309afb18846be45018d321402644c3ff19110a7602c829c85d30eac1744def8bfe45624c5c491131525be03f896e9bd701647e44de5879a415c4ce860f1b5606e43c6816f0b05375e2f491fe9ba724848c882769b9b34b434b82091b83057c0da4cb78596058465b4dbd8c1e263c82b899d037636c614990e09b570f3440f4da3874617ac44c905b034e3dec4a14d9f8c163caa6c7c7a50f5e1bfa6c5c61507b620a26c2c4290bfa36126c3c5e522c536063079057133a06e418d881e98af17a462b4d7d87ba044c0e34d798c0e18ba6b9c1610f0a15326b7c3ad0336032c83285bf036935b630285df0c5d35a639a883301c515960c485649acb17bc320456d8ada06e26aec4ff0b7a1902287c09b007e143a6acc4a90bf61c6c2734d558c5e354686d881e9a9b188c1f088289a931dfc4074d418e66038a69cc3ad1e8e0c2269ac5eb03511e9e39d87a7104934c60d48d2f9142266c40349c5938a13fa693c0570a863eca65ec71b1ee932ee39c8678997318940f14c6d90de06ea62bc0b103512716895807909f12586376874e904f0f7c39a882692bf1ddc33c48f78f4e462226cc3e10c46038c414872d231113560ab911c86cb0f848a9432989aa13642ea432786520d94193436186c60d8447b45478a560b9c0aa450180ae151a245cf070c32122c3478587131617d42898500927b1a3c241893d00fe46c44b488b98bea12a42cc487f80e21b1c272487990f209141158f3490f33a741168ea28423067c0d0821090eb1df4408485990b2391c72184691c39216642c8e2508ba388242cc45708aa3982329c0730121173e03684fa8b931c4c06d440f8052446a10ccb2d02a62c92108c1ef00a200d2102d08f100d01860f3805d840a017420782111a5a002c03f820500ba0844696800b081e01dc0304211848a32f2030c05d0ba61724030850280bb0814693805d1a9a34b462b40618dc608141c185cf081e1b0c1088eff048a08dc7258d8b1b6237341fb8061023a1a5c696800b1af200a400c803901364454104820705f60bf412f8d9f0eca04e48e8828301e621fc440887910b223ac43a89610ca6271404484b31c52114c4904211848a32ea102cd270ba6172465c8d2d001601741088c6d040908463e682191a4e32e4696805d001601ec1028211001601f42e985c900ea140a10cc5d30b92257c65c8d2d0016006434582091a4e017469787df04220d5c45c838706fa01dc15582189a5f1a2c65c8d2d0016006410480291a4e01740f7838706fa0e0c2e78343040a01dc10c82ab0dc619e43bb8764840b08ac1024d2d80a234b265ccd27197234c411a8d390fbe357265cc23719721f7c6ee486190c2473a696c69704ea081a693cd270032011c0054d2982ce0c3a693cd27011e04cc0054d278ba61724161c06d0585079e0f38e6886230e1c1ba819b0342036c06f805104f1079e69381e71afa0c441c3837504f204cc5b84d279aa20c4411b8dd29913067c0d081f100fe00d262cc27916e3174c0cd85c10342037c06c805309c10c460f38d7d0ba6067c2e081a103de01445b88df70622316486180351c5a13841ff91231c9e045c644812d1aa200f48b64c8983ce35f40d080510ba6067c62c81ef242600d262ccc890ba6172427d806d18b1337607284fa991301cc62ccd5116e23162188c1e71afa01442298c890622354423c846d08ee3a0c7168e79118a459c348837507061f8c18582088623322422981e71afa01440398e4f08be115422e8e831c5a39e4313898b019e0c42644c1e71afa01440f7819f0342430c01a83ff1c5a11547274b718ba617245b88c6d80ee31b25b8c1e71afa01440f785d3033e17240d0803507fe13ec0f38d7d034201442e085d3033e430c270812f2245079e05581e71b1e32245b8822b1aa132266fb807700152dc60f38d8f01562dc20f3cc891aa203942e980ab0b9213ec03981e6991303942e980ab0b9231640058c6d80fe13ea62cc22b1bed2e2630781ba96e301b40f34b598d8a114254fc6cf210a0d1a496c5eb0746201a45cc22b1c01223682c83e88f3701fc496440f845609146f942c380e613ea102c2411bc10176005801900ba34a403b820506ea0e1c161820500160174694807900ee34d42e985c9045234e427c8211804e) (q (ReplayFast.packedGroup 6 0x4aaa578caf115ea00d29acc78522594d3e3c285f9269d3c0e9ab8f03060d3c6e30783cd20ae267478d50bf87b642fa9abc3070d360c2a9aac78d0b114d4e1ec8340a6a301f40c95325895213fc3949324a68f1bb48ef51ffa3fe4d1c66b534f82c24cf21b6c8ab06d94d36132885ca6970c2434b9218a6930fcc1e981dea68b17ec9a2534785720acc65753458e1e20529a1c6ed0b2d4d0603a818ca67f056c914436b87862674460836b11294cf62cf905ca677014c05153398db61fba895d12b0032028a99bd05f12854cd62fa84e0a6671e0c3bb8e36a6631d9c91e532f8c424662996c44909f14cae1ea924aa65321ac4d2523da47a39e2993c3d510760fca975c8a125d54c861ea9320847b3ae4756823d1d814c9627f872f0cf21bfc34c84e0a64717342df854aa64320ec925531f912e0f2c82b9180a63b41b41f451538a2215b6306856c8387070c0c2817f22a54c6e036807105494c661d6827b060a06d298bc7f71a9a038c31186bf24f94c5613a81b4a6271fdc1d690db04f2170417e8814a54f42d4953808ea5d30eb417892e8a62310c4778805304ed4c3e1e8930ea55b0eb40fe92aca57f0eb40fe92bea61f211c1f9530d8e22455a3d9c61f105620a439c87b2a5af211c388874aa5534aa496b83d107ba4aca985c0bf01514c261d18c56a60f0904122822b1fd94c161148ebaa6071c7c87053018746418297fc44109f94bf6389874ea5f714643d187771b9d4be67ea92f7a42e19e297ac4a925a949ae1e6860f24d64382954d2a906b60eb4979c84d07e54bc622c8ed8a0ab0f3482a52ef85960cfa976c5bb03694b0e05592c29a630e8c2f58d30a5d7266c0fd52e984de0e32973c98f25cb26746cf52e3808e023a970d22911cd4b7e69d82431a9d4b762dc85bd0a054b6e3a284fca5b312a428140a7814e44ac13e52d7856e2faa96ac43f25a7186427c5299a5323b0a900c61924013a1e2fc8e86a5a30e342e880a8a59f26846cf52cd80da023c00d8114a597147c2ea4cbb8c3e1e9c65d882aa59318341e68d9f02ee49aa963c2f307194b167f98ec304763e62961c86b1a694b061d681fd02ba0c1a954d2a918354afe0238276a0ab094c152907f01ca1c7c82a8b88a57b085415352bb80e2238a95ccfa70655415682a90e0a5530f9495452b78f56353295ac52720094ace08b81e2a563451485a52af84a642aa716c70d1c594aa608b92a904a6078c855c3dd21554ab60688276a5571ec40c48342a5530ae45f550858bf24212953c06d11cd4a6e7d0929aa54b179c2618806a3a347447d0897b042e43b4951c07b22e14a8606b9226a53f42542c0529da21e25ec10b807b0b094a6e4bd90ed09f94a6675b82271ddd4a5e1f092959066492a949c11703c94a16165925d20ca1fec94247b782921eda7d7c5f51f5d4a461a88c0c81e3188c1f080f0a51f0e04187528d872e2012945c7b910594a263bf9287907e37ba855c737215549d6388883f1a91207638f927486d70dac40e5285859641941eb87fd1c95493630c896e92bf49344af830c9c8f0eb47238306a5071b6c24e52818e2609ea26cc0e30e4e1362900d2010b0149fe21f8496a4fb41a48734947815606a2078c94701e24222925c733249549ee30f9198a4f31c3c7ba5277872a315a93ac0e5233149ce7e289a6a4e310fc27e526fa3761612936c507080e1332935d05503713c6e6d58f1b0371499e310873724cd49a62dd85cb09d1499e0899198a4cb07d490946c784a60f7c39a882716e21b1c83f52638e6a038a930c21520fd495e1e09256a16f438485b8b889f6b16e47da525f8ffa095c1c6525d875a07fc3c18308a4b71c7c07281aea303183c8c052598e3e1d3292bc98f133649566c08fc4a4a710fc24e52518f564892902c0d72409493e3bb830aa49b07fc3c1830ca497187c415454190661502914c10f245149262f58806a48f0b1444a436b86d60a541915245879206ea8bcc11122f1490e0cf82cd20c549062f583a3247a069a91fc7830fd5041e0868106a31b05748c6523da0fa250a91dc7130e9148e63b38804a46f1d544305235883205b2919c5f920d148c603d821aa45f055c0ae8034a45b0f6c16586db1066437c2a087ab2412261c393872d1a9a0d041a1840f222a00cc0c750fd8bea43f2896c3af225948ae0b081e4a453042401a4947843e251c03b83649c4b169471240f181e2251c03d81c6a44f17f48ef52258c3e20a2911c38106e60e1c42b5221987e05dc5e0521b87020dcc1844107820e00d290ac4012429373e167876490c321846e7521986120c2c02a8206a1bf0b3c3bb90dea42f12bc3755213859a00d2904c7830fcd481e2fa84171d3a1522697c3a10bd634bc73c52058bfa06d2901cd2d061d1ede3b3830e8f671edc3d952018b9613e25b8c2a7239e0aaa2e9c5c10ba62dc42734857a0ea215c1c64e659cca19e28ffc2b9057e329a8fdc0510145473e03b88e2a35b1b6c4198750a34b0b3c1c6518987fa0ffc24a4907920e25aa8c0c0e9037545ce20e87890d3d45be167830ea2db391c1875159871a41d412b86789233100448c50db875a436a8a9d069223944de0298430a24700ac0c9511b80e2085a87ec41709c143760fe827aa1b709e484dc2f10719422631183e1105942160b081b48f671ecc33c4f2b8bea3caa82cc8331955) (ReplayFast.packedGroup 6 0x24e039804b0125091e85481b8847f18248bd81b8847b0bd484d423b8c0a18ba119c23b048e08cc113823f0479091e11d8247046208f2119ceaf04663e1211dceb51f1e088c11d823c9f1f3fb41128ec69d6b3e8c7c7822f1d694a3e9479455044e08fc75f54559d6608cc7c6528f9fa63bac1128ffca2db0eb4029805722d94496228866b0a3d013e892827b04f2013c94754539de20c3aa28c07500ee4bbaa27c4950d2a1c72a26c62503c9326e2ee85db193550de2ee928ca85b50dca16544b92420bf42a74d058bba176c682542ba0b650aa909d07524260e32a24c8cd0c61511e08e81211dc1511638992a0a887487c8be83c9078a3322a1cc2af19b242046694c8ba872321664582af1909510682d9080a87f18241df8c6ca01f0f2490f4feb9fd60a3c8074d1b8bba176c2ec8d1aa87b032c0f1543b836a00d42dd8146a87345f4641c2b50576320a8bec609077e45f27c9c1bf24520b347c95437a8660ad459554358b7a13e2a19c2b9057e2f1aa18c50b0a123082a17c6050ad1448e0119122a85b2f345f082b3166150ae5e68c1d2102305285bc99d20ae094c1eb90b6a8534ebc8888ea2a7471dd49d154018952033c86553d78bee4f5a130c19702a609849d750d3853a434c89d816c8e7b085439e82a8a4930e8c44c905b1a6a49240559400a68341dc403527d833649f2910d221181949f62ff927c8677500ca148678805700ac9a040e387c2066c3fc83b720ea038a0a1c33b028500ae0158025022950a6207802f02291d8627a849485af1c5c3bd880e8287050c3b082d6a84f0b1c192c3c5064931360cb8199189950962dd913e934705dc4d15205876648126e0c5f9076603446e054238e3e4da61e39368a3030f2c8c054218c3a45729dfc3d7277d3c8679090d3101d507e3d8818ea7c70f3c9f153e587564f92a0ec2c705d9506e1d58874a833044c0f1541780aa09daa0ac11707ca078aa09c1891af902060c3844b010150461cb8806a8131e8ca04540f8a321752a06c7a30a3215faa05c7a30f5a3f52a04c7ad0dfd0c8614283208ebf1b143af540784960e6442e4f358e263cd2a02c39d03f54f961e793e4997b03440da48d3876a32f2191c2c707764eac4698322a7630ed41c65061a7624182176c39b05da4ebaa01c02d004e04529f0c7a927c15006376827a8ec71d8c28d82d6a7ff0d349d553bd87a20e9c9de53fd8e2220fc3a542eb858e0baa9fdc3c124e5147628e8764a7f31f1c9fc51f5858e47d29fcc7d30ec94fde9f38820a3e70f7408991f2a7eb04747744f2f8f2e3cba8fac34d23e94fce3fd82d507194fc682b899d216d4da63059368a7df1bb43b381faa74f41844a18149274d4fb644c93aea7d74ebc83e8dfaa7d31c4c3a953e7874626844d38fc5a6863f129f2c84327c70d641f948758bee21d2176c15305d94f862cf915ca7bf263c44b839b20c20b7c4a1436b86d6263a945c31f1b553dd6387880c8e2b17ec38a877b10191c0e1ed928a81df17ec7ba88110e061c5407753dd8d7619e29edc5fb0e1e477a9ecc5110a614f5e3be880ca7ab20c46a053d387b61eac41b8828a74f1d9c99e525187b6494295bc833256d4d0e1d193a6917f02ac9a14261912e226c44a88bf04c14f462d587ee93470f1c3cb89a31b3d4f3e41d9262a79b084c152433986720a929e5c25320e64f2613c93c780a237ca9e2c2d327871dd47d653c1907632aa9dfd057133a3c6c1c090b6a77b094c83d89a1114a42da9ddc6ed0ea54ee6376816ca76f428c2e590f6a76b061487153b3a0c23ea49d8c2e712851e063c087eea75f0e6c2f28153034d3d4e2f581531ea54eb646893ab87760fa283dc3a30bd6226482d907aa16f0f3485b4ea3878a3a8a83dcd3520f6201a03dc3dd00f54ea644c81a68927016424953a79132416c8308fa785ca250a192c1770c1a0c947d381b8a74b092444a508787a20fca176d08705d94e8e3c08678a5d717ac1d192eb1a694e8613e827911630144458539f805a007c06d539d809e0c3a9cdc051009e0c1a9ccc83124c54e5e8888dd6a72b1eb422486caa40706b49015393a1f24daa9c8c30b00aa0c229c7c1ad1a5a0c32781c1ad1e054e36017802101b136061e38d81112d4e2e30783cd03714e261e68d8097130f345c453878bea13a42e58550a70b1cdc8cc538389521cfc27f5291a522306a7bcc7671ef14e0621f929f8c324a7a9bcc11326f14dfe089937d8e6e43aa9bdc71f01ca0aa29bcc737055143ae87582a8a147105c8514fd7830a3f5a9bbc15d040308041865273a4e620829bac6d10ea14dce12c90d6a6e307cc0f882a68cb716e432d5361a2f24d829b7c4af0b314db61d7908502c23c0a7b7d0e1079a183c7b752a9a5520af45eb536b860e4d5c10353698f2e208a9b3c2cb0f061ddc725479f8ffa1e7a9b2c5130b3a17d420b8548a6c7267498187f5078a066482b899d17120c74072889504920aaa98bc18502fe00d203dc1131afa4c5c03d82a4a6c30aa48ec821300690c761e3860f1b560c740dc51a58ff646929afc04f00a20c3298bc2ab054a1b0c4714cf587621dfc67a50c18bea4302416c3e10afb188c41683650afa13f2071c5ff0336455c98b86e301c546362fe83af2319245e48b8568a6bb146c2ea535b8ce200d2955c1ef03ea0c227bec4ff09fa12bc7be4af587b2))))) (q (q (q (ReplayFast.packedGroup 6 0x5156a2a8550a94b529439b884d28595296405884d04da1894a3254898cc21142a32c62109fe45be2e58d7303c939a6405826d109a18843c285ab0c4a1b6c9158f2f09fe127c20e849b1cd207943c283af1ae60c3c28a81f51c6d3cbe2e585bd0a99202e310826d0c4a3cbc3a184ff09fa48548cc84af0962202c426883f0fc21f4c38e86730d2e0c34a4488e703ca01f4917480b8c4a09b4797880b0e86188427f84af233213f43a3916f107e1c743c186970fd652246e288e6a2df09b4797874307e20d5c875942c90171d0c31084ff096212bc8cc921509fa1d1c97f844328ca202c24f87d3109a20fc38e86730d2e0c3491781e490171a5438e880b22dd51963a1862109fe12bc8cc8747107e1f8438e8695093d45be1d894651de2007c02b916f2399528e1d88814a89351244d24d519aa218c278ac6f71e2952867cb8934a93718bc849856aa407181c7e74f2f909a18940f2884d1e5e188413683af2936480aa4ec4b109f5526e36b87d10e8a486490a82cf28f152261bc836f0611480e196942ca3c33e8410d83d9030a239a896c2cf1c6d436e4bd856512dd3cbe426949b0fbe1d323bcc5db0bb230b2136c62524061d0c39b872f0e5252741368f2f0ef2436c69c81ff06760b3c89681dea1b718948f04fa3859e3eb2797c84d0c4a52749018743075a27041368f2f03c93e4e906804e9e5f05842fc8dc11f26100c1fe87850aa109b6426826c9e2705040b34e9b844208dc75e426d84da480c3a289cf80ca3b1a4e5c49d09321f4c7788d38938307bca44404f875a013a136c62503c652741d6920309ee1ca439784f50e6e1d0c4198625038a06fc1ab87c90fc207942c292832542391c215826d071209e47d189c10fc22d8c6a581291cc509b631281e52542391c21581bf0fc21f242c287d506ae07140878109033a0eb486d90751e263d441368fa31d3627064e589cf1382271c4e18f2f13b93a6e3f08b631d35527e2ff88148ef31e243bc833aa93b2134901949b8e6e50b2a4cc3c11c39525e1ff94778b8e174427c5203909a480c65c536b8c3224620adc01d059a056c9b55203821e0424310819d28ee480c31281c5109a1e140f283af26b217e48428381070a4d7c8349212a10b0ebc842533f83de07cc13b4f93a67e3e4aa3bc62528ee47824c9c5171325190e1678642a92b1104365549188e64082a3bc3f1240618940f28621123207140878109033a1f841d7908502c235cc3c287df0b9a145c2a7874d20ea00d420f9190a8c703548b6816ca86b271c28289c296c72d8c2c98b37056e2f9a901c84d0c4a480c0f152dfa5be09041228e10a4072134a31862524061c4c90dd2a103c93e8e0ff81ef021e04240ce83ad287648a47d18678a40706fc08781090c422134a31921b0c4a2464a1a874d1d6a480c31281e5037e07140878109022651dca488232a40721341d687d503ca5244a499265240609dc0f9943aa9270574068805aa92307bc69681fd287550d642687df0fa21d1c69c81fd28694cb630c932ca91f014c8d8548d8c0e18c2a45c39503515216a42902b08b640e2a44c1f304f1521e22c8edaa90b119c239901aa90717742ec8b0aa9031a5c38e547f8ae205b25c6c593166d2e1e5c68505170d44a69af9128a8fb164459c547b8b7616e4983858308a150ee1d7922f24ca50eaa31c84d0c4a518aa3cc6d10dae1f443a3921903ea0e0497b5477a1da0a6c4aa5475879a487aa39c92108523d3c34c830c9e2706c4834922e9d373a6c77081231e251a36346869106113a6e09481271d3524be303892ea8e308ac1228ffca8df1a3c8d8543583c6043ca1a546d982e163460c546998761634620545f8bba176461d5435a8d20792638c5df0bb61764638521ba8be4a0c36d87e10fa6126490d9434a2db01648b6521b875a1d3407b869526223bc490d5435a8be1b6c24c92830fa61f84426829d061a015c312874d0d2a10c425484f90c42078a983c5b9286935563038d549c8f057406881fd00b6391c3ea916c9d8f4c1c763822d04863ae2763d3071d8208a4763546b8bf61382965c2cd25955196384870f0861517ea2f8625109a0792965c385059e4b2aa2fc07907fe1894a2f9465109a1f843e99469a8ce04240f15467875e4994185830903de48baa32d45f0c4a1b6c3a6849f0d2a10c407b884d28c7078c089942c9d67518c75f82211d65518e11b822b1f1951862fe84e0a8bf0ebc312815d28be21343f087d3061a0c2c0fe838103c642aca16545f909a05741d7918d0db61d3424f8ef1003e11041ff862503c6044ca1692ad1faa0e043bb830ea8bb0f341e28c10843f087c2bf545b879208faa2cc39f07462f62a2bc1a91a6a0e7c5ec545592420c32a25ce13056a2a929f9c0c90069264e16689928ce7199c339871ca73b1a5c78449598cc22562483c9070a190c164908304a41b0beca254cd18bba177c2ed8c72971717742ed8b8a860b152c1828548822b056c01a401b8036006408a4b6396c60b0415b8cd096c72df415a8b62a3370eb41855159875a456263cc5dd0bbe176463c517b8206078289bc8991bad42a6819903f08ce3b820f3d20d03cd3d461d68f50a137466c27c4fa384da4fca7c7c36f06f21c34349939d01c13ad634a842899171a5489b4c8580920c3a641d4431915316e6418c8485eb0e541c9839718b5) (ReplayFast.packedGroup 6 0x1894426917b191204bc79f4c89826e013c312884d22f6031c689862522f604bc312917b09fa32249c7517ba2f604d2226c3ad0dda1c04386827100c21132907ce370a3a00d2861d0c31552403c53d50c3a1360f34781c3cb14c136f61de8dbc89ab13540f04137826e1d144e781370e6e1d149c78f02a137181ca50862e9e0704dc312884d009e04d490787370e8a426c1d78f0305963e84763509b83c2188489c921709f5333e30c909a822b1e1420f81150a990bce1e083bd0776333a09bc83f25560ffc426804f0c4a0bcc3a3813712be07841d780cd0bfa04d485081b501fe03ec0ab922f218607c4119495f8c42040c8cc41378c4a013c42692ab07fe0bcc3a3931d12be07249da92f7093e35cc9998ef1026e08ca6b9c695075e196c2a28d72a76b01fc76352f7809e189442692ab07fe0bcc4af867312b2114430c92fb25ee04bc05c80c51efa1e0ca3352f7a5561d1c0278135020a4e3a4afc1e10c42040c27f8135095e4c1497b871c85e71d3436b87d10da20bcc90c83af03c21884081919912bd4d6e33286710e394aae41f884d0c4a013c27e810303c24c1c1d7812f036a05740ab933301f603fc98e9283276a4aac7d9878301ea1c74339935aa76b2134312804f09fa040c0f09307075e04bc0da815d266603ec07f810501ca4c743a691df27694ff6336866f245d4ed61d78d1b25061b5c3e894672432100c16590af1d2e2b54641539f9da211ac775535f8742201298ed3b50e8e013c98e810526be4e3e3cd8ec6a6bf21349da804f263a189441f87d325574c1c07d80ff020604bc0f083af036a4aac91783fd0cca19c407a871ca66704bc84281e0a63b1f7402781350c4a1d3442687d326be4e3c982c1e10c42466427f921789620382684c39f0351340668085911a11483e010801f26664d7a690c401241d345692b90809a27033c07b871302da09ec36d94010ae12b7656e8d150b1a344a56ec5910b26348256ad21715ba163456a4ab395ba2acc57292c914d111361ff9213234a11342074c899d7e13f464490eaa5ef1e0c9af52178b22164c582495f8e9a1f443e286d70da213f42a2813507fe257c6e7935f06e6038490b802d0cf1418e98e81a8994b3cfc9fe4c8985960aa41eb8c8920c647640704ca3856a0aec652850519453f9e347948e9d8b4bdc7f3822b1d894bde12093049943181c304860519414bbe2e384faa48b14f499a522b8d3210c290dc53b06154856074900ea3c3181c3048b52a20f1824883516da0fa4202896c8991a6a02ac1d6827d0702368a829cda31a6a0e0482950db85262e22862c96f09f93e8e07492449f2733149848c5c823b047408c81211d313cfe1d6874725b615144e083ff0d761b5c3e287d1273d3afe2e385d109fd3a5e30c85809a7304a40938e96991701f422840238046006406c4b8d8d9219e25b1c609112e226482b8937139706ec090863085e707d4179404f809e1894862495f8f8a1f446e7947889b738c4228430589ba322a179c381059e4bda136d47d166505865c68b3282b7164c2828c2c827f3ac42bf404f84da1894310815b075a257c3a187370e5e1ca44e0804f027e05843f0884d0fa61f1c2cf8d391d7e07fc84a84fb1b9e100433c4161827e013c4af815b075a1d0c4e087450c4209b431287e102c244e484a84fb28e610043e987c7262a373c71b4161875a1d0c4e083ff266634e40ff8e3725f616ba09fc04f0b56013c4af87450e86056c310826d0fc21f4c3e3813f2272272a09fcd3903fa07fc1d689c107fe110c09f8e3705e614740b38035223a02fc13e413f875a270469c830b03fe44b2027c95f02b60eb43a189c10e521d14310826d0c4a2134027813f0f0a05848648d3903fe136c89c898d212a0c1226dc621033a0ffc276875f0bf207920b0c785109a1d0c90d8f93241a058226ad1e11d8d04fe136895f0e6e1cbc8f0862502b6013c426874516c6202a027c3ad0e86270439487450c420674941849f0886126c276933322da13543f58d3903fe38dc3af87fb059e0c2c2a1804f09b609f41bd911d027e239a26ac3ad0e862704999884d0f92486c027841d1f4638da027d16d075a3bc4027827909aa3d42750d4471e7e04a4750495f82b60eb44af87d30fc24aac426862104da485431292af25de515438684fd28ca16bc75fd0db24563afc1858379059a529aa2ac95f276b1f743a652ef875a1f4c3f092ab0fba485497f84ff0e9a3f542e582cf27f1257e977815b04da18849da862512be5152a32d2fb08924be298ac7832629515695784fd21b63b1a9dad215075a1b4436b87c50fa21d1c27f89c10b964e7e6e792f8a5df1894136884d28ca4bba0b0c1611ea14db68b6842aa62b07fc34f52f98cf2095c97c52ef8fbe056c957862504da257c426862109fe13f43a685bd21b64bbc8b781e4a5df2d8c947516f875a0bec98a495f909a18848cc921525fe1b6c27f849f0b9612bc8b7874d25de1c341d68c8b1de210c499f805712bd35ce6b98c8b0862015c0da52ef8e1a0eb43ea87c91b9e3f540f781f503e64cfc187931102c24e7a79fd4471e7d39a6a428e689d7f0b2c1ec93b525dd39a676894871dd5202ea388eeb045a3afa0adc62104da18944058e69294a21343c287e102b644e44c69095245651520adc59f03ca0ebc9b68cb702b60de4a53d35111cd)) (q (ReplayFast.packedGroup 6 0x3ac41158ff28aa71f343e285531d961a1c35ac12920191a1e3e287cd200a1f2c80887bf202e154c7658df711ca21dc01e8d5104563fcc044805f1d623e022a9cd510f9a1efc3e29017200a1a1c3e590111c8e40342a98f110982049c889840c8cab1ad488b45538f8a1f340238553202634b47d4822112463fca2a9c7c50f9a40346a887bf202e401434387cb2022391c25f840d11be23844ae89771e7e1bec32a877105b2154c6f98fa88aa71f143df87cd0f9640447239017200a1a1c6a8900d097e103446f895d1e7e1bec32688db22061ae41108ff31d624aec7c087b10aa63a0a79fc25f04d23c2c7d44865898e010443291c49aa31f343e290050f96354277cc46908ba407a75fd02908ae40da759d02f08aa410a741cf07201139a62c68d6c9ccb40ec6e291bb1f060c647ff4e47a56a405a6b9c60728923f3a6a8d01108d24032690c5ed0a91344e2e585bd0a9134062f68549196f170c3204cb18c0e3542652c5f50a91328e038821a991725bc641c7b12375316e848862c95ab0eac40749cf908237ba4acc849102119ce2f981b489ef17b42cd905c89b702ac9dc4443a60244440dc432f8c0e0e5c1e08631126a24dc4a0899d20b621b47e7880507d21e343b3834b0fd50bc63bf94a2859b1c3c12e42918756211c93c42719086506a12ec83f27ad08f62ef8b24826f0e6c0d3411580ee4872062c4db09f902e61e58d54809f013c08a81371066273c41f87d50fbe1f841388743052204bc39b80cb04ba033405c80c506ae3e841d7819b035a07241f191a5047a0c3c0fa82cd05e24a0c221918900690bc639b8fa10e3e0bc430c934f1a4210ac34f8e3685e34a3c6898c5b1a024384a1589a0847b0a7411e849f0a9e322c6f8822d1ced0a4613887430e6e1c7c09b87e10f920d5c3ef87d5107e273c0278115075e20cc09a908501ca03fc08184f701f613d424e8291065e391c99f827b03fe0bc49078403218615fc56a432f81ca42146458c828523175c8ef8d1a84e304dc3f083570fbe1f5441f89cf009e04543a682710196031405c80cd1a5a19cc19780ff05210cbe06580cd1a5a35cc32d854509fa43ac0d68551093e46ec6458eb284e304dc3ef804f0e9a1f843e483570faa20fc4e78115075e20cc09a908501fe040c07d810507c62564389933f194609dc1c0830f04e2462491742719d6a524c138803307fe06342c2832f1565328e0cd92e90b7e45ba4acc35721da42143a686ed06962564941843f093e0a74947946d05e6328a4acd08512b24a3c645cd1314c525661d790d505f646348a281b512b251ea630c5510a9a12048c84c5f86ae48b2629c7851d050b5e1da82d695bb0ebc65b451d82164dca16ac2d50a3921e61c380610dda0dd413e480b8c1e45da19bc455066d113603e90e2865f127c20183ff1d2e2b547344291a6b609c61d7922f24ca0c3a08ac13706ae013c31289cf22f604bc197804f0c4a273c8bd80bb018e033c1d6813703c206743108d210fc204543a18745138220fc3ea87c904e2127422184ed24ca3ef490781ff22e609e47a88601071244ca138c833026e0d2c4e7804f065e18948bd80ab03c24abc31087e1022a1c7c3a280cf0e8620fc6688fa110160eb44e08d210176031c13881ff241a38dc53192fb05e62b7464583970c0e49ca138ccd1138209e41bd88e723de09c41798c89056a31842c88c5e84e3334460e91c7173e340443c9249134224dc410863121060a442828cd2822b18940278137139e0cbc0f086210fc23484957917b0176031c06783ad0696329479f84fd0cb6151475f874d089a1f543e486ed04ea09c41dc81c11b9e160c6298ca31df2374c97f84431faa512c08a4ca3a8da384ca344c5389fa25ec9474115a8da281c08a4a639826164c60b432f939e04dc02788330c4a45ec53186210206348441f87d506ae1f243f087df065e1d0c696895f09fe13f42a2930521d6256433984af09621e6c6e780530cf2127c7c788e718a621e414984d59a262f82197c1370fbe1f843e483570faa20fc0278a630c4a273c8bd80ab10660cb43a6871f0e5e1ca47d0825d065e0ee46898c1d19621774303882113422264a2b84d499172eb46448c1e865f18948bd80ab0c42040c690819d11ce328c629849d24a6127c03e912303260cbc02980e1006214747324c538c42040c690862522f602ac43c8d13183a32c42ee8c53017a032489c8c8b140e47ba689c2b519970aec5e34cb199620abc66d4c5398a60f0414883c71991328e405834b05f60a7411e854f093e16fc63c8f9d10f2328c6248bad1a6a22844cd8ccb05e63222665d4391961328e63c8c5321060a441e385931995314e30388211c3a2684651889920b6515ca1c8c5299130e548314a638c4a07844e7c3f1026d13565cb82af173104de027813714c61d1426a80cb139e04d226ac04f14c61d1439787370c4a213464480ff09a9322653187450e5e1cdc90b4a63809e04dc64480cb1a261d1c53185ff2632528a531cd13009e04dc64480cb026a03fc0828747243a0eb413e838104f607f495080fb01ca42140e481d51066346c3ee87c50fa21b6c1409467061642b420183ff12323a5c3018ad50c5e510c49a8a6314f64b945384d13809e04dc64480cb026a03ec07f81051a26485e10d8ec69a270eb49fe81b5271e4c1a644c137009e) (q (ReplayFast.packedGroup 6 0x34b46bd4067924610d400184c11719000e4918539000634b46bd8977153e3582001c539124610d43228c8b1d0a35ec0008d8d00ca37d411589251a9d000634280670242143419b89031202000c4ad9097220621f400080f30c9a0abc37d4c8b924614e45c6c4330ba2171c27d8a9f80ca291411682451a6e24960368924948b08b46b54977886617442e38cdc8a73291421a892310ee19143a980ab07120ddc13e8539086625dc7428d8d04d601946598df5092a08a43f08e10948b10d449186450e863a2c4bbc6a70d022a7a29cc067023614e24acc5d10b8e25da4abc2d9246d10d621984351c56255c4ac8e2e92af248c47786ed086a38ac34887fd07121fec1bb81ef0d6e19e4010820704fa10d471586910ff61ff435b80651bce103c1158d3f124b04b40c848ef886614de2e892ee886b191435384351b12291447789570c8a090c1228e071a7e439429b86ce886b1a9c3228243048a08b47038d3f1bce012c03690e51f9614dc71c86cf129e440c21a89310aaa36b485a833312492916033917492ef019427d49758d6e51da4b8c7d31ce91abe88a94768083010435749598e8251da4a4d1a31afd248e2199476920f1b6c8c4487385fa4c8c3c547cb80aa2912343c22b1c05191622986450d0e24843e5887308c2116c71148739a8e115469f47cb8c8a114c343892110e6350c3e58e1e8d0f114c343857110ef17442df88768d0f17442df868710ef138c69684e08d0f1a1c43b864510e623144838d431c8a11dc7244907920e351c22e8d4a920f11842328e628d0f21dc32288730b7e1734483849322321a1a483c3770b7e0e142e687850a9a1f8c1854877920e191443988771a9d241e4398645221a351c2338e448c8b191403685c710e6174427d48f191e2241c72484551cc5241e23484571c8923c670f8e2308ba389a439c45310e6452c478420387120ddc10182090d2e09f2439c87311c20914715887b91c207bc34e8881016f08ac6fa401192e225d442a887b002202da478c1ef10e634fc34e88eb910234dc470822d1a9d23961168d3690e721cc235847308a6452c6a346ad867e1ab2439c8e110e6353c229914a91c307bc348875e8d5b1fec3fc86c50d5922c66148c210dee2f3a440c7fd0ff60ffc5c64129807a12fc20888df120a04a4286432f8bba0cba43fc6c11c9921de72684611ccd21ce2368e6690e31f8473b47cb88da39123afc7fd0ff60ffc9ee46b5a43615c2357c4c708211ab62b987ba8d0f1a1c6a58e4908b6389a343c6871a7e119470f468788ae11c46a1457b8af6389c2358e628af711bc23a8e228abb01b48e045539bda01ac72245438ffa1fec0f783fd0d3a19e2206c6830a4e12fc20645378d0219fc71a44f18756256221cc84d06b6421a000c455097e1a1421c800108210ce61c0833889d70ec42f88fe089cb234446a848b9132416c46684379296250a194c4a921790a6617e88b080bf0e0c1be833e8087114c3e587c500860a6402683291916017a194c7c5000a010c14c804d0f9a0164111405f865210dc02f903a886f119423b903686533bb4774845d1dbd088e962822f04463ada14cc04308a600143e687bf0f961f1421b8049009602247838c8b0f620c342a782990652122c1148ff88917114c23490491ed23f6473282e30a5a33ca194c235012d022614c808880871f2c3e28043065210de21b8ed71dda11a47744437886e11dc2389028886f40bc236904286531f143e580430652122c21b44dd84563fea245c241000910de3e28edf0f8a357c3568ec304520012194c32908ba119477443299dda017e230904280871f2c3e2804300be0a66759843308ba3afa08fc0cd02d9017e02187cb0f8a017c044d01f207611a475f405f88a64522021c6d708a646c421680430132017c389940080bf1f140028f0b046a377c6ee848b1f8d010e3e287cb000a010c73e8e81045208d47ff84eb1fb1010e22e87c51ce639d40028235012e21fc1148ffa800b00142a987cd0f8a1f2c80880431d9611dc80640439c32386c245900908ba4032002c5530f9a1f140028ecb00863e0403784912395010e02187c50f9a386c2a98e19000a3b2c24590090f964044248898b096601342ae809500e23fcc32a88eb120a143480640438f8a1f342a980051d96124408b8098800b1f2c3e287cd20221a1c7c080432012157402f811f05323cec21b88eb11da23c4440889110ee0224001800501e605ec11582830626443c7f942998f8a1f342a98e191c361ae41158ff300ee139411b8fa8823f1f143e686b480871f143e685531c32386c36b87bf0d72120c47291b11ac6010c806811f1e7601e445c845080871f143e68e1b0aa61efc24188e50d5a3fcc80687c50f961ae43df87cd0dae154c343848311ca358c02184b32362386470d832909ba135c80985430af6114403c84f11e76405435786dd0532241c39243298aa61b5c24187c50f961efc3e686871f0223948d886b91ac6010c29b85f500be386470d8f1123be00e419480890af621c4228887d00f213c479d89492029010e8088f8111ca46c42fa901711c2017c1fe8e191ebe4554797933d141a2ccc01d81390b861144044875f00f221cc2a2888b0dc60554021940105b237ac7d448e5a02e015c02c830d1ebe3ea41738bf491c3148429591b100ae3d7a343c7c50f9a) (ReplayFast.packedGroup 6 0x24e1ff83fd08ee119480c407f8d4a11bc34081a480cf0cc48f1403d8dc61b9c1554007a132455c2f881e0800717c4278400180060004706803d0486399a000c0070006398c000849305b2150c34e829d0c8a16fc2e682fd0f9639bc2a68d9d1de214ac01e8e670cfe03dc36086c30d7e39142a9807f1ce101663d6857e800f001c00180591ccd001e003800109260ddc1c2848d118a1ad202cc00300ce01647374067800625c202cc6cd000e0004249869d06ee0e143b3830b0a7a442496f40078fc239d4001c00100b217442e380670006123c1618094800700042a180030d8a1afca3b4003800e024c00186cd000243242494121874641bc49640078126019c000869d0b7e17348728006816f0d5c864409380021a74033858728ee000434e83fd0ff607bc71b407f8eaa45ac88f87708007019c00180010d3a0a742df85cd012612442478e8500fe43943e5854d0e263bc203fc0670002024c248807f0d3a0ff43fe87fb1c2208a43578df481270004033807f00b217442e385cf012901fe00084852295019e000806700fe024c43d80010a86393435e822b1bd1024e122807f8002019c34e81ef11d6350a033c4330ffa00041fe87fb0d3a1abc000854300ce01fc04986b7016d024e001822b1bf237f469685951ad501fe21989751a9d019e12288e4800700042a1869d0ba2171c0f78003007a019c6a7807f09f21b0c472407f8406353a033c001053a1bb41c4837704fa019c00080590ba2171c0be84fa80cf000414e84850126033c490403d8002150c47089748007000c04186ed0002150c033887b12ea127401e40678006020c37680010a861b3401e8441093900f6000869d0ba216fc2e689210ae2139c96f82990f964552003c7cb0a99000e12280010a86001c3618003091a02da003c00100061204a3b40038dda00042a1800311c21b043a6400386ee00042b8853b09260e142e886ed12424914185854328ee1adc3f08752800307bc000803d110219ec00388e100fe000c3228067025238aa033c24500fd00f603f800111c2091405b4007800223841ff807f10ee1fec0f7824504563a146fa80670d923f52000c07f0002001c1228e4c800f01fc0008e1f007a020c00188770c8a1ff43fd81ef0d2204847288685097e104446f895d000e097c8cb8e530d6e19e45688e5f0fba125a003c0011c3e000c0908e51097e01fc01e86450d0a104446d869107ea1ff43fd81ef1e32189c01086790d7a001c6f48e55045e0bf4704407f800201fc47094770e8a397a090c00111c21d1c72f407f80fe000472681e9024105f6036817c83d32564a3b4121845a37a203fc1ef00fe04840f48d530d2e080e44088e483d301cc0f48203129207a411882031d1a1a040018347212e254432286cf0d520a846fc420387fe1ff43fd81ef0d2e220433c86c1040508c61ff87fd0ff607bc7178e330d2e1b0433c41e983de08c47178697110207a2118c6450d46000c34086cf12a2425c1a3807303de2524696869711022912090c07f07fe000c43b87fd07121fec1bf81ef1d0a38ac69686971af6220433c84c11bea1b0474482a7051e2f9203fc645008201fc0258073024238ac04781311b1a04cc2028d7a824301cc02582311c6604840f481ef0ff61ff41ff86c10cf21a6c7138e350cfa01cc32291bb06260bec7e88fcb1b5a38e435287550abe214a17dc2431c0d08c611886ed0e9a0a8639b879a8463000c25f867d0dda0ffc43b86450ffa1fec2df85cd03de080c36086790d3608b46ff82311be215242068527025a237c326895d0ea6213437d82bb1a0508c66ff80730b7e173424491c31b321544686412d881a425c0964203845a37f2090c489012901fe02080030c8a353c6ab8d3f097e01fc7e18953120a23940328d2b0242143203fcd4f0d521a9469b8d5b00fe3f2c96f41e9845a379a096c9511f8501063769258800f1a8435b86b90d7a394c72b8de90dba1d540f48854800700040f78e4511c2399c0018e6b0d2e22041168dec8007000472288e11cce0cdc0008e4511c2399c0208e6f0006097c71186811a4a19143f8812d1bda46ec03f8fd106260cd46d78e710eaa1a940038e6d0d9e253c8c1879d0aaa157c85d8e63091209146a340078d4a1d5434083f50dba24f489e8951129e206c40c895b212e46148c191970df207ac00381ed0f3a12e426288010542104a096c0011c8a23841168e668083000472288e11cce1fec3fb81ef0d363bf444080410fb621ca020cded04623832001c0011c8a238473388770c8a000c6bb80671cd6010419b40678ffa1fdca4040419c461a04020909712a239d43e48e710d4a1b3a001ce230c8a014489d820705b21a6c737800305f6367443087551ce21f2473a40038002391447083371ccd000621a80010006399c0338e6f040604b219bc2431c19080e3228d2d0d2e0914121822d1a8e38346f6804b23d21f2c1018e7112ae3672096c0030e9a000421a80031cce1a043538645048a090c1168d471c1a37b48f486c31ce23bfc6d786cf22c224c2033c2450486351c8728e0c800710cca3b80010e8a39d2000c4350c8a1ff43fd81ef1246000c34886b7081e19e401086270e820e241bb874504fa04b425f80011b22019434380671abd04b647780651bf208ac6a98067825a4b8a001c435000612fc26080671d0a)))) (q (q (ReplayFast.packedGroup 6 0x24c6303860914f52496000838906ee09e2491c6cf0c0e3874318835f079a24dc4da8a391e8e29aa326c3a50c9924660cd92329223316c9d7490585c23f62481c82f24a121ce1d9887291df0ffc1fe88ef22be1164480c4671d9d23c641788d291df0ffc1fe9019097240d2475c40107fa1d04a3048e987ca0782472c8fd1275238e40983e891c344dc49b48df87c20ab243bc8771471231649a90571d4522ee2ee85db1592191455f48878e1e455a442c5dd0bb62bea440c037136121f6049849b138521ee0cd85fd20d121de01b8a748a730d5429c429987fe100430f82988d9f177c2ed8a4c85ff211c6f791570e220edc2ff81d50d9e06d401482ff210e21ec43b91bf093521de4238def03aa0edc2ff86cf036a00cc010853f10ee05aa43dc033004221ec049853f251205aa43dc9c3150e0acc54d42ff908e37bc1db85ff03aa1b3c0da803300420bfc43a816a90ef1dfc4218dee90e7032c8394861880e4f6242cc7111c0121563878e00901f0ed4388880e90a70ed47bb46458bf6191240dc36f249514ce9d789110a65126e36d849a903310041fe85fd019a138a400c0cd21091fc62038f628f97211c38890f48df31c4471446e7908e16ca36fc5fd019a06d2367c021005e0a44423930d01b91b0e1db81b48d730d5444246af874a1aba35bc7f7033617fc83446b5a0da069a357c2cb06aa0c2a353c3cf067d1a8e84885b08d3b292456880b5150d161e1e5909a844f089c83483751022066c4f18527806e28ba201c0890b4e161a113c40307fa39040008377070a00cc01085270a4214b46d2816b061200046ef866d0052089a34dc3c11aa9149e20185270b5628441ff8e5f07fa390422a8e748a4f00046ef8377070a19b40148527155a0c24113c3570fc63a2c47182271c05149e0008ddf0066008416c82e702d63692201c3fd1c82100c2a485271d011a1e20084031d1e3a442ea4681926e19fe82d8dfa8cf71424318464d86b60fca2cac9070b29191620083fd226916d652c803716463e4415d8a948b2b16542da8613068e1d1432045958126165231ec03714b1189e0cd85f303d1173e5809081152916d61ff83fd092a024c50845958be217cc2c3cae1006e29222b8ca7b01d22aa22b0c23904423ff22a9c3d1221503ce4b6888701e5150e30886408127024c22980290042025229cc3a5264d024e04985388a7700dc52645278a4e287229cc3ff07fa14e47688edb08aa3b8229cc3ff07fa14e4230846d203514e61ff83fd2042116c819450d879e0fcc9f283a514aa37ec51f44f18bde47521a3c613123100de01b8337011313c41ff84010806022407b863f0c6e18ec22a8e5b1cbe1752044c3ff07fa0d1c42c8088868f0ffc1fe88f081130ffc1fe8347011113c61ff840107fa100c26d80890c7a18e447888590ba9136e1fe863f0c6e18ec7208e3d20d1024e04983ff07fa136a25cc47325e10cde01b84530052008404a803707fe0ff419b84b909b7136c766845d1d9d136e23484571db112e61ff83fd09723b847678ee91db2116426d44b987fe12e422a846b1db63b7c3ee8edc89730ffc1fe8ed71da23b3422f87dd1da50cde01b83ff07fa28a419b8937012616c4236846108f2407c80d87dd2039024e2388092866f0ff444c905b066e00dc1ff83fd066212e404990292032119c81084db8fba457a150c2a1260110e68b68dd6881b0bf4984420380520084048412983d607b442e409d874a10e201bc0371452103404e80f78c7e18dc31d8e731cea41a204ec40d09b6080c07b81290139136e07b809d081a136c094c1291439136e31e90428407398c730861320d103de50880f70b4e080a262c131092d03de5148037813a103401b8a17098a16c42c5812901ee2872262c037142e0ff449b889920b634d426d892c806f027401b89370973226482d8d35098e24b201bc40d142217ac2d886310b16181c30286090c0600dc20883ff005200841fe848f811e125a01bc3ff080629c401b8a7a882716d431842fd81623c8a04ec40d091e28441ff83fd080640a480c809d0826408424a87c5204e156c89f8b12813b0ffc20683fd203238847119029091e28442f581a3032e1ffc3f984b90c6224d449b9057133a226482d93011a6a250c49680ab0dda05b417e860120d2187c30c84c50c4213c447a84bd013a1b7c45d8a6b160223a45c4907121c113c6288856114da36ac58744c595de2c1425e852511e90bf62d582fc89730ffc20186030c12181430384b914e229ec2d280368973104448385a5163220dc0f2448f87fa40a47118e21068d10d631f9028881b2844483840d082716b4514441187fe10043108410881b241c2c585eb081a0cc449b85a50669104608184fa881b10341fe889920b60cda206c937081a241c2c585eb07fe285c514862f0c12181c4f58a370e66472219ac3350c5d10360d28a16880b0f041f441a58bde06921a3c6390c7a41a219bcd35125a02ac376816d142d0cd630386050c060ffc200829916310cc61d1889920b64a9469a42fd9132416c7bd930085f726d42848a6a854341f449642998e6613e2101c3fd080617b4101854b04631d9c0a4924084070ff42018d2083d31fe430a9068834b10041fe91d509c61bb40bec0ab1a6104a62938529248103de20083fd080617d42a4933509c61d9c37680ab25d5) (q (ReplayFast.packedGroup 6 0x2e245358a391bae297217dc3ff006e13f4072840109f2188430f8603120e162c07b8a2905f613c417f888509b513c607b81de89b7487c31783cd126e2c8c82d85ce898b00dc33886650ea21d34423871c898300dc1ff84fd07fa1312201c037292d0d1e1ff802907fa468c24b42278bba0e840f4c867100d079e1c48952834b117c23c8ecc81ef00dc1a340899d36025a01bc037145206940ec8037145206943138089159617cc0cd822720d200041c4837703d21c7c0f3874301ee09e42788a65150a2afc87090772101079e0448037145206942f9819b044e41a42ca83ff07fa390472f8e7508aa16b455e4089806e28a40d281cd011103de01b8a29039a0692044c881078207a41138037145206942f985950e3e022407b863f09b6079c3b38403131e267449190e10b4229a2201c3970b2a200c94686ed097e178c2788ad10b4e2baa113c037145218dc2ca41e9945e00dc51481a50b2a18dc35b41e7844e1a1a0d2c1e7006e28a427887130c8a13041fe84010bde138c9c686ed00c207a42b880ab0e3e100c0d28b0b0bca25b2201c4030b29130626081e7006e28a4278871307fa10042f784e3271a1bb403081e90ae219142ca871f1486295452c8a3905ea0f0430788211342416c40385e308062942260c0371452079c2f784f10e260ff420084e303b64e320f3c5b503ce14ec57d448f846e088411c8ec083cf14342da84c1006e28a42ca86710cca00841fe802f0c7618dc0ed80db0d721c740f39069091e02d405889b8891f0ff42478d7f097e35c2286c5b5098200dc5148595004200bc31d863703b6036c4d886b914aa19c433283fd0e3a28ec0f386f7016635fc83444c18982143452685eb0b6a2bea286c4c10bce17a42da8a548983282c260850c8ae300dc0e88a2889831ccc26085708d7300a4005906906ee0e2400082768b6b00dc51485950c6e18ec0148021005e1fdc7c8906901c2002a260c037145207442ca871f0112136c35c85a10b6a0f0449189a11132253c2608a16929f522c4f14923a1c220843058a708d732b945688a4914d213041ca90e1265206a231ecf8504563aba2b8c50d135a00dc5148595142e141c2d68a108a1b00dc51480f70b29123e2ca8d751aee18ec31b9068806f00dc31e4337816a3c5201bc48f1102181c19b871f0e6e00dc17f81cb110a253a01bc737109a1ae424788810c0e0cdc38f86cf12463874318850d079624d44ce86070ae22a9c0e58037147914360e586b9091e25dc3a0850c92ef0eac56a86b90c4a4d243ec875290ef162c049890714211ae62478881066e1c7c4bb88850d7221dc0e494991c3a0f34532487783aa1ae638f8881091e0cdc4bb88850d7238741e681cf10ed25de4bb86b912ee0cdc367848f11021c7c70e83cd0796073c4e146b9866e1b3c24788810c0e1ae431849bd820215924bbc2ff0c7b282c2478881066e1c7c31e8a169177221436782ff1175253ea248571a1c23c0c410448f891e104419b8a170ae21414508457193d6220419b871f079a15c44a7909a891f1c7c4408977066e271c39b89bd0796176c84d89dd07fe00a401083fd0b16123a4bbc3370a121cdc54e897705722afa4bbc509066e220439b8a9d0e3e181c1e58821134a22ac8c082fb03961c7c44086070a120cdc39b8a9d079620844d288ab134222644ee83ff00420ff401786cf01b6293401b91ab12ee426c8c08a8b0756211c2c582fb0e2209ec407849707a643941f949dda86a14242858ad092ef275c2848afa92e305ac0da48eba05240dc22d8ee891030a6451b46b98e3e24d44ce89768c8f0e9435c463d8bb65262293c3c71c39143601483ff00420ff404788ef0932284219bc33708020ff428688eb0bfa51842718743208a08e469680968a1b191429382990c7a181c19b871f08020ff452a85dd1c3a18c41af83c1078e24dc5218a4120b6201c376933514a221341ac850c866f10041fe8645066e1384a30816d1102191c4b8829914b21c7c1ff8411131a28e44dac0e51edd25c644080ab0bae0a6438f841112d9220614c863d0bae1c7c4b888810a1600dc52489070e6e162c2c38a3c92e31c7c4eb87370a162a9c57083cb213615c62c58906866f25c419b87410e261bb432282990e3e0ffc1fe89b51032287459189dd0bba142c57284950e6e162c2b890c2943b28744d288ab147e29d44eb91810e6e2a9a51fca1d134a22ac4d0905b0bba201c1d08a5d1372460439b8a7e943b181c38f90e110420f2c4e1c73714c126d652c8a55147628e42ee83a112eb4d048704971882219143768713066e25c40e589b512ea2a444eb82bf159125d62ee8975100d26d632286ed0e260cdc4b881cb0532263c4ce89b5152a2b2c1589267155126d638f860712ef20841e083cb0e6e2a624bac39707422a124b8c2990e3e296452a8a3b0c0e17741d08737100e28f44c783cb1f2d0cde3a087130c8a18944b8833705321c7c5918a910c0e177c1ff83fd12ea2b8424a858b2352426c4eb83c1039e2b224bac50b0822275a4b8c5df0e821d0c32282990e3e0ffc1fe8971164629d41e6909b0b163be48c48ae092e3189419b496d834621dc31e90e1006e268454888991a11256e097800a92b309c40f0495781ca2e224a9c00104f125461e6909a929f176c50b494987623f7a49ec39f04d606a231ec63d1645) (ReplayFast.packedGroup 6 0x1fe02280011ba208d47084069809206d2022c0450ba2171c1618069239601160228245000204b46e8406b80020e241bb82772322079a034c045000201fc6e8806900d604b611b8d4e80d70e241bb800104ee374420a82211be901a6022807f1c56399c019806b008a01fc03480330fc200046e882371a9e08846fa91e51b4201c4715838906fe16fc2e68e770a9614a465a8267055e35ec66f874308760aaa03fc033025a01fc122443b808e22ca03fc001047208b46db91e523d236546ed807f098109160008245047234ca20ac021008e0e142e681f123ca01c48de914f028e3ef2034c04500d238ac096c001047236fa034c5bf0ba213840228033000201a422b869f087612fc20a84bf000211ac11c8dd9025a13063f08dc8897f0084000838906ee09e43fe87fb1ba2399c13484bf19662a2422a874d10fe19e221dc0210b7e1744270800107120ddc13c87fd0ff61a8433c843b1ba2399c13484bf151110ee0f886a50d5210ec6f684bf159d115e3ea8032887711ac2bd87cf1ce101ae234887080d300046ea82391d0901163ef80338002377c26b84dd1cbe13c474584c11b4a01a4720868900d63a0422b804511b6440c0198e030a1a1952019c4d709ba397c2788e8b00d63a042608da50002377c0348e410d12115c02288db220613146af85290b9a16fc2a58991087647a46d980331a2113161a58fcd000a3a52035c4f109b63a2a034c4f11d16135c3f1802109ba397c2788e8b09ae1a3c3e68e950d6213046d280011bbe1ff43fd85c70b9a3a042bf855b098a01a456c88ed0cf2224435e8e03044a01ac6af804d229e36cc18f9192898b3a0426e8e5f0002377c26282211c0514363e687e31d2a156c740443b8b8e17344c885890f9e1602034c6550876380c03489911b6513c600082391bbd13760008ddf09ba08e474544dd8982369426b80011bbe0ddc2df83850b9a1aec3ec8e91061e0b9c26e8e410aa214b455584df8dae1d7a26ec0211b4a00046ef8e9105ce0e141bb830f0ffa1fec2df85cd0d1e1f8c33c8e810a9a14ac55544db8fc6135e70d8001046a377a262c02103e21ff43fd846308ae3a2c72086bd0d1e19e2260c0011bbe08dc1108d5f23ca380a24dc3bf072a177c5b181a8885b06d42a5854d00a61a6426b842c891f00841eb82530596419492181a110f24e6c01a945127991046224917087ff0e041b983068677008405e93f2866f51b460d433580421a5c5ad4211804208440054299803a450a014cbfb1cd22ff2010c0291416008416089ac81ef177c6bc8813068d024e8268936806f04041ee90a48067159c74a4021812603dc5148033082200a40f080210bf20edc01b83ff09fa04bc0da853f250d00ce20880210052189401981e10ff2187c48c40338066162c04940339262189401481e1066e20640728105110a0cec317402181ee28a414c802129060cdc208803310ee03940828931066a0cee49a9057067627aa019c03726d5008601080f7005210440f04021806600841db85ff251205ac0da812f066d114e1ab8f1a88070f747944093812613045084401a2fa0a4c84d43fd8c2a20921a3c39508090cee5c481bb07922aa217dc84311a508161e78204844f0f4483f402f819609da014c02f074e21349f180f714520a641f2803707fe00a4010840107fa0bec97e81cf1176038404a822709f213f430c80e51566141477c84db14d5089e014866d005e0e9c42693e3044e42c426e8ee885f719b4338802f109a089c33a866505f60e9c07b934903960cec19bc03707fe13f217dc0290042023c336802f074e21349f18227216219941ad820905f61f8c17fd299091e09147f142fb812621f424d82b71535089e01783a727c600dc33683d104a62dc2103c6070cf508161aa8954840746dc11a823904423fb207ac84d0db61fb206ec105055100be4f880dd006e0ffc1fe80f5006e0ffc98383fd01ba3e7437684fd01ca100427c861f239200bc96a80f714520a441a3858b040629d42ee83a1040a0cd2101c58b146e28bc2ee947481c31b6c3a8402f806e081c01780e11422024c2c580f714520a6406e8291006e19b40148401044e080c5918a55039e177c0628a7501ca51d2101c0e10dda03dc51485dd040626644668a1100c2024c2c580dd0806137c83486030c5d089e01b83ff07fa03d2101c807125a0e8451d402f81c2037401b83ff00420ff401780d901e9038606e840310f6180c20083fd28c21bb440c8a110126162c14880f71452089c285820301c1089e4dc822713ad03861ff83fd11de1d1c47540dd81ee28a401b86710cda19941ff80290802037407089dd09f24c1c06284110c3e039426282fb0e3a1d1c1d582ff10221f5c0498a8715a22b945348a49272e2e22070c037040e037426286710cca1d1c38e82ff01c2024c1d5803707fe1f5c983881081c3008401780e10d3a3c5a17dc037040f21343a740dd85f603742628207108e1d1c010802f01c2278c50b89f1066e28ba103c2fb01ba00843328207012e00bc0708f1704ce27c206ec2fb08a600dc338866500420ff401782ff0e3a075406e84f1040e025c11b8ee71d323b3c772868510c913c601081d50052023a26dd21f079a28da17dc2fb07fe00dc27e80e5080213e4310861f0c06241c2c580f714520754367862f126a24dc82b8899146e))) (q (ReplayFast.packedGroup 6 0x1a9e0f881ef040518f600f8027012903661c6819b0016007c016813301b1090612081f103e607d40f7920b07190fae08082a484cf3e341168fd2848b3e941338f0e84830e944fd83ef03e207bc475863d04520904756419386b21a9a06dc1f1004e00c40fa818f26a6064a048c09101b626a20f3c6130d9d036e1608245012207c400f802703de281c0ec83eb07de023c90582bd20ea27b40f3871301b509164fd809111b607640e989a90d4e280412282bd074e27b2353c1f1004e00c40fa83cf110a1a9a475c1f913d9236e5038091058226a246cc34d118349249d648bba0b622641ce934327651a9e0f881f50d4d223641a88de8f7b0efc1e08a768d9f212c320463983e207d41ec81890f620d22048c1d70122212c50c85ed0b5245fa22dc5ed0a8508ce2f685a90c81024604889fb14564fac4ef40918cde199c00f802700620dac2d485a30b5a05ac8d884510c72024450689fb03ae277c0a9809508b502461b585ad003e009c04886390cde168c22885a90cce46c4018816b108207c40f789fb141a116c0a989df1bde1f6c3eb823288b71b3c22d8f6508da3d8222dc45b08c23d8a367cea71d4a1154754463986d616a450c436b90821b3a18fccb70a99036e00f81f303de00b406d827685cf22cc4fd8245917622340f881ef05ce41d41228dba85cf236450383bb13be0e6c0cb82c7117600c400f88b302ca0c7c1b58a330fea18e41ee89f505ce05bc9d588cf11820c8444a42e793ea083c0f881ef1eae3e140a982e714323fbc3de87d31fe250843cb8a1e8c73281c4ef839b058e009c018818d13ce48444d188cf11a2287c4ce88991b564ebc3c68a190b3e144c0f086390b050dae1f0883503c10c7e46c8a070776277c1cd8197058e22ec018801f116605940f8802706d628cc1f083df031a279c4fa831f143221d451587f311b6287c0bb8ea3114a21741428f7e91b7186c9f0431f83e2054ca148f571e8a287c18f87a91eb90dae46c8a0713be0b1c45d81f106d627d41ee89e711b628ac43a8a1905da1d9c7d581e091b7183c1dd839b27ce21ec9458ff286d7205c46c828307c607044ef88bb0062007c459816506d628ac4ef88bb0062007c459816510ea28640a98f5e91b3277c45d8031003e22cc0b281f1004e23641e983d107aa06344fa8a3307da0dac51582711432054c1078f5686d71fd41cd8197058e07c40f78f5f1fe63ea47c082e7063e0dac4a148d9911a41d44268e1a91770d3c45989fa911b007c018819b1166059445d89fb0062009c0ce888d031a07c40f788d91bc236e46d48d9b063e0b9c70b8e150f7a386246cc1f103de23641708da7063236d246ccd970632364a45dca01111b0df40ce81f1004e00c40fa888c9167007c01881f503de0c24183878502cd223619f8885a83e0d02415c2bd03e207cc16082b7150629f41e88ce28f6b0d34a1346eb8dfa1ed441585b90b8a42641b986ea8f6b0dbc1bd90990b7a1baa37fc7b50dfd0cd61eb82530556066c1d9838d05a20b4c19a80bf01a200d208ec11d1a723a7c0918ef2910302cc0588c5c80fb01d403e898c90ff0aac26f82a490fb186421f913890f722340dc48778fe6178c4634871836e4aca433c5910a1616c2432c71f1c39215e94f84fd02de1c7c93548198c0a1a2240ac51b0302160a409c5df1af11f7630985830b7619023e7c6091f451f1630385d910ce37ea3d9c7a90ee61adc37f433584a60a94839833504ed1dc612980bf0216435a079c0f30e491ad61ca86b5068d1cee44c905b274d1cae2a68b790a911bfe30d88248d9f17c48bf46b99132416c9809067100914ce2f281530a651ade39d873904710cce199911a84df09bc139838c8d63187c87845c1902216e42e0882920ea1432354d095227d19a63348357059619ac33084da853b0a749ce816c8d4b1eac6c5469f8dc61b0411c469d8b5a1b6c3f246898bb218ba287d3010a1e34d233cc60f0cf11a1644b898f0d091a1e20d80d309c51a1669a892d01561bb47024679879a415c4ce8b891042039438f8e0e8ceb1444302856a848f1824123862c8ce3187c257873909fd0c16029830508621a6440a402180424562336c02125f11996010943a8cab00849094645804248ba31bc0212745189e01093168b9f0084a0445c78042502a077c02101dd16d601093608b4300849b3459580424c922bdc0211ef915c60108e368acf008465d455b80424b822a8c0210f6514fe01091788a7b008491441078042041a29dc02110ad14de010922289b3008426c452980424a12286c02111ed13c60108d8e89bf00845ad44dd80423f5226dc0211c95135e010872a89a7008472144c5804247ba260c02123ed12fe01091cc88af008437f443b8042429a20ac0211f790b0e010911c8537008426942438042439a11cc0210cf100d60108034846f186c3d48824802300443b84209809608220f4c53d11b104b62ee860703d1011614d8343042d00ce0198045025a00041218dba825b08e4019407f90da4ffa019c033008a000403f8d3b046a34ca03fc001046e09046dd403380fe00cc1c4837f025a0b0c35e9231013204c43a282aa858700cc022812d0fba0dfc1c282c30f8a0d02161c7c500de171c2e6914f003a007c0c984df0afd04b601987dd00661f1448e812c848b08846f1412d8b8e17342c18f070a6d) (q (ReplayFast.packedGroup 6 0x413746878bfa1a1a25cc46b09710ce61bc8338848317b4120469190621baa336c61d1029193e1d3908685c70dec17145c9906a1a92104c691041109861cf82608b6b0e8c9d345a18fee49f20e1c3870385136e1eb84da86470d34191457b873641822a8d3710b6914de1eb85a08a5318642bd44d99d6a4db21f8c5710cd90e0e1c192ca87d70e448fa43e786ae14a2040c10f01010dde1ed855085c70e2429b42e1906613620d0c8b90c9e06840cf844b067600d4212910084630b4c3b2422981ca07d630c938483e70f5441b82ac83df094c79a416791c618ba06dc0cf250100b64f6802d01b60e9c4e0871102cd064e1f78f43051a40020b3c3a7138207cc0f7827702ce032c06b81f50396064a0fac6ed00c207d40f881d90396500c4fa8231137e2aec55a8ab9079608a2118c3c3046207c458f89d315ee2c6c114c5db045108c61e181f11352284c5128a330bce08a20fac1f303ea1fe41ea838c82cf28ac0f981ef074e09dc05589c10dda34c44ef40db805a27b40f981ef0462270413d9051071e0ed41d98a0713f602ac4ef80db05c20ae41de8167019e200c5158197015607c40f787f31a6a225c450899b12860b741718895050a0a1c0978f1c82cf036c4ef81ef13a627443de8167137d0b8606d89df03de2a9455187bd02ce2a5a118c02d13da08c450342358fee4ec2118c23513ea1c440f781f3005e28ac1de89df072a065c37681f103de1fcc4968121131e26641a5886b04624c044fd82db05c222541428289116908d615a82c1137508a62848e1d01230a3c1498f32805b27b40f8802d0e6e089a016ca0713da07c40f981ef045208d41a583e7005a0fac4ef83b3138209dc37680d707e228ac048898f20ae2674519888523e6279a016c2350452007c0f981ef005a068c1bb83ad20a2172413b437786a627ea11ac1ef0df208d40d1822907ca036c0f2423586ee08a41f589df076627040f981ef04ee035c1f886ed07ba279c11a839714550fae35489a8845307cc0f7802f13be0e541f5822913cd200e00f8027006200b464487b50bbe2bc23dec39511b108d60f892111036234457e8b1f20b6179ca084091803e009c01881f503de00b440194110ece17742f3830901222bc2114c1ef03e600bc7e087bd03de08a452b92110df223449248b1e805f0ecc017422983e207bc1a88229046a0d4c55d8db71b6a419455847bd83e207bc3de881b06de0d2c11482351382080c3a38f98903723bc90847bd83e207cc15382a50e3e26d23dbcdb117111ed62f48c888ed31e343da46f9876a1be2354c82b076a1c444e044ed8b9613b42bf46a7809e4aa233bc39b18ad19be21f86a88c730e542f481a68b4f163411f452d8ed61da432f430787460d441f4416782ce036c474416793f6059c4ef8395003e00c41ec863902ca4adc183852d0f1a28cc1e093e7240514b60f881f506820d2c1a38a32860f177c46888d51132416c4668d35143e02ac3028d6d0c62162c2c892a5141a4edc50942f98b2235b20b3c9df145627ec9f58a1881b7036c2d1809102ce22cc1d680db13be28ac4f68611087223b4509416781b6277c17c878d01220d5c5158a01077602441ab834b072a007c018866f11b6059c3b3830685f314b406d89df145602441ab834b072a007c018866f02ce0c1c3b382f90faa236c7498e95077241d2183c09103ea07bc187836f0b4e024442583068cdf02442f58611072a009c2f685130f0a4cf439d8583029242b446886b5111a4eac55d46678ece1a9a296c0db13be02443d487c90f8628ac183c5eb069618441ca8667003e00c46b2845b0862059c183866f07821ad446d86770a5a14ac817467795ce10e4546466f95fa10e454945a7906a0ab2118c3ad04610c1e0fa81ef2369036e06d8835103620d40488615003e00c40fa81ef11660c1c32085ed02ce0c3c3e18f9e860f22cc00f803103ea07bc2d487db1a51036e04880db069622cc1d682bb13d908c60fa81ef061208c418340db812219bc0f88027006219dc0fa80db0f760d5c459836f075a0cfc0c785a71526074449145a78062009c0c7809111660eb44ef81ef0b4e2a3c0f789df0122169c0e882bf13a5169e1e083950bd6247206dc09113be036c1d68a2b012228cc1e087b681b7024406d89df072a287c49881d10f7a28cc1f488cf133a169a498c93107820e541f488cf133a367c54082bf137d24c65498923857e27623dbc39503ea07bc2f588db0f6e1ad248ec8db1ef21ad206dc1f106ae036c1a2491990da0d1a483c8391a8123de30a913091df233c82b899d110923b64258d6491d70e5c7e4880491b74cdc1f4488597124dec87046cf912e375a22dc59b08b51b0e2ee862e8d4f052427b43eb83e207cc1ee83ea8c7b181c41045a79b3e28021f8c3df06ef07c40f98ce285cf17fc36140d986ee0d6c1f880d906de0f3c17381d5105626a21f8c0d9079e28021f6c99d112a0a24410437781b20f4c4f3837701b20f54519437781b20fc406c83cf07da28041dc89fb0fea06641bb43ed8c1e03641dc81f1134222940dd80e5077220841f683ee87e30f444fa43ef85260a3c79b4377858e501c4f641ab913e06aa120c5a722fd036606c837703e207bc120437787e203641bb92f28483380c1108dde81b318f412081f3004e07d41f780d88c7b090435386db0c79) (ReplayFast.packedGroup 6 0x183c0cc87f50b160fd41fd83f911ea225c46789090b46286c4f08a21275e14bc2988dd7068e4b244fe8767029227bc1a589531405194e259824107ea17842f38ad3161221148ab8eb503ae40a428389c88c2f013432946038fea0fec1fc860b1e62367a1b5c1d113d1090612089e903a216b430182410c2e0dac53946178c2e16b44d685f1108a19024d6ca2d0c0716b44d587f313f626b40cb85eb14220afc36d884b0c06285405893bb1a61180e42586db13f60f0412083fb07f223b43018617118e296c4d08fdd2475284642589ab146a27ec1208d4111ee0ae452f4a0d8dda1d224fac2cb15e926b650389f482fb105c4d68767240e344c376817d21ed282e4f48a07839a27823b0c43f1d2e480494f85190a361d143b08571084214f2500c767100e1bb490349fb9412074c4fac24113d10bf61fa83f924ee17a417e48418b5a45fa120c5ad048217c4420917e8d9f0fec1fc89f10bd23e4447a86cf13dd2106420824093e327840eb89aa93db359c26549eb83320fec1fc85b7115a06e22f9c5f313bb03940dd8d3d11561e344d29303087e22be8d392d490ef0e5c90845d78f5244fa120ca2d0bae090443b8a1b0b5a042a43bc3bf072e1fcc0cc83fb07f2178c457887711ea2684452898f0372277451a8fcf100a1e343b3869c93bb17244ee8a0302ee2882457c60f0c1a28d44ee8a20848316b41208a0903b607644d589e113da180c307860d146a28844f5843f22fe32ac4c385bb115d27b61d185e30fe606641fd83f910ee23d44528897131e3e8c98091631a6a27dc29589ef015607ec376908a8483090450d49eb907a28d2120c24110a228224f3c3bf0cb219444d088a511a236ac0dc919d2421046e0cc83fb07f216dc45688a10376046c0d448f98bd6179c52545d791f22884516884b0bad17ce21f88568baf277451a85ad22fe183c3f985ad03320fec1fc85d70bde17cc2db88c9142a27844508999261226ac0ed8a0913c75044a4584c3208527762d688350f5244fc2dd917e91f316b451688f90bce178c50a8a1b082e27724efc615106a19024eec3f5109640ba47cc7f30c1a16b40cc83fb07ee0fe42db88f9119222b443489991d4615a4501878d10961b6c34e87ed0ece0d649468a0893b30fec1fb891b82ee15ac48d88ad1d45275e30e8f868ac306b4a0b816a84cf158413349d3820e071a4e8c1b703464232028c25306e20b4413c907300a200d22a1c5a30a85271e82b899d0f6d270e4bb89c1a12219da4dfc253274126ee26e827c9373179c103402d831a17e40cd843f005926d60c686190bf2066c2cf85130afe44fc016c44b0066166425784b1005926c61fc83fb118d26b62fa9241128605244cc92c3230d26a636d849e92d301e44b449918e26422a4bbc5db040d25b61ad827102d1254e165919a929f0d44609493382020aa2498c83507f9248e3cb869a923b184c8dc46e597ea2e840a98c2283e31b9411c402d805a07c22fbc02d0bed205601688148dd700b437541a1805a068234fc02d0d3d1ade01686b68f6700b43d94335805a0cd2334c02d0cd1123e016848e867700b419d475f805a1d7a1f8c02d07e1199601686648c8b00b432245a1805a168231bc02d0c6d189e01686268b9f00b42e745c7805a171a077c02d01dd14de01685368b2b00b42ca4529805a14a22b8c02d0ae1159e01685668ab700b42ad4377805a0dda29fc02d0a7d14f6016853c820f00b408342e1805a0b821f3c02d07cd1436016850c89e300b427844dd805a137226dc02d09b5135e01684d689a700b426944c5805a1312260c02d098112fe01684be88af00b422b443b805a10ea20ac02d08290a6e016829a848700b41214239805a08e201ac02d006923be5e582b117bd18ae36d91b08aef040c0f240d98bf63dd2016c02d0aee0362016ca07057600b22cdc5f303cd15de12f802c844b0334913422384463fcc7d482251d95154682b86848a971ccc93d4339933a415c3078339037114ee2ee862b1bf50df60b7935486733ec46d542a78a26166c2c141f18c6e2472018c5130b3e45746418580804f01542a7401f8e6e063430c801f0062041401340318a26167c1548031237604fc7c340318552167c3d883d722ba0aac77f833906e60e1c1c48030831b144c2cf861908920162018c25b278614ec31b86d70fd5009e289859f004e1ec489f80330061009e39b8619004e00c41bf8389054d00c62cf8031021717b40f34031803e042c088803111de077a018c5130b3e18640cd85f9123a10ec2cc84f30a9612bc2bf80591265009e289859f237601648e7401f91de1cdc289859f0c3200c4013801f03e24dc42a882a906fa0dfc1e88105031a45742c084ef219e15da48ec5f908764cf2477cd7d2826144c2cf861926f204fe8dd813e8dc71d4437187528a87212c2a1485b908242ca04dc0630136216a474c7a505a60d0a2fbc5f70efa20fc12e87090dfa20443f283710da23eb411c48e38a2a0ca23c0c6d70f0123662dd843f087a22be4c688af0b0122d686781e691671fa402187ee911b1df4943486b876e527a415c04b23b520560cf841510f1200e1e0860727ed1ef613d8493892605b2375c6271af91aa621f91b28b8b05bc935432387220c8a2a8c3d70aa114de1ab853689db171427646a59096038234ec84b0d3919d62c6867484df)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1fcc2ee914d15860c9c2064361962a07cc563423b945a0d8411d8367800e289a11dc23b229a29bc0e489cc86c3001c8a68b11047620cc537926305722a82193c3fb07f2066430488828637146c0c0815723cd0c1641f830522ae0c6c3878afe86370c1418d888715d90c6e6f791570d261eca182c4b3000e0fd41fd83f91c02223494384c1107e1bb417e83050ece0c9c297890f11fa132418d8b1106262c72193cb0306262c3218dc50506361e9c58b431b86262b8c2d286d286271cb411b423b8c1208ea182c00704822c1c2f08af2848317642ed8ae8847706641fc83fb0fe6177446389370d8500360038a2713c200342ec85dd143605e64468a2c81c71b7c0f1400d800e289c1fb83fb001a1e34071400d800e289c1fb83fb001a038ea178869127208ea006c00d145a05e451a882f01c505e60038a270c0a15543fa883f076e001c51388750481038e0038a270c0a0fec1fb80e313d248941ed891b140500360068a03000e289c30283fb07ee0c142b58177063627a40e58361141100361b387f3000e289c30283fb07f20c4c19384d10cb200540068651036e05e444989850f310c160038305144d0c9e0038327144d0d9e3f98007144e18141fa83fb07ee1e5c501850114360ff44fe83af06ae0d9c0b78675122a242c298852f02921d9c7db43678596001c513834307b20d9c4f44501800e289c3028add13fa1404504835306c10d9e1fd83f906cd14060038a270fe618141fd83f9039613464f483678332220a1b0c5dd072e0d9a194c36106510da61fa83fb07f238fc71d888286cf0fec1fc816706ce0da444143618a2e14f2193c3f707f61814a4d430590d224e431742fd876e17fc18282e700ae1404218869510d50ba63ed87e11021090600383f507f60fdc1fc88831c7639ec72c84810b5d046e1078326800f0ba40ec800705fa2782003c0070a42046c1208653141d0bf61b080070bca065c26882e902360fd41fd83f90fea16dc47a88a112124ebc298852f02921d9c51089fd0d5e0bf21b0c361146913461b0811b09a2183c3068b1689a30d8417481d3023629bc3058a7886c30ba40ec836085fb1fd40cb84d10f2e280a003c00714120bf40ec8a3506c3074c1b089e889a30fec1fb89c886c30a6c516811b14421fcc0cc861507f60fe430689e10bd616dc4568ea327a6280a17ec00714120bf41b0440d839629ba17ec2e91436213c13885a90346074c0ed82fd1c1620a217ec685032e1fd41fd83f905fa182c2db88a1145a4c244d542fd8fea046c1208adb14de0bf44e6436183b2278208dc5a302350bf6283860f0bd2241a08dc11b05d3001c504411b83b2216c308811b10a24cac4f0885103b617a4174840d13550ba62f4819703b6074c1fd83f905fa276c4ea89b30fea0ba47c8860f0dda13444db42fd8bd2074c1fa83fb07f202c426588ff11fa228462b836111f229cc3078b208237076c42d861104820bf42f489ab10a24c8432081d30be2141c5338adf15c6345c30783cd0746046a17ec2fd148d241e1fa83fb07f2065c05889ec91f317c4320440d87ea0fe420648d7895608e242dc8510d0920d698085eb1f7120a647c8a530bd22be2333d05b11324c0433389428d0b382c50a42a78c220a9a33cc6790d09166e019836b9172068407f895a800f001c50a85ef06d6162c0f3436b8b36001c50a85ef07f60fdc0e889e906d628d42e489df1406168c510860d12351df63a7877309ad0dae2cd81d713c207444f4860f0fea001c50a85ef032e09041fd83f903ce16a450d877d0bca0dac5164603911e27f22cdc007142a166c41485a9135620d451685a9039a168c0ce8a1b144227842f18197120e28d49f582bf0c0627f44f78a0307ce0ae44fb483584821df2414c9ab07ca0774a2282bf13dd1f0642587330a961e9c8a3891c8efb12a42f7870f108a4f6ca35880d00a6235a2cdc84b1c16166a367c9eb0ce7157c6d5459b800e28521b5c8f50d09001e1b5914d06d6001c120859a8ca7286c2c78a208b873d3c77a86728b3720e430a87331f3e357432093070d8a451a2b4c5ed108a19042e1877d04ba340478f854c89a302d46c1436b86d617b400381e687fb0fd41fd8dfb0eda26521b5c653146a0ff450d836b23a6045c4f4860f13e20e540cb85e10fea0fec1fc88f5112e263c31c852b0d9e201451643fd943628d41b585e107f60fd43fa83f913d2066430788f5121214bc3b3898f112e212c00389e113c6254a1b5c0070b350bf628389ae800f0dac51a83e507ea0fe430a83fd0c7e15a47c882fd135607444f789e10bd202d46eb889d11fa1344376800710b60dbc3e0882885fb278412082fd141d15a631f83fd0b46162c12083fb07ee283c5108a2d13c20bf43f985e7032e26ac0e889e90c1a20d44d88d8b122a1e342b449c993623bda41ac3bf13910bf628382fc87fb20d44fd8a2d139e13043e0872d07f927ee30a85e70fe6168c85f81cd13d20efc51089c9940618340bb89ea935b10ac21480192911194e0e889ab135a0bf4503436b8ca60dac4d589ad05fa282a4d6c2410a0e283a4a9ca2d1f22273c4f78dd713c1194e30781990fea162c1fa83fb07f216a44a9865311ea233c484898f143614bc29887670292168c4e78a21145a4b246fd8877140627f41a583af1f6d254e2d489530bd2178452749538b52) (ReplayFast.packedGroup 6 0x2f522bbc4dd00a114d62ff87ca86432294453885d11860c82280c01d0a3d13462d488ec8907177409680412135110638886210fee067446e85fb27b612a4a35875b0d3214d406a857107e246c422091c8881b162c1fdc17d04d90fe67cf87330f421e9c26e83f10dae1d221fbd3df280d0c761e687f50332415c4ce831d11290fd61d282cb1b4608121b4c84d01ea1b6c3a987590ea21afc26e43678bd6225c4c7893d12590d860ac90a286bf0dcc9f143278bd20f343da8d812915081645289a11b564e2c3c6816f0409055642693e2821716a4085400d801a422200ac5770ac9001e00380148023225c49a898f1a6a4a943184007a52e001a006c4f506c9001e00389e8801316740be4007801a0d9c2ef800700120d7c193400986ce182400685df032e0fec1fc801106c21fcc1d185b7119226c44508999126e250c403894b0012055456043638d1e1ada1afc7f31459004600887f306c10046006819707f20fec1b385df0c1223244cc835f00221d9c4a18361800e28b21afc3670c12001c0a486931459004600680070c06162c2a7800d032e0fe41fd83670bbe18244648999000e0044376892d06be2be420b915515be144c2c88b1486bf00340cb83f907f60d9c2ef860911922664376892d136224dc318835f000e141456f87332359004600683670bbe18241fc83fb032e16dc45081a90156162c2a78f2f136224dc31888c913320d7c00390cb002224b457c850515be187c399874d090613e2008c00d06ce177c30483f907f6065c2db88a1035226c449b863109862852004c00d032e0fe41fd83670bbe18244648999128626c449b86310b6e22840d484c3034e21b4456865d0cb2002432886490cae0efc206801107d10d7e00383670c120d7c00685df032e0fec1fc8b210fe60e8c34985b7119226c419381491142266449b858b0352250c403863101564a943b3894b0dda2bfc7d78b0c802b0d7c51a4007802a06dc1af800d0346001c0f081f3146905561af850106cd00561b3801502aa134200ac01502ab06dc00681a3000e256200ac00d06ce177c19383630c1218bc49b8899034e242c49a89130ffe0d7c32c83fb0ca20fdc1b089d9285e1e644be888b12e600549d78b0d12062ada00ac00d06ce177c32c83f5002a00241fd864902aa1dbc297436186be00341b385df07ee2c5c1b0882f19ea35241b48e5d1cfe120479246158b1618521afc781001a0d7c13887b30c070e8c516435f87f60fe41b3800d23ba2684303835f0bbe1fd40cb88830b16286c26885930bca283a1afc7810d62228400683670bbe0fec1fc87f5032e181c441835f079a0f2c1e389e913ee280c1ac87b3143613449d781890f62180a3d9c00d06ce177c35888a1035202ac0d381490f02181c1fd83f923ba24dc31887f5032e220c2c588c9133209c45168943100e4a943b386ed1f5e28523c0ca0906ce181c00685df07f60fe48ee89370c621fd40cb88830b1623244cc86b1114223444d0865d0cb2002432886490cae0e541e0920307d218d4a4588210f1a0d2c093871f0f0228b44a18807254a252c008c2e5127a00423c0c83f0fd21fb43a787730da212fa358c00d06ce177c0cb83fb07f21fd430385b68acf0f5435887810acd170631b87e70dae4f1411c436196060d84557450d8fee33d46a483b10efe16ec2dc87090dfa170428683790eca209439684be86c30d9c00693af02a6226c48683608da717dc38486fd0d9f1eb43d182388d5f02ac9a34693801a065c1fd83f910691a4639386908d0f108c21286b70d0b0ca48cc4653933a1792320c5fd033612a430c887d0d0e175407d80ff0a3600d22f0c61d033612a443e85d50d0e146c29e45cf8766032c0da42418c3a13140e3400d800e003451341798db61fb42e790f2801b2784006824102f228b42688a1b0b26178450744d189a2286a30ad18b1c61179621f8821103e1c7c3c688ae8bc30fd41fb8855107e130417e8445203d030606080d3006915ae2258e9682f309040bc41f1876e43bc3fb85f90336144c4da818d0b3247f43d181f08a63144c4da802d22ca3a5a280ca35143607cc268c58d14410906120800d09a228d44f481cb039228244d582b91ad227da268c5dd0fe6162c1fd83f90332182447a88cf131e134443b928d06961d9c51a88330fde22cc36d8a0e89a306dc00384d103c64c8451a44d183aa2822206c6090bba0efc4e54241848207240e5840d1356282428484d11429090600682410a0206644f445018c0e17743f983fb07f2231c4d089e9079a1b3a120c24114411066a068495083215c2120c5550c0e17743f983fb0ca2195c1fc840d048226ac0e481d513d228240cc83cd072e231c4d088a513ce20845c4891f12fd090612085090396285450484d1a88a499ca19440d8c0e17743f983fb07f218c449a88f5033227a40e581c914120b044d542418c0e17743f983fb07f227a40cc88f5118e24d44d088a5137243845c4925b142900364f0800d06ce090420685dd0fea0c9c4d589e90396282415c82bf13ee4abc4f7440d8bba1fd40e4832713d10ff614881e284830904516436187ea0fec2ec85308483278400683670c0e20fc446885504820bf41b44305917212a43fd803321fa115c2ce84170da508ee2798588801b27840068007060a28d411d836107fa2c440f98ac487fb)) (q (ReplayFast.packedGroup 6 0x6c46e0862503c6081c0c08966840f06c46e085f90a2618940f1861d0336081c0e3837906fe0ee42ea84b10476112c01a843b028d08ee289861d13ae16242c5878d1aa9081e0d88dc10bf2144c31281e30c3a066c6be8109021e14f421d8147070a272c11d84f30f1a275c2c580b917c106c63bc862503c6090c0d88189255e081a4d8c18703020b0c4d845038c3a0ecc28192dd096206d429dc0d1098906c6121862503c635f40d88565040f081c29d49918a324fe42c141b18c4a078c6be82430a7618940f18d7d0486081c0d881c50f6203446be83b3132211243cd834907020b4c4dd49918f620f0430e91b30b12162c2e5909b0e3e4b4a0d8c62503c635f430e853d036214ee4c883cb182a2fcc29d8c1c8363146c0cd89bf040e10fc27782d1006617540d88146936306041d984c502d602fc0da85bd0151090e31281e3048606040c381bf139e03444ea811c848718940f1861d0486239c1bc83b9132e10fc4e6809901a204724cbc6070ac2265c49a899d104226c440f49cd8896273c047851b023a06b40a34561a12a26fa121c62503c635f42ff861d0766066c12185190a3614f406882e70ac201541c0825704f61c5c3678239089227342c283c107960f1c1748af51991090e3fb84f30baa160411d84af048527363d6844923ae27324eac0d100920b9a4e7c16b006a02fc17349cd8f5a11242c2858b159a426a4e5c4f3137d081e10387c6939314643b249bf9d2e16242c5878d0d3526e64d28994936f0e449ff402d8a2600b474b417b817e05ea4d9c71120e508d6168823493631e3438f9170935f4bec4d587ad0e5e10424d5c4dd07e21b5c98a45318b3e14c2009c99d1b56415c3199437282221dc3aa86832712004a4c8cd1b19b2331c66a899119a526a615c8bee8f8f0ae45ee42438f5a1f1c12142079a3626a41038c33130a301a4d4c2b917cd081e10389370572416c6fd8bec932f25dc60a49958b4a17924c8cdfb211e081a4c2c34d12ff1db4475453b982e14243038dfb0a7625ce4c7858b0ca6298a4b3c53d030e259626286f185861bc24acc2b516c124e649c85510a2e18942ce895903bd25762b892d692b3203c3b982d724ea1c441d583d307e64e843ec825725ae1cbc11c47cb8c0e310a2cec5510a2e17fc3e5859c92a737bc26087d90e621d424a2c72f0ea124e628b88430aa120a699d8f9c8a2f30642a885171f2220a2495c02508a1239641f83b50e2226fc407459589521d6c2ca48918bb6164c203862d11ca133228bc517183220a64148b388a2f079442c855082f7034401a401782f6224400b43618a2e0d820a2c14526a124a638b8705047101fe1c8807e924f0e5c9a19210923f1bb448dd2572821246649b89412686246248ad309212226e247fc39b035119ee3e79057126a18242ed867a87f320e41fc482587822092343c7f90c46238c343483b9076448242fc85f11fd244e2ee8631211e4202487c89920a52426285919490df4c7c984486b8c1221bc3e745518aa23102033c7370e9e019c3a847c190d61f022a8cb3905821542483c72512ce240a37dc7fb2199140637d895d1205026e28091b0800f001c04d452d800e14b2287c0070a1d005e003801690c7001c4314013800e004a481c007124d23fe003892a91f3001c8c2465f800e197a45fc0071251217e003885e8d17095431345518c0630642a888bf10a2121c34548bf8aa230643018c2f03b223dc5d38c4303a62efc9de843917a9222e4b782a88aa330643018b3917d207645d3888b03a62efc0749321188615445c4488b96722fa40ec8ba7185e222c984889720ae4c848c08c429117074c5df44878e6e382c48e84870ea11a2e309888a8c9f38147d990b880cf1bb4030868b074e193c1299127044e1c0435e91cf04721fec03348af8e6e1d443688b70915b16b499c48a9874e0552449c09d074e1c4c129899127921d4a445c737270a1d444b4891c90b7381442d90b8910f00cc27948758eee1e0c2b8486b8bde16b44ef412b971222a409548698b5a22d242dc01b1f6520d68208eb520411afe20b85ab1351180e35f86031672306415c8be9255e20a615f8bd4871330942c98c3683870f6447381c30c4e17441c4930a904b0ef467644138dee02cc4cb899911fa233420984ce8f67035c94041c38c4e070c378c4b126151afe61f86030d7e4f3c35f86031672310c37883d30d622fec4e19267185d1afe99086be8f3324dc3c0c89920b634d445f892c8d7f310435f86028edf162c0be46bf96722fa462183d30d7e1bc60e58ba68d7f21341e585dd0d622fec9f589c3186e30bc378850b0d7e3092378c6071c3a465438f92fd17a91afe2d5817c8d6f24d449b899d20b62084403871f14191ac6426864c8d270a4c095465d8bbe31f2301c60303c5196650088048937001c1d083cd0bba18c470e8935126e267482d8dab26be201c3aa86ab0d061bc44a2412790660fe208cc49b0232049ca1f4657a0f624da314c2cb1b450fd61aa83f48c07180c31446498e2643ca314d3211885180e61f859d03be2ce4301825307a207bc3248bbf27e224d43144651909a0382324c1ef07a2094c64f8d1f27e224d44bb46038b3a077c59c8603177e2fa48c09057126a5114314c9b9185d180e59c8c9f19d6460482b893512ee511468f45b792ca18a22cecb39057a) (q (ReplayFast.packedGroup 6 0x34400d811c8aff1d8c2bf8583089642ba359c39d073631aa354c5df0b262442237c47b08de3b3a210c72f0ae226ac210842889170e8c4d0848b13491a6624a804d093919963a8874f0da213722f0c397008116162dd8e9c8b031e0c36b87ee8a7724a46a444d9a3d609fa214c4290d32136211dc7890475140e0c683f089d3144c2cf91f889cf167c03c41198bbe0462121c59f2842167c3d682428957109406a816c889f33dc69193af1901111e41f88d2801b15cc0064445905e237a20fc66b0cc21eb43c587e488331c4412e43638b4a0d8a207c71105ae203c3b983f10ae21b443a543b98b3e10fc36d827f083e12521b1c619087e1b6c20c92f482bb05745c8435d81aa1ef213fc43f0c321d8426281092939086682b899d040f2e2440e90e083fb2d0c9d78b6e82bb2d245b993eb1725035e0cf935c80430084a26407984322cda032c43f25aa49fc1b1849c80430084312806480ef182463640659066237c0f1402d80ca081a010c85900422cfc312802d03c501061e0893524aa2502016c15d005a008459e81fd02ba010401080d717160ecc1cb807704fe1ec42b291f9031246cc33681610b7601e4096817b0dda236413d8055036909fe01080d7171605740fe8041072e0f04303816102ce09fc1ae4077872e0f0430383b30b161a6c09681670f1a1bb41a5827f06ba15940c48af5068a01dc1c082d102f609f21aecb770f8a2db213fc34d165907f631281e30042057430380d717162dfc0208b7d0a0a18c449b905b005a11120aec021167e32e402080d7269e00845c581c102ba058459e8d79128221b41e08397089d05760e0804101ae4d3c3e9802117022df45bf84070b2614140ae902083830d5c4fa415d8042035c020934f0fa62dfc5be8b810a0a164c5c58b7504fe149c3c6871f038215d40df896502ba140a0e0c31b0c3a4bec1d989ab135e1124084853d021e162432280d125d9061e5a78dfb1699010631281e300824d3c01640418042189459f81e30b4a0ee40fe802116620f0459e85a501ae2e2c207835d0db6061c1e08607119e23444ce905b10420104a0841878cda0f04303861d072e008406b8b8b0766066c1f4834b0fd61d9c3ae928d131e2674410871f0e9a1c343c5866b132214ec0c381c104de25e4858820286bb0e5c22388d120b650dc3b3835d0fd1111e1f483531659103e0fe802116620f043038b3d072e169406b8b8b07661e3440f89a1134e416c4369411286e0fa43768767081e169436c8760881f0d2c3f793cb088d07f60108b3d166207f42b284ab081d07f627387b103f9139e0108b3d166207f4255c3c10c0e0e5c3c6881f134e21b4227c3e906a22cba223c35312b111165c08b851bf62dba207c5a5081e14ec1d989cf284a06d2207c66d0c3a0ecc0e38585231609d41bd844702f606d405486448773062435441fd863616941d981c5037e161413a807902f607f40da427f9aaa1a6c1e38b7484eb16ec359420785960d220ffc7190e0e08e20d8c5dd0bb22e3a06bc62503c606c4902861d0066035c2fe819b0952016a0d9c4ad087506c631281e30bfa1ecc00085e080d31f342c240218c4a078c30e802101ae06c418d918d040e3a1c90285fd07664bec0d981c706f601a46e1864503fe111c22791b1081e1c1c25584e883ff008490281b101ae06cc31281e30c3a0c6c8c68207038e0dec6e18645076601a41bf92fb1d0e17f40cd84a910fa4b642ea91b124d2137c04c8080836706c4010918d0c4a078c18d853c80b7138c69384e6804318940f181b106360ecc4e6802100b606cc0d680bf01a200d429e855b0772112c30e81ff1a36265c13a89710b4a4a7a13ac44b253e18742d281c706f219947a0809927e907fe97d877f05e21c5c382892904ea1b3c227830d05d216120fec15d0766066c03c84450586469448084dd04fd016e01089cd0c4a078c0d8831b076607fc2c085a50f861f4c29e81fd0132016a3e9c3b31b0a13623e1c5a50c3a071c0348429135d19963e987e1061516061d981ff036a16ec31281e30362008418d861d0b06160429e81fd0f860e042e3827e8b0318741d981b50b76160c2c085bd038e0de41bd80a90f86112c33247c3876607f496087c3061d07fe31281e303620c6c0ae853d03fd240600092c683ff18940f1861d004206c40ae89cd0766071c0348431135d01a61bd81ff04ed008601085750c4a078c29d81bf0c3a0ecc034894d036916fe8af84b912024062034c6250362078c0df89ce8043273431281b103c606fc4e7831b037e14ec1d981b50b7a274c2dd92fb0382062430e80210a06016443a89ab00d21362010c1fd076606d42df92fb033611249568381061e1e0c01049d3830e131416180a8939f05744b2453b817e14ea4e6d34f0361272e2ee85db186526fe608834d180125960c3818112c926c66fd8c3c92e3142c2848d0e91b316ec28d8970836318940f181a3036e06c4160908c8db306fc4d880d103120ecc03446d58daa1b6411c40698c3a10fc46c80692505050e22487ad0b0900b66e0859f136a050c01649bb8e1a171c2c1851909ba1e2c36887e492cf0f744e941438766066c0c08187038206fc2628143058602fc96841b1a88a06c2121c5130c6e1b3c11dc4231949081e0c381bf098a0b0c6e141b1840e17742ed8c33036207c62cf81f0840f) (ReplayFast.packedGroup 6 0x217a222c2b117a10bde31287330d2220c430d82f688570ac45d743b9826a032c0f042f7a4963e7c37f836f0b4207820e3cb5516ca14d45b5402785ee009c0e342f7804e006c292827b85720bda013c525088a009c382827b17da040c2b282f30c3a06745f28bef17be181ca4c863112261c7c49a8941178e26744368995136e1744293842117b9009e13d802702061594292844513961ef213dc3e1020615f2037c2b117b1009e8a684450a9a14941de81030aca18740ce86bd0fe60e5c3ae8c35182210ac28981c9031a167c5d68031032e1f0c1dc80330a4e1ca43a18637004e01bc4df8c011c260fa446087b5058e233c49084c7112a0a1c79e406f8b3e013c0378094804f031c013827a8a4f167c0c685131c62196c25786370a923cbc7828f1f0e9910ae0818565182230f421089bf12fe3002210c10325f6108427e92710892149a210d2fb0e5e10842b889ab09ba1b5c21587530b4a09fa35ec1030aca1d7462440279242009a292c52517c115f6399857c8a4b149435e47d3982a30744898bcc8f873d041468ffa8a4f10a44d54525a29a040c2228d05183e307430383cb1c3a0724318871f173e24dc1d1889920b638c432d873b034e20142508c170a4a477226cc2b3179911163e184450a4e1f4c00d84d88fa7040c0e4856517de181c5cc8bdf0bbe0e54318894110da0d449d541c7838e2caa3e1c7c30036149c0e382f68f87111429381c90f86154c38147c3820615942ef85530f7b0c443aed4990e3e0a3c14984fd12f63cca381c2b1172d1b4e1588bce8357092c0d545278a4e111460a8c1f179a176c3038631126e22646eb8b9f03921af60e38b308a4f111401081030aca149a2a9c83f081d149e60a8c1f1806176c293871f0e2220fc3a7454d8392334229ac607122513b61d6818689b350cc595442f978e375c5cc431185622f6a12ec59f0da609720d5c39f032e0b1c0d5427f887e040c13f92db0d31071e188801b038d0c4600d943285172cf459f8b29125e2cd210fd2fb0f0608e20e3cbcd035b0acc5f040c58b4a1b6c26c92828037008445481ad0042006c39b822704a60f445b886bd0ea1029e1298552810301841888878806318644bd821f1d2d006e0d68625003601ac01881de80d700ac0c686190b3e144c0cd85f90e0e18dc2a4854d00d610bc3478058806300841d381ad07a60fcc1ad81ad005600840d6801b0c4a00c2034c28f1ff500c61d383d307e6072c2cf80310132020406280a700d103161d383d307e606342cf861d0396144c0e3828b0dae1f64281872b0b7a03143e68fad07020472062c74101890a2e0c6859f09d9061e82d875c8037006c01081ad0c8e18941d386b125f60d6c1bc837b2692497479a93110ae24bec10b89ab0da24e5200dc6250516077c0108535003606c438191e1167e2cac3de862f126a24dc82d89c7030d1ef60d6801b00560582145c021039605a40d68021074e4f8c0e58703003600ac10b840f02c201e411e815d1eb62cac145828f21350ffe02583fe830f061c5a843ff80920ffc95f47b3874e4f8a018c619031a00c23b1c04d08611d767c4890e806348c4018421f92f6087a383c7fd26dd1c0e0f980208d971eb436546d99242374c13c419184a64c6c129875d032118062c5909a8aef0f3c37d4553842615dc108838c866b154c109833486231bb4188457785a608542bb42418426154a0c0c8e70302090425889d28b33186c381406f80de01cc7c3441f976236ac5f74089887e263200dc021074e189400d81ad0112094c9f1807b03bd02260d6801b00420e9c3129349011206b420f87db101d107e0108625035a0e9c00d9349011200841ad859f0b1607cc3834089835a103c044427798223004a0e8c3c811306b401083a704ee06b4015808880b3144c3a884ed0d82016208ed3c904f9022620f87cd0c3206b401083a727c60d6c3ec86d10dae0fc44e4857f0a32160c0df8381253a026408e93c704f21c4ca188088883f06b420f818d09db1d4c37185c70c6e1f9220fc021035a006c31281df06b60e9c9f18625033a0f4c20f86190ea21d4c389870d0b8e137430086d909da1fec2ea42778c4a006c9a4422f892a09dc24e4125845e3fec0928f0c84ef01349154191832209da21bc8a520ae226482d8935086d10b60df81de835b2134010406983be06fca10401b90b20084454884d288a00ac00d809d25f64d3c21489ab0f5a1b443978449042e1b2a015c6190b4a1b6c21f87510ea6503439784dc8037511430c8021109a22a40e583a700d2421c1f9837906f60dfc0d68099042e3b1c36b86d107e21e8c28c876527421f5c4dd802b2862006a10bc97b21da3e8410b910f254506b60cd85130b3e17e40c68599095e10b431b81ad0a92248413b4707856e0bfe5f38bdd17de1f145f6401b8036047404493c71f161d4a034c0210c32213445481cb03360e9c01982ff00d2094c1e88737071a1c1c893822702223f2c8dd90af0b110bfe4da80a78b8e1f343a94069804222a48e8884d0132072c00d80690fc61d4c7c582fe80d3008404c8619115221341d38763005626ec0538753089601a23b1cea1056e1d865f3859317c51d7698d91a28d2f09f434b82768e2f1bec0ff418b8426062c8d747078b9a1d8c1c645d18ba24b5401947058bba176c67246d98a321d8c92f82388037)))) (q (q (ReplayFast.packedGroup 6 0x884426806481d7162c30483c90c6201dc49a80e520ae06e40b780eb0842144c30c856b0286160c3e187b12161082600985db041207cc10b8221839e2f1210bc84d0a9d08262ed83c900ee0394009884d0412085c3e14209802600843d881cf06b20f3c2d8893720b6176c42688a907e60dc41a1816f28b6058a100c1d518a1058e5e19081175d048e38f8960811b0a4c79c40698f12058c100402180260eac013884704e202342c580210a0a14240b093e3253a037c0ea806881bf211c1d5877f1a9249d4326835b06f24d2a034c6e502d23d6c110822d04563d547b582091d550086009808d004e09c43b08021056e0582010c5db0042009c0098271011a10843b083cb1c3a211c034408d8026009c01085db011a14142848b33185607540e78271108e0eac6468d5521361e3438f87510e9e1b4425f92fb0ee605a437289c91ed20de43f183f2811b004c04684c10e5e1b4422486cb27ca085a046c41100260084205801b0b6224dc44c88470756037c091801b011a4f8c1be8217041e3c32091c0270026008420584110bb643a41e980990036037c42383cb21360eac31293e32692193410b896d051e3ffc7868ec31eb6048c273441180260084205801b0b6224dc44c85db085e072c2608bb117de1eb42d88935133a0f34123807721c205bc072871f0821102e0ea853b0b12075442381cf0b6209c42054589908e176c2a7c3cb00d2426a29dc84704e202240b48f6717ce2f740a98b9880d31c7c3a8915b243a01a2210cc2b0b2630f2205c619126e226449a9057178a30f45d686090792375c9d781b917b630040b792fb129214ec2dd84490f5a16221becc691bae32b217ecc2b080e30f2032c3cb10ca019217bc99d20ae1864405938b1b56172c1be409385662f6a046c881169202d45af4065a08e0a3c14987511ff604547a0403987962ec2010c1f30027019404680390816453417b80210b42004c4e58be5186a2eec610853102b61002046c0210026102c0628c210a16072459a40218072168420582fd19a230cc5f28ba3077a453461a8021177610041178dbd0b16226440281a70ece14ac0a48c2d0a9e45a449082b124922f42010c5a119a2102c5d18021229a30d4303803917ca0ef461982fd011a040c2b28c0701260d441f493fb11a21c7c32d84c68127024c21084448043102c5f28039004211122d0c83f0b42130439793748b43097401c840b229a02240138092811320fc044457d92e22e1a2bac84d1125102e259840a801b15d4006430186022402033c85100cd15860ce86868a9b213432445498b1a206229ac84b1159149e3fd88e28a4b0e443594523876a26ca28dd27511c9143600d893889cb20bc286431390660c4a265c4850c2d13261eb8668898f0e8c39d44b1872a236a24bc3bf10f5123e1d184e4860f0eec183447d875a123a049cc35184230b45fb8ba30c0e164c34481530125102e009803900ca102c24b914d0a0a345c23e85db17c62ee46148c2b033218241178dbd066210049469411174212d429888c70a46308a24bc0390816004c03285db0a0a20fc044825d229a11f45f18bb91856308c5fa822f113210049d7858b17421304218c72f0f5a1124667440b80ca004c01c8431252e067401985db0a12141430c840b17c630a46158103077a0ac43038bcf092e07242938ba10e3e0cc43744497820615946028c23084226145fa44318a0a154c3698be280cb00e406280650b4a11f421886090be6120e15a8bee88630ad45d840278b4a10fc36d8495004e1a642188695107e1d4a23ec3bd07820efc648441d877a1002205c01b16520ac4595408d887e0f0430c810324e213ec2b0871f0962131484d808d0b16125c0298134881317741cb816685fb0e5c1ca8c7285ef0ef41e08ce684ff0e5c241422f8c12268445289371b5643849c58b890c5e1e3438f816f01ca185201ccc15002600e42828c12811f42045e64039802600e403ac0650b4a10fc60f8075176e4a0c0988856807300e400981c900eb30542848b3080cb186421f85a5281a1ea42eb8e25234e19bc28d92d500ca01d439c86d50d3200d407d808e818b169421f86db2506009c06284950ec607c634a8752807300e45f08c1d173e45342d28c1f004e181c1e58c170916265201ccc15007218940f180130a0a304c117883f03e108be01c898281134bec6a489490e1212fc2de8571265900e660a80130072141428485db17c2307c5988c130fea0f2c08181c90aca02249388b9f18061c7c0cb822f10a62f341258dd7073e225c44a82c712922fca117c60104fd07c62d2843f1bde07c417e822f24fe1efc098866e80734f5417b40278a26186421f86db227e503424a841d0d9e15c48254013804e15548a680390812102c3828bed17de2ec41e08607293250fc3188935126e250482b905b10da06e403180128817102401c840b08fa18245f285db0c622504436928917ba0e4423fc353242111f60138982881700e40138bb0881300e45f0413d81964212076c40b0812217a01cc2b5007103ae3048631138e24d201cd14d004e325c60a8a05183e2edc30c85db0fea0f2c70e8cb1033218c403b871f0e421c8c49a89371276039407680eb24e2415c47d88f30a8a13f47188c130372379421984a10b16231c09e87570b3e305c20384c9099611fc23e80390cfa) (ReplayFast.packedGroup 6 0x15fc0ca8c490a36168615d8bda8aff14142148c2a832b18242ed8631122624dc4a08bdb20b621b4a0888770dda0d2c4398bad124e44b46004075802618940ca8074842f168426041958b62078203ac3cd00260654282861b00ea085c2e5407580260654282861b0bb6094c2bf8983019621cc2f286ed0b8e18044c7941100ea304a300d057133a4fc4442829f026a20ac2d286148aff15fc4c145cb88522f3a0cac3cd002618242ed8631196224d44a0878d10da06542ed83cd1c3a1c7c2e54195a0ae4e2c0b78609216e153c9df87d3032a180217bc0130c4a0f442f9809d109a185c17b83ab03be254c84342f780361824337801b0c12176c00983cd0cfa0bdc3188913126a2ffc607839926c519f65948bd917922f2c4bb839d26c624d2337cb3f18922f6c334c50912250bde282850905ed17ce00985f327ca139a2f9c013109a102c2f94649a75e2f4a30dc4291851185e86893e28c2b267482b938b110a05bc9374601869610122f9c6190e6e40b4257c7510e9e12bc36b871c8bcb094c01745d79fca0b9a2e5c10521d517161eb819b0766094c06590730d2e1bec26e84d724c116c6260883f0b431cc49ba457f87ae0ecc129857f20aa00bc07c80018002029a2c4c98f2101048e09193fa8b070e4c662457f87ae066c1d98253019621cc37d869710fd15f61eb82a923b2084c21d456b9ade0c0401745238196148a2a7c357111d11f61ab847c87df0f5c1f74531a8822292281c1f91ea9139e082937c887f0eac84383d104a6203c38893a10e224c4a214c1050e6e49c2008c3a30bb60042209c37322a1104630d883a88170f441f7c25322a10e3e5ca8bc3176642745de436986b60da21bec3a3088634d40a480ab06164fbc13e42ffa5f6140c0134143832e227c8b140eb8b4a050c06280ea80b32f245e98059179d03ae21f85a525064ac4966938080b31414354402780564bec21486650e5e26aa010c6190b3e0162009c02117ca008400980270bb203aa104ccd104ba31c2013c021004e006c5e88b3500264c8461a83cb04122e8c0e383cb0c0e21ac8c0850b115626e461042098c0e458c8d49195112e162c285899d0bca30820e3c1cb1775050e3d880f481d7272c021c2711859009e0108be500264c840108c350026073c01380eb0086326a075c1d504e231c2021cd1b0a623342013c013039e00845dd8013109a010c9908021038e30cc01382711842056c07540438026073c30c80210bba21345dd822f038e226482d81430b1624b498089430dda14ac879874f0ea630b4610871f008617148ae420186b24f8c3d887e9071e48e20e3c3cb0c0e403c84d862f01ca1c7c49a83ef09fa08244bd414383aa2e8a032c8070dda43ca010c201038e019428480210bb6004c0a18b69087242049908b4120b62dac11781cb1695050e10081c704be019428480210bb6004c17f932117260df42be8439131e26645a49057119a050c0e58b5285ff08040e380650a12141401083cb05ef2cf430384390742420437b898f025a26742c5881f0bca1e340b089b5168903d61ac80f48403004c100840b0402004c0e3825f00ca141401081cf109a10446708c8d042d080600981c700ca141401082ff26420bdc0e785db087242044c7899920ae23346158201028718241e481bb037218bc072814285ff004c0e3825f00ca141401085db0796073c42682170822326417f9137045d104621f85a50db643cc371944e85ff075463742178c0e176c840898f20b6267411789951771071e0328509038e0bfc009840b0026008403282ff039e2ec45f685db045e0cc410b42ff80ca004c17f81f317b621340f98505005630aa17fc0130042019428281cf05fe2f64426802b18510bfe1e5801303aa181c00980650a0a0bfc2088c4b190e0cc44d08994882321340158bb880b3016436b850325f61e8c3ba857f13910bfe28285db045e0cc45cb884d00562e8217bd32118910a2e0e58bc2838f006c594406580ca006c01085db00260a2c0e381f305ee33c417f841319510bde009802100ca006c14581c712ee24dc82d82f6838f4c840e38b688517019400d8021002607cc14584110126176c0108065002607cc145841110d6006c4bb89371132139c0e5853a89cf139c1598b9689cf516462b4411967e006c2ed8607079618c46588935126e1e344ce8899132a05844da8b291bae244c5a3428b802607cc032801b004216c449b889908220a2c2a781cb09cd153e0e582b300362e5c48a8bd8851707cc145441180264c84032801b0bb61044435853b85662eba273c2b31f250a2e00d828a8823019400d802105150df65c9908116bd0bfe678908119510bde5f69081178d088621f82f6828705bc1be406582860084009806504420bfa032c0130042050c11085db03e60192110c5db0c1218c449a8937133a416c11081f3109a43cc07086ed03aa1c7c8708cf1125a318a205d32117dd08862ed86090c6224d482b83c900ee06e4072816f04420df62c593808443169442690428287004c010814304420bfe0e78bb0844307cc5f785db0c1218c449b893520ae0f34658938b0f1a05bc110858b0ec209d45f684c7042d088642686090c6224dc0f98bed2086167c17f83a506b619341bc8da3042f07545cc4209879e0d649f183711e35050e00985db041207cc42680eb00cb)) (q (ReplayFast.packedGroup 6 0x2f0204fc3970bce097c511925728224a3437686ef013e2ff4954864b167602ac06583271751027e1cb8283069a26dc40d88cf041a415c18e83231712027c3ca82510a5909762088c0d0d52306c6188bd70b7a09745fe92a91676098462284390aed09869548b3b107e16e44a4425d84ba3114840905f136d097612e82bf16750976163834d1ad2311c3fa8393077607245d481971bae225c130899d112a30e4124825d0806508c61f45bd97ae104460686a9183630c45e086bd188e1b2c622883f0d8e2ff49548949167616e62dc85bd20591b2e1c98d148d8f104460d8bd70d7a311c3548c310d8e16c45d446c7981a0b1c1a687f517820eec6eb889704c2415c61c938b04ba488235ed0590d5110463548c1b08224abc15d8bd688231aa483c8c4707ae306c5e086b30a36094c6228411072e2ff49f8847f919e11fa359cbd70576306a14bc29706391aa660d82b517d515de0e48ba882f7094c1d582350aee0854109817b1252422a34cc34d17391a4615c8b3e8d17408c81f84711dc508d612983d704691a1e5cf8c1702a62fca33ecbdb08722eb2337c66f016602c45cb466f964a02d4594465583a62c9a328c58f22a519260eb8b9e827304e4287462983a22ec230dc7a9126118560e88bb68c030f049f390e1124e229486d45ff919e0d4c43b42a782de0a9a2f9cc410bcb31249648c0e8baf1b5c11c45cb8bba50422e0c1d50aa1016641980588aff35e4267c12d126e226449e42c98fea0f2c05c88cb0f1e1e4c16444bf86ae18a2247c1010e6e4de407090c4890b0f5432643098c8a06d202cc2cb07b61eac2a08c5f06ae209c393872d0b8216bc02c430187621dfc6a4835705964d2a09fd3d70b5604fa028c3d9076606741298050801f0eb40ce83d906ae0b2c7db93910612497c92e830109a6003a23ec8ab134a4da220ac89920b60df21b3c78527a10d06a1e9084862f188c86c8735020224cc19e8364860f20cc39a85410d8d0bde3fc83df2486094c1d68fbf1f3603e440a841512c61952164c2c9117d070e41f85b2801f1a2c007410d815612ec2eb40bf8bf2032c1d982f680a3014437d870d09ba135c95e40a786ae0b2c1ec8955258206140bf86270a7a1bc2028c25307b20ecc0cd907304f2249405f80a7071a0a940868050821337042fc81c3037e043c084853d08763e5217bcdc1036a056417b843b05863f6a17bc0ff042f022c09a418b8b1617da0add1a509ad04fe2fb87090dfa134a03ac48509f901663f6834306821b4491840138026371c02c8075182a11f40098059186a04fc41f82170026139c00989bd05ed04fe02c8075182a11f402c8075182a272c619818b180e0e5c303813f185a0c1c5d181c91776010492b86890c6250440ad86ed18421b6c3a6871f06a24fea183c059027e30b41838bd10026062c6038075182a30cc1cb83c10c0e1fd40cb848f09160d9c2148347240620845dd83170e3e4e94201413f80b20c1c5e88075182a272c619818b180e0e5c1e087f5027e2e8c0e4934f17762fdc0cc9257136e0b1ca0888cf04c6225209fc05900ea3054619859f0a260c1c5e880130316301c1e0860706ce267490188210f1a1c7c2148bbb0c3a508409f893288530d9c1cb9257063a098c496430780b201d460a89cb1866062c60383970c0e004c2148c2d060e2e8c0e48873123e2eea183c05900ea305424783068317016403a8c15031611f600d8b35057e2f420c5c05900ea30540c5843d85762f42214c01f0025062e0098059186617145d1818b185a4fac5fb841187ce0e2c23e418b8026094c1eb805900ea3054289859f23f22eec9f89055119e084c1a3881506a60f9c5fb41838f620f5c0cd83af06ae132416592fb0a9e062c3cf8239030614dc9ab9377006a0c2412c830086bf09641b985f9036a15f407e843a85ef01d44c142099086252203ac059002601d42f98b350e6e142c3288c20840321341e8915106be139a03ac05900ea075400d8b35057a2f4203ac84d002602742088059041230d45d18bf70fea181c0cb839b0c6224dc44c905b11fe4ebc09b80ab185a09742cf8c33125a250c10086ed05be301c84583c7269a2f4202cc075002610a402c85050a1210f4599405980ea004c17b801300ea504c2148059057a176c59f86070c62244c49b8941113221b46eb8b25039612fc598405980362ca45ed860700b2072c1608bcc80b3007c21e801b0c4a079404e8058897f0e4c15f8405167a2cbc1a69289165910a603a80130202159427342f78e7e044c416407580ea10a45db82f700362c9c15f8bae85ef0bdc6e3801285ef01d4009842905ee12fc5e286070bb618c449b88990a362ebc6eb85b1172912fe5e28607178612fc5d782f7122512fe5db855505ee0e5c30389e50bb635cca4c86310d5624dc4a0905b10da201440387550dda1bcc37788f910e625f45ca83070f3910a60f9801300ea2f14303842900362c9c5d78509232a2e540cd80b30bb619a45e188470bfe37bc8ab86310dda24dc47d84cf0942186439b875b265a12fa214c075178a181c2ed801305ee10a4423843f03aa2ebc31888e1172910a6009807505ee2f143038bc30bb618c44898937175e07541d3907b17290bde2828429177101d60098dc700e906565ec8b97179209c4324405980b22e5a03ac2f719720bdc0098075183e) (q (ReplayFast.packedGroup 6 0x2cfa040cbdb189230045d6909d187900ae010809f0056021c128884b04a60204091836f115d048e0408087036e048c4258c1504a61cdc43488b5021609bc3a890eb18261b643f18c17013219ac8e784071d8902060db812303ba0f5c091808104a60ecc37d826f9096098639b866484a34abc5db4087810e048c1608b34849f0d4c5cd414f88fa3a8a043c25311ee3e4495787370246212c45a874f0ea21bb43f1814f0bce021ca08898f049e0b04593424f933a415c9f893bf110a0a7c8754087967e021c0ee414f85822cf2091c73704a604148a882a909fa0f5c8dd402b8042027c0158122827f1b5c3868752824730545f2814f182a0ef47c88c3303ae2e8c4258127021630d461693eb17ee0eb40138c2f0c16048c1a58187134220847e78d9f0e3e1e34603813f0cc900ae010809f049e2f8401582b7166100ae30a8be103ae0fe460f884b0c1e0f2c0858c170056304c102840704c22684452938b171205bc128874f0ea61c7c39786d710460fc43c6826f0b461f72137cc130216305c0eb8b9f1f22307460c85110b1e3a8c137828918061f8c5f983ad027d09461288c190b46150c2e3827484a32e7c7c88c1d0a22163c7518c0305122fcc1ab825085131db4299426f81ca079c4c6828d12de3fda130cbe11f2230740eb8b9f07f2307c0858c17079600ac609840710960814309860f036e0e8c0cb85e70fe622644858d35034e4ebc055814917e621e41d68027183214442c788c70a5e128425b84bd0ece20d4812863b07060c3c185826f06ae0f8a015c10b182e212c30781d7173e3e4460e85ad005643cc36d80e118321bb4386871f0ae214443ac826113422294411936927161e342af8c030d3a0d5c3b3853317e5098660b83a3032e179c3f9889920b6231c69a81a7275e07ec25b84bb029214ac5f9876720420eb4167945284bb0e8c35c424f849e0ad412e40878766049c043425d85822caa127c021013e093c12e82b50c51097642581d71f22183c12e82b517da2e645ef835102450976307884b03ae3e4415a8bed1732048c1a5835317ba0eb425f825113424c0c3a74123872e0f04091812084a30b2c92e83ad0e02134c12893c3027d0946165925d0e02134c425866509be1d041a282811d8e1fb495f85ad229d04fe165813e849f0fe4241424d8ae2199209fc7771b9e3edc9c88f12813f008404f824d179a04fc15e8b30810f042c43485c318560bf404c8086849b04fc15d82c11651021e28380871d9d064615f8b3e827f04fc21e8c14827f04fc5e68191183a10e4324419191ee307c0e88bb70be221140eb8b9f0a86064209fc1d111ee0aec5ed8baf03ae2e5c1ca813f17b2212c12686110b46150c22d85bb17a6379444b898f1a6a18e44a192a5049d09365ec8bd5021607445d788f717b64b245e58bd327d62f241ab93bf131e24b44a18767049904fe15d81d7172e07445d785f1108a13ac2a18bc917aa09445e985a9027e17dc3b48bca84a317a447b8bdb03a22ebc30781990fea14449d7889711ea1284309902c840b3ad478087528323375c0c88896827f16a409f85688323415c5c480e50e6e210444584fc813f027ca16414f85722cd204fc14f0042027c0e882050322212c2f382af179a2f6c5d783971b7a504494687670c26042c0eb8bd3172e09345ea85a30a8616ec6f288971a6a18e4261824f8a56410a126cbd327d62f240cc860f1096179c3f992c90a222f2c1ab853528e62f3c20388b3086a12d495288f5112e34d2102cbc70872075c5cc419183a2053c0eb88390b9206445e3842f17622e645ef86f7112e02d482b92eb1d461d9c5f4861b0b460ab43d483130e4e0de43f289c90bad064615a82af1799027e010809f03ae053c26a84eb03222fcc0dec2b1179106462f8854310960ad45e68b9f183217a46eb889b121a042c42081e7182e304c2c5815310c1053e60a8bd105622f92095c9c7112d027e60e808597b20ac45f6402184a20084957809f04a2008401d840b16764aa45fe83d1074e2f049e08c47109a185c8438c0d0696064416389a3187e2ff4622825318621cdc00f802b16e230e461386d90cd619843b68407010e1e2c76a406b912e251a01dc847087d008604f8beb0042073c15b8b3a804330c412e8c450bce1fcc5f5809f04a20e9c5118bc103320f240108b3b255203a45fe839d2642311c3079181114a229c4558899117a416c46189a526122ea44268617181a0b1c42e8249049a093c0de806b01d630e4613876d0a0e501437686f304fa09e405581f702560bbc14480850076053c41188630f2a1e4432f41bd981a2f041e48c3f24421e5c0de8295065500865f58bc1079230c412e8c450bce027c12883a700422ff4102884d06b6075424286b11752311c1bc837b0c1e497417f8c0d178230fc9108ea3082a2292102c3a706aa075429c8ba9188e061c102402197d62f041e485e70fe60e9c1ce884d115207546068ba9058e098462382e5181a0b1c0108c39069e3d4a172cbc10c1e3034163839d03321fcc61f92211d461e5c22188a5064a226482d885d05ca23fca0282491ed909864548c0d17d62f041e48199074e07cc9938c3f24420d2c1908ea284bb027c1288847081d094604f825117ae080415e8b3a84a32f5c1578bea813f30c460d86a90822303412e851b060e3114623809f255e) (ReplayFast.packedGroup 6 0x35b434d8937013e226421783ad24ea12fc5f640f18f0a03c40e18bec81e3181421c8011178e26740078d9f17bd003619581c9056a2e6415a832b001a03c40a2862307c2040c89c8277086605bc0168be717d219d48498d6c81e306740818621265e053438f801501e10536081932f0e5221d4310913907b20b2c1ab8277089a05fc0c286db067605343f587e70912013a0a6c4f1246a134a078c5df05e61054016cbe70b1a2fa200ac72f0952149c2b8845708464cd2006c2b50656005401680f107c21fe430e81c9033a040c89c887d030222e413b86710892112c0068d4d0cda1d8410f92fb06760f940a68135053a0c343ef8266829b18740819139089207fc0a643e5881643e200ac1c908360f943128014883718740ce8103233221f438f82f30bbe00cc45c8761082b426c5f744119bae2f520c0c62307c2040c89c827710fa37120a6c0cf0206518c0c0414587c21fe42fa814d028906260bf8992805b0f842b285990f720624016440f8bea16d2205c0490269101e2d5865887f317742c5858d0b222e9432c8ba0876305f45e740a38aae23d2023c5fb076249e49ed9345009e165402380a287ef1e5c65843e38f4a4f120c3c187126d0e3e6cf899d00210da61cb858286570cac1b4838f16562cb493a827a871f1f1c1f28625251207921b4cb3d05722fb219fc53d067e466489c870b0d3d0cae19587ff0c4a4adc1b48bdd16562fbc0e08603071e24dc82d94370ece003ca19438f8bba25dc6bc854917ca162c2c88be717c62b740be8b9886d30ae4596838f126e416ca1b876706d10e3e31287ff0382180c2a48b370f0a0da6007827a86570cac5ef82b9165d0cae94b832b17de27cc1a8836886fb1434a1943698c0e0eec1cb85dd1c264eac47593fb0d06233c36e899d24061d543ca890686570cac1a883bb072e17743ff86251c264eac47586ed119e1d9c4ce86910c0e20846cf871f0c06143400992fb0e9a1b5c368823913021d3c1c083730fbe486219fc5fd0c3a12a429e91df09f6112c060432b97ba0ae4596432586c62fd2191c0cf0e26124c06d4319981a311c3cb8c3e861f491c78d426384c6217202dc5fd00b50c2e4d0899d07ed0bfe0b690cb0846235a177c2ef05fb0bf4237868a85fb11a423a84771da50bc677190a908c63b62177d39f1dc1031e06390dc808b011419f428d851a000c176c0cf1ab10ba62fd870f05e10b964d088a50f6d037639b80dc81931c3c41f85fb101a1dcc166871527b63e742b880c90c561d22167c8a505b6501a156c61901ae0cea154c61904310a7e26086d1107e2512146c6b30522000a144c83f0bf61c3c38a877d10190a1630c820684ef040c47342759bd605b2102c3dd020206743108d7d095208140a2414d87c2040c473814d030a05fc19d426f82ee4ae4751405b80b61b7a12ac1010aca18846be84a909fe06140bf9139067642ec28e90a108361baa128c42509c508162ea857922710516310819d0952040c47385d5028a42520a6c5612141005e0a6801683db187c082938280b71864066819b0952190402d41e7907e0c020cac0ff0069048e1a682ea8217228c75140eb84aa3f6a043c1eb03da225201cc3cd007100c61d183a1172d00ae1ce83a31735009e38f8974804320cc85f4003804200ac001806700623e445f281d317764c840ed8b35186a46044548c07114a416c44c860f079230cc1d3885103b2042c5d18c2d0bd64ebc5fb86b106b6009c1bc837b0aa205dc1be40319152076c0e98f9110a24c840ec810b024600c45ca8b2717862ed45de81970bd24c2444b8087004e03ac5d98169040a2ee40a985070fe1021e4ce87f50c261544305851126d223d438f84a10d4a1d4427c808192d213fa018c85103b622a49908123027e3e44040808700624c24437889717be415c5c4938b1d4603940b785510b46079c2a382750e521b3a018c08710a23e440ec81db03a622a499081230c1e02041e6810b165e2cdc0ca85a3004e03ac0f38169165a01e41028b330b760b1c3b68443080e00c417683191eb106564548b2f079a154487f94290f2e19448a98b2d1666162c1b4408790a23e440ec81db11524c840918081079a06643fa810b17322c945ce8ba52302229445589a5010e168c01380eb03ce2e6c1028ba10b760e741638507080e00c442e82851fe9021e5ce83cd0aa2021c0bb93690ca21c7c3528ba082472cfc15b8bee813f2f7c3cb8be8810f2e743cb8ba681032cf415b8bec800700ac01080030102048c5e881db166a021c0ec8ba3186639e444b905710a2074c04f89571775048e0408003010e07640ed885104a22e5c594812317b20654984425190a2021c0ec81db013a000c04082511bae225c82b81d30216027c4ab838e84a30af45924081810e21441d585f1210e0ba40f34003810e02740ec88f7186a000c08580808007076447b8bad013a21441d5827100064f948438767069609da0cac89720ae2e24072809f8c261cdc25784fe810f076c0438bd104a22f92043c1db03b2021c0ca81d3175e027c5d841958cde06541378bc717da10bc5cc8b2b0dee227497588fd0ece042c5f3909d24da2f745f1835b0a6909be1578b97165221bc5ec41958ffe13ac0ca8bc7057a2caa0cac2af032a4c7c594425185662cd2091c1d3175d027e1598654810f4c845ed8bef0566))))) (q (q (q (ReplayFast.packedGroup 6 0x824016420f9772164c5de4209838a0ad464a41ff8bba177c62741c5930632e402dc05b044a1fec2e8870b0ae107062ee865c837f17742ec8c9c80b70ebc02d41ad823a07820c3c30507160daa0c2c00d1305060630c90fa82f30ac45ea41719132005a023c593008d055e1d681870d85051630485dd025a18bc49a8937063a22641328d348273141444840b5816a0c9a056c0630272069a01fc60920ae4e2431981bb19121ad40b88144802f0e7c68480ad034e00fc00b402d97ba00b40068bb126422fbc426815717d24b243238bde82af4c845f7884d06b60e9406f8bed0bba055c0ea8b990c9a0de46d1822e82af004c30489f31656006c5e3849b06c6142c5f1414787aa20dc326402d801a189401681e0828b00fc003402d801a2ec45f0928917da055c0168bef028e2f849448bed02ae189408e8144805b2f849448bed02ae2ec4312805917be00b49a79085023a078c5f48be501963a8c2988bc6805b20cc2c5802d0ec21ea418982370db61c9c10f87e482af17745d88609077e27cc31286c3081245f449a8937133a416c2e594370d06055c5f7841f21361d5435586dd11f216da0abc05906a22f7a0a3c01317d200b49648add17bd051601683630ec1047640081e280b320cc4c3805881731bb411240b192a2496c90f407d83360c12007c5fb04110036007800d028a2f72006c00f001a2f82007c07d039e003c0068bf280fb003c006807d26422fca03ec00d001e2fcc1e9884d01620e9c1f9807d05ae203c3b987d912b901f6006800f17e602c41d383d3109a0fcc0e5801b033a02e42a687130c424bf40c0813f06ba1d4c3e6857123621f6408e82d51f3a0b0c03e855a8163003c05840b997ee2ffc5968c01122a2e6a058c2af056e2d5a053c5a502f1029649b8548801f4a5c00740258f2e02e2007c00d001e00940e781c9173d0096007800d028a00949448b9e804b05145cf8c1f079630742ee8b31014a15440128c15035a14245e68cb10f1a1e5c0538c02804b02940128625066e16446298c12804b0f2c01240a580264bec18d918d0111009684d871f030a17f48c683af033a188425480b1265e46e41c1802502ae35140da81c5037e051c2e6838d014a3e743a484cb009d06168c6819d18a600cc3108684816314f499740898c3a0cfa021c58d1749003e021800d0c4a003c0928607039e040c41f9275060202242d989491806306460b8337131a1e5c6cf85110866245a007c043001a02c40098125039e307460a8c19001e305c303848b087215246cf8bcd126e300c1d684be801f1e14303843900222f344ce800f029b367c60140b18086177c00681250796073c0584125839e307a058c0830c4a257c38f909b066e0d8c5314083833a188400a895e808f142c3164043801a011c00985df021e04940218b3916621b9c59b858d01721e5c59788a903cd010e3038013008614346178bd50a124652021c607010646a48ca858d0a12010a041c3cb0bbe18940a6858d0086142405889771c3a32c449d87971112020a021c043182905361e586070bbe189484d80b90c5e1e5c49d8889029a142405880838d26020c353927506022f2a0a6cbd1182a22a46034125824a05145984125829a24540a28c14821f0adc59f40998f0a003a023c1a3008e003404c810f024a051460f41818952005487e9199237225a43a640478c4206742208046824b0f2c3fa84b30bbe065c2a8814d074606046b6909b017204b449b87210e461e3c09241818c4a162c2c68591030a06040a2833683031c4c310819d002a05f42558181233106161d88bd2829b30740a2c3d30d61043e31081a3033a097c02385510c0a043c624814d028a05fe2c68c3c829b0e7c2ef85f5028635b449b889920b6342435788068287162c2c8817d1855043e0ce81a30c42097c023855104961fd41e5810f029a050c09dc3cb0fea092c1cf85df032e35b484d80b9025a24d449b89410e421e5c37a8895113204a4164813b034d050e12f86250b160cdc2c6814306b6213459b86db26621fba0a6c5510c0a51a40a6410f879606740d1862104be011c0bf8621033a00548cc810f2372068c12f80470aa218141cf85df1a8a1e140c2858b1ada46a435b884d16610616310819d02fa20240c0c033065105fe1598b3c8133003404c801b17b6067431080af06c6108459f8c2b2356142c3514145a3522cfa057c8b9002a174204cc19d0346188400d8047096607041b18033117202bc5ec8bcb07460f2c30387f50bbe068c0cb8099213602e4317812d0e421c8c3c88937024b416c09488050d06140204cd2fb0382006c2c58a6302c20d6c426858101324a6c2b88529041e088c7618ff323f60492057c19d06c600cc45c81c10796181c3fa81a30c42006c023824b028a02bc0a191a9165d050e1cf85df0b16298c0b083a506b621340a1923d0b020b143b39218815f06740d186210036011c3038363006622e40a2839f0bbe02bc267862e815f0704531835b109a4a6c0574145838205141ad884d253605fc5bd890919f505fe057814da3522cf2057c09925f6006c0d1858b02c216041078223015e15c429491fb1e1905165c28a632351003600682b517b903c627f85571f75027e067871328fe036a006c2b50656003404f81c91731027e0098be5013e4a5c5f7409f97d2177c0d180f1005a) (ReplayFast.packedGroup 6 0x3c19d82d9001e00dc04e801703da0ba4a2f84b301c603f40a282178b42307a0a2c7f30c5e24dc82d893520ae0b6400783cd1aaa4e2c3c6816f0a9e0a741cb85cb286e01043418c0b01430664317893520ae24dc1e6909b1aaa2e249c581290dba1aac3c785631206220c05084a681c70ba4a2f82d9001e00dc04e801703da18bc49a8bc318920a94071401785d2517c16c800f013a00dc2aa8dc7002e060c07187f301fa066430481470c5e08fc49b905b028a307c5ed8c1106d2098c2044145828e02c207ecbaf05762eda071cbc317b230746248c0f072601046bc4017a8be038c01880fd0c1218bc49b889920b6201c00b8bad127a2f6a00bd45f0c1218bc49a9057126e066401887f3079a005c9c58b8902522f3460b8b9f00c6051207ec031175e2f142bf8b9481c72f0c60e8017189102a605480e3019a191407e821682f30b246248c1f14622eb41df817884c7172c18a8262802f517c304862f126a415c9c58b8900c60f3449b889905ea059c020834b277e2e7460489ff002e2f2a19ec62507f9096604e8258867720cc1ef873521be07fa19cc73725e901ee03d8c2886270b0ca2e85a683db181465081ed0a2d0a961eb82cb08a5055e0098157185d0a7614e8c1884b300dc4c14189980e2f2c8408c0e82c7058c5dd4147877e0f1460140f9802630bc2088ba681bf2eec5ca8dd7175d02f607e895a8153096407c84ad017a02a203dc10510f901a626487830eee14dc171845709ae260201bc03705b2003c0ce807a806f00dc1ab8146806f00dc06f82d9001e02743c28069020244a4842944c80d30b640078d7d028e0b2c16c800f1fae00dc0c4878507ba01a401a8259215501a60348313054a0aac19e864309ad0cae2fa8ca51a260cac270425584aa304c9fd8c2a8657145422b42c58bbe176c5d1404ba75224da01bc2d9001e0f740258101006e1cdc06e81c91afa454427e838106e61b247e8832b05890c6e63880130c5e1524a348c2d174a10e45e9404f809e2f6a132c013022709945d3407b84a60f9c03d404f986a244c624404b85b2003c1ee804f022642ac953833907020dcc025404f85b2003c027835726fd013e16c800f02260b640078339255e1cdc855804f06361d4219cc2d9001e0f743c1877709ae4dfc155825b0a6d0cae3c1877705c6135c201432788c240e2025c04b19090c6e1c0837306190c4e1c0837327210c363469218858b4e449c94255929e3012102cbcb1b3e2f6a0a6c14d183d056e2c68591184500de1ee819d04a638b41d6815b006d051e16c937f001d037e16c9267001d02b66cf8b2e80b30954102400f80b20e940078605005a00341ad8147109a037c056864703aa19341648379058a152431782c30b1616443c287ef0db60b945dc42c5926a24dc82b82c51d4617946d18b9c815b189405681de8237198c33087ba815b02b41d281550586152449a9057133a046c5da8d9f17890c0661a814317590bce2c68c2c85cb30ac9648c0485af24d449b90571e3622640dc8f7114622eb4624817502e6143a164c5dd0bbe2eaa162cbc31b462e52161c12b1779046e75187cf165d03ee2fa84a901fe03ec19d8251006902b6426835b074a4d641bc83f280b3016415a802c80b300b40068bb70792281400786050aaa18941618c1d0bba0b142c5858d0b220cdc60986db00b2307c9648c03016e2b743c68b9f103e450469e83a3265202b202cc6db0f0a2edc02c8833180608dc1b387e502ee229c1a5878d1186046a162c3c9058630742ee86050c4a18bc11f921f126a05dc0728c0306ae016460f858706721c7c3cd84fc858749d40f384e5053b300c9648c1e81c70ebc07142678fce1fa436d85ae846f2edc7518c0282af301c9648c34825730249648c3c801f00b4006812b001e2efc06f83a5264208dc1ad884d0c9a0de46208da302ad0996617826517a908de0078237174d099621c8c40846f04ac00780df0b81087e8cf8dd68417416c11741f3a5f607fc2b8801b8dae1c2c3a9400f801e006c009812b03aa00b41e4818703e6162c1ad92fb109a1604104c57103fd07ce009829118f2487c072835b109a07ca00dc01b025506fe2548619037d07ce97d8619035e44e41328570837f46e44e28449015f115c8ef401b80260a4401683c90c1218949908619041602bc00d81b1037e18bc49a8219167d006e99086091f4622ac4d28013003607cc97d884d0e3e07fa0f9d0e1012506fe2c580130c122cfc0b089dd10f9029e4c08238801f04ac016800d109a004c00781f306b60e943268379043e029c5e281bf0b16083c2c08785243106fe00992fb03fe1c7c0df858683ff1d3c3a886d108ad07161b1820e837f06fc9a781fe825700b409582b5183105e61d18609243e08fc3179091015904ae009802d0412071460c8517046e05c40958801174e1e040abc2e5188504ae0b8823705d205e40ab8c431b7a04aca1b8ba7260214ac61b4171906605c20bcd44502f108de1748c4082e312a42a587330c3e3e7c3d380ff09f21e846a28236828b18241d185dd0c5e05140b8893683830e8c21b415783820f24304840908020ac41a58c7f02ae330a132c6d7241215cc2c0423b8952186497d85130b3e17d40c6823b08ae08e42b8893e846f115c3a442238b26252c62a41c5801a071210fc37b06de3dcc2864209801a)) (q (ReplayFast.packedGroup 6 0x2094621830d2919023608186210652149416286050c6224d449b899d11320b6c5cf8c1f183a05340d483cb1c3a4d0c1ec80ab01220234473833302690b6e16286050c6225044368937113224d429283bd07d20cac0cb81a7061a0b6c17e8c488657005c1274329858a004c5f28be917c22e645f78bed021618141e0819710061fd49f380110c5e1c7c078920286432fa45f08bef01da2f7a085c94110da24dc2928be117322fbc0858bec8637003c0068bb2862b1c7c862809085bb0e540cb82dd05fa225c4c78fa70c690b7616d82dd248104a64d088a5126e04a46b6430d873624dc7e2894086031c4ca00809e85fb0f2c3fa83ec85d30e5c48d40db8e26036c17480cf0c95065605d8194850f17743f983bf0c1206641c8943f0c620a1c49b894110ba416c436928d05ba4842023c5d9008d0bde0098c1882f7066c0bd40c586c60312132c62104c9048e1c8812285eb004c61742eb8b160bf2174c32321a50b968a687c083870efc0e142e38ef2000a16bc3ab261d060607f8180846b067c11a40eb9396000a007c2d9001d02ee05d80ea8587183c24d427f878209fa152c3c306410a7641f895284cb067419442638a12463c9844259906e159a111c39b04450956110898e844717640a9804a843f05144c7404b8c12012c31741f98c12176c10f41c5873207e40e241678c0e059a10bc183210103ce3fa83bf03321524288858d126a23d4200917d21361a6c11f84a3094a018c35580f28417082c6fd41ed8dc21c9445b896a83d71b6c19641e78d0215220b3c3c102cd07161a782ea83870f341e48cda82e345340b8411f8a12047a0d6c2c706da3a8a0c1c6f702f3263c0a2812c82eb0f342ef8cff19fa1e044d088a5126e36ac0dc855f0c5d058e3fa85910141016e3fa83cd010e016a0a3c897028b415c4ce81298ce64e2a01fc395136e00fc4674037869a00da08fc9c10c61042e9a1840481db367c82789b6815324d449b899d20b6367c0c440a1825a1bd4050409d81da133201fc5df02320efc01f81eb0639023e254902c80b74e2c0038b88806f05dc24b4017802e0b640078069006e189402d809d03c20f5c129819b0ad5016e0348017075a0b640078253006e189404780a91ee60bdc00989cb194207141a088730dda016c0a3829d0be6384c1cb8807131e266482b899d119a18cc3178f4d1b56060a02dc013177e2edc07e805a816f004c6508bbb177e2f0c5e28bb5071e2e52054c08f002e0b640078069006e148c4c1408f85b202740074069806e0b640078625013a078a02dcbc512462ed200bc2d9001e416400b4031811e305200bc069002e070c0548add006230d433e8c488063005c03481c301522b74132805b0b22162c01b810b03320d5c16582d9001e0f5c4e58013194214843fa83cd1e360b5c44b898f0c620474018880711621b6c05b878d228236ac69e81750ab205cc4d089a5119204a425a850f174504766198bd91bae2eaa02dc037002e01a40e180a915ba042c4e582d9001e0274290805b02f1042e5dd8bc3175e10e45ca40a980d2070c16c800f013a005c0098037023a162c0548591023e17cc0ab829d05ca05145ed8c11021642020a2c6db05b2003c19792c90a12139c597411f82c62f149738bb48153004c5df8c2f188631040548c18823b005c03481c31396004c01b8ca100b618bc5e28c43118a3042034c2d9001e416403440b5980e2e746eb8bca80d30b64007809d042e0b64007809d002e004c01b87790c4a016c19b806903360ebc9449469016a0f5c16583570f3e14dc9a5830d065902d600980fd02ae0514054cbd50d96302a034c037002e004c3bc805b01fa0b64007809d0c4a0cdc650806907ae0b2c1ab81e71e36099449a831a80d3004c07e8157028a2e9c5ea80b51815016e16c800f013a005c0098037194218bc49a8937133a416c02d928902c60f3411f8dab02de1e342a7829d031217842f9405b802e004c01b8ca10c5e24dc44c8935133a0b6400780f901be4b241e6823f1b5605bc3c6854f173a055c6eb8204802f0b64007833b002e0b64007809d096600dc312805b0f0a047405481ed00d20c046214069802e016c3c28625006e0b64007809d023a02a40f6858b044608ec08f82cb09920cac21180690f4a4f0a08fc29d035a164408f423b977e16445dc42238f0a105c0be832b174e2e5426492c9173907b62c582e905b2003c01b8bc3188217cc2c8835704aa30a2054c23b00b501a626b82cb06ae132426d845705c6260202dc01705b2003c04e80370c4a016c0c1806903da02a40ad838883db005c02d82e905b2003c04e8625066e15442c68bd3057e2cda0c1c17f188501a616c800f013a005c312805b066e00dc07e82e928d20e5c0f6945f0b16060c1eb82cb06ae01a478d8897126a263c40282bb17a6088c12ac6db0fd613c4196418381fa047c0a2c58d0585047e5d38bd50852302a07ecbbd0b1a2efa02dc017006e0b640078625038a096421080fd05b2003c04e80170c4a00dc0e2825914c6060c8c6814505d2517c08f859317a60afc02d8b36823f0e5c3048bcf180a495c40386ed057e2ccc08f91b10d1e1d3438f825484b3027405481e2838b0b6412c800e835b2f3c60284291741051600b8037038903f617480171876164c071c3631851005e312803705b2003c04e81ad05b2) (q (ReplayFast.packedGroup 6 0x214a228bcd02c602846098145131e101a042c037173e02d460e81e7182e0e742ee801b176e307c3028555004212cc0548bcd02c602843b78174806f02d400d8021006e02140f780b70b4202fc15d80ca814317743f986050141032e07685dd004207bc1c88bcb028e17fa05fc02103de040205bc021010a07bc15d8bd8810b008404280b717de02e6a228310816f079c2ee8021016e02fc5f38dbd0172504205fc5dd0722008405f8ccb1b7a107415884070b222f3a05fd445004102de5d880a9085502160109445010902d600d80210c4a21540f040378c4a078400dc02124ce008401b883300360b8201bc1c9002e00840548037016a30740f38083182d02d600b81c9015200dc05a82b100422f640f3808317a500de01085550c4a1c3c2fd82cd107e00dc0b4880d0ea616bc0ad8f190fb23da44829010816b18140108b990bbe03240858bed0a9218bc17c8be70b1605f45f140a9802e0c8c01040a380420fe45d5403f97de2e644018bec806f1c3c41f90f2804300949908020804b00dc0108025002600fc62180a317d207546208113277a2e9a051c021004a00fc01b8013188607543048013002e2fec620839d079a0bd40898ba70022415c4ce88a90376438414b8c0a80cb0e7410b403f8042080401081d5006e00840128609007e30d45d68c49002210e482b8bdb1d4622a4608403f8042213400b803701d60094304803f02ae30cc1e788a902aa0d640158bd106e2058c78d8c21131e019201fc021006e0094304803f079e22a40aa835906e23c6c44b898f023a42040088b96807f009496480370c1217945ce8bdf138e004201bc02126420084100801700420094009803f17d22fec17a8c4307921fd401b8c0b04e20a7c2a98c37174e06ac5ea403f806e008401281b702ae176c1388313025605dc2a48937053e154c44c80b4806f4f94010c02105ee00fc01281b70e6602dc60e8541024e08dc4518030804300fc82c803f002600845f482b1024e2f52010c017007e008401682b1024e2f22010c025007e18241c880370146187c01088ee8147049c01fc0bf007e307c2d080250c12004c621801718020e4401b83ef182100fe00b803f17e60bdc60a8025014630741ce80f1007e028c60e802505ee4b246018c15017e182485b85c500222e7a051c03f004a305417b80bf0a3616c4051403f817e005c0128013016e03ac01f8bf7185e055c1c8808d828e11fa01fc0b701d602fc00b8025002600fc5fd8bff25920e5c5f880df028e16245e4403f816e03ac05f8013011a310401f82bb17a900fe0128013007e2e9c2e2887318161bb4174403f850600943048013007e032c008408d872202dc07580bf004a182496480df011a03cc0548189043e18ba079c0250c1203ac08b80f300260aec07e4147828a4efc1a5816681fb0f5c8a8825b0e6e04142a280dd04261cf427e865b17a6351431b857d06be318419640df816e03ac05f8025011a171443985e50dda05e4a0840cba16e302a05fc017004a004c04680b7019630d46218bef183e300462482b103ce0a1c5ed8c3d0a0a02fc61540cb816e03ac04680250386005c0658c1505ee2fcc5f08c1d03ce0e7460b80df01e32f340c1803081bf17e460a80131b8202fc2e78c1302b214140ca83151c39032e05b80eb011a005c012801301962f945fb8c2f18660ac40f3841d17a230b42c880bf1841032e05b80250386023415a80eb004a004c0168be917da0e440f38be70196085c5e340cb8bf2032c2e78dc102b202ec05f8195026a10ec5f180730a0a219427e40b7853e0232051cb9f179a375c0a381f8811b3d2c012c08d264202340ea80a3178a2eec0468b95004a2f0c05b843911522eba012c0a3011a00940098bbf075600ec06f8897133a367c0aa8bb4804b02340ea808d2642028c5ca8bb1177602345e2884d004a2f0c05b84390f662eba012c0a31776176c0098bbf011a4f941388bb501fa0092051c1cf011b028c0788bb1011a41645e2408d814603c45d8801717662edc0098bbf011a03b45da85c502030aec5d740f181462edc0788bc50562049c5d740f181462eec2ed801717662edc0098bbf011a03c45e182b103ce2ebc5de80cb076602fc2fc8dc1036a08ec5dc81590b0e14140ca831481e30a7c04640a383920232048cc1703ce3072046c62503c2005c0098625011a02445f98b9b17ee2fec9578bc90872375c5ff889711324e644ce89371802480c0148d6d0f1a062c5fc409182024abc0488735062e4e641b28933065605bc10683eb17962e746038439181d02469578101058a004c04881130656037439b8621205a13f4250896f01e210f415d81970c0a2f6c5ec87f507821b6c9f38011103e028c13f40f1802e2e8c5cb8bad17561bdc1e0824f1c250246009883f091d023618d9297012203c41958525011a040c31082db06510cae60a8bcd173e10e460e42db8026044c3028703062211141de82b105b62f62078c09127aa135415a8c1505ee2f345cf8c1f1bae0f2c44b8899133a24dc31e82f9107e1c7c0708c1281234a5c2a985250026040c3108329011a03c460c8ba718820bd44128c430662181c04840f18c42040c1628605056a30545cf8c1f183a0cc400881970fea0f2c4d089370c7a207c317871f01e10b6e198809185ba372a046c2c50026023460c8ba71882) (ReplayFast.packedGroup 6 0x9e0bb80098062011c00480a9074617740078021013e061c00d878117f6268445288d121c22e2410386010e3e039460c84fd109a009c9268192813f182400780210036027c5fc8bfb09160704142409f803600842ee87f3079206649f58c37045e186410c93df06c6501c04f8bd28153002402380a90061009e4268f2b01c21bb401340a98042006c054839d01720324074c187174d02a60078b9b03aa02a45f940b98bba0e7405c80c9804217740ea82250dda201c82d8dbd045e306205ccba504162e9a004c0470062003c00d80b9004204ec6008c4327d630f42fa8009006612a430c81a101ae03ea05cc03102762eb409d81d5183e02e40104047806203a4023801b0042032462091690b35032600d802105220bb405f8bd505623062023c031008e03a4007801b004203242ef8c4118762ffc9f6822e81d304ec62480310036008405f813b1885011e02380310042006c037cbab017e2e9a023c031008e066c01080cd0036008418280e8808f00c400780470036008406680e9017e511403740e9a7b63102023c01b004217f406681d5183a306485084a90c321fdc17380d7218d00c60188bb1008e43a2058cbbb13862eca050c50907ed011e0188047014214ec1e5850d01621774a228bbb0a1232c43cb8bb5057222a45db40e3977a079c5d940b190b22f0a050c0310311011e5938031a1d2038c023819b006203a459580b1005a18240bb80a1096603f45f685dd073a2f8c0b18bc681d300c4312850d021a4b240f188a917bd02861e6802d0e0a2f945f68977010f0e743fa8609033224d449b899d028a021c82d8821103e04b440287930f1e019636e876b120d00c60cd80470162038c023815b00ca1f3c0749057126a219c0508d3d0f1a00c407e87cf20ae24d443382b3179d00c63e788a520b619ec09d8157184230cc2d582b901ea00c2050c13b031603f4615406582b6005c2aa80e3008e2cb403284b301fa09b40bc8b3d16520e74050406583162cf459a80651651056e09d8cb91152056c33d944502ad056e65c88a9288a062c9648b2e821b51140c540e3a1d2223402340b18b3a018e1828012808f43a403180b1021a060c0238be7005a12cc0c2859d17da37ec154898e808f018c0588183079a04342fe819b0c121f3c45589a510421c7c007804701c6167425486190ba2503c0df40e381d234f43c687cf115626946cf8c3b0bba0ae490a8c170b16056c07a8c08808f1f3c82b8935114a416c3048549008e16740718dfb0649060e09d8bef021a04ec3e79057126a30f4304813b0a921a242ce817386c61082086c0130aa204340c1802c821b004c0ca85508163018c0b98179021a2ce41e681b101620d8c0b0410d802e04320b9c0130aa2003c086cb37165a079c59e409d8276177c2ec8c7a80c70cf40098063001e062c04e80e70cf6065417a40e7805a2f944e18b98813b2cdc59c8b2d02e22c92031c0130c1206642ce82e303161fd41e6818d032a2f945f389f30a1225dc2c685110982380470e8cb100ee091c49b88830d421bb4370878f00c6039c0b988fb1216043404e419585c619ec1799214831b0b8c0c583cd0026167459b8b2b0b1a161c149921e831704ec61a8bef0cf62cfa0c4c13b178906161e687f50c1206642ec858d0a22355490f909b11061e4c07381ec83072f9c0f38bec830304ec5d6417982762cfa0bbc13b17dd05c62c68222827704ec0b8802082774a5c09d40a5913202920a3c147173e19dc60a4175979a46a45cf414783fa2e0209dd321197104e612983a7211621e438b406980d22cb2059c7310c4a305460b80b30272304ca0c92fe825318143e5411d8e6e047428c81fe823b07d439b8ad709521d44376870b25a601843af84f282271b6c8f6410b8c4a040693381de81fb1b6c35f84170b560d8424a8073018243dc0d993b681e7458c9d78cc081e3226447f40cb852a032a06fc19d0bea1c1c0c685130b3e090c31b872a81b706640d640cb858e0f1413740bf8bf61fdc9ed84a903020ab205bc10503e902d602c81e081470f243f9819703720b3c22140858e6e037408290c480733a8c0bb819907220d3416382a4806f033c38d83b520e500ae3f187528037005c00d803700564c84600402b8042006c0ea8291059200dc00b8b9b17fe00ac30284b3007215d40e78bc91766058c0508bf50b1616340be8bf88073008400d81d5002e0a4401b8bff00562e6c164860509660c6c01692c917e20f3c454835902aa2f241b8813b02c63c6c2c680b4806f006c990801b0402008400d81d5006e079c01c8085175a30f40a187991ad9021601080170036075414881e706460e7416484b3010a02840a28897131e201c49e80a2810b008400d81d5172e2f4c3c081288073008400b801b03aa00dc0f3884d064602143028555172a2f145d88bbd175e00e405b88210e3e1e040708937047635b205bc1970fe60c2a042c1cf003500de010801b03aa0a44164801718922eac5f687f5032e0e6c1e5832317b2092c0e78bc30bca0f3c1ac830f112e24d49d788ff05f230ec0558f491851006e00b801b17e6008401b80a903de021205acbf5131e101c5fc40a98042005c0169445037900de00d801700422fcc01b80db010b0aec5e44037830a006e01081710036008430284b3016a00dc60f8bb7183a17741ce81e7182e)))) (q (q (ReplayFast.packedGroup 6 0x13c3038015022e0024318893720b620146fd8767010e14342a8801300ee02bc0e582bd175d02be2fe819b182e2edc9b2933d0c3a00cc0ac815f2182259c25684c480ef004c2ee8009079a08a403b4087926a267405685dd0002013c00482830276367c0a681cb176a0f3404340ad8002023400a8117001230740568551002602bc2858339185102be04680150002303c05c80ae815b023405640b9809e0f1c0468015022e002428681ef0f2e03ac65840a1814203f45dc4001802a0b040004063811a018c07e8c1280030004059c3a902a900060008015057a2f32057c2bd17b100060008008815b04ec2f2828a8143005c0718bc2811b0234048c2c10029023642a8009011a0a7416b408d809e181c00a81170012146c70084c1111a2f3437680b280eb072c5d9404f801204ec0278bc524ce04ec0278bc513a204ec61a85db002a004c09485090c622504436804f178a005c6008009136e304402882bf17b5013e00a813b011a013c0f78008809f182409d8015022e00240098c350b3a176c2848631126a415c7518c1100ea000402740758276005408b80130b3a30d42ed86090a1218c449a90571d4630440048075011b0af45ed4075836e045c31281e307ae0edc0cd82530df608d43fb817b066a089c26b853f01a21a5a000c3b303361dc439b825307ae1bec83f82150002137413c4015802a008400485fd019a041485080b70e6e021403a813480df0a240104063802e02445f94015833600540318b390026072c593806f167a0c1409d8b3f00d22cdc3e28dfb04aa0582037c01500de018e00a8063002a0ea409d8b3f25920554597406383962c9a00ac01501422cf409d8b3f16620f0430380690aaa018c59b808d16520d4c2048e1304da1bdc07e8b34811b2cc40318b3702762cfc03480ed165e028459e808d02122c9a046c13b167e01a40768b2f0bba0e4404680088143028459c8855002502865988063111a2cda031c13b167e01a41c885d90b1a011e1a98166807f061c620401580121cdc0cd8b390026003e30c81af02220282006c0bf03c900260078009033a003400a806317d1005600680d300121884007819d008e00fc05680e7002a149c42681fe808f00340048621001e067401f80ad0182011c069800f01cd00fe00d80ae801b034c0078009001a04ec064803f039e02bc5f78b9917ce039c9f5829117d900fe007803f022e1434060403f81a6003c00480af017200fa064c0c901a700240e4800f001a067409d8b2b01a62f9c0e5806317c20c84084943281a700240e5800f001207245958be106fa0024006800f17c2079c5f68859286503260078009001a2e640168be681832f1c15f8be0807f003409d802112be2f8438f803e8173003c0578021017e2fa2057c00f165502b60078176814b18840ce91c9089602868dc85fd0952174406b84490baa030428c80ae801f0adc00740318a4e00540ff402597564ebc61d400f804a00c40078607001200340ce81cf047a2c9405080a5060a09c459e8781126e103431740a58c0e004c59a8b3904e22cf421c80111652267445480ac81432c9459b93eb005a2cf4037cb390522004a012c0310c4a4a4c018800f07960024006819d00de0094050801b12be1c7c31e89a120b637ec052880301062e92052cc19060a305a050c009001a003c018806f004a0f2c0ce8b2516624fac1868813166e162c18283fa804b0e742ee83cb0c0e04ec0128b35164a2cc4008819705ba0bf435a82df096101be018800f0796002400680a1014a02e400d895f0e3e18f44d08899056201bc04193af17a6111c61d40b980122cf4220827a814b2cc460e801b017e3062050c13b004a004c5928b31167a2ce4158802d1652106459b40478e26005479584ab265e00cc13240318012072c0188117001e0f2c004800d033a028402380a50b3a0c1415c80a98c0e305c6fd89730f89029600480a1014a12a42fe8621033a005407e932f006609940698250814b0024006804703ce02a401840a1801200c408b800f001a004c28b80470bba079c05480a102120292050c3cb0572045c0098517182a028460140a98572305a023c031008e029615c84d8808f00c442c82b9183900c6018800903922cc4023850d04f5011e00481c9001e003402381e7166e03b4597810904f5011e00481cb00120724023859d0026215459e404780362cf442c83028063072c004400f8276003c087813b024a0022007c031027600240068047001e2eb49f58c3d0bea0ef418680a51886050c6b640a5801200341ce82d90276144c263859f11a247e44df83e8813f04ec01287ff0026154430285dd1a3a05741318c7a808f04ec0188c490012011c60f82b1088e2f6a023c13b05f62f6c15981cf167d00c60078009004e0032016c0a5275d009e013813b004a004c5d68c35167e04a408f40278276177c2ed8c74801f002409d81c90d22068c0db813b211900260048bb100620024013800f005a008400d8187177d00b65d983cb0c0e2ef40168bc301c637ec3e28bbf131e162c329820e805b2ef45d98021008e2e549d78899126e152405f8bbe804f0624004c0310012009c04f801b17d200842ee802d030e08bc33f8be6813f009c004803117da011c5cc809f0042061c00d8be8813f00b45f3817104464ebc5f487610442225a023c8550041) (q (ReplayFast.packedGroup 6 0x226447f93af015601bc0258041078e0b1c84d88950e3e0924201807e8097181c2ef862f126e22649d7905b004201949a1801b01ee305c2078c188083073c5da4037800e00540278015004a001c01380370c0e012c1e38001175601045cf404b8c0e00046338c650782010634c8408806f00842fd80090fee000402c8b94804f011c01b8015004204ec62493eb0036009c61e4037802a001c01085fb0fee002409d80591789001e0128015022e001c0258037022e012c1e68609000200245ce82c9175618bc84d921f073a24d4020871f01ca0c745cf82491e59012e304819900120a0c2ef839b009618bc0a8814b126a24dc02d80f0806f00540038025004217ec004803700022e7402b8b9f00ee17641388ba480af00049648ba70012008401b8b970732182402080630d122e92003c025002a182408b8009050604ec02385df0736012c3178151029624dc518945d1132487c11f800711fd009600a811700120a0c012860700ae065c2ef839b0c5e24d449b889911fe04dc9d780ab02a2052c02d806f00ea073c03fc021177a2f0c2fa9347025901d60048283022e065c2ef839b126a24dc44c88ff026e05440a5805b00ea006c4de8c191232310203acbb712322f0a037c00900de005202dd05700b5015e00a807500ae013e000804e80af01d402b80250012181c0008359277e24d4164862e80eb015c01280010592021a02bc0150042000402b8ba5003603a2031c1870041015e01280010bb2018c9f28b9e809f073c5ca4025802a0094010813b0036009a012c047004a0052013c18718850096004802d027630f46218223137a2f1200ac01500fe0094027860700ae177c3178935126e267444c8075011a027c0488551004e17d426340918276367c10291ab165d023630385df0c5e24d44ce8b3d181e46a46cf850d17b101d630385df0c5e24dc4a0886d126a2674000813b011a01949a180f702ea05342864065983a303c1a680f680af013c303801500fe000404885dd073a18bc49b889920b620143b380650aa2009c28985f50b3e4cf4652805702ca067c182406580fe009402780910bba181c3178935133a000403a404f802a01fc0008051008e177c04e809f009e154400985130b3e17d412e89370c5e182406f8188804b01fc00a800100a201942ef839b06b202a4303862f126e226482d88ff026e02ac0a48025013e04b42bd89430cde1bb43b380ad23522f449c38e4f1bd62f3c2858096815b416c4a187671132177c47f80010cde04dc0a480ab166a4e1c6f5884d117500962ef86070c5e24dc44c88ff01560d6400483d70002189459e89c3235230cc5ec802504a604e438c866b0f5e085443f842d068902a600a807f00a201942ef809d013e013c2a880130a26167c2fa91f904ba441c0c4409f801214341d386571ad9027609d8c4880cb014404e80471152181c04f80648143213430b409f800200243128b970cd204045d1409d80fe02460008baa804b2494012408d966226dc597408780c62e7a03fc01504e20142027c13b0c0a2cfc8d48bda804b021c0ef40158002005463c8009009e181c317893712822264436807f073623fc09b93af0156009403c812d268639e4376834717a6422c343407f80020054027807f1749021e0ce83d704a60e9c845838d01aa030c1688107048200d203fc00118f2181c317893711321f14012404f802a011c016804f1142266c09d89b1189101de303862f126e22f40008b9d173e2e5c1d5884310221d9c0e240759b3e2e72032c0011649018e1c88001049e059a016c13b0059005600a829100a30004a26404f8a1a000404e813b01e62cfa023c001030100b60168c3c802b00040098c71002a1544302862f126e226402380130aa2000401281e7174a2cdc4e18c2c808f000409d844f03ce027a00ac00118e2003c00a8391008d00560008c71001e181c317893711320054013c0010a1a03e200ac00118e2003c303862f126a26746cf8015173a2cbc4e18c06802b003c9f2800118e2181c31789371132051a007c0270003005c000800f01222fca007c001009e005c00a81170012003c5fb80b317e201442858bf524ce12a439b92d517664b242ce4051809e000400b8009001e2fdc0f78bc9011a2ffc4fc8283058601d2007c00907a2023400b800117fe013c30380150a1225dc48989351792094c05c93f117e201445d94001811a005408b819b0012019400085510e6e003a000c015009e000403180770bba002403281ef00fe142c07681e7015e302203fc6070c620afc4a0807f17950196027806300ee17741c88001002a045c00482830026167407689ff180e14244bb94991ae624dc3c9878f20b62014032880680ef018c1c88001011a013c3038015022e303c076834d0aa24fec009871f00ee142c97a8c2880ef018c02786070002023460789b7002a045c07688d5119a1544009819b0c620c14a2f4063800202340278015022e066c00480ad00ee142c04380630aa202a405081cb06722ee2050cc03078e0282054c015022e023403185510012000403b80870bfa02b4027819b079a0284426811c81430c140544063800201dc04380150a16023403180bf0396028205fc0ad03ce000403b8087002a142c027813b259204ac057c0fd1809021e00a85090276055c0e38c1480ef02b41ce85dd011a) (ReplayFast.packedGroup 6 0x9207bc455004903d623c802481e7074400640b18d1e02c2078c4690049010e2f185eb0085024615d82b5012103be2f180768043097c13a802081d7075405e40d9809e13d43a8401f8d76007c22840cb83a202ba00ac015093e0092060c6952211023e309808e817f046c91f4061893a032c012404f893203040124029800600a493380868053010415c8068804f0ebc184402581b2304c02781d3004a2fd40798b3301d62e8401393af1846000c0278851052230a469a8e7901562f3c3898fb5046500960798029004e013c012884901d62e840018c231666234c6c38bce804b00a461480eb1742009c69a80ab0006308c5998d87179e1ac4389802480532ee401480610b6630a40148bb900c20d5416583a5004e03ac5d0930102924d5c1fa83771855018602780eb174220f403083f51855018605f804e8053009c02780eb174200a40a4930100c202fe4248c2880c303ac5d080270052052498085b3185100a65dc804f0bda01840148c2b017e1e142d4831e817f30140278849259203c2014c0611772013c0758ba109ee1e1c614802918550186027835b00c1009e44b9057004e03bc07a804f01d62e840018c2518523a8c6028679017d03d602781d3177103be44b9057009e074c5dc804f053630ac5c480e5009e0eac427800301de383c3608988804f013c4278027009d03ce0ed804e81e3076c2a840eb809e076460980d981b230ac0758be30562049c5e740eb809e23dc61580d985822ccc05380d9009e075c6148ba1009e19e400140d9809e07445dc40bf817e013a053c00301d620fc38787490da21b5c075883f01b249e43b98373014d03b602b806502a601da075c83f01d6036400140eb8ee61dec2b840e9872e0e8402540d381a601440038003052201a402d8065057e0ae404b808711ba1be43b381f7024641ac4db40d381ce0142068c07b1b3e00da067c00d00e9032e06580d1019e034c76d40e386b221341eb841307e5035e4e482d5031d00262f784a9001103161d49086814b499c001400d801a000a016c02d00760f2c01b402d87820ef40164089876632f2006c00d0bfa12a4062861d033a00cc05280d70baa1ca4397851908ae08e40718088816f5114001400d8006003405b819d01d20c1403b40e9a7d6015a05bc0b700c90036001805105220032073c0af008102de05e8103016e000c43e8300816f02f40738087016e000a073c0bd039e01a4158809681c7109c2c240e1827e093206fc06527d601da06dc3c100b1034e068845f1dd5034606580cf08ea117476e40cf88f211dc19340cb85e242a423d84652069032614c914e818303042df84b90349030e2b9848116b103062df80c108da115476e40c19da6118480e4027804e000a05fc5c9185502f60038040817317bc4148e0480c316a412c400b833e02f429f8019001608441c3837500c21bb462c40b582120792059c68f03e102c6248804d236100060008318815f000414640ad80024882054c0011899027e0009290813b00045e0409780022f5a048c001194d02360008c8e810f00045f5407f8002333203dc00119f101e60008d1880ef000461c40758002341a037c001192501a60008c1a80cb00045fe4063800230fa02dc001181901660008c4680af00045d4405180023112027c001184d012e0008cae808f000465f4043800231da020c001167500fe0008ce88077000466b40378002342a016c00119dd00a61e6860f0cce26844528dab03721e3415340278b46382a001c001000500961b782a280430914134826b1df5007e277856e80371e5c1e480db0196053a00bc0cf1c09005617782eb002a1a2c236902a802b11e4a484013802600048ff401380022e0c5ae82b116cd00463d282308013184c2ea4007a552000600b8001003600840038009016e2fea007c45704721b5c3a64001801e000400a8011122a181c0098007001218945e48bf723562424697889917ea1bb449b87371e564bd40148bf8802b0004007860700260144003801117fe2f2414891950a122fda009c051000e1434000800f0026027c2c5858d0b2201a45fc8bf5122a05f45fb4013800e0144004803b17fd004600380688003001c0008b9a801f04ec6008007800e003c0088013002a008400480b70042162c0be80850011005600780090022004c9f58021016e006c61b4013801e005400380210026006c01f401380420024a348c3b0b2601ea008c00f00420004004801b016e2e9a007c00f0002042c004400f801e0054003858b0012004c2a88591003e009400889c318421b6c0138bd1057e34bc60a86ed0e6e21343a540278012009c60a83a7115241ec9678c06804f002408c92af0161004600a800f000e162c00985510b22007c012860700122cd421c8011165205149578b26804b30cc4e18b3c803f004c2a8860700022c945d58ba3174219a42848977172e24d44ce86db1b3e0cbc5ce88a9173d003e00a80070012003c023809d004a154400f813b02e5009609d814302fd005600a802505220082012c0150756001c000884304e20094013850d1e420a440098bd5057a05a459480790a05009e2c6802d166e270c1488c2c804b005413880070002010c1488013174d005602880210bf61fdc00080090c4a02d2003c009002a009400380270fea181c01b81970bbe0e6c3178935126e))) (q (ReplayFast.packedGroup 6 0x49742d2843107e1006e008800f004100460008003109a07cc0038041001e0c8c04382af012d003e01480070082003c015800d005a1b5c39b81050a8a006c0088528805b003c196402b800e08040204029800e010400781eb0109006e3a787d10e99003e003804109ce00b410a802b20f200ec00d8059001e1bb401880370052504201bc007008200ec2f180430b8a011a018d0790076006c02c800f005a084c10a83d70dda00140149411220a42042f1876700f213c422b82d301ae23a2014c005131e4efc04e400f801e1f7c016835706960854003804101c600ec3768031005200ae1f1802a805303a4034802907d2234482d80ef282100c60038041007609842e283e3006d003e003804123da1f840078015026200c201bc05701da0a82018c00323da1d0c3ea802d042a115c2a28010801f47b43ea874306ae00b410a80070082038c1eb800501ce1a5401890a5007a0aac38e800f03c100c60038105008100b600380dd008100ae22b80028037001c02080e300d1003e12d8373019a1b7c007813506be01240b58141002100360068005016e0782006c0070082139c010400b86ae1e943bb92fb07c6099a002c0070082073c03480070082073c005809f01a6072402b83a3002e0294016800500d600341f486ed11a20094276801a804b1f84015400d800e01040e48057002e02940e7802d0016034c4968121131e26740124005800e01040e780070082005c033800b000a016c6cf800d00c50096005807b006e367c06740058016034c002803100ae0e8c00b80a5005a0d2c4d3886d07d201a2002c005002e001c02080a500d6073c016800b01a600c402b83a300ba01bc1018ec7001a00fc01284ed134223441f480d080df25ec88d806080bb001c02081cf0016027a002c0070082073c005809f014a002c79386db00d601bc3a2805d000a3fac043405d814a3fa402e900a800b01ac052800b1e4e1b6c037874501f6042c07880051d723b2402ec28f010d0016003804100d61b6c0378747000a1b4402e864300ea262c09982fe80eb47c48a4900280bb1b34003804100ba03cc783406f800a404480687e9021603c43c28ecb0162401201fc0a500ea0ad401f406b800e010400d80658646000a00dc0a500360082028c79b022a13f2025cf8b1be61d4a014c0db077e0ef41dd804b1ad241e40374007800e027400d802900d1001e00b887100b2001c032800100d601440db8003022e028402d807f112e263c6fd80770bea16d403e805680ff01ac028800700ca0e7482b831d1712460412480e50246021a035c1b70006045c1fe4029822e00a4a0a405da00e02c4801404b811a002c03f403984e604f46e6401384ae134c140400b801613a4000800324ce00e40098083001500e600580390082000c04c83228073045c05a800a80370034000400b8016012c02b80df0071002e005804b003601a2025c1cb009500e602e8117023600e202ec04101960142025c1c9007302f40328069007200ee0538050807301dc02093eb0006015c15f9445012d00c60e481cb039a00a2012c21d1e1602fc7844023804640bc821810f1dd9008e011902902163b5a011c0f1004a3ba2010c09100760abc025401b83c2006c0528090803707841ec801b017a02ec13b8627018e1c4c001401b80060c8c0f2400b839e02f2000c00b00c600e400d805b00024b2404e4001801600e4031801b00b6367c4d0905b1132000c00082fb00a2072c0e78057125a1bb402b83a30bd6000c05e81a9034e02ac2cb80ec803722a4000c00b00c6000c04b800103aa02bc0e780570152014404e839f0bd6183401c8021079e038c1ac8087109a0554323837100ca3c6c035801a8043002c01c8001039e027403192c900b5006e16c824b079a1fcc2f5839f003605bc9c580a308862294010905b10ba1bb416f81fa803723a41a1820909e202cc0b640018002002c001884d00ba006c04e86210061006e03181b703be21340db861700b6025c1388051074200e43fa80eb00ca0b1c4d1801b0696031404340018016025c03180770046072c1d4809d0072205c42693e3015a000401c83cd0082024c2888113021215b2049c2b3010d008e005800300460404043402385660102005c0030bde0764309884f046621040ed809303a6002c08e89891c1e42ec00c80230c9d002e00181d90015024e06a800280bb01742e9408f833a066c4ad81dc802f205c00b803905ca000a01cc0170072025c82c9321010e0ac40344039802e023c183800311e201443f9914d00c60274043929506de0dec1ea83db00d2016c01c80651ee602f2047d297002d007e2d688ec802f007c60f8067167e005c5e2800324ce26a2033c017178a074402c4017803e016400181b700ce2f6c00b944503b9019e00f8c1f0322007c60f806705622fba033c059011e000a00fc00300b20764049800b8c2617bc0478067270a1cdc428917f090e044400580b90ea246e4385875f003d024e02c800317de049459f809301ab17bc428917f0c261c4c9f48e051f3a1a3c24680d509a246c2092c1db00b1048e39b8f2c823f13d4030411da256216a08dc0030522014200bc713002d00962388024823311cc012410f88da0092086c46b0049042e23b80248213163c012410788ce0092081c461004903f622f802481f7117401240f988b2) (q (ReplayFast.packedGroup 5 0x400f8013001a3ecc00e8019224a42ec013808f110d00360128004801703043a94007821e002a002c0030026006c002800d09520054040802a800b004c00d8005000e013c4b78ec6800f000c003807300da00a2003c013234200140034009806a0022005c10d1ddd0026005802c800b000c00580050026005c017804d0011005e00f8013000a51bc029802b0e820082002c0170036007c00989ad006e00647d98033000900de00d801f002626b40078451217619ac33080270136221a00bc01b003e004c4d68037002e42ec0478026802f004c00f80170032459ca37800b0fcd005e00d801f002626b44b78dc501861b1400c91b11f66198c01c800500be005c3dd4039870a0dfc35640378036000201ac00b006e03dc086903c805b00b401a9044805f00ec017803902063bba01dd045206e041c774403981fa00ba01bc02d203e03f4818403581f240da018d0bb0ea10016010800500a646c433186611256147a017d03d01ea3b7a004c55d005100160048004805b10d4002402b923a0012014c9890009009e70780048047382c00240219c0a001200fc5a90009006e2d18004802b184c00240138b5a0012008c84b0009003e2f78004801b0014309801f09a217bc3a08f9d1fce3812005c63f0009001e00190b9000b00a4010801b0022003c0038041000a078409783b3001a511407f800b0026008c1c0837b004e1f843ea87c900c200543cd84f506921d3406b84dd292a112414c909e804f008c1bd8381000e0104007801b005204bc008800503c20ecc006800b002603fc05d8021008a00ac3cd899f260e013c030802703d206d2015c0070082003c00d8029025e004400281e107660034005801300423b1a011c0070082003c00d8029025e004400281e1076600340058013288a008413e802f00723bc400a804f0fc24e3a009c6d70fbe1d1c3a28051002609f2005c011000a078400d94450052001c020800d0766008409f80e107c60b4c3d2800b005600bc988804b00aa02242dd876501b21b6c3eb80228057003c0148007008203fc00d80e10cd6086c008800d0f4a0b4c010800506f60a041a480d70fb21f6c08f87508053008400d8011000e010400283b88043006c003804100ca0044006801b000e01041ab83ff004200a4045802b00360d5c165925d000e010405d8035005a15c443a87a505a900b636d801b06ae0b2c92e83ad000a1d3438084d3068a5254897924f047100ae00380410052022c0078ca3133e04c497f40298042006c1ab83ff0596497400d80050192025403883450f5e1e941f8402180360d5c1ff8021012a453c03891ae80434bec00d83570596) (ReplayFast.packedGroup 2 0x880010046000a000c001000a1f8c00d80130fc20024005896f000e00341168ebd021a3aea006c0f5023208ac7fa4007800200143f187e12062006c00287e300261f84004800b000e00143f187e12089002e0398030801300143f1800100260022000c01f002600143f187e1001600bc001800f0036)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37326 : (runProg 6 (evenMask 217) (s37326,get4 s37326 0) p37326).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H1_R1_H2_R1_H3_R1.H4 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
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
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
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
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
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
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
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
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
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
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1153 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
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
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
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
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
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
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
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
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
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
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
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
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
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
  have Z1924 := (m.sepC 37 (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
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
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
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
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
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
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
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
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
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
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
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
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [56, 16] (by decide))
  have Z2504 := (m.upC 48 0 [32, 16] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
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
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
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
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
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
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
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
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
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
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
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
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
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
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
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
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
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
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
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
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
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
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3853 := (m.bitC 58 2 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4013 := (m.poolC true [7, 37] [16] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4053 := (m.poolC true [11, 14] [16] 0 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4065 := (m.poolC true [11, 22] [16] 0 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4067 := (m.poolC true [11, 22] [32] 0 0 (by decide))
  have Z4069 := (m.poolC true [11, 25] [16] 0 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4073 := (m.poolC true [11, 26] [16] 0 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4077 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4101 := (m.poolC true [11, 47] [16] 0 0 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4117 := (m.poolC true [11, 62] [16] 0 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4149 := (m.poolC true [13, 35] [16] 0 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4395 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4565 := (m.poolC true [35, 42] [16] 0 0 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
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
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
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
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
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
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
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
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5922 := (m.poolC false [39] [12, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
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
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6045 := (m.poolC false [5, 17] [12] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 17] [60] 0 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 58] [12] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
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
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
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
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6522 := (m.poolC false [27, 57] [12] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 58] [12] 1 0 (by decide))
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
  have Z6565 := (m.poolC false [33, 63] [12] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 63] [60] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6597 := (m.poolC false [34, 63] [12] 0 0 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 63] [60] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6649 := (m.poolC false [43, 63] [12] 0 0 (by decide))
  have Z6650 := (m.poolC false [43, 63] [12] 1 0 (by decide))
  have Z6651 := (m.poolC false [43, 63] [60] 0 0 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [57, 63] [12] 1 0 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 63] [12] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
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
  have Z6970 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 27, 58] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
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
  have Z7321 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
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
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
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
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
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
  have good : Claims4 f s37326 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3176,(R Z7629 u64 64),(R u1 Z3 1)⟩,⟨Z929,(R (R Z4074 u12 12) u76 76),Z929,Z929⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z4990 u12 12) u76 76),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2381,(R Z6446 u64 64),Z2381,Z2381⟩⟩,⟨⟨Z139,Z3385,Z139,Z139⟩,⟨(R Z1147 u88 88),Z4322,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z1846,Z5192,Z1846,Z1846⟩,⟨(R u49 Z2525 49),(R Z6652 u64 64),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z334,Z3689,Z334,Z334⟩,⟨Z1350,Z4620,Z1350,Z1350⟩,⟨(R (R u103 Z2028 103) u104 104),Z5716,(R (R u103 Z2028 103) u104 104),(R (R u103 Z2028 103) u104 104)⟩,⟨(R u120 Z2764 120),(R Z6951 u104 104),(R u120 Z2764 120),(R u120 Z2764 120)⟩⟩,⟨⟨Z551,Z3854,Z551,Z551⟩,⟨(R u93 Z1493 93),Z4852,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨Z2237,Z6086,Z2237,Z2237⟩,⟨(R u124 Z2986 124),(R Z7352 u64 64),(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R Z3235 u64 64),(R Z7741 u104 104),(R u65 Z23 65)⟩,⟨(R u24 (R u20 Z990 20) 24),(R (R Z4099 u12 12) u76 76),(R u24 (R u20 Z990 20) 24),(R u24 (R u20 Z990 20) 24)⟩,⟨Z1754,(R (R Z5012 u12 12) u76 76),Z1754,Z1754⟩,⟨(R u109 (R u103 Z2423 103) 109),(R Z6538 u104 104),(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩⟩,⟨⟨(R u1 Z207 1),Z3458,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨Z1192,Z4399,Z1192,Z1192⟩,⟨Z1871,Z5302,Z1871,Z1871⟩,⟨Z2575,Z6741,Z2575,Z2575⟩⟩,⟨⟨(R u24 Z363 24),Z3729,(R u24 Z363 24),(R u24 Z363 24)⟩,⟨Z1381,Z4731,Z1381,Z1381⟩,⟨Z2136,Z5841,Z2136,Z2136⟩,⟨Z2802,Z7085,Z2802,Z2802⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z3882,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u29 Z1509 29),(R (R Z4911 u12 12) u76 76),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨Z2273,Z6212,Z2273,Z2273⟩,⟨(R u124 Z3026 124),Z7515,(R u124 Z3026 124),(R u124 Z3026 124)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R u124 Z3302 124),(R Z7798 u104 104),(R u1 Z42 1)⟩,⟨(R u24 (R u20 Z1006 20) 24),Z4144,(R u24 (R u20 Z1006 20) 24),(R u24 (R u20 Z1006 20) 24)⟩,⟨(R u103 Z1797 103),(R (R Z5045 u12 12) u76 76),(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨(R Z2482 u104 104),(R Z6568 u64 64),(R Z2482 u104 104),(R Z2482 u104 104)⟩⟩,⟨⟨Z282,Z3572,Z282,Z282⟩,⟨(R u24 (R u20 Z1218 20) 24),Z4527,(R u24 (R u20 Z1218 20) 24),(R u24 (R u20 Z1218 20) 24)⟩,⟨Z1937,Z5493,Z1937,Z1937⟩,⟨(R u113 Z2613 113),Z6812,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R u65 Z441 65),Z3764,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1408,Z4754,Z1408,Z1408⟩,⟨Z2179,Z5994,Z2179,Z2179⟩,⟨(R u120 Z2867 120),(R (R Z7151 u64 64) u104 104),(R u120 Z2867 120),(R u120 Z2867 120)⟩⟩,⟨⟨(R u80 Z756 80),Z4004,(R u80 Z756 80),(R u80 Z756 80)⟩,⟨(R u29 Z1557 29),(R (R Z4932 u12 12) u76 76),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u109 Z2317 109),Z6366,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R u124 Z3081 124),Z7534,(R u124 Z3081 124),(R u124 Z3081 124)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3326,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u24 Z1096 24),Z4200,(R u24 Z1096 24),(R u24 Z1096 24)⟩,⟨Z1825,Z5109,Z1825,Z1825⟩,⟨(R u113 Z2506 113),(R Z6602 u104 104),(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z298,Z3637,Z298,Z298⟩,⟨Z1321,Z4584,Z1321,Z1321⟩,⟨(R Z1971 u104 104),Z5549,(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R u49 Z2693 49),(R Z6856 u104 104),(R u49 Z2693 49),(R u49 Z2693 49)⟩⟩,⟨⟨Z504,Z3817,Z504,Z504⟩,⟨(R u29 Z1471 29),Z4813,(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨Z2203,Z6032,Z2203,Z2203⟩,⟨(R u113 Z2934 113),Z7248,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u80 (R Z826 u76 76) 80),(R (R Z4051 u12 12) u76 76),(R u80 (R Z826 u76 76) 80),(R u80 (R Z826 u76 76) 80)⟩,⟨(R u93 Z1595 93),(R (R Z4968 u12 12) u76 76),(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u45 Z2334 45),Z6406,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨(R u124 Z3097 124),Z7555,(R u124 Z3097 124),(R u124 Z3097 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3183,(R Z7704 u64 64),(R u1 Z7 1)⟩,⟨(R Z933 u84 84),(R (R Z4079 u12 12) u76 76),(R Z933 u84 84),(R Z933 u84 84)⟩,⟨Z1729,(R (R Z4995 u12 12) u76 76),Z1729,Z1729⟩,⟨(R u45 Z2386 45),Z6500,(R u45 Z2386 45),(R u45 Z2386 45)⟩⟩,⟨⟨(R Z163 u12 12),Z3395,(R Z163 u12 12),(R Z163 u12 12)⟩,⟨(R u24 Z1152 24),Z4334,(R u24 Z1152 24),(R u24 Z1152 24)⟩,⟨Z1853,Z5213,Z1853,Z1853⟩,⟨(R u49 Z2532 49),Z6660,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R u103 Z341 103),Z3707,(R u103 Z341 103),(R u103 Z341 103)⟩,⟨Z1355,Z4667,Z1355,Z1355⟩,⟨Z2045,Z5742,Z2045,Z2045⟩,⟨(R u120 Z2771 120),Z6957,(R u120 Z2771 120),(R u120 Z2771 120)⟩⟩,⟨⟨Z557,Z3861,Z557,Z557⟩,⟨(R u93 Z1497 93),Z4870,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨Z2241,Z6132,Z2241,Z2241⟩,⟨Z2992,Z7492,Z2992,Z2992⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3260,(R (R Z7747 u64 64) u104 104),(R u65 Z27 65)⟩,⟨(R u24 (R u20 Z994 20) 24),(R (R Z4104 u12 12) u76 76),(R u24 (R u20 Z994 20) 24),(R u24 (R u20 Z994 20) 24)⟩,⟨Z1759,(R (R Z5019 u12 12) u76 76),Z1759,Z1759⟩,⟨Z2446,Z6546,Z2446,Z2446⟩⟩,⟨⟨Z244,Z3464,Z244,Z244⟩,⟨(R Z1197 u88 88),Z4420,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R u109 (R u103 Z1899 103) 109),Z5430,(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨(R u49 Z2579 49),(R Z6756 u104 104),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u24 Z372 24),Z3735,(R u24 Z372 24),(R u24 Z372 24)⟩,⟨Z1385,(R (R Z4736 u12 12) u76 76),Z1385,Z1385⟩,⟨Z2151,Z5958,Z2151,Z2151⟩,⟨(R u120 (R u103 Z2816 103) 120),Z7089,(R u120 (R u103 Z2816 103) 120),(R u120 (R u103 Z2816 103) 120)⟩⟩,⟨⟨(R Z695 u16 16),(R (R Z3974 u12 12) u76 76),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u93 Z1529 93),(R (R Z4916 u12 12) u76 76),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u124 Z2280 124),Z6250,(R u124 Z2280 124),(R u124 Z2280 124)⟩,⟨(R u124 Z3031 124),(R Z7521 u64 64),(R u124 Z3031 124),(R u124 Z3031 124)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3306,(R Z7831 u64 64),(R u65 Z63 65)⟩,⟨Z1042,Z4152,Z1042,Z1042⟩,⟨(R u103 Z1808 103),(R (R Z5056 u12 12) u76 76),(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u49 Z2493 49),Z6576,(R u49 Z2493 49),(R u49 Z2493 49)⟩⟩,⟨⟨Z286,Z3595,Z286,Z286⟩,⟨Z1278,Z4548,Z1278,Z1278⟩,⟨Z1945,Z5521,Z1945,Z1945⟩,⟨(R u113 Z2617 113),Z6835,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z459,Z3771,Z459,Z459⟩,⟨Z1412,Z4767,Z1412,Z1412⟩,⟨Z2183,Z6002,Z2183,Z2183⟩,⟨(R u120 (R Z2887 u104 104) 120),Z7204,(R u120 (R Z2887 u104 104) 120),(R u120 (R Z2887 u104 104) 120)⟩⟩,⟨⟨(R u80 Z805 80),Z4023,(R u80 Z805 80),(R u80 Z805 80)⟩,⟨(R u29 Z1567 29),(R (R Z4953 u12 12) u76 76),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u109 Z2321 109),Z6376,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R u124 Z3085 124),(R Z7539 u104 104),(R u124 Z3085 124),(R u124 Z3085 124)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3333,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u24 Z1108 24),Z4216,(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨Z1829,Z5137,Z1829,Z1829⟩,⟨(R u113 Z2511 113),(R Z6610 u104 104),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z308,Z3644,Z308,Z308⟩,⟨Z1328,Z4595,Z1328,Z1328⟩,⟨Z1975,Z5572,Z1975,Z1975⟩,⟨(R u113 Z2720 113),(R (R Z6862 u64 64) u104 104),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R Z508 u76 76),Z3823,(R Z508 u76 76),(R Z508 u76 76)⟩,⟨(R u29 Z1476 29),Z4824,(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨Z2210,Z6050,Z2210,Z2210⟩,⟨Z2953,(R Z7277 u64 64),Z2953,Z2953⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z4055 u12 12) u76 76),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R (R Z1629 u16 16) u64 64),(R (R Z4973 u12 12) u76 76),(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u45 Z2338 45),Z6416,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨(R u124 Z3101 124),(R Z7580 u104 104),(R u124 Z3101 124),(R u124 Z3101 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3207,(R Z7717 u64 64),(R u1 Z14 1)⟩,⟨Z962,(R (R Z4084 u12 12) u76 76),Z962,Z962⟩,⟨Z1735,(R (R Z5001 u12 12) u76 76),Z1735,Z1735⟩,⟨(R u109 Z2409 109),Z6512,(R u109 Z2409 109),(R u109 Z2409 109)⟩⟩,⟨⟨(R Z189 u76 76),Z3427,(R Z189 u76 76),(R Z189 u76 76)⟩,⟨(R u24 Z1156 24),Z4364,(R u24 Z1156 24),(R u24 Z1156 24)⟩,⟨Z1860,Z5234,Z1860,Z1860⟩,⟨(R u113 Z2552 113),(R Z6708 u64 64),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R u103 Z345 103),Z3715,(R u103 Z345 103),(R u103 Z345 103)⟩,⟨Z1359,Z4675,Z1359,Z1359⟩,⟨(R u45 Z2084 45),Z5768,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u120 Z2775 120),(R Z6991 u64 64),(R u120 Z2775 120),(R u120 Z2775 120)⟩⟩,⟨⟨(R Z561 u76 76),Z3874,(R Z561 u76 76),(R Z561 u76 76)⟩,⟨(R u29 Z1501 29),Z4888,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨Z2247,(R Z6168 u64 64),Z2247,Z2247⟩,⟨Z3012,Z7496,Z3012,Z3012⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u120 Z3292 120),(R Z7758 u64 64),(R u65 Z31 65)⟩,⟨(R u20 Z998 20),(R (R Z4117 u12 12) u76 76),(R u20 Z998 20),(R u20 Z998 20)⟩,⟨Z1763,(R (R Z5024 u12 12) u76 76),Z1763,Z1763⟩,⟨(R (R Z2459 u16 16) u64 64),Z6554,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩⟩,⟨⟨Z262,Z3501,Z262,Z262⟩,⟨(R u24 Z1203 24),Z4466,(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨(R u109 (R u103 Z1912 103) 109),Z5463,(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨(R u49 Z2589 49),(R Z6798 u104 104),(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨(R u80 Z384 80),Z3741,(R u80 Z384 80),(R u80 Z384 80)⟩,⟨Z1391,(R (R Z4740 u12 12) u76 76),Z1391,Z1391⟩,⟨Z2158,Z5974,Z2158,Z2158⟩,⟨(R u120 Z2820 120),(R Z7094 u64 64),(R u120 Z2820 120),(R u120 Z2820 120)⟩⟩,⟨⟨(R u80 Z710 80),Z3980,(R u80 Z710 80),(R u80 Z710 80)⟩,⟨(R u93 Z1533 93),(R (R Z4923 u12 12) u76 76),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u45 Z2297 45),Z6270,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R u124 Z3035 124),Z7525,(R u124 Z3035 124),(R u124 Z3035 124)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R u120 Z3310 120),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1065,Z4164,Z1065,Z1065⟩,⟨Z1815,Z5072,Z1815,Z1815⟩,⟨(R u49 Z2497 49),Z6584,(R u49 Z2497 49),(R u49 Z2497 49)⟩⟩,⟨⟨Z290,Z3615,Z290,Z290⟩,⟨(R u93 Z1292 93),Z4556,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z1949,Z5532,Z1949,Z1949⟩,⟨(R u124 (R u120 Z2659 120) 124),Z6841,(R u124 (R u120 Z2659 120) 124),(R u124 (R u120 Z2659 120) 124)⟩⟩,⟨⟨Z476,Z3794,Z476,Z476⟩,⟨(R u20 Z1418 20),Z4782,(R u20 Z1418 20),(R u20 Z1418 20)⟩,⟨Z2187,Z6010,Z2187,Z2187⟩,⟨(R u120 (R (R Z2891 u88 88) u104 104) 120),Z7209,(R u120 (R (R Z2891 u88 88) u104 104) 120),(R u120 (R (R Z2891 u88 88) u104 104) 120)⟩⟩,⟨⟨(R u80 Z812 80),Z4030,(R u80 Z812 80),(R u80 Z812 80)⟩,⟨(R u93 Z1581 93),(R (R Z4957 u12 12) u76 76),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u109 Z2325 109),Z6380,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R u124 Z3089 124),(R (R Z7545 u64 64) u104 104),(R u124 Z3089 124),(R u124 Z3089 124)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3351,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1131,Z4232,Z1131,Z1131⟩,⟨Z1833,Z5158,Z1833,Z1833⟩,⟨(R u113 Z2516 113),(R Z6624 u104 104),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R Z322 u39 39),Z3651,(R Z322 u39 39),(R Z322 u39 39)⟩,⟨Z1335,Z4602,Z1335,Z1335⟩,⟨(R u103 Z2020 103),Z5586,(R u103 Z2020 103),(R u103 Z2020 103)⟩,⟨Z2743,Z6887,Z2743,Z2743⟩⟩,⟨⟨Z524,Z3842,Z524,Z524⟩,⟨(R u93 Z1485 93),Z4831,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨Z2220,Z6064,Z2220,Z2220⟩,⟨(R Z2970 u60 60),Z7310,(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z4064 u12 12) u76 76),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u80 Z1651 80),(R (R Z4979 u12 12) u76 76),(R u80 Z1651 80),(R u80 Z1651 80)⟩,⟨(R u109 Z2358 109),Z6424,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3105,Z7586,Z3105,Z3105⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3228,(R Z7733 u104 104),(R u65 Z19 65)⟩,⟨(R Z984 u84 84),(R (R Z4094 u12 12) u76 76),(R Z984 u84 84),(R Z984 u84 84)⟩,⟨Z1750,(R (R Z5006 u12 12) u76 76),Z1750,Z1750⟩,⟨(R u109 (R u103 Z2419 103) 109),(R Z6530 u64 64),(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩⟩,⟨⟨(R (R Z193 u76 76) u84 84),Z3452,(R (R Z193 u76 76) u84 84),(R (R Z193 u76 76) u84 84)⟩,⟨Z1167,Z4380,Z1167,Z1167⟩,⟨(R Z1867 u104 104),Z5275,(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨(R u113 Z2556 113),(R Z6723 u104 104),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R u24 Z356 24),Z3722,(R u24 Z356 24),(R u24 Z356 24)⟩,⟨Z1368,Z4692,Z1368,Z1368⟩,⟨(R u109 Z2121 109),Z5797,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2779,Z7039,Z2779,Z2779⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z3878,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u29 Z1505 29),(R (R Z4907 u12 12) u76 76),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R (R Z2268 u12 12) u60 60),Z6184,(R (R Z2268 u12 12) u60 60),(R (R Z2268 u12 12) u60 60)⟩,⟨(R Z3021 u60 60),(R Z7500 u64 64),(R Z3021 u60 60),(R Z3021 u60 60)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R u120 Z3298 120),Z7776,(R u1 Z36 1)⟩,⟨(R u24 (R u20 Z1002 20) 24),Z4124,(R u24 (R u20 Z1002 20) 24),(R u24 (R u20 Z1002 20) 24)⟩,⟨(R Z1788 u39 39),(R (R Z5037 u12 12) u76 76),(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u80 Z2471 80),Z6564,(R u80 Z2471 80),(R u80 Z2471 80)⟩⟩,⟨⟨Z275,Z3547,Z275,Z275⟩,⟨(R u24 Z1209 24),Z4494,(R u24 Z1209 24),(R u24 Z1209 24)⟩,⟨Z1930,Z5475,Z1930,Z1930⟩,⟨(R u113 Z2603 113),Z6807,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u1 Z408 1),Z3760,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1400,(R (R Z4745 u12 12) u76 76),Z1400,Z1400⟩,⟨Z2172,Z5986,Z2172,Z2172⟩,⟨(R u103 Z2827 103),(R Z7120 u104 104),(R u103 Z2827 103),(R u103 Z2827 103)⟩⟩,⟨⟨(R Z747 u16 16),Z3992,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1553,(R (R Z4927 u12 12) u76 76),Z1553,Z1553⟩,⟨(R u109 Z2313 109),Z6358,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3044,(R Z7530 u64 64),Z3044,Z3044⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3320,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u93 Z1082 93),Z4188,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1821,Z5096,Z1821,Z1821⟩,⟨(R u49 Z2502 49),(R Z6597 u64 64),(R u49 Z2502 49),(R u49 Z2502 49)⟩⟩,⟨⟨Z294,Z3620,Z294,Z294⟩,⟨Z1307,Z4566,Z1307,Z1307⟩,⟨Z1967,Z5540,Z1967,Z1967⟩,⟨(R u124 Z2668 124),(R Z6848 u104 104),(R u124 Z2668 124),(R u124 Z2668 124)⟩⟩,⟨⟨Z492,Z3810,Z492,Z492⟩,⟨(R u124 Z1446 124),Z4804,(R u124 Z1446 124),(R u124 Z1446 124)⟩,⟨Z2193,Z6018,Z2193,Z2193⟩,⟨(R u113 Z2921 113),Z7217,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u80 Z819 80),Z4046,(R u80 Z819 80),(R u80 Z819 80)⟩,⟨(R u93 Z1591 93),(R (R Z4964 u12 12) u76 76),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u45 Z2330 45),Z6392,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R u124 Z3093 124),(R Z7551 u64 64),(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3373,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R Z1143 u88 88),Z4251,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z1837,Z5176,Z1837,Z1837⟩,⟨(R u113 Z2521 113),Z6634,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z329,Z3668,Z329,Z329⟩,⟨Z1346,Z4615,Z1346,Z1346⟩,⟨(R (R u103 Z2024 103) u104 104),Z5658,(R (R u103 Z2024 103) u104 104),(R (R u103 Z2024 103) u104 104)⟩,⟨(R Z2756 u56 56),Z6946,(R Z2756 u56 56),(R Z2756 u56 56)⟩⟩,⟨⟨(R Z533 u12 12),Z3848,(R Z533 u12 12),(R Z533 u12 12)⟩,⟨(R u93 Z1489 93),Z4843,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨Z2230,Z6078,Z2230,Z2230⟩,⟨Z2982,Z7314,Z2982,Z2982⟩⟩,⟨⟨(R u20 Z894 20),(R (R Z4069 u12 12) u76 76),(R u20 Z894 20),(R u20 Z894 20)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z4984 u12 12) u76 76),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u109 Z2362 109),Z6432,(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨(R u109 (R u93 Z3147 93) 109),(R Z7596 u64 64),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z3180 u64 64),Z7688,(R u1 Z4 1)⟩,⟨(R Z930 u84 84),(R (R Z4075 u12 12) u76 76),(R Z930 u84 84),(R Z930 u84 84)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z4991 u12 12) u76 76),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2382,(R Z6448 u64 64),Z2382,Z2382⟩⟩,⟨⟨Z141,Z3386,Z141,Z141⟩,⟨Z1148,Z4326,Z1148,Z1148⟩,⟨Z1847,Z5208,Z1847,Z1847⟩,⟨(R u49 Z2527 49),Z6654,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨(R u103 Z335 103),Z3690,(R u103 Z335 103),(R u103 Z335 103)⟩,⟨Z1352,Z4651,Z1352,Z1352⟩,⟨(R u103 Z2029 103),Z5718,(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨Z2768,Z6952,Z2768,Z2768⟩⟩,⟨⟨Z554,Z3855,Z554,Z554⟩,⟨(R u93 Z1494 93),Z4854,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨Z2238,Z6114,Z2238,Z2238⟩,⟨(R u124 Z2987 124),(R Z7382 u64 64),(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3237,(R Z7742 u104 104),(R u65 Z24 65)⟩,⟨(R u20 Z991 20),(R (R Z4101 u12 12) u76 76),(R u20 Z991 20),(R u20 Z991 20)⟩,⟨Z1755,(R (R Z5014 u12 12) u76 76),Z1755,Z1755⟩,⟨(R u109 Z2424 109),(R Z6540 u104 104),(R u109 Z2424 109),(R u109 Z2424 109)⟩⟩,⟨⟨(R u65 Z221 65),Z3460,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1193,Z4402,Z1193,Z1193⟩,⟨(R u45 Z1879 45),Z5421,(R u45 Z1879 45),(R u45 Z1879 45)⟩,⟨(R u49 Z2576 49),Z6742,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R u24 Z365 24),Z3730,(R u24 Z365 24),(R u24 Z365 24)⟩,⟨Z1382,Z4732,Z1382,Z1382⟩,⟨Z2139,Z5852,Z2139,Z2139⟩,⟨Z2805,Z7086,Z2805,Z2805⟩⟩,⟨⟨Z671,Z3883,Z671,Z671⟩,⟨(R u29 Z1510 29),(R (R Z4912 u12 12) u76 76),(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u124 Z2274 124),Z6226,(R u124 Z2274 124),(R u124 Z2274 124)⟩,⟨(R u124 Z3028 124),Z7516,(R u124 Z3028 124),(R u124 Z3028 124)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u124 Z3303 124),(R (R Z7802 u64 64) u104 104),(R u1 Z43 1)⟩,⟨(R u24 (R u20 Z1007 20) 24),Z4148,(R u24 (R u20 Z1007 20) 24),(R u24 (R u20 Z1007 20) 24)⟩,⟨(R u103 Z1798 103),(R (R Z5046 u12 12) u76 76),(R u103 Z1798 103),(R u103 Z1798 103)⟩,⟨(R u49 Z2490 49),(R Z6570 u104 104),(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨Z283,Z3575,Z283,Z283⟩,⟨(R (R u24 Z1225 24) u56 56),Z4531,(R (R u24 Z1225 24) u56 56),(R (R u24 Z1225 24) u56 56)⟩,⟨Z1940,Z5498,Z1940,Z1940⟩,⟨(R u113 Z2614 113),(R Z6817 u64 64),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u65 Z446 65),Z3765,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1409,Z4757,Z1409,Z1409⟩,⟨Z2180,Z5996,Z2180,Z2180⟩,⟨(R u120 Z2868 120),(R Z7169 u64 64),(R u120 Z2868 120),(R u120 Z2868 120)⟩⟩,⟨⟨(R u80 Z757 80),Z4012,(R u80 Z757 80),(R u80 Z757 80)⟩,⟨(R u29 Z1564 29),(R (R Z4935 u12 12) u76 76),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u109 Z2318 109),Z6368,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨(R u124 Z3082 124),Z7536,(R u124 Z3082 124),(R u124 Z3082 124)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3327,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u24 Z1099 24),Z4208,(R u24 Z1099 24),(R u24 Z1099 24)⟩,⟨Z1826,Z5114,Z1826,Z1826⟩,⟨(R u113 Z2508 113),(R Z6604 u104 104),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z299,Z3639,Z299,Z299⟩,⟨Z1322,Z4587,Z1322,Z1322⟩,⟨(R Z1972 u104 104),Z5552,(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R u113 Z2708 113),(R Z6857 u104 104),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z505,Z3818,Z505,Z505⟩,⟨(R u29 Z1472 29),Z4816,(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨Z2205,Z6045,Z2205,Z2205⟩,⟨(R u113 Z2939 113),(R Z7249 u104 104),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R u80 (R Z828 u76 76) 80),(R (R Z4052 u12 12) u76 76),(R u80 (R Z828 u76 76) 80),(R u80 (R Z828 u76 76) 80)⟩,⟨Z1604,(R (R Z4969 u12 12) u76 76),Z1604,Z1604⟩,⟨(R u45 Z2335 45),Z6408,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨(R u124 Z3098 124),(R Z7556 u64 64),(R u124 Z3098 124),(R u124 Z3098 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3195,(R Z7708 u104 104),(R u1 Z8 1)⟩,⟨Z934,(R (R Z4080 u12 12) u76 76),Z934,Z934⟩,⟨Z1730,(R (R Z4996 u12 12) u76 76),Z1730,Z1730⟩,⟨(R u45 Z2394 45),(R Z6502 u104 104),(R u45 Z2394 45),(R u45 Z2394 45)⟩⟩,⟨⟨Z174,Z3413,Z174,Z174⟩,⟨(R u24 Z1153 24),Z4336,(R u24 Z1153 24),(R u24 Z1153 24)⟩,⟨Z1854,Z5224,Z1854,Z1854⟩,⟨(R u113 Z2549 113),(R Z6672 u64 64),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R u103 Z342 103),Z3708,(R u103 Z342 103),(R u103 Z342 103)⟩,⟨Z1356,Z4668,Z1356,Z1356⟩,⟨Z2048,Z5746,Z2048,Z2048⟩,⟨(R u120 Z2772 120),(R Z6958 u64 64),(R u120 Z2772 120),(R u120 Z2772 120)⟩⟩,⟨⟨Z558,Z3866,Z558,Z558⟩,⟨(R u93 Z1498 93),Z4874,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨Z2242,Z6146,Z2242,Z2242⟩,⟨Z2997,(R Z7493 u104 104),Z2997,Z2997⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3261,Z7748,(R u65 Z28 65)⟩,⟨(R u24 (R u20 Z995 20) 24),(R (R Z4114 u12 12) u76 76),(R u24 (R u20 Z995 20) 24),(R u24 (R u20 Z995 20) 24)⟩,⟨Z1760,(R (R Z5020 u12 12) u76 76),Z1760,Z1760⟩,⟨(R Z2456 u64 64),Z6548,(R Z2456 u64 64),(R Z2456 u64 64)⟩⟩,⟨⟨Z247,Z3465,Z247,Z247⟩,⟨(R Z1198 u88 88),Z4442,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R u109 Z1905 109),Z5441,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u49 Z2586 49),(R Z6763 u64 64),(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨(R Z375 u16 16),Z3737,(R Z375 u16 16),(R Z375 u16 16)⟩,⟨Z1386,(R (R Z4737 u12 12) u76 76),Z1386,Z1386⟩,⟨Z2152,Z5960,Z2152,Z2152⟩,⟨(R u120 Z2817 120),Z7090,(R u120 Z2817 120),(R u120 Z2817 120)⟩⟩,⟨⟨Z696,(R (R Z3975 u12 12) u76 76),Z696,Z696⟩,⟨(R u93 Z1530 93),(R (R Z4919 u12 12) u76 76),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u124 Z2282 124),Z6254,(R u124 Z2282 124),(R u124 Z2282 124)⟩,⟨(R u124 Z3032 124),Z7522,(R u124 Z3032 124),(R u124 Z3032 124)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R u124 (R u120 Z3307 120) 124),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u29 Z1044 29),Z4155,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u103 Z1809 103),Z5058,(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R u49 Z2494 49),Z6578,(R u49 Z2494 49),(R u49 Z2494 49)⟩⟩,⟨⟨Z287,Z3596,Z287,Z287⟩,⟨(R u93 Z1281 93),Z4552,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z1946,Z5525,Z1946,Z1946⟩,⟨Z2626,(R Z6838 u64 64),Z2626,Z2626⟩⟩,⟨⟨Z465,Z3773,Z465,Z465⟩,⟨Z1413,Z4770,Z1413,Z1413⟩,⟨Z2184,Z6004,Z2184,Z2184⟩,⟨(R u120 (R Z2888 u88 88) 120),Z7205,(R u120 (R Z2888 u88 88) 120),(R u120 (R Z2888 u88 88) 120)⟩⟩,⟨⟨(R u80 Z806 80),Z4024,(R u80 Z806 80),(R u80 Z806 80)⟩,⟨(R u29 Z1568 29),(R (R Z4954 u12 12) u76 76),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u109 Z2322 109),Z6377,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R u124 Z3086 124),(R Z7540 u104 104),(R u124 Z3086 124),(R u124 Z3086 124)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3337,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u24 Z1111 24),Z4220,(R u24 Z1111 24),(R u24 Z1111 24)⟩,⟨Z1830,Z5146,Z1830,Z1830⟩,⟨(R u113 Z2512 113),(R Z6612 u104 104),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z314,Z3645,Z314,Z314⟩,⟨Z1329,Z4596,Z1329,Z1329⟩,⟨(R Z1976 u104 104),Z5575,(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨Z2731,Z6863,Z2731,Z2731⟩⟩,⟨⟨(R Z509 u76 76),Z3824,(R Z509 u76 76),(R Z509 u76 76)⟩,⟨(R u29 Z1477 29),Z4825,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨Z2211,Z6052,Z2211,Z2211⟩,⟨Z2964,(R Z7282 u64 64),Z2964,Z2964⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R Z4056 u12 12) u76 76),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u80 Z1638 80),(R (R Z4974 u12 12) u76 76),(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨(R u45 Z2339 45),(R Z6418 u104 104),(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨(R u124 Z3102 124),Z7581,(R u124 Z3102 124),(R u124 Z3102 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3208,(R Z7726 u64 64),(R u1 Z15 1)⟩,⟨Z979,(R (R Z4086 u12 12) u76 76),Z979,Z979⟩,⟨Z1736,(R (R Z5002 u12 12) u76 76),Z1736,Z1736⟩,⟨(R u109 (R u103 Z2410 103) 109),Z6514,(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩⟩,⟨⟨(R Z190 u84 84),Z3428,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R u24 Z1158 24),Z4366,(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨Z1864,Z5253,Z1864,Z1864⟩,⟨(R u113 Z2553 113),(R Z6710 u64 64),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R u103 Z346 103),Z3716,(R u103 Z346 103),(R u103 Z346 103)⟩,⟨Z1360,Z4676,Z1360,Z1360⟩,⟨(R u109 Z2110 109),Z5772,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R u120 Z2776 120),(R Z7009 u104 104),(R u120 Z2776 120),(R u120 Z2776 120)⟩⟩,⟨⟨(R Z562 u76 76),Z3875,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u29 Z1502 29),Z4903,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨Z2253,Z6170,Z2253,Z2253⟩,⟨Z3016,Z7497,Z3016,Z3016⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u124 (R u120 Z3295 120) 124),(R Z7769 u104 104),(R u65 Z32 65)⟩,⟨(R u20 Z999 20),(R (R Z4118 u12 12) u76 76),(R u20 Z999 20),(R u20 Z999 20)⟩,⟨Z1765,(R (R Z5027 u12 12) u76 76),Z1765,Z1765⟩,⟨(R (R Z2460 u16 16) u64 64),Z6556,(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩⟩,⟨⟨Z263,Z3505,Z263,Z263⟩,⟨(R u24 Z1204 24),Z4476,(R u24 Z1204 24),(R u24 Z1204 24)⟩,⟨Z1924,Z5464,Z1924,Z1924⟩,⟨(R u49 Z2590 49),Z6799,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R u80 Z390 80),Z3756,(R u80 Z390 80),(R u80 Z390 80)⟩,⟨Z1394,(R (R Z4741 u12 12) u76 76),Z1394,Z1394⟩,⟨Z2159,Z5976,Z2159,Z2159⟩,⟨(R u120 (R u103 Z2821 103) 120),(R Z7099 u104 104),(R u120 (R u103 Z2821 103) 120),(R u120 (R u103 Z2821 103) 120)⟩⟩,⟨⟨(R u80 Z712 80),Z3983,(R u80 Z712 80),(R u80 Z712 80)⟩,⟨(R u93 Z1534 93),(R (R Z4924 u12 12) u76 76),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u45 Z2299 45),(R Z6292 u64 64),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3038,Z7527,Z3038,Z3038⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3317,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u93 Z1070 93),Z4183,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1818,Z5091,Z1818,Z1818⟩,⟨(R u49 Z2498 49),Z6588,(R u49 Z2498 49),(R u49 Z2498 49)⟩⟩,⟨⟨Z291,Z3616,Z291,Z291⟩,⟨(R u93 Z1293 93),Z4563,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z1950,Z5533,Z1950,Z1950⟩,⟨(R u120 Z2660 120),Z6842,(R u120 Z2660 120),(R u120 Z2660 120)⟩⟩,⟨⟨Z478,Z3795,Z478,Z478⟩,⟨(R u20 Z1424 20),Z4783,(R u20 Z1424 20),(R u20 Z1424 20)⟩,⟨Z2188,Z6012,Z2188,Z2188⟩,⟨(R u120 (R (R Z2892 u88 88) u104 104) 120),Z7213,(R u120 (R (R Z2892 u88 88) u104 104) 120),(R u120 (R (R Z2892 u88 88) u104 104) 120)⟩⟩,⟨⟨(R u80 Z813 80),Z4042,(R u80 Z813 80),(R u80 Z813 80)⟩,⟨(R u93 Z1582 93),(R (R Z4959 u12 12) u76 76),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u109 Z2326 109),Z6382,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R u124 Z3090 124),Z7546,(R u124 Z3090 124),(R u124 Z3090 124)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3352,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1139,Z4247,Z1139,Z1139⟩,⟨Z1834,Z5163,Z1834,Z1834⟩,⟨(R u113 Z2517 113),(R (R Z6626 u64 64) u104 104),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R Z323 u39 39),Z3656,(R Z323 u39 39),(R Z323 u39 39)⟩,⟨Z1341,Z4603,Z1341,Z1341⟩,⟨(R u103 Z2021 103),Z5591,(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨Z2751,(R Z6893 u104 104),Z2751,Z2751⟩⟩,⟨⟨Z525,Z3843,Z525,Z525⟩,⟨(R u93 Z1486 93),Z4837,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨Z2223,Z6066,Z2223,Z2223⟩,⟨(R u124 Z2973 124),Z7311,(R u124 Z2973 124),(R u124 Z2973 124)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z4065 u12 12) u76 76),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R Z1654 u88 88),(R (R Z4980 u12 12) u76 76),(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u109 Z2359 109),Z6426,(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨(R u45 (R u29 Z3115 29) 45),(R Z7587 u64 64),(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3229,Z7734,(R u65 Z20 65)⟩,⟨(R Z985 u84 84),(R (R Z4095 u12 12) u76 76),(R Z985 u84 84),(R Z985 u84 84)⟩,⟨Z1751,(R (R Z5007 u12 12) u76 76),Z1751,Z1751⟩,⟨(R u109 Z2420 109),(R Z6532 u64 64),(R u109 Z2420 109),(R u109 Z2420 109)⟩⟩,⟨⟨(R u1 Z195 1),Z3454,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1186,Z4384,Z1186,Z1186⟩,⟨Z1868,Z5283,Z1868,Z1868⟩,⟨(R u113 Z2557 113),Z6724,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z357,Z3724,Z357,Z357⟩,⟨Z1370,Z4702,Z1370,Z1370⟩,⟨(R u109 Z2122 109),Z5800,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2780,Z7054,Z2780,Z2780⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z3879,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u29 Z1506 29),(R (R Z4908 u12 12) u76 76),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨Z2269,Z6190,Z2269,Z2269⟩,⟨(R Z3022 u60 60),Z7512,(R Z3022 u60 60),(R Z3022 u60 60)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u120 Z3299 120),(R Z7781 u64 64),(R u1 Z37 1)⟩,⟨(R u20 Z1003 20),Z4132,(R u20 Z1003 20),(R u20 Z1003 20)⟩,⟨Z1789,(R (R Z5040 u12 12) u76 76),Z1789,Z1789⟩,⟨(R u80 Z2474 80),(R Z6565 u64 64),(R u80 Z2474 80),(R u80 Z2474 80)⟩⟩,⟨⟨Z276,Z3559,Z276,Z276⟩,⟨(R u24 (R u20 Z1212 20) 24),Z4510,(R u24 (R u20 Z1212 20) 24),(R u24 (R u20 Z1212 20) 24)⟩,⟨Z1931,Z5476,Z1931,Z1931⟩,⟨(R u113 Z2604 113),Z6808,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R u1 Z414 1),Z3761,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1402,(R (R Z4746 u12 12) u76 76),Z1402,Z1402⟩,⟨Z2176,Z5988,Z2176,Z2176⟩,⟨(R u103 Z2830 103),(R Z7127 u64 64),(R u103 Z2830 103),(R u103 Z2830 103)⟩⟩,⟨⟨(R Z748 u16 16),Z3994,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u29 Z1554 29),(R (R Z4928 u12 12) u76 76),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u109 Z2314 109),Z6360,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3051,(R Z7531 u104 104),Z3051,Z3051⟩⟩⟩,⟨⟨⟨Z87,Z3321,Z87,Z87⟩,⟨(R u93 Z1083 93),Z4195,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1822,Z5100,Z1822,Z1822⟩,⟨(R u49 Z2503 49),(R Z6598 u64 64),(R u49 Z2503 49),(R u49 Z2503 49)⟩⟩,⟨⟨Z295,Z3632,Z295,Z295⟩,⟨Z1310,Z4567,Z1310,Z1310⟩,⟨Z1968,Z5541,Z1968,Z1968⟩,⟨(R u124 (R u120 Z2671 120) 124),Z6849,(R u124 (R u120 Z2671 120) 124),(R u124 (R u120 Z2671 120) 124)⟩⟩,⟨⟨Z495,Z3811,Z495,Z495⟩,⟨(R u124 Z1452 124),Z4807,(R u124 Z1452 124),(R u124 Z1452 124)⟩,⟨Z2197,Z6024,Z2197,Z2197⟩,⟨(R u113 Z2927 113),(R Z7226 u64 64),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u80 Z823 80),Z4047,(R u80 Z823 80),(R u80 Z823 80)⟩,⟨(R u93 Z1592 93),(R (R Z4965 u12 12) u76 76),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u45 Z2331 45),Z6396,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R u124 Z3094 124),Z7552,(R u124 Z3094 124),(R u124 Z3094 124)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3375,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R Z1144 u88 88),Z4252,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z1838,Z5177,Z1838,Z1838⟩,⟨Z2522,(R Z6649 u64 64),Z2522,Z2522⟩⟩,⟨⟨(R u103 Z330 103),Z3672,(R u103 Z330 103),(R u103 Z330 103)⟩,⟨Z1347,Z4616,Z1347,Z1347⟩,⟨(R (R u103 Z2025 103) u104 104),Z5670,(R (R u103 Z2025 103) u104 104),(R (R u103 Z2025 103) u104 104)⟩,⟨(R Z2757 u56 56),Z6948,(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨(R Z536 u12 12),Z3850,(R Z536 u12 12),(R Z536 u12 12)⟩,⟨(R u93 Z1490 93),Z4847,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨Z2232,Z6080,Z2232,Z2232⟩,⟨(R u124 Z2983 124),Z7317,(R u124 Z2983 124),(R u124 Z2983 124)⟩⟩,⟨⟨Z908,(R (R Z4070 u12 12) u76 76),Z908,Z908⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z4985 u12 12) u76 76),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u109 Z2363 109),Z6434,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R (R Z7611 u64 64) u104 104),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z3181 u64 64),(R Z7696 u64 64),(R u1 Z5 1)⟩,⟨(R Z931 u84 84),(R (R Z4077 u12 12) u76 76),(R Z931 u84 84),(R Z931 u84 84)⟩,⟨Z1712,(R (R Z4992 u12 12) u76 76),Z1712,Z1712⟩,⟨(R u45 Z2383 45),Z6494,(R u45 Z2383 45),(R u45 Z2383 45)⟩⟩,⟨⟨Z148,Z3388,Z148,Z148⟩,⟨(R u24 Z1149 24),Z4328,(R u24 Z1149 24),(R u24 Z1149 24)⟩,⟨Z1848,Z5211,Z1848,Z1848⟩,⟨(R u49 Z2528 49),Z6656,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R u103 Z336 103),Z3691,(R u103 Z336 103),(R u103 Z336 103)⟩,⟨Z1353,Z4652,Z1353,Z1353⟩,⟨Z2041,Z5723,Z2041,Z2041⟩,⟨Z2769,Z6953,Z2769,Z2769⟩⟩,⟨⟨Z555,Z3856,Z555,Z555⟩,⟨(R u93 Z1495 93),Z4857,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨Z2239,Z6116,Z2239,Z2239⟩,⟨(R u124 Z2988 124),Z7490,(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3258,(R Z7743 u104 104),(R u65 Z25 65)⟩,⟨(R u20 Z992 20),(R (R Z4102 u12 12) u76 76),(R u20 Z992 20),(R u20 Z992 20)⟩,⟨Z1756,(R (R Z5015 u12 12) u76 76),Z1756,Z1756⟩,⟨Z2435,Z6542,Z2435,Z2435⟩⟩,⟨⟨(R u65 Z226 65),Z3462,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R Z1195 u88 88),Z4414,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R u45 Z1880 45),Z5422,(R u45 Z1880 45),(R u45 Z1880 45)⟩,⟨(R u49 Z2577 49),Z6754,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨Z366,Z3732,Z366,Z366⟩,⟨Z1383,(R (R Z4733 u12 12) u76 76),Z1383,Z1383⟩,⟨Z2146,(R Z5922 u104 104),Z2146,Z2146⟩,⟨(R (R Z2810 u39 39) u56 56),(R Z7087 u104 104),(R (R Z2810 u39 39) u56 56),(R (R Z2810 u39 39) u56 56)⟩⟩,⟨⟨Z688,Z3885,Z688,Z688⟩,⟨(R u93 Z1527 93),(R (R Z4914 u12 12) u76 76),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u124 Z2276 124),(R Z6232 u64 64),(R u124 Z2276 124),(R u124 Z2276 124)⟩,⟨(R u124 Z3029 124),Z7517,(R u124 Z3029 124),(R u124 Z3029 124)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u120 Z3304 120),(R (R Z7807 u64 64) u104 104),(R u1 Z44 1)⟩,⟨(R u24 (R u20 Z1008 20) 24),Z4149,(R u24 (R u20 Z1008 20) 24),(R u24 (R u20 Z1008 20) 24)⟩,⟨Z1799,(R (R Z5049 u12 12) u76 76),Z1799,Z1799⟩,⟨(R u49 Z2491 49),(R Z6572 u104 104),(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨Z284,Z3589,Z284,Z284⟩,⟨Z1254,Z4535,Z1254,Z1254⟩,⟨Z1941,Z5508,Z1941,Z1941⟩,⟨(R u113 Z2615 113),Z6829,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R u65 Z447 65),Z3767,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1410,Z4758,Z1410,Z1410⟩,⟨Z2181,(R Z5998 u104 104),Z2181,Z2181⟩,⟨(R u120 Z2871 120),Z7177,(R u120 Z2871 120),(R u120 Z2871 120)⟩⟩,⟨⟨(R u80 Z758 80),Z4013,(R u80 Z758 80),(R u80 Z758 80)⟩,⟨(R u29 Z1565 29),(R (R Z4936 u12 12) u76 76),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u109 Z2319 109),(R Z6370 u104 104),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R u124 Z3083 124),Z7537,(R u124 Z3083 124),(R u124 Z3083 124)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3328,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1105,Z4212,Z1105,Z1105⟩,⟨Z1827,Z5127,Z1827,Z1827⟩,⟨(R u113 Z2509 113),(R Z6606 u104 104),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z300,Z3641,Z300,Z300⟩,⟨Z1323,Z4588,Z1323,Z1323⟩,⟨(R Z1973 u104 104),Z5557,(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R u113 Z2713 113),(R Z6858 u104 104),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R Z506 u76 76),Z3820,(R Z506 u76 76),(R Z506 u76 76)⟩,⟨(R u29 Z1473 29),Z4817,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨Z2206,Z6046,Z2206,Z2206⟩,⟨Z2942,(R Z7257 u104 104),Z2942,Z2942⟩⟩,⟨⟨(R u80 (R Z829 u76 76) 80),(R (R Z4053 u12 12) u76 76),(R u80 (R Z829 u76 76) 80),(R u80 (R Z829 u76 76) 80)⟩,⟨Z1606,(R (R Z4970 u12 12) u76 76),Z1606,Z1606⟩,⟨(R u45 Z2336 45),Z6410,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨(R u124 Z3099 124),Z7562,(R u124 Z3099 124),(R u124 Z3099 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3205,(R (R Z7711 u64 64) u104 104),(R u1 Z11 1)⟩,⟨Z936,(R (R Z4082 u12 12) u76 76),Z936,Z936⟩,⟨Z1733,(R (R Z4997 u12 12) u76 76),Z1733,Z1733⟩,⟨(R u45 Z2395 45),(R Z6504 u104 104),(R u45 Z2395 45),(R u45 Z2395 45)⟩⟩,⟨⟨Z180,Z3417,Z180,Z180⟩,⟨(R u24 Z1154 24),Z4342,(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨Z1858,Z5225,Z1858,Z1858⟩,⟨(R u113 Z2550 113),Z6676,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z343,Z3710,Z343,Z343⟩,⟨Z1357,Z4671,Z1357,Z1357⟩,⟨(R (R Z2053 u39 39) u56 56),Z5754,(R (R Z2053 u39 39) u56 56),(R (R Z2053 u39 39) u56 56)⟩,⟨(R u120 Z2773 120),(R Z6970 u64 64),(R u120 Z2773 120),(R u120 Z2773 120)⟩⟩,⟨⟨(R Z559 u76 76),Z3868,(R Z559 u76 76),(R Z559 u76 76)⟩,⟨(R u93 Z1499 93),Z4875,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨Z2243,Z6148,Z2243,Z2243⟩,⟨Z2999,Z7494,Z2999,Z2999⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3263,Z7752,(R u65 Z29 65)⟩,⟨(R u24 (R u20 Z996 20) 24),(R (R Z4115 u12 12) u76 76),(R u24 (R u20 Z996 20) 24),(R u24 (R u20 Z996 20) 24)⟩,⟨Z1761,(R (R Z5022 u12 12) u76 76),Z1761,Z1761⟩,⟨(R Z2457 u16 16),Z6550,(R Z2457 u16 16),(R Z2457 u16 16)⟩⟩,⟨⟨Z255,Z3467,Z255,Z255⟩,⟨(R Z1199 u88 88),Z4444,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R u109 Z1906 109),Z5453,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u49 Z2587 49),Z6793,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z380,Z3738,Z380,Z380⟩,⟨Z1388,(R (R Z4738 u12 12) u76 76),Z1388,Z1388⟩,⟨Z2156,Z5962,Z2156,Z2156⟩,⟨(R u120 Z2818 120),Z7092,(R u120 Z2818 120),(R u120 Z2818 120)⟩⟩,⟨⟨(R u80 Z708 80),(R (R Z3976 u12 12) u76 76),(R u80 Z708 80),(R u80 Z708 80)⟩,⟨(R u93 Z1531 93),(R (R Z4920 u12 12) u76 76),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u124 Z2285 124),Z6256,(R u124 Z2285 124),(R u124 Z2285 124)⟩,⟨(R u124 Z3033 124),(R Z7523 u104 104),(R u124 Z3033 124),(R u124 Z3033 124)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R u124 (R u120 Z3308 120) 124),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u29 Z1056 29),Z4156,(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨(R u103 Z1810 103),Z5068,(R u103 Z1810 103),(R u103 Z1810 103)⟩,⟨(R u49 Z2495 49),Z6580,(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨Z288,Z3613,Z288,Z288⟩,⟨(R u93 Z1286 93),Z4553,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z1947,Z5527,Z1947,Z1947⟩,⟨Z2628,Z6839,Z2628,Z2628⟩⟩,⟨⟨Z466,Z3774,Z466,Z466⟩,⟨Z1414,Z4771,Z1414,Z1414⟩,⟨Z2185,Z6006,Z2185,Z2185⟩,⟨(R u120 (R (R Z2889 u88 88) u104 104) 120),Z7206,(R u120 (R (R Z2889 u88 88) u104 104) 120),(R u120 (R (R Z2889 u88 88) u104 104) 120)⟩⟩,⟨⟨(R u80 Z807 80),Z4027,(R u80 Z807 80),(R u80 Z807 80)⟩,⟨(R u29 Z1569 29),(R (R Z4955 u12 12) u76 76),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u109 Z2323 109),Z6378,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R u124 Z3087 124),(R Z7543 u104 104),(R u124 Z3087 124),(R u124 Z3087 124)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3339,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1127,Z4228,Z1127,Z1127⟩,⟨Z1831,Z5148,Z1831,Z1831⟩,⟨(R u113 Z2513 113),(R Z6616 u104 104),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z317,Z3647,Z317,Z317⟩,⟨Z1330,Z4599,Z1330,Z1330⟩,⟨(R u103 Z2015 103),Z5576,(R u103 Z2015 103),(R u103 Z2015 103)⟩,⟨Z2734,(R Z6868 u64 64),Z2734,Z2734⟩⟩,⟨⟨(R Z511 u76 76),Z3825,(R Z511 u76 76),(R Z511 u76 76)⟩,⟨(R u29 Z1483 29),Z4826,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨Z2212,Z6058,Z2212,Z2212⟩,⟨Z2965,Z7307,Z2965,Z2965⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R Z4062 u12 12) u76 76),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u80 Z1642 80),(R (R Z4977 u12 12) u76 76),(R u80 Z1642 80),(R u80 Z1642 80)⟩,⟨(R u109 Z2356 109),(R Z6420 u104 104),(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨(R u124 Z3103 124),Z7582,(R u124 Z3103 124),(R u124 Z3103 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3209,(R Z7729 u64 64),(R u1 Z16 1)⟩,⟨Z980,(R (R Z4087 u12 12) u76 76),Z980,Z980⟩,⟨Z1737,(R (R Z5003 u12 12) u76 76),Z1737,Z1737⟩,⟨(R u109 Z2411 109),Z6522,(R u109 Z2411 109),(R u109 Z2411 109)⟩⟩,⟨⟨(R (R Z191 u76 76) u84 84),Z3430,(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,⟨Z1161,Z4368,Z1161,Z1161⟩,⟨(R Z1865 u104 104),Z5262,(R Z1865 u104 104),(R Z1865 u104 104)⟩,⟨(R u113 Z2554 113),(R Z6712 u64 64),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z347,Z3718,Z347,Z347⟩,⟨Z1363,Z4687,Z1363,Z1363⟩,⟨(R u109 Z2115 109),Z5777,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2777,(R Z7011 u104 104),Z2777,Z2777⟩⟩,⟨⟨(R Z563 u76 76),Z3876,(R Z563 u76 76),(R Z563 u76 76)⟩,⟨(R u29 Z1503 29),(R (R Z4904 u12 12) u76 76),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R Z2263 u60 60),Z6180,(R Z2263 u60 60),(R Z2263 u60 60)⟩,⟨Z3017,Z7498,Z3017,Z3017⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R u124 Z3296 124),(R Z7770 u104 104),(R u65 Z34 65)⟩,⟨(R u24 (R u20 Z1000 20) 24),(R (R Z4119 u12 12) u76 76),(R u24 (R u20 Z1000 20) 24),(R u24 (R u20 Z1000 20) 24)⟩,⟨(R Z1786 u39 39),(R (R Z5028 u12 12) u76 76),(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨(R (R Z2461 u16 16) u64 64),Z6560,(R (R Z2461 u16 16) u64 64),(R (R Z2461 u16 16) u64 64)⟩⟩,⟨⟨Z267,Z3506,Z267,Z267⟩,⟨(R u24 (R u20 Z1206 20) 24),Z4478,(R u24 (R u20 Z1206 20) 24),(R u24 (R u20 Z1206 20) 24)⟩,⟨Z1927,Z5466,Z1927,Z1927⟩,⟨(R u49 Z2591 49),Z6800,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R (R Z402 u88 88) u104 104),Z3758,(R (R Z402 u88 88) u104 104),(R (R Z402 u88 88) u104 104)⟩,⟨Z1395,(R (R Z4742 u12 12) u76 76),Z1395,Z1395⟩,⟨Z2170,Z5978,Z2170,Z2170⟩,⟨(R u120 Z2822 120),Z7101,(R u120 Z2822 120),(R u120 Z2822 120)⟩⟩,⟨⟨Z722,Z3984,Z722,Z722⟩,⟨(R u93 Z1535 93),(R (R Z4925 u12 12) u76 76),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u45 Z2303 45),Z6350,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3042,Z7528,Z3042,Z3042⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3318,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u93 Z1076 93),Z4184,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1819,Z5092,Z1819,Z1819⟩,⟨(R u49 Z2499 49),Z6592,(R u49 Z2499 49),(R u49 Z2499 49)⟩⟩,⟨⟨Z292,Z3618,Z292,Z292⟩,⟨(R u93 Z1299 93),Z4564,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z1956,Z5535,Z1956,Z1956⟩,⟨(R u124 Z2662 124),Z6845,(R u124 Z2662 124),(R u124 Z2662 124)⟩⟩,⟨⟨(R Z483 u12 12),Z3797,(R Z483 u12 12),(R Z483 u12 12)⟩,⟨Z1440,Z4799,Z1440,Z1440⟩,⟨Z2189,Z6014,Z2189,Z2189⟩,⟨(R u49 Z2895 49),(R Z7214 u64 64),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u80 Z817 80),Z4043,(R u80 Z817 80),(R u80 Z817 80)⟩,⟨(R u93 Z1583 93),(R (R Z4960 u12 12) u76 76),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u109 Z2328 109),Z6384,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R u124 Z3091 124),Z7548,(R u124 Z3091 124),(R u124 Z3091 124)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3353,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1140,Z4248,Z1140,Z1140⟩,⟨Z1835,Z5164,Z1835,Z1835⟩,⟨(R u113 Z2518 113),(R (R Z6628 u64 64) u104 104),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R Z324 u39 39),Z3663,(R Z324 u39 39),(R Z324 u39 39)⟩,⟨Z1344,Z4604,Z1344,Z1344⟩,⟨(R u103 Z2022 103),Z5608,(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨Z2752,Z6903,Z2752,Z2752⟩⟩,⟨⟨Z530,Z3845,Z530,Z530⟩,⟨(R u93 Z1487 93),Z4838,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨Z2224,(R Z6070 u104 104),Z2224,Z2224⟩,⟨(R u124 Z2975 124),(R Z7312 u104 104),(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z4066 u12 12) u76 76),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z4981 u12 12) u76 76),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u109 Z2360 109),Z6428,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨(R u45 (R u29 Z3121 29) 45),(R Z7589 u104 104),(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z3233 u64 64),Z7735,(R u65 Z21 65)⟩,⟨(R Z986 u84 84),(R (R Z4096 u12 12) u76 76),(R Z986 u84 84),(R Z986 u84 84)⟩,⟨Z1752,(R (R Z5010 u12 12) u76 76),Z1752,Z1752⟩,⟨(R u109 Z2421 109),Z6534,(R u109 Z2421 109),(R u109 Z2421 109)⟩⟩,⟨⟨(R u1 Z201 1),Z3455,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1187,Z4388,Z1187,Z1187⟩,⟨(R Z1869 u104 104),Z5296,(R Z1869 u104 104),(R Z1869 u104 104)⟩,⟨(R u113 Z2558 113),Z6735,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R u24 Z359 24),Z3725,(R u24 Z359 24),(R u24 Z359 24)⟩,⟨Z1376,Z4707,Z1376,Z1376⟩,⟨(R u109 Z2128 109),Z5801,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z2785,Z7082,Z2785,Z2785⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z3880,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u29 Z1507 29),(R (R Z4909 u12 12) u76 76),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨Z2270,(R Z6204 u104 104),Z2270,Z2270⟩,⟨(R Z3023 u60 60),Z7513,(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3300,(R Z7786 u64 64),(R u1 Z39 1)⟩,⟨(R u20 Z1004 20),Z4136,(R u20 Z1004 20),(R u20 Z1004 20)⟩,⟨(R Z1791 u39 39),(R (R Z5041 u12 12) u76 76),(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R u80 Z2477 80),(R Z6566 u64 64),(R u80 Z2477 80),(R u80 Z2477 80)⟩⟩,⟨⟨Z277,Z3564,Z277,Z277⟩,⟨(R u24 (R u20 Z1213 20) 24),Z4516,(R u24 (R u20 Z1213 20) 24),(R u24 (R u20 Z1213 20) 24)⟩,⟨Z1934,Z5480,Z1934,Z1934⟩,⟨(R u113 Z2605 113),(R Z6810 u104 104),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u1 Z421 1),Z3762,(R u1 Z421 1),(R u1 Z421 1)⟩,⟨Z1406,(R (R Z4749 u12 12) u76 76),Z1406,Z1406⟩,⟨Z2177,Z5990,Z2177,Z2177⟩,⟨(R u103 Z2832 103),(R Z7129 u104 104),(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨Z750,Z3996,Z750,Z750⟩,⟨(R u29 Z1555 29),(R (R Z4930 u12 12) u76 76),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u109 Z2315 109),Z6362,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R u124 Z3079 124),Z7532,(R u124 Z3079 124),(R u124 Z3079 124)⟩⟩⟩,⟨⟨⟨Z88,Z3323,Z88,Z88⟩,⟨Z1091,Z4196,Z1091,Z1091⟩,⟨Z1823,Z5101,Z1823,Z1823⟩,⟨(R u49 Z2504 49),(R Z6599 u64 64),(R u49 Z2504 49),(R u49 Z2504 49)⟩⟩,⟨⟨Z296,Z3633,Z296,Z296⟩,⟨Z1311,Z4568,Z1311,Z1311⟩,⟨Z1969,Z5542,Z1969,Z1969⟩,⟨(R u49 Z2682 49),Z6850,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z502,Z3813,Z502,Z502⟩,⟨(R (R Z1460 u76 76) u84 84),Z4808,(R (R Z1460 u76 76) u84 84),(R (R Z1460 u76 76) u84 84)⟩,⟨Z2198,(R Z6026 u64 64),Z2198,Z2198⟩,⟨(R u113 Z2928 113),Z7246,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u80 (R Z824 u76 76) 80),Z4048,(R u80 (R Z824 u76 76) 80),(R u80 (R Z824 u76 76) 80)⟩,⟨(R u93 Z1593 93),(R (R Z4966 u12 12) u76 76),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u45 Z2332 45),(R Z6398 u64 64),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R u124 Z3095 124),Z7553,(R u124 Z3095 124),(R u124 Z3095 124)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3382,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R Z1145 u88 88),Z4314,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z1839,Z5181,Z1839,Z1839⟩,⟨(R u49 Z2523 49),(R Z6650 u64 64),(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z332,Z3675,Z332,Z332⟩,⟨Z1348,Z4618,Z1348,Z1348⟩,⟨(R (R u103 Z2026 103) u104 104),Z5711,(R (R u103 Z2026 103) u104 104),(R (R u103 Z2026 103) u104 104)⟩,⟨(R u120 Z2762 120),Z6949,(R u120 Z2762 120),(R u120 Z2762 120)⟩⟩,⟨⟨Z538,Z3852,Z538,Z538⟩,⟨(R u93 Z1491 93),Z4849,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨Z2235,Z6082,Z2235,Z2235⟩,⟨(R u124 Z2984 124),(R Z7319 u64 64),(R u124 Z2984 124),(R u124 Z2984 124)⟩⟩,⟨⟨Z926,(R (R Z4071 u12 12) u76 76),Z926,Z926⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z4986 u12 12) u76 76),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u109 Z2364 109),Z6436,(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z7612,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z3182 u64 64),Z7699,(R u1 Z6 1)⟩,⟨(R Z932 u84 84),(R (R Z4078 u12 12) u76 76),(R Z932 u84 84),(R Z932 u84 84)⟩,⟨Z1723,(R (R Z4993 u12 12) u76 76),Z1723,Z1723⟩,⟨(R u45 Z2385 45),Z6496,(R u45 Z2385 45),(R u45 Z2385 45)⟩⟩,⟨⟨(R u20 Z160 20),Z3390,(R u20 Z160 20),(R u20 Z160 20)⟩,⟨(R u24 Z1151 24),Z4332,(R u24 Z1151 24),(R u24 Z1151 24)⟩,⟨Z1852,Z5212,Z1852,Z1852⟩,⟨(R u49 Z2530 49),Z6658,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z340,Z3694,Z340,Z340⟩,⟨Z1354,Z4655,Z1354,Z1354⟩,⟨Z2043,Z5738,Z2043,Z2043⟩,⟨Z2770,Z6955,Z2770,Z2770⟩⟩,⟨⟨Z556,Z3857,Z556,Z556⟩,⟨(R u93 Z1496 93),Z4867,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨Z2240,Z6130,Z2240,Z2240⟩,⟨Z2991,Z7491,Z2991,Z2991⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3259,(R Z7746 u104 104),(R u65 Z26 65)⟩,⟨(R u20 Z993 20),(R (R Z4103 u12 12) u76 76),(R u20 Z993 20),(R u20 Z993 20)⟩,⟨Z1757,(R (R Z5016 u12 12) u76 76),Z1757,Z1757⟩,⟨Z2440,Z6544,Z2440,Z2440⟩⟩,⟨⟨(R u65 Z232 65),Z3463,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R Z1196 u88 88),Z4416,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨(R Z1894 u39 39),Z5426,(R Z1894 u39 39),(R Z1894 u39 39)⟩,⟨(R u49 Z2578 49),Z6755,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R u24 Z369 24),Z3733,(R u24 Z369 24),(R u24 Z369 24)⟩,⟨Z1384,(R (R Z4734 u12 12) u76 76),Z1384,Z1384⟩,⟨Z2150,Z5954,Z2150,Z2150⟩,⟨(R u120 Z2815 120),Z7088,(R u120 Z2815 120),(R u120 Z2815 120)⟩⟩,⟨⟨(R Z694 u16 16),Z3886,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u93 Z1528 93),(R (R Z4915 u12 12) u76 76),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨Z2279,Z6238,Z2279,Z2279⟩,⟨(R u124 Z3030 124),Z7518,(R u124 Z3030 124),(R u124 Z3030 124)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R u120 Z3305 120),(R (R Z7814 u64 64) u104 104),(R u65 Z62 65)⟩,⟨(R u20 Z1009 20),Z4151,(R u20 Z1009 20),(R u20 Z1009 20)⟩,⟨Z1800,(R (R Z5050 u12 12) u76 76),Z1800,Z1800⟩,⟨(R u49 Z2492 49),Z6574,(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨Z285,Z3591,Z285,Z285⟩,⟨(R u29 Z1255 29),Z4547,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z1943,Z5510,Z1943,Z1943⟩,⟨(R u113 Z2616 113),Z6833,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z455,Z3769,Z455,Z455⟩,⟨Z1411,Z4766,Z1411,Z1411⟩,⟨Z2182,(R Z6000 u104 104),Z2182,Z2182⟩,⟨(R u120 Z2877 120),Z7202,(R u120 Z2877 120),(R u120 Z2877 120)⟩⟩,⟨⟨Z776,Z4016,Z776,Z776⟩,⟨(R u29 Z1566 29),(R (R Z4952 u12 12) u76 76),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u109 Z2320 109),(R Z6372 u104 104),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R u124 Z3084 124),(R Z7538 u64 64),(R u124 Z3084 124),(R u124 Z3084 124)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3331,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u24 Z1107 24),Z4215,(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨Z1828,Z5136,Z1828,Z1828⟩,⟨(R u113 Z2510 113),(R Z6608 u104 104),(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z302,Z3642,Z302,Z302⟩,⟨Z1327,Z4594,Z1327,Z1327⟩,⟨(R Z1974 u104 104),Z5558,(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R u113 Z2714 113),(R Z6859 u104 104),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R Z507 u76 76),Z3821,(R Z507 u76 76),(R Z507 u76 76)⟩,⟨(R u29 Z1475 29),Z4821,(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨Z2209,Z6047,Z2209,Z2209⟩,⟨Z2946,(R (R Z7271 u64 64) u104 104),Z2946,Z2946⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z4054 u12 12) u76 76),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u24 Z1617 24),(R (R Z4972 u12 12) u76 76),(R u24 Z1617 24),(R u24 Z1617 24)⟩,⟨(R u45 Z2337 45),Z6412,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨(R u124 Z3100 124),Z7578,(R u124 Z3100 124),(R u124 Z3100 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3206,Z7714,(R u1 Z12 1)⟩,⟨(R u20 Z941 20),(R (R Z4083 u12 12) u76 76),(R u20 Z941 20),(R u20 Z941 20)⟩,⟨Z1734,(R (R Z5000 u12 12) u76 76),Z1734,Z1734⟩,⟨(R u45 Z2398 45),Z6510,(R u45 Z2398 45),(R u45 Z2398 45)⟩⟩,⟨⟨(R (R Z188 u76 76) u84 84),Z3422,(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨(R u24 Z1155 24),Z4362,(R u24 Z1155 24),(R u24 Z1155 24)⟩,⟨Z1859,Z5230,Z1859,Z1859⟩,⟨(R u113 Z2551 113),(R Z6706 u64 64),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R u103 Z344 103),Z3712,(R u103 Z344 103),(R u103 Z344 103)⟩,⟨Z1358,Z4672,Z1358,Z1358⟩,⟨(R Z2056 u56 56),Z5760,(R Z2056 u56 56),(R Z2056 u56 56)⟩,⟨(R u120 Z2774 120),Z6987,(R u120 Z2774 120),(R u120 Z2774 120)⟩⟩,⟨⟨(R Z560 u76 76),Z3873,(R Z560 u76 76),(R Z560 u76 76)⟩,⟨Z1500,Z4887,Z1500,Z1500⟩,⟨Z2244,Z6150,Z2244,Z2244⟩,⟨Z3011,Z7495,Z3011,Z3011⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R u124 Z3291 124),(R Z7753 u64 64),(R u65 Z30 65)⟩,⟨(R u20 Z997 20),(R (R Z4116 u12 12) u76 76),(R u20 Z997 20),(R u20 Z997 20)⟩,⟨Z1762,(R (R Z5023 u12 12) u76 76),Z1762,Z1762⟩,⟨(R (R Z2458 u16 16) u64 64),Z6552,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩⟩,⟨⟨Z261,Z3496,Z261,Z261⟩,⟨(R u24 (R u20 Z1202 20) 24),Z4447,(R u24 (R u20 Z1202 20) 24),(R u24 (R u20 Z1202 20) 24)⟩,⟨(R u109 (R u103 Z1911 103) 109),Z5459,(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨(R u49 Z2588 49),Z6795,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u80 Z381 80),Z3739,(R u80 Z381 80),(R u80 Z381 80)⟩,⟨Z1389,(R (R Z4739 u12 12) u76 76),Z1389,Z1389⟩,⟨Z2157,Z5966,Z2157,Z2157⟩,⟨(R u120 (R u103 Z2819 103) 120),Z7093,(R u120 (R u103 Z2819 103) 120),(R u120 (R u103 Z2819 103) 120)⟩⟩,⟨⟨(R u80 Z709 80),Z3979,(R u80 Z709 80),(R u80 Z709 80)⟩,⟨(R u93 Z1532 93),(R (R Z4922 u12 12) u76 76),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R Z2290 u76 76),(R Z6264 u104 104),(R Z2290 u76 76),(R Z2290 u76 76)⟩,⟨(R u124 Z3034 124),Z7524,(R u124 Z3034 124),(R u124 Z3034 124)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R u124 Z3309 124),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u29 Z1057 29),Z4163,(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨Z1811,Z5071,Z1811,Z1811⟩,⟨(R u49 Z2496 49),Z6582,(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨Z289,Z3614,Z289,Z289⟩,⟨(R u93 Z1287 93),Z4554,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z1948,Z5531,Z1948,Z1948⟩,⟨(R (R Z2649 u56 56) u60 60),(R Z6840 u104 104),(R (R Z2649 u56 56) u60 60),(R (R Z2649 u56 56) u60 60)⟩⟩,⟨⟨Z469,Z3793,Z469,Z469⟩,⟨(R u20 Z1415 20),Z4777,(R u20 Z1415 20),(R u20 Z1415 20)⟩,⟨Z2186,Z6008,Z2186,Z2186⟩,⟨(R u120 (R (R Z2890 u88 88) u104 104) 120),(R Z7207 u104 104),(R u120 (R (R Z2890 u88 88) u104 104) 120),(R u120 (R (R Z2890 u88 88) u104 104) 120)⟩⟩,⟨⟨(R u80 Z811 80),Z4028,(R u80 Z811 80),(R u80 Z811 80)⟩,⟨(R u93 Z1580 93),(R (R Z4956 u12 12) u76 76),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u109 Z2324 109),Z6379,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R u124 Z3088 124),(R Z7544 u104 104),(R u124 Z3088 124),(R u124 Z3088 124)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3341,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1128,Z4231,Z1128,Z1128⟩,⟨Z1832,Z5155,Z1832,Z1832⟩,⟨(R u113 Z2514 113),(R Z6620 u104 104),(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z321,Z3649,Z321,Z321⟩,⟨Z1332,Z4600,Z1332,Z1332⟩,⟨(R u103 Z2016 103),Z5580,(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨Z2742,(R Z6873 u64 64),Z2742,Z2742⟩⟩,⟨⟨Z512,Z3830,Z512,Z512⟩,⟨(R u93 Z1484 93),Z4827,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨Z2217,Z6062,Z2217,Z2217⟩,⟨(R Z2968 u60 60),Z7309,(R Z2968 u60 60),(R Z2968 u60 60)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z4063 u12 12) u76 76),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u80 Z1644 80),(R (R Z4978 u12 12) u76 76),(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨(R u109 Z2357 109),Z6422,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨(R u124 Z3104 124),Z7585,(R u124 Z3104 124),(R u124 Z3104 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3211,(R Z7731 u64 64),(R u1 Z18 1)⟩,⟨(R Z983 u84 84),(R (R Z4088 u12 12) u76 76),(R Z983 u84 84),(R Z983 u84 84)⟩,⟨Z1749,(R (R Z5005 u12 12) u76 76),Z1749,Z1749⟩,⟨(R u109 Z2412 109),Z6526,(R u109 Z2412 109),(R u109 Z2412 109)⟩⟩,⟨⟨(R (R Z192 u76 76) u84 84),Z3451,(R (R Z192 u76 76) u84 84),(R (R Z192 u76 76) u84 84)⟩,⟨Z1164,Z4374,Z1164,Z1164⟩,⟨(R Z1866 u104 104),Z5267,(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨(R u113 Z2555 113),Z6713,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z353,Z3719,Z353,Z353⟩,⟨Z1364,Z4691,Z1364,Z1364⟩,⟨(R u109 Z2116 109),Z5788,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2778,(R (R Z7015 u64 64) u104 104),Z2778,Z2778⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z3877,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u29 Z1504 29),(R (R Z4906 u12 12) u76 76),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R (R Z2266 u12 12) u60 60),Z6182,(R (R Z2266 u12 12) u60 60),(R (R Z2266 u12 12) u60 60)⟩,⟨Z3018,Z7499,Z3018,Z3018⟩⟩⟩,⟨⟨⟨Z35,(R u124 Z3297 124),(R (R Z7775 u64 64) u104 104),Z35⟩,⟨(R u24 (R u20 Z1001 20) 24),(R (R Z4120 u12 12) u76 76),(R u24 (R u20 Z1001 20) 24),(R u24 (R u20 Z1001 20) 24)⟩,⟨(R Z1787 u39 39),(R (R Z5036 u12 12) u76 76),(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u80 Z2468 80),Z6562,(R u80 Z2468 80),(R u80 Z2468 80)⟩⟩,⟨⟨Z270,Z3525,Z270,Z270⟩,⟨(R u24 (R u20 Z1207 20) 24),Z4487,(R u24 (R u20 Z1207 20) 24),(R u24 (R u20 Z1207 20) 24)⟩,⟨Z1928,Z5474,Z1928,Z1928⟩,⟨(R u113 Z2602 113),(R Z6805 u64 64),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z406,Z3759,Z406,Z406⟩,⟨Z1396,(R (R Z4744 u12 12) u76 76),Z1396,Z1396⟩,⟨Z2171,Z5980,Z2171,Z2171⟩,⟨(R u120 (R u103 Z2823 103) 120),(R Z7106 u64 64),(R u120 (R u103 Z2823 103) 120),(R u120 (R u103 Z2823 103) 120)⟩⟩,⟨⟨Z724,Z3991,Z724,Z724⟩,⟨(R u93 Z1536 93),(R (R Z4926 u12 12) u76 76),(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u45 Z2312 45),Z6352,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3043,Z7529,Z3043,Z3043⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3319,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u93 Z1077 93),Z4186,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1820,Z5093,Z1820,Z1820⟩,⟨(R u49 Z2500 49),Z6596,(R u49 Z2500 49),(R u49 Z2500 49)⟩⟩,⟨⟨Z293,Z3619,Z293,Z293⟩,⟨Z1304,Z4565,Z1304,Z1304⟩,⟨Z1957,Z5537,Z1957,Z1957⟩,⟨(R u124 (R u120 Z2665 120) 124),(R Z6847 u64 64),(R u124 (R u120 Z2665 120) 124),(R u124 (R u120 Z2665 120) 124)⟩⟩,⟨⟨Z491,Z3799,Z491,Z491⟩,⟨(R u124 Z1443 124),Z4800,(R u124 Z1443 124),(R u124 Z1443 124)⟩,⟨Z2192,Z6016,Z2192,Z2192⟩,⟨(R u49 Z2907 49),Z7216,(R u49 Z2907 49),(R u49 Z2907 49)⟩⟩,⟨⟨(R u80 Z818 80),Z4044,(R u80 Z818 80),(R u80 Z818 80)⟩,⟨(R u93 Z1590 93),(R (R Z4961 u12 12) u76 76),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨Z2329,Z6386,Z2329,Z2329⟩,⟨(R u124 Z3092 124),Z7550,(R u124 Z3092 124),(R u124 Z3092 124)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3359,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z1142 u88 88),Z4250,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z1836,Z5173,Z1836,Z1836⟩,⟨(R u113 Z2519 113),Z6632,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R Z325 u39 39),Z3665,(R Z325 u39 39),(R Z325 u39 39)⟩,⟨Z1345,Z4614,Z1345,Z1345⟩,⟨(R u103 Z2023 103),Z5652,(R u103 Z2023 103),(R u103 Z2023 103)⟩,⟨Z2754,Z6918,Z2754,Z2754⟩⟩,⟨⟨Z531,Z3847,Z531,Z531⟩,⟨(R u93 Z1488 93),Z4842,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨Z2229,(R Z6072 u104 104),Z2229,Z2229⟩,⟨(R u124 Z2976 124),Z7313,(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨Z883,(R (R Z4067 u12 12) u76 76),Z883,Z883⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z4982 u12 12) u76 76),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u109 Z2361 109),Z6430,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨(R u109 (R u93 Z3141 93) 109),Z7590,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z3234 u64 64),(R Z7740 u64 64),(R u65 Z22 65)⟩,⟨Z988,(R (R Z4098 u12 12) u76 76),Z988,Z988⟩,⟨Z1753,(R (R Z5011 u12 12) u76 76),Z1753,Z1753⟩,⟨(R u109 (R u103 Z2422 103) 109),Z6536,(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩⟩,⟨⟨(R u1 Z206 1),Z3456,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1191,Z4395,Z1191,Z1191⟩,⟨(R Z1870 u104 104),Z5301,(R Z1870 u104 104),(R Z1870 u104 104)⟩,⟨Z2574,(R Z6740 u104 104),Z2574,Z2574⟩⟩,⟨⟨Z360,Z3726,Z360,Z360⟩,⟨Z1380,Z4730,Z1380,Z1380⟩,⟨Z2133,Z5805,Z2133,Z2133⟩,⟨Z2787,Z7084,Z2787,Z2787⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z3881,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u29 Z1508 29),(R (R Z4910 u12 12) u76 76),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u124 Z2271 124),Z6210,(R u124 Z2271 124),(R u124 Z2271 124)⟩,⟨(R Z3024 u60 60),(R Z7514 u104 104),(R Z3024 u60 60),(R Z3024 u60 60)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R u124 (R u120 Z3301 120) 124),(R Z7797 u104 104),(R u1 Z40 1)⟩,⟨(R u20 Z1005 20),Z4140,(R u20 Z1005 20),(R u20 Z1005 20)⟩,⟨(R u103 Z1796 103),(R (R Z5042 u12 12) u76 76),(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R u80 Z2480 80),(R Z6567 u64 64),(R u80 Z2480 80),(R u80 Z2480 80)⟩⟩,⟨⟨Z281,Z3566,Z281,Z281⟩,⟨(R u24 Z1215 24),Z4520,(R u24 Z1215 24),(R u24 Z1215 24)⟩,⟨Z1936,Z5489,Z1936,Z1936⟩,⟨(R u113 Z2612 113),Z6811,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R u65 Z434 65),Z3763,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1407,(R (R Z4750 u12 12) u76 76),Z1407,Z1407⟩,⟨Z2178,Z5992,Z2178,Z2178⟩,⟨(R u103 Z2833 103),(R Z7145 u104 104),(R u103 Z2833 103),(R u103 Z2833 103)⟩⟩,⟨⟨(R u80 Z755 80),Z4002,(R u80 Z755 80),(R u80 Z755 80)⟩,⟨(R u29 Z1556 29),(R (R Z4931 u12 12) u76 76),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u109 Z2316 109),Z6364,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R u124 Z3080 124),Z7533,(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3325,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1095,Z4199,Z1095,Z1095⟩,⟨Z1824,Z5105,Z1824,Z1824⟩,⟨(R u49 Z2505 49),(R Z6600 u64 64),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z297,Z3635,Z297,Z297⟩,⟨Z1317,Z4583,Z1317,Z1317⟩,⟨Z1970,Z5544,Z1970,Z1970⟩,⟨(R u49 Z2687 49),(R Z6855 u64 64),(R u49 Z2687 49),(R u49 Z2687 49)⟩⟩,⟨⟨Z503,Z3816,Z503,Z503⟩,⟨(R u29 Z1468 29),Z4812,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨Z2199,(R Z6028 u64 64),Z2199,Z2199⟩,⟨(R u113 Z2933 113),(R Z7247 u64 64),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u80 (R Z825 u76 76) 80),(R (R Z4050 u12 12) u76 76),(R u80 (R Z825 u76 76) 80),(R u80 (R Z825 u76 76) 80)⟩,⟨(R u93 Z1594 93),(R (R Z4967 u12 12) u76 76),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u45 Z2333 45),(R Z6400 u64 64),(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨(R u124 Z3096 124),Z7554,(R u124 Z3096 124),(R u124 Z3096 124)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3384,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1146,Z4316,Z1146,Z1146⟩,⟨Z1840,Z5182,Z1840,Z1840⟩,⟨(R u49 Z2524 49),(R Z6651 u64 64),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R u103 Z333 103),Z3679,(R u103 Z333 103),(R u103 Z333 103)⟩,⟨Z1349,Z4619,Z1349,Z1349⟩,⟨(R (R u103 Z2027 103) u104 104),Z5715,(R (R u103 Z2027 103) u104 104),(R (R u103 Z2027 103) u104 104)⟩,⟨(R u120 Z2763 120),Z6950,(R u120 Z2763 120),(R u120 Z2763 120)⟩⟩,⟨⟨Z550,Z3853,Z550,Z550⟩,⟨(R u93 Z1492 93),Z4850,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨Z2236,Z6084,Z2236,Z2236⟩,⟨(R u124 Z2985 124),Z7321,(R u124 Z2985 124),(R u124 Z2985 124)⟩⟩,⟨⟨Z927,(R (R Z4073 u12 12) u76 76),Z927,Z927⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z4989 u12 12) u76 76),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u109 Z2365 109),Z6440,(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨Z3158,(R Z7617 u64 64),Z3158,Z3158⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37326 ok37326)
