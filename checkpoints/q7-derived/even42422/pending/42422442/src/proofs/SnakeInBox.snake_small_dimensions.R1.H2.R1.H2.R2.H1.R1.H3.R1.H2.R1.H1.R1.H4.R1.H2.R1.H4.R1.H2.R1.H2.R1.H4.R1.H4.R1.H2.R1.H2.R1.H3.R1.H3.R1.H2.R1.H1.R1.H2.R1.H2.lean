import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1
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
private def s33217 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3375425) (lf 57349) (lf 57349)) (node (lf 97318390243469) (lf 116559775957036) (lf 97318390243469) (lf 97318390243469)) (node (lf 15638077641) (lf 1130534360165761072) (lf 15638077641) (lf 15638077641)) (node (lf 132506789388489) (lf 9076626829067826954262) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 11476770955) (lf 3277175) (lf 11476770955) (lf 11476770955)) (node (lf 16308936883) (lf 8855392028460266979400) (lf 16308936883) (lf 16308936883)) (node (lf 132506252353741) (lf 5460866824533992112136) (lf 132506252353741) (lf 132506252353741)) (node (lf 62129856946281) (lf 7674737355146901635140) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 5704687637) (lf 100066161770526) (lf 5704687637) (lf 5704687637)) (node (lf 136902151184567) (lf 1130534357481406472) (lf 136902151184567) (lf 136902151184567)) (node (lf 136353804878024) (lf 9076680864566774104072) (lf 136353804878024) (lf 136353804878024)) (lf 139104664461493)) (node (node (lf 1302559) (lf 136351522422836) (lf 1302559) (lf 1302559)) (node (lf 12819226783) (lf 936833944576983060) (lf 12819226783) (lf 12819226783)) (node (lf 1925349) (lf 9076473702282449567758) (lf 1925349) (lf 1925349)) (lf 8389599345))) (node (node (node (lf 4630618117) (lf 3375437) (lf 4630618117) (lf 4630618117)) (node (lf 61026049777679) (lf 7527091336166825705524) (lf 61026049777679) (lf 61026049777679)) (node (lf 59928551661581) (lf 891820488761327684) (lf 59928551661581) (lf 59928551661581)) (node (lf 9224444023324234301610) (lf 7305739405685070168100) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 112710479093893) (lf 100066027552796) (lf 112710479093893) (lf 112710479093893)) (node (lf 103916265447589) (lf 131955623329876) (lf 103916265447589) (lf 103916265447589)) (node (lf 64327135158341) (lf 8559928836122088685576) (lf 64327135158341) (lf 64327135158341)) (node (lf 62129454063665) (lf 8781695128555888640080) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 3691175955) (lf 7822230222052832739358) (lf 3691175955) (lf 3691175955)) (node (lf 1548459) (lf 882790748511567884) (lf 1548459) (lf 1548459)) (node (lf 1728715) (lf 9076897037348888281096) (lf 1728715) (lf 1728715)) (lf 136905775538391)) (node (node (lf 12886196380) (lf 131954281152576) (lf 12886196380) (lf 12886196380)) (node (lf 11953940561512800755716) (lf 1130517865746268182) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 6778560549) (lf 8560117990604973473806) (lf 6778560549) (lf 6778560549)) (lf 3293443))) (node (node (node (lf 1006706695) (lf 3473755) (lf 1006706695) (lf 1006706695)) (node (lf 131403384938639) (lf 9150666023434607001652) (lf 131403384938639) (lf 131403384938639)) (node (lf 130306960629957) (lf 1062958374113345606) (lf 130306960629957) (lf 130306960629957)) (node (lf 139104127639725) (lf 7674728331454972461094) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 96217938911367) (lf 7084360458003596869660) (lf 96217938911367) (lf 96217938911367)) (node (lf 65424767508519) (lf 85221681618958) (lf 65424767508519) (lf 65424767508519)) (node (lf 121510330671253) (lf 7231799291609604079624) (lf 121510330671253) (lf 121510330671253)) (lf 1085498367650955440)) (node (node (lf 963870385950048390) (lf 116558836432926) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 4362575917) (lf 698140415144149006) (lf 4362575917) (lf 4362575917)) (node (lf 15101305045) (lf 6789194529629104635916) (lf 15101305045) (lf 15101305045)) (lf 66528440393785)) (node (node (lf 1324114369164197927) (lf 1671244) (lf 1324114369164197927) (lf 1324114369164197927)) (node (lf 127008023044231) (lf 1130517866685792292) (lf 127008023044231) (lf 127008023044231)) (node (lf 7986864231) (lf 6789140490831622602772) (lf 7986864231) (lf 7986864231)) (lf 3391773))) (node (node (node (lf 13355835527) (lf 3228009) (lf 13355835527) (lf 13355835527)) (node (lf 7583834161) (lf 9150539929242110165056) (lf 7583834161) (lf 7583834161)) (node (lf 12322920488879407054862) (lf 1071984265065775208) (lf 12322920488879407054862) (lf 12322920488879407054862)) (node (lf 9298226494919463764140) (lf 9076861030542101807152) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 5436219401) (lf 7822338307344378200092) (lf 5436219401) (lf 5436219401)) (node (lf 7010591510958326464662) (lf 1130494775062216712) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 14430036119) (lf 7305703361494888349704) (lf 14430036119) (lf 14430036119)) (lf 68727597867061)) (node (node (lf 1286299) (lf 138550008840236) (lf 1286299) (lf 1286299)) (node (lf 12684992669) (lf 1130533258372415502) (lf 12684992669) (lf 12684992669)) (node (lf 15101321431) (lf 9076842996352382992396) (lf 15101321431) (lf 15101321431)) (lf 16712114361)) (node (node (lf 11745452171) (lf 2031736) (lf 11745452171) (lf 11745452171)) (node (lf 57729796874249) (lf 1130534359494672422) (lf 57729796874249) (lf 57729796874249)) (node (lf 9076870068535266164902) (lf 7674737328758622568468) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3162407)))) (node (node (node (node (lf 1204357) (lf 3522881) (lf 1204357) (lf 1204357)) (node (lf 130304007577741) (lf 138550008840236) (lf 130304007577741) (lf 130304007577741)) (node (lf 1663051) (lf 1130538758212337712) (lf 1663051) (lf 1663051)) (node (lf 1080992019110461640) (lf 7674737329858134196246) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 13624500363) (lf 3187075) (lf 13624500363) (lf 13624500363)) (node (lf 1089971177462849682) (lf 136352864600136) (lf 1089971177462849682) (lf 1089971177462849682)) (node (lf 131956429430988) (lf 7674476113383164837896) (lf 131956429430988) (lf 131956429430988)) (node (lf 7584211049) (lf 8560226106682844512324) (lf 7584211049) (lf 7584211049))) (node (node (lf 117110136283283) (lf 117658348077086) (lf 117110136283283) (lf 117110136283283)) (node (lf 136351858475188) (lf 1130538755527983112) (lf 136351858475188) (lf 136351858475188)) (node (lf 761931) (lf 9076689871766028861448) (lf 761931) (lf 761931)) (lf 9298276040563618382004)) (node (node (lf 10551960982613777399822) (lf 109963377180726) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 12953575609) (lf 1130533258775068692) (lf 12953575609) (lf 12953575609)) (node (lf 1990891) (lf 7231862345302922264590) (lf 1990891) (lf 1990891)) (lf 8389533761))) (node (node (node (lf 9463472261) (lf 3539277) (lf 9463472261) (lf 9463472261)) (node (lf 97318524510351) (lf 8855301945472603127860) (lf 97318524510351) (lf 97318524510351)) (node (lf 100344827939109294114897932) (lf 1130531062973005892) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 68727060930605) (lf 7674728330355460833316) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 918820095354028164) (lf 116558702215196) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 134702591025317) (lf 136353804124246) (lf 134702591025317) (lf 134702591025317)) (node (lf 64327135043605) (lf 6493920521460625080328) (lf 64327135043605) (lf 64327135043605)) (node (lf 132507192107185) (lf 9076861061328427384936) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 5838921751) (lf 7527091324072197799966) (lf 5838921751) (lf 5838921751)) (node (lf 1564843) (lf 936833944040112140) (lf 1564843) (lf 1564843)) (node (lf 1663131) (lf 6789041407241773760524) (lf 1663131) (lf 1663131)) (lf 136905775308983)) (node (node (lf 15033958556) (lf 112163608428616) (lf 15033958556) (lf 15033958556)) (node (lf 117111747289221) (lf 1071941933532561430) (lf 117111747289221) (lf 117111747289221)) (node (lf 15638241445) (lf 7674728318260832927758) (lf 15638241445) (lf 15638241445)) (lf 3482023))) (node (node (node (lf 1543626759) (lf 3440993) (lf 1543626759) (lf 1543626759)) (node (lf 8781442908838841073806) (lf 9150449851752004452406) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 8117504253868195217548) (lf 1130537660177088582) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 132507057823917) (lf 7305739412282139934768) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 95668115988618) (lf 7896017197248293535772) (lf 95668115988618) (lf 95668115988618)) (node (lf 101717107957911) (lf 138001057775643) (lf 101717107957911) (lf 101717107957911)) (node (lf 65426781003847) (lf 8707538817509052563464) (lf 65426781003847) (lf 65426781003847)) (lf 16577896691)) (node (node (lf 3825393685) (lf 136350046027806) (lf 3825393685) (lf 3825393685)) (node (lf 4094074909) (lf 747682759824424974) (lf 4094074909) (lf 4094074909)) (node (lf 14832804045) (lf 7231952416195958210572) (lf 14832804045) (lf 14832804045)) (lf 8121131113)) (node (node (lf 100617059360903) (lf 138552693194836) (lf 100617059360903) (lf 100617059360903)) (node (lf 1035945575462789254) (lf 1130500274633703462) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 7986798631) (lf 6789194534027151147028) (lf 7986798631) (lf 7986798631)) (lf 3522845))) (node (node (node (lf 7305658333200028598407) (lf 3195245) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 132504104607919) (lf 8855446067257749012544) (lf 132504104607919) (lf 132504104607919)) (node (lf 663625) (lf 1130538761970434152) (lf 663625) (lf 663625)) (node (lf 7584210991) (lf 8707746009480191049784) (lf 7584210991) (lf 7584210991))) (node (node (lf 1225023082331226120) (lf 8855392004271011168284) (lf 1225023082331226120) (lf 1225023082331226120)) (node (lf 9076653869361651826838) (lf 1130504670667014152) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 15101255893) (lf 7231952413996934955016) (lf 15101255893) (lf 15101255893)) (lf 112434676557187077582389300)) (node (node (lf 1286173) (lf 109962840309806) (lf 1286173) (lf 1286173)) (node (lf 1564735) (lf 1107970730014720014) (lf 1564735) (lf 1564735)) (node (lf 1585320401457348688) (lf 6051198666989325418510) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 1024123)) (node (node (lf 26941055082509) (lf 95669054717996) (lf 26941055082509) (lf 26941055082509)) (node (lf 110514274869385) (lf 1130504673351368752) (lf 110514274869385) (lf 110514274869385)) (node (lf 66527500738633) (lf 8781695095570539806740) (lf 66527500738633) (lf 66527500738633)) (lf 3309863)))) (node (node (node (node (lf 80273610948740) (lf 3227973) (lf 80273610948740) (lf 80273610948740)) (node (lf 8707655931444491223180) (lf 105564793733166) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 128656552321162) (lf 1130517868027969592) (lf 128656552321162) (lf 128656552321162)) (node (lf 1925227) (lf 9076843001849941131286) (lf 1925227) (lf 1925227))) (node (node (lf 3020136461) (lf 3244417) (lf 3020136461) (lf 3020136461)) (node (lf 64325255864341) (lf 123158993305676) (lf 64325255864341) (lf 64325255864341)) (node (lf 7718215763) (lf 9076428662987640897544) (lf 7718215763) (lf 7718215763)) (node (lf 7584210993) (lf 9076861041537218084932) (lf 7584210993) (lf 7584210993))) (node (node (lf 117110136283269) (lf 1294366) (lf 117110136283269) (lf 117110136283269)) (node (lf 499755) (lf 1130484879725854732) (lf 499755) (lf 499755)) (node (lf 104576584825608356753915930) (lf 9002947931467330224136) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 2023543)) (node (node (lf 12819095695) (lf 131953610063926) (lf 12819095695) (lf 12819095695)) (node (lf 12953559217) (lf 792718756635082774) (lf 12953559217) (lf 12953559217)) (node (lf 7852597349) (lf 8707601871202370748430) (lf 7852597349) (lf 7852597349)) (lf 8120967233))) (node (node (node (lf 10000375941) (lf 3391829) (lf 10000375941) (lf 10000375941)) (node (lf 131403519221927) (lf 7822320306140008218676) (lf 131403519221927) (lf 131403519221927)) (node (lf 130305886871749) (lf 1130534361507938372) (lf 130305886871749) (lf 130305886871749)) (node (lf 110016824881924623630630956) (lf 9002902910864219226148) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 918828892453707908) (lf 138548935098396) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 6936804533563976614036) (lf 131956428636256) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 16443416787) (lf 7674512142180183867400) (lf 16443416787) (lf 16443416787)) (lf 132507057856721)) (node (node (lf 118209782145171) (lf 100066161770526) (lf 118209782145171) (lf 118209782145171)) (node (lf 1466523) (lf 1062934733606715404) (lf 1466523) (lf 1466523)) (node (lf 8389402717) (lf 6789068428839538032652) (lf 8389402717) (lf 8389402717)) (lf 1117028513516142774)) (node (node (lf 125906229502117) (lf 136352864600136) (lf 125906229502117) (lf 125906229502117)) (node (lf 1026937276696404100) (lf 792723704772952100) (lf 1026937276696404100) (lf 1026937276696404100)) (node (lf 16443547845) (lf 8707908115977032499214) (lf 16443547845) (lf 16443547845)) (lf 3408145))) (node (node (node (lf 4764917767) (lf 3539297) (lf 4764917767) (lf 4764917767)) (node (lf 1450033) (lf 116560447045686) (lf 1450033) (lf 1450033)) (node (lf 8707854109071898083468) (lf 1062963871671484496) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 139104127590605) (lf 7305793455477668479024) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 3288457229) (lf 98966515908636) (lf 3288457229) (lf 3288457229)) (node (lf 135802505339063) (lf 698136016694919176) (lf 135802505339063) (lf 135802505339063)) (node (lf 12618104422856248672278) (lf 7674584199774221926408) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 16577880243)) (node (node (lf 153935386165268) (lf 100067101294636) (lf 153935386165268) (lf 153935386165268)) (node (lf 8389107741) (lf 1130511268139532302) (lf 8389107741) (lf 8389107741)) (node (lf 14832738461) (lf 8707691942095406694412) (lf 14832738461) (lf 14832738461)) (lf 136905775554793)) (node (node (lf 126455515504774) (lf 1753174) (lf 126455515504774) (lf 126455515504774)) (node (lf 57729259987013) (lf 891803996086911014) (lf 57729259987013) (lf 57729259987013)) (node (lf 15638257863) (lf 7231952420594004721684) (lf 15638257863) (lf 15638257863)) (lf 3473695))) (node (node (node (lf 9195012228) (lf 3285391) (lf 9195012228) (lf 9195012228)) (node (lf 131953275027628) (lf 9150666030031676768320) (lf 131953275027628) (lf 131953275027628)) (node (lf 62128917192781) (lf 1108015258624950299) (lf 62128917192781) (lf 62128917192781)) (node (lf 132507192058031) (lf 9076689898154307928120) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 14161191059) (lf 117658213859356) (lf 14161191059) (lf 14161191059)) (node (lf 3825655861) (lf 1130512367248523272) (lf 3825655861) (lf 3825655861)) (node (lf 16711950551) (lf 8707691939896383438856) (lf 16711950551) (lf 16711950551)) (lf 136905641320629)) (node (node (lf 10478164998020038606860) (lf 138550143057966) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 4228309039) (lf 1130494775867523092) (lf 4228309039) (lf 4228309039)) (node (lf 1843409) (lf 6051207674188580175886) (lf 1843409) (lf 1843409)) (lf 2072701)) (node (node (lf 90673421238059478307651596) (lf 98967589650476) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 15638012103) (lf 1130512369932877872) (lf 15638012103) (lf 15638012103)) (node (lf 13282160193960349040712) (lf 7305649325995941199894) (lf 13282160193960349040712) (lf 13282160193960349040712)) (lf 3457327)))) (node (node (node (node (lf 2483101701) (lf 3162439) (lf 2483101701) (lf 2483101701)) (node (lf 1433647) (lf 131953073193006) (lf 1433647) (lf 1433647)) (node (lf 59928820162629) (lf 1071957876786708536) (lf 59928820162629) (lf 59928820162629)) (node (lf 15906726059) (lf 7674593222366639472676) (lf 15906726059) (lf 15906726059))) (node (node (lf 95118293049483) (lf 86871887822876) (lf 95118293049483) (lf 95118293049483)) (node (lf 101716973740181) (lf 138552156323916) (lf 101716973740181) (lf 101716973740181)) (node (lf 14430134419) (lf 6493893499862860808200) (lf 14430134419) (lf 14430134419)) (node (lf 7584194641) (lf 8781695123058330501190) (lf 7584194641) (lf 7584194641))) (node (node (lf 954862087049461892) (lf 94568603549726) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 417835) (lf 1130494775330652172) (lf 417835) (lf 417835)) (node (lf 2056413) (lf 9003056017858387312648) (lf 2056413) (lf 2056413)) (lf 13798705064518622167094)) (node (node (lf 12953313437) (lf 109964048269376) (lf 12953313437) (lf 12953313437)) (node (lf 46734412161093) (lf 882790749182656534) (lf 46734412161093) (lf 46734412161093)) (node (lf 7315693637) (lf 7674638246268285353998) (lf 7315693637) (lf 7315693637)) (lf 3162371))) (node (node (node (lf 13221666949) (lf 3424599) (lf 13221666949) (lf 13221666949)) (node (lf 96218744414351) (lf 7896161325630509187124) (lf 96218744414351) (lf 96218744414351)) (node (lf 130306155323589) (lf 936857584546742342) (lf 130306155323589) (lf 130306155323589)) (node (lf 139104396091627) (lf 8781587017975575740452) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 253967) (lf 94568469331996) (lf 253967) (lf 253967)) (node (lf 9002857884217955877012) (lf 9298276037806919712880) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 14832803989) (lf 9076464691784659927048) (lf 14832803989) (lf 14832803989)) (lf 1085498367919587536)) (node (node (lf 118209782145159) (lf 8855355976573503766558) (lf 118209782145159) (lf 118209782145159)) (node (lf 2056347) (lf 1098963530625744908) (lf 2056347) (lf 2056347)) (node (lf 6241820701) (lf 9076473701182937939980) (lf 6241820701) (lf 6241820701)) (lf 1112522164304265398)) (node (node (lf 125355869642884) (lf 117661435084876) (lf 125355869642884) (lf 125355869642884)) (node (lf 5839052807) (lf 1130512369127571492) (lf 5839052807) (lf 5839052807)) (node (lf 7449944167) (lf 6493929535256949604372) (lf 7449944167) (lf 7449944167)) (lf 3375385))) (node (node (node (lf 11208302727) (lf 3309923) (lf 11208302727) (lf 11208302727)) (node (lf 4362477615) (lf 138550679928886) (lf 4362477615) (lf 4362477615)) (node (lf 7449698375) (lf 1130537660848177232) (lf 7449698375) (lf 7449698375)) (node (lf 9298240007368016167116) (lf 8560226095687728234544) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 5436219407) (lf 9298023790048298139676) (lf 5436219407) (lf 5436219407)) (node (lf 100617327796375) (lf 698140414741495816) (lf 100617327796375) (lf 100617327796375)) (node (lf 14967038151) (lf 7305658325498614562824) (lf 14967038151) (lf 14967038151)) (lf 68727597867123)) (node (node (lf 237595) (lf 116559775957036) (lf 237595) (lf 237595)) (node (lf 16980123837) (lf 1130517865209397262) (lf 16980123837) (lf 16980123837)) (node (lf 6510338079) (lf 9002947933666353479692) (lf 6510338079) (lf 6510338079)) (lf 136905775456441)) (node (node (lf 3154485291) (lf 136355548954736) (lf 3154485291) (lf 3154485291)) (node (lf 57729259986953) (lf 1130531060959739942) (lf 57729259986953) (lf 57729259986953)) (node (lf 16040911015) (lf 9002839851673342902292) (lf 16040911015) (lf 16040911015)) (lf 3227941))) (node (node (node (lf 13422895236) (lf 3277173) (lf 13422895236) (lf 13422895236)) (node (lf 1466419) (lf 136352327729216) (lf 1466419) (lf 1466419)) (node (lf 7583965257) (lf 1130537662861443182) (lf 7583965257) (lf 7583965257)) (node (lf 131957436268718) (lf 9002947957855609290808) (lf 131957436268718) (lf 131957436268718))) (node (node (lf 1220629) (lf 138548935098396) (lf 1220629) (lf 1220629)) (node (lf 8120639541) (lf 1130531058946473992) (lf 8120639541) (lf 8120639541)) (node (lf 16711852233) (lf 7674728314962298044424) (lf 16711852233) (lf 16711852233)) (lf 139104933028053)) (node (node (lf 12684861581) (lf 109963242962996) (lf 12684861581) (lf 12684861581)) (node (lf 12953575599) (lf 882790749048438804) (lf 12953575599) (lf 12953575599)) (node (lf 942183) (lf 7231799294908138962958) (lf 942183) (lf 942183)) (lf 1139548161054703804)) (node (node (lf 95119232770189) (lf 105564659515436) (lf 95119232770189) (lf 95119232770189)) (node (lf 128107132035269) (lf 1130531061630828592) (lf 128107132035269) (lf 128107132035269)) (node (lf 136905372803303) (lf 9076590800270807924758) (lf 136905372803303) (lf 136905372803303)) (lf 3424565))))) (node (node (node (node (node (lf 1161938600137375748) (lf 3408193) (lf 1161938600137375748) (lf 1161938600137375748)) (node (lf 130304007577765) (lf 117659287601196) (lf 130304007577765) (lf 130304007577765)) (node (lf 14027399305) (lf 1098975076504469552) (lf 14027399305) (lf 14027399305)) (node (lf 136905372803273) (lf 7305793441184017317910) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 13624254603) (lf 3309943) (lf 13624254603) (lf 13624254603)) (node (lf 12282388627) (lf 117661166649416) (lf 12282388627) (lf 12282388627)) (node (lf 132506252353737) (lf 6493884492663606050824) (lf 132506252353737) (lf 132506252353737)) (node (lf 7584211053) (lf 8560181070686570725444) (lf 7584211053) (lf 7584211053))) (node (node (lf 46732801187861) (lf 105563719991326) (lf 46732801187861) (lf 46732801187861)) (node (lf 136902151184565) (lf 1098963530357309448) (lf 136902151184565) (lf 136902151184565)) (node (lf 136354475983048) (lf 7674737322161552801800) (lf 136354475983048) (lf 136354475983048)) (lf 139104664330421)) (node (node (lf 10551816850382935736334) (lf 138550545711156) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 1581121) (lf 1130517865612050452) (lf 1581121) (lf 1581121)) (node (lf 1990885) (lf 6125057700878335901710) (lf 1990885) (lf 1990885)) (lf 8389599329))) (node (node (node (lf 2483200005) (lf 3391821) (lf 2483200005) (lf 2483200005)) (node (lf 91276186993368266130636814) (lf 7822239241346715402292) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 100344237589254090412032012) (lf 1130512371275055172) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 1941613) (lf 7674674287159932289060) (lf 1941613) (lf 1941613))) (node (node (lf 112711552835717) (lf 105563585773596) (lf 112711552835717) (lf 112711552835717)) (node (lf 103916265447573) (lf 136353669906516) (lf 103916265447573) (lf 103916265447573)) (node (lf 46734814781461) (lf 8707502788712033533960) (lf 46734814781461) (lf 46734814781461)) (node (lf 7583965233) (lf 9003056057440805912656) (lf 7583965233) (lf 7583965233))) (node (node (lf 5838659603) (lf 9297969747952281223198) (lf 5838659603) (lf 5838659603)) (node (lf 1548443) (lf 1130511268005314572) (lf 1548443) (lf 1548443)) (node (lf 2056403) (lf 5534662810227242549260) (lf 2056403) (lf 2056403)) (lf 136905775538359)) (node (node (lf 15033680028) (lf 136352327729216) (lf 15033680028) (lf 15033680028)) (node (lf 11953940565910847266820) (lf 1044920335768289302) (lf 11953940565910847266820) (lf 11953940565910847266820)) (node (lf 15906709733) (lf 8781478919489890746382) (lf 15906709733) (lf 15906709733)) (lf 3326211))) (node (node (node (lf 1543577607) (lf 3318163) (lf 1543577607) (lf 1543577607)) (node (lf 131404458745999) (lf 131953475846196) (lf 131404458745999) (lf 131404458745999)) (node (lf 121509793800333) (lf 1130533262130511942) (lf 121509793800333) (lf 121509793800333)) (node (lf 130307900154029) (lf 7674737338654227218470) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 783713206178758790) (lf 7379508363183486566428) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 65424767508503) (lf 137998641618964) (lf 65424767508503) (lf 65424767508503)) (node (lf 134704470204565) (lf 7305586267904576503816) (lf 134704470204565) (lf 134704470204565)) (lf 1085497268139327664)) (node (node (lf 963870386419851398) (lf 117658348077086) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 4362575901) (lf 1130485979371716622) (lf 4362575901) (lf 4362575901)) (node (lf 15101305037) (lf 7674638245168773726220) (lf 15101305037) (lf 15101305037)) (lf 8121147497)) (node (node (lf 1324114368627269638) (lf 117661971955796) (lf 1324114368627269638) (lf 1324114368627269638)) (node (lf 126458200129735) (lf 1062939682415673380) (lf 126458200129735) (lf 126458200129735)) (node (lf 7449927751) (lf 7305649324896429572116) (lf 7449927751) (lf 7449927751)) (lf 3440925))) (node (node (node (lf 11208417415) (lf 3260777) (lf 11208417415) (lf 11208417415)) (node (lf 11216124835161333678124) (lf 9298113881832055013440) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 1712209) (lf 1130534363923857512) (lf 1712209) (lf 1712209)) (node (lf 9298240007367613317292) (lf 7305793459875714990136) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 1225005487863463944) (lf 9298077833243826683932) (lf 1225005487863463944) (lf 1225005487863463944)) (node (lf 9076653869361651925158) (lf 792718755695558664) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 16577650839) (lf 7674638242969750470664) (lf 16577650839) (lf 16577650839)) (lf 66528305913909)) (node (node (lf 1302683) (lf 1409068) (lf 1302683) (lf 1302683)) (node (lf 16980091053) (lf 1071941932995690510) (lf 16980091053) (lf 16980091053)) (node (lf 15101321375) (lf 8781713105571002810380) (lf 15101321375) (lf 15101321375)) (lf 16712016057)) (node (node (lf 15772016811) (lf 2064508) (lf 15772016811) (lf 15772016811)) (node (lf 114912455614661) (lf 1130537658029604902) (lf 114912455614661) (lf 114912455614661)) (node (lf 1908841) (lf 8560181044298291658772) (lf 1908841) (lf 1908841)) (lf 3211559)))) (node (node (node (node (lf 1138823) (lf 3547567) (lf 1138823) (lf 1138823)) (node (lf 130303739076749) (lf 98967723868206) (lf 130303739076749) (lf 130303739076749)) (node (lf 630859) (lf 882806692436803640) (lf 630859) (lf 630859)) (node (lf 1117020816129425608) (lf 8560181045397803286550) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 7453250302387237781643) (lf 3219847) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 1482805) (lf 138551887888456) (lf 1482805) (lf 1482805)) (node (lf 131956429430984) (lf 8559919828922833928200) (lf 131956429430984) (lf 131956429430984)) (node (lf 62129856913489) (lf 9002947964452679057476) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 99516339626117) (lf 131951999451166) (lf 99516339626117) (lf 99516339626117)) (node (lf 136352328261814) (lf 698136016963354636) (lf 136352328261814) (lf 136352328261814)) (node (lf 778323) (lf 8560226073697495678984) (lf 778323) (lf 778323)) (lf 9150688575524852891828)) (node (node (lf 10671546511) (lf 112162400469046) (lf 10671546511) (lf 10671546511)) (node (lf 12953575601) (lf 1130537656821645332) (lf 12953575601) (lf 12953575601)) (node (lf 133056612319460) (lf 7305649321597894688782) (lf 133056612319460) (lf 133056612319460)) (lf 8389402689))) (node (node (node (lf 10000343173) (lf 3359055) (lf 10000343173) (lf 10000343173)) (node (lf 131403519221931) (lf 9150449850652492824628) (lf 131403519221931) (lf 131403519221931)) (node (lf 114912724082885) (lf 1062957274601717828) (lf 114912724082885) (lf 114912724082885)) (node (lf 62129722466349) (lf 7674737337554715590692) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 918828891447050372) (lf 117658213859356) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 134702591025301) (lf 138552827412566) (lf 134702591025301) (lf 134702591025301)) (node (lf 12544200348022960848916) (lf 6789068426640514777096) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 132507192074449) (lf 9076897090125446414440) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 47832447049751) (lf 8855256897381701435422) (lf 47832447049751) (lf 47832447049751)) (node (lf 1564827) (lf 1130517865075179532) (lf 1564827) (lf 1564827)) (node (lf 9224371956932425629850) (lf 7674485122781442850828) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 135805995245751)) (node (node (lf 1315106069726666756) (lf 116561655005256) (lf 1315106069726666756) (lf 1315106069726666756)) (node (lf 1026937276964864197) (lf 1098963531296833558) (lf 1026937276964864197) (lf 1026937276964864197)) (node (lf 16443613413) (lf 8560181040999756775438) (lf 16443613413) (lf 16443613413)) (lf 3514795))) (node (node (node (lf 2617368583) (lf 3473761) (lf 2617368583) (lf 2617368583)) (node (lf 8781505959783715651726) (lf 105565330604086) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 8707800064226900869260) (lf 1130538759688732742) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 139104396091597) (lf 7674674293757002055728) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 95668115988614) (lf 8855247889082935050268) (lf 95668115988614) (lf 95668115988614)) (node (lf 135802102669491) (lf 138005084799003) (lf 135802102669491) (lf 135802102669491)) (node (lf 65427317907527) (lf 9076473698983914684424) (lf 65427317907527) (lf 65427317907527)) (lf 16443662547)) (node (node (lf 3825393673) (lf 138549069316126) (lf 3825393673) (lf 3825393673)) (node (lf 8389107765) (lf 1130494775464869902) (lf 8389107765) (lf 8389107765)) (node (lf 16980353237) (lf 7305739392490930634764) (lf 16980353237) (lf 16980353237)) (lf 8121131065)) (node (node (lf 127005875364007) (lf 1736788) (lf 127005875364007) (lf 127005875364007)) (node (lf 126458200121478) (lf 1130504672680280102) (lf 126458200121478) (lf 126458200121478)) (node (lf 6912794663) (lf 7231916391796985692180) (lf 6912794663) (lf 6912794663)) (lf 3359007))) (node (node (node (lf 1122313) (lf 3244397) (lf 1122313) (lf 1122313)) (node (lf 132504104607917) (lf 9150593972437638709312) (lf 132504104607917) (lf 132504104607917)) (node (lf 794705) (lf 1071986464089030764) (lf 794705) (lf 794705)) (node (lf 7449960495) (lf 7674737348549831868472) (lf 7449960495) (lf 7449960495))) (node (node (lf 1543675923) (lf 9150539909450900865052) (lf 1543675923) (lf 1543675923)) (node (lf 9076653868811560468630) (lf 882790748243132424) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 14430150857) (lf 7305739390291907379208) (lf 14430150857) (lf 14430150857)) (lf 112434528969722038816768052)) (node (node (lf 10478020865789331144716) (lf 123156980039726) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 4362592311) (lf 1130538755930636302) (lf 4362592311) (lf 4362592311)) (node (lf 1843423) (lf 6789068429939049660430) (lf 1843423) (lf 1843423)) (lf 2072827)) (node (node (lf 59926672416805) (lf 7084360466799689891884) (lf 59926672416805) (lf 59926672416805)) (node (lf 14027399367) (lf 882802294390292528) (lf 14027399367) (lf 14027399367)) (node (lf 66528037642313) (lf 9003056024455457079316) (lf 66528037642313) (lf 66528037642313)) (lf 3326247)))) (node (node (node (node (lf 1089541) (lf 3260741) (lf 1089541) (lf 1089541)) (node (lf 8707709976289488486540) (lf 109962840309806) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 1679437) (lf 1044936279022436408) (lf 1679437) (lf 1679437)) (node (lf 7449976939) (lf 9076861016248450646038) (lf 7449976939) (lf 7449976939))) (node (node (lf 5167620109) (lf 86871887822876) (lf 5167620109) (lf 5167620109)) (node (lf 64324987297813) (lf 9298239989218691383372) (lf 64324987297813) (lf 64324987297813)) (node (lf 14430150867) (lf 5460875831733246869512) (lf 14430150867) (lf 14430150867)) (node (lf 7584194665) (lf 8560226107782356140102) (lf 7584194665) (lf 7584194665))) (node (node (lf 810733704834072708) (lf 7527046288075924013086) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 1007677) (lf 698140415009931276) (lf 1007677) (lf 1007677)) (node (lf 1827037) (lf 9076734907762302648328) (lf 1827037) (lf 1827037)) (lf 66528440148023)) (node (node (lf 14966579343) (lf 136351656640566) (lf 14966579343) (lf 14966579343)) (node (lf 12953526449) (lf 1130500273559961622) (lf 12953526449) (lf 12953526449)) (node (lf 7047258181) (lf 8781388847497343172622) (lf 7047258181) (lf 7047258181)) (lf 7584096321))) (node (node (node (lf 11074117765) (lf 3424597) (lf 11074117765) (lf 11074117765)) (node (lf 105015240155279) (lf 7822338320538517733428) (lf 105015240155279) (lf 105015240155279)) (node (lf 112713566560397) (lf 1130537660042870852) (lf 112713566560397) (lf 112713566560397)) (node (lf 110016382146554406048989228) (lf 9076689887159191650340) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 1171471) (lf 1277980) (lf 1171471) (lf 1171471)) (node (lf 9002857885867424759972) (lf 9298276029010826690656) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 14295916693) (lf 8559955857719852957704) (lf 14295916693) (lf 14295916693)) (lf 132507057856689)) (node (node (lf 100615985488007) (lf 105563719991326) (lf 100615985488007) (lf 100615985488007)) (node (lf 2056371) (lf 1130533258238197772) (lf 2056371) (lf 2056371)) (node (lf 6510321693) (lf 7674512144379207122956) (lf 6510321693) (lf 6510321693)) (lf 1117028513516011702)) (node (node (lf 125906229436549) (lf 138551887888456) (lf 125906229436549) (lf 125906229436549)) (node (lf 1026937276964839556) (lf 1130504672546062372) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 16443547813) (lf 8781695092272004923406) (lf 16443547813) (lf 16443547813)) (lf 3457297))) (node (node (node (lf 4765048839) (lf 3162467) (lf 4765048839) (lf 4765048839)) (node (lf 35737416622125) (lf 117659958689846) (lf 35737416622125) (lf 35737416622125)) (node (lf 7449747527) (lf 1130533262801600592) (lf 7449747527) (lf 7449747527)) (node (lf 139104127590573) (lf 7674728336952530599984) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 5435940877) (lf 7527091322972686172188) (lf 5435940877) (lf 5435940877)) (node (lf 101717107859607) (lf 1130481580922486792) (lf 101717107859607) (lf 101717107859607)) (node (lf 14430134471) (lf 8560027915313891016712) (lf 14430134471) (lf 14430134471)) (lf 16309182643)) (node (node (lf 153935386165256) (lf 105564659515436) (lf 153935386165256) (lf 153935386165256)) (node (lf 12953559221) (lf 891797947900542990) (lf 12953559221) (lf 12953559221)) (node (lf 16980353181) (lf 9076626823570268815372) (lf 16980353181) (lf 16980353181)) (lf 16712130805)) (node (node (lf 126456052375686) (lf 136354475212896) (lf 126456052375686) (lf 126456052375686)) (node (lf 40136939708425) (lf 1130512369261789222) (lf 40136939708425) (lf 40136939708425)) (node (lf 15638257831) (lf 7305739396888977145876) (lf 15638257831) (lf 15638257831)) (lf 3490079))) (node (node (node (lf 109960357789828) (lf 3482023) (lf 109960357789828) (lf 109960357789828)) (node (lf 1080969475564880044) (lf 9298239982621621616704) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 6510223437) (lf 1108015261108060268) (lf 6510223437) (lf 6510223437)) (node (lf 131957436268774) (lf 8560226100085774745656) (lf 131957436268774) (lf 131957436268774))) (node (node (lf 12013723795) (lf 131951865233436) (lf 12013723795) (lf 12013723795)) (node (lf 4362543159) (lf 936833943771676680) (lf 4362543159) (lf 4362543159)) (node (lf 16711868617) (lf 9002839845076273135624) (lf 16711868617) (lf 16711868617)) (lf 139104664576213)) (node (node (lf 85837127663780156267462668) (lf 1425454) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 4228309023) (lf 792718756500865044) (lf 4228309023) (lf 4228309023)) (node (lf 843877) (lf 6124994650483552600078) (lf 843877) (lf 843877)) (lf 8389566573)) (node (node (lf 97318390292645) (lf 7527091331768779194412) (lf 97318390292645) (lf 97318390292645)) (node (lf 13490512009) (lf 936845489918836784) (lf 13490512009) (lf 13490512009)) (node (lf 13282196222757368004680) (lf 7674584207470803320854) (lf 13282196222757368004680) (lf 13282196222757368004680)) (lf 3506479)))) (node (node (node (node (lf 4630585349) (lf 3211591) (lf 4630585349) (lf 4630585349)) (node (lf 26941189316623) (lf 136351119769646) (lf 26941189316623) (lf 26941189316623)) (node (lf 44535388872717) (lf 1130534360702631992) (lf 44535388872717) (lf 44535388872717)) (node (lf 16040943819) (lf 6789194542823244169252) (lf 16040943819) (lf 16040943819))) (node (node (lf 112710479093899) (lf 94568469331996) (lf 112710479093899) (lf 112710479093899)) (node (lf 134702591025331) (lf 117661971955796) (lf 134702591025331) (lf 134702591025331)) (node (lf 16309182611) (lf 6789041405042750504968) (lf 16309182611) (lf 16309182611)) (node (lf 7584194609) (lf 9003056051943247773766) (lf 7584194609) (lf 7584194609))) (node (node (lf 7822230220957683957892) (lf 7379481342685233922078) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 94905178124558540946620442) (lf 792718755963994124) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 1810587) (lf 9076842994153359736840) (lf 1810587) (lf 1810587)) (lf 13798705064518622036022)) (node (node (lf 15100797085) (lf 112163071557696) (lf 15100797085) (lf 15100797085)) (node (lf 46734412128261) (lf 1130511268676403222) (lf 46734412128261) (lf 46734412128261)) (node (lf 7315693605) (lf 7231952417295469838350) (lf 7315693605) (lf 7315693605)) (lf 3187075))) (node (node (node (lf 13221798021) (lf 3359067) (lf 13221798021) (lf 13221798021)) (node (lf 131403384971431) (lf 8855392017465150701620) (lf 131403384971431) (lf 131403384971431)) (node (lf 114912724033677) (lf 1130517868967493702) (lf 114912724033677) (lf 114912724033677)) (node (lf 132507057873101) (lf 9002947946860493013028) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 385039) (lf 9297942725255005323292) (lf 385039) (lf 385039)) (node (lf 9002857885867424645268) (lf 136355548954736) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 16443416773) (lf 6124994647185017716744) (lf 16443416773) (lf 16443416773)) (lf 1085498367919587504)) (node (node (lf 819742003734659206) (lf 9298077834343338311710) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 9224227824150015983770) (lf 1130537656284774412) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 8389369933) (lf 6789140486433576091660) (lf 8389369933) (lf 8389369933)) (lf 2039929)) (node (node (lf 125356406513796) (lf 131955086458956) (lf 125356406513796) (lf 125356406513796)) (node (lf 12027736550504451858438) (lf 936838887815544859) (lf 12027736550504451858438) (lf 12027736550504451858438)) (node (lf 7986815079) (lf 7231799298206673846292) (lf 7986815079) (lf 7986815079)) (lf 3408153))) (node (node (node (lf 13355786375) (lf 3342691) (lf 13355786375) (lf 13355786375)) (node (lf 7583703087) (lf 109964048269376) (lf 7583703087) (lf 7583703087)) (node (lf 7449862215) (lf 1107999867945271376) (lf 7449862215) (lf 7449862215)) (node (lf 9298240007368016167084) (lf 8781587024572645507120) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 3288440841) (lf 105563585773596) (lf 3288440841) (lf 3288440841)) (node (lf 135801968418983) (lf 1130485978969063432) (lf 135801968418983) (lf 135801968418983)) (node (lf 16577716439) (lf 7674593206973476683784) (lf 16577716439) (lf 16577716439)) (lf 68727329415253)) (node (node (lf 253979) (lf 123156845821996) (lf 253979) (lf 253979)) (node (lf 12685058221) (lf 1044920335231418382) (lf 12685058221) (lf 12685058221)) (node (lf 778327) (lf 9076734909961325903884) (lf 778327) (lf 778327)) (lf 16712130745)) (node (node (lf 11745468587) (lf 138554572243056) (lf 11745468587) (lf 11745468587)) (node (lf 57729796874309) (lf 1062940781927301158) (lf 57729796874309) (lf 57729796874309)) (node (lf 16577781959) (lf 7305793440084505690132) (lf 16577781959) (lf 16577781959)) (lf 3260709))) (node (node (node (lf 1138699) (lf 3162487) (lf 1138699) (lf 1138699)) (node (lf 3691421747) (lf 138551351017536) (lf 3691421747) (lf 3691421747)) (node (lf 7584096337) (lf 1130538762373087342) (lf 7584096337) (lf 7584096337)) (node (lf 131957436235950) (lf 9076734934150581715000) (lf 131957436235950) (lf 131957436235950))) (node (node (lf 5704425491) (lf 94568603549726) (lf 5704425491) (lf 5704425491)) (node (lf 8120705081) (lf 1062934733338279944) (lf 8120705081) (lf 8120705081)) (node (lf 16711950537) (lf 8560172030501967134728) (lf 16711950537) (lf 16711950537)) (lf 139104933028021)) (node (node (lf 103914386137229) (lf 112162266251316) (lf 103914386137229) (lf 103914386137229)) (node (lf 12953575583) (lf 1130511268542185492) (lf 12953575583) (lf 12953575583)) (node (lf 942187) (lf 7305586271203111387150) (lf 942187) (lf 942187)) (lf 1139548161054572732)) (node (node (lf 130303739125925) (lf 109962706092076) (lf 130303739125925) (lf 130303739125925)) (node (lf 15638012101) (lf 1062946279485440048) (lf 15638012101) (lf 15638012101)) (node (lf 132506789404873) (lf 7305739397988488773654) (lf 132506789404873) (lf 132506789404873)) (lf 3391803))))) (node (node (node (node (node (lf 1106053) (lf 3473729) (lf 1106053) (lf 1106053)) (node (lf 103915728511117) (lf 131952938975276) (lf 103915728511117) (lf 103915728511117)) (node (lf 15638012041) (lf 1130537658700693552) (lf 15638012041) (lf 15638012041)) (node (lf 9150666052579048063176) (lf 7674728322658879438870) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 11476787339) (lf 3342711) (lf 11476787339) (lf 11476787339)) (node (lf 16308953267) (lf 123158724870216) (lf 16308953267) (lf 16308953267)) (node (lf 123159329734856) (lf 6789032397843495747592) (lf 123159329734856) (lf 123159329734856)) (node (lf 62129856946257) (lf 9002902928456405270596) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 99516339626131) (lf 112160789856286) (lf 99516339626131) (lf 99516339626131)) (node (lf 105565532897460) (lf 1130537656016338952) (lf 105565532897460) (lf 105565532897460)) (node (lf 136354475966664) (lf 8560181037701221892104) (lf 136354475966664) (lf 136354475966664)) (lf 9298276040563618513108)) (node (node (lf 10551960965571011592206) (lf 1474612) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 4362543153) (lf 1044920335634071572) (lf 4362543153) (lf 4362543153)) (node (lf 1925351) (lf 6493992582353198022670) (lf 1925351) (lf 1925351)) (lf 8389599297))) (node (node (node (lf 4630683653) (lf 3457357) (lf 4630683653) (lf 4630683653)) (node (lf 91277957943850287122169870) (lf 9150404814656219037748) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 100344827885064449117683724) (lf 936856485035114564) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 68726792478797) (lf 8707691955289546227748) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 112711552966797) (lf 109961632350236) (lf 112711552966797) (lf 112711552966797)) (node (lf 134702859493557) (lf 138552693194836) (lf 134702859493557) (lf 134702859493557)) (node (lf 64327672045637) (lf 9002650693891923230728) (lf 64327672045637) (lf 64327672045637)) (node (lf 132507192107241) (lf 9076843033735778336848) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 3691241495) (lf 98966650126366) (lf 3691241495) (lf 3691241495)) (node (lf 2056381) (lf 891797947766325260) (lf 2056381) (lf 2056381)) (node (lf 1728667) (lf 6051171644292049518604) (lf 1728667) (lf 1728667)) (lf 136905775440087)) (node (node (lf 123158188507292) (lf 138551351017536) (lf 123158188507292) (lf 123158188507292)) (node (lf 11953940565911115702276) (lf 1130531059885998102) (lf 11953940565911115702276) (lf 11953940565911115702276)) (node (lf 16443580645) (lf 9002839848374808018958) (lf 16443580645) (lf 16443580645)) (lf 3350935))) (node (node (node (lf 2617319431) (lf 3375457) (lf 2617319431) (lf 2617319431)) (node (lf 7010555477762724118670) (lf 136351522422836) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 130305886822541) (lf 1071965573368102982) (lf 130305886822541) (lf 130305886822541)) (node (lf 139104396091621) (lf 9076861025044543668262) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 86871016292486) (lf 7527082315773431414812) (lf 86871016292486) (lf 86871016292486)) (node (lf 65424633159703) (lf 137999849668635) (lf 65424633159703) (lf 65424633159703)) (node (lf 9003002017000365523092) (lf 7674521149379438624776) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 1990771)) (node (node (lf 7896026205551422750854) (lf 9298239963929923944478) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 8389140541) (lf 738675560569667598) (lf 8389140541) (lf 8389140541)) (node (lf 16980386013) (lf 9002803818478277361676) (lf 16980386013) (lf 16980386013)) (lf 8121147449)) (node (node (lf 1324114369164140550) (lf 131955623329876) (lf 1324114369164140550) (lf 1324114369164140550)) (node (lf 117661167575174) (lf 1130537657895387172) (lf 117661167575174) (lf 117661167575174)) (node (lf 7449927719) (lf 7674584206371291693076) (lf 7449927719) (lf 7449927719)) (lf 3473693))) (node (node (node (lf 13355901063) (lf 3309929) (lf 13355901063) (lf 13355901063)) (node (lf 106114751783085) (lf 116561118134336) (lf 106114751783085) (lf 106114751783085)) (node (lf 6510223437) (lf 1130537662458789992) (lf 6510223437) (lf 6510223437)) (node (lf 1957999) (lf 7674728341350577111096) (lf 1957999) (lf 1957999))) (node (node (lf 1225023080049508360) (lf 112160655638556) (lf 1225023080049508360) (lf 1225023080049508360)) (node (lf 9076653869361651925142) (lf 1130500272620437512) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 135804116066455) (lf 8560081958509419560968) (lf 135804116066455) (lf 135804116066455)) (lf 68727329169461)) (node (node (lf 1269907) (lf 100067235512366) (lf 1269907) (lf 1269907)) (node (lf 16980091037) (lf 1130534357884059662) (lf 16980091037) (lf 16980091037)) (node (lf 14967038111) (lf 9076861010750892507148) (lf 14967038111) (lf 14967038111)) (lf 1121531563521933496)) (node (node (lf 1053937981860438154) (lf 7527055302971760164908) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 13490512069) (lf 1130538757541249062) (lf 13490512069) (lf 13490512069)) (node (lf 66528037642341) (lf 8560226080294565445652) (lf 66528037642341) (lf 66528037642341)) (lf 3227943)))) (node (node (node (node (lf 1204359) (lf 3178821) (lf 1204359) (lf 1204359)) (node (lf 6936768500368374268044) (lf 7527091332868290822190) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 15772262603) (lf 1130511270958104632) (lf 15772262603) (lf 15772262603)) (node (lf 1117024664621465800) (lf 8560226081394077073430) (lf 1117024664621465800) (lf 1117024664621465800))) (node (node (lf 1155085) (lf 3416479) (lf 1155085) (lf 1155085)) (node (lf 31339638464533) (lf 9298113888429124780108) (lf 31339638464533) (lf 31339638464533)) (node (lf 1080987069898653896) (lf 8707493781512778776584) (lf 1080987069898653896) (lf 1080987069898653896)) (node (lf 62129856913457) (lf 9076734940747651481668) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 117108525670533) (lf 136350046027806) (lf 117108525670533) (lf 117108525670533)) (node (lf 136352328261812) (lf 1130481581190922252) (lf 136352328261812) (lf 136352328261812)) (node (lf 778315) (lf 8707800026287440527368) (lf 778315) (lf 778315)) (lf 9298262528114529304756)) (node (node (lf 12819095703) (lf 116560447045686) (lf 12819095703) (lf 12819095703)) (node (lf 106115557171377) (lf 1130538756333289492) (lf 106115557171377) (lf 106115557171377)) (node (lf 1876069) (lf 7674584203072756809742) (lf 1876069) (lf 1876069)) (lf 8121098337))) (node (node (node (lf 11074084997) (lf 3457359) (lf 11074084997) (lf 11074084997)) (node (lf 105015240155303) (lf 9298023803242437673012) (lf 105015240155303) (lf 105015240155303)) (node (lf 130306155323595) (lf 1130533261996294212) (lf 130306155323595) (lf 130306155323595)) (node (lf 68726792233005) (lf 8560181053094384680996) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 918828892453707914) (lf 131951865233436) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 103915996881045) (lf 9150666047623862812768) (lf 103915996881045) (lf 103915996881045)) (node (lf 12544308438262509879316) (lf 7231790284410349322248) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 132507192074417) (lf 9076870070726705397868) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 100615985488019) (lf 9150404802561591132190) (lf 100615985488019) (lf 100615985488019)) (node (lf 2056383) (lf 1044920335097200652) (lf 2056383) (lf 2056383)) (node (lf 6510321749) (lf 5534689831825006821388) (lf 6510321749) (lf 6510321749)) (lf 135805189939383)) (node (node (lf 1315106070263537668) (lf 117661166649416) (lf 1315106070263537668) (lf 1315106070263537668)) (node (lf 954875284611965060) (lf 1130537656955863062) (lf 954875284611965060) (lf 954875284611965060)) (node (lf 15906676933) (lf 8560226076996030562318) (lf 15906676933) (lf 15906676933)) (lf 3547567))) (node (node (node (lf 4764852231) (lf 3490145) (lf 4764852231) (lf 4764852231)) (node (lf 8781505959783715618958) (lf 109963377180726) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 8707854109071898132620) (lf 1044949473161969744) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 139104396091565) (lf 8707691961886615994416) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 783713206178758790) (lf 9150395794262824747036) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 105015777091751) (lf 698134917183275016) (lf 105015777091751) (lf 105015777091751)) (node (lf 65426780905495) (lf 6789140484234552836104) (lf 65426780905495) (lf 65426780905495)) (lf 16443662515)) (node (node (lf 3825377289) (lf 95669054717996) (lf 3825377289) (lf 3825377289)) (node (lf 4094009373) (lf 792718756098211854) (lf 4094009373) (lf 4094009373)) (node (lf 14832803997) (lf 7674674273965792755724) (lf 14832803997) (lf 14832803997)) (lf 66528306077753)) (node (node (lf 100067236438150) (lf 131955757547606) (lf 100067236438150) (lf 100067236438150)) (node (lf 1646665) (lf 882796796832153638) (lf 1646665) (lf 1646665)) (node (lf 16040927463) (lf 8560081965106489327636) (lf 16040927463) (lf 16040927463)) (lf 3408159))) (node (node (node (lf 73733) (lf 3309933) (lf 73733) (lf 73733)) (node (lf 105564995961004) (lf 9298167925027583557696) (lf 105564995961004) (lf 105564995961004)) (node (lf 925777) (lf 1130534364192292972) (lf 925777) (lf 925777)) (node (lf 13503521126143666995246) (lf 8560181064089500958776) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 10134659219) (lf 9298113862040845713436) (lf 10134659219) (lf 10134659219)) (node (lf 1515577) (lf 1130511267736879112) (lf 1515577) (lf 1515577)) (node (lf 16711868629) (lf 7674674271766769500168) (lf 16711868629) (lf 16711868629)) (lf 112434676557187076642734132)) (node (node (lf 10478164980977407000588) (lf 131953073193006) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 4362592303) (lf 1130493676355878932) (lf 4362592303) (lf 4362592303)) (node (lf 1843421) (lf 8559955861018387841038) (lf 1843421) (lf 1843421)) (lf 2056435)) (node (node (lf 59926672416781) (lf 7822230229749414133804) (lf 59926672416781) (lf 59926672416781)) (node (lf 128107132035271) (lf 1130511270421233712) (lf 128107132035271) (lf 128107132035271)) (node (lf 108807751488355205487820872) (lf 9076843000750429503508) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (lf 3457325)))) (node (node (node (node (lf 872488965) (lf 3293509) (lf 872488965) (lf 872488965)) (node (lf 8707709974640019669132) (lf 112161863598126) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 59928551710789) (lf 1130531062167699512) (lf 59928551710789) (lf 59928551710789)) (node (lf 16040960235) (lf 6494001601647080685604) (lf 16040960235) (lf 16040960235))) (node (node (lf 5167751181) (lf 6346391615862070296604) (lf 5167751181) (lf 5167751181)) (node (lf 93091568025198314593337364) (lf 131955086458956) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 14295916691) (lf 5534662808028219293704) (lf 14295916691) (lf 14295916691)) (node (lf 62129722695761) (lf 9002947965552190685254) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 954848892909928580) (lf 8855211861385427648542) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 516147) (lf 1130485979237498892) (lf 516147) (lf 516147)) (node (lf 1810643) (lf 8707908112678497615880) (lf 1810643) (lf 1810643)) (lf 65428660084791)) (node (node (lf 105014031999119) (lf 138550679928886) (lf 105014031999119) (lf 105014031999119)) (node (lf 869299194305118384) (lf 828747553654112278) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 7047258149) (lf 9076536752677232869390) (lf 7047258149) (lf 7047258149)) (lf 1729450434685173856))) (node (node (node (lf 13221601413) (lf 3539285) (lf 13221601413) (lf 13221601413)) (node (lf 131404458762415) (lf 8855355988668131672116) (lf 131404458762415) (lf 131404458762415)) (node (lf 130305886871693) (lf 1130538759554515012) (lf 130305886871693) (lf 130305886871693)) (node (lf 110016824881924623630434348) (lf 8560226089090658467876) (lf 110016824881924623630434348) (lf 110016824881924623630434348))) (node (node (lf 3154239499) (lf 6715389547731715719196) (lf 3154239499) (lf 3154239499)) (node (lf 9002857885867424759956) (lf 136354475212896) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 117112149942421) (lf 8707529810309797806088) (lf 117112149942421) (lf 117112149942421)) (lf 132507057660081)) (node (node (lf 118208171532423) (lf 109961766567966) (lf 118208171532423) (lf 118208171532423)) (node (lf 1400987) (lf 1071941932861472780) (lf 1400987) (lf 1400987)) (node (lf 6241820749) (lf 7674521151578461880332) (lf 6241820749) (lf 6241820749)) (lf 9150697582724241866934)) (node (node (lf 98967590576260) (lf 1638472) (lf 98967590576260) (lf 98967590576260)) (node (lf 1630279) (lf 882795697320525860) (lf 1630279) (lf 1630279)) (node (lf 15369543845) (lf 8781713106670514438158) (lf 15369543845) (lf 15369543845)) (lf 3490065))) (node (node (node (lf 9597689991) (lf 3195235) (lf 9597689991) (lf 9597689991)) (node (lf 3288719405) (lf 131953610063926) (lf 3288719405) (lf 3288719405)) (node (lf 5436399631) (lf 1071971070926241872) (lf 5436399631) (lf 5436399631)) (node (lf 130307497500845) (lf 9002893910262034235440) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 3288457225) (lf 100066027552796) (lf 3288457225) (lf 3288457225)) (node (lf 135802102669479) (lf 698139315229851656) (lf 135802102669479) (lf 135802102669479)) (node (lf 16577650899) (lf 6789149491433807593480) (lf 16577650899) (lf 16577650899)) (lf 9224480056519836713138)) (node (node (lf 153935386148872) (lf 109962706092076) (lf 153935386148872) (lf 153935386148872)) (node (lf 12953559213) (lf 1130512367651176462) (lf 12953559213) (lf 12953559213)) (node (lf 6510338135) (lf 7674728317161321299980) (lf 6510338135) (lf 6510338135)) (lf 136905775554745)) (node (node (lf 1035927981531652230) (lf 138553498501216) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 57729796874311) (lf 936839992360697894) (lf 57729796874311) (lf 57729796874311)) (node (lf 16577847527) (lf 7674674278363839266836) (lf 16577847527) (lf 16577847527)) (lf 3178789))) (node (node (node (lf 109960357789828) (lf 3178869) (lf 109960357789828) (lf 109960357789828)) (node (lf 131954281685166) (lf 131954281152576) (lf 131954281685166) (lf 131954281685166)) (node (lf 7583965261) (lf 1108015258960576620) (lf 7583965261) (lf 7583965261)) (node (lf 1080995317913796782) (lf 8707800052675719594040) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 14161207443) (lf 9298275991627431346204) (lf 14161207443) (lf 14161207443)) (node (lf 8120639543) (lf 1130517864806744072) (lf 8120639543) (lf 8120639543)) (node (lf 15101239497) (lf 9076626821371245559816) (lf 15101239497) (lf 15101239497)) (lf 139104664576181)) (node (node (lf 10537312397) (lf 100067638165556) (lf 10537312397) (lf 10537312397)) (node (lf 4228243487) (lf 1130500273425743892) (lf 4228243487) (lf 4228243487)) (node (lf 876645) (lf 6493929531958414721038) (lf 876645) (lf 876645)) (lf 139104664527037)) (node (node (lf 97318390292621) (lf 100067101294636) (lf 97318390292621) (lf 97318390292621)) (node (lf 128106595147913) (lf 1130517867491098672) (lf 128106595147913) (lf 128106595147913)) (node (lf 13282196226605860044872) (lf 7305658333195195957270) (lf 13282196226605860044872) (lf 13282196226605860044872)) (lf 3244337)))) (node (node (node (node (lf 1409392645) (lf 3293511) (lf 1409392645) (lf 1409392645)) (node (lf 61026184060967) (lf 138550143057966) (lf 61026184060967) (lf 61026184060967)) (node (lf 59928820162573) (lf 1130537659237564472) (lf 59928820162573) (lf 59928820162573)) (node (lf 16040943787) (lf 7305703376888051138596) (lf 16040943787) (lf 16040943787))) (node (node (lf 112711552835723) (lf 95667980976156) (lf 112711552835723) (lf 112711552835723)) (node (lf 99517816152213) (lf 9150666041026793046100) (lf 99517816152213) (lf 99517816152213)) (node (lf 1089988771796639890) (lf 7305550239107557474312) (lf 1089988771796639890) (lf 1089988771796639890)) (node (lf 7584161873) (lf 9076843028238220197958) (lf 7584161873) (lf 7584161873))) (node (node (lf 954862087519248516) (lf 8855220868584682405918) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 1564861) (lf 1130500272888872972) (lf 1564861) (lf 1564861)) (node (lf 2056415) (lf 8781713103371979554824) (lf 2056415) (lf 2056415)) (lf 113038991888536552793096246)) (node (node (lf 15101075615) (lf 116561118134336) (lf 15101075615) (lf 15101075615)) (node (lf 11953940565911115726917) (lf 1130512368188047382) (lf 11953940565911115726917) (lf 11953940565911115726917)) (node (lf 7852564549) (lf 7305739393590442262542) (lf 7852564549) (lf 7852564549)) (lf 3195139))) (node (node (node (lf 7231862348606289805445) (lf 3391835) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 131403384971407) (lf 9298113875234985246772) (lf 131403384971407) (lf 131403384971407)) (node (lf 121510062301325) (lf 1044943975603830854) (lf 121510062301325) (lf 121510062301325)) (node (lf 132507057873069) (lf 9076734923155465437220) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 3154370575) (lf 95667980976156) (lf 3154370575) (lf 3154370575)) (node (lf 1499191) (lf 138554572243056) (lf 1499191) (lf 1499191)) (node (lf 14295802005) (lf 6493929528659879837704) (lf 14295802005) (lf 14295802005)) (lf 8892402629997261095088)) (node (node (lf 963857191810515078) (lf 112160789856286) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 1548349) (lf 1130538755796418572) (lf 1548349) (lf 1548349)) (node (lf 6241755165) (lf 7305649320498383061004) (lf 6241755165) (lf 6241755165)) (lf 8121147509)) (node (node (lf 1026919682631049348) (lf 136353133035596) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 118210990497927) (lf 936838892849070116) (lf 118210990497927) (lf 118210990497927)) (node (lf 7047274567) (lf 7305586274501646270484) (lf 7047274567) (lf 7047274567)) (lf 3424537))) (node (node (node (lf 10134610055) (lf 3178857) (lf 10134610055) (lf 10134610055)) (node (lf 4362477613) (lf 112163071557696) (lf 4362477613) (lf 4362477613)) (node (lf 7449665551) (lf 1130538760359821392) (lf 7449665551) (lf 7449665551)) (node (lf 8855504637150434525356) (lf 9002947953457562779696) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 5435924489) (lf 7822320292945868685340) (lf 5435924489) (lf 5435924489)) (node (lf 105015642742935) (lf 738675560167014408) (lf 105015642742935) (lf 105015642742935)) (node (lf 14967038103) (lf 6789194527430081380360) (lf 14967038103) (lf 14967038103)) (lf 68727329415221)) (node (node (lf 221203) (lf 131952938975276) (lf 221203) (lf 221203)) (node (lf 12685058205) (lf 1130531059349127182) (lf 12685058205) (lf 12685058205)) (node (lf 6376054815) (lf 8707908114877520871436) (lf 6376054815) (lf 6376054815)) (lf 16712114409)) (node (node (lf 11611234443) (lf 1966192) (lf 11611234443) (lf 11611234443)) (node (lf 44535120437257) (lf 1130533259983028262) (lf 44535120437257) (lf 44535120437257)) (node (lf 16577781927) (lf 7674728321559367811092) (lf 16577781927) (lf 16577781927)) (lf 3309861))) (node (node (node (lf 1006739467) (lf 3211639) (lf 1006739467) (lf 1006739467)) (node (lf 12282405043) (lf 8855355999663247949896) (lf 12282405043) (lf 12282405043)) (node (lf 123709085556937) (lf 1130538762775740532) (lf 123709085556937) (lf 123709085556937)) (node (lf 131407344877742) (lf 9076861034940148318264) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 3557007381) (lf 95668115193886) (lf 3557007381) (lf 3557007381)) (node (lf 106115288719541) (lf 1130533257969762312) (lf 106115288719541) (lf 106115288719541)) (node (lf 123159665344712) (lf 8781532959386884407304) (lf 123159665344712) (lf 123159665344712)) (lf 136905641074869)) (node (node (lf 121506572181645) (lf 116560312827956) (lf 121506572181645) (lf 121506572181645)) (node (lf 12819292335) (lf 891797948303196180) (lf 12819292335) (lf 12819292335)) (node (lf 1594336947366314084) (lf 7674521152677973508110) (lf 1594336947366314084) (lf 1594336947366314084)) (lf 1139548160517701820)) (node (node (lf 130303739125901) (lf 112161729380396) (lf 130303739125901) (lf 130303739125901)) (node (lf 13490495625) (lf 1130533260654116912) (lf 13490495625) (lf 13490495625)) (node (lf 136904835915977) (lf 7674674279463350894614) (lf 136904835915977) (lf 136904835915977)) (lf 3506491))))) (node (node (node (node (node (lf 1138821) (lf 3506497) (lf 1138821) (lf 1138821)) (node (lf 130304812916909) (lf 136350985551916) (lf 130304812916909) (lf 130304812916909)) (node (lf 8560226109437932765320) (lf 1107982275759226928) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 1117024664621465828) (lf 8560172038198548529174) (lf 1117024664621465828) (lf 1117024664621465828))) (node (node (lf 13624270987) (lf 3449251) (lf 13624270987) (lf 13624270987)) (node (lf 16308920467) (lf 131954818023496) (lf 16308920467) (lf 16308920467)) (node (lf 131955422757064) (lf 7305541231908302716936) (lf 131955422757064) (lf 131955422757064)) (node (lf 62129856946225) (lf 9076689904751377694788) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 117108525670547) (lf 116558836432926) (lf 117108525670547) (lf 117108525670547)) (node (lf 1116998273120780468) (lf 1107970729612066824) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 761939) (lf 9002902895471056437256) (lf 761939) (lf 761939)) (lf 9298276040563618513076)) (node (node (lf 10551960982613777399830) (lf 105565330604086) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 11806208975238779568176) (lf 1130531059751780372) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 1990887) (lf 6789140487533087719438) (lf 1990887) (lf 1990887)) (lf 8389533793))) (node (node (node (lf 4630814725) (lf 3490125) (lf 4630814725) (lf 4630814725)) (node (lf 97318524510375) (lf 7822284277342989189172) (lf 97318524510375) (lf 97318524510375)) (node (lf 100344827939109294114947084) (lf 1130517868833275972) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 68727060930637) (lf 7305793448880598712356) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 774704907278172292) (lf 112160655638556) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 101716973625493) (lf 131955757547606) (lf 101716973625493) (lf 101716973625493)) (node (lf 51132995510293) (lf 5534689829625983565832) (lf 51132995510293) (lf 51132995510293)) (node (lf 132507192107217) (lf 9076861048134287851600) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 5838725143) (lf 7084369466302363254814) (lf 5838725143) (lf 5838725143)) (node (lf 1564851) (lf 1130512367516958732) (lf 1564851) (lf 1564851)) (node (lf 2056395) (lf 6493893502061884063756) (lf 2056395) (lf 2056395)) (lf 136905775440055)) (node (node (lf 15033958558) (lf 1572928) (lf 15033958558) (lf 15033958558)) (node (lf 117111747322053) (lf 1130533258909286422) (lf 117111747322053) (lf 117111747322053)) (node (lf 15638241477) (lf 9076626824669780443150) (lf 15638241477) (lf 15638241477)) (lf 3449251))) (node (node (node (lf 4764803079) (lf 3408225) (lf 4764803079) (lf 4764803079)) (node (lf 8781505959783715651750) (lf 138550545711156) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 8707854109071898132676) (lf 1130534361642156102) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 132507057823949) (lf 7231952435987167510576) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 95667109314694) (lf 7822230220953321111580) (lf 95667109314694) (lf 95667109314694)) (node (lf 101717107957927) (lf 96767426125872) (lf 101717107957927) (lf 101717107957927)) (node (lf 1761367) (lf 8559964864919107715080) (lf 1761367) (lf 1761367)) (lf 7986913395)) (node (node (lf 1543675913) (lf 131951999451166) (lf 1543675913) (lf 1543675913)) (node (lf 4094074925) (lf 1130493675953225742) (lf 4094074925) (lf 4094074925)) (node (lf 15101304989) (lf 9076590794773249785868) (lf 15101304989) (lf 15101304989)) (lf 66528440295481)) (node (node (lf 10847144912193109417990) (lf 136353669906516) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 126457260597382) (lf 792724804284579878) (lf 126457260597382) (lf 126457260597382)) (node (lf 7986798663) (lf 6789149498030877360148) (lf 7986798663) (lf 7986798663)) (lf 3490077))) (node (node (node (lf 13356032135) (lf 3342697) (lf 13356032135) (lf 13356032135)) (node (lf 132503030849709) (lf 117660629778496) (lf 132503030849709) (lf 132503030849709)) (node (lf 663629) (lf 1108013062084804712) (lf 663629) (lf 663629)) (node (lf 62129856929839) (lf 8560172056890246201400) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 1225023082331226124) (lf 7896161312436369653788) (lf 1225023082331226124) (lf 1225023082331226124)) (node (lf 9076626847213796245654) (lf 828747552714588168) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 9076798001593970114710) (lf 9002803816279254106120) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 112434676557187077582389332)) (node (node (lf 1269899) (lf 105564793733166) (lf 1269899) (lf 1269899)) (node (lf 9298023808193998979228) (lf 1130537656418992142) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 1843297) (lf 5534689832924518449166) (lf 1843297) (lf 1843297)) (lf 2056315)) (node (node (lf 1417261) (lf 9297942734051098345516) (lf 1417261) (lf 1417261)) (node (lf 128106595147973) (lf 828759098861748272) (lf 128106595147973) (lf 128106595147973)) (node (lf 62129454227529) (lf 9002947938064399990804) (lf 62129454227529) (lf 62129454227529)) (lf 3260711)))) (node (node (node (node (lf 1204363) (lf 3195205) (lf 1204363) (lf 1204363)) (node (lf 8707709976289488486564) (lf 100067235512366) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 13758980235) (lf 1130512370469748792) (lf 13758980235) (lf 13758980235)) (node (lf 1117024664621449416) (lf 9076734915458884042774) (lf 1117024664621449416) (lf 1117024664621449416))) (node (node (lf 3020005387) (lf 3383707) (lf 3020005387) (lf 3020005387)) (node (lf 64325255864357) (lf 116561923440716) (lf 64325255864357) (lf 64325255864357)) (node (lf 5839167571) (lf 9002641686692668473352) (lf 5839167571) (lf 5839167571)) (node (lf 7584211025) (lf 9076843027138708570180) (lf 7584211025) (lf 7584211025))) (node (node (lf 117110136348821) (lf 138549069316126) (lf 117110136348821) (lf 117110136348821)) (node (lf 516157) (lf 698139315498287116) (lf 516157) (lf 516157)) (node (lf 680011) (lf 8781587002582412951560) (lf 680011) (lf 680011)) (lf 9298276040562678857908)) (node (node (lf 14966579351) (lf 123157516910646) (lf 14966579351) (lf 14966579351)) (node (lf 12953559225) (lf 1130494776001740822) (lf 12953559225) (lf 12953559225)) (node (lf 7315726437) (lf 8560027918612425900046) (lf 7315726437) (lf 7315726437)) (lf 8121098305))) (node (node (node (lf 13221568645) (lf 3375445) (lf 13221568645) (lf 13221568645)) (node (lf 97318524477583) (lf 105565196386356) (lf 97318524477583) (lf 97318524477583)) (node (lf 114912724082829) (lf 1071964473856475204) (lf 114912724082829) (lf 114912724082829)) (node (lf 110016824881924623630630988) (lf 8707755005684329529380) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 7527046286980775231620) (lf 136349911810076) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 134702322458773) (lf 9298240000213807661152) (lf 134702322458773) (lf 134702322458773)) (node (lf 14295916741) (lf 7305577260705321746440) (lf 14295916741) (lf 14295916741)) (node (lf 132507191877809) (lf 9076897092324469669996) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 118208171532435) (lf 9297978755151535980574) (lf 118208171532435) (lf 118208171532435)) (node (lf 1466539) (lf 1130531059214909452) (lf 1466539) (lf 1466539)) (node (lf 6510321741) (lf 6493920523659648335884) (lf 6510321741) (lf 6510321741)) (lf 1117028513516142806)) (node (node (lf 99517413499013) (lf 131954818023496) (lf 99517413499013) (lf 99517413499013)) (node (lf 1026932878649892996) (lf 1130538756467507222) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 15906676901) (lf 9076734911060837531662) (lf 15906676901) (lf 15906676901)) (lf 3383707))) (node (node (node (lf 2617434119) (lf 3514795) (lf 2617434119) (lf 2617434119)) (node (lf 8781505959233624260750) (lf 7896125297933001785398) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 8707854107422429315212) (lf 1130531063778312272) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 132507057627309) (lf 9076626843361478115376) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 1006739465) (lf 9297969746852769595420) (lf 1006739465) (lf 1006739465)) (node (lf 105015777091735) (lf 1130480481410842632) (lf 105015777091735) (lf 105015777091735)) (node (lf 12617996332616565440534) (lf 7305649318299359805448) (lf 12617996332616565440534) (lf 12617996332616565440534)) (lf 16577880275)) (node (node (lf 153933104447496) (lf 98967589650476) (lf 153933104447496) (lf 153933104447496)) (node (lf 8389107757) (lf 882790748645785614) (lf 8389107757) (lf 8389107757)) (node (lf 16980353229) (lf 8560117989505461846028) (lf 16980353229) (lf 16980353229)) (lf 8121032761)) (node (node (lf 126456052433063) (lf 136353804124246) (lf 126456052433063) (lf 126456052433063)) (node (lf 44535120453701) (lf 1130511269750145062) (lf 44535120453701) (lf 44535120453701)) (node (lf 16577798375) (lf 9002803822876323872788) (lf 16577798375) (lf 16577798375)) (lf 3440927))) (node (node (node (lf 598025) (lf 3162479) (lf 598025) (lf 598025)) (node (lf 1080969475564880044) (lf 123158187999296) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 5436448841) (lf 1130537662727225452) (lf 5436448841) (lf 5436448841)) (node (lf 132507192090799) (lf 8781541992974418231352) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 12013707411) (lf 116558702215196) (lf 12013707411) (lf 12013707411)) (node (lf 35737953558581) (lf 891797947497889800) (lf 35737953558581) (lf 35737953558581)) (node (lf 15101255881) (lf 8560117987306438590472) (lf 15101255881) (lf 15101255881)) (lf 139104933028083)) (node (node (lf 10478164998020038606868) (lf 136351119769646) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 4362592287) (lf 747682760227078164) (lf 4362592287) (lf 4362592287)) (node (lf 15101305041) (lf 9002677718788222386190) (lf 15101305041) (lf 15101305041)) (lf 2056427)) (node (node (lf 59926403915789) (lf 8855247897879028072492) (lf 59926403915789) (lf 59926403915789)) (node (lf 114912455614601) (lf 891809493645049904) (lf 114912455614601) (lf 114912455614601)) (node (lf 13282196226605860044900) (lf 9076861015148939018260) (lf 13282196226605860044900) (lf 13282196226605860044900)) (lf 3506477)))) (node (node (node (node (lf 1409359877) (lf 3342661) (lf 1409359877) (lf 1409359877)) (node (lf 8707709976289488437388) (lf 116559910174766) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 42336231399437) (lf 1130533261190987832) (lf 42336231399437) (lf 42336231399437)) (node (lf 15906726091) (lf 7305658340891777351716) (lf 15906726091) (lf 15906726091))) (node (node (lf 42334217805837) (lf 7526983236581629083676) (lf 42334217805837) (lf 42334217805837)) (node (lf 101716973740197) (lf 136353133035596) (lf 101716973740197) (lf 101716973740197)) (node (lf 16309215443) (lf 6051171642093026263048) (lf 16309215443) (lf 16309215443)) (node (lf 62129722695729) (lf 9076734941847163109446) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 954862087519248530) (lf 9297933719155262193694) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 516139) (lf 738675560435449868) (lf 516139) (lf 516139)) (node (lf 1810635) (lf 8781695088973470040072) (lf 1810635) (lf 1810635)) (lf 13798705064518622167126)) (node (node (lf 8191210140077751713934) (lf 1490998) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 1613893) (lf 1130504671606538262) (lf 1613893) (lf 1613893)) (node (lf 7852630117) (lf 6789194530728616263694) (lf 7852630117) (lf 7852630117)) (lf 1729448235124916288))) (node (node (node (lf 11074183301) (lf 3359063) (lf 11074183301) (lf 11074183301)) (node (lf 131403519221903) (lf 112162266251316) (lf 131403519221903) (lf 131403519221903)) (node (lf 121510062301381) (lf 936857579513495579) (lf 121510062301381) (lf 121510062301381)) (node (lf 110016824881924623227781164) (lf 8707800041680603316260) (lf 110016824881924623227781164) (lf 110016824881924623227781164))) (node (node (lf 3154370575) (lf 8855211860285916020764) (lf 3154370575) (lf 3154370575)) (node (lf 9002839869819446395028) (lf 138553498501216) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 16443482325) (lf 9002677715489687502856) (lf 16443482325) (lf 16443482325)) (lf 132506789224625)) (node (node (lf 118209782210711) (lf 7896125284738862252062) (lf 118209782210711) (lf 118209782210711)) (node (lf 2056363) (lf 1130534357749841932) (lf 2056363) (lf 2056363)) (node (lf 8389369941) (lf 8707538819708075819020) (lf 8389369941) (lf 8389369941)) (lf 1117028512710705334)) (node (node (lf 125356406571173) (lf 116561923440716) (lf 125356406571173) (lf 125356406571173)) (node (lf 5839069255) (lf 891802896575283236) (lf 5839069255) (lf 5839069255)) (node (lf 1892455) (lf 9076861011850404134926) (lf 1892455) (lf 1892455)) (lf 3522833))) (node (node (node (lf 10134560903) (lf 3228003) (lf 10134560903) (lf 10134560903)) (node (lf 62125695688749) (lf 136351656640566) (lf 62125695688749) (lf 62125695688749)) (node (lf 7449747471) (lf 1130534362313244752) (lf 7449747471) (lf 7449747471)) (node (lf 139104127393965) (lf 7674737344151785357360) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 5435940873) (lf 7822284264148849655836) (lf 5435940873) (lf 5435940873)) (node (lf 135802102669463) (lf 1130484879457419272) (lf 135802102669463) (lf 135802102669463)) (node (lf 14430134423) (lf 7231871349203642138632) (lf 14430134423) (lf 14430134423)) (lf 2007157)) (node (node (lf 1269787) (lf 112161729380396) (lf 1269787) (lf 1269787)) (node (lf 12953559197) (lf 936833944174329870) (lf 12953559197) (lf 12953559197)) (node (lf 794719) (lf 8560226075896518934540) (lf 794719) (lf 794719)) (lf 16712130793)) (node (node (lf 1400875) (lf 1835104) (lf 1400875) (lf 1400875)) (node (lf 44535120453641) (lf 1130517866820010022) (lf 44535120453641) (lf 44535120453641)) (node (lf 16040911047) (lf 8560117993903508357140) (lf 16040911047) (lf 16040911047)) (lf 3195173))) (node (node (node (lf 13422895238) (lf 3195253) (lf 13422895238) (lf 13422895238)) (node (lf 131954281685164) (lf 9298276011418640646208) (lf 131954281685164) (lf 131954281685164)) (node (lf 6510223433) (lf 1130538762238869612) (lf 6510223433) (lf 6510223433)) (node (lf 1080995317913796782) (lf 8781587028970692018232) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 7748434236364146507923) (lf 136349911810076) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 4362543157) (lf 1044920334828765192) (lf 4362543157) (lf 4362543157)) (node (lf 16711950549) (lf 7305793433487435923464) (lf 16711950549) (lf 16711950549)) (lf 139104933028069)) (node (node (lf 12684861589) (lf 105565196386356) (lf 12684861589) (lf 12684861589)) (node (lf 12953575607) (lf 1130504671472320532) (lf 12953575607) (lf 12953575607)) (node (lf 942181) (lf 6789077437138304417806) (lf 942181) (lf 942181)) (lf 1139548161054703836)) (node (node (lf 130304007577771) (lf 7822284272944942678060) (lf 130304007577771) (lf 130304007577771)) (node (lf 14027399365) (lf 1044931880975925296) (lf 14027399365) (lf 14027399365)) (node (lf 13282196226605860028488) (lf 6789194535126662774806) (lf 13282196226605860028488) (lf 13282196226605860028488)) (lf 3391797)))) (node (node (node (node (lf 2483134469) (lf 3342663) (lf 2483134469) (lf 2483134469)) (node (lf 61026184060943) (lf 7084369478396991160372) (lf 61026184060943) (lf 61026184060943)) (node (lf 59929625468997) (lf 1130538758749208632) (lf 59929625468997) (lf 59929625468997)) (node (lf 15772246187) (lf 7674638258362913259556) (lf 15772246187) (lf 15772246187))) (node (node (lf 95118293049477) (lf 98966515908636) (lf 95118293049477) (lf 95118293049477)) (node (lf 134702322573461) (lf 9298239993616737894484) (lf 134702322573461) (lf 134702322573461)) (node (lf 1744981) (lf 7674485120582419595272) (lf 1744981) (lf 1744981)) (node (lf 7584161841) (lf 9076861042636729712710) (lf 7584161841) (lf 7584161841))) (node (node (lf 1237015) (lf 9297942726354516951070) (lf 1237015) (lf 1237015)) (node (lf 1548467) (lf 1130504670935449612) (lf 1548467) (lf 1548467)) (node (lf 1826971) (lf 9076861008551869251592) (lf 1826971) (lf 1826971)) (lf 13798705064517816729654)) (node (node (lf 15101075613) (lf 123158187999296) (lf 15101075613) (lf 15101075613)) (node (lf 11953868503918762827780) (lf 936833944711200790) (lf 11953868503918762827780) (lf 11953868503918762827780)) (node (lf 7852564517) (lf 7674674275065304383502) (lf 7852564517) (lf 7852564517)) (lf 3219847))) (node (node (node (lf 1105927) (lf 3440987) (lf 1105927) (lf 1105927)) (node (lf 105015105872015) (lf 116560312827956) (lf 105015105872015) (lf 105015105872015)) (node (lf 130306155323533) (lf 1130531063107223622) (lf 130306155323533) (lf 130306155323533)) (node (lf 139104127639757) (lf 9076861023945032040484) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 96217938911371) (lf 6715425576528734748700) (lf 96217938911371) (lf 96217938911371)) (node (lf 31339772698647) (lf 138555109113976) (lf 31339772698647) (lf 31339772698647)) (node (lf 16443416725) (lf 6789077433839769534472) (lf 16443416725) (lf 16443416725)) (lf 1085498367919390896)) (node (node (lf 963870386419851410) (lf 9298113863140357341214) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 4362575925) (lf 698139315632504846) (lf 4362575925) (lf 4362575925)) (node (lf 8389369885) (lf 7674584201973245181964) (lf 8389369885) (lf 8389369885)) (lf 66528440393833)) (node (node (lf 1368103) (lf 138552156323916) (lf 1368103) (lf 1368103)) (node (lf 127007083520135) (lf 936838890701586468) (lf 127007083520135) (lf 127007083520135)) (node (lf 7047274535) (lf 7674521155976508391444) (lf 7047274535) (lf 7047274535)) (lf 3375389))) (node (node (node (lf 11208351879) (lf 3211625) (lf 11208351879) (lf 11208351879)) (node (lf 7583703085) (lf 8855392024062220468288) (lf 7583703085) (lf 7583703085)) (node (lf 12322848423588385046542) (lf 1130533264412213352) (lf 12322848423588385046542) (lf 12322848423588385046542)) (node (lf 9298240007368015970476) (lf 8781695110963702595632) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 5436219405) (lf 8855337961075482624028) (lf 5436219405) (lf 5436219405)) (node (lf 135801968320663) (lf 747682759421771784) (lf 135801968320663) (lf 135801968320663)) (node (lf 16577650887) (lf 7231916385199915925512) (lf 16577650887) (lf 16577650887)) (lf 68727597867093)) (node (node (lf 221195) (lf 136350985551916) (lf 221195) (lf 221195)) (node (lf 16980091061) (lf 1062934733740933134) (lf 16980091061) (lf 16980091061)) (node (lf 778271) (lf 8781695091172493295628) (lf 778271) (lf 778271)) (lf 136905641238713)) (node (node (lf 15772000427) (lf 138555109113976) (lf 15772000427) (lf 15772000427)) (node (lf 57729259970569) (lf 1071947981182058534) (lf 57729259970569) (lf 57729259970569)) (node (lf 15503777959) (lf 8560172037099036901396) (lf 15503777959) (lf 15503777959)) (lf 3326245))) (node (node (node (lf 9597722763) (lf 3252619) (lf 9597722763) (lf 9597722763)) (node (lf 12148170899) (lf 112163608428616) (lf 12148170899) (lf 12148170899)) (node (lf 132505178579145) (lf 5239505895649074839560) (lf 132505178579145) (lf 132505178579145)) (node (lf 1974385) (lf 9076870042139403075640) (lf 1974385) (lf 1974385))) (node (node (lf 5704491029) (lf 98966650126366) (lf 5704491029) (lf 5704491029)) (node (lf 136901614297269) (lf 1071941932593037320) (lf 136901614297269) (lf 136901614297269)) (node (lf 136354475983060) (lf 9002893888271801679880) (lf 136354475983060) (lf 136354475983060)) (lf 139104664461525)) (node (node (lf 8117414155484147122316) (lf 131953475846196) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 12819292319) (lf 1130512368053829652) (lf 12819292319) (lf 12819292319)) (node (lf 1892581) (lf 8559964868217642598414) (lf 1892581) (lf 1892581)) (lf 9335178535360133824700)) (node (node (lf 103915728511141) (lf 8855392013067104190508) (lf 103915728511141) (lf 103915728511141)) (node (lf 128106595131529) (lf 1071953478740197424) (lf 128106595131529) (lf 128106595131529)) (node (lf 136905372803301) (lf 8781478923887937257494) (lf 136905372803301) (lf 136905372803301)) (lf 3350935))))))
set_option maxRecDepth 524288 in
private def p33217 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4c00d80171b8a38a425e85a7208f0fec1d850458436070a821c219019941060ba8031016140fe1188f56a07b08c40e8503b8d8e1c727fccff90fd540e600285b109760ec27e5c03f00c6017470c8fcb1b19403e0ba8005001a403a81bd021206b1d2471d4205840a07d419d5033a0321cec16b84e30e6540c62ea8749205f1d5471d502d82520eea05ac0b5000540ae775881aa05338ec813c4a91b8940960a58df2a0471ffc40f5021800a003480fc4bf0556046280ec3930615406e42187e8a0331d0c71e5017a02a17cc71b8593041238a422280aaa02b163c2f950138baa1ce426ec5890cf9135e26e84d70a5540464218864a01f12f408a417b840a05ec7e2500d843a070a805c5890e0940266c69007831604fa802ce1f01aa3ebc6c64f0580ce3c12801c5b109763e32800c01b0742104c0a380d501b637146c68ffd1a7d3ffe0188ffd82ea3eca7fdc2c51fc53fe63ff88670bdd3fde1e683e50be6164c7144ff5872606827f9c019002a34fa174c5c7099a0eea0c7c18f1f810b9e173832705d13fc62d2875d0c153fbe2d2875f0c153fb6024807d00053fae16081c51f2617d27f4c4e107913f9e004800502753f96002813c9fc716fc02781c48eab1b243aa87349fc3101403c42bb80c20f1a15bc2bb063e0ada774c0671dd13f7e26f83c29fbb15f438b8855111621f27edc9d71fb31e2c4f14143805201c400580aa827f050c006813e9faf16ec2c886c70bda2174444887b0e313f5601981b49fa702e4475c0bb11f91c3e07681128e131b9437088ea8cc71c3c2c187088cbf198c2c0865e9fa311f42a184508fdb21cc3f64a638dc21b8c5314fcf8b7a17ca7e6c7e11f9702ec0e14fc983b2089225ac4b50a553f1e30a86749f8b01fc0534fc386fa0b827e0c0ed02793efe14f81129f7b007c0f781aa9f7703b408c4fb9821e0ad27dbc07f01851cde03f80aa8e671ccc2c387369f6b17740ea442986f210a20eec20f042e07740544fb380fe02a27d8c16702c202a243bc88b10ed3ebe03f80c49f5b0a640894fab83ba00427d4c2c103893e9e10c86769f4b01ec0634fa380a60eea43cc87110f13e8613e833a9f3f00e408a4f9d8bb2162a7cdc0f509ae12727ccc5d900b20742648c0df01c232423fac87f0fe93e5e2f88f9583863e4e33c885c9e8f00347a34f9187c20f545784f8f83b609125c5cc1d051a2e2a419c88710653e361fe802f07613e2e2c5876d0d9e14aa7c4c5cd0c0d3e1e44488189f0b146c29484489f07015c0394f7b8eda3dea7c0c29b06753dfe2c983db07413df60fb833a9ef71b2c2954f79851a165401181ac9eef1c0c3bd40b181da0452056c0ad000e02c27bac15b06e604940c346ff82b60dd405e81888de7180c23f86c28a131bfc379858a8853076c132824a884b109428484289ee713443d3c7a70f9d2ac65378ab10f122ada3bec54f0ef93dc63b5877b0efa1b242d5858a822f045c004811c80f301e400280769edf015c03b4f6d80720eb27b5c00f001a1594062479f80061e7c3ce4f698c3610427b3c0651ecd1ef644387bc9ecf139477c4f658b4e0eaa7b1c5a90c113d8634685b90be93d7e2ca81aa9ebb0b4c0e94f5b8d6e0fb43064f5989be0f227abc5d303a13d562dc86890be93d4e20984889ea3021411c80c29e9f0d5c0d14f4d8e3a15dc2f94f4b83163d2609e8f47801e03127a2c28506753d0e13e82e29e7f062c79f80c29e8300e408c4f3f801e04f279ec68915753cee444885c9e2b058478a4f3981da050279bc39106753cd601d80108adf15bc21b84849e6716b422083aa90df22244374f3196ca2d8c2954f2f8fae217a796c5b500760eba795c84310293ca60c58f278276003c06147d791161f5a792c18b01913c8e27083eb07893c862e883c69e3f13841f583c89e1303bc19d47df83163c223d2c7a50fbd022e0b3808a844f08b4113833a9e3b3b741d14f1b8126025445b4f19882214aa78bc08701893c56295832502fd3c4e2eb8f118bbe091a787cedb16993c3600781449e17281c3c18a089dfb0de41ca47cb9dfa1f2a784c0c5001e04ea783c6150ce53c162ef83c69e0717740e94f0181e604ea77fc0ed02753bf644788449df7076c1254ef98bb60f2a77bc5df07953bd62a1847d089120ae447882a9dcf0e84773862e90d721fc4354ef38a861122778c87f11213bbe2a2835f1ddb1dac3be4eeb9116203a774c5df03a53b9e435887f102120de4478836905b1ed442347a98f5220b23d3c7a710713b9640a88430fb93b8e1aa8ecc9dc31fe444387c29d6b15f475a880c9dbf00042c983a10be63b76407888b10bd3b6e0b1816701893b660ed82468c1f15fc398460d8c1a15fc3074ed78b0e16243394ed58afe16043394ed38baa1cc2768c2eb1d9f0cbc1274ecd83b6084a765c7e111122032764c76b06c6195c3bf4ec7800e0312762c05d01891f063d487b301cd1ed644687c08f571eac3da47f7911a1fda217c42f0a553b0e24784d09d830a5c75d4ebf80ca0f1a75ec27d1d77076c1ad833a90a7056429f816e8f5f1ebc41b84d0901316c41d8467b8faa19e644487e0819719e42c2867a8193032400580ca8f5b1eb4404479b8f36214c2be47f190e61fc275cc88f0f951f4e42787d29d6f15f442e8eb59112214a759c159012205c407387c1111a1ec2758c40d088d) (ReplayFast.packedGroup 6 0x334402f8d8d00c637cc86f8e2b007e1d8c0a38dc520424384868830b0726436a868ce3b057a0b5471e85c705d21b1c86850e1898e133471e82d50e65437e7f08e2b19a2388c01f909900c6017470c8d8d0b9641240a68dc5019e3f3469f88892082203486ed09120a1436e06a8e1ea1b30afc82a50879f521b1c38e90870fd5435e39482e6a1ab00ac039406d80da434e6688fe11c69434640e884311061cf438e501da0aa3ea415e901d1c79433e0158070a19b00a403850c78b4a182a859c3210489426e014807280db38d482e806c9e1b3c340615023857e0712036c06d20ca408c7155083888a0eca825c03520953d262bb8573099a0ba4161811d903a420c38e406d9c56408c71190c71c3e01b4023811d0ae60e4c185830d057a426c69f80cf2166363470c90550fd61ffc40f83bb219a37cc0c58f48a19b0af402390550fc6222c3ce827d17822ef48568147024638f46e2800305a20a8c03d833b0452031a84dc393061a0c2c13e804717822ef48608dc5028e37cc86182d3059e38f470c8205213609dc6c686ad08ba38e2811c11d029605346f98dc501da42448208d3f019e42cc6c68e190316408c09e84e31c79424625e84bf212238a2863c0db1a7e03546c6811d17822ef48638e23213e38f48528e190ba63d740e881d31be608fc11c82c7028e0cec6e2838f05460c3284fc58d17822ef484f8e290b3a38ec36490c91b8a051c6f9818b2197138c16b813ea1930aac25f870aa18f052c0a68df31b8a062c018817501da02c409e84e903454316155830ca1870b5c18550c1872607d40ba81a1061a0c2c1bf90b185460a6419d4ee7a0363ea208ecee720ca42c477380470eae38f408e8e1905824154824902321523634802c0cf1a7d0476802811ca047011416090ad20aa37cc3f59023207d04767738763023941ce10e8972823b0474858506d81b634fc06a90071b19047677387571c7a388c70f80db1a7e03546c68047023a41cc70c906d103918ce30986329d6b184c75a50bf82ea02a285ec2cb05a20812857c5c9038642bc0e250bb82ea068285bc5d1216d42e62b684b90a0942de1f88fe8a16b062c06250b381b6033c70f90a71b193b9e77390b1a0ba38aa853c22f1ead40fe0c585c7008e3d22773cee71c7a011c81f8e19215a37cc2e390a71a7e033c6c6818b1e92207442187e920aa070c857c2bd04323ca27a4c3bb098e3d22856c2c505d2415480dd01b1039429e7738e3d214a387c023909b1b1a117471c85cd0d5a3b54303509b8b8e426a852c5c7008e035406d8d8d1a7e426e839881d10861fa482a81c3057a0b1410c8f291be540fe7738e3d023a401681f8f56823b011c5e08bbd1c3e035406d8d8d1a7e01fc839881b1116203c08e80130036005c7148dc51ffa0044221843301e214ac0c99004823b174c5e08bbd214e388c7ae8df303a2074c0a3837d04720b1c6e2833b006205d482882a3023941ce1748df3200f062c7d74ee78b9e3b9c2d1908d200e387a825c445075d401e8259007214a3862803c5cf20e603546c6814b1be60b7c2719006a0c3110c219852a9dcf3b9c825d09b1c553dae7b5852aa03b138c0a04ee7a096386471b90a51c3e173c8308e231dce4072830d04b20c23862852d0490b96011406a80db214a363469f8e23215241540e182bf043237cc0c58fb6a0c3052c0a68df31b8a138c8308fc1215734fc0c580cf1b19418682480452152415415e82bf20c142a63f1888b101e429e0a5814d1be63714076803102ea414408a50a581b634fc06a8d8d00fe172c02285cf17822ef4824909f1c52400481490a383860864063502981b634fc3f187eb11161ffc407881f07420e8c1dd8413098e3ff43aa9028a14312a471d5001808a0af416b90551be61f8c445880f2002051c0188dc4a13f169c1fd8035075e0ec42218433095e14ac26d909d8ad6140a84dc5cf07e23d6284cd0251c453ff601880d51ffa363284bc175006202a284ac22903ee02140f2509387f612ec3858f650e0a0d7c3be50918b3a38ea847c6cd067542363598606a11736340a68dc503163f02844c6a51f8d421e3ff888490ab222c42a857ca10b051c6f94f7d8cb219743ba8f7ca107210c4415081911221ea83fc4e120490f9e2e883e720fb169c3054fbb80723eea82cc6c71c762f041fd84bb20b21c147b282a50ef941ee39e8a88a0f3130c155870a9f4b01fc0634ee7857a41242e5804717822ef416b82cb05a237cc0a38dc507260c3415582a31c760cec0fa8d3f1dce169c714842107422054406884311121fa43cc8819038e0eec10c812300063fb47d24ee78c0e182c33f86ad07f638e471487730c26108477341f5806205d404081f5014d41de2d18606a0eb01147d4c5c91f5141ce711907185aa074a837c01b074541b616088430fd24152835c6a50b9a19da834c4c720cf0af40a050658ec6388a831c6a51e0d4136364904ca0c305346f98dc509c63ce238fc7b50f991c6e0f1833a8af31c7c2bc871aa0bf172416281c4a0bb174482dc3f1078d416636286c71c761d742d2870aa07f40fc11790579c7211746c650478072411a826c70b093e12ec82650558b9607127d2cfa51b19414e2e98f5ca0a3127c25e904d874638a2825d04b1be6413416a814b1c45413e44688470ad141362e981d2a097174c16f81d2a093)) (q (ReplayFast.packedGroup 6 0x1b271ad02519a1136e03083ca847f164c2dc868d0be101de668806d1c560f64023807709b61d6c3b08e3d1c7641e442e888910320ba46f98fcb047e386226dccd11c4605346688e2b00ee388c0a58df30e76371426d8e34a14b1a7c2fa44db80da0f6425e90911c523ff47e74443a09e20c203bccd11c56011c03683d90b7a01dc70c84db1c46110c26383bb103a210c3f4886520aa411415e8d8d061242e46f984e300ba429471e50b980da0f640a38dc5055638ec838c5910e923f3a221c4db1c4601dc70c8e2b00da33441ec85bd088637cc8388e3d1f961a7c3a185f4a0f3164439f8fce9f9701b41ec85bd10ba22243f08fcb214941c680090ca8887136c71180771c3238ac668804700da0f642de85e3215a38f42218407028e37147738e3b0b221a7c3a485f1139e217409488890fc23f8a780d0351dcf1b242d890788887051c22144db80ee38646688e2b008e01b41ec85bd029637cc26d84e3098e38f477383ba89b73344715814b1be601b42f184db080e05346e284bd1c6b410487044db829a110e85b8dc480ef334471a8e231e0201b47158cd1008e136c2f1811f028e371422180769ea3177483844db9c6a388c6688f011c6a388c7158cd1008e01b41ec85e3028e371485b8407097a00e426d4e359c56334403685e31ea2052c0a68df31b8a38d4221c443080d3d46715806d19a20f642f18f51080e052c6f98063029a371425e803901623f040cd84fea0231a7c0364f5180da1d3c4d84f01847e37ca1d3c3a709fd38d60238bc1177a42e471a84d6847f0b4c0318bc1177a035406d8d8d1a7e062c7948f011ea208fc19d8179071e0682800c18b20013ff600d806d0b26217c445880f0742104c06d8ffd1a7d3fce0338ef69ed701b42dd83cd097e437471d88150e7e210c4328ff6888700e45e08bbd01aa036c6c68d3f00be01fc7fe8011088610cc0788f6a89b701b42de825109fe15b42b5869f09b638f41748743103a40442fa44db80da178c5e08bbd0bba0b5439a87550b061b3c71d83b30a561d242188e370d861ddc26ac773157101de0368e2b07b216f485b84c707762074421886509aa136c009801b1fe638a425e8f6d076211142c680771c6d136e0368e2b0b7a0f6426383bb1036222c40790dd0a0a035406d85611b1a34fc273805f00fe00c424c801089ab42dc85c8bc1177a136c26a852b1c6b01b42de83d9216e131c1dd881d1086219406d8d3f1ffa10d471a50b780da0f64280849f097a424425f8e291c761d2400d83a321273b747e7506580da16ec3a18ff69c6b38dc2cbc58f00ef1a5c2f8406d9c6a01dc2e8806d079a165c8688cd08b2f38d403b85d100da0f3475f90650b2e0b148498e3ca13b019485b4ebf9d7e37ca832c597008a424c71e85c9038a1fac3ff888500da0f3471a80770ba2427483280651be6051c6e290211c761b1c39e90d30e39439603284e50791434e26383c2a12738d403b85d1212601b22cbce3500ee174403683cd0b2e386284ec0771c6a174403683cd213a434602d83c6a13b388c668807720ca01948125093879a3f7a843c0450b921d04843506580ee01b41e68f211c69165e03383c680ef38d42cb906500ee424c66880591c32015c6f982bf1c56172c2cb873b007e38d43ab875d1c7a38ec26686c70e3a220443887e721b1424e2cb8e2b00da38d41e98e290ec6411c8685059870606822cbc59721a5403e1e680788b2f01dc715806d1c6a0f4c71490471b8a053471185971c3e051c8078df290d3222c43440779c6a41643b18076a0b338ac03b806d079a42742cb8e2907a601e466845979c6a01b41e6860d0d5a38e43598e370c26170c5e085a70c16161c2e790931c7a38ec82c85970e7a0edc7ee509d9c6a3f8484e50e383da16642108632a13b334471a806d07a638a48238dc51c3e051c6f985a7079a427401a90e0a13b2f045de83af07621524257909d0866438606d8d3ea13b135c84e852a9e4f41540e182bd04323c9a842d0851b8901de03683cd21c201dc66850e19c56388c0368e3507a638a4823907aa1bf12ec28050478b4e411a868d07b1c4542860c5813ca03b014c80e509f800e42d284cce29005e01ca83dc14d1b89411e25e9046a05337cc137ce2303ef052c668406d9c6a01b40fb826f0ec640a2824c39304ed40a62e883f11fe238ec7ef907b1c7909be02d8cd100ca42620fbce351fc207da08ec2c5023908ae8488f8d1c5107de71a806d21be1d8c71a8cd1209201b486f90d11c3238ac0fb900f1c3e01746c6803f17822ef41c9830d061609f415e82cf04de0a8c19d845d1c721ab4115827484df172c6e2826f038e1f8c445880f08ba38e42e686ad0c0e16342d38e2921420e8a137c219044238e42e686ad0c0e09bc2d2835b0571403e02e900181aa36320fbd0d11c32334486f8e2b007e2f045de8df300d2051c6e290211c7642b471e90011c3e0e4c186830b05320a8c15e82d120aa0cec87087e304da09d444581e703ee19fc356886921c540068688e19007e37cc7158cd1215a38f42e79049028e371403485cb21be001400680db1a7e427c0ba900f022a38a486e9001101a40a44449055103240b2871ce3921c638da85ec2bd217a0bf40e3821904d9438e30985970ee618c2870c0c1045206841ae833aa1b71b2439750a18b4e16948508e28a1a3) (ReplayFast.packedGroup 6 0x2d626084b480f701dc70f8cd100da2f045de818f00f6131c26c84df09c238f46f980430296388c05a902710f6386403385df1dd2074416382cd045e051c11381971b8a0e340bb81a0816b01b403d818f09be406203dc18f19a212e486e84b9031e01dc70f8cd100da01ec6f980650966048471e85bb0cce371400b8f4b1b1a03ec3b08e3b0b2217cc42e88890fc202d42ef85d71c3238e4362c221038502d63338dc500ca0f247ae80b51c3103ee0328f4b1b1a0e4c0368e3d0b76199c6e290251c322a2405ac06d07ca3fdc714885f10ba164c4458889101e1e743f083a3038603ec05a466780ca01b479c82bd05a638640e287eb0ffe219c2f98ff70b22424471d87610a010486259818f00f637cc03284b919a201b42ed82d70eaa3d7479c8e3b1c3237142c885bf002e17cc76e8120896701b480c873b00f637cc78084b88243019479c8dc500da176c872875507ca38ec714859109520e8a03dc4b9031e01b47738e190b7e01ec71e8ffb0fd61ffc43381210be63fdc2c885931c7638a40fbc76121bd0486818807b9dce386466884b9031e1d6c0a38dc503ee01ec71483e520d901ee0a38dc50bb601b42df8bc1177a164c00d85f310be21744458889101e1e743f083a120a23f8c20984ff057a04842b6856b0e6a000c2c486cf00f63c620fbc5db00da16fc7a683e51c52164c00d81f70be2217444487e11fc61d2415e902e83ef1d6c03685bf03ee205442188590fd2070c7f182bd0e6a12cc3628e390cce15f20fbc75b00da1d2471d82ab03ed3d36036903707913b9e66884b9031e01dc70f8bc1177a019c2ef83c91dd207441f2814705aa0b1c1138e291b8a38f400d81771ed60a8c08b4e358d1217c225cccd11c4612e401f80430082422c6f944b980da388c71a8e3d0e8e16ec0c790290972177c2eb8e191c721a247f544b9831e019471a8e3d19a20f240a683e51b8a38a47e0801b03163dac25c8d8c9c6b01dc70f8cd11c6a011402180411c3237cc6c6822f1f6938d60c785db19a201b40a6814b1b8a37cc03290e501da3f041f28141031638a415e82df1b1a164c00d8e19200a16fc85481c48aef16fc81141f780da41342d586931c6d063e03b8e1f19a201b471585bd008e063c0fb84c70776207442187e910ca220c7a68fcf0aee16442c98e3b1c521d8425d8e35200a36341c98ee71b8a051c6f984e300ba409471e90af1c313b9e1558ee7060e38f415e871c9e9b01b40fb8f4d09c640627a6c06d203237cc39d8cd11c56011c0c7806d0b7a07dc26383bb103a210c3f480771c3e3d3470c81c5057a051c6e28393060e0aac81a46198c3242527a6ce2b00ee387c16a85dd03a6073c02f8f4c83ef38ac668804703ee38f480b8df3207e415c70c907f19a204fc7e6881d1086219483c90aa9f9b3344023806d0b7a40b46c6900520f221744448fcca0f301b483c8fcf1c76164c71484bb1c6b00d471a507f80da16f415e90550fd61ffc43388851f9e15dc38c506586be0cea82bce2b031e405c6f980771c3e0b4c0318ffd039940fe0fb9031a0ca38f2816c05d207d4096169830aa02f07dc71e8e2b031e3344023806d05d2133440e884310ca41e471d87610e86273a0fbce2b031e1d6c0fb8f0185ae1cca0fbce2b031e1d6c668804700da16f403b8e1f0bc637cc0fb8e191e02051c6e290b7080e3b9c71d859120033f3c42e88890fc220648168fe29e0338ac0c78df30eb6334403685e3028e371485b8f01080d12ce818806c83ef1d6c5e08bbd05aa177439a81cf0da2089c1c6830a831f3344023806d1c46063c70c81f71be612cc27184c71c7a1d1c160887a8967388c0c78e1903ee37cc668804700da16f403b8e1f029a3f2c6e284b30016001402e8d8d1f9a401479d9016896703b4036901d1f821fac0c587ff1b1a219c8028fcf212241020c7ce2319a2011c03685bd00ee387c0c784c7077620744218865110612cc71e874720f23f3c71d85770b263d2438e8e291be60af425d8063039a08bc0a68d8d1b8a12e68209004896733440c78e2309c640920c7ce2319a201dc70f8bc1177a09bc6f98063029a37140768fc1031e05041bf818b05b236348028031040a05d482080a7097212cc85c4fb580c60b7c7da4ffd845e3d3611890569c6b01b42de8fcf202a16348418e3690f716fc0e287eb0ffe219c4428f4c80ef334403680771c6a1cec800875b0ec2437471e8e3b0d3e16ec2c886c70bde217444487e110f6438483f8ffd0792131c270871d1be6409e15e82c51dd238627fec85f1116203c0368591079a0f94714801b1ffa409c1d1507f8bbe175c70c900d1c71400603b8cd11c4641fc711807719a2052c0a68df31b8a01948008fc09c6b33440378e34a1c301b403380611c3243446c6506d897a140271accd100ee38d46e281471be6019483648399072221c41f4e3580ee33440368e3509be38f42dd9065136243847fb50658e8601b271ace351c4601dc668806d21ce37cc03280ed02820af416982d71c3238f42df8045038a1fac3ff886720ca14044d884bf0e7e38ea873c06d1fe6386487385870afe176c2eb90c91c7a38e471d873f1ff63e4c7b050e781aa136c6c650e19ffa0f9471450dd808a010c70c8df321a70b4c77450d18b7e411271ac07719a241fc71a807700ca3f048008cd0a173020c2954fcb8e9e))) (q (q (ReplayFast.packedGroup 6 0x1e6400147a18f42000a668c5890cb52f062eb83c2977f015c8664bbd80a641525ddc59b1f791df63b5877c9117157c37f487b80ca3c8a42cc0631eb920660328f1e902b174c7b140f782ca03da36ac76d0da905fe0b0817e8c431dbc310477b8ed61dea3bcc76b0ef11dde3b58776832f058c0cb477f8ed61dfa260c0630981203e2ed90e48fff018c82947eb80be429a367c54f1d9107de02680531b0501de21d83ae80db1b3c715806d00ee07dc02b804d1b1a427c03846cf80ee0fcc42c42178b7e1b3c0e2421184220c8410b41f780ee07dc02c87ff0fd601b23ffc07703ee01646f980511c561fae2ef83f3078d07de6f981f71c311f8602d80708f471a042f641f780ee013c0fb46678e7e40ea25cc1750967044c152c00f014d07de036818f87e601e208ec5d7078d01b625c8e2300da0474819811d00da38ac03b8cd1023a01b480c811d1be61f846e281491c4607dc70f82a50e760e4c186830b04fa0b44259818f1b190a9639d8393061a01b41529034831f01dc02a8bc1177a0cec114818e89672ef45e08df30fc237140a48e2300ee07dc70f811d0e760e4c186830b04fa0b4479c84b31c3201e41fe8e29004a3dac075806d1c5616f433387ff0f461fac7f690bd1a7d199e715881708ba0e8471c86671c6d12ce08e8df30fc237140a484b283ef37cc3f08dc51ed60524711811d00da01dc0fb8e191e9640623f0c11d1f9601dc711802b00da40dc03841f79c5601b42de81f70ffe1fac82a812910f512ce2598e2289733f2c08e44b380ee3d2c81844a780561e72251c5bd1e023cec7e7422b8b5a412a08ec077201e01dc7a68df30456218c7148057023a3714715806d00f201c400484a30eb61d842798e3d1c7620540a044a380ee01ac7a6822b05da054c3dc888f107612cc70f8393023a37146f988631c5200947b5806d1c5616f45e08bbd177e2eec18590c3061a0b3c1648e3d1e7219fc2f6885f10ba222c444880f10320e8c1d083bb094e128c20584cb0a2112ce03b8f4d1be63dac25c806d1c5616f47e7885d11121f8440c81c30776086c26384b31b193d367b584b900da22447154f3984ea3aec13b48918b7a400208ec077005604746f9879d80ae01c208ec0770456224470f807907fa38a479c80551b1a38ac25c811d1ed601b42de8bc1177a0e4c860830b061a34fc010879d0bda19fc13a82771d7b0df475e4f39a19e01da3cec85f10ba222c444879d10323fb409183ba91233dac25c806d1c5616f403b8fcf10ba22243f0881920aa070c1dd82bd0436131c0948d8d1be6015479c422b84560f3442cc07900ed08ae03684b91c463dac71585bd00ee2efc5dd822b0eaa3f3c6e2885d029222246f988390fc2015c80e8e29001220f61fe8072897301b471580771c32016425c83cd07a242623e3c7c70636213c3fe44b99c3212e403b8dc500561e5e02c8070897338640368e2b0b7a12e43cb881d1086219470c806d1ed617b403b806d0d3e1a2470f8e3904623e623cbc0771e9638f402c806d1c5616f41dd82e9098e37cc1698858897301dc02c8e23029237cc2608e231ed605246f980771c5620f43cb8e1f00f212e42778f4c90ff062c06147979ed601b47158fcf1e9a21842b3887f11220e1434f87969ed701dc03685910b2638ec8018e289e9b01b471585bd00ee3f3c42f885d1116222440788190776131c27f8503093e0ff47148025074520f671181491be638ac03b883d1c3e01e427984b8907b388c0368e2b0b7a01dc2f18bbf17761d941c2869f200617d4714885f10ba21842c980251116222443f880f103222441d183a10776129c251840b0ab6144441e904f0f2d33461e88cd11c513d2e02c8f509e071ffc3f54f018fc220640e2906907753b9e207844c9c6f1aa471b4ec7858e0cea115c22b00ee01b42de85f310ba22243f085771be6015c076901c845701dc036858d0b2608aa75fcf61043a3e52668d0032069220e02a807290cf01540388007018d199e03b8bc1177a104c21086671a7d07de03685bd10ce07da440c21d0d1a3e5a43dc3bb103a210c43288718d3e17c208ec06d0b7a1d6c3b08e3d1c761b1c266811d05d1205615e881490c700bc1fe8f82902b1b1c2c885bd004a12a41d188151086220c38c485980ee05040048070906300943f187eb11161ffc407881f106120e6012885f10ba222c444880f103220c61d083a30776129c251855b08161f9e288883909a11d563a38fa90d9f3e4c2f94667840a050a260c2df1e0512e603b805700e2002409e818b1b1a3ff422e81d10bb238e2259c0571e950e36763807083ef40442f8418f810a031a03bccd100da01ec1e683d91c5601dc01f8045008638646f985df1fd101de668806d00f60f7c71483d91c560f3403b8e1f031e12f401c83b10b1a15fc2d685b11c6e38ec1e184c709be138471e8df30b76409c39f86c70e3a220443887e710c63f8c2f78e190d02019c81e8e38831f063c668806d00f60f7c71483d91c560f341c684e100ca434c1e48e190b6e176c2eb8e3d1c7212cc3f587ff10ce07dc71d85910e7e12d634485ee896701941e485d71c7216dc0e281c3057a0884804438da10a3342137c5db1fbd063e668806d00f60f7c71483d91c560f340c784bd00720ec42bf826f1d7d063e711907b19a10486446883081f73dec29580f50939) (ReplayFast.packedGroup 6 0x347c0a3909d1c25414e3b18606a0a3033c6db504f828e384a7adc3cd107a347c3b1860d07ce1adc74f83d71d4d0f9e41e8d1f07ce3d6c74883dd1d4d413641e8d1f0296051c73e82a71bdd07fe0ff82a10369412e2ef81d0a07f07cc19d503d907a347c63b8c73028e37bc3b190c09c6f20f468f83cd07ae0f4c71b503b8ace06a281bc0d71d4d40d60a38deea0671a841ea85f0a063106c4d45029805a06e2812c3a11dba17c280ec01f03d206aa80cc025051a06b2288c8330a21400e2d981ba9ffb01642284fe98afe0f1a7e5c57f03713ea61ad8ecc9ebb16a40dc4f4d8fae217c2f84f49902e1e940d64ef7851a39f271cc7ff1cf938de7538e910b4e01da719c029111101ce01680729c63174c2d481d303a206ec75e81b89c5b16d40dd4e27880601e2710c5b50371387610081b89c2f0e4c136483d907a36dc03c83f308063a7c22a8ea69b270154228483d80aa364c748802f1079364e4448079079a0fcc20284031d3e3aa475385bd1b2538566c7880c9be31a247564dc3887612326cace61046e3e926c9c0291aca1a746c245178b7e3d22228c02d00e1112e225851708a1364633c8d8f177a003c8334d8f8b96014c33c90a29b17193c35e4d898b26424c7644d87848238e26c2cf4d1d9134961bf82e49773217c77584671efd07de0fb80591772349477b8d8a9b07127c14581169a4b2ee40fb805900da01c40148d2501be361471d8d929ae31bbc2c54d6986ee0e525dccbb908aa01b269ec27d05612efe2ee81d0977301e41f981f700da01648668fe88987078c2c543f589860eca1f4c5850cb10b4676e85ec83ef2ee46c1806d00f20b441f48d8b0b9607dc6c283cd080a0ff46c78d890d423ca442f885d1dd619e47c38ec9038a0eec6928bbf025235c21f4cd85079a0fd402d83e91b1e36242df86a1204a3ca25dcc06d01b20b445dc806d076a40625dcc2d100da2ee406c8e14977301b403c82d107e6101470e83cd1c5a38dc7e58f3f0cf221747948e30968f17342d186a50c0d0b4603c83cd00da389c39d8bb9168a2d1c6c183f31b1607dc2e5840507fa363c6c4874f1b0e0e4c186830b1b2235c469e8d9305a243046b480251efe203433c8f87217a3ff2168cd710e760e4c18582bd061a09f42e58b47168a34947648fa9101a133433c8d95038e175416882191e7209b4354835b042a187433e4d3d883634f46924d918e760e4c86187431b2934f62098419028608246c84bb980f21014036845500f2385c03680791c4e400c5dc83f31c592ee6718873b07e62edc5dc8df10e9e38841c98e331a7a370c8608fe89a7b16fc02580eb004a3d7469e90291efe203433c81c4a0072efc801501b88323dfa70bc3f31c2d400e1f98fe981a634f2718c3f32035389e03c840500f20f34036818f1c4e2d145a38d831b1e362c7e583fd03ee36242c9901d1d9234945df8fe91ae2217433c8f870aee0ba46c38d9507261d6c18590bd0619389e0c7807900da0ff422a8e269c5f159c0d14e27879a38b470b8e270b7e012c80185931c420e4c0698d3d177e43347f48df110be21744348eeb0cf238cc0e3821904da09d40f382090cfe38bc20c86371efe1dcc0128e312042370a719c2bd058a0c2c3ad8e32a053104c20c8143041238ba7aec04b1eb9400e2c985f310be217477590291d92015c8669002a05f15143bb502d8b1e1a542f6502b80ae3f02814c04b0cf215dc22a8df0a04f175c1e5502590be3bac76490cd1a49408e0278576a03b3bac42f8fe8a0370ff4713501988aa38727a4cf3f0d423d2280bc175022d40460ba849f022d402634e8f28a00b150c223500388aa34f27aec07d00423d72084c10901ed40062c8874d0be53b260108ec89ffb0ba46ca4ff78b3a0e8a7f6c1c520360eea7f5c4bd07613fa634e85ec9fbf164c4404fd7863a0baa7e6c5a7075d3f2e2df85cb1c593efe04180a89f7b09fc07b4fb580b201d27d6c5cf0ea2436a7aecf5d1d913ea601085bd1d9217de81583ba8beb148422445738bee15cc2fa4f9981d6007403e879e9f2b164410b4f7d898620227bbc05b0789387e3a38e1e8117103c0454ed186fa3b427b5c6a50c113d8e3ae84c49ebb000c4064f4d9dba3ca27a4cf931e513c767948593004a3c7279fc04b21a13cee2df81c29e53164c2f84f238bae0f2278fc73f0bdd3c0680d8bbc9d93106c7bf4ebf8b221d342fb4eb38b5a0eba71ec2bd0e71364e22a84531b2538ee1188e398bb2074271bce1d0d4238b2715c5df079138a62e883c89c4716ac7be4e1f8b7e3faa70cc34d1d6512e601884b8910316fc4404df38b7e3afa6e2c5bf21491d562df87549b1b01447a44d3f8e7e3f5a447c05d1e51223602e8f3e8fbf01743ef488980aa01c2443c2c1210d21ce34390e290b7168c84648578ec24322427c0532159213602990d8908703bc7d6484181de3efa405c76b1eed05be0ac816e8307056c0c1418982b606220b8c15902e105ce0ac817282d705640b5416d82b205b20c3c15b030d06160ad81848f93202c3e447b790161eda41fc84f1099209e42788268f43210c3d0481d90862072412c87310491ece43987b28ff3221c3fc4799911a1e62411c88d10451fee44787fa80072224001457d90b615f241dc8570af9144641f85108ffb210428847fb9076144218dc7fd06351e663fd831a8007)) (q (ReplayFast.packedGroup 6 0x18c42c81d51cfa0b7416c814d040a37bc13981f51e6d03c62c485810e15023e2b7808f1c2610ac0788d651d5a05ec75485b9107a347c0678db700ba07fc41e8d1f01e2359421580cf1b6e2174756817b1d5207cc71f8e350322398271ac5950b721a347a6901c8adf3ab4215817b1d5207cc71f85950b7238d2156c0ed054e04620f9c08f1c2610ac0788d651d5a05ec75485b9107a347c0f9803f03ff01140238e451d3e07fc753868b1b0a3a4427083e51c5507fe2ef881883e720f468f80f11aca05ec7548ead01ba033c06d8ea71b6e3984344819110ba0ab20c8c08f1c263ab40bd8ea90b7219e43ef8f25057a08bc0e28e44811f10ac41e8d1f01e235940bd8ea918ee31cc021808f1c7e051c0a5904d01ba033c06d8def1cfa3a9c6db8e61006e15c41c981a7037606d40ff8305061a06442c681f3057a1cec19d8217058e391226cc037055e400a21bc2a903750ab62158ead02f63aa42dc85f11e5216342c88e911d5e0fdc25d812380760ec2047c83d1a3e10ac0788d651d5a05ec75485b90b2a037475382ad1d3e38d4021801510be21743eb8f871ebe0eec091808f0f3d0ab60bd8ea90b2a10ac41e8d1f01e2359400a8ead0b720fac1568e910ae2122c242867f08264092215c4370856384a21bc17b1d5220f468f83e11d4e0f6443d8e9e88570f340bd8ea9107a347c1f08ea707b23a7c1ef8e9118ee31cc0a38def097a15c47b684fd085610dc1cfc4d909a614aa156c83d1a3e31dc63980cf1b6e01842b883c50ade121426c84d3085614aa078c17b1d5220f468f80f1079a0f841ec83df1d4e3a7c7488035087637c41d6857f097a206483640f181e220f468f803f0086010470990071b6d03c60bd8ea901e238fc2ca839f1d3e3ab441e8d1f055a398406a80e1110236dc7538e4500c2177c71cc3eb078d0ab60bd8ea901e238fc2ca9067073e3a7c75685b9107a347c1568ea70d16035c2f88db710be217403087d70cf23d7c0d681e7051612e46f78147029a06347098e7d1f6e434c71c42ad82f63aa40788e3f0b2a419c1cf8e9f1d5a16e421e8e13055a37c47488fcb1bde0fac2b884e109fa127c3448f1c9f9700c40ba90410e1e127c1458f49074510f641e8d1f028e052c6f78e7d02ea10be2b8839303510ab62bf881881e30e7c74f883d1a3e00cc0788def055a36dc0a380d701aa384c7538e61103208047e542ad81e237bc1cf8e9f00c23ebc0c6c83d1a3e051c81e40f1873e3a7c0c68db70066018403f801101e231dc63990191d4e3ebc03f90bf032610f4217418d855a063473042ad907a035468f418d98ee31cc100817503ea12e4156829d209a0cec709838b031a068283cc2211e75419e1cf8e9f107a347c00980190036005c71f8e911bde16d46f88ea7203320f468f80d701c236dc730817504023f126f8c3e300ed20e61538112873f20f468f80471d5a05ec75485b918e231d41cf803500623a446f785931be217c40a388389be305ec6f88ea89c73086479d8e44873f3ab41cf845d1b6d38c62c9909c9b1f12f47b6487f8b6a0fdc03b439f80fe20f468f839f0032006c00b8e3f1d2237bc0ba90bf1f8a10ec1008ea701c239821cfc39f1d2241e475383f70ae210ec242439f9d5a05ec75485b90b260e7c77587e990be38d21cfc07f02f63aa42c983a1082642fc6f7817b1d52164c41e8d1f008e3ab42dc8c7118ea051c41c8e3482f720f468f817b1cc203847538401073d170e02e90b4873f20f468f817b1cc2038475380db1aca0fe4748801b212a419c74f887f073e00cc71f85a10b860e8420990188b8700cc71f800500fe203440b8d8f0f4a38e4722439f907a347c0bd8e6101c23a9c06d8d6507f23a4400d909520ce3a7c43f8ead0b86011c7188e45043a070c3f187e91dd620741dd84c72032104c1cf849f213f15c427e50198ae21212718c83d1a3e0fe4748801b20ce3a7c43f807f18ee31cc02f8e311c7e168471c87dd1e560e8420980c51f66066c2424e398b4220f468f801b035a06ac14581e7097237bc0a390191c72384a1fcc5a707f201da7bec0391ef901de01a8076a13b0e8c1d08535091e109c41287fca01b1714806509982ea3f1284ac17b1cc2424e41e8d1f01aa36da848c5a9211b0a9c0dd5083851e420a845c0651e41421e2d083a0a0cf17448335085829a39f2841c59f035905ee0bd90831d4e359441e80dd1a3d420e84186b707cd420e84184011d4d420e41e8d1f02f603746b24621881a188283fc5d10c1141ee13e82e49c6f0374753417b82f61adc2b88401091521fe41e8d1f1c6e0f4c01a8e9087cf15c424542c980ba21fa0bdcea7107a347c0bd82c91c8a1fac1f342c9907a347c16483e781ae36da164c2c907ce41e41f88e9ea07b062c70943e787ce062c7adc05d1f5d26c60308f2087cf06fc73e8e1305ce0afc4c442c9907a347c1e683dd07ae3a4474f80350b4e0ec41f3806109da38a20bdc393107a347c753817b18ee31cc06b8db700fe40f4709876303160174185830d01860b3c1648eba82f705ec83c90571d3d05ee7ad817b0b4a09dc30085ff0ef226644d88785136541562d38e9082f741ec83c8e9f107a347c06b8db702f641546f7507b806237bc83c90551d3d41e62298eaca0db40d470950698ec61004306506787da0aea82bc5d10ec60fc43055055907a) (q (ReplayFast.packedGroup 6 0x3e9a3dbc7b710a13f8e2d88f7d07623f2e050817e9f4f0d3404881709d133a2468583d31d253e561e783dd19d53c9e2a686f91e193c9630b84109e1b0d943bd4eff891e12b271fc5531c7d3bde03084e6849b16cc0de4249849a0ca41244eaf8a8a3bb2754c379048d3a9e24c80f69d3f0d647764e91901e38ac1714e7d8b5e06e2244c5ab09121972112c7f3044939862d781b68fe71f4c3f94e458b6616bc3bf4e3f86ca3bb271bc40b084d385e37d877a9c2b142c2564e1383923f0a6fac6490c7a162a6c3c3631b0d37be2d683b09b8714842264db786c636562a2877a9b0f151463a48358f9220d26c1c20d1acb16bc0dd4d1f8816118263bc05f002131d63268eec98e717543974c718bb60f0a448c623084d20f607e816e90630cbc1074173812e05ca212c4b10a5505ce1cc8173097210920b9c3470a6a025c08181728c3b3b542bbc5cd0c1112e641287c4859f16cc0db42738f6a1eea138c037036908162d481b683ab01941e2417d8f661f42021c04302fa014c0288cba82fb010c66c804f1985010e0218045008e37d208dc031023605840be852a832b172c0e1418d8e161c1413e906482f703bc14440f583160174786408f811e05ec07a8191031a0fac753418d82f60184047883d1a3e03740708d951ac903d641e8d1f01ea38fc00c808f02f609c413987d5035606b40f3828b031a3a9c06e80e11aca398425c82371bde385c77b418d9d3e09c441e8d1f01ea38fc00c82730faa06ac0f3885d040a023c0bd88411c8a172c0c684011d5207540ca85f084e7063474f808f02f621047228f870b9620f468f80450cf2070c10c8bbd07763c940948e1284e3081407a8e3f0b42165474883fb1d5108160c689b483ab03d471f8595031a20f468f8019011e05ec4208e45008a19fc35785f11cc2217c42e87d70cf206ac12a8f3a832b097c730823704e106360bd808f107a347c1e681911d3e0f640c68ea88323018408e418d811e173441e8d1f07ae3f2c0c840f5811e20f468f8d8301ea0f3408e8e9f07b20f5c7548ea70b9a16a413940f59b0620f468f808f02f62104722804501ea3a7c2eb811d079606346f784d91d5e0fc4754859107ca0fac27084f309d63a447538e13032a203433c8fe30aee0af473e904d0611065641e8d1f00361384709808f18ee31cc76483a11aca104c102814b073e39f40be82a7022d06366c180f51d3e023c2eb83cb107a347c270904e81eb360c047817b1082391463b8c73031a3aa42d481d51bde20c407a861d1c26224414b82a905423abc63881b91f560cec0ca82cf027531c641e8d1f002e05ec003803b18e23a42448c831107a347c0ea8def002e063475485a91b06023c0bd88411c8a06ec003803b00663a444488eaf18e3385425148919aca023c2e6883d1a3e1d7c30386ab1c6d187641e8d1f03aa40d207ac831107a347c0ea8def031a3aa42d4808f0b9a05ec6c18c7718e600240dd829705520a84827800f01ea1b542c5861d0676090c0ca80cc906320f468f81d5210a37ba251c4a91fed07560c68ea9011e360c0bd88411c8a00dc84881d501da172c41e8d1f008a05ec0c590a11dfe131c15e8fec831b360c41e8d1f011e05ec4208e45008a063473e81d5029a37bc26c818b1dfe3abc15e874d1f290636047817b108239142e58d83107a347c02284a3209a0a9c1548e131bde3abc0c685911b0e3c9c41e8d1f011e05ec4208e450b96360c0228c7118ea20c4748803b037203247d782371f51128e047817b108239142e5883d1a3e01146388c751122384c2518def031a36dc75785b30ec206ec184803b057a3a440e28593106136de709808f02f6210472285cb107a347c0228c7118ea16446c381bb00763f9c74882bd106207126c3c591107a347c2e58045011e31c463a857f0b0216d474884a910623c740e1867f1f4d128e6c1883d1a3e023c0bd88411c8a011401b84d901da06ec757858d0e92128a448c83d1a3e023c0bd88411c8a01140a38def006e22426c1c83d1a3e023c0bd88411c8a0114002806100ba3a7c7098d831d520f640a3904d1bde22460dd84d90b1a3abc3a488908ffb1ea43fe4d8382f6017470980050b5241340dd484180be361a0eac1d51cf912262c4870a853b0e8c6c181ac82f736dc41e8d1f019e35940bd80d51cc207d40ba803101ae3a9c6e184891d22006c63b8c730ae2068c0d4837b07220cec0778841022a044c757849f05160a742ce83a31e9238fa6e1c83d1a3e122474883df1d520f74753808f0d560f341f344899b6e12246b2808f107a347c06a80d71cc23a9c2b886af1b85122641e90511a3d09ce355860883ff00cc0dc417b9bde20f468f90851bde07fc75490931cc220f468f801702f639146db8041011e033c06b8d651d4e0e4c2b886af0352370c74884890b260f7c20980a5074209cc40682190cf23cea6e1c3f71b85048e2da81229fd713841e541ff907a347c6db81ff107a347c0478db70d5a41a481b4fcb8d563a9a7b4c03721213cde24f83a29d5b0cec71ac6cd051115be0e88ebd03a510f601a83ac88570f947f542dd8b6a00ec1d9420581063da20bdc83d1a3e36dc0bd81ff81aa39820f9c61d03c90756709883d0296347a0c8c83d1a3e0f341e990550c1105ee6db808f0462176441e8d1f18ee31cc0678d6501ae3a9c357843d1c26) (ReplayFast.packedGroup 6 0x441e06b8afaa20b3cd42238fb0a1fb43f406e8afaa1ff08bc87f50fd81a643f45af505b8ba6019c82d510380c24252880c58f0be143fe0b3816300be033287ec0551db543ee12380c8a1f32fcc62a900d17a943de5f9845317dd412e033904a96172c2c87b80cf01a62bca87bcacd01ae2ca2585cad1161603745ab50f582c2058c0d050f38ec21dea878c16102c6068a7b5c5a30b9a3daa877caef07aa43748548af2a15f0afc4b24417882e1fea855d0dd15ed1d6630a85d906560cc42d18759168e3e7439182e4a14b168c3044b17a15e42ac58b8acd1672429258bd0af215605840b180df01b62c5c57946ab8d5615da857d0ab005e015459c90af1616037c5ab50af81a2036459450ab805e2c6c8558b4d01a642ba855c05521552c4e0928091162500be59c802e9e9b16547a650ed8126255a835c61520d500be877802f1db643b406c8b0aa1db43b487750e5866a0cac87250ef965200bc0688edb16ad43b606f802ea1d718542e686a50ce51d7e76d8f308eb3168c19885250c2a2d1c2c5875f0eb21b525e6cbd507ba2f32874cc5507ba30ba873c6ef0ef520e60b28161006e20e2861c3f72185439612390949643005400d8b20a1c71d7c30350e18496074286fc67b0385093601b824ca1bb2bbc1e88aeaa1b343641ef83e11849436657983db15d5434e3a18b069e230cd4195816702c6033478882baa1a3175c33950c99c723082861c4bb075543065bc814703662e6285fcedb168942f62c48660a173014c44050b789be0f2a85ac0470775410e30a8f9c8383410c0e050a397d62fcc2d690a2a15f2ce45f941b382ca058c270813c805f06cc5fb906d215a004c58d852902c2146c857802f005a00ac59c8beb17622dcc5f984491d92106c40b87a5035a03f445350afa1562c6a856c5930b2a2fac01d8bb0a1572b8c0b0816301ba2c5c5f950a98b5a0fdc851c439075d06ce0b2816703660042849c75d0c0d1be637c877aa0b30af45de4f8586020682628c5850cc12cb62e9860883672cb45f58b1b066a0cac0d985cd0ba617441238bef18a22b8c59c840517e63e1420d83cf135131460b38163019e424a0d9c1b30b462c6c82c802b15c6314406e8bf30d621822628c40118a1416659681b3163641640168ae3214631442d186b108021812851cb7317d60c8c28d83310a4a1d743b18c03098a2f9c15a84a9052228fa82ccb73165a2fac191851b066214945d8803d080a428c82c8c03214f0ae426284a9052628fa851cb2d17d606cc58d86b117e63e14833c41b13812cb60d985a3005e00e45718b7307f62cb4305876320cd2cb619a832b02ce058c2e685d30ba22ffc1238bef08ba424a10fc3fb0ec6182a0d9c323066a084c836821f17f62c6c0d98beb00762cb2628c0dd17e52cb65d881ef12c506ce10f8b1b17f641b41918335042614a428d83970842113c59681ef176200dc5b9839702c2146c29281b3036e16cc60184c5095228cc07e88e0836700b4571803706460cc40d990a307be0f4c5fb8bef0ba2415c62882b4a14726a401b8b73005a2b8c0b2816102c6051c0a68b9117ce3f9c09e82fd09de0692833c14d17cd31461e68ff0965b146c2948397089e087c58d8bfb06460cd410990a6843f087c59880d11db62d7a592cb3918a127b676d8ad0843f0c8c19a821320da087c8518b2513da3b6c0688ad0964b27b45928b2d167305840b18b16965b00bc06f8c24964b146c294802f089e07b48534b178ae2068a4f6c013159a00bc016802b1642419c58b8b25165a17344f684051fe127b65878b1716420c8c28d83310a4a2ce415c84c513d941662d29058964b166434b8f5f0fba1f5c795885f20362ca4201811d164a0f442de85f09c73175c71c50a581b6038459450a381b63b6c06a8b0aa13b10841ef83a0966b2d4c59a8bd0a0b31d743024bbb82ce058c59ac241019921b64368f2b074127b6254829313d91f663ec803b005e2b723eccaeb005a2ed210fc3350656087c76d824a8d0f0b4c7f3421f8d0e087c0b3816301a21f644f2c0c315a11f6606d868786460cd4109906d21462cd48338323066a084c0b38163213a253210fc323066a084c83690a3166a419c4f28b170b361a1c009816102c606ac3ec87f5212a2c2c10f905904c5279628d852920da00bc2278323066a084c8518b3520ce059c0b189e517761f64435887301a2030c5a749e5805e059c0b18bb50842279410f80c316892cd683385290a362cd48528aff005e113c8538c2ea14b036c59a50a3a0da00b48518b3501b62bfa851c51b0a52059c0b28f35089e41b401b802d06460cd410990a5159a428c58750a583da4294853c42113f9429606d8aeaa147059c0b180cd1616117422b8b25028e2ca443d8b12a13b087c0668b0aa0cf42748338b30a13b07a40f68bc297bf427410f821b17bd4276294851f0a3614945a4821d1e6142560b381630199424e0668b4ca1233b6c12250859e9a3d7a836c16502ce0042833c1eb162d419609381849017152c1af880aa0ab0aa40db5051812e05c231dc63b0c8e162a25cc4650a5e025c0b884b92069413e1b285531e1a3bb4377901ca09b14cc41e503d825e04d400842af89ce124c282424d855e093281bc1e1049540d62978e36a03b191431c858aa0331bd4380858aa00f15545334ff78b0e15fc3854fed8a66))))) (q (q (q (ReplayFast.packedGroup 6 0x2e448364459962e01041fd8beb003617142e0875917de2c6c19a832b02c611645e38969169a017c87d85c50b460c8c28d86150d4a162c7b886c90cb2196c601841303ce082c2ce8b2517612f1e58b8c0b17cd11666058bf30b8a17043ac8bef163611645c8cc0701ae2d3402f805d178e213c5c84c0b808210042e28c0b087e2c5a605c5c500821ac46054b1b879a0f4c1eb90a28eb31d640308b4d12d317042e280cf1636035c73e8bf28b8325a42e08bef000a1d6601780410b8a1d645f3cbf301ae116c5a645c1800a00bc018896916e600cc5d885c5008205345f385c121d62ffc8728bbb88ba2d322e0cf510b8125a60028041066a0cac4b485d317764384002845b005d302e2b8848c977701044b485d316c7418c2e2496992d2171402090eb000a439406a8b4892d325a42e28041173243ac0df800521ca03545a98b5708a62d8a5ccc005005e10045cc4bb7976e0f4c1ee8c38976f30841eb8c2497331ac421f848692d325a40204b358826079c0564ac1800a3c824b4c00520b91d662e886b107da4292020c06b0b8a2c5c02083cd04561d641ec83df21b230845bc8005006243023ffc033002101060208759962e1d645fb475f841600cc053475982c61d6400280d51f5e2d6a3acc5c501c239f46264687806a055e2228fb08083055c0208b170eb21ffc343875f0ffe0ed4598803521923092343cb1700821d644b48b31006a00c40198beb185e1a343434969962e01040ab87590ffe17140b2816715823cd44b4806d18aa2fcc5ea8595167d2b0676d8beb01aa2d3a4b4c5ad1be11ffe2e2910f000a3ec23acc15700822c5c2e28759000a018473e8ac08eb32cd40ab80410eb21d7e3ff875f1db6205a3afc5c5066a0cac3af47ff8b8a0cd41958bf30ebf42443ff4759966a164c0ab8041066a0cac123875f178e2fcc5ff83eb1e221d644b44b799cfa17123afcedb01aa2d243af8b3f808a220259ac15700822cd4033833506563b6c125904a966b019c5dd8e3915832fcc40bc0d516ad1d7e294851f0a3614943af468782c62ed45bc8595185e16e42f8885f0fae3de40a38c0b0d0e2e623d2c1010359116e0b18fae82af055c00280e108b3035c787415782ae2c5c22c85c502c2059c07080a70f4a3b9456044599f622c5a0abc041162e171400d801902ae0f9411541578c222ed2020cb1708b2055c02080130036038488885c4808301ac2e2816102ce010407080a91cfa029c59a81e70416205c22d807a966b104c82d910e958f082c05340418b8a00140188b35158e104c0208eeb20b603848874b35806600c400281e700821f5c7af80d5217d0106020816502c6206c06a8b350b7a0eec2638edb027a2cfc0a38b40966b3b6c5a9404182ce058c023804500822cd2563c1610159055e0ab8bee9583104c21f844517e63dfc5f547a58b8a079c1058f5f1761055e02385c502c2059c88585c502c2059c0ab80a91cfa029c209844517e6079c1058beb1efe2ec440b845b8f4a3d7a0abc5bd158e02340ab8161006a00cc8568beb1762116c05681e71ebe1f543ee8f871e560eec1d0840b0ab6119c718445b806a2fac2de85c5087e2fcc5dc900888b32c5c2e28ac117de2ffc023845b0026116222dcbff1cfa43da22cc5bd158e02342e2815702c200d40198beb1762114c5f9843f015a079c7af87d50fba3e1c79583bb08b611647184ac18b8a14a428f851b0a4a03540708bb715823cc462a91091cf92b062de85c502c21a34560910f1f6202b400980350066079c5da859521092b062de8047011a055c0b1801b047e164c42f885d1dd63e1c1d083bb0826116c22c8fb11c6200147d78ac0976f17140b08c45187210fc73e8bc3015a004c0198c2103ce2edc11f8f2f1ebd44467d8910f887e1114612510b8026006c00c8beb1762111410580aea213001476d5069914a255404b89a8a0b7164c1d0475984422d321f1c3e30eb11ffe30a85d70d4e19da3acc4391e59184601990688b8344245ff87ff1722174c2d183310a4a301c82d87590b822fbc60186d5099a1b1c2cf873d0c2144263b18b468c233f74308858a8eb3174c2d190e31fde1ac435283f121ee2ffa0e7c5d31c7608c40318759039d441e01b8bfaa20b00ec5fd50fda1fe2b4254ec6891539437e200875d0c1941fe35985d3214941a62d7820b037139f621f8fb098d71acc2d1865c98831acc2d1907e9857175433b4bfb840639f214eceeb0fae0a7221bc5b3086d2f6e0138b25a10e205c3d281aa8b8b17145924bc3806a10ec7d84b5f866a0c8c0b08167015202b4019820e95f71adc83445c595f601e42e24afb8b8a0ff457d45c58b8a442210fc5a7043d2cc60b2816700ce004257dc4630a3614a422385c516be43f45988fb10052441a2e2d105178643f459884630a52146c0b38163221e2fec88581e71882018488880c31856111c10c8237045e009c2d08fb118d62f6c01485c515f6011486f81aa9883443c5fd8163188208dc0644c419882114c6355111a1fa2cc401a816502ce0184008510fa20a43f45988463066a0c8c128910d841e442e29481610a36059c05680a7006a111a882d0fd1662118c29481650a36059c019910521fa2cc48858b5f221a03645fd510d806605840b3910ca21743f4598803302c2059c8858bfb221b0804053510b80aa038457d510996be) (ReplayFast.packedGroup 6 0x2bdc7aa88611de2164c3448161004e2c3c82d81ad068e23cc25c87948f4b004c01c81ad0ebf0a4c56a445988721162343c85f00822bdc2dc85c50d1217c4794859515d61f6485445c180822bdc2dc85c50b1a16b42d785ab15d62b74581829d10be16863448f28853b009c2d08ad502c20a722bbc4a315a911665758413087e416c0108acc87db010457b80170b8a079c1048203159a2b7400f8f5e857f3c1c2e241cf857e085a020c0410b9a2d8a020c0410eae173c2e2885b002d01061f681cf15be0104577851f06560cc4292816702c62c1c062805d15b20bac27382c5099a294a1f6caff00822bbc22e8ad0839f010457785c5002e43fc0e7807b95a2117457f4041802e171402083ed188101062e885c5002e1acc579807b15a2115c7838afe8033013c0288bd0802f005c22c805b07e615da00bc459002e17140b08b1715c600641e683eb07e20f945798af715d61a842c980411662004c018803315aa2b742d08b030b56170442f823f0be22bfc2dd86151f3a1b2458345c19dd61f5c7bf8b35161d01061f28aeb07e22bdc57183eb15e61a841e68adf0b7e145c7948ad110ba018433c80410bae440c1e5821909c2070c0278ad88083018487240198082005c58b85c50456116400c8af71672436200ccb170b46174456080190c11010600b8b1708b217142e08af700822b4459c8af31ed6115c57f45c1802e171458b8b3915e608ac5758ae308b21a843438593000a1d7c42f823f0be22bfc2dd8f2308b7137c58344599672170400b845b08b2171458b822b21ba2bac2c98aef0b7a2b8c57986a12066217c343875f8fae3bac2c98013006200cc1d18ad50f4a2b72343cb170b8a00644d745c188b615dc59c80550b821a1c61c80d916a51a1e22c8b390656016419a8055048a147c29480570b8a146c292868716ae2d245a083d508a6213c7988b690c2a175433e468788b6116459c85c100b2015c01f86870b8a05840b3875f162e036411580a701521d6461281e7082601b42c98bda8ebf17141e883d5184a2f545cf85ad1f1a08ac79f84bd16521f8c7cc8b808b8301545f78bf308aa2d3222ccb3908b230f400b8af708b631343af8577a13600ba22dc45908b615dc1fe84030d0e17045fb8c3d189a1d7c76d80d916b51d7e02a845516b51a1e0028029005d17062e085c502c2059c5638b168b832c5c1e685c5066a058428f832b0a4a059c05380a903ce104c32185c10d0e00fc02c805500ae2de41228c2b09ce07dc2ca8bdb1842309422a8b4e8d0f05840b380a90826029c0f386870b262f6c76d8b248d0f3b6c5a245c197622fac01389688aef116400b85c5162e2bbc57b85770d0e101a2bbc5bd002e2c5c57183cd07ee15dc57545a189460a4c7a445778b26171421f81611cfa02b401981e715ba2c3c3eb885f10e1116e1e68459002e171422d8577162e2b8c5778af715be014c2d08bc30d4e2bac7ef8afe8b4315dc22c8b170b8a101c01a80188aef2c5c2bb85c488b7171422d8059005e15de014801888b719fc1e68459002e17140b08b1715de2bdc2de845b178610fc00c8aeb015a00cc79481e715ba217c3eb8b0e88b72bbc0b28167080e2bcc01a801100be11545684459802e171422d8405080215dc35284588aef005c22d8405080217142d184590b9a414c2e685c5002e10141fd8aeb162e0f340b081670b421d7c2bb45a18b46424a2bbcae715ba009c2d083390a520594191851f066214941598b0321061f7479583a30946127c08d8ad488b717142d1845b165a116c2e285a30aee2c5c40b800502c2059c2e081e7014d17062e28817000a005c2e0803f164239f4115805516f32e442e2816102ce029c1058b78972314a428f851b0a4a315462284551e612de65928b45161e1f5433c900d21f203645a44b45984a03645a74b2580da03645a24b21802e17140b08167162e2bfc56f822b201a2bac22c87e3087e1f5c05781e704162b74587c0270b4206aa40bc0170b8a00bc8368029173211622e0cae30b8200bc014906c8b832fbc5ff80551775116e2e286a50d62005c22d802f003200a422c445b8b8a001400c8b1688b32bbc579845315fd00660b08167014e193c05440178b8a005c00c83cd16722edc1158b168033006458b407b80c23b6a00cc0190083018422d40198b8a17045988041066a0cac1228019002e0f34020908b0b822cc422c8bdf06560cd41228017079a1714115833100f62f34874826f05d6205c1ee8457169d205e5cf8c5b02af0b14507407b8b8a170473e40178b82005c5bc8b16802f005c22c807b01c230e203dcb1700f6116c40b845880f711640308816803317448444017808201ec00a801700322c848238b0e803317142e0807b0032006c592815717692c962e285c10eb305840b38ac680f717042e28b171cfa01ec58b84590eb2205c0b18b1b80be3eba3acc3350656058c12380c9102d01ee58b84590b8a01042d186150d4a1d6432c865b087e082c03d85c5087e173435286150cee086458d8241102f038440b4b1b8b8a10fc209804701c22f5488781951d96421a03dc06b01c201ea3acc5c5162e17040b081670152195c05344598082171422c87591ed62ffa4b4c5c502c2059c05480a70826079c1058bb10b422c923accc0b0eb243da22ccc0b17e617142e0875917de2c6c02084590b9e)) (q (ReplayFast.packedGroup 6 0x2bcc3548aff009a2c1c03d8adf1ff6114c56c8aef00ca06ca03dc5c5002e00643548aff0d6a2bcc87f845715a101360268019002e17143548aff00f62b7c03e8aef08ba43f203ec067216d01ee0208af7003219fc2b9885d0cf2171400b86a915fe1ad4579845315de16842e0804115ee171400b80190d522bfc2dc816502ce058c027804b15b22b442728145057a0702026c019002e171435a8af30d522bfc0268b070bb612e2026c04115ee005c2e280190d6a2bcc3548aff0b4219fc388804d00f6177c25c407b802e171400c86a900822b7c2f0804f03662b62026c5a10ae6217433c845315de177c56f82171ff60af40578ad88033010457b85c5003201f4577804d000a43bc03d811b1f9e217c42e80eb0cf22bcc2d0845515fe2b442ec85d500ba2b7c5838ffb15b1046e0208af70b8a005c088c5930b2a2bac066d10515b901ee03e804115ee1714026800521de00642bf85b700f616542c885e515ba2c0c34390550e9e2b9a03dc07d00822bdc2e2804d000a43bc577801900f603ac57985a115fe1754869407b807e16dc3f1881b10be0eec2f8811115fe11743348ad10386017c56f404d80fa2bbc00c85850afe010457b85c502ca0c8c198816720da033408d804d079a43741e88f35006a00e421c87d9159a2b5432e86590756430c1f68771093e2c0c15c87db052621e422d85eb0dd901360208af7003241b408d80cd002e01f4577804d0b6e03ac3f1881b10be0eec2f981111db601ea08dc5930b2a1f62088c5d90baa2b7c5838713177903ae00c85850afe010457b85c51dd61f5c22c83ed0cb90336579807d15de033400b404d80a6013487e8ade819b059c0b1845308aa2bfc5688237019901f600c807d0bae2bfc19585db160e177c56f8335066201840328ad1049e2b64175822102ad01f60d9807c815f41b40b18fe680fb00642eb832b0bb62c1c2ef833115b20bac4f68adf058a2bfc19a832b01660126110824f141d00660208af7057e2bfc00c83cd02362bac86c90ab05762b4440c8ad9049a2b74013811105861d8402483c909be2c1c2bb8f3c809301240208af70b7217140b08167000a019c8108adf15aa088407581c30fc61f5c3cf83ed00fa2b3421f80ae85870064020811b21562bdc86c881915b20f3415d8ad1057e2bfc19a832b06622b9c161806715be093c1708221215d0b0e573811b15d6006402090ab15ee164c1e682bf15fe16e41e484df160e1d1c161885d09690b0e0208af70032046c85583cd0792137c583874721b2206456c82c3098e42042bc41119606046c575824d15ba009c00c83cd00822bdc86c90ab05762b4440c8ad90092164c15f8aff0b7205940b083a50a3e044408980050792137c2768b070e7e3cf2088c28b022206b459887d515be19e4362451f8b7205940b08115022e001414583c9035a131c26f87d5160e420439f86c70e2d0e965818add15d60c8c28d83310a4a429c56a424d80320f340208af70236436485582bb15a22bac40c8ad90092164c00b85c502c2146c2928203049a2c0c28f883917f6184456a84c500262b3425480eb00fa25644548003012e20341d2451f849a171400b82030b5e0c8c1989107056a06da126c5c5002e080c2d780190082046c8558af721b2206456c824d15aa415428f457780821d0c57b451f82922b9a08dc019079a010457b816502ce046c14ec5950b222b7458190391e69046e00c83cd00822bdc08d8b03053a2bcc1ea8aef20720f1a14ec5c502362c0c21c85ad2185046e00c83cd0b8a08ac5668397057e2bfc0208af706460cc436b811b000a1f6401c803b0f4a2b5415c87d70526217c14e8af308721a2422dc1611196024c51a429d879a16e41ea868b15de17bc1e4873f08b5046e00c83cd0b8a08ac566804115ee0afc57f85b9002e43bc6f784bd15aa00748828ad516622b7c0b2816715ba0a4c0d680110faa00fc03086790aed00660208af7057e2bfc2dc816502ce0064579868b02362c0c2c885f110be1f5c14e8aeb0a3e2b742d087a5002117060208af70b72059c0b181c3043208844f245a18d1616e42f8885d0cf2001401f845315de2cc40308adf0aef1b14568451f802e44142e2429d80822bdc34585b90b2217c442f8eeb0b8a0a746c28add159a15dc3ac411b80822bdc57f85b915e61a2c34385a115d6164c6c28f29159a217c77587d70a3e2b740138f370235147e0b08167049a00cc56a80af004a104c7bf411b80822bdc2c983390a52059428f8525004e0e8c0d6828b0236040456a45a180822bdc57f8af30d1616842e0468780822bdc00b85c504060fb47a68adc8b8312ec0b08f7d11be2a0407f8ad48b432bcc57f83e50973114c577401980822bdc15f8aff0b72005c2e2801904060fb456e87d70b2a1fa200cc2bf15fe010457b85c50646146c3438eeb08b2197c25c8019103a21943bd85c100822bdc2dc90c30b422baa00cc5c5057e2bfc2e0804115ee1a1c77584590cba16242dc81630e761d3c3a18ae7160e432c397873115b2131c26f82d500320eec57744b98b8a010457b8aff0d0e3bac22c865f0646146c25c877a8aef004c01b85768973171457f85c100822bdc3438eeb08b2197c3b887d70b72430c575868909722b741268ad5004a3c7482d81010f2a1bec4ec479582c206f44f788cb0066025c56644b98082) (ReplayFast.packedGroup 6 0x386e031824883df393470d81ef1a812c6e1258b1b048d3c36158887103711c6e02a8fae8cb716bc32d41338ede1c6a096c133025a0042778cab700c60912772c3531df938861b98a8095bf1db456f4bff806200cc15b4ab784960914536c5d903a529a61af8e1693db27b45348a6c83e738847d24085810a07ca42dc85b156d2fde86680290016029a5b4cbf717fe033c06b8d428db31b643cd45518aa20d745b44ecba19e43340bf4ec1893214aa0dfc1bf05c13aee3e78eaf8f7a05425eac37f17a929be43881ff056121c615885b30569216e42d8a6e8fa709f4438422583b2089218dc7d3063539f615985af167138e61ca837b03451fb63f681f09c6f06fc171413b80ba04ea71ac0351f8938c62b281969c573edc710c0051f8938762a484469b17159409b8196844b19a411244d18e26123c09584d09b1316ac2d286b89b0b037464d4d278a16048425640e788ce02ec07343ed891e15741f6427384e60552641c53919052f7e866802917bd34961b983a4994721ac4304c998a720d0c641c0ff02dd31de02a8059048925ae4b5899e83f70d6c14b81fa98b703fc77f4c5587660b7401a820c988b0de413283949883433c015800d022930e637d8579034530be2ec86749857159409a81968e030d6c38086530ef1309632686ba9843024c0b6435186a20702601cc030f9d214e1a88852968b02e45a24c0b87a2340a603c27d05c1300e3de815283f707ec19d4bff9932349c06e8d9897ef326464180d319c52b46197820c87eb0d6c5688201054e0fd2418c54d10612fce24e852a97df32943b98ca2853b06c414e4beb80ae01540cb4be7849609142ec805903a52f7e00580a897b70e0475d47db8c921f6a5eac729026e0b924f2c54d13c92abe05c855f074927b64f68aae931f0bcc4c74bd184fe03b41584bcd84fe0aca31bc35f176918d632682c28aeb18dc2ba8634978f1bec2bc4bc38c9e08425ddc46d150202e43e04ab38c9a38fa557cab30f1e2aba5dbc46d01cd2ed6325877c9763193c1074b9f868607025ccc36f15012e462108e6497030c9c1584b298ede077c19d47ef814a2ca23e0c7c10fa11eae3d587ee96f30f647394b4182ca09fc75d4a6b81822d02534ca690f0229aa5b4c10b1f95237e05b837511bd1fb63f687c496c711fc32786b896b711fc6c54b5780c607425a9c70505692d3e082810b00212d363e28093104a24b24b4c35d1f7114ee29d862d12d12d262548f1c968b11b40744b41817e004259cc2b3056a2cd601b81b8966309fc008488b9d760a042c5422591160dd4112443f80b210fa594c55102fd256e12e895a964b1eac403440f848e2bac12541e5881a103c0f24b2183c2093a583c4c306752bbe0198f5c95d7017c0e94ae38c061b0256fc2810675060e095818295bb160c2bf873495b30cec0ef858a946b0d6c51a4ad186b60a5c81f4acd806a0eca563c00f028125ae12c896a958301640e64ab583b60d6c00b8ec104192ab605281a8950302e42af8188946b083c4f7c297067527b63c2878915592796087817e92d30254496c4671c6d1fa631687e891bf15740c448cb86c20294109487186fe0cea42dc785156920f60198e1c90731484223483186b6043c052817e904f14fc7d348198db6215213ac211042a076c13a48178e461c9c2c547e9812a07c23f1c8270fdd1f7613e8d248fb70d6c13381b10fb3076c10747a58cde19c42c547a38b7e44023cfc52d09591e561ea8d888ebf16f4819459f87b6361228bc3db0a2d11062d8844081d716e4075401f8b22007a00ec59f00391d662e990e28e2f119481a46ed8aba4192020c04121b91b161a4883c8d0f0174850466d808a41e22f2c04b2089147e1a6851e85870d7c161417186a205c20cac0530329128e01284a2885700e421542e98b5206ea14fc05105d1051614f8144822316c408845c1807638822d0c3591d5d15e62a98f0c8aef019c715451f8a7a4142272cf2d0456083225cc10d02fd12d629b80ff06a205ba22dc7230e4e18ea22cc34104ba0e1a220c3ab0aa23f8a0e0c53d038110fe02a824887eb14640bf43ed9ee6061a1d2c18902fa03a2195c55d024e061a161c6fb0ef10afe123824b00fe31da14ec35b10620aca0b8c53f02e102d601c80b51bdd093632b877c842f159c0d341c1812605c20d9c431088214aa0abc6130cd905160778e348237011479d411180720fd2075c58f0f4503362e787570c1502be0938129125901f60b281670ffd01ee26f8732809b1854868404187b20f7c610401f8b761cfc2f9401d852606b200cc0170b8a05940b3804115ee006435a804d079a436414e804115ee005c2e28019009a0f3435a90d915e60f54577807b04562b342d686a915fe16e433f85ef10be1f5c00e8b03019a1e9400f81ad08561d7a00ec0190cfe010457b85c5002e1aa457f85b9009a0f3435a90d915e60f54577807b0bde217c3eb822b159a16b40b281671efa40e425d8ad51e6a0eac00e8add0c963de40d68ae705161d84331407b8e921d0c5818b072072176c7ac404d80822bdc2e2801700321aa457f85b90cfe1a1c026873b0e9e1d243a18ae716062c1c2d590550d922b7442b859515aa17c4011885f1dd61f5c0d6828b0e16127c25d83a315d501360208af70b8a005c088804115ee006433f857310ba19e400b85c50d6a))) (q (q (ReplayFast.packedGroup 6 0x404e0a68b869c3f1db43978731098e0af470f4fb19e8e1a1a70fcf0110e51e863b7876d1f61071601982010e6d070e0ae815f0f4103d61ec80470b7a2f3c70f8c3501ea40542b940f587b2011c2de885d0cf23e1c0e181c50776086415e84c7202630c422e80f516a1387e83a8f931c3d45b635a865a9c3f16fc70f9015a02a19fc32d8c2ca2d71dbc29383390a3a146461a9079184545a63a38ff920e9459e0a68b7ea13b44840914015802a163c84e516588420e8232dc76f0ed6196a8b1c76f0ed619fc3408afd0cb7080c32d516182962e928afc4df0e7145761ec83df1845295e160874514ad456e5848c4b07a630d28accae117a60f4c5e75157893e13f28aac5b5085543463a78743183d400627081d49ec31dbc2eb867c9d7f1dbc3b685b50b15306e3b78ebf179630342df823f1e52306c33f90d09d7f1dbc293876d0672147428c8ebf20f2162c2db85d7200230c461a87471ec140062c9823f0be61d1c63d4ebf8b5e16cc2cb85bf17ba2f8c34b8ebe8b2f165c8008c6ea2a716f42df8bd29697454c5aa8b4b21722d928a9c6791e7e2f8422e8bd2961f30fc61483d315f119ee2c98591186517962e585e50cf62c3a10dc0531f2d06ae0f581aa8097012c10d8f9680e701640395151890601e28a7c3031df945362c983d11f9d452e2df85f28beb15242fa84c49f2f16fc7cb42d9865e0b628a4c0ff1d5e320a112c64f0d7d02f605e82249c2f0d7c2a28e16a28f04947ba82f11d75451600d85990745426e201909a9e930aa47a45143857a19e45de5141840217027d1c20115dd21ce2e58fa290db1084010886d10e544fe3c489a694fb11dc2398a7c9e6f003479b513d80de26ba89dc16d227320b42b4513786b21de2221c52d0aaa110c77f48538a8e05fa38fc8530e3e061a89ac6c50e3e0caa899c359176941362e883c29eaf017c7ab44d18aba1342612c26b1849308629e8c208fdf0d8c3f7418386e6060a00ec02300391d662d28758a0430d248264287850e4082898c335002e188c19182129b2301746c84e9180ca3a42897cf75132d0a762d2829ca25b0acc7be82b0a257003c08a51298ab22442893c31d05c944962ac85551285448e7298ce307a6395a70ec4bd1c39448625d82b4a23f0dbc195511d80c63f0288dca0906a222e288ccb6901aa034406c8c88a22f038406f8c7ea22b01941e451138016001405351118bbe162a887c035075d2b362228acca21714bc29689b6a1cf439c2625109801e002405551078aa61dfa5ffcbff1f65440e298852f137d430e79e8fc493cb0d744f24109892a04223e9c1630fa538662998e189207430c48151018b5e19825a9c47716a543fe79683ab1eda16c415b500b8b56402c33050fd9672161c38250fb8b4a16a415950f98b4e0ec287bc5330a5e14b447050ef990a337406f8ceca1d704547864bf384fe2fca85ec583217943a6322864b07652fce199828117e5439e79682b6912b024c44a410984fe0422872c5af205131462bf8c50896f14c4299852f11c5030e00380050185109625b842495b30d6c56c4b91972239d2871c7b50a3d43862d683aa959b16b456650dd864e0c7415c50d980b601ca4f7c7cb030d225e04a8091112d0a8615089eea1a70cbc19082b8a1970f242c3849ca193017402f8c06a187097447d50c1929a259c12a8952a17f161c2bf870496a711cc4d44a8d8a6214bc2968a8c90e321c45a9494d84ba09644a64ac780162b1a85bc5c11cc23f5422550af8a9614243bd50ad824e3aec19550a786760b1c12242db85b6089a601c127180542962a98f70a14716cc3834f11801e00247884db18d121a0c6d8438d80aa0e327d2c0071f494286003800501891fbe32986f70ef10b3e1678e610eed08e611c82ea8a9b0d843f744b98a9a0d8404f84b8a12705fc26c820c9dc302dc1d2427984f21b5c7705091a19e00ac0068118a1170d647e5c3771f9542261ac86f8852b0cfc14a5087806e0832842c18b049d125e24b852aa0f3176c7c5506d82023bfa3ccc1d9068e1e62465c64f11951eae2c384dc83e31eac0f850658fee0a52831c2f10529417604f817e9c6f1f343e887990fe209e471b8222a0ab0d8c873505386c60cea828c5b10e1541162d786589dc30d24770816ea07f1c7c46f4319810e10420dfc31904f206fc11140c7801e00340635039828e337281ac03102251b4e3698499051140ce14282e2a043126c36a500d801e00240545009801e02a2126c36304993f8e10981df0cf93f7e1bd830907293f2e18083948df3152c37c44618816119c2304ee182063b827dcc64b0eed3ede29e892c9ae30d643bd46518a9e1df43bd863f0ca235c27d8c5d10b153e9600280c69b170dfc6c54f9981721bb2757ceaf0f8512ce01884b2810b08f404247c7869e1da40ac87c7104d3dfe037814e9ee7072412242d985b209127b5c1db1d9a3d7e1078f5d80660ba27acc5d315d505be1a48539020605ba7aac57f0e0d38b601d8e2c9dfb09a477e4f518b4a1c1a770cee105293d36004800d00e13d2601990029e7b00cc01882b09e77353467680cf1b3d3cde002811494df05d45374f3180160014055498f931e267a590c5d516420042795cb050ee62bf2045c1e10136022a1b5c36b070d3c46055817e9e1f16a42d282b69a4b157c05c846d1a491cd62c485850e69) (ReplayFast.packedGroup 6 0xfc4068f87053e036c5d28fdd15f10b4644385c7007e1dbc3b587431ea630c42c98fcf18da18442d7916d0cb22cdc600841300421a7c16883a09f9f1a4c4ee4c2f8ede08c46174f538e86171c01f876f01963b5433982190bb23d4c42e8fcf179e164c2f686930d3e2f748b68bc89f9f1d0c01f8dc51f9e01262c9858f00913d4e33c8f530b2606545e74f53807e3e1c14f86790e86171c0ca803f179e2e3c7ee8ae11ea62f248b6883d17ba2c6434982d100293d4e00d869f0bda217c77589af13b20e8427d8f529fbb00b42018f829f6b1c4452b90a321a1221e443868913b93e4601b908c967b00b42018fb4910f205401f8b3d18ca221c62f861122da2cbc5fc8691150e100c06d8af8910f1a0c4434b3d807e13648518b87182a2cf48b68c5f0d062a1c2018df1829a2be259ecc15064a0cb45fc83950d220e1453a4a578e861cf463248878ed620ee3b98abc902b10041fc46b78bf62712358cc35011e108459e43f9936a00fe1968333079a00fc807883b0b520fe479680cd22b6221c7c886ab1be2174c8ac86b716021ac457e8fdd160a1d7485182e314ae2ba2358c76f0ed61ac432c46b7a01e0f341fc8f2d110e20ec01f8f911be216a435580cd22b61dbc3b583d318621adc61988150cb230b47eec6831fb9205633f86b11fba30b235bd00f079a0fe4796888710763e44192832d21be428c35b839510293f763b5873d0ee62af42fc8abe9f233e441eb83d3184d3e4657a83cf15d937c641d85a9161f1db43b7858a910f20ec2d4876f0eda221c2e9858a910f403c1e683f91e5a00fc41d85a915e2308c1ee8c3b0d56311c8ac888722da1adc621868313b9221e6238337065a091c8398bf0902b0f4c5f68c0d0a0b0e144d343f990760f34293851907f2048c418850522da3e8c227450590760f342d4900f007e0fe409180cd0a3a148c418857109fa139c26385050eba37c48ad8337065a3f748208b0f0c1220542e69159048e3e445788c0f110e31227c8cf9116022b9434885e89fbb20ec1e683f9024620c42b88325065a37c41ca85a90a0a1d7419982b5036e15340d44f9187a63d8e59180db17d937c63b185049063149c28c8df087f3149c28c883107f237c62248611088d0fe61fc883b006e0ba41998f6909b225a42d481b9064a15c46f882011c7206a26f8c8310ae20fe441d803705d20ccc7b484d912d2149c192832d0a32113c5fd8f6290630fe4823883a87f320ec2d483cd1be2183430585cd161e1844577820110620fe435f483190760f346f8860d161e2bbc10083251eba20c43088527065a146429184c5088e0aa42b88f63872a06a2587c5270a322c3c2e084490d62113a6f8c83b0a32148c6f88e2d1ec537c619283330dfa1d8c15a4b0f866e149c19285190c9e113435b8212907737c4807803f079a0c941998b0f15f230fc2e08e2d1e5a048c1eb8831189e20ec25d84bd085e0ad26f8c03f201e3f741e68f2d1be215c47c84fdda2ba2bc41e88aec9f2300fc8078df1079a0c941998fdd15e20f447c88aec9fbb00fc8078df1079a0c9419983df07b2308c7c8c5c11c5a048c41d8831097612f40d48393056937c67c88af507b230ea43dc3e31e5920ee43f85c0807f0f3403790d9007d06d619b8325036a06ec2d782128bd308744b645e787ce37c21f1c5270a3244148a0844c80ef1cec3a3873f181a45bc6194049985a45b45f6403f807e0f9c1e68af915da17047168f2d024601242c785910bce17a457e8b050c9e1bf44ec4049807e2bb42da8ebf0bae2c0428e85190ede149c19c9079161216dc1e6812307ce2be403b8af507c6012457e886b0c2620ec36384bb160901de1e68123093e3afc2db8e2d05161a2c25d8b050e7e1b1c375887710be17ba024cebf0bae2c0479684130b82079c2da83e715f20cdc19283e300ee084c57e91630c6500fe02483df007e20641e683db21b22b843b7851d0a32149c19c907916122bd4196833310f62b6c17582c5132d00fe02483db07be0f3401f90d915e900fe2d985af0afe164c196833305763fa401f806500ce016c56d8ae115fa2c1456985bf202a2c0430982210afa2c248bb82e122bd15f636382c50afa1e8678181c680930f9c0248af9079a43621f3c5a90f4101261ee83cd066e0cb4627916122ee31a443d8ba523163ba45ec82c50b924054631804900c20f141f38bf9048e08744b243e7898e428c632859d07ce1b1c35a8c5f0e7a184c7ee50158ede175c80a86af0ce501265ae8bd9066e0cb40248c62a31745dc19683331e0a0baa8b0c87b22c1457e3b685db22bd46268208b7ea2c3458460a518782962e6a5a4cc15181a30745bb86951691444600d901a90331dbc3b691108c5f21a440c862ea2ff138c8bf51858c4a2152890c123097a44828c1d14d23033b748ba517f8eda177416f8738a2fb1db48bdc5dd0e5d0ab601b82ac97cb0f7c8518be322ee2f9400f885f1dd645d424f917aa2ef1db43ad9176a2f7128c5b882a7022e05d406d8b18a2f30f44251516f8eda1dac8b751778bb6137c39751758b260f7c837517398921cfc625487f80760cdc192887ea1471db43b582a90ec2428a8b8cedd229545be15490a2a15316bc36150158ede0cdc19685d70322091433e487f90fe42a41094df18b6a2fe480a8b2f1be20384627501581b62fe232dc6a90cb5)) (q (ReplayFast.packedGroup 6 0x19e47c383b9183a2b2c61984c9160a3f745d6884d011d13262de801b20de052c85a83a1091e156c20585350fcd0ee60218003007e13641dc8c0d110e2dea1dcc4d90b6600fc3b6876b07721c1424f83a322ea00942fb43b989b200fc3a98c1f171a0534584840313690b5e2de803f0ed617c42f982ad8f02278a047cb3d17c5010e0018815007e428c0218c6518fa16f433d875b0dce2f8c047885d1c3e17c42ea868918f1023e3ad86e717c6014c2de86791f0e0eec26390590e65010e8518003102a00fc0218c69186a16f433d8e2716121d2404785ed10be3bac8bc906f171a127c15682d6811f1a4c34f808f22da302216bc81518d216f45d78e2716120b5c0a38b8c85af389c58490a30cf600fc7c882a704e216bc0f3808f0d26023c61a87490ee617b442f88691dd615d483790110d61010e8518815007e1d6c2e383b905ae010c5c342d7985216743738bd900a6172c28c876b0a4603e425484a3098a203433c8f8705ae21cc2ea84c718c61ccc15e81c70cd62a8c36c8aa487731d6c373867f214600fc2de867b07722f3c02184c916e11b9e3b685dd05aa1cc21dcc67f21461d6c01f876d077221cc263872f0e66175415e86e88bef389c56b43b98cf616f440e88650771171e3ad90a3102a00fc3b7876d0a32148c02184c50b8e16f4373872f0e62131c27182bd05aa17dc029871110e619d440f82190f4117de5e78b71171e128c02885f68dcf00fc40a875b0086146429190a3098a171c2ee85d50dce2f3c5b88be109521d2454e46e78baa428c01f88150eb6010c28c8523098a171c33d85bd0e220af439984c710e6207443286e68e23428c374cbbd0cf616f401f867910ba1b9e3a485ed1b8a1a4c3448c6d22da30022e3cc29170e128c254880d0cf23e1c16b85b70bba17545ec8c6300a621cc26385c70e650b5e3b6872f0e62131c16a887317b1010e3ad8815007e3e44153858d0afe16bc18482d705aa389c0218e1f17b1010e2de876d0e5e131c1da80430776207443283b91c3e1a4c5ee45c7857a071c3348aa0899726cc4d586e512f113262518eeb10be0ee63a485ec85a300b400ac2a71e9a0462001c3b900060b4433f85c7102a00fc85184030dd2005457c8b050b261cfc2f6885f10ba3bac7c39179053e2b5c56d8f91055a127c4fd401585a2000c1dc86e90b8e205401f84c91f220a9c2c685af0996363442f885d1dd63e1c837829f093e0ab408b8ba7002a05d458a44cb9f2216bc2c682a7003600fc62f84cb174a0a7c40d8eeb20de0e8424f8421022e05d459744cba14631947c8857f054e0ab442c871109f22f64406914306111326168800307721ba485184830b8e205401f85190a4613142648c65170e167436384a3095220344098f8710f242d426384ff0e761b9c3b98f5318bd132600d90a305da171c231803f0ece164c6c6885f10ba3bac7c3906f07420a7c85a85350816132c264874722f22b0c3fd87b902a11d1e3b38acb0ff621142b489d68dd3100c851867f0b8e205401f8c2900ee30cc576867b0bda1b1c42f885d10ee3e1c14f8b9b14ae127c1568b7b02021d1c3744a57807e428c40a8c290cf6171c33f80770bda100c576885f10ee30cc36386e70e8f1dcc616861122da3d8a1dcc00305a219fc2e38815007e146429190a3077230a403b8c330cf617b4363885f10ba21dc7c3829f17363f7457690b51506127c26286e71f2216bc3b98c2c8773428c33f85c7102a00fc1dc8fdd0e8e164c52b849f055a30bc5828d8d10ba3e1c5cb4d8d8cfe00fc7da85ec972f171c5cb4c2f893e164c33f85c70e7e12a42f6885d1f0e2b5c5cbd0b51507131c84f4a578e8e205433f83b91fba428c2e3803f0a32148c4fd8f91098a26aa4fdc593007e15fc2d7885913f62c146378be320de3b743d149fb8b261b1c39f85ed10be3bac43b9175073a1b9c8c28afc8e8f205433f83b91fba428c01f85190a46319457c859d0d8e1c4440988790e8e26ac2628f910b5e317c52b87730dcd1d1e24f84a9055a2e1a388c59d007e128c8378b87093e0ab21dcc711076a00fc28e852309ce0ee45d284cd15050ee628e803f0e22148c1da84e70b8e164c7da85ed10be21747758f87053e0ee42b8915722e90ee603c8ada82bf2fe460a8325065a0e542824003902a000c60a8711007e1d144f089b50eca100c26c901315f1000e4fd82d10cfe171c231803f0ece3ca442f885d1dd63e1c14f800315922e5c7ee8ae9003642d48ba905b0996132429a840b0ff621142b4815d936a120c4eb40038b8e19fc01f8f2910ba118c3b38747136a278423f848309e613e44e089d713a2272c29a839b0816155c26483b90ad221143fd815d02be000a4fdc711102a30a403b8c0d007e2784443876509b22dea443c9b508060534576483b80a61d52168c887102a1dac1688c2918c6363462f8df117f230bc5ec89fb1fd24054851883b18c940565ec8711065a0ccc60a82e3058226427f4c40315f2006c2cc803f1fd2189c3b983a118ca2034851867920ea30527f4c76b13c527ee62f803f0ed63f3c545803f0a4e1464314862713f629fc100844e9f9f00fc5434df1902a30a46c68c5f0d3627726c6c03f0ede1dac30885af0cb22cbc20980211b1a3d4c1d04d8d807e167463284d921462e1c60a87451b1a2e947ee8df09ea745b45fc8611165e) (q (ReplayFast.packedGroup 6 0x1db43b581c3186a01241388f9d179d09c67c38679177a21cc38a879b13c618944e040498092309a0e1c0150006309c3b7876d0b1617540244051802a000c2d48c270ede1db42c585cd0093114c61840438b9a162a00ac0031062010c0e180490b52010c2cc8015004a000c418803f00a209c424f83a3214620346088f87029a2bd401684051f0603345d0829f18b909c63b6876b0eba1c12028c0f90ede1db428c876b0a46131462c85970952171c4e486270d6e162a024c043002a009407c8003106200fc28c876b0a4601242d984c504e216f40288c59095227244db86271e39014680d8edd00a109c66278c65083212a44db40498086000c41882710092010c001883105ae106434a89ba85af010c001883105ae20f41dc8b2a85af16f40248043002a000c01f876d064a0cb43b58bf50d2e26bc78e849f0952316438290a309f60b461ca80f4809319fc0218623002a00940018831007e1b0c41e804904e3070c62740498b3216f42f8885f1dd6406c0108b2a808700540018831007e1dbc3b68325065a1dac0218c530b5e198432c82030cfe2fd40248c4f0b7a3c7424f84a918b21c14851873b089e3042024c76f0eda26d42fd858a808700540018831007e010c024827105a2128425489ab07360b5c62f439b8ede1db43b586110b5e2cbc2c585fb0cb10b4607c83250a32023420d817f136e03fc4534271800620c40218049002a16f4138841b0b3e26dc350868b0952301463c865b18dd09c600a80031062010c02485bd007e128425489b708ea3c72024c03f0eda0c94196876b0b661c14851873b0eba01243ca8271182e2ccc41e844f17f909c601f876f064a0cb43b586110cc22c7c101844f1639012601f876f064a0cb43b58c5f182a1984101844f17f1010e0018831007e27044da84f508ca275a00ac00310620e6c833839b0086005400188310092070e20c89c080a316f434a8f288093136402482d1093e00fc0288f91054e16bc1388b3318be08045fe875f10be3bac233839c80a31364250804905a2127c01b803f038601e427c84f5094a18443ce8050894b305c62f874d137a11944e941c38386305c57e8c5f0e9a460a0e1c03f0c222b3c0e18b2e894331bc3088b3a85a3164c2ce8c648093136401b8f6900920b4401f8405136901263b58419137e1dcc024439b8086136400a8037000620c41998c590942313c2d48f6905d20e6c4b48c53094a1084595883d17ea132457a80d517fe2d62252c76b0a21128602184d90006316400a88310942314c2528bf50be62cac0a184ca8be71dac21085118ee626fa252c49f0942314c2de84d918b2167401b803f0d2e17c442f8eeb20de00842528af4838746048384015808600dc0018831076a00fc0e1801515ea144459585f3080e26a42108c5317f6036c5fa45f389b2316401b803f0ede1db43b585a91ed20e6c62984210b8e165a1cdc03f17f60e6a2e3c9bf136e162c36f85fd1379144626c800318b21674418803f0ede0cdc3b6832d0ed6184462984cb17ea14442d487730b16174c2e68bd7048e315c10e89708b2f1dac3b989b28a230ed43b58c4f080e16f434b89ab136626a42f886db0c4a3ada265c00310620ed401f876b107a08042d48407136626a43168954802b070c0218003106200545fa84cb1656050e10081428997070c00188310086128462984d918b2167401f876b084200844d489bf136e3bac36f885f080a45346274015806e005400188310993128426c8037007e13247f08c4e899330446298c590b3a16f42cb885f1dd60084252cb2b00e2002c84b402180424592250c4d918b200dc01f85af17f63e441cd444f872a073a1cdcc1117ea0c94196876b072a1d2c0e7c38501ea26d427d89a28387010c00188310ede1dac0e184190836073c2d482d70c2219643528453166d0b5e2d4876f0eda162c2e6845318d90b462d482d10c2220f457e80e117f90b465678b3317f6038458e41cf8836106426c803f05a2073c4d5839b00f20b5c58f8b3b165e1d345dc914c85af184460b8afd029641045d34051963e2cec59780511629073e01b8003076a101c2278f4d022901463a68051039e114c16b8b1910822cda227c41b006e01c402a817505af115458642d189b2000c1da803f0ed63e4415385af18de132c16884068387000c023415f891e144477f4049983a1dbc3b6832d066616a42c585d30b9e0b8c5f18c7d0582262a021c0031706010c023c8311381010e20c841b17121844588400382be0124001874913c1000e1fc84fb102a010c02486d70eca1cec0af85910b7a000c231803f064a1d9c196876b0be6217c42e8eeb1f0e070c85a80470ab63034564801b22ea03d41d084a509420e54205916d0ff6305c42287730ad227520e1c3f909f6100c02486d700860c94196876b01ea0e548b68f2b13c503d67ed89a6808f16f401f85f310ba3e1c33c885f1dd62194192832d0ed6011c7ed81c3179e408c5cd80f5072a269a0e1d17f230d011e02387670992006c0e1415f8092010c40a876b02be45b462f808f8ee6278a024c049102a010c63285b3011e317c61485270a320b5c5fc883d165e113c1dcc42113810b5e128815e811f45b40af40498086000c192832d011e164c33d8049186a30341288753072a1d3c1c289a2811f010c001803f0ece0b5c42f885d1dd6) (ReplayFast.packedGroup 6 0x872110c0210d2a000c2cf8c22843b00840018c23187e00b45f88ffd17a6145c1f741cf88ae2d520dcc6c30385023e0018c230042118c418803f0c2200540248b2717e219fc7648eeb10be03445aa808f108208fc623408fa2a6167a000c02108c620c4000808f00ea2bf45768611009206e4567867f0b72167a0a1c02108c620c40a141b98042118c418876f0eda18442d780490b1619fc2db85d70b3e2cda0aec76f0eda30b461885af02af175c2c5408f80020084231883118be184400a8b2f01be2fe2000c075011e188c0108463106200fc3b7876d15f22c04576858f0d2a175c20c858b0b662c140ab815d205a217c42e8eeb2102406c1ce80010c5e15ec0dc8ae11f2e08647b041b98bae3ba403382bd0796131c26f871d1611057657c85bf15c2019c71d86c31375055e39f874d161245dc574408f80421a1403a8af915da16e40478ae502ae167c56741578042118c41881c508ae2b4a047c02100ea2bb420c86850cca188c231883104a21af44dd4075805a1f82010c02103720ee4001803f0ede1db403a8c23187e16642d4808f1ed2428c5bf8c49094620342c5811b8b6e17342e78c471896184c363879a811f16a41dc8003007e303c3b7876d080203343558c4b188e1d143418a89150e17e42c54021804206e41dc800300ea046c0ab90a3011e31220abc003181e311c01f8325065a1dac4ee86af17e20e543a781ce82371a4c1dc4075853e06e2039c0451f2d00860dc811b053e01cc2dc83b90d02163c001803f18462fc4578807500423bac42f87a30bda2f4c39d86e722de45ca010c03f00422c9c1008f491faa312415384a316fd01d600d85b90d02163c01f832506663ca442f8eeb0042416c5938413040202b45378fd480e7000c16b8403005a199401f83370a3a0cb4039888300ea2f4c5aa824f00ae08840cb80b91235046e0dc842105ae06e421085b907721a042c7803f02ae2bb42f8885d0cf2046c16a8bce8237087408d415782ba00fc11f885d10de217c77581b9084216e41dc8681228a055a0aec03f047e217443781b9084216e41dc868102ba055e0ab8219043a412c570415d807e08fc42e886f10be3bac0dc84210b720ee434086130b1e000c3b3801b20b6105420f80d513ba055c3cd815d043208742ab845f0922412c56287fc88430ee4332858f000600fc611886d164e08fc42f885d1dd610845789145093e113c24f803f1e9231242518b7f054e405a227c03f181e052c5ce844f1892128c8c4444f89b2459a210c3b90b1e00fc84d805500b22d2a1dcc003053e310c3088b2722da2fc41dc8af1005a03441f7c88916a90ee63088b2722da036c5f842d787de436216ac3eb1e090a7e01f83eb136906e6001876f066e1db4196876b106230ec0dc829f18a616bc32c80151bea20645fa85d717ae091c8398c56853f06e40f38c27000630ec1f38c4f0b2600fc3b785270672147428c86230772316414f82d518ae184c34085b901d6217c42e88691dd618c40108b2b04021af43cd86c70dba31744bf81b120f10b560018c3b07ce313c1dc8c59053e06e46138593007e1dbc2eb82d50cfe1a5c33a8bf5040208c45958bd722e2008216ac1b9000630ec2eb83e7189e0b5460883b918b20a7c6138593007e15cc42f885d1dd600842518b2b1706080416b85bf0b762f5c62e806709822e840a590cf15e90b5e62c8c4f18220a7c16b8c11189e316414f8c270b261dac62e86c708423ba45eb875505821e6c76f862513291086196833305c60b940338fea85ab000c61d83e7189e0ee462c829f184e164c01f842117ae3ba403382bd05aa317436385bb089e315c71d884117ea2d6434b85ed10ba420438e84c71e460fcc06a8af4889f1a0469f4421800630ec1f38c4f0772316414f81b9184e20c421083e7189e164c01f914b10be3bac0108b2b04022fd434b804b1ffe2d62210c42107ce313c2df829f0b2600fc5c184a31dd6217c2f680eb0cfe3b5462b442187ce313c2df8593007e1dbc293876d0672147428c90791f22162c62e8b830bae1b1c2518eb518ad0ee60018c3b07ce313c613803f0ede149c3b683390a3a14642d9881920f2162c2db85d718ae1a048518c5d17ae164c196833318220b8c160916913120fcc57a41b9984e000c61d83e7189e164c418803f0ed606e4595839b18a610840108eeb10be0ee462c85b3103226fc4ab8bd70c521e8a1dcc5f3184d0e6e3b7876b220106e601981b90b6631643088c53011f1dac04742d797ea1db4192876b09be457c3978fcb039d0a7e39f874d18ba45dc60841c38ede0cdc19686730196176412240518e762f643a4874f17c645bc5e540498ede1dac82240158ede1dac2d782030cc1000e0018831002a309c0248b7b00a22c8c22a8fff16a1014600a804916f6136461980370006309c418876b00a22fb45fd8c2d083a1442028c0150006037c61340498006005461388310ede1dac0248c2d0c2216bc3308b230406037c5f64049807e26d400a80511852163c2de803f0006309c34a85f110ba19e41da876d080e070c2bf85b3009230d414f8bcf1c3e2ef42798e3c853f03e47a5917f169205245cd4049802a0144614858f0b7a00fc0018c270d2a17c442e88310ed609c40248bcf108211545a841c380a2000c00a8c290b1e16f401f8c270d2a17c442e88310ede)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1a345ad89dc802b000c0008e2d055200ec62c801b1d7e00542ee8c5d0e7e1644363876f0eda16d47ce8c570ba616dc14585c1007e1a242f6885f10ee1bac24f812305ba2d8c4ee401b80023afc00a85d30006170400d887f189d005600180011d7e170400f887f002a313c2e683fb0ec63cb4112860c802b005400180010b82007c43f8c5d1c5a0aa462c86c717ae16d45fa8ebf0b6e0a2c01f85910e7e452c42f885d10ee19e47c386eb1e7e3fec24f8b591742048c7c683e515ea30ec85a84c71b2100866518574803f000471682a9002a007c00d8021000244140018ebf0b6e38b4145803f0ed631645eb887b07c6314c62e85910d8e0f9416e873f1876127c375827110e9007e00083fb15f621ea00dc0011c5a0ce419685c107ea000c2178c4e802b000471682a900063afc2e085cf0baa00548a09105003e313c62f8c6307ee3cb409186831f9e120400d401f800238b415480151d7e175400f803b800200861fb83f8803f00048829141000638b42e08c5710f60f8c629868105ba13d400d89dc802b000475f85d50b9e176c00185c1007e21fc5fa8c3b18b22f5c6278c570b2242e2001c00100060ff403c40038006000400a9141220a2bf406e8b32802b005400180e117fa184406e8b1c802b000c57e8ae50c22037c567400388c6000475f85b50c46000c00a8043008a2be434a8021003e2bc2010cae5066e0cb440c85d715c21af458082470bd1007e00085c10c460cdc1928015042600fc2da8ebf0006010c0228af90d2a163c01d807f076a007c57080210436175410c8b09109e0b2456d401f8006011400085b50ede1db47ce801e80772b9457c876f0eda2b4c0258ae10bbe3e7401d8af0808b011431180150086118c6c981b8808b01146c9803a808b01d40a140438002000c75f83e70b9a00841ff8078807711542298b64802b000c23180011d7e21ec00a83ff07ce1734010caf1003f114c5804015802a00048a0846307c60b7443d80030c461dac1fe84bb159e2be420e86951e562a4a00ac0011c5a450423183e305ba279443d85c104d613d40d4400380061a644ee4003800200541fd862308c6000c27a82dd07c61b0a001c001002a188c231800309f20b741f186f28007000400a8003074e000400a83fb0c46118c2e08e2d05ba006c8a086c280370cdc192821313ca09ac0d440158c46118c0008ebf007e21ec00a83e70bce175c35e8695135d005600081230a4e188c2318f2d1c3a21ec00a80e116ea051c5c940158002118c43d80210002149c31184631e5a170428c844d013a21ec75f85cd0d86170c0e140038c46118c0008ebf0b8200ec293851d0a32000c226809d014a005409184ed09d2006c02185d5003d010e00080030b82149c28c862308c6113404e80150246006c1f18020803f007c157401b80023afc71683c109c2042479a40158002170400185270a32188c231844d013a0f8c75f803b0a3a148c1f28015003600860708bf108a6300200dc5d509ce40f47ad40158002000c27783e507f6170429385190c46118c22680a5013a0f8c75f803b0a3a148c00a801b0baa139c00fd03d0345006e28e832d0bc2138c0cb81a2802b000475f85b50ede0cdc3b6851d065a148c7ce85dd0496139c0318f3502620732001cf2d09d60b72000c03f0042000400d83e70006005482585df1dd2019c40c82bd0b66007c71d822f0796131c26f8043008a035c5a84045a2222034775908110be011463c845716cd0116022845718f616ec333404596ca2dac39f80ea8087318c22b8b5c803f006c00a8ee900ce177c1f38001065a0ccc00f8f050796138426f84eb174a0b940a38b87006e0a9c80b81b4803f006c00a88190b66000c0008021007e1a5402191111dd6217c0708c050ae6007c3a68c0922ee2fa2021c021000203845f640158006006c1f38001004200fc00a80430d2a163c0238bed179e0114039888104323d8461840478042000c01f800100360f9c00a80430d2a4444775885f0f462f245f28c1a808703845fc4015802a006c1f380010042118c41880d701ba2d740e28b2e802b000c000802108c620c401f876f0d2a163c00a8bcf0f4601cc42e82190cf2010c20e8b23107a07142bf8b510cda19f46184015807e000400180210d2a4444775885f0f46006c1f380510ae5000e000802108c620c40218003185a106c59980e117fa071406b8b608007010c00d83e7000200842318831007e1db430885af002a01241cd8df51032175c001841b165e2cdc58e8b190b262cfa001c01b0b5e20640108463106200541f38001000600fc614815d22d62fb45e78077008a37ca021c02108c6011a00dc00100d600842318831000600fc611801b080e010c621861120622c9a021c0031846006c0108463000201ac2038831007e10644d4401b8002000c611801b004200fc2d4808f1886166420c83a1102221ac08d81e7039e010c62341cf8d0a18ca08dc003184600840478c430832000400d803f0b320e8440686790b521dbc3b682050b16173c2e9811b18962f4c62490750552303a000c021000600042d483e715e2010c0a1cc471b26073a021c76f0eda010a047c00307ce308c2d4802108c620c401f876f0eda18440248b270836162c2fd8a7e8003000c0008af1187e00b40a18b2700e2000c0478c4300b2454c11041438286) (ReplayFast.packedGroup 6 0x65a303c5cf0f46181a220c365110e110444181b88137026c05080108f4716942d187a2918733e46d480d51ca522a62398568910f00e47be8def0f45220e56687a29103126409781051f7915ee1b285530af606e401c8111076616b43d1487f84ca06d2267c7a7099d21ee37787a490f300d440448779eda10f44294875875643842d8877690e71b8c081486f84fa2f5241ac835190521b63da8350905f20dc417486ba2662ed41b281a090d30d4c7d04865817602e448e485b82ea421c08c484d90b6213442ec78b0f222afa426c85b109a29ea0fcc1f90541213e5358196909b1e0c53c41ff84fa07fc15c47ff83b60c7c141820f0ffe1f5241dc2f105e628aa418c0611c5120b62a2877e8fc700c48048114887310e4870453b8c9e04221a7c25503b214ec3f1834e903f168c305481d8606422408b481b950a1e1c5454819806e0ba240ac3271d9d204e40980fd02022372409c8c301fe28c22f1c5e313b917863a085e09023013c82f480da11e1dea3fecf2702311fee1af870a8fdb12bc28047e987021c42328c3590ca11f9e36086150d851f860d78b308fb30a0c75347238e460a1417247d584ce3b323e0c54b0f411e8e1b291068f4316942d1877682830024002814081ef0b4c16380f68f370844716844a8f2b1e044d046ff88d61bfa2ccc76d0b3105b629c816c85b3058c5ed407787b601da12bc32705b102f612b80bc8edf02cc88c476786aa311224fc377093d15d621a8574882b0c9420a475f86fa429a0dfc315037d1d562ee8b208ea70d84849474d86622fca0fdc00103f50d3e1a787e8853b168c14e42a180020a823a3c78d13b91cc638a8181042e14b4398878d139642244f047318e621c540c082172266277239fc47708f626ba398c52f138113661b286cf0cae02942a684d904e91c760ed88ca8e2b14c44f146d984aa1b62388c76b20a5070e1b181c28dd71bac5da46ff84aa02ec70c46eb86ca06a2374c34903811b9e1048e3e8dbb127478c46db86fa0baa36cc5ed016e1f0235ec2150d6a083235bd03f104d1ac615c876105611abe24781028d2b094c1c3468d8a9e3ee20b5c09102d51a2e1ae88528d0b11ac20f41b98aa606e2340c4af20c119ee1ed902483d3389472681e91aa119e605c8bb68ceb05a40c081a08cdb120c57146678cce19b46f083dd1bb519b61e983d71bb9199e6578cad079e32c232ec1251729070e13381c28cb70c7417046598ba2136a319cb692232445c64f80db1a5518c604a8093117118be3128cc51bfa05346df46258c4a32c40a58dd48c4b05240a38cec8c2f092c82182448bfb29ac12540a980160014054453d84fa384a211c53d01fe05b41cc87c50f86209441984230a1e12aa0a1c143038117de3db80e88be742c418445ed8ab21bfa2f4c0910fda3fb22f3ceff0bce0caa0c3cebb030d05be1af877a820714e4081816e87db049c1f645e790661f3a2f1d13f13c5178684186c70faa420438e4207840e0d6413b45c78b82439422545c386c641543f78eed0b7319042c545b58baa3bb430a8f708b3f01841e241578c2a055a2ccc3330ed60c9400082b10e19165e2ac89ef0ad115ee01a8acd076616c43bf45758c2e020c208423f86a608fa2b9c5bb0b223c7a01dc5cb08da2ee401d4549897a3eea28ec4bd1e811466018909885232efc17281cc851f00041478bb3178a0a445b6428f97160a3c1498b768a2f1db42e7872e8a2315fc397416d81fe05b2271c37d03b609f475e8b4102ce44c479e801121923dca26acceb19de0f5467644cb89960be417b89a2899725dc17d8980807f010c01f402f80fa00ba264c0091fc9131652e8791152d129636490328947188c250c0950e2d11d61bb8474893f0bf47a1449186f2099476c447585fa41ea230c75d226d105619b8414889f0f541f08cf6885f000410644219a5a106c6dd41b586a606d220fc5570ad11056000820e87ff000419b832504ca083a1fcc35907290fde05c846081d7099407543f58126046a16bc53305ad0b261a982c887df09f478643e788f629f21f1c3d919f10ee664180ff04e50ed638b8569104a212a1d3c8230e2d0e868718846873b0e0c81d439b868615a44168c82867304048a342d78ad220b481042d58f9615a2168c54909890b361ba913485930c0c1ca42bd8252452214fc0fd02a109c61ba8ee0847f2e041ca42218c9638fa10ec3630c9a1de210dc36318e905be0b788350959081688f81271d75073e17b8458838b193474f41c38c9a1f620dcc36502fd06d617e8d68834b0d4c0d241ab8a9e29a20d2c27d05fa0ad20aec27d05fa0ddc170414388c220ac3df411b81fe44ea084c2651dc503ae1bc8f8e811f166c0d5407787be302a03ac2671f5101460d4804b86a6453a024c7c3106612aa023c2cd1d8d01162bf85850cb9010e08080fd115100fe4be80ff113d00ee2ca85f0803f16543af401b9dda38fc2a281a4802b15146b840038e921a4c26a4001800238b41928333002a000c1fb91208007007c001801b189d007e00a80011c5a0c9419983fb208e427200dc003003e31642c8801a803f005400085b50eda0c94196876b09761c1409182dd09f60f8c168401b802a000c60880011d7e38b42e0803f064a0ccc36b82b522aa12f461d812305ba0f8c5fa801b18ae17642ea8bd71076317200dc5e30cca)) (q (ReplayFast.packedGroup 6 0x13b43f784c70c821d743ab86090ef61de42db85d10a2a144c104820309ce01b42b9849f056e2f443ef81151e76287c009841319b6344416085e08c83207401087ef10ca0b0c37d86410e421d92432c4f3004209341fa856706aa055440e8e3904d60f9c24684ed0ae7045c2b9481d89e60fd40aa84ed004209341818761103a08741f38567091a15ce03c8413007e32c2209c06f136900860aa83f506aa159c010876310ca38e2010c4f309da05541fa83550ace21841358e3906061d843ad893500f219fc0f3856716621214209864f022e26d401f806f196632e465b8cb50ae61dcc0104b3180f21b0436185d70c9e43845a98b2987c626d2509c00f0012031c4414935856a121432786bb0cfa16040ef8213041e028c0dd48eb9ebe084a321c76d0c861052432c26b10c327743c389e28ea709940ed83551b06042239fc45104191c7624983b287d315fc1f446259b16068a2cbc18b034511260b28f0882ab13cc1fa81550892154c2bc824d21122acc0cc83550ace12341f38761072a0ca41b480790ea605d488589110c4a165a224c4f307ea05545e390891c7e08240dc8ac907160934320876b0af205845598e2301de2b8c00390910aa615ec2b3848d07ce1d7420889b5073e0f8a0aac4f302a90ad636087e70cf9082e546897305aa24420aac3f50e7e09ac0cc83550ace0554025830313a6032419383291196121403c863302ea08fc15a820b0eba1b0a0aac4ed00f20fd439f826b06aa05541ca832911962a345a98567090a0da40cc8efd019218cc0ba862f10ca047c037859711d6327a0aac4ed07ea1cfc1358079123a066433f838303ce159c0aa82190e3a12145a989b500de338c13187610eb61d8c3fa8d111a26342c430857282ab0bb41fa826b02aa193c2a688cb13de3e440ef8f690afe11220aacb53151a0552432c93514260b562ac82d50bd9055689489b50ad201bc42288491d721ef40a9815510ca17b4092896490cb241c40dc10111fd1cfe1fa881b033213cc4aa856709161cfc594886490370fd4279856709161cfc40d4a8986f20d5421480eb15123b5c76a81331f39206e0cc816106aa159c5948fcb10ca076c1bc807910362bd419d8a891e8e0a242c38ed7081d2a261bc81db156e10a40068a8890cb032c06489b500de01e46718c9f10ca343a597c1750c5d219634888649653159c13280c900f2206c64f88650f0e02ec50e481b80de206c89e4b278ad2211475c8f750bda2592591c20d0b5e3e42590cc77219916be10985af04191b4e29186d306752c7e594858a963b030c3194b198f5a0e1a46cc34b0692236255cc27b01fa418a54ac56701e90fd64d383f51fb22acc81d42958dae0a521fac3f5049a29da538ca710f221e4c3c58ab894ef2c64539c7930f162af21faca73162a29cc1fa8a9d163129ce3c8879315761e2c3c983f5153a2af23fbc55702350fd64d387910f262aec3c5879322162a5455e83f50df60b0c2bc862311e62d345cf43f58f26290c2ab878b157a2a54550910b08d61fdc1fa88f28fef0cfc2ab85791c7e1b5c31182f7020215a4423884910a21fdc41187bd0f5a0a544968155062a036c1c34a7194e21e343c38a7694e329c43c18a72963329d43c38a7a962b29d43c68a7896231b0435f85f91be920e628a883892db098412c896c94c703fc54747e983b61fa2530c0331f651e6e051879a949305947604a2d824637bc10a4a2583be084a50fcd5b1a26033c6d7461b8c360c6241dca251076287c5244a259076289248fc0b9123d289617d82f71449287e17c8a1e945728b45158a770dca2982516ca63145a1b7c5134b0d85ea261a584c2890b0e074a437c2ff10dd2c061b0816106762ca40ed867c90770bd441d465584fa0baa321c6550c86162a226c9fb0191112633e86ba816b112405a844c95fb01e401e43e39d1201dc1f18e80909f0e044274afb845e435a386c57f0e192bc627384f315d73c140c88ed895cb00ac0dc4ae38232004404c81b895c3003c24c8f1889b327ec26c4a9781322a5a329c6530e152b6e141871095a7076c133820c959f37d41ff4acb92921e0c4a54047808e29f43d28246959300340028118958b2aa43c68aa68db71e9435f417388de05ca01dc1cb0db5009e013803a958702445dd4a9d86c61be2367c46b2271070e36781c306c6192c3ea803300ea400a54bc09f00211e7e37181010f3d16e632985b89527299c3c98aa695133b5c1444a878b063342542c0a91f5d2a0e3a6833a94ff15fc0dd4a7d8eda3d124c4c989076129be3c48aa6854b0a9409e4a5790621b02529c26906aa193c0ed84230d7e1b0c10786710b52182a379c26b0de528e60928a528c7b09a431180170b460d543b381db0852124431e85d315d6162c3b68046923b0d5448e41438abe02e40a14a3181fa03fc51c4423809609a41aa864f03b614ec7af86c282fb024c237842280eb0e040b1864f06b6076c13387db00ea2b7c20a80a30f4a2d042fe40e582fa03924fdc2670e3927be0528bc292ab09944aa49d595be1cba4e9c26b059126fe5558787154d26ce3c18aa88de7193c37949af88ea447424f49a99bea1ffa4cac55303892626004849c92e30c34173495586063b9248ec26b1f95246e2d883aa91bb0d6485747258c021b0a390c7250e42162a443c08d01f206e2441c565207a) (ReplayFast.packedGroup 6 0xfd61a685e887cf0d6c27143458a6615a21a1c36521490d061a2834311c50ba607e871e839f11ac0e7425386be40643bd41cf84a60ba43c581cf14390ba6508825384a60ba43c583e715320d044a543e78f261e441f383f507ce13b488582d487eb0d0426243e7927a25244a3852f09da250420f836d108e21443da87ad193222645e38ab3124a246417b833f0d290ba61748a5d068314bc16a42e99266094e17481cf0f162874174878b039e0db454c83f514120d0412983ff148e0bdc1c388050f660f9a1ffc78b06da159c426828b07fe0bcc1f38b2508b10ffe523886f14b1073e1748791039e285450d852f0aae13b450b8569108e1ed44118c99117a0fd471f84a313d1073e174836d07fe13142ab84ed151e442c2b4884710a21ed43d68c9911ca0fd45e389fd039e28da1ffc2e92076154c1fa8e3f0c460ffc534852f0aae100c1a081d904a602540f883e688070db44f882590ad20bdc19f8b1910a10ffe0de83e7012a0e9c3d843f78ad21edc1f3439b91e60e6c55042e994ba0fd41748a7b14220d3c4fc43e7812a095407342e994ba155c2978569108e208c81d83f51c7e188c25089f8859703fc51342c78a5e1ec43d988231096109c2868568837b1e445034033837a00dc01981b8842700a4572420b83b61f620fdc0170fde44c20efcbeb0e4107763868764835f1eec3de8121109238542b440eb9e5a139410740698f461812010c3f50ace008403481df01d607ec226864f07fe14ec04e837904ca076c1aa816300ea030419d87ff1fbd03ae01083f503be03ac2b381af034503ae1fa806903be1d9c0108565033203ac0ee83e681d70de421484c701d507f62a680a5164507ee3b3837904ca0d5421480eb0bb221643218e3103b643c40d1875f0be615320e6c1db18ee076c590873e81971dac71f8553019501a60348021049a0aba034c56700d2068c1fa80210e8e06be4ca82ae80d3082c40e83f500d200841aa837b03320e540ef81cd031607ec0fe81ae83f7077c10580690042159c24286bf03bb193415741af86aa0dec1ca8fdf035e284c7d28fb303f61aec17481dc83f719246b282130d7a0cbc7d5805f05d506be36086bf1eae168c2fd8213035e37d20e6c1df07ea0d54105837b072a207403480211b163f7c0e681fd00f107361fa837b0aca065c09a8d8b039a0d5410580211fbe0e5440e80690ace07ec24281fd83fa0abe4f0878313c507f63b5821d184a1c0437a829b0bf62b620fdc1e70d821afc31981fb03fa2b7c6fa85fb0ba22d4c115806d118626d4891806f193e336c2f28d0284271cac39682ca84170fd413581df80421d1a065c80d0b7101a601083f506aa01a40648fa511a206647d980cb0b9a2d1c7f140cb87ea008403480c91f4a2344065856706aa06642cb8fb310ce159410582c7036a0abc353821303ba077c0dd857f0cf90abe06582b50baa0aba163c56707ea0d540108069019223447d281991f660dec2cb820b01960e544338565016619947ef84dd055e118c35381dd0552087425b82c70f52212c20f42c79382155c68f42af81961b0c15a86490bae139c38e8406841703242b2848503220abc2ea82b50c1106be14282ea80d301a42e6906b11a2207401083f506aa032c3d5867d0b02077c10782130c163d740d783f506f60c9c01083550ace0e240d1899502ea13ac43841af882a0d5451a839480d306bc065806907ea01e42b38625132a362c275846b041501a60d780cb07ea159c1aa88d10c4a26541bb83950f56362c0da83f708c612143538415080615cc2f083bd00d217641638b00880710541088213065e2c042bf81bb0972082a1fbc6c30c66192482181570ae6178403441af91a22074332802107ea0d542b380cb0f5606bc03c83f71c722f7c184840306aa38e403c86c30c9219340d183890aca065c0fd84a7041a0cbc47782b887ef01e401083f5033226542758a8d10562b2a0d7c56707ee068c46883f506aa1eac06581af0d4e19240ab863303fa24fc5a9822b165106be1fa837b0aca065c09a8a130042159c468835507ee38e4184881d019610543618a3508c612147d581af0422023427590f713961fdc45943f78f5600841fa88d1019619941aa8199132a283449a86c30c92055c0fe8acb220624fc5a983f6926b118c565910307ed20ae23583f78ab215a44228eb910560fdc49a44dd9da6175426e4a0d8c66118c56591030ab22c9a4ecc0931aa926a61bb8a7c927f101c2758c54926b15642f68f75141923be27587048e8f1d1c4f048d187ea09ac065486590ca1e343c189da90cb27643c389de8fb307243ec802f067519060e5864087cf09940ed835507cd207600b8b170fdf188c5af47d9850a072c4d446e9951e28fc37488ee8ef31b8c49f42cb85962c7a08dc533023518267e386088e43433c22882b68da714bc39889048c1f160c30746779b3e392c06a8cec8c831cb4173444d889a068a304ca250ced178609c85739b16068c246ca9702ea04c43ec415591a228dc049816d11a100861fa83550ace055401081db12aa09941bc87671f96068c0b185650da61d6c246842901d62a24263c1970ce22162246c7df15e10f9e0848a61041d00860aa83f506aa159c27980210fde207471c826b07ce2cb432043e789e6008412683f50ace0d540aa881d1c7209ac1f3848d00f2))) (q (q (ReplayFast.packedGroup 6 0x11c43c68569108e1ed44f083511165056625b855506f614bc0ac873b09260c0c37d82c30592080c15b80f908e615a442387b5184222b2249c555115a11cc29784ad05ae124a0acc4b70aaa14bc2398569108a211c3da81210bfa1b140ac85f310162a820bfc3b50332025c297802110ca26fc2aa84730ad2211c3da835102fd0ed604b802110c238bc2a983650af21b5c4e883b50d4e29d437c8a69042f11c410b43b588e6008443089d10af21b5c892852f0ad2211c0908747178e422429789cb20da261210bca650aae28ba0efc0fd1d5d05fe479878711f105c65a7817e82ab04a40938926812f025c0b881df033205542b38bc701e905560108155012e05c40ef8199200e14bc4e882171c7e15e479386230dae0ed44f589f709fb11cc2ab421782e2077c0cc8a9483bf055404b817103be085a213c2e3050604f20efc02113a244940ef84730a5e09fe213856883bf0d5c1808efd08e614bc2b488451d72077c04a89110db225ca0efc91911be27a20b8c155012e38bc81d81710ace00840ef852f0d9e15542398569108e1ed433d88b283bf0dec1ac90890df60c0c1618a69059239f435986b50a2609fc140876503be407427e85db080e0b747cf82b68d9f422401086bd8a5e22ac25689c282e300844e885550c621af40b888b28d7b14bc22144ff86be1bec16182ff04fa39f204bc15500420abc04b84ff0332401c0de8e3f0c4614bc1dac473012a0ed227fc02113a211cc29791250ad2211475c8f991221025e0108155055e025c01082af0ace13fc45985550a5e1b3c33d450d908e11ac2b440978a5e299c50188f1012e147c3e287b508e612b44128847153615a42a5850d11223a7a27fc80b09fd110e3da884711510876190839482ab110c35e821d0dae18d454e8ab302aa12da374c6e520d91af601086bd08862a540cc837b13a2274c45984730aaa14bc2b486e910da211a374c55505ae260a221c4b7055e086c2a5821d0dae193471f86e911b6299407f846508851ba6157821b0a96193471f852f116612b44e541558a5e11cc2aa8569108e1ed4374855702a91af635e864d1c7e38ba35ec021224a274438f870d0d791c7e010871f224a14bc48e88a9084f109c488471fa24a2b2c38f870d15551c7e565912513661c3629784650ad2211475c8f988c370bf469e41c1861e0702189ca3111920404473415982b2123c641816d01fe0c4a217c1e10e390b661ad81db085e0b62255c44902310d46610835101fe278c20bd08913950c4e2558313082d155e0808442892728ec8448a40883f1aa471f41cf8252049c4984021938211cc0e7802113ba011e3c989a68043011c010841f0aae0664844849307ed17266c5813721160c0457d43f78a5e0fda2abc1cf10c1107e0e7804700420664313841f0bf9073e30d85c9039e38fc3118557012a1b4e29783b4839f073c81d461b839e2a52284c9f90f1628220e7c0470332073c249c8b3083f14bc28f87b5108e107a0e7c047039e09a40cc80210a5e22e43188557023628042498a091e16446c284804b0f8a1f0c4fa89f1104a1fe4496877309d9156645b8f1b023627fa1fbc63111720fdc500450f8c361b4c20844938ed615940b1854b09263a7c31c8ae08a130c047e5831f17a90b1e2d685b1226d011e4888567008e069a0dec1bd13f1011e2b385090a1e42240238c39130a272c0d1c339132d011e284850f008e11cc0108567211609440d18e3f0c46258c04a89dd058e19e2287c04710c114263a380478ace073c13480470e3e1422023c1cf04d2207415785c9008e142623985590a5e15a4213c8451d7244ba023c0950ace068c71f86390c8a188c2bc83591dfa1dac134837908e6156429782fd008e0cbc0f085090ad2211c411812113c226144e5850f084d142613483790a121c34338872d05d63b14124471f9e9e3f2a316c9150c5a251238ec37d1f411c3640588dd03960c22380c095116915f6338857c8da7078c123420b8002082a35ec9330f16252a353cb150f221e4c55d469591b61e4447b450f8a1e1e7a19cc559067119ee362851f13e10ba6092837305d116be0ed8ad3226216bc00080468c8728743c38a18839f073c4b945e194361e3450c434f94361e0c50e41cf869e073c2f0852f0a6623922f0c1990da512b6239809307ef03fc08d816d0a1a142c3e287c3104a20cc21385e109590d3e01083f713fa0d3c0e7846b03b2095416a893d033223947d383f50f861ed43118833108e3a7c89b85690a961b5c2858a8f14c612b2313ca050f1a281a1fbc5c908e6155c1fb45c98042258a1a7c9c1039e187c31385c90c860d3c0cc894a8c87073c30f86270b920d3c47c45c98042172448c4627804205a431881710c4b1ed442386848c3f11ac16a417182e2147c5044609824a0bd40c345fd91e61e3447b45f394861e3452245e18c4617822f4c1811c5d179623a811689270d643b5856506f6058c249880b0a963bb43bd852b0c72104404380891b163ab22f0c6d7226d17260cc88b88b2f025444a45738ae610422c0c6270c56245a2bec5fb0d810a7e17c829e8ae7187c19d41fd86c207f2226c04f089913b61a48ab889cb16540d644e386ee21a226eca7113d9131e53b8ab0898b0cfc46c44b780422742251c2651dc912862c9867a889b17242be4403882a28d21ffc3810bf9) (ReplayFast.packedGroup 6 0x14cc342404b80961e3416b8a9480970b5c025839d00a21c5c45e405180a2253416b804b073a27a42998fa70f861ed43fc8803012e0bdc0ac80fd0d1a0c5414a40e985de0cfa028c04b05ae2842025c2d70742012c38b850880970e840de846b0e2e0db412a82d702b2201440387b3107e0144025852d0d09014627c805108ee01bc05d80e888d70e8438b82d704aa06f453d85310a96012c37282d708d612dc2ab805109e627422a5ca7b0a6213e402884b780de17da1d0c2d7207506f616b81bd0df628420dec2d70ace213438b82d7037a1bfc34a42d785ae025a1a3c54b11e10b5e16b834712e50b5e16b8357051609ac327854d119627bc20a8037065e0ca41ca8f690d7629fc580434785ae06641d089d10e42258c0ec8255068e44cc48889e302b60dd42f680b70ed21f343cc827b132e0ddc18087291c6d0e86899837b93c614c41bd891085af22cc16b84b70e0225ca16bc8b312e61c84380891d0de60e84526847705ad1c0637f89628aab015c09e42d78aaa0b5a10dc21b0e010dae1338ed883bb0f0c638858703b90cfe19f836a874314cc1d0479f863e449a165c78305951e2e53c871314951e0e07e810111ad0e8609483a08a9723dc38988d488cb10f4232450d8a961432065c36101951d5629c8c5a8dd314dc374463d8d4a18f21dac16507691cfe0b187e88e73216c08b41af8a5a06ba065c16101951cc63b6880c858f44cc16383aa8e031c0446947078b561c1a386c5531c7e18e412946db84ba226a2cbc597112e244a36cc4af03651a9e02e8e1a8ce739ac2668e7a8c4f43ec305442f82ce10ba2a8c75503c227521a7cc510d71086e049821a8043008404b41219e6206e2025ca650f162a92010c55100420a2c1a785670242012c0d3412182421542312c37d039219522fec1cb0ca9154643086d90e8d06ae758867280a3296c3c58a8a8043025c0108567035601440cc80f480a30084145834f0ace014401081ab10c11456224811483af0b740eb44dd8a2a370a1fac25d12b9075e01c82b88043025c01081218c6e0aba08dc47f0afa18ec3c186da8117048455b402180420a2c1a7808b04ca189c0cc86250bf9022e2b384dd0e1a025a010c02103321a9a010d03b10ca025c010880b0ed60d4c145834f07020e540b1854f0efa09343bd862305360cec0eb846b0aaa17f431383f50122097c08d89c480432744045855100421c8689982ae87eb17f41fa86268aa3022c0cc84b70bfa1894313408b85160d3c2b389d1004206a41c088810aa229ac04588828c3f160c2bf8738869f0d3c4b987310c3d1886310858a869f0d3c48846438d7e1b042fc863a8bc345ec603437b86f63e621cec72114210dee3e5868485230a440ae434f8e7e282c1a7873f012e17840d58642869f1cfc1ce8a0b012e44cc1a7913306f606643cf88bb13ce189629986248f3f06641bd8531117a27a4312c6251fd90e7639f839d14211e4e2c38f548f231b7c463478d849a025a39fc73f13091e1e899809682ff05fc641478388fe1c923afcb0d13451cfe39f875f033222ca2fbc46b017617dc342475f873a269a39fc39d012e1bfc39f835f049a06ac5da86268e7f1bfc43082af134e0dec4b146eb84aa1baa1bdc37b13a51c863c58a1c8e3f280c38989f48e1b0d7c38646698cd22af237dc79114351b4e0148fc4873b1bec3698383073a1a9c38bc221012d1c365da86a68df71b4c42e46eb83b20fd2369c7930f161b4c5218a730db329a42a780968da71b4c52380970706159c37546d3812e06ac7ec46cf950e127235ecced19de0f6c67446b5863e3f5a33dc0650279196e0768f9e8c6b17542c54465a1c21192315c57f1daa103a1d3c3a7078d17ce18f865a8737064479086c083bf03f40a8839b03bd16be02290768ad31e8c7c4439b87361ee22acc00d000a43aa297c7f31f91081617d82048a3f0cec11d82ea80670d942a98e450065134626887a70305144e24788728a1b08ac25d87768a0f17e46fa88ea89ff17fc3d244fd84d607ec0ed837906aa16bc4d48a8516361d7c3388ace898f17fc32486c2895b1bd480e43f787ee0f0a249d0e11eca1b0a239d01d1dd911c613e82b888cb0b7410a4443861a1c7418543f78b3e0e9a1dac1db06fa2b6a1d3c5d71e0a09221d0c2f103bf077c362439b8a0e1eba1a8c129024e24a2164c2c9118a040447042c981fa03fc5194097812e2702161c63509fd05fe0bf87be843702444f9412183c2004204bc021012e04843c983830ace2a4c35384c70436154c1b2857914d21be436b8a4309fa2a8210dc5550706159c26387930a5e23cc10d8a43101611941cd421b8aaa119416b421786fe29520acc2f7067e0e1a090c21702b20b0c79385790dae38fc3118553043614bc01089d10aaa1434297882302421c5c04681b901f23bfc04a8a008587056410b8e3f0c46154c10d80970f220e0c0108aa9037a025423985550da5085e1ce809682b33f6404bc021012e056416182c90aa60d942bc8a930d4e29a437c86d7042e28a427e8a5e8593025c0ac8a76858740ec0acc3b5033205620bfc8371d850566010809702fe14bc0ac82c321120b2423886bd0c6215542b483f7108e18ac1d342c9a1121af445685550a5e11cc2b483a10ab10b0e2978ac50c4e17f42aa84430a3d056604b817f076a14bc25b855502b2)) (q (ReplayFast.packedGroup 6 0x2b408b8173007e34c4655806f20d105ce0b9897b113e25f40be897882e70bdc4cc88a312a6266c0b9899c88c311842f4c5450345118671f8e9f0352171423085710d71118671f84610bd206a22fec5f90bfe17143468bb50dde0c8431045c58b8a068a2fbc4c91f0517162e286a50bd31d7481745c589ee13ec2f384f11b0e385c2e2868d0af240bc08b86a9178217a44099069015a01e46408d2f01c234ca2f4c4f709f61714346902f21c2179c2f445c58b8a17dc35485a11b0e09b22fbc5e709e213ec5e084f70d86192c87085ed936a17a603c80768bcf15c40d145c99c7e44dc81781a88b8b1bdc43d45c389e227422d8c6f7205d16be27483ac8b1b02b431945819ff2408a148c27d06ee0a422b3c3530c35156603090268aaf131c3d28b108aa7365c0c58df686f7022419d434586f60d12090c3650df2088456481208a9f099c77d454b8eba1ae218dc31b0a5f14bc4ef43519e260f1a168c2d106a2293a29ec94b0f022522299c8f50dc623b2288c5830a2114c65878b068a5f1dc418d89c70dca26020f7c7931fdd07a60f481ee8a5b1dac14a42cb85961e0c46041bb92fe03f40dd45298d261a2468e451b8d221a7c6f4450b9cca39ac1e98cec8a131dec77687310ca511c61b0905c889f398457e4447849a0a5221dc3f31eed0a9e153875e883719544b8435b86b611c2200c2b904fa0c2a1f1c4bd0cb50e7e4c080fd115d08661eb8b7880ef08641f18077089d0e0e6568cb107b632ca19ac713132d0cc67348e750836354218bc39f21950b461a88125126d0afe4cd82f313150a9e17d82f31325098e15886b10615087e2d8882c84330f8c10c83dd079e341210cccfb07ae3a0a0fdc57f21f907c617c90ac83cf20bc76141bb92fe0404474416f8a8a05ba0d8c78b14cd06ae2f589ac832b385c3fe4167833e38aa0b2c31703e104ee1ba80b70a5e237a039cf070355017e2c089130c5224ea028c62d127101060938129125500be24086c2803300641918379072a006400b8623066a0594191837904320e0c09d81e703f644c410780a31c663d2401782bf00ba017c030804110fe25540d882a700a22dbc5b98b7d032a1f943fa82630cfe1a5c7c48b8480a30a9c7a4808d002e188c028843b00e61b0c00b86230a360c8c3bf8113028e2eac0018ba28227188c28d83230efe2bdc0018b0280e7173410f4051802e188c294851b088e014420086aa80a3005c31185290a36111c231852505a205840b190f108fa014407f88a500de42aa028c98d120e26ac0378050808344c405180170c460cd4191820f02ca058429282191ed638b40dd811305a2163401f801716de2dcc5c28ad50d2e0104039413b82ce058c062801902c2444c58b401984ca09a48248edb045e099400c83790a1204ec1918161066201742ac853d0c3e1ccc37e8b3882773d0c0b181650276142c19181610662430a285c16102c624444b188b31626265a284c01904ca0c8c0b083311db6156427490f0803309a4132822f0662059c0b183790032412476282e0803309a413290f1209209a4128801902c6059409d850b136a24444cb806f1a4900661348265046e058476d87df00c2015488985090a161a2400c450b82c625fc4c8890b05e21972284cba915fe052c60c40198ae2006434185c4803313ec29486230032142c1fd85091825142e2038ef50b5d14260a58ba289a3262c4db890509a226f227cc3350646005c311910c89e70ccc00082b089db067c0d144eb86aa09ac5d844d98b4e16b436144c39d4a358420d8e8e863f0c7c56844b786fa1cb42fe40218042263a23dc02112d511de0108a9082d70d340b542d780ca015c203412d817e04b214ac29505ad11ae47c878511ed105e3118649002e012a0efc2f903bd0fb63d284c3049507b61f685e70e8242b204ac1ed1136025445341ed812243b20f5c5450b8507a612881e903d607b469d43a18742248436f892287431b843bc439d810602aa1bdc02112b50db666e8e4b01ba35021abc0d71b2d0d16010899e867f337472383dd1c950ce633b80d901c2326a18dc31b13921b844be431b8dbe1b8c4c142ef952e083216cc6a511d509fe13f8a4685af2afc53c878915750b564f182af8f0a269a14ac2950f0a1e5214ac9db0f1e26920eec3c30ba2077211cc55302c215e471f8ff70aea08e213fc785148908e67bd901c837b1e244a341af82b60d2c3b4827b0636060a0d1c02113ad05660ed835b05b21f84106410384c22772072d0f305cd02ee11c8a7c812f029426c86570211012e0ed837d14fa1e9413381db06fa29f41b581cb041637d410740478176247a010c021130a025c023804a812f040c0cc8911009611ec0ac80e5012e194408185790dae068c29681010672155c0d782d5132e27444b9830109e619044da811f1efd068e0ac841701c9012e02589dc820705640818097049a258a081c15906b2025c2a7877b0dae1df431180e5211217a402588b3139624447f686eb0d5e1f0c3da897313a2040c3fc88470b92142c276834508f626420acc04b10c103963a3804b80961c5c81d87870097012c54a405181720394710404b855e012c134815900a20d5c0cc8fcb1396068c4884159952a0144025826903320d5c0ac89d122520abc7e584eb136a11dc38a827e82b301440cc837a80a322cc81087b5108e) (q (ReplayFast.packedGroup 6 0x11bc4ab825d13350cfe19f912307ba0f5c72844258af238fc1b2856b0ed612fc212857510a5113e4da84cb061a01e428544458bbe174c03b441d8a1626d21dbc41d172104b64da812d1c52199a10fceb3043e0eba1b3c3b713690d460ed8649082e02fc30b4199833227ec1a242c387023c4c1a883f7057630aa144c4d90765070e331803f06363762045c08b0283158c0d1408b858604d40e184450c9e191c325808b136a11fc14481a30702066c88981410796065c05985190da601dc359830b054e113a144c38102c6161c0d184f5217e066c0a0857d032e20f411485191f8a0c2c15382b700120d9c144831b183a0cea0fdc64703f618ea24ac57d0795070e0e182c3011626d423f83810346158c24d8495032e156432c86b8892b0e040a080650fbe409c2a741c3892a09a416181c3011626d423f84970937066c0d144978e660a9c18589d107022fdc0a081a90ac6065c28c8237092e18bc24d84d599d637ec0a38dd2893713342298dfe892f39c473d84531cfd125616181c3011626d423f83810346158c0ce819b06160a9c5fb8141032e02cc28c844f889e10ae399842b0362097438f895e889f154c81c8dc883871ccc0d1826703b60e6c05181c300ea022c4da8563109e13d408d8663050d0e6e1c087df1de10b0e04589b504e713bc0d141fb961e125a0a0cac70282029a045c1fb0115086667f8e8b01c239520c9c6c501fa09ca045c08b03460674153408ba01e022a097cd5301be39ea045c12f0586022c0c981a303360e6c10c844e873703041e6839a843303041e6849501c2118460882190736142a24ac0c1079a2ba467680df190a08642858f210d79086605f80c1079a0e040b1803520c238d40088aeb0932125424d82190b4e2622230c0e101b63532215ce7b01c233d2161c4610aca0f3404584d5057615fc0608f2104d20c2c1538079046e099c0b181a3090213a435c84d30c9642fc16185c1085606cc15b831b18391356230856504d20c2c15383cd00f2022c0d184810a160864274818b0d66169c1d880cd006a1374273446184d20f3403c808b01820f1418582a7079a068c2a184810a16086428086b309761ddc169c2d513c1086626a821905a639aa045c08b08c206741e6850288c30a9c04583cd0b620fdc1e680790616118424085028b63022c1e6838104ce01e4153830b079a01bc64d85030ac612040cd819719da2b1c0a080a70b29022e0458269054e0f34045807904d20c2c0d1848108d201bc676459581ae034c642450b8a163e5467483d71cc5152e06c80df1a51118619c844e867f338467183cf19bd022e04581fb861604d60ce81a28117022c097c4810345022e1c08e311de2076c190832f079a01e4097813501160e9c0d1819d03f620ec19f41fb976a118403b862709d207ea230c5c12259113e7258cdd07ae392219fc633067200d419f443985fe44b2210c4d90761101e032902687ff0cc46a484191a9901de203807681771b3405d4383873226d20b8c35d02e10b4e1f083d71cd907c607e81f0858f024c7db4279a01a40d20bec64f005d05ce6db82790e7d05161e185870b0a03ca01ec3ab21c216c2019c1a3006600f43b08014807b00cc01e81a31c2e0c12096c383025a37741f08dde825b0f7c1ee8de481e70f14005800d0db900ce0d18571025a068c6c38e1709f613dc03c8033033a066c07981450c4605f40b981170c42204c161c06f0d7905f60d180330336361c09680ad01e613ec70b84f7022e051422786230a8a067403c85c50bf21d743ab86b3203a1dec143832107fe43040b9836c828b068c2e2854b205d04b62e2864b0bfa1ae2079c1a309ee13ec2e280f28067068c27b84fb0066110416381a081e70eac8708d89205d00ce01e867f034613c409f84fb00f2361c70b85c50ed61cec079886b034205841b285790066413c3ae85b70d8209b40be8145044e26d4096806f00da336c35e8d0b198a16542c0417d80f218bc4da812d88de01bc15f86bc81e700f40d184f709e2361c70b9133033e04fc0568117138200fc07981218242240409489088243049c51c40f3884236fa072c6b501c900f6230864b0c9a03cc2e286450c72205c0d182c3209e17e409681b9221204842bc819f007a13c43b08571027a05f2096c2c308c2193407986450c72068c82785f90242067c01e88170b8a04b427885711f8205f636082e7039609b2096c46101e619142bc86ef10ad03ce23086450c72068c169864b0c9a00f427b8817058604b47c284fb09e2438403c817d21160e2c2b880f300ef01dc4da40f3a0960b9c171806501e604f2096c03d025a09a40d0412d807a04b2169c03d08c218e4326864b18d604b684581a0807b068c27b854508c2191431c88170c9a192c16185c503360dfc08b80ad007a180c2fc8c6b1eca4074227875d0ec60a1c81987230ef62d5c19083fe807b118432581a303360b0c27b8117033a19342e2803d218209b4360866d087201e401f80ad1b9a34bc6e5861b195100f631481a30b8a00f42b886c0807b1184161864d1cc2068c325819b015a13dc08b837f0ac615143228639102e171427d90f300f2438401e812d05a608bc0cb412d86420dfc35a812d049d18a60d184610c9619340cd82c309ee067427d817d8c4605f2310c0ad1a6232ac6eb8dd10c370f7c834417d80f2) (ReplayFast.packedGroup 6 0x15c467c407580420a9c1c28413130e0bc428f89a500f2094424084f102fa193c112831f13a2210409482c1111e01d409f42c199763324160875d0eae1dcc69042f185e6261c178897686eb0d0c36084d90f490c7e0d1839b04a218cc1ba83ef0d821b0c27d84f104560c7a1f7c25106ea1d8c2828338877713ec0d1439b84a20354319826b04d2076c1cd8375034606840ba847f07760c1419c8149033a13c409f43bb84a20dd428f85e2873709441c0839b072305040cb419d884a331206ac1a301aa13ec20940d5882609440358375033a035407084ef027e04846be437586160a9c19c43719a020f3c684434b9d1a3a5c1e98d128433094410c833501c20f4c74a43359a0e0f3c688432b895a05ba174c2e90d810c7e5e0807685d31b0c0be8bc121c201da166c57700ed00b6014802d063d0a960f081db014d09ee368872e84d725b42ab418383062952134c26904be09844a9426987ea26820fbc33513c107d601a807683cb064435f41d99e020eea0dfc1751e6d06be00283b0833f11dc3c789bb0f0a361c54c41859a323a8c1eb8e9a83071c4c55d412b8abe123c0958367099e060a0b3caab14de299a0adc4f709f637ba0a7c38d17cd038e26c8ed4808f06140d18047090612042778079033a09a420980c908d2327a023c9d109da16dc0d1819d04a2049c37687d10f66011c09f839107260e2c0a7808d02ce038c5a18d770826053427a8d67006207d428a414f84d2120c0d1819d0b6e27440938047027e1204135815b1afa348c06e8c950b8e01e40fb8ac107e60ff42028d731af635e40138d7e808f120c89989d10b6e1bb43e687b509da011c1358269033e053c8898291035d053e0cf8483226627442db86ed0f9e1ef43e687b5024e13b402381a3090206741358269019235f469180dd029e325407c85c7037d067e241913313a216dc37687cd0f6a13b402381a30902067413582690992067c446879d1616076429381e509c606ba0ecc483034612042768047226609ac09d8ef307c606fe2b381af913e253c4138982833f132488982a4830b068c0ce82691fa505ae09f84c91f820fba09dc5c1200a184477940478726068c0ce8269019216dc0b589d1008e04ec0d1826b04d206144b7895f0d6e067c457418584d2120c0d1819d1fa644cc023813b0516120437082f91b3e369423484f50cc505ae023813b0516120c0d1819d226609a4274819f0cc6045c27780c900f206143708fd302d506160d1848309de01e40ce8269226604ec0cf80c9051613a408b86630b6e14bc05c816b994a35bc0a68da482b7068c0ce85b0808f120c0d1819d2266243c14584ed0276120c13581a3090242dc0ce913304d20324023815b13a213a4331811709de01e42098c97194a0a4c649415b82b61bb209dc1a3033e09a424191330346067409d890f143a09ac2419133034604ec27889d111be056e3e687b5116203f40b5896082770614166815b03b2068c0ce813b12020dc413d87c7034606740cf8892830b0b340ad81d9034613c409d89d1016e1adc0d7819f1141056e0d184f10276056c4e8855d034609a44b282e9033e22720adc1a3033a09a447e413b83460674134813b11fa0b340d1819f0276056c29f8fa70f7e3ae427889d10aba067413481271fa606120adc269117904ee0d1830106ee0b341a58769090613c44e8848104d209440ec85b702b60dd405b832b02761f343e88e370cca1e643f8845b0d7206fc3018751111a01e42098bee8b6f068c0ce8910859b068c27889d1033a09ac134819f113627a447d853f059916c613480c88907068c0ce826b138213b431880ad04d203247e981a3090631fc8a884671a55120e7e980c90c6202b42338d2b0906104a2d4c07908de32220b3c26b04d2059a2cac3c900ed1606337850a8aeb175c88a4573897601da2b2c6c90c6906ae4e781ab13990d8e2a9890c84eb0d8c2dc8274889b184c22641c183822a022a9c5531215155e4d0825b12cd0f361e685f087470f341d143bb879a0eea1efc3df136911be23789b488d311a44da447988f226d21eec3dd13690f6e1ed89b487b30f644da43d787ae26d21eac3d513690f4e1e989b487a30f444da43cf879e26d21f0c3e11369154e2f589b48417099c105443984fa10e2294c5bf0b010a4617e829084ab099c2ab413b84aa04ea0d7c373035d105e1338416804f0f5401342538bd2094a279c32509e505be0b781a28a3f385c0d1450f86fa147a105c37d0415021e043850e8a172c3c44542f385ee0bcc4ba450389921c3a26eceed0ff61dda25fc05d1ded125e2d48b3488c3076c1aa83790675033e23084970d0636c468a80cf1ab9125e68b8db3019e357a230c5290d121a4c6da80cf1ac5017e2b9852a80a3017c02843578116068219cc3390cee0d5c66e442581b232521b6c36d08c243ba1a1c07703221b0211ccf3b0b2a3614694406f8a8a1e842b583650af21d74212806f07e21744302870d04720d0a23fcca919620364649434387e217444298ac9078d01be2bc875d0336067c2b8806f09de10141a18399934e27743c789e0868738fc32686b30c7217ec3868343061a132c4e889a7067e393c724836d099a3cc4884813d1bed0cfe12e896280df10942bd85790eba38fc0cf8571136a183403c864d0d660cfc0378cf913820e644e5433f867e))))) (q (q (q (ReplayFast.packedGroup 6 0x19a2121ce651cd60f4c676421999c60f4c72b41fd88020c320fdccb307aa32ba0f8c1fb03e20f741ed8cee83f7399467683df1ce507c667483e11ccd079670683dd1c0d077e093855d03e203f417c829f03be0c543dd873d20c9070e7b38ff305c506f60de894a835b0f4c704413b82763a5468883d31d1506a61ed83df1a21069e28880cc833314cc467418386f614aa0b9cf0f056e42fc30540458b0e15fc02284dc82b33fdc7f8413b82763a141eb8cfe82770f7419a412f8596045c5158dd88257060c553410383ee274207ac331076e0ffa063c8ed01fa02fe51e80ff119d02d60ae880f093d028e2098152814339cc73283d11cd5023e3649050810b076c1be8ebd095501fe132837903b60d542148b1b00324284766820d05423592015c31d2165009622984551b45008e19f89a68043269c12e89630042058c0088251004a3af40118102804b068c010819b04c200ac01288ad12fe0bdc03f817313b501fe3b885e2804b066c45989851b0e278c64c87c310661ba42e1802480470dfc192876d004500ae4d3825d12c600ac0d181031b0e278a015c77101ea00ac27b89ca80eb045c0e1402b804a0abc4d140258f0a2782011c351082900864d3801f84b225ca009c7db009500460d18571034601d40088023003e433427d8012803f01d400f801100aa01d427d802313a20a9c010402389de01d2008c07509de01d4008801f89f60c2a008c075002213ec4e882a7003d008639981f71b4e036473d401f8e6607dc73d4013854e0c2c4e8873303ee04ba008c1a3002213d403a401180220944231801306d900460088013804201d2008c01308c60c7c0708075004a13ec27789d1002201740308cbf19d613343998cf480230094231801f063e01fc0088023018d009655683448047118c18f807509f604ac2238268803f028c0508345218209a400f8356802701d40098021804213ec153401f89f601d2009c0750046037c20283fd07e600942a58d491a96353c444805508a2164c009802b1a7634c400f885f1dd61f5c1d1810109c900961f983fd080a036471990cd1b3636746d081bf0b7a1a842c98d6b004a2ee41e6402381c2118c03a8251063e0db47ff8cab010a0fec1f282dd159a33bc6758ccd19e2008c00f8f2f011d02160708463063e09441b68fff195601d46748025010a33bc03b86a10b263ba466a85bf079a128442f84191dd61f5c67883a30c2204040d68ccc810b0384128846306da0c7c40e807503460fc4675807f09f613bc2b5856d13a21f7c65f84cd19ea173c56e873508223e2a03ac25100f201d40428413016a0c7c05f813b06da33b421e8ce907b60f3c67789b119d504ee09d846f033104ee09d830b060a147c042841300ea266c0ac83410772229a0ccc079016a021405f825113960c2c182851f08260e0c67c84930bc5056605f89ca82770c140d180bf00f202d418f808508260d740cd887708d233e43ef8cc502760e0c4c68125120d04ee4828125131502fe0d18079016a0c7c042841300ea094427b830b06da33b423c846f137613a405f8ce9068620c41e78cea817f136488740b58ae21214042c07500f20944042847b068a076c0d381a90332122c05a408580ea01e41288543010a09a413581db017e1834296830b0ae20e6c05a836d014606840b18563058629ac03b843320c229243f640bf8ae20214134826b03b601d403c8251073602d40d080bf0702030416181590146076c31581e5027505661b681590609079630e8f591db104ee03b84f7076102d60fe80a506d9021603c825109020c7c0428191016a13c452b40b580f2120418f808500c2094405a90c100ea0c2c1b6812b80fe022c0624085816a01e4240831f0a8601d412881e50c46191c3258017010a0c2c215836d0ac208ac21a861103f6161c27487050a32086415b831a810b13dc27889d104a201e405a90c109020c7c09d81e500ea02141b6822b02560d0a042c079063e1db41288623002e430403a83050ec61b0403b808504862b3456f90b10d160cf4140899d130e0af4451428184ba272c36d82bd12a10796240825103ca0c2c3b186c283cb02d4860807909020c7c03a825106da01fc0f2842b011615840d080a109d200bc87c8839018a12fc2e7860f0c15079612884810d8604ae03c8481063e02d4128807506da0794278813f1206274405984f70256104c0aa8cbe825709744ac812b12a1079657784f1218212040cd80c109ee146471a812d0eba0adc165825d0db603f44a740b584a201d403c8481016a0c141b680a50c9e1e6c20a831f03ca06842b1841319da33ac57383d5079e33bc674868121f102d6240825102fa08942e680b50c160c2c14e40b584a21204112817d0b9a01e418f84c705020acc87a80b4856713c44e8841300f2120418f8075111e0acc094898685671d8c65f428184b243d44b980b58486160203ac2bf058201d403c8021057e0b04240831f054e0bc4176825121820acc09d858305022ce4191856b016904ee32184ff06e902d624080b50a42103409d85f90bfe1d5c36a858a8277149c2908481068606cc01740b58a8604ec05a42b38eba1bc41ba40b5856e0acc28c832501690b0613582a7004213c44e8841300f209441fb846906ce15c468142bf857e11bc2098385054e0bc401082ed00f213dc87f899d0706) (ReplayFast.packedGroup 6 0x68c0ed8571068a13ec12a812d04d2053457a408583462ba42b88c11010a15dc1eb8c0e810b068c27d829504ce105c39240418346074c2bf8571088a0ebc27a83b2806f01042768037018a0d8400d81db010a0df40e58449152e03b413380cb052902160d1804109da066c06283610036076c0b081d30b0e05ec11390bb041101060d184ed006e066c1b0816106660cb485d80a4806f068c2a38361018a3b2c034801b03b600dc27d80f30ec6010201bc1a3003613b407282f103960df40cd8069018a3f042a383611d96076c27b84fb01e600dc199833f05c900de0d1801b00d215dc1be854706c2031476581db02c20214224809f006e03b410a857120fe01da072c1a30a8e0d840628ecb00d2006c0ed84f709f603cc2bb80ef01ca074c2b8844481df303c57483d3181903960d1837d0a8e0d840628ecb0036076c0b08449010a2a5c0768037042a15c483f81f0818b068c0628ac909da006c033800d01de147427a80e481df068c06284f7159103160d184ed00360724178830500b2018c033836103b6153426a85710c5e031427d834507ae0f3c67440c58346006c03184ed03920c1402c854d0ae218bc178806709aa001407780c507aa0f5c7e68cee818b068c077801b00b2153427681c9033615c427a857b018903be0d1801b00b2153427681c9033615c40338161089e01dc03780c5818a0552034c1a3003613b41b0854700d2214c2a6847101de13bc27885710b5e113a077cee900ce1232034c1a300d213a45644069834601a400d84ed06c2058454b80ed04ce08b427881a3014a2c2414281cb09d2046401b8275052903b61b081db067a043439c40a583b61c4419d8001033d01a600d84ed06c20584004800d093203bc08380ed014a074c1be812b0e5201a20cfcad3052904ae0d182e509e20c32052c1a30ac217742ef84e680d3076c0e9837d14fa0214298852d0c92099c20a40418ae20b3200dc1a30ae2068c0348041003613b41b081db033604ac052883b060e06c42a6815501d607ac2748663082633b46748cab19e611bc2548a2b033e2a8a0f5c1a30a9a066c09f862f03d611bc168415583460c1c41d84ef13a204fc0f58129024e05540578785125d07ae65f82c11bed06c60d1801b09da0294183883b025601a40cd90bb06d9029609581b103d6076c1b080a50413083401b833c83d7068c0ed81b101e613dc564819b003613c409f84ed13a213ec095806900820d8410480770eae1d740f5850710320a1c1774209834638a41e482e907d242ec76641b18346066c00d84f1027e13b44e884fb09ee04ac03480410a9a06c43b182e903d706f41348413024e33120d8c1a309e204fc3178195834613ec234412b89da099c02085e281e7068c27d84f706c20d1401c80a514590316133829480d3068c03c804109f613b4169405d9c0a38241e88e0c8083006c02e80690082025e0d184ef00f101060d1821309da0c1c41d83611b0e066c4e8804100f201c427a8ac90dce214a020c733027e025c7008e4f02aa09840204097827e06c409581cf04c237da034c4ed00ba025c03481a302c2031427a857b00de0abc0d140c583460314072c571089d01a60d1806900ba0d842a380e509ea3fdc3bd40e5834613b403484ef00ba006c03d83071076039408180111c9d0396276806900ba006c1f583071076076c71f80cb041208cc11c40698346006c276805d060e20ec04b8d87018a0394034833481cb068c06283071076361c2e88334818b068c1b0857b0972087a02ec3bb034601740f58585012e3c9c3b5854702c213c42b580f280bb068c04b8f270af636dc6c384fb0eba121c2f6401b8346076c0cd837d018a025c00d8f2703d615ec02e82132142093c2e685d7055d01760d1801b018a07ac3938f271c7e0ed41be836103b6151c0ca8ae310a60824122805d01c9006e0d180c5076a0df40b081db0e2213b41b0819b041e0cc44298a9700ba095c104801a8663068c1be816103b6031410783b51b0e0d842a383310ad2093c34384e90a110cc610780c509da132c18681db06fa0cc40d184a70ae2152427a81f08663068c1b0854702c21422107c1a3018a0df41b081db0a8e05841078471021a1422107c1a3018a361c276830d05ce181c0ed837d06c2151c10788890b6a093a107c1a306c2151c0b085711b2a032c28485db0ae503160d1837d06c2076c0cd833110a602641a1836b04ce105c16c8245041e38cc0628e2d00c20aba1a1c4ed06860a520dec1bd12650d160d184f709f611921a1c1a306c205840ed837d14fa0d0c2b88254868713b42f14341848e1564122433f834615c43ab84fb0b290cc60b081db06fa0d8453e84ed067e0cc42f1433f834613b40cd90ba867b076c6c18ecc866b121c0f8433186d61e9432487d4863f184457786c2862b1b040ab807685ef0f3c66142f39996036406f8d810e3634e2171c413191100b6016846085bb14f44a342c180d6036c0708b2f1a6906760ce8cbc857f104c1d242bd9ea21c1c36142b386be0a7a157c57100ed0a8627e8766853f1514239429d83b62bac122428180c201da0ebc1d70765060e2a084f5097a12bc25d90e6816b15dc05a405f8306017a138cd411c96034c6cb40f381e6161c1e1426b8a863b9a134c47908de26ea12ec41304e1086610c8e5284b334346888d0f0ee6)) (q (ReplayFast.packedGroup 6 0x218c163804109ae058427c81a1008e104c089404186660c9415c8309051e09fc0ea84ed082601020eac309054e28ac60e41ab826a0b4a061c0032082032c01a83b10b063e6c21e8879024604fc2808163026a418430f8333064a030c3b241a78ed60b4a087c2c103d503de7b7900100ed030e1318304813f027c57c83db15d9027e1f083dd1851000e08680a500f2000c2f3810f026a030c03b80f707260e2c04f813b030719ec09f82831d21027e00180c30bce043403c810f01ee0e4c0f88047014a04d4095814b0356027a07bc0a5021a01e42f38003018601dc087813502560c1c07b413b84aa07941ef83e11c0903de03b81d50826274412a8413024e06ac68584791215030e08785e70006043403c812b014a183402380c301ee00541ac8ff1072a069c2e8837702060aba07bc0c30256043405285e7000601e407b860b019a1744157841d0e8a278207bc0790b461694163904d083a04ec3a582688187043405285e7000601e407b87c10b461694163904d02761dcc2f3812b01861cf455f40f7821e04ac08685e7000601e4052860b20ae033422282af01ee127c081412d85ee330207bc5e7021e04ac086860d008e182c2e6807920ae000c06682af0b0e13b405280f70306071415e813b0e7a077c11280a904f204b20efc079222612cc096c39f0259071689981c50159060e08680a50256043c1c4860b0bce000c06684130c1a011c2e686bf09da04d407b818303de44cc0e28331137225ec45389bd120a0d240ef4183861201e42e684450c1a011c0c1850305d60cbc4218ea91639060e00a84450bea314424880c90c65043e09583430306179c001810d00f204ac052810f0aee111420e8ff10c1604ec3e085a30e960b1c134c77313bd043e095810d0306179c0018079014a09a420e84cb054e09f4087833d0341043e095810d0c1a179c4f28969021e0d747f882b10b9a3e8c30886be867b0dfc0d38f4284d304340c180a52099060e08685e7025601e4001833d04c1030e001810d00f204ac0528077034e0aba001c10d00f2179c20980c30006027e2348d0a800704340528079097a060c2f381350196030c1a2809f07260d2c20984bb002a12bc095826908d22bd46888af30366000a134c2691d663444001c003058d0d2e1d484c904d218ba04fc10d00f2060c2f380cb026a030c1a280a5082604ac04f83a9006a1324134834b0356331204fc10d00f2060c2f380cb026a030c1a2841309da12ec00a812b013e08ac163811306ae0d4457c4357895e03dc29586811f7d0d460018b04813f043403c81830bce032c09a80c3068a029420984bb002a2744095876f01b62c5c1a581ab00060d8c16386ed0f9e3acc3de809f01460c94176832d07290d2e6858ce501be322a1a2c10d008e1b0c26c86c10c4608ac00b863321420ebc04f876d0f4a0322061c183026a032c2f384bb002a043403c812b0c1a169c83e80470b0a17342e986bf045618cc1a283a9018618f433043458c46005c7e6809f066e3aa4064433f808e1b02103c3d707b238320c1c5e70976043403c812b01ee060c19f880b0a1a1724346877b061a132c103836c805f09b401741838256060c1a1c30d067b202c16943318c6216a20c1c10d0256060c19880a509760cf42e4833f82560b4a19ec079099608ac20982390b3e0cd66768ceb07aa33ba198c0a5097a12ec0868079025618342d3860b019a16142e685d306623cb47e68035066a060c26582d30b921acc1b64335861a0c2c0fe880b21ba434c1ad86b50cc2132435f908504d90cc6095810d0c1a12ec177c68d05a5028617780a0860f2f0436042cd859a08620d5c1ab024e0d8a07ac0f513f90bc61968517053d090e18684cb04850bbe17783cf07b639b2177ce6707aa398a174c5e90f410b3616683cf07ba3382166ccdf07ae3942163c5e708d2104c68641af878a0f0c2bf81ae85830b041ea83db1bb50b066f183cf1bbd07ee0fd8cb0856701e4042c2b30bce021468483e11d2d0ace74e80791a360f5c2f38ea4855f0d2c1b883dd07ae3a1a14fc30d0caa0c2a14ec0f701ca10f214ac5e91ee10a1e782829c84eb149429184b101f509ae6ef83e119590986265830d03e107ae0f58de484af0f547034255998a33041ed8cc6835334640d48cfe83d737841e88ddc8107029c056808303d50706163882110523ae43e481c0845b119c23689ba81b708b412a8d5901b6344212ac0e101be323a116cd451cba037467342278b3a14a210fd0bf218d068e15981a2842b0a7c0d1421384d6068a107ceef0345060e0c181a282b7056c0d1406f80de068a104cef3034507ae80281a282fb05f40d1403d807a068a017c02f0345074e43b81a283971a2c0d14015802a068a0d8c8530345067e2d081a28337361c0d1417b9fa2068a0aac561034504ae27b81a2821b13d40d1410789e2068a07bc541034503ce23e81a281df15b40d140ed8a8e068a072c5430345032e2b581a2818b136c7f98248814b13a40d1409f8db237ba04cc099013e344c1ed8d1a813f0f7c1ee8ea481333a3c68083e11d1902161ea83d91a2501a607a82c880831dac3318af9160a2b5c3a48043148900de36085e28037068c2a3816103b60d84276801b00d20314765803710a615342388099152e01041be8a7d03960a0c1da85310676148c07b80850996) (q (ReplayFast.packedGroup 6 0x10e01b8761007215e40f7851f0bce1d8c1dd81070256010c026843b018e043a026c04d018e060a026c06b07ba031c1354043806e00e43b081ef0bce1d8c1dd804300d6017403b90010275010e01c80370ec215e40f7851f0bce1d8c1dd812b026206a467c8cb10952010c51f40398bce00dc3b183bb020e04ac039803900da37bc21d80cb010a27440ca84131a160134800859f1a1e04ec0cb86890252085a042c039020e10ec03983bb020e00e4095806d1bde021409685e7006e1d8c05a813a810b179c01b87630776041c18080f713a201e40e7813a80db0eec0838005078900e603981310bce0eec01b876300ee04ac6f7803903be3ccc0618acd02461d6c1598761020e032c058806d02c604d4050816703aa43743a6809f0826004400e8325010a3ce4670406d8bce0eec01b876300ee00e40ef812b020e132403680b506060c040e7831280db06f403640b1801211c43678f14814306ec05f8789059501ce098810700e6079204fc10702561d343584049891e03fc0b68539009101ce083843b032a0eec16385e7006e1d843b1812b016201cc2098d0b035233e4349877313760e0c54f4073877600dc3ad85e70ec6026416381070aee1d84095844b00e640041e2813b037e017468581a919b60964687858f089901760a38de507be377201bc5e7077601e408383bb006e41340bb403783ba0eec083812b006e01dc0f8857713a2400409d81490296049c09481ad078a31c479b849b05ce24c201bc03703ba0eec083843b003a017201bc1070876041c1dd81dd013e00dc09580a10292043c0d7851f0202016479b81bf09362744104844b024e102448380b50252049c0508149023e1cec33f815b125e0d9c2ad84690ed214dc7408e93186e390c113815e82030eec0ee80a102924354087409f81de027c1dd810703d604ac080816302820512080c12d02020eec08381eb18e215dc1738120816b02d40b3409f8776179c0f5812d020e04040ee904d087607c404f814b15e904b60f583bb200104061dd810703d60774096843b0bce04ea02ec05d020206ac70141ef8256147c2bc811683d70eec03c810703cb27442f383bb082611a41b38d0283bb0eec03c83bb0162041c0bbc17713a101b60368cc2837b081c70583e11c1106be56490d4816b049c0de40b1820e04ac1dd81ae806f0eec083812b006e06bc0ee81310162179c1dd80b50275077601b812d820e0eec82640b5826202c42f383bb025602d400a851f0eba07c40a4814b025a06b63178183995a0f6c659412d89da045a05ac135020e27440e783bb020e00dc09580b503b900de09880b1026a179c08383bb025600dc03b8757055e27440c1812d039e13b42f2412d825a38140d68cc4825b04b41eb83dd1c05060e20e862f030607940a6812c8307052c0c14037826202c42f383bb006e411c234862e83cb36f41eb8ca6806f0eec0958123026202c42f380371efa13b408b8f9f06a62f320c1c4cd029232ba098c3bb00f104061ed83cf1c15031e23c81ba8163041c1dd80b1026a17da058c4ed0bce0eec083812b026a132409f80b106ee031c0c180770eba069409a810709da04ac26480b10bce0eec01f841308d232c2063c10709920eec09590f9026102fe05f828b0202031a0d5c25700b905de1b3841308d2179c681415b88b60b9a09cc0c9021304241aa8379003209940ed8b1b0b9a04e47b582d91e0d04e60ed826506f225542518b470805042606490a10ea600061aa826503b6083400081090c460de455a84a281cb045c7e9803f063635ba039c0e50bae01ca01bc03703bd04c62f3801c81370cd404d8e6b07c239b204dc3d907ae39ca01bc0370c5e051c0a683d71bf50216266806d998e0f54662403783be0cd43178149198e0f54661401d800603dc00e803709da110408382d2806f03dc431801d09c2000c0208139026200dc0ef8137024606842b3803e806f363c1f1854900722d3c04d81aa803b104c07b886302b60b1c001804102ee00dc2ba81df0a021cec091808500da342c681859b0d2616f42f7885f0fae3de400e83350ec23442042c0f710c6056c1638003008205dc01b857503be1404091869903ca3414667858f010a341439d85ef10be1f5c7bc801d066a1d8468340859a0a16fc2dd8cd905be02120f2c0f710c6056c01b8575000601040bb81df0a02048c1ea8cd303ca0cd414681eb10f2202464580090d0e034c65041eb858e07542e481850ee6260a0f2c0f710c6000c0918cd302b60b1c0208177006e15d40ef85010ec20bfc2e481850ee60a4c523415b81ee218c001804102ee00dc2ba81df019603bc28090e102b616b421886150992205c0b1849b03ca0bfc01f41e58eca166407d41ab9bde084a0bbc12307c615241ae84390a0100de00180f72002010443181230a0206ac1d688091bde00dc1f1854902ee10e201bc6b90b9207540f284ed0a9a09dc01b41e5807e077e20981fa83ab0bfc15b41ab81ee218c8008009006a1a1c4e8841306ce321c68180d31939033e0018500808303dc4318003008204fc24d900107c604fc24d841303f6272c07f88b28083000c07b8863020e01040d58fe71bde0ec43ef81130c66011c76a80cf13b906ae09a818b02270c2c1538238818710c48704041800603dc091829d10f210f421990410456172406181070356) (ReplayFast.packedGroup 6 0x26c36190c10066013c39d816305a61dac2f4864b04e214ac0a68f25000e1e7202ec5e700860224026826d0d8600cc39d80290006126c04285870afe0c54169864b21d23e9402e40858bce010c044804d0109026e2f380430112013413686c10bb20212026c0330e76022404c4043805e17ec2028033009e1cec04480290936179c169819b007209b4186833903e60db2017c0330e76000c04480ef005e3d9402182ee805f179c07780cf00f200cc027873b011200bc0a2809b061a05dc014807900661cec2f38089028a362c00182b30e7a01347d28808805f00a40a0800301de033c019873b0112058c26982d3034e17a40cd8875036600ba077c0cf00f200cc027873b011200a42f380ef003a01dc0f8904b09be0536185837f053d03be019873b011203bc2e8860b05d20b4a077c0cf00f200cc027873b011200a42f3841d06160c341bf81371b163d5c32a872b0b9e068c169403381de00cc4f040ef806e0b4c044c135005300a40d0808901cb0884050c03705a5022601b80290192179c7e989c108ce022404cc19b05a50226860826d1b3100a601480c90bce09cc03c84691fa6104c64f4029806e3f4c044802913c1022602384ed006e000c04489d101ca06d409f80c90bce073c050809900d602dc4834099806e1ccc0678003019202846c0840518820d1c07f809881cb032433180e4811303bc27680470192179c0e28633008e067c31180170c8a0054899819b0ed6033c0778003019600dc27685e71e9a10146209029056a161c7fb849d047e14ac0a680891e49056e7078ccb01ba34e20abc5e7063e06c424b90a9166905362f4803309ba188c3b58047002a0d641c480171f021c2a0a4c1b103960c342f94127920e03fc44c40df93a2073c6df8db901be34b2090c55d024e03fc29c81ed061e04848a4874102fd02fe2e581d8816b3d740fc8aee804b009473580b51ced009601280bf1cdd04ae4f0878f134d00c6018912b014d015602a8280816f300c376404f80521d2c3a282ed02560bd417c8167008e02dc1ac8d69009d02de27680a5130a04d402381b506a624c452888d514b23bf41ca8537096a03fc50783690f7e1f0c05b8eb9106638540c4404f8bce13b405285e904e644cc00a81c51236052451188bf009e28820a4c19f0c8a00542f380390dea05242e785d100f20aba0a4c5e7067e17540ab82b2825704ac17a89968257059c09a891102ce13b4459802902ce277415682ed06ee0d641ca825104e6104c23c8b45155e1ec418787b5190602944e5402982ce00a43a5874505f213b44ee813513a222cc15689851222202c2ae812702b6272a090c8350ea900a63a7874b005205240a6819f002a04847d6812a829b1cec17d80cf022204340c290db0bb6179c3648c730d8205343ba85110e161ccc3b581831d2630f474c845702ea36aa0c1c5e70d9231cc360814d0eea144438587330ed6060c7508c4d08ba05d46d6418388aa114c0c141858af205bc08b82cb1bd5060e28887330ed6179c364814d18e61c2c3ba86c11b6631840bac6190fa61c74064414d8d92179c6398fad0d7100a63a78745029205343a58028829b066c2f382ed026a011c899835905ea13b41ca80ad06ee040410d8d5b1ac234e46a382d11922101423741498e961d140a482d5008e274417a82f909da04d40a681b513090536528893111aa049c2ae815a8293043406740298e7600a431b84ca80530bec39d81490052266a0a4c0cf022317ec01c84ca8053066c2f4876b0bce3aac7528029021a11ba014c501005238440a48ded0222130c0ba87e28053032c63380fb0052346c0a68ded20820444261402987fa130c014839c82ef1cb40b6c03905a5059e17d89a682bf0dfc2f087dc82b7079c3aa41218c2a04820a3c5250da90516153830b0135033e01b80ce8277133433984551b4d04e60e78dfa82630de41aa81cc81a30de406c80d11aae00a48668c7709da0a92096c24906fa091c19781e11d8a00ea095c5e7067d04a6270813e82473ebc09c9112824316ac2b2410f821e1a3c34e8e5e821f39643448e5a811f1724107808e820f066438487911199040609a813e81fb0ca410e40f78a9e092c81b8321015606c2063c211018d03d613f80fd08d5031e0f480f48187314485e872e817f115c6ce40b588a611746cf40b19aee367c057c46705a102860ce80d51fa635d204fcf4d0aa902666b38d6d0e8602ba042c26d056901ce338834e80db05040d0405d84da1632027c46f07062762026c185009a0f641ea8d10809b341c1f08e94808700dc0ac8637043d00f639985d50e5e1b4417040398656083a01bc5e7006e1d843ad87630776041c39d80390cfe07740f5857700f2026401e805d00da04b409d804307c20f7c0268e40808701740d48043058a01cc0278d0e80e70f6c67e804f8d8e16ec38c887d110a215478180f70276013c33581c680db0eec0838bc103d501762c9859103520f84745404d8b7617bc7c988108087336c1ed8cd6807b00dc3b181dd007a0eec03c841319f500f61dd810703d60f1408383bb006e1d8c0f5807900c200f41ee8ca11782115c68b403d806e1d8c2f383bb00f2342c1dd84128073179c01b87610ec60eec09580390ed617a4879851f0b9207bc2bc8323008600f401f8def000a00242d68f8d0186077c06583170365)))) (q (q (ReplayFast.packedGroup 6 0xe41868024801300147f085fb006e179c00480a1022218dc1868338801300dc169800f033600e40194005801e068400480cf006e01e401485e7001600140c5813706160a9c042841d0ce241f2002c00b00520e0401b8391001a001435982d3000600dc2e4820f02b1001603c85e70012001401b8029002219c483e80230599004603c85e7001200140018037001e00a435f82470b460cbc19080cd01360a7c20e85c11eca44b45da8074801b00a42f387eb0ba6090440f86be801700a41c085e7003a0e44005822f04821b02005c0090bce01e403b8037028a0074067800308361cb439582d3203a023a004c0cf000600dc03c80290bce3c1413784e1000e0e041c8814d083603040c882bb054e3c842bf81f10d720eac32582d2800f003c0d04005801e00a413381db0022003c0d0800d0012001c002802904ce000c2f3800b1e6a124c01a8bc2801700a413380790bce002a006c02904ce000c03c85e70842002e01082cc800b033c0aa800f0052002c0068005034240f4427401185860682007c0290bce0584076849b01ca003c03c802b0026099c0ed801b0fb603ac01b80cf00220a1c270802f064e0cb402683c10886182c0f840118052039400780790056004c13381db01d600dc00d87db08d2126c2f380770432182c06686710ba604b4008402f82aa0a1c26983a7065a00f2015c35d06ca003c23485e7006e000c18684cb0cc60c6c73c401381ca003c03c81610bce004c79881b1006e000c6c78ac90056033c01b80790052179c13784e100c218940894013801e01e4072849b0052179c01b8003019e074c0098faf005e3c1408e8f2104de138440a8ed101360c2c0f8402f801e039400181d3006e11a403c849b02c2179c121807715de42ec037821f03fa05ca009c00f01ca000c0e9803700f205842f381b1002600ae03b806f05a5004e00780cf006e01e407280290bce0f1c79084e100e609842bc84b70216041480f8088801f004c007803700560c34014830b00ca0efc1de862521b603ba009c03700560c2c186827d06ba00a40098267001e039424d80ed04e60f2c77c803b01ee19ea015c00f006e126c0158273005d00f678b852a805f00a41be8ff3005e3ec42038815038500be7f9802906fa106c7e185db04f500ae007803701ca126c2f382a704e601ec09489d103ee39ec0578e008027003c01480130056003c01b802900ca0efc03383bd018a059c1be803d083500ae007803701ca00a42f3830b06fa00ac030805b00ce0ef41a081db02ed00ae00780290027179c1398494801f00dc072849b01da0584014827300c6012c058800f00560c341ae8ecb005e3ebc0558071002500be1ae85e70afa03b40b889e5000e10bc0ba802f161d02ae01b802b061a0d740078157005209cc0318161016209f409980ed00963b2c2f3857d01ca126c7d78071169e104405581fd006a01dc06586011ef60fb2038c5e70afa40dc2178b0f01c600be3008076805700a42f3800f0afa00dc13980b100c6012c24d802b005e02cc26580c30f3e3ec426480710671030e01480630162126c01780b300360394076811905ca0a1410a80a08167126c0b0835d20f63f040b584f30add00ae01485e7001e15f401b82730162144486d827b161e00ac1ae83e7167100ae01b802904e6179c007857d21b615e413d872f0a2202c4031804b01ca058400d84cb036e030c35f86c300563f0c11d8a7d02f20fec063402b893603b40148fb1027a3f04260802b1e21003e01b82730162018c02580e5093600a42f382670166003c18684cb004a08c4017803d099204f40389109008500be213841a801f00a413380b100c6039424d80ed0bce0d74765800f005e046609e80f79f823c42017c27d005200ec0b6400f86ba0584288800f169e00bc0ff80ab1f5a07d2007c007001e1542059c03704e602c4031804b01ca126c0b080290bce42847a3838d045208bc7d88faf0836052428880b3061a0a6485882a313ca0aac0eb82f100ed02ce6038003023102c64e880e50936179c18582a7027e1ccc09c8003016202cc0fb84d108ce39ea058c13b016211546fe406382c200a42f3831d06520cb41be8443054e059c11982350049012e0018063009600dc07b82d300b2126c1c680e50052099c79885790372107c86288151c26021207bc0e5006e05842f382d300de15ec03b4063809609cc01b8063083e0b4a031c0e501da032c031849b1f62002c0b08029049e2054190833703c6017c208827501df15e4169404b805200dc13981670392039400580f70cde10442f3857d0006012c077841a809703940028175005200dc139816703920034005849b02c2179c7d8855505ae00ac300804b02ef3cc431941758bce0a220b3c9d109360c2c153813f0022073c6fb40f78052179c2be8005001609cc01b80e509361afc21f80f71e4a059c18582a7081e02141b681db0e6d059e0e48247065e078c17580ef819603ba07bcfb109921a9c7e080f681df03b40b085111f15026e01482ed1f860a9a044c2a703e102162f3830b054e009202ecc9f1a061174687404d80520bb470982a68087179c11c4033815a00dc2f3830d099608e2017c0ed02e100a62f380890086013413687e70d8219f402e85e700860224026826d0d82219c0148141000600bc1398f4d0b0e12742ea849b17ee) (ReplayFast.packedGroup 6 0x4c02b902b08a2159a00ec0371fee007200bc013012e027c01b8005003e00240098097000e0ddc23a80f10cc63fdc2f4876b09da067c1ac81170c4616ac2c5828505ca0bac1c9879700b201340e88017005a143c0258053085a008c087803f0a35007e0868078803b00dc33180f106b20a5200dc0150001004e09a8008801f11e402f400d809e002a002c025000a0ab400540058016013c002855f001e0dcc7ba8125001a1f3c3de80a30026093400f401380262702007c00502d2060400d800f0342004c002819f004227f2007c00b0036007402780050172003c0cf80150c4618fc36b805b13ea007c20980b7140602945008539006a064c08f89f1096e094a00fc00b000a09cc0868a030242280200ec00502d20604064801d003e0684002819f13d20086311805a803f002c027846d000a05a405c855f0302096c12e80f31b3e3fd46cc401d8026285405e89fc8037004c12689c08027001404981c10d061a6c0a1830f1775003e33a8005800a13b4459400580ba007401b800b009e02e42af836f17321f4475c87b30fe21ea44008459001e010401082d300761dac1268033000a00e4023801f057e102c073838708be023418881b9044603e4102802a801f008401b800b009e0dbc5cc8eb910021164169803b1c7e15e432b86230072003c0098703007a006c00f80e8801f002c5cc87cd1046157c29a800f110e24b200cc0192129001e01b8103000d017e2f38d0a80bb00dc095405b84be0d34048800d02ca19e2000c00105b900be000802e80a30004028405380021222026c0010eb1012e0658f7a808f000450c40458002197a020c001132100f6000897e807700045024039800226ea019c161006500d607f914902a20c3c3dd8d27030d00ce75e801a805f17a40224007806e001a015c053017d00a60008552804f00dc399402580022772011c0011215008600088ac803b00044d0401380022712008c0010c19003e1b98608801b097c5614009800200dc1cc400793a2073c09f80070e660e4c700804f13c1001e399813f0bce383c6fc80e105e5001611680018bce00a4002804706f2000409a800706aa05f429d81db0ece108c1128a530212027412284eb05b2046c139820b05520a5c05a8733028d001e0028047000e04d400184ed0bce0024139807908d2104c0068cc51fce1f7c0948041084218cc02e86a501050036003800d024a265a006c5b700090026002804700520024001800706f213b46208135029e179c5fb80fd05da01ac08089d101be073c0a987b91d723e640934009800e00dc3998005008e04044e8813509da179c00491131f5e073c0ce80d503ee37e2004c005000e00dc399810113a204d40e781f70bce056a003c037000a011c0da8007000a000c276803e800f001402381b500060004899866309da045c18d8005026a011c2f38dcf1bce03640708d6f071a32da000c001005200141bc84ed008e02b405481db0ece04d4150807f14da3ebc1224001800a04d4014800509da00dc0038767054200041844007800a13b404a8005026a00340148005008e179c0018037001e04c4003900b1fc21b0a003c029000a003402385e7000e15f440e83790ed617a40cf83590011003e0068029000a011c2f380070afa002c40e8003006e0de4319804f21420db41c7843715a6003c2f4819f0c7209cc01c901d1ee23ec405d8308801f179c319881d0cc6402c4e0829b0d7e119c11e8b2b06750036003800b000a13b40018037008e179c006800f138218cc06d846721423d1c39e81151ab609cc6998733036a00fa007c00d000a002c02380290bce0e344e084671a86356469587491fc20342006c1350009002e01b89e08013407436686cb0196017a003c5e700f211a41714005814200a40028037000e0c2c1be830d001e179c3b5880b0072083c31b816f06be18e42be842f21ea1044221822900da09cc2f4876b01f60e440d04007800a00dc014800702c605041c0810d00160024153827d01421dac2f48273007218dc1af858700be3e6c0af4009802201ac01480050012001c0b18381001600340a08037001e0b4c08685e70ed617a41398039041e18dc1af86390afa02b411c822906322a0a008c00b006e179c0088ced08ce004a008c029000a002400381630702002c0068037001e179c5fb801100270b4c31b89c0801b179c13387db0afa1f9c285400b806e0264002810d001e00fc0058005000e04340078117006e132c00480290bce32ac6ea82d30042035c06e8dc91ad634c411b80ad0c961ae2005c06b000a001c086800f022e00dc26580090052179c010800b0bd2066c1678bf7031e0ff4008800d1b9237546eb8dc11a62374c6e880d3004e35ac1178dc6801b179c006864b0591004623386311a9900360bd80688017198c097811701ea09fc6eb8dd9098a041c3a483b91545002600283f1001e068400480050c0200a400686ad04821a943d2801100520e040a08163000a00dc2f383fb014217a42e48f7b094a002c0434011800a17ec01b816d061900362f3800d0d7e00142fd8037001e3f84050819b022200e432580ad061a0db2006c00903160504002810d02c618042fd80370052179c11786b3014217a426e80390b923bb41fd8589061a3dec2f983190017022c2254009806e002435682d3000a17ec01b85e70222)) (q (ReplayFast.packedGroup 4 0x35ac1cb812300a9007e00e8393001100760058005120e00241bb801f00320084176801c804300dc002800b120e0064007800907f2003433183a11bb1007e0da80088003002400081b500160014000800d120e006400ec01b0a72007420988ff0a2609cc484401d801e004c65481930bce00f43518cb0800300340048001072600144838019001e004c65585e71baa037406b8d311f5e35aa00dc005001213b444c4019800a206a000c005006e00340008009001e06942b385b305fa13cc13e835309da004c0cf86f50406006400d84e300863cf404080a68037004c03e8042803300dc1bb86190032063200ac0051285003e00780150006045a00ac4ed0011003e00484ed001e005400482fd002f04d40034015801e033c0048135021a3cdc7e08015003a00c200ac037001e033c00a80f300120d4c09a810d1e6e3f04009800702ba26bc0da829122fa0b6c1178b0a802b002409a800f019e043479b8fc1003a00dc00780cf021a1f8c00481351e6e3f0400b801b002900762518291000d006e017800721b626ba00bc0050026165c02880451a6e32340a58d50801f00dc00580050012004c1398413026a00440118029001d004e01b80050026002400d807904e601e408680370012005c01386c9003a007c8bd815c803f002400b801d004e) (q (ReplayFast.packedGroup 2 0x1413980068007000400b80088003000c0004005806e002c0028009026a004c20980110052017a000c009026a002c0048377001e13b40098001003a003417e8567219200540278042802b0804889400d800a00044838009001e13b4009800d0032007c00d8cab082609cc2f38dd5002a037406b8d310092) (ReplayFast.packedGroup 0 0x4001827308d1000600481350002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33217 : (runProg 6 (evenMask 217) (s33217,get4 s33217 0) p33217).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1.H2 := by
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
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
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
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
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
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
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
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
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
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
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
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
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
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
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
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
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
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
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
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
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
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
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
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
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
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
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
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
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
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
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
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2640 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2642 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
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
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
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
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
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
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2848 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2849 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2851 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2854 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2855 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2857 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2858 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2860 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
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
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3022 := (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3053 := (m.upC 59 0 [58, 57, 63] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3057 := (m.upC 59 0 [58, 63, 51] (by decide))
  have Z3059 := (m.upC 59 0 [58, 63, 27] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3065 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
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
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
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
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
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
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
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
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3889 := (m.bitC 63 2 (by decide))
  have Z4309 := (m.poolC true [19, 62] [16] 0 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4311 := (m.poolC true [19, 62] [32] 0 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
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
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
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
  have Z5883 := (m.poolC false [6] [12, 60] 1 0 (by decide))
  have Z5886 := (m.poolC false [9] [12, 60] 0 1 (by decide))
  have Z5902 := (m.poolC false [18] [12, 60] 0 1 (by decide))
  have Z5907 := (m.poolC false [23] [12, 60] 1 0 (by decide))
  have Z5910 := (m.poolC false [27] [12, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [57] [12, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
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
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6282 := (m.poolC false [10, 57] [12] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6369 := (m.poolC false [17, 39] [12] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6371 := (m.poolC false [17, 39] [60] 0 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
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
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6569 := (m.poolC false [34, 39] [12] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6681 := (m.poolC false [53, 58] [12] 0 0 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6683 := (m.poolC false [53, 58] [60] 0 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 57, 58] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 58] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 27, 58] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 58] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 27, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 27, 58] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 54, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  intro h8 h12 h20 h63 h64 h72 h76 h80 h84 h103 h108 h127
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u29 := Z1466
  have u93 := Z1467
  have u44 := (R u108 Z2242 108)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u128 := (R u64 Z3264 64)
  have u17 := (R (R (R (R Z4309 u20 20) u63 63) u84 84) u127 127)
  have u81 := (R (R (R (R Z4310 u20 20) u63 63) u84 84) u127 127)
  have u33 := (R (R (R (R Z4311 u20 20) u63 63) u84 84) u127 127)
  have u97 := (R (R (R (R Z4312 u20 20) u63 63) u84 84) u127 127)
  have u39 := (R (R (R (R (R Z5396 u20 20) u63 63) u84 84) u103 103) u127 127)
  have good : Claims4 f s33217 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3614,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1133,(R (R Z5493 u63 63) u127 127),Z1133,Z1133⟩,⟨(R u108 Z1861 108),Z6480,(R u108 Z1861 108),(R u108 Z1861 108)⟩,⟨Z2666,Z7351,Z2666,Z2666⟩⟩,⟨⟨(R u65 Z226 65),Z3855,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u93 Z1287 93),Z5770,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2070,Z6714,Z2070,Z2070⟩,⟨Z2841,Z7733,Z2841,Z2841⟩⟩,⟨⟨(R u12 Z475 12),(R (R Z5196 u20 20) u84 84),(R u12 Z475 12),(R u12 Z475 12)⟩,⟨Z1446,Z6016,Z1446,Z1446⟩,⟨(R u108 (R Z2292 u76 76) 108),Z6846,(R u108 (R Z2292 u76 76) 108),(R u108 (R Z2292 u76 76) 108)⟩,Z2990⟩,⟨⟨Z724,(R (R Z5349 u20 20) u84 84),Z724,Z724⟩,⟨(R u93 Z1593 93),Z6202,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u113 Z2507 113),Z7066,(R u113 Z2507 113),(R u113 Z2507 113)⟩,(R u64 Z3275 64)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3671,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1167,Z5589,Z1167,Z1167⟩,⟨Z1943,Z6534,Z1943,Z1943⟩,⟨Z2731,Z7513,Z2731,Z2731⟩⟩,⟨⟨Z291,(R (R Z5076 u20 20) u84 84),Z291,Z291⟩,⟨Z1344,(R (R Z5849 u63 63) u127 127),Z1344,Z1344⟩,⟨Z2144,Z6742,Z2144,Z2144⟩,⟨Z2859,Z7804,Z2859,Z2859⟩⟩,⟨⟨(R u12 Z515 12),Z5240,(R u12 Z515 12),(R u12 Z515 12)⟩,⟨(R u93 Z1486 93),Z6062,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2322 109),Z6881,(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3028⟩,⟨⟨(R u80 (R (R Z824 u72 72) u76 76) 80),(R (R Z5369 u20 20) u84 84),(R u80 (R (R Z824 u72 72) u76 76) 80),(R u80 (R (R Z824 u72 72) u76 76) 80)⟩,⟨(R Z1735 u33 33),Z6264,(R Z1735 u33 33),(R Z1735 u33 33)⟩,⟨(R u49 Z2532 49),Z7122,(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3325⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3738,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1193,Z5647,Z1193,Z1193⟩,⟨Z1967,Z6582,Z1967,Z1967⟩,⟨Z2769,Z7589,Z2769,Z2769⟩⟩,⟨⟨Z343,Z5116,Z343,Z343⟩,⟨Z1369,Z5883,Z1369,Z1369⟩,⟨Z2180,Z6769,Z2180,Z2180⟩,(R Z2891 u128 128)⟩,⟨⟨(R Z562 u76 76),(R (R Z5297 u63 63) u127 127),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u29 Z1502 29),Z6106,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 Z2356 109),Z6971,(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3056⟩,⟨⟨(R (R Z958 u17 17) u20 20),(R (R (R (R Z5389 u20 20) u63 63) u84 84) u127 127),(R (R Z958 u17 17) u20 20),(R (R Z958 u17 17) u20 20)⟩,⟨Z1811,Z6372,Z1811,Z1811⟩,⟨(R u49 Z2586 49),Z7204,(R u49 Z2586 49),(R u49 Z2586 49)⟩,Z3452⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3795,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u8 Z1221 8),Z5735,(R u8 Z1221 8),(R u8 Z1221 8)⟩,⟨(R u39 Z2001 39),Z6658,(R u39 Z2001 39),(R u39 Z2001 39)⟩,⟨Z2785,Z7680,Z2785,Z2785⟩⟩,⟨⟨(R u8 Z372 8),Z5158,(R u8 Z372 8),(R u8 Z372 8)⟩,⟨Z1407,Z5980,Z1407,Z1407⟩,⟨(R u108 Z2224 108),Z6820,(R u108 Z2224 108),(R u108 Z2224 108)⟩,Z2959⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R (R Z5325 u20 20) u84 84),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u93 Z1534 93),Z6152,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u109 Z2409 109),Z7025,(R u109 Z2409 109),(R u109 Z2409 109)⟩,(R u108 Z3094 108)⟩,⟨⟨(R u93 Z1082 93),(R (R (R (R Z5416 u20 20) u63 63) u84 84) u127 127),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1837,Z6436,Z1837,Z1837⟩,⟨Z2626,Z7257,Z2626,Z2626⟩,Z3498⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3619,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1137,(R (R Z5508 u63 63) u127 127),Z1137,Z1137⟩,⟨Z1871,Z6488,Z1871,Z1871⟩,⟨(R Z2677 u84 84),Z7362,(R Z2677 u84 84),(R Z2677 u84 84)⟩⟩,⟨⟨(R u65 Z239 65),Z3866,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R Z1304 u81 81),(R (R Z5787 u63 63) u127 127),(R Z1304 u81 81),(R Z1304 u81 81)⟩,⟨(R (R Z2080 u72 72) u103 103),Z6723,(R (R Z2080 u72 72) u103 103),(R (R Z2080 u72 72) u103 103)⟩,⟨(R u64 Z2845 64),Z7742,(R u64 Z2845 64),(R u64 Z2845 64)⟩⟩,⟨⟨Z495,(R (R Z5202 u20 20) u84 84),Z495,Z495⟩,⟨(R (R Z1463 u76 76) u84 84),Z6024,(R (R Z1463 u76 76) u84 84),(R (R Z1463 u76 76) u84 84)⟩,⟨(R u45 Z2299 45),Z6854,(R u45 Z2299 45),(R u45 Z2299 45)⟩,Z2995⟩,⟨⟨(R Z748 u16 16),(R (R Z5353 u20 20) u84 84),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u80 Z1638 80),Z6216,(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨(R u113 Z2515 113),Z7085,(R u113 Z2515 113),(R u113 Z2515 113)⟩,(R u64 Z3279 64)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3679,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1177,Z5604,Z1177,Z1177⟩,⟨Z1950,Z6548,Z1950,Z1950⟩,⟨Z2749,Z7523,Z2749,Z2749⟩⟩,⟨⟨(R Z295 u72 72),(R (R Z5081 u20 20) u84 84),(R Z295 u72 72),(R Z295 u72 72)⟩,⟨Z1348,(R (R Z5861 u63 63) u127 127),Z1348,Z1348⟩,⟨Z2156,Z6752,Z2156,Z2156⟩,⟨Z2870,Z7835,Z2870,Z2870⟩⟩,⟨⟨(R u12 Z522 12),Z5249,(R u12 Z522 12),(R u12 Z522 12)⟩,⟨(R u93 Z1490 93),Z6070,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2326 109),Z6890,(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3035⟩,⟨⟨(R u80 (R (R Z829 u72 72) u76 76) 80),(R (R Z5373 u20 20) u84 84),(R u80 (R (R Z829 u72 72) u76 76) 80),(R u80 (R (R Z829 u72 72) u76 76) 80)⟩,⟨Z1756,Z6278,Z1756,Z1756⟩,⟨(R u113 Z2552 113),Z7129,(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3335⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3760,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1197,Z5660,Z1197,Z1197⟩,⟨Z1972,Z6592,Z1972,Z1972⟩,⟨Z2773,Z7634,Z2773,Z2773⟩⟩,⟨⟨(R (R Z350 u72 72) u103 103),Z5121,(R (R Z350 u72 72) u103 103),(R (R Z350 u72 72) u103 103)⟩,⟨Z1389,Z5910,Z1389,Z1389⟩,⟨Z2203,Z6774,Z2203,Z2203⟩,(R u113 Z2921 113)⟩,⟨⟨(R u12 Z568 12),(R (R Z5311 u63 63) u127 127),(R u12 Z568 12),(R u12 Z568 12)⟩,⟨(R u29 Z1506 29),Z6118,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u109 Z2360 109),Z6982,(R u109 Z2360 109),(R u109 Z2360 109)⟩,(R u64 Z3063 64)⟩,⟨⟨Z979,(R (R Z5401 u20 20) u84 84),Z979,Z979⟩,⟨(R Z1815 u97 97),Z6404,(R Z1815 u97 97),(R Z1815 u97 97)⟩,⟨(R u49 Z2590 49),Z7227,(R u49 Z2590 49),(R u49 Z2590 49)⟩,Z3458⟩⟩,⟨⟨⟨Z139,Z3811,Z139,Z139⟩,⟨Z1236,Z5743,Z1236,Z1236⟩,⟨(R u39 (R u8 Z2037 8) 39),Z6668,(R u39 (R u8 Z2037 8) 39),(R u39 (R u8 Z2037 8) 39)⟩,⟨(R u39 Z2797 39),Z7692,(R u39 Z2797 39),(R u39 Z2797 39)⟩⟩,⟨⟨(R (R u8 Z378 8) u16 16),Z5174,(R (R u8 Z378 8) u16 16),(R (R u8 Z378 8) u16 16)⟩,⟨Z1411,Z5988,Z1411,Z1411⟩,⟨(R u108 Z2269 108),Z6829,(R u108 Z2269 108),(R u108 Z2269 108)⟩,Z2968⟩,⟨⟨Z671,(R (R Z5330 u20 20) u84 84),Z671,Z671⟩,⟨Z1553,Z6162,Z1553,Z1553⟩,⟨(R (R Z2457 u16 16) u44 44),Z7039,(R (R Z2457 u16 16) u44 44),(R (R Z2457 u16 16) u44 44)⟩,(R u45 (R u29 Z3115 29) 45)⟩,⟨⟨Z1107,(R (R Z5430 u63 63) u127 127),Z1107,Z1107⟩,⟨Z1848,Z6452,Z1848,Z1848⟩,⟨Z2642,Z7279,Z2642,Z2642⟩,Z3505⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),Z3635,(R (R (R u65 Z34 65) u81 81) u97 97),(R (R (R u65 Z34 65) u81 81) u97 97)⟩,⟨Z1144,(R (R Z5541 u63 63) u127 127),Z1144,Z1144⟩,⟨(R (R Z1920 u97 97) u103 103),Z6504,(R (R Z1920 u97 97) u103 103),(R (R Z1920 u97 97) u103 103)⟩,⟨Z2681,Z7386,Z2681,Z2681⟩⟩,⟨⟨(R u8 Z261 8),Z3889,(R u8 Z261 8),(R u8 Z261 8)⟩,⟨Z1323,(R (R Z5810 u63 63) u127 127),Z1323,Z1323⟩,⟨(R u45 Z2089 45),Z6729,(R u45 Z2089 45),(R u45 Z2089 45)⟩,⟨(R u64 Z2849 64),Z7761,(R u64 Z2849 64),(R u64 Z2849 64)⟩⟩,⟨⟨Z505,(R (R (R (R Z5207 u20 20) u63 63) u84 84) u127 127),Z505,Z505⟩,⟨(R u29 Z1470 29),Z6036,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u45 Z2312 45),Z6860,(R u45 Z2312 45),(R u45 Z2312 45)⟩,Z2999⟩,⟨⟨(R u80 Z758 80),(R (R Z5359 u20 20) u84 84),(R u80 Z758 80),(R u80 Z758 80)⟩,⟨(R u80 Z1646 80),Z6246,(R u80 Z1646 80),(R u80 Z1646 80)⟩,⟨(R u49 Z2524 49),Z7090,(R u49 Z2524 49),(R u49 Z2524 49)⟩,(R u64 Z3283 64)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3708,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1181,Z5610,Z1181,Z1181⟩,⟨Z1956,Z6556,Z1956,Z1956⟩,⟨Z2756,Z7536,Z2756,Z2756⟩⟩,⟨⟨(R Z299 u72 72),(R (R Z5086 u20 20) u84 84),(R Z299 u72 72),(R Z299 u72 72)⟩,⟨Z1354,(R (R Z5865 u63 63) u127 127),Z1354,Z1354⟩,⟨(R u108 Z2165 108),Z6756,(R u108 Z2165 108),(R u108 Z2165 108)⟩,Z2878⟩,⟨⟨Z554,(R (R Z5257 u63 63) u127 127),Z554,Z554⟩,⟨(R u93 Z1494 93),Z6082,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u45 Z2332 45),Z6906,(R u45 Z2332 45),(R u45 Z2332 45)⟩,(R Z3047 u127 127)⟩,⟨⟨Z927,(R (R Z5379 u20 20) u84 84),Z927,Z927⟩,⟨(R Z1762 u97 97),Z6354,(R Z1762 u97 97),(R Z1762 u97 97)⟩,⟨(R u113 Z2556 113),Z7158,(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3393⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3764,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1201,(R (R Z5692 u63 63) u127 127),Z1201,Z1201⟩,⟨Z1976,Z6610,Z1976,Z1976⟩,⟨Z2777,Z7643,Z2777,Z2777⟩⟩,⟨⟨(R u8 Z356 8),(R (R Z5126 u63 63) u127 127),(R u8 Z356 8),(R u8 Z356 8)⟩,⟨Z1393,Z5958,Z1393,Z1393⟩,⟨(R Z2212 u44 44),Z6798,(R Z2212 u44 44),(R Z2212 u44 44)⟩,(R u113 Z2934 113)⟩,⟨⟨(R (R (R u12 Z588 12) u16 16) u44 44),(R (R Z5315 u20 20) u84 84),(R (R (R u12 Z588 12) u16 16) u44 44),(R (R (R u12 Z588 12) u16 16) u44 44)⟩,⟨(R u29 Z1510 29),Z6132,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u109 Z2364 109),Z6987,(R u109 Z2364 109),(R u109 Z2364 109)⟩,Z3080⟩,⟨⟨(R (R Z985 u81 81) u84 84),(R (R (R (R Z5407 u20 20) u63 63) u84 84) u127 127),(R (R Z985 u81 81) u84 84),(R (R Z985 u81 81) u84 84)⟩,⟨Z1821,Z6414,Z1821,Z1821⟩,⟨(R u113 Z2604 113),Z7238,(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3464⟩⟩,⟨⟨⟨(R (R (R Z188 u72 72) u76 76) u84 84),Z3823,(R (R (R Z188 u72 72) u76 76) u84 84),(R (R (R Z188 u72 72) u76 76) u84 84)⟩,⟨(R (R Z1250 u72 72) u84 84),Z5747,(R (R Z1250 u72 72) u84 84),(R (R Z1250 u72 72) u84 84)⟩,⟨Z2044,Z6681,Z2044,Z2044⟩,⟨Z2820,Z7703,Z2820,Z2820⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z5182 u63 63) u127 127),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u12 Z1416 12),Z5996,(R u12 Z1416 12),(R u12 Z1416 12)⟩,⟨(R u108 Z2274 108),Z6834,(R u108 Z2274 108),(R u108 Z2274 108)⟩,Z2976⟩,⟨⟨(R Z695 u16 16),(R (R Z5338 u20 20) u84 84),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u29 Z1564 29),Z6184,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u108 (R u80 Z2479 80) 108),Z7054,(R u108 (R u80 Z2479 80) 108),(R u108 (R u80 Z2479 80) 108)⟩,Z3158⟩,⟨⟨Z1119,(R (R Z5442 u63 63) u127 127),Z1119,Z1119⟩,⟨(R u108 Z1852 108),Z6460,(R u108 Z1852 108),(R u108 Z1852 108)⟩,⟨(R Z2651 u20 20),Z7311,(R Z2651 u20 20),(R Z2651 u20 20)⟩,Z3540⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3642,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1148,(R (R Z5583 u63 63) u127 127),Z1148,Z1148⟩,⟨Z1936,Z6518,Z1936,Z1936⟩,⟨(R u113 Z2714 113),Z7493,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z281,(R (R Z5072 u63 63) u127 127),Z281,Z281⟩,⟨Z1336,(R (R Z5816 u63 63) u127 127),Z1336,Z1336⟩,⟨(R u109 Z2122 109),Z6736,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u64 Z2854 64),Z7783,(R u64 Z2854 64),(R u64 Z2854 64)⟩⟩,⟨⟨(R Z509 u76 76),(R (R Z5221 u63 63) u127 127),(R Z509 u76 76),(R Z509 u76 76)⟩,⟨(R u29 Z1477 29),Z6052,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 Z2316 109),Z6871,(R u109 Z2316 109),(R u109 Z2316 109)⟩,(R Z3021 u63 63)⟩,⟨⟨(R u80 Z806 80),(R (R Z5363 u20 20) u84 84),(R u80 Z806 80),(R u80 Z806 80)⟩,⟨Z1723,Z6254,Z1723,Z1723⟩,⟨(R u49 Z2528 49),Z7110,(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3317⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3719,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1186,Z5632,Z1186,Z1186⟩,⟨Z1962,Z6570,Z1962,Z1962⟩,⟨Z2762,Z7542,Z2762,Z2762⟩⟩,⟨⟨(R u39 (R u8 Z309 8) 39),(R (R Z5101 u63 63) u127 127),(R u39 (R u8 Z309 8) 39),(R u39 (R u8 Z309 8) 39)⟩,⟨Z1358,Z5869,Z1358,Z1358⟩,⟨(R u108 Z2175 108),Z6762,(R u108 Z2175 108),(R u108 Z2175 108)⟩,(R Z2887 u128 128)⟩,⟨⟨Z558,Z5281,Z558,Z558⟩,⟨(R u93 Z1498 93),Z6090,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u45 Z2336 45),Z6930,(R u45 Z2336 45),(R u45 Z2336 45)⟩,(R Z3051 u127 127)⟩,⟨⟨(R (R Z932 u81 81) u84 84),(R (R Z5384 u20 20) u84 84),(R (R Z932 u81 81) u84 84),(R (R Z932 u81 81) u84 84)⟩,⟨(R u39 Z1783 39),Z6368,(R u39 Z1783 39),(R u39 Z1783 39)⟩,⟨(R u49 Z2576 49),Z7176,(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3432⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3773,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u8 Z1209 8),(R (R Z5707 u63 63) u127 127),(R u8 Z1209 8),(R u8 Z1209 8)⟩,⟨(R u39 Z1989 39),Z6620,(R u39 Z1989 39),(R u39 Z1989 39)⟩,⟨Z2781,Z7661,Z2781,Z2781⟩⟩,⟨⟨(R u8 Z363 8),Z5146,(R u8 Z363 8),(R u8 Z363 8)⟩,⟨Z1400,Z5966,Z1400,Z1400⟩,⟨(R u108 Z2220 108),Z6809,(R u108 Z2220 108),(R u108 Z2220 108)⟩,Z2947⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R (R Z5320 u20 20) u84 84),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u93 Z1530 93),Z6140,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u45 Z2386 45),Z7013,(R u45 Z2386 45),(R u45 Z2386 45)⟩,Z3087⟩,⟨⟨(R u29 Z1044 29),(R (R Z5412 u20 20) u84 84),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1828,Z6428,Z1828,Z1828⟩,⟨(R u113 Z2614 113),Z7245,(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3491⟩⟩,⟨⟨⟨(R (R (R Z193 u72 72) u76 76) u84 84),Z3847,(R (R (R Z193 u72 72) u76 76) u84 84),(R (R (R Z193 u72 72) u76 76) u84 84)⟩,⟨Z1254,(R (R Z5751 u63 63) u127 127),Z1254,Z1254⟩,⟨(R u8 Z2049 8),Z6692,(R u8 Z2049 8),(R u8 Z2049 8)⟩,⟨(R (R Z2837 u103 103) u127 127),Z7709,(R (R Z2837 u103 103) u127 127),(R (R Z2837 u103 103) u127 127)⟩⟩,⟨⟨Z459,(R (R Z5192 u63 63) u127 127),Z459,Z459⟩,⟨(R u12 Z1429 12),Z6008,(R u12 Z1429 12),(R u12 Z1429 12)⟩,⟨(R u108 Z2282 108),Z6840,(R u108 Z2282 108),(R u108 Z2282 108)⟩,Z2984⟩,⟨⟨(R u80 Z711 80),(R (R Z5342 u20 20) u84 84),(R u80 Z711 80),(R u80 Z711 80)⟩,⟨(R u93 Z1581 93),Z6194,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u49 Z2496 49),Z7058,(R u49 Z2496 49),(R u49 Z2496 49)⟩,(R Z3206 u128 128)⟩,⟨⟨Z1127,(R (R Z5463 u63 63) u127 127),Z1127,Z1127⟩,⟨Z1856,Z6472,Z1856,Z1856⟩,⟨Z2659,Z7341,Z2659,Z2659⟩,Z3566⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),Z3615,(R (R (R u1 Z18 1) u17 17) u33 33),(R (R (R u1 Z18 1) u17 17) u33 33)⟩,⟨Z1134,(R (R Z5498 u63 63) u127 127),Z1134,Z1134⟩,⟨(R u108 Z1862 108),Z6482,(R u108 Z1862 108),(R u108 Z1862 108)⟩,⟨Z2671,Z7353,Z2671,Z2671⟩⟩,⟨⟨(R u65 Z227 65),Z3856,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u93 Z1292 93),(R (R Z5778 u63 63) u127 127),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2073,Z6719,Z2073,Z2073⟩,⟨(R u64 Z2842 64),Z7735,(R u64 Z2842 64),(R u64 Z2842 64)⟩⟩,⟨⟨Z478,(R (R Z5197 u20 20) u84 84),Z478,Z478⟩,⟨Z1452,Z6018,Z1452,Z1452⟩,⟨(R u108 (R Z2293 u76 76) 108),Z6848,(R u108 (R Z2293 u76 76) 108),(R u108 (R Z2293 u76 76) 108)⟩,Z2991⟩,⟨⟨(R Z745 u16 16),(R (R Z5350 u20 20) u84 84),(R Z745 u16 16),(R Z745 u16 16)⟩,⟨Z1606,Z6204,Z1606,Z1606⟩,⟨(R u113 Z2508 113),Z7082,(R u113 Z2508 113),(R u113 Z2508 113)⟩,(R u64 Z3276 64)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3672,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1169,Z5591,Z1169,Z1169⟩,⟨Z1946,Z6536,Z1946,Z1946⟩,⟨Z2734,Z7514,Z2734,Z2734⟩⟩,⟨⟨Z292,(R (R Z5077 u20 20) u84 84),Z292,Z292⟩,⟨Z1345,(R (R Z5851 u63 63) u127 127),Z1345,Z1345⟩,⟨Z2145,Z6743,Z2145,Z2145⟩,⟨(R u64 Z2860 64),Z7805,(R u64 Z2860 64),(R u64 Z2860 64)⟩⟩,⟨⟨(R u12 Z516 12),Z5245,(R u12 Z516 12),(R u12 Z516 12)⟩,⟨(R u93 Z1487 93),Z6064,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 Z2323 109),Z6885,(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3029⟩,⟨⟨(R u80 (R (R Z825 u72 72) u76 76) 80),(R (R Z5370 u20 20) u84 84),(R u80 (R (R Z825 u72 72) u76 76) 80),(R u80 (R (R Z825 u72 72) u76 76) 80)⟩,⟨(R Z1736 u33 33),Z6270,(R Z1736 u33 33),(R Z1736 u33 33)⟩,⟨(R u113 Z2549 113),Z7124,(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3327⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3756,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1194,(R (R Z5649 u63 63) u127 127),Z1194,Z1194⟩,⟨Z1968,Z6584,Z1968,Z1968⟩,⟨Z2770,Z7597,Z2770,Z2770⟩⟩,⟨⟨(R Z347 u72 72),Z5117,(R Z347 u72 72),(R Z347 u72 72)⟩,⟨Z1370,Z5886,Z1370,Z1370⟩,⟨Z2182,Z6770,Z2182,Z2182⟩,(R Z2892 u128 128)⟩,⟨⟨(R Z563 u76 76),(R (R Z5302 u63 63) u127 127),(R Z563 u76 76),(R Z563 u76 76)⟩,⟨(R u29 Z1503 29),Z6108,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u109 Z2357 109),Z6974,(R u109 Z2357 109),(R u109 Z2357 109)⟩,(R u64 Z3057 64)⟩,⟨⟨(R (R Z959 u17 17) u20 20),(R (R Z5397 u20 20) u84 84),(R (R Z959 u17 17) u20 20),(R (R Z959 u17 17) u20 20)⟩,⟨(R (R Z1812 u97 97) u103 103),Z6382,(R (R Z1812 u97 97) u103 103),(R (R Z1812 u97 97) u103 103)⟩,⟨(R u49 Z2587 49),Z7206,(R u49 Z2587 49),(R u49 Z2587 49)⟩,Z3454⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3797,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R Z1223 u20 20),Z5736,(R Z1223 u20 20),(R Z1223 u20 20)⟩,⟨Z2030,Z6660,Z2030,Z2030⟩,⟨Z2786,Z7688,Z2786,Z2786⟩⟩,⟨⟨(R (R u8 Z374 8) u16 16),Z5163,(R (R u8 Z374 8) u16 16),(R (R u8 Z374 8) u16 16)⟩,⟨Z1408,Z5982,Z1408,Z1408⟩,⟨(R u108 Z2225 108),Z6821,(R u108 Z2225 108),(R u108 Z2225 108)⟩,Z2962⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R (R (R (R Z5326 u20 20) u63 63) u84 84) u127 127),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1535 93),Z6154,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u109 Z2412 109),Z7027,(R u109 Z2412 109),(R u109 Z2412 109)⟩,(R u108 Z3098 108)⟩,⟨⟨(R u93 Z1083 93),(R (R (R (R Z5417 u20 20) u63 63) u84 84) u127 127),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1845,Z6440,Z1845,Z1845⟩,⟨Z2628,Z7259,Z2628,Z2628⟩,Z3500⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3620,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1140,(R (R Z5520 u63 63) u127 127),Z1140,Z1140⟩,⟨(R u45 (R u39 Z1873 39) 45),Z6494,(R u45 (R u39 Z1873 39) 45),(R u45 (R u39 Z1873 39) 45)⟩,⟨(R Z2678 u84 84),Z7364,(R Z2678 u84 84),(R Z2678 u84 84)⟩⟩,⟨⟨Z244,Z3868,Z244,Z244⟩,⟨Z1307,(R (R Z5788 u63 63) u127 127),Z1307,Z1307⟩,⟨(R (R Z2081 u72 72) u103 103),Z6725,(R (R Z2081 u72 72) u103 103),(R (R Z2081 u72 72) u103 103)⟩,⟨Z2846,Z7745,Z2846,Z2846⟩⟩,⟨⟨Z502,(R (R Z5204 u20 20) u84 84),Z502,Z502⟩,⟨(R (R Z1464 u76 76) u84 84),Z6030,(R (R Z1464 u76 76) u84 84),(R (R Z1464 u76 76) u84 84)⟩,⟨(R u45 Z2302 45),Z6857,(R u45 Z2302 45),(R u45 Z2302 45)⟩,Z2996⟩,⟨⟨(R u80 Z755 80),(R (R Z5354 u20 20) u84 84),(R u80 Z755 80),(R u80 Z755 80)⟩,⟨(R u80 Z1640 80),Z6224,(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨(R u113 (R (R Z2521 u81 81) u97 97) 113),Z7086,(R u113 (R (R Z2521 u81 81) u97 97) 113),(R u113 (R (R Z2521 u81 81) u97 97) 113)⟩,(R u64 Z3280 64)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3680,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1178,Z5605,Z1178,Z1178⟩,⟨Z1951,Z6550,Z1951,Z1951⟩,⟨Z2750,Z7531,Z2750,Z2750⟩⟩,⟨⟨(R Z296 u72 72),(R (R Z5082 u20 20) u84 84),(R Z296 u72 72),(R Z296 u72 72)⟩,⟨Z1349,(R (R Z5862 u63 63) u127 127),Z1349,Z1349⟩,⟨(R Z2158 u44 44),Z6753,(R Z2158 u44 44),(R Z2158 u44 44)⟩,⟨Z2872,Z7840,Z2872,Z2872⟩⟩,⟨⟨Z531,Z5254,Z531,Z531⟩,⟨(R u93 Z1491 93),Z6072,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2328 109),Z6893,(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3041⟩,⟨⟨(R (R Z906 u17 17) u20 20),(R (R Z5375 u20 20) u84 84),(R (R Z906 u17 17) u20 20),(R (R Z906 u17 17) u20 20)⟩,⟨(R Z1759 u97 97),Z6282,(R Z1759 u97 97),(R Z1759 u97 97)⟩,⟨(R u113 Z2553 113),Z7139,(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3337⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3761,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1198,(R (R Z5662 u63 63) u127 127),Z1198,Z1198⟩,⟨Z1973,Z6596,Z1973,Z1973⟩,⟨Z2774,Z7635,Z2774,Z2774⟩⟩,⟨⟨(R (R Z351 u72 72) u103 103),Z5123,(R (R Z351 u72 72) u103 103),(R (R Z351 u72 72) u103 103)⟩,⟨Z1390,Z5942,Z1390,Z1390⟩,⟨Z2206,Z6777,Z2206,Z2206⟩,(R u113 Z2927 113)⟩,⟨⟨(R u12 Z573 12),(R (R Z5312 u63 63) u127 127),(R u12 Z573 12),(R u12 Z573 12)⟩,⟨(R u29 Z1507 29),Z6120,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u109 Z2361 109),Z6983,(R u109 Z2361 109),(R u109 Z2361 109)⟩,(R u64 Z3065 64)⟩,⟨⟨Z980,(R (R (R (R Z5402 u20 20) u63 63) u84 84) u127 127),Z980,Z980⟩,⟨(R (R Z1817 u97 97) u103 103),Z6408,(R (R Z1817 u97 97) u103 103),(R (R Z1817 u97 97) u103 103)⟩,⟨(R u49 Z2591 49),Z7228,(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3460⟩⟩,⟨⟨⟨Z141,Z3813,Z141,Z141⟩,⟨Z1242,Z5744,Z1242,Z1242⟩,⟨(R u39 (R u8 Z2039 8) 39),Z6674,(R u39 (R u8 Z2039 8) 39),(R u39 (R u8 Z2039 8) 39)⟩,⟨(R u39 Z2803 39),Z7697,(R u39 Z2803 39),(R u39 Z2803 39)⟩⟩,⟨⟨(R u1 Z408 1),Z5175,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1412,Z5990,Z1412,Z1412⟩,⟨(R u108 Z2270 108),Z6830,(R u108 Z2270 108),(R u108 Z2270 108)⟩,Z2970⟩,⟨⟨(R Z692 u16 16),(R (R Z5335 u20 20) u84 84),(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R u29 Z1554 29),Z6164,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u108 (R u80 Z2468 80) 108),Z7042,(R u108 (R u80 Z2468 80) 108),(R u108 (R u80 Z2468 80) 108)⟩,(R u109 (R u93 Z3141 93) 109)⟩,⟨⟨Z1108,Z5432,Z1108,Z1108⟩,⟨(R u108 Z1849 108),Z6454,(R u108 Z1849 108),(R u108 Z1849 108)⟩,⟨Z2645,Z7280,Z2645,Z2645⟩,Z3506⟩⟩⟩,⟨⟨⟨⟨Z35,Z3637,Z35,Z35⟩,⟨Z1145,(R (R Z5550 u63 63) u127 127),Z1145,Z1145⟩,⟨Z1924,Z6510,Z1924,Z1924⟩,⟨(R u49 Z2682 49),Z7390,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u8 Z262 8),(R (R Z5057 u20 20) u84 84),(R u8 Z262 8),(R u8 Z262 8)⟩,⟨Z1327,Z5812,Z1327,Z1327⟩,⟨(R u109 Z2110 109),Z6731,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R u64 Z2851 64),Z7770,(R u64 Z2851 64),(R u64 Z2851 64)⟩⟩,⟨⟨(R Z506 u76 76),Z5213,(R Z506 u76 76),(R Z506 u76 76)⟩,⟨(R u29 Z1472 29),Z6038,(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u109 Z2313 109),Z6861,(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3009⟩,⟨⟨(R u80 Z759 80),(R (R Z5360 u20 20) u84 84),(R u80 Z759 80),(R u80 Z759 80)⟩,⟨(R u80 Z1649 80),Z6248,(R u80 Z1649 80),(R u80 Z1649 80)⟩,⟨(R u49 Z2525 49),Z7091,(R u49 Z2525 49),(R u49 Z2525 49)⟩,(R u64 Z3284 64)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3710,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1182,Z5618,Z1182,Z1182⟩,⟨Z1957,Z6560,Z1957,Z1957⟩,⟨Z2757,Z7537,Z2757,Z2757⟩⟩,⟨⟨Z300,(R (R (R (R Z5087 u20 20) u63 63) u84 84) u127 127),Z300,Z300⟩,⟨Z1355,Z5866,Z1355,Z1355⟩,⟨(R u108 Z2166 108),Z6758,(R u108 Z2166 108),(R u108 Z2166 108)⟩,Z2879⟩,⟨⟨Z555,(R (R Z5267 u63 63) u127 127),Z555,Z555⟩,⟨(R u93 Z1495 93),Z6084,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u45 Z2333 45),Z6909,(R u45 Z2333 45),(R u45 Z2333 45)⟩,(R Z3048 u127 127)⟩,⟨⟨Z929,(R (R Z5380 u20 20) u84 84),Z929,Z929⟩,⟨(R Z1763 u97 97),Z6360,(R Z1763 u97 97),(R Z1763 u97 97)⟩,⟨(R u113 Z2557 113),Z7159,(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3395⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3765,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1203,(R (R Z5697 u63 63) u127 127),Z1203,Z1203⟩,⟨(R u39 Z1983 39),Z6612,(R u39 Z1983 39),(R u39 Z1983 39)⟩,⟨Z2778,Z7644,Z2778,Z2778⟩⟩,⟨⟨(R u8 Z357 8),Z5129,(R u8 Z357 8),(R u8 Z357 8)⟩,⟨Z1394,Z5960,Z1394,Z1394⟩,⟨(R u108 Z2217 108),Z6800,(R u108 Z2217 108),(R u108 Z2217 108)⟩,(R u113 Z2939 113)⟩,⟨⟨(R (R (R u12 Z590 12) u16 16) u44 44),(R (R Z5316 u20 20) u84 84),(R (R (R u12 Z590 12) u16 16) u44 44),(R (R (R u12 Z590 12) u16 16) u44 44)⟩,⟨(R u93 Z1527 93),Z6134,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u109 Z2365 109),Z6990,(R u109 Z2365 109),(R u109 Z2365 109)⟩,(R u108 Z3081 108)⟩,⟨⟨(R (R Z986 u81 81) u84 84),(R (R Z5409 u20 20) u84 84),(R (R Z986 u81 81) u84 84),(R (R Z986 u81 81) u84 84)⟩,⟨Z1822,Z6416,Z1822,Z1822⟩,⟨(R u113 Z2605 113),Z7239,(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3465⟩⟩,⟨⟨⟨(R (R Z189 u72 72) u76 76),Z3830,(R (R Z189 u72 72) u76 76),(R (R Z189 u72 72) u76 76)⟩,⟨(R Z1251 u72 72),Z5748,(R Z1251 u72 72),(R Z1251 u72 72)⟩,⟨(R u8 Z2045 8),Z6682,(R u8 Z2045 8),(R u8 Z2045 8)⟩,⟨(R (R Z2834 u103 103) u127 127),Z7706,(R (R Z2834 u103 103) u127 127),(R (R Z2834 u103 103) u127 127)⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z5189 u63 63) u127 127),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u12 Z1419 12),Z5998,(R u12 Z1419 12),(R u12 Z1419 12)⟩,⟨(R u108 Z2276 108),Z6836,(R u108 Z2276 108),(R u108 Z2276 108)⟩,Z2978⟩,⟨⟨Z696,(R (R (R (R Z5339 u20 20) u63 63) u84 84) u127 127),Z696,Z696⟩,⟨(R u29 Z1565 29),Z6186,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u49 Z2490 49),Z7055,(R u49 Z2490 49),(R u49 Z2490 49)⟩,(R u64 Z3169 64)⟩,⟨⟨Z1122,Z5445,Z1122,Z1122⟩,⟨(R u108 Z1853 108),Z6462,(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨(R Z2652 u20 20),Z7312,(R Z2652 u20 20),(R Z2652 u20 20)⟩,Z3542⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3644,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1154,(R (R Z5585 u63 63) u127 127),Z1154,Z1154⟩,⟨Z1937,Z6520,Z1937,Z1937⟩,⟨(R u113 Z2719 113),Z7501,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z282,(R (R Z5073 u20 20) u84 84),Z282,Z282⟩,⟨Z1337,(R (R Z5842 u63 63) u127 127),Z1337,Z1337⟩,⟨(R u109 Z2128 109),Z6737,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R u64 Z2855 64),Z7784,(R u64 Z2855 64),(R u64 Z2855 64)⟩⟩,⟨⟨Z510,Z5225,Z510,Z510⟩,⟨(R u29 Z1483 29),Z6054,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u109 Z2317 109),Z6872,(R u109 Z2317 109),(R u109 Z2317 109)⟩,(R Z3022 u63 63)⟩,⟨⟨(R u80 Z807 80),(R (R Z5364 u20 20) u84 84),(R u80 Z807 80),(R u80 Z807 80)⟩,⟨Z1730,Z6256,Z1730,Z1730⟩,⟨(R u49 Z2529 49),Z7118,(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3318⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3733,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1187,Z5634,Z1187,Z1187⟩,⟨Z1963,Z6572,Z1963,Z1963⟩,⟨Z2763,Z7543,Z2763,Z2763⟩⟩,⟨⟨(R u39 (R u8 Z310 8) 39),Z5113,(R u39 (R u8 Z310 8) 39),(R u39 (R u8 Z310 8) 39)⟩,⟨Z1359,(R (R Z5870 u63 63) u127 127),Z1359,Z1359⟩,⟨(R u108 Z2176 108),Z6766,(R u108 Z2176 108),(R u108 Z2176 108)⟩,(R Z2888 u128 128)⟩,⟨⟨(R Z559 u76 76),Z5283,(R Z559 u76 76),(R Z559 u76 76)⟩,⟨(R u93 Z1499 93),Z6092,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u45 Z2337 45),Z6948,(R u45 Z2337 45),(R u45 Z2337 45)⟩,Z3052⟩,⟨⟨(R (R Z933 u81 81) u84 84),(R (R Z5386 u20 20) u84 84),(R (R Z933 u81 81) u84 84),(R (R Z933 u81 81) u84 84)⟩,⟨(R Z1789 u33 33),Z6369,(R Z1789 u33 33),(R Z1789 u33 33)⟩,⟨(R u49 Z2577 49),Z7178,(R u49 Z2577 49),(R u49 Z2577 49)⟩,Z3433⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3774,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u8 Z1211 8),(R (R Z5716 u63 63) u127 127),(R u8 Z1211 8),(R u8 Z1211 8)⟩,⟨(R u39 Z1994 39),Z6622,(R u39 Z1994 39),(R u39 Z1994 39)⟩,⟨Z2782,Z7663,Z2782,Z2782⟩⟩,⟨⟨(R u8 Z365 8),(R (R Z5147 u63 63) u127 127),(R u8 Z365 8),(R u8 Z365 8)⟩,⟨Z1401,Z5968,Z1401,Z1401⟩,⟨(R u108 Z2221 108),Z6810,(R u108 Z2221 108),(R u108 Z2221 108)⟩,Z2952⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R (R Z5322 u20 20) u84 84),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u93 Z1531 93),Z6146,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u45 (R u39 Z2393 39) 45),Z7014,(R u45 (R u39 Z2393 39) 45),(R u45 (R u39 Z2393 39) 45)⟩,(R u108 Z3088 108)⟩,⟨⟨(R u93 Z1070 93),(R (R Z5413 u20 20) u84 84),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1830,Z6430,Z1830,Z1830⟩,⟨(R u113 Z2615 113),Z7248,(R u113 Z2615 113),(R u113 Z2615 113)⟩,Z3493⟩⟩,⟨⟨⟨Z194,Z3850,Z194,Z194⟩,⟨(R u29 Z1255 29),(R (R Z5752 u63 63) u127 127),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u8 Z2050 8),Z6696,(R u8 Z2050 8),(R u8 Z2050 8)⟩,⟨(R (R Z2838 u103 103) u127 127),Z7710,(R (R Z2838 u103 103) u127 127),(R (R Z2838 u103 103) u127 127)⟩⟩,⟨⟨(R u12 Z463 12),(R (R Z5193 u20 20) u84 84),(R u12 Z463 12),(R u12 Z463 12)⟩,⟨(R u12 Z1432 12),Z6010,(R u12 Z1432 12),(R u12 Z1432 12)⟩,⟨(R u108 Z2285 108),Z6842,(R u108 Z2285 108),(R u108 Z2285 108)⟩,Z2985⟩,⟨⟨Z714,(R (R Z5343 u20 20) u84 84),Z714,Z714⟩,⟨(R u93 Z1582 93),Z6196,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u49 Z2499 49),Z7059,(R u49 Z2499 49),(R u49 Z2499 49)⟩,(R Z3207 u128 128)⟩,⟨⟨Z1128,(R (R Z5472 u63 63) u127 127),Z1128,Z1128⟩,⟨(R u108 Z1858 108),Z6474,(R u108 Z1858 108),(R u108 Z1858 108)⟩,⟨Z2660,Z7344,Z2660,Z2660⟩,Z3591⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3617,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1135,(R (R Z5505 u63 63) u127 127),Z1135,Z1135⟩,⟨(R u108 Z1864 108),Z6484,(R u108 Z1864 108),(R u108 Z1864 108)⟩,⟨Z2675,Z7354,Z2675,Z2675⟩⟩,⟨⟨(R u65 Z232 65),Z3857,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u93 Z1293 93),(R (R Z5782 u63 63) u127 127),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R (R Z2078 u72 72) u103 103),Z6720,(R (R Z2078 u72 72) u103 103),(R (R Z2078 u72 72) u103 103)⟩,⟨Z2843,Z7738,Z2843,Z2843⟩⟩,⟨⟨Z491,(R (R Z5199 u20 20) u84 84),Z491,Z491⟩,⟨(R (R Z1460 u76 76) u84 84),Z6020,(R (R Z1460 u76 76) u84 84),(R (R Z1460 u76 76) u84 84)⟩,⟨(R u108 (R Z2294 u76 76) 108),Z6850,(R u108 (R Z2294 u76 76) 108),(R u108 (R Z2294 u76 76) 108)⟩,Z2993⟩,⟨⟨(R Z746 u16 16),(R (R (R (R Z5351 u20 20) u63 63) u84 84) u127 127),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u64 Z1624 64),Z6210,(R u64 Z1624 64),(R u64 Z1624 64)⟩,⟨(R u113 Z2511 113),Z7083,(R u113 Z2511 113),(R u113 Z2511 113)⟩,(R u64 Z3277 64)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3675,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1172,Z5595,Z1172,Z1172⟩,⟨Z1947,Z6538,Z1947,Z1947⟩,⟨Z2742,Z7517,Z2742,Z2742⟩⟩,⟨⟨Z293,(R (R Z5078 u20 20) u84 84),Z293,Z293⟩,⟨Z1346,(R (R Z5852 u63 63) u127 127),Z1346,Z1346⟩,⟨Z2153,Z6745,Z2153,Z2153⟩,⟨Z2867,Z7806,Z2867,Z2867⟩⟩,⟨⟨(R u12 Z518 12),(R (R Z5246 u63 63) u127 127),(R u12 Z518 12),(R u12 Z518 12)⟩,⟨(R u93 Z1488 93),Z6066,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2324 109),Z6887,(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3033⟩,⟨⟨(R u80 (R Z826 u76 76) 80),(R (R Z5371 u20 20) u84 84),(R u80 (R Z826 u76 76) 80),(R u80 (R Z826 u76 76) 80)⟩,⟨(R Z1737 u33 33),Z6272,(R Z1737 u33 33),(R Z1737 u33 33)⟩,⟨(R u113 Z2550 113),Z7125,(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3328⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3758,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1195,(R (R Z5651 u63 63) u127 127),Z1195,Z1195⟩,⟨Z1969,Z6586,Z1969,Z1969⟩,⟨Z2771,Z7625,Z2771,Z2771⟩⟩,⟨⟨(R (R Z348 u72 72) u103 103),Z5118,(R (R Z348 u72 72) u103 103),(R (R Z348 u72 72) u103 103)⟩,⟨Z1380,Z5902,Z1380,Z1380⟩,⟨Z2187,Z6771,Z2187,Z2187⟩,Z2893⟩,⟨⟨Z564,Z5308,Z564,Z564⟩,⟨(R u29 Z1504 29),Z6114,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u109 Z2358 109),Z6979,(R u109 Z2358 109),(R u109 Z2358 109)⟩,(R u64 Z3059 64)⟩,⟨⟨(R (R Z960 u17 17) u20 20),(R (R Z5399 u20 20) u84 84),(R (R Z960 u17 17) u20 20),(R (R Z960 u17 17) u20 20)⟩,⟨(R (R Z1813 u97 97) u103 103),Z6392,(R (R Z1813 u97 97) u103 103),(R (R Z1813 u97 97) u103 103)⟩,⟨(R u49 Z2588 49),Z7207,(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3455⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3799,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1229,(R (R Z5737 u63 63) u127 127),Z1229,Z1229⟩,⟨(R u39 Z2032 39),Z6664,(R u39 Z2032 39),(R u39 Z2032 39)⟩,⟨Z2787,Z7689,Z2787,Z2787⟩⟩,⟨⟨(R (R u8 Z375 8) u16 16),(R (R Z5164 u63 63) u127 127),(R (R u8 Z375 8) u16 16),(R (R u8 Z375 8) u16 16)⟩,⟨Z1409,Z5984,Z1409,Z1409⟩,⟨Z2235,Z6823,Z2235,Z2235⟩,Z2965⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R Z5328 u20 20) u84 84),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1536 93),Z6156,(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u109 Z2421 109),Z7029,(R u109 Z2421 109),(R u109 Z2421 109)⟩,(R Z3100 u128 128)⟩,⟨⟨(R Z1091 u81 81),Z5422,(R Z1091 u81 81),(R Z1091 u81 81)⟩,⟨(R u108 Z1846 108),Z6444,(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨Z2639,Z7266,Z2639,Z2639⟩,Z3501⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3632,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1142,Z5523,Z1142,Z1142⟩,⟨(R u109 Z1905 109),Z6496,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R Z2679 u84 84),Z7371,(R Z2679 u84 84),(R Z2679 u84 84)⟩⟩,⟨⟨Z247,Z3875,Z247,Z247⟩,⟨Z1321,Z5800,Z1321,Z1321⟩,⟨(R Z2082 u72 72),Z6726,(R Z2082 u72 72),(R Z2082 u72 72)⟩,⟨Z2847,Z7746,Z2847,Z2847⟩⟩,⟨⟨Z503,(R (R Z5205 u20 20) u84 84),Z503,Z503⟩,⟨(R (R Z1465 u76 76) u84 84),Z6032,(R (R Z1465 u76 76) u84 84),(R (R Z1465 u76 76) u84 84)⟩,⟨(R u45 Z2303 45),Z6858,(R u45 Z2303 45),(R u45 Z2303 45)⟩,Z2997⟩,⟨⟨(R u80 Z756 80),(R (R Z5356 u20 20) u84 84),(R u80 Z756 80),(R u80 Z756 80)⟩,⟨Z1643,Z6228,Z1643,Z1643⟩,⟨Z2522,Z7087,Z2522,Z2522⟩,(R u64 Z3281 64)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3684,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1179,Z5606,Z1179,Z1179⟩,⟨Z1953,Z6552,Z1953,Z1953⟩,⟨Z2754,Z7533,Z2754,Z2754⟩⟩,⟨⟨(R Z297 u72 72),(R (R Z5084 u20 20) u84 84),(R Z297 u72 72),(R Z297 u72 72)⟩,⟨Z1350,Z5863,Z1350,Z1350⟩,⟨(R Z2159 u44 44),Z6754,(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨Z2873,Z7844,Z2873,Z2873⟩⟩,⟨⟨Z550,Z5255,Z550,Z550⟩,⟨(R u93 Z1492 93),Z6078,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u45 Z2330 45),Z6901,(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3045⟩,⟨⟨(R (R Z907 u17 17) u20 20),(R (R Z5376 u20 20) u84 84),(R (R Z907 u17 17) u20 20),(R (R Z907 u17 17) u20 20)⟩,⟨(R Z1760 u97 97),Z6284,(R Z1760 u97 97),(R Z1760 u97 97)⟩,⟨(R u113 Z2554 113),Z7146,(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3339⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3762,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1199,(R (R Z5671 u63 63) u127 127),Z1199,Z1199⟩,⟨Z1974,Z6606,Z1974,Z1974⟩,⟨Z2775,Z7638,Z2775,Z2775⟩⟩,⟨⟨(R Z352 u103 103),Z5124,(R Z352 u103 103),(R Z352 u103 103)⟩,⟨Z1391,Z5954,Z1391,Z1391⟩,⟨Z2209,Z6795,Z2209,Z2209⟩,(R u113 Z2928 113)⟩,⟨⟨(R u12 Z579 12),(R (R Z5313 u20 20) u84 84),(R u12 Z579 12),(R u12 Z579 12)⟩,⟨(R u29 Z1508 29),Z6122,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u109 Z2362 109),Z6984,(R u109 Z2362 109),(R u109 Z2362 109)⟩,Z3067⟩,⟨⟨(R (R Z983 u81 81) u84 84),(R (R Z5404 u20 20) u84 84),(R (R Z983 u81 81) u84 84),(R (R Z983 u81 81) u84 84)⟩,⟨Z1818,Z6410,Z1818,Z1818⟩,⟨(R u113 Z2602 113),Z7232,(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3462⟩⟩,⟨⟨⟨(R u12 (R u8 Z152 8) 12),Z3816,(R u12 (R u8 Z152 8) 12),(R u12 (R u8 Z152 8) 12)⟩,⟨(R (R Z1248 u72 72) u84 84),Z5745,(R (R Z1248 u72 72) u84 84),(R (R Z1248 u72 72) u84 84)⟩,⟨(R u39 (R u8 Z2040 8) 39),Z6676,(R u39 (R u8 Z2040 8) 39),(R u39 (R u8 Z2040 8) 39)⟩,⟨(R Z2809 u63 63),Z7699,(R Z2809 u63 63),(R Z2809 u63 63)⟩⟩,⟨⟨(R u65 Z434 65),Z5176,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1413,Z5992,Z1413,Z1413⟩,⟨(R u108 Z2271 108),Z6831,(R u108 Z2271 108),(R u108 Z2271 108)⟩,Z2972⟩,⟨⟨(R Z693 u16 16),(R (R Z5336 u20 20) u84 84),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u29 Z1555 29),Z6180,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u108 (R u80 Z2474 80) 108),Z7047,(R u108 (R u80 Z2474 80) 108),(R u108 (R u80 Z2474 80) 108)⟩,(R u109 (R u93 Z3150 93) 109)⟩,⟨⟨Z1111,Z5436,Z1111,Z1111⟩,⟨Z1850,Z6456,Z1850,Z1850⟩,⟨Z2649,Z7281,Z2649,Z2649⟩,Z3531⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3639,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1146,(R (R Z5558 u63 63) u127 127),Z1146,Z1146⟩,⟨Z1930,Z6512,Z1930,Z1930⟩,⟨(R u113 Z2708 113),Z7489,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u8 Z263 8),Z5058,(R u8 Z263 8),(R u8 Z263 8)⟩,⟨Z1330,(R (R Z5813 u63 63) u127 127),Z1330,Z1330⟩,⟨(R u109 Z2116 109),Z6732,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2852,Z7773,Z2852,Z2852⟩⟩,⟨⟨(R Z507 u76 76),Z5218,(R Z507 u76 76),(R Z507 u76 76)⟩,⟨(R u29 Z1473 29),Z6040,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 Z2314 109),Z6869,(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3015⟩,⟨⟨Z767,(R (R Z5361 u20 20) u84 84),Z767,Z767⟩,⟨(R Z1654 u128 128),Z6250,(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨(R u49 Z2526 49),Z7093,(R u49 Z2526 49),(R u49 Z2526 49)⟩,(R u64 (R Z3285 u63 63) 64)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3715,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1183,Z5621,Z1183,Z1183⟩,⟨Z1960,Z6564,Z1960,Z1960⟩,⟨Z2758,Z7540,Z2758,Z2758⟩⟩,⟨⟨(R u8 Z303 8),Z5090,(R u8 Z303 8),(R u8 Z303 8)⟩,⟨Z1356,(R (R Z5867 u63 63) u127 127),Z1356,Z1356⟩,⟨Z2171,Z6759,Z2171,Z2171⟩,Z2882⟩,⟨⟨Z556,(R (R Z5276 u63 63) u127 127),Z556,Z556⟩,⟨(R u93 Z1496 93),Z6086,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u45 Z2334 45),Z6924,(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3049⟩,⟨⟨(R (R Z930 u81 81) u84 84),(R (R (R (R Z5381 u20 20) u63 63) u84 84) u127 127),(R (R Z930 u81 81) u84 84),(R (R Z930 u81 81) u84 84)⟩,⟨Z1765,Z6362,Z1765,Z1765⟩,⟨(R u113 Z2558 113),Z7163,(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3397⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3767,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u8 Z1204 8),(R (R Z5704 u63 63) u127 127),(R u8 Z1204 8),(R u8 Z1204 8)⟩,⟨(R u39 Z1984 39),Z6614,(R u39 Z1984 39),(R u39 Z1984 39)⟩,⟨Z2779,Z7649,Z2779,Z2779⟩⟩,⟨⟨(R u8 Z359 8),(R (R Z5137 u63 63) u127 127),(R u8 Z359 8),(R u8 Z359 8)⟩,⟨Z1395,Z5962,Z1395,Z1395⟩,⟨(R u108 Z2218 108),Z6807,(R u108 Z2218 108),(R u108 Z2218 108)⟩,Z2942⟩,⟨⟨(R (R (R u12 Z591 12) u16 16) u44 44),(R (R Z5317 u20 20) u84 84),(R (R (R u12 Z591 12) u16 16) u44 44),(R (R (R u12 Z591 12) u16 16) u44 44)⟩,⟨(R u93 Z1528 93),Z6136,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u45 Z2383 45),Z6993,(R u45 Z2383 45),(R u45 Z2383 45)⟩,Z3082⟩,⟨⟨(R Z988 u81 81),(R (R Z5410 u20 20) u84 84),(R Z988 u81 81),(R Z988 u81 81)⟩,⟨Z1824,Z6418,Z1824,Z1824⟩,⟨(R u113 Z2612 113),Z7240,(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3488⟩⟩,⟨⟨⟨(R (R Z190 u72 72) u84 84),Z3842,(R (R Z190 u72 72) u84 84),(R (R Z190 u72 72) u84 84)⟩,⟨(R (R Z1252 u72 72) u84 84),(R (R Z5749 u63 63) u127 127),(R (R Z1252 u72 72) u84 84),(R (R Z1252 u72 72) u84 84)⟩,⟨(R u8 Z2046 8),Z6683,(R u8 Z2046 8),(R u8 Z2046 8)⟩,⟨(R Z2835 u127 127),Z7707,(R Z2835 u127 127),(R Z2835 u127 127)⟩⟩,⟨⟨(R u65 Z447 65),Z5190,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u12 Z1423 12),Z6000,(R u12 Z1423 12),(R u12 Z1423 12)⟩,⟨(R u108 Z2279 108),Z6837,(R u108 Z2279 108),(R u108 Z2279 108)⟩,Z2979⟩,⟨⟨(R u80 Z708 80),(R (R Z5340 u20 20) u84 84),(R u80 Z708 80),(R u80 Z708 80)⟩,⟨(R u29 Z1567 29),Z6188,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u49 Z2491 49),Z7056,(R u49 Z2491 49),(R u49 Z2491 49)⟩,Z3202⟩,⟨⟨Z1124,(R (R Z5453 u63 63) u127 127),Z1124,Z1124⟩,⟨Z1854,Z6464,Z1854,Z1854⟩,⟨(R Z2653 u20 20),Z7323,(R Z2653 u20 20),(R Z2653 u20 20)⟩,Z3547⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z3649,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1155,(R (R Z5586 u63 63) u127 127),Z1155,Z1155⟩,⟨Z1940,Z6524,Z1940,Z1940⟩,⟨(R u113 Z2720 113),Z7503,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z283,(R (R Z5074 u20 20) u84 84),Z283,Z283⟩,⟨Z1341,Z5847,Z1341,Z1341⟩,⟨(R Z2133 u97 97),Z6739,(R Z2133 u97 97),(R Z2133 u97 97)⟩,⟨(R u64 Z2857 64),Z7785,(R u64 Z2857 64),(R u64 Z2857 64)⟩⟩,⟨⟨(R Z511 u76 76),Z5231,(R Z511 u76 76),(R Z511 u76 76)⟩,⟨(R u93 Z1484 93),Z6056,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2320 109),Z6874,(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z3023⟩,⟨⟨(R u80 Z813 80),(R (R Z5366 u20 20) u84 84),(R u80 Z813 80),(R u80 Z813 80)⟩,⟨(R Z1733 u33 33),Z6260,(R Z1733 u33 33),(R Z1733 u33 33)⟩,⟨(R u49 Z2530 49),Z7119,(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3319⟩⟩,⟨⟨⟨Z87,Z3735,Z87,Z87⟩,⟨Z1190,Z5636,Z1190,Z1190⟩,⟨Z1965,Z6578,Z1965,Z1965⟩,⟨Z2764,Z7544,Z2764,Z2764⟩⟩,⟨⟨(R u39 Z320 39),(R (R Z5114 u63 63) u127 127),(R u39 Z320 39),(R u39 Z320 39)⟩,⟨Z1360,(R (R Z5871 u63 63) u127 127),Z1360,Z1360⟩,⟨(R u108 Z2177 108),Z6767,(R u108 Z2177 108),(R u108 Z2177 108)⟩,Z2889⟩,⟨⟨(R Z560 u76 76),(R (R Z5284 u63 63) u127 127),(R Z560 u76 76),(R Z560 u76 76)⟩,⟨Z1500,Z6096,Z1500,Z1500⟩,⟨(R u45 Z2338 45),Z6950,(R u45 Z2338 45),(R u45 Z2338 45)⟩,(R u64 Z3053 64)⟩,⟨⟨(R Z934 u81 81),(R (R Z5387 u20 20) u84 84),(R Z934 u81 81),(R Z934 u81 81)⟩,⟨Z1800,Z6370,Z1800,Z1800⟩,⟨(R u49 Z2578 49),Z7179,(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3434⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3793,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u8 Z1215 8),(R (R Z5724 u63 63) u127 127),(R u8 Z1215 8),(R u8 Z1215 8)⟩,⟨(R u39 Z1996 39),Z6624,(R u39 Z1996 39),(R u39 Z1996 39)⟩,⟨Z2783,Z7664,Z2783,Z2783⟩⟩,⟨⟨(R u8 Z366 8),Z5150,(R u8 Z366 8),(R u8 Z366 8)⟩,⟨Z1403,Z5974,Z1403,Z1403⟩,⟨(R u108 Z2222 108),Z6818,(R u108 Z2222 108),(R u108 Z2222 108)⟩,Z2953⟩,⟨⟨(R u45 (R u29 Z637 29) 45),(R (R Z5323 u20 20) u84 84),(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨(R u93 Z1532 93),Z6148,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u45 Z2395 45),Z7022,(R u45 Z2395 45),(R u45 Z2395 45)⟩,(R u108 Z3092 108)⟩,⟨⟨(R u93 Z1076 93),(R (R (R (R Z5414 u20 20) u63 63) u84 84) u127 127),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1831,Z6432,Z1831,Z1831⟩,⟨(R u113 Z2616 113),Z7249,(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3495⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3852,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u93 Z1281 93),Z5757,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2067,Z6704,Z2067,Z2067⟩,⟨(R (R Z2839 u103 103) u127 127),Z7725,(R (R Z2839 u103 103) u127 127),(R (R Z2839 u103 103) u127 127)⟩⟩,⟨⟨(R u12 Z471 12),(R (R Z5194 u20 20) u84 84),(R u12 Z471 12),(R u12 Z471 12)⟩,⟨Z1440,Z6012,Z1440,Z1440⟩,⟨(R u108 (R Z2290 u76 76) 108),Z6844,(R u108 (R Z2290 u76 76) 108),(R u108 (R Z2290 u76 76) 108)⟩,Z2988⟩,⟨⟨Z715,(R (R Z5345 u20 20) u84 84),Z715,Z715⟩,⟨(R u93 Z1590 93),Z6198,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u49 (R (R Z2505 u17 17) u33 33) 49),Z7060,(R u49 (R (R Z2505 u17 17) u33 33) 49),(R u49 (R (R Z2505 u17 17) u33 33) 49)⟩,(R Z3208 u128 128)⟩,⟨⟨Z1131,(R (R Z5480 u63 63) u127 127),Z1131,Z1131⟩,⟨(R u108 Z1859 108),Z6476,(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨Z2662,Z7345,Z2662,Z2662⟩,Z3595⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z3618,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1136,(R (R Z5507 u63 63) u127 127),Z1136,Z1136⟩,⟨Z1867,Z6486,Z1867,Z1867⟩,⟨(R Z2676 u84 84),Z7356,(R Z2676 u84 84),(R Z2676 u84 84)⟩⟩,⟨⟨(R u65 Z233 65),Z3861,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u93 Z1299 93),(R (R Z5785 u63 63) u127 127),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R (R Z2079 u72 72) u103 103),Z6722,(R (R Z2079 u72 72) u103 103),(R (R Z2079 u72 72) u103 103)⟩,⟨Z2844,Z7739,Z2844,Z2844⟩⟩,⟨⟨Z492,(R (R Z5201 u20 20) u84 84),Z492,Z492⟩,⟨(R Z1462 u76 76),Z6022,(R Z1462 u76 76),(R Z1462 u76 76)⟩,⟨(R u45 Z2298 45),Z6853,(R u45 Z2298 45),(R u45 Z2298 45)⟩,Z2994⟩,⟨⟨(R Z747 u16 16),(R (R Z5352 u20 20) u84 84),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R Z1627 u16 16),Z6212,(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨(R u113 Z2512 113),Z7084,(R u113 Z2512 113),(R u113 Z2512 113)⟩,(R u64 Z3278 64)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3677,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1175,Z5601,Z1175,Z1175⟩,⟨Z1948,Z6540,Z1948,Z1948⟩,⟨Z2748,Z7522,Z2748,Z2748⟩⟩,⟨⟨(R Z294 u72 72),(R (R Z5079 u20 20) u84 84),(R Z294 u72 72),(R Z294 u72 72)⟩,⟨Z1347,(R (R Z5859 u63 63) u127 127),Z1347,Z1347⟩,⟨Z2154,Z6748,Z2154,Z2154⟩,⟨Z2869,Z7810,Z2869,Z2869⟩⟩,⟨⟨(R u12 Z519 12),Z5247,(R u12 Z519 12),(R u12 Z519 12)⟩,⟨(R u93 Z1489 93),Z6068,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2325 109),Z6889,(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3034⟩,⟨⟨(R u80 (R (R Z828 u72 72) u76 76) 80),(R (R (R (R Z5372 u20 20) u63 63) u84 84) u127 127),(R u80 (R (R Z828 u72 72) u76 76) 80),(R u80 (R (R Z828 u72 72) u76 76) 80)⟩,⟨Z1749,Z6276,Z1749,Z1749⟩,⟨(R u113 Z2551 113),Z7126,(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3333⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3759,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1196,(R (R Z5652 u63 63) u127 127),Z1196,Z1196⟩,⟨Z1971,Z6588,Z1971,Z1971⟩,⟨Z2772,Z7633,Z2772,Z2772⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z5120,(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨Z1388,Z5907,Z1388,Z1388⟩,⟨Z2189,Z6773,Z2189,Z2189⟩,(R u49 Z2895 49)⟩,⟨⟨(R u12 Z567 12),(R (R Z5309 u63 63) u127 127),(R u12 Z567 12),(R u12 Z567 12)⟩,⟨(R u29 Z1505 29),Z6116,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 Z2359 109),Z6980,(R u109 Z2359 109),(R u109 Z2359 109)⟩,Z3061⟩,⟨⟨(R Z962 u17 17),(R (R Z5400 u20 20) u84 84),(R Z962 u17 17),(R Z962 u17 17)⟩,⟨(R (R Z1814 u97 97) u103 103),Z6402,(R (R Z1814 u97 97) u103 103),(R (R Z1814 u97 97) u103 103)⟩,⟨(R u49 Z2589 49),Z7216,(R u49 Z2589 49),(R u49 Z2589 49)⟩,Z3456⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3800,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1231,(R (R Z5742 u63 63) u127 127),Z1231,Z1231⟩,⟨(R u39 (R u8 Z2034 8) 39),Z6666,(R u39 (R u8 Z2034 8) 39),(R u39 (R u8 Z2034 8) 39)⟩,⟨Z2791,Z7691,Z2791,Z2791⟩⟩,⟨⟨(R (R u8 Z377 8) u16 16),Z5172,(R (R u8 Z377 8) u16 16),(R (R u8 Z377 8) u16 16)⟩,⟨Z1410,Z5986,Z1410,Z1410⟩,⟨Z2241,Z6826,Z2241,Z2241⟩,Z2967⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R Z5329 u20 20) u84 84),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨Z1552,Z6160,Z1552,Z1552⟩,⟨Z2435,Z7037,Z2435,Z2435⟩,Z3105⟩,⟨⟨Z1095,Z5429,Z1095,Z1095⟩,⟨Z1847,Z6450,Z1847,Z1847⟩,⟨Z2640,Z7269,Z2640,Z2640⟩,Z3503⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3633,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1143,(R (R Z5531 u63 63) u127 127),Z1143,Z1143⟩,⟨(R u109 Z1906 109),Z6500,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R Z2680 u84 84),Z7375,(R Z2680 u84 84),(R Z2680 u84 84)⟩⟩,⟨⟨(R u8 Z250 8),Z3881,(R u8 Z250 8),(R u8 Z250 8)⟩,⟨Z1322,(R (R Z5801 u63 63) u127 127),Z1322,Z1322⟩,⟨(R u45 Z2084 45),Z6728,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u64 Z2848 64),Z7757,(R u64 Z2848 64),(R u64 Z2848 64)⟩⟩,⟨⟨Z504,(R (R Z5206 u20 20) u84 84),Z504,Z504⟩,⟨(R u29 Z1468 29),Z6034,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u45 Z2306 45),Z6859,(R u45 Z2306 45),(R u45 Z2306 45)⟩,Z2998⟩,⟨⟨(R u80 Z757 80),(R (R Z5358 u20 20) u84 84),(R u80 Z757 80),(R u80 Z757 80)⟩,⟨(R u80 Z1644 80),Z6244,(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨(R u49 Z2523 49),Z7089,(R u49 Z2523 49),(R u49 Z2523 49)⟩,(R u64 Z3282 64)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3707,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1180,(R (R Z5607 u63 63) u127 127),Z1180,Z1180⟩,⟨Z1954,Z6554,Z1954,Z1954⟩,⟨Z2755,Z7534,Z2755,Z2755⟩⟩,⟨⟨Z298,(R (R Z5085 u20 20) u84 84),Z298,Z298⟩,⟨Z1353,Z5864,Z1353,Z1353⟩,⟨(R u108 Z2164 108),Z6755,(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨Z2876,Z7846,Z2876,Z2876⟩⟩,⟨⟨Z551,Z5256,Z551,Z551⟩,⟨(R u93 Z1493 93),Z6080,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 Z2331 45),Z6905,(R u45 Z2331 45),(R u45 Z2331 45)⟩,(R Z3046 u127 127)⟩,⟨⟨Z926,(R (R Z5378 u20 20) u84 84),Z926,Z926⟩,⟨(R Z1761 u97 97),Z6288,(R Z1761 u97 97),(R Z1761 u97 97)⟩,⟨(R u113 Z2555 113),Z7150,(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3341⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3763,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1200,Z5674,Z1200,Z1200⟩,⟨Z1975,Z6608,Z1975,Z1975⟩,⟨Z2776,Z7641,Z2776,Z2776⟩⟩,⟨⟨(R u8 Z354 8),Z5125,(R u8 Z354 8),(R u8 Z354 8)⟩,⟨Z1392,Z5956,Z1392,Z1392⟩,⟨(R Z2211 u44 44),Z6797,(R Z2211 u44 44),(R Z2211 u44 44)⟩,(R u113 Z2933 113)⟩,⟨⟨(R (R (R u12 Z587 12) u16 16) u44 44),(R (R Z5314 u20 20) u84 84),(R (R (R u12 Z587 12) u16 16) u44 44),(R (R (R u12 Z587 12) u16 16) u44 44)⟩,⟨(R u29 Z1509 29),Z6130,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u109 Z2363 109),Z6986,(R u109 Z2363 109),(R u109 Z2363 109)⟩,(R u64 Z3070 64)⟩,⟨⟨(R (R Z984 u81 81) u84 84),(R (R Z5405 u20 20) u84 84),(R (R Z984 u81 81) u84 84),(R (R Z984 u81 81) u84 84)⟩,⟨Z1819,Z6412,Z1819,Z1819⟩,⟨(R u113 Z2603 113),Z7235,(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3463⟩⟩,⟨⟨⟨(R u12 (R u8 Z159 8) 12),Z3818,(R u12 (R u8 Z159 8) 12),(R u12 (R u8 Z159 8) 12)⟩,⟨(R Z1249 u84 84),(R (R Z5746 u63 63) u127 127),(R Z1249 u84 84),(R Z1249 u84 84)⟩,⟨(R u8 Z2043 8),Z6680,(R u8 Z2043 8),(R u8 Z2043 8)⟩,⟨Z2817,Z7701,Z2817,Z2817⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z5177 u63 63) u127 127),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1414,Z5994,Z1414,Z1414⟩,⟨(R u108 Z2273 108),Z6833,(R u108 Z2273 108),(R u108 Z2273 108)⟩,Z2973⟩,⟨⟨(R Z694 u16 16),(R (R Z5337 u20 20) u84 84),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u29 Z1556 29),Z6182,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u80 Z2476 80),Z7050,(R u80 Z2476 80),(R u80 Z2476 80)⟩,(R u109 (R u93 Z3151 93) 109)⟩,⟨⟨Z1114,Z5439,Z1114,Z1114⟩,⟨Z1851,Z6458,Z1851,Z1851⟩,⟨(R Z2650 u20 20),Z7285,(R Z2650 u20 20),(R Z2650 u20 20)⟩,Z3533⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3641,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1147,(R (R Z5571 u63 63) u127 127),Z1147,Z1147⟩,⟨Z1931,Z6516,Z1931,Z1931⟩,⟨(R u113 Z2713 113),Z7492,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z267,Z5064,Z267,Z267⟩,⟨Z1335,(R (R Z5815 u63 63) u127 127),Z1335,Z1335⟩,⟨(R u109 Z2121 109),Z6734,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2853,Z7774,Z2853,Z2853⟩⟩,⟨⟨(R Z508 u76 76),Z5220,(R Z508 u76 76),(R Z508 u76 76)⟩,⟨(R u29 Z1474 29),Z6046,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u109 Z2315 109),Z6870,(R u109 Z2315 109),(R u109 Z2315 109)⟩,(R Z3020 u63 63)⟩,⟨⟨Z776,(R (R (R (R Z5362 u20 20) u63 63) u84 84) u127 127),Z776,Z776⟩,⟨Z1712,Z6252,Z1712,Z1712⟩,⟨(R u49 Z2527 49),Z7107,(R u49 Z2527 49),(R u49 Z2527 49)⟩,(R u64 (R Z3289 u63 63) 64)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3716,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1184,(R (R Z5624 u63 63) u127 127),Z1184,Z1184⟩,⟨Z1961,Z6569,Z1961,Z1961⟩,⟨Z2760,Z7541,Z2760,Z2760⟩⟩,⟨⟨(R u8 Z308 8),Z5098,(R u8 Z308 8),(R u8 Z308 8)⟩,⟨Z1357,(R (R Z5868 u63 63) u127 127),Z1357,Z1357⟩,⟨(R u108 Z2174 108),Z6761,(R u108 Z2174 108),(R u108 Z2174 108)⟩,Z2885⟩,⟨⟨Z557,Z5279,Z557,Z557⟩,⟨(R u93 Z1497 93),Z6088,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u45 Z2335 45),Z6927,(R u45 Z2335 45),(R u45 Z2335 45)⟩,(R Z3050 u127 127)⟩,⟨⟨(R (R Z931 u81 81) u84 84),(R (R Z5383 u20 20) u84 84),(R (R Z931 u81 81) u84 84),(R (R Z931 u81 81) u84 84)⟩,⟨(R u39 Z1770 39),Z6366,(R u39 Z1770 39),(R u39 Z1770 39)⟩,⟨Z2575,Z7165,Z2575,Z2575⟩,Z3399⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3769,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1205,(R (R Z5706 u63 63) u127 127),Z1205,Z1205⟩,⟨(R u39 Z1987 39),Z6616,(R u39 Z1987 39),(R u39 Z1987 39)⟩,⟨Z2780,Z7652,Z2780,Z2780⟩⟩,⟨⟨(R u8 Z360 8),Z5141,(R u8 Z360 8),(R u8 Z360 8)⟩,⟨Z1396,Z5964,Z1396,Z1396⟩,⟨(R u108 Z2219 108),Z6808,(R u108 Z2219 108),(R u108 Z2219 108)⟩,Z2946⟩,⟨⟨Z618,(R (R Z5318 u20 20) u84 84),Z618,Z618⟩,⟨(R u93 Z1529 93),Z6138,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u45 (R u39 Z2384 39) 45),Z7010,(R u45 (R u39 Z2384 39) 45),(R u45 (R u39 Z2384 39) 45)⟩,(R u108 Z3086 108)⟩,⟨⟨Z1042,(R (R (R (R Z5411 u20 20) u63 63) u84 84) u127 127),Z1042,Z1042⟩,⟨Z1825,Z6420,Z1825,Z1825⟩,⟨(R u113 Z2613 113),Z7242,(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3489⟩⟩,⟨⟨⟨(R (R (R Z192 u72 72) u76 76) u84 84),Z3843,(R (R (R Z192 u72 72) u76 76) u84 84),(R (R (R Z192 u72 72) u76 76) u84 84)⟩,⟨(R (R Z1253 u72 72) u84 84),Z5750,(R (R Z1253 u72 72) u84 84),(R (R Z1253 u72 72) u84 84)⟩,⟨(R u8 Z2048 8),Z6684,(R u8 Z2048 8),(R u8 Z2048 8)⟩,⟨(R Z2836 u103 103),Z7708,(R Z2836 u103 103),(R Z2836 u103 103)⟩⟩,⟨⟨Z455,(R (R Z5191 u63 63) u127 127),Z455,Z455⟩,⟨(R u12 Z1425 12),Z6006,(R u12 Z1425 12),(R u12 Z1425 12)⟩,⟨(R u108 Z2280 108),Z6839,(R u108 Z2280 108),(R u108 Z2280 108)⟩,Z2983⟩,⟨⟨(R u80 Z709 80),(R (R Z5341 u20 20) u84 84),(R u80 Z709 80),(R u80 Z709 80)⟩,⟨(R u93 Z1580 93),Z6192,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u49 Z2492 49),Z7057,(R u49 Z2492 49),(R u49 Z2492 49)⟩,(R Z3205 u128 128)⟩,⟨⟨Z1125,Z5457,Z1125,Z1125⟩,⟨(R u108 Z1855 108),Z6470,(R u108 Z1855 108),(R u108 Z1855 108)⟩,⟨(R Z2654 u20 20),Z7332,(R Z2654 u20 20),(R Z2654 u20 20)⟩,Z3564⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z3651,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1158,Z5587,Z1158,Z1158⟩,⟨Z1941,Z6528,Z1941,Z1941⟩,⟨(R u113 Z2726 113),Z7504,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z290,(R (R Z5075 u20 20) u84 84),Z290,Z290⟩,⟨Z1343,Z5848,Z1343,Z1343⟩,⟨Z2136,Z6740,Z2136,Z2136⟩,⟨(R u64 Z2858 64),Z7789,(R u64 Z2858 64),(R u64 Z2858 64)⟩⟩,⟨⟨Z512,Z5233,Z512,Z512⟩,⟨(R u93 Z1485 93),Z6060,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2321 109),Z6876,(R u109 Z2321 109),(R u109 Z2321 109)⟩,(R Z3024 u63 63)⟩,⟨⟨(R u80 Z819 80),(R (R Z5368 u20 20) u84 84),(R u80 Z819 80),(R u80 Z819 80)⟩,⟨(R Z1734 u33 33),Z6262,(R Z1734 u33 33),(R Z1734 u33 33)⟩,⟨(R u49 Z2531 49),Z7120,(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3320⟩⟩,⟨⟨⟨Z88,Z3737,Z88,Z88⟩,⟨Z1191,(R (R Z5637 u63 63) u127 127),Z1191,Z1191⟩,⟨Z1966,Z6580,Z1966,Z1966⟩,⟨Z2768,Z7559,Z2768,Z2768⟩⟩,⟨⟨Z340,Z5115,Z340,Z340⟩,⟨Z1368,(R (R Z5872 u63 63) u127 127),Z1368,Z1368⟩,⟨(R u108 Z2178 108),Z6768,(R u108 Z2178 108),(R u108 Z2178 108)⟩,(R Z2890 u128 128)⟩,⟨⟨(R Z561 u76 76),Z5296,(R Z561 u76 76),(R Z561 u76 76)⟩,⟨(R u29 Z1501 29),Z6102,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u45 Z2339 45),Z6951,(R u45 Z2339 45),(R u45 Z2339 45)⟩,Z3054⟩,⟨⟨Z936,(R (R Z5388 u20 20) u84 84),Z936,Z936⟩,⟨Z1801,Z6371,Z1801,Z1801⟩,⟨(R u49 Z2579 49),Z7180,(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3451⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3794,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u8 Z1217 8),Z5734,(R u8 Z1217 8),(R u8 Z1217 8)⟩,⟨(R u39 Z1999 39),Z6656,(R u39 Z1999 39),(R u39 Z1999 39)⟩,⟨Z2784,Z7674,Z2784,Z2784⟩⟩,⟨⟨(R u8 Z369 8),Z5153,(R u8 Z369 8),(R u8 Z369 8)⟩,⟨Z1406,Z5978,Z1406,Z1406⟩,⟨(R u108 Z2223 108),Z6819,(R u108 Z2223 108),(R u108 Z2223 108)⟩,Z2958⟩,⟨⟨(R u45 (R u29 Z638 29) 45),(R (R Z5324 u20 20) u84 84),(R u45 (R u29 Z638 29) 45),(R u45 (R u29 Z638 29) 45)⟩,⟨(R u93 Z1533 93),Z6150,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u45 (R u39 Z2397 39) 45),Z7023,(R u45 (R u39 Z2397 39) 45),(R u45 (R u39 Z2397 39) 45)⟩,Z3093⟩,⟨⟨(R u93 Z1077 93),(R (R Z5415 u20 20) u84 84),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1834,Z6434,Z1834,Z1834⟩,⟨(R u113 Z2617 113),Z7251,(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3496⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3854,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u93 Z1286 93),(R (R Z5760 u63 63) u127 127),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2068,Z6713,Z2068,Z2068⟩,⟨Z2840,Z7728,Z2840,Z2840⟩⟩,⟨⟨(R u12 Z472 12),(R (R Z5195 u20 20) u84 84),(R u12 Z472 12),(R u12 Z472 12)⟩,⟨Z1443,Z6014,Z1443,Z1443⟩,⟨(R u108 (R Z2291 u76 76) 108),Z6845,(R u108 (R Z2291 u76 76) 108),(R u108 (R Z2291 u76 76) 108)⟩,Z2989⟩,⟨⟨Z722,(R (R Z5348 u20 20) u84 84),Z722,Z722⟩,⟨(R u93 Z1591 93),Z6200,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u113 Z2506 113),Z7062,(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3209⟩,⟨⟨Z1132,Z5490,Z1132,Z1132⟩,⟨Z1860,Z6478,Z1860,Z1860⟩,⟨Z2665,Z7349,Z2665,Z2665⟩,Z3613⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33217 ok33217)
