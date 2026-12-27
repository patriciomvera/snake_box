import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H4_R1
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
private def s35974 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 70927023743073) (lf 7969930263337716285448) (lf 57349)) (node (lf 7181033515) (lf 12080930868) (lf 9003056051943247773766) (lf 7181033515)) (node (lf 119310502109321) (lf 9298113862040845713436) (lf 119310502109321) (lf 119310502109321)) (node (lf 843843) (lf 14227767374) (lf 843843) (lf 843843))) (node (node (lf 10268778631) (lf 3408175) (lf 9002947933666353479692) (lf 10268778631)) (node (lf 64324987297813) (lf 1144026468625399884) (lf 64324987297813) (lf 64324987297813)) (node (lf 62127843434569) (lf 8264952088618760306734) (lf 62127843434569) (lf 62127843434569)) (node (lf 1621353597059760200) (lf 1130511268005314572) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 83417800140907063963435012) (lf 3375457) (lf 8707908119275567382548) (lf 83417800140907063963435012)) (node (lf 1564851) (lf 7527046284777389129752) (lf 1564851) (lf 1564851)) (node (lf 65426781003847) (lf 112162266251316) (lf 65426781003847) (lf 65426781003847)) (node (lf 62129856946281) (lf 1130517868027969592) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 85837127663780156267462668) (lf 963853888912908312) (lf 8560181064089500958776) (lf 85837127663780156267462668)) (node (lf 1728707) (lf 6420241642551826022428) (lf 1728707) (lf 1728707)) (node (lf 2056415) (lf 9371864829330008408128) (lf 2056415) (lf 2056415)) (node (lf 69826975260727) (lf 1130538762775740532) (lf 69826975260727) (lf 69826975260727)))) (node (node (node (lf 1204363) (lf 141304224555201) (lf 9445777875628221857800) (lf 1204363)) (node (lf 11611234445) (lf 107215269249088) (lf 8781695128555888640080) (lf 11611234445)) (node (lf 1053954476615417994) (lf 95669054717996) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 1597603) (lf 9371909876321398472788) (lf 1597603) (lf 1597603))) (node (node (lf 5167620109) (lf 3391803) (lf 9445471634152094990350) (lf 5167620109)) (node (lf 1499191) (lf 14228414548) (lf 1499191) (lf 1499191)) (node (lf 132506252353741) (lf 8855337970971087274030) (lf 132506252353741) (lf 132506252353741)) (node (lf 1941613) (lf 1130517865209397262) (lf 1941613) (lf 1941613))) (node (node (lf 117110136316053) (lf 3342697) (lf 7674737337554715590692) (lf 117110136316053)) (node (lf 8389107757) (lf 7084360455804573614104) (lf 8389107757) (lf 8389107757)) (node (lf 14430134471) (lf 9371954894725486215220) (lf 14430134471) (lf 14430134471)) (node (lf 141303419363537) (lf 1130534361507938372) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 532505) (lf 918820090991370268) (lf 9445795916415010439224) (lf 532505)) (node (lf 8412670170696942895236) (lf 783712102304301084) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 15101305045) (lf 9371954901322555981888) (lf 15101305045) (lf 15101305045)) (node (lf 1144050111280234678) (lf 7231790284410349322248) (lf 1144050111280234678) (lf 1144050111280234678)))) (node (node (node (lf 4630814725) (lf 3547567) (lf 9002677717688710758412) (lf 4630814725)) (node (lf 16040452267) (lf 1135014321366990912) (lf 9076843038133824847960) (lf 16040452267)) (node (lf 112713566560397) (lf 7822284272944942678060) (lf 112713566560397) (lf 112713566560397)) (node (lf 16443613413) (lf 9372026976508780085344) (lf 16443613413) (lf 16443613413))) (node (node (lf 918828892453707908) (lf 3293511) (lf 9076861011850404134926) (lf 918828892453707908)) (node (lf 1515577) (lf 1144037461594194016) (lf 1515577) (lf 1515577)) (node (lf 46734814781461) (lf 9371900848231422787630) (lf 46734814781461) (lf 46734814781461)) (node (lf 139104396091565) (lf 1130534358286712852) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 12282175623) (lf 3449251) (lf 7231952430489609371686) (lf 12282175623)) (node (lf 8523358271) (lf 9371810764144247308312) (lf 8523358271) (lf 8523358271)) (node (lf 53332287234073) (lf 9298059833138968330294) (lf 53332287234073) (lf 53332287234073)) (node (lf 7986896947) (lf 1130522267685158992) (lf 7986896947) (lf 7986896947))) (node (node (lf 12148121765) (lf 864785697394393132) (lf 9445669822222513602628) (lf 12148121765)) (node (lf 48933166964805) (lf 7822239228152575868956) (lf 48933166964805) (lf 48933166964805)) (node (lf 8523604047) (lf 117661166649416) (lf 8523604047) (lf 8523604047)) (node (lf 114852675792889672121417788) (lf 6789149491433807593480) (lf 114852675792889672121417788) (lf 114852675792889672121417788)))) (node (node (node (lf 2617368583) (lf 3195173) (lf 7305793435686459179020) (lf 2617368583)) (node (lf 1974465) (lf 1135017070347386952) (lf 1974465) (lf 1974465)) (node (lf 44535523106831) (lf 1008900880974069804) (lf 44535523106831) (lf 44535523106831)) (node (lf 7986798631) (lf 1130511267736879112) (lf 7986798631) (lf 7986798631))) (node (node (lf 1225023080049508360) (lf 3424597) (lf 8560172037099036901396) (lf 1225023080049508360)) (node (lf 106115288703129) (lf 1144052856904466556) (lf 106115288703129) (lf 106115288703129)) (node (lf 134705007239381) (lf 100067638165556) (lf 134705007239381) (lf 134705007239381)) (node (lf 69826438324271) (lf 1130537657895387172) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 5972893705) (lf 3539327) (lf 8781587019075087368230) (lf 5972893705)) (node (lf 8657575993) (lf 10201186328) (lf 8657575993) (lf 8657575993)) (node (lf 1008925627905638552) (lf 9371954895824997842998) (lf 1008925627905638552) (lf 1008925627905638552)) (node (lf 13724936101522781667380) (lf 1153059507812696152) (lf 13724936101522781667380) (lf 13724936101522781667380))) (node (node (lf 8486322024707295297670) (lf 107214061289518) (lf 9445840959008353992772) (lf 8486322024707295297670)) (node (lf 48933703852041) (lf 7896125283639350624284) (lf 48933703852041) (lf 48933703852041)) (node (lf 141302345490649) (lf 8855392030659290234956) (lf 141302345490649) (lf 141302345490649)) (node (lf 115457101795695841518534718) (lf 7674728314962298044424) (lf 115457101795695841518534718) (lf 115457101795695841518534718))))) (node (node (node (node (lf 548871) (lf 70926889525313) (lf 9002947931467330224136) (lf 548871)) (node (lf 11745452171) (lf 900819985864613942) (lf 9076861042636729712710) (lf 11745452171)) (node (lf 128107132035209) (lf 123155772080156) (lf 128107132035209) (lf 128107132035209)) (node (lf 1990885) (lf 14362001486) (lf 1990885) (lf 1990885))) (node (node (lf 13490004101) (lf 3522863) (lf 8707836057283482812428) (lf 13490004101)) (node (lf 101716973740181) (lf 123151745400899) (lf 101716973740181) (lf 101716973740181)) (node (lf 7583965263) (lf 100067235512366) (lf 7583965263) (lf 7583965263)) (node (lf 16175145189) (lf 1130533258238197772) (lf 16175145189) (lf 16175145189))) (node (node (lf 83418980840616371656237060) (lf 3490145) (lf 9445795896623801139220) (lf 83418980840616371656237060)) (node (lf 2056371) (lf 8855211858086892765208) (lf 2056371) (lf 2056371)) (node (lf 12618104419557713788998) (lf 1008905279020580916) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 70926084186217) (lf 1130534360702631992) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 120958896808084) (lf 10201096216) (lf 8560226100085774745656) (lf 120958896808084)) (node (lf 97926681115941660810297348) (lf 7527046286976412385308) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1126021967398977738) (lf 12885540928) (lf 1126021967398977738) (lf 1126021967398977738)) (node (lf 13798732086116386390102) (lf 6789032397843495747592) (lf 13798732086116386390102) (lf 13798732086116386390102)))) (node (node (node (lf 1597587) (lf 1157564759124213952) (lf 9445795890026731372552) (lf 1597587)) (node (lf 11611185293) (lf 963877535526600768) (lf 8781713142954398154832) (lf 11611185293)) (node (lf 59928820162573) (lf 8264952087519248678956) (lf 59928820162573) (lf 59928820162573)) (node (lf 7852597349) (lf 131955623329876) (lf 7852597349) (lf 7852597349))) (node (node (lf 95118293049483) (lf 3375425) (lf 8707745986390446866446) (lf 95118293049483)) (node (lf 65425170161703) (lf 1144030862041055299) (lf 65425170161703) (lf 65425170161703)) (node (lf 131956429430988) (lf 7822338317239982850094) (lf 131956429430988) (lf 131956429430988)) (node (lf 68727060930637) (lf 1130538755930636302) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 6641530511650192507012) (lf 3375473) (lf 7969930278730879074340) (lf 6641530511650192507012)) (node (lf 12953559197) (lf 7822230218754297856024) (lf 12953559197) (lf 12953559197)) (node (lf 16577650887) (lf 139650057355316) (lf 16577650887) (lf 16577650887)) (node (lf 132507057856721) (lf 1130538759554515012) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 303139) (lf 963856087936163868) (lf 8560181070686570725444) (lf 303139)) (node (lf 56630687899719) (lf 9297942725255005323292) (lf 56630687899719) (lf 56630687899719)) (node (lf 14832804045) (lf 138551351017536) (lf 14832804045) (lf 14832804045)) (node (lf 2056315) (lf 8559955857719852957704) (lf 2056315) (lf 2056315)))) (node (node (node (lf 13221568645) (lf 3293449) (lf 8707601870102859120652) (lf 13221568645)) (node (lf 16040452239) (lf 918844288233209928) (lf 9445840970003470270552) (lf 16040452239)) (node (lf 114912724033677) (lf 105564659515436) (lf 114912724033677) (lf 114912724033677)) (node (lf 16443547813) (lf 138554572243056) (lf 16443547813) (lf 16443547813))) (node (node (lf 11745222791) (lf 3440973) (lf 9445831922122285285390) (lf 11745222791)) (node (lf 35737953542169) (lf 16107724912) (lf 35737953542169) (lf 35737953542169)) (node (lf 51132995510293) (lf 8855446057362144362542) (lf 51132995510293) (lf 51132995510293)) (node (lf 9298240007368016167084) (lf 1130494776941264932) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 1499271) (lf 3391869) (lf 7674728331454972461094) (lf 1499271)) (node (lf 12953575607) (lf 918817892102406168) (lf 12953575607) (lf 12953575607)) (node (lf 12691792317210438467608) (lf 9298077847537477845046) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 16443662515) (lf 1071971068778758224) (lf 16443662515) (lf 16443662515))) (node (node (lf 8412526040113556504708) (lf 107213927071788) (lf 9002983993249698086980) (lf 8412526040113556504708)) (node (lf 57729796874311) (lf 7379562406379015110684) (lf 57729796874311) (lf 57729796874311)) (node (lf 17114587351) (lf 9298167929425630068808) (lf 17114587351) (lf 17114587351)) (node (lf 141304224653501) (lf 8707610875103090622472) (lf 141304224653501) (lf 141304224653501)))) (node (node (node (lf 1122439) (lf 3326245) (lf 7674737324360576057356) (lf 1122439)) (node (lf 12282405043) (lf 954875276826345539) (lf 12282405043) (lf 12282405043)) (node (lf 100949364644900102929465414) (lf 8855401020266358947884) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 15638257863) (lf 1130531058946473992) (lf 15638257863) (lf 15638257863))) (node (node (lf 12013707411) (lf 3473751) (lf 8560181044298291658772) (lf 12013707411)) (node (lf 516157) (lf 7084252369413516525592) (lf 516157) (lf 516157)) (node (lf 134704738771093) (lf 8855301945472603127860) (lf 134704738771093) (lf 134704738771093)) (node (lf 140203907735787) (lf 1130511269750145062) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 12416393365) (lf 774702703288090648) (lf 9076861025044543668262) (lf 12416393365)) (node (lf 12953559225) (lf 9298113859841822457880) (lf 12953559225) (lf 12953559225)) (node (lf 761931) (lf 139650191573046) (lf 761931) (lf 761931)) (node (lf 139104664576181) (lf 1130538761970434152) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 1908903) (lf 11677491246) (lf 8781587036667273412678) (lf 1908903)) (node (lf 119310502125765) (lf 9298077833243826683932) (lf 119310502125765) (lf 119310502125765)) (node (lf 141302345474257) (lf 8855401037858544992332) (lf 141302345474257) (lf 141302345474257)) (node (lf 141304358887647) (lf 8781532959386884407304) (lf 141304358887647) (lf 141304358887647))))) (node (node (node (node (lf 1138821) (lf 141304359002353) (lf 8707836055084459556872) (lf 1138821)) (node (lf 1417261) (lf 13087719478) (lf 9445840960107865620550) (lf 1417261)) (node (lf 8560226109437932765320) (lf 9298239962830412316700) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 1990887) (lf 1135030259721961550) (lf 1990887) (lf 1990887))) (node (node (lf 9597722763) (lf 3359031) (lf 8781713105571002810380) (lf 9597722763)) (node (lf 134702591025301) (lf 639043) (lf 134702591025301) (lf 134702591025301)) (node (lf 6510223437) (lf 8265006131814288850990) (lf 6510223437) (lf 6510223437)) (node (lf 7449976939) (lf 1130538755796418572) (lf 7449976939) (lf 7449976939))) (node (node (lf 99516339626131) (lf 3195235) (lf 7305658340891777351716) (lf 99516339626131)) (node (lf 4362575925) (lf 7084333434206809341976) (lf 4362575925) (lf 4362575925)) (node (lf 135804250415315) (lf 116560312827956) (lf 135804250415315) (lf 135804250415315)) (node (lf 13577380161132188991568) (lf 891820483057057819) (lf 13577380161132188991568) (lf 13577380161132188991568))) (node (node (lf 1826959) (lf 1144021517937393688) (lf 9445669815625443835960) (lf 1826959)) (node (lf 112713432342661) (lf 8264916049926136627228) (lf 112713432342661) (lf 112713432342661)) (node (lf 8389402717) (lf 9298113881832055013440) (lf 8389402717) (lf 8389402717)) (node (lf 13798732086115580952630) (lf 8707493781512778776584) (lf 13798732086115580952630) (lf 13798732086115580952630)))) (node (node (node (lf 1409359877) (lf 3187075) (lf 9445840926023005159432) (lf 1409359877)) (node (lf 130304812884133) (lf 1080969474624847936) (lf 9076870055333542608976) (lf 130304812884133)) (node (lf 100344237589254090412032012) (lf 9371756731943835041836) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 7315693605) (lf 8855446079352376918102) (lf 7315693605) (lf 7315693605))) (node (node (lf 112710479093893) (lf 3547567) (lf 8781587005880947834894) (lf 112710479093893)) (node (lf 12416639155) (lf 1135024762163740739) (lf 12416639155) (lf 12416639155)) (node (lf 5839167571) (lf 954858784151945262) (lf 5839167571) (lf 5839167571)) (node (lf 110016382146554406048989228) (lf 1130504671472320532) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 7822230220957683957892) (lf 3506545) (lf 9002947946860493013028) (lf 7822230220957683957892)) (node (lf 16980091061) (lf 7379562404179991855128) (lf 16980091061) (lf 16980091061)) (node (lf 48934106603593) (lf 8265006136212335362102) (lf 48934106603593) (lf 48934106603593)) (node (lf 16175177937) (lf 1130531063107223622) (lf 16175177937) (lf 16175177937))) (node (node (lf 1400995) (lf 10940022812) (lf 9076689904751377694788) (lf 1400995)) (node (lf 98531217821732469624815622) (lf 8264952078723155656732) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 14832738461) (lf 9298077857433082495048) (lf 14832738461) (lf 14832738461)) (node (lf 2072827) (lf 7231862342004387381256) (lf 2072827) (lf 2072827)))) (node (node (node (lf 11074183301) (lf 3408145) (lf 8707610877302113878028) (lf 11074183301)) (node (lf 12953444525) (lf 963880284506996808) (lf 9445804952201567518828) (lf 12953444525)) (node (lf 130305886822541) (lf 9371846803936382615596) (lf 130305886822541) (lf 130305886822541)) (node (lf 7449944167) (lf 137997836312584) (lf 7449944167) (lf 7449944167))) (node (node (lf 5435940877) (lf 3359055) (lf 7231952420594004721684) (lf 5435940877)) (node (lf 1405158271937314840) (lf 1144046255204073539) (lf 1405158271937314840) (lf 1405158271937314840)) (node (lf 102762974726248130400632852) (lf 131953073193006) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 9298240007367613317292) (lf 936838887815544859) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 1253401) (lf 3506557) (lf 9002893904764476096550) (lf 1253401)) (node (lf 12819292335) (lf 8855355973274968883224) (lf 12819292335) (lf 12819292335)) (node (lf 119311441764505) (lf 12214452278) (lf 119311441764505) (lf 119311441764505)) (node (lf 9224480056519836713138) (lf 1130538760359821392) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 10847144912193109418018) (lf 1080971124496269356) (lf 9003056050843736145988) (lf 10847144912193109418018)) (node (lf 57729259986953) (lf 8265006121918684200988) (lf 57729259986953) (lf 57729259986953)) (node (lf 6510338137) (lf 138551887888456) (lf 6510338137) (lf 6510338137)) (node (lf 9445872513899808129212) (lf 7231952413996934955016) (lf 9445872513899808129212) (lf 9445872513899808129212)))) (node (node (node (lf 13355835527) (lf 3309863) (lf 8781541968785162420236) (lf 13355835527)) (node (lf 8929043885775664726162) (lf 1080976068271767619) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 100949364644900102929432590) (lf 9298167914032467279916) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 16040911015) (lf 1130537656016338952) (lf 16040911015) (lf 16040911015))) (node (node (lf 14161436819) (lf 3277145) (lf 8560226080294565445652) (lf 14161436819)) (node (lf 516139) (lf 7822122132363240767512) (lf 516139) (lf 516139)) (node (lf 9003002018649834406084) (lf 7822320306140008218676) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 140203773452463) (lf 1130531060959739942) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 119307280490633) (lf 864774695835664408) (lf 7674728341350577111096) (lf 119307280490633)) (node (lf 1597507) (lf 123155503644696) (lf 1597507) (lf 1597507)) (node (lf 680011) (lf 109964048269376) (lf 680011) (lf 680011)) (node (lf 134705544077493) (lf 1130537662727225452) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 1908901) (lf 900818892459933748) (lf 8560262136579375169606) (lf 1908901)) (node (lf 128107132035271) (lf 1008892084881047580) (lf 128107132035271) (lf 128107132035271)) (node (lf 1153045214564942040) (lf 9298167931624653324364) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 9445881521099734106302) (lf 7674737322161552801800) (lf 9445881521099734106302) (lf 9445881521099734106302))))) (node (node (node (node (lf 1138823) (lf 141304358904001) (lf 9445705818034183798792) (lf 1138823)) (node (lf 11068532865973856059428) (lf 918839882200670272) (lf 9002983999846767853648) (lf 11068532865973856059428)) (node (lf 5302231115) (lf 9372080982320913285148) (lf 5302231115) (lf 5302231115)) (node (lf 1925315) (lf 16912449614) (lf 1925315) (lf 1925315))) (node (node (lf 13624270987) (lf 3211577) (lf 9076870017950147264524) (lf 13624270987)) (node (lf 9002857885867424759956) (lf 139646433083459) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 7583965257) (lf 9371810776238875213870) (lf 7583965257) (lf 7583965257)) (node (lf 15906726059) (lf 1130494775464869902) (lf 15906726059) (lf 15906726059))) (node (node (lf 99516339658901) (lf 3211625) (lf 7674728330355460833316) (lf 99516339658901)) (node (lf 4094074925) (lf 8264925054926368129048) (lf 4094074925) (lf 4094074925)) (node (lf 135804250415303) (lf 9371909858729212428340) (lf 135804250415303) (lf 135804250415303)) (node (lf 16175194349) (lf 1130517868833275972) (lf 16175194349) (lf 16175194349))) (node (node (lf 6509797401) (lf 864780749122306076) (lf 9076843020541638803512) (lf 6509797401)) (node (lf 125908377182341) (lf 6641611578635998052380) (lf 125908377182341) (lf 125908377182341)) (node (lf 6241820701) (lf 9371909865326282195008) (lf 6241820701) (lf 6241820701)) (node (lf 140204310323383) (lf 8781289765007005958152) (lf 140204310323383) (lf 140204310323383)))) (node (node (node (lf 2483134469) (lf 3416479) (lf 7305577262904345001996) (lf 2483134469)) (node (lf 61026049810471) (lf 12885450816) (lf 9445840965605423759440) (lf 61026049810471)) (node (lf 114912724082885) (lf 8855256905078282829868) (lf 114912724082885) (lf 114912724082885)) (node (lf 15906709733) (lf 138552827412566) (lf 15906709733) (lf 15906709733))) (node (node (lf 918820095354028164) (lf 3293509) (lf 8707836058382994440206) (lf 918820095354028164)) (node (lf 16577405111) (lf 15033720928) (lf 16577405111) (lf 16577405111)) (node (lf 14295916691) (lf 1135002771931119662) (lf 14295916691) (lf 14295916691)) (node (lf 139104127639725) (lf 1130517865612050452) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 14429659283) (lf 3342709) (lf 9003074047650059616292) (lf 14429659283)) (node (lf 9298023808193998979228) (lf 8265006119719660945432) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 48934106505241) (lf 7896107283534492270646) (lf 48934106505241) (lf 48934106505241)) (node (lf 17248952529) (lf 1130537660177088582) (lf 17248952529) (lf 17248952529))) (node (node (lf 10773348927599370608674) (lf 1134992876326379548) (lf 8707800059272789360708) (lf 10773348927599370608674)) (node (lf 8486466154191170060422) (lf 9371756723147742019612) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 6510338127) (lf 1135017065582280776) (lf 6510338127) (lf 6510338127)) (node (lf 2072701) (lf 8560027915313891016712) (lf 2072701) (lf 2072701)))) (node (node (node (lf 1105927) (lf 3277077) (lf 7969822179145682452492) (lf 1105927)) (node (lf 16174817455) (lf 13422362691) (lf 16174817455) (lf 16174817455)) (node (lf 8707854109071898132620) (lf 112161729380396) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 7986864231) (lf 1130484879457419272) (lf 7986864231) (lf 7986864231))) (node (node (lf 106505) (lf 3490127) (lf 8707691946493453205524) (lf 106505)) (node (lf 12953526455) (lf 17046986878) (lf 12953526455) (lf 12953526455)) (node (lf 134704470319301) (lf 9372080992216517935150) (lf 134704470319301) (lf 134704470319301)) (node (lf 69826572574799) (lf 1130531060825522212) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 31337759285257) (lf 3408255) (lf 9002902911963730853926) (lf 31337759285257)) (node (lf 17114325167) (lf 954846689524039704) (lf 17114325167) (lf 17114325167)) (node (lf 123709622493337) (lf 9371909859828724056118) (lf 123709622493337) (lf 123709622493337)) (node (lf 64329148440629) (lf 1130534362850115672) (lf 64329148440629) (lf 64329148440629))) (node (node (lf 12282355879) (lf 1135014320024813612) (lf 9076861041537218084932) (lf 12282355879)) (node (lf 57730333745221) (lf 9371810766343270563868) (lf 57730333745221) (lf 57730333745221)) (node (lf 8657838169) (lf 1008918473160114252) (lf 8657838169) (lf 8657838169)) (node (lf 69826975227967) (lf 8560117987306438590472) (lf 69826975227967) (lf 69826975227967)))) (node (node (node (lf 1122313) (lf 3457325) (lf 7969930265536739541004) (lf 1122313)) (node (lf 64324987412517) (lf 13691805772) (lf 64324987412517) (lf 64324987412517)) (node (lf 53331750412365) (lf 138550008840236) (lf 53331750412365) (lf 53331750412365)) (node (lf 9076870068535266164902) (lf 1130484879725854732) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 46731190542357) (lf 3440987) (lf 9076734914359372414996) (lf 46731190542357)) (node (lf 1564861) (lf 9297861658262689251352) (lf 1564861) (lf 1564861)) (node (lf 9003002017000365523092) (lf 9371846808334429126708) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 1144046262788374702) (lf 1130538757541249062) (lf 1144046262788374702) (lf 1144046262788374702))) (node (node (lf 237595) (lf 918841536568459288) (lf 9076680890955053170744) (lf 237595)) (node (lf 680003) (lf 9372026936926361485336) (lf 680003) (lf 680003)) (node (lf 1810635) (lf 8265060184905422045248) (lf 1810635) (lf 1810635)) (node (lf 1103514964915290292) (lf 1153059509154873452) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 15637880969) (lf 954870335466537012) (lf 9076770970644182138950) (lf 15637880969)) (node (lf 119311039013061) (lf 1144000075715428380) (lf 119311039013061) (lf 119311039013061)) (node (lf 843877) (lf 139651667968076) (lf 843877) (lf 843877)) (node (lf 2105473) (lf 8781541966586139164680) (lf 2105473) (lf 2105473)))))) (node (node (node (node (node (lf 155653) (lf 70927023743041) (lf 8560226073697495678984) (lf 155653)) (node (lf 11745468587) (lf 12080144436) (lf 9076843028238220197958) (lf 11745468587)) (node (lf 128106595131529) (lf 9371900838335818137628) (lf 128106595131529) (lf 128106595131529)) (node (lf 106994141370981130044981282) (lf 1135023662652096590) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 13490004103) (lf 3440943) (lf 9076734909961325903884) (lf 13490004103)) (node (lf 93091568025198314593337380) (lf 116553870327875) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 5436465225) (lf 98967723868206) (lf 5436465225) (lf 5436465225)) (node (lf 1621357445551800392) (lf 1130512367516958732) (lf 1621357445551800392) (lf 1621357445551800392))) (node (node (lf 83418980732527781374738436) (lf 3408225) (lf 9445777882225291624468) (lf 83418980732527781374738436)) (node (lf 1564843) (lf 774702704026288152) (lf 1564843) (lf 1564843)) (node (lf 103367511432038939215151174) (lf 9298077846437966217268) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 70926084202605) (lf 1130522266074546232) (lf 70926084202605) (lf 70926084202605))) (node (node (lf 103914386137229) (lf 1008895936929988632) (lf 9076689898154307928120) (lf 103914386137229)) (node (lf 1613893) (lf 6641602571436743295004) (lf 1613893) (lf 1613893)) (node (lf 1728715) (lf 954868679756595264) (lf 1728715) (lf 1728715)) (node (lf 65428660084791) (lf 1153059509691744372) (lf 65428660084791) (lf 65428660084791)))) (node (node (node (lf 1335435) (lf 141303419248833) (lf 8781713103371979554824) (lf 1335435)) (node (lf 15906218155) (lf 954868685058244672) (lf 9003056057440805912656) (lf 15906218155)) (node (lf 1679437) (lf 7084360466799689891884) (lf 1679437) (lf 1679437)) (node (lf 8929278100447367282850) (lf 8855446078252865290324) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 5167751181) (lf 3473723) (lf 9445480641351349747726) (lf 5167751181)) (node (lf 31339772796967) (lf 14227767363) (lf 31339772796967) (lf 31339772796967)) (node (lf 132506252353737) (lf 109962840309806) (lf 132506252353737) (lf 132506252353737)) (node (lf 68727060930667) (lf 1130522263255973902) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 99516339626117) (lf 3244397) (lf 7969885242734605287460) (lf 99516339626117)) (node (lf 8389107741) (lf 7379508360984463310872) (lf 8389107741) (lf 8389107741)) (node (lf 16577650899) (lf 131953475846196) (lf 16577650899) (lf 16577650899)) (node (lf 17248952559) (lf 1098986069003108379) (lf 17248952559) (lf 17248952559))) (node (node (lf 794649) (lf 918841536836894748) (lf 9445840952411284226104) (lf 794649)) (node (lf 8412670172895966150788) (lf 7822203199355556839452) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 15101305037) (lf 131954281152576) (lf 15101305037) (lf 15101305037)) (node (lf 1112522164304265398) (lf 7305577260705321746440) (lf 1112522164304265398) (lf 1112522164304265398)))) (node (node (node (lf 9463472261) (lf 3383707) (lf 7305649320498383061004) (lf 9463472261)) (node (lf 11745419407) (lf 1144019869408149568) (lf 9445777919608686968920) (lf 11745419407)) (node (lf 130305886871693) (lf 7896071249239915102252) (lf 130305886871693) (lf 130305886871693)) (node (lf 15906676933) (lf 138553498501216) (lf 15906676933) (lf 15906676933))) (node (node (lf 1171471) (lf 3342663) (lf 9445795893325266255886) (lf 1171471)) (node (lf 35737953558581) (lf 1144037459110920259) (lf 35737953558581) (lf 35737953558581)) (node (lf 64327403610181) (lf 8855401021365870575662) (lf 64327403610181) (lf 64327403610181)) (node (lf 139104127590605) (lf 1130537656821645332) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 14429905049) (lf 3187075) (lf 7305739406784581795878) (lf 14429905049)) (node (lf 4228309039) (lf 900803493592891416) (lf 4228309039) (lf 4228309039)) (node (lf 12691792317210438565960) (lf 9371846809433940754486) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 111830139851395719213236274) (lf 1130531063778312272) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 15369347237) (lf 864785690951942188) (lf 8560262135479863541828) (lf 15369347237)) (node (lf 57729259987013) (lf 8264961085922410414108) (lf 57729259987013) (lf 57729259987013)) (node (lf 15101321431) (lf 9298122893429356281928) (lf 15101321431) (lf 15101321431)) (node (lf 114852565098911132447113276) (lf 7231871349203642138632) (lf 114852565098911132447113276) (lf 114852565098911132447113276)))) (node (node (node (lf 4764852231) (lf 3227941) (lf 7969876222341210996748) (lf 4764852231)) (node (lf 131954281660588) (lf 1144024264971190339) (lf 131954281660588) (lf 131954281660588)) (node (lf 61028197556295) (lf 8265096202707324796972) (lf 61028197556295) (lf 61028197556295)) (node (lf 6912794663) (lf 1130512367248523272) (lf 6912794663) (lf 6912794663))) (node (node (lf 1204243) (lf 3359063) (lf 9445615752638705991700) (lf 1204243)) (node (lf 12416622745) (lf 6346382606463792283672) (lf 12416622745) (lf 12416622745)) (node (lf 121510599237781) (lf 7527136372163099492404) (lf 121510599237781) (lf 121510599237781)) (node (lf 61030076637231) (lf 1130538757407031332) (lf 61030076637231) (lf 61030076637231))) (node (node (lf 5973155865) (lf 3244417) (lf 9002947947960004640806) (lf 5973155865)) (node (lf 11806492703664705601592) (lf 1134990677303214104) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 977398781112287384) (lf 131953610063926) (lf 977398781112287384) (lf 977398781112287384)) (node (lf 13724904574675183108148) (lf 1130533264412213352) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 1368229) (lf 954858784151855150) (lf 7969930297422576746566) (lf 1368229)) (node (lf 57729796874249) (lf 8265060165114212745244) (lf 57729796874249) (lf 57729796874249)) (node (lf 141302345490641) (lf 116561923440716) (lf 141302345490641) (lf 141302345490641)) (node (lf 141304358953199) (lf 7969876220142187741192) (lf 141304358953199) (lf 141304358953199))))) (node (node (node (node (lf 155659) (lf 70926889394241) (lf 9076734907762302648328) (lf 155659)) (node (lf 15772016811) (lf 1008906383028650038) (lf 9445795924111591833670) (lf 15772016811)) (node (lf 128107668906121) (lf 9298167905236374257692) (lf 128107668906121) (lf 128107668906121)) (node (lf 1876163) (lf 1144031961552699470) (lf 1876163) (lf 1876163))) (node (node (lf 13490135177) (lf 3391797) (lf 8781623033578455236620) (lf 13490135177)) (node (lf 99517816152213) (lf 131948912164931) (lf 99517816152213) (lf 99517816152213)) (node (lf 62127843418185) (lf 7527136368864564609070) (lf 62127843418185) (lf 62127843418185)) (node (lf 15638241481) (lf 1130534357749841932) (lf 15638241481) (lf 15638241481))) (node (node (lf 86321931657363) (lf 3514795) (lf 9445831925420820168724) (lf 86321931657363)) (node (lf 2056363) (lf 94568200896536) (lf 2056363) (lf 2056363)) (node (lf 12618104422856315822150) (lf 12080234548) (lf 12618104422856315822150) (lf 12618104422856315822150)) (node (lf 62129722695761) (lf 1130537659237564472) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 120958896808076) (lf 13087473688) (lf 8707800052675719594040) (lf 120958896808076)) (node (lf 97926681115943859833552900) (lf 774704903049543708) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1810525) (lf 1135012667535769664) (lf 1810525) (lf 1810525)) (node (lf 13798732086116386390070) (lf 7305541231908302716936) (lf 13798732086116386390070) (lf 13798732086116386390070)))) (node (node (node (lf 7158066364012550996100) (lf 9482770506746634698944) (lf 9076870015751124008968) (lf 7158066364012550996100)) (node (lf 15906218149) (lf 1008911880586788928) (lf 9003074071839315427408) (lf 15906218149)) (node (lf 59929625468997) (lf 8855247897879028072492) (lf 59929625468997) (lf 59929625468997)) (node (lf 7047258181) (lf 138552693194836) (lf 7047258181) (lf 7047258181))) (node (node (lf 112710479093899) (lf 3408193) (lf 8781532962685419290638) (lf 112710479093899)) (node (lf 11437260579666835947558) (lf 1080981565829988419) (lf 11437260579666835947558) (lf 11437260579666835947558)) (node (lf 131956429430984) (lf 8265060175009817395246) (lf 131956429430984) (lf 131956429430984)) (node (lf 68727060930605) (lf 1153059502846640142) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 7822122132367603810436) (lf 3408241) (lf 8560226089090658467876) (lf 7822122132367603810436)) (node (lf 16980123837) (lf 98966247473176) (lf 16980123837) (lf 16980123837)) (node (lf 9076798002144061571270) (lf 9372080995515052818484) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 16175177961) (lf 1153059506470518852) (lf 16175177961) (lf 16175177961))) (node (node (lf 319523) (lf 1008913529384468508) (lf 8707755023276515573828) (lf 319523)) (node (lf 47833655336967) (lf 7084360458003596869660) (lf 47833655336967) (lf 47833655336967)) (node (lf 16980353237) (lf 139650862661696) (lf 16980353237) (lf 16980353237)) (node (lf 1024123) (lf 8707529810309797806088) (lf 1024123) (lf 1024123)))) (node (node (node (lf 10000375941) (lf 3326217) (lf 6789149493632830849036) (lf 10000375941)) (node (lf 131403384971407) (lf 109956397858883) (lf 9076861061328427384936) (lf 131403384971407)) (node (lf 130306155323533) (lf 9298023798844391161900) (lf 130306155323533) (lf 130306155323533)) (node (lf 15369543845) (lf 139654083887216) (lf 15369543845) (lf 15369543845))) (node (node (lf 95667109314694) (lf 3457357) (lf 9445840929321540042766) (lf 95667109314694)) (node (lf 1405158271937331252) (lf 1135039058432458864) (lf 1405158271937331252) (lf 1405158271937331252)) (node (lf 64327135043605) (lf 123156980039726) (lf 64327135043605) (lf 64327135043605)) (node (lf 8855504637150434525356) (lf 1130504672546062372) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 1761415) (lf 3416479) (lf 7969876236634862157862) (lf 1761415)) (node (lf 12953575599) (lf 7822338305145354944536) (lf 12953575599) (lf 12953575599)) (node (lf 12691792317210304249880) (lf 954863182198456374) (lf 12691792317210304249880) (lf 12691792317210304249880)) (node (lf 16577880275) (lf 1130534362313244752) (lf 16577880275) (lf 16577880275))) (node (node (lf 1368103) (lf 954857684640227372) (lf 9076770969544670511172) (lf 1368103)) (node (lf 44535120453641) (lf 7527136358968959959068) (lf 44535120453641) (lf 44535120453641)) (node (lf 1827031) (lf 131954818023496) (lf 1827031) (lf 1827031)) (node (lf 9445872513900345131228) (lf 9002758780282980319240) (lf 9445872513900345131228) (lf 9445872513900345131228)))) (node (node (node (lf 13355786375) (lf 3162407) (lf 7969885229540465754124) (lf 13355786375)) (node (lf 12148170899) (lf 954875284275494988) (lf 12148170899) (lf 12148170899)) (node (lf 100948774286038799349235726) (lf 117659287601196) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 15638257831) (lf 1130533257969762312) (lf 15638257831) (lf 15638257831))) (node (node (lf 14161191059) (lf 3490135) (lf 8707754996888236507156) (lf 14161191059)) (node (lf 499755) (lf 7379400274593406222360) (lf 499755) (lf 499755)) (node (lf 134705007206597) (lf 105565196386356) (lf 134705007206597) (lf 134705007206597)) (node (lf 140203907735783) (lf 1130512369261789222) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 14563877013) (lf 810737553325326360) (lf 9445795906519405789222) (lf 14563877013)) (node (lf 17248559293) (lf 117657945423896) (lf 17248559293) (lf 17248559293)) (node (lf 761883) (lf 7527172407557188288576) (lf 761883) (lf 761883)) (node (lf 139104664461525) (lf 1153059508886437992) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 12416508041) (lf 13087653934) (lf 9002947965552190685254) (lf 12416508041)) (node (lf 128106595147973) (lf 9371864809538799108124) (lf 128106595147973) (lf 128106595147973)) (node (lf 141302345441489) (lf 117661435084876) (lf 141302345441489) (lf 141302345441489)) (node (lf 140204310388959) (lf 9002893888271801679880) (lf 140204310388959) (lf 140204310388959))))) (node (node (node (node (lf 1204357) (lf 141304359002337) (lf 8781623031379431981064) (lf 1204357)) (node (lf 24741897609229) (lf 900825483422752832) (lf 8560262142076933308496) (lf 24741897609229)) (node (lf 8560262138234951729288) (lf 9372026939125384740892) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 1892547) (lf 1144037459110920270) (lf 1892547) (lf 1892547))) (node (node (lf 11476770955) (lf 3424567) (lf 9003074034455920082956) (lf 11476770955)) (node (lf 134702322458773) (lf 1597518) (lf 134702322458773) (lf 134702322458773)) (node (lf 7583965261) (lf 8855301942174068244526) (lf 7583965261) (lf 7583965261)) (node (lf 7449960491) (lf 1153059502712422412) (lf 7449960491) (lf 7449960491))) (node (node (lf 117108525670547) (lf 3309923) (lf 7674593222366639472676) (lf 117108525670547)) (node (lf 4362575917) (lf 7527055291976643887128) (lf 4362575917) (lf 4362575917)) (node (lf 14564384979) (lf 9298113875234985246772) (lf 14564384979) (lf 14564384979)) (node (lf 132507192107241) (lf 1130512371275055172) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 14899724430) (lf 774708756574732316) (lf 8560262128882793775160) (lf 14899724430)) (node (lf 117111478853765) (lf 8855211860285916020764) (lf 117111478853765) (lf 117111478853765)) (node (lf 6510321693) (lf 9371900858127027437632) (lf 6510321693) (lf 6510321693)) (node (lf 140204310421719) (lf 9002641686692668473352) (lf 140204310421719) (lf 140204310421719)))) (node (node (node (lf 2483101701) (lf 3285391) (lf 8707502790911056789516) (lf 2483101701)) (node (lf 130303739076749) (lf 1080969471201927232) (lf 9445804936808404729936) (lf 130303739076749)) (node (lf 100344827885064449117683724) (lf 7084369473998944649260) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 7852564549) (lf 123159664394326) (lf 7852564549) (lf 7852564549))) (node (node (lf 112711552835717) (lf 3178821) (lf 9076734911060837531662) (lf 112711552835717)) (node (lf 12819308727) (lf 1144031961552699459) (lf 12819308727) (lf 12819308727)) (node (lf 7718232147) (lf 963865983540903982) (lf 7718232147) (lf 7718232147)) (node (lf 139104396091627) (lf 882786895388696596) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 7822230220957885309060) (lf 3424627) (lf 9076734923155465437220) (lf 7822230220957885309060)) (node (lf 12684992669) (lf 7527136356769936703512) (lf 12684992669) (lf 12684992669)) (node (lf 48934106603545) (lf 105565330604086) (lf 48934106603545) (lf 48934106603545)) (node (lf 141303419314385) (lf 1130533262130511942) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 1466531) (lf 10469531676) (lf 9445624786226239815748) (lf 1466531)) (node (lf 1035945575462789314) (lf 8855247889082935050268) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 16980353181) (lf 963880277192065096) (lf 16980353181) (lf 16980353181)) (node (lf 2089211) (lf 7305649318299359805448) (lf 2089211) (lf 2089211)))) (node (node (node (lf 13221666949) (lf 3457297) (lf 7231952416195958210572) (lf 13221666949)) (node (lf 16174669997) (lf 1080973872671359048) (lf 9076897092324469669996) (lf 16174669997)) (node (lf 8707854109071898132676) (lf 7822338316140471222316) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 7986815079) (lf 138004682096667) (lf 7986815079) (lf 7986815079))) (node (node (lf 122889) (lf 3408207) (lf 7305739396888977145876) (lf 122889)) (node (lf 106115288719541) (lf 16912769148) (lf 106115288719541) (lf 106115288719541)) (node (lf 119311307530437) (lf 9298239972726016966702) (lf 119311307530437) (lf 119311307530437)) (node (lf 1957999) (lf 936838890701586468) (lf 1957999) (lf 1957999))) (node (node (lf 1677893641) (lf 3539325) (lf 9445615762534310641702) (lf 1677893641)) (node (lf 1564855) (lf 112160387203096) (lf 1564855) (lf 1564855)) (node (lf 123709622509769) (lf 8265096208204882935862) (lf 123709622509769) (lf 123709622509769)) (node (lf 2007157) (lf 1153059507275825232) (lf 2007157) (lf 2007157))) (node (node (lf 10847144907794593103878) (lf 11544059948) (lf 9076843027138708570180) (lf 10847144907794593103878)) (node (lf 48933703852101) (lf 8855301932278463594524) (lf 48933703852101) (lf 48933703852101)) (node (lf 6510321753) (lf 139651399532616) (lf 6510321753) (lf 6510321753)) (node (lf 9335178535360133824700) (lf 7305739390291907379208) (lf 9335178535360133824700) (lf 9335178535360133824700)))) (node (node (node (lf 1368199) (lf 3326247) (lf 9002902897670079692812) (lf 1368199)) (node (lf 1482805) (lf 1080976073842098252) (lf 1482805) (lf 1482805)) (node (lf 100949364644899552838074382) (lf 9371954890327439704108) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 16577781959) (lf 1130538755527983112) (lf 16577781959) (lf 16577781959))) (node (node (lf 1220629) (lf 3342681) (lf 8707800032884510294036) (lf 1220629)) (node (lf 516123) (lf 8264843990133075312664) (lf 516123) (lf 516123)) (node (lf 8117540287063797563540) (lf 7896107282434980642868) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 1144046262788374758) (lf 1130533259983028262) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 119309428007061) (lf 878307490654584856) (lf 7969876246530466807864) (lf 119309428007061)) (node (lf 565315) (lf 9298167903037351002136) (lf 565315) (lf 565315)) (node (lf 104576584825608356753915930) (lf 9371846814931498893376) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 1135041812513980628) (lf 1108015258624950299) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 1515657) (lf 918833285130903604) (lf 8707836089169320017990) (lf 1515657)) (node (lf 114912455614601) (lf 1080949679992717340) (lf 114912455614601) (lf 114912455614601)) (node (lf 1153045214564942032) (lf 9371954907919625748556) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 9445881521099733975230) (lf 7969885227341442498568) (lf 9445881521099733975230) (lf 9445881521099733975230))))) (node (node (node (node (lf 1204359) (lf 141304358772929) (lf 8707908112678497615880) (lf 1204359)) (node (lf 11068532865973856059404) (lf 918841539252813888) (lf 9076770976141740277840) (lf 11068532865973856059404)) (node (lf 15772262603) (lf 783720898397323308) (lf 15772262603) (lf 15772262603)) (node (lf 1925283) (lf 17046683726) (lf 1925283) (lf 1925283))) (node (node (lf 909820592747806859) (lf 3277113) (lf 9445804899425009385484) (lf 909820592747806859)) (node (lf 9002839869819446395028) (lf 139651063988302) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 7584096337) (lf 900815588220796974) (lf 7584096337) (lf 7584096337)) (node (lf 16040943819) (lf 1130504671069667342) (lf 16040943819) (lf 16040943819))) (node (node (lf 117108525703317) (lf 3228009) (lf 7969876235535350530084) (lf 117108525703317)) (node (lf 4094074909) (lf 95667712540696) (lf 4094074909) (lf 4094074909)) (node (lf 14564384967) (lf 8855446060660679245876) (lf 14564384967) (lf 14564384967)) (node (lf 141303419363561) (lf 1130522266879852612) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 532509) (lf 864776894858919964) (lf 9445777902016500924472) (lf 532509)) (node (lf 8412670172896167502018) (lf 6715398554930970476572) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 8389369933) (lf 8855446067257749012544) (lf 8389369933) (lf 8389369933)) (node (lf 140204310192311) (lf 9076437670186895654920) (lf 140204310192311) (lf 140204310192311)))) (node (node (node (lf 4630618117) (lf 3449251) (lf 7674512144379207122956) (lf 4630618117)) (node (lf 61026049777679) (lf 13087801408) (lf 8707908156658962727000) (lf 61026049777679)) (node (lf 130306155323595) (lf 100067101294636) (lf 130306155323595) (lf 130306155323595)) (node (lf 16443580645) (lf 139652339056726) (lf 16443580645) (lf 16443580645))) (node (node (lf 918828891447050372) (lf 3342661) (lf 8781623034677966864398) (lf 918828891447050372)) (node (lf 16577388723) (lf 15033172035) (lf 16577388723) (lf 16577388723)) (node (lf 14430134419) (lf 1144009971320078382) (lf 14430134419) (lf 14430134419)) (node (lf 139104396091621) (lf 1130522263658627092) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 1253511) (lf 3162487) (lf 9076861023945032040484) (lf 1253511)) (node (lf 1564735) (lf 8855301930079440338968) (lf 1564735) (lf 1564735)) (node (lf 53332287332425) (lf 8265042165009354391606) (lf 53332287332425) (lf 53332287332425)) (node (lf 9445818464107210014928) (lf 1130538759688732742) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 10773348923200854310916) (lf 1135014318951071772) (lf 8781587035567761784900) (lf 10773348923200854310916)) (node (lf 1035945575395639430) (lf 7084369465202851627036) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 8523620447) (lf 1144024264971239496) (lf 8523620447) (lf 8523620447)) (node (lf 70926889558125) (lf 8707601867903835865096) (lf 70926889558125) (lf 70926889558125)))) (node (node (node (lf 1006706695) (lf 3490077) (lf 8560117989505461846028) (lf 1006706695)) (node (lf 1581229) (lf 13423370312) (lf 1581229) (lf 1581229)) (node (lf 8707854107422429315212) (lf 9298077842039919706156) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 7449927751) (lf 1130493675550572552) (lf 7449927751) (lf 7449927751))) (node (node (lf 5435924489) (lf 3539279) (lf 7305793440084505690132) (lf 5435924489)) (node (lf 106115288719513) (lf 17046683715) (lf 106115288719513) (lf 106115288719513)) (node (lf 117112149942421) (lf 7379517383576880857140) (lf 117112149942421) (lf 117112149942421)) (node (lf 69826572574767) (lf 1062939679260966939) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 48929945329673) (lf 3441023) (lf 9445624769733565399078) (lf 48929945329673)) (node (lf 2089151) (lf 963853888912998424) (lf 2089151) (lf 2089151)) (node (lf 119311307448473) (lf 8855446061760190873654) (lf 119311307448473) (lf 119311307448473)) (node (lf 68727329300533) (lf 1098997064119549979) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 11745419399) (lf 1144021519279570988) (lf 9445795923012080205892) (lf 11745419399)) (node (lf 48933166948361) (lf 109961632350236) (lf 48933166948361) (lf 48933166948361)) (node (lf 8657838161) (lf 13690847308) (lf 8657838161) (lf 8657838161)) (node (lf 115457138711704186634747998) (lf 8707691939896383438856) (lf 115457138711704186634747998) (lf 115457138711704186634747998)))) (node (node (node (lf 4899020805) (lf 3506477) (lf 8560226075896518934540) (lf 4899020805)) (node (lf 31339638464533) (lf 1135019264605519939) (lf 31339638464533) (lf 31339638464533)) (node (lf 62127843434573) (lf 139649520484396) (lf 62127843434573) (lf 62127843434573)) (node (lf 1908841) (lf 1130493675819008012) (lf 1908841) (lf 1908841))) (node (node (lf 46732801155093) (lf 3473755) (lf 9445669795834234535956) (lf 46732801155093)) (node (lf 1548467) (lf 9371648634557661675544) (lf 1548467) (lf 1548467)) (node (lf 9003002018649834291348) (lf 918833285265195060) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 1144046262788341934) (lf 1153059504457252902) (lf 1144046262788341934) (lf 1144046262788341934))) (node (node (lf 221203) (lf 83568118751256) (lf 9445615772429915291704) (lf 221203)) (node (lf 1614019) (lf 138548666662936) (lf 1614019) (lf 1614019)) (node (lf 2056413) (lf 8855355995265201438784) (lf 2056413) (lf 2056413)) (node (lf 9298262528114529304756) (lf 1130537662861443182) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 1044936279761125512) (lf 963869282075697204) (lf 9445705852119044259910) (lf 1044936279761125512)) (node (lf 128107132035269) (lf 7896161312436369653788) (lf 128107132035269) (lf 128107132035269)) (node (lf 942181) (lf 9372081008709192351820) (lf 942181) (lf 942181)) (node (lf 70927023841393) (lf 9002902895471056437256) (lf 70927023841393) (lf 70927023841393)))))) (node (node (node (node (node (lf 548869) (lf 70927023611969) (lf 8707800026287440527368) (lf 548869)) (node (lf 11611234443) (lf 13087703092) (lf 9445777909713082318918) (lf 11611234443)) (node (lf 128107668971721) (lf 117658213859356) (lf 128107668971721) (lf 128107668971721)) (node (lf 1892581) (lf 1008923970718318670) (lf 1892581) (lf 1892581))) (node (node (lf 10268778629) (lf 3457327) (lf 9445669791436188024844) (lf 10268778629)) (node (lf 93091568025198314593337364) (lf 117653516173379) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 62128917192783) (lf 7084369475098456277038) (lf 62128917192783) (lf 62128917192783)) (node (lf 1621357445551784008) (lf 1130522263121756172) (lf 1621357445551784008) (lf 1621357445551784008))) (node (node (lf 83418980840616371656237074) (lf 3440993) (lf 9003074038853966594068) (lf 83418980840616371656237074)) (node (lf 2056383) (lf 7822194189957278826520) (lf 2056383) (lf 2056383)) (node (lf 12617996333166656897094) (lf 9371864822732938641460) (lf 12617996333166656897094) (lf 12617996333166656897094)) (node (lf 70926084202601) (lf 1130531062167699512) (lf 70926084202601) (lf 70926084202601))) (node (node (lf 103364630315148) (lf 1080947480969371672) (lf 9445624779629170049080) (lf 103364630315148)) (node (lf 46734412161093) (lf 6715389547731715719196) (lf 46734412161093) (lf 46734412161093)) (node (lf 2056403) (lf 1008911876090347584) (lf 2056403) (lf 2056403)) (node (lf 69826975031351) (lf 1153056753127964699) (lf 69826975031351) (lf 69826975031351)))) (node (node (node (lf 1597579) (lf 1157564759124345056) (lf 9003074032256896827400) (lf 1597579)) (node (lf 130303739125925) (lf 954868679756505152) (lf 9076843033735778336848) (lf 130303739125925)) (node (lf 59928820162629) (lf 7527082324569524437036) (lf 59928820162629) (lf 59928820162629)) (node (lf 1876069) (lf 123159530176596) (lf 1876069) (lf 1876069))) (node (node (lf 42334217805837) (lf 3522875) (lf 9445561706144642564110) (lf 42334217805837)) (node (lf 65424767508519) (lf 14228676692) (lf 65424767508519) (lf 65424767508519)) (node (lf 123159329734856) (lf 9371846805035894243374) (lf 123159329734856) (lf 123159329734856)) (node (lf 68726792478765) (lf 1130531059349127182) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 117108525670533) (lf 3162479) (lf 8560181053094384680996) (lf 117108525670533)) (node (lf 12953559221) (lf 7527082313574408159256) (lf 12953559221) (lf 12953559221)) (node (lf 135804653068487) (lf 9298239976024551850036) (lf 135804653068487) (lf 135804653068487)) (node (lf 16175194321) (lf 1130537660042870852) (lf 16175194321) (lf 16175194321))) (node (node (lf 6510092313) (lf 85767142006812) (lf 7674737355146901635140) (lf 6510092313)) (node (lf 1630279) (lf 8264925057125391384604) (lf 1630279) (lf 1630279)) (node (lf 16980386013) (lf 9298239982621621616704) (lf 16980386013) (lf 16980386013)) (node (lf 1144050110474928310) (lf 7674512142180183867400) (lf 1144050110474928310) (lf 1144050110474928310)))) (node (node (node (lf 10000343173) (lf 3178761) (lf 7674584201973245181964) (lf 10000343173)) (node (lf 16040452263) (lf 1144019866924638272) (lf 9076861052532334362712) (lf 16040452263)) (node (lf 121510062301381) (lf 8265006130714777223212) (lf 121510062301381) (lf 121510062301381)) (node (lf 15906676901) (lf 139653010145376) (lf 15906676901) (lf 15906676901))) (node (node (lf 5301985295) (lf 3375437) (lf 9076870019049658892302) (lf 5301985295)) (node (lf 31339772813337) (lf 16107462768) (lf 31339772813337) (lf 31339772813337)) (node (lf 48933972254741) (lf 117659421818926) (lf 48933972254741) (lf 48933972254741)) (node (lf 139104127393965) (lf 1130538756333289492) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 1499283) (lf 3219847) (lf 7674674288259443916838) (lf 1499283)) (node (lf 8523341879) (lf 8855337958876459368472) (lf 8523341879) (lf 8523341879)) (node (lf 12691792317210438565912) (lf 8265060179407863906358) (lf 12691792317210438565912) (lf 12691792317210438565912)) (node (lf 16577896691) (lf 1130533262801600592) (lf 16577896691) (lf 16577896691))) (node (node (lf 12148056197) (lf 900827139401121836) (lf 8707836088069808390212) (lf 12148056197)) (node (lf 40136939708425) (lf 100066027552796) (lf 40136939708425) (lf 40136939708425)) (node (lf 17114603743) (lf 9371909869724328706120) (lf 17114603743) (lf 17114603743)) (node (lf 141304224719085) (lf 7674593206973476683784) (lf 141304224719085) (lf 141304224719085)))) (node (node (node (lf 4765048839) (lf 3260709) (lf 8560172032700990390284) (lf 4765048839)) (node (lf 1466419) (lf 112155421147203) (lf 1466419) (lf 1466419)) (node (lf 61029271330887) (lf 116559775957036) (lf 61029271330887) (lf 61029271330887)) (node (lf 16040927463) (lf 1130517864806744072) (lf 16040927463) (lf 16040927463))) (node (node (lf 10109185075051814354963) (lf 3408215) (lf 7674737328758622568468) (lf 10109185075051814354963)) (node (lf 12953526425) (lf 6420169582758764707864) (lf 12953526425) (lf 12953526425)) (node (lf 134704738771141) (lf 864790089736650804) (lf 134704738771141) (lf 134704738771141)) (node (lf 69826438094895) (lf 1153059504323035172) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 48932092846089) (lf 734172511369134104) (lf 9445669805729839185958) (lf 48932092846089)) (node (lf 12953575609) (lf 1143997876692172824) (lf 12953575609) (lf 12953575609)) (node (lf 1008925627905540248) (lf 9372026953419035902006) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 13724936101521842143284) (lf 1130534363923857512) (lf 13724936101521842143284) (lf 13724936101521842143284))) (node (node (lf 1515687) (lf 963865983540813870) (lf 8560226107782356140102) (lf 1515687)) (node (lf 57730333745161) (lf 8855355975473992138780) (lf 57730333745161) (lf 57730333745161)) (node (lf 123709890961617) (lf 9298113888429124780108) (lf 123709890961617) (lf 123709890961617)) (node (lf 141304358953183) (lf 8560172030501967134728) (lf 141304358953183) (lf 141304358953183))))) (node (node (node (node (lf 77978150488493595035746308) (lf 70926084087873) (lf 9445669789237164769288) (lf 77978150488493595035746308)) (node (lf 15771984011) (lf 12215148598) (lf 9445804931310846591046) (lf 15771984011)) (node (lf 8560262142083443769540) (lf 9371954881531346681884) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 1876131) (lf 1080987063388209230) (lf 1876131) (lf 1876131))) (node (node (lf 900803497552822404) (lf 3424565) (lf 9076770938758344933388) (lf 900803497552822404)) (node (lf 134702322573461) (lf 131954482479182) (lf 134702322573461) (lf 134702322573461)) (node (lf 5436448841) (lf 864786791201767470) (lf 5436448841) (lf 5436448841)) (node (lf 16175145161) (lf 1098955282677194764) (lf 16175145161) (lf 16175145161))) (node (node (lf 99516071190675) (lf 3539297) (lf 9445840932620074926100) (lf 99516071190675)) (node (lf 1126004373065187498) (lf 9297933715856727310360) (lf 1126004373065187498) (lf 1126004373065187498)) (node (lf 12618104422856248672326) (lf 1144013269854961716) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 13577380161132323242064) (lf 1130538758749208632) (lf 13577380161132323242064) (lf 13577380161132323242064))) (node (node (lf 990895282651824268) (lf 1134990677303123992) (lf 8781587028970692018232) (lf 990895282651824268)) (node (lf 117111747322053) (lf 7822194192156302082076) (lf 117111747322053) (lf 117111747322053)) (node (lf 6510321749) (lf 1144019866924728384) (lf 6510321749) (lf 6510321749)) (node (lf 13798732086116386258998) (lf 7674476113383164837896) (lf 13798732086116386258998) (lf 13798732086116386258998)))) (node (node (node (lf 1089541) (lf 1157564758318907584) (lf 9445804897225986129928) (lf 1089541)) (node (lf 12684992653) (lf 1008911876090257472) (lf 9076861048134287851600) (lf 12684992653)) (node (lf 59928551661581) (lf 98967589650476) (lf 59928551661581) (lf 59928551661581)) (node (lf 7047258149) (lf 139652204838996) (lf 7047258149) (lf 7047258149))) (node (node (lf 112711552835723) (lf 3440961) (lf 9445615749340171108366) (lf 112711552835723)) (node (lf 11437512784544570728498) (lf 14362001475) (lf 11437512784544570728498) (lf 11437512784544570728498)) (node (lf 1080987069898653896) (lf 112161863598126) (lf 1080987069898653896) (lf 1080987069898653896)) (node (lf 62129722466349) (lf 1130493676355878932) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 7822230220957885309074) (lf 3457393) (lf 8707800041680603316260) (lf 7822230220957885309074)) (node (lf 12685058221) (lf 100065759117336) (lf 12685058221) (lf 12685058221)) (node (lf 1777753) (lf 7379562420672666271798) (lf 1777753) (lf 1777753)) (node (lf 141303419347153) (lf 1130517868967493702) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 1351843) (lf 1080949679992627228) (lf 8781541999571487998020) (lf 1351843)) (node (lf 98531217821735768226848834) (lf 7527082315773431414812) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 14832803997) (lf 9372081002112122585152) (lf 14832803997) (lf 14832803997)) (node (lf 1040507) (lf 9076464691784659927048) (lf 1040507) (lf 1040507)))) (node (node (node (lf 11074117765) (lf 3244301) (lf 7674593209172499939340) (lf 11074117765)) (node (lf 8781505959233624260750) (lf 109964249645128) (lf 9445840978799563292776) (lf 8781505959233624260750)) (node (lf 130306960629957) (lf 7527172396562072010796) (lf 130306960629957) (lf 130306960629957)) (node (lf 9003074085041038983332) (lf 9372081028500401651824) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 1006739465) (lf 3490125) (lf 7305649324896429572116) (lf 1006739465)) (node (lf 1405154423445291032) (lf 1135039060579942512) (lf 1405154423445291032) (lf 1405154423445291032)) (node (lf 102762974726248130400632900) (lf 9298167915131978907694) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 9298240007368015970476) (lf 1130511269615927332) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 1761463) (lf 3441021) (lf 8560172046994641551398) (lf 1761463)) (node (lf 1581247) (lf 7896125281440327368728) (lf 1581247) (lf 1581247)) (node (lf 123709622509781) (lf 1008906378532208694) (lf 123709622509781) (lf 123709622509781)) (node (lf 16577880243) (lf 1098992666072973339) (lf 16577880243) (lf 16577880243))) (node (node (lf 30239724199943) (lf 963864884029186092) (lf 9445705851019532632132) (lf 30239724199943)) (node (lf 57730333745223) (lf 864776895597117468) (lf 57730333745223) (lf 57730333745223)) (node (lf 2089183) (lf 9298239987019668127816) (lf 2089183) (lf 2089183)) (node (lf 9445872513900345131196) (lf 9076545756577952743432) (lf 9445872513900345131196) (lf 9445872513900345131196)))) (node (node (node (lf 1171591) (lf 3211559) (lf 8560181039900245147660) (lf 1171591)) (node (lf 16308936883) (lf 963882476215304259) (lf 16308936883) (lf 16308936883)) (node (lf 100949364581849158054887438) (lf 8855446056262632734764) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 16577847527) (lf 1130534357481406472) (lf 16577847527) (lf 16577847527))) (node (node (lf 1466515) (lf 3178841) (lf 9445624759837960749076) (lf 1466515)) (node (lf 499739) (lf 7526974227183351070744) (lf 499739) (lf 499739)) (node (lf 121510330671253) (lf 9298023803242437673012) (lf 121510330671253) (lf 121510330671253)) (node (lf 140203907735727) (lf 1130517866820010022) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 14563877001) (lf 819738699561877528) (lf 9445840942515679576102) (lf 14563877001)) (node (lf 17248559289) (lf 9371909843336049639448) (lf 17248559289) (lf 17248559289)) (node (lf 778323) (lf 7822320312737077985344) (lf 778323) (lf 778323)) (node (lf 139104664461493) (lf 1130534364192292972) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 1515685) (lf 1135014320159031342) (lf 9076734941847163109446) (lf 1515685)) (node (lf 110514274869385) (lf 954848888547295260) (lf 110514274869385) (lf 110514274869385)) (node (lf 9445746397716005191888) (lf 8855446073854818779212) (lf 9445746397716005191888) (lf 9445746397716005191888)) (node (lf 140204310388927) (lf 9076680864566774104072) (lf 140204310388927) (lf 140204310388927))))) (node (node (node (node (lf 1335429) (lf 141304359002305) (lf 9002983960264349253640) (lf 1335429)) (node (lf 59926403964965) (lf 900827140743299136) (lf 8707836094666878156880) (lf 59926403964965)) (node (lf 8560262142083443769480) (lf 138548935098396) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 1892515) (lf 16107044942) (lf 1892515) (lf 1892515))) (node (node (lf 13624254603) (lf 3506487) (lf 9076861010750892507148) (lf 13624254603)) (node (lf 6936804533563976614036) (lf 138546787237955) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 62128917192777) (lf 105564793733166) (lf 62128917192777) (lf 62128917192777)) (node (lf 16040960235) (lf 1130484879860072462) (lf 16040960235) (lf 16040960235))) (node (node (lf 117110136283283) (lf 3342691) (lf 7674674287159932289060) (lf 117110136283283)) (node (lf 4362575901) (lf 783709903281045528) (lf 4362575901) (lf 4362575901)) (node (lf 122610110881991) (lf 9371900851529957670964) (lf 122610110881991) (lf 122610110881991)) (node (lf 141303419363565) (lf 936856480001851419) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 237593) (lf 878296495806578716) (lf 9002983986652628320312) (lf 237593)) (node (lf 125908377247941) (lf 94568469331996) (lf 125908377247941) (lf 125908377247941)) (node (lf 6241820749) (lf 117660629778496) (lf 6241820749) (lf 6241820749)) (node (lf 140204310421687) (lf 9076428662987640897544) (lf 140204310421687) (lf 140204310421687)))) (node (node (node (lf 4630585349) (lf 3293443) (lf 6789068428839538032652) (lf 4630585349)) (node (lf 8707709974640019669132) (lf 12885426211) (lf 9076897076931306881104) (lf 8707709974640019669132)) (node (lf 100344827939109294114947084) (lf 7822239236948668891180) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 7852564517) (lf 131955757547606) (lf 7852564517) (lf 7852564517))) (node (node (lf 112711552966797) (lf 3195205) (lf 9445669792535699652622) (lf 112711552966797)) (node (lf 12416639143) (lf 1080987066810892384) (lf 12416639143) (lf 12416639143)) (node (lf 14430150867) (lf 1008901980485697582) (lf 14430150867) (lf 14430150867)) (node (lf 132507057873101) (lf 1130511268542185492) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 1253523) (lf 3195253) (lf 9445669804630327558180) (lf 1253523)) (node (lf 16980091053) (lf 864774696573861912) (lf 16980091053) (lf 16980091053)) (node (lf 53332287348809) (lf 9298023804341949300790) (lf 53332287348809) (lf 53332287348809)) (node (lf 17248952553) (lf 1130534361642156102) (lf 17248952553) (lf 17248952553))) (node (node (lf 1351717) (lf 13087506460) (lf 7969930296323065118788) (lf 1351717)) (node (lf 963880284776317062) (lf 98966515908636) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 1826911) (lf 1080973869248528456) (lf 1826911) (lf 1826911)) (node (lf 2056435) (lf 7674584199774221926408) (lf 2056435) (lf 2056435)))) (node (node (node (lf 13221798021) (lf 3522835) (lf 7305739392490930634764) (lf 13221798021)) (node (lf 1581231) (lf 1080973874818842696) (lf 9445831973799331790956) (lf 1581231)) (node (lf 8117504253868195217548) (lf 7896125292435443646508) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 7047274567) (lf 1130480481410842632) (lf 7047274567) (lf 7047274567))) (node (node (lf 5435940873) (lf 3440975) (lf 7674674278363839266836) (lf 5435940873)) (node (lf 12416639157) (lf 16912449603) (lf 12416639157) (lf 12416639157)) (node (lf 134704738771155) (lf 138550143057966) (lf 134704738771155) (lf 134704738771155)) (node (lf 62129856929839) (lf 1130517866685792292) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 3825410069) (lf 3359103) (lf 7674737338654227218470) (lf 3825410069)) (node (lf 17114325175) (lf 9298077831044803428376) (lf 17114325175) (lf 17114325175)) (node (lf 123709622509721) (lf 116560447045686) (lf 123709622509721) (lf 123709622509721)) (node (lf 68727329415253) (lf 1130531064315183192) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 10847144912192639614982) (lf 11543273516) (lf 9445777908613570691140) (lf 10847144912192639614982)) (node (lf 57729796874309) (lf 105563585773596) (lf 57729796874309) (lf 57729796874309)) (node (lf 70925010280529) (lf 9372081006510169096264) (lf 70925010280529) (lf 70925010280529)) (node (lf 2089087) (lf 7674674271766769500168) (lf 2089087) (lf 2089087)))) (node (node (node (lf 1630343) (lf 3375405) (lf 9076689873965052117004) (lf 1630343)) (node (lf 31339638579237) (lf 13691543628) (lf 31339638579237) (lf 31339638579237)) (node (lf 1712209) (lf 131952938975276) (lf 1712209) (lf 1712209)) (node (lf 16577781927) (lf 1153059502443986952) (lf 16577781927) (lf 16577781927))) (node (node (lf 29139004465171) (lf 3359067) (lf 8781587009179482718228) (lf 29139004465171)) (node (lf 352283) (lf 8855139800492854706200) (lf 352283) (lf 352283)) (node (lf 9003002018649834406036) (lf 8265042163909842763828) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 9372026984762366017710) (lf 1130534359494672422) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 119309428007049) (lf 900803493190197272) (lf 8560172056890246201400) (lf 119309428007049)) (node (lf 581699) (lf 131951596797976) (lf 581699) (lf 581699)) (node (lf 1827037) (lf 918839882334961728) (lf 1827037) (lf 1827037)) (node (lf 1135041812513980596) (lf 1108015258960576620) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 1908921) (lf 98961281540148) (lf 8781623065464292442182) (lf 1908921)) (node (lf 128107668906183) (lf 10469621788) (lf 128107668906183) (lf 128107668906183)) (node (lf 1153045214564909264) (lf 131955086458956) (lf 1153045214564909264) (lf 1153045214564909264)) (node (lf 9445881521099197104318) (lf 8560181037701221892104) (lf 9445881521099197104318) (lf 9445881521099197104318))))) (node (node (node (node (lf 1335431) (lf 141304224686305) (lf 9003056017858387312648) (lf 1335431)) (node (lf 90673421238057828838834188) (lf 105564055650368) (lf 9445705857616602398800) (lf 90673421238057828838834188)) (node (lf 13758980235) (lf 7822203208151649861676) (lf 13758980235) (lf 13758980235)) (node (lf 1990851) (lf 1144052852273938510) (lf 1990851) (lf 1990851))) (node (node (lf 1155085) (lf 3309881) (lf 9445840928222028414988) (lf 1155085)) (node (lf 9002857884217955877012) (lf 1008922871206674499) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 123709085556937) (lf 7896107279136445759534) (lf 123709085556937) (lf 123709085556937)) (node (lf 16040943787) (lf 1130511268139532302) (lf 16040943787) (lf 16040943787))) (node (node (lf 99516071190661) (lf 3260777) (lf 8560172045895129923620) (lf 99516071190661)) (node (lf 8389107765) (lf 9297942723055982067736) (lf 8389107765) (lf 8389107765)) (node (lf 16577667287) (lf 123157382692916) (lf 16577667287) (lf 16577667287)) (node (lf 132507192074449) (lf 1130531062973005892) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 794653) (lf 878307490923020316) (lf 9003074058645175894072) (lf 794653)) (node (lf 7822338331541218279556) (lf 7084333436405832597532) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 6241755165) (lf 123158187999296) (lf 6241755165) (lf 6241755165)) (node (lf 1144050111280365782) (lf 9445372551661757775880) (lf 1144050111280365782) (lf 1144050111280365782)))) (node (node (node (lf 2483200005) (lf 3482023) (lf 7969660049559096819724) (lf 2483200005)) (node (lf 11142328850567594852366) (lf 1135012670153392192) (lf 8781695132953935151192) (lf 11142328850567594852366)) (node (lf 114912724082829) (lf 7527136367765052981292) (lf 114912724082829) (lf 114912724082829)) (node (lf 15638241477) (lf 131956428636256) (lf 15638241477) (lf 15638241477))) (node (node (lf 918828892453707914) (lf 3162439) (lf 9076770939857856561166) (lf 918828892453707914)) (node (lf 16577388711) (lf 15033983072) (lf 16577388711) (lf 16577388711)) (node (lf 8929188018558074372242) (lf 116559910174766) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 132507057823949) (lf 1130531059751780372) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 1499289) (lf 3252619) (lf 9445795905419894161444) (lf 1499289)) (node (lf 4362592311) (lf 105563317338136) (lf 4362592311) (lf 4362592311)) (node (lf 53332287332377) (lf 8855337975369133785142) (lf 53332287332377) (lf 53332287332377)) (node (lf 1990771) (lf 1153059506604736582) (lf 1990771) (lf 1990771))) (node (node (lf 10773348927598900822020) (lf 1144000075715338268) (lf 9002947964452679057476) (lf 10773348927598900822020)) (node (lf 1646665) (lf 7527091322972686172188) (lf 1646665) (lf 1646665)) (node (lf 6376054863) (lf 8265096218100487585864) (lf 6376054863) (lf 6376054863)) (node (lf 114852675792889672658419772) (lf 9076536749378697986056) (lf 114852675792889672658419772) (lf 114852675792889672658419772)))) (node (node (node (lf 2617319431) (lf 3522845) (lf 8707691942095406694412) (lf 2617319431)) (node (lf 1974445) (lf 1135017068199903304) (lf 1974445) (lf 1974445)) (node (lf 8707854109071898083468) (lf 9371864818334892130348) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 7449927719) (lf 1130494775062216712) (lf 7449927719) (lf 7449927719))) (node (node (lf 663565) (lf 3375445) (lf 7674728321559367811092) (lf 663565)) (node (lf 12416639129) (lf 17047249022) (lf 12416639129) (lf 12416639129)) (node (lf 134704470319253) (lf 8264961099116549947444) (lf 134704470319253) (lf 134704470319253)) (node (lf 62129856700463) (lf 1130533259848810532) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 48932092846101) (lf 3473791) (lf 7969930279830390702118) (lf 48932092846101)) (node (lf 1581121) (lf 1008889885857792024) (lf 1581121) (lf 1581121)) (node (lf 123709622395033) (lf 123157516910646) (lf 123709622395033) (lf 123709622395033)) (node (lf 68727329169461) (lf 1130537661385048152) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 15503581351) (lf 819750800632234030) (lf 9445804930211334963268) (lf 15503581351)) (node (lf 57729259970569) (lf 918820091125661724) (lf 57729259970569) (lf 57729259970569)) (node (lf 106390194929471084095537232) (lf 1144026463994495052) (lf 106390194929471084095537232) (lf 106390194929471084095537232)) (node (lf 115457138711704186634616894) (lf 9445561702846107680776) (lf 115457138711704186634616894) (lf 115457138711704186634616894)))) (node (node (node (lf 4899151881) (lf 3522861) (lf 8707800028486463782924) (lf 4899151881)) (node (lf 64325255864357) (lf 1135019269370642508) (lf 64325255864357) (lf 64325255864357)) (node (lf 5436465229) (lf 9372080991117006307372) (lf 5436465229) (lf 5436465229)) (node (lf 1621357445551800420) (lf 1130494775330652172) (lf 1621357445551800420) (lf 1621357445551800420))) (node (node (lf 29139004465157) (lf 3539291) (lf 8560262109091584475156) (lf 29139004465157)) (node (lf 1548459) (lf 6420241640352802766872) (lf 1548459) (lf 1548459)) (node (lf 1761367) (lf 7822338320538517733428) (lf 1761367) (lf 1761367)) (node (lf 1144045712696983726) (lf 1130511270958104632) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 1286173) (lf 107212584894488) (lf 7674737348549831868472) (lf 1286173)) (node (lf 1630403) (lf 139648178307096) (lf 1630403) (lf 1630403)) (node (lf 1827027) (lf 112163071557696) (lf 1827027) (lf 1827027)) (node (lf 1135041811574325428) (lf 1130538762373087342) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 3154485291) (lf 1008905283517022260) (lf 8707908146763358076998) (lf 3154485291)) (node (lf 114912455598217) (lf 8855392004271011168284) (lf 114912455598217) (lf 114912455598217)) (node (lf 827427) (lf 1008922871206674510) (lf 827427) (lf 827427)) (node (lf 70927023841377) (lf 9076689871766028861448) (lf 70927023841377) (lf 70927023841377)))))) (node (node (node (node (node (lf 155655) (lf 70926889525345) (lf 8781587002582412951560) (lf 155655)) (node (lf 15772000427) (lf 900819991971561526) (lf 9003074066341757288518) (lf 15772000427)) (node (lf 119311039013001) (lf 8855446047466539712540) (lf 119311039013001) (lf 119311039013001)) (node (lf 1925349) (lf 1080981565829988430) (lf 1925349) (lf 1925349))) (node (node (lf 110511187370117) (lf 3506479) (lf 8560262104693537964044) (lf 110511187370117)) (node (lf 101716973740197) (lf 123156241842254) (lf 101716973740197) (lf 101716973740197)) (node (lf 6510223439) (lf 8264961095818015064110) (lf 6510223439) (lf 6510223439)) (node (lf 15638257865) (lf 1130531059214909452) (lf 15638257865) (lf 15638257865))) (node (node (lf 83418980840614172431630340) (lf 3473761) (lf 9076861015148939018260) (lf 83418980840614172431630340)) (node (lf 1466539) (lf 8264916047727113371672) (lf 1466539) (lf 1466539)) (node (lf 12618104422856315822162) (lf 954862082686828596) (lf 12618104422856315822162) (lf 12618104422856315822162)) (node (lf 62129856913489) (lf 1130533261190987832) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 120956816359564) (lf 10939990040) (lf 7969930289725995352120) (lf 120956816359564)) (node (lf 97926681079912863791333380) (lf 7084324429206577840156) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 2056395) (lf 1080969471202017344) (lf 2056395) (lf 2056395)) (node (lf 65427854778423) (lf 1153059509825962102) (lf 65427854778423) (lf 65427854778423)))) (node (node (node (lf 1335443) (lf 1157564759124345024) (lf 9076861008551869251592) (lf 1335443)) (node (lf 12684992677) (lf 954870336271843392) (lf 9445777915210640457808) (lf 12684992677)) (node (lf 44535388872717) (lf 7822230229749414133804) (lf 44535388872717) (lf 44535388872717)) (node (lf 7315726437) (lf 9298167936022699835476) (lf 7315726437) (lf 7315726437))) (node (node (lf 81000834017453136196747268) (lf 3350935) (lf 7969876223440722624526) (lf 81000834017453136196747268)) (node (lf 65424633258023) (lf 1135023662652096579) (lf 65424633258023) (lf 65424633258023)) (node (lf 131955422757064) (lf 918829986730311726) (lf 131955422757064) (lf 131955422757064)) (node (lf 68727060930661) (lf 1130534357884059662) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 117110136348821) (lf 3285391) (lf 9445624768634053771300) (lf 117110136348821)) (node (lf 12953559213) (lf 810731501045317656) (lf 12953559213) (lf 12953559213)) (node (lf 14967038151) (lf 138550545711156) (lf 14967038151) (lf 14967038151)) (node (lf 141303419347177) (lf 1107993268392067099) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 794689) (lf 954848888547205148) (lf 7969885260326791331908) (lf 794689)) (node (lf 47834058006599) (lf 95667980976156) (lf 47834058006599) (lf 47834058006599)) (node (lf 15101304989) (lf 9372026958916594040896) (lf 15101304989) (lf 15101304989)) (node (lf 9372058511608756486326) (lf 7969660047360073564168) (lf 9372058511608756486326) (lf 9372058511608756486326)))) (node (node (node (lf 11074084997) (lf 3211529) (lf 7969732107153134878732) (lf 11074084997)) (node (lf 12819226767) (lf 1144021520621748288) (lf 9445795934007196483672) (lf 12819226767)) (node (lf 130306155323589) (lf 8855301941074556616748) (lf 130306155323589) (lf 130306155323589)) (node (lf 16443547845) (lf 9372081019704308629600) (lf 16443547845) (lf 16443547845))) (node (node (lf 11745222795) (lf 3391821) (lf 9445804900524521013262) (lf 11745222795)) (node (lf 35737953558553) (lf 16107044931) (lf 35737953558553) (lf 35737953558553)) (node (lf 64327403610133) (lf 9371909855430677545006) (lf 64327403610133) (lf 64327403610133)) (node (lf 9298240007368016167116) (lf 1153059503249293332) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 1761427) (lf 3375485) (lf 7305793449980110340134) (lf 1761427)) (node (lf 8523341871) (lf 109961363914776) (lf 8523341871) (lf 8523341871)) (node (lf 12691760790363645214744) (lf 112162400469046) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 16443662547) (lf 1071971067906097179) (lf 16443662547) (lf 16443662547))) (node (node (lf 15369412773) (lf 918841537910636588) (lf 8781623064364780814404) (lf 15369412773)) (node (lf 48933703852103) (lf 9371765730346996776988) (lf 48933703852103) (lf 48933703852103)) (node (lf 1843423) (lf 123158724870216) (lf 1843423) (lf 1843423)) (node (lf 141304224653533) (lf 7969741112153366380552) (lf 141304224653533) (lf 141304224653533)))) (node (node (node (lf 9597689991) (lf 3309861) (lf 8707745985290935238668) (lf 9597689991)) (node (lf 3691421747) (lf 112163272900684) (lf 3691421747) (lf 3691421747)) (node (lf 61028197523471) (lf 9371900847131911159852) (lf 61028197523471) (lf 61028197523471)) (node (lf 16577798375) (lf 1130522262853320712) (lf 16577798375) (lf 16577798375))) (node (node (lf 1220755) (lf 3424599) (lf 7969885233938512265236) (lf 1220755)) (node (lf 864792845495992472) (lf 6715317487938654404632) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 119311307415701) (lf 8265006135112823734324) (lf 119311307415701) (lf 119311307415701)) (node (lf 110621361578709332567834670) (lf 1130504672680280102) (lf 110621361578709332567834670) (lf 110621361578709332567834670))) (node (node (lf 10268876937) (lf 878287699444989976) (lf 8560262118987189125158) (lf 10268876937)) (node (lf 17248559295) (lf 116558433779736) (lf 17248559295) (lf 17248559295)) (node (lf 778333) (lf 138550679928886) (lf 778333) (lf 778333)) (node (lf 139104664576213) (lf 1130537662458789992) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 1368201) (lf 1008901984982138926) (lf 8707800060372300988486) (lf 1368201)) (node (lf 114912455614661) (lf 112160655638556) (lf 114912455614661) (lf 114912455614661)) (node (lf 141302345474265) (lf 9371900864724097204300) (lf 141302345474265) (lf 141302345474265)) (node (lf 141304358953151) (lf 8707745983091911983112) (lf 141304358953151) (lf 141304358953151))))) (node (node (node (node (lf 1106053) (lf 14167680482238421401664) (lf 8560262102494514708488) (lf 1106053)) (node (lf 8633859947400709554314) (lf 12214362166) (lf 9445831952908610863174) (lf 8633859947400709554314)) (node (lf 7969930299079227113608) (lf 131951865233436) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 1925351) (lf 15033172046) (lf 1925351) (lf 1925351))) (node (node (lf 1138699) (lf 3473717) (lf 8707908114877520871436) (lf 1138699)) (node (lf 103916265447573) (lf 1335374) (lf 103916265447573) (lf 103916265447573)) (node (lf 62128917192781) (lf 7822284274044454305838) (lf 62128917192781) (lf 62128917192781)) (node (lf 1080992019110461640) (lf 1130537656284774412) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 117108257235091) (lf 3162467) (lf 7231871364596804927524) (lf 117108257235091)) (node (lf 1548349) (lf 9371720692151699734552) (lf 1548349) (lf 1548349)) (node (lf 119311441748167) (lf 8855392017465150701620) (lf 119311441748167) (lf 119311441748167)) (node (lf 13577380161132323209296) (lf 1153059505665212472) (lf 13577380161132323209296) (lf 13577380161132323209296))) (node (node (lf 1564815) (lf 1143997876692082712) (lf 9076734934150581715000) (lf 1564815)) (node (lf 125907840344261) (lf 7895981168451274506268) (lf 125907840344261) (lf 125907840344261)) (node (lf 6510321741) (lf 116561118134336) (lf 6510321741) (lf 6510321741)) (node (lf 13798700558169410289718) (lf 7969624018563054534664) (lf 13798700558169410289718) (lf 13798700558169410289718)))) (node (node (node (lf 872488965) (lf 1157563658807279808) (lf 9445831918823750402056) (lf 872488965)) (node (lf 15906218125) (lf 1008913531800387648) (lf 9445795929609149972560) (lf 15906218125)) (node (lf 100344827939109294114947140) (lf 9297969755648862617644) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 7315693637) (lf 9372081013107238862932) (lf 7315693637) (lf 7315693637))) (node (node (lf 95118293049477) (lf 3522881) (lf 9445624756539425865742) (lf 95118293049477)) (node (lf 11437512784544503578662) (lf 14362894422) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 1728595) (lf 9298077843139431333934) (lf 1728595) (lf 1728595)) (node (lf 68726792233005) (lf 1130494775867523092) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 7822230218758660702340) (lf 3482023) (lf 8781587017975575740452) (lf 7822230218758660702340)) (node (lf 12685058205) (lf 9297978751853001097240) (lf 12685058205) (lf 12685058205)) (node (lf 53332287348821) (lf 7527136373262611120182) (lf 53332287348821) (lf 53332287348821)) (node (lf 17248952557) (lf 1130522267014070342) (lf 17248952557) (lf 17248952557))) (node (node (lf 1368227) (lf 1080971123422527516) (lf 9002902928456405270596) (lf 1368227)) (node (lf 98531217785703672605851654) (lf 810733700068573212) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16980353229) (lf 112163608428616) (lf 16980353229) (lf 16980353229)) (node (lf 1007731) (lf 6125057697579801018376) (lf 1007731) (lf 1007731)))) (node (node (node (lf 13221601413) (lf 3260685) (lf 7969741114352389636108) (lf 13221601413)) (node (lf 1433773) (lf 963880277192015939) (lf 9076870070726705397868) (lf 1433773)) (node (lf 121509793800333) (lf 109962706092076) (lf 121509793800333) (lf 121509793800333)) (node (lf 1892455) (lf 139654889193596) (lf 1892455) (lf 1892455))) (node (node (lf 122893) (lf 3539277) (lf 7674584206371291693076) (lf 122893)) (node (lf 1405158271937331224) (lf 1144046257687216240) (lf 1405158271937331224) (lf 1405158271937331224)) (node (lf 102762089264516544363790356) (lf 9371954891426951331886) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 9298226494919463764140) (lf 1130512369127571492) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 963870386017157254) (lf 3473789) (lf 8707745999584586399782) (lf 963870386017157254)) (node (lf 17114341567) (lf 8265060162915189489688) (lf 17114341567) (lf 17114341567)) (node (lf 119311441764553) (lf 1080963973643878454) (lf 119311441764553) (lf 119311441764553)) (node (lf 16309182643) (lf 1130537660848177232) (lf 16309182643) (lf 16309182643))) (node (node (lf 56628540203047) (lf 1008900880973979692) (lf 8707908145663846449220) (lf 56628540203047)) (node (lf 48933166964745) (lf 7822284264148849655836) (lf 48933166964745) (lf 48933166964745)) (node (lf 1843297) (lf 9372026963314640552008) (lf 1843297) (lf 1843297)) (node (lf 9445872513900345000124) (lf 9445480638052814864392) (lf 9445872513900345000124) (lf 9445872513900345000124)))) (node (node (node (lf 11208351879) (lf 3260711) (lf 8707754992490189996044) (lf 11208351879)) (node (lf 16308953267) (lf 1008918473160097859) (lf 16308953267) (lf 16308953267)) (node (lf 100949364644900102929465358) (lf 123156845821996) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16040911047) (lf 1098953083653939208) (lf 16040911047) (lf 16040911047))) (node (node (lf 1728659) (lf 3211609) (lf 7969930269934786052116) (lf 1728659)) (node (lf 1007677) (lf 702645109988229144) (lf 1007677) (lf 1007677)) (node (lf 134704470204565) (lf 9371810779537410097204) (lf 134704470204565) (lf 134704470204565)) (node (lf 140203773485231) (lf 1130522264866586662) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 14564139161) (lf 864780748853870616) (lf 7305793459875714990136) (lf 14564139161)) (node (lf 1153027620231151800) (lf 8855446045267516456984) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 778315) (lf 8265042170506912530496) (lf 778315) (lf 778315)) (node (lf 139104664330421) (lf 1099008059235991579) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 1351817) (lf 864790088998453300) (lf 9445669823322025230406) (lf 1351817)) (node (lf 119311039013063) (lf 963856087936253980) (lf 119311039013063) (lf 119311039013063)) (node (lf 1013431976714764496) (lf 123158993305676) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 9445881521099734106334) (lf 9445615746041636225032) (lf 9445881521099734106334) (lf 9445881521099734106334))))) (node (node (node (node (lf 1597573) (lf 141304358904033) (lf 9076770936559321677832) (lf 1597573)) (node (lf 59926403915789) (lf 918839888039215168) (lf 8781623070961850581072) (lf 59926403915789)) (node (lf 8560262142083443753096) (lf 139648446742556) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 1990891) (lf 1135039055815114830) (lf 1990891) (lf 1990891))) (node (node (lf 11476787339) (lf 3178809) (lf 9445795892225754628108) (lf 11476787339)) (node (lf 9002857885867424759972) (lf 138551552344142) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 6510223433) (lf 9298023799943902789678) (lf 6510223433) (lf 6510223433)) (node (lf 15906726091) (lf 1130493675953225742) (lf 15906726091) (lf 15906726091))) (node (node (lf 86321931657349) (lf 3178857) (lf 7305793448880598712356) (lf 86321931657349)) (node (lf 8389140541) (lf 7895990173451506008088) (lf 8389140541) (lf 8389140541)) (node (lf 14967054551) (lf 117659824472116) (lf 14967054551) (lf 14967054551)) (node (lf 132507192107217) (lf 936856482887630916) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 4362313753) (lf 819740898585133084) (lf 9076770962947600744504) (lf 4362313753)) (node (lf 117111747289221) (lf 9371720694350722990108) (lf 117111747289221) (lf 117111747289221)) (node (lf 8389369941) (lf 9298122889031309770816) (lf 8389369941) (lf 8389369941)) (node (lf 140204310323415) (lf 8707502788712033533960) (lf 140204310323415) (lf 140204310323415)))) (node (node (node (lf 1409392645) (lf 3350935) (lf 7231790286609372577804) (lf 1409392645)) (node (lf 1433647) (lf 12886237248) (lf 9445831958406169002064) (lf 1433647)) (node (lf 100344827939109294114897932) (lf 8264961094718503436332) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 6778560549) (lf 9372026971011221946454) (lf 6778560549) (lf 6778560549))) (node (node (lf 774704907278172292) (lf 3260741) (lf 8560262105793049591822) (lf 774704907278172292)) (node (lf 135802102669479) (lf 1080987068958376032) (lf 135802102669479) (lf 135802102669479)) (node (lf 16309199059) (lf 11677581358) (lf 16309199059) (lf 16309199059)) (node (lf 139104127639757) (lf 1130512368053829652) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 12282175635) (lf 3277173) (lf 8560262117887677497380) (lf 12282175635)) (node (lf 16980091037) (lf 7896071238244798824472) (lf 16980091037) (lf 16980091037)) (node (lf 53332287348761) (lf 9371810780636921724982) (lf 53332287348761) (lf 53332287348761)) (node (lf 16175145169) (lf 1098987168514752539) (lf 16175145169) (lf 16175145169))) (node (node (lf 10773132750418740527108) (lf 1134996726765027356) (lf 8560226106682844512324) (lf 10773132750418740527108)) (node (lf 1035937878814244998) (lf 9297969746852769595420) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 6510338135) (lf 13422411848) (lf 6510338135) (lf 6510338135)) (node (lf 2056427) (lf 7969732104954111623176) (lf 2056427) (lf 2056427)))) (node (node (node (lf 7231862348606289805445) (lf 3195157) (lf 7674674273965792755724) (lf 7231862348606289805445)) (node (lf 1974447) (lf 13423108168) (lf 9445840980998586548332) (lf 1974447)) (node (lf 8707800064226900869260) (lf 8265060173910305767468) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 7047274535) (lf 1130481580922486792) (lf 7047274535) (lf 7047274535))) (node (node (lf 663567) (lf 3457359) (lf 7969822183543728963604) (lf 663567)) (node (lf 101717107974297) (lf 16913031292) (lf 101717107974297) (lf 101717107974297)) (node (lf 119311307530389) (lf 139649654702126) (lf 119311307530389) (lf 119311307530389)) (node (lf 69826572574823) (lf 1130522264732368932) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 5972893717) (lf 3383707) (lf 7969885243834116915238) (lf 5972893717)) (node (lf 1564847) (lf 9371864807339775852568) (lf 1564847) (lf 1564847)) (node (lf 123709622493385) (lf 117659958689846) (lf 123709622493385) (lf 123709622493385)) (node (lf 68727329415221) (lf 1130533263338471512) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 88859811120685952352403462) (lf 13087637548) (lf 9003074065242245660740) (lf 88859811120685952352403462)) (node (lf 44535120437257) (lf 9298023790048298139676) (lf 44535120437257) (lf 44535120437257)) (node (lf 6510288977) (lf 963882476215320652) (lf 6510288977) (lf 6510288977)) (node (lf 70927023792239) (lf 7969822176946659196936) (lf 70927023792239) (lf 70927023792239)))) (node (node (node (lf 13356032135) (lf 3391789) (lf 9445624755439914237964) (lf 13356032135)) (node (lf 64325255864371) (lf 13690830915) (lf 64325255864371) (lf 64325255864371)) (node (lf 44535523156041) (lf 9372026947921477763116) (lf 44535523156041) (lf 44535523156041)) (node (lf 15503777959) (lf 1130481581190922252) (lf 15503777959) (lf 15503777959))) (node (node (lf 29139004497941) (lf 3391835) (lf 9002947938064399990804) (lf 29139004497941)) (node (lf 94905178124558540946620442) (lf 85772107743256) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 9002984002601856041108) (lf 109963242962996) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 1080995317913796782) (lf 1130537658029604902) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 972878684850651272) (lf 918817891968114712) (lf 8707746009480191049784) (lf 972878684850651272)) (node (lf 614467) (lf 9298239960631389061144) (lf 614467) (lf 614467)) (node (lf 1810643) (lf 7822338327135587500096) (lf 1810643) (lf 1810643)) (node (lf 1135041812513849524) (lf 1130538762238869612) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 1908873) (lf 107214463942708) (lf 9002983994349209714758) (lf 1908873)) (node (lf 119310502125705) (lf 1134992876326469660) (lf 119310502125705) (lf 119310502125705)) (node (lf 1153045214430691536) (lf 138552156323916) (lf 1153045214430691536) (lf 1153045214430691536)) (node (lf 9408965512754617893054) (lf 8707754990291166740488) (lf 9408965512754617893054) (lf 9408965512754617893054))))) (node (node (node (node (lf 1597575) (lf 141304224686273) (lf 9076842994153359736840) (lf 1597575)) (node (lf 11611234469) (lf 105558351306816) (lf 8707908152260916215888) (lf 11611234469)) (node (lf 15772246155) (lf 8264925065921484406828) (lf 15772246155) (lf 15772246155)) (node (lf 1990819) (lf 117661971955796) (lf 1990819) (lf 1990819))) (node (node (lf 3020136461) (lf 3359035) (lf 7674584203072756809742) (lf 3020136461)) (node (lf 9002857885867424645268) (lf 1080980466318344259) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 132505178579145) (lf 8265042160611307880494) (lf 132505178579145) (lf 132505178579145)) (node (lf 9224444023324234301610) (lf 1130512367651176462) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 117108257235077) (lf 3309929) (lf 9445615761434799013924) (lf 117108257235077)) (node (lf 4094009373) (lf 9371729699350954491928) (lf 4094009373) (lf 4094009373)) (node (lf 135804116164807) (lf 9298167918430513791028) (lf 135804116164807) (lf 135804116164807)) (node (lf 16175194345) (lf 1130533261996294212) (lf 16175194345) (lf 16175194345))) (node (node (lf 6510092317) (lf 900805692213452828) (lf 9076861034940148318264) (lf 6510092317)) (node (lf 8412634141899923931268) (lf 7527055294175667142684) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 8389369885) (lf 9298167925027583557696) (lf 8389369885) (lf 8389369885)) (node (lf 1144050111280365750) (lf 6789068426640514777096) (lf 1144050111280365750) (lf 1144050111280365750)))) (node (node (node (lf 4630683653) (lf 3514795) (lf 8707529812508821061644) (lf 4630683653)) (node (lf 11745452175) (lf 1135012667535679552) (lf 9003056061838852423768) (lf 11745452175)) (node (lf 130305886871749) (lf 864785691690139692) (lf 130305886871749) (lf 130305886871749)) (node (lf 15638241445) (lf 9298240000213807661152) (lf 15638241445) (lf 15638241445))) (node (node (lf 7527046286980775231620) (lf 3211591) (lf 9445705821332718682126) (lf 7527046286980775231620)) (node (lf 9076653869361651925158) (lf 1135030259721961539) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1744981) (lf 9298113871936450363438) (lf 1744981) (lf 1744981)) (node (lf 139104396091597) (lf 1130533258775068692) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 1761433) (lf 3342711) (lf 9445840941416167948324) (lf 1761433)) (node (lf 4362592303) (lf 9298023787849274884120) (lf 4362592303) (lf 4362592303)) (node (lf 48933972287513) (lf 109963377180726) (lf 48933972287513) (lf 48933972287513)) (node (lf 7986913395) (lf 972891874627551259) (lf 7986913395) (lf 7986913395))) (node (node (lf 88255274414894044026257412) (lf 1144021518205829148) (lf 9076734940747651481668) (lf 88255274414894044026257412)) (node (lf 44535120453701) (lf 819740899323330588) (lf 44535120453701) (lf 44535120453701)) (node (lf 8523604055) (lf 116561655005256) (lf 8523604055) (lf 8523604055)) (node (lf 114852675792889672658288700) (lf 9445471630853560107016) (lf 114852675792889672658288700) (lf 114852675792889672658288700)))) (node (node (node (lf 4764803079) (lf 3178789) (lf 8781478918390379118604) (lf 4764803079)) (node (lf 16174817453) (lf 1135017065582231619) (lf 16174817453) (lf 16174817453)) (node (lf 61028331806791) (lf 954857684640317484) (lf 61028331806791) (lf 61028331806791)) (node (lf 7986798663) (lf 1130504670667014152) (lf 7986798663) (lf 7986798663))) (node (node (lf 663561) (lf 3391829) (lf 7969876226739257507860) (lf 663561)) (node (lf 12953526453) (lf 1144052854756982908) (lf 12953526453) (lf 12953526453)) (node (lf 121510599237829) (lf 8855256909476329340980) (lf 121510599237829) (lf 121510599237829)) (node (lf 69826438324303) (lf 1130534359360454692) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 3825410057) (lf 3506559) (lf 8707800042780114944038) (lf 3825410057)) (node (lf 4362592313) (lf 1080947480969461784) (lf 4362592313) (lf 4362592313)) (node (lf 1008925627905638600) (lf 9298167919530025418806) (lf 1008925627905638600) (lf 1008925627905638600)) (node (lf 13724936101522781798452) (lf 1130538760896692312) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 15503646887) (lf 864786796906020910) (lf 9445831951809099235396) (lf 15503646887)) (node (lf 57730333810761) (lf 7822338307344378200092) (lf 57730333810761) (lf 57730333810761)) (node (lf 123710025179345) (lf 8265096220299510841420) (lf 123710025179345) (lf 123710025179345)) (node (lf 115457138711704186097745982) (lf 7305793433487435923464) (lf 115457138711704186097745982) (lf 115457138711704186097745982)))) (node (node (node (lf 9740205143286557491204) (lf 3359023) (lf 8781587004781436207116) (lf 9740205143286557491204)) (node (lf 64325255864341) (lf 1144026463994478659) (lf 64325255864341) (lf 64325255864341)) (node (lf 53331750412361) (lf 7379508373079091216430) (lf 53331750412361) (lf 53331750412361)) (node (lf 13282160193960349040712) (lf 1130504670935449612) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 46732801187861) (lf 3318163) (lf 9002983966861419020308) (lf 46732801187861)) (node (lf 2056381) (lf 7084324427007554584600) (lf 2056381) (lf 2056381)) (node (lf 65426915254343) (lf 8855355988668131672116) (lf 65426915254343) (lf 65426915254343)) (node (lf 1974385) (lf 1130512370469748792) (lf 1974385) (lf 1974385))) (node (node (lf 1946329101) (lf 954846689523949592) (lf 7969885253729721565240) (lf 1946329101)) (node (lf 1663171) (lf 9372080980121890029592) (lf 1663171) (lf 1663171)) (node (lf 1827019) (lf 9298077853035035983936) (lf 1827019) (lf 1827019)) (node (lf 2023543) (lf 1153059509289091182) (lf 2023543) (lf 2023543))) (node (node (lf 7181017131) (lf 1008905279020490804) (lf 8781695123058330501190) (lf 7181017131)) (node (lf 128107668906181) (lf 116558702215196) (lf 128107668906181) (lf 128107668906181)) (node (lf 942183) (lf 1080980466318344270) (lf 942183) (lf 942183)) (node (lf 70927023841345) (lf 9445624753240890982408) (lf 70927023841345) (lf 70927023841345)))))))
set_option maxRecDepth 524288 in
private def p35974 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x24de4938936a74f09a418653a58df621129d1c0ef0a2612f29d0c7e90df14e7e430939d928a211a9cdc6fb122d4e6645e894310894e5e1f183c91cc54e56785827b1d854e4e2669391929a23864a088e0a4eb1eac93a538f86f610049c6c04907414e2e31187b50e9616229c4c1a9259206fa9c3c557105d4e1619f8362a7070dcc1c353818072010481b537f928622f29bec1a903754dee0cd819516751ef63d587bca6f301a404653778f560c743de53758cca1a3a9b7c7b526dd4dce1b9862b07aa0e1a9b8c6f704060c329b7c7470b114db613d862d007a06f29b5c62b07b21a029b4c2cd10d6250c44b53678ede1f3a9b2c0e702554d8e2e6835b0fe902f605e801101811e6e3d985c90f361fca9b0c76b0ece188a9aec3210d5e1f023e8c7b3069e171440d87f30cda0cac2d287d10d2a04ca21bc5c526b910ce2198569086d4d7e2cd86a924e94d763d9881b26b70d3c3fa53598aea064a9abce3d0ff639125e8cbd11b42366c3fd8d9e97a32f4472087ff1c7d2f4640188091c8d2bce5e88af303362ce25e8c19503422f429aac5af0fa104ce3d887cf0fa21d143208622825b04b40098132a6a7014c1ce53518d3610829a7c095087a02ea9a5c07526954d369378900a58f002400092c6a6970df4294867307754d261ac87f6a68f18f41cd53458c5a06ea980c37d26011fc61aa87f0a68713a42b053418e7212aa99fc7250df14cf628c83b8a67713642758588a6730af49845337897e0e82419c6510e0a1a0a418c897113620c4419893b123a4cd63c785fb0d014cce3a282b90f45137e26984df0b114bfe004800125fd4cc6137830ca65f014c097532d80a613bc0974899a6162262995c27f22614ca64a18916a627001c000931305994c9e1088262a4cb49945f380a317294c96073814ea6472d8458d86dd16e91fde3d987f6a643249c44d530586fa4c1298fc37b035a0154015531d896a1622989c1072626226298dc4bf0a8d4c66321844d07354c5e321844d07454c569878680a627251442b492592862492988c5210b114c3e9858918a61b192c02a839e917323fc45c530b928a2182984c7450f454c1e13982e6a60b146c1f783b4a60719a497953018a360fbc1dc486981d20c3241bc83710d14bfe315868125860e22963c547258e0e2297ec92711e14bee2c482ff03194be61be83b4a5e70df41db527f86fa4bca46bd27f11ad4bde34a86f2a5eb1ecc0f086710cea1fda979c677076d4bc60d781e0a5df12742f752ed8b4e216a975c33324c12346468895712014ba609281130055043e087811f00554b9e30b8774a4c316b493052e58b5213ca971c37d07754b861be92df8cee0eea96ec1af0cee0782426c93d10994b6e2d6811b09f54b664ab88d090b3249c42c4923927a248a96bc7450ee54b562d18454a5a7169419892d18f621f42967c9451169238e4ab88e2907b20f446b4877929621da475c90b11d520ee41d88e6912b23ac4858894a59b16c4965c32903154b2645c88ff10cd4b1e45a894511dd499e2d89266a58316cc96047f18f661fc2962c009000218ac1c38681258722d44a28918a5830cdc0c552bf8d2a1b224aac9550e192236446894112994af6333868ea57718ec3ba86110d1d4ae63ba92b78c0a1e7a95ac6110c2e1bca959c6050c0e1bca41fc83f12a14ac636c92ab0e1e25564aa895712514abe94b86ab129e1c34496c83d12594a5e18f9296a55b49bc4a352ab8f5a170436c87daa55302c40c552a7836206cc18652a5883a1622951c7b1066a1b143e9528d8f564a32947c33d251d4a864218362a53f03240c9488b9296222a94ec37f0702162294dc4b10a0d49ce9398710a5331aac10d52978b3e1aac3e0494984060cb41864843a4e222aa41cc7ab06421aac38689291256210c41c88d112921f042b3926aa52b0cbc949c11903112bae0d0819b15d54a460c58187065e04ba947c26705594a362cf87bea51704840bb52898c761a3a943c64707414a1642f86fb928621aa37cc6f90c1e1bea941c961115f0d8c420c841115d22264208888921f20c44878602a4d349a43ef527f925e2572934c95d110b24bc4424a57894212742f185a308ea1fe46db8dcb24d2295c19d835b1ba61eb436c85c10fbe255442188a924fe0d346b8527f86760be40cd81a106c62f6c5a3818906a6046469f82c319ed49b61ac834b104d295e6db92791b96296c52b85a30ff2064c036926d1026206c6e88d71033606845ed8b4724ce04f409a8c4f1a7e1aac19e927f1946031c01592818162045c0c3527f8dba07f4386927b847a24a443fc95710fd49b603692691b96296c52b85a30ff2374c93d88211ba249b45a3819517b60ca40c58189015602c493ec0e7005549b66db85c10db21eb409e8d3f068a1f7c93686ab04b6313a93dca5b14ae35c4413819b03422f6c5a38337026a062c05580b1005549e60618192a4ef12d427a52758e1a1f04939c92b24e3252c4a4526f92ae2552936c95512ba210c41e894711ae1f04935c56908dd49a62d1926b189e499c5ed8323062a49a2935c321062649a66e888211ae1499e05a885b8666062a41fc83f10b5499604f80a118b1498e30b8607066e16cc0c492610fa604643bc52618236062292fc6170c1e04fc09e87a2a4bb022c0bb5259a4b2496e6fa84791c294966242848f1bb5) (ReplayFast.packedGroup 6 0x7cc88a544d89d2512e148812ea8931e843d1866d086d511e47f8870a88b15fc22954438c2e1bd2a20c6270d0150fe036943d81a6427a28bc66d0f4e185c37e45138a2e144c2c4543b8d0250e69bf8916a86f00c486780e7006a44641bd941f005a3b54069909f012200ac0d981b1286a063c1865435845a060c83854338c2e1dcaa18c3730c66130c1c4542f8f920c329c6c37d07da4e32a16c07724fd50ae3a286470c45509e0a883730c560f649b58919123e251447f88b51092509c0b390cf007e50a62628388a84f3ed401a807f0486016c84f54258c8e13949c7528786f64a1aa11c8a7124219f2a10c3bd07d21a043159118a83f00cc0179044a83b4f7402f941b923e506603f941791fe2122a0ac67300d60ee2a09c04327dd4db60d4936ca82306ac15281d527361a0aa07c51b077150360d581d307674e9403f42fb86fa0eca14fc071076d0a6e14f82fb0535502e2d085c30bdd502608d85ad09e9501e28c83b2a80b12743be540387f618f4347540181ce04a29ffc75d17fd1df62d085570bdd1dde3be86090eed1b4601080ab25211b3636886070d994ff62d284a327f720742f953f985fe0be440987f4a7ef12742d1845ca6471eac2cd80a326ba1abc10d9035929e21e64978878861f061c07392908107022404583fd08020c3c04181f3264617d41b59034a7bf17bc2e288270be94c8e99185f690fb22c443e53dd8caa1a029ebc86b117a074c06293b0a79f07f411e53c38c9607229acc4db0b114c8e19493dca4d31b648c3c489107141c604880b6a0bf1d143ba50598e8a40f63238774a06b0bec9e285a70b4216949f483390c8e192c9b2829a960b0be4430c5c703250e3e051907c83730d4c1ab81e081830dec32581c90222049c01580ab0745020e1fe840103720c3c1f684030106022404581f303de079c060908b279903062fa83bd04aa0984410881b06ce0e3c84593c50af616842d193e9254e4d9406086090c0a181c32386f5053e4f0c0108097061a09c40a682bb160a49944304b0581ba40d482c903d160a05545ba505982c64c8c5b5909909fe41c281ad05920be40d40ab9322a117169c9e2504f8912413a82ac64308a21b421c7d359278906e6187840107da100c1fe837b0106022404581f303de079c0dc9055018202dc579838f088211440118091012609541a68261032616042e585cd061a4f5c37c82bb04de1a7c33c8622a0ab415412a85f6a0ab06e49f9905504c217da82dc8c71296234a82ad3cf06f61bfc131834d032615d42c085cd03124a9c37c80e7005602ac826905503462d848278b1aa0ab383c665904f818a1b74858504d8912126c2498dd8a09708f43d6926883730ef40dc93dc90c3411483d9057207606a43168861262a4db2823c8a712412c16843870b0e0e42248458643257d06e61bd8185031616b42d985b1262e4f7c1d18625037203748268b0520ba415482c904b0e160dd432a85d700ca1a1448b8943117a0ebc23e8dee960b03745829051211241bc32b80650bae058c3408b4f122e11f44a188bd275d2c163858b05208e413c83581a90cae01941ba8685122e250c43588bd230d413682d9087211e2c160b185d7160e2dcc3578b4e837306e4911907b242644ac8c4921f0376226458241b990c21a0448b894310d622f40dc904520d241340d4837500ca461e0ea83b1054213f499241b9923a249c44d81b9242a48ac582918a90c3195432b91548373246448e8945124e218444d81b9037644545829130837706a401c821703752c160b18b0501462d3c5aa918716952c165838b05161a461e0d3875d05a106e690c918722ba44a413e81ab042e06e29f0c74527c14fd6073812ea7e7024406553ef812202ea9f5c7b30f6220a29ebc0b727a700840a753d1a54e0c343a68270a79f38f40d18b748f4b1d143bc47a18f4218443d2430f84b60c3a9e3c0ef0b114f0e2ba93d28227044c9eb4ae98cea0782187c40107fa022c9f785f50ff22ba4187833506664f0c9e387ab0b46093c12e93d127e606549e78bcb173a2f4c9f58bcca7e71eac59d8b3316222cd436e93f2a7a31eac0d0819b15da4f4457a8aef15ca4fae36e935e95d30ff420093ef0106022404585c70bea1fe41bd85ef0b4e16842d185a527d24c5c9e186470c961eac127825d27e2064c180835b26ca0a7457481a103360c5c5768afb27a22bd457286db26bd2ba63d58ae9032a4f3c5e58b9d17a62eac5ec86db27d52ba63d58ae916762ccc5888b4106461b6c9f9c49326bd4fc60658205012208d29f7c08b0bed4fb60d381a316794fae18e935ea7d30dec2d085a3074517de2fb93e7834606846ce45f7967a069c5b845f58bee15d42fa53e592c2229617b88b111494f8e4ad88939282224a9f0c66d0fc61e7a9efc37b0c8e0e8c2d684ef03114f769de93db83464f660ce8af6a7af16b40c4531f86f6192c98f811307454f5615e879ea7a7032c0c953d195da124c57a53cf832a06845e9849317954f369e493cb832a06845ea53c995ee066c59e53c795e64f162e385eea7874f0c5eb8195167d4f0e0d0819b15f12bce57993c1834e4efe0ce8bd4a77b30240ca8b70a777024405c4751896e1d429dcc94512694ede0d8820500554ed615281d4a767007431153b18cc64ebe1ba83aea75b037c84153ab86ea01941d853a990ca)) (q (ReplayFast.packedGroup 6 0x90c122909f294244baa49c37b051e19549ee94410c4a524c89654c38cae06ac0ea8873114e4cd6490893f26694cb69b58681223218a4898829126595306018815b00fd4b7e02c805d25be444aa5fc0750769239e473894111f152f604a8588a97701c497154b98c524f72a55c06d295552de8678031295f054c03f54ad8f763922a4dc6532841411e823884a8f1b1e3403f54598a4a526a1fac07507e9135e26b8588a2570df403a85290771215e2d484f489f70df4a2c428f89f644ac334828f077a0df442b945980d60edaa1ec4ef0741215e7da84fb295a13ec14783bd260644aa27dc4fb10ae0164890828f077a44ac1e783c522524464a2c932b2262433ca57866b0cce444c89994b5287a4452a5ac15904fe519aa57d121051e0f1488c912b0c7a0ef4347943d10ae007c007912b22420a3c1e291190c7a0ef41d0839f0b520f3c894932b219e51648988ed5222a0a6c13f872b0e6a44b43e591350f76349aa33c2a526d24ed242bc857287b07d48954857a2420a3c895885722520f3ca1e4857a256215ca1ec1f71f69215e890828f22560f1488c932b10ae50f2a32c4e50ac54cae31e946490af4484a57911322560a3c1e291190c7a4454a338065077a433c0ac94b50c2a199c89993b510da251442b891106f6013c04883a1005612fc27280e32656041aa5ad12122560a3c1e291190c7a0ef4347825727e6244249cd3b50e7e21cc3b188a71271147e032851ea967205ca58c5c50be552be0f4912aa8cb139ca32489f92ae227c17b54ad80e250f2a3ec66928f94e3ea4e938f2231514e0ad84c70a8d0a3e8959453051d52ae28e87a1295317340c954a7816a04aaa52c7450f39514e0fb9452a9471bdc30b87a2a943196c23393aea93f185c37b549782e2520e022808c851f0a3c27dcfb503ee44aa27bc4f70aee13eaa3bc06528ed4e76867911522620a6c13f8b228fdb055c867410382fe040a3f5c7ed0fd6064a3c8c37b074117f60aa90ce8a3f51a49da82a1292e44ca1f5c5ad030d0ece30386f6851f44ac14783b307ea520a1d9c1f5222a147c1478791273a07a403f9113109223fc43893b522661e44334837d0bfa17e429483b907d6446431991310e8a1e8c15082bd222601741d981d4a92711441d1489d86f6013c44e428f851e520c0a8851f0c4a057c88a80d902a6411486780e7293a012ca32812f22320a44a49549d89ce13a4a499118a67b08fc186428fa67a4482144c28f05120c3299ec51f0bf207a48899437267951dea2e860127694cf602f807f108a250c9eb909f267a024448853b583564ed2a38c0cd2089518e15285292265517e34886b0a88f1d34186540f89fa1e8228fc51f273b01740f4911292230364822451f922244843c8851f226607a4889866103560fd4894816100fe212447f887103aa0a940fa911487eb19a41be83f48f2319a41be80350f210fd61fa940e922350dc28f913300be07a488981ab0cbe3b5406980d9213e4114048933d00fe05440af8153222a433c025943501ce4e7448888c0a73b0dd41d884fd031e032c0a7823f05620c3299ec1ab1092244647f887103a61e9611b80ca8c03511c460451f83d2444c0fa91150f4a448428f86008f4b1e940fa911503d2444c02e8911286e0174a3b4911908e212c4248945114e23fc48888c310e2518c9d8489d88a20e7a3d2d12d03d2444c02e945f22424cf4894851f0c0244540b0947100fd147e1be86671daa00b401a941f223218f41f583b9073e147c292844f889e11042c44601a67a44a402e816500fe211c424894511fe22d4438889d273a059402e81ab0cce075416686010cba09cc89787a50e3e4464a3ec63d28f9526e28f8588a92f14740a7545f83d2444c02e912d03ea4454a2f949722520594a4cd43700fd525e89681e922260174a2f81f5222a519ca3bc15f00fd517e424945f11fe0a84a3b533d86fa199c1fa933ca92b08fc1118097041d4e1e1b69386a92718cc8985491887e1622a47c05f28b952363e28826a91713f41dd54898fae35a2a43c9451222180aa42c6dd1c954e1e3e293870ee524ee4a1893aa9070584894548182a6433aa3fc1ab00ba4ed633093b4a8fb0fac347547b86e600d41c454798d2a1bdaa3bc87128d14c960b49324a8c7198c0d581d3046e0dd4a31546586f65192a31c66728c6185c39e86030dc644bc38986f6a86750cc36354758e8a51ce3e28772a8e3211c4a288b526060fac88c8373006a0e241c39431098a12fc2169131219e4114148804b02d24fd2a37c5270b114e761508529273951b6105830ca73b19a41be83b90f460fac3a2911928d644c23c8d11907d60eda3c6d39d1169050e0a18b468bff1e442ff878ca8d700d4a1847a5806a0e24a1884bf226218ec3d2546580a65192a34c1ab0cc60752a33c02d006a00c4867911909ce0dec31e946587fe0e82a2fc6670cc606ac1ba884710962124a2f8945114e23fc38f8911118621c489794630d221cf4301546386ea06ac33181d507620a8427e87a2a8bf198c0d58375108e212c4248945114e23fc48888c310e20ec40e984fd046e517aa30c8c1288e074aa2fc7a30c2e1cf437b86030d2244baa2ec3750cbe13fc1d853d783564f5aa2dc91f0d01508ea118872a8b3003c00f864728af13941d0545580d2514ea1f8fb4a8a308b4110830ca89f) (q (ReplayFast.packedGroup 6 0x152434086830b9e17ec37f852922661e243ea8801226a0db4416534983ca0782996c6270e0219fa419c3730c5650a23c5c2b309fa09048948fb5051e19ec890841506ea195402f83b1118222f447f8943123e2114a5c94c12262433c9ee936b0c4a44641bd8053287907861598fb5222a20cc3c5805900ba016c889909f035e19dc121814d03c11e2e88a883306fa09048948fb502ca0a3c159878b0a4214a429391330ca64cdc88c9047123e23fc4248934a08f014c1478ed50d0251043128629225a44c427783a3262e5242407c1af03f51e2e88a8833048244a47da8165051e0acc27e90cf2982212c42488a711fe23cc490893f10e2514c2a491310b9e14a429380752266194c9da880f0d0251043419113054217ec89686ff035e19dc0f087890f1609549a48801226a1f144154833848244a47da8165051e0acc27e867b224210541ba865500be0ec499b88c1117a446447f8943123e2114340944100fe1894896889d283d0ace12091291f6a0a3c15990472266194c419816901ce506c03a81e5264a444c15081ab00ba075443988a712424cb2a0dc28f208e44cc12091290cf6448420a935989fe3702419c2b31f6a0794889805d1f6a090489490472266433c9ac912100ea0df40ad828f0ca6530499b884b2232229c490868128821a0c3128629225a1bfc89883bb076a1844307866f225e20cc89a87c50d8e0e343b95055851e08bc22890550d961f1434a9387a26a20cc897535980be51749cc94c0a08f0acc7da82b9208e433ca1f9324a08f0acc15c824122523ed41479359224219cc98481e52262444c314865700ba1a0482394c0a6b3056c018828f00be5074a608629293244c48898675056e4c2299bc03528364daa989ced5097e4c4c13f933b22611e2e0d782450d2a078437a82a10faa1e2a99ad36f0b1203bc25e5055845e4152159c28f0cf60acc0fd4b4384864fca159c2b315d301dc9704a5181d61622276c4ed26b1246e029828f0d0251043128629225a44c43a284ef28560e8c35b8772856709048948fb5222a0594147867b2242105402f891b22660acc8899499126b01fca1f94369237017c147865502ca517427f88c1117a294447f8943123e2114476868126d601fc2a38625223200b499b42b39f6a448402f828f0caa090433d8415225244540b282bd2992095c12194c5225e427c460846711fe2d0c6da891f284e1c043409471223244b4312889c8483090428d82b2901f194c99a42b39f6a0acc48d805d101d246e15982411f6a0a3c49a891b2266194c57494b6a5bf06ac11d81d295d301d40b7828f264a0a8415a91130356075443988a712421a04a10949d0ac5246e49a824100ea0acc7da86730572520448d4935848201d4159816f06fa0a3c4258849126a229c47f9113124221c40d5865703aa0a840a780130d02508431286290c5644c4a2b911892c70dcc1c4493d8c521a0249ac1e5056709041be8fb525be0a3c88a82410cf60acc33b81fa85670acc7da815f123709041be8fb500fe00d488c83e928aa0ee2159c24106fa3ed4147884b1236229c02c805d00b62484889909f0cee090c1dc82bd0565246e120837d051e212c42488a711fe24844388075123644cc32993b52842444c33b83b892370a3c339912b2842194432b912f2992444a488c1ab03a90acea4d913284833ed4147912106ea195402f824109fa0ec446088ff123e4f74314862b2262446427282b312211cf634c9494848344845748fb500be1cf489989352226246c1208ae9299a3ed402f828f0caa52ac84f9471127a531c48b493d851e52e49ee91310c56446427282b3809e524a120c28f0caa0dd476a82a105660ac4a348873114e230c490893f075e52e49ee8683226217ec312862b0dfe1e2c88c87d50db2139489786f9256a09043b9877906620c3248dc935222606ac8908ae902de1cf47da805f051e19541ba867b1daa212c42488a711fe230c4908871075e52e49ee94410d06074c89886250c5644b437f82370dba246c88c912f0b8e139437c94790ac60d6c30893870fe524d689081e515d1246e2b2856109ca1042407c1e522251cf68908ae91f6a017c147865502de0ae43d087d528e619b43f187a3261244d430b873d226218a49ee8919122e246c4a28943127a24d443589632992444c0d581d3046e1bdc37f8719225a1eec407875f06ba4c1aa64c245057951ce57482b90f420d6c7da805f051e195489781e522265324a399461213e52ae0369481a64a5202a30c1ab294208eca305473a95651caa64cae90572079488981ab1f6a017c147865506ea212c42488a711fe230c4908871075e53240e954cd83563ed402f828f0caa01fc01680350062507c88c90cf09ce524c48b894310d64f5ca2a81d3213e532e11b93f2a9931e8414786551daa44bc36e867f0c4a18a4313862b226244b488c84e528ea4d8aa63c94327ad52660d5828f0caa0dd44258849114e23fc461892110e20ebc0e9823728821a0c89686ff0dba44bc336947895d30a3c33d81fb222a3ed402f807315d2229c425815f28e7017ca4c4ae980e606bc147865506ea230c490893f075e531415e913329724f74a208683226217ec312862b225a44642728ae903c21844338912f0e0a51cc89a4ae98dfe0a840ef878b28f21b6489742bd80e606bc15e8ae8a98b) (ReplayFast.packedGroup 6 0x185c364491b8cc6019423093ae91e719bc17d48f180c65282477c54d281523b6032946891cf0f3ca47429f86fa0a7a45ec1ad27851d463da8750837718c40dd48b587024e8a44ec0652761226e2e293f8912f00f49c0487386fe4d42435c7b126a920c61bd93528feb1ecc9ad47f380ea4c123f7c37b26311fae1bd93468fa701d4980420f8362083a3e7c7b30fdd1f363d987f28f971ecc3fa442186fe10820e4c1ad03910e761bd839c87470dec1d1469f8f6e1a7a3cdc7b10f9d1e263d887cc8e7b1ec43e543b986fa0ee2138c1b304e112f61c084bc8bff1ec43e9454786464a321cfc37b073d0e6e1bd839a8a4f19cc89544eb83621cf21ddc3550f350ede3d99362876b01dc96e43ad86f64c321d0c5af25450b3e224839e827304e489083a100ca1e22147c65506ea50ec1d641b9896a14aa0adc135005504e60ad81b9289e056c1fb912902c604e20dcc13906fa056c03483b50a3644a40b184ea827306e40ad806924fe13ac0dc837d02b601a41da851b22520a3c88986570a8e0b3c88981b906fa056c03483b528c60a3c28d91290776056c0b390cf03720df403483b502720edc30286150a4e01249c6839f0056107498942cfa22606e41be815b00d20ed4a31828f076e19bc897851b2252181427e934b2266195c9da94c310e621ac1ec88a7128644644798921127e225c9c6878f0bfe0b3c25f85fb0faa1f5c1ae85450cfa44d42e786ff1059151e0468049008a446486784c187b213021ddd11907b222f20dcc15b07ee44a42a3911303d644543f5816701ce011433b81b9051e0fb488c862b077a0df4034934b077644cc27e86530d0220c448e82cd124e09cc478931b025d1fae0ad83f72252151c8898677051e0fb488c83bd06fa01a486784c50fca22d44a288ef0fd5151e14786570372056c1f691190c560fdc89483bd117a4d2c8998547008a039c44e889b09fa4b1c25f84c3025e44c41398291222a20c4166489b81ce056c02281b9051e0fb488c862b077a01a40a7868125fe247425f8927025e226c13982d5059a445244ec28f106718ac0eac657035621240ea4547877a0a3c0ad83ed2232195c1fb889d225106e6147815b07da44641fb9129077a0df403482a10a8e444c0d7867725ba02249a583bb2266149c32984c1219e039c01581b9018e064a2a3c3bd02b60fdc89483ed22320a3c9a59133117a0a9488a8657054218ac03488e7219e0114073932509fa1a0448e892711e2151c25f84c31065239e1de815b07ee44a41f69119051e195c26048bd851e195c0ad8167113b13048674833a89644c23f6c06b25c51faea4585468fcb00fc419478b8cde4bca1d7c3f706fa1464a0a43a187420ebc89487ed02b60a3c1d08151008a039c3c586250c52189c3159131225a4464277837b02560e8c98b845125211e2e073815b00d20a3c89083af22520f343c483a102a217f632a87e526524f7226cc64311390ebe1d783a1222a13641de85fd02b605443c544d98f1244541d0912109b217f228fc273025d1326453887287430e840ad8167051e448428f9129079a0e8433d8789168e10341d7898713160a3c1e6911528ee44cc3f58917128613223f5c28f079a19549ee94b92882246c3129131225a19b42779475270d1f960d5837510d622f40ea83b1054213f40a747898f12056a28fc15b074205c4890851f077a1e2e02293788a93107422c451f8f16444c26c84eb875e445226cc4d902b605c414786550d02245c4a1886b00d2039c28f43878076028c1c344d982b60a3c312862b271d10069cd867e87430e841d7c1f302b50e8689083af0f16444c147911522520f34a3b91330caa0dd41d083b1118222f447f8943123e23b434094b92882151c2a48625226244b425f85d928ea44d21d0c4fd0802056c034828f222a44a41e694772266433c92e83a1226252e413f84c7123a249c44d88f105a2069c2a543a182b60a3c32a90cf22520f34260911900920dec32383a1097e136427587eb113a44b4a2089170fca250c150886b28d11fae867904507d605fc5ed47e583560a3c1e686551daa245c48e8943124e21ac47881d30a9608dc2ec91350f424f5c3f2909f0b1202640654401a2520a3c32a90cf079a44543c5911309824464a3b91330992250c48b868129721a0ca20862522621bfc8969055208a05fc20083eb15ed1006200815a8993056c03481ab051e19541ba886b117a07540e983b1054208dc27e814f00421324065909e89930a3c32a80c328c244bc3f58516898300fc9b592c3106510061bd80490742020c0ad43af82b60ebc0b690cf222a056c147912107864464a12913104fe0a6c59543af8a5a4454867828f224219540ad8ed31da205b420091190c561e2c88988df27ba0e2601f83751232245c4a28943116a22f41c3838907620ebc26484c10b7a10642b988e70a0d237e9da8849a7361a023c5c1e702b510060ad942508024e723c4c1e722251b46a1c867e856716c436842418ce6501a0adc15b077a3ed414783dd22320f4489083e522520dec28d94be83c3252c46f415b9f6a4d24889805d051e4d2488986570f160df4159824122523ed40ad90cf0a42149c0f09119208e247c47f884902c224d20f0c28f02c24cda0adcfb5048244a415981e10f164d24889828f0cae13f40ad94c11096229c4798921127e)))) (q (q (ReplayFast.packedGroup 6 0x43029d8c16d26f11b4636893aea7474e0c961867ea19f019c867539d807e09ec0de53818a364a329afc5eb09554d4647088f4a53301041e1929903790fb61f68918a62b18149795299a61624649ee512b8afa17ba2fec0410c6e17f413d88bb106e06f23f2d32105a117f626289628a431484a37438784f64db444c82d0822748b48ec863d059d040e332929880c71f940818063220e07dc0f981ef2496467c89d865726da4c3c9c04103820643040308063220e044c916838703e6467c2fe91d9007e07bc89d863704f606f442f86fb03ee492c32b83c303a6482411d87d30cde493a2fec3bd070e0fce034912a870f0ef408190c100c2018c883924503ee492c1e68657241201ac0f981ef233e44ec9b6885f0df6074c11d878b249d018e0228103218201a40b380e7070e4824031808d077a07dc0f381ef249645a489d862d0bf90e1e034838687db4c2c0de4387820602341f993508227040c06b90c0820707dc92583ed23b2040c1ea83d9078648b492287f32411040e98a83ed23b207bc89d81f72496044c84a80390c5a07cc8cf81e702064d7c1c38045245a1bfc883936d10ce22e49c1938f8846129a98ac3ed23b20ef4044810287db07bc89d81f7249618b498a81e722d2019c9c783bd01160fb4904938100ca245c3d280210bf94e3e0248067011a4e3c0b39106a71f07cc8cf81f72496019c895924503de44ec31693151eee4db49858919270219f41ef83cd0dfe48b490484a709564be422284390b864c42895c049219d040e08181f72495040e8958103271d4c5632b87e583ce45a2081d3150226425401d912b02a2038c9ce91070fca131445b885902054e760b3912b80ce02340fb81e7249645a408993150cae425401093811232245c96787a5225648241f9922ca62b044c84a81e722d2195c98a922d22564b3c48c9380a62b079c0f981ef227618b48b4919f00ce4c541f9808b24124dd603285fca62b18b432b808d02ce441c98a936ca6cf17ac92b4387807218b48b48657225e2464967930b070e4df2089c0430122044c916937503ce07cc0f791692276195c9ce91d907aa4d9a9cec067273a0ef41ef938f01194e763168657233e019c33f8919122e4c2c3d2936d2412441c1f6930d82ce0232980c119065e16c40c441138122019c9c3924f0ca2010c980808d03de4c3489d939d23b20dec16784490c1a504c9dd839d005608b4089539da6ce0f649c7c16d24894d9e020862d0cfe2464967930b27064df4211821128254c060488067077a0fcc1fe920923b24c043d28b4322d14c063159300a61b024403381e722d2195c9c783bd26ce0ff490491d90f4a245c986538f80ce02449c3924f0e0a495c37f80430cae023425584a70bd6112492291d902ce130488353878492032a9c0c1ef227618b4340536780ce0fcc9b3922ca6eb019c9b3c707249e4d8e12493f2a6bf011c02280432276441c84a912b117620dc9b681f3233d147e0208963037a12fc28f5351a182035c91653398cae074a22ec05d2981115e22b857908b94bfe37d87a511da008497f47a58cc6019437d87a503a544d60a2802a89c744d489544d789c6135a34cc67526710bde34c9350843b087443c82f6a6bb09a414a535b84de1d42105c20b0c454d5627783a2a6a7183c36353518126083a9a4c329064a50029a3cb750a6e38d29a2c5b1253d4cde2129372a66b0d5418653298b4a1cf2991c6430d8d4c7e158814ea63719bc97153198b4213ca98bc22f01794c4e1ad94a8a61b18ac340530585420752980c91727b94bfe150814ea25700ec89552f58c66258a96ec4e70f214b1e02492af8c7a0e7a954c17f15dd4a8e2bf85f2a53f0ca40c452998e361a3a94bc66729494a3e2d881868d0b160c22a4683873e0e7432384f48bf31a142fc8682a50f13bc943528d80d64be293fc41d0135498e7678588a26b4b0c8975129a25244941ea9116a26744bc315803f12324b3c4b151318caa4eba897c62b0cfd44b633783b88c031804476512b884e4dca894c3c9077e4472890c643073d44669599374a22b0d4c43051138b4e061a867c16d0119427e33b83b8a0ab19a41dc5047a53a4cd2822c67527a93ed632b94109dab0174a064ed387a25072060c1ad01813b463d5935e92af1eac957438786e60e1a46fc65711bd252e32d9460928b0174a33494386424c8a4a0c055263d24fe0d792f4926b1edc931493386424a62167c37b059d24be0b9944c924f0f34a5c491580ba52d2489c37b2855242e0d4934492131eac9ae48ff8f624d9a3e8c7d1086d23f62d892a88f871eac3e141bf835206fa0dbc1a9036d06f60d481bc830305e40c0438b86e60e2a47dc2c3251d075e0d581d687630dd41d841d38356074a0e8c1ab03a123e61ab929e8fc31eb43f047dd8f5a1f723edc7ad0fb522c63d592968f7f1eac3df47c18f561f023efc7ad0fbd1f961ec87e481cb22c4072485d9162217246cc90b1211233648588d8914f242c466484b914e212a006c8ff0019230647f88c0919724bc4654853925e214a3a1c9410e8521564a58854906b252c41a48c79296231a450c957114122464ab88908e8724cc3a14603922a180a47bc9130c0515ce47e857291eb23e42b948a391f615ca450c8f50ae5215647b857285ef228c17b483591420bda072c85501c9003641a800c9243) (ReplayFast.packedGroup 6 0x1f0aa7ac33725a153ce2cd8908a91f1aec9a7948ea9e30cdc93054ef883210d2a76c80306821b64a75c5c112a953a62748562a9cf238426854e5801a23daa71c3410fb9431e37290c6a98f1704a6354e1863a1d743df48eb91d6141aa4cc9550e1a15bca4c892aa9930cd4a6454df8db61f7aa6ec6430f21536e95087be912b225415654d98db22552a6bd44d085d4f8e9f187dca9a7169ca6954d58b8a204c2f854d3a5da062402580a9021600aaa68c1730be1533e18e888d0f7d53262d294c8a99b169c0c454c9903a5272a63c6d90fbd531696085b3045e4b42a61c119053152fe0e08296a973097c41254b78b8615542f854b5883211baa57c121053152ae36d8954a86b1824a1a54a1894e17d2a4fc4931da1527636092d0a937254446c85dc92ab25543ef5499918e10d29f2c7ad0f0a099c9f254958ce60beaa49c8d708d152462e0841928e5523e9b78778a9171b943ef54818f0a38d2a3ac60f0d1d22364468284a8e71f7c46b846ea8935124336949ea8e3049c0c44c118d5e3042a37c8e109994f969f287e0a8d313542c454638b4e4a7aa30c7850fb9516e133889ea8a7170ca29545786321654052945581fe0602a29c54d0be1222644488da91d723ac4af544f8ce613eaa26c8a712a1512e2108588a87f253c4658434a87b13d4278943b80a64482a1bc17f21bd50d630b86c6a85713a43bb54298b4e4b2aa13c5a70315508603a92f885b70d2416d836ea73301741e7866300fe4e641d8541fa80209f444c541d808250049649430a82b1bdc303868ea4fb01b493e53f98cc6074a84ac0e904e1250603680ca80b30164036894080b342544a0936300b14f5e32b805d267224449e1c26706864d9e41a888104794bd62e287cca5c301c43c5478d806a05943c69430a5bb132c97a5287907a228a92bc64b07f20b3a929c6570d01493e11b933ea497195c9b5524584b60722916cb7516f61fec5be5209913e21d410d51d98c22527a8cfc27b036d044e3258112a2d31c74a01513ba73e06f228fc6370a3d44ce2e581928e931d241385107a6420b32860cb5f08f22dba813c8e50a053dde027839c9eeb0fa496e4f738c5200c45a1c1591da528be325805507451a7634e820e9283250486048bb806a01fa425c6ff0bf11f4e07584bc8a2b185c303877887130da4186411380aa1e4202cc0592129018e28a850f0b110166089924b00c6409c02c83e307a20f941ee922d241249148ec84650c0a1f4a02cc063204e0e2402d90c100ba45a402c8b4287130e24089924b109644ec31688bb249e1944031902700fe24bea0b945a8713018c813838901be48b21c4c3892412018c81381610fe64912425c8bb00c6409c51791071096430402d892f00fe05640f6919e925f212c49790c0909728bc883804d035a22ec1c4920906fa044c9258063204e0244038802b1ee63dd403f88450df6051c4254f7580c6409c02e9169028e4b827b9c06302a6409a517c3892412250451790c0909701c406592e3046e19dc4254a2f809a0df40d68071012200ac0748f7701960d5ca1a933c9283018c0699026925f018c813805b0226492c92788450df6078c8b488c384764ce245dc3892412018c8138033006a44ec8ec864b08ca4fe2060c0c1016d11961f382ce8713018c813805f249e044c92586511ee63dd4232802d009e013402591d92276441c31588bb0cfe44cc26283889177018c813805f1176505ca5748bb8226492c927870524ae1bfc315887110ce4e74485919f04220db413181e5046e212e99c916888cb018c81393c300c6409c04893d7245a11940198035006244ec8ec910708924eec036894088cb493c031902700be044c925865111864ebc232846307624f5c916809d1ee63dd4425910702a601fc42392cf2616494c8ec844927764fbc10883331216062489d85ad0c960e8a425d24f0226492c3288063204e017c46183b109fa4ebc232846327ae48b4048809d1ee63dd44978a2f248a13a494391d924a622ec967884b123201fc89781510e0a4d9c2b0528787f24a1a929c62b282928be031902700be058403f884500da032c3d2824322d124be9278063204e017c089924b0ca2230c9d7846508c60ec49eb92530c5224bc92281611da524be089924b24a618a4916809d1ee63dd44978919259e50548ec844907f228ae2738830925f044c92592530c52493c328868091874f5c916809100c6409c02f924f0226492c32888c31182212c48f941d00fe057c0a981a1034605848cf9107248a01b4073892f24a618a433f870524ae17ac1b68a2b145e00aaa0ec1132496018c8138033006a00c489d91d9220e192c22482cf07460fe42779245124e494a368c6510e0e117c36843fb8c7a0fec167541b80a64a1a167c04f059d50564b193830b2a12c4a08c435281b232c451540184fa5002a05c0752605501e31b938287e319a41f854018c6a06f29eac16100fd044e0899095a7aa425244cc8990599044e0fa919f2802493c0f491690cba018c813805d03e244ec08981d3046e08eca0390c08227018c813803310e2505c03f83bd0226502c904411380c6409c08983c5009e4762a05c063204e19a414f93c2a80f01b49f9540180c6057c81353f9a45a4f5e03180df204d4f5603180d9204d0fc61f8829e8227018c81383bd07960f1408953c381a6)) (q (ReplayFast.packedGroup 6 0x52a61ad80c3295158ae24183a708d550262a884b5281158a60c9804d27dd589e1358948ac170324b0556258a3a1582b11d4f3289a5762aa3c1232a8d5886a2b961f83260244af6561d9c6614cc712561b861a064cb0cc0972bd9585e08881230055585605088cb2bad584e1c68456abb3166c35795d8ac231074af643b38c0a0ecaa53c04b294d583e37d81d0ac1b0c1c17e8296ac17031c01553c7a78e053ab04c4890b2e49d2b03c6ab18ad581622d83f908b1580e135802aac030cb44a492a704da188aaffc5a9071a573c27855fd8b620632aedc7992bb551c62d8832f28e223f40c488f9056657ee088802aabf3013c20b55f7831257dc0c5420ba54e082c18655f7809602eaafac18b0312012c9f755f384da0c32af8c6090c0a1e8aae6d5cd053957be358892310c524fe039893eabdb25040c955eb809e0e8aaf4c74b0c451fb620b87ed0819579e1c68452841f025c10755e5ab72562c1db55e3871a156c27b55e1901238f2aefc5cd06b61fdaaeec6f10c450a1e1438234abb71e5431155c58b5a5712aecc0a32baf11f4a7748a78d5e229aa94c55b2a5157561a9830caba70cbca3855d18d52124c9399504ab9f160c22955058d525412ae6c30704690a2e1458234914f028c10d487b914e21eaae5c32f031152ae1a394aa8183015406055bb827e5732ad5c5af2b95536640094d885df0f0c17755a78792569aacac72f2b29561e32b9586aa570dfca95557380ba55caabac3cf2ae91b461e486d0a53318dc94c44e387aa138a419c3d910650ace00882b2a9bf0d1ca6f55578b6e56ea996c65126595526314957aaa7b18d4ad55391863a4e42a62c4792aad530e2e09548a97f0cbca61531f866a53128cfc32d297d11761f2845c918700f48cf47af80ba230a0bdc0ed263d03960bd80e48e871ebc3a15461868a5182a03c041280d4fe603293f8a9c3165ca70550986565422a35c3db28d54b7601f92dca9ef0c84a7b54718b5a51c2a6ac5a529a91a6628e86989eeb014c7ba424186fa0902a83c34d10c10a3619492608467191411940e9851a03a29aac64726a94b1e1959506a13f16cca9e440388064b1a03bc077213d22f602a88bcab9b0edcadc813d0cda1e8aae5c7b108721622ae4c5c70ab217c2a6cc5bb090a5362ae3c18b2ab602eaae2c1890316024497455c3866204843b78298a8c316fca3055c18b8a0d543e654d38666534aadfc8190fe93a167428588ab7b171c41185f2ab7714bc94d55b98b9a0d6c3e655b7883216542b955b58c2222d2a6ec05309da5372362c6c510d556ce2808854889b4fac7a94233809a08cc0e4443f887e11342c442ef806a18ac76986550c564f7401a8919122e4b3c9bf89630a6655fa176c2ef05da228aaa6c5bd0962553428255b1806618b476940e981d21d2299cc05d2671147e967930b0a3d4d560299354ab5f01a40738167029d50ce3209432ab5b17ac41255ab850206f2ad4c2730eed569e03286d0ab4b003c97955a382fe2ecaad0c1ed0531100620081d2ab3b18dc020959c929701944a5559f808218dc9be53b3803e4ecaaced38325924df2acdd39d02b25066a0c8866a73b18dc9ce530782a24c1aaccc62b2705565e1f38447075956563e2959386da209aac8c9370ec5563e117844b0179563639586390d95562e33686f6ab03191cac055898aba155417d55878c4e19faabbc59f06461f021fec64300920ff4abb558589862a929c8c0fb2721560e0ac827b164556061fc9580a5cf4b9c36454758c7251d4365553580a254d2ac0c4e5073555fe02f83b0aafb0a4c098557b8ca61a02abcc64307f255de223839eaaeb017cab9c16500fd55c630786ce906f20dc301556f9a4e55b63ff8d28aad713fc9cc55698e0219f2ab3d30f0375559621683dd270545a6332916891ff16ac19888fe8d6b1ad435e8622aac7190c32084f0915b224c45655618f6e557e34d8588aabb16b404c80910b120bfc0c5555ba582012ca8f414b828e052c0155535852654d2aacc37b06fe114aaabc58f29dd555635d86b30c45554e3b4876d0c4555260fe80c52a91554630886050ef1553e20b840f0cd24b8aaa6c46b2a9720f44745549868e1b94825554781620632aa2c34d06b620b2aa1d1b720060f148f2554187ae0f548105539a3823fbc1f191d4a723165c3ae87c3272254e2a9fc697084154f619b879aaa7714442c45539896214cc268543f8b3650fca7b54f58b6653d2a8fc5b32a3d54de08c829aa9f30c4ca7c55358c920722a91c5b32a4554ce2e487ccaa63046c1f55457865e515a484c58f29362422a97c4b1114154b640b95278dda549aa95c02b0c361082a94c11b09e553b635594ecaa4f0d643e555258b4e4a52a91c1192a3d54862d285c5102617caa8fc3370311547619b92c1089621aaa8dc6e50479546604e8434aa2f0d3c40d950caa0f1694a835515813a06124a1c1fd1285544e1308dcaaa2353e411e887f10e9543e19592d0a9a3169c1948189069e206c2e294d106dd543619282e106dd539ea73894caa1717142f85509869e20541b7545782320612444c23d111211ba18fc31f28ae1d7442e895329ed541e41092d0a8871844a2155058b361f02a81c0eb2a031d2c25e54ff864a0dbaa58c81b296153f641f8180a9f712842d194b2a8a71684a2954f983fa086aa7bc6af0b36) (q (ReplayFast.packedGroup 6 0x2d3c4578d4d1c0a2e44a3092ad297d22be18b8341298e53ac4b08b19115d2e461a08d4d1c0a34245b9d28328c11d8662286ab0ec12d7609e8b06969f2e446f68bf096331aacb038c37260230a2583c8a5160e367c0d08b72960f2dbc5ae88a515e62c1c9338b4f17a2093c354859b09262c64b3e86db1aa52d765b788a515e62c1c9338b4f17a20d4c1278b5d163332440d08b1896bb5b44b214b4f9af206845a74b07914a2f445838c451b0a366c35586d909120bc438688391256033c43b8932960f06845838b5d1bdb1224a764d9b988a361435594ea96df22945e88d9b156a2adc0cd81a10682301c5b793571ab637b49338e23252658dc25496d72321388e9758e23066638fc6cd8bd11992390468d811928ae4a5405485752cde0c04af64e41862e0b0ca70884390864e126f6cd5b1c7e366c18b8bd118da04fc7068e412c4625846f6884126025b5c1b15357914a366c0d0813d16dd354ea4c949f0e1a033c175927a914b096c4528e3d069a54346a98e4318de4d5c35596a319ba0d14b6a56a3a6ae5a8a9f2c1fd27c9354e09e88a59c7a4ef419496672d765c047218c6f0ff61aac45283210d561fec66e95d31aa55c061698d1cad7738f49ab8c6f1c865a8e18e86ab1c1e1b6424494eb10721c3417880cf2d7624aaa7fc2df29fd22961a294eb1c1d02d619980b484eb0d14b5142138632084c13e827511490a1618882849a1334241618d4cac77581cb1d8c70adaf5b5c68d56ff8c6a4df2446c88d2df14e2e339938aac2315fcb0856fd83fa0c6441a56fb8dca58f2b7cc31d0f855bde0fe8c6e85ef53d484f83370f620d34b3392c12a3e0b64074825504b60bdab7ad2712a095bce2b587c0ad63581c6f88c710d5a38fab03d6b10d52581ab58d6b118d91b1619a86c4ade3156c92e56ef866a0c32b76c41b2b155b9e2d4845b2dce1162b75c5bd2c7959b61ad87b3254e59b496856e98042006c06556e7871a12aab36c6b92cd95b962d48589088213e2a2dc34328b55b7e6ce96df1ab909be13782be8507099c14156e3827e1e82a67c75d0b2e03eca675357a6ae390ab51c5bf2d455b8618e9504ac7b106423e846e999f594cb1e8cceaca7594c66486d91969594e36d9652adbf0b0c68e56dd891211a2720ce4128c238c2b6dc2492bbd5b661de84aaadaf0b0c6ad56d5a9d63422b69c6690c4558f6b1e8e40ada30cfc1a38da0acfb59f46438345199d30de61b82c318895b3e12482628d3b12e425b82708497092c34e53e586861b6c2df93e4aa37546c70656cda4be562a452c8a512a61ef2b65c8192bf94b9e32092e6ac2b58544a75613893e584ab64c13504e15b1e1a294c6ad8b03b413856c38c761dd2b60c023002a02e2b57c38106f613c2b3ac3312cea0dba698c8112bf91d966ae8e450f0a38ca3b0cd311b425abc6cd45fb8eca17ec3b055a1ab420a72aeec6ef2bb95936b5c964d01755afe33886f2ad7b0c4c10d56bb90ee086ab1bd04d2c6e37b2b5cc019001e02ea8d1c7a123455ade0128017016d5ad6198876f0b5617fab04d31304920eda6a9cd4d1aa61b64b0456b388665134a7956b18d5e37b2b57c34529d63612b56c209015649fa10ac2150f795aae30b860f0f455aa61c692e4ad4f190436456a58c8a1b22b51c7850fc151b63db946ca9d71b6424494eaad43183c364569f829244d2af9c7b52be55a76025804d05355786af08d9ca63b16a498e569b86b6587ab4cc00f019559d6b3a909e8d3b025c34e5697802257b2b49d6931c855a562d994f52cda1a541db55478b620cbcaa356939c8a1ffc6ce5631865e048cb1855fbaba60cbc2d8930111fa0accafd95caad23530c6c2568f98de3914a618e0ead1b01d40a74889868e031437285c108fa106444455d584d25752b40d6811bdd0bde17b830cad170114095562f8b5e1afc2ff54e5823a58ba0e7c1cf039a5392b44c34f10325432b3cd6791b39546e1a380c52a355a1e2129406ad0b1e8caef56838b52114ab40c32129ee40d4453567f8ce61e7ab3ec343068e3582b3dc20f061959e6b208e44acef173494e565b8cca596ab3ac2912a3d59ce2c480992bd9526624983470db65262a39c5c128e559c62d992c1045e17fab37c229052959b63d895b9076e17343369632acd7184c30c86f2acd3005c014812aaccf0d341b756658afe02a404d566387863fc221ac493086959860368192acbf0cb409180af030959763b98296acb7199c3fb565980860232b2bc6670f3d595625e8588aca71b94706563d8dba384aa21d4432c79590e36d86a909262554768870d0b6a0bac494819310fe590ab28d47927e1593e034814eac9b004c0a7561b8b9a586ab00c3592c01592e2df94dea53714cc94d55e1abc2390ab24d3a90ec5591e2e6835b127d591613580e70529590e061823cac83200c71e563f82420a6ab1ec66d0f4d580637886ef2c0158ee3568df0ac731a8410d563788fa3832b1ac1192a3e390ab19d29d026558c60e28294ac5f071414d562d860608d2a45c6bf10d50426369877f2bbd04162e0948a800704240018104ac5315dc2c1845aabfb1bb41db5293865a0d5ca2b9293015202bc2ba857b11f2589c0155537885a45c2103c7b7040e0c32a5fc32f2602515c94985750b161efc3a994bf2a6e0c04b14415b8276056a10cc6ab03fa086205ac0b52bf9) (ReplayFast.packedGroup 6 0x3d02b9ecf03079a3bfab9dc4e90ee55ce61ec83df1e315cde3258f74ae6b146ca105733ae660f241ea8f12ae673cb41e18f18ae635cc41e183cd1e355cc679783d91e255cbe77f80651dcd5cb633786fca7030fdc9c0572b8c0a1e72b94c7b70f6a06b41bd864b0c455c9e78383fd1e015c967988f1d078a39a2a57c32b295d5c8e3239276ae4304aca868130ae3f18ac1e193dcae3b0ca40c25719898618cc3b146858b521a1427c44018cae1002b00c7b32c014e2631b938892930cb44a482070ded5c5eb8b97191ffd14962929494a6d34da4476571b854223b2885c27b04fa442ab8cd1b307b647eab8bd71720320f148e6571787820f3c7f7571580ce02329d5c663275517ee02084c304fa17eca0053a9a75206f232dc65b121d435614090d4ae2701040df57118b0615e4278570f8b5213c29c4d3890715464609c923704fa4642964c04128024b241c5570d864a0c041b7570ba02240643dd90148bf74ea42fd478986561e22a57c8210f3549de2d0854d24ed0a1e1968307050d0b5e13482d7295d5c2698981352c155c1e35f88110e795c16195881f29155c0e1618362ae0319a417d46c38d861dac2ff54e7a9c21d74a735671866a59c2b4ac3372d2954a62d69528ac832014b205575806655d2a72c2e329c95bee1949666820b0d1c08255c98b425722a9ec03d2a795bc60198138a5ff01b497f513580da44d2642c34519095b5e28d82faadab3f8c1ea900eada30a5ca0d8294ad770c843df56a381260c32b19c63d2c653e6e06f80d71f355a7680580d321655a6600c800f016d365e33b86229b2336442978d96a55b1144956420d841a1a7ab3ece3f073959beaf596039fc6580c807565d8c0a0ee2180c30105f20a5ab2ac0eb025530de0d38c36aca716cc2ff5651812e0c32b21d07108b158ee1ee91b4ac6f585c0c45633809e1e42af5d5eb23860f148f85607abd63f8cb01c3c31fe557ae1e883dd234d57a62c7858d1aed57362c7858d1951566eb4e93eeaae30eb41cd88310c8e0a6aa9bc5b325820244ae3551b8c7a1e429f1c7851b290abe9f182aeaa23164c2c7858d17bd38fe02a8e3e94d7163c2c68a6aa9fb38ec2978e2ca9f30cbc091804f030952fe2d7845284d709ac184826d2ca951a62d884528ee313cc27a8771073d203e0d6880ea8ab0b8c09096f0a87f1814ab853d38b22164c2c78be88ea30c043a844e189c251a29e1c1a7033a2f229dec5272bbd4d9ea9b918a862b0c5418b8c14a6af478c90983d120014cd6321839aa55b190caf5426f86aa1e541374c4d885a3132941c7b304d24cd2940d5f125ad2eee0ce8bba9f13173c5794e3f865a013c02995cc9c47346c5b5852f16cd347e68f8d949bdb0ee430884bc9b3f16442c78d7e9b370cbc95396030619357e30886050ee5356e0d681b30c3e1834b2e4d538b22163c2c68de49a3f14bc6c74d1b8a6e14f470f4d09892e12446d74c918b6e140a640c5371b2931c600c93d298db1abc190943e986f068c4b94c0b8c3a182c3bc4c078b564d843cd4bf184ce5bf25e8d2610ef12f0e2d9963297630d3ca7f4ba58de21e8a5c8c6490ee92dbe3ba860526112d7601a959a956b16b40c5476185760c322fbc35b0f660cdc953969485bf02bc08b8184843317dcadc83b70cda0d6c2e682190f660b7c199824f2626598455a82bb061a025c9c342df85be1d8243fc2b905cd0aee15d887e85bf17dc10c83292cce0b7c55bd5b90652599c1ad82b926260edc3d9887f061a096c125421984322bcc2fb95b9076e5824b6648a5914a037406f8f88956b0704b2848a5a0ae03647ea421984b60862441c0112d310ab694e95e90b1108662fb82190559220620984aa843317dc1a7821906561eccadc83b72a124c4c15c824b061a53fc43fc0ed0479086610c87618bee0ab6b048262847b1d341384219a77a17dc1a7950d0432346c6148d1f17621aac19083b72626027c369813d0186337412a8c8103fa0d0ca8842199c8631bc9de87610d560b9412a85f7069e5434adc83b726261dfc369813d0186086433688a484331aac18e87ab174a2f0c0fe834304ce21fc11e856b1102220c43b9271112608643e1827d055922962e6831d0b3e027caf686f728f2587c008860720ba0724824827d04f653f4b7c487f86862d723b0c255063a1eac2fb8c07199205e41db931303fa1b4c09e80c32786356a2fbce450ec2229498f85f690eb170406296fa8bef1d8445285f729ea1a8484f8b6f068221d440194eb2a4604fc630813d06262e4243ad2c1013a547caad83370f622ad455b8c6d10ea332409e835701d20c34104815a90eb07f4a7c887510fe546a452cb6f0336302218dc31b17a117de45285f697a31664a2a4b6f914a36725aec1fd04ce0c649b380cf241122963b0832b114a2d3e1a68b0785ca0dba452c76105ee4ef23b0ce430ec20b044528bd11c7a2d3c1a0831706c622a493794c71c1d1d864528bd116de2c1c3b08d9f03360d046058b5d1c22531ca7589611082093c638963b06264c041b18d1f058604f46af4b5d8ec222946cf819b18162dbc1a08bd1199a1b6c13192671be2124c70880c529212c66320877a8ec31d841278761114a2f445a7819b0df2594c58c8c08969f22946ce4b19a4ce58dc2549232915f16c49404761914a2c1c5b78bd1027e2d743b0819b062e))))) (q (q (q (ReplayFast.packedGroup 6 0x17541d1811307f23bb42308e99049201b49f986f90e3211622eac4bf09ce1d8c13f8eae88cb017c3258ef50baa3bdc31486d11dda0fe492b81131cfa139c0178b431d5d117e1f480c12e52192c33187b50f621194336851d2eaa5ca432782ff0612117cad088bd04ba08ac114870b0f5e24540a881590dea036c73c491587a2017c03f8ed5108a505c9bf891f113a24f436e95871ee11ebe01780311cf11c2e7bd8f731d811bd61e8894b0dea24f448b92ff01b239da37acf4f1d863dc41fc81590e022d1222fc3d12e52193c325805501ce05ac27383a302260fe422f8f4b1e9e252c3148ea100da4dd222fc3d108be245c49e8f7b0e0e036cac38e8f08a23dc222fc6fb26fe23b444e891b0542117c0a7806d1d4d119606083e907a2017c1d297290c9e19ec33182ff0f660c2433c84650dea3e0449e89170df64dfc0e983b1046e13f499f86f91ea2097448d88bd1d520a640b592fe8deb192c2eac7b50f625d52232c3d100be1ecc46f8fb50c4e18a437f974b0df23dc412788bd2a6a09cc75f815912890fa6060864b03de198c3da87b11cba0fa4baa80652e52192c02a81ef05fe0c24738862908ca044c1cf84bf09ce3964ad0827f117a097411480b51caa175449c8e728bab19b4736974d2b45119603283bd07f2237c7328e732b4e19b473643e980ca07bcb94864f0f66399c1e694771ce619b4736974d0bf2245c37d937f11da0ec4150940e81835ca4327864b06f607bc33187b70b0e1604182857b0f660c240d680c11cba398c0d5938b0cde0afc7398e6d054a5d3423283e91cce13942ea974b1aca39acab489170df607443728d4e8bab5ca432781ef04ba1cbc45e95351cd609cc72c956902ba441c48e44e59ce61ecc73886290e7e358c5078d690cfa095c48c8c890dc2521a1f4c1ef05fe0c24b9b83e91cb2044c2728e712b4209fc45e825d19bd1196b94866f1cda160432581ad06f615ec3db8587271639cc3d994891ce90306b9487b101821194799822b2e9650fc39884511e5a036c74144658182198c37a97290c960e0c1bd87b70b0e16042bd87b10f6606b49c584650e1608acba59597117a50fc130872f04e611442f689150f5e3d7c7c38f510baa5a4a48ad75101b639f23d7c05d128a01f47da470b9de601647ab805d07ca3ed2232c5810c9606b41bd857b0f6e161c9c582ff06125cdc1f4811309ca568445e822b1de61c2c02c40c18cc61bd43d78075249e5ca433785810c9606b41bd857b0f6e161c9c580750c4e193c060891501b239f4232845d81be3bb2060c6272e52193c77c8f7d1ebe01741f294410802247c11d94171d52117406c8ec501823a423d7c6270cc61bd4b94864f1dd6017448a8f3b0cda3cd47448917123e1beca0b89110f5e0a8474f806d1d363cbc22e80d91d6e3a0c060c2290122030274dc7b30a3a1e82744d7290c9e189c48a8f3b0cda55a479a4915a84651fa37ad72907061bfcba586f51dd63ccc02e86270e023cd43368f3b11be0ef41f281132e9e139c2728eb7122a3ce237ad7290c960dec3db85870b0215ec0d6938b0cde1bd47be870100b11bd6b94866f07061bd47b68ef50c4e017446f83bd07ca044cba7973709ca3b0448a8f7a8deb192c1c187010e0e5d447a2947f08ca0f9c4388e890226505c01786f51eae5cdc272870b9d7e24547b846f587ca55ca331c1ef1cbe3b9c3318efd2e521bd477f86690cde3c14784975f2e5219bc78486691e0a01d402a837b035a44bc48b891f0df6505c3d78e9b2b323c0c22e8eb101ce00ac048870aab3301d4927c51b07d24be2897d7290cde3c243348f050c9e17e41f18f012b2e55a478346f58dea07c478246f58cc63bf4b94864f03de397c773805d07a21bd48978f010bf2245c37d937f03a6246c11b8e9b00da4fcc06d8e7ea25f0f443db87b1225e561c783822b0e625a92897c3d100ba1ecc48b86fb03a608dc99f8f0912963a6c03693f30e17036473f46f58c9e1ecc37f974b1e0e1c043858f091e02510448b86fb249e074a331cee703de397c37a8eff0cc60f140f88f052b323c244a58e9b225e01b41e2866300ba245c48f86fb26fe1e94a0b88ed0762008445d82a109fa05440a755998c5607bc72f83c50cc600d402e87b32eae19fc2008919122e08dc967937f2b3244c423e933f1e015d5e0f78e5f05de3c0c3d887b30dfe5d2c78387090e163c3c78085eb1056095437c4ca1994a1b6465046f58f6e1ed40d6837d0dea3c1431f96d28deb3b9c0f78e5f2eba3c34330837d07ba1bd43378f092eae44be897975f8dfe1c04ba58f06aeaf017448f94171176058406f8f030fe63c0237ac62b0cc207bc72f803506e601740d587b70f6a1ecc0d686230c8a19240e38f071e165d5c39f8919122e521c96786fb0d224cdc0e98f091e0208dc39286f4aebb1ed43d9975b8a525d66339879caeaf1ed43d883dd2a922e447855565805e189cab2575589ca1dcaba9c0d91d0d5d467768ee91dd6565c779574b8f6e1ec4ba5574f9e5e3c6c7ac866f2e515d363db87b10dfe1c04735974b84565a9245dc3dd11755d261e883dd1e2555a63139568ae8f3d541e88e66ae870a94ba157459e560f1473a57438f621ecc6998d670ffe35a2ba0d73f1cce3cbc1e28f1aae7f5cfc73083cf1e255cfe1e083db1cc5595e3da87b32cad5ce6b9c8f1b07aa) (ReplayFast.packedGroup 6 0xb5a49cc3210d5616443e049278652571248dc13d2dc524560ae82cc91e316842f748df8b8a12aa45ec04112c522ee2d294ae909f295c2f8484b8e1252b23d7c5810b0a14ac72e8e731cc6399c15284ff1a711e9692d8e3c8f1f1994333866b1efa3d647848ef50ec705944a24055849201523a1c7b10f661ce4ac946f580ba1002368d43125864daa358c6a90d563162338c2490df119be33886fc8cc7199c02d446388c62282294c7250a51180e39c8518856f1ed43d98675056e1e7a300c781290d17e63d887b31049175603288de8a531edc3d996be818300d406045198f621eccad645178a2e1b743728dce8a2f36ec36d8db489cb17ac3d887b30e662092271c4e31cc63cb41f08f2e89c7138c73283c71ccd138e1e583cf1e81136642c884e89935d2473183c31cc112ce9cb8e6507a23cb2232cf311e3a0efc7a1446187be0f1c798445f8e7e56421f4c6910e021ac21d8c7b70f6619bc39286f2859f1edc3da837d1b2d00360f1800c854714740eac7b50f6619d43ce400d83da00320acc7b50f6605620e1c7b50f6659fa0acc6730a321e7202ac7b70f665cb2006c1f100aa003433187b70f6a1ecc0d681d52e523c741b9815906fa188c31286450c92070c7b18f67054614a43ce42a39de206ac18287b106120afc7b48661054a51fc39f84c91ace30ec352860282b307c400681d52e523bc40f78f312e4a056402dc7b50f661e743cf84fd0542016a0eac055001a07c477886130c0a0564339866d2ea63d9479881ef009a08a40e481d51d4a252c1de83cb2e4a0b3c7a141d58452013417f857b035a01b4048963720e1056600681f11de20154331830506120afc7b482a502b20984ba18f6b0e72037c7a14159ae963d8c3d887b31ac635a46b386ab0ff630ec7b5825b104d016e30093aa80ab00340f781f11cd100be28e879c80431edc3da837d2da5003633181ef060a0c2401780551cba398432b862b001a398c02d800100c2395c9a582bf1ce60a9401092530cfa0ef4ba692e11cd900860f78e730c56195c0d587b50f62246448b92cf0df624ec0e88237004213f428d878f1cce1cfc1ec84c11ce2258c72c864907d1008603a862b03de0bfc2bd92e30cde39b4ba681591cca50843f993f30316032c1de84e500220084638896302ee12fcabe415983de138c9b98e5508460396026822927dd016e0f7800d1cc6195c3da87b300b6245c37d93b5122239cc150967e80b707bc0068e6300ea18ac32b924b1cce146c02d8e7311be19f41de974d225a39b202dc7b50f665d62006c1ef2e3e18ac1e1806511be39cc1b98657035639443d487b31232245c48f92cf0df64dfc0e98911076244c411b82a1054613f42de85171cda252c23186e31cae521c03693f30f4a12cc72a808f007600344b193830b2a56dc47a80e525ba1d0a02ac02f0cc6015402d80350c5603060af8ed280b70f4402f86551dd2016c7948159018217e20acc3d100be19543d989170df64dfc0e98911076208dc15084fd0a2e3c844a58e9d00da4fcc06c8e8080b751fc9cd815880ab00bc33181ad00b63ba4789805d00aa51fc37d891702b20f8c1f28f190fe63c6a0acc6571f6a0306a2086ff2e963c7a02acf130f6a1ecc79480550a5219cc29386250f4e0ef4982405b8cc6016c06083dd0c560754a0b891f24a605620eac66300b603040ac805d02be22ea0acc7b50f663bacbad8ef881830f74315830506121dfc32982bf0d02246448b92cf0df651fc7758ef700ea51ac96e8eef1d5e146c073816b029d016e1ee862b006a1edc3da87b10c92030432986811232245c48f92cf0df6505ca3d938328fe12fc211877b038a070414986cf1d5e3bcc0ac956500fe39f402d93ef1d31030632483dd0c561edc2c387b50b0215ec3d881ad03aa0df4311938b0c9e1a0448c891f259e505ca3d80c107d312fc149877a83ab0f7431587b50f623bac9298919259e51ec25f877281833be4762805d02b222ea02ac7b70b0e16042bd8f291e260df49c5402f8cc603041f4845f09b2015407383d108c2075401785d50c4e18a47ae8f7108ca55ca2eac02f07a23b4c0a8816526ea03340368ea289b3015427785d483ab0754b9487b10c4e18a47478f7104521144a1f41d58cc619ec06083e908be015423083d100be0e94b94864f0f66237c0ea92530542245c37d937f03a60ec444e80c509fa1e8433c8e911d5201b49b1446187a2017cb948eef08c200bc73e8229117a54d477b8629124e245c9bf88e71df219b477a88f10da23a6477684492b351186777816508c23b4c11586292a6a3bda02ac3d100be01547778eaf006253042308465a82e5d2c48f884a80ab11941e8805f074a5ca4327867b03de1ecc02a841509b23b4c03f8ed50c4e2114a0b823726fe247c44e85f90dfe1b7437c86f489b30f4401887af1d763ae426c94771d7e3b14313866d2b4e3b0202ac46507a25ca432780550ec600c43d78ebb04521124a3b93ef1d8a3a54336894b1d811d8e1e8805f0f663b4c03f8ed50c4e2114a0b937f123e22742fc86dd046e1bfc99f86f5ae963db22eac64b0f6a1ec43b9446582ca056475d44619dde3bcc0b286271da5117e06083e907a2017c32586630f6a1ec422f846508c25d5477b4461ae5219b477c864f0c9601542c3857b0f6618a449e873f1232245c9dc937f275e)) (q (ReplayFast.packedGroup 6 0x184c37987330cf6049c4738a4d14ce2a6c20486a90dae3b4c928924720521b6c0b080d313c225f4ae890c3062e0c7412389ed2a1a27da36bc6a906fa0dec0068e6b1eda3ccc78f8edd00be1b5c9d786372ba222fc18e832126165c4a473c6190c16290436389790c261bcc399812711ce005c01285a70bd226fc36c92510d522924204902d0172036484d49bf8b4e19ec54089bf06465742473c5c70c32182c52086c712f211d430986f30e660dfc1c080250b120c144738a810d5257b4b11912d13b609444f648e7801a11d433d812706fa0dec36c8f351e423d647b68edf0d52501c0fb88b3256239b49bf88e6948325e430987330c161274347497986fa0dec4bc840f03ee1cca4bcce9f0e6525ce2e1852a8e67119c8838d4f0c32182c1be801706f60094209840d093a3ed43638ac912e625e450d8a410d5227b43d98d971da6169c05c8733133927b651086190c261bcc52386d924a23db47694979893a11d44dd912d068225e453e8a9708321b64a3980c3018a21841ab89ec92f306844bc808b12f925e618b86d9293e022c4bc512d95c22a0454d83170b361aa420c95052c46066c4a789db137e232ca8c92ec9377365c00f80250bd24c4c9c383b692e71fe46a7910706fa0dec2098fb515923dec4dd899d032a022c4b949bb9012066c4dd4fb58b4a1ec47da5107824e296c1be837b094610327bec7fb15b93d1684b80cf21853a967a28ac89d2b168c49d4d4f803e0094a838d3984aa032a49bc93714e61abc4e849378d521aac4e347338142425a233ca5b024f007c00b83bd024e023409f8467024e1ccc557853102ce3a9455247338e660ef46a7826109551d7e1a691328e6728ec2338f7d0e663a5439c8e9506f624dc7be84670ebe0f3478e8ed32db124de1de8d391d291d7e49b8e950e720ef474a8f7d06f60df4789875f126f24dc7bec46707a60f641e08e95024e0ef41be81f71e62479476993409d2b049c0f98467024e0dec74a81f71efa0f041e691d49efb0df41bd91b307b248127bdc5c71ee7169c2f84ea586f60e0498c4e9588ce049c1b081f706f63a541e083cd22e93a561be837b23020f648b74d4f88ce049c1be893707820f641e981f723c924de2338733824e07dc1be837b0e6646a41ef91a48e670f341e391b688cf049c1bd893708ce07dc3994467824e07dc2334d398c26182c75244679a72353c74a90b71ee6459c49b872504ae119c91e4f7383ce049a69cc93707860dec0938d4f1d2a429c0f3872504ae452c8e3846788ce34e274ace951a9f0ef46a7837f0702129c7be84aa9d2b007c01282570195353e1be837b2e623d5249bc37d024e3a5449b837d06f6469c6a79123024e0ef400f8017011a07dc8f883d51ee6478c39c91fa926f0df41bd91a7077a184c305893723c60f5434791f0926f0df46a791231e5e049c1de801f002e02340f9917f03ee47c449b8f7382a20d841c3816721cd3a560f9917e9ad34a149b64d4f83de049a49bd1fb0ebf3b4c25547338e6646d41e192128e670f241df91c28e5301f4168429390ca24dc3af412786f60df4093853b077a184c305868f024e0dec1be853b0e6e0a4a29dd5eb079e0f941ed91a8824f0a4c89681270e66353c8974127a25a0a4c883837b06fa5d04b8b81271ef6353c394837f07022af429a853b155e2a942d5950f1476162440285c915b9353e1be837b249e15061e083cd1fc9049e8838abd0526441c1de812709490a4e6b48f72824f108c896860b002e0dfc30e837b070200942a08fe3225e1ca474a82731a9e1dcc25f85a925ca049c22d8293016e3edc108925780824e2274ac60b0c3a1dd46a7d70b15ad1506305861d06f60e0429d8541154a262c6a78e94a25f0df41bd9602a25b0dec1be83bd0c26182c89696070d1e403a4fcc4cb050227e2896c60b0c260ef41be912d078244ba896c60b0c260ef41bd8fe306fa3f7c1e6868f1fc9441e883912d07820f3c1bd83cd1fca0ef430586130d1e0dec883912d079e0f046b483cd0e6e3f92927cfdf24970f647fa512da25a441c6b4924b06fa0dec1f283db0e6e46a2925c37d06f6441c6b4912d1fbe0f6439b8ff4a25b441c1bd837d077a184c305912d1fbe44be1ec868f1fe944b6883837b06fa0ef4309860b07ca0f6c34791a8a20f0dec1be97411ee63dec1be837b2bd60ef439b8ed306fe0e04a508f7d8b463df27dac37f07023df62e385889ef70df41bd9607201e3dcc1de86130c161cdc3474f7386fa0dec7b98fe31fe60efc8004f7386fa0dec7b983cb07ae469a7b9c37d06f646d41e291e29d370df41bd8e9a9ea3184c30e813f2d093d163548a789e53168caac4ed386fe0e042f185e90b113aa60ba808c9d4f4a14a004ea58e661a3a74fc6130c161a3a6b4cd6906fa0dec74f4ea187ba598a74fce9f1fbe0f1c7f04e9f87a60f047f84d6987b635a274dd18522f60f0c8cd4e998b3e535cabb4e958b525aba748c5e70bc24a72744c47d151939f62dc8a929cef39dc533848f151939de23c848514e536ee53c84791525365e3d985c5253935a61be837b07c20f3c8d24d65a766032a6a7c77502424b9269cc23b13c1337e2c1968298b3132c1c54b91808657e25a2c17f02aa000a5a1c6050c1e1b2a324c7450c922e44ae992d692c718d402093a92e31252e316867e9277171c2f842d78ede) (q (ReplayFast.packedGroup 6 0xa47958f3d1ea60efc3998a1482eb1f7c15a8abd0cbe169c389929d02ea0664251837f14291f7e15a8abd0cbe169c38982330f721f7c3ff88f7135600a247bc72303311f7e32f82b5157a10240ba81a113211cce2ab87728e270ad42e38abc8c43165c25880fb29cd0dfe0cc837d003e005c1bd871d011a1322119cad7056a2af432f8199103a1c64a7a4175856a2af432f82470ab25494605837f0466427c56b82b5157a091c2ac865f2a4a302c1bf8233213e1024399817486ff0ad455e82470aba296a0bac2b5157a091c2ac865f2a4a302c2d3823302ea177c014c02914c108ce32f82b5157a169c123819906fa0dec38d8e9105fe13240b8818882eb05d415a8abd048e156432f95250aba302c1bd8a79154a281431083850eba46f20bac2b5157a091c2ac865f2a4a302c2d3819906fa0dfc1bd8f290e26115438a82331eb244a4570817502e23a6c8858a048e671f7c3998a468fbf1ffc51d465f833209844bc4621891a296a15ac1a711ee267447b8c3711ee06643108967056a0e0408d951f13550ad609f82b514d623dc0d38a2711ee286c3ef85bb056a197c514852f0bb9288624884971491286e15a8dba93ef5cec14a47df8332188456e465f8f5a1b4c480890324de4b643ef87db05e60d0450d8a2914421064ad9846887030dec1c0811b0cbd259e51d880515b923de0cc86210c32184c37e82590331119e12c86fc856b06641bf837b136a0ad438c9468856b1c940ccc2b5033211d4b3588f71e52548423348f7833223dc7448a7291ef124c53c44678c32182c36385a313ed0ad6b358a41033359ac47b82b5159a299c7b68467002e00940cc84090b423ed476985a30bca02e4b34893720fa43cc0bf8966833323dc81985ad1da6066215aca672cd6119c47b85e7157a0ad4790899d833a2672566d66b1eda23dc30c860b1e6a1b2a53ec9af0d5a268a4ecc9b5157926560ce8994926f24dc56689d90d5a29f2533c6190c26299a7becf7d21862b32883c1a31315430e4038ac8a137427c274951ea06756e476996249efb201c56b49678f6626740d08e911da6259a7b6c6190c26093c37b4ea59d4a2b5a7acc37d06f647048f783c3244d2b86aa0953889931324b9242b58fd20ad441746f386fa0dec57044678c32184c23386f29ea31864305837f06f65adc22a84571e6b16bc3644a6784aa1bda233c247157a1ecc2e6846714ce26d60ce89b488cf119c12384a906fa0dec20781f7081929065208abc95c3022c2074a418c42126c52049ed86fa0dec4f6954307862a5e1e88fe093db0df41bd91a51d424792389c37f06f61c7438994688c43188479a89ed10225a524f6cf3513da16c447b49ed94f22a5c54988f71e6a106423c8ae10b5a16e44f681a52626030c4c58aa5027a04fc7a88aaf0da614bc23788d10bb93cd65708f21833e26d2769d5b90a9f04f42a74ae195c228ea6cbc35b0b9a0094af64ae186b6173401288192bfa57b254dc6bf29e92a5e2c8858f14f92a06062963c94cf16c494e49f985a60dba4d5c60b0c3a1dd4ae9877291ef1eccb3b48b78b660cdca7a86c1a9161b02459c33529391b0636095c6913b11eca7746e3903e1b04a8746cf866e1dd20c6c3370319197e2d684f88a9f184c30e813f0f4510cea8286a9129e232c219445f905a08621b8c31729b50b5618e92a129c10ad63d885b3253907e68e0842d2109075e23c8908833306644b381a3135506664c58199157900a694e830905fe00345338029037e075c0068ee506f63cac1c08ec709f227e20ebc00d1dca05cc787827d140906fe14e8173052d00a61bd8f2b001a0bfc1848029002e075c25f84cb1d8e04bc14b81bf0f661874309879d1f0e2b74557878505aa28420dfc4fd05fe003418481d7097e00a400b837b1e56132c763812f052e2a04533863306fa3cf43d88a97077a154c55e8ad713161d540fc8f870cbe06fc45f93ab2afe3bec0f58e74837f0dec795800d1dca01040d487b10c32182c1b892cf2616521ca0381bf0d4a108c10886cf1ef107e63d986130c3a1e7c16981a51475075e5338aa506f63cac0068ee50c660bfc3d983090c2618740eb8273052e07e41de854f117a1e7445b845f1f0d07e652d837d1e7a0dec79583c32e8a07e47b541d7940a003477281a906f63cac319837d1e7a1ecc30c861306e200a400f861d04fa3c3c54b83bd0a9e22f43ce88b311723e1c37d937f0cbe1cfc47b814f056a0a8477d806503ae227411b86e30dfa3dfa54bca5b06fa3cf41bd801f002e0234ba24a81801a3b94014801704e60a040978ec694cf0dec795838109e256147b04a6186fe0e047c18588949b1c941db4a41890e2a324fbc6190c160dfc1bd845308aa08bc36449ed90162b5a0c0c42d099606024f0c7dd137f4d342ee49bb81964c4a4bec85d2b6d1cce56e87ff15ad091e2338247094617d441187330b4e25e651d8931833626d2399c24708ce128c9e24247848e1ec44bc8ed30b4a24ea123c7330c26182c1be837b048e1a3c473c1f7081d033e06780d31f211b5e7cb80d92065091e4dd82468813169c6cb42479592091c2048f7d15c1102612387fb15ad091e30c86130de61ccc33d812712f211d4520824714c22a5c5708a7d0812170436c88e70dae39b476948e7a05a1b5e069870f2c7a233449842478c32182c52086c712f2) (ReplayFast.packedGroup 6 0x1c046e54871801a07ea3efc62d00660f44ad893dd1a7e0b141f647dd8c3a3dac787800d1dca0e0473a82ff06123e0c14b827d19ee0f441f281fb1e7a0ebc7b0461d9e1e003477283811cea0bfc184861d1ec205943ee8f870fbe3e0c14b827d0e7e33dc500894512c60f3c77d8f2b1e7a18f416747df802e1f747c383811cea3c3c30e8f6102ca003477280330f6e1ed431d87df0c4600843358f3d2ad63bea3efc7dd1f0e0e0473a8f0f0c3a3d840b28143001a3b940d78efb054a2514503827b07b63b1ca0d8f2a8fbb050cb2b461d82861874b2b8f868c3b005c78787dd02860e0400687b70f6a0bfc1848733052e33dc6708a01054a3bec33596d70c463cf431e974482870e0473a88c91ed618740d787df1e7a0b3c0068ee51e1e00cc1508871283e3e0c3238f2b07ba050c03b48718c3a1f7c79e8677070239d4787816510e1232630e81af0fbe3cf416786771e1e003477283811cea00cc31d863d1f063caca008867117251ac438d6d71ec11f7e30e87df03d23daa3efc00d1dca0e0473a8f0f02be56c230ec2a11e1e003477283811cea00cc18287b306123bec15f85271e7a23b443688712616505ca0095751f063d8430e851d037a4a5c3168f6a805f1ed418287b306120afc333802e8e6700343da82ff0f620c2439947dd801a3b943da87b104e609f4b618f828e6718ec4fb96c28e270a94670461d801a3b943d8827304fa09ec7c1942b1d8d0ebe33b96d687033c3c0068ee5070218740f38efb03ee3dac32b8069075e3d841e683d91e7a3cac3c5804907fa3dfc0468f792ad22464985936d02ce3b1a1d7c06903ee3dac0f3861d060a0c240b693b10026012479583c31e7a0ebc28d82bf029d187630e871303ee3daa389cf0f001a3b9431686570d022464985936d1d8e1b3e02280692619184e48c925287033c3c1828309070207dc7b586131f0e079c77d82bf054a34fa309c6130c3b079c77d4613801a3b9431686570d022464985936d1d8e039c034852702ce4dd479e44098cda016a1c0cf5303ce07dc77d8f0f001a3b9417f830506123dac1e483df07aa3cf47b08f2b075e50947c382bf1f060a5c152827d19c10dee7958f79001a3b94185858705fe15ec749823508b6085c6264247896a153427841758d9a190c22a40a58f621ecc4134017802e184c30e86cf07020dec12385550812169ca928c0b0f3a04f42e38fb502ea4a740528f8086f72af40d3837a8d9f24c41bd460b91c223221c0d5d3002e182c30e92610d9e0e02231c5bf0f5a12c42c685dd120249bc47187dd0fb6140c1798462802f005c51d81a113151bce2e287ce8c33547ca74909e88ff15ec2c085f286ff0d543e5437b802e28ea093c16f2ccd007e2e6840a802f049c6a78abd136a007c6a78abd08fe005c9338e7706f50abe13382ae86f7005c1288d4f157a499c146847f064e2b2456e89eb06f616ec1a386db12aa1a8475285b32a460dfa2a7c6a1298912562dd94de88ff097c00b440b902a1fd21c7c17b061900a61308824802f005c0934025a02e034c85e401f8052153caef401784aa365c1308733002e0ca41728d4f104a599a00bc28d0652007c00b8025258216cca9180bb08960dfe60585fe86fb16eca55437b9592200456e41f9a93624e2052cad7140a1d74552401f824e007c05281f91ea216c4194818902d61bca0fcc01f024e0df41bd868d01161042093cd4f220e2af200fca5b04c2007c74f81f913d9007e09380a504c2007c7a89497268907e66a78abd08fe125454640a59a9e2af40528a21071e07dc1bd81f9081646e41be91e7014a40141e2837e88171864ac6838f8c32182c1c782610d950e3e0fc80a506fa0dec8f391b9243e0f0c1bfca49138a005c01280bb071d07e60528029002e1a841bf840b0e2607e409393b113d91c4e40f873a8817098449b437f814a184c30582610d1d07e64e28a490d5a2952052c37d06f61c4c1bf8411014a07bc09c40a586fe186430582610d961c4c0148017004a102c3ef94f503f202fc4739229243e41f43828a7313a202944d748e78fbe102c30c860b04c21b2c38981f906fe239c3848ac891cf00a491088f70e0627423efc40b06fe09843898029102a1f7c473922111ee27444ed86d9139123de00b8025042e02ec83d48e78fbe1c4c0148017004a239c4b3821711ed259e014837b2376005c01289c7085a23de05d907e91cf1f7c380826113a2102c30c860b0d961c4c6a78abd002e009405d92c111ed1f7e20588150c32182c13086cb0e2600a49148ac915ba1b64549440b86f60df41bf840d0a5a09843898d4f157a1f7c3fc8ad714f2275c73e890886ff102c1bd837d11cd07e600b837b004a53d491780bf03f20dfc84247df8c32182c36587df1579102e00b80250176102c30c860b04c21b2c3898967126e25e683e80d92009259e00b80250176186430582610d961c4c6a78abd2582265447bc8f7033a268a47bc0a3033a29f483e47df926e3df491747339a9e2762389cd4f1b762af232fc3470dca0314a3944678b020c140c9437f842e271a15ac3c907c63f7a119c1f506dd06662e385f282eb284456e8785155d00a630c861303320ad455e865f0812119c15a8abd0cbe169c389817500521fe42f9402983321c8c0ba87df056a2af432f85a70e264a7411987b9048e182c1be861d06f6)))) (q (q (ReplayFast.packedGroup 6 0x5fc10b8b82807311249f740098a563702002c0550e86015400687b302b2001431686270702565476e4005801201540f2800502b2073422e805d054200340e880391232245c48f930b26fe505c1b681c303fe3b8a0e1c05d001a1ecc0e187a109fa4eac76781ff806606f4983807e8073195c3d887b3007219fa0e8c15903ca0014004845d0c2608e40e8815903ca002422e865703564c2c0ff9486847301540f2800502b200240e6845d0552195c16087b10f66298c52f836d0d02284c48b831706c61bec454933924de041452541d1800a07440e641ff80aa07941d7800502b200240e6845d054e0aa416087a90f621ecc11c8dd506da35cc18b8363115222ac93881ff18a2093c12e8ca51b9e080436a8e53113d07fe0ff86a52de6227a11cc657001a1ea434089170df64ce437082011e963b7c7298033037a242c06a831927ad07463d987811ba507360048159000a01540f283af001a1ec43d981cd1dbe3bd41b6865700ba244437d8827122e1bfc4a541cd801205640028055001a1ec43d9865103a2017448881cd0df604e448b836d0e0e561c413872f1db907460f28eed01be00220e6c65112221bec48b87b10f66252c01cc6ff2b25002600b81f302b2001402a81e5075e0b0400687a91cca39747368e5b1ca20db40d586570e0e18b44a595a71232245c73192cf26161bec49283b51cae01c401c809d01220fa40048001037a242c18c82110a4e39cc0e681d10472100411b8263029a1cbc1dc8e6b0c2a5a1c89a804f1cc110063d487b31a8634b43ec86e106c6521c4548741113d073618c80090356073415482670802180437344018d261a4490443e9801a396c32b894b12324c2c01c80710c5a532c2004039801a396c3db85870af61ec472a80390376242c73582110e5e05d436443b584760184200415983ea0562002c1f5000a05667a181f301be39a2002c1e5000a3bb41f181f31cb9001602a836d001a1ec43d98657000a04e4316844d104e0ed437f867d1232245c98586fb03e6399402e8033122206f4150827302de0b9a002c05503ea0db49f583b5000a05640f982b6800b01541b693eb076a0f8c00281f31ce50ed62c0857b0bdd00161ea83e3000a09e40f98e6084f31ed43d886472ea9001602a87b306da1ec4413872f075e0b041c081f31ce21cfc32b81ab001a1ea43d887b31cda396c7288e6b0d2255a448c89172616521c37d800500122b6c51c8ad5121606f40e987d9062e0d8c13c96fd11550ebe1b6872301490e06006862d0c523b821bdd73308c90ade2598f431cd20f2c79842918af61614341405b80824c2c0de92cf117a06a41b987b10f66016c3ac8dd51b721b7c4874245897e1dda117c1bd097e56a20f5c1eb045e330c36c8cc6845f1b9436e8e3683d7382c65986db1c0d050e28b8ca11935015602a82911ed5016e02092cf261622f43ae81bc80ab015479e85810b0a07ac7b083cd0702015479e81eb1ec20f340a187b3056e3bec02d8605048a015479e837b1efe07ac7b083cd001a3b9432a814309fa4eac0f9822f006639d21bdc0551e7a07ac7b087b50f660dec77d904500aa3cf40f58f61079a16042c283819f0e14ac9ac437b879a0034772862d00ca0dec7c3957b287251721bdc3cd0811091615c87a0845f003477287b70f6222fc460930b123e242c4a582110dfe1c043648f7883d7015479e83af1cea0f44117800d1dca18b40f58efb27ba0f4402f8655122e1bec9bf93392afe44c427e80c525fe3aaa0f5c1e5028501560f58f6100aa0fd47b5405580aa07ac7b0814306f609147a983e31cea01ac0248ea8848b01540068ee50c5a091476383812616246443189230a4e3e1c1d88f7f07d211241da8e9287d3194c0068ee50c5a1edc3d8867d2ad21bfc9918f78876b0034772862d0846111c7bc821707d109160068ee50c5a01540f58f610b0e15ec7ba84e70c8620c47bc8423048a3a4c22c82170376218c49183e907623dfa122c05503d63d8427388311eea18141bd84491ea60f8c1224381801a3b9401e87b50f6206f4a9e8273207a3e0a1bdc1eb1ec208bc02a85271f0e003477296d70a361814a328f751f063b1caa4930f2a7908be0b7814280ab07ac7b087f31ea60ebc73a83811d260ebc73a837b001a3b9479586370082149c7c3814303ca07d477d8f6b0cc208bc21180d527463aac38380551efd08be2938f870286079477d866103ea3dac1bd8f2b03d63d843d883b5084a3de4117943f2dad0ed60068ee50c6e01043d8959d1b624e8c10886ff0d561b347bc438181b63d4a1bdcf2b02860a447b583dd07690a460fa814283d707ac2938f870522502c7b54291801a3b9479586370082050c3da87b10ca60f6436884c126d63e0c76389190522039c0b492cf0a3e22f402584bf16320dea0f5c14303d619a47b5838107ca0ed60f98e748703149c0f586770cd23bec1da83af1ce907ae293838103d6050c1d78e75076a079477d43b5801a3b947c38f6b0c5a55ec019891f282e01749ea43af83e6050a0f5c5271f0e0e047b5865302860f941ef8e751ea601ac3c583fd053e3dfc7bc8eab2ad207ac48b8efb0df608ec03081d287031edc3da863d27664bca122c4fb1ce9050e30e8f6b02860e0473a8f0f001a3b943ee87df1e7a21c40d783af059e0ed47b08641048a095c1f28f791efe) (ReplayFast.packedGroup 6 0x3ba497e891906ba0124323868110561e441e685cf097e3bac11c8544849b1b3c17f822f0552195c1268eb1054e00f402482910c8e4de43c8815124c20adc1ef973d1e025c9c1d884491e1239fcab39568856f12fc31687b70b0e160418287b124a6064c48c891d26164bf4485854b0422173cb5390712dcd093618483050b0a1ec42bd86cf001a0bfc14a82cb057e08bc154862d0616093415b8ec5059e01241489379075e0f7c1e68eb91d6e0ff41d884491d7e3b0411a8e790e02085c61c43af8baa3adc09f928c859f195c3da857b0f62161475a84f307b220cc962877b1a8234f432086a91d7d0b2e3bb905909e50ade3da87b10f660a8415292b91d890aa6006830905fe1ecc3d886cf052a1ed47818eef1d764db413d886526420aa415082a525723d7a154cf03059a068416542a7801a0c2417f82950af61ec42c284f30eed09363d887b302ba0e1c1ae8826845f003417f8309045e1b3c14a422f801a3b2432b8ed70f6a1ec43678ead098208ba11cc4fd284108be81e8ecc80ef001403b822f0d9e0742117c00d1dc23b5c18482ff052e15ec2c286cf09ea3ab42638d1080ef003418482ff000a0a5c36781d119ee001418487b30f6215ec02a86cf03a200bc03b800d05fe0a5c1ef88271a52349c691825504b606246418c2d176a1b6c4ab40778f6a15ec3d985851e063bbc0b280770a4e3cbc94c8f1b00924de40a8816726d213d415092b70f2101de7778f03001a0c2417f8297060a0afc3898f5e805f01dc0fb802e82cb3c0c13e8f5c82873ce413e8efe814b02940a18c250d5230aa0a1c6af0d5633fa052cd03185e1ab4692402f80ee015400280a5005e399c72f8735001a1ed417f83050f620c240f481431ce25b0c94482950cce19a4a0d82bf2e7e1eba0a1c0171cba003472d8e5f0f6e1ed417f830506121d4c13e8297028639cc333852719ee2804311863d2e81050e3bf82a5057e3382017c00d1cb6397c17f83090e6607a414b8e711cba00bc13e96570e2639ca052c07700aa1cd4002814309ca0294399835d02ca037c7a7416582ca003418482ff0e660a5c11780df1e0108be019827d2802219467b93210e51059600680df0271050e03b800503d200340b28ed70472050c1178ee0847300347648ecb06160c1418483e107b60f3c09c8ecd1d9e0fc41d8863d0a4e008474b824d1dbe0afc771823b054a2772117c00d1d92017476585870b0215ec2c2878d1d9a18f4117926328ee198c771422f801a3b2476583050612149c01082bf1dc60a94503416580ee015400281e9006608bc0a182390a4e0b3c0b28f5f1e1a0a9c77c4165806608e429382cf06120c1415f800d05fe0a5c0b28f031dde09f41528cda82cb19a4006830905fe0a5c1548165056e09f44a242cf9e163d7477b8f812ae64e94a3f42b79dee09f4a0e89f11dd218f401042a980661cd47858ee700ba0aa442393d48553005c31a87b70f6a1ec4967930b28624df477e82110c7a07343118f0714a61aac52e4239806608e47818f5d1e5e500402f815f283108e60198581060a08e477f8ee72e5e05840c9939900fe13f427f884525fe3c3409e9656847300cc11c8f391dd60a9ea00939f2ae508e6019805f2aea211c422930b26fe5004a2e8ef70cc63e020a1c07700aa1cd400287b50f621eccb619289104e09cc3c78255028508be03b822f2e82138c1fd85870b0215ec2c2823901b23a1211cc3cf01b23a0a117c07700aa1cd4334947d053e08bc1ed80d31d3908be0698ea283ff3bf413e8f2483a300340e88ecb1dc209fc75641d1a72a09f41408eb0839b18e439386c882b30034771827b1d8901de006800500aa05640fd81af001a3b6473480331e0a06a417f830900e607442938077059e146c7b486251eaa07341ed83e11e3a3d0c32386430a520a5c7b38f631eca09f4a00873f140619643488836839b3c147aa800d1db20bfc18481cd1e3a191c14b8f6703cb09f467b41cd802e003476c8581060a17f40e641d180e606bc0068ed91cd200cc78287b11e62017c0ff81d102a201fc42392cf261650047b381e51e3a18dc117947a83cb00343da82ff0f620c24a0d8647052a1dd20e8cf0503fe39a40f281d083ff3cc473483cf056e180c7aa41e5801a3b6478282ff061207fc0f2941b052e3d9c13e8b2300a604bc0b284e71ea907960068ed91e0a0bfc184829503c907fe0068ed91e0a0bfcb2280e703cb560c75e41d1802e39a4798805f001a3b642c083051e3a13245ae81cd9d7a039c06c8e870096070e015809103250566002815903ce003476c8f051de24de4009804500923af478e827b273a217c43286fb26fe4c840e1964f039a3da49da82a500ca245479893811ea9073627e85270a3a3cc47aa83c12755070e778830506120a8415f88ed0a4e3cc20acc055000a05647a1800d1db23c1417f8581060a15ec184816702da0a5475e8f550bde09ec2eb8cf508c2149c7b481e71de20afc1528cdc82b3003417f83090e72070c1d88f6526be07340ac8167052907360068ed91e0a09ec0b38ebc82b33d5417f857b0f6616140b38ebd0312056478e84f3098a343c68a86d91a0d070e39c85191e62003476c8f0505fe15ec18485851eaa059c14a8ebd031209ec0ac8f1d09e60f042628cf082b33af40068ed906160bfc02483fd05223d8c2248e87046a)) (q (ReplayFast.packedGroup 6 0x123e2e7848f21822d42247c485091e2d22264c5411fbd02e600c800f01710e3e1a685c72cc2541c3d8832b258e20841b784eb071d13063d5859710a912ce1ab886088cf16f42418465874e11c2230c357002d0ec61d887cc88130ca42d39427081206220eac1932cc2075222ec7970f26017a226d64f00264ec2204c3e92a0d10062e2881b069e1f321fec5c711f10fce2e487ce802f005c43043f18b8a16943e683b10f9508c62d3950a844b0894118830c87db199c3a6805e87d3024402580168773064c17c818a876b169419b8189284e556c4308091002d0ec633692d10d2a01fa1d7c07125f10e067cd969c86f70e44058845485df12c42db85048373170c0dc42cf8f464a0c3ce42cb809e4ab41d186470bfd0afe34b80950841005e00b927c856f005c49342af802e5c22154c0172c6d0a9e00b8d9a8547005c6034291802e585a147c0172d3d056e00b815a849b005caee4245802e57ea11cc01728e108be00b960a8417005cb0041ff802e082a0f2c0172525077e00b95da83ab005cae241d1802e534a0a5c0170295043e00b810e8397005caaa41c3802e1ad20b2c0172aa5056600b92e88287005c9db4133802e4d82060c0170fa101fe00b813280bf005c311402b802e00aa02dc3750cb5015632b805d0c5a00cc02a891100b601fc16283ed24a5016e316892e80ab195c3168848805f4bcc3078420800b209410c400180aa00bc00080050c065cd4259867b07e60dea002c05b000200bc33d8005001a0bfc2c083050af6064cb3081fb00be05b49bc818b002234e45758b31032a2f2202fc043219d016e0f3800500b6070c0ac8055005e0004a1680c1001a0c2417f829503a231fc3d98cf90546003402f8eff1d9e3ce479d8eb7045e552202fc381001a4f7448c891726164dfc02f8e5b1cbe4db472c405f80be44c437281650e163c22060c00d06120bfc14a942d0f6a1ec4301877504f2189400685870b0215ec2c280c102863c047328f2d1e323ae402f8b5c8287050c06f8e628287037c72f8e591cc209ec94c405b82b20014000800d05fe160418287b10612079c02d829709d2357c0a1806f0325050e978813d029a158a02dc00102d60014017800102b2070c0e587b1285650b41c0800d0b0e16042bd858500b603067658ecd24c6030472d405b857a0e040ea814303fe19540ef8f0b1e1a552448c891702ca016c78441df870209f40608e7083ab2c8c0ea8eff25323bf20eac15f1cc64a6473041cb89ce05ac073932e838701540178001285a079c30184b282cb1edc3d9866e82b3090c23340778b2e539a004c0490739000603b942d00ee091400085850b0e00342c0857b24c6056411c81650efe00220b2c077000200343da87b3208a3b8a0acc00d09fa13fc0ea8ee28003005c002802f00ee059411c81af001a1edc3da82ff0b021ecc18485850c5a070c323941b0c460a5432786750d0214ac48c930b000233e467981bd03be00f466d87851d89000600b802f0c5a001403b82390f6a1edc0d781650386191c311864f0d02247497e891726fe246498587b1001a0c2417f941b052a1dec25f85850b0219d42958753048a1ecc0ac81cb28ba13fc0008dc51b860a3c2a1890b03ba1644b5d8c9d128e49bc08241cb9dfe09ec75b415982b23c320e1c017000a01dc1228165047206bc0e5800d0f6e1ed417f85810f660c242c282970386190c31186750a5637046e98cf70b7e077c0a18d3f09fe0d1415741c3801a0c2417f8005052e08e40e18f0703ca3dc20e1c017000a00bc3168077048a059411c81af0b020c14126814303a24f740298919123e4c2ca0b81bb052239fc03980e703850a4613e95751ce201cc986424d801a0c2417f8005052e08e467b424582ca08e403b802f000a003476b8f030c5a093479793dd12324c2c9b68ebb28363d74a00803303ce399a0b2c23900ee00bc0028055048a3c6ca16800d1dae010431687b50f623cbc94c93dd04e6059448c92cf261622f4a03959f097e1dec3208f57266e1ab435782b71e81091611c8077005e001402a824d052218b41228efd1e264f7448f94172aea079c7304245848a3bfc32a862d05de4f742608e5f12320a9c75842458c5a1ed43d9941d03ce09141778f390552010431687b50f624b3c98588bd280e567c0de84bf04e61dec3208f33266e1ab43578f2d056f1ce46e642458c5a1ec47318e7125324f741398919259e091445e42a9923255ec8228f3a854f039c0b380450a3d0a4600685870b0215ec2c28ecd24c618ac0068ecb0182079c72d424da85a01da11cc02f00ee08e4a168f2f0cf6079cba3423987ca0f34a1681e71cc508be987936c80ef00bc33d8005001a07ec02a800d00ee1ce412e84670d9e09341178e7b01ba04e2117c57b0b0e015403b87390e5e095c12e8467000a00bc11780670d9e093422c85850b024bec39182390cae098437f87b10c5a252c48c930b0bde0a9c046829109e6225c9e181bd027a37246b78c9f1a7639046de42a7810a2bca126c2ff0af6010c0c49070847300347738ec91de63bd4996891926164db43678eae845f097439c872f0b020c14b9c819300921b3c2c382ff0af60624b21829080ef00bc0028055001a0bfc2bd87b10f660c242c28077045e18b4367829505520b2c1268ef91dce3abc329936d02ba1304432930b070e) (q (ReplayFast.packedGroup 6 0x168425185570bd9005605b8261016e05840ff8015034e150c30182571486287430d8615003a008c4ef86fd019603148634603803a008cafe89ba8bab1644a4d94e0802b005455c41ff802a058441480b7003a008c12b89ba8367169c0d94015802a07fc4c3435f8b8e19fcaf641ff834228da0d9d3c50e723dea00ac0152a4a1ad20d8c7390be10056306861f02c21dd405b80270c4e00540d785a30b4e184cb608683140226645118a1701fe02848204015816e04f430a861f0aaa1e8c3528a3702c21a0c3408014804f16840d840158b8e183430f80b70c36185401380230b4e06c40d7855d0aaa000425e8589002a17cc39a81b303122c1412b8d64836705cc0b8880e802b005400e802700461284a9541af8b8e06bc49d41b18b8e57242ac81af8e7217ba05bcac5016e05845694183916a162205bc183016e18740b085d5033626c41998659104d06b6463892b0e19060e30e86b502c2187405b86230422186c30681b1035a0ccc93386c7046a183430d86c7146e0c5c04e81af035a060c13995d31ab607cc53a86a909265744219913d22d640a4020878b034201741ee9418830728dc0c186a914e9060e306861f0eea49540d0862724c2261a05bc61d02c2098c05b8183036628dc404883703fd0a9e0b78f7a83ff183430d86c90c3e3de40d081ff0eea495431395c9130d084e1ac86ec83ff00540d8801d00460d5c15341b38306187413182190b22201c24d81a713820c8435592752c12290c36c8a1c830718740b0882f13a617543fc80b70c3a098c0b0860d0c361b243d580150362007430f81ad00461aac413926d0f660a9c3ba8183222607fc0d991391ede036481281f3233a0d7c1098a0083ff183430f8775212606ce0d086270236261a0c1c60d0c3a02dc2ea861f02c206c4011826324da007400a88270f660a9c3ba81b30c2a07fc2e286ab0ff2186c364809d0306180c306861f0362008c00e80150f660a9c3ba81a1130e064c09e82490ca6577a301c3170f7a44141788707027a18a22eac61d146d02de30e826302c2183430d86c90c2a005400e8023016e17543fc882f0d0627044cc86ab013e22c44a7860310a624b41ab8861027e287406192e30912588c070906f20fa1c4450b83d114ad1756341860d0c361b244e089990d56027c84b96090ba918760b0869306d6095419383290c1a186c3648015004602dc00e80cb160a08644038f45033a1872349c34d04aa4a9c2c08692906f1aac4e9483386ae198a3f8c5af0bfd1f9e49e930f28011f7e03a92e28fbb1f14a1947d98c2e1b2a226c16d0899063e036818e806718d4019957504fa44ea0c7c0cb031e59422b9c59b083215ca3e8c6af2d651ebe04a843d10e51ea619b96528f3f0e7c3c8879d888a10e426985888f1f004c007814e8c5716a431542ef8a5e0bba112c00d04490dee2d8837a8f1b00fc62c4541879e1502328c3d51d41152e3289568892b200424a430390220c0a1f6c1b307d906e62a681b8876b152c1da451786b2145a123c5a1048d0b5e19882d68d8716bc361478b8c6e5c4a221c63b20bd0afe22182be8f03003472d477b801a3b923acc8071271084e10b8212839f06ac0e7474dacc24f1a3a1c7b1178508e698082388e830c649f2473398e25932394d3352cf90aa619782a88e2716f4b15470b8642229a368c3352cd91b162e4845d0f99102e2e4832b069e0ec640a83b1081502d608d80b48d83587ca984677897213ca1f8c81307e1198e3d896ee8c47202451b4601a4ce098a2eac6010c45058601186c502c21b442a592c10cee1fe42ea86c106b6198a360c3370b661b0233bc161146e1b442a586c50cee069c1ab835306b6548c4fe89e714162b0418882c3270a22a4937870a850b0b0c13382848bab53d42ea470b950e04144f346638ff20864385866314611c2e406880114851b1601185a50da20cdc36294c9103a522cae346c58d8a261c0d087128d8b1b4419b85a50e1617fc35087130cb61b142a5833b158a2b64a758a8e8e27058451b470b8c1a187ca928bd08e0f28341618a008ddb17143e546e7897a512a36fc4d311691b5e2df94aa8da31ad40b0c7b102c11b1656c880315891ad63418a368d4b205cadc46818d022b6234fc73104691a4e01195ec8d07066c4d846818ffe2b4a33fc5c52a5919de0d086768cfb099ca674677834e260a337c5af2e0d198e4028ace8cb7204c84f46598f660d6c95346538c2a187c3d1879f0fce50242a58626831b16cc0c6462d8ff6537a315c49f2bcd189e5698627140118a60d6815512d609ec13f91388c4f1d745504161869a0cac95341578c4e055c0b081631f3d189e3138fd702aa3e9a313c15f02a6435a178c94f12a621e442096bd05e20d8a301c6030c4e25ba301c1a1032a2662300c6010c062b7a313c19b12c9188e51e8a310ff6290a30ec9b70d56264a067c0cf0dad184e00a80270b42169c098460390062b2a300c7ff10122b3a2fec5fd0c0243941eb90da8c030f141e590dc8bfb3e8c7d083bf1f49175600a8023016e1b14b60454b8f620cdc9534545893a422a0aec27b26da057444c4543946e202c56943038d660c0c3e585750afe4b4417e869e86070be418192d10af21a7a294c1df0fe1147e3cb83f28a3311eca5a45178dda1fda27fc6692975139605180a1172d138e24d848716bd) (ReplayFast.packedGroup 6 0x2d44d946b389321224525433b85f64be4302800f073d06c619d8ac70362205c35948f1873e091a245c817046111ae5568539131106c62e3848b08d610cc0d8938f11e106c62e3848b0b4211ac0d888f08917122c554890b0b4e066c4d3490b88d6171c19d8a9f106e2a9c3ff83770bde11d4541819b2c46197c4d389cb13c6118619992ed015206240578460906f1694485448b86761acc41b848b0d661fe4464859503362b5448a89b32a4a280a359c46b1ef61aca48ec39d0736003c98a491586e60de4a70875d2725122e551848b0866245409f89178a622ab248aca590a7e2622485c81d0be111ae4858adb08d61ace0cd89b28cb71a04813446b867611ac40b8ac688d7239c489891508d6245ca92865b15a911ae2cd88e70b8a244c296837306f20dd41bb9527123a54942458aad154627a4501848d15221d742de80c5099a1acc235491d91ce244c48bc4330ac51ace96c88dc8cb7205c2d394b30b8a1ecc32d94f52582554432086b30e2e0afc15686f2922b0cec563490b9216244e2aa88c8921714b4211843311ce158c5518595027a2a8c55685bf0faa1eb4219837306f20dd41bb87a1141e1e1428188e503c2215426781791e4e03cc4d98f772225239e2ac88c89183170454248bf87364cd4323873c901f4d44267448b8866296219dc48b03361bfc2118433067622fc4de83411006203c4d2433b89160ed41ad833b0dfe108c21984a710921fe456d887b1521203e1ba837708f6170440794c689172b54219837306ee1aa4404859b062e54144a788cb091610ba45fc4a72a41122e245847b1495229e2d288268867229c2518ac7152210cc47b88c10f7222fc47348c1914e127453b843311822b5247cc5a706664bb41f4818891830c5c2cd8809118123de1a0880310f5239e56a8adb13660d6c1da48a7914e10cc2ae88c98342262243dd4c711ae21ea460c37306ee124c35494d72a09229e45388bf833610ca453d08b1365225e09f897a908f11eca39477d8d02239428246d18ea61f0435095fe88671b442198a390efa52c42d389b28efb211c200877f103617143be85f50a5a154c2ae88a7112e06544bf48a786f20dd446e88e30a1206544c048978b3e0dcc1bc84cf01f22622423c4010efe206c06085c506e60de41ba94b10efa17d42c58aa70a5a154c2ae8ab1131a142407c88e50e57078426744338da2211c51c8ad5112e05e419185c7114e22fc2fa87430ff2208c39584330b822b1c3768a64917f157445ec1951311229e2e3877d1545226620489bc912f10244d9487b8b820dd41bb86d92db91bb61b9837709261bb2424c5c70b4e17ca423c87b14711b4623a849d09461b44423884910f7208419585a5069a171c1b785f102de154c1c748718aae17c2424c37506ee291450c8a1f14661eb42e086d908d2234c41e895d109216742ca899b144a0ed42ab833b1ef61fe4a634849918e0dcc1bb8681086205e404e92c11335211e1b9837506ee211c51f8a451432287c4388a32908f0de41ba83771092211c53d8a7f14e210243d585c10db2268423481790b3e4a1a423c37306ea0ddca838847018616740508431118a4b6423585bd0b822acc09f8873832a263a438c59b0d521b642e0842f20b611a2423c409108e26f436c89ac90930dcc1bb8a951532299454587fb0d52102474c89a48da3128c24e84750da228e454884370da6127423a837506ee212453d84092a0e1eac4d080c302f2167c23688d30d0216f4536813f032a25da424c4370da611d41b9837506ee21242ce80a10862231496c846d10a7030ca834849886e1b4c2518475108f0dcc1ba83770812541c4dc89ad0186166c354846d20b610ba368c5c506e60dd41bb85a51026030450c8a1f146617dc1ad83b70da2266c36989c30b3a1ab421788c525b249e423648458db21224a394837903a2b1a407c6d929251ef6a0684308f170de41ba87850a1910ce53f832306e62b4424980a108651cae3d5837906ee165c45089470e551d0e2d192ee8e572b1ca828a768e23107408747078b3e166c4d046fd8d5255da376c6a91d311b1640d85f08d6b51bc47a46a5864a4e9a349d6930d26202c4028e4e8d275a4c6d487fd1b551a0e21c8a51265d1a061bb837910a90b1e34082c5058e33aa340cb2b05862cf232cc5a50bfd194e68e8e250eba390a314c4472669189e18983628c470cdca9b461f8d421fe4a7a43b183fa2222097c1fd2bb221ec3854015869e0cac2d78014825300ac094812f01522ad2140c2812c9206f200ac0150761102e00a840a8c3b005436243e9802a0fa2294c0150a51117600a845c88c300542304017802a005a1f8c01507e1075600a81d48813005420442b7802a0ada157c015055d008600a80208553005415442ad802a0ab2151c01505450a4600a82908c3700543a1428f802a0a3a0adc01502b5093600a824c848b00541224239802a08e2117c015045d079600a81e483bf00540ef414b802a052a087c015021d072e00a81ca838700540e14165802a05920acc01502b1074600a81d08c2b00544894133802a04ca060c015018101fe00a807e80bf005402f402b802a00aa309c62b0b065aa2306c4a30be9180e1a3904a8bdb135c2b145438afa13e2242c5a10ac507fe39a872b29e905861988778816f05ac88940238d5612142c89274803b)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x23063fc880b0ffa56e4522460b816a29bc50c8a690c1627ca395c119023622f405a872b14de29a44f9877d0ff21ff455b8a7e8e57046408d80f30d6a02d41b983790e562a744ff84cf0efa1d7447087f9129a0864a7b825f139d1cae2db8491016a05a40b5872b2df63cfc39c84a8917b02d41b9837906ea29ec55f85b70b1e22f4079811b154e1f0e26787c311b922f605a8abf11825c7445e48c1816a2afc2c785b709220dcc1bc837506ee0274407c431118a1f0e47185048d6b02d42c8859b14dd133605a84cd153a1654537460b90161df2266c58d0b1e29a2228c59d08a21334457878b2a6113362cc85b1099a22bc0d3880f144913362cc88c10b624c0445781a7099a203c4f744cd8b2216dc27e837306f20dd418e877d0d6a1d742ed84cd11c225343e186a10eee3d347ad8f371e46112421c96050c163a3406c8e6e9183226445ec1a7147d226645788978b62203e3c592ca8efb165c48a46b58f560dcc1bc83770b2e1d7435a44518b3a02d43be87f9153608643fc8a9b0b6e114451c880d158d11463fc94f506e60a34a8f92c12a3a03cc22888971132203c55148998bb63c5a44bc5db1e291df62ce837306f2225cb82828d2a3e03cc2cc85b71546163426781e112061df42ee480f86e60de41bb858d101d225e05a8abb034e28e23c5c0ab02b516762ce8988834b069451c477d8936121c54540158b9a0052395c7ab0ef91c1e0ac83ea8d030ca41a681d4831b0cdc2d982cb031a014c9aa83a30c861ea2316c28f2b5d182e035965d271916760d185988a070d6c2e6961f2e3911ce1db86d32b721dfc05a837906ea0ddc54485bd0a0623a441e94a908e5166605a8aba88674b04a8f819987d24c4a05ac90b016a12fc2ce84330c5a16640cc8ab313521c1c34041998b3218b44858199113111de1b9837906ee182a0ccc477033224bc4854707a9a2158a23bc5990c5a11dc05a84330a5a1a042988a630462267a340c5990c5a11dc2ce8ab3046226a22ccc0b50b3a10cc3408a4f122e1a04316859d15661e2c05a859906e60de439587068f17242c05a859d01f203fc4c0951713f51c1e340859d121618b455984370da606644698a8506ea0ddc49246818866296405a85310c5a066448580b506ea0ddca8380c32a9a2a644859507018602d41ba819906ee55342cc837306f210043bf850911ca078426780f901fe25eca8b89f48c5b02d4316889702f21664340853111791a062df87ad0d02239405a8433117a1e2c2998a09027a25d232dc4a12b7918b6485859d11ce1eb40cc890b016a16741ba837702f21664316868111a62a1423486d90dca2aac12c89e48c5b167446044778b3a2ab448989b308ee16fc3d6890b104620843fc80b502f216642358681128e256456a8ac70c5a22c44f4825113a911de493890a8333242c05a81990b2e11dc4108ad488ef02d40cc8597086611dc52f8483152911de485832b033202d42ca843314ee522c23b41998332242c411843308ef296424c8ac6833310cc52c8475033211d42fa852d1262169c2d187070b4a11d42fa852d121624dc49c85bd08ee29fc53d84010f561dfc32d49398b46123453249378b3a29b423b8a849263169c2d187070b3a22f4556470782f2268423b870688d70de41bb87ad0b7e228205ac0b5147211ac5518adb103616842e285f30be214b42ce8aad08ea24be200877f086e1b4c548892b86f20dd41bb85bd08d2552c281465b86f20dd432d492790362b6a48fc5df0b4e4a7ca1487b3086e1ebc26b446b88d6225a3bec59b0ef9239e20489a888d711ac2ce813d15462ab450795c90b7e1e2c3fc883b12b65182235c90b02f21eb42ce843314b22ab423585bf071e2b542cf877c917b1eb42df877c8c171654218860b099d167644b859d0aaa22f244bc913136521ee31495810e7921ce2d184a10bdd1676489859c8ddb0dcc1bb859b29ae53ca2cec87b0b8602d4219837306f20ddc2ce88730f5a1bb44cd8a13143205e424680a10862231445085c1143d1bb643985c310f6167447b89b302f2065448f80a1112e239c376813f1319225e3d6837306f20ddc44b8823114617d446584750861225e2e088968ddb1fec376891f827e25da439c0b5123e21cc40d89270bea26cc21b872511cd21ce09f8872924f170c43d859d086e030440d86d30bea11d456a8a7706e60dd41bb86a9085e231454892d9124b52a423648f78b4a20842f8470782f226922cec58b0be202d438388211336167450c47078e0e26e42ce8a7a90f7170c2d185f10bde23dc48987f9016a247c40d814d027e2494439887b134a06544bd487390e626f2492c997032a25b248fc99b032a04fc4b849138812242a43dc34510f5242e05a8a3891ef128456348e7832a04fc4c2477d86f20dd43be48c9acb61a3a427d31325c24ef241cc5a3109e17ba0d8c10f00560e5c27940b5836229dc2e380b50942168c41c93fb15a920e62e380b50942168c2f988f7107202d440b8adb11ce14b4219856311922a8a47bc913107123260cd87ff0b2e24544d99301140520e605a81b114ee168c25093c48e2700042c446b3aa96143205ac8c9158e06c4219837906ea0ddc2e386b314b229dc54888f715b60d6c989813f01862ab42de871311aa20ec28685050efe14b429895b90fee535455187f90da62b5441c89d50336) (ReplayFast.packedGroup 6 0x10dcb668400839f089c05b8409180902de6ca819b016d06be2ac839709ed02de6ca88e1044e02dc4b181af0b8e0d5c0c980c71162056a0d7c92b027a073c4988c05027a169ca9281af0ab20bb24b1cd95033619fc15781cf116322bc60241cf9bd6073c7049623180a1184635472b8646167c35496152a0902de6ca819b1b2a22c411388e1016e3014a92872b0b8e04f44b1892b05db345c70f82ed1aad258e930953112ab0be4b0f40b7844e301440b88e1046217141ad961f016d25265c893ba916322c4499cd9503363012458c2631162209c11388e10b4e499c49d88c59092157425348b1844e098c2e285a72d36216a3e1c9551a2d089e3ca835d04aa089a3cace33034e3652395c34111890b7e19982de844f36541138e328b6b22c481a8932844f0674602819d0f2a2384146834d0e5611ac1138963259a4c04b0f85b50f8633144a48e09298631aa395c8e10e5620944b4c2e52df51cae1a685cd2cc204d4395896783ca4b324b2c6f704e11cae3958963998a37ac4a18c6a8f2b499c12f879492933464a7e85d51c411e5619488e112921e54254872b104a1be40f5923292ab1d7470f494d9032549a3e0c4a92109089e3e0846b1809087e10f82270619252e4a580a301422e3a4a5cc55013e2f824a4c135069a1734b309313027a1ecc49c85d10286587c186971d212a251611e86f78c22185c37b95de927b1fe440382189273045c057971c816302c42eb48e191c22daa49bcb6d117a2d6a498c341067a3562497c7b5266111862d3846092571ffc71d4927893212246d94287850e25221c7c38f0f21073e4048e34816b02d40e7490f816a243a470c1a111c1249606282eb8dba0baa48fc7fb24d123865b588e1032a301221ac6a90869245e2cb875d2df10ba636c85c10832146442288d305d25bd248ac6db05d71aa42498ed10e1a0bac174927a922738d43fd8e3a8fdb103433987ec921718e446448e79eee20c488948e1901e10246ca48c5867e331a460c22f2d59203e4078e32917b21d446b8104864316e45ad40238642008a450c4870922375a421c49112110b3eaf982ce901f068c5b546b5890e1ad23e1c4871c111f063fe8e3a8f2b126c2488de88efb16e4705476b98d2330c71b94c31c0d1b4636887be8e57201c71a46b58936381a32dc35b0f620cac00f88152b76092ca2395b88c33518ca1485a70f66171421b8401103652c411887af123e540c2c4460b8b8e20dc40e93fd0c3117662598135045d175e1a9828f012221822e8d65f28ae02440ad459d8dca11e4a4843f18b661b8a19ac33507e10e3e00984bc824f171c1958821071e049c47b45998b46196a29ec8150bed140e960955b0f1511ae98985cd06b61ecc40c825f2b7e5bec55b960904960a242814431896e5b0a217c5c9096a16ac3d8873d25a21dac17c861d2abe1f2a1bcc647073502d62cc819d01690dd62d581330e790c0e1aa87950fed06963748302816b02d40d28aba86e720bc10c42ef87d21d7a0d2c9b305de0694395846a83cb02ac058802a834b069456a82ef034a079435a951e83cb2b5455685370b39069617781e506e606944c4437386e616b494f89890a6e1ad45564373931214f455142ed85860b520f2c1a705de0dd40f287c3051a54c43e08a1883cb07942ec85d70c160bb41b9880f009e0dde054815a86e7272c297813f13990bb6975828d034e270a0f2c5d10bb2175c42185910c161eac296837306f20ddc217809d0862231446588a105da1efc3a992db15b60dcc3be8119252a3acc2ba84c7139602a41ad81e52bd91df63be8aa2885f17442ec85d71086164421786a90c16515c3be953113962a7c12f88e0908716441b98377129e232c218809d101f54c43e1c13f08d50dd6177872b06e911ae556852f15450dd6556837508d614bc3fe85d70f86069c5128a1925d6182c4e147c3851a2a8a235c53713110dd6556852f0a6e069c1ba92cd251e289408d897086eb2ab429b85350a5e069c93385b10ffa1644296837306ea02ac3e0897f12e225d44b4929f0d020e3419081590afa5c3c3a987bf128e01d4788846a8f8302ac058815a885f0dcc1bc8377085e232c4a782ed0f811cae09f872a8efb5384501472b85de262429e8aa30b961a040d246ed812a052a35ac5cb096a049435a955d02951ad62e584b50b5a064c1dc814b060a52f2301c1fd0c05182e35786ec88ef4b341f4929e85df0bbc23b459da9e22622267c75f099b4b041f4951e88ef11dc55641d78b72075a23bc599027e068c4c444738a2e20ba228c84329e50bbe4d985990b3a114417784732a3e16dc1b9837906ea03cc08d84cd0f8629a2239c59d08a20bbc248951f01e6046c960809d08ee2a8a177c8bd08e60bbc2cc85b70d6a0dcc1bb81a71432124426785dd1212240c4e188c70666545421844cf8ff21ff44608a450efe0edc50f86d312550bbe2cc84732e3a0a3445e86b5099e1ad4177860b090e2992305d29f0aea0dd41bb834d0326030caa68a6485df5c7404e837306ea0ddc248843105de2312267c5b7013a0dcc1bc837506ee29a4248880e88e722f4395847285df238c17744738232046c05a84cf153a27fc516877d0ff21ffc2398ac2899f046c08c860b01e61ad426788e1834e2892267c5b706e60de41ba84cf11ba0784471890319221dfc46084910bb9)) (q (ReplayFast.packedGroup 6 0x27b60d38afe8c47172c102812903460d5c0c98b0b13da188c4f78b6093e3588c59f49efac462dea4f6c5cf04b22bca4f5c249003d276e102880504b22cf24ecc9d913b527a61a893a693c7028c5c249c39a4e53cc61649938b9e264cb20880d1c95081610289b783462d4a011c6dd00450816102840b83462c6a102c9c3040a4f6c235840b0252068c4db89e2840b08144f589e903462c4a4f5c20503462d5a4f4c205138604a40d18b01033a2bb42678b550ffa530c5a449e59002303a102c9c313ca081426781a3033a2b92102c9e50252068c58e820515fa588c58a49e59386279426793da93cf067457d49e58252068c1c889e396f6250c58549df833a2be23edc5bb137e1f6a4eec6ad1821276e72588071c9d276640087fd1c91275e1d88aee93ab0d1c3d68bf093a7028c0508b94881716cc20549b98d521ab458649958142028c5c0493d93a636220e7c7f9039d16761a3859c922b1fec48a4023900e008a21ac59b086915ce3d5857286bf0d6c1af478d88f226e21f9c81107e50a2e196828a835f047c0d746a586921a92310c5330c410df6400837c8c672654af044638dfe24f2189c6330f190bc618982f0885714bc23141818856060230dc3370c35274e4058e188f370cc40b2879a93a3173c34949cf8b1e16346f049cd9a6a53cc61949cb86264e124e1c1a71385114618b8450939326fc08249c382523e244e181a316662c4457f8b35076204bc5a085f7167d271e63b86a918f9270e4e181290ff23e240d181a70c462bfc5998b1112862cfa4e2c6db1b0d270e09487f91385107e20f8d8a93874c4c4e1441f9aea250c61f420d883e08324e1c1a3034e2d0457f8b1129862cd24e0c34913f10bae11e82ea937b2df44008b7487232dec3fe8b7c840f1f3410387ca811302241c884109377385466886e51c9526e62dc94b4850f1be43d9834d064e0dbcb0f8286936f2dd44038b7a936b0d2449749b38df2562ca9949b184fa43524d7c6d9162926b62ba94449357182495b49a9ac525c3a4d3c487092233ea4d2c0fb15c9268e243849b1c2926860bb93550825267e441814b0132144a4cec60526a514aeb14852a933702e4b2c49998b22163c5aa4205963e1ff458e409b840a026a1f9c1a508ba017c37583f2932f0f941ec8fe0932b2654406880b1c9126566d188071b51264e6d588011b4510362068049082917262e49526932315dcae7498f8a3a56e2394c39b0c8e1ca21bec49b06f9263624d849117c9262e2488bdc931316345ff49878b22164c5eb49858b0652fa4c1c73914992606aa892889067080c419497f890e125c24d8db492f735f40508bd492ef0e4c209497580924482103c7930f6625d4138820708b925d630286090c0e09c49b84971866606224b7d225244643c48db84cb0c661cfc14046b98d7214543d4469b8d360b2604c8420858f0b241638d3285930b1c59682c919c11c8eadc87232bbd25b66758da90eba363a38ac49b092235ea183c7152bbd0a2e183828a92d71154a6e845892c7550c3288a97234924de1a08347190902be05480ae9263121c49840af815e052a490c0a912411f662c687d8926b16442c78dfa926312446ee49278b960d5c0c98147045d216e24384911ae91f662c78de68e23121c2488dda85d7050c18641298b960534388833324ce04a41ab82030326031c266814b015e597c0c2885b00a215ec11a830d04a650d484a41298fb20d3409f8711099e0ccc0d181290ff20dbc12f8931156e0bac5bc880716fd0bae3fe880116ed04a60d187110fb2133c09f8b7b0e221f6493385cb099e068c0a3875f018604fc2e7812912625bec493881916a62c6c5ba82eb16c124ce3ae8b6682530d34b3083330196587c00881292e3924c62e5834d028e5984b2f81432c3e4b2cb8e857b0511249ea5c96fa92270d14a6c480f892a04145af409b8152026c2bc885a8cfb0b1433e47d9827e4fb23cac8bd19c91c4609f93da8d6b02dc305882103d61dac719453dabee024c18682b181d242543d486090fb107ae30582550f2a0ac43058409016e16cc94f86b5259614f40f586f9101e024405584a902ce1c42407c0b72ab6056c3cac60b0812203a388d0b101a6401a371c0d320250ac605b85b30c164b2c94f834d06561ec4b82881f0dc622dcb5c836f01260c3415893248d6b1ad44898e308c1724cc05b87950e2218ac30582628e2324cc05b87950b8e169493392c1015236540d087112ce2249c2f8855d16d5249e31584332a3e171c2d287b10ff21f144938935021610849b7858929e212f2493cb4d126e2c5a388c0b70f2a5324a8f92670b8e169425385ef2ce213a40b585628c1720747bd860b02d6547a315c3570769184eb09862b0c265a643884921815e00aa489c4891c0903be3a580ef097923862dc80c511631b7428c476b833a3012176c35704060b7c09a822f02b659940c940b7816e38e2113c6091241073e2d185e3093a1c4a05bc1cf04aa02da0e7c227016e0bb42cc822705da073c47080b70b8e22c448989310ed624ac48981eb124e255c635493184b602da495c55d0e850bb61768227016e208c0e7817d11c20d3412f95c92a1a02f44a587c30eee24ac398909318d61abc6f5492ba10217d406f816d1f250bb671a8227016e238417689132a0e030c71d8deb122a3312458c59905db) (q (ReplayFast.packedGroup 6 0xcbc93085bb068e27340948d1f10b626dc4f049cd827a548c980832f24c2273206bc0df01ae40c4a0990ca939b16ec6cf885b027e182c68f85dd1202240c937927128c2273469749f38a5e14d46b649b38f0a2f123edc7850fb50e460ce89b30ff24fb40d1839115ee26f61a6967493731b746c649b383462df457b8997133f2d8445e8b52932f499c5b094c31615262e4a7820493131254607494f8b624a7c177818a919f068c4de489f8a5e3442447c3390a71222e0d18b2a90f32014694479786621e5a422c4790bb920de57c8ae315de008c57a43218b6e0c8241acbef0a5e2fb23f8d4851c351fa670e86dd1c991e5e3b788ff2c5e20b23c9c49b090e2fca3b9c48717e91d9e243898a8eb7164c4c4475791064fba3a8c19d17ed1c662488b528dd7202c60a4695972e51845c2465ba602566ca2b461f833a2ee229cc7b306b60edcadc853926250a0e3fc95fd0d2508561338319115608544458282836316a40d842158f5622a4455889f24e2085230ed4790c0a4afa217c465085d166e7ed815321b114e612587608a531c6439783b688cb11944cb89f888cb0f4c1ef83e11fc911768019357079a3fc2217d6d520010fce029839e85d30ba471942878cda017a07ac81101ea1734adc83b726261bac34d828686eb20440d295b9076e19b41ba41cb9022069429481ca863f196c98942e98a72371a155c48108c90a8e36185af0f621bbc378824d054604cc25b87e90fe210fc27c421b8832253a0efc1fd111e222c43c88ab0436187c4e540f5834a204407a83f30c3a11743b3875083970694408837502661aec0ef81ca850f06943d885ab2be20ab2103d31306b656e41db820f059d08061a08b72821b043408e802a81eb154425a842e816b0c8c3d5826701ea1d5c13f875b106a0aac10080b483bf077c9ad412796e220dc5a98409040e097c093882328a60d34174828713fa2c3412c89f285d3097c1748287161e2d945bf812f04b22c7a174c823086e100439288ce850f541c2e187b104b216944cf420796a6049c103859b050e0ba43fd8b7485d3049c103859b08120a1c1748b74850f541c061814d16c62ddc5978419068a21f442242078812166c508828716fa58242e1834d28a6051c204843708021e5c18f834d13661a540a68206850f10242cd8a1128a6541c2e18b7f15f22ddc5b48437080202843cb87932c12051c0a6834d2c3e220c4d9947926ca181c3b983a31372081e1938287040d26e64dc89f72126132c8334a118ff2206c57d8b7916ca1cac5bf48cf8a3a17d22cdc5c3119e23dc2a984a6824f2d4c2cd812704be09645b08b0b025e2c6a093c12716f527f6411831fa9fe0c7a2cdcb5316ea166c0938a1108122dec3fd82e993fa0ba2508cb7d0b8e168440d94b10be2155c253483f907e0c6a4fbc6cd017a40fa2cdcb75024e102405b849316f61eac2cd86a916ce2bdc5b080a1096205e44fb49fd8e562d824fdc7851659233e2d288210be5232e36c8b6090fb1fec5bd431f96162bdc5b3831f165520de59e88cb16e220dc5a9470b8832166c3d586af01465764a0888cf05ea21f4385483793f627f450889fb0b8e2dec40e909b106d28464fd8a1113fb1ee42f68a0116fa27f4585962316c117b633f85ec9423171c5bd85a5103a532441b93fd033617cc2b18af70b4a1ec4aad92c1141f4d3c2894a0194022dea465c8cb16a527de20c85bd2821232e59e8b711196283c5ba89f716fa066c57b89fd88c227f2423c4190db2211a507cb7111964c4c47c93c8941b1a6caef494f8b7a54ba21ac317086a5134a8248cb96e22dd459e8b53141a2c2c40483172a0a253c46586a90b36028c44e8b60941b28345bd45678926159a506c2630c564f22505c19b15dd28263e587cd23b219b4ac587a30a225582503c45f08660dca502c127133f267c47b49f3963a0ec45b144c1898227ca501c1df2b8117b640b83b72b720d6c2e287b30b4e21247bd84a32c3e4c4c0c3851d0d3617b2500c7ff16f927fe0ef87f68acf52ac2b3949893fb2c6c45e8b6093f7066c57b49f9a36e484c1ed9002935f27e44d78b1e899359bc29d84c893f31b7436d8b6493ef2cf44018b7c85d3541c06182e915dd186640d84010b8a10dc3d985a7285218647b994b10f5e54ea4facb7b167a20245ba48ad915a23ea140c635050114a630286eb0a511406280946085ef207c17b42c1858207ea4f2c9e5182d201e6078807182927ce472850693e330543fe8c1693d717341ad9619262527a61028d94859f19b416749df841227a24edc6211b1d23ae5a192f68a031e1447542f38f5a106436c92ab298e11a428082f310a926de9f18d32924f11e44e447d18f0a10aa3bed461173604145fa4623aab64fd4a8f45c9920249bc64a8dab020a3622262c5b70ef908164db84c50b92068c10287f92c1226f2217c5ab2ac610ba2e4c4c50ff208142e481a316fa13140d189da898b12440d185cb040a0d5c0c989f3098a2d840d396230c4610cc12a89f08c47173c57989eb13bd13160d186230b9608141ab8193018627cc0a68927098a10640ce96230fa2556c5bb8b2f13de2dfa3e8cafb15ea27bc57344c58346188c2e589f30b9e12a40948b6516be069c051819d0b761ab459a8aef0d02133c5ac86cd16c641f448487d105de131487949f382522c2a4f7c3451089) (ReplayFast.packedGroup 6 0x4f3a08ec2c3139500c629785d4804b00c42c9858d0b1e047401281a315da574c5a54025823a0094ae993da804b047401885d30b160b5c1978189055209cc011811102922514b2781eb019208e42e685cf0ac2009216bc58d0b26068c578411d84e6008c018858b252a069c2c78593023a54449e98bcb17ba5ad416b888b04b21a845de8beb12262f9208ec65f04aa00c42c59295034e16442e78541100204742e786448cbf00c42c592950eb519163cb898680631d6401893ec835b1ab40d6889c8abf320432f8b36881706740d38bce838b16dc20581c4806300c4139825700450cc60d3885a838b069c5dd40318eb2098c3ac8031023b173c09e82af027e539408e882f08e60edc0b2c7451749047698982af010a0b8c08681c529ca04743b4876d049a577c92f81650d3207ea018c7590b9e20b401895232ba64c04366813f027a496425484c50f4248e491781a7136e36b468f8d811212271a018c13d006107760ce81a717b100c63ac813f0f42182c2e7882d006207743e88645066251544bf84ab24710cc634a8a2883bb182c50a853528aa4f0a018c759027e1e84262860b0b9e20b411b8151066223fc50a87d10fb61914924855f02d605b41de910d206200c42d7886b0d6e1e6c32781dd1daa45b2322c645033e26ca3edc7590c16496450985dc8fa31f6c51340258f42068c3a880248f27068c4f3475984e628b234ac7b9016e1a543ac8a27033a2ff46b18bf30f261f42513c19d18251d663dc80b70eb2251c4a8926f11b2289c297819d180651845e04a278b6e289a34ac5b70d2a257c46c8a330a5e289a519c19d171928c60ce8b94945b09540114a29833a30523edc19d182e2fd45e2849b0db21f6a50dca1b033a305c5fa8bc509361f42513c8cd0bb91a560ce8694944b075c6c149df868a211a134c32f05c609a4006935c84d30b8c1978269026e277c0a096310055271e4e38c5c944731042978c42944309b46024a1d98d614bc6324a1b833a303a50bc53526ad059619885cd06ae596c1f68164821b031c064810c88e7173423995b883b7076c0fd4a13920249bca308a12906b121c41a4a158c16347c0cd826c942706745e24a118ea22daa405cb3d10162dea4fec5910b1a2da22a0c19d17ad14eeaf886c8855316c415982a8838716a4b87971108a612dc0e144c9acde132429d8541249527ee66f84f8898b16ec26249f7895626b24f0c3cb23e12736b45829a81f337fc07c8bf2938720145be475193f62df2343c4870ea10a66343868b00bd05961ab946d02ca0a624e0c075049525962438e18928b051caa3822f2d5a052a49cc5b7093626fcb25489f864a2702445c81511fd221e048802a821b04340bb4801910e1e5a3fecc95101633523cac3312915187e2438c8c881726fca304023834e008c2058c83192a06744f08ba68817008c205446392b2078e93889c31a01008e01181291116078c0d384630ff21e541db95b90cda187c09e94a28f2b271412f8cea88c7008c44581e3034e118c30f8ceb064e1e2e09e813506b61734b3093130f6627ac441830d05d6259230fca150045118e0f18a131116008c0d381e30252118c04d81eb099a187a33cc78519c1187e93392eb134e34a46a9889f0b6e2724685409b9272026c0ad446399de2844933879519c5008e44581e3034e008c3c584630cf2187a231c7f9034e173c4b48ce91002118c677843319d91e2e0f18a1300461fe444581e313ee11acb7d87fd02d2547a011c88b03c6069c3c589cd004619e6508831f0cf206744fe8b82804727343c5835b0f66222c0f181a7086604f409a80230652083c186894504e1008e6118ce919da008c67249cd83c6284c3c581e3034e27323c5ca17143a1e2c50d4a1f8e9e09c23c5c1e311160d342e7832912d220943d8951f0b66556c960878b027a14f23c5c78b1115286e0f1819d143528761308a1694372e0c5dc94c3175d2866050809f1849285e0f181a719de308ca618ce4942b097c4fb4a13833a2ed2508c19d175527f65db8023175d27de0f181a719d527362358cea9117078c44549c59a52200469147fd9a521ff469346a583462c8230fc6791002187a33cc19d1765092e9a5931b2bbd083e989820f0496497caef41e383c6096c352422b85c608aa0f1c1e30cf21a941ad950d063e1734b108819033a26266078bf5172a008c60a46a5834e078c3528678910f204447f46a58b9a0d6cb1093be8ad315a444346798cf2078c35293da919b06743c946a5864a17341ad87b32626262cb3089eb2dd21a940a74835833a2fb233cc1e30b9a0d6cb3089eb2bda3e24197824525060814638465f8a6e2cf21c8c6e51389078e1c881a7033a078a322c13d136d078e4e689e103c6305a2b4c8d9119a49ac2ee41e393c20d34a86813f0d6a1fe417085cf03c6097c412856904571dbcb5a822b2c7d15a64c4895f11b216dc136879313f909b62978bfe83c727841a6950d027e1ad43fc82e113ee207c4c4895f11b216dc37c883505ae1dbcb5a95c328aa1e84b1f864503de09b44bf81e303e24a2c29697350bba19e42b4858f00be197c35b8bdc906b26244af88d90b6e1e4c41a89fd8bba15a42c6865f17d927de1a6950d0b9e00a24f0c34d252a15d4b104835906a14bca618b8c939b173c4e686932a462f524e6cbd51b5604f4a9193011b3e)))) (q (q (ReplayFast.packedGroup 6 0x83c3a496a302b5083e1a68011072e57b409a813b065615f40d8855b02de12acb3387c5135900ce00a802503c2008c3d882a109fa1e842d482d7069a0cac36185ff041e07240ad82b1006615f434e9651032500ce2d4833102d6059c0b484f1071a111c4bf94212016486c09c9235231e00cc8f643318b9e578c42b84ab12fe05bc09c89b124690ac63c28c16841f16a4008811f072e150caf641e184aa0b5a0ebc989174d047620c8c6c81770c442154015841e005405d813f03d616dc21985cf03be354c08e813d03c20cc465e8de30562254446c840f03ae17742359258881f250c50e4331886638aa0f0c20f002a02ec09f84330b9e077c08e813d1c56378c2c982550562251c44885cf08e61dfc47d81e0856353cc63241e18a060782107c11d0b9e005405d81df0866009420741d783c2075c161845118c9075e6a581d7186907865128c40823b173c00a80bb03be04f409f81e1041e07ac98980c306b610cc2e687b3004a587c08e832908d65c74186909505761bda08ec023056204740d3841e823b14bc2db858d090e042408e42b18a5e16dc1588ca71836210c65c42b18a5e16dc011858d090e04242ea8cae823b16342ee85d5121a316c6bf8d49108204720f0c58d0b9e005405d81df262604fc21981eb0b6e14bc0f0846b24b2177448088e32aae1dfcb6d41e18a5e16dc2c685cf08e61dfcaab883b120a0cc42ee41df826a0d6c2e69661027e10cc3d985b108de58440f289c10b124a3c965950102d6059cadc95df105e1c8438d841512d502ee0f085af09a202ec0ef82b10c8a3802158c1e109a216bc05d8c1d195232fcb118cb083bf38bc6338de71286330205dc5af002a00943d8951f2ab64b0419b810b017604f404981df069a0ac20efc01503c213442d7951f01e604f401192c1013a38b42e9864518be352c0ef8d828c8b22f4a618c528ba7069c64745af83c238042e98015115e13440f08897034e16ba2e9c1e11c5916be64794c3188113460f0801508de13446328de32c4638022c9cd4b2c4630d2281ca232c46360a268c1e1002a00942058e2a881f309c6838cfd2c46344a205c46f06ae1ec4a8f85b3027a0cdc08595f704120ac618687490561078e0d38da883c30054268813f03d604f40f0840b0e2214bc2dd858d0bba24049379461191227246a841e189a2102c00a813f03d607840f187110a5e16ec2c685dd0baa24049379461027a359a0f1c52f0b76163401289a70bba078c48141e1802a04fc0f584b10a5e134420585bb0b1a0094a8f818d0a0623740f0816b02ce238c48185050bba0e9423a840f1a11134609f84d1002a11bc01185b1081607ac29784b108f24a7c079807719aa2594258852f00ee16ec2c689c91c31162e64b89c91b15134600a840b09a2153e09f81ea88f3069c23c44d1aa3e03cc23781a708f25c144d184b10a5e16ec2c685dd1206241c0f0892d09a21d4c3d486a10a9e27241be8e148a9f334465b86d90e1911e66c48c9529863122237c8af026a23040ad440b827e069c23c801503d616dc297854f0046102c2c6893108de17742ea89011b5a37ec70e92d911c20984726440b802a11e40d381eb25820274a8f80f30a9e008c29785b70b1a24c42ee840b1205153e258852f0b6e163401289310bba240c0f085030a9e175412a8dac8a9f00946188d0d1a0a075c695450386ae1ec4a8f85b3027a0cdc07995f709a208243a9830d0563427c3d4872f056111e609f81a7002a1314a7e802508f1102e258887703c2134463d8cd70ea60c640fe840a88f322642818cef1b5a174c6c6446f9976174c66c4285918e153a0efc1fd06220b0c0ef89cb050a22ac3a98877081758e43d442a98c160c7c05b41c585862f1200ac19d055228cc0e2801517be2fb42059623063e3002154c19d0552008c0e29313018604fc00a951114420b5c18f80b70b6e11bc08484910cbd11be5f487670ba90aa60ce81c5027e005451082d7063e5b2c05b898d0b1507160e2819d17fd07160ce81c483f3216c2ee41c5855211e423780152a2207145f3813d03f115a65d494c317ed07e629785b7004600940fc86450b2507e629785b709fa008c05e87a1182e07e42b4877d1366207c4ac909d1f0a26544ea89e2838b14bc0e24479802a02f42e7813f08f2228430586b5129609643e04479827a0054a88846f027e28840e28259143507160ee885b027a0712237c35d05ad042629784790832177448092d911c611bc084955688570b0c10042a9827e3012136c9b3182d07e65c58b89124e2e0200ac75b033a10ac2e69313027a04fc061801517822fec20585b7063e30041368b8d03f22ff44a695bf17462fb441a86d3055107e624d81f8802b10ac09f85cd144200542d782d7016e253440c85b7004656e43bf955711ca20ec938890529c21a1c2ee45af86b617343d985af1a6219bcb089046802b04fc00a80b7119a162e2db8025176a175460a4015802a0b5a215cbff05ae04fc510858b027a10aa343c48717ed197e2ea8bf68ba7121c2ea442bae0a10ac2e946458b6e1df44ac895f24e22364a7086870bb910ae09f80b70ee626cc21545d3827e5c1405b85b7004a164e5dc8c190baa121c5fc458b827e301409e8a1a885710ac5fa45698b6e23344df877c8a83069c5d542d7834e2f52082c10529be385a154c3430ad2) (ReplayFast.packedGroup 6 0x8f41028b79268e10aa21ac82d05ce0b1c3a891a2833f067c59e442b840a068c19089c916c1107e1c889b8881f324c6d38d870b3a35ea1ccc93719320d0c69b43978b9217721c9cd93191e360c2ce8d76871b38bc6f2859d197d0dd642080c8855716f41554283850618ca18fc80908690c1e2df850085b71bac5ea42a989fa26da019c58f0065032618880c884d3046413442a38652262a140cd1b2c3909c62968464843f003410f424d8e32049a11ec48f024d083e4c9967883db0ca44a741e19332049a078c0f1143d075e222868283970fe443d41c387f21e7a0d2c03d050104ce36e8bf8823f0fa40bb40f58a5e38a2064c33d2e0500ce2dc8844802b047c3888033019203d440c8015023e0a344c180bd026503d601980c901ea0054146831f033a075a07ac033019204d409e802526260d6c3d9960906d6092411f93d12bbd0326019835b0b9a005406486c1027e00cc07a8025067203240e181a52dd204f41ad87b3047a1c8a0e1c0c904c503d6064811f006600540e19259039603d20e1c0bd04c620441ba83b70e2e04ce9329084819304cc0198015004a173c06494f1027e16b408d813d055e54c402784f709e612dc5b784728193095c16d8033002a070c0648393055d032609f8033002a047c2d581c31a6206940f095df0192092c0f68049045e0e7c09b95f083db00cc08f85cf0952496409982a92bbe04f4af892bd142e4f0a0f0c5cd0f661a6c2c484b9096e08bc1cc824c83870054099811f0b5602f40d280c70192043c27984b9045e02140bb81ed00ad069698980328267047c01980152626070c3ab9531002a047c2ad8d09023e00542ad80330266070c2a882a902da4c4c0d281e1004a11420f0c52d27a616dc2ee890125b2173c25280c30b9a1eccadc95df0da61c6c970869b03c2137c4b141e19b6e1e346d741c3826600cc00a85510b9a0d6c0b7931302da047c3d985cf08e6031c0e195310b5a04f4157925f009a57c421082ad2cb619d40fd41c38266009419c85cf006611cc989835b0f660aec99e41a58b9e20bcb6783b6826700cc989811f0b9a1ecc00a85ab026606944088375076e56e435d866d0d360ab2099c263002a00cc08f93130b9a10cc2a881331a62031c2d587b30386134c2c48421027a5aaa0e1c0150aa200cc98980c90496047c92c8551027a57c413841339a625b3caef411f806604cc09a85cd06b65984989813d063e04fc00a81c30f6600942e789c103c206c42c184b72b76206408f82af20e25b9c30e95df24be14ea08fc4b70b06047c1cb84f72d864b9cb14840f2d05078601980150b520d6c2e687b30b9e156c0b581e12c22587c2c484e1096e134c34295bb2c521cb425541e1806604cc0b585cd002a156c09f9313027a0c7c2d480250b9e253415784ab072e5b6c92f95f120be1b244fd4133802a00cc2e6835b038604fc09941c3aa6211bcb0f413380660d6c2e68015004a04cc0f08475092e121c151841f1b6e0e3410786bd060e1fb482f965b03850c1e18395b8883f23340f042a38ab636da0f0c1e1004a04cc19c803304c6110c39141e1804a04cc01980150b9e078412b847326960ce41ad85cd0f66107a0f0c025026600cc15485b7002a173c2969313018e0324239810f03c210ac48041e18bba069c4c341338066005415189a3002a00cc15182630066078400a931301924d2c09e81352d5657c409944518672110a11ed6ab047a59ea221c35b0f660aecb0d442b91c61dfc2d4813d02b6141caf88397095e417c27c441f8b5204ec09a82bb036251b418685830412043c0ad839709ee110cb5396e708a6103e021888085b7009419c80330b9e20bc29c42d7827a5b22151c6bf06e904ce698835b0b9a1ecc2e782af023e0e5c13881b109ee160c25b8133049a596c1db87c52dce52fc0218977095509c62e7816d0ab64f0c25592bd12c507860198015004a173c0f041b18b52162420e81b083c356e440895df06b6173409e8135054657b48ec827103c10a8eadc88112bbe16a415786f10dde047c1cb81330546578c27c87c909562612019c01500660b5c146813f0ed50b5e01982b1827e182a019c033002a0a3416b801500660a34a7882b1034e35f46c496231b510ac600a8033051a11bc15842d7834e3122158c479034e36aa019c03305621c42019c19d172a06741588033002a0b5c60b82db17ce103cb118bf4881f09642b442db89fa16ac40f832b2a1e0b6c39889b30f4248e2158c19d05610cc612c802285632e540ce877305624f0400a8033004a2ed418c83310b22107c5ed855b093e1b442078946883f16dc29a85dd1202103e9379461027a2f12198d70518290ac60ce8c16841f156c3094033802a173c019820f29e20a34366882b09520ac419881a7188d0cc636682b11bea124491781a70d5e3692158c49b245e069c1588c3d0d52312a158c49b245e1ab424d922f034e1aac6bf420f833a00cc92c85cf095202f460b8c0f172a083c5f386ad0146159c83e8b4325ee41fc36c82551741083e0d38bcb170e2f4c5e686ad01461b6483e88eb20fd00ce00a8033051a11bc1314033833a0b5c0198255027a2f1c5c28bbf29862e6a019c19d0065078620e87b10326587c04b942f2dcd00ce01981e103ad00ce1508015004a173c3d8803305ae0d3419581e12c222c1c3e296e7026a)) (q (ReplayFast.packedGroup 6 0x204019805504aa083c12d80252ab6547c96081a300de02ac1a6822f0c5a57b40f0815900ea2c6c0d1820f00e22d7ca618b0880e3068c107880f12ba24b4271951f0b9e1b6c1be870f0d4219ec3d4934309de104c4fb406f8346008c12d85b325820cac3d8801f2bee57d4049834d061a1be41328b1b0b9e12a40d1823d003e083c407895900de0d1c3d686db209e3d1cb7e8b0280df2d442c7842a80ab083c00a8251041e005409481eb2582547c085892103f20a340c680a92ab6007c04d931f0c5a496437c806f00e20154ae68cbd19a216ec107852f0bba32b41758cb680ab173c25492590b76083c02a80f5139e272470a4055841e125436d895d200e46ec8f49161125a0f14114836d0e1e04e402a918c810300cc5ea92c12ab602040d681eb13d202ac0a541ad8346020459d849b25820274aad801f041e173c27e81dd004a27b459a86d9035a2ccc055828f086906b6107858f0359077619b951f25821ec40d192671666163c0ee8b1106ae080c419886912420524074967083bb13f4107855f12710206a8f92c1003e083c2e7801525d6042c933812912421c540f5819f0df212a40ee80d30102078e1c8824c8103020480341dd8b9e12a400f86f90e2a57a42dd87ad041e103c1c9852f0bba24e44808c8b049a32347a3821a833f083c17680148067007c0d18033033e07741608afa833f007c72782f7033d00ce0d1801f0b9e00cc6d68c191c9a2dfc15d849b03f20a341178cd90df224d46fd8e2f0952387426281eb0fd223842588f4908323d1c9434033803e305c01981e3045e07aa0f1c1a3003e0c840f180330346007c2e78331047a2d5c2548b650b1e16dc27e92c1013a547c00f820f0b9e1e843a882fd243617742b084e912060a143d44331803e083c00a828d05da4964725820f09fa007ca7e85b70fb2177448092d91c3637e44708cd683c7068c00f81e3064307e45be41e3806616dc960809d0346007c10781e3047a2de417e8b570b1e2d942ee890112064b6446388e1298a2c7c3568251161d078ea8f92c1041e005408581e28067068c00f820f1b4e2d0400a92eb05da07e40948d931b1a32646c081eb0a5e00cc46888e085fb007c29b8b7c85e7303c36c8bf485d72404481926f25b20bca151c61f192e00c4647424d99261b64646422f827e0a8a0f0c5b106524a7c47e93f483ab007c5be419f803e36aa084c0ff1349007e084820f004a1ecc1ad819f0046589c00f9313045e597c9e04109834e083c175819f003e093408480150d49042698980c3033e008c1ad85cd003e083c933812906660bb40d1860b064207540f08b25164e042459442eb833e007c219824d833a1502018c5b7041e00c2102c2fd24fd07e610792670029067e1988433033d078e0a08920833f068c00f820f05d6078c2c8831d03f2067c1999267040a182c2e6835b0b6e075471189330f7e254446c824d0bb9067e00f819e83f3078c18e82eb04e6007c19881a724ce0ccc930820f0252182c2db85911a3e25b43df895111b207e2198c01f2781078e00f81e285d7069c00f820f002a2cf200fc255003d0b6e98985b108ed0aee10782510029007e01182db102a0d3c1958273003e56e43369509262614e415c82bb02524c2433184eb0f110b6e0d182eb0046173416d8261041e04a405b85b70662499c340823d03c2388c22185dd120649c45ba96e116f50cc69ec82eb804609cc16d832704c20d3c09e82ea816b0d0c05a42eb826a1734b3093130f6627ac441830d05d61bdc16b42db84c2083c00a85cd00460b6c151868103d627f471185b706620c7449987bf12a2236427185dc8663083c00a8b7a85b709841078015033a1192160c20f04be0052107c5cf06620b0423c820e858311a416d84870582068c198952308a511a616d846885830b6c160448785b6121a234c33108d10b0619882c110f233aa243c9d1066311e424b848f06621fe44de8486892f0cc423c89d8891f0cc416089c508f31fe4160960900450cc6160833085b70b043fc95fd00450b062e782c105b6083c23c82db0582233a23cc4d108f1121e0ce89e488f30b6c16089d885b70b04130848f04c2125c2ed82c104e61fe42e78693034e16cc19b909f29ea22dca7892c11166554428a809100fe102c09f813d090e182c23c82a9018a0b6a24bc2c108d2125c12f8a30892f096416084b70346067424b879315da275c5724497892e13463fc832b169d12de24b82c12e0a11a60ce8468892f0b040ce89f0891f068c229448799ae201464a44799c3620146c4446997aa201460b445184da301216fc3332cc20b7c09a82ea85830b043fc85cf08a218cc2fb819d181e20345ea445185821ecc13987f9069e2adcadc83b70cda4c4c15d84510656542429c830d09d604a4999878888a3067440342c184c21fe416081a70bee4efa16dc73121650b0616081a310150b063d982730ff2173c2ed819d034e0b6c09f95fd0b9a56e41db835b027a57b4b0f931313d602dc3fe893d0efe1b4cb238d332be20044a9882bb01860c34133834303be363c228833308d21a3404581c9058111ce34d858888d32254aab4465906e2b92229c9c316790aa61548daa88a316dc22888e9107a1e3423883a71ad511464f985b70a16555c1d38d6c888b15c4234419f833e2bda221c1a3169600c45aa442b8346) (q (ReplayFast.packedGroup 6 0x47208dc11b020904a63fc8129000905062ae860c826f001404d80c90ff2050412b810b821604dc40487ff1c9504de6d187fb1b55042e7248e4f100636a2064c09b0ff204142d3800509fa1ecc2e283590cfe08c497a82130be615642ae86f10dde032425395f124ce22bc0e482ad0d1e10f420e9113021605c40b981db0055032600281050b4e13f42e2867f046217cc2ae84a7115e17143d985a7026e07642c4841d019105061a8833729e2547caad909f29ea042c3208779125e0824064c1410055026e0028255000a095c0828005013603243dc81ad904e04a623781288193026c09e81050192078408dc62b0009032608280050c5636a204dc1050b4e00c404d855927be0414a9892eb0ab2046c018800509fa11bc25983fd055e129ca09824b009e25dc27b84312a51026e0828031027a001404d81dd0192355416182ed08de31940d68de2819353844a9884105da11bc0648c3b1a8e588c6a841dd820a04f4018809b000a0bb42378c491afa588c6c4409b800a36a41888d671c563924161833d06c622ac46382ed08de31e46fb8e1901461ab404d41d9826e076416e826f0979075612a8004820b001412a810483a30c741b183710ad60852082c10504ae00120d6c6af01460bc4a7941a3802a31ba082c015020a068a0d3c82f0049068e00a800505da102c7214169915a0322014c08b2a9d001600280292a4a320c03fc029081200a4a92800509fa01fc0d381692ada34a40d18c2d2986342a0d3c4fd0052001403f952502d234a469381d51a46200c13181a3aa4a499c68088bd1a15067e4048d2282d300a4a92800519d500a600a8ccb000a05a43dc819f03460d3404080292a19068e00a8005027a067c0b487b90d26068c980845f04ba31bc4a18dee834700543dc869319ba3484b6f8ce7062e08020cfd313033e4c04a2b85d10ead067e00a80051a3905a600a80052c6a020600a8d1c800b001404080a90812098c0b581b28153169c2e3911312aa0622040c0050276074203fc18d033d001600a8ccb000a01fc0548081002a0d743dc869304ba5a3a040c015015201fc3dc82730f6604f42e6835b01021fe4adc961f05be54c463781df0ca607f4b404081802a0d74139813d2dbe0d6c2e6833f05aa1b0404040a980fe1ee405481690ff225a4349416981520014130801502d23682054c015000a11ac6ce4005802a01fc3dc8005002a01fc18e87b90f5609cc09e8219033a1fe416d8329051a1ddc32980a90f165ac436693771ede251cb7b945a8153005410c87f91ac635144928d4c80ff01fc0548cd4831b069c98940a98152102409e807f04e610cc0ea8c950622335c6448cd10586200c10040a9802a332c03fc07f027a068c0d680a903ba063425088490ff2078672780bb1acd063603f81a3015206340f08c791bee0ec470c41e180fe068c0548e4e831b499c9758e4f0f5a16fc6fb8e2b031a38620eec07f034602a420488271ef621242ae826324ce129a054c40904e6075405441ad834601fc204813d04e60aa41cc81ad03aa36b42df8d8b018a1b943f0895d110a20f49e78a811896499c6bf41d58b4e171ca7892c12ab62074a648849213e523ca7a41ad80fe10246d480a98c021024131951f02164b04a7885a70f6213f42e382730d7202a42108589097a1d1cb3841a380fe4c4c0d181a789160d7c0b580912225068e03f84fd033f04d41ad93130f66169c2e3961f2bda54c404c85892a021bdc25e418d8962165443a88890832234c17a885482d305a4b488c4482d30054933819e80ff00540b4818d1c8600541ae819d04e613f42d983372a3e53c496081a30ff22a6c459909f29ea0b2cafa85152aa204f403f80ab2dbe07fc398838102e207cc045919722f246641ec8dc6834700541ae831104e613f409e80ab2dbe4e14454926f003e16fca71419d802a281a0b4c19d002a390ca8f833700de0d3440f816906dd067e6bc88bd1b09067600a8273043255142fc818d000a20b4a8f8135033a04f40cf813b12cd067e96083370b6614f20cec015000a556c1bb92c0831b00542198e42825323147bd41058f720dca07ac015199502ae00a876481371654aeb4031902600c2049c6db0dca385a040c0151c4901c640e8a9a80df00546ce4033802a384a018d2c129e2427ca7a86410b661714a9095510a2a1de430d936f0f5e1bca012c0150431008e00a8e42803f391400ac1a7033a005400f81a315ed007e00f82550346005459e401f802a068c58d820f003e265c0ea401f83aa2c6c107899e802b01bc0128bd5041e0054176820f002a499c97587b9025202dc00f802310b60a8c0188d83117a35da00fc01f1b263604011849100610096019802500e2173c040826115e50206012820f002a097c019802517aa01c60d1807116f601c4107801504be083c00a926725d6354c09485bb1b2235fc0cf84910b1501c617b93ed041e0054176820f002a04a497583f11a3e499caf485bb003e216c1cb40258066009460a807103462dea038c5bb041e005497592670252354c0f580710576026c92c80c3010214bc2ee8901012649bc0828cd28127083c2dd85dd127232e41758cae8103007c107838d1c0501c61078015025207ac93392eb1aa636946c8819f1272325a012c1a3010200949ec806f841e096c00a405597ce2e9c45e8bf4804b) (ReplayFast.packedGroup 6 0x1fec12586ab0f72096c13082550b8e541c01d834d2c3e220ca7f8cd7086e4bd4af2853923b2187415e934b0c0e0da40e4877506ba063c82e905120de412484993f904fa21bc5cc9321032a0b42084c24b0322096c1308255046a1ee42e3950700760d34b0f95ed2dd2220ca7f80992e42042436682270b4608ac2f8849d116a1c4a084c6ab212e44244ca817f17462e645cf80d90212168c814816d127508d60c8825504ce08d466b42678b4210dc30c94b10da611d44ab8ba68497095440d8cd704aa064411accb710a6247a115c5a30b8e587caf69611278a11542a48227042a190c10cc8b500be162210ac6052d4107b62e38a052a0d064612a826119a1063e04f8ba6830b139404f8bea82972e243558be8822f2e4c4ee8be481d30c24006829481070b14133875d111900ee12d840905da0ca408b81ed0ebe57d42bd8191069a172cb3084cf029a04fc20487f9029608dc10a846b127e0b7436684a905fa587c441818f22be41f40c28271011a03a404181f303de07dc1de922b2372462c09c921f0076195c3f342158432083c4a18214829708d408b840903da133c3af822b0296092c0c8813f024e09a423582dd0d9a12a417e90f302a64012134c219041e00ccb118214846b045c20481ed099e1d7c115814b049608d40c8813f024e0d342e59661029a0bbc148822f08d60aec142867d042908be16e86cd04e106461a681170b961a043af84cf03da04fc2048329032208bc125814b012206149fa825b29fe1fe4115422f8322045c09f81ed024e133c204822f04d2098416e86cd05a60bbc138c4a905fa25e2118c0d920f908ae063823105aa0b6cb11822a84d30db4012825901e908d608b85cb0d02133c0f6840904d20a9c1519623046908be0c881170ebe030c0f6814d0812094412f82c10462009411783450ff2211c115424b808a010cb8e423d9f2203748024191832208dc08b875f01860d342e58681099e07b409f84090652220caf6961f0596092c04b8185031624549fa857b047a0a241b7825f0ff2250c1384191846e045c3af80c3069a172c34081ed027e102419485c10dca220caf6961f012e06140c593f50af60a241b787f90c0622f412d826e822f10241768409069a09540f58005050231c4af685cd015607ac002828118e20adc1a682552bda15d494f862d032217343d0811707010bb61308024856f0a040f580050f1d086ea61821a850310240a2814912ce0a04989825504c21be4254821b01ea413c114428183d600140a2814912ce049c20484cd056e0bb4b8e892128260a02169c59b02be05547d542818ac20a040ab82d305be1ddc80a815321fd0bb60a482b7099a07ac002814512ce049c204832907d2062c2bd82d906220bb41484311850215849fa82df0eee011480a815f2329045e2048739267e2094175951f099a556c25480e7022e0524b2787a12056034c86242fda09a1e9217bd3e705060bd6037804d05e3066c0c942ed812e5752174c7f90049005600a82e885d700546674127802a049a16fc0150ca50b7600a96b085b7005460f42d5802a3332165c0151bb10b0e00a8dee8583005464342bb802a3582153c0151bbd0a8e00a8e26853b005459c428f802a30a2146c01519cd0a1600a8d20850700545b84271802a3182137c01518ad09a600a8c6284cb0054606424d802a2f8a125c0151c2108f600a8e0c846b00546fe4231802a32aa117c015199108ae00a8cb48453005471e421b802a383a10cc0151be5085600a8e46841f0054639420982421dbc27a419f99d6067c6934205818e0a3a100c557145d07fe2e285f5090a17ca0fccc151012303a0f0d42123c5077e2a985c30e8507762e388612aba005a02fc7b50f6e017a0edc35925e9076604c84ec83ab20fc48b41d1802a30240cd8d9c8137005412d809b04ba005412d804d02764c4c09f832d0382086441781d10f8a093c9f841d184561734989832d03820b8c1d094e5052e58349dd815b046a02643e3826a835b16f42588531074e14120c9c015181105ce2d395ca826f206c2fa4129acb6500a08ec0151be2384472383b11999046e19e82c303a10466a6389611082189a08bc5b103ca00ac102818a820b11247bb40d7885e09c406b89f907ae470a06bc3e32c75027600a8dc68137097422f404d8a9e00160ea8004806300546ae400580625494002823709fa026c04e930128ae0d5c141929504d215d40c993ef282653e4026819d0dfe041405587a11052035c91c91e1206244fc2528637077a1cdc121924d0dea45b2082c01500625494002809d04d20cbc930819d28ae4c041ab92950aea064c9f7804d29f2504cb5c809b023213f428b824b24be57c496b865b053a05bc1f684130992371a04ec09b006254940028253034d026ea918031820a1024018846f000900c604d8105000a00c433f8117013a046cab78d290b7e04f433c846329c5045e0028253006304140028031023606b204ec09b19d500c604d8105000a00c467582af022e444c04e8d271a02348c6858419063d032642b84f70afa11242f7409b800a095404d87f9020a001427e80c9026e1e84094814102360bb423795c91ef62124153942102d611d4889809d023a05cc3ff8d671c3237441618785074e460a0b9ce4f1c3631ec6fc8e2d0b7a12c4385411d9b5236246248d7d12da))))) (q (q (q (ReplayFast.packedGroup 6 0x105650186e906fd084e02784492775028e98080a282cb076c0b28212882310441de839923a5104692083a12395103e1cc8fec881710f421044098b864c721ffc00f0f210ff62ef84e087ef407491183b124010fc61ce81ec87cb169c1f8407f8b4e01fc1f243f1800a0f96a5b81ea87c712742f942878e8a0a1a1f0c66d0c2904961ad812522250f7e1db95b9262603bc23942cf859e1f2a1eec81702810f6e870817f20c90f66a1b906287af44dc89283992239069e8e8831f247d00ce01981a6813b0f6c04e43d587ba02721e9c3d9013901ee03d809c87a3123404e43cf890602721e6c48101390f2e24c809c87930f5c04e43c787aa02721e2c3e101390f0e298809c87830f4404e43bf879e02721dec3cd01390ec61e5809c87570f2404e43a9878e02721d3c3c501390e861e1809c87330f0404e4397877e02721c9c3ab01390e461d4809c867b0f9404e42ad87c602720eec3df01390436171810c833b00ec0ce4125824a077208cc3410231024e04987e884070ffc1014205840a12ca104c5ab04110186030833c80ff08dc03f40ef8a4603ba074c2ff01d1081e103853880bf017c156438d9bf21ffc6fb43859c361ffc70c435da1e60d7481d437da51a5c0406b434b8c7a0fca18fc3d301390b76238856f08d90b0e933812684b314fc04e4161a5a2058439e422f8d6a182ca8780b68407049c2ac87ea83c7080c193834b061907460d081e280fb01f404e418588ce027208ec9d30309028e051809b000a04fc05b40a383a20b840d1809b01ea08dc08e80a3017a026c045822e8147068c04d80a305c60bdc12c811dad12047416183252cce1fe44a180f48147027405180bd0d9a0b74256831f20f906160c28c5c86d328641b442c1a22a593a0abc17702ae049a144c9bb05120b0206bc0d7082e02721bbc42926cd0c46803815321e90bb625c84f885a7027416990550bf90bae1d3809c856b11440cd827084df1e3c9bc4265882a0bb404e421b8e7e069200ac0150505083e1659053084a415a0f6c411056a0272055c4c90139026e019826f0dfe07b40ce8af2806704f401980f5062100cea9181d1046e04fc13786ff004a548c04d834d102a02ac3d0821b041e099404f803306ee0df4b0f86f905d642621bec02527420bac441907121310dde37c82eb218900ce06280328437026c37f80250ff2086c0d14371870a02720eac50b0ada1422097c4b1083216f426040c189a6264204ec09d06e235c204ed513013a03040c78dd0818303046e9809d0ff6171c01d8bdb032a2d1c09e813f1a7e37042df878528c225644ad927110761bf46d788390a5a156428384b11b7d030604e83711ae218645ed80c11ba2206c1bb8c4f013e04bc6e586ab032a2d1cae495171b7e075467b412f813a0dc46b880c11ba219fca7d8ca31b5e04bc6db437786e2096c6b843738a22158a0c6c18d0bd90dc60d0819b168e01345ed436993a62eb21b1c2fb0c22183c1b142d385a60da486e83e321c10da61ee83d721e10d8e97c801900361b9a1aec42d085243721abc1132da10d461a685990b8e168c40d834fac122822194c4c703490b7e1cf97230739019e2d39113031259640338b048503065460a424b832a049a0c0c24b03020ca4595424b83022cac01d81ad832a2ed20c0c2df1a22349c0d6813f0966342c3e180c3009a16f42588bb503023404125834e83030c8c0bc85970f56028420c857308fa50443de885d0301092e2e385991256348c67b824b0da61b6421b8d28835b0b7c2e38d111a4e320c1a89507027e030c3e181ad1a0216644958d2319ee0a0468541ad86a200ec5da817905be349c09f87c32a0e030c6858d110962349c2cb87ab05be10642de88a311ea20f441d88b1035a0d1467b8355904605021a8c34f009a2ed21a7c19b12d90d166918e490eba38a217ac06d262509be13782830452098417a4311aa460742137c31127cd028e4e980a304dd0c46130822885fb026426b42f9846e03d2176c2ed05fa0be41888ff28687392ca408d62867f4ffc60a424d8c125caa051c0a3013e09320c2c21103090bbe3d882ee866f0cdc478433d8cba4b7a07bc0f701f62ffa19bc24700a649da198c33120461c1481443318e021c24816432d832a2f9a195c7811caa085c7354329834225b2190c5e50a250c7e24684991be907b60f6819505050c5e4048df686230bf41e4900e85fb0bb417c83df078e3fd217cc3e307c22782177c7b302160002176c45d26ae0f941e791e482671b6c09942b787ee4a320f1c2b703c6369a16dc57722550b561aa89fe85770be4b1642b58576258c32882b485a73e847d283d51f510b2e8bb918b084e4172100c2010759018e0318dec858b11ec76842c1996e1b6466b42bb92c60aec1eb83bf1fe90aee7f283cb23510ade0f1841f19310aae2bc92a285532fd436e8ba6854f362436e8c94821b1764259808502190a8e2e286c4852b206c1dd4291aa3a129a0ccc32f284e06640b942898db61fc2142d14b238e08ec85342818dba092a138c9b705523662134c5f5114e17ba133c43728921002125c1ad2a960aaa11ac5a110e108ae63a8c7b0ff631e20f6c03b03250726078830c821349ccabb40f58212095407a41098212063e12a818e821309540848cd48323220cb90418f8b4a1ec40f6410984aa096c61081910212) (ReplayFast.packedGroup 6 0x4f24958819916f90916302829f0846182431280c91fa23ec47ef816304fa01949b4946705423fb43d189ab048e11bc0368181048a04fc9e440c98732130c7d992c91fa5025631e84ab0bd6181414f8639094e168c0d5863f091a02547f18fb71fe60104a00885f0df64fe411b8940812b12ac2f185eb094e108c31f863d0c7218ec303807b00ba0364189906322360254a00847310be1bec9da91cb019203ba189c605053e18fc1d3912320d6500443388b906260fa487344878d1218ec31c868b0956120c02d4485890e121224ac6890d1612ac02d84a70c7a18e431d825503aa120a1c5cf992176027485541d58b4606ac4a0405b8d121a2c25584a70b4618f431c849500b606ac12a894083570264048845a80b718143458495053e1a240ea9119095618e431d93290356129c21181f50c7e18f4312810b092e12640fb83e31fba40b47f78fbf1ffe1a44020940110be219c37d805b11720e2c9fc449983ee40ba24bc07900f60f8c24b91df074e483a24bc05d0c4a125c8bd911f2366500442f86fb276a23b48f082a11355125e02e81ab074e48348c291270cba1a44a00885f10ce1bec48788b903a60e2e1c5875501251256345868903aa446425586390c764ca40fa863f0c7a07dc24a810b09323e7485290ad2142432402e807d013a0e9c13e90bf215e519c24b44998c7e18f431d80d31fba40b48178fef1f7e01840208ea6892f09048654495aa0e12aa248c7bb06c236a21bfc27d1a15075634586890956129c2d188df0be20754344868b095611b446f95f106fe58241d9448f80820e2a246cfd722e60e9c8bf448b9b1e38ac4048e28890f121c7f583991ff5121e1df809d235d12168e491f7074e405221bc689086e09541d94483aa0e4c4c5828659104d120624091b51fc20efc8d24481890202741d391e289033fc41cc900088e311c48dc447ba2920e9c8aa445f88be46ea23cd329095511dea2c949488e71fe42f4871288e3479c1d3900488df204c994446d8de6076c1d9446b8d1211ac34583cf1c2911ae34583ca88d311a41cb83b11fcd11a68d583c91fed052e1f984ed003318140a5801925e5119e87890f721e6212c87d44659f520eac7d1446388ca118c1e483c71fb111968b88fd507aa4622231cfd1055a45d222fc3a7079247a222ed011076247ca22cc459072e0ec47f744599ffe0f248d942cb859647ac80483a7237911568e391ad077e3fa2229c8f3292a1fda221c7c528790fae1f58443077a0f0480844439fee0cf48f944179ffa0f548d843eba03648ec1df91fc87c740a490583a723b50f361ca90111fce0f4c80d4395872a471419e91ce872b0f5404e923a871b202470c437786ee3fdc80883991fcd0dde1bb91c5077e46aa1bbc09d074e47ca1a8c0c7239d0c9e90191d3074e407a17cc1392de201047f042cb859646bc1d88fea85970f2420b40bf98e21e3c05f420f85960ddc107414b8c0e0e542104117822e2e54356814a859f0b3c3e642f185e2473490e83c920310bc617891c1078a3fba178c31f013a4032176c38d1af90b9e1d38fdc8137026c0114275a31205668b883a122f904961d08fd2818f0f4c1cc91fc81674e4405b4015802a1bfc09382830b4617341ad9313280a031c48592bb11920e541238149019202cc22b845b0bd65824b0840b3a62603242e6835b2cc2168c3d983e901225b94176802b0182079405985eb111d03264d483e909ed031e2e68283024e50141ad96610b46049415180c72cb2520c0c393c8818f0a0c09385a3024a0a8c98980150dfe031c17382b92bbe4f2493396ce818f0a0c09381250b460a8c37f93c90506049c2d182a30b9a4c4c1ad966124ce098cb678243018e577c0fd870702b2192406441258506049c98986ff024a17ac1db824908690496141854d029217340939405109e1ecc13a81ed09a6113c09293c884eb173409382830a9a0524a02835b2cc25964a4b83eb279108665058b3482eb40341d391ee802b1bfc14181992792049c00a814d02e907562f5898e82eb206c1a88e948293098400a40c58dca031413a88d70309005600a82828287027c1784015802a063c05b401596c22dd400a81d50506206c5be82f90df205d419381e106921b64093849d0b46171ca8393c5028a0524b0894051106050c4da8489116a3d2c2c4417585f2049c00a828303aa20840f08349093a168c2e393c5280a5844b0f845902ea089c10a821883c331c41a685c72bd9075600a8127004a168c2e383e2802b16f409382eb03aa14b400a8e95004900563fc8b75079a00540c795071036030c5bd8b7d123e1b6458582dd107a2574a6f825116350756175942103aa07842b28b75079a541c40d85eb16fa1b6433891e883c32dd41e681e10956541c40d8b7d0db219c48fa41d585d650845ba83cd004a2dd40c79507018607545be86d9088621f490644438ce2541a0eac43708021b4c3bf82dd2a96075221ac5c50f66168c1ad83b72b7219b4b7685890e961444b749479097a134cb0f845a886310e427642f183fa16d2037c2610946127c178806f0342013409342f1894601bc25182f0885f280459e442ba0d20ef483d4427883e421c836839920c9107e20f9063074241aa20fc3bd07a64182002c00503d510767f683971ff9102e8df91ed074e402a04ac0950815105e7fd83972011)) (q (ReplayFast.packedGroup 6 0x42c05d877a801b007c058800d061203a40c58189094205c40df812704c24f2a0c4c01f0bd60c140c44193832a303a0c5c01f0bd60c1439b8189a9fe0bba0b8c00d061605c434f8581060a094cb0f4171803e128413c800101621ec43d980bd04c20bb44e98e551d0e0f5474040e982e2525c0f980e882e302c40068309003607cc074829702e213a4b4540bb9e7a3dac94c8f2a8163007c2bd818903160c141f488608157398c73483a11cc1028e00f80010ff211fa04dd4cd003d020602682c280ef007c19994cc8067104c0554031a5da007a012c3a72301008e90883bf2061007e03b8213050602c400f82f701ea06740c9825b05d2008c114401f85ee096c07a8025033a064c0bc80330452205409f86b5003e068c3a080308047068c0a18022806702ec109809b010200cc14e408184260a0c04d825b0146064c07a82e9010208a40a181a28137020405d82e904520a3412d828f0136064c0a180f4813702ec01d828c8103026c04040bb8176084e0ca819300764f9a0f4c8f92625041691191bd07a64862072c27f0301034e02092bc80c3116403040359ffe156401a91ef055a1164902951b009e036c83b40358ab23ffc1f280d3094200d48d9810501b241da01ac5e50ab20f5401a80e5240a461402092bd0d1e4844308866b22b651fc436930b01b241dc0f8958f224e0584a008d5f241d03961ea81f52409034e2ac831923de3ffc1f280e5230a034c06c90af20ee07d4109920507aa46ca072c3e50ab20c648f78fff01a603648579077042603949dd80bd2366449c025821107aa43b4461920510be1cdc0f486fb22b651fc02092bd24210c667ff82ad063211621a8c15f02aa3ffc36790ec868f1b649064313868a01041ac92bd06261f3a1a2c04111910c663f5920485cf3f4c7ec83a1048d06368cd917b0742461207fd18505ce45ea079d4fb031902ee0cd8193009a0a0a058c077033a04f4579803b032606540a6813d029101de13082f680e3157409394fb0aa605242ab852d0c1601dc2ae812700e220743ca80fe80ef05243058b7d024e10bc5b38b7b167a4f2493385c716162d84a618b1b047201dc59580f301764a3c0588b2c81ff157409394fb0aae14b407f85c727f903fe27e8149085e2d9c57b8b7b165603fc03bc4b100ee2caa081c04102050c4e332941485e315742ac9570853713743e9428b8f6617342c4427788d211c2123cfd122de0f048ba42458872090602984ed2a3508760ca81a1179507f604285d8837b199408f41758cca1c7408fc0410d1d047608e811f23fa0e5c90f411f878e0e848f3411da39e46ac1d591b8818f04740638351077a46aa08ed1c524760e848f940c987960f446fa409385360a2c8cf407f804a01fc05e80c901260474824827d1a51024e05e80931a460da436d909081270d1c3d68093045607f418c827d04ee499476d821c81933f6c06c905c8127468413e913c80cb477490683a7205901767cf90d3074e4342020c1e90081016e22f90068083010402d81f508d618fc31e863b0d121a2c02e92b307661f8c11b806500f6024c0de407ba2e245f40fb807a812707dc08f840b10be0a94330960e80cb1a2ca05405d80b61a2ca05863f08d607d431e863b0d160174436930b03ee047a02ec1f508d618f434581f700ca0174064406588f63f1202ec48100ca3fc48f4805d28fe1974049891080cb120403288ed276a024e150840b0a3a57c2020c689004a07a4020406182ea4702020c05b03ea11ac31f863d0c7218ec344868b0c0a4ca402080612232042c0fb80f5012601f4916970d0bea56242ac82cb08e2117c38183448127401480490070f76024a030c68b0d1211ac0fa805b008218e431d863f027218f421b846d048207dc345940b0d1218e431d805b03ea11ac31f863d0d16181c08f885f0df60184af24241a28a457c8a491630f7617ec8ae8241037b11ec0fb8fc4823f04e417c82cb280203268b8917d00f70e9c7ea4061846e4ca49fc940b22fa479c24891ea808318fc09c863d0c76181431291c122ca464402081bd10be1bec030846d076e0ecc11b93f923de13ec12082f080c31bec31d92370c7248bc31f8139035218143129119246619743488061121e42d439f829f247247bcb8d89aa80b707d431f863d0c7218ec344868b0956016c064811f03ee09140f4940b265201ec123424583d23f3c06990a2823f03243458689095618e431d84828193016c344868b0956181414f80c9023e09142f581f703d2455c1d38fc6848b07dc344868b095618e431d9329023e181414f805b03ea18fc0f4831300f701ec7e58fc11f9209147d7407b80f601f41d3911122b2450c13e940110ca0d843f24313a2b60e9c7e7411f8d16016c34484ab03ea18fc31e86390c76047c0f48247a65245048a79151221e454c122c7bb04fa349c1b0970d1b51047e064805b0d121a2c255863d0bd607a48a540c98c0a1a2c14f805b0c7a032408f868b0c7a032402d81f7077e07a47e1411f83d2451a064c6050d160a7c34484a7084607d431f863d0c7618940fb8095813a14b4064848480b71a2434584ab03ea11ac31e863b0c0a016c2f58495090e0a7c04a81f7090902560fb8605053e12ac2f587f9094e18fc31e86390c7619ec04a824500fa027406c83bf222e41848b7827d023e1d8c5ba8b2b16c2) (q (ReplayFast.packedGroup 6 0x276026809c8267111c21c81a30f62506c029873d2a36084c276409d89220254011813d027e0ad204ac09d03ee07d412a825b03e2153433281b5012a063c0994095839e130c10a8094839f03242538480812b11541bb862f0846075404a86e3071504ce09992ba836b095433384010a9a0a22099d28b1abd027630281f503ee05dc1f9819d08d6014ca8d84db0c0a0fcc21c81cf0a05008e04e85550cce008c0fb840f1ff9008e04e86670aa2153c011809d03ee084c20184390ff2000412083fb0cce3e543358fcd0cca40ac1098403088e01642118fad090e05fc09981f11f7904ce0da86310376085c42f8863172a1bec49182bb27f2517cb2d81328807100c1a585528047153c2a684a70a9e02742aa86650cce1564011855b07f6155c0fb8f948047199c0fb80228ab707dc815455983e207dc7de409d8aaa153c333809d077e46c41fd80d920e9155e211844700b21a4431881bb042e1c0caf745558cce07dc80b91f90a9e0e9c8e583fb01b242322a9c1f502ad153e333854f0aa647e41d881f7202d154e2a7866707520f142a8c1f71ff9153e333921b23da0efc0fb900a8a9b1cd439b829c8a930cac0c0453f8a8643f21d2c3a523260e648ba43a5874a0e8429f45378a6e460211dd167247a08ec85b45399b46066c607447d88fa385229bd16f07a645fa18fc31f03ba14da18fc53907520c7c8d445398a7246da2a2d0e721be0e8487e45438a860e641e990e88a8743841de90da8a830e84891453fa2e60ef48b7453d87420e64921453b877a475229cc39923c914de0f483bd07a6469229ac1c7008207ea298c333053914be0ce92a4834f12d42834105820a069c0ee83c72391148ea9f85888a2f096c366451588be4cea288c2890a22145490b83bd23d114560ee83ab23e9144691e91ff075248820f4c1e9236a469c1d591c283d307a48f183a1242507a61cb83c723e1007e0f4801e806b00d400f446f88de007a0eac1d5003d11ce239801e81e703cc00f41fd83fa007a285d2d3003d1426994801e85e30bc400f407180e2007a1fec3fd003d05960b2801e87cb0f9400f43dd87ba007a20ac415003d0d561aa801e8a0f4c6400f44098812007a0f0c1e1003d0a8e151801e8a073a5400f4435886a007a101c203003d077e0ef801e85830b0400f4501a5aa007a190c321003d0b7e16f801e866f0cdc00f406780ce007a0c7c18f003d0806100801e852b0a5400f42ab8556007a16dc2db003d08d611a801e84d309a400f44fba96e007a133c267003d06660cc801e821b043400f417382e6007a102c205003d07fe0ff801e826f04dc00f41418282007a054c0a9003d076e0ed801e89f3176400f44f391ce007a278c619003d0cd619a801e88c3118400f44ef8c56007a0e7c1cf003d13ae495801e835f06bc00f44e590e6007a271c5d7003d1386424801e89bf1bcc00f44dd91ee007a268c743003d0d7e1af801e803b007400f4027804e007a0d9c1b3003d133e33f801e899324ec00f44018802007a0dcc1b9003d0ed61da801e802f005c00f44b38966007a263c545003d13167bd801e88ff11fc00f44c39176007a260d507003d12e6ae4801e896f570400f44adab12007a255d525003d12a6a90801e894b545c00f44a3a58e007a250d4b1003d127ea59801e893b509c00f449b90c2007a24cd4fb003d125ea29801e892b528400f4491a9aa007a246d3df003d121e889801e890b23bc00f4483a80a007a23dd3e9003d11c6582801e88db4fdc00f446ba78a007a234c89b003d117e2e1801e88b3178400f44378bbe007a209c54d003d101e2ac801e880b155c00f43f98aaa007a1f7c553003d0f462d0801e86d3157400f433f903a007a199c817003d0cae2e2801e8633204c00f430b8b8e007a184c823003d0c16410801e85ef206c00f42e98942007a161c49d003d0a762fa801e851f17cc00f428d8be2007a141c5ef003d09e62f5801e846717a400f422b8bce007a114c5e5003d084e2f1801e837f169c00f41a38b4a007a0cec5a3003d046640181188317007c5be85c5030106261758b3483030d641a2417192e6007a096c12d02e2402c1e3901e82e30f541e49224825b474c7f682ad237d03de1d583c1201502ee72787851acd02c6058803b003e1ec42c0857b001a17c43d985870b0a11cc03788268163007c2c085870b0a15ec00685f108e601bc0e7801f0b0215ec2f887b10f66209c12d82550f661be405e926505123a2a055c195022d003600f812d060a17ac13087b10f6602c400680bb000203dc1b781f32a0e07d42c0825504b608ac3f9961f110602acabc832a825b02c400680bb0f6604b400087b1279610ba096c0f70162003405d812d02de007c3d885590eee00040b68e711cbe0d844b6412d803e17ac1828b0681ef007c058800d017617ac182812d01ee2c1c17740f7803e04b42bd85eb296e03dc058800d01761284130825d003e1ec400087b305da15643bb80bd13a63a3c743896d07820d840b794211dfd04b600f80b1001a02ec00087b10f6604b409384a1245904b6058800d017601f207bc01f0162003405d85eb060a1cdc11982ee8177007c3d8855d080e155c24e8777024e04b405d81531d860654074c33f030102ee3d887771ce2396407b8180801b007c2f58305001a0fbc037840507f253fc13987b10f66) (ReplayFast.packedGroup 6 0xd2a010c279205208a400c8ff700f6033409c802105d21c94093958109f61424130822f05d60edc0b84021819a406c00c813900f609e411484371cd6129c21c879d0b1203440108b7481a308a421b8e6b0032033409c84a7087216243ce901b04f23fdc27d822f05d63854010c0210661033603d8279205208a421b80191fee1cdc0fa8fdb06c202e427d80d3062606f4117805920460bac3eb8e1a817302e4209811f062648b40de84a3020502e61178149031101ee03d901b03ea02e403d901b04f210dc39b90291fb60d8481180d3062601643eb87f101ea36aa05cc07b02ea406a03dc279205208a400c8ff70cf604e403d83b701720ba413095810a120334209822f019f0bac0b840cd845210dc1ce839b0022182430386df0842011205cc27900f60cc400c867b0272054411484371cd63fdc253844908721e742c4802f1f56121c19080f905d608ba03dc0190cf604e41148279086e39ac39284a708721e740108588805f014c07592912ca9008645a80ef00f5006600c838300425cd41e640218cd2008439a811e80435c0422f8669053e4c0c0678021051a143c147811f0042003c022825d269d00860df819d0171006601780190042034406680d52e6a067491d83c5034a487a06ac0cd005e006401097012606003ca8d840908721212066c019239e19a4017821b0032473c334829f2152034406a91b8805f0064010802f2816473a017c33b08be033416f8011001e4bcc017860507364cec19b40219ec63c7c31e802081a300647f3901b0c7a19a406895a5073d0346334863d1cd65c04981829f001e3e5c3c884090872110480280d11f21006600c8fe71cd65cd480881dd200a052c81282230c8e0de41cf8011001e0cec017851482975cd480881dd200a39ac0a580590a4a0a0c3399495019a4bcc00782de8507067421c847682975cd480881dd200a39ac39f814b044706740d2c4390a4250820a5ce6b075a3eec48e84bf034a3eac19d845f0199006600c8282819b052c4184019855a0cf4b9a921500320cec1d78449217203348444019867a0ab4b9a92151eae117c11183d1096a162421c8019073e0044007802e8447247422f8f5704450a4e1fc8407095a4be430283fe850719ecb9a8394827304e48e78fe7078246aa09cc13907aa0e847fb407780864eec03b941284fb09f41d583c721b509f6874839721c109c62328fa484b310448fc4241882e0e841e08fec81ef03dc7fe82ad23d908961128ffd077a407a112c3bf067a480a111c19d08724c4210dc2e9023d085e8f09211074e40c2100c40b083a0f241d891b083b70f041d58fa4835348141568ffe82f70bac5b04123824641e20b8c3851b1105661e8819d1eed04e68fe83a7203501ee03d92b482071814308851f02c2042a07fc669023d00c6018920523660f547ff409d8626042a02bc58500ad01ee26f81db23b100d601a803180620e841e08fee80af13548234047858e03fa022c4730b120a34006c2ff001900c681083a723a900b60169735006200b49d8872f0192448413c81ed0c724af4a3a811f081608444ce87b90f8a0b2c39f81ed03e207d403d8139013a09f431a829280631cbc01883050a2d00c6397802d04f200c41fc840702da4cd4064804703da18e495e811f081601144ce4047880e4cd40b683f92dae0fd4293899d025a011625481ce80630114093872f005a09e4064804728760144025813903525cd40f68639257a040ca3a811f0816016c10880310c9e267425487c50596093c31a873f013a05c442f890f0daa1b849bd8c12808f0114093800f0e5e00b422c822b04f21fe4000804702b2015c0bd81ed08c6146c0aa82d282f71fe4000802d04561164008933509a6148a0acd51f12e21b3202bc00f262e056402b93350c86134c20985890f1e05ec34b83530d961b1c111866282b3003c009820103da5b5c28d968d168605ec1a98224808f1cbc0228127005a09e40819475023e2674254802d0e5e032413c8311049e0742022c1f7005a5cd40228975024e1cbc016827903e6032410b815902aa011a10bd0f102aa46220e7c005027a0ad20dcc04721e1041624382fd0e0d027617c96ff027100b6397802d023e129c4ce81a308d500b6397809d0fba073c0dc80c9020a085c06b806b289e00b210bc72f094d02760e7872f094e02720e7c72f020a129c08841b98e5e04142538111027e0df2082c975037204141b684a7039d07a680b9241078247e20e7c975020a4cd41e8848d05b6110a082c72d0e4e04120dcd43b12ea055a0dacc17033636aa0b9c3a50a6d05c60ca81a11739041613280d7013a4cd2023d0e507424372016c08d020a00b40238045010a04e40938171243643bc8da873f099606920b8c25912de0f4c8df821b21b9048e83583ab210d025604a811e82230c7c0f4409d890a0cec1be402380461534332866702220274aef8123104e1312091c4cd0c4606e40b841118a9a19943078605279a044419582d4822313141a983b5104d02760df81732ba6048c088929109c605cc0df81112ba6048c94883e92a3615340fb802302e213f422f8283039e112c04e4171a62628440d08270813b153404a86670c1605c425d852b294e0fa42598262812b15343328667012a027410b84a7033a06d42644217813a02542a6829d0cca199c0dad5df104d)))) (q (q (ReplayFast.packedGroup 6 0x12cc1dc849b01520d4c02581b3015e097439940af80e206fc0578a0e80cf1b3c033408d84c2002417493cb024d006eb8a808d00360b02038c2ff016101be37c824909650076294868d04ba1c8c26782bd00de0ccc39d80d907de03cc05c810304c21ba4195801d00124c4cb74888300e2126425480eb040e04ac19c8415019e0f8410e820f02aa0d749329037084a40fa05cc0b902ea01bc0a040b98666088411680d907de1ecc391835b01721d820bac499017905060df849e82472f1404f8c3a8207036408182b90245040e1f780eb801231c41af40d980de14c2067c1c7139a14d2013d07320860ca481c40098012022c00483dd027e04f43d0806f06160da4272814106aa1cd40268369039e0e044a4801181b24eb47ca4009827e009c05b8011001200341148437080e04fc174836300221c94130800904f204fc00282e9019e02f412980eb027a0edc6c48dab1a66031464a40cf80221c941308027001209e409f800505d2033c4bd926504a603ae0cd813d076e2fd460b8bc5018a2e9a067c0110e4a09840048279027e001409e83b70f420ad406740278012009c00882e904c205b407540278e6e0042004c0110e6e04fca108011130604f409f87a102ea040c00882e902b2009c0044159882209648d883d32405040e09f8011027a09844c187a1039e040a096c2610c15048e19984b6820708940f4407f8a7a07c2008c011027e5082008c07f00220674235407f80fe04fc002825d24c901fe008815900fe07dc091842b07520774836407f80fe040c83483bf1f19040e1e283a91f1501fe83c906b07623e3a035c19d08ae1cbc1474011827a04fc0358005002205b419987a106121cd415a80f6802304fc00887a100d6101c0a8830b051e09840d1819d0c1604b400487ef04060de4009807f01ee040c0bd412d827e01ac0b6822e802301ac203816d06be0edc24c80110e3e0fc2035c13f2e02070c09f806b052604b20e1c13f25f105ee1fb817b07820eac804417b9ff60ab48f541598436101c0ac963302f604fc0e1849904460984117c1cf027a1e84100422382da086a0e1c15903ee086c0ac813f000a02f412f8151040605ec1118091027a4c4c0e14223827e001409e835f03871e8415a81c282f7056409f970082b3086c0ac829302f6056409f812d84c2001409e884f0f420ad4096417b82b2086c09f82b682b3086c203813f044605640278791093e09340b6817a844705b40f6421b84361534088815908d5086e09f800504ba5a6497c41f18a76473206ec3db077a0f6206cc0dd01b2402a075c3f906d2101c0d1833f117e07c425481ed039e03aa0f8c3692e6a0cfc1b48407034622fc1fc87310e4a4b44284850b08d255440e794a503b7090419341c386d21cdc10040cfa13a033c83a40eb86d20fe414980ea837309846c441a9860a0a720d2c1a5092611f20d2cdf50912376a0c5c3512309054e175834680bb01740a9815505cd04ce0aa81328313060c0df9291097a113a0c1c04f00a6121a0b8c43900890176b9a805d02be3ea47d083a11f4504561e881150ced01ee03d817122fa0ab48c0417187820ec48c440a3837e028c2798171090d055e138815721d20ec4878417b81ee05d613081ce82e3013c22087910c12060a0abc27103b60ab487240f781ee489480f83b12405052e12184b282732834989413384fa06e2094d73503d9049603082cb0402040e3dd80ba81f3129cb04843481d75c04a4a812c81b704947e840d582924f22066c2eb17e903061e783cb1c2902e619582ce80ff02e40d4807f0762408205cd22723de0f04806407f875606a203dcfd51fa60eac7ec405986160a3a00cc27500320e5c1e39180803345d41d5916e8027004c02c801904ee01fca8d804f00f608c41d880db20dd01fe009807b00fe0ec41df9215080e01f41e8841302f608ba03fc07b0032004c06f91e680f7004c802807b003209dc02c8ff707521174735807f009e546c060830b089d01fe009823c80f70064009827700b24abc027823c80b3004c00c80591fee40141d5901a80b3016415683b123f9016690f83c123cd004e00c807b00b20fac09c807f0172004c09340b9889202e406c906e81730f0406c908e805f003411484371456014c27384490872070c0228609005e03ac1fc84bc80ff08a421b815102a601fc51584e7089210e40178044802708a421b83f9080e0e6c1ce86090c0e00440098421097a011203fd101078243aa02cc737003203541bb822901720fe413c840700f606f408f80d309be18443028059039e0584172825b01ea09546af81f101f25c3403f81d5098102e606a801906ee09e41f18229086e01ec39b807d024e2dd406687d5100602e406c906f087a48b4006827908f2142c1fe898081f3475c1d3920681ab006403d80d907f641bc1df9089086e08a4995903f02a6080c1748439023e011430886de80f701ec00c802103ea0faa066c31316f901ee07c90231fb6033400c802107d60ddc06a82e9020601ec0c5812880f73f6c066802100320ddc1f580d505d2040c5ba80f920460fec73586d9029601ec099821316c61fec814414b9f223eac24392a882532dd44d7830b06b604a2081c01900420ddc1f58e6b02ee0c2c03d40f9803200841f5916906ed03561a5815681a305244fa40cd8042058c808407b848a) (ReplayFast.packedGroup 6 0x547c0d1836900120004177816d080e0fe40e5813d07be5cd415a87a103b5004600b803506d2002408f861103460104203801102c222d403b84a6802f004401a81a300b100461b4800900020fe401a8017039e101c1b4800904f2016c069963302da004202dc00906d200d400b80ff01a600041fc816d039e080200bc319002d00d61b48001001200d44138061006a0da4203800902da05bc0008827027a016c08981fb2626090cb23405b80120da401a8001104e016c030c1bd01a6577a02dc369006a09e40b68128806b00240308369094e018421b822906d2101c01a843900b601cc09e814b008a56d4978405b880e0da401a811300b605bc0b681fa806b016c03084370452027c0b683690002002401a810b027a0d6c1a7405b80c200041fc8437013e05b41b484070012047c0698041002e0274308805b039e085a02dc4370452016a030c061033a0162030c09f02da0da420380010012018c00b87eb02160182031c09f02de05ac0b68369080e07b40ab82f100c5027e1b4973480c701ec3bb80e502f5016e1c78170802f034c0de84de8003095400b8369080e04fc004813d09820d3409d813502da099c04f87f904f208ac000806301921be444183af073a016a031c30b2c22162445a80630c12184408f88830f2207b204fc009002e101c1b48255069a1304185818f05ca0dbc12d82ff013e0674b088589110622d430482270f22075204fc18f002e101c1a6950d0eee002412a825b027e0da409e816d04ce246c05b81510d9a004c04f83f50406129c092409f80120d34172825b031e005c203836902da1b34009803b022e543405280bd01921ddc0b584a708ce22940bf827f210101e6932909280b70a2402d4077886e10ec0224075a40247441d3901c802f04fc00b8075053a1ad40d48137000a01e4004813d098201bc235891b02ce030c0ce8077034a027c91890f9210605fc04b409f8ff20d0c22880bb013e41fc070828910a2094493886b12aed027e05080b0812f0bcc60b4075831e005c045813f00e202e40ce80750c120c2c260834d0a06025c1b5830d05ae00dc13582552c2101d600b80cf017201c403a813d013e01243c88439006e067418584c1069a140c2c4809706d6072204fc017027e4a34213804306160d3427c961e80eb02e409f80b700ea027c09e87a0813f096c2608097027a0c2c09f8075000a035c63d809f182d035e00b8167019e04fc946819d00e20014146836706d60c34091878502b201243c88439006e4cec34e84f4819f07dc00b40b98012129a03ac01700120a8c0ce808b094d005e1728017027e001405c800902ee039ca1082650066129c21c941b00a6067403a80cf02620c941ab970d042609aa067c0b9027e005ca10803302ee136c0048265094e014c03a807101ce07ec039830b036101d63258113006e491200bc13f000a02e403a8265006601c416180cf06da0d9c1b58213046626840bb805301ce035c09880530982076400b40d7827e00dc51783a3052e181c13582c90981033e05c807504ca0b0c01980cf006e0b84a868a2f13420c02067c13d09820d3425c8135012e033c12a8882819f02e403a8265058601c4019813f000a0e8c098860902ee5b141c4407585ca01d204bc097047e250203ac075027e2ba400280b902ee039c1a684b92a1a04c402881fa80eb01d40ce82c308d501d609f836d00ea4b8c307861102ee039c1b583670172033c06b8071042608cc09e84c10592162425e8037021e4254b2840cf827e0db403a92e30c0a05dc1f3805308f611aa05cc255019e15dc2be828d06d60d9c26e82a30b0a04fc00486f9098257b427f8097012a0c34268874f0171033e09e80d9012a033c18584ea819f04fc00280df0cf6002412d8255017a03ac18283670d9a033c0388233042659cc260409580120252075c25505ca05dc073813f000a13041a684b90321037e09e813f00121e8412a826681b319a409f87de819f1ad420087f900220d0c05d86b108a2042406f823c819b30543fd8c168173096c14c86cd041902c66a387851bf100dea2a803681370bac2de86b305b900de25c87f9000202c401b80b905c6026c1098439267607bcb1f409b880e033405c8009027e4a3404d83d1091a128412a86f90a21033601b80b1080e5ad4104844705b5026e20382e303ee4a2a01bc0b903ee02e4090840705c601a40d380b1251a0f44283857d051a026c27b876f022a108c25f84ab04e600240b980850056023c0678827055e0d6cb0f8263084e08440e080370a7e150c0664037806e05fc5a284d9014d033606c83d9019a469a06cd2570a81033e05c8121080e01a408a80850056069c058928d07a2141c2be828d0ff20b6c23a809b094a101c09084f70ede069c1e884ab001204f4260891b04b606ac0ac80f50d420d0c05d826d02861b5c63d40b9880e0484171817681630024253800907a2101c24a802d2d6a048424682db05c21dc42838049251502be0dc800916c202bc025819709c22fd2057c00906122d840d08d88815306840ca8bcc8137182c26e80b6807300ec13c83e500962dd40d0804b1b4500be0df802f0306026c4b88187007211c2046c4a7009702340d9808d0096095c054404b809602bc12b8882815f012c004808d00e20c2c0df806d07d20414187404b801202340df830b05d2)) (q (ReplayFast.packedGroup 6 0x1c6492872b174d01be0ce8d7c80c70c2c17b83d1046a0234250405b8012018c02d806e80170024031806f2e02002a037c009061601bc0194063861600249468063000501be229835904c5018e0c0800904c5016e02d82628033002400c404f86160d6c00882b32bda007c21982f5029a0514102802b1382079402781830586018c20d846d039a0aaa010c30b001210043cc82950f660d240ce82a309420b0c17d83450042000a035c40105ee1ecc000819d0a0612849a5851d03c20b0c010805b000501a61e782eb088a143200ec179003901960e0809280c70b0c0444061880a25da02ec01124b9016e267854880a30044086404f85860dea025c2f71761011e0008d7c808b1d1c14d403f802211aa01ec011099100e6038847e804b067422d401d81fa02d2004c261001200f459e93cb007a0c2c02581bf051e1fe400e8dab007236a401f8d7d008a009464a404588c23624b118c48807f0c2c02581bf051e1fe400e8dab24ce362462494c304ae325201ec0390012068409393c90932499c5be842f015e2c2ca6182571635007602580090666007414e898f03fd00e6185804b03460cfc1474031850206545ff8031032a00e400b8c0f029a1aa40594039806218840a680b68063165c07d831d032a2f14041825b015500be0bc84b112fa0c6a016c18f279500ae0088562804b22f40574023809e221a00cc3ef0031008621c8229086e00443ce83730089006e000814880330044033803b0a3600842708019131e006c01c802f02162df401881bd11960192010c03b05de004403382790042209c960955b037e1bb428940218826117c008835b068a146c0cc81ed0146051c997401b807605340a8806708be138400c898f005e042c00d97350061006e27084a70076042c0a8806701fe06f403281d1047207d4023401985221382007c1f917a9002e026806709e201340198023023d001e224849d090e0cbc21881d6800b4dbc323858926760e3a001c019006607cc0b986cf0042003c00d860b003200cc02580050a7e000c8f891c307260e4402d83d704f64e7442f886310ca1bec426885903ce459c00593b512220964150806904de02140039087026a08dc01580912626510c11d400ba3e24fe48b3400380320014019800303de0f5a001c019000a14fc01e827b001e006c010860b0786002c1cc80330096079c8a69369054209bc00181b7042207f413140038032006c01080050a7e182c1e1827b10ca2164990800303360b42005c04b2352016c1eb8637273a219c45c938f091d00160108019006600142a183d3077a002c0f791168017003c00d860b07860064019804b26da09ec01e815d10ca0a8442c810701c601a41378b45083e010c0fe802b04c602b425340058042006c00c8033001e00b401291a700ba448c9b6827b10be218c432930b0df6213442c9321123201a403091570cae014400391fb083e5964002958f018e003c1198213059a152c15082a523ea096433693e10fc61ebc3d3864d0c2e017a003c03f009605fc5a2810106e2001c00581d3014e08dc99340618032079c019405d8032016e0f78032804b0e8400c802d0042003c00d860b0066012c0f781e7223600948a5936d007a0a84152885f10c6096437d884d27f208dc137808500a201fc02d82850fc6510a02dc0190066003c137804b0036098c108806902b6129c9f9808f0846109c06e80a680a30d841c34021803200cc0f9802102e500b686f83a121cd00961d086550726446c8a58d691221006e00c8033000205240f98173003600860b181550a89006e00c86cf0065006600c800f0022095400684370452012c00d836505b21d34b0884a68037003c00881490036096c0068279086e158c025802d00ba13a426b84c3004a01440af805b00421c2401c819280b7012c21d86cc80a3091c1ea80da804b01447ec8025048d014603a80610292057c7fa82eb00b601449a4966680b75c341bf8fb8805b003c12a8437089a4ec41a99696803709e401881f3031a062c0aa86cf00c5006600782790c16006401881f3003600b402d4063a1c60e84881405b802209e4025806f00b62dd45be81530431016e0c582eb015100b6007827900620044033401b8036003a00cc0110ac6003c00c801b84f2012c07c9312803309e4025810b213600449e6400f83da00640888011001e006a00cc1110022158c0f6965900e6520c0168019024e05245ba84570d0a1f1400a948c803307b40998018805b07b403580730612016c088801103da049c016811d00ce266c10e8063085a10a48d2401983e60062039c1110022158c1e8805880d700240358043003501ae02585010afe01aa031d06920da0f1c830405b80b604b2030c60b098602da02dc2eb015d015e0ca8bfe808314cc714403584ca0fbc03d4017802e00040938195002e00ec5f3401785da00d400b812701e6087200bc017009600d40008127065a012c6fa803509e237e43fd8df6806b37d418b8d7c802f1fe414e8011806a05b41b483f90002004400b82790632073c09e87a12e6a03da00bc0350346016401a8369080e0fe400b8041086e068c31495ab0872015c284404187f2101c1b48035002e04f402d97350081016e0d180ef0f4257c4b55807708de0a1c1db4041802200041fc816d06d256e40e781da802f10dc008816b006a) (q (ReplayFast.packedGroup 6 0xc02181f71ff206540234007801200140088007019a002c00084fd032a006a003c00b000213f400d8009032a001a008c00b000a005c007800109fa006c00484010efe00440318015000e004c0208179025d004600287f90016007436984010efe005c000800f0b7a13f400d80090982018c061851911aa20ec94d8056801f000427e800b003600240ca8bf4801b0084035400b800a002c013835b0ff20edc00084fd001e00fc01e849b033a0034011400f80124f2a006c00500160024007800d03360042006c00500161fe401395b90012000427e800d004a5aac09e93cc801b0004005804f0b7a0014004800f002e02843fc8027076e56e427e800d2be2082c01b819b279a36a425c87ab005e00d2006c00500160024007813d0495002e0d18009000a1fe40244009800213f400287f9037e00ec27084c5001a0024013909f29ea547c9608045057e002a004c0050ff200ec1db801f00464c4a000c005006202dc00c8001001200cc0ca803b182a305c3fd8006801300143fc84f10776000400287f900d6012c24b8009024d006601880b7000a1fe40268019001d013e002838d1b11013601880b702fa04fc9e64031831e00c43054049807a4f32018c0050ff2068c01e93cd003300642624009835a0024018400f8012003a020c0090081011e0048096808700240de403f8012034201bc009033d00d6004848a80670024916402986161e72013c0090215009600495e480470024b67401d86161fd200ac0091c91004e0048e28802300246d1400b86161622003c009181d0016004830b00da001400893cd001636246d18b3d189200546d587b3262610cc0cc80c31b5233ac8c396230d561b4c1538d7d2bbe01cc9a5887f01a601f40338013042a089c00e82c70f4600d47ec800701b500760a682050306000a00ac00900da00140058c491b46362400893cd2986325427784b31b52030c48f400b801201b400893cd000a06845858b7516c212240058b7d298653b458d84ef16f5002e004830b002206840938b6116ea0014585806d279a1ecc9898433033200540618b7b165624cc8c3811b0da62cb4181814d028a013c0c484c7001500461858009000a01b4008804d027a00740cd8c0f17ea2e5401181b5262604fc24880c3182a461cb1186ab0da6014c5f395df09f2134492f95f100b61b24024801280470024026813d181e0464a6181c5174e01445da401d80120c2c09e804d002201b46c48da31a66007402a81b509a21b642e096c712b6257409f883b107a182c15a8068803b0024185806d1b463624244804d17aa00146248011262604fc2488135018627046d4872b230e1aac6be86d302121344aef867b007e000a002c009061601b403a87b305ea0d6c989801f066a030c9e68011027a04fc30589c1004600a401986d304920ecc0658883011e02640218a351b12368c5ea8d331b52325424485bd0b3e0c8c39592751afa01bc35086a30d4e134429780250f2200141758185095e136c01b88d311aa026c0788ceb24e2224c41d87870f06087c2a38505121e0074013885f03764332021c009061600440cd8315181e2fd45e28c15058a2f9c26880030f22061401b88db06ea2ed2019c30b005201d4036801f279a04fc4e08135027a4c4c061835b066a1eccaef877f2be200cc001803f00ba00dc3948791250203bc21f8e3e807f002418580c10efe4f3409f860b0f6636246d18bd51b521cac6be806f007e10e4002828b095e540404d81af09f20a9a019c30b001201b403a801f279a04f409f95df2be21dfc1ad87cb0052270400883350f6613ac29c8077008613e40458033074600dc02e8d89008e01c46d4405d83362f140b48bb480a70a9c0cd82a880870c2c008808700c2103407782330b1100a6185800900ea01b400f93cd004604fc4e0860b026a04f4008931301860d6c19a82f50cf60254b2d84eb0a7201dc02186d32bbe1f2c92f95f12612017c0fa86c700ca0f44119805d0262014c0144043801206949e6870f12524b64021819b1b125bac023404397ea5bac5f34023861604fc4e08135027a0044989835b05ea1eccb0f802328a24d8c27c95df0086497caf883ed006501de989813924be0b2203ac30b001201b403b8081279a0044134813d036a015416180791b1234cc1278075192901e6185800900da01dc04093cd002209a402a82c3027a06d40cd8bf5178a093c5d38075818a0ac202ac30b001201b49e6801104d211d409e81b50a72015425980c300ea066c1a08bf5012e52445f340759b12011c4ef8d3280ab4f3402a819b1b1201d4023407783424f2c6c48dab24ce11846be8075917a3252036c0090982030c0c7803b000201b45b080d516ea2dec093814d00d62df448f825b161501b6004818f00760654036807500420bdc031889f00fd01d6004803b032a2fd40c78c15181e1304061807680db0024185818f032a01ec05b803b181e2fd424484c101862f140368075012e305c228857108320c1c04d8be70a5a1342036c00900021304036814f01da00ec0ca81e1031e1ecc17b806b0096078c0b28063017e03a405586cd00f101ee004818f0076305426080c3029a01ec17b806b0096125c03fc031176901ee0048bf5181e01de04b918704b62e5203ac009181e2fd460b89ef178901ce185804d167a077c24189db03d5) (ReplayFast.packedGroup 1 0x109fa0024005801b005a000c003800d0015000e003819d001e000427e800b0036002400287f90a0600e402c82c30fe601f401582eb0052)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35974 : (runProg 6 (evenMask 217) (s35974,get4 s35974 0) p35974).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H4_R1.H2 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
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
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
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
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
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
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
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
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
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
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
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
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1480 := (m.upC 28 0 [20, 12] (by decide))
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
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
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
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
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
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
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
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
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
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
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
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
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
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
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
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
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
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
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
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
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
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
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
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2851 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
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
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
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
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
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
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3022 := (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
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
  have Z3105 := (m.sepC 60 (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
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
  have Z3286 := (m.lowC 63 0 [62, 61, 59, 55, 31] (by decide))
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
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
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
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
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
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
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
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3889 := (m.bitC 63 2 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4091 := (m.poolC true [11, 38] [32] 0 0 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4111 := (m.poolC true [11, 59] [32] 0 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4359 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4395 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4411 := (m.poolC true [22, 59] [32] 0 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4439 := (m.poolC true [25, 38] [32] 0 0 (by decide))
  have Z4440 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4459 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4475 := (m.poolC true [26, 35] [32] 0 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4503 := (m.poolC true [26, 59] [32] 0 0 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4541 := (m.poolC true [31, 59] [16] 0 0 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4611 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4612 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4630 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4631 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4635 := (m.poolC true [38, 55] [32] 0 0 (by decide))
  have Z4636 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4639 := (m.poolC true [38, 59] [32] 0 0 (by decide))
  have Z4640 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4648 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4664 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4684 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4699 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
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
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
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
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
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
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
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
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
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
  have Z5835 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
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
  have Z5938 := (m.poolC false [54] [12, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6017 := (m.poolC false [3, 57] [12] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6089 := (m.poolC false [5, 57] [12] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [6, 9] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6193 := (m.poolC false [9, 33] [12] 0 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6369 := (m.poolC false [17, 39] [12] 0 0 (by decide))
  have Z6371 := (m.poolC false [17, 39] [60] 0 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6381 := (m.poolC false [17, 53] [12] 0 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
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
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6533 := (m.poolC false [33, 34] [12] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6537 := (m.poolC false [33, 39] [12] 0 0 (by decide))
  have Z6539 := (m.poolC false [33, 39] [60] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6557 := (m.poolC false [33, 57] [12] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6561 := (m.poolC false [33, 58] [12] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6589 := (m.poolC false [34, 57] [12] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6601 := (m.poolC false [39, 43] [12] 0 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6613 := (m.poolC false [39, 54] [12] 0 0 (by decide))
  have Z6615 := (m.poolC false [39, 54] [60] 0 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6617 := (m.poolC false [39, 57] [12] 0 0 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6641 := (m.poolC false [43, 57] [12] 0 0 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6677 := (m.poolC false [53, 57] [12] 0 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6681 := (m.poolC false [53, 58] [12] 0 0 (by decide))
  have Z6683 := (m.poolC false [53, 58] [60] 0 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6709 := (m.poolC false [58, 63] [12] 0 0 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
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
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 58] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 54, 58] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 58, 63] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 63] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 58] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 63] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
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
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 54, 58] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 57, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  intro h8 h16 h60 h72 h75 h79 h80 h84 h88 h103 h124
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u11 := (R u75 Z512 75)
  have u20 := (R u84 Z989 84)
  have u24 := (R u88 Z1201 88)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u77 := (R u109 (R u93 (R u79 Z660 79) 93) 109)
  have good : Claims4 f s35974 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3272,Z6856,(R u1 Z3 1)⟩,⟨(R u29 Z1057 29),(R (R Z4458 u60 60) u124 124),Z7784,(R u29 Z1057 29)⟩,⟨Z1859,Z5176,Z1859,Z1859⟩,⟨(R u49 Z2497 49),(R (R (R Z5820 u60 60) u103 103) u124 124),(R u49 Z2497 49),(R u49 Z2497 49)⟩⟩,⟨⟨(R u84 Z175 84),Z3538,Z7013,(R u84 Z175 84)⟩,⟨Z1327,Z4620,Z1327,Z1327⟩,⟨Z2036,Z5516,Z2036,Z2036⟩,⟨(R (R Z2652 u20 20) u60 60),Z6064,(R (R Z2652 u20 20) u60 60),(R (R Z2652 u20 20) u60 60)⟩⟩,⟨⟨Z480,Z3758,Z7278,Z480⟩,⟨(R u93 Z1489 93),Z4957,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨Z2203,(R (R Z5622 u60 60) u124 124),Z2203,Z2203⟩,⟨Z2841,Z6504,Z2841,Z2841⟩⟩,⟨⟨Z696,Z4099,Z7699,Z696⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5088,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u109 Z2320 109),Z5724,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3012,Z6704,Z3012,Z3012⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3306,Z6873,(R u65 Z28 65)⟩,⟨(R u88 Z1124 88),(R Z4524 u103 103),Z7804,(R u88 Z1124 88)⟩,⟨(R Z1920 u103 103),(R (R Z5428 u60 60) u124 124),(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R u113 Z2520 113),Z5842,(R u113 Z2520 113),(R u113 Z2520 113)⟩⟩,⟨⟨(R u8 Z262 8),Z3591,Z7094,(R u8 Z262 8)⟩,⟨Z1360,(R (R Z4662 u60 60) u124 124),Z1360,Z1360⟩,⟨Z2070,Z5547,Z2070,Z2070⟩,⟨Z2734,Z6140,Z2734,Z2734⟩⟩,⟨⟨Z501,Z3800,Z7531,Z501⟩,⟨(R u29 Z1509 29),Z4980,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u75 Z2230 75),Z5646,(R u75 Z2230 75),(R u75 Z2230 75)⟩,⟨Z2874,Z6556,Z2874,Z2874⟩⟩,⟨⟨(R u16 (R u8 Z794 8) 16),Z4155,Z7726,(R u16 (R u8 Z794 8) 16)⟩,⟨Z1762,(R Z5107 u103 103),Z1762,Z1762⟩,⟨(R u109 Z2356 109),Z5746,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨(R Z3048 u124 124),Z6754,(R Z3048 u124 124),(R Z3048 u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3339,Z6914,(R u1 Z45 1)⟩,⟨(R u88 Z1178 88),Z4548,Z7821,(R u88 Z1178 88)⟩,⟨Z1957,Z5457,Z1957,Z1957⟩,⟨(R u113 Z2553 113),Z5865,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R Z299 u72 72),Z3649,Z7165,(R Z299 u72 72)⟩,⟨Z1413,Z4706,Z1413,Z1413⟩,⟨Z2145,Z5571,Z2145,Z2145⟩,⟨Z2775,Z6220,Z2775,Z2775⟩⟩,⟨⟨(R u75 Z546 75),Z3861,Z7578,(R u75 Z546 75)⟩,⟨(R u29 Z1557 29),Z5011,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨Z2260,Z5670,Z2260,Z2260⟩,⟨(R u49 Z2908 49),Z6604,(R u49 Z2908 49),(R u49 Z2908 49)⟩⟩,⟨⟨(R u84 Z920 84),Z4326,Z7747,(R u84 Z920 84)⟩,⟨Z1820,Z5131,Z1820,Z1820⟩,⟨(R u45 Z2396 45),(R (R Z5776 u60 60) u124 124),(R u45 Z2396 45),(R u45 Z2396 45)⟩,⟨Z3182,Z6807,Z3182,Z3182⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3489,Z6992,(R u1 Z100 1)⟩,⟨(R u88 (R u84 Z1245 84) 88),Z4584,(R u88 (R u84 Z1245 84) 88),(R u88 (R u84 Z1245 84) 88)⟩,⟨Z1984,(R Z5483 u103 103),Z1984,Z1984⟩,⟨(R u49 Z2590 49),Z5992,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R (R u8 Z376 8) u24 24),Z3710,Z7251,(R (R u8 Z376 8) u24 24)⟩,⟨Z1451,Z4732,Z1451,Z1451⟩,⟨Z2174,(R (R Z5595 u60 60) u124 124),Z2174,Z2174⟩,⟨Z2802,Z6392,Z2802,Z2802⟩⟩,⟨⟨(R u16 Z583 16),Z3886,Z7608,(R u16 Z583 16)⟩,⟨(R u16 Z1625 16),(R (R (R Z5033 u60 60) u103 103) u124 124),(R u16 Z1625 16),(R u16 Z1625 16)⟩,⟨(R Z2291 u124 124),Z5701,(R Z2291 u124 124),(R Z2291 u124 124)⟩,⟨(R Z2969 u60 60),Z6652,(R Z2969 u60 60),(R Z2969 u60 60)⟩⟩,⟨⟨Z988,(R Z4392 u103 103),Z7768,Z988⟩,⟨Z1836,Z5159,Z1836,Z1836⟩,⟨Z2467,Z5798,Z2467,Z2467⟩,⟨Z3237,Z6840,Z3237,Z3237⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3279,Z6860,(R u1 Z11 1)⟩,⟨(R u93 Z1082 93),Z4475,Z7789,(R u93 Z1082 93)⟩,⟨Z1863,(R (R Z5184 u60 60) u124 124),Z1863,Z1863⟩,⟨(R u113 Z2508 113),(R (R (R Z5825 u60 60) u103 103) u124 124),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨(R u84 Z183 84),Z3543,Z7017,(R u84 Z183 84)⟩,⟨Z1336,(R Z4631 u103 103),Z1336,Z1336⟩,⟨(R u8 Z2040 8),(R (R Z5529 u60 60) u124 124),(R u8 Z2040 8),(R u8 Z2040 8)⟩,⟨(R u84 Z2667 84),Z6084,(R u84 Z2667 84),(R u84 Z2667 84)⟩⟩,⟨⟨Z485,Z3762,Z7286,Z485⟩,⟨(R u93 Z1495 93),Z4962,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R Z2213 u11 11),(R Z5627 u103 103),(R Z2213 u11 11),(R Z2213 u11 11)⟩,⟨Z2851,Z6520,Z2851,Z2851⟩⟩,⟨⟨(R (R Z720 u77 77) u80 80),(R (R Z4111 u60 60) u124 124),Z7706,(R (R Z720 u77 77) u80 80)⟩,⟨Z1736,Z5093,Z1736,Z1736⟩,⟨(R u109 (R Z2328 u77 77) 109),(R (R (R Z5729 u60 60) u103 103) u124 124),(R u109 (R Z2328 u77 77) 109),(R u109 (R Z2328 u77 77) 109)⟩,⟨(R Z3020 u60 60),Z6720,(R Z3020 u60 60),(R Z3020 u60 60)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z3313 u124 124),Z6877,(R u65 Z32 65)⟩,⟨(R u88 Z1133 88),Z4532,Z7808,(R u88 Z1133 88)⟩,⟨Z1940,Z5438,Z1940,Z1940⟩,⟨(R u49 Z2524 49),(R (R Z5847 u60 60) u124 124),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z281,Z3614,Z7132,Z281⟩,⟨Z1378,Z4671,Z1378,Z1378⟩,⟨(R (R Z2080 u72 72) u103 103),Z5552,(R (R Z2080 u72 72) u103 103),(R (R Z2080 u72 72) u103 103)⟩,⟨Z2748,Z6164,Z2748,Z2748⟩⟩,⟨⟨Z506,Z3826,Z7539,Z506⟩,⟨(R u93 Z1529 93),Z4984,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u75 Z2235 75),(R (R Z5651 u60 60) u124 124),(R u75 Z2235 75),(R u75 Z2235 75)⟩,⟨Z2878,Z6564,Z2878,Z2878⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4167,Z7735,(R u49 (R u1 Z840 1) 49)⟩,⟨Z1773,Z5113,Z1773,Z1773⟩,⟨(R u109 Z2360 109),(R (R Z5750 u60 60) u124 124),(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3105,Z6758,Z3105,Z3105⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3357,Z6954,(R u65 Z65 65)⟩,⟨(R u88 Z1184 88),Z4556,Z7832,(R u88 Z1184 88)⟩,⟨Z1963,(R (R Z5461 u60 60) u124 124),Z1963,Z1963⟩,⟨(R u113 Z2557 113),(R (R Z5869 u60 60) u124 124),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R u79 Z343 79),Z3674,Z7171,(R u79 Z343 79)⟩,⟨Z1425,(R (R Z4712 u60 60) u124 124),Z1425,Z1425⟩,⟨Z2154,Z5577,Z2154,Z2154⟩,⟨Z2782,Z6352,Z2782,Z2782⟩⟩,⟨⟨(R u79 (R u75 Z555 75) 79),Z3874,Z7589,(R u79 (R u75 Z555 75) 79)⟩,⟨(R u93 Z1580 93),(R Z5021 u103 103),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R Z2267 u60 60),Z5678,(R Z2267 u60 60),(R Z2267 u60 60)⟩,⟨(R u113 Z2928 113),Z6615,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z934,(R Z4340 u103 103),Z7751,Z934⟩,⟨Z1824,Z5138,Z1824,Z1824⟩,⟨(R u109 Z2420 109),Z5781,(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3199,Z6813,Z3199,Z3199⟩⟩⟩,⟨⟨⟨(R u75 (R u65 Z116 65) 75),Z3496,Z7001,(R u75 (R u65 Z116 65) 75)⟩,⟨(R u93 Z1281 93),Z4595,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z1998,Z5495,Z1998,Z1998⟩,⟨(R u113 Z2604 113),Z6008,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R u65 Z440 65),Z3721,Z7259,(R u65 Z440 65)⟩,⟨(R u29 Z1468 29),Z4910,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨Z2178,Z5604,Z2178,Z2178⟩,⟨Z2815,Z6412,Z2815,Z2815⟩⟩,⟨⟨(R u75 Z594 75),Z4063,Z7625,(R u75 Z594 75)⟩,⟨(R u88 Z1643 88),Z5040,(R u88 Z1643 88),(R u88 Z1643 88)⟩,⟨(R u45 Z2299 45),(R (R Z5706 u60 60) u124 124),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z2979,Z6668,Z2979,Z2979⟩⟩,⟨⟨(R u88 (R u84 Z1022 84) 88),(R (R Z4411 u60 60) u124 124),Z7772,(R u88 (R u84 Z1022 84) 88)⟩,⟨Z1846,Z5163,Z1846,Z1846⟩,⟨Z2475,Z5803,Z2475,Z2475⟩,⟨Z3245,Z6844,Z3245,Z3245⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3292,Z6864,(R u65 Z20 65)⟩,⟨Z1095,(R (R Z4504 u60 60) u124 124),Z7796,Z1095⟩,⟨Z1867,Z5188,Z1867,Z1867⟩,⟨(R u113 Z2512 113),(R Z5830 u103 103),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3572,Z7027,(R u65 Z221 65)⟩,⟨Z1349,(R (R (R Z4639 u60 60) u103 103) u124 124),Z1349,Z1349⟩,⟨(R u8 Z2045 8),Z5537,(R u8 Z2045 8),(R u8 Z2045 8)⟩,⟨(R u49 Z2682 49),Z6096,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z491,Z3767,Z7492,Z491⟩,⟨(R u29 Z1501 29),Z4968,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨Z2218,(R (R Z5635 u60 60) u124 124),Z2218,Z2218⟩,⟨(R Z2866 u24 24),Z6533,(R Z2866 u24 24),(R Z2866 u24 24)⟩⟩,⟨⟨(R u79 (R u75 Z768 75) 79),Z4120,Z7711,(R u79 (R u75 Z768 75) 79)⟩,⟨Z1751,Z5097,Z1751,Z1751⟩,⟨(R u45 Z2332 45),Z5736,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R Z3024 u60 60),Z6726,(R Z3024 u60 60),(R Z3024 u60 60)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3318,Z6883,(R u1 Z37 1)⟩,⟨Z1139,Z4538,Z7813,Z1139⟩,⟨Z1946,Z5442,Z1946,Z1946⟩,⟨(R u49 Z2529 49),Z5853,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z291,Z3620,Z7148,Z291⟩,⟨(R u75 Z1389 75),Z4687,(R u75 Z1389 75),(R u75 Z1389 75)⟩,⟨(R u45 Z2084 45),(R Z5559 u103 103),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2757,Z6192,Z2757,Z2757⟩⟩,⟨⟨Z510,Z3831,Z7543,Z510⟩,⟨(R u93 Z1533 93),Z5002,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨Z2244,Z5658,Z2244,Z2244⟩,⟨(R u88 Z2882 88),Z6580,(R u88 Z2882 88),(R u88 Z2882 88)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z4178 u60 60) u124 124),Z7739,(R u113 (R u65 Z875 65) 113)⟩,⟨Z1789,Z5122,Z1789,Z1789⟩,⟨(R u109 Z2364 109),Z5759,(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨(R u109 (R u93 Z3141 93) 109),Z6796,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3393,Z6966,(R u65 Z69 65)⟩,⟨(R u88 Z1229 88),Z4568,Z7845,(R u88 Z1229 88)⟩,⟨Z1969,Z5472,Z1969,Z1969⟩,⟨(R u49 Z2576 49),Z5874,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R u8 Z357 8),Z3680,Z7238,(R u8 Z357 8)⟩,⟨(R (R Z1439 u20 20) u60 60),Z4719,(R (R Z1439 u20 20) u60 60),(R (R Z1439 u20 20) u60 60)⟩,⟨Z2159,(R (R Z5581 u60 60) u124 124),Z2159,Z2159⟩,⟨Z2786,Z6369,Z2786,Z2786⟩⟩,⟨⟨Z565,Z3878,Z7594,Z565⟩,⟨(R u93 Z1590 93),Z5025,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨Z2272,(R (R (R Z5684 u60 60) u103 103) u124 124),Z2272,Z2272⟩,⟨Z2942,Z6624,Z2942,Z2942⟩⟩,⟨⟨(R Z958 u20 20),Z4356,Z7756,(R Z958 u20 20)⟩,⟨Z1828,Z5143,Z1828,Z1828⟩,⟨(R u16 Z2442 16),(R (R Z5786 u60 60) u124 124),(R u16 Z2442 16),(R u16 Z2442 16)⟩,⟨Z3208,Z6829,Z3208,Z3208⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3505,Z7005,(R u65 Z127 65)⟩,⟨Z1304,Z4607,Z1304,Z1304⟩,⟨Z2002,Z5501,Z2002,Z2002⟩,⟨(R u113 Z2614 113),Z6020,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u65 Z452 65),Z3729,Z7266,(R u65 Z452 65)⟩,⟨(R u29 Z1474 29),Z4914,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨Z2183,Z5610,Z2183,Z2183⟩,⟨Z2831,Z6428,Z2831,Z2831⟩⟩,⟨⟨Z606,Z4079,Z7689,Z606⟩,⟨Z1659,(R (R Z5048 u60 60) u124 124),Z1659,Z1659⟩,⟨(R u45 Z2306 45),(R (R Z5714 u60 60) u124 124),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z2992,Z6680,Z2992,Z2992⟩⟩,⟨⟨(R u88 (R u84 Z1028 84) 88),Z4430,Z7776,(R u88 (R u84 Z1028 84) 88)⟩,⟨Z1850,(R Z5167 u103 103),Z1850,Z1850⟩,⟨(R Z2484 u80 80),Z5809,(R Z2484 u80 80),(R Z2484 u80 80)⟩,⟨Z3259,Z6848,Z3259,Z3259⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3299,Z6868,(R u65 Z24 65)⟩,⟨(R Z1117 u24 24),Z4519,Z7800,(R Z1117 u24 24)⟩,⟨(R u45 Z1873 45),Z5192,(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨(R u113 Z2516 113),(R (R (R Z5835 u60 60) u103 103) u124 124),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3582,Z7032,(R u65 Z233 65)⟩,⟨Z1356,(R Z4647 u103 103),Z1356,Z1356⟩,⟨(R u8 Z2049 8),Z5541,(R u8 Z2049 8),(R u8 Z2049 8)⟩,⟨(R u113 Z2714 113),Z6120,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z497,Z3794,Z7523,Z497⟩,⟨(R u29 Z1505 29),Z4974,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨Z2223,Z5642,Z2223,Z2223⟩,⟨(R u88 Z2870 88),Z6540,(R u88 Z2870 88),(R u88 Z2870 88)⟩⟩,⟨⟨(R u16 Z790 16),Z4146,Z7721,(R u16 Z790 16)⟩,⟨Z1758,Z5102,Z1758,Z1758⟩,⟨(R u45 Z2336 45),Z5742,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3043,Z6744,Z3043,Z3043⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3331,Z6908,(R u1 Z41 1)⟩,⟨Z1161,(R (R Z4543 u60 60) u124 124),Z7817,Z1161⟩,⟨Z1951,Z5450,Z1951,Z1951⟩,⟨(R u113 Z2549 113),(R (R Z5860 u60 60) u124 124),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R Z295 u72 72),Z3639,Z7153,(R Z295 u72 72)⟩,⟨(R u75 Z1396 75),(R (R Z4698 u60 60) u124 124),(R u75 Z1396 75),(R u75 Z1396 75)⟩,⟨(R u109 Z2116 109),(R Z5564 u103 103),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2769,Z6204,Z2769,Z2769⟩⟩,⟨⟨(R u75 Z542 75),Z3849,Z7558,(R u75 Z542 75)⟩,⟨Z1552,Z5007,Z1552,Z1552⟩,⟨Z2251,Z5666,Z2251,Z2251⟩,⟨(R u88 Z2886 88),Z6592,(R u88 Z2886 88),(R u88 Z2886 88)⟩⟩,⟨⟨(R Z905 u20 20),Z4183,Z7743,(R Z905 u20 20)⟩,⟨Z1815,Z5126,Z1815,Z1815⟩,⟨(R u45 Z2384 45),(R Z5766 u103 103),(R u45 Z2384 45),(R u45 Z2384 45)⟩,⟨Z3158,Z6800,Z3158,Z3158⟩⟩⟩,⟨⟨⟨Z88,Z3417,Z6985,Z88⟩,⟨(R u88 Z1236 88),(R (R Z4579 u60 60) u124 124),(R u88 Z1236 88),(R u88 Z1236 88)⟩,⟨Z1974,(R (R Z5478 u60 60) u124 124),Z1974,Z1974⟩,⟨(R u49 Z2586 49),Z5964,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨(R u16 (R u8 Z364 8) 16),Z3686,Z7243,(R u16 (R u8 Z364 8) 16)⟩,⟨(R u84 Z1444 84),(R (R Z4726 u60 60) u124 124),(R u84 Z1444 84),(R u84 Z1444 84)⟩,⟨Z2170,Z5586,Z2170,Z2170⟩,⟨Z2795,Z6380,Z2795,Z2795⟩⟩,⟨⟨Z579,Z3882,Z7602,Z579⟩,⟨(R u93 Z1594 93),(R Z5029 u103 103),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨Z2281,Z5697,Z2281,Z2281⟩,⟨Z2956,Z6640,Z2956,Z2956⟩⟩,⟨⟨(R u84 Z967 84),Z4364,Z7761,(R u84 Z967 84)⟩,⟨Z1832,Z5147,Z1832,Z1832⟩,⟨(R u16 Z2454 16),(R Z5791 u103 103),(R u16 Z2454 16),(R u16 Z2454 16)⟩,⟨Z3229,Z6833,Z3229,Z3229⟩⟩⟩,⟨⟨⟨Z141,Z3531,Z7009,Z141⟩,⟨Z1316,(R (R Z4612 u60 60) u124 124),Z1316,Z1316⟩,⟨Z2032,(R (R Z5506 u60 60) u124 124),Z2032,Z2032⟩,⟨Z2626,Z6036,Z2626,Z2626⟩⟩,⟨⟨Z472,Z3737,Z7270,Z472⟩,⟨(R u93 Z1484 93),Z4919,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨Z2187,Z5616,Z2187,Z2187⟩,⟨(R Z2837 u103 103),Z6444,(R Z2837 u103 103),(R Z2837 u103 103)⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4088,Z7695,(R u45 (R u29 Z628 29) 45)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5053,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u109 Z2315 109),Z5720,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R Z2996 u124 124),Z6688,(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨(R u84 Z1035 84),Z4444,Z7780,(R u84 Z1035 84)⟩,⟨Z1855,(R Z5171 u103 103),Z1855,Z1855⟩,⟨(R u49 Z2490 49),(R (R Z5815 u60 60) u124 124),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3264,Z6852,Z3264,Z3264⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3273,Z6857,(R u1 Z5 1)⟩,⟨(R u93 Z1070 93),(R (R Z4459 u60 60) u124 124),Z7785,(R u93 Z1070 93)⟩,⟨Z1860,Z5177,Z1860,Z1860⟩,⟨(R u49 Z2505 49),(R Z5821 u103 103),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨(R u84 Z177 84),Z3539,Z7014,(R u84 Z177 84)⟩,⟨Z1329,(R Z4623 u103 103),Z1329,Z1329⟩,⟨(R u8 Z2037 8),(R (R Z5518 u60 60) u124 124),(R u8 Z2037 8),(R u8 Z2037 8)⟩,⟨(R (R Z2653 u20 20) u60 60),Z6068,(R (R Z2653 u20 20) u60 60),(R (R Z2653 u20 20) u60 60)⟩⟩,⟨⟨Z481,Z3759,Z7282,Z481⟩,⟨(R u93 Z1490 93),(R Z4958 u103 103),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨Z2210,Z5623,Z2210,Z2210⟩,⟨Z2842,Z6508,Z2842,Z2842⟩⟩,⟨⟨Z714,Z4102,Z7703,Z714⟩,⟨Z1712,Z5089,Z1712,Z1712⟩,⟨(R u109 Z2322 109),(R Z5725 u103 103),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3015,Z6708,Z3015,Z3015⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3310,Z6874,(R u65 Z29 65)⟩,⟨(R u88 Z1125 88),Z4526,Z7805,(R u88 Z1125 88)⟩,⟨Z1924,Z5432,Z1924,Z1924⟩,⟨(R u113 Z2521 113),Z5843,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R u8 Z263 8),Z3594,Z7106,(R u8 Z263 8)⟩,⟨Z1362,(R (R Z4663 u60 60) u124 124),Z1362,Z1362⟩,⟨Z2073,(R (R Z5548 u60 60) u124 124),Z2073,Z2073⟩,⟨Z2736,Z6144,Z2736,Z2736⟩⟩,⟨⟨Z502,Z3813,Z7532,Z502⟩,⟨(R u29 Z1510 29),Z4981,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u75 Z2231 75),(R (R Z5647 u60 60) u124 124),(R u75 Z2231 75),(R u75 Z2231 75)⟩,⟨(R u88 Z2875 88),Z6557,(R u88 Z2875 88),(R u88 Z2875 88)⟩⟩,⟨⟨(R u16 (R u8 Z795 8) 16),Z4156,Z7732,(R u16 (R u8 Z795 8) 16)⟩,⟨Z1763,Z5108,Z1763,Z1763⟩,⟨(R u109 Z2357 109),(R (R Z5747 u60 60) u124 124),(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨(R Z3049 u124 124),Z6755,(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3341,Z6950,(R u65 Z62 65)⟩,⟨(R u88 Z1180 88),Z4550,Z7822,(R u88 Z1180 88)⟩,⟨Z1960,Z5458,Z1960,Z1960⟩,⟨(R u113 Z2554 113),(R (R Z5866 u60 60) u124 124),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z300,Z3651,Z7166,Z300⟩,⟨Z1414,Z4707,Z1414,Z1414⟩,⟨Z2150,Z5573,Z2150,Z2150⟩,⟨Z2777,Z6224,Z2777,Z2777⟩⟩,⟨⟨(R u75 Z548 75),Z3866,Z7579,(R u75 Z548 75)⟩,⟨(R u29 Z1564 29),(R Z5013 u103 103),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R Z2263 u60 60),Z5671,(R Z2263 u60 60),(R Z2263 u60 60)⟩,⟨Z2916,Z6608,Z2916,Z2916⟩⟩,⟨⟨(R u84 Z922 84),Z4327,Z7748,(R u84 Z922 84)⟩,⟨Z1821,Z5133,Z1821,Z1821⟩,⟨(R u109 Z2409 109),Z5777,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3183,Z6808,Z3183,Z3183⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3491,Z6994,(R u1 Z101 1)⟩,⟨(R u88 (R Z1251 u72 72) 88),Z4587,(R u88 (R Z1251 u72 72) 88),(R u88 (R Z1251 u72 72) 88)⟩,⟨Z1989,Z5489,Z1989,Z1989⟩,⟨(R u49 Z2591 49),Z5996,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z406,Z3716,Z7256,Z406⟩,⟨(R u84 Z1453 84),Z4906,(R u84 Z1453 84),(R u84 Z1453 84)⟩,⟨Z2175,Z5599,Z2175,Z2175⟩,⟨Z2803,Z6396,Z2803,Z2803⟩⟩,⟨⟨(R u16 Z584 16),Z3889,Z7609,(R u16 Z584 16)⟩,⟨(R Z1628 u24 24),(R Z5034 u103 103),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R Z2292 u124 124),(R (R Z5702 u60 60) u124 124),(R Z2292 u124 124),(R Z2292 u124 124)⟩,⟨(R Z2970 u60 60),Z6656,(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨(R u88 (R u84 Z1016 84) 88),Z4395,Z7769,(R u88 (R u84 Z1016 84) 88)⟩,⟨Z1837,Z5160,Z1837,Z1837⟩,⟨Z2469,(R (R Z5799 u60 60) u124 124),Z2469,Z2469⟩,⟨Z3242,Z6841,Z3242,Z3242⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3280,Z6861,(R u1 Z12 1)⟩,⟨(R u93 Z1083 93),Z4494,Z7790,(R u93 Z1083 93)⟩,⟨Z1864,Z5185,Z1864,Z1864⟩,⟨(R u113 Z2509 113),(R Z5827 u103 103),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨(R u84 Z187 84),Z3564,Z7018,(R u84 Z187 84)⟩,⟨Z1341,(R Z4635 u103 103),Z1341,Z1341⟩,⟨Z2042,Z5533,Z2042,Z2042⟩,⟨(R u84 Z2670 84),Z6088,(R u84 Z2670 84),(R u84 Z2670 84)⟩⟩,⟨⟨Z486,Z3763,Z7291,Z486⟩,⟨(R u93 Z1497 93),(R (R Z4963 u60 60) u124 124),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R Z2214 u11 11),(R (R (R Z5629 u60 60) u103 103) u124 124),(R Z2214 u11 11),(R Z2214 u11 11)⟩,⟨Z2852,Z6524,Z2852,Z2852⟩⟩,⟨⟨(R (R Z721 u77 77) u80 80),(R (R Z4112 u60 60) u124 124),Z7707,(R (R Z721 u77 77) u80 80)⟩,⟨Z1737,(R Z5094 u103 103),Z1737,Z1737⟩,⟨Z2329,(R Z5730 u103 103),Z2329,Z2329⟩,⟨(R Z3021 u60 60),Z6722,(R Z3021 u60 60),(R Z3021 u60 60)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3314,Z6879,(R u65 Z34 65)⟩,⟨(R u88 Z1134 88),Z4534,Z7809,(R u88 Z1134 88)⟩,⟨Z1941,Z5439,Z1941,Z1941⟩,⟨(R u49 Z2525 49),(R (R Z5850 u60 60) u124 124),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z282,Z3615,Z7133,Z282⟩,⟨(R Z1381 u11 11),Z4679,(R Z1381 u11 11),(R Z1381 u11 11)⟩,⟨(R (R Z2081 u72 72) u103 103),Z5554,(R (R Z2081 u72 72) u103 103),(R (R Z2081 u72 72) u103 103)⟩,⟨Z2749,Z6168,Z2749,Z2749⟩⟩,⟨⟨Z507,Z3827,Z7540,Z507⟩,⟨(R u93 Z1530 93),(R (R Z4988 u60 60) u124 124),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨Z2236,Z5652,Z2236,Z2236⟩,⟨(R u88 Z2879 88),Z6568,(R u88 Z2879 88),(R u88 Z2879 88)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4172,Z7736,(R u49 (R u1 Z846 1) 49)⟩,⟨Z1774,Z5116,Z1774,Z1774⟩,⟨(R u109 Z2361 109),(R (R Z5751 u60 60) u124 124),(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨(R u45 (R u29 Z3115 29) 45),Z6759,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3359,Z6960,(R u65 Z66 65)⟩,⟨Z1190,(R Z4559 u103 103),Z7835,Z1190⟩,⟨Z1966,Z5462,Z1966,Z1966⟩,⟨(R u113 Z2558 113),(R (R Z5870 u60 60) u124 124),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z3675,Z7172,(R (R Z349 u72 72) u103 103)⟩,⟨(R (R Z1435 u20 20) u60 60),Z4714,(R (R Z1435 u20 20) u60 60),(R (R Z1435 u20 20) u60 60)⟩,⟨Z2156,(R (R Z5578 u60 60) u124 124),Z2156,Z2156⟩,⟨Z2783,Z6360,Z2783,Z2783⟩⟩,⟨⟨(R u79 (R u75 Z556 75) 79),Z3875,Z7590,(R u79 (R u75 Z556 75) 79)⟩,⟨(R u93 Z1581 93),Z5022,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R Z2268 u60 60),(R Z5680 u103 103),(R Z2268 u60 60),(R Z2268 u60 60)⟩,⟨(R u113 Z2933 113),Z6616,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z936,Z4343,Z7752,Z936⟩,⟨Z1825,Z5139,Z1825,Z1825⟩,⟨(R u109 (R u79 Z2421 79) 109),(R (R Z5783 u60 60) u124 124),(R u109 (R u79 Z2421 79) 109),(R u109 (R u79 Z2421 79) 109)⟩,⟨Z3205,Z6815,Z3205,Z3205⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3498,Z7002,(R u65 Z118 65)⟩,⟨(R u93 Z1286 93),Z4596,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z1999,(R (R Z5496 u60 60) u124 124),Z1999,Z1999⟩,⟨(R u113 Z2605 113),Z6012,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u65 Z441 65),Z3722,Z7260,(R u65 Z441 65)⟩,⟨(R u29 Z1470 29),Z4911,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨Z2179,(R (R Z5605 u60 60) u124 124),Z2179,Z2179⟩,⟨Z2818,Z6416,Z2818,Z2818⟩⟩,⟨⟨(R u75 Z595 75),Z4070,Z7626,(R u75 Z595 75)⟩,⟨(R u88 Z1647 88),(R (R Z5044 u60 60) u124 124),(R u88 Z1647 88),(R u88 Z1647 88)⟩,⟨(R u45 Z2301 45),Z5708,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z2989,Z6672,Z2989,Z2989⟩⟩,⟨⟨(R u84 Z1023 84),(R (R Z4412 u60 60) u124 124),Z7773,(R u84 Z1023 84)⟩,⟨Z1847,Z5164,Z1847,Z1847⟩,⟨Z2478,(R (R Z5804 u60 60) u124 124),Z2478,Z2478⟩,⟨Z3254,Z6845,Z3254,Z3254⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3293,Z6865,(R u65 Z21 65)⟩,⟨Z1101,Z4515,Z7797,Z1101⟩,⟨Z1868,Z5189,Z1868,Z1868⟩,⟨(R u113 Z2513 113),(R Z5831 u103 103),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3575,Z7028,(R u65 Z226 65)⟩,⟨Z1353,(R (R (R Z4640 u60 60) u103 103) u124 124),Z1353,Z1353⟩,⟨(R u8 Z2046 8),Z5538,(R u8 Z2046 8),(R u8 Z2046 8)⟩,⟨(R u49 Z2694 49),Z6100,(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨Z492,Z3773,Z7493,Z492⟩,⟨(R u29 Z1502 29),Z4970,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u75 Z2219 75),Z5636,(R u75 Z2219 75),(R u75 Z2219 75)⟩,⟨Z2867,Z6536,Z2867,Z2867⟩⟩,⟨⟨(R (R u79 (R Z774 u77 77) 79) u80 80),Z4130,Z7712,(R (R u79 (R Z774 u77 77) 79) u80 80)⟩,⟨Z1753,Z5098,Z1753,Z1753⟩,⟨(R u45 Z2333 45),Z5737,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3037,Z6728,Z3037,Z3037⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3324,Z6896,(R u1 Z38 1)⟩,⟨Z1140,Z4539,Z7814,Z1140⟩,⟨Z1947,Z5443,Z1947,Z1947⟩,⟨(R u49 Z2530 49),(R (R Z5854 u60 60) u124 124),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z292,Z3632,Z7150,Z292⟩,⟨(R u75 Z1392 75),Z4691,(R u75 Z1392 75),(R u75 Z1392 75)⟩,⟨(R u45 Z2095 45),(R Z5560 u103 103),(R u45 Z2095 45),(R u45 Z2095 45)⟩,⟨Z2762,Z6193,Z2762,Z2762⟩⟩,⟨⟨Z511,Z3837,Z7544,Z511⟩,⟨(R u93 Z1534 93),Z5003,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨Z2246,(R (R Z5660 u60 60) u124 124),Z2246,Z2246⟩,⟨Z2883,Z6584,Z2883,Z2883⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z4179 u60 60) u124 124),Z7740,(R u113 (R u65 Z876 65) 113)⟩,⟨(R Z1812 u103 103),Z5123,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u109 Z2365 109),(R Z5762 u103 103),(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨(R u109 (R u93 Z3147 93) 109),Z6797,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3395,Z6982,(R u65 Z70 65)⟩,⟨(R u88 Z1231 88),Z4574,Z7846,(R u88 Z1231 88)⟩,⟨Z1971,Z5474,Z1971,Z1971⟩,⟨(R u49 Z2577 49),Z5938,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨(R u16 (R u8 Z358 8) 16),Z3682,Z7239,(R u16 (R u8 Z358 8) 16)⟩,⟨Z1440,(R (R Z4722 u60 60) u124 124),Z1440,Z1440⟩,⟨Z2164,Z5582,Z2164,Z2164⟩,⟨Z2787,Z6371,Z2787,Z2787⟩⟩,⟨⟨(R u16 Z576 16),Z3879,Z7596,(R u16 Z576 16)⟩,⟨(R u93 (R u79 Z1591 79) 93),(R (R Z5026 u60 60) u124 124),(R u93 (R u79 Z1591 79) 93),(R u93 (R u79 Z1591 79) 93)⟩,⟨Z2273,Z5688,Z2273,Z2273⟩,⟨Z2946,Z6628,Z2946,Z2946⟩⟩,⟨⟨(R Z959 u20 20),(R (R Z4358 u60 60) u124 124),Z7757,(R Z959 u20 20)⟩,⟨Z1829,Z5144,Z1829,Z1829⟩,⟨(R u16 Z2448 16),(R (R Z5787 u60 60) u124 124),(R u16 Z2448 16),(R u16 Z2448 16)⟩,⟨Z3209,Z6830,Z3209,Z3209⟩⟩⟩,⟨⟨⟨(R u75 (R u65 Z128 65) 75),Z3506,Z7006,(R u75 (R u65 Z128 65) 75)⟩,⟨Z1307,Z4608,Z1307,Z1307⟩,⟨Z2003,Z5502,Z2003,Z2003⟩,⟨(R u113 Z2615 113),Z6024,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z459,Z3732,Z7267,Z459⟩,⟨(R u29 Z1475 29),Z4916,(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨Z2184,Z5611,Z2184,Z2184⟩,⟨(R Z2834 u103 103),Z6432,(R Z2834 u103 103),(R Z2834 u103 103)⟩⟩,⟨⟨Z607,Z4080,Z7690,Z607⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5049,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u45 Z2312 45),Z5716,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R Z2993 u124 124),Z6681,(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩,⟨⟨(R u88 (R u84 Z1032 84) 88),Z4435,Z7777,(R u88 (R u84 Z1032 84) 88)⟩,⟨Z1851,(R Z5168 u103 103),Z1851,Z1851⟩,⟨(R Z2485 u80 80),Z5810,(R Z2485 u80 80),(R Z2485 u80 80)⟩,⟨Z3260,Z6849,Z3260,Z3260⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3300,Z6869,(R u65 Z25 65)⟩,⟨(R Z1119 u24 24),Z4520,Z7801,(R Z1119 u24 24)⟩,⟨(R u109 Z1905 109),(R Z5423 u103 103),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u113 Z2517 113),(R (R (R Z5836 u60 60) u103 103) u124 124),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R Z244 u77 77),Z3585,Z7033,(R Z244 u77 77)⟩,⟨Z1357,(R Z4648 u103 103),Z1357,Z1357⟩,⟨(R u8 Z2050 8),(R Z5543 u103 103),(R u8 Z2050 8),(R u8 Z2050 8)⟩,⟨(R u113 Z2719 113),Z6128,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z498,Z3795,Z7524,Z498⟩,⟨(R u29 Z1506 29),(R (R Z4976 u60 60) u124 124),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u75 Z2224 75),Z5643,(R u75 Z2224 75),(R u75 Z2224 75)⟩,⟨Z2871,Z6544,Z2871,Z2871⟩⟩,⟨⟨(R u16 (R u8 Z791 8) 16),Z4147,Z7722,(R u16 (R u8 Z791 8) 16)⟩,⟨Z1759,Z5103,Z1759,Z1759⟩,⟨(R u45 Z2337 45),Z5743,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3044,Z6746,Z3044,Z3044⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3333,Z6909,(R u1 Z42 1)⟩,⟨Z1167,(R (R Z4544 u60 60) u124 124),Z7818,Z1167⟩,⟨Z1953,(R (R Z5451 u60 60) u124 124),Z1953,Z1953⟩,⟨(R u113 Z2550 113),(R (R Z5861 u60 60) u124 124),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R Z296 u72 72),Z3641,Z7154,(R Z296 u72 72)⟩,⟨(R u75 Z1402 75),(R (R Z4699 u60 60) u124 124),(R u75 Z1402 75),(R u75 Z1402 75)⟩,⟨(R u109 Z2122 109),(R Z5565 u103 103),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2771,Z6208,Z2771,Z2771⟩⟩,⟨⟨(R u79 (R u75 Z543 75) 79),Z3850,Z7559,(R u79 (R u75 Z543 75) 79)⟩,⟨Z1553,Z5008,Z1553,Z1553⟩,⟨Z2253,Z5667,Z2253,Z2253⟩,⟨Z2887,Z6596,Z2887,Z2887⟩⟩,⟨⟨(R Z906 u20 20),Z4184,Z7744,(R Z906 u20 20)⟩,⟨(R Z1817 u103 103),Z5127,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u45 Z2385 45),(R Z5767 u103 103),(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3169,Z6801,Z3169,Z3169⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3456,Z6986,(R u1 Z89 1)⟩,⟨(R u88 (R u84 Z1238 84) 88),(R (R Z4580 u60 60) u124 124),(R u88 (R u84 Z1238 84) 88),(R u88 (R u84 Z1238 84) 88)⟩,⟨Z1975,Z5479,Z1975,Z1975⟩,⟨(R u49 Z2587 49),Z5976,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R u8 Z366 8),Z3688,Z7248,(R u8 Z366 8)⟩,⟨Z1445,(R (R Z4727 u60 60) u124 124),Z1445,Z1445⟩,⟨Z2171,Z5588,Z2171,Z2171⟩,⟨Z2796,Z6381,Z2796,Z2796⟩⟩,⟨⟨Z580,Z3883,Z7604,Z580⟩,⟨(R u93 (R u79 Z1595 79) 93),(R Z5030 u103 103),(R u93 (R u79 Z1595 79) 93),(R u93 (R u79 Z1595 79) 93)⟩,⟨Z2283,Z5698,Z2283,Z2283⟩,⟨Z2964,Z6641,Z2964,Z2964⟩⟩,⟨⟨(R u84 Z968 84),Z4368,Z7762,(R u84 Z968 84)⟩,⟨Z1833,(R (R Z5154 u60 60) u124 124),Z1833,Z1833⟩,⟨(R u16 Z2455 16),(R (R (R Z5793 u60 60) u103 103) u124 124),(R u16 Z2455 16),(R u16 Z2455 16)⟩,⟨Z3232,Z6834,Z3232,Z3232⟩⟩⟩,⟨⟨⟨(R u8 Z154 8),Z3533,Z7010,(R u8 Z154 8)⟩,⟨Z1321,Z4615,Z1321,Z1321⟩,⟨Z2033,(R (R Z5507 u60 60) u124 124),Z2033,Z2033⟩,⟨Z2628,Z6048,Z2628,Z2628⟩⟩,⟨⟨Z475,Z3738,Z7271,Z475⟩,⟨(R u93 Z1485 93),Z4920,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨Z2188,(R Z5617 u103 103),Z2188,Z2188⟩,⟨(R Z2838 u103 103),Z6448,(R Z2838 u103 103),(R Z2838 u103 103)⟩⟩,⟨⟨(R u45 (R u29 Z637 29) 45),(R Z4091 u103 103),Z7696,(R u45 (R u29 Z637 29) 45)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5054 u60 60) u124 124),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u109 Z2316 109),Z5721,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z2997,Z6692,Z2997,Z2997⟩⟩,⟨⟨(R u84 Z1039 84),Z4447,Z7781,(R u84 Z1039 84)⟩,⟨Z1856,Z5172,Z1856,Z1856⟩,⟨(R u49 Z2492 49),Z5816,(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3266,Z6853,Z3266,Z3266⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3274,Z6858,(R u1 Z7 1)⟩,⟨(R u93 Z1076 93),(R (R Z4460 u60 60) u124 124),Z7786,(R u93 Z1076 93)⟩,⟨Z1861,(R (R Z5180 u60 60) u124 124),Z1861,Z1861⟩,⟨(R u113 Z2506 113),(R Z5823 u103 103),(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨(R u84 Z181 84),Z3540,Z7015,(R u84 Z181 84)⟩,⟨Z1330,(R Z4627 u103 103),Z1330,Z1330⟩,⟨Z2038,Z5521,Z2038,Z2038⟩,⟨(R (R Z2654 u20 20) u60 60),Z6076,(R (R Z2654 u20 20) u60 60),(R (R Z2654 u20 20) u60 60)⟩⟩,⟨⟨Z482,Z3760,Z7284,Z482⟩,⟨(R u93 Z1492 93),Z4959,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R Z2211 u11 11),Z5624,(R Z2211 u11 11),(R Z2211 u11 11)⟩,⟨Z2845,Z6512,Z2845,Z2845⟩⟩,⟨⟨(R (R Z718 u77 77) u80 80),Z4107,Z7704,(R (R Z718 u77 77) u80 80)⟩,⟨Z1723,Z5090,Z1723,Z1723⟩,⟨(R u109 Z2323 109),(R Z5727 u103 103),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3018,Z6709,Z3018,Z3018⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z3311 u124 124),Z6875,(R u65 Z30 65)⟩,⟨Z1128,Z4527,Z7806,Z1128⟩,⟨Z1936,Z5434,Z1936,Z1936⟩,⟨Z2522,(R (R Z5844 u60 60) u124 124),Z2522,Z2522⟩⟩,⟨⟨Z267,Z3596,Z7127,Z267⟩,⟨Z1369,(R (R Z4664 u60 60) u124 124),Z1369,Z1369⟩,⟨(R (R Z2078 u72 72) u103 103),Z5550,(R (R Z2078 u72 72) u103 103),(R (R Z2078 u72 72) u103 103)⟩,⟨Z2743,Z6148,Z2743,Z2743⟩⟩,⟨⟨Z503,Z3818,Z7533,Z503⟩,⟨(R u93 Z1527 93),Z4982,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨Z2232,Z5648,Z2232,Z2232⟩,⟨(R u88 Z2876 88),Z6560,(R u88 Z2876 88),(R u88 Z2876 88)⟩⟩,⟨⟨(R u16 Z796 16),(R Z4159 u103 103),Z7733,(R u16 Z796 16)⟩,⟨Z1765,Z5110,Z1765,Z1765⟩,⟨(R u109 Z2358 109),Z5748,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨(R Z3050 u124 124),Z6756,(R Z3050 u124 124),(R Z3050 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3351,Z6951,(R u65 Z63 65)⟩,⟨(R u88 Z1181 88),Z4551,Z7825,(R u88 Z1181 88)⟩,⟨Z1961,Z5459,Z1961,Z1961⟩,⟨(R u113 Z2555 113),(R (R Z5867 u60 60) u124 124),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R u8 Z310 8),Z3671,Z7168,(R u8 Z310 8)⟩,⟨Z1416,(R (R Z4710 u60 60) u124 124),Z1416,Z1416⟩,⟨Z2151,(R (R Z5574 u60 60) u124 124),Z2151,Z2151⟩,⟨Z2780,Z6228,Z2780,Z2780⟩⟩,⟨⟨(R u79 (R u75 Z550 75) 79),Z3868,Z7580,(R u79 (R u75 Z550 75) 79)⟩,⟨(R u29 Z1566 29),Z5017,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R Z2265 u60 60),Z5675,(R Z2265 u60 60),(R Z2265 u60 60)⟩,⟨(R u113 Z2921 113),Z6612,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u84 Z923 84),Z4332,Z7749,(R u84 Z923 84)⟩,⟨Z1822,(R (R Z5135 u60 60) u124 124),Z1822,Z1822⟩,⟨(R u109 Z2411 109),Z5778,(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3195,Z6810,Z3195,Z3195⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3493,Z6995,(R u1 Z104 1)⟩,⟨Z1254,(R Z4591 u103 103),Z1254,Z1254⟩,⟨Z1994,(R (R Z5491 u60 60) u124 124),Z1994,Z1994⟩,⟨(R u113 Z2602 113),Z6000,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R Z429 u11 11),Z3718,Z7257,(R Z429 u11 11)⟩,⟨(R u84 Z1456 84),Z4907,(R u84 Z1456 84),(R u84 Z1456 84)⟩,⟨Z2176,(R Z5600 u103 103),Z2176,Z2176⟩,⟨Z2807,Z6400,Z2807,Z2807⟩⟩,⟨⟨Z585,Z4050,Z7611,Z585⟩,⟨(R u88 Z1637 88),(R Z5035 u103 103),(R u88 Z1637 88),(R u88 Z1637 88)⟩,⟨(R Z2293 u124 124),Z5704,(R Z2293 u124 124),(R Z2293 u124 124)⟩,⟨(R Z2972 u60 60),Z6660,(R Z2972 u60 60),(R Z2972 u60 60)⟩⟩,⟨⟨(R u88 (R u84 Z1020 84) 88),Z4399,Z7770,(R u88 (R u84 Z1020 84) 88)⟩,⟨Z1838,Z5161,Z1838,Z1838⟩,⟨Z2472,Z5800,Z2472,Z2472⟩,⟨Z3243,Z6842,Z3243,Z3243⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3284,Z6862,(R u1 Z18 1)⟩,⟨(R u93 Z1088 93),(R (R Z4502 u60 60) u124 124),Z7793,(R u93 Z1088 93)⟩,⟨Z1865,Z5186,Z1865,Z1865⟩,⟨(R u113 Z2510 113),(R Z5828 u103 103),(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨(R Z189 u72 72),Z3566,Z7020,(R Z189 u72 72)⟩,⟨Z1343,(R Z4636 u103 103),Z1343,Z1343⟩,⟨(R u8 Z2043 8),(R Z5534 u103 103),(R u8 Z2043 8),(R u8 Z2043 8)⟩,⟨(R u84 Z2673 84),Z6089,(R u84 Z2673 84),(R u84 Z2673 84)⟩⟩,⟨⟨Z488,Z3764,Z7292,Z488⟩,⟨(R u93 (R Z1499 u77 77) 93),Z4964,(R u93 (R Z1499 u77 77) 93),(R u93 (R Z1499 u77 77) 93)⟩,⟨(R Z2215 u11 11),(R Z5631 u103 103),(R Z2215 u11 11),(R Z2215 u11 11)⟩,⟨(R Z2864 u24 24),Z6528,(R Z2864 u24 24),(R Z2864 u24 24)⟩⟩,⟨⟨(R Z722 u77 77),Z4115,Z7708,(R Z722 u77 77)⟩,⟨Z1749,Z5095,Z1749,Z1749⟩,⟨(R u45 Z2330 45),(R Z5731 u103 103),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R Z3022 u60 60),Z6723,(R Z3022 u60 60),(R Z3022 u60 60)⟩⟩⟩,⟨⟨⟨Z35,(R Z3315 u124 124),Z6880,Z35⟩,⟨(R u88 Z1135 88),Z4535,Z7810,(R u88 Z1135 88)⟩,⟨Z1943,(R (R Z5440 u60 60) u124 124),Z1943,Z1943⟩,⟨(R u49 Z2526 49),(R (R Z5851 u60 60) u124 124),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z283,Z3616,Z7136,Z283⟩,⟨(R Z1383 u11 11),(R (R Z4683 u60 60) u124 124),(R Z1383 u11 11),(R Z1383 u11 11)⟩,⟨(R Z2082 u72 72),(R (R Z5556 u60 60) u124 124),(R Z2082 u72 72),(R Z2082 u72 72)⟩,⟨Z2750,Z6180,Z2750,Z2750⟩⟩,⟨⟨Z508,Z3829,Z7541,Z508⟩,⟨(R u93 Z1531 93),(R (R Z4999 u60 60) u124 124),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨Z2242,Z5653,Z2242,Z2242⟩,⟨Z2880,Z6572,Z2880,Z2880⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4175,Z7737,(R u113 (R u65 Z866 65) 113)⟩,⟨Z1786,Z5118,Z1786,Z1786⟩,⟨(R u109 Z2362 109),Z5752,(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨(R u45 (R u29 Z3121 29) 45),Z6762,(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3375,Z6963,(R u65 Z67 65)⟩,⟨Z1200,(R Z4560 u103 103),Z7842,Z1200⟩,⟨Z1967,Z5464,Z1967,Z1967⟩,⟨Z2574,Z5871,Z2574,Z2574⟩⟩,⟨⟨(R u8 Z354 8),Z3677,Z7206,(R u8 Z354 8)⟩,⟨(R (R Z1437 u20 20) u60 60),Z4716,(R (R Z1437 u20 20) u60 60),(R (R Z1437 u20 20) u60 60)⟩,⟨Z2157,Z5579,Z2157,Z2157⟩,⟨Z2784,Z6364,Z2784,Z2784⟩⟩,⟨⟨(R u79 (R u75 Z557 75) 79),Z3876,Z7591,(R u79 (R u75 Z557 75) 79)⟩,⟨(R u93 (R u79 Z1582 79) 93),Z5023,(R u93 (R u79 Z1582 79) 93),(R u93 (R u79 Z1582 79) 93)⟩,⟨Z2269,(R Z5682 u103 103),Z2269,Z2269⟩,⟨(R u113 Z2934 113),Z6617,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z953,Z4347,Z7753,Z953⟩,⟨Z1826,(R Z5140 u103 103),Z1826,Z1826⟩,⟨(R u109 (R u79 Z2424 79) 109),Z5784,(R u109 (R u79 Z2424 79) 109),(R u109 (R u79 Z2424 79) 109)⟩,⟨Z3206,Z6816,Z3206,Z3206⟩⟩⟩,⟨⟨⟨(R u75 (R u65 Z125 65) 75),Z3500,Z7003,(R u75 (R u65 Z125 65) 75)⟩,⟨(R u93 Z1287 93),Z4599,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2000,Z5499,Z2000,Z2000⟩,⟨(R u113 Z2612 113),Z6016,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R u75 (R u65 Z446 65) 75),Z3725,Z7264,(R u75 (R u65 Z446 65) 75)⟩,⟨(R u29 Z1471 29),Z4912,(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨Z2180,Z5606,Z2180,Z2180⟩,⟨Z2822,Z6420,Z2822,Z2822⟩⟩,⟨⟨(R u75 Z600 75),Z4075,Z7632,(R u75 Z600 75)⟩,⟨(R u88 Z1650 88),Z5046,(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨(R u45 Z2302 45),Z5710,(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z2990,Z6676,Z2990,Z2990⟩⟩,⟨⟨(R u88 (R u84 Z1026 84) 88),Z4416,Z7774,(R u88 (R u84 Z1026 84) 88)⟩,⟨Z1848,(R Z5165 u103 103),Z1848,Z1848⟩,⟨Z2482,Z5807,Z2482,Z2482⟩,⟨Z3255,Z6846,Z3255,Z3255⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3294,Z6866,(R u65 Z22 65)⟩,⟨Z1102,Z4516,Z7798,Z1102⟩,⟨Z1869,(R (R Z5190 u60 60) u124 124),Z1869,Z1869⟩,⟨(R u113 Z2514 113),(R (R (R Z5832 u60 60) u103 103) u124 124),(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3578,Z7029,(R u65 Z227 65)⟩,⟨Z1354,(R Z4643 u103 103),Z1354,Z1354⟩,⟨Z2047,(R (R Z5539 u60 60) u124 124),Z2047,Z2047⟩,⟨(R u113 Z2708 113),Z6104,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z495,Z3774,Z7514,Z495⟩,⟨(R u29 Z1503 29),(R Z4971 u103 103),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨Z2220,Z5637,Z2220,Z2220⟩,⟨Z2868,Z6537,Z2868,Z2868⟩⟩,⟨⟨(R u16 (R u8 Z788 8) 16),Z4132,Z7715,(R u16 (R u8 Z788 8) 16)⟩,⟨Z1755,(R (R Z5099 u60 60) u124 124),Z1755,Z1755⟩,⟨(R u45 Z2334 45),(R (R Z5740 u60 60) u124 124),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3038,Z6729,Z3038,Z3038⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3325,Z6906,(R u1 Z39 1)⟩,⟨Z1146,(R (R Z4541 u60 60) u124 124),Z7815,Z1146⟩,⟨Z1948,Z5447,Z1948,Z1948⟩,⟨(R u49 Z2531 49),(R (R Z5857 u60 60) u124 124),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z293,Z3633,Z7151,Z293⟩,⟨(R u75 Z1394 75),Z4694,(R u75 Z1394 75),(R u75 Z1394 75)⟩,⟨(R u109 Z2110 109),(R Z5561 u103 103),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2763,Z6196,Z2763,Z2763⟩⟩,⟨⟨(R u79 (R u75 Z539 75) 79),Z3843,Z7545,(R u79 (R u75 Z539 75) 79)⟩,⟨(R u93 Z1535 93),(R Z5004 u103 103),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨Z2247,Z5661,Z2247,Z2247⟩,⟨(R u88 Z2884 88),Z6588,(R u88 Z2884 88),(R u88 Z2884 88)⟩⟩,⟨⟨Z883,(R (R Z4180 u60 60) u124 124),Z7741,Z883⟩,⟨(R Z1813 u103 103),(R (R Z5124 u60 60) u124 124),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨Z2382,(R Z5764 u103 103),Z2382,Z2382⟩,⟨(R u109 (R u93 Z3150 93) 109),Z6798,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3410,Z6983,(R u65 Z71 65)⟩,⟨(R u88 (R u84 Z1232 84) 88),Z4576,Z7847,(R u88 (R u84 Z1232 84) 88)⟩,⟨Z1972,Z5475,Z1972,Z1972⟩,⟨(R u49 Z2578 49),Z5956,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R u8 Z360 8),Z3683,Z7240,(R u8 Z360 8)⟩,⟨(R u84 Z1441 84),(R (R Z4723 u60 60) u124 124),(R u84 Z1441 84),(R u84 Z1441 84)⟩,⟨Z2165,(R (R Z5584 u60 60) u124 124),Z2165,Z2165⟩,⟨Z2791,Z6372,Z2791,Z2791⟩⟩,⟨⟨(R u16 Z577 16),Z3880,Z7597,(R u16 Z577 16)⟩,⟨(R u93 Z1592 93),Z5027,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨Z2275,(R (R Z5690 u60 60) u124 124),Z2275,Z2275⟩,⟨Z2952,Z6632,Z2952,Z2952⟩⟩,⟨⟨(R Z960 u20 20),(R (R Z4359 u60 60) u124 124),Z7758,(R Z960 u20 20)⟩,⟨Z1830,(R (R Z5145 u60 60) u124 124),Z1830,Z1830⟩,⟨Z2452,Z5788,Z2452,Z2452⟩,⟨Z3211,Z6831,Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u75 (R u65 Z129 65) 75),Z3527,Z7007,(R u75 (R u65 Z129 65) 75)⟩,⟨Z1309,(R (R Z4610 u60 60) u124 124),Z1309,Z1309⟩,⟨Z2030,(R (R Z5503 u60 60) u124 124),Z2030,Z2030⟩,⟨(R u113 Z2616 113),Z6028,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z465,Z3733,Z7268,Z465⟩,⟨(R u29 Z1480 29),Z4917,(R u29 Z1480 29),(R u29 Z1480 29)⟩,⟨Z2185,Z5612,Z2185,Z2185⟩,⟨Z2835,Z6436,Z2835,Z2835⟩⟩,⟨⟨Z611,Z4083,Z7691,Z611⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5051 u60 60) u124 124),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u109 Z2313 109),(R Z5717 u103 103),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R Z2994 u124 124),Z6683,(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨(R u88 (R u84 Z1033 84) 88),(R Z4439 u103 103),Z7778,(R u88 (R u84 Z1033 84) 88)⟩,⟨Z1852,(R (R (R Z5169 u60 60) u103 103) u124 124),Z1852,Z1852⟩,⟨(R Z2486 u80 80),(R (R Z5811 u60 60) u124 124),(R Z2486 u80 80),(R Z2486 u80 80)⟩,⟨Z3261,Z6850,Z3261,Z3261⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3304,Z6871,(R u65 Z26 65)⟩,⟨Z1120,(R Z4522 u103 103),Z7802,Z1120⟩,⟨(R u109 Z1906 109),Z5424,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u113 Z2518 113),(R Z5837 u103 103),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z247,Z3586,Z7036,Z247⟩,⟨Z1358,Z4655,Z1358,Z1358⟩,⟨Z2067,Z5545,Z2067,Z2067⟩,⟨(R u113 Z2720 113),Z6132,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z499,Z3797,Z7525,Z499⟩,⟨(R u29 Z1507 29),Z4977,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u75 Z2225 75),(R (R Z5644 u60 60) u124 124),(R u75 Z2225 75),(R u75 Z2225 75)⟩,⟨Z2872,Z6548,Z2872,Z2872⟩⟩,⟨⟨(R u16 (R u8 Z792 8) 16),Z4148,Z7724,(R u16 (R u8 Z792 8) 16)⟩,⟨Z1760,Z5104,Z1760,Z1760⟩,⟨(R u45 Z2338 45),(R (R Z5744 u60 60) u124 124),(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨(R Z3046 u124 124),Z6747,(R Z3046 u124 124),(R Z3046 u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3335,Z6910,(R u1 Z43 1)⟩,⟨(R Z1172 u24 24),Z4546,Z7819,(R Z1172 u24 24)⟩,⟨Z1954,Z5455,Z1954,Z1954⟩,⟨(R u113 Z2551 113),(R (R Z5863 u60 60) u124 124),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R Z297 u72 72),Z3642,Z7156,(R Z297 u72 72)⟩,⟨(R u75 Z1406 75),(R (R Z4700 u60 60) u124 124),(R u75 Z1406 75),(R u75 Z1406 75)⟩,⟨Z2133,(R (R Z5569 u60 60) u124 124),Z2133,Z2133⟩,⟨Z2772,Z6212,Z2772,Z2772⟩⟩,⟨⟨(R u79 (R u75 Z544 75) 79),Z3854,Z7560,(R u79 (R u75 Z544 75) 79)⟩,⟨(R u29 Z1554 29),(R (R Z5009 u60 60) u124 124),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨Z2255,Z5668,Z2255,Z2255⟩,⟨Z2893,Z6600,Z2893,Z2893⟩⟩,⟨⟨(R Z907 u20 20),Z4187,Z7745,(R Z907 u20 20)⟩,⟨Z1818,Z5129,Z1818,Z1818⟩,⟨(R u45 Z2393 45),Z5769,(R u45 Z2393 45),(R u45 Z2393 45)⟩,⟨Z3180,Z6804,Z3180,Z3180⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3458,Z6987,(R u1 Z91 1)⟩,⟨(R u88 (R u84 Z1240 84) 88),Z4582,(R u88 (R u84 Z1240 84) 88),(R u88 (R u84 Z1240 84) 88)⟩,⟨Z1976,Z5480,Z1976,Z1976⟩,⟨(R u49 Z2588 49),Z5980,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u16 (R u8 Z368 8) 16),Z3707,Z7249,(R u16 (R u8 Z368 8) 16)⟩,⟨(R u84 Z1447 84),(R (R Z4728 u60 60) u124 124),(R u84 Z1447 84),(R u84 Z1447 84)⟩,⟨Z2172,Z5593,Z2172,Z2172⟩,⟨Z2797,Z6384,Z2797,Z2797⟩⟩,⟨⟨Z581,Z3884,Z7605,Z581⟩,⟨Z1606,(R Z5031 u103 103),Z1606,Z1606⟩,⟨Z2286,(R (R Z5699 u60 60) u124 124),Z2286,Z2286⟩,⟨Z2965,Z6644,Z2965,Z2965⟩⟩,⟨⟨(R u84 Z969 84),Z4374,Z7765,(R u84 Z969 84)⟩,⟨Z1834,(R Z5157 u103 103),Z1834,Z1834⟩,⟨Z2456,(R Z5795 u103 103),Z2456,Z2456⟩,⟨Z3234,Z6838,Z3234,Z3234⟩⟩⟩,⟨⟨⟨(R u8 Z159 8),Z3534,Z7011,(R u8 Z159 8)⟩,⟨Z1322,Z4616,Z1322,Z1322⟩,⟨(R u8 Z2034 8),Z5508,(R u8 Z2034 8),(R u8 Z2034 8)⟩,⟨(R (R Z2650 u20 20) u60 60),Z6052,(R (R Z2650 u20 20) u60 60),(R (R Z2650 u20 20) u60 60)⟩⟩,⟨⟨Z476,Z3741,Z7272,Z476⟩,⟨(R u93 Z1486 93),Z4952,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨Z2189,Z5618,Z2189,Z2189⟩,⟨(R Z2839 u103 103),Z6496,(R Z2839 u103 103),(R Z2839 u103 103)⟩⟩,⟨⟨Z671,(R Z4092 u103 103),Z7697,Z671⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5055 u60 60) u124 124),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u109 Z2318 109),(R (R Z5722 u60 60) u124 124),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨(R Z2998 u124 124),Z6696,(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩,⟨⟨(R u29 Z1044 29),Z4450,Z7782,(R u29 Z1044 29)⟩,⟨Z1857,Z5174,Z1857,Z1857⟩,⟨(R u49 Z2494 49),(R Z5818 u103 103),(R u49 Z2494 49),(R u49 Z2494 49)⟩,⟨Z3267,Z6854,Z3267,Z3267⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3278,Z6859,(R u1 Z9 1)⟩,⟨(R u93 Z1077 93),Z4474,Z7788,(R u93 Z1077 93)⟩,⟨Z1862,Z5183,Z1862,Z1862⟩,⟨(R u113 Z2507 113),(R Z5824 u103 103),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z182,Z3542,Z7016,Z182⟩,⟨Z1335,(R Z4630 u103 103),Z1335,Z1335⟩,⟨(R u8 Z2039 8),Z5527,(R u8 Z2039 8),(R u8 Z2039 8)⟩,⟨(R u84 Z2664 84),Z6080,(R u84 Z2664 84),(R u84 Z2664 84)⟩⟩,⟨⟨Z483,Z3761,Z7285,Z483⟩,⟨(R u93 Z1493 93),Z4961,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R Z2212 u11 11),(R Z5625 u103 103),(R Z2212 u11 11),(R Z2212 u11 11)⟩,⟨Z2846,Z6516,Z2846,Z2846⟩⟩,⟨⟨(R (R Z719 u77 77) u80 80),(R (R Z4110 u60 60) u124 124),Z7705,(R (R Z719 u77 77) u80 80)⟩,⟨Z1735,Z5091,Z1735,Z1735⟩,⟨(R u109 Z2325 109),(R Z5728 u103 103),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3019,Z6712,Z3019,Z3019⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z3312 u124 124),Z6876,(R u65 Z31 65)⟩,⟨(R u88 Z1132 88),Z4528,Z7807,(R u88 Z1132 88)⟩,⟨Z1937,Z5436,Z1937,Z1937⟩,⟨(R u49 Z2523 49),Z5845,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z272,Z3613,Z7130,Z272⟩,⟨Z1375,Z4667,Z1375,Z1375⟩,⟨(R (R Z2079 u72 72) u103 103),(R Z5551 u103 103),(R (R Z2079 u72 72) u103 103),(R (R Z2079 u72 72) u103 103)⟩,⟨Z2745,Z6156,Z2745,Z2745⟩⟩,⟨⟨Z504,Z3823,Z7538,Z504⟩,⟨(R u93 Z1528 93),(R Z4983 u103 103),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u75 Z2233 75),(R (R Z5650 u60 60) u124 124),(R u75 Z2233 75),(R u75 Z2233 75)⟩,⟨Z2877,Z6561,Z2877,Z2877⟩⟩,⟨⟨(R u16 (R u8 Z797 8) 16),Z4163,Z7734,(R u16 (R u8 Z797 8) 16)⟩,⟨Z1770,(R (R Z5112 u60 60) u124 124),Z1770,Z1770⟩,⟨(R u109 Z2359 109),Z5749,(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3051,Z6757,Z3051,Z3051⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3352,Z6952,(R u65 Z64 65)⟩,⟨(R u88 Z1182 88),Z4552,Z7826,(R u88 Z1182 88)⟩,⟨Z1962,Z5460,Z1962,Z1962⟩,⟨(R u113 Z2556 113),Z5868,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R u79 Z340 79),Z3672,Z7169,(R u79 Z340 79)⟩,⟨Z1419,(R (R Z4711 u60 60) u124 124),Z1419,Z1419⟩,⟨Z2152,Z5576,Z2152,Z2152⟩,⟨Z2781,Z6232,Z2781,Z2781⟩⟩,⟨⟨(R u79 (R u75 Z551 75) 79),Z3873,Z7588,(R u79 (R u75 Z551 75) 79)⟩,⟨(R u29 Z1568 29),(R (R Z5018 u60 60) u124 124),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R Z2266 u60 60),(R (R Z5677 u60 60) u124 124),(R Z2266 u60 60),(R Z2266 u60 60)⟩,⟨(R u113 Z2927 113),Z6613,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u84 Z924 84),Z4336,Z7750,(R u84 Z924 84)⟩,⟨Z1823,Z5137,Z1823,Z1823⟩,⟨(R u109 (R u79 Z2412 79) 109),(R (R Z5780 u60 60) u124 124),(R u109 (R u79 Z2412 79) 109),(R u109 (R u79 Z2412 79) 109)⟩,⟨Z3198,Z6811,Z3198,Z3198⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3495,Z6996,(R u65 Z115 65)⟩,⟨(R u29 Z1255 29),(R Z4592 u103 103),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z1996,Z5493,Z1996,Z1996⟩,⟨(R u113 Z2603 113),Z6004,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u75 (R u65 Z434 65) 75),Z3719,Z7258,(R u75 (R u65 Z434 65) 75)⟩,⟨(R Z1462 u124 124),Z4909,(R Z1462 u124 124),(R Z1462 u124 124)⟩,⟨Z2177,Z5603,Z2177,Z2177⟩,⟨Z2809,Z6408,Z2809,Z2809⟩⟩,⟨⟨(R u75 Z593 75),Z4052,Z7612,(R u75 Z593 75)⟩,⟨(R u88 Z1641 88),(R (R Z5039 u60 60) u124 124),(R u88 Z1641 88),(R u88 Z1641 88)⟩,⟨(R u45 Z2297 45),(R (R Z5705 u60 60) u124 124),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z2978,Z6664,Z2978,Z2978⟩⟩,⟨⟨(R u88 (R u84 Z1021 84) 88),Z4402,Z7771,(R u88 (R u84 Z1021 84) 88)⟩,⟨Z1845,(R (R Z5162 u60 60) u124 124),Z1845,Z1845⟩,⟨Z2473,Z5801,Z2473,Z2473⟩,⟨Z3244,Z6843,Z3244,Z3244⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z3286 u60 60),Z6863,(R u65 Z19 65)⟩,⟨Z1091,(R (R Z4503 u60 60) u124 124),Z7795,Z1091⟩,⟨Z1866,(R (R Z5187 u60 60) u124 124),Z1866,Z1866⟩,⟨(R u113 Z2511 113),(R (R (R Z5829 u60 60) u103 103) u124 124),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z194,Z3568,Z7022,Z194⟩,⟨Z1345,(R (R (R Z4638 u60 60) u103 103) u124 124),Z1345,Z1345⟩,⟨Z2044,Z5535,Z2044,Z2044⟩,⟨(R Z2675 u124 124),Z6092,(R Z2675 u124 124),(R Z2675 u124 124)⟩⟩,⟨⟨Z489,Z3765,Z7491,Z489⟩,⟨Z1500,Z4965,Z1500,Z1500⟩,⟨Z2217,Z5634,Z2217,Z2217⟩,⟨(R Z2865 u24 24),Z6532,(R Z2865 u24 24),(R Z2865 u24 24)⟩⟩,⟨⟨(R u79 (R u75 Z767 75) 79),Z4119,Z7710,(R u79 (R u75 Z767 75) 79)⟩,⟨Z1750,Z5096,Z1750,Z1750⟩,⟨(R u45 Z2331 45),(R (R Z5735 u60 60) u124 124),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R Z3023 u60 60),Z6724,(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z3316 u124 124),Z6882,(R u1 Z36 1)⟩,⟨(R u88 Z1137 88),Z4536,Z7811,(R u88 Z1137 88)⟩,⟨Z1945,Z5441,Z1945,Z1945⟩,⟨(R u49 Z2528 49),Z5852,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z290,Z3619,Z7144,Z290⟩,⟨(R Z1386 u11 11),(R (R Z4684 u60 60) u124 124),(R Z1386 u11 11),(R Z1386 u11 11)⟩,⟨Z2083,Z5557,Z2083,Z2083⟩,⟨Z2754,Z6184,Z2754,Z2754⟩⟩,⟨⟨Z509,Z3830,Z7542,Z509⟩,⟨(R u93 Z1532 93),Z5000,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨Z2243,Z5654,Z2243,Z2243⟩,⟨(R u88 Z2881 88),Z6576,(R u88 Z2881 88),(R u88 Z2881 88)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4176,Z7738,(R u113 (R u65 Z872 65) 113)⟩,⟨Z1788,(R Z5119 u103 103),Z1788,Z1788⟩,⟨(R u109 Z2363 109),(R (R Z5758 u60 60) u124 124),(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨(R u45 (R u29 Z3124 29) 45),Z6793,(R u45 (R u29 Z3124 29) 45),(R u45 (R u29 Z3124 29) 45)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3376,Z6964,(R u65 Z68 65)⟩,⟨(R u88 (R u84 Z1228 84) 88),Z4567,Z7844,(R u88 (R u84 Z1228 84) 88)⟩,⟨Z1968,(R (R Z5470 u60 60) u124 124),Z1968,Z1968⟩,⟨Z2575,(R (R Z5872 u60 60) u124 124),Z2575,Z2575⟩⟩,⟨⟨(R u16 (R u8 Z355 8) 16),Z3679,Z7207,(R u16 (R u8 Z355 8) 16)⟩,⟨(R (R Z1438 u20 20) u60 60),Z4718,(R (R Z1438 u20 20) u60 60),(R (R Z1438 u20 20) u60 60)⟩,⟨Z2158,Z5580,Z2158,Z2158⟩,⟨Z2785,Z6368,Z2785,Z2785⟩⟩,⟨⟨(R u75 Z562 75),Z3877,Z7592,(R u75 Z562 75)⟩,⟨(R u93 Z1583 93),Z5024,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨Z2270,(R Z5683 u103 103),Z2270,Z2270⟩,⟨(R u113 Z2939 113),Z6620,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z954,Z4351,Z7754,Z954⟩,⟨Z1827,Z5141,Z1827,Z1827⟩,⟨Z2435,Z5785,Z2435,Z2435⟩,⟨Z3207,Z6817,Z3207,Z3207⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3503,Z7004,(R u65 Z126 65)⟩,⟨(R u93 Z1293 93),Z4603,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2001,(R (R Z5500 u60 60) u124 124),Z2001,Z2001⟩,⟨(R u113 Z2613 113),Z6017,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R u75 (R u65 Z447 65) 75),Z3726,Z7265,(R u75 (R u65 Z447 65) 75)⟩,⟨(R u29 Z1472 29),(R Z4913 u103 103),(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨Z2182,Z5607,Z2182,Z2182⟩,⟨Z2828,Z6424,Z2828,Z2828⟩⟩,⟨⟨(R u75 Z601 75),Z4078,Z7688,(R u75 Z601 75)⟩,⟨(R Z1655 u80 80),Z5047,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u45 Z2303 45),Z5712,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z2991,Z6677,Z2991,Z2991⟩⟩,⟨⟨(R u88 (R u84 Z1027 84) 88),Z4427,Z7775,(R u88 (R u84 Z1027 84) 88)⟩,⟨Z1849,(R Z5166 u103 103),Z1849,Z1849⟩,⟨(R Z2483 u80 80),(R (R Z5808 u60 60) u124 124),(R Z2483 u80 80),(R Z2483 u80 80)⟩,⟨Z3258,Z6847,Z3258,Z3258⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3298,Z6867,(R u65 Z23 65)⟩,⟨Z1114,Z4518,Z7799,Z1114⟩,⟨Z1870,(R (R Z5191 u60 60) u124 124),Z1870,Z1870⟩,⟨(R u113 Z2515 113),(R Z5833 u103 103),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3581,Z7030,(R u65 Z232 65)⟩,⟨Z1355,(R Z4644 u103 103),Z1355,Z1355⟩,⟨(R u8 Z2048 8),Z5540,(R u8 Z2048 8),(R u8 Z2048 8)⟩,⟨(R u113 Z2713 113),Z6116,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z496,Z3793,Z7522,Z496⟩,⟨(R u29 Z1504 29),Z4973,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u75 Z2222 75),(R (R Z5640 u60 60) u124 124),(R u75 Z2222 75),(R u75 Z2222 75)⟩,⟨Z2869,Z6539,Z2869,Z2869⟩⟩,⟨⟨(R u16 Z789 16),Z4143,Z7716,(R u16 Z789 16)⟩,⟨Z1756,Z5101,Z1756,Z1756⟩,⟨(R u45 Z2335 45),Z5741,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3042,Z6743,Z3042,Z3042⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3328,Z6907,(R u1 Z40 1)⟩,⟨Z1148,(R (R Z4542 u60 60) u124 124),Z7816,Z1148⟩,⟨Z1950,Z5449,Z1950,Z1950⟩,⟨(R u49 Z2532 49),Z5859,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R Z294 u72 72),Z3637,Z7152,(R Z294 u72 72)⟩,⟨Z1395,Z4696,Z1395,Z1395⟩,⟨(R u109 Z2115 109),(R (R (R Z5563 u60 60) u103 103) u124 124),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2768,Z6200,Z2768,Z2768⟩⟩,⟨⟨(R u75 Z541 75),Z3847,Z7546,(R u75 Z541 75)⟩,⟨(R u93 Z1536 93),Z5006,(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨Z2249,Z5662,Z2249,Z2249⟩,⟨(R u88 Z2885 88),Z6589,(R u88 Z2885 88),(R u88 Z2885 88)⟩⟩,⟨⟨(R Z904 u20 20),Z4182,Z7742,(R Z904 u20 20)⟩,⟨(R Z1814 u103 103),Z5125,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u45 Z2383 45),(R (R (R Z5765 u60 60) u103 103) u124 124),(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z6799,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩⟩,⟨⟨⟨Z87,Z3413,Z6984,Z87⟩,⟨(R u88 (R u84 Z1234 84) 88),(R (R Z4578 u60 60) u124 124),Z7848,(R u88 (R u84 Z1234 84) 88)⟩,⟨Z1973,Z5476,Z1973,Z1973⟩,⟨(R u49 Z2579 49),Z5960,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u16 (R u8 Z362 8) 16),Z3684,Z7241,(R u16 (R u8 Z362 8) 16)⟩,⟨Z1442,(R (R Z4724 u60 60) u124 124),Z1442,Z1442⟩,⟨Z2166,(R (R Z5585 u60 60) u124 124),Z2166,Z2166⟩,⟨Z2792,Z6376,Z2792,Z2792⟩⟩,⟨⟨(R u16 Z578 16),Z3881,Z7598,(R u16 Z578 16)⟩,⟨(R u93 (R u79 Z1593 79) 93),Z5028,(R u93 (R u79 Z1593 79) 93),(R u93 (R u79 Z1593 79) 93)⟩,⟨Z2279,(R (R Z5695 u60 60) u124 124),Z2279,Z2279⟩,⟨Z2953,Z6636,Z2953,Z2953⟩⟩,⟨⟨Z962,(R (R Z4360 u60 60) u124 124),Z7760,Z962⟩,⟨Z1831,Z5146,Z1831,Z1831⟩,⟨(R u16 Z2453 16),(R Z5790 u103 103),(R u16 Z2453 16),(R u16 Z2453 16)⟩,⟨Z3216,Z6832,Z3216,Z3216⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3528,Z7008,(R u65 Z130 65)⟩,⟨Z1311,(R (R Z4611 u60 60) u124 124),Z1311,Z1311⟩,⟨Z2031,Z5505,Z2031,Z2031⟩,⟨(R u113 Z2617 113),Z6032,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z471,Z3735,Z7269,Z471⟩,⟨(R u29 Z1483 29),(R (R Z4918 u60 60) u124 124),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨Z2186,(R (R Z5614 u60 60) u124 124),Z2186,Z2186⟩,⟨(R Z2836 u103 103),Z6440,(R Z2836 u103 103),(R Z2836 u103 103)⟩⟩,⟨⟨(R Z617 u80 80),Z4087,Z7692,(R Z617 u80 80)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5052,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u109 Z2314 109),Z5718,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R Z2995 u124 124),Z6684,(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩,⟨⟨(R u88 (R u84 Z1034 84) 88),(R Z4440 u103 103),Z7779,(R u88 (R u84 Z1034 84) 88)⟩,⟨Z1853,(R Z5170 u103 103),Z1853,Z1853⟩,⟨(R Z2487 u80 80),(R (R Z5814 u60 60) u124 124),(R Z2487 u80 80),(R Z2487 u80 80)⟩,⟨Z3263,Z6851,Z3263,Z3263⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3305,Z6872,(R u65 Z27 65)⟩,⟨(R u88 Z1122 88),(R Z4523 u103 103),Z7803,(R u88 Z1122 88)⟩,⟨(R u109 Z1917 109),Z5426,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R u113 Z2519 113),(R (R Z5840 u60 60) u124 124),(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R u8 Z261 8),Z3589,Z7087,(R u8 Z261 8)⟩,⟨Z1359,Z4659,Z1359,Z1359⟩,⟨Z2068,Z5546,Z2068,Z2068⟩,⟨Z2731,Z6136,Z2731,Z2731⟩⟩,⟨⟨Z500,Z3799,Z7530,Z500⟩,⟨(R u29 Z1508 29),Z4978,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨Z2229,Z5645,Z2229,Z2229⟩,⟨(R u88 Z2873 88),Z6552,(R u88 Z2873 88),(R u88 Z2873 88)⟩⟩,⟨⟨(R u16 Z793 16),Z4151,Z7725,(R u16 Z793 16)⟩,⟨Z1761,Z5106,Z1761,Z1761⟩,⟨(R u45 Z2339 45),Z5745,(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨(R Z3047 u124 124),Z6753,(R Z3047 u124 124),(R Z3047 u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3337,Z6912,(R u1 Z44 1)⟩,⟨(R u88 Z1177 88),Z4547,Z7820,(R u88 Z1177 88)⟩,⟨Z1956,(R Z5456 u103 103),Z1956,Z1956⟩,⟨(R u113 Z2552 113),Z5864,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z298,Z3644,Z7157,Z298⟩,⟨Z1408,Z4703,Z1408,Z1408⟩,⟨Z2136,Z5570,Z2136,Z2136⟩,⟨Z2774,Z6216,Z2774,Z2774⟩⟩,⟨⟨(R u79 (R u75 Z545 75) 79),Z3857,Z7566,(R u79 (R u75 Z545 75) 79)⟩,⟨(R u29 Z1555 29),Z5010,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨Z2257,(R (R Z5669 u60 60) u124 124),Z2257,Z2257⟩,⟨(R u49 Z2895 49),Z6601,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z908,Z4188,Z7746,Z908⟩,⟨Z1819,(R Z5130 u103 103),Z1819,Z1819⟩,⟨(R u45 Z2394 45),(R (R Z5771 u60 60) u124 124),(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3181,Z6805,Z3181,Z3181⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3488,Z6988,(R u1 Z92 1)⟩,⟨(R u88 Z1242 88),Z4583,(R u88 Z1242 88),(R u88 Z1242 88)⟩,⟨Z1983,(R Z5481 u103 103),Z1983,Z1983⟩,⟨(R u49 Z2589 49),Z5988,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨(R u16 (R u8 Z371 8) 16),Z3708,Z7250,(R u16 (R u8 Z371 8) 16)⟩,⟨(R u84 Z1450 84),Z4730,(R u84 Z1450 84),(R u84 Z1450 84)⟩,⟨Z2173,Z5594,Z2173,Z2173⟩,⟨Z2801,Z6388,Z2801,Z2801⟩⟩,⟨⟨(R u16 Z582 16),Z3885,Z7607,(R u16 Z582 16)⟩,⟨(R u16 Z1612 16),(R Z5032 u103 103),(R u16 Z1612 16),(R u16 Z1612 16)⟩,⟨(R Z2289 u124 124),Z5700,(R Z2289 u124 124),(R Z2289 u124 124)⟩,⟨(R Z2968 u60 60),Z6648,(R Z2968 u60 60),(R Z2968 u60 60)⟩⟩,⟨⟨(R u84 Z971 84),Z4378,Z7767,(R u84 Z971 84)⟩,⟨Z1835,Z5158,Z1835,Z1835⟩,⟨Z2466,Z5797,Z2466,Z2466⟩,⟨Z3235,Z6839,Z3235,Z3235⟩⟩⟩,⟨⟨⟨(R Z165 u20 20),Z3536,Z7012,(R Z165 u20 20)⟩,⟨Z1323,Z4619,Z1323,Z1323⟩,⟨Z2035,Z5511,Z2035,Z2035⟩,⟨(R Z2651 u20 20),Z6060,(R Z2651 u20 20),(R Z2651 u20 20)⟩⟩,⟨⟨Z478,Z3756,Z7275,Z478⟩,⟨(R u93 Z1488 93),Z4955,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨Z2197,Z5621,Z2197,Z2197⟩,⟨Z2840,Z6500,Z2840,Z2840⟩⟩,⟨⟨(R u16 Z682 16),Z4095,Z7698,(R u16 Z682 16)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5056,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u109 Z2319 109),Z5723,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z2999,Z6700,Z2999,Z2999⟩⟩,⟨⟨(R u29 Z1051 29),Z4451,Z7783,(R u29 Z1051 29)⟩,⟨Z1858,(R (R Z5175 u60 60) u124 124),Z1858,Z1858⟩,⟨(R u49 Z2496 49),(R Z5819 u103 103),(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3268,Z6855,Z3268,Z3268⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35974 ok35974)
