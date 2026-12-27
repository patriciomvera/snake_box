import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1_H4_R1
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
private def s36703 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 115457138711704186634616894) (lf 9445804897225986129928) (lf 57349)) (node (lf 6509813789) (lf 1008913530458210348) (lf 7674737348549831868472) (lf 6509813789)) (node (lf 12819292319) (lf 139648580960286) (lf 12819292319) (lf 12819292319)) (node (lf 6510321693) (lf 1130531059349127182) (lf 6510321693) (lf 6510321693))) (node (node (lf 7305658333200028598407) (lf 3408159) (lf 7674593213570546450452) (lf 7305658333200028598407)) (node (lf 11745468587) (lf 1008922875703066708) (lf 11745468587) (lf 11745468587)) (node (lf 4899528773) (lf 9371900848231422787630) (lf 4899528773) (lf 4899528773)) (node (lf 7047258149) (lf 1062939682415673380) (lf 7047258149) (lf 7047258149))) (node (node (lf 114358739894408) (lf 3408215) (lf 7674593222366639472676) (lf 114358739894408)) (node (lf 8929043885775664726162) (lf 7822230218754297856024) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 8117504253868195217548) (lf 9371864829330008408128) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 132507057823949) (lf 1062950677531951160) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 118209782210711) (lf 783715955561054232) (lf 7305739406784581795878) (lf 118209782210711)) (node (lf 4362543129) (lf 8264952078723155656732) (lf 4362543129) (lf 4362543129)) (node (lf 134704470319301) (lf 747682759421771784) (lf 134704470319301) (lf 134704470319301)) (node (lf 9445818464107210014928) (lf 6124958618387998687240) (lf 9445818464107210014928) (lf 9445818464107210014928)))) (node (node (node (lf 1204363) (lf 17249067201) (lf 9445624755439914237964) (lf 1204363)) (node (lf 1400995) (lf 954862087988478004) (lf 8707755023276515573828) (lf 1400995)) (node (lf 1153027620231151800) (lf 7896071249239915102252) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 8523603999) (lf 1130512368053829652) (lf 8523603999) (lf 8523603999))) (node (node (lf 13624254603) (lf 3457325) (lf 7305793440084505690132) (lf 13624254603)) (node (lf 130303739125901) (lf 1144037461594194016) (lf 130303739125901) (lf 130303739125901)) (node (lf 57729796874249) (lf 8855301945472603127860) (lf 57729796874249) (lf 57729796874249)) (node (lf 15369543845) (lf 828753601303609382) (lf 15369543845) (lf 15369543845))) (node (node (lf 46732801155093) (lf 3178857) (lf 1153011673150652452) (lf 46732801155093)) (node (lf 134702591025317) (lf 7822320290746845429784) (lf 134702591025317) (lf 134702591025317)) (node (lf 999913480043151502) (lf 8265060189303468556360) (lf 999913480043151502) (lf 999913480043151502)) (node (lf 132507192090799) (lf 1071964473856475204) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 31337759301641) (lf 734173611149213724) (lf 9445669805729839185958) (lf 31337759301641)) (node (lf 417835) (lf 8855355975473992138780) (lf 417835) (lf 417835)) (node (lf 65426780905495) (lf 1071941932593037320) (lf 65426780905495) (lf 65426780905495)) (node (lf 1675403390463148084) (lf 6789140484234552836104) (lf 1675403390463148084) (lf 1675403390463148084)))) (node (node (node (lf 9463472261) (lf 3449251) (lf 8560027918612425900046) (lf 9463472261)) (node (lf 3691372583) (lf 918839888039215168) (lf 9445777909713082318918) (lf 3691372583)) (node (lf 97926681115943860034904130) (lf 117659287601196) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 1153045214564942032) (lf 1130504671606538262) (lf 1153045214564942032) (lf 1153045214564942032))) (node (node (lf 13758472325) (lf 3473723) (lf 9076536757075279380502) (lf 13758472325)) (node (lf 61026049777679) (lf 7895909108658213191704) (lf 61026049777679) (lf 61026049777679)) (node (lf 1044945627757707400) (lf 9371954894725486215220) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 15638257831) (lf 1107976778201088038) (lf 15638257831) (lf 15638257831))) (node (node (lf 99516339626117) (lf 3342703) (lf 7674737337554715590692) (lf 99516339626117)) (node (lf 93694038668630720082395158) (lf 131951596797976) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 15101206733) (lf 139651399532616) (lf 15101206733) (lf 15101206733)) (node (lf 62129856946281) (lf 1044949473161969744) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 828746454143238280) (lf 963859940924637212) (lf 891820483057057840) (lf 828746454143238280)) (node (lf 2056347) (lf 94568603549726) (lf 2056347) (lf 2056347)) (node (lf 5839069209) (lf 137998104920076) (lf 5839069209) (lf 5839069209)) (node (lf 17114783987) (lf 9445480638052814864392) (lf 17114783987) (lf 17114783987)))) (node (node (node (lf 1543626759) (lf 3211535) (lf 8707908115977032499214) (lf 1543626759)) (node (lf 7046897703) (lf 954873085252239432) (lf 7046897703) (lf 7046897703)) (node (lf 12027736550504451858498) (lf 7896071250339426730030) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 1990885) (lf 90163174998043) (lf 1990885) (lf 1990885))) (node (node (lf 1171595) (lf 3211591) (lf 8707691947592964833302) (lf 1171595)) (node (lf 35737416622125) (lf 7379472332187444281368) (lf 35737416622125) (lf 35737416622125)) (node (lf 59928820162573) (lf 8265105215404137693238) (lf 59928820162573) (lf 59928820162573)) (node (lf 16175145161) (lf 130852286480432) (lf 16175145161) (lf 16175145161))) (node (node (lf 84023517546404981246148614) (lf 3219847) (lf 9003074047650059616292) (lf 84023517546404981246148614)) (node (lf 7010591510958326464662) (lf 6420241642551826022428) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 16174948553) (lf 8855446079352376918102) (lf 16174948553) (lf 16174948553)) (node (lf 70926084153425) (lf 1130537662458789992) (lf 70926084153425) (lf 70926084153425))) (node (node (lf 846763051944411276) (lf 954870333990141982) (lf 1062977062656868400) (lf 846763051944411276)) (node (lf 1564735) (lf 105563719991326) (lf 1564735) (lf 1564735)) (node (lf 1810635) (lf 1153006726154289164) (lf 1810635) (lf 1810635)) (node (lf 16577798329) (lf 7305793433487435923464) (lf 16577798329) (lf 16577798329))))) (node (node (node (node (lf 548871) (lf 9445881521099734106334) (lf 8560027917512914272268) (lf 548871)) (node (lf 4362313753) (lf 11543273516) (lf 8560226100085774745656) (lf 4362313753)) (node (lf 17114325151) (lf 8264925065921484406828) (lf 17114325151) (lf 17114325151)) (node (lf 15101305045) (lf 1130538755930636302) (lf 15101305045) (lf 15101305045))) (node (node (lf 10268778631) (lf 3277089) (lf 882786895388868628) (lf 10268778631)) (node (lf 15772016811) (lf 14228676692) (lf 15772016811) (lf 15772016811)) (node (lf 44535120453641) (lf 123156980039726) (lf 44535120453641) (lf 44535120453641)) (node (lf 7852564549) (lf 1098968479434702884) (lf 7852564549) (lf 7852564549))) (node (node (lf 1204243) (lf 3211609) (lf 9002758795676143108132) (lf 1204243)) (node (lf 64325255864357) (lf 9371756720948718764056) (lf 64325255864357) (lf 64325255864357)) (node (lf 8707854109071898083468) (lf 116561118134336) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 1080994218402152652) (lf 1107986673805738040) (lf 1080994218402152652) (lf 1080994218402152652))) (node (node (lf 7896026205551489900690) (lf 864774695835664408) (lf 9002839861568947552294) (lf 7896026205551489900690)) (node (lf 106115288719513) (lf 8264961085922410414108) (lf 106115288719513) (lf 106115288719513)) (node (lf 134704470204565) (lf 828747552714588168) (lf 134704470204565) (lf 134704470204565)) (node (lf 1153054011731804368) (lf 6124985639985762959368) (lf 1153054011731804368) (lf 1153054011731804368)))) (node (node (node (lf 7158066364012550996100) (lf 17248952513) (lf 6789068429939049660430) (lf 7158066364012550996100)) (node (lf 3020201989) (lf 13087703092) (lf 9445669822222513602628) (lf 3020201989)) (node (lf 140750441906360) (lf 7527172396562072010796) (lf 140750441906360) (lf 140750441906360)) (node (lf 15101321375) (lf 1130531059751780372) (lf 15101321375) (lf 15101321375))) (node (node (lf 1155085) (lf 3408175) (lf 8560181044298291658772) (lf 1155085)) (node (lf 130304812884109) (lf 17046986878) (lf 130304812884109) (lf 130304812884109)) (node (lf 128106595147973) (lf 8855337974269622157364) (lf 128106595147973) (lf 128106595147973)) (node (lf 7986815079) (lf 891803996086911014) (lf 7986815079) (lf 7986815079))) (node (node (lf 86321931657363) (lf 3309929) (lf 8560118002699601379364) (lf 86321931657363)) (node (lf 9002857885867424759972) (lf 9371846792941266337816) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1071978770662473870) (lf 7896161336625625464904) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 17114734831) (lf 1130538759554515012) (lf 17114734831) (lf 17114734831))) (node (node (lf 3825410069) (lf 878296495806578716) (lf 9076861025044543668262) (lf 3825410069)) (node (lf 1548459) (lf 116558702215196) (lf 1548459) (lf 1548459)) (node (lf 135804116066455) (lf 1107970729612066824) (lf 135804116066455) (lf 135804116066455)) (node (lf 16443662517) (lf 8707601867903835865096) (lf 16443662517) (lf 16443662517)))) (node (node (node (lf 10000375941) (lf 3178761) (lf 747675606690611214) (lf 10000375941)) (node (lf 1035927981531652258) (lf 963875884313002048) (lf 9445831952908610863174) (lf 1035927981531652258)) (node (lf 97926681115943859833552900) (lf 9371954890327439704108) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 140752589668560) (lf 1130512368188047382) (lf 140752589668560) (lf 140752589668560))) (node (node (lf 95118293049477) (lf 3375425) (lf 7674593214670058078230) (lf 95118293049477)) (node (lf 91277957943850287122169870) (lf 9371648634557661675544) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 1679563) (lf 7822284278442500816950) (lf 1679563) (lf 1679563)) (node (lf 16577781959) (lf 101165472088112) (lf 16577781959) (lf 16577781959))) (node (node (lf 7822122132367603810436) (lf 3195253) (lf 9076689887159191650340) (lf 7822122132367603810436)) (node (lf 93696104730989123407757334) (lf 6420178592157042720796) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 16174948553) (lf 116561923440716) (lf 16174948553) (lf 16174948553)) (node (lf 70926084202601) (lf 1071971070926241872) (lf 70926084202601) (lf 70926084202601))) (node (node (lf 101165338640520) (lf 1080971123422527516) (lf 1098986069003108400) (lf 101165338640520)) (node (lf 4362575917) (lf 7896017198347805163550) (lf 4362575917) (lf 4362575917)) (node (lf 6510157849) (lf 891797947766325260) (lf 6510157849) (lf 6510157849)) (node (lf 17114783959) (lf 936823494652854280) (lf 17114783959) (lf 17114783959)))) (node (node (node (lf 4764917767) (lf 3178773) (lf 9445408587055846572052) (lf 4764917767)) (node (lf 7046832165) (lf 1008916280780783688) (lf 7046832165) (lf 7046832165)) (node (lf 12027736550504384708614) (lf 7822320302841473335342) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 1990887) (lf 828752501791981604) (lf 1990887) (lf 1990887))) (node (node (lf 11745353871) (lf 3342663) (lf 7674728322658879438870) (lf 11745353871)) (node (lf 62126769446959) (lf 94568200896536) (lf 62126769446959) (lf 62126769446959)) (node (lf 100344827939109294114947084) (lf 123157516910646) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 16040960235) (lf 135250333057072) (lf 16040960235) (lf 16040960235))) (node (node (lf 118207768879251) (lf 3408255) (lf 9445831934216913190948) (lf 118207768879251)) (node (lf 9076653869361651826838) (lf 7895981168451274506268) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 16309199059) (lf 139652339056726) (lf 16309199059) (lf 16309199059)) (node (lf 111225898279995991999184944) (lf 1130534364192292972) (lf 111225898279995991999184944) (lf 111225898279995991999184944))) (node (node (lf 8117414155484147122316) (lf 10603749406) (lf 1071986461069115440) (lf 8117414155484147122316)) (node (lf 8523358271) (lf 109961766567966) (lf 8523358271) (lf 8523358271)) (node (lf 1827019) (lf 747682759824424974) (lf 1827019) (lf 1827019)) (node (lf 17248886969) (lf 9445615746041636225032) (lf 17248886969) (lf 17248886969))))) (node (node (node (node (lf 1106053) (lf 9408965512754617893054) (lf 1098955282677366796) (lf 1106053)) (node (lf 1297071879068287000) (lf 900815593925050414) (lf 9003074058645175894072) (lf 1297071879068287000)) (node (lf 4362543153) (lf 7822230229749414133804) (lf 4362543153) (lf 4362543153)) (node (lf 14832803997) (lf 747682760227078164) (lf 14832803997) (lf 14832803997))) (node (node (lf 13490004101) (lf 3326245) (lf 1098959680723877908) (lf 13490004101)) (node (lf 59926672416805) (lf 14362001475) (lf 59926672416805) (lf 59926672416805)) (node (lf 5436416069) (lf 7896026217641687826484) (lf 5436416069) (lf 5436416069)) (node (lf 16443580645) (lf 1107975676541976612) (lf 16443580645) (lf 16443580645))) (node (node (lf 14161191059) (lf 3342681) (lf 882795691481890852) (lf 14161191059)) (node (lf 93091568025198314593337380) (lf 8264961083723387158552) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 14027382927) (lf 117660629778496) (lf 14027382927) (lf 14027382927)) (node (lf 1067481769849749676) (lf 891820488761327684) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 1253401) (lf 918841536568459288) (lf 7674728331454972461094) (lf 1253401)) (node (lf 12953526453) (lf 7822284264148849655836) (lf 12953526453) (lf 12953526453)) (node (lf 1098995421161226388) (lf 891797947497889800) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 16443662547) (lf 9445399573259522048008) (lf 16443662547) (lf 16443662547)))) (node (node (node (lf 2483101701) (lf 3162371) (lf 9002677718788222386190) (lf 2483101701)) (node (lf 125905692565637) (lf 900819985864613942) (lf 8781713136357328388164) (lf 125905692565637)) (node (lf 614467) (lf 8855337969871575646252) (lf 614467) (lf 614467)) (node (lf 2089183) (lf 1153059503249293332) (lf 2089183) (lf 2089183))) (node (node (lf 9887797121270128132100) (lf 3359031) (lf 6125057705276382412822) (lf 9887797121270128132100)) (node (lf 1062952877763674252) (lf 6346382606463792283672) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 128106595147913) (lf 8265096207105371308084) (lf 128106595147913) (lf 128106595147913)) (node (lf 7449927751) (lf 1044926383417786406) (lf 7449927751) (lf 7449927751))) (node (node (lf 117108525670547) (lf 3260781) (lf 9076626836764408348708) (lf 117108525670547)) (node (lf 9002857885867424645268) (lf 7896161310237346398232) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 62128917192781) (lf 8265105225299742343240) (lf 62128917192781) (lf 62128917192781)) (node (lf 140203773485231) (lf 1044943975603830854) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 3825410057) (lf 819744752848519196) (lf 891813885987192880) (lf 3825410057)) (node (lf 1564843) (lf 8855446047466539712540) (lf 1564843) (lf 1564843)) (node (lf 1108003719927611542) (lf 1130481581190922252) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 16443416757) (lf 6789149491433807593480) (lf 16443416757) (lf 16443416757)))) (node (node (node (lf 13221666949) (lf 3326217) (lf 7674674275065304383502) (lf 13221666949)) (node (lf 3288653861) (lf 1008913531800387648) (lf 9076861048134287851600) (lf 3288653861)) (node (lf 117111478853765) (lf 7822239238048180518958) (lf 117111478853765) (lf 117111478853765)) (node (lf 942181) (lf 1130531059885998102) (lf 942181) (lf 942181))) (node (node (lf 1171471) (lf 3547567) (lf 1044917583901753366) (lf 1171471)) (node (lf 131404458746023) (lf 7379409281792660979736) (lf 131404458746023) (lf 131404458746023)) (node (lf 1663115) (lf 105565330604086) (lf 1663115) (lf 1663115)) (node (lf 1908841) (lf 108862053597232) (lf 1908841) (lf 1908841))) (node (node (lf 7822230220957885309060) (lf 3162487) (lf 8781587017975575740452) (lf 7822230220957885309060)) (node (lf 105015777091735) (lf 7379409283991684235292) (lf 105015777091735) (lf 105015777091735)) (node (lf 1974481) (lf 131955086458956) (lf 1974481) (lf 1974481)) (node (lf 70926084202545) (lf 1130538760359821392) (lf 70926084202545) (lf 70926084202545))) (node (node (lf 1286299) (lf 774708756708950046) (lf 1062958370958917680) (lf 1286299)) (node (lf 4094009373) (lf 8264961087021922041886) (lf 4094009373) (lf 4094009373)) (node (lf 1549291054145536024) (lf 1044920335097200652) (lf 1549291054145536024) (lf 1549291054145536024)) (node (lf 16577650871) (lf 1152996279987863560) (lf 16577650871) (lf 16577650871)))) (node (node (node (lf 11208302727) (lf 3162391) (lf 7305649324896429572116) (lf 11208302727)) (node (lf 3825606665) (lf 13423370312) (lf 3825606665) (lf 3825606665)) (node (lf 127008023060679) (lf 9371846805035894243374) (lf 127008023060679) (lf 127008023060679)) (node (lf 1925315) (lf 891802896575283236) (lf 1925315) (lf 1925315))) (node (node (lf 10671480967) (lf 3490125) (lf 8560226081394077073430) (lf 10671480967)) (node (lf 7583834161) (lf 7379481339386699038744) (lf 7583834161) (lf 7583834161)) (node (lf 121510062301381) (lf 7822320312737077985344) (lf 121510062301381) (lf 121510062301381)) (node (lf 16040943787) (lf 882806692436803640) (lf 16040943787) (lf 16040943787))) (node (node (lf 100615582834823) (lf 3539327) (lf 936839987327270950) (lf 100615582834823)) (node (lf 3825655861) (lf 9371720694350722990108) (lf 3825655861) (lf 3825655861)) (node (lf 16309182611) (lf 139654083887216) (lf 16309182611) (lf 16309182611)) (node (lf 141303419363565) (lf 1130538762238869612) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 122608365592719) (lf 810742501865848876) (lf 1153052355081388080) (lf 122608365592719)) (node (lf 4228243487) (lf 8855392005370522796062) (lf 4228243487) (lf 4228243487)) (node (lf 2056403) (lf 828747553117241358) (lf 2056403) (lf 2056403)) (node (lf 140753864818872) (lf 9445624753240890982408) (lf 140753864818872) (lf 140753864818872))))) (node (node (node (node (lf 1597573) (lf 70927023611969) (lf 9445561705045130936332) (lf 1597573)) (node (lf 303139) (lf 11677491246) (lf 9445804923614265196600) (lf 303139)) (node (lf 96718788228421268288241712) (lf 8264961094718503436332) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 8523620447) (lf 828747553519894548) (lf 8523620447) (lf 8523620447))) (node (node (lf 1138699) (lf 3457321) (lf 8707691946493453205524) (lf 1138699)) (node (lf 90673421184014633310388236) (lf 1080987068958376032) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 4899512329) (lf 7527136372163099492404) (lf 4899512329) (lf 4899512329)) (node (lf 15906676933) (lf 1153059504323035172) (lf 15906676933) (lf 15906676933))) (node (node (lf 1220629) (lf 3318163) (lf 1062939679261065252) (lf 1220629)) (node (lf 134702322573477) (lf 7822284261949826400280) (lf 134702322573477) (lf 134702322573477)) (node (lf 16040845511) (lf 131954281152576) (lf 16040845511) (lf 16040845511)) (node (lf 13503521126143666995246) (lf 1044942876092203076) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 1677910037) (lf 1008913529116033048) (lf 7674737338654227218470) (lf 1677910037)) (node (lf 499763) (lf 105563585773596) (lf 499763) (lf 499763)) (node (lf 6376054807) (lf 1044920334828765192) (lf 6376054807) (lf 6376054807)) (node (lf 9224480056519836713138) (lf 8559964864919107715080) (lf 9224480056519836713138) (lf 9224480056519836713138)))) (node (node (node (lf 4630618117) (lf 3260675) (lf 6789140487533087719438) (lf 4630618117)) (node (lf 1026915284114751620) (lf 12214362166) (lf 8560226107782356140102) (lf 1026915284114751620)) (node (lf 1663171) (lf 112161729380396) (lf 1663171) (lf 1663171)) (node (lf 8657838161) (lf 747680009770287126) (lf 8657838161) (lf 8657838161))) (node (node (lf 13758472331) (lf 3506487) (lf 7305649325995941199894) (lf 13758472331)) (node (lf 26941189316623) (lf 7084252369413516525592) (lf 26941189316623) (lf 26941189316623)) (node (lf 128107132035209) (lf 117659824472116) (lf 128107132035209) (lf 128107132035209)) (node (lf 6912794663) (lf 1071947981182058534) (lf 6912794663) (lf 6912794663))) (node (node (lf 117108525703317) (lf 3211631) (lf 8560172045895129923620) (lf 117108525703317)) (node (lf 65424767508519) (lf 8265105198911463276568) (lf 65424767508519) (lf 65424767508519)) (node (lf 1513271053890756684) (lf 123158724870216) (lf 1513271053890756684) (lf 1513271053890756684)) (node (lf 16040911023) (lf 1130534361642156102) (lf 16040911023) (lf 16040911023))) (node (node (lf 84122774184073) (lf 900809546141335580) (lf 1071957873766367280) (lf 84122774184073)) (node (lf 1466523) (lf 6420241643651337650206) (lf 1466523) (lf 1466523)) (node (lf 5839167561) (lf 1130493675819008012) (lf 5839167561) (lf 5839167561)) (node (lf 13798732086116386390102) (lf 8560036922513145774088) (lf 13798732086116386390102) (lf 13798732086116386390102)))) (node (node (node (lf 1006706695) (lf 3260685) (lf 7674737325460087685134) (lf 1006706695)) (node (lf 3825606695) (lf 13087801408) (lf 9076861061328427384936) (lf 3825606695)) (node (lf 8412634141899923931268) (lf 100067235512366) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 942187) (lf 1130537656955863062) (lf 942187) (lf 942187))) (node (node (lf 1215997190170861578) (lf 3260741) (lf 1107967979624464406) (lf 1215997190170861578)) (node (lf 1071952929991475342) (lf 6420241640352802766872) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 44535388921869) (lf 109963377180726) (lf 44535388921869) (lf 44535388921869)) (node (lf 132506789404873) (lf 127553751547952) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 47832447000599) (lf 3309943) (lf 8707908128071660404772) (lf 47832447000599)) (node (lf 100617327796375) (lf 8264852999531353325596) (lf 100617327796375) (lf 100617327796375)) (node (lf 15101206733) (lf 117661971955796) (lf 15101206733) (lf 15101206733)) (node (lf 62129722695729) (lf 1130533264412213352) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 1286173) (lf 864780749256523806) (lf 1062963868517138480) (lf 1286173)) (node (lf 12685058221) (lf 7527136360068471586846) (lf 12685058221) (lf 12685058221)) (node (lf 1007691) (lf 1071941932861472780) (lf 1007691) (lf 1007691)) (node (lf 16577896681) (lf 8560117987306438590472) (lf 16577896681) (lf 16577896681)))) (node (node (node (lf 13355835527) (lf 3375389) (lf 9076536755975767752724) (lf 13355835527)) (node (lf 10920724719606016802824) (lf 1080976073842098252) (lf 10920724719606016802824) (lf 10920724719606016802824)) (node (lf 127008023044231) (lf 112161863598126) (lf 127008023044231) (lf 127008023044231)) (node (lf 1876069) (lf 1044925280483049499) (lf 1876069) (lf 1876069))) (node (node (lf 14026924169) (lf 3244369) (lf 747687701318516772) (lf 14026924169)) (node (lf 12148170899) (lf 95667712540696) (lf 12148170899) (lf 12148170899)) (node (lf 130306960629957) (lf 9371846814931498893376) (lf 130306960629957) (lf 130306960629957)) (node (lf 110016382146554406048989228) (lf 936849887965347896) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 118208171532435) (lf 878287699444989976) (lf 1098969576328527910) (lf 118208171532435)) (node (lf 3825655833) (lf 8264925057125391384604) (lf 3825655833) (lf 3825655833)) (node (lf 7852433477) (lf 698139315229851656) (lf 7852433477) (lf 7852433477)) (node (lf 141303419363537) (lf 1153059509691744372) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 999903581552459918) (lf 918828892922937388) (lf 7674728341350577111096) (lf 999903581552459918)) (node (lf 12953575599) (lf 117658348077086) (lf 12953575599) (lf 12953575599)) (node (lf 9224371956932425629850) (lf 891797947900542990) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 2056427) (lf 9076842994153359736840) (lf 2056427) (lf 2056427)))))) (node (node (node (node (node (lf 90117) (lf 115457138711704186097745982) (lf 9445831918823750402056) (lf 90117)) (node (lf 4362330137) (lf 1080958479508570156) (lf 8560181064089500958776) (lf 4362330137)) (node (lf 17114325175) (lf 7379481350381815316524) (lf 17114325175) (lf 17114325175)) (node (lf 6241820749) (lf 1062934733740933134) (lf 6241820749) (lf 6241820749))) (node (node (lf 1122313) (lf 3440927) (lf 8707610881700160389140) (lf 1122313)) (node (lf 11611234443) (lf 1008922877850550356) (lf 11611234443) (lf 11611234443)) (node (lf 57729259987013) (lf 8265105211006091182126) (lf 57729259987013) (lf 57729259987013)) (node (lf 7852630117) (lf 1130533259848810532) (lf 7852630117) (lf 7852630117))) (node (node (lf 13959807116) (lf 3424599) (lf 8560036937906308562980) (lf 13959807116)) (node (lf 1482805) (lf 8264952076524132401176) (lf 1482805) (lf 1482805)) (node (lf 8707800064226900869260) (lf 7896161332227578953792) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 132507057823917) (lf 1130533261190987832) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 118209782145159) (lf 810737553325326360) (lf 7674674288259443916838) (lf 118209782145159)) (node (lf 106115288719541) (lf 98966515908636) (lf 106115288719541) (lf 106115288719541)) (node (lf 117112149942421) (lf 1130494775062216712) (lf 117112149942421) (lf 117112149942421)) (node (lf 1153054011731837160) (lf 7231763262812585050120) (lf 1153054011731837160) (lf 1153054011731837160)))) (node (node (node (lf 1335435) (lf 141304358904001) (lf 8707908114877520871436) (lf 1335435)) (node (lf 1466531) (lf 963869287243235380) (lf 9445624786226239815748) (lf 1466531)) (node (lf 1153027620231151800) (lf 8265006130714777223212) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 15101321431) (lf 936833944576983060) (lf 15101321431) (lf 15101321431))) (node (node (lf 11476787339) (lf 3506477) (lf 7674728321559367811092) (lf 11476787339)) (node (lf 103915460010125) (lf 16107462768) (lf 103915460010125) (lf 103915460010125)) (node (lf 7047028745) (lf 105565196386356) (lf 7047028745) (lf 7047028745)) (node (lf 9003074085041038983332) (lf 1130504672680280102) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 46732801187861) (lf 3211625) (lf 7231952429390097743908) (lf 46732801187861)) (node (lf 134702591025301) (lf 7896107267041817853976) (lf 134702591025301) (lf 134702591025301)) (node (lf 1071971074081079438) (lf 8855355999663247949896) (lf 1071971074081079438) (lf 1071971074081079438)) (node (lf 140203907735783) (lf 1130534361507938372) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 1677910025) (lf 711654507528044572) (lf 8707908129171172032550) (lf 1677910025)) (node (lf 94905178124558540946620442) (lf 112160655638556) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 103367511432038389123694614) (lf 1130534357481406472) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 13724904574675183108148) (lf 7231862342004387381256) (lf 13724904574675183108148) (lf 13724904574675183108148)))) (node (node (node (lf 10000343173) (lf 3482023) (lf 8781388847497343172622) (lf 10000343173)) (node (lf 88859811120685952352403462) (lf 918841539252813888) (lf 9076861042636729712710) (lf 88859811120685952352403462)) (node (lf 97926090784102505085681668) (lf 9371909854331165917228) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 123709958095056) (lf 882790749182656534) (lf 123709958095056) (lf 123709958095056))) (node (node (lf 11611119757) (lf 3506491) (lf 9445471638550141501462) (lf 11611119757)) (node (lf 91276186993368266130636814) (lf 8264843990133075312664) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 1044949476249747592) (lf 131953475846196) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 16577847527) (lf 1130538757541249062) (lf 16577847527) (lf 16577847527))) (node (node (lf 117108525670533) (lf 3375473) (lf 8560181053094384680996) (lf 117108525670533)) (node (lf 93696104730989123407855654) (lf 9372026936926361485336) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 16174948557) (lf 7896161338824648720460) (lf 16174948557) (lf 16174948557)) (node (lf 70926084202605) (lf 1130531063778312272) (lf 70926084202605) (lf 70926084202605))) (node (node (lf 84122707067016) (lf 963877533110681628) (lf 936856480001851440) (lf 84122707067016)) (node (lf 9224227824150015983770) (lf 7895990176750040891422) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 6510256201) (lf 828747552983023628) (lf 6510256201) (lf 6510256201)) (node (lf 16577880279) (lf 828737101985349640) (lf 16577880279) (lf 16577880279)))) (node (node (node (lf 2617368583) (lf 3244303) (lf 9076861011850404134926) (lf 2617368583)) (node (lf 7046750217) (lf 963880282359513160) (lf 7046750217) (lf 7046750217)) (node (lf 12027664485213765386246) (lf 8265006131814288850990) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 1876163) (lf 90170355744804) (lf 1876163) (lf 1876163))) (node (node (lf 10671480967) (lf 3227975) (lf 9002839852772854530070) (lf 10671480967)) (node (lf 62125695688749) (lf 7527046284777389129752) (lf 62125695688749) (lf 62125695688749)) (node (lf 59928551661581) (lf 117659958689846) (lf 59928551661581) (lf 59928551661581)) (node (lf 1080992019110461640) (lf 138004682096688) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 84023517546408279848181766) (lf 3416479) (lf 9076861023945032040484) (lf 84023517546408279848181766)) (node (lf 9076653869361651925158) (lf 7084324429206577840156) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 16175079633) (lf 123159664394326) (lf 16175079633) (lf 16175079633)) (node (lf 70926084153393) (lf 1130538761970434152) (lf 70926084153393) (lf 70926084153393))) (node (node (lf 990878240020267148) (lf 1008895937332641822) (lf 1071984262045827120) (lf 990878240020267148)) (node (lf 4362592311) (lf 7822320294045380313118) (lf 4362592311) (lf 4362592311)) (node (lf 2056413) (lf 698140415144149006) (lf 2056413) (lf 2056413)) (node (lf 17248985321) (lf 7674728314962298044424) (lf 17248985321) (lf 17248985321))))) (node (node (node (node (lf 155659) (lf 9445881521099734106302) (lf 747674507178983436) (lf 155659)) (node (lf 6509797401) (lf 13087637548) (lf 8707800052675719594040) (lf 6509797401)) (node (lf 9371810785588483047582) (lf 8855220876281263800364) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 15101305037) (lf 698140415546802196) (lf 15101305037) (lf 15101305037))) (node (node (lf 13490004103) (lf 3227941) (lf 936830091722620948) (lf 13490004103)) (node (lf 8633859947400709554314) (lf 1008923975214694486) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 7047028807) (lf 9371954891426951331886) (lf 7047028807) (lf 7047028807)) (node (lf 7852564517) (lf 1130537657895387172) (lf 7852564517) (lf 7852564517))) (node (node (lf 1543675923) (lf 3227993) (lf 9076545771971115532324) (lf 1543675923)) (node (lf 64325255864341) (lf 7379517368183718068248) (lf 64325255864341) (lf 64325255864341)) (node (lf 14027415751) (lf 9371900858127027437632) (lf 14027415751) (lf 14027415751)) (node (lf 1080994218402152620) (lf 1130538758749208632) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 7896026202252887867526) (lf 878307490654584856) (lf 9076626837863919976486) (lf 7896026202252887867526)) (node (lf 12953526455) (lf 100066027552796) (lf 12953526455) (lf 12953526455)) (node (lf 1098999269653364932) (lf 1130504670667014152) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 1153054011597586640) (lf 666607514862911496) (lf 1153054011597586640) (lf 1153054011597586640)))) (node (node (node (lf 1089541) (lf 17248821441) (lf 7231790287708884205582) (lf 1089541)) (node (lf 88255274414894044026257412) (lf 864791194952532022) (lf 8707908145663846449220) (lf 88255274414894044026257412)) (node (lf 1597507) (lf 7822320301741961707564) (lf 1597507) (lf 1597507)) (node (lf 1827031) (lf 1062934734143586324) (lf 1827031) (lf 1827031))) (node (node (lf 42334217805837) (lf 3440943) (lf 8560226080294565445652) (lf 42334217805837)) (node (lf 846771849111306380) (lf 17046683715) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 110514274869385) (lf 109963242962996) (lf 110514274869385) (lf 110514274869385)) (node (lf 7047274567) (lf 1130512369261789222) (lf 7047274567) (lf 7047274567))) (node (node (lf 99516071190675) (lf 3178861) (lf 8707691955289546227748) (lf 99516071190675)) (node (lf 9002857885867424759956) (lf 7822338305145354944536) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1712209) (lf 8265096218100487585864) (lf 1712209) (lf 1712209)) (node (lf 140203907735727) (lf 1153029267149291588) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 204821) (lf 783715955829489692) (lf 9445795906519405789222) (lf 204821)) (node (lf 1548443) (lf 9371900838335818137628) (lf 1548443) (lf 1548443)) (node (lf 1108007568553951430) (lf 1130538755527983112) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 134706483601589) (lf 9002749773083725561864) (lf 134706483601589) (lf 134706483601589)))) (node (node (node (lf 11074117765) (lf 3211529) (lf 7674593210272011567118) (lf 11074117765)) (node (lf 1035923583015338118) (lf 963875879145463872) (lf 8707908152260916215888) (lf 1035923583015338118)) (node (lf 117111747322053) (lf 9372026947921477763116) (lf 117111747322053) (lf 117111747322053)) (node (lf 140752589652176) (lf 936833944711200790) (lf 140752589652176) (lf 140752589652176))) (node (node (lf 112710479093893) (lf 3408193) (lf 8560036930209727168534) (lf 112710479093893)) (node (lf 91277957943850287122137102) (lf 6346391613663047041048) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 15772262603) (lf 7896071254737473241142) (lf 15772262603) (lf 15772262603)) (node (lf 16577781927) (lf 138001057775664) (lf 16577781927) (lf 16577781927))) (node (node (lf 7822230220957885309074) (lf 3277173) (lf 9445624768634053771300) (lf 7822230220957885309074)) (node (lf 93696104730988573316399126) (lf 6641539521041959993372) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 1712329) (lf 117661435084876) (lf 1712329) (lf 1712329)) (node (lf 62129856913489) (lf 1130534362313244752) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 101165338624136) (lf 10940022812) (lf 1153029265336860720) (lf 101165338624136)) (node (lf 4362575901) (lf 8264952079822667284510) (lf 4362575901) (lf 4362575901)) (node (lf 1549291054145634376) (lf 1130512367516958732) (lf 1549291054145634376) (lf 1549291054145634376)) (node (lf 17114783927) (lf 1044909887320358920) (lf 17114783927) (lf 17114783927)))) (node (node (node (lf 4765048839) (lf 3195157) (lf 6125057704176870785044) (lf 4765048839)) (node (lf 3825508361) (lf 1080973869248479267) (lf 3825508361) (lf 3825508361)) (node (lf 14430052551) (lf 8265042160611307880494) (lf 14430052551) (lf 14430052551)) (node (lf 1892547) (lf 1130504672546062372) (lf 1892547) (lf 1892547))) (node (node (lf 1302671) (lf 3424585) (lf 8560172038198548529174) (lf 1302671)) (node (lf 4362477613) (lf 9371720692151699734552) (lf 4362477613) (lf 4362477613)) (node (lf 114912724082885) (lf 9371954895824997842998) (lf 114912724082885) (lf 114912724082885)) (node (lf 15906726091) (lf 138005219033136) (lf 15906726091) (lf 15906726091))) (node (node (lf 87421443301511) (lf 3441023) (lf 828753594659766310) (lf 87421443301511)) (node (lf 9076653868811560468630) (lf 8264916049926136627228) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 14295916691) (lf 131956428636256) (lf 14295916691) (lf 14295916691)) (node (lf 111225898279995991998988336) (lf 1099008061853302892) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 1302559) (lf 13087522846) (lf 1099008059235991600) (lf 1302559)) (node (lf 4228309039) (lf 8265060166213724373022) (lf 4228309039) (lf 4228309039)) (node (lf 2056415) (lf 1130494775464869902) (lf 2056415) (lf 2056415)) (node (lf 140753999134952) (lf 7674737322161552801800) (lf 140753999134952) (lf 140753999134952))))) (node (node (node (node (lf 1138821) (lf 2105473) (lf 7231952416195958210572) (lf 1138821)) (node (lf 1297089471254331416) (lf 954870335063883822) (lf 9076861034940148318264) (lf 1297089471254331416)) (node (lf 70922862534705) (lf 7896017206044386557996) (lf 70922862534705) (lf 70922862534705)) (node (lf 14832738461) (lf 1130494775867523092) (lf 14832738461) (lf 14832738461))) (node (node (lf 110511187370117) (lf 3162407) (lf 1107966880112836628) (lf 110511187370117)) (node (lf 59926672416781) (lf 14362894422) (lf 59926672416781) (lf 59926672416781)) (node (lf 57729796874309) (lf 8264961099116549947444) (lf 57729796874309) (lf 57729796874309)) (node (lf 15638241477) (lf 1130538757407031332) (lf 15638241477) (lf 15638241477))) (node (node (lf 12013723795) (lf 3359067) (lf 891802890870849572) (lf 12013723795)) (node (lf 101716973740197) (lf 8855256894083166552088) (lf 101716973740197) (lf 101716973740197)) (node (lf 16040730767) (lf 9371909865326282195008) (lf 16040730767) (lf 16040730767)) (node (lf 1080994217999302828) (lf 1130512371275055172) (lf 1080994217999302828) (lf 1080994217999302828))) (node (node (lf 1677910037) (lf 954852741401444376) (lf 8560172046994641551398) (lf 1677910037)) (node (lf 12416622745) (lf 7896071240443822080028) (lf 12416622745) (lf 12416622745)) (node (lf 9003002017000365523092) (lf 1130512367248523272) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 16443662515) (lf 675614714117668872) (lf 16443662515) (lf 16443662515)))) (node (node (node (lf 4630585349) (lf 3187075) (lf 6051207674188580175886) (lf 4630585349)) (node (lf 125906229436549) (lf 954863187500105782) (lf 9076861041537218084932) (lf 125906229436549)) (node (lf 680003) (lf 109962706092076) (lf 680003) (lf 680003)) (node (lf 1826975) (lf 738675561106538518) (lf 1826975) (lf 1826975))) (node (node (lf 9887797121271134789636) (lf 3408183) (lf 738672805482364950) (lf 9887797121271134789636)) (node (lf 8707709974640019669132) (lf 6420169582758764707864) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 128107132035269) (lf 116560312827956) (lf 128107132035269) (lf 128107132035269)) (node (lf 7449927719) (lf 1130531060959739942) (lf 7449927719) (lf 7449927719))) (node (node (lf 117110136283283) (lf 3309933) (lf 9445561718239270469668) (lf 117110136283283)) (node (lf 1499191) (lf 8265096191712208519192) (lf 1499191) (lf 1499191)) (node (lf 62128917192777) (lf 8855401035659521736776) (lf 62128917192777) (lf 62128917192777)) (node (lf 16040943791) (lf 1130531063107223622) (lf 16040943791) (lf 16040943791))) (node (node (lf 204809) (lf 864780749122306076) (lf 936849882931986480) (lf 204809)) (node (lf 1564827) (lf 123155772080156) (lf 1564827) (lf 1564827)) (node (lf 1108007568553853078) (lf 698139315498287116) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 1103514964915290292) (lf 7231871349203642138632) (lf 1103514964915290292) (lf 1103514964915290292)))) (node (node (node (lf 13221798021) (lf 3178765) (lf 9445561706144642564110) (lf 13221798021)) (node (lf 3825524773) (lf 1080969474624847936) (lf 9445795929609149972560) (lf 3825524773)) (node (lf 117111747289221) (lf 7896026214343152943150) (lf 117111747289221) (lf 117111747289221)) (node (lf 876647) (lf 1062934734277804054) (lf 876647) (lf 876647))) (node (node (lf 9961448981879698046982) (lf 3178821) (lf 1062931982679670806) (lf 9961448981879698046982)) (node (lf 131403384938639) (lf 7895918115857467949080) (lf 131403384938639) (lf 131403384938639)) (node (lf 15772246155) (lf 7896107283534492270646) (lf 15772246155) (lf 15772246155)) (node (lf 7584161865) (lf 138001997414448) (lf 7584161865) (lf 7584161865))) (node (node (lf 1237015) (lf 3211639) (lf 9002947946860493013028) (lf 1237015)) (node (lf 101717107859607) (lf 7526983236581629083676) (lf 101717107859607) (lf 101717107859607)) (node (lf 123709085556937) (lf 139651667968076) (lf 123709085556937) (lf 123709085556937)) (node (lf 62129856716849) (lf 1153035864219058256) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 1302683) (lf 783715955963707422) (lf 1107994367903711280) (lf 1302683)) (node (lf 12953559221) (lf 100066161770526) (lf 12953559221) (lf 12953559221)) (node (lf 1549291054011318296) (lf 1130531059214909452) (lf 1549291054011318296) (lf 1549291054011318296)) (node (lf 140204310192311) (lf 7231952413996934955016) (lf 140204310192311) (lf 140204310192311)))) (node (node (node (lf 13355786375) (lf 3211543) (lf 7674584206371291693076) (lf 13355786375)) (node (lf 7046897713) (lf 1144024264971190339) (lf 7046897713) (lf 7046897713)) (node (lf 118210990497927) (lf 7822338317239982850094) (lf 118210990497927) (lf 118210990497927)) (node (lf 1925283) (lf 1130512369127571492) (lf 1925283) (lf 1925283))) (node (node (lf 11745353871) (lf 3539277) (lf 8707908120375079010326) (lf 11745353871)) (node (lf 1466419) (lf 7527055291976643887128) (lf 1466419) (lf 1466419)) (node (lf 130306155323589) (lf 7896107289032050409536) (lf 130306155323589) (lf 130306155323589)) (node (lf 9224444023324234301610) (lf 1130511270958104632) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 118207768879239) (lf 107212852977692) (lf 1044926379994775590) (lf 118207768879239)) (node (lf 31339772813337) (lf 7527055294175667142684) (lf 31339772813337) (lf 31339772813337)) (node (lf 8929188018558074372242) (lf 698134917183275016) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 132507192107217) (lf 1130537662861443182) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 855771350710796430) (lf 819749701120606252) (lf 1153055653616320560) (lf 855771350710796430)) (node (lf 8523341871) (lf 116558836432926) (lf 8523341871) (lf 8523341871)) (node (lf 1728667) (lf 1130504671069667342) (lf 1728667) (lf 1728667)) (node (lf 1040507) (lf 8560226073697495678984) (lf 1040507) (lf 1040507))))) (node (node (node (node (lf 1204359) (lf 70926084087873) (lf 7305793435686459179020) (lf 1204359)) (node (lf 319523) (lf 13087653934) (lf 9445831945212029468728) (lf 319523)) (node (lf 141300197744825) (lf 8855256905078282829868) (lf 141300197744825) (lf 141300197744825)) (node (lf 6510338079) (lf 1130504671472320532) (lf 6510338079) (lf 6510338079))) (node (node (lf 1006739467) (lf 3522857) (lf 8781478922788425629716) (lf 1006739467)) (node (lf 90673421238059478307651596) (lf 15033720928) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 57729259970569) (lf 7822284277342989189172) (lf 57729259970569) (lf 57729259970569)) (node (lf 15906676901) (lf 91269867372582) (lf 15906676901) (lf 15906676901))) (node (node (lf 29138736029715) (lf 3514795) (lf 1071946878650023972) (lf 29138736029715)) (node (lf 103916265447589) (lf 7896071238244798824472) (lf 103916265447589) (lf 103916265447589)) (node (lf 14966907023) (lf 9372026958916594040896) (lf 14966907023) (lf 14966907023)) (node (lf 13503584177088541540398) (lf 1130531062973005892) (lf 13503584177088541540398) (lf 13503584177088541540398))) (node (node (lf 1677910025) (lf 10939990040) (lf 8560226090190170095654) (lf 1677910025)) (node (lf 499755) (lf 7896107269240841109532) (lf 499755) (lf 499755)) (node (lf 7986667591) (lf 1130531058946473992) (lf 7986667591) (lf 7986667591)) (node (lf 2007157) (lf 9445408580458776805384) (lf 2007157) (lf 2007157)))) (node (node (node (lf 2483200005) (lf 3285391) (lf 7231862345302922264590) (lf 2483200005)) (node (lf 1026919682161262724) (lf 13087719478) (lf 8707800060372300988486) (lf 1026919682161262724)) (node (lf 1728707) (lf 7896161321232462676012) (lf 1728707) (lf 1728707)) (node (lf 794705) (lf 85222217875478) (lf 794705) (lf 794705))) (node (node (lf 95118293049483) (lf 3359035) (lf 7674584207470803320854) (lf 95118293049483)) (node (lf 61026184060967) (lf 7379400274593406222360) (lf 61026184060967) (lf 61026184060967)) (node (lf 1044949476249747652) (lf 9371909858729212428340) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 16040927463) (lf 1130534359494672422) (lf 16040927463) (lf 16040927463))) (node (node (lf 99516071190661) (lf 3260783) (lf 8707745998485074772004) (lf 99516071190661)) (node (lf 65424767508503) (lf 8855401009271242670104) (lf 65424767508503) (lf 65424767508503)) (node (lf 1513271053890756680) (lf 9371954905720602493000) (lf 1513271053890756680) (lf 1513271053890756680)) (node (lf 17114718383) (lf 1130537660177088582) (lf 17114718383) (lf 17114718383))) (node (node (lf 101715094462613) (lf 918841536836894748) (lf 1098979471933243440) (lf 101715094462613)) (node (lf 2056371) (lf 7084324430306089467934) (lf 2056371) (lf 2056371)) (node (lf 5839167513) (lf 747682759690207244) (lf 5839167513) (lf 5839167513)) (node (lf 13798732086116386258998) (lf 8707610875103090622472) (lf 13798732086116386258998) (lf 13798732086116386258998)))) (node (node (node (lf 1543577607) (lf 3293453) (lf 8560181040999756775438) (lf 1543577607)) (node (lf 3288653833) (lf 1144019866924638272) (lf 9076870070726705397868) (lf 3288653833)) (node (lf 8412670170696942895236) (lf 7379562416274619760686) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 106994141370981130044981282) (lf 1153059503383511062) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 1215997190170861574) (lf 3293509) (lf 1153003976569258006) (lf 1215997190170861574)) (node (lf 1071961176664260750) (lf 6641602569237720039448) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 59928551710733) (lf 9371846809433940754486) (lf 59928551710733) (lf 59928551710733)) (node (lf 15638257865) (lf 138004279394352) (lf 15638257865) (lf 15638257865))) (node (node (lf 47832447049751) (lf 3342711) (lf 8781695104366632828964) (lf 47832447049751)) (node (lf 135801968418967) (lf 8855148809891132719132) (lf 135801968418967) (lf 135801968418967)) (node (lf 16174948557) (lf 123159530176596) (lf 16174948557) (lf 16174948557)) (node (lf 70926084186193) (lf 1071984265065775208) (lf 70926084186193) (lf 70926084186193))) (node (node (lf 1946329101) (lf 878307491057238046) (lf 1071971067906097200) (lf 1946329101)) (node (lf 12685058205) (lf 7896071241543333707806) (lf 12685058205) (lf 12685058205)) (node (lf 104576584825608356753915930) (lf 1130534357749841932) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 16577896633) (lf 8707691939896383438856) (lf 16577896633) (lf 16577896633)))) (node (node (node (lf 11208417415) (lf 3391773) (lf 747678905225494548) (lf 11208417415)) (node (lf 10920940896786177097736) (lf 13691543628) (lf 10920940896786177097736) (lf 10920940896786177097736)) (node (lf 8486466154191170060422) (lf 7896161322331974303790) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7315726437) (lf 1044925283906158628) (lf 7315726437) (lf 7315726437))) (node (node (lf 14026907785) (lf 3260753) (lf 6789149506826970382372) (lf 14026907785)) (node (lf 16308936883) (lf 9371729699350954491928) (lf 16308936883) (lf 16308936883)) (node (lf 121509793800333) (lf 7822338327135587500096) (lf 121509793800333) (lf 121509793800333)) (node (lf 132507057873101) (lf 1130517868027969592) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 118209782145171) (lf 734173610880778264) (lf 1107976775717486630) (lf 118209782145171)) (node (lf 4362543157) (lf 8855220867485170778140) (lf 4362543157) (lf 4362543157)) (node (lf 5704818709) (lf 698140414741495816) (lf 5704818709) (lf 5704818709)) (node (lf 141303419347177) (lf 1153059509825962102) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 8191210140077751713934) (lf 918841537910636588) (lf 8560172056890246201400) (lf 8191210140077751713934)) (node (lf 12953575583) (lf 8855446048566051340318) (lf 12953575583) (lf 12953575583)) (node (lf 1810525) (lf 1130512367651176462) (lf 1810525) (lf 1810525)) (node (lf 2089087) (lf 9445777875628221857800) (lf 2089087) (lf 2089087)))))) (node (node (node (node (node (lf 155653) (lf 115457101795695841518534718) (lf 738667307924226060) (lf 155653)) (node (lf 6509813785) (lf 1080971124496269356) (lf 8707755016679445807160) (lf 6509813785)) (node (lf 12819226783) (lf 7527055302971760164908) (lf 12819226783) (lf 12819226783)) (node (lf 6241820701) (lf 1130534357884059662) (lf 6241820701) (lf 6241820701))) (node (node (lf 4899151881) (lf 3490079) (lf 9002758786880050085908) (lf 4899151881)) (node (lf 15772000427) (lf 14228414548) (lf 15772000427) (lf 15772000427)) (node (lf 40136939708425) (lf 117659421818926) (lf 40136939708425) (lf 40136939708425)) (node (lf 7315693637) (lf 1071946881670430756) (lf 7315693637) (lf 7315693637))) (node (node (lf 13959807112) (lf 3490135) (lf 8707610890496253411364) (lf 13959807112)) (node (lf 31339638579237) (lf 8855247886883911794712) (lf 31339638579237) (lf 31339638579237)) (node (lf 8707854109071898132620) (lf 8265096213702441074752) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 132507057627309) (lf 1130534360702631992) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 6715326495144419672198) (lf 819744752580083736) (lf 8560118003799113007142) (lf 6715326495144419672198)) (node (lf 101717107974297) (lf 7822239228152575868956) (lf 101717107974297) (lf 101717107974297)) (node (lf 134705007206597) (lf 85221278351368) (lf 134705007206597) (lf 134705007206597)) (node (lf 1085498367919587536) (lf 5534689829625983565832) (lf 1085498367919587536) (lf 1085498367919587536)))) (node (node (node (lf 1335443) (lf 141304358772929) (lf 9076861010750892507148) (lf 1335443)) (node (lf 1351717) (lf 1008905283517022260) (lf 8560226106682844512324) (lf 1351717)) (node (lf 140750441922748) (lf 8855301941074556616748) (lf 140750441922748) (lf 140750441922748)) (node (lf 1843423) (lf 1130517865612050452) (lf 1843423) (lf 1843423))) (node (node (lf 13624270987) (lf 3522861) (lf 8560172037099036901396) (lf 13624270987)) (node (lf 130304812884133) (lf 16107044931) (lf 130304812884133) (lf 130304812884133)) (node (lf 99135754491495030974873608) (lf 7822320306140008218676) (lf 99135754491495030974873608) (lf 99135754491495030974873608)) (node (lf 1892455) (lf 882796796832153638) (lf 1892455) (lf 1892455))) (node (node (lf 83418980732527781374738436) (lf 3228009) (lf 7305739405685070168100) (lf 83418980732527781374738436)) (node (lf 134702322458773) (lf 8265042148516679974936) (lf 134702322458773) (lf 134702322458773)) (node (lf 1071978771065159822) (lf 112163608428616) (lf 1071978771065159822) (lf 1071978771065159822)) (node (lf 16175194343) (lf 1098986071620747332) (lf 16175194343) (lf 16175194343))) (node (node (lf 3825410071) (lf 878288799225069596) (lf 9076843010646034153510) (lf 3825410071)) (node (lf 1564861) (lf 7896161312436369653788) (lf 1564861) (lf 1564861)) (node (lf 135804116164807) (lf 1098963530357309448) (lf 135804116164807) (lf 135804116164807)) (node (lf 1675403389523623988) (lf 7305649318299359805448) (lf 1675403389523623988) (lf 1675403389523623988)))) (node (node (node (lf 11074084997) (lf 3514795) (lf 9076536752677232869390) (lf 11074084997)) (node (lf 100617059360903) (lf 954868685058244672) (lf 9445795924111591833670) (lf 100617059360903)) (node (lf 97926681079912863791333380) (lf 8855446056262632734764) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 140752589668572) (lf 1130511268676403222) (lf 140752589668572) (lf 140752589668572))) (node (node (lf 13758603405) (lf 3522875) (lf 747680004737122326) (lf 13758603405)) (node (lf 91277957943850287122169894) (lf 8855139800492854706200) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 1044949476249731208) (lf 139650057355316) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 16040911047) (lf 1153012774474874918) (lf 16040911047) (lf 16040911047))) (node (node (lf 117110136348821) (lf 3457393) (lf 8707755005684329529380) (lf 117110136348821)) (node (lf 93696104730989123407855638) (lf 139648178307096) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1712333) (lf 8265096220299510841420) (lf 1712333) (lf 1712333)) (node (lf 62129856946257) (lf 1062963871671484496) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 101165338640532) (lf 1008895937198424092) (lf 1044942872669356080) (lf 101165338640532)) (node (lf 1548349) (lf 8264925058224903012382) (lf 1548349) (lf 1548349)) (node (lf 6510256153) (lf 882790748511567884) (lf 6510256153) (lf 6510256153)) (node (lf 16577880247) (lf 882780298319101960) (lf 16577880247) (lf 16577880247)))) (node (node (node (lf 4764852231) (lf 3260687) (lf 675621311187435540) (lf 4764852231)) (node (lf 3825606693) (lf 963880284506996808) (lf 3825606693) (lf 3825606693)) (node (lf 12027736542807803314182) (lf 105564793733166) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 1876131) (lf 90168208261156) (lf 1876131) (lf 1876131))) (node (node (lf 11745222791) (lf 3260743) (lf 9445561710542689075222) (lf 11745222791)) (node (lf 4362477615) (lf 7895981166252251250712) (lf 4362477615) (lf 4362477615)) (node (lf 100344827939109294114947140) (lf 9371909859828724056118) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 1925227) (lf 134150821412912) (lf 1925227) (lf 1925227))) (node (node (lf 87421443301523) (lf 3359103) (lf 9445795905419894161444) (lf 87421443301523)) (node (lf 9076653869361651925142) (lf 7527046286976412385308) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 5839167571) (lf 9371954913417183887446) (lf 5839167571) (lf 5839167571)) (node (lf 62129454063665) (lf 1153059508886437992) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 990895282651873428) (lf 1008913529518686238) (lf 1099005860212703280) (lf 990895282651873428)) (node (lf 4362592303) (lf 7896107270340352737310) (lf 4362592303) (lf 4362592303)) (node (lf 1810587) (lf 738675560569667598) (lf 1810587) (lf 1810587)) (node (lf 17248985273) (lf 8560172030501967134728) (lf 17248985273) (lf 17248985273))))) (node (node (node (node (lf 286731) (lf 9445881521099733975230) (lf 828739301008605196) (lf 286731)) (node (lf 6510092317) (lf 1144008874291871788) (lf 9445669815625443835960) (lf 6510092317)) (node (lf 1581121) (lf 95669054717996) (lf 1581121) (lf 1581121)) (node (lf 15101304989) (lf 738675560972320788) (lf 15101304989) (lf 15101304989))) (node (node (lf 110511187370119) (lf 3260709) (lf 1044916484390125588) (lf 110511187370119)) (node (lf 1417261) (lf 1008923977362178134) (lf 1417261) (lf 1417261)) (node (lf 4899528713) (lf 131953073193006) (lf 4899528713) (lf 4899528713)) (node (lf 6778560549) (lf 1107975676205760539) (lf 6778560549) (lf 6778560549))) (node (node (lf 10134659219) (lf 3277145) (lf 9445480653445977653284) (lf 10134659219)) (node (lf 64324987297813) (lf 7527091320773662916632) (lf 64324987297813) (lf 64324987297813)) (node (lf 14966988999) (lf 8265105220901695832128) (lf 14966988999) (lf 14966988999)) (node (lf 8855504637150434525356) (lf 1153022670079524920) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 7896026205551489900678) (lf 900809545872900120) (lf 9445561719338782097446) (lf 7896026205551489900678)) (node (lf 12416639129) (lf 7379562406379015110684) (lf 12416639129) (lf 12416639129)) (node (lf 990909030104334484) (lf 882790748243132424) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 1990771) (lf 6789068426640514777096) (lf 1990771) (lf 1990771)))) (node (node (node (lf 872488965) (lf 141303419248833) (lf 7674512145478718750734) (lf 872488965)) (node (lf 99517413499013) (lf 864791188510081078) (lf 8781695121958818873412) (lf 99517413499013)) (node (lf 565315) (lf 7896107278036934131756) (lf 565315) (lf 565315)) (node (lf 17114587351) (lf 1071941933398343700) (lf 17114587351) (lf 17114587351))) (node (node (lf 9887652997285959254020) (lf 3457327) (lf 9003074038853966594068) (lf 9887652997285959254020)) (node (lf 1062952877763674276) (lf 17047249022) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 128107132035271) (lf 8855355988668131672116) (lf 128107132035271) (lf 128107132035271)) (node (lf 7047274535) (lf 936839992360697894) (lf 7047274535) (lf 7047274535))) (node (node (lf 117108257235091) (lf 3195245) (lf 8781478931584518651940) (lf 117108257235091)) (node (lf 9002839869819446395028) (lf 112160387203096) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 53331750395977) (lf 8855392028460266979400) (lf 53331750395977) (lf 53331750395977)) (node (lf 16175194287) (lf 1153059506470518852) (lf 16175194287) (lf 16175194287))) (node (node (lf 1677893641) (lf 878297595318222876) (lf 9445831935316424818726) (lf 1677893641)) (node (lf 2056381) (lf 117658213859356) (lf 2056381) (lf 2056381)) (node (lf 999917328870719638) (lf 1153006725885853704) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 16443547861) (lf 9445471630853560107016) (lf 16443547861) (lf 16443547861)))) (node (node (node (lf 13221601413) (lf 3227913) (lf 828740400520232974) (lf 13221601413)) (node (lf 1035927981061849222) (lf 963877535526600768) (lf 8781695128555888640080) (lf 1035927981061849222)) (node (lf 112713432342661) (lf 139649520484396) (lf 112713432342661) (lf 112713432342661)) (node (lf 843877) (lf 1130517865746268182) (lf 843877) (lf 843877))) (node (node (lf 112711552966797) (lf 3473729) (lf 828744798566744086) (lf 112711552966797)) (node (lf 131403384971431) (lf 6420178589958019465240) (lf 131403384971431) (lf 131403384971431)) (node (lf 13758980235) (lf 8265006136212335362102) (lf 13758980235) (lf 13758980235)) (node (lf 15503777959) (lf 107762541953072) (lf 15503777959) (lf 15503777959))) (node (node (lf 7822230218758660702340) (lf 3309941) (lf 8560226089090658467876) (lf 7822230218758660702340)) (node (lf 101717107957927) (lf 6715326497336932417564) (lf 101717107957927) (lf 101717107957927)) (node (lf 16175079633) (lf 8855446073854818779212) (lf 16175079633) (lf 16175079633)) (node (lf 62129856913457) (lf 1098992668690514000) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 237595) (lf 10469531676) (lf 936857579513495600) (lf 237595)) (node (lf 4094074925) (lf 8855247890182446678046) (lf 4094074925) (lf 4094074925)) (node (lf 1549291054145634328) (lf 936833944040112140) (lf 1549291054145634328) (lf 1549291054145634328)) (node (lf 16577781975) (lf 1062924286098276360) (lf 16577781975) (lf 16577781975)))) (node (node (node (lf 9597689991) (lf 3277077) (lf 738671705970737172) (lf 9597689991)) (node (lf 7046897701) (lf 13423108168) (lf 7046897701) (lf 7046897701)) (node (lf 15503794375) (lf 8855337970971087274030) (lf 15503794375) (lf 15503794375)) (node (lf 1892515) (lf 882795697320525860) (lf 1892515) (lf 1892515))) (node (node (lf 1433743) (lf 3539273) (lf 7674737329858134196246) (lf 1433743)) (node (lf 7583703085) (lf 6641611576436974796824) (lf 7583703085) (lf 7583703085)) (node (lf 130305886871749) (lf 131953610063926) (lf 130305886871749) (lf 130305886871749)) (node (lf 15906726059) (lf 140747891277872) (lf 15906726059) (lf 15906726059))) (node (node (lf 100615985504407) (lf 3473791) (lf 882796790993518630) (lf 100615985504407)) (node (lf 1515577) (lf 8855211860285916020764) (lf 1515577) (lf 1515577)) (node (lf 16309215443) (lf 9372026976508780085344) (lf 16309215443) (lf 16309215443)) (node (lf 111225898279995991730552880) (lf 1130537662727225452) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 2080563215) (lf 783720904101576748) (lf 1108015258624950320) (lf 2080563215)) (node (lf 4228309023) (lf 112160789856286) (lf 4228309023) (lf 4228309023)) (node (lf 1826971) (lf 85221681004558) (lf 1826971) (lf 1826971)) (node (lf 140753999134904) (lf 8560181037701221892104) (lf 140753999134904) (lf 140753999134904))))) (node (node (node (node (lf 1204357) (lf 70927023743073) (lf 7674674273965792755724) (lf 1204357)) (node (lf 1297089473536049176) (lf 1008901984982138926) (lf 9445795916415010439224) (lf 1297089473536049176)) (node (lf 8657575993) (lf 8264952087519248678956) (lf 8657575993) (lf 8657575993)) (node (lf 1008927826794610844) (lf 85222083657748) (lf 1008927826794610844) (lf 1008927826794610844))) (node (node (lf 13490135177) (lf 3260711) (lf 1153002877057630228) (lf 13490135177)) (node (lf 59926403915789) (lf 1144031966183538774) (lf 59926403915789) (lf 59926403915789)) (node (lf 44535120437257) (lf 100067638165556) (lf 44535120437257) (lf 44535120437257)) (node (lf 15638241445) (lf 1153011674963247140) (lf 15638241445) (lf 15638241445))) (node (node (lf 14161207443) (lf 3391835) (lf 936838887815643172) (lf 14161207443)) (node (lf 101716973740181) (lf 100065759117336) (lf 101716973740181) (lf 101716973740181)) (node (lf 16040681671) (lf 8855446067257749012544) (lf 16040681671) (lf 16040681671)) (node (lf 1957999) (lf 936856485035114564) (lf 1957999) (lf 1957999))) (node (node (lf 13745439023113) (lf 954870333587488792) (lf 8707745999584586399782) (lf 13745439023113)) (node (lf 12953526425) (lf 8265006121918684200988) (lf 12953526425) (lf 12953526425)) (node (lf 1098999269653250196) (lf 936833943771676680) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 16577880275) (lf 6789077433839769534472) (lf 16577880275) (lf 16577880275)))) (node (node (node (lf 1409392645) (lf 3195139) (lf 6125057700878335901710) (lf 1409392645)) (node (lf 810742502000967812) (lf 1008906383028650038) (lf 9445795923012080205892) (lf 810742502000967812)) (node (lf 1614019) (lf 7822338316140471222316) (lf 1614019) (lf 1614019)) (node (lf 17114587295) (lf 1130493676490096662) (lf 17114587295) (lf 17114587295))) (node (node (lf 10537246859) (lf 3424567) (lf 6789140491931134230550) (lf 10537246859)) (node (lf 1062952877763625100) (lf 6641530511643681980440) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 114912455598217) (lf 8265105214304626065460) (lf 114912455598217) (lf 114912455598217)) (node (lf 7986798663) (lf 1062940781927301158) (lf 7986798663) (lf 7986798663))) (node (node (lf 86321931657349) (lf 3342701) (lf 7305793448880598712356) (lf 86321931657349)) (node (lf 65424767508531) (lf 8855392002071987912728) (lf 65424767508531) (lf 65424767508531)) (node (lf 1513262256791060552) (lf 117661166649416) (lf 1513262256791060552) (lf 1513262256791060552)) (node (lf 17114718439) (lf 1062958374113345606) (lf 17114718439) (lf 17114718439))) (node (node (lf 466969) (lf 864776894858919964) (lf 1044936275599491120) (lf 466969)) (node (lf 2056383) (lf 131951865233436) (lf 2056383) (lf 2056383)) (node (lf 9076798001593970114710) (lf 698140415009931276) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2023543) (lf 7305658325498614562824) (lf 2023543) (lf 2023543)))) (node (node (node (lf 7231862348606289805445) (lf 3195149) (lf 7305793436785970806798) (lf 7231862348606289805445)) (node (lf 2617548809) (lf 12886237248) (lf 9445831958406169002064) (lf 2617548809)) (node (lf 8412670172896167502018) (lf 8264961095818015064110) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 942183) (lf 1130533258909286422) (lf 942183) (lf 942183))) (node (node (lf 1215988393071165446) (lf 3195205) (lf 1071939182068629526) (lf 1215988393071165446)) (node (lf 855780147877691534) (lf 8264852997332330070040) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 1679437) (lf 8265042165009354391606) (lf 1679437) (lf 1679437)) (node (lf 13282160193960349040712) (lf 114359611818032) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 30238650343447) (lf 3252619) (lf 9076734923155465437220) (lf 30238650343447)) (node (lf 135802102669479) (lf 7822131141761518780444) (lf 135802102669479) (lf 135802102669479)) (node (lf 14027432137) (lf 8265105231896812109908) (lf 14027432137) (lf 14027432137)) (node (lf 70926084186217) (lf 1153059507275825232) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 1269907) (lf 810737553727979550) (lf 1153030364848504880) (lf 1269907)) (node (lf 12953559213) (lf 9371765731446508404766) (lf 12953559213) (lf 12953559213)) (node (lf 778333) (lf 1062934733606715404) (lf 778333) (lf 778333)) (node (lf 9372058511608756486326) (lf 7305739390291907379208) (lf 9372058511608756486326) (lf 9372058511608756486326)))) (node (node (node (lf 10134610055) (lf 3277079) (lf 8560027921910960783380) (lf 10134610055)) (node (lf 7046832137) (lf 954875276826345507) (lf 7046832137) (lf 7046832137)) (node (lf 15503909063) (lf 7896125293534955274286) (lf 15503909063) (lf 15503909063)) (node (lf 1990819) (lf 936838892849070116) (lf 1990819) (lf 1990819))) (node (node (lf 9597722761) (lf 3178833) (lf 8781695096670051434518) (lf 9597722761)) (node (lf 3691421747) (lf 7822203197156533583896) (lf 3691421747) (lf 3691421747)) (node (lf 114912724033677) (lf 8265042170506912530496) (lf 114912724033677) (lf 114912724033677)) (node (lf 1941613) (lf 891813891691561016) (lf 1941613) (lf 1941613))) (node (node (lf 118209782161559) (lf 94568939282476) (lf 1062940778772693030) (lf 118209782161559)) (node (lf 4362543159) (lf 7822203199355556839452) (lf 4362543159) (lf 4362543159)) (node (lf 1744981) (lf 1130480481410842632) (lf 1744981) (lf 1744981)) (node (lf 141303419363561) (lf 1130538762373087342) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 999886538786652302) (lf 864785697394393132) (lf 1153056753127964720) (lf 999886538786652302)) (node (lf 8523341855) (lf 8265105202209998159902) (lf 8523341855) (lf 8523341855)) (node (lf 2056395) (lf 882790748645785614) (lf 2056395) (lf 2056395)) (node (lf 2089211) (lf 9445669789237164769288) (lf 2089211) (lf 2089211))))) (node (node (node (node (lf 1335431) (lf 17249067249) (lf 8560172032700990390284) (lf 1335431)) (node (lf 1351843) (lf 819754099167117364) (lf 7674737355146901635140) (lf 1351843)) (node (lf 141300197728441) (lf 100067101294636) (lf 141300197728441) (lf 141300197728441)) (node (lf 8523604055) (lf 882790749048438804) (lf 8523604055) (lf 8523604055))) (node (node (lf 9597722763) (lf 3375405) (lf 9002839851673342902292) (lf 9597722763)) (node (lf 90673421238059478307602444) (lf 15033172035) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 7047094345) (lf 7896071253637961613364) (lf 7047094345) (lf 7047094345)) (node (lf 16443547845) (lf 91267719888934) (lf 16443547845) (lf 16443547845))) (node (node (lf 29139004497941) (lf 3162467) (lf 1098968476816900132) (lf 29139004497941)) (node (lf 103916265447573) (lf 8265006119719660945432) (lf 103916265447573) (lf 103916265447573)) (node (lf 16040648847) (lf 139650862661696) (lf 16040648847) (lf 16040648847)) (node (lf 140203907735787) (lf 1062957274601717828) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 3825410071) (lf 10201096216) (lf 8707800042780114944038) (lf 3825410071)) (node (lf 516147) (lf 8855337961075482624028) (lf 516147) (lf 516147)) (node (lf 5839052823) (lf 1062934733338279944) (lf 5839052823) (lf 5839052823)) (node (lf 1675403390463279188) (lf 6125057697579801018376) (lf 1675403390463279188) (lf 1675403390463279188)))) (node (node (node (lf 4630683653) (lf 3318163) (lf 7305649321597894688782) (lf 4630683653)) (node (lf 8412526040113556504708) (lf 900825489529700416) (lf 9445669823322025230406) (lf 8412526040113556504708)) (node (lf 1613893) (lf 116559775957036) (lf 1613893) (lf 1613893)) (node (lf 1056865) (lf 137998776008726) (lf 1056865) (lf 1056865))) (node (node (lf 10537246853) (lf 3391803) (lf 8560027923010472411158) (lf 10537246853)) (node (lf 61026184060943) (lf 7526974227183351070744) (lf 61026184060943) (lf 61026184060943)) (node (lf 936859236700815496) (lf 8855446060660679245876) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 16577798375) (lf 1098969578946330662) (lf 16577798375) (lf 16577798375))) (node (node (lf 117108257235077) (lf 3285391) (lf 9076680879959936892964) (lf 117108257235077)) (node (lf 65424633258023) (lf 117657945423896) (lf 65424633258023) (lf 65424633258023)) (node (lf 12396716473473078755400) (lf 131954818023496) (lf 12396716473473078755400) (lf 12396716473473078755400)) (node (lf 9372026984762366017710) (lf 1130538759688732742) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 101715094462601) (lf 954852741669879836) (lf 1107986671322202160) (lf 101715094462601)) (node (lf 1400987) (lf 7895981169550786134046) (lf 1400987) (lf 1400987)) (node (lf 6510272585) (lf 1130494775330652172) (lf 6510272585) (lf 6510272585)) (node (lf 13798700558169410289718) (lf 9002758780282980319240) (lf 13798700558169410289718) (lf 13798700558169410289718)))) (node (node (node (lf 2617319431) (lf 3326221) (lf 8560226076996030562318) (lf 2617319431)) (node (lf 7046832167) (lf 918844286085726280) (lf 9076897092324469669996) (lf 7046832167)) (node (lf 8412670172895966150788) (lf 7527136368864564609070) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1892581) (lf 747687708499165220) (lf 1892581) (lf 1892581))) (node (node (lf 10671480971) (lf 3342661) (lf 7231952421693516349462) (lf 10671480971)) (node (lf 1071961176664227982) (lf 6715389545532692463640) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 59928820162629) (lf 112162400469046) (lf 59928820162629) (lf 59928820162629)) (node (lf 16175145189) (lf 129752774836272) (lf 16175145189) (lf 16175145189))) (node (node (lf 84022336846697872777953286) (lf 3449251) (lf 9076843009546522525732) (lf 84022336846697872777953286)) (node (lf 105015642742935) (lf 86871887822876) (lf 105015642742935) (lf 105015642742935)) (node (lf 132506252353737) (lf 131955623329876) (lf 132506252353737) (lf 132506252353737)) (node (lf 70926084186161) (lf 1130534363923857512) (lf 70926084186161) (lf 70926084186161))) (node (node (lf 85837127663780156267462668) (lf 900806791725080606) (lf 1098992666072973360) (lf 85837127663780156267462668)) (node (lf 12684992669) (lf 8265006123018195828766) (lf 12684992669) (lf 12684992669)) (node (lf 1827037) (lf 1098963530625744908) (lf 1827037) (lf 1827037)) (node (lf 17249001705) (lf 9002839845076273135624) (lf 17249001705) (lf 17249001705)))) (node (node (node (lf 13355901063) (lf 3473693) (lf 6789149498030877360148) (lf 13355901063)) (node (lf 1400875) (lf 13690830915) (lf 1400875) (lf 1400875)) (node (lf 1646665) (lf 8855392014166615818286) (lf 1646665) (lf 1646665)) (node (lf 7852597349) (lf 1044925281758674980) (lf 7852597349) (lf 7852597349))) (node (node (lf 9530605704) (lf 3293521) (lf 7231871364596804927524) (lf 9530605704)) (node (lf 12282388627) (lf 6715425574329711493144) (lf 12282388627) (lf 12282388627)) (node (lf 130305886822541) (lf 7896125303430559924288) (lf 130305886822541) (lf 130305886822541)) (node (lf 132507057873069) (lf 1044936279022436408) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 100615985488007) (lf 878288798956634136) (lf 1153012772662280230) (lf 100615985488007)) (node (lf 35737953542169) (lf 95667980976156) (lf 35737953542169) (lf 35737953542169)) (node (lf 7852433429) (lf 738675560167014408) (lf 7852433429) (lf 7852433429)) (node (lf 132507057856721) (lf 9445363544462503018504) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 2080612377) (lf 963864889196724268) (lf 8707746009480191049784) (lf 2080612377)) (node (lf 17114341567) (lf 123155906297886) (lf 17114341567) (lf 17114341567)) (node (lf 6510321749) (lf 1130517865209397262) (lf 6510321749) (lf 6510321749)) (node (lf 70927023792239) (lf 9076861008551869251592) (lf 70927023792239) (lf 70927023792239)))))) (node (node (node (node (node (lf 155655) (lf 141304358887615) (lf 7674584201973245181964) (lf 155655)) (node (lf 6510092319) (lf 11544059948) (lf 9445624779629170049080) (lf 6510092319)) (node (lf 17114325167) (lf 7822203208151649861676) (lf 17114325167) (lf 17114325167)) (node (lf 6241755165) (lf 1130537656418992142) (lf 6241755165) (lf 6241755165))) (node (node (lf 9740205143286557491204) (lf 3178785) (lf 828743699055116308) (lf 9740205143286557491204)) (node (lf 11745452171) (lf 14227767363) (lf 11745452171) (lf 11745452171)) (node (lf 5436416071) (lf 8855446057362144362542) (lf 5436416071) (lf 5436416071)) (node (lf 7315693605) (lf 1130534359360454692) (lf 7315693605) (lf 7315693605))) (node (node (lf 13959790728) (lf 3178841) (lf 8781397866791225835556) (lf 13959790728)) (node (lf 31339638464533) (lf 98966247473176) (lf 31339638464533) (lf 31339638464533)) (node (lf 8707854107422429315212) (lf 8855392024062220468288) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 130307497500845) (lf 1130537659237564472) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 7895918115861830975622) (lf 864780748853870616) (lf 8707691956389057855526) (lf 7895918115861830975622)) (node (lf 12416639157) (lf 7896026204447548293148) (lf 12416639157) (lf 12416639157)) (node (lf 121510330671253) (lf 137997836484616) (lf 121510330671253) (lf 121510330671253)) (node (lf 1153054011731837136) (lf 6051198663690790535176) (lf 1153054011731837136) (lf 1153054011731837136)))) (node (node (node (lf 1597587) (lf 17248952545) (lf 6051198666989325418510) (lf 1597587)) (node (lf 3557138469) (lf 12080930868) (lf 8707800059272789360708) (lf 3557138469)) (node (lf 140750441922744) (lf 105564659515436) (lf 140750441922744) (lf 140750441922744)) (node (lf 17114603743) (lf 1044920335634071572) (lf 17114603743) (lf 17114603743))) (node (node (lf 7453250302387237781643) (lf 3359023) (lf 7674737328758622568468) (lf 7453250302387237781643)) (node (lf 130303739076749) (lf 17046683683) (lf 130303739076749) (lf 130303739076749)) (node (lf 114912455614661) (lf 8265042163909842763828) (lf 114912455614661) (lf 114912455614661)) (node (lf 7449944167) (lf 1130511269750145062) (lf 7449944167) (lf 7449944167))) (node (node (lf 83418980840614172431630340) (lf 3260777) (lf 7674674287159932289060) (lf 83418980840614172431630340)) (node (lf 6936804533563976614036) (lf 109961363914776) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 1071978771065127054) (lf 9371864833728054919240) (lf 1071978771065127054) (lf 1071978771065127054)) (node (lf 132507192058031) (lf 1130537660042870852) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 1677893641) (lf 774708756574732316) (lf 9445777892120896274470) (lf 1677893641)) (node (lf 1548467) (lf 8855392004271011168284) (lf 1548467) (lf 1548467)) (node (lf 135804653068487) (lf 1130537656016338952) (lf 135804653068487) (lf 135804653068487)) (node (lf 16443662549) (lf 7674584199774221926408) (lf 16443662549) (lf 16443662549)))) (node (node (node (lf 13221568645) (lf 3547567) (lf 9445471634152094990350) (lf 13221568645)) (node (lf 819750800901554310) (lf 954870336271843392) (lf 9445804931310846591046) (lf 819750800901554310)) (node (lf 97926681115941660810297348) (lf 123156845821996) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1153045214564942032) (lf 891797948437413910) (lf 1153045214564942032) (lf 1153045214564942032))) (node (node (lf 13758734477) (lf 3350935) (lf 7231871356900223533078) (lf 13758734477)) (node (lf 91277957880799342247591950) (lf 85772107743256) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 1663051) (lf 7527136373262611120182) (lf 1663051) (lf 1663051)) (node (lf 16040911015) (lf 1153059504457252902) (lf 16040911015) (lf 16040911015))) (node (node (lf 6641530511650192507012) (lf 3482023) (lf 8781541981979301953572) (lf 6641530511650192507012)) (node (lf 93696104703966975552176150) (lf 6346391615862070296604) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 15101206729) (lf 8855392030659290234956) (lf 15101206729) (lf 15101206729)) (node (lf 62129856946225) (lf 1130533262801600592) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 828746454143238280) (lf 1008913529384468508) (lf 1062957271447273520) (lf 828746454143238280)) (node (lf 4362575925) (lf 95668115193886) (lf 4362575925) (lf 4362575925)) (node (lf 5704851481) (lf 1130511268005314572) (lf 5704851481) (lf 5704851481)) (node (lf 17114783975) (lf 891787497708060680) (lf 17114783975) (lf 17114783975)))) (node (node (node (lf 2617434119) (lf 3326223) (lf 6789077440436839301140) (lf 2617434119)) (node (lf 3288637449) (lf 1008916278633300040) (lf 3288637449) (lf 3288637449)) (node (lf 98531217821732469624815622) (lf 7527172397661583638574) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1925351) (lf 137999715532836) (lf 1925351) (lf 1925351))) (node (node (lf 1171591) (lf 3293511) (lf 7305793441184017317910) (lf 1171591)) (node (lf 7583703087) (lf 8264916047727113371672) (lf 7583703087) (lf 7583703087)) (node (lf 100344237589254090412032012) (lf 8855446061760190873654) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 7449976939) (lf 138005084799024) (lf 7449976939) (lf 7449976939))) (node (node (lf 100615582834835) (lf 3383707) (lf 9076870031144286797860) (lf 100615582834835)) (node (lf 9076626847213796245654) (lf 7822194192156302082076) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 14430150867) (lf 131955757547606) (lf 14430150867) (lf 14430150867)) (node (lf 70926083956785) (lf 1071986464089030764) (lf 70926083956785) (lf 70926083956785))) (node (node (lf 990895282651873420) (lf 10940039198) (lf 1153049056546455600) (lf 990895282651873420)) (node (lf 4362592287) (lf 8265042151815214858270) (lf 4362592287) (lf 4362592287)) (node (lf 1827027) (lf 1130493675953225742) (lf 1827027) (lf 1827027)) (node (lf 16443580601) (lf 8707745983091911983112) (lf 16443580601) (lf 16443580601))))) (node (node (node (node (lf 77978150488493595035746308) (lf 9445881521099197104318) (lf 882782497342357516) (lf 77978150488493595035746308)) (node (lf 6510092313) (lf 864786796906020910) (lf 8707908139066776682552) (lf 6510092313)) (node (lf 4362575929) (lf 7379508371979579588652) (lf 4362575929) (lf 4362575929)) (node (lf 14832804045) (lf 1130493676355878932) (lf 14832804045) (lf 14832804045))) (node (node (lf 10268778629) (lf 3309861) (lf 1062930883168043028) (lf 10268778629)) (node (lf 26941055082509) (lf 14362632278) (lf 26941055082509) (lf 26941055082509)) (node (lf 57729259986953) (lf 139649654702126) (lf 57729259986953) (lf 57729259986953)) (node (lf 15906709733) (lf 1107975678689460260) (lf 15906709733) (lf 15906709733))) (node (node (lf 12013707411) (lf 3293529) (lf 828752495148138532) (lf 12013707411)) (node (lf 93089501971846011145191444) (lf 7896026202248525037592) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 16040730823) (lf 8855401031261475225664) (lf 16040730823) (lf 16040730823)) (node (lf 1080994218401956012) (lf 1153059505665212472) (lf 1080994218401956012) (lf 1080994218401956012))) (node (node (lf 7896026205551422750854) (lf 900803493190197272) (lf 7305793449980110340134) (lf 7896026205551422750854)) (node (lf 106115288703129) (lf 7527136358968959959068) (lf 106115288703129) (lf 106115288703129)) (node (lf 1098999269653364884) (lf 1130511267736879112) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 7986913395) (lf 8559955857719852957704) (lf 7986913395) (lf 7986913395)))) (node (node (node (lf 1409359877) (lf 1157564758318907584) (lf 8707529813608332689422) (lf 1409359877)) (node (lf 125906229502117) (lf 900819991971561526) (lf 9445777908613570691140) (lf 125906229502117)) (node (lf 581699) (lf 8265042159511796252716) (lf 581699) (lf 581699)) (node (lf 14967038111) (lf 1130537656821645332) (lf 14967038111) (lf 14967038111))) (node (node (lf 9887797112474035109892) (lf 3391797) (lf 9076861015148939018260) (lf 9887797112474035109892)) (node (lf 1062944631225090188) (lf 5829873772398985314328) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 114912455614601) (lf 112162266251316) (lf 114912455614601) (lf 114912455614601)) (node (lf 7986864231) (lf 1130517866820010022) (lf 7986864231) (lf 7986864231))) (node (node (lf 99516339626131) (lf 3244397) (lf 9002839860469435924516) (lf 99516339626131)) (node (lf 9002857884217955877012) (lf 9371864807339775852568) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 62127843418185) (lf 116561655005256) (lf 62127843418185) (lf 62127843418185)) (node (lf 17114718443) (lf 1130517868967493702) (lf 17114718443) (lf 17114718443))) (node (node (lf 3825410069) (lf 810737553593761820) (lf 882806686598234160) (lf 3825410069)) (node (lf 1564851) (lf 9371909845535072895004) (lf 1564851) (lf 1564851)) (node (lf 1108007568553951382) (lf 1153059502443986952) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 16443547829) (lf 747672308155727880) (lf 16443547829) (lf 16443547829)))) (node (node (node (lf 11074183301) (lf 3260681) (lf 936826793187737614) (lf 11074183301)) (node (lf 8486322024707295297670) (lf 1008911880586788928) (lf 8781713142954398154832) (lf 8486322024707295297670)) (node (lf 125908377215173) (lf 98967723868206) (lf 125908377215173) (lf 125908377215173)) (node (lf 876645) (lf 1044920335768289302) (lf 876645) (lf 876645))) (node (node (lf 7527046286980775231620) (lf 3522881) (lf 891795194289455126) (lf 7527046286980775231620)) (node (lf 131403384971407) (lf 7084261376612771282968) (lf 131403384971407) (lf 131403384971407)) (node (lf 1925323) (lf 8855301946572114755638) (lf 1925323) (lf 1925323)) (node (lf 9076870068535266164902) (lf 138001863180336) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 7822230220957683957892) (lf 3342709) (lf 8707800041680603316260) (lf 7822230220957683957892)) (node (lf 105015777091751) (lf 7084261378811794538524) (lf 105015777091751) (lf 105015777091751)) (node (lf 1843409) (lf 123158993305676) (lf 1843409) (lf 1843409)) (node (lf 70926084202577) (lf 1130537660848177232) (lf 70926084202577) (lf 70926084202577))) (node (node (lf 253979) (lf 1144003926019784732) (lf 1044943972181000240) (lf 253979)) (node (lf 4094074909) (lf 98966650126366) (lf 4094074909) (lf 4094074909)) (node (lf 1549285556453179416) (lf 1130517865075179532) (lf 1549285556453179416) (lf 1549285556453179416)) (node (lf 16577781943) (lf 1098953083654111240) (lf 16577781943) (lf 16577781943)))) (node (node (node (lf 10134560903) (lf 3326229) (lf 6789140490831622602772) (lf 10134560903)) (node (lf 7046733833) (lf 13422362691) (lf 7046733833) (lf 7046733833)) (node (lf 13490512007) (lf 109962840309806) (lf 13490512007) (lf 13490512007)) (node (lf 1990891) (lf 1130511269615927332) (lf 1990891) (lf 1990891))) (node (node (lf 10671480971) (lf 3375437) (lf 8560181045397803286550) (lf 10671480971)) (node (lf 62126769446957) (lf 6715398552731947221016) (lf 62126769446957) (lf 62126769446957)) (node (lf 112713566560397) (lf 139650191573046) (lf 112713566560397) (lf 112713566560397)) (node (lf 16040943819) (lf 140754333728816) (lf 16040943819) (lf 16040943819))) (node (node (lf 118208171548823) (lf 3506559) (lf 891803990382477350) (lf 118208171548823)) (node (lf 35737953558581) (lf 94568469331996) (lf 35737953558581) (lf 35737953558581)) (node (lf 14430134419) (lf 139653010145376) (lf 14430134419) (lf 14430134419)) (node (lf 132507192107241) (lf 1108015261108060268) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 86441664369572064459407374) (lf 878297596391964716) (lf 1153051255569743920) (lf 86441664369572064459407374)) (node (lf 8523341879) (lf 7896161313535881281566) (lf 8523341879) (lf 8523341879)) (node (lf 1728715) (lf 137998239137806) (lf 1728715) (lf 1728715)) (node (lf 135256306679992) (lf 8707754990291166740488) (lf 135256306679992) (lf 135256306679992))))) (node (node (node (node (lf 1335429) (lf 70927023743041) (lf 8707691942095406694412) (lf 1335429)) (node (lf 1335331) (lf 11678277678) (lf 9076870042139403075640) (lf 1335331)) (node (lf 8657575985) (lf 98967589650476) (lf 8657575985) (lf 8657575985)) (node (lf 6510338135) (lf 137998641790996) (lf 6510338135) (lf 6510338135))) (node (node (lf 900803497552822404) (lf 3326247) (lf 7231952420594004721684) (lf 900803497552822404)) (node (lf 90673421238059478307651620) (lf 1080987066810892384) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 7047028805) (lf 7379562419573154644020) (lf 7047028805) (lf 7047028805)) (node (lf 16443613413) (lf 1153011673151266852) (lf 16443613413) (lf 16443613413))) (node (node (lf 7748434236364146507923) (lf 3490139) (lf 1044925280483147812) (lf 7748434236364146507923)) (node (lf 99517816152213) (lf 7379562404179991855128) (lf 99517816152213) (lf 99517816152213)) (node (lf 13624729743) (lf 123158187999296) (lf 13624729743) (lf 13624729743)) (node (lf 69826572574767) (lf 1130517868833275972) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 31337759301653) (lf 1008895936929988632) (lf 9445615762534310641702) (lf 31337759301653)) (node (lf 864792845495992472) (lf 8855301932278463594524) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 1761367) (lf 1130517864806744072) (lf 1761367) (lf 1761367)) (node (lf 16577880243) (lf 7674521149379438624776) (lf 16577880243) (lf 16577880243)))) (node (node (node (lf 2483134469) (lf 3219847) (lf 738668407435853838) (lf 2483134469)) (node (lf 1026919682631049378) (lf 12215148598) (lf 9445804930211334963268) (lf 1026919682631049378)) (node (lf 1630403) (lf 8855355984270085161004) (lf 1630403) (lf 1630403)) (node (lf 1843297) (lf 747682760361295894) (lf 1843297) (lf 1843297))) (node (node (lf 11610988683) (lf 3473719) (lf 7231862349700968775702) (lf 11610988683)) (node (lf 1433647) (lf 6715317487938654404632) (lf 1433647) (lf 1433647)) (node (lf 128106595131529) (lf 8855401024664405458996) (lf 128106595131529) (lf 128106595131529)) (node (lf 7986798631) (lf 1130533259983028262) (lf 7986798631) (lf 7986798631))) (node (node (lf 99516339658901) (lf 3162479) (lf 7674728330355460833316) (lf 99516339658901)) (node (lf 31339772698647) (lf 116558433779736) (lf 31339772698647) (lf 31339772698647)) (node (lf 1513271052884082760) (lf 8855446071655795523656) (lf 1513271052884082760) (lf 1513271052884082760)) (node (lf 140203773452463) (lf 1130533262130511942) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 3825410057) (lf 878307490923020316) (lf 1062950674377408560) (lf 3825410057)) (node (lf 1466539) (lf 139648446742556) (lf 1466539) (lf 1466539)) (node (lf 6510272597) (lf 738675560435449868) (lf 6510272597) (lf 6510272597)) (node (lf 69826975031351) (lf 7674593206973476683784) (lf 69826975031351) (lf 69826975031351)))) (node (node (node (lf 1105927) (lf 3244301) (lf 8560172033800502018062) (lf 1105927)) (node (lf 7046750245) (lf 12885450816) (lf 8781713156148537688168) (lf 7046750245)) (node (lf 7822338331541218279556) (lf 8855256906177794457646) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 843811) (lf 1071941933532561430) (lf 843811) (lf 843811))) (node (node (lf 1215997189164187654) (lf 3227973) (lf 1098960780235505686) (lf 1215997189164187654)) (node (lf 1071961176664260774) (lf 86871619387416) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 44535388921925) (lf 8855337975369133785142) (lf 44535388921925) (lf 44535388921925)) (node (lf 16175145191) (lf 138002668585008) (lf 16175145191) (lf 16175145191))) (node (node (lf 47830836387863) (lf 3277175) (lf 9445669804630327558180) (lf 47830836387863)) (node (lf 135802102669463) (lf 7895918118056491204636) (lf 135802102669463) (lf 135802102669463)) (node (lf 132506252353741) (lf 8855401042256591503444) (lf 132506252353741) (lf 132506252353741)) (node (lf 62129722695761) (lf 1062977065811017832) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 1269899) (lf 819744752982736926) (lf 1044949469739221040) (lf 1269899)) (node (lf 12953559197) (lf 7379562407478526738462) (lf 12953559197) (lf 12953559197)) (node (lf 778267) (lf 1130533258238197772) (lf 778267) (lf 778267)) (node (lf 17249001717) (lf 7674674271766769500168) (lf 17249001717) (lf 17249001717)))) (node (node (node (lf 11208351879) (lf 3326231) (lf 8707601874500905631764) (lf 11208351879)) (node (lf 7046897673) (lf 1008918479804039244) (lf 7046897673) (lf 7046897673)) (node (lf 14430036103) (lf 8855355985369596788782) (lf 14430036103) (lf 14430036103)) (node (lf 8929278100447367282850) (lf 1130517866685792292) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 14026924173) (lf 3211601) (lf 9076861016248450646038) (lf 14026924173)) (node (lf 12282405043) (lf 8264925054926368129048) (lf 12282405043) (lf 12282405043)) (node (lf 130306155323533) (lf 109964048269376) (lf 130306155323533) (lf 130306155323533)) (node (lf 62129722466349) (lf 1130512370469748792) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 100615985488019) (lf 734172511369134104) (lf 1071947978161651750) (lf 100615985488019)) (node (lf 35737953558553) (lf 7895990175650529263644) (lf 35737953558553) (lf 35737953558553)) (node (lf 5704933445) (lf 698136016694919176) (lf 5704933445) (lf 5704933445)) (node (lf 132507192074449) (lf 1130538762775740532) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 999903581552459926) (lf 900814494413422636) (lf 7305793459875714990136) (lf 999903581552459926)) (node (lf 12953575607) (lf 8855401012569777553438) (lf 12953575607) (lf 12953575607)) (node (lf 1663131) (lf 1130511268139532302) (lf 1663131) (lf 1663131)) (node (lf 2056435) (lf 8707908112678497615880) (lf 2056435) (lf 2056435))))) (node (node (node (node (lf 1597575) (lf 17249067233) (lf 8560181039900245147660) (lf 1597575)) (node (lf 1368227) (lf 864790095440904244) (lf 8560181070686570725444) (lf 1368227)) (node (lf 106115624304824) (lf 7822284272944942678060) (lf 106115624304824) (lf 106115624304824)) (node (lf 6376054815) (lf 891797948303196180) (lf 6376054815) (lf 6376054815))) (node (node (lf 11476770955) (lf 3391789) (lf 9445561709443177447444) (lf 11476770955)) (node (lf 130303739125925) (lf 15033983072) (lf 130303739125925) (lf 130303739125925)) (node (lf 5436416009) (lf 8265006135112823734324) (lf 5436416009) (lf 5436416009)) (node (lf 16443547813) (lf 137999849750566) (lf 16443547813) (lf 16443547813))) (node (node (lf 46731190542357) (lf 3195235) (lf 1107975676205858852) (lf 46731190542357)) (node (lf 101716973625493) (lf 105563317338136) (lf 101716973625493) (lf 101716973625493)) (node (lf 1071978771065159878) (lf 7822338331533634011208) (lf 1071978771065159878) (lf 1071978771065159878)) (node (lf 16175194347) (lf 1130533261996294212) (lf 16175194347) (lf 16175194347))) (node (node (lf 204823) (lf 13087473688) (lf 8781587019075087368230) (lf 204823)) (node (lf 516139) (lf 109961632350236) (lf 516139) (lf 516139)) (node (lf 7986667543) (lf 1130533257969762312) (lf 7986667543) (lf 7986667543)) (node (lf 1675403390463279156) (lf 738665108900970504) (lf 1675403390463279156) (lf 1675403390463279156)))) (node (node (node (lf 4630814725) (lf 3350935) (lf 7674584203072756809742) (lf 4630814725)) (node (lf 1368103) (lf 900827140743299136) (lf 8707908146763358076998) (lf 1368103)) (node (lf 46734412161093) (lf 8265105209906579554348) (lf 46734412161093) (lf 46734412161093)) (node (lf 8657838161) (lf 828747553654112278) (lf 8657838161) (lf 8657838161))) (node (node (lf 11610988677) (lf 3440955) (lf 9002749780780306956310) (lf 11610988677)) (node (lf 61026049810447) (lf 7822122132363240767512) (lf 61026049810447) (lf 61026049810447)) (node (lf 8560226109437932765320) (lf 123157382692916) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 15638257863) (lf 1130537658029604902) (lf 15638257863) (lf 15638257863))) (node (node (lf 117110136316053) (lf 3309935) (lf 9445615761434799013924) (lf 117110136316053)) (node (lf 65424633159703) (lf 123155503644696) (lf 65424633159703) (lf 65424633159703)) (node (lf 14027432137) (lf 9372026963314640552008) (lf 14027432137) (lf 14027432137)) (node (lf 1974385) (lf 1153059506604736582) (lf 1974385) (lf 1974385))) (node (node (lf 101715094446217) (lf 954870333855924252) (lf 1153022668266995760) (lf 101715094446217)) (node (lf 2056363) (lf 8264916051025648255006) (lf 2056363) (lf 2056363)) (node (lf 6510272537) (lf 85221546786828) (lf 6510272537) (lf 6510272537)) (node (lf 13798732086115580952630) (lf 9076545756577952743432) (lf 13798732086115580952630) (lf 13798732086115580952630)))) (node (node (node (lf 4764803079) (lf 3162383) (lf 8781587005880947834894) (lf 4764803079)) (node (lf 3825524745) (lf 918844288233209928) (lf 3825524745) (lf 3825524745)) (node (lf 1630279) (lf 7822284274044454305838) (lf 1630279) (lf 1630279)) (node (lf 1925349) (lf 1130494776941264932) (lf 1925349) (lf 1925349))) (node (node (lf 11745222795) (lf 3162439) (lf 7674674279463350894614) (lf 11745222795)) (node (lf 3288719405) (lf 7084324427007554584600) (lf 3288719405) (lf 3288719405)) (node (lf 44535388872717) (lf 116560447045686) (lf 44535388872717) (lf 44535388872717)) (node (lf 15638241481) (lf 138004547862576) (lf 15638241481) (lf 15638241481))) (node (node (lf 84023517438318590189256710) (lf 3187075) (lf 9445777891021384646692) (lf 84023517438318590189256710)) (node (lf 135801968320663) (lf 9371657643955939688476) (lf 135801968320663) (lf 135801968320663)) (node (lf 15101206729) (lf 139652204838996) (lf 15101206729) (lf 15101206729)) (node (lf 62129722499121) (lf 1099005862830047336) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 103914386137229) (lf 918841536971112478) (lf 1153035862406725680) (lf 103914386137229)) (node (lf 864795044384964764) (lf 8855301933377975222302) (lf 864795044384964764) (lf 864795044384964764)) (node (lf 1810643) (lf 1130537656284774412) (lf 1810643) (lf 1810643)) (node (lf 17249001657) (lf 9445561702846107680776) (lf 17249001657) (lf 17249001657)))) (node (node (node (lf 13356032135) (lf 3490077) (lf 7231871355800711905300) (lf 13356032135)) (node (lf 3154485291) (lf 963886881576763476) (lf 3154485291) (lf 3154485291)) (node (lf 44535120453701) (lf 116559910174766) (lf 44535120453701) (lf 44535120453701)) (node (lf 7047258181) (lf 1130531060825522212) (lf 7047258181) (lf 7047258181))) (node (node (lf 114358739894408) (lf 3342673) (lf 7305658340891777351716) (lf 114358739894408)) (node (lf 16308920467) (lf 7379508360984463310872) (lf 16308920467) (lf 16308920467)) (node (lf 8707854109071898132676) (lf 112163071557696) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 130307900154029) (lf 1130531062167699512) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 118208171532423) (lf 774708756306296856) (lf 7231952430489609371686) (lf 118208171532423)) (node (lf 3825639449) (lf 7822230220953321111580) (lf 3825639449) (lf 3825639449)) (node (lf 64327135043605) (lf 1130493675550572552) (lf 64327135043605) (lf 64327135043605)) (node (lf 141303419314385) (lf 6051171642093026263048) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 4362330141) (lf 1008900885470511148) (lf 9445615772429915291704) (lf 4362330141)) (node (lf 12819292335) (lf 131951999451166) (lf 12819292335) (lf 12819292335)) (node (lf 6510321741) (lf 1044920335231418382) (lf 6510321741) (lf 6510321741)) (node (lf 115457138711704186634747966) (lf 9445795890026731372552) (lf 115457138711704186634747966) (lf 115457138711704186634747966)))))))
set_option maxRecDepth 524288 in
private def p36703 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4f1e1389114a78b017c217859d08ce237c472895f127a212443a93bea787238499c53c180be10bc10f86c125d2093485d833306aa45549c785a111be23944af893d109221d40d193bf810e00140b053198aea4c629dec2bb0572454428e903ea7771ba438653b986aa093296bc1bb25ad4ede0dd935ea63315e42be9137263241ca9dac51d02094c9699288d48f7f077c0a747bb8f7e19543dd53b380664c6a9d8c6c125d14ebe88086c1275b087c12653ab885e1ad42cd8466a753102431a81f6a74f4a8c47053a191ce4e8436a53a58bd213fa9d1c66f0e794e8648c8928a63710b43448579088d16ce21b84ab263516c62d885e70b654e7e03f86cd095610dc23d821f273e05d4950539f9cea029a9cec5670b5d029e3158047043e16bc2f7856f0ace03b40148457050e02e4053539b81da40fa9ccc00b01a94e5e2bd8446923b10d448e5395885e119c0af938511c94e4e0d193918b3a2c8a9c7c6b50b42119a9c6c06f012d0da6364807308f50d9e1b383af06d14e2e03081ed02bd4e264aa8862a70f00540088184a70b24f443a43318a9e4c0a196c331074e0cb29c1c62b08d616aa9c0c60926ff188c32152a180fe4a829bec16f0c5e16ba9bdc1390c22163a4a9c65b0f72247c4b08952a6f318c43948808a557101c955418d878e0f2460b4189831a006c0c452e78f964b9a9bbc21d009608d29bac4c90a414dce0868146a6e315749b7c8270c911c4e30486428e1f1c4c32f870e9143251c45048a591a22292814c1b520514db6350823ca6d7160c2fc536987560e9431481f881df03bc014424f880210141275367821a061a9b2c65d0cbe1cf29b1c82b0c914d869468028a6b317ac290527785921fcc93b489fa6b2227a9afc10d02994d7631585f8a6b747648ed874123ad4d664b18968a6af087c9aac6cb049d4d4e3059302a69f17749a753518c4a190c9a7c5e10a3d192e21a86090c161172324c64b0bba19229a6c60d260523164b883a311a223129a5c345269325ac45ac95d11694ab620292aca68f07440f3534587f21cf29a1c6290c854d062b48798a67f23844b08948a67b08841418028a6770fe420f53398d7211962178464a66f17b42905335885e01ac233494b927a252a999c2f707854cc61d583bd05554cbe0288148a65b087c3638676a657189429053298d8e01c4125532788be1482992c961109523f648c88fca6472e3447a532191be257c424531f85020b52717cf07060e38ba98ec06d0a414c6e023845a8f2b19dc3fb87950bf14c66028845aa62f0f9420c531585ce09048b95313885a1112988c42f08c12e364af88de96a317942fb850095772e345a88203157506c60d3819b0362419a987c06d00e61482986c077261701fc29047918fee1e42984c42d0cfe124c222530783b62afa599c1ab0af62cca982c4c90a014c0e31286428f231e442fc5301821a052297fc6350812203a93cc40124f14bf6307844b0a014bee3fa862d0fa6203297cc3fd0fea1f04410880c83ef074c0fb52f78c4e1fd441292f587fa203a0a8cd171ad6205c6b7414b829600540a84429843a011434f83210475109e21483a5084d4b1e0288456906f15bc28885ac906b003c41b88348013002400092c6a5e7101c40852f18d261152977c6950dc54bb610f824aa5d3087c97452eb843e1b3412552e986a60932973c40310154b961b285af05ee159c0a752e38b0216142fc52e18d82093296fc21f0d82092a96ec60f0a094b6e3d887eea5b310dc25686bf08f5243617b8362907720ec48685cea587074496152d7821a062a408c7f510214b5610f8246a5a710d410e805300514b4634c84f908b9224630785f8800f001c000889090d72584435493792be24da41ec83d12994b3e350805308b14a5e48c88da9123049c94b85ce907f20fc44852cd92220494965c83f10dd4b260eb80a6a58f173c94c8446a58b24f448652c38bf20eb40f452c18c1613242a085008f270c6434f87930f654afe288850f05b54af63fa824f0d8e1b2c40852bb8d96093295cc21f049d4ade0868184a4c7183493152b5899a029a959c143026200a209ec12d027a00a2958ced50a223b420f2c61103c94abe307858ca55b18cc0e980f303f14a7e0e8929ea5571fd4318873b101d4aa610f86cd049d4a9e1eb8424a54b235c42bc95510ad4a760e8929c90db24f4436492f92aa24ba94bd29710d54a8e4b088d4a5431b34126490592c6227a481c91b120921064208902a53f184c94ec3d703cd4a6e2e7929991aa4a5e4b08908819b184c066480b8fea202a94ac8d512c2248a949c227222d25964a1876a928b0a0416b494392ca259c4a1484390862512948c3d5083d4a3e1c79266a51b088411183c2a5170a04158528983860c540e4527d87c649f243dc96310f54a1e1e48c32a50b232c457c963115d4a0e17b828107b20f0a940c3db026e498293fc1e703c60f6c0a6527d85ea0d1293dc13f039549e60e9816d03ed247634e845a9127257c44948cf92e21064423c847119d20ce419891d0cb549de401927592da22b64a388ac914f259c4535273821a00a2938c1d303f149be2b3858ea4db25bc442c91b110949ae4b38964a4d30e9c1b1526787a6107a932c96512ce2322066c1d1019a498e1ee81e6908b211443f41e583a204e40f2526183a2079292fc4cf0a3d) (ReplayFast.packedGroup 6 0x4f8a9f9d115001a120489b914d08fa12347d391271cea4ad49f1c25922014f6626485f8a56b10d4349804708b61164307821f0496093404b86e3256a4f649f187ed0b1e1dec2f7856b0a0a02e401453e38fc61e9c33b87210df61e1a9ecc35f0389149e37d85048a47148c2f48526a7931a242bf87a288d324f4472846890bf257c42f53bf85261a1427193d2a71707b406d48bb80160572230c96711760e8a006d14d001a015c230807f00fa01cc88090bb1f4e4e2c3f087e722aa454c0d1833f0d6e167c3c787bd12ae256c49e88c7109e21dc9df538b80fe44040398fa704be449a230c00d00ae45348a08461271601bc03890bb22021ae43f087e722aa454c2ce93ab0f1e0cfc8a74863833e218a9e2c3fd10461092992cad1264a2bc29ccc10b033215ec01e8126a7174534006846122823e9c3f487e122ae45544a8859b11be257c48393c8a64b10140f94461a28210bc02b912708c201bc038806d2176440481f83370d7206942ce846711ca24f443a81ed02c511868938fa727b2449c02b807b00ee42ec81f91410b3a3e9c0db846122aa1f748ab9325000a4e2c31e887727f21742992c59d036e021c42888c712224f12695c68f19e71ba43b7870c964319342324463885e118a487d39902b9236e09b80ce88c30cec9924197885a243a006c00d1f4e453423084370d7e12c423d862b032e1fa43f087e722aa454c3c78b21037a025c023804319e644dc83988db0af61a2448c894d0f392c868ab90bb0b5e177c2b386411a56025c0238043226e41cc2bd8199164134ae0df90730afa18f469541978962449c0cb8097008641cc0d78b26832f1afc21b84b108f6065c893817527c24ebe10f92a0832f449c35f8437096211ec31590bb275e025c0238043226e41cc0cb93f30fb216bc2bd856716414ebe21b847b0c5639d40e2804327c6079e21b821f04964a841ff87d106ca16bc1d382f705fa177c2b3814f005202d40f348d58fa20d9a2cac1b9012d11860068fa7229a450423087e10fce45548a9859b0f1e165485d81bd2762440403593ab11c2258446a894919e6025c25b91370d1215e43ce4cf38056011c98d91368b2b1ad42178069271e239c48c89590f7a0ccc19f93ae88c345048938cf3280a1b6c2309101036a4ffc89393fd224e1f748ab8649082a18f42138b1c8b2316442ef859488c3449c0da821f049a0d7c8aa859b0d6a0ccc2178460921f15ec01e85cf1212243c4b0891911aa256422386510f7950168a08cf327fe449ca029101012e010c83981af27e61f649fed3fd22a9501e3e28676a80b450410f86c1049a025c1af80470086455489b90730b3615ec0d78b211646159c2c685dd0b554ffe893819103724ffc88093fd22aa0254a0253fd8d7201ac2cd833927fa4eaaa02d073224e1f743ec91570c92454c196863d0616329a9ffc191085e087c360824d06660d7c8aa86b50b36118623093fd91ce237c48c895f12b2241c3de93c50f1e4ffa679d12719e64f869f0910099e74ff48a090bb19e6167489381a50db61b8410f824d04964fbc1ff8b3b222a500e20882ed16364a44572540187aa0aaa9ffd1530fc6455a9fec09519e54fee085857b02c2173c43b93f9918e2442679d0bb224e33cc0c8819720e64fde021809699e74f8c85d9141043e1b041268cf327de4e429f9d073224e454c196830b15fd33ce360821f049a45049f790bb0b3a2994360821f049a092c1ff9127011e07149f980df222a00a4208810f19e60d949fac7dd084d4fce85d8e75207e07cc9f8c1ed17c94fbe3e885b0a56b10d4349845908b604b401482870172037c95a53eda74e4c6a9cac039021615ec0ed812490c70194217859d03da119c9ca88e30016255443180d2a7d710d422d53e981ae4e2447153e78c22078a9f2c5ef0bd216aa9f1d101224e4f8612c9114a78723544b0806b27854f7e1d482d4a7bb00f42bd810b088e0584469887192be21c29edc5ef0b554f6612f9100a79710d402693caa29f239c8a787bc862b0c7418a83c2a7af132429253d591aa15ec4b089090ba54f4e37386f8a7a30c8c0a553cf821605829e6c66b0cda00a29e5c4fd08b113ee27d84ef0bf124e63588464801b4534006867912714f260d993c58c7a17429e0c17503914ede3e086769cef1ef4199824c92a3017c9d5400da29a003434789399cee4f1c893893912a14c6625486e292731f9c8a99155043e1b0412692e906660e3485d81a3264a450421b8939226e12a423d93190c564e7459049398346016c49c532583461ad49e2491f918e256a32dc961123e196a8a7c91912b100360068951a20220f612d91148f3f20f446d444592be2542006c79f1cee455435f8437229e087c126824b06660ffc9e391270fce4ba41c6834d22a642ec3c7805b0b3e068c222913709521a4c371898f001939de3f093c7224d25060d98086888b068c02d8e771cea10b40198087109621244b0895f11aa21c498d8445088e05848a984e30aea15ec084900720e601241918029029e027c0ef83c2927300cc98d9325010d003639f82b70e5a454437386af0e3224e44a08961118e247c433865b001a035c9cd479fa282017c9e391270fc21f9c9e0915522a6440435a93ab0b361e3c47088e712c224644a489590f3a1e7c3de85750af215f4181833f226e41cc85d8051276d)) (q (ReplayFast.packedGroup 6 0x78a0f4c1d103d108f610e823c8477087411d4237843a08da11cc21d0471115e21a845688bb10d422e46f38ff21bca23dc43708f50c0611183008ae710ec2b94235843a08d20fac1d303e907ee0e981fa83e7074c0f94459886a116222ac43508a939d603d92ba83cf18c40f3445b8d92116a580c07b276121d620192fa856b1fd497f424d80fe4aa2123c435259d07e627a8458814f0edc1d88362801b003458080a700de21d48a081f900ca01ac81f9101043e0ad488a8273224e0d4c12380e9256e41cc0d58875228207e4032903f160203d480382b5014e01ac880800d222a09cc893835300de087c12380e9256e41cc0ed8185022a093436391510e9a455c95d86d11cea16ac2ee862303c62abc5618ac5040e1e244148ab8a2af0ad443a914103f201ac8808065207e2c04053806f001a455488a835304e6449a125c0290cd6092a8aac21f031203a412351378ace16aa15acb01014e00340de82b4a1770594014495b90be234a493c06f10ef06f404b4875a7e6440400680a711a20ad68ab9126855f0abc1d482b48b0b178429240a7814e4f1a2c0c047086e1a742d984590b0a16049ec4163843e058a3dcc72d0f09058e076824a814f4fdc580821f2176029c034914100e21b3412580612735029e85d819f21762c049fb894922aa167c10f81f925420ccc03886cd0496029c006935508fa12ac89b93fb20e6010c354867f277240fc88a81ed02c621d443b893d118e249c4ad87b8a77307e421b8b0127ee01c410f90bb001a0b4c06f911522a200a43a681090daa4ee40b040a7a7ee2c0410f81f925420ccc03886cd049610dc4a491552176167c73a800d037e41cc9e591370956029c23d53ffa6364a642e953dd8e821b529aac1f926aa2c04039800d0a4e025c8398047226e4f2e216867f092e4f729aac4371602165c2cf836922a94a0e3e885aea2af09cc88a515385520f0a73bc03d26a925662ee88df8bc214820fcd3f303f1230e34c93ca90ff0ffc94147bb90fe0e8c48d88c283f3440446f895920e607e43dd47b9960225248aa8071043e00343dc91570fca454c33e878f0daa1ef43a6833327fe45420fccb0100e2149c00686d1097610d40c880431cea067c0fc90ba8f732c04038821f001a1d8c3dc86d522a219443638e76a7fb01c410f93290d8e0b3416893fc8f771eec46f5405851a02b24acc1ab11bd2526038883c912f231c44b48df9602237c4a481bf278d25269f98b01220201c400691410916237c02186ab0da239d49e3883d012e455425d859b275610d44738919125225640fc85b112921b54a02911492932c04038883d22aa0034328867d0f7a454c1998948a80b2c04038821f001a0bc43a68b1b22a20e2c9ffc6c7049907e610f8353021a4b5c95b8247005218bc06e840503f14ff612693f9869a0f0a46fc8df27ef44049f9d11504ba00329f1c4c90a09247e19f891ea7c31ba492f48dfa78e41cc00691410d562c04038883d22aa122c2cd93ab11ce237c472891912be24f44948959120e21d42e7857d22a625241998353113642ea4a4cb0100e220f48aa821f001a0934363915112921ee63a487fd0daa19443dc52f38c5a4bca9e3d127222a09cc006491f82c21ef448f8876a77b01c404b52bb843e0d7c95d424f843e093c0f953b990e224829cfc5ef0b692c065809114a72f18ac2d7536b843e0d543658248907b087c41e5355885a19fc9cb493b885e24ea2c3c58726d5111e2168446a29b01ec10f835f26a93e9e35584649603003413a8fa691a3087c46849498fca455a49dc59d08cd23b610f8355254123461a992a090df02842fc483d8d964ee2234c69704f71ba438441e78e764bca006d14d001a11f423481e70fd21f9c8ab886f217601f413d8fa70a4e06f48398097008e44dc2c886490c7a2cca13dc83d04f521be43791149137042c0cc816090df09ec03381e7229a1f848aa86b704360cfc3f391530f1e167c3de8957127a225412193bd08d1149e0df93f68a37146c2fc445b886e01f42d4847a84f7079c1b6914d08d21afc21b845f001a11f4880821f00fe4ba423d824b049a1f9c85d862b06aa454c22d8fa704f6226c46888ed094a15e42d785ef0ace0e341c58097008603b4839852503321cb458c911505e22cd222dc1e7229a11a435f807f043e09341aa800d08fa10dc23d862b25d216bc24c85df0bde159c2b691370d26116c97886770dc60134293479d92c225243ce47bb836a449a0f3d12703ce4f8238dc60f0b1d079e893914d08d21afc21b800d08fa39d410f807f08f6165c9e3824b049a0ccc3e891550e36454c3c781e720e60cb40d7830b0f76011c9cf80968f7741cc8a991370af216449e48b01129e05d446390bb10de4e620f3c43700fe11ec3158043012e06e40f3471b856e453423486bf001a11f43f1869122ae1b8c39f872d22a21abc3fe87bb0e36255c49e893aa78f449c9e38fa6a5c31f449d74469a29a450421792e100ae4fcc7d3806f00e242ec88086b927c6449c3f087e722aa454c2ce833f08d14f8e9f98fa727c64452234c78f0f7a11a44ab53f3a282123400653e3a5c201c49f1492d92c224b2970d141001a11f48a693f30fd21f848ab9155091a12042cd8fa7226e011c04b81bd071a42ec2d886490c7a3384545833f25c244029f9d141229a449c88a93f30d82) (q (ReplayFast.packedGroup 6 0x2f960d581b520dd256e06b895b088514e629c807117ca025c591c041020521de01c938e8a7321dc95a9393283214e45f29033264a067c81e8b230b421f848225325a07a40cc81c819d27214ad6992800d17ca21dc29c9393256a4e529f8c689088d4e56a1b9426a64b4e4ca0c90ff10ee2f9429c90b91ce207b40cf9324a7274e4c81a904104ba40da9c9c8770a7250bc5f292b5833e4ad2992cad1264a07cc120840116154ad60f6941115a129a62cf915c92c3167c88f4867808e1a4c22c453997ca003443385392729219e5348047277914e65f2800d10ee4ad44b08a69008e1a4c22c84d5282a4e4c08188c3090e07b4030800d21fe18ec8a282b90ebe036c29c886711fd4bc620281f2a56b29a40238cf580e6025a669c1f30802101496a4be599a62f9481e88772066167495a942897cb506c66992b510ee02245f286c125e24eb41c6943319ea16749f84cf5a16a42cc208800d0c76237c6988cf527ea5092a19c00d217244948898be703da1044324882b17ad2f9643b92b519a6506c006943517ca50dca19800ca86f42c4859863b22ae238c47c853b0ece430e3f490c297cb1f845f25435801a509ca19c8df28222f9aa13d0b521620964859541b99a64ad40c88877001a506c8199427208150962cd90c097cb42e431d942d03da34c4a0f8be4a837506c43b92b519a6003429188df28224aa43968be7217a42cc31d87651a6d506e66992b5032221dc006941b2066410481a903d0d5a01ac2ce9424a83b239496285d0a837334c95a8877001a237ca08941d17ce506c85e543185f2045a669c877256a334c03993c712be257400692d128222f9ca17d0bd2162506e12e90b2a56b0034534800d256a4e56a0d807312ba4e529c9c48722254ad69c9942f037e4ad2a0bc21f00514bc603886c1049d4ad60818041001a25843498459282e148c9ba86bb0bda4ad4978542fa726040c0208877001a07144b0869327d611643079355281f1f9c2c753938206010443b800d00e60da44ae93c708f6504432e845909de1494312940ea57b4af49c9540fa81e07b424e915d0c76167c5fa542d8b3a167c8a4542b8a6a49f647c88d697cf07b431d8be694d349f4039895d14d150a6006863b11be34c2a13d03d00d21674355942588ce239496294238c761742669d03300e60da44af9045206a0cfc2cf8cd3071a0d9a95ac0712569508622c84570d3a163aa0fc62903e9507685890ff0c761674698491d8b122472a0dc48720795066039895ca82f121c8925415890e42e2739ce711ce617e2a09c1ed2179504631981f4a81f127485e540d83da42c2a05c1ed2169502619b833921814fee5909312a7ef43fc892825922254d069a09124a7e7256c06a53e7a28643fc12e911290ef21dc00a806f12c6023c43b4a69893a124489c487794d201bc006887712ba025c0c881bd0372237c892906f0c76121c698859b226239d487d915711ca4b143ec85d30afa44ba9e5d39b22ad4f1e362847a90ef29a4037800d10ee258404b81bd207244a4892910f277f01949dcc63b27631aac3b2846527374c8c29d487794d201bc4af887727254e5624e9040a2b71d943a9915aa72744a487d825d221d4e3e26f9308a6f31a6422c536d821a258a9aac5e70bde14829a0d11304e6450a99cc0b500514ca608693670316100497fc62924e14bd640f8648a5d318340f14a6980de003404b81910372040c974821f1cea257c29188df0d8e4bb49d6872d02ce4bd493e863b1a6229a469b8029016e30bc176911325f7166c88f52f592b210d401480b909a2116422b85210d3a179c2c752e9801a4ba429188df25e20db431d8d31257a1aec97a90f921fe10442cd8cf527ea442a97ac25920da444c8ab88e311ca23e4962853b0e7e1b8c34991110af6174a978c4872226096487f52e992ba4af695e826104e643e2968d3030c4a161295ed11704b2440a93fc6c725d949f624884872269455641484269cef0ccc0c4486d8c661024938400f90da003a4b3cb1d15aa07fc5614963830e062c200863324e1258624e84872285257e366847a92bb1afc23d48dfa606189446f495780f645522c0c4ab0b0125560e8927e849f074c127494783564e5249ec48d2725246e10f92bc83f310d40fc49198e8e4efa48bc42f271d08ae10c822a83bb07340ee4441885a1102221c42d088511262168448922b0dbc93e41ef839e07ba121c21b0485119e21784668fff1fcc3ff48058fe62012400c7f31001200e3f9880291e3125c73b48c192362302463c91b11e1219e463886690bb231c42e4851918e2142473c91911cd216e48c885a9133251c44c48eb92ba23aa45fc963117d20e64b188388bb7259c2ed48b192ce22c2489c93d12ad222649e888891f3255447c485592c22152418c95f1061176e48985da9183245c2ed48bf922a176a1d1c8bf074522f646083a2907322f41d1400f9072003a418c831001d4b3e0e893e69273019449c52c78c1a4d0a1b4c43706d125462468950a57708749b652a9843e4ca2950c7f72681498e3fa9378a2af01ac99c5151886a4b1a8a0c3f92521449e3fa92f4a22b10d49685101886a4bc2839c07b25d140fe36092eea00f0744931411783aa045a3ccc7f70f310a2e110828a90131fd4404480d8fea2032407c7f5101d092610f824883c307440f041e383a2) (ReplayFast.packedGroup 6 0x1949d5941b11c606440da81ab2712399206dc00d0a72193c31d800b01b20194038847d01b6252412786c1096e2c04976913d216e0adc35a8862849f4574a0d819f035642f483a835325ad036e29c800b01b20034327806500e211f431d824f0d8212dc9769123056e06d4a0d913d1cea41c485b80db0b3a219643292c52851093e006863b00ca117c89481b510f2506c8ae8e75217a504c127859d11be2fd243cc6a50d961194a0a915c8c9f0364032800d08be002c29c847d0da21aac25d846511c6239447c92c50c9e003429c847d21fe002c4a4853900e211f4006876510f21b1c9d692fb06a650a4859487988be148a327c047086a0194355846511c623e4327876521fd193e355806508ca238c47c864f0e9643fa42ec6670e11193e032846511ca4b14471938900e2087c32792ed056e036c06b81eb013200a442e886321652176038864f275a39d40b3936717ca4beca11464f8d8e1b2c8969167036a18ec2cd85d08a771bc404f828a89af1dc438740d990ba002c006853b0c7603648a193950c9e135c892464f8d8201c458089490c9d135e9ca800b00e214ec42e800d0c7603648a186c125da0adc0da84d72172093c0f68ad3112650b43ee864889af217429d800d0a7218ec06c81b5272a002c8a186c100e24bb415b84b709ad0366006800b00e214e425884ab0d9a44e49d792ed056e0ffc956939501b2010448788792251243e03886cd25da4ab44688949217a504c534819f15a521e623e800d036a104443c941311264d8c56748799cf639fc1ac936712c641d401081090af600f4966942f03b2135426e80cf22b20a848a9453ba72a14e4005800d10ba1b443b2890f00e211f49a0894922921aa429d464fa172093c0f6819f285a2b4a29dc00d0c7614ec43c88f511f20d4c49b8925275a4b5436a86c7056e193c38c9146921f003442e8765001601c429c847d09561b349ca93af25da0ccc15b863b0a7623dc47a88f92546217c49282731cc219fc43b88f10daa1aa473288d1129243047468e9100c2067c4874e65a0de23fc9b690b49cc3448c47f88d1216d23fe030938a90bb003429c800b00e211f47328e61222612c425586cd275e445c88892ed06664ab4a1c88ff10ba4d9c859810300c2067c054890e90bb064488891170c7639847329439272606e4859806103da4fcc48740d980e211f425884ab0d9a402489c92ed013600e426f82b7255a14d442e88f503b6217c83a80d926ce504a73ec6a70e9614ec47a88f9126e249438c864f0da939de43b84df24f9225e478864da52a1b5206ac3fb0849002e006853908fa002c81a903701aa40f4326863b279519363b287672082411c3f482592071035681b84b104ba4102005c00b00ca00349ca853908fa225c87c8e77220612dc87e863b1cfa14ec47b88f52546217c5c6846508c64eac326910b0b3a42c40378065218607ac06a8003088e15ec9b6906aa18706249b3835720d62f945904e7d801a18ec22f8767221a1fa43ee90fb221606d42cd88df167139de032847d277123ee47c90fe912f003400593950a7211f447d84b71cfa019435c915711c64e244748897057239dc12c80db281623e486190ff8c7614ea861c76703da430a838c1ed216d39f6888863b1cfa42cc2ce819f03da50d273ec06500de4db483681ab164123ee29c847d0016455c474889711c64e2435c8065272a23ec15c80db1cee0974a094e779cee036a47dd1170a7211f4005800d22ae239496288e311f2117c31d826109764c8c29d910f008e13543ab87612232448434c845d0aea172c3ef92fa842b1a1404d8039052602c4952931280174e5429c847d001a002c87c90ff0c7612c403984ab220643f43b2853b11ee23d447d92a310be2224478821520d539e615e9106842b4db4858940d00c2067c06d82e50429135e006863b09ae4ca49b392ad15ed135e89a800d0c7641c446f94371665002e29c9395001612c49fb91130572003431d84d72172067c0f688930fd21922449cad525e22bda26bc539272a002c25891130572003431d806f096212dc89a847d09ae06ac44944d789ae224e9b6907089af018c449400b8a7211f49f384ab2876018c00692b50232040c054800b0572097473c8e7d217a504c89c943d09ad002e0318e651cc242cc0059110a87b217c06d52b58c76018ca1c82b904ba42f4a09913920ea067c06d857b256950ee006853908fa4e5403784ab26da18ec03194390572097489c90750356224e2bd803d0ba6242448392a310be224c22380db0c9a39de0f58e77048550e6888911711fe41b2a1bc95926aa1632984c4dd261149f693e8536a86b504456954338af606642e7542f8ba64a642215323a2ae4c8c29a4b21807a15ec2e98909120e4a8c5c68b21088d50a631d819f0ba1243e0f684d710be21c4487542788060f0a9f9c09b27e621daa0ed2c511c9506e9d594158b36507243cd0b903da067ca0888df15a916661d493468aef19f436a415d8cf61d5c36a400b833e07b426b885f10e2035406d800b0482057226bc63b033e221c47a8907042a084c29a85d30ba20f2c30381dd09ae15dc2cc8878a7ab0c8c2c548ff8c7606ac9c9485d8a6a02bc42e88fea59b4b342e95395812a14e243cc5db10f14e4e9ea88f0a7231894389538f971a455a992c63524e14ad643292c50ba5)))) (q (q (ReplayFast.packedGroup 6 0x1b8c2a89251092248cc12393eb0b02183c09f926e90c708448b1847d092e1274444421382d2045a092c1252486218c92c848b23da03d407d9063277e4942092c2130422458c0229025024a08ec1ec8b9a824b490c431925909161aac092821122c60114350869f246649743f780392636234c5c680d9124e43da5cdc21325160ac44319259024a08448b1804523da41e41d883b700e24b5404b92ed070a0d9433581672679218e09292430422458c4318481090e222691992510a8a091a431cf6f1ee208448b188872352011434a823b024a47b4431906300da03d404b8859204a084c1ec8125248608448b1831f037a42bc0f090f70b62076c2ce8b9a90c7490c7b78f710422458c44391a90d72011409291ed0572218c12c90f7124e484a443c04500e241122bbc6950471084e09292430422458c022823504721a5434f8213012e0e4c3f742138422458c34a92590d561a84919848123da01c4037806d235243dc83182b910c50496921821122c601148f68f711ede11f404a8125246615dc92880f901f612e4831902524b200e404d8213046a08e434f925d2636234c5c6893924b609cc12e921323520c6c9fe42138d5648cc81280390422458c022828d042608ec34f925d2636234c46b8b8d10ae036405690f703b2076c9b990ae84274094919821122c60f644438429063e4974857859103c215fc1094887a16247b22bbd243024a022c1089163008a47b47b88f6f0a5612ec8228695235208ec2bb885984b2484a2bbc125246611f4108916308520c7c92e90af0d1200f46f3421383564c1a092c4b524a2049483180650c762222092c4b724b21aac8f684b524a21d941089163008a1a8411c823b07b210d4045847d01ea4094158933d0aee042431d8923124224944358b8d11f2036429e90f709aa043422e90af0aea06ac0ed8035024908468f68213042212dc85a4211842203e4928821301ea089415791ed204a0a3c42c888717cd216602384ab0a3a30c4349886710b24faa618d1ed24a2496c3a992590f0a12746184211a3da08445f3d0b721ed22ee2b3935c8423418c109804702a6018410892510c76222445d92590d26219c9f5860f17ce121c9219419185b159c9cb4be782a650441988be6917709a48f64889a3da11f425584b724864ec492c488782a6490c2d8859d090e30b242cc60f27c508460a99063042608948f680fb096a4094157828f033e07b406990af042206fc132921284232b2c57081f5283e18bc57385bd15c9034e0f6809b051e00dc03081db015a214c42c885f1112034c1728210842708648f69233217a43dc134825104ca49648d4921300e2084c07c80fb0972418c81285270fce018404d90af24ba0c347464213a17a43dc919819f23da09448d4807104d2496436093ad06664bb415b8265242600fc346822524a21244109906301ea40941578503217e0a3c26f80951851084e31d8491033e07b445d888711a6084c85c844726360764857857524ba06fc9e848bb80c2217c43888bb01a543062f38642a17f14ac919822523da40941578503051e137c57150bda16e47b285cc57b088d42de134825104ca49648d48b01242542d61349258a16309cc9094e918eca1d347489250a0f309748d45071a3da12c412e9258a08f167424384668aef01b48f6827304ba09a490991a922c6065c214925b24ba1d342bb50458d821a54821d3ad25da08ec43f8238a0831a8411d503d87aa107c81dc3b1056140e63508238912f19fc44b503381b21674813c83b11c9402602282349d23143c92d4e8d807a10b4085800f273139f631585aa9bcf15ec9e184469bcb04dc5f2c3db1277184c930450991660d12281c5030bc214220b1c6cd02c514e63828784863b04340779366832f0b4c93f40d980d224ea005c0d9001614e423e8be5207a4e540cb903300d2167473e8949208a245c47293850a46379c6f280710d8e4ff49d683331136409c021831d0206067c0ef81610212051a73ec0d917ca40f40cb90330b3a14e4005939520720694291903900e21b1c976903705a209cc82086e128062cea0cbd39501b22f9481e800b0a72003473a90450d6a01c423e863b0b3639f482086c1096e2c049d6903b20720ccc0da8b39032e4ca48134e7d9cea41142cd863b0d6a01c473e86c7275a40dc1a98273207139f6821874b27364c42732c389083d2f969ca800b00e21b3406c8539095640ec258904108fa003431d8be52066067c97682b71cfa1cb481b87651cca2cea5f2c07111a24db48138be5272539962cf82731cca411273ec00d0c7639f48214e65907a40e24adc09b0072137c4ad4e6187ee1082590c03909be29a629b88f711ea4a8c5c693fa926f019449c82bd27d1243e3b2874b223523fe36592ec91270b341e14879851219da432c5e70bde1492399c1170051193e49186d48b1317b42fb8520849f1a3c13d40db8b12117206cc00b01b2117c29c80db087a12ec1278b01129201c400686c125da0adc032847d0c76219486094252756239496285cb0af21f9c85f424f801601c429c80d908be003406d843d09761b0497682b7275a087c23e863b10ca093c73a90b5036a025429188df0e66266436f9406849f093c32790c090cb167443288fe8c9f019435a941b10c606d485a424f80ca093c89881b5164241e40dc936c849f) (ReplayFast.packedGroup 6 0x5176414938a95772aec5f4545b87ba030c0f08129026a022499e9414a8b315643058642a89b02fca26473b850203b439d840705b5515e40993f0a8ab0dec1788418a8a707fc5cf545181da4b42a27c7171005513605b8028a897207c9f8544981c24b22a23c5e90a09511634c93eaa887081c69c4abb9576081c69c8abb03fe50945cf4abb957633da9a4d349100150a64139428a88304fc2c7543f8d3a1162a1ec6c7049150ee03b82daa87318942a68642a84b0f74a1254378e5a0b5a2b5c56b022d50d612a9172a85f091407282d4a853158c32454258c1a490aa11c395083d5056061941485870d040f682c2a82b0784a1182b0a7f7506415553e987fa20841ea839508452aee55d93e9282a34e41008b9f07aa107c1d893fb0186078481e9423855604d4a0cc69b047550561ca8abaa8270f54966540d8ace16b2a05c8291a79501e69c8201173d500e2a88106a7fb11d433b53fb9a7208045cf813727ed0d0e1208342a7ef030c0f053f390524f429f8c54f0c914fa655d93e790564f461ca8426a79704fc19553bf8c120cc29dcc07700514ec638b8964a4271984909539b8c1a20ac9cbc6250c892aee593819103fa081455d9396a7331c1406382b0a72f34e49ca9243173d4e563068b9ea7170e44213536787fa4d76410842497af01f495b496592ca200a55dc3d507ba2aec5eb820903fe2b425ebcb1703fa2f5a9a0c62924f14ca617a8241117a22b4162532187ee0e2c211525d880a497298cc3b705594c1e2b3858aa5f70ec415652f1828a4982928d25110094b361fc8424a56b0fe416d52a58f6e200294dc82b24b549fe2f3858aa4e70bd42304603879a180c05592678246077292ec0e925fd496e3048644a4b31b041245251920625ba921c0c3268d48ce15582850e11484e3378708a3db0fdc1c19266a353013c11a51678d2a08da8b1c60d2539457611b82350cba004497651538c1a4d1a8a4d32108cd451e2bd85d3258a00f446c90b8a27b06bc2bd803d2536111a898c695225b011411c51259ffa12c40ba80969ffb12c4a0c493980ea49ca087c10f060121fe313880c834315fc9f84125834221fc0cb81252351065e03b8196824b049449c8ffc8f7f01243df814f251a4ce287fc461113a0a6a87bc7770dc5430e0178499217142de0258238a15f1a7c11b50638d761b8a5f3c6932631222635090c2834347b40d091a9024a096c7fe41a1824a3ff4831805923da06845f392591112484c85b8b010fce43dc92e90ff215e06541339163207e11f4043884b109e15f495192c50b9e4c6c2ce9124a1ff2f9c92c8889242647b40928ffd21fe42d602790b4a25318bc9385125a46612a492147bf80921efa821c6a100a6410a885c04f0d3e0c9411d5107809a115a449c2d1112543f6350805308b93dc61fb928e83431cfc0928ffd20c647b443f90fd24b21ddc92881a11ee243fe13391629ee33dc47b78125208a012c08041a1a1fe484c58090f7216e04947fe8059002201fc921848904ce458c0d08695216a08ec04390af06060c84425884d0216497443588f9024e14dc2ba857f09aa117491950ff824a09c47fe50fd824a09d47fe46f18de20a2a861c05327d542fe25381f8a17b1a4c25981f8923b014448e41f9809a07e228dc6931861145e28b851aa16f04947fe802b006200bc8b190af216b1a54858c31f047541e625986e2a0e3132c379502585ee0d9249ed38f109121fe92d81251ffa21fc83c9071204a012c49e5079a3da04947fe826722c6014c24c9232a0e32f9c92c802b002204947fe91ed04b609c413391a92426458c3608b0100a6013c9d690f7246642bc199805b032a042c0438849109a21c447c81610b2e41c492892d90b3a490a838c75309be14da748c09b0582035a6f3c6c1070e09220d0c1251ffa3dc47b786950476068487b8e912352097c6f392129d2301ec8224de7824a3ff418f81ad215d06860928ffd03420654909831f215d30c6254845897cf04947fe827523d9256e358805f005a2164232487f824a3ff443f893da2c6099c8f6487f824a3ff4444921310fe46a449cc25b23d922260928ffd04e247b243fd25b024a3ff47b88f6f23da09d443f925924a21a548228b01047601fc1c9924321ee04947fe85b10a9624f243fc1251ffa3dc47b7827524b21a548228b010476015c03f807721ee0c7c9219063215e122401781951272216699080868f73026c0ed80ac869b1a7c11d421185ee0ffc1b241259ee23dbc1089163008a049403988590f7246a49d7834d0d9a4bb443f82390d3e1fbc092834d0f7246a41c393ae8f73049483887b88b0317742d7434d824a1ee425592330422458c022823b0d3e49742bc885924b2197411a91ed095e49442c080731ee23dbc139825d242646a446893af25da058c87b834d069e0adc140906300c20f0c151895b20491ee642c92590b020494039821122c601148f68e91111208ec350869f246649743f787b90af2149c2c88d2c911347b4092807310b249641089163008a222404b4b9b87b24a2a3dcc5510f0a1b143dc488984e6097490991a9070a4eba3dcd25923da1ee4976907890b30494039821122c601148f68f711ede1a5425888870476025c8d4839310b1218e06385028b030494039821122c601147b88f6f08fa025c43192590d2a506435f823b0c56)) (q (ReplayFast.packedGroup 6 0xac424a89fb29a2011c3a3883f1cda138c6028c370576281472e483f808e09a4128883f09c63c6496f8ea4907f094434380430e8e1b9c01581d116ca1be461b8935107e023c502822b15c6047470849fb9d0a09a412889fa892b27bc1d583bd056217dc0ea81d10bca075c969804f0a0e12547908dd91c5a138c1498a0b83b62d924fdceb925be3d6a24ac5e50bee075c0ea92d30a0e27bc022802b07560ef415884951ae6096c6dd92ed0d8209d46e844958e8e0a4c4fd84e30d0a24646028c3712660aec94b9313140a360424a85511d59281697686c10aa21e124fdcd8d04b63a9497686c104ea3c624f7c3ab077a0ac4a6e907907560ef415881d50766075ca6994cf29a227bc16b821f141600a24f7d4d113f607540eb89ef29c628147b382bb1d6a092e10f824a940b27bc4fd85f703aa17b40eb84e109c628147a4851f057610dca0b8eac940b07540eb85510a962814014866514061164a724a05886a2814a72c7471e41538e4f781d503ae37546ec8747057636ec10f8029086a28142a894daa9a3538ca688dd4a99f17dc2f294cea9c70a3c1498e80a9a70eac1de82b10bee179476e8dbf29c6533e2a28504a0f30eac1de82b10bee07542f281d7299e3b746df94d31cc6538c2828507086a00a410f8e9b0cda199412b8ed90eee41e2a71ce63052a07540eb89fb09c2138c76a8ecd086a00a410f86651d36116425a94e184aa3612a69c3ab077a0ac4a6e54cf87560ef415894cf29ca0ecca6982d529a617dc0ea85e503ae538c14989ef05ce5374a6a94e70052280c3bb850529c1539e2fb85ed086e28143bb8520a9bb07540eb94dca9cb533c1d583bd0562534c2fb85e50a261414a7094e39b76094412e8db70aee3742a70c1d503ae0a4c4fd94db09c24b4c75694df84a20032a6ec239043a198c01449fb83aa075c4fc89fb0051536ea6d84e109ba3712a6dcdcd09c63c52a6cd4d5096e535ea6b825104ce3602a6bce5d04b635f2a6ad4d504d2097472e54d59cf6094475854cf87560ef415894d303aa075c75a94cf00520874a6a54cf87560ef415894d31d6a533ca6ac2511d01534e2fb81d50bca075c10f8029086a198c28394d31baa535411c8e80a9ab10d478e86630d8e0a3c4fd84df1e8a09a47ab877704ce1b8c25c8d9ca9a717942fb84350a0e534c1488a0aa9a7198c21a94d3052627ec27182391cd9534e11c8db693df07540eb89ef13da00a2a68c2911b6d533e3318238a04f166c81393aa8e030c8411b46fb8df61c0433b54cd887610dc2d654cb8d321a5c2c554c98ff21bbc2fc54c78442087c16a40a58c22029404e85f9075a4d1aa62c17902fe00a2a61c6190fe6073430088bea9831004317818103ed52fe200816d03e552f6317816f03e90e6e317816f03ed0a76200817d03e50a6614e839b05314e7e315939f0a5152ee2a193d6a7771dcc9dd54b992f6081c4cb5443a35e12647e14abb81ce11dc29148bd87ea22f2454c8a917d22aeca218cf6a96f1f2c2018631101952d609b832ca96717742f09464a9633ea48ac8263220952be2a29304a95b18ac23b8528a957101c16ec7c90c5a203216cc2dd07620b62a54c62b02d216baa53c139259d52061ed9480a94b03b439682daa94720743e49262a9431f240f3549f83ba02a407f52938fa64a4aa4ec15301a207baa4dc1390b1952660b981c8a92f189c40f8407101d52563069280a8a710649328800957722a45f493b11575502e06281e29577514c67b48a991522aec1ca940b084d524e3658248a92315bc08b548f914e2272a37c39528dd108e1e9838f0845523603b92d4a9170b8c13f86f701560a6aa44c27f04820b12a43d3af0a45521687981ed20c1501e38b8d24a52705d41b24d2587ea18844014c6f85da4a4a55dc8a917d22aeca3e8d25280e0e541eb933b18dd520e26892c89a4b4f444108d24a90304dc0f04d25a80e4a7c6a083f10c423494619547f8a622592692cd391a4a205437b853124d951f641593f0a8f70fe494753a38cd24e8a9d8c60d066143fe13f90fea4db0b8c9d84c2f8f2e043a45ed26d03dd22a65f488a9105622f2585c461113a0a5a45ecb27040a34e2454cabb17d222f45858b27040a30bc1eb88a905be0bb421283f918d930be9e28c2e91532fa45938205161622f44548d37278b18349cb48a997d22c9c1028b0b07ae4c849e288a9272e3352454c3d7268e51ec054837902aa22a4966939718d551e61c8842291530fb413f8241115251e2a3dc6f7018a3492a3cc2c50e2a1c5c9cb8d3b115718c489348a9915222ac48288b528da0e641a053c5840a183469c4ca780f64b52594c69b046d2c963e5880c917b22f41eb8b0b964e2fa40fe8b9e95c30904161c3ed039e0b0a45ec82917d2073c55d92cd26422c941028ae115e22c2c1f8827f084e4f141b6839116522bfc3f983cd05ea0b7c12082c3874622f445a88ad05852c964149321259a2fa40e78abb285230bc5928c6b19aa05541f8827f084e4f141b683911a76329c3f983cd05ea090441c88b3068151de1eb9320a8eb20a4990547390424aaaa38c545020551be1eb8422a53f031494f546d84fe0b8c14d546b8c4e207c3225469899213faa33c551020951962a8872d01da1492a24c4d12891518e38186fd0ced51861bd9316a6a715649a94e6587ee3992a2fc0ed05a9) (q (ReplayFast.packedGroup 6 0x3b64015883b1d352b8e0238ecc9077095c1318e63008a3612015ce3b1db200ac023804312922b8c7668e151dd2236424b857b0332167c41d402b80563b4476c85ed0be636145a8883d0b5e257c61ac54b09892d460298ae584de398a015c02b1c763b64355848b01b201a447088e9254621445718d850346021a571c04700863b344788e1490b3216448b4a77877a0ecc95f46818cfe1a0476680531cc5282e02f805d00b63b4474d88d11c75250613b826f1d9242c4731411b89e6116201bcdbf015a17dc0ea85e503ae046c01b8029086a3b344a08ed50a02137c338868f141629d63bd870894173b542f685e51dda190431c8a76928336fc0eb81d5023600dc014874f015a1a3c3be89410dc527ee2bc9026928310dc76884b91b0a017c21a8ecd090200e44fd88531d9206dc0434853886e3b4421a8ecd0bda17942f987e70fc23b942c58ee90b5615e42cd8a7e806f046c3a780ad0d1e0eac0e885ed076617940e988531b0a00dc76884b10dc61dec3be8eed0c823b5431c89c5084a1a1e4f181ff149d00de08d874f015a1a3c01b847d090e1a1a01bc8531b0a36fc10e8e63006e087c74d811b015a1a3c4a088d304a63b245058ecd26361f9c7724a0b8bca17cc25b87e727d6149c2c74941843e3a6c03586b9043a398c0ea81d3171a03649d584671c763ba42cb818f06ae094c7644853843a398c10f82551d351d3e0ea81d72799046e056868f077a0eac015811b1d9a214c6c284990e9e1df42a289410cce1b0435f86bd0e1a3a6c7688ee9055601744a8804f11d2385442881ad010d25066c28ecd09321df434786e3095a3b4402f894113f71264425884925462e349d989511dca1f6477449ef8a7e1b8a3a7c11b1d9a214c6c284990056005c00c80ad0d1e36fc76a8b5109be222c3a7876f04f51d3e4f78ecd085a1a3c2f283b90be63b84370874f0fc61f74772858b0f323ba4344857926361e3c33b86af14ea234c37288328e9f3b542f685e51dda190431c874f1a9927be76a868f0bda1794371877b1dda190431c8d20911f1ff4693488b8bee17b435d86bf0a3d214e08d88530159216e333871090a73b340218e151b7e17942f9857b0b1a214c76a8b5109be12440488d1e90a71a3c2f685f30efa12e437186bf0d7a3b4477485ab0902166c69446879daa08563be86e2823702b46df83bd0756014c15580511c2a011c6c281ad0236011c6c2868f08fa11342548ed112b633cc770411b808e361408d877d09e61c3a08dced5093e2812056c3bd07560ac44f780ad1dba36fc08d8ecd008e36140288e15035a014c731829503a217b42f9826f04d6095410a8ed91d923a6c41e8b010d823ba42d78e3b275a167c5b48ae51876048c1c28c12842b011c6c280531cc601442f285f30b1e09bc1358ed90fce3b2208dc0ad1b7e3b744f7802b0d0a046c14a8e63008a013c6c28e15093206b486188dd10a2021c02f805d00b23b4474d81631bd9046e2f285f7087a141c0568dbf1dba138c1d583bd056230e2056c9ef07560ef415885f70bca08546ea86870a0e3c744458d9d008a53444fd80911e6a02b470180f91e8a137c23f8c28815b3cd40228e810d1a08640218e2b085a00ac0e8809b00ca076c056808f10a6216c5588831111e046c1154a0583a622a24fdc21513de222c6ce804513f63a02069c19301a527ee2f685f304a209941348eb51e023d5c46889490b5e3ff2445c21507560ef4158888b04ea3d5a445c2671d021a5412d8271046e3ad478086c10f730e1c9d6468780a6011c740849584ce367210ac9ef07560ef41588495042a36cc04885e5008e010c2fb8507140a0a4c34384e31852282c6db84911c3e143c71146878be6179402380430b1a0a4c01589fb1c3a1a1ca6d8c29186a171c0478ae28d0f1a1c14982691e321ee41158265061a3bc43f38f248f73222c42b80f90f7237d26ddc09b016136de2fb85e5087a12042838c289b671254083851301f9282e0e88a0a940b17dc2f28d73008e0114021850729a236dc1348dd1140a36eca6d8db31b8a17942f9858d0af630d26ddcdb31b8a17942f984b90eee143c6e487e31bc216343ae84810af634b2502cdb31b6e37141d585e5077217cc6ee832f0b26281210ac215092a09d46e886bb1ba20eac1de82b104b6099c1388dbb1b6e370c9d68695070e08da10ac49513de37646f88e2d042a09d42898dfe842b09d410a8f1900a63a161338e7a842b121410a4e2d8a1e09d47984df18106041a6ecc2671bb2020ca6b829313de0eac1de82b10bee07542f285f303ae4b4c02786950a0e09c46f887010b26096c7528e111d7a138c2bf8c349be3096c7504dd984e2125435d829313de0eac1de82b103aa075c0cb92ed275a38b496991671bb21c8481f838708fa37c4778821589c60852716c6bb275a0eac1de82b10bda17cc7348b01107a38cc74785af0b3e068c1c68ae49bb300641d583b9009e1a548b3932d16ca1ea41954b65877217cc41e8b64980b24cc94b931296cb1c043cc4495877a0ecc24a80ed05b528162bf830d182127ee4fd8053008e35f24fdcd8d008a39b241fc353270d125624a883f13f635f4a6b827525da1b0473d49fb907e1254a6b826704d24bb43608d98926b016c0ca93ce907f125441f8db704d209446e892df1b7520fe2f285f713de011c28383ab077a) (ReplayFast.packedGroup 6 0x272417382f1135a26dc16a91ed275937c6a6a8e7b0d8e09940698efd20e6393a6eec1d503ae076c7138043005210dc3318f3100861dcc3748f191bba025c2aa87089bbb074c04a8dcd890222a25b2cb61094200ac0568b651bba0ef41d982db1b99377644580f90941373644584a10bee17b407c92eb0a512d967ad8f19077a07541d985e50be6075c75882d70576535412c869b008a08ec77e802908520c7c7af85931c4e15fc5094b6196ca222e4458b61032e040a6e1c029086e148268fc26900192d8644583bd0766377468f49df9e3209a473649bf886e147a4c8c38d02ea370a445c4a1005602b41de83ab03a20ecc2f281d31b9a264415589bf13be0b5c68f94d50d1e222c7fe84b10dc64dfc3bd84251be20bac5b081ff177137c62fb85e5141e316c6318a430a5a140462e49df805626444ef49bf932200aca6a89bf015a00ac250899107560ef415594d511161a3c0e981d10766179468f8ffd09620b9416f86e326fe1dec2128ae2948707540eb8435008e00a24efd4d5137f02b437483ab077a2644155868f1be126ee3398710932337340eb81d525a617dc2f28501043a12840228029148600ac05681d31322371423f88a9012a07442f685e503a6190c31d89999332271c0fe89e49323075c0ea821d008a00a4969869b13223a9402281d10bca17cc4dd84291e4a08ec18f8e1d0b26076c2be89be93770964778499183a2074c26f847f1376277c52f809503fa2642521c43709420eac0e883b303a6372478884df1376277c0ed81fd03fe387c4c88a43037e107a711c21d008a00a26e6cead1b9a128401581d503a217942f981d704ba094412c8f41001a3be410e92d3008a42d421480291e2a388c7a685930afe076c4df4df5808a53726f8c76f0e15378610f8cf29bbb4bac0b182da9bb30aac3874dc38fa20d926dbc7e10b5d33ce34783b90be61ba433b87e70fc21e62250c4a1020d16a63b78708894300ac2508b651b3233cc1de85a90766144416d825b25d63ac2679c4a116ca33cc7984d7984e23bf2679c4a116ca36640e98d791e3212146794d79805607540eb92d31d092d96056877d16ca11f42a28d738d1e21743714b6583a633ca571cc2316c608045dd49ef8bee17b429448f184ce09c473445a9815a1ba43b985a911e21a3c38549c3891a126478848f1815a16a4250802b1b321ba412d826704e23ac473d8efd043e1b1c34d94dd16ca006433b45a9815a12841de83ab055623c43b9869b0b52075c0ea92d303a6143c26088a891e31aec05686e90ee60eac1de82ab0d3627bc38445a983ae0754969847d0a1e16a48318d988b5311f42d4848520c63cc22d4c47d20c63c62250c0ad077a07541d581d70b522b8c25089c325a60aac47849c38a1e35cc24d848f138535ce6c884831b1912862d4802b03aa075c25092d31872128c2d44ae38b5207540eb8ae31ae64b4c250cd790936128478a4d799b2a124c6c64d738b5200ac2518c3895c700ac13a8ae3187200aa571c5a900560ef40ea83b303ae4b4c5718d8d0906364428882db04ba4bac6c048f18d3223c268fc5f70bda147a679c54b115124de04d89368b5300ac0ea81d70b522b8c6c692d3187309a46be4ae384ea00aa4e1c50f1e2123c627993ba8b5300ac13a85a8907707540e8804f029116a6139867f1ae6362401c826904ba35f46c085a911e24c6c6bc910b1b4916a641e8da90d52234c9518b8d12461b543a687651b42365436390731af603642878d90806f1ba4996402b806e3b640158ec90b5209dc6c245a9806e3b640158ec90b52087441d45a9806e3b640158dbf13863b241d583b3083e16a24e1c0371db202b4502849715c630e22d4c1b503aa075c2d486810052011441dc26d1cc51a060e881d312f225f40ff898a8b5307540e885e50be6075c0498029086a198c766826d1cc608ec2d48e150b1a076c2bd89be8b5310dc76884351d9a17b40dc910b027e38eca668ee50b3a15e453f402b806e3b646df80ad03aa07440eb802b0d0230e441d8ee90b5238ec68f8db7129206fc74d8e1503b633cc0148437138616747684cf3843a33ca6dbc0ad006e3b643408c3903a622a46df802b10763ba42d481d503ae36140e18d4d005219944a04db38a96041a6a6c435086e130268fcdbf006e3b6401580ad0d0230e441d8ee90b5217b42f985ad03a611ac45445a9832207540e981bd06ae36140c7802d0b2e16a476886ab00be4524043483b9db207542f685f303ae074c3da883b071a063c2d584371a9920ee3da8ed903aa17b42f981d71c7616bc2cf883b1a3e3536014821d043e349e73182571d35347e0c88435086e3b3476884c100d2409c0df857b1c2920ee0ea81d714c629940144681805600dc76c85ed0be620ec74d883d1dd2347c71d85af0d0211f4245895f1da11a062cf81d30d02361404988a88d031a040ea81d704de398c969804f1d9a385486192992865347e0ea85ed0be6074c1a9818f11a216aa015c0371db202b40ea81d30056061c0c2835306ae3a6c41d85f303a630e49c188a8805707540eb8e3b0056265421a8d1f0052087c74d499583aa17942f981d71d9a348470a858d0af606644ca8993005134860ea81d10bca17cc0a493d5028d347e01b8ed903aa075c9698cf384ae398a61cc47d092e12747668ed516a31a6408d402b806e))))) (q (q (q (ReplayFast.packedGroup 6 0x37e47888e1f1b92026c74640b383a602cc6e68e1c816716740e881990166371456044b59e62095c73844959cda095c78c40d98be617942c685ed02a616b47548ea51c2202ce2ce857b03322cc2056c0b31e8a12540568e8101b2367425c8f5704d23b7206cc0d91e6a017c25a8f1d015a3a0401f849508fa173c72981a3010e125404180d9096a130479a8f1d08fa212c42492a3171a4ecc4a88f148b9f125404180d9096a13040568e8104aa09ac75a8b011e0103660568e81092a02cc7a284ad1e4902b606c8011009602b206cc5cf2216125423e80d91eae02cc7a284ad1e6a12e46ce805f0b9e38ac0d684b51e3a15ec3ec90270249173e0598f45092a03647ab84b91b3a12b479a84b51e3a1a5423e83ab07723dac9d988d3171a25447b785cf04761f8419545cf892a02cc7a284ad1e6a12e46ce847d096a3c747b593b311a62e344a88f6f11b24b142bc85f30bca162c85a883b1e02064412f85cf1d6a167450240d9843a12d478e849501663d140ea85ed0bca17cc0eb87011b3a12bc79a8bb91ed6162c2bc80d9107602340dc80291ca6533438640d981663d1424a87011b3a2ee425a8f1d095e3cd4355867f043a11f40ea83ab0772075c0e98e2b007a42e44698b8d01b2394c03780290cc608ec19581bd070e06125dcc49501663d143808d9d095e3cd425a8f1d0cfe11f42148f01221638ac89e82610b36167475a8f6f140b39d472947018da21c0479a84371df23ae2380c4b501061b4424a845f098112d624a80b31e8a12cc25a8f571b3a09d476e4495892a28145dc8e0300f201b43804bb9940a12545dc8e5300de01f43804bb981a23c8475a8eb11e3a125400880b31e8a0ef41d583b303a63af46ce80fb1dba0b5415882b9207207b4a688bb89d7b3af4790ca05092a01fc03887018e023cd2758c1d311523ac424c8d9c9d63125403984811e69125624a8f571d623c7424b8a049d6312547ab81d703aa4b4c74084351d6200a410f82571d693ac60eb81d525a63a0424a8f57008e09bc6ce449581663d14056849501f6367224acebd01663d141de83b30d824bb495f80b31e8a02b485e8f1d03a6125479a4dd5890a1192380c48d1b39125624288a8816717dc2f6852b092a14840598dd51d62013421a87011d023be475a82511db93c567b587d91edd3be60ea81d7043e01fc0144eb18e0214ac2f285f709fe02cc6ea8ef91d62367277cc3bd075607440eb8041055a033a758c7011d02099c76e44959dba1c0474080b31baa03d424a4701816637543808eb51dba3ac407a8ef89d6302cc6ea81d7009614ac2fb81d51d6208740148437266d3ac6758852b0bee17b42908edd00da3674380825b1d693be612d8d9c9d8b03442904eb180e6367475e87018a5617dc2f6930d01663754025821d0a5617dc0ea85ed03ae00a421b8521016637540eb804b0a5617dc0ea821d005210dc2f681970a3d02ce0548ec51c063be47908eb11b3a017411f8f15005a3b14701825f1d723c0485a8e2b016601e403a8f351ca606540438849171a245c3f08f6e81673c5485a8e2b0d2a3ac46ce802d03aa075c9698f1d09be076c0d3808710964a8c42a81a101663dac14687009e4b09bc7ab4f159d8a380c0548f151e433ad403b802a9e2b3a0475882551b393be6758849f1b393ac67628e0301523ac2711c1d503ae388a76ac04505653b1629585f701523b146ce85ed01a2148403980ac9d8b034429585f7015217b475e930b00553af675a825b1db93ae675a82631ead3ac603680ac9d5b08045ec4ea18daa4a5443b4e699dda096c7624e2d9dc2096c75c4df19db2123c76849a9823601cc4d44ddd83aa075c0e988a90122025401481d103a637744d98977041e27126eecddd1bd3261c0fe89d89bbb0824a5c4d8180fe4baa6bbc8a1119933e641e85ae99b737fc12e8de898e331c474d82751d6131c612d82631db12d866388cf905ca3a6c1208cda94ef09c475049df805600446c289df1aee01dc5b083ab077a29dc158857729ad29de5b0802b13be35dc03c807700ea36046c283bd076609646c48b651b420b5c15d87e114ed2d9600e801f0d7633ca5b0c02b13be35dc03b8d811b0a09746cc4a779af636046c885ed07660ee42f98da906d616d42d089e1867e314a007c00f024d277e06880fc93931a3c37144a18f9216aa015c0ad0942222c08d802a935b22a44d4c9ad092e26a24d6cf1109163c624d4c4811e611ee633186818cca00a208dc699008e12d408d402b96c200ac4e484a10d0201144d48b61111600ac3dc84a103a6024445447b9a9aa277c53b92ea8e1b167453f4681935200ac0eb81d5005209741398663086e1d3c5b0888b094202b41de83ab0766074c07c8b650e1a15842af8095055608ec4d68dc50f72107c34081fd0412082c5ee47b98bca17cc214831f0b161ee40e98b330af608044f047b98f7238426e2cdc51de2076c18f8e1c96cb0974139874f03a6025c45489df047637742418ea516ca3bc26eecea916ca3bd24efc26913be120c7384b65870a4eb2386c6710cc615842aa870c935312845b28a4313512d965b0802b1393087410f94d493532d846e8888b094200ac05683bd03aa0eac0e881d716ca1dcc2898dff1bba26b41558e7b1be20a3c71389a9008600a24d6c3bd03aa07441d981d70d36011411d874f0052) (ReplayFast.packedGroup 6 0x3dfa3dcc53f26e91d9e50a89d3040226aa3a7c0c70e1112d634784b48dfb1df438446e58d1e1c2232bc4b316a117b61068207155d129e1008ab888df1df44e443b98cfe4c4a10cc4a716a1065625384f3048d0366056805781b2015c63882190cce00ac03f80d900ae0864333802b18e201dc0ca421984322b9476c421984ea3a120cac0570bee17b40ca852880af036402b89df1b0a36643338c38832b1ba406c83b90be631c4363821920e611bc13a82671e6237fc7278e7b085e017c34d86670056374400f8011005a026c996823b04720c7c190828d1c4e1e640ca810b26d60adc06b88612712215441a88e3109a36ec32b8dd5010e135478c847d048d11be06c82191be238ec7688ed9141609bc3558e6308ca1a6c33388e9005636fc4288011005a021c4a081951c29086610c827704ea3b2210ccd791db1036602b85f70bda1a3c10c86670056277c06c86bd08de1b9403f80770dfa1ba43b789c90e1214fc29046fd8432199c015805713be11bc372807700fe27ba237c7e101b311bc10c866700560044347823b00ae277c06c8ee904e2096c7848ec116ca1b041c3876688df015c10c866713be00ac03d86e516ca00ac03e85f70bda01d429440d980ae086433389df0056036471d8db504e2096c71f8e3716ca01fc03b8e571c8e378c246893681b303641dc83b30d820dac2f686bb1022086434786670056004411d805713be1b043728321216a1aec71683bd07660b5c35f85e50be61b6c3f483910b1e511473489c30ffa2d8206cc2190cce00ac00885770d1e08ec00f805713be08742f683b30bca0ee42f985af0e9e1fa485a8b65064220342c787990cee1bf437f89c921fa0e1c1c987671c5a39a43fe846f00f2036412d833f1da21684672446f805611bc0404767877a0ecc03b82db04911d3e34782190cce00ac008823b003e015c4ef821d077a0ecc1dc85f306ca1b9403b824905b61ba433b87a90f311b963728a771d351b9612d825f1d91199e02586668433015c38686c1043236146be82651b122c0402b82651b121fa46d68d7b0bda0ecc2f285f30fce1f842d78da51b5220342cf86e50efa1dbc6ca86411b4218e43fe8d648dcb015c2cf82651b121fa46d685ed0bca2724372874f1b291b9623e84ad096636446c68069122e00fc9f6421980ae1c3436085f70bda17942f982191cc623c45808e3300b61fa43f387e10b5e3a2474781a30b3e1b944e4847d0ece12b42598e7313f639b23b3ce950bda1794006874f8c821d9c31c8d608dcb3a542f685e50efa1b840068641093e18e4698421984d6099c76487b90dca1fa410c46e5877a0ecc9b5943b107908661d985ed0f72203c7768ee1160238ec10c86c1043e1a3c1dc85f31dd21d3c3f386af0ffa3b442da8ee50f3210bc2d0878f0d161b923dcc6c1043e214c67946e592a62a5437286768e9f3bb41d985ed0fce3ba45808e3b0d820ef42f285f308be10dc03f8d811df2378401582db0b5e4afc026804925621ee42cf86390c82162c6aa470da9ae3a6ca708e628e03012407f45cf8f3e4f22059c1750389015e0598089016601cc03685f70bda14a438680b30ee6022c02b86bb1391015e38683b300ae0eac20f80b303a60744045854f1152046c039807100da26b42e7874f0e0207b40ce8ad5155e0834567474f9dfa3bd42418ef08e1b1c3405946678d360a9c11c40b38766015c1d5841f0bda179401580410166025c23e80fb0c8607446ee89b7132902ce015804101661d3c44585f703aa17b40eb883b0052087c4d48666907700ac2fb85ed086e20ec07d8520936f26dc0ff8207138d26de4db820114a126b60ea81d700de00ac020888b13ca199c10f8e75148600a421b89ad086e01bc0ea85ed0be6074c2d58186935b074c04a89ac93cb01bc01580410bee07542f681d313ca061404b9125097220ec29049e580de00ac02080b30e9e17dc2f689a9812a1b8c07d883b0ede14924cac1d103a6276c4d2820d13c91ee670a857b1d991c0671b82591c75015e2f685f303a6015c0de87010f72087c41e8a430b5e265404a895f13592656360838d27591ee602b81bd0bda17cc3dc89951b6e3ff24cac7010f7210dc71186668f731c043dc883b81ea00aa3dcc7010bee17b429080fb00551c0602b81d3011a22a403680730e0226a42c447018bda17dc3dc40578bee17b402b870100da01c4039806f1c6e38ec12e883a8e03015c0ea81d30056010404b874f01f6222c4ca84b71a4228140c3818506ae1c02502c5f30bca16342f686431c96390c705863b1665265633390731c6638ec1348e4e91170a9c6fa483b9c9e1ee65b285288e0317b42f984b10b55015e02b8011008200aa059c1d503ae1ee202bc0570e1a1c04059805702a617b42f98097111603d441d8667096216b469080d9001609444ca483b8bee07542f681d7043e370a380c0b300ae1c3404b8a43043e1c02386c5f70bda4c3a333d4d50ccd1c0625b94d90ccf349c76c40b380ae17dc2f6869b04720a9c05945cf99b637b2059d30f0055015e08d80fb0056022c038807301661a6c11d831f00ad02ce99880b30d1e1df425ac6e3092b199c38540b383a653544548ed91d36125424184b480af03ec015807300e2022c07c811b06da17942f9869b085208ec2c9802b00ae054c2f685f30b5a036410d83030166)) (q (ReplayFast.packedGroup 6 0x12c1a647a18096012419346518f4a19443d0541787920a5a6f0c7311bc10a6e1e4829aa7fb0f6c9f653cda79a011419353ed826e42dca404f319e6233341bc8b1ca7bb1a54348832c9e9b11ac3158f4c97eb05640aa8bf4a7b3521c16c52af88964aba9eac6970e154f3e110821f05ad1da64218768a79b0c9c9c98238900b1edc40253c982560caa0bec17d02ee00a29ddc0f325e601ec16a493f8fee24fa9dcc04900960cb2979d2f305b51bc636393ac8147028c37853b78ade17e29d9c5250a46133c9fe50b7a72642dc1934b2588062c929c9c3270d3e0caa9bdc40106c5231e021814889d3231c27448a7a36646e43a591b4867b0fcc453833ca66f01d40c2532587fa4c92164c3f30e2e0b22675c3eb07e633aa93cc63324f13c4613691728a93152478853318be2178c2c6532590463ac298cc16b28214bc69789117286a3f2a986c56f0b694bc6978826304de43e2985c92f12494bce39c93ad05a90c661db8319055907a615381e886273f448be825522410a7e1ec8313053d4bc67cf82571f5d4bae138827504b6461295dc2591f654ac60779410a54b15b43e187a91ca54a56a3192939c8e19da936c5e31ba9490e17b8360853f0a7c1e15149a28e362c1398d9aa28f361c76582771db544f67658e9f04be361a892c46b218718ac28f50bb84820de48b550b9876e0aaa7a0cf411f8138de3158e36a0f30904673506392d235924f7c63115ca27bc407504da7463c52823c68d228d3fee0b68ffb16c940e68c68fc104d644327fdc3650d964bb403b81f29f030f641168141064d0d1e45a83469eff50f4a49880a9edf0b6c16a86c71ed701c49d64f678f9630e27afc57923fd3d6e30e8d909ba31ca46e841458c220512078c72901e13c8631584030fa63c827a2d43d1e8935562b38d549eaf184c9f14f4da6aa16b27a4d493049a4b5403d85b09e8b0934a4685229e833eb412b8ffa9e6b20747584f319e620dd45884f3186ee33a277ccef919d13c963e988109e431ca44084f1d8c56257a78cc7b1027e0cb278ac6c30fa90ace1ec82b3064d3c4637084c29e131aec33b4eb988123ae2780c705055d13b615a871d09d938de71b85ac923711ac25e4635881218d448d4efda2d649648da4eb18e523ac277cc24119113bd60c781c69de311ac2914ee98446390a772c37514693b860b780f29dbb138c8fc4ed98bba511a768c5fb25013b363fc8285078508be1ec822f0f5e0ca219ec33d05893b061d783a506553af60b590ba9d7303bc9924eb58f5e0cb2078c81d25cd03be07880ee9d6318c44074ea98ace4dea752c6df1d371ebc3f74e8f845a04ec1964e8d86f20904826948d22d53a26450887c9d0b1e3c2e74e8180f64bb273dc12f028200a2739cd8d0b210c5e1ec83b7062e0aaa48dc91b00ee4c92738c24106ea45aa736cb3902b62b52734c3b707520ca272bc12b0051055e5888ce102ae2f42729c2fb0f31173e2e781a09c9f0ca41958a99809e08e2500c9ff140219da54bca97153219da725c7c925e5391e26786f29c870be40144e378bde147a716c2d71c3e0b6a715c04d098921e694688790785389e1f383e317a1388e02585769c3f01dc9d6493f85f60f0a47ec8fd127d3876159832e9c070f0c9468dff850a19da4dfc439137d37e6026845c9beb18c44044df180e24b526f6c3130785378e31a8409102105160a281e89bc31cdc33b4ddd8f96079a6d0c3db1b411f1609f85908e431f1439047cf9b1a08e402284c485670edc15947258f8a1f3c33b471f8e3e1c9433b4dd587b649826e8c5490f11373631585248e4f11ac2d847218e421c9c33b4dc987e649b26e2cd2128b52c8623f8b2092cb205c4b249c78076271a4d6c4a31359218625c8860814b07440524dc3892e4e4a6c8c3f3289d35563088d5493531a9c4d448f19b2223c26dfc403252536de2b794a892b7159ca4d44898912256a6dac069208d058e03f8162807b00f485c4d798c4235e26b2c3ef1ac936b6312846095cb18c45724a958c162a525f3c6bf17cd36a624c93b2834300f40d04da587ba490a6d0c61125e1367634a823a922f01a448b4d9987f64bfa6cac3d703c903ce31980f281b71a7406d4d91886e3be26c6c0532071219e25b886692bf01fc4af4d8980a64aea6c2c3fb073535f631486449af7091c46182aa9af30fd44004d658c3a4a922abc60b0aae1902079c40501e607ea6aac1451a4f1ec42c74d2181865202679c0c5294d175e3e5836488c3182c2a08640867b49ac40187ff0bae0cf4230400f813600d40074ce581d603fa66dc63318e303ac938496587d21c5c1748964987318d4204880c986317742f38bb98f6251025b2c16d08020d825b0c72905692d4693888a896670b5c16d809d27712cc61ec931906512b9639a87c710112a5626485410a0929de3e487ec948715343204a0b8f922022502c0510b0e51124fdc613268d27be397867693cb150c9f149df880e1cac40544f98f8e4eda276c4090c6a0ad44068723276d0d2627684f90bf10d1e1a4839d068d271e2be830d024d26b633f864d2765036e02880da935319ec9ee49959ffa18ac25886930b66219c307856727b1250601f868d088d23c634984a9186201fc9f5895d1117183c26488ba90c31b04429c55b0dc52136037810d0372062a41dc0710d96410a41acf8104a2) (q (ReplayFast.packedGroup 6 0x8344d25541aa82395a95dd2bb22fe096c7e952bb84e24aeaab8cfc522da097c8d7556d8d3a1172aacc3d90efe1decab688652a7e10dc35f86dd0fba1f8caac556f8bd617d4292556d8efe1dd4291556b8c5616b2ab4c07d08f5559e3668676aacb31fc2db8c84aac72fe42db8bf2aac3373423d4df989fa37e2aafcfd309063f52aaed1c5090a473aaadd1fb090a480aaacce532529387670e8456a52b19dc142929483d30f6418f81e8aaaf3f2c7e284831f8d555632e847aaaa717bc2f0858eaaa346cc7e4825f22e1553e1d783a50651553612882671f6d54fe10e953eaa97065c9755549a5e20c6c76d8d872293098c74f5147a292451aaa3c5eb0bea147aaa2c3a51c9d550e1e9933aaa8318ac4df5435827e071a0a2c3db02891eae17d87aaa293452413882751dfd4bae9759434aa7f0884156553d826e072aa9dc69b0e2154e64448502a5271b5c36e87e30ef6393c11183b72525084e2b782128d231a4434a8328aa6754cc22b53498ef613fc34993ea86970fbc9a4834a96372c6c58c85bf1a052c6e2e285b716353566a9c8b370b7e3562a9cc5c52a6f16dc59e553587ee0fe41264e1d80a6387218cc3d9063154ce1ed8141009a0782975d2eb2a6609741398fb0aa674bac7dc82591fb154c61ed8ee906560ca410e8e7aaa5f45342d5552d88b2005c33b552b8f42033a950c0c1005126ee33289ba85f31a6c896421385f2084a42dc65d10b523f647e85368f571eac9504e0387b2380aa94c9d9040226caa8cc1670381545e0e581c90256063aa83c207041a2682a7dc6010bfa2ea276ecedd24154f6e04780cf02051a06340845c9caf012472b4ead840e2d3e1008b98959f2b3c7568b8e959f081c1068b528bdb4f6c28f44a78bda129c2f68acf04162d3a2f6c20f0bd9129e10284a6a9f3005c06754778d3211526fcc6991bf137b60218e57012d0c6e18d8deca84f1fd417b9426a883070c18f81c89c3b0f6402680511c3950d6a1a916b22e609dc7d75435a86a3f2c1308fc2a86b098c12f91b4a82f01e4364802b08f6449e2d28516a0f312ec34c87109eff0f6c0e88e43a51a390c1e149fb818a27ea71cc205130d300e60185c915b10d0e1f5834299cf1544061810698ab3f0c0d69086988b18446d24bfb81d652f2585c01b0022053a30fc61f02b607ba57bc7a72869241626480c70a8a4b7244fd46d113e3642182c3e50c42205c3f982ef078e09fc6c8896912e22414a768847282e0c1420c48b78802336a1e7c0eb10d90b161d2880c852f32fc14b83fd254e0a5c1fe8c55052e4aac31891272a2a0ff45858f7f058a203438a82dd27a206240ab83cf116e2de40fe8af6916f06240ab87b528820f3ca8383f12a2e0bd412083431c7222cca768c46879f541c5ac8bbf178a2f441e782ed07d6090471c94f8858b0a5c9558c870c62449ca8a8bfb07e20ff440687b50e2a2c2c673907906e20bd41a188b7115a0b146228c5587aa1092162c2df05892c2ea5b8297852e32fa3b4c76912d90a5e6b7951907ae54a4a3b8b0b2a320f5ca8a929f259a3154a7d8bbf05da0a5aa7dcc89039e33a4a7d8c46852f2efc5e28bd117d6089c1e6948904fe1bdc14b54fb87de0bb41e687f329f551dea3b951896171fcca8c83d72a2a4a7c5fd92cd039e0fd4643947719ce0bd458595298186078495383b10556549e158804f28312c2ea7f8c45079a0b7c13f94e916155226176871729110b1613f82c4aa332ecc9e89518aa4b089c176906caa4707b41a054f9977e53e45e8548f9b1a2ca49bb8502852f523c14b5521827a072aa8fcbbf03fa2b9aa8ec38b084d546e2a2800caa332cfca8a81fd17f9545e5c481fd1621545631983fb18e1544e17a94ec97eb4ddc8d481e082af2fd40ab495b8c22256aa88c611268d39b603d92b88227044c1e14bf597ea39b283cd079190d543e064950d826a07821adc4091ece0b740c5411386b6044aa85c1bd03ed1e5e28e851309750c061118025003a061c1b5411382261e5c1805267879e18149335509a5aa37c403d81c0aa0f07340e78b58aa0b177c9c154f58c2604d4a7a48cf919e3592163d275058d540e3d893caaa03056ca68480587de2012a7fc227188953f63e88186a9f71c5ca7cc27f265153de02782aaa9eb032c0f154dba9b632faa79c7c30ada16aaa78c7c30f9a518a98cc0ef263200a2a77c56f022e0eec2fc47958d921e52a76c27f079a20e2a75c3d701a900860098021029953a66a78c470dee35aaa73c2ab0dd2539634d8708a4e70fac93954e3874e0ac2188c2f5062116162ee85848f3315c43cc415987de20143db8159269553863fb82ff0785201630e8804a9bb11ac261479d8f3a248aa6dc36f19d1534e21f91c287430e8417994d2a8470feca1154d98cba1cf2a6bc15929a1535617e8364922b1edc48a4f2588063c92675c6bf0ced31566758c5507de322a167c8211019028e16780a2a9a70d8c11f82c4a9a30fbc3db934b1ac9533e15594cd8d360b2aa5cc281251652a6156804b80963672165c04504750b1e165839f058d526e3e8817511aa36042d84c2d82ea30b270fc6c11c3d521e3d687f0a8b7159c9be544f8d7a1f52820c0532081511e1fc8420a8835104649837f162151061bc8371160550eea1d8c9306f63332a1dc37106ea327aa1ac7ad0ced50ce15882ad0f4b) (ReplayFast.packedGroup 6 0x46fc8d791b70eb61d0c24091b90a1e46c2115c5c105e200c4349868f0d2a1f843ec87dd16620abc7e9822b01f6510a115c68f0fb21a543f08b310892170417880310d2619e43ee837b06ea0e0464a87d10f9632e469a8817224247cc8e5826b0af2120411585bd1fa219444464fd385e21d6c1bd8375192a1f2c69a8817239612448ef475ba37e46dc3ad91b29d7347e424c8fd69a6b0dec1ba8cc529fe33ba3cfd5112a6108ae01f822a8ca34b144a585cd0ca2165c7fe92488893170417880310d261a3c34a87dd1a6a3ae4114c0310b821a4c34786950cf21f843ec87dd0452471c8db94690902094c7e691d122ea4b847fe42298452089c37b82950f3e3f4c224875b0922472a224d1dd0892470a3cfd44304d63f147e7844988921e7c3284fd39fa603ec8074fd3889223644a5865101f6404275cc2f12242446488887430eb6120488d800d0a1e444a69ac5c105e21a4c3ec87dd1a6a47cc2bc91ca9a6b1f643f086930b820bc420a844699573f142bc8fce888f46ec2bc91ae80634fd436f8cf70fba1f643f086df0d2a1a4c2e0844700620dec1788d35102e32aa69accd90f963502655c7e10fba46fa018c7dd0d7a1f643f086df0d2a1a4c2e0844706f60bc4018881b237d00c6330833306f634e401887d51a82205c7af94031a5d00c669c837b0f9251ac69c8609272a34bc0918031212e15e484e40319a7218246978fd31a6a189c19985bb0062054c0ad8be9081207da223c6650cc6111c40b881b1a821f2c66c8cab06ea1f243e5832d1a7234d49e58d2f0b762c9c095813b1fa600c40ad8eb917d13f4e8978579224500c686e884d1fa609540188e7523124ffc8bf50dda1ba15e487144478cf232ac22382f106ea514c66c4447a43647fc8998f5f007e19443cf8446a8a71ed43e887cb05ee34d4aae8d41045e18741c083e9250e514aaaecb27296a2e7c1068d39268222a2aaccffd240d552e1bd8418a9ff0bdc11753a58d261a3c3ee93a49ebf3d7c90d4cbda9fe32f27eec3a5074e116c4af83609fa73f4c2bc8fdc8b831f743ec86df0dba1a4c9fa8d190b8234f4aa58d5d0b864fc46b5554b8b2204e45da93cb041a35aaaa2c8191ae155060ff8bfe8b8334f45a085c90b82171c6b58d67280635729fac7e127e954c67e984811fa954ae7da84811f6554a669c88151a81545e113837f221d3e961008b6e9f473e8c2408fa4aa23126424691f704d644d2a83c3d72a2153862f785e10b15535ea6b8fa91fb6094c7dd54d7a9ae09ac12f9104a9af44ac12a9186a8d309c41359118a8cf4a5c22453a58ab24e9292ac00d24aa0c24906543580e24bb2a0ad2e112bd4ffe2bc93fea807182498353cb8c124f2a9d2c60b274a19029e5c58b0bce19129a4c3f70716107a009c0130022024ca90532985ea535a969c54726054a4e17b8385279549b6177841899e30dbc20c4c03880e202a462c7f304fe23146c84b1980ee4b7a0f7c3f503dd2696ab08522853f557424d848f238108de11a8237002219749d640c18aa24a4c4d280c1103a20a43f48387053e1cb4a1e9403018614eca3380eb0a3a102c6d08cf10986300a14fc9a50fd21f942a892930f0a500c06180bd016a031433389bb020a039c58c41e983a20a7c2f181e898072c5c60192f091b70f2c46d461f87da187a6bec6091af903561ea80d48f330bfc3cc43bd877a036437a83ab05613bd61f5932896674f3c5994e3787ba5052534c47f14d10c7603a831c99e3074418f926d06352c6671b83db1cf63ba41974b17963233c42e28b16963317242e18b1898070b941758c029a9b09a4128919a94c30754a7049a594c2339c949497d81d604124bcc979134a082c4be4979840208144bc4a619a9a29822f6c62b0bd929862a8810501c2039c0838a61086e4a4c1ed80bd018a54c477487e30f0a3bd485b52939052154408280eb0182129a4edc20513b529862a881070a46038407380eb105203045309293269e26ec2538dd51cf638de33186710e21298641485490aa2041c29180e101ce03b407580c10f0a1b743ee87e325be4ee411c954f065a243495b8e3714c24a4e06284a694c34ee40678da114c254c277ac9bb1cf654aa747c20f12f538e61038e3881830e4c0604e7382ea4fba060c0c11a9b1dd4aa5946694cb04fc3d88e731e3126de31b89b68d03353434084c491b70f4461340c191b603042a880c70a721c1428182af0dc2092e48288888183236c1c9855104961dec37086d70dba1f743f180c101d603b407392ed1d1e55145324e8f8dae03ac36e877b1052154431592a5137e4a4c1d483db1c8e19dc618d5072a5129963f186e109920e4c4ae8ef5269e30c49a440c18b0a21940809469177203049f5424b91b60e4c2a8946701da039c07081070396030412548db91b60f641c985512ae61decaac86e10fc654fc07680e701c23a3ca8b949b25a650d40148a6194fe29942db8a60aa2f038407380eb07b254fc1c9810703965504a8b557391b60e4c2a8810501da039c0708107039602fc125c12b04964baaa8cc13b045a0c9aa1ac12b2a31236e1c98551020e041404e81cb0276236a969c393027e1ec4a1a8f190b22059c9694f1987263c62aa2c2f72a8a243253fc5bd0b8629fa77ac01502763bd2618c13f1862554c28f42138256084a7e4cfc904aa45c24dbc9b713b6)))) (q (q (ReplayFast.packedGroup 6 0x24c44a582651f5a08746ce823906060f643d182b10f1a37fa01fc481091a3fa2017c02d0fba00bc01f84811e5a3cac8e5826504b244fc4439196824f117c243822a807f00bc01886bd08fa1b8c01687e10fb21f7401f81c7086e01cc7fe845b01f6025c3e187d10f92169c5fd9429038a109c0ef871f043a086461894b50272049a0efc4271ed603d45fd956f0f0e52ec4d282d9276617dc050840b251a077c15493da838f488c24880fb045500fe01780310d7a11f437187d90fba00fc911924920421a242488579007208ac3be877723aa4914923891909c6519c499403f80621af423e86e3005a1f843ee80731ffa025c3e187d117f6154401f8103086e1474a148427252a087411082ab07b20f74618943a807f00c435e847d0dc601cc2a880971ffa2fec3e887c308b610dc017802d0fc21f7401f81c70a3a0384a1481c5084e1e1c1a486fb0cee00a43fc81290c2a505a1a4c9bb260a184c61882199dca293a0e3c6bd08fa1b8c2a88102824f50ec51b83710b86288201fc0310d7a1b8c0398551012e3ff45fd85a70b4a1f243e884370fc21f643ee859129c23aa42c58a65025a51942f185e50206109c07083df08164d82017c0310d7a11f4371802d0fba4fac22c802f038e44c401f8265024d071e3828904824f47547768eef132902c6129917c807f3a6474a8995229500be23e8487005e1f747a98f55005a00fc006883b234209648ef403f84ca477a017c03108b21af4429402d80621f8435e87dd1e1e3c3401f802d08fa1b8c017845901623f7c4ca9207090e156c90640b19e1e123490388f1237e096c8c6402f808e3f7c24f8551241900b601f87e10fb21f7490d80310d7a00b47ef84b70e8600bc872806f10ce135425b80470dc6025c39f855b0322483431d85d30a7a23e4485402f8fba1f84787803f1e1a00b47ef8995240e00c43ec921b096e1d0c43384d5008e10d435e859d0dc61cfc0178071231a196447188f90ab614dc906402f812e064481986b90d62463490c821f1ed61c8447f402d8fba1f8425990e5005a481c2ce805b034602c4829846311c623944749389270a21440438003000a035c0b0802f056e0ccca49918c81631f743f0803f1e1a3c3c35e802f231a01dc82191bf04ce44ca017c25b237d00b63ee87e11e1e00fc3ec8083096643940d184a90eba23c48c6851b09aa016c018802f241a42fc10c851120324854829802d0136021c425885501620a4c8df402f8fba1af43ec87e1006200fc25984a9010643940d1875d0a3614ac01784d527d63c34787812709fa13bc90a85870b4e11ec03c851920a6486435987450dce0b0447e8718824f00fc01884a90fba1f643f08083096643940d1875d27d61af428d802f0b06183c02d8f0d1e1e40649f1802d0692021c2d3884908f6217c03c851920a63a4490c402f810643940d1875d27d6183c90d874300b610d478681c7213e1c6caa9926f131a00bc08585e708f6021c3ca80791096219443586e9024e271c48283031b1244ca3aed21b00a2014c19681c7213e44cc1868afe8e8715d42be93eb00a2427a259c03f0fc21f7425992070952116a259c03f0fc21f643ee921b006239d48c687430aea15f484f805108ba4fac26a84b3241a18ec99147438fba1f8473a918d0e864e3c48347438fba1f8473a918d007e1f843ee893d00be06cc2e9863b241a42f480c802d010d00fe3ee87e1237e47fc3ec921b007e3f7c6d488dd10a200cc3a1825b231a1e7c02d875c8f3f021c0d1875d9cea439201fc7dd0fc246fc3f087dd0eba483431d803e8cb31ae499a403f8fba1f643f08f5f243647fc34487430eba483401f901909be50ac220403f8fba1f843ae920d0e861f648ff80410cb2485490d8667226600fc128918d1cea439431d819f27fd19663ee87e10eba48343a187d9243647fc3448f5f0ebe137422088d711b224bc4a5879f0df219643d18303111a3674899488d8fba1f643f08f5f243647fc34487430eba483426e844111ae24bc3af879f0df2194c4698b8d0d7a09448c68e751ed643943e88db52ab11e7e1468291226244ca3aec7430fc21f643ee921b23fe1a2401886bd09721b8c3be8777242a48643ad80fb20311d6e2718039180a24623a1c7e10fba47fc01886bd08fa124490686518aa21b8a2e0d207090247fa224d201090247e2115d229090248f2114c54f1a2d00c611580310b824fd4349868f0d2a1f843ec87dd0452194417682e7184e319459882af050252e465180c7074a33fc297844901f649543ae920a88933ae495f879e845308ac01885c127ea1a4c34786950dbe1f843ec822905da0b9c1388265184e319459882af2972328c063837119fe334429787d1001a3f7407d8fa2845308ac01893f50d261a3c34a87e10fb21f741148c271662328c1b88cd10fa234442dc85bd1a124f2c68b42298d2a1a4c01893f504561d0c11484491946089c1b8911119a212043e88ffd222508a634986950fb23e7c65582288e8709ac24c911088931f843ec86952a9e39a4196822b006217049fa86930d1e1b7c0218449012e3c6468487430b8633fc9d28d168e871bdc21f91c6889301b4039806f00e20b549218c6519a209048b7848122d908ae01885c10d261a3c34a87e10fba0bc4224822b0ca20dec1ba8381182e30745748f190fa230f42dc8c408ca3) (q (ReplayFast.packedGroup 6 0x1eca498c5791a5d001e0d7859b000e409a48cc6fd063e1a6c0ca91a89217166c76140098b36002481348ff80e20d4c07c92f31be11e7633f878f0f3a1b5247ec5eb076a12ca478d3a1122d224649189a88dfb013c85846f38a960ed40078cdb1151085607c8b50833b44c40cac3bf075a0672084c7f90df9003e10a81090b4e1af4360904108fa222400781950bd60ed41dd85f10de642d409f83630b562244478848d1b5523c62468d8b1b06166c0da8339161d22466c98eab04be3bda435c6bb21ed1c662fa85e30a02199c27f46f38bc617c46934215842a003c0ca8d9b091a3cca10ac195001e128c2458d928213003c0ca8724801f065402281091b3a410400786511e65067607d82b0801f042482080451b3a003c038848103f63c6a084c00f00da17ac0ca85f50a42003c036806f00e206541df83ad0de603ec0ce8109090607ec6c6811b056107ee753825d1d9d04260ca800f00da01c403786f301f6007c3fc85f50fee17ac10e8109042a3942084c5eb0ff217d43fb821d021208547594109833a0ed41df82d50ff21fdc2f583bb0be208740848e011bde1a5433b86bd0d760dac2da8e090e323812084c7f90fee08740f6810905720b0476d8ee30d2a3c22084c3b5077e0b54084886b1db504261da85eb03f6178c1d69347169221ac6e9810903b60c7c714486b8bd61fe42fa87f7043a08520cec5e3075a4d1c1da83bf05aa17ac0fd8dfb1d5639246e58ed3057207b45a48acd03b6067412e8e211dee42d479942158d2a085433b46f38112003a10ac6bb0a51042675982591dfd003e022819508fa0efc1d6800f086a198c3358239047a03ec1588651042a3ccc2408f1a801f0efc2fa800f0de6018e07d80f92591003e022847d012e06440ca83bf075a0ed41dd85f1043a00a408486f301f603e43ca83031bda045c0de8167279a4bcc1589509023621ac7558dcb1bf63c4c710821b00c610b4007486b89023a9c76782591de51bce23e8045012e06542f185f1047a41045dc8888847b08f424884811e5d08f678984871e2d065623e886b1122065446e804500e6025c21b83bf0bea0ed41dd85f1043a08f407d850f01f20b6c9648d8100521e546f68213022e0da40de85450aa2091c3794795877e0eb411a823b0d360ac211ec47d10d622440ca88dd0e4211f44358891032a23740228073012e214c21b87f90bea0f042f585e30be2087435090410b4e16cc12388490f2a1b1409f858f0852127411e48e9893a3b5a46ec04500e6025c42983bf075a0ed410e8f1b1b1a1a8482085a70b66091c69088490d8a04fc06393991d663d747148dd31db60b5c15882bb02363d0c3a981db16f52366429821d0d42212445eceb304b63b6a448c4a310a621ac78d821d0d422124759847d1112091c8208891117a3d82448c321112122f62f8879b0e360c7c448c25f1dfd07e637387410df106564358d8f08fa214c6cd849d1b2e363435083bf075a06540fc82b0911b360c12e8d8690d7125c4354887886e0efc2fa83ad043a03ec04b92c9056200a4109823490d7214c1df83ad076a12646cd88870d363d64435850f01f203ec2a88f5d1c02374c76d92bf05620a4c3a382bd1815221e42984991b3611f40398045086e0874424823b1d662194435c4911e85219610d8303012e064421683bf0bea03e407d8e011ba64b2403180291bda0424714800f8af6003a429c21d0d2a1d72425c033261121263fc87f7086e559a41dc4dd1aa11e963b2874b1dc51e7e3628f328f1b35e431088bc8ebb1fe43fb843719d5138e27193128df71b142d386fa8e87143c6d14719867e168438c47258e4a363c2468f128e4b120424c8d928e43125c24e8f168e330aec6294701894e259c380820303fa2e52380cbdd04122d6237dc50f1e2d1bce1df83b505ae0eec1b18f291d4e3bcc7678f2306721d3415d8c56847b0efc1da82d707760d8c7a88ed71d5e3bec7a583390e9a0aec62b853925b608f232bc7cd0b55194624584971e25179e757806b1e5d169e3fc87f7043a10d4350867688831a0c2bc84dd0881169635586ad1d55165633f867d1e4d160e4148391288d14f61eb81e088cb166c35a87bc800311fc26e868508ca0004989451b8d761dd437144ef80861c02259c1f711510d2635e86e2859f0ff416742898c520fec0fb422b8992224210cc3210f49071e03780430b2900fe01f84b31fe100be23e80310fb21af43ee86e3005e00640088017038e01440238219282a4bb49d6822b0e4a1df43bb828920e21bccaa9910084331f74016802f038e011c3f08053043108ae115848d093e48f2115cff5090e3fc210cd03904be08620e3c02f08fa00b43ee81c7045601140939415069212442774349a3be09940064127824e48f42489222838f11f40e341dfa3aa12048e541c780621af4328402f80621af423e87dd005e077c3ec802d038e0d242599415093213be8cb8259239512ce24c9222869300b43ee8ff11fa20964a0a8fc0845708ac7f484911fe908ae24f84992451077e23e80310fba1af43ec802d005e071c0ef849f0062116435e86e3005a1f742a1827123bd077e3ee81df1fe108661298fac83bf1f746d788f11f8200b412c8fd0838f11f4371873f007e10d49f584590aea1354243848d20063fd485e86570eee3df47ff8fd120020a4c34186e70df2) (ReplayFast.packedGroup 6 0x3cec0d0857f11a6086c544867684371a9435d86bd0d823ce479e8eab0dce1e3c10d8832863f000477b800104e23b4a084c0d7000e214c76d825b08263aca06bc00101ae042478986fb1e45042606b8007063e0ee403681090eb216a2084c00102120ee477b82731da5042608483b9832a1d0a084c06d0cf600040078d9302124a8c49186d50d5216944a48f3c863f1b44000800f01060c7c1dc86551e76178c2f884c10b1624c21dcc00107710c7e06b800700da0c7c32a850f1ee6193c3ac8ee28c9f193c75d86ad1359193e9d783551eea1aa44d6431f81ae001c28782771e09035e00380d70b520c7c32746558fee24f2327cd87082645222d4c0011da50ee613b8ef6863f00040ca8ed2842b4a8c4484195801e17ac1da821481af001c03686f501ae0c7c0228073095e03e40ca88872aaa08e218fc31f04ea363a18fc00701ae01b43a0867b001e1d6c18f82751aea08646d386a7001e15e43ce8dab04ba23b46c1431f8da2451a084c0011e26003c2148f3b0342246471040d7800201b4007867b1e261d6c6e5827501f6364a036c001001e035c7898f370d363b4c0848f330b52364c022823b06060ee479c874d04e63bdc214831f1e7601b471043b98b52364c17c828d0cce372c01c81091e663b4c007877316a213541dc88d710ae36ec6fd81970b9f097475545a98212165679984e384ea3b4a084ced30d3604243be84e31b26096c755853f207d138e769800f077e0ed425c886110d63aac79c82d7057631b43a882591e7e1fa477b40d7843a10dc42980d71e363d6434d88491db63acc12d8d9b008a01cc257886504751116366907311f9035e1df83b501ae003c2f583b5088a3a7c13182151b0d111600785eb076a097413a8d83042b12bc10a4413877e0ed406bd2bf1b01001e000821d1e5e214c7a180071e8e1a6c4248ed704ba3aba003c0011e5e214c7a1800700023cbc4298f4301ae3d3c78b867f001e104c75793af11a20ccc1aa8e4d1ea21e3c3548ed70eb2108636a8921088a167c3de441380023cbc4298f4304ba3b5a06bc0011e5e214c7a187f7043a1a7c885884912663abc1308efa80ef1fe4a9d406d8cfe06842e792a30caa193a003cefb04e63b5a000c6f300da00040038f4300ee3d3c06b800f0cce1a6c76b827504e609746cb8efb1d5e01144a486fd0f2a3d444a58e2481af00043798f47000e3d0c06b8f4b0e821b9c22f806d00ee3d3c33f86ab085e003c76b878504ea09cc12e8d971df63abc4a48f510f1e26a4491865b097629aa06bc0010de63d1c03680071e8619fc355800f1dae09d4139825d0eb2365c77d8eaf12921b1c7a8907311e2393203bced704ea09cc6cb84291df5001e000806d0de6003c34a80772216001c71240778de6000400787190d2a035c0018f4b1dae199c6e789371bfa1fe4384877b0fee087421086c100ee4eb433b801904760e1c7aa8ed7075a0ed4209442180021bcc7a787190d2a035c0018f4b0ff21c243bd8f551dae1bd4036800f077e0ed42f187f50be23abc16b82bb04b23bec85a8e250b2615fc6408c6914261ff44b340d78de6117caa380010de61a5422f800f0ff20efc3fb83ad076a087435d8677003215dc06b87751dae0ac47aa84e308273bec21084130dc228fa271c00100da1bcc2f185f1216a086471285931e9e15fc54440d78ff21aec2fa85eb0fea138a000c06d0de61c6422f800f0ff217d43fb85eb0fea08745ac80010d2a1aec33b80190aee000c06b84e38e7a03b429040d7877e0eb415880d709ba2e5206bcedf161e065c75b825b01ea367a001c7f90b510006036800109ba137c0018f590cce374a001cb5900da000426f8c5680031bcc38c800116a2000c7ac8edb0ebe3542001c6f30e3200045a88b5900da117c0078595032e2c8443b88d311ae2e3447c91570a6e1d5c75b400196b21bcc27180010cce374c57f8b211b610006271873f16b201b40078c951eb23b6c6e980011c02065c759825b01ea366a000c68500ca14dc53488f711ea000c49692a3171a217c00080d70ca60b7c37c4c9596b2138c62bc6f308be17d42f585211643065c5908c571d3e09d407a8d8298af098c12e80f51b0d2c866e0825d1b792bfe22f85f50bd63b12271c73f16b201b4379845f001e17d42f58b2115fe315c7ac8eb30d0a4f0c2714c5780da003c62b4b2180da1cfc5908b59001e1a6c62b8edb192a38040cb8eb2992b01b437987190bc617c412d82591b363bfc21486fd1ec2164c714857f1a91315e355867f1d412c860328b2098a738046f7825d1bd530162fa85eb15fd2e563708a5e96a31fe4a72494b86063a12036c6f30e32117c3fc806d1e361a545a8894b1e3d2d465a88b5988be1bccaa34b5196a21bd40368f1b0d2a1fe41df87f7075a087435d8677003208e415881971d4e3b3c12d80f51b1d2d463798b0f88be16562fa935880db1bcc78b800f0d5601b46fb8b0f11ce24a4767800f04e609d43b28ef31b1e10a42ca86d480db1aac3798f17001e3b3c139827504ba1d947798d8f1d4e01b4214883d0b2a3ca436a8921171a166c9884b0f80ca3e9a57fc1970a4126ee35d9546800f4cc43fb87b30fb21f9c1818f511df615ec003498da65a551a4b3c7f90fee087434a86770d7a1b64384812489c700e4271494b8e121dbcaa3493d8d3e442c499c3212662))) (q (ReplayFast.packedGroup 6 0x163c71490fd0afa1c140ae81a10d863d8c2d5859b03b62e920d0ceb31db60efc1da82d71eba1d4c15d8c7c82bb14ac3fc87f713190426003800100a612dc76d80770a561a8421a87f90fee3bfc12c898d1d65014e0038077000241040298889021214ac2fa85eb034204fc0ae41a1875a0eec3d8832a821300044448247000e1a842f884290211057698e809680ef000421e84ab11b9001e000807702ba001c46c80010b4e3ccc3608ed304b63aaa003c15d00ee138c10e80010d422124368800702bb000403b86a1043a364c42981fa80ef117c29587f9000210d43fb86a1131a000c00085a702ba068403b8edf1db6199c35d8dc11dc6122489e90b5035a385a03bc0010b4e05740d081f90d7601da0fcc00304b63acc75b8ebb0cce09c46de8ea3091242d40d68e128343117c29589bb1b35001e003904082bb1b440009041000e2232001c52b0002169c35085f50bd6087400181a103f2366c6c381fb0a3e1b1c0ae41fb9b0e366c424815c83f300046c686f5077e0eb4158852b03f217d42f580f50a4107e60008d8d0956031c12341a1800214ac0cec5a710a626ea06bc6c32a8d000e04186f50a5600042d380d711b2000c261819c80071aec00140d781061bd429586d101ae067600086a10bea178c2f88247111214148a3821902131bf438d40d78da2020c29580010b4e11b4261406d8dfa163a003c083077e0f041da914704ea5522001c52b2a8d000610e800101ae212433c800310a601b4003800f02123c6c76d803309ba4c4c3af927c8213087400080d7109219e49d7800310a601b40418007001e1d5c084884b2546248c13a914706aa3bac35486d4821301b413a8ece81af01b40008853117a098c13a8e9e80ef096c759400380060004429806d043a3b6c76f82630d36212474f40038002214c21b806d000e14ac38c87f7043a09d412d8f591d662d4403b86cd28c5000603680010b2a01b40008f130066020c003852b0e32003c3fc87f7043a1a540018f370d0a137498988d7125e035c14681091e721aec33b84bd14bd04263a293d281af0004789800700063cdc26e806d0066003c342931311a61a5421687f90fee08748b38577003219dc360821b1d563cec12f83211ded01b6003852b0e320004007821d00da1a544298f1301ae000c79b84dd2a8e1fe43fb86bb0cee2e5453c40038002214c7898695000e14ac38c800f0ff21fdc3fa821d0cce2d440018dcb0ef63ce426f8f3f172a19dc35e86d9111e3cf206bc00100da214c76980070a561c6439f875f16a23cda036c06d00023ccc76985cf000e14acaa380070a563012036c21d00da035c0848d9f0d362124446415d84ba360a084c4370ff21fdc10e8073033a07e4084815d1ed21b1433b869f1eda15e40fd8edf04ba3adc6c082731e06252446881a1024a39542cf872d1aad07ee00387651dbd057621b87f90fee087434d88490cee1b140ae41f9886e1fe43fb821d1e3e3c8c34d86c50ced067610e819d1e3e1a6c42481fa833b003c35380070e9619fc36a88fb124904262f185f12662442c2c540d780da10dc003852b0e32003c3fc83bf0fee0ed42f185f1043a3d6478d8d9b0cce1a6c6e988490cee3b6c26f8eb30d8a3d7416b82bb18ce11c404a825918ea2bcc77f85bb0caa162c639406d886e001c29587190ff21fdc2f185f1043a01b408480d71e363d7426e86c50cee1a7c7b0858b0af214ac2f585e30c8618ec6a240d781ae3c8c0fd821d0fee1fe421b86c50cee1a7c79380070eae19ec039800f275e0ccc0ce88d1107a391479486a90f1e10820cececf04e63bca06bc21d033a212434f800709ba035c7738f73032e0874424869f1c0e001c29587190bd60ed42f1864324e218ec5f5827303da3c1c4688e5881af08740ce88490d3e17c42f1858b000e13743ab86f50a561c640fc878501ad07e62bc8d810e5a351a0d0c5eb0be2234467c419d800e13743ab867b0dea10dc2958719001e1fe43fb85e30be208740ae86c50cee1a7c0ce8e9f1d7e162c2208579032a235c6a38653125e1e2c41486f905d633ea0cec6ad04ba3b9c0cac1950881057675d825d1dc50426003800f1b36363c3ab84dd0212057449288f90a6d04266cd86ad0d52360c6d5807f107a451a036c00700da363c26e87450e2a1bd429587190f0a3542036c0070e8a1c5437a852b0e32003c036867b02121e140d084dd0eb6085407a819d0d3e07e46ef42158e2a0efc1da82db1b0231dc15e8c5283431d1438a83bf076a068407a82db1b02097475341a18dea0efc1d682b11b8e13841498c368213001c295871903421a7c08441f9842a11020cad2a3032904263a287150dea14ac2f185f11d9e1e1477384dd0211068600387450e2a1bd421b852b0e32003c3fc87f7043a19dc767878509ba11b4691419d808a08e4146867b000e003c0ce8dc709c226a498581f8833b011411c828d0d4e19ec003800f09ba07e4496819592460572036c0070e8a1bd478d84dd1db63c6c38a80070a561c642f185f10f0a01b434f8f610213162c06bc5791a8d01b600780070a561c646918715076a087442487cf1d66251415d8c76800f0004003806d0dea035c084819d1e6606546cd419d90a606746c9410981ae001c0368001001e1fe43fb85e30be208740848f131e6610b43428695063e42d432a8e210b26) (q (ReplayFast.packedGroup 6 0x10dc21a81de8b2b27ac1038a588b070ff4410946e8ac7102416e454da2d247cc12891ac8a731ec43e24537887e472a271c22705d6443a1a7c34f2ab63f62260c6e1012d126e2a2810688930e0c730443b88120e6a215c6132815104e17b84030bad0d3eaaf848f093647da18fd11d2212096c7d541df812a152c25e415f812a072a093c25b1ffd026e370878a807f0254a9e4035a8521894338866b086e10e42a78521082603b497a873c804f144c324401f94e2006600f801908fa00fc04b802727ce00d2013ca9f0b7a2a4c01a803f08fa009c41493d1003e006404b4027886e10ec013956a805f0fec8944027805e00fc18f8035098218ac3e886710cd610dc013801f087203e4a8a8529030a1cf41ca83f926760ea497940658762107a01ac03514b101861fc931e805f10dc01785370902125c2489238805f00d401f847d0cd6198c00f8019012e1b8c0c8942927e600ba01ac12703be121c03080350a6e10d421b87e9089210448e1403583be122c030812708fa19ac3318435006a0d3c20891c4806b049c23e866b0cc600d41a78538806b006400f803f08fa025c0c880fb01f2077c24580610cc610d427189270a4e471482b901d21d64294032809b0b3a07b408581db01a600d40af913910e608e442a940483bf018401f847d0cc610dc00f8019086a077c04b80fb01f210ac80d91c120aa47dc493852721ce42840699135072608ea215c437086a10448e041df886a018421b81270a6e47043f4841123ed01860938481092e124423e866b0cc610dc03081df08220d3c8e741df88224732030c491092e1204093843700c248e43f4920080c3018424b8481086e46c427191ce80c300fc07d80f9092e1204093847d086e077c271905b086e407c04d80390cc610ac00f8019012e249c29390ef2152251c030810b03b6034c4349143106208eca40897283bf125c240847d0cd6198c21b834f2405049e21b8435024e158c27181df0b2a120420a854c83bf049c2b184e303be160a2cac415082e46ba2b1c5950b4e1692271c47d007e007c2938019124e19ac3318437086a1b8c3f387e10ac616442d884e28b4f125c24084370b2a105c8e745a5886e10d42d2848b082e47022d2c4172389165621a85950902122c9174595886e10d491184972481077e21b84350822077a2c1c437086a17022bbc6290c1a19122a6c417236114e621a85390902122c8fd4539886e10d4901849723ed11c68e784972381049e2388497086e12042489239086a049c29c8415240111c621b8435024e14dc29c841508e114e600c801f007e11f421b8435124e149c3f387e10b62164432484e28a6f10dc21a8537243e127490e45378916121c9124471886e10d4224848723ed11064bc8998807f00fc24c848d086a10dc10c89c30e4a007c00c91c104b6099c8c790452269086624684a30932487a01fc21908e200fc3bf8440894318b42fc4441886e10d425083218902122c7f2403f88822a7c21b8435007e0c8452c8819155a16f429b432188e219ac21b801f086a16f42e48a93133e39cc1ca93ad147654c4a958371048228a41908a1a8a6f0c7c54944718cc619ac23e84370a6e12042384537886a10dc23e866b0cc63f8424586e31fc9138e53f8a8d0b722a0a260c437087639f218fc62d063d00be21a843b14a2262c2de85c30c7a2934523802f26fa256c4db444188821204246843509163f9423e86630cd61b8c2a6821889433f84244c4971fd9110610c854d086a10dc23e866b0cc611047f08471892e1b8c7f64441886a10dc23e866b0cc6128c24c86e3243d10a621b84350dc202542604421880a49c2209c625137d0f0631285f88433086421b843507723f842438fe2877312442408fea8433126410c434f8efe1b8a190c3d30b050c7e21b843b09410a7e21b84390c6603ac290426187a6109210dd2bb2ae1086621b8435093e123490e4215808238aa0fdc20504022b120fcc877092619320f4c6a9092e225a0d0c34f27f1067603885268213016c42c40d787ae4b32036c29f2aad014e12380c71b19003e0078487093a43bc0f6905a801f003c0f6905d09164162007d0f1091643b2001c6e929b21c22000c0030de6000477d8ed700a609cc7a1400180061bcc00090410606169c3508d8d001e178c2f883210dfa3d3c2c78e2521fa15f476b80531e8619f40368f4b0e9a14e46ae406d8d8a1b1c3618f2f0bce04247a840538de606740004007a0821ec444440038002169c00186c90a56035a001c0070006014c368800125b64102003c003000e000435085e30be210a40364003800e14ac00086a1086a1fe43fb85b3131a14ac00086a1000e16ccaa380010d42169c36180530da2000c0f481f922161bf43f740778f6e0492001c5eb00021a8400385b30be2169c36185ab21fa014c00186a520820c0c6c68435001e1fdc10e81a10852085438f807683d3001c029857d03d210a40fd82159d96098474f41fb84ba09cc75141f99c2e097470941e99dce097475f41a183423db4773870500ed068633e81a10eca01dc36a870512423cdc75b8125171a01ac9d541a19da63a7c775815d80d604263c793ab267e1e8a03bc7651aae09744858eaa80a7001c00180010b4e41043508d8d086a17ac1da85e30be201dc02984b71eb23ccc3338dd3021210a437e81e91ec2) (ReplayFast.packedGroup 6 0x334c01481ed03b6064c0478aae8df700640ce8071043e0efc2fa83b5077617c402388ff00c61cca37cc26f08891bce12b84458002399a007c659001e111476d800108ff399c12b8e9e888b003c32c847f1db6065c76b849d0bea17ac222852088ff19640079547088a23a476d400f8cb200f42f185f108fe1be4023800f288a1bcc37d819d0fca163a37dc0010a0a003424e8e7e8de711fc37c80470df5003e00785eb076a31c2007c00f1151141613486f2801f1be42fa85eb261e00f432c847f0df21bf4023868d0bea17ac1da85e3077617c44938527012e045ca8587190a0a191c07a94c7001e274c16f89d08e33178c2f894208dfb1bf4023868d075a17ac1da85e30be2249c29380972a1649843a1875b0e421c64ab793c70f2b1f7c2d7475b8bd617c44a485af12bd1d0e2f185eb0c860eb47ac82910872399412893af1d651c8624e8eae8e330efc1da851d0f0a0b5c07a87190f4a1d647a347198bea178c2828293186e302c15d8f691e9613846ed46fd808e00040068e7f093a1bee2f583b5124e12ca37cc65900021bec13486f88df739fc13a8d7e8527000437d82931d051bee148828f1bad1a8e12e800104d2397a346c001077e0eb415588c30b4911fe32c80010d1a39fc23f86a30df3099c6cd46a3877e0eb400082ab1cfe1a8c379c2511d6511fe32c868d1e363d0c24886590d1a11fc01e80011cfe099c6cd82511d6606747148f1b077e0ed42f185f10b1a15ec61582ed051e0b7c3798dd318d21dc407a82da8de71fe42f185f10e164f54a658f610af234b2346c0010d1a347a35ac001077e17d41d685e30de51a3634686b50d491bce2808dd88d6b1d94000826904ba397c0ce89491c1e07a474946a584ea00041348d7e8d47006402083bb0be2087c0ce8071124e045ca26447f8cb211fc78d868d800209a4737447f8bc617d427f865900021a3435a86a30d4a11fc68f847f0002124c13481951d1511fe00c8001077e0eb415687f90fee39fc7a1829109ba1d7c6148c3713f211fc3c2879f0ced1a9600c85e30bea13fc00083bf075a0ab43fc87f70d4a19dc3798e7f1e860a4426e89f88de7087c35687211d5e137452e46b58fca00f2346c0011d0609a47ac46598fd200f2149c2931b71194e0008d831afe368c6cf82bb0e8e0a44605457f8afe17c42f1858b0002397c32982bb18d1164e2f885e30b1630ac329857f84a2099c6c1443580023a7c73382551b0d01a60008e8705223da201ec0011d321be42bf8f3f0b263d943798e3100d23cb43468481007a234c5c684351d8e1bf432c44358df215fc79f85931eca1bcc71880011d3201a4796868d090200f44698b8d0d6a36bc2bd85f10bc6163458086fb1292396c21a8d288d6b0db44a8802d1ef501a600c857f1e7e164c7b286f90d261f847bd86b50de638c40008e990ff21fdc2f585f10b56166c38c806914c6239433b93850d823b1c12a806b1b5e011c4938e5b067e226a38cc5931eca1a4c379857f1e7e1be42f185f1091a36bc023940f27d51bf63f0859b1ef51bee2f585f1160216b2034c65908ce3b1c0348b011cb5164e0008e9904d23bba2bfc6f900023a642f585f10df615fc7b282571d8e257c46885ae8aff1bcc71886f900023a641d685e3077617c435f87e71ef20cbc18686fd1e5a164c2bf8cb28dfb006471880011d323de418683bb075a0cbc3fc87f70bc617c434986770b1e15f451046fb8df20db437d802d1ec91bee37c80011d321bec6d7894904ae3b1a37dc00104de3a6237ccf0f00021be474c46f380023a643798f0f0df3099477746f39dde000474c826704a236bc0ce8ec68db3141450293048d7b1af433fc0310dc510e621c8ae316d607fc5df4299844e0a62323c01901724a822cac019017a4ce20d8c1b11f1a064c7ca44ef803213bc01480b5028d14a658d8528806f006434d80368a53341468685bb163910e621c8201040e2d8a21ccb47041a2eea108c211168e082c5654211840208145584035870a084200fc3c728a9006601a8a9f003e00642ca443781d2101414082da886b16847bd401f8c66007c21b843901d614a2214c62f084107e633f81f883bf178c2f58646803310a4a8a8437086a077c00c4429806a10a454f46c98e120aba1c1c3f707051aa630c8d908d4f030c15546638ac2198a1c1c38320491a863509119225609c47d446a18d423f6c13391b68d4351a41328fcc8cf7535c3f491651ffe099c8f74429aa2a10a233ccf4104aa09bc8d3429fa57a0a7c132826904a2461214fc29f04a63c42338c3f3118919ae07682d88cc71b843c4465b81da148a32ac6f71b91194e0008e6f0af23a2a2d2c3bf0b49193e006954d1f91007e00f8035153d1936133825104d23ee22e7d0fb221e096c7d0429fa2d6095c8da401f8b9e0a7c00f8429933e08144f5401f8b9e0a7c00f8429003111261e984488bcf44842ebd15f04ba44322e7c551003d108607484208b5303a497945a580020ab2220c0950209007e338866b0b4a1cf4220801f255a00d454f8437086a152c25e84bb012a16a42e0c3d726761fa496644418ce219ac2d2873d255a110400cc0191151110621a866b0ce2169439e84370a9612f404a92ad006a11022d3c3d7083d169601a8a9f079e16942d385a9933e083c4ed45a78b4a20841fe92a712f1169600c83cf1152)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x53a32cc66d0cca087c10e829f221e45ac3718255012a3f0a2f5c62328b1118640b8aa28243207c2b1411f823e04844d743bb86e20dec51543b382ea23521b0c6250a8e190219bc8bd144e272c1d9899b06c2009400b88bd028e0cdc33282210446047470d83c3041607f410483bb07f6293c314846124b611745208a45212e10fc42b8a3c8777109c4ec43b393360d840128017117a051c19b822104460eec1e183b313960824554811d0ce619b410581fd0bd6293c4ec882724ba294c507873d0e2e426a2f5c82b07f6278a1d9c3fd07650eee40986650cea17c43fa85eb1c361964007811d07761f5c4e79331265206b44e08d8b095616aa1d9c409103e1c021b0c36106e6266a1b0c8bd144d0cde00b802503a6074445e814707660cdc4c189d503fa26ba19bc025003a074c1b08185066e38fc70c819913350cde10f821d118a0c1c71983371cb9231670883371c150ece0e9836103a226144eb81fd13610d861d981d306c122f600b80250446087419483270f62052244dc5530c910d8610f801d004a088c1b094fd06c5225e03a807d12b10ee610c83b90ee30c847f045b380020efc2d282ab0ee216ca3dcc62b08d61ee2448c539048e3c62230c62908c1219640f86270f92217ca3586490bbe2192447c0eb2821223608692609117101442c488785c24c5a439c3d70c1a454c439926090f315bc0bc85ae90ef18942d885af0a1e177c3204873851220c46cc486988d655aa01bc28105aa4a2c01b82aa90cb143c2d5485f8c5a202242cc62925fe00640fb48578abe192239ac7350e5e0a4a429c3531be10cee19d833722f5212e86c8339218921264fe82271445024e31892f8811b024c0468028907f4d549c14831813a012400c47cfa4e21f161d293468f7f1ba436282928f231e4497187b2889b0fa430e92510b45032e22680cb0a010eee1dd83ad00020c9c3d947bd82ce05c432345a1922e16848a74019803224e2009c01900251e9600c952c8f3f0064701479d80324a523aec0191dd11d6e00c95208e870064721473380323dfa392c0191cad1c8600c8dec8e3f006473d471980322bda0bec01902f91bf600c93188df3006475e46f3803253c2372c01925611b5e00c8de08d4b00649d9467780321c7a329c01913dd03be00c80ee8beb006443c44ed803213b22d9c019166513e600c84f88b530064a3145938032531209ec019027915fe00c92b28a8300643df451f8032513227bc0191b890c7600c831c88af006499e4293803219da014c0190051042601984850211034e3168a0a80d3011c03984ab08f616cc4458458807b011c22b400f807a003c03480011cd609cc7334069807a003c03482691d9501a6136803c80c732bc60b86f7198500f603180d3007a003c14987e30bc617c403486930b160a5477386f91b0e3b3c2bc849919490a5600084f71b1609946bf4069800201a410f82950b5213dc6bf4295843e44f2034c0190fee1fe428d875d0cee1b0436b80690d1a0a5489e868d077e0ed436082d70dae194c27bc00104ce09c47354069877e146c14987e300021fe42fa83ad0bd61c940348709033a0aac27b851e80d30efc1da82d700020eb415685410df2164c2bf80688a8332a460782ed08690a4e00083ad077608f2069c063001e00f400083ad0776034c11ec7e30651034e01e800f00c615043f183ad0bc617c40698693008e219c9f5858f037227ec9b940d380320ed41d6841f0fee034c00087f9077e17d42f187f50d4a20bc3bd877f0dba1b5c15684ff047a071c33b829324c2008ca7c46a58bc60cc22a0c03d0fc6003c06983b5075a107c2f585e30fea17c43ee86f30b5e20bc32186fd0b161a942a08c97193a16e464d45418e321502352c5f10bd616bc1dd83b506ca3b2c71e86a51dd5150665b8001077e0eb42a082ef0dca0ab460947198be21f8c2f1858b00020efc1d685410dca0ab438c80fb05251c6660785b918211b963fc86e48dfb156443346fb808601bc086818b27020532069c3030fc6196402183ad0bc617c43ee80d3037204349b9814d13f6219c2c540d38fc60ed41d6841f0bd6178c3fa83bb0be20d942d78ffd0de620bc32186510be217ac2d783bb076a0d9437c83ad083e000406986fb1c6a397ca1684112812332a069c5f10bd616bc1dd83b506ca390407c80d28df717c42f585af0612396475f8f7708220cdc2cf8cca8df300047658e6706123b9a379c5f10bd616bc7fe85f50eea1dfc28f46a58676167c6484659800219647358e8b0616383a11ecc0f13e21d7411e46599c5e0c241868e1a852b1a3c0ce429380020a4c7338dc1052a3b7a328c6c11ed516a613282511d4506763bd870a81a70efc1da82d51e1637cc7658ea30b3e0ae44f04063801e000473f8eff04ca3b6a007c659001e018c0ce8d9b01f23b6c0ce8d9b000239fc1df83ad0bd60ed42f18e0101f6374c155934724e20a3c069854f00e1034e0008e7f037a06fc72880d31c5106760ce8eda8967017c246941a833b00041338e7e80e30844a8f8b6a80c7018c3518063001e1a942f583b50df601c43ad8651096501c603883bf076a0672031c00f077e0ed43798e9f0df2361c0388063033b0d4c0de8927107e16a46f840638bc617c42f580fb0bea06749618e170776045c00c8e3d00e203ec6e0821f077e17d407c80631bde) (ReplayFast.packedGroup 6 0x24be203892e927b0fe4a09914108fe015a49cc223043a0f64193430186020e341b148d3843e088c1c68b6490ef1e9454d820d13951e9646989388243188c00e8025024220240c288768abb19cc33686650cea182498386410aba1e92469c9cb03fe279c20688d3072624f4311821d073605bca5e954f0392252c3eb85b10b5e177c2889342929703e43244947841207fc4bd493d927a272c0ff83cf13cd24f649e89470702266a4a3c93d128e272a4a4c0eb0a9e4b424a3c94703fe279a4a3d341128b0dd451b493d881a234c4e586730cda19d449c839303fe2a3c55489e726824974a1487d5146e285c39e8aa30f6e1c5c90b4939939608244cd48d7843e0e1c46b8366926f1c4c304927e92670c34513493191ee25dc10689968247074c09142c18582446a497c72b05ad1906311864092470b0415e91709243087c11084051241246630c880291b31fcc13f87170679141640c8aa882471fd4204928c823f047c0918992823f047c46c8a20805714141c8842700560e942828223043a0e44194821f10971f8c14f433b92320cec42590cc86770cfc19d916a923346f419d90d88163087c10e9121016246fa282c02b07f6279c01583fd0a0a2aa23ddc21f043a0b7c120822721f1141601583f9142e14143f987ba91f7089c16f91208f77073c01583f707c2289c5039513146d14164b486210c9614144cd820515351a8e51a8205130914169e893f310263644551441d8f76180a015c02b075a109420e802b08ff1fa4148441d80560eb420f4291843e08740d4847f1db506a610f821d0d46141473f419d8352281a042c391083d00ae042819d11f600ac1e983d7083a0a4437a864b124624643c585f7802e00742b08096852323ec015841d27a100ae50388fb033a021437a8665002e088400e822300460f0c21285f30bca07442fb802b019e03ec27f8391125e1f9414880950e364faa148c21d03a224bc00e81d3004a0e2c0c2899b12620a4470681931c6524c670a81931c7524be00b8025037e051a2a6c21f043a153247dc19d083e0f5c2138829084e087410f829f0cda1994371882b012a266c4e5820b153506a655186f714f506760ce88fb035124b647f8f9e91f70f5c1e988fa924b192c10f821d063e1f9c978864d124a06ac4cb863d0bcd23ee47d93d1144e272c08e899a91f7005c01293d1028e281c10f821d144e089c836906b04b63e1a0d4c425033b087c1108223043a067438683c2833b10741eb83d31026087c111821d053e192c41087dd06c606740e48153035227c44d389f313fe2834100837105ea2744a688d8513f906a610f821d144e28dc11383710b9d067600b8025028e23d44cd408581b24a340d48085083a19cc332821f043a0a7c0ce94d6810b4f440424275843e087412d827522061dbc882431f863e23ec8bc82551f9d02161e9864b004a0f5c00b83d3028e24b4042892f144a265c4e28227023a2492497c21f043a088497882df13960804105897b1302248607482d4810b0f4c1eb892d004a005c0a3821d12321b844908a25132e27145338227023a02147c34921924226e42e4897692430804105951512f506a606c928d07ae0f4c0d4841d1242248e00b801d0c964f4404b86e11233248c48c89ae924724b40128017028e19cc33686650cea08744918997138a2a5c08e9524925b24bc4d3492181b24a341e983d703521074490892d134e192c9e8892f93fe082c4bf4925843e0874492492d843e005c012821d0c964f440a38923132e2714113811d124b41b4835825d20e9248e4cd820b1395179e10f821d0bcd248620e83d707a626bc32593d1123328941058982922f087c10e9159234609448f0490b8fba0d8a0d4c1a9084e0c1e3398665043e087414f819d2256461c12891b68353087c10e829f084e19cc3368665033a1f8c0d4809527e61b8a0d4c017004a051c485821d0352260c183830b22c1242e10e8687036a260a47fc25f21f123f62e788f19f8609548b54687a13242b418490768d0345c412b91d680af088411183d52a7e015c1e144fb8c9623c447e88ff13360e5427d857398621a1c4e244fb872a13ec2db81c302de292410689c089f7074c1ca838d002e00740128675004628d452782f51216070c0a9816f0ae62a2c48b854b19b6339461a86330d020ed427d491786da19cc33686650cea1fa43f086e118722a5c550881729a1242e53381c302de16e454548ff8396266a47ec64b135e2894100820d13aa545450f48fb84ce09447de41238246260a47bc8f7041e082c4d948f7938a082452748f18c96171454d464b8c9623dc9b8899b11f623c454248fb8b8e29b2091c12312ed23de325899b0c96234c4788017004a053446e866d0cca005c00e86e3012e087c10e81ab03663e1c7c782571f1123d60d581b3036a3e32478c8d311d3189494d48dd8abe4d8a46cc11d1379235e10f801d004a088c0c3937b0315234e9d888d291ab209c9e248d391a6295410489ca88c3118455448d38c96266a3d9c6730cca03341ee87092a7d192e32587b2918b50a43368665043e087446280950dc60a7a462c1cb0662005c01288c48f674f9c52a464b8cca087c00b80250cea289c469934124ba28dc50b83310c96182430687b3150a053c4e58123048242142bc907e91a7279c198860d03fe272a462c6090c1a)) (q (ReplayFast.packedGroup 6 0xd6e10f821d070e235c14f92430fb2553a191c301043e08741c680b1053e0b1628284610dc219b433294290dc5048e09180b1058a286a185c21f043a444c8b7825323610b1601d8017004a18a4510925b0aee05220aec379130d048e01d812302ba06049d48461285214120c0c21f043a0c4c03381bf072d057610f8223070e3d9c200864b06d614143f085e6824700ec10f8017003a009410e81bb06b6048c1c3835106ae06040a3864b0a0a3bbc89085e7062647d44e78ffd1092166c8ea4123804a007401d81bb06b6005c96b83970c5e0c8c03384610a0a155c2bb855d0291019e191830306da087c00e821d224245f42f38313005a15343458527096e12c48fa847d239647542bc815c8077087c00e8025043a00ec03382c5141614141808123074a0b740c7818b18720c2c0de87e125e10c2e10f821d053e1f6419683bb221e24cc84341238602007401281232946063a162c067003a009432582c507260e1c0c2857713190b1632580670076087c00e80250446087414f8327065a24e41d283db0fb20d8c3d2887f08c209542ab86290c46063a12ac0170046033c4d9895080cf087410f8067053e00ec12a87db058a1e8c50542c5843e0874033829f25e2005c00e82c484ab019c10e821f25e20a7c00b801d04aa0b16325839310ae025a12ac21d00ce00ec1108a0b0a0a24bc1808255144e4ea44f385730d4e0b145078a2b0f7627d2162c20713a6264c3dd8a3484ab087c10e829f04460c0c197894f07b623da033c03b043e005c00e821d00ce41b483d825504a63e2c84387e70fc20b1451486e1012e0e34a14863d1469019e10e862721660c2c033810b8fce4472033c19902161f8410e821f21f2019c4b0911f0d6e1e3c48f430b843a443c4cd832d223a0c2c51346278c4e266c499c21d065a24cc4a6499b843e1f641b3833b146d253610f917904a646ea313c21f043a2534313899b0fce0c7a4cdc30d129f266c1c98a268c4f06640d68f92858b088c10e8a0b08c2192c31382c5065d253601d894d096e253c3cd857d0b222a124a7c94d096e11f43f386e121ae47244f58199208d253633686650dc61f84a1487a3a4c6141201dc21f002e007410e90952242179c058831300761f9c3f0854d23ea0c342be868b0f1e1e8c4a7894d25964a5c51d8097124e064486d810b138d28ee23e84b72636472a514c21f20f6424c19f906493f30fcc93b49e393c627e2511c555020d28865068a54943714145b08a0a8603100c1804a1784420874a00802a942b087c10e94b1142a468c12a8ff6942b09bc12b8fba93fb13ec54049e393fa278c4fc8e390406265a509c3db13f5283632594950f490b2613f82c8860321d43e58f67060125ee4bd8a9a941727ac54d4a07818a184c3198a0581d61f3a4ffc545018a3d5a4fece391d1d27e64ec8e39149d27c69d8882e93a7274c1038a14936727d44d980ab148127464f382071535264e4c989d08cf319e47a0910d04c6457a4f7ca9513ca184c2b949eb94aa206c551498586ea0e044c249cf83a20f7494645058a0a2a6a4bdcaa9102a2a8a478c3910c9514162828a548b9f087c10e85cf12f623c238cc719139d27866c6804f0b21195e2b3862b08ea195a4edc6092871273e308857f24dd2026a1e949310110d763c486e90f150d661ae83590785272e17e94908223010c0e38029022216ba2b4c2cb22621a5410e8ffd0d7e12c437192a50f3908ae2b4822a806300c4a4347c583ea07cc2ee87c4938b0054008818a9387075428f83bc9383410428149bf8fa230b24dec715130126ee6908e3692cf17a44b340cb8c26032a190c48d064126e61b99328852b0a5489e46418c121902354c8150d5121e6304836087670e341d945a58c5e21e2209c387082507be31081ee85971a5416543a1875a16921cec39d07410cf63f9833c860b073c18246a58c561a924dbd4771c391e7633b879c93630faca4449ab9b4254ca18dc001063526661c9950289db20742764981899215146e6482d8ace21a23d9c3fd10420b72180c223043e0c020d4c1a91332087c11087b3105a0e941ea83dd286e26c24b9c921128d20b6110821d0556030c2d989b1124250a42b945b3802e009441692cd07f216cc4b9482d93564fcc4c0820b03fa28544e9882d01a91ece0d489990e9e1ecc10f8221074a0f54a2f89b19356283c10687a5142926be0638f00835306a44cc49ad874a336a0d4c1a905ca29520d4c3d52a7e1bd406c89a713521dec10f8221044608740d483c308360a7a4d4c21d07aa54fc4d387050cca087c00b801d01aa4fcc2f3877d0dc2025c45484590c9e127c2488fe8934f0f543a749a18442088c3fa83fd078522f61ea93f3072222f24cfca5505ca285a353c3dd0d4d266601589f505e20b9450189ed12422744a148993840e27fa4c6c7a514a9262e1fe934488c3118452a474f8ce61994110821d05561d3ca9f497f88f6148a4bbc2f52a01251e4bf894712ed13ee00b802509f5179e10f85e7130645f412b91e69307094413491a692ef2684101897692ff37a44d94931926223dc4c3497b843e08744bcc5cf04a2099c7d8405780ae00aa27dc14f09f524be10f8221125d25ce1fc805692cf17bc28a85aa87770eec50f83751439254610f821d200a402c129900c907f11ac41f494b871a526a3b4c7691a49) (q (ReplayFast.packedGroup 6 0x47e20283a50056048c02b89e3128e19cc3328221043a1a9c4fd8709033a454c07a8a1480cf00ec0158123102605740d481811242019c08f415d807600ac091815d0302019e03389f110ed019e015805702460e5c03389728303007402b8017007600ac09187e905220e5c339866d0442008c39e881f100e1ccc498415d81b219cc336811f12420f3c39e411f80ae00ac0918987145600ec3f4821f003a009410e818513b2055485990c504ae434206cc02b024600ec40980d88057015c01d8813043e087414f811f0eea00ac0c0815d047a06a406cc0d905da294a0c0c03b043e087414f811f0eea0604339866d04460d8c1ff84030e7900ae01d821f043a0a7c08f87750ce619b40158821127a1cf208fc18100ae00ec10f82210446085c16b8363023e08f40ae802b1052269a10bc21f043a0a7c01d87e300ae553c3258217023e08f412a815d0802278a12ac03b074a00ac414874e847b087c10e829f00761f8c0c08057002e00742e7910f22d646f404b84b70962111c23e91af0616250403593a72755085e10f821d053e00ec3f1954f0c96015c1fc840513c5060610f821d053e1f7401d411f8076204c0d4899f051a00aa02bc03b043e088c10e811f053e06041d2890b042e251402b421783020eb41d583a50076204c02b80d9043e087408f829f0cda199411082230b9e19648b580950efe1dd48d982d70fba0d8c10b8491090e46bc03491b0842f28441208a2e830300ec10f821d023e0a7c111823d043a088410f811f053e00ec0c0877b055a1dd43bf873f1026015c06c86730cda199410b86750fba28343f186e1144e0dec18391b32376443c8dc916b237a1a0c11386b30dce1e3c4ba89f7140220cc296892b27a5060601d881300ae036410f821d023e0a7c1118659141a1f8c1bd83750652289450e88d3040e275202bc21f043a047c14f803b0ce6199402b81810056285ca9f80c714e906060c08057043e087408f829f007619b43328221003a287c46287e3149e095404a851b0dc628f43bd877f055a27d4113800d0a5a290426489a501ea03ac4f74255843e087438685cf052a0c7c94683bb06120ffc4cf892c8303015c10f821d023e0a7c01d82230479015e1d283ad00ae295208fc393023d053610f9314823f048c01d8813023e036452a4123807611fc0c0411f80761fa408f8a1f00761f94091821f043a4bc40a681bd04aa0c343ef838d21f242cc88f833f1455095610f821d223a45e412b91e4830300ec20d8056824700ec10f821d037e048a08fc03b043e087408f81238fd24bc208fc1bd0c96047a090c1e103c60e942ee81f6823f223c4e840d985d606a206ac2671f81018612d8fac807700ec9e8811f024200ec01583d52a7e1bd406c89a1142e005c110801d004a08740c0897b264228dc030809701f6048c07a80d50d4e4b340c28767048209547a6800a84ab087c134919b219618e40cf899680c3018401d802b07aa54fc37a80d9134204840c09321146e25ec50b821f002e0884012821d01aa1a9c07b8337117a193c0a389250f36095437088c30b2218e44fe4255807600ac1ea953f0dea03644d0812112f64b349908a37023e087c10e864d0f121d9c13a82411f39018601d802b07aa54fc37a80d9134204840c09321146e25ec08f821f04420874030825501aa1a9c162864d020a1dcc3b382411cf10b1601583d52a7e1df40824181807623c40c04255906a096c13390348303109c01d411f8076109c01d8395024200ec01583d5142e087c110801d004a087408f92f1052203ec02b80d50d4e1d3c07a83f70b6606143248181048245c482490c50c7e067c0f68ad483031a8c4eb414d843e0874836907b04ae423208fc121007600ac1ea953f0dea03644d0811f11e225ea08fc03b024600ac110821d0d4e007410f843500ae0fec01283f7030a00ac1ea953f142e005c3f387e10dc20e4446181470b22047c27d8a291465048e00b801d0981048601d89a9005502c612c82651f3900ee52a803b05d6105c0d44067802e088400e80230fea101c399403b8162048c01d8067060206041ad87c90602192c1c9812080cf02c4091803b0cda199410f8017004a0874162825508c2179c18980670fce1b8c25b8147029a184498342c5816200ec1c683930302192c2824255816200ec10f801d043a095497885e70a4e4dc428242558162048c01d821f002e0074012821d0fce1b8429383130a0a188c2ab855d0292183452140b1843e0874058829f058a087c10e829f0162048c33686652946282c42b86e282470c8c01d836b024606041c9864b06b5048e1b58025003a048c191818f0076087c111821d01620a7c4cd854d0b9e0eec09b83292a9e0f6412a85051d62282a12aca0d1b5a09522a6c36b004a00740918323031e087c10e829f00763ff4185854d077604dc9f885728a9b43342ce8a8e86d70c8c01d821f002e007410e836b01620a7c0ae85cf012e1b842a68a0a82bb26140ae8a2a86d70c8c01d866d0cca087c00b801d004a08740c0835b0a9a149c97886e313b60daca1c454d802e00941b0887906d718340a4435b8076087c00e821d0a0a282c93187e125e237442934323824600ec10f801d004a087419983010646061c1ad864b0a0a45f42f380b10626436c3f387e10a4e12c42a691f508fa475435b878f0b41) (ReplayFast.packedGroup 6 0x92230c63301d615149eb439b871645520ebc60f03ad032e23584c90a7e430a050c6130aaa0744264862b0f72032c2fc80e101ce15bc0114027804e028454e429d8ace1ee426492af060e4bf2050c9cd053a028454385fd0b8a170c2db899d14de2a44090809513d211ac1cd8549154910d62b084c287371fcc30c81cf086a25a41fa8815280e200c50c87150a96196a14ec0a115562a1c2db8a9109ce11fa0a1c44b0aaa538428040a1814227a40a182051339050e05089e91b2a0a72050c0a1152216fc098899c8143028453785c9133a07941d2839a826326b40f240a5826e084ca40827502e602240e140a18c5e36842b3861103a2029493792610b1a078c3d683a5075a11443c881f70142019a052c62f0ace04c40a18573014a019c011847308c115ce31785670c2207440fa92710f9e019c1da886e8a570f749fb44e58c5e03bc0fa84e50f9d04860b7839b297a0ebc1d2852b0242498405e85df022e03ba295c135025203ba273c207041e27a421d899c89cb02d403344a587fa208c953447f95221ecc52b444d8ade05e40979430885f1c8c069442d82ce05c413a43fb81de1f1219ed4bf05120374011429d840e295a148c1a9275100ee14484010c2207cc93881770bd209d41fd803a8513038c14e403b80764b3a0c0ca9d004f0cf4548802703d611fc22685b91151009e144842f030211342168a7313ba4bdc0138d98851311fc2958291039a181425285b90c3a1fcc21a8901030211fc22689dd0512054c2ab85bb14624d044c744a5889a07ac454852b085b16e423f4291885e36b42b9852b09ca0604216843114fa27348b18291015227a427381cf094a23ba2b9c42f0bf64e5a295c33d152113960c0882b0a561922252c43308621fcc30e85da88ff06044748a8688a715649a1433d8c460cf43068645085f20ac0c0c18114ad0cf60c08a57067a2aac41293f0867b4d4c19e8181085e295c229951513d1114e3f98621086a25a444083f50c42188c2a783310c92177c40988011a4a1ed438a85af293a4b42217c1cd039e26d4a8a89a2867b27343038a7c83af132445d856703ae075419e817308ee503219ec0570046114c2c6418183024d4c53e4295810612920c0d429154a06049d8847e852751b419e889c830310bc4e689e9030213942ea844d14de14bc149942514110a4e9568a190dee25941e78aaa830327a421789cd0c1a18a447788f324d622940c08a090dee0f245028a09015251b49568a18830318341ee9007017649840648295052628641f084091556205c38b8f5b0ffe2a443da80670b4a0602272c44d14de14bc216843109ca139c37b80a9200e2822217c9e9079e2aac9568209116e223c0a98a19133a1c5c0b7842f152113061e789e888ff07fc4e6444d898227a42b9857708fe223c45b815312921c54555842f886610bc22687b7147115ce548855f01d615ca2bfc09502de4df43ef81c88aef157c97a457388d6237a2aec2f7070a36fa2abc433085e1edc2d1454d8c1a190a28fc7c92705141604a81c289831894260847e89f704640e544f98fa616c2277c09501fd13b640f87c92706177c1b044c183fe2734306855f0c8511fe46e8a5688c318bca06444787a64cca00bc6570c5618440e885670b564e0c23b800f1176133c2688016886b10c421988be88371db44a18d24880f01e44ae43fb84ea166496443bb825209d21b5c0730962149a0bec62902fa07da1adc4f328ed0cde1e4926c865f3f4412f917c86472714493431f809e367218ecfd504b23ed200bc0170e31044600b81108617005c4e14307802e20c2046c01701190c0600b87bc85af005c3df42c5802e1cd214ac01711150a4e00b88588523005c4394275802e165212ac01709dd08f600b86468033005c00c4013802e004a111c0170f39088600b875a843f005c392421d802e1c8210bc0170e3d05f600b817c83e3005c37e41a9802e1be20cec0170de5060600b86e482bb005c36b414d802e1a920a4c0170ced04f600b865281df005c0774123802e13b208fc01709f1036600b85a880cf005c2c94057802e04f201dc0170afd00ae00b851e8053005c18e4025802e0a4a011c0170051007620384030491005e00e801700560e1c325401d80ae005c0158123116e278a00bc0570056048c01d8023104e005c4cf892113c5005e015803b0fd2087c10e92f10046015c2fb801d002e025c01581230076209c3ef802513c603ac447883f12c5008e015805702460e5c01183d90e9d008e011803b0056015c3f48067023e007400b821d043e0364978809713da280c4f9814d048245dc3a5854b22e1008e01d802b00ce1f7c14680231bc6007402b8017043a00ec01587e9043e03649788097024619cc332870b105e0574314855f0c86182c0ce4023807600ac02b81230292008c3f48067023e102c40f89e282bb087c10e89172232095c8ba4023807600ac02b81230fd20a441cb8017044200740118733128e00ec01581230fd2019c14887df03a6378c9469369105d052602b8017003a00ec01581230fd20a441cb822100460524399898d1261052601d802b00ae048c3f4821d043e005c06c92f101f2019c3ef87e5072e009411183a5065e05746f181f1105e1c4c963814882bb00ac0918057128e4ec44f1411f843e0b6408f93ce81b300ec40980d90351)))) (q (q (ReplayFast.packedGroup 6 0x1a9a2e4c72d01da1f0a00bc20f040a005a072c0df01ca008a00bcbe101360fe441192a70b4e204c3ef8205002e03b42e486770a9620fa42bc2810ffd0c6e061831a90932edc40a8bb48f8715449ec47a58206041402080ce8b670fe414094a481371e943d987a52a2a16cc04d8b2c8b67026c1028bec81371e94a8a809b0b662be22f3c54b24a516ce04d8557840a2f1a04dc5e7168a179c04d85b30bce212429886a90e2e25b442186fd15d2179c2ab809b0f4a31143e1854b08d60f5c6d280c3020e1d649a7853d0116010c0709365042e08ec386484981362d042f3c7a52a2a179c41ac2051801209617390ba8bcf081404d85e7040a155c41285310d521c5c4b688430dfa17145e08c4517e52096102809b17fd155e3d284258586545441942c3aa2a208a04dc2c30f4a20941eb8557106a20a4a2e842515da0ec43ff8ad901362fd41138af10a5a15440064835840a0b0c5e34825904a2acc10095151599209610582052a2a2d22161c7a52a2a1e94414842707160db4a2e8825106a4a9c1d887ff15ae2d143f98ae9162a2c1c13f82df04820bd41e682c2906b2094419cad71063080456348258f4a20a4a2e8823254e0ec43ff809b0b9222a2411c205101b082c5ae48078dee2ed2401d2a7076251743ff409b8ac2026a3ffc3d701861a9ca93853c8db70fcc3f9951286bb0f549a4409b88d61b8404d835d20f10aee36d8923209e0aec82547db8d8e3a02040c08100551f3637b8ae88ecf1bdc5e045ab8ece16aa36dd1db233e0ae482f451b8eea146a23cc6db0dad115e3e684788177115c05d47cf83aa53ba0a1c60f0285060600a8180864706f419142d7a7460b5a3cdc79b1e911c663af871885930b8c164444787ee111a115c7f7045505463518150885f2074217454987a6152218dd14105020fe41de83d506351bee0dc86fa801312040044195893a0652272c62f01d6223c3ac87cf02f202f427247d78c0217fc5b94145818605123e2c54b1de11f060bc817f04e9107613f841c8dfb1bdc37e409b8ac2026a3d2c7a5041e081c56b87c10f4a083c0758cdb111e15cc1d283b102f205fc13a948303c2019c02180ff0a961f0e59b85c3164d1f063d2820f041a2b1a3dfc3c9110d1e963d287bd963e1eee1028be08f4b03ac66d888f074a0ec40bc817f0f4a15cc13a944903c2019c02180ff0a962c5a3d2cb1f04162e623b5c54b0b1316243e6883e8ae718443178573017a1f3a226c62f089a1dac05e80b501de019c0fa476b8c5e11343b583fb00ce03bc2fb441d87a2073417a841c8f47152c892476b87b605040f046fd85c61daa2fbd271076217dc3e746f9a54a1ebc01242d7a6ca0b5a126c24d0dfa55aa197c32f237e463412d8fde865f0cbc13886f88f3f252c7a4479d8c5a21d4404479b9b024dac1a985b08d031a040064791808e117237ec24d2a5d162623585890df91b3e3e686ce855b091c6bd82ac8dfb11ac3158ef10eb24d5437e478b8fee03641d04781819221a2374c6e90d761dbc39e46819a9a1a023bfc1bd03760154064431b86360aaa27ccd811e9205d427c44a18fea12823bec3b7022e115a3bdc62d1e491dce14192c883af18ac0eb456d8c563c943e9856d05891d9e8a685ac8eb70ac437287088eb311ac4ac417b82f6272a3a7cb05040a2f323a6d4a905611cd68eb84972385095e8be91e704ae448233fc7cd0cfd1cce023956c8e4b31540db81af1f151c8e32e885c8e4306947c9451ba6ca146a38fd35b0e32492c3a6924e8e331d1c3ac924c8e1b48cc15747078fc21e2a37fd44526091bf6a64873c88f311e403785b08df309647e046f38bbe16045eb85aa8dcb0ac434d82aa8cdb4e8c39e865b0cd902ee01180bb25911b6e6c086c11d024fba36bc24d0fba1b0473685b08d67128c24b8fe28d4b170c6a046a38d46206caa246a39a3a205468c469d8f5e1b743f8468b88aa1a744db4563903a158a33bcbe30b8a2b4233ac1d5276d19ce26184bd0d261172336c2850561024e23591251236024c261407580ea4ada0c1c18302f6008a332c66512b516062ef85808ccb50fc754465b8e0e1bfc0124507a832141a32cc7d70fbe0caa32bc22f0f3d194e26984728c9f05fc033864d88ae4b2228bc5172ad5192e11882ae8c8f1b6c36f80248c8b11d43e685b08bef1784964403582ea00d22b6c56d270503260b985f6817702ec064463f8b8622a231cc2410681189e2b3860f177117de0b480228bd330042f3c81517fd176e22b83c28bab008c04694988b9f2d142d9c8151681035606a910c858f0b9c38b82c70d51032606480228b534ab46304347868e25aa2d2c3dd2a1d16861ca91408a0f4104283459996ee09045c34595826a032429e4593822e008a013c02712a516363d487af02910cfe883915125d109e619f82788aaf20a4a754223903a088a2a4c3fd104251e20bec60d22a64984024840102fa027497f44e787ae4d72260c82127a111fe4158dac8447498c39487c115ca036411186dd0f0110ce1fc8829254d10c611a90af13c108ce1c89542830309d4a86413d84663ad2049c6930589009e0138181041608342198431012604f423f898914b61864a618901111e03aca5f8bfb02a6292c2ab8a2c88ff545409ec027030208044f44093804e060410084c0806318c4049813d00622032239c7cd0f86) (q (ReplayFast.packedGroup 6 0x281c5c148f18e222c1a474c0c70e0a54e44d747ed94ca0f643f6481b90362d0209ec123072604f2116c8f1045a23a2479c3d919b621041d79518845b0f6466d8841075e04ec1168393064d23c610688f111d1103e5fd840e91e3045c0778a6511df2eb42db8ba8881f03ac319888f02ca05ac20748e9841a083c0b7cac7089a3684a9b8b36822f4a04a4080bd016a045a077c0ef027603bc0b7808f0385103e2a29375047a4f5c20793c68fe30b941ba88228fdb0e4c3d8899925261fc43f682fb289d235e2ad80c70e0a27044d74049a6e6012402180fc88134a7c46782b58e1e4462051c1d30fea102415a8c3910da028c9d4434b8c42056c3db834a8a130bd41f594ed0a11234e2b084c4919f0f5c5fa47bb8ab6523a2c9c08f037e164a3c1cb2922ce1e0a36cc6d9221e1b44804915d25d508ae482822b0cb5181e0b394d48287112c0a192fc89971514a24885d01fd063e3038bfc8287132c28193d50285028630980a082270054008818e8147028c08946b3919e1acc3dd48cf8922127424f8fe4918b3fcc2458fea917f014422c48bd977e089c5e548bb8122022c01148a5909a223a450c8a105e20b9464348a198c60b9c68a489d8022051a0b8c17102ce00aa2dac62b019216d244bd10b0476023c0e5421f80f607220fbc0951b6507d6942841881df52f410980ee822f06a42ef85dd03ee07d41d780e301de087c08b488d811e06a2445c561020919ae9e681c08ad71cb4335428985fa04b42b541f3a2fa524c8fa41778ab6100414481f302ee040a443d377201203f2440c9b124ea501a27dc4fb03b920161fa815b0f6e4d2c402487f871a4f0243ec3d1291521e617190fe82ef05dc11e46d9a36a459c887408788fa021a050c62b018a0744264854501421b623e3c3c90f8d1f6e420808f0fb50e8e04a81c886870bd43f98ef507461ff445a834290ef0a044dd43fb818603bc1fd816b017521ce932801e90bb039c01144db8a960412220c54b0881136626c84db12c9210666d888f076205940b581a900565122411c3e9119d20261c6842d03911f6e44780eb02ca05ac3b6c02b01f91d3e00c81c8882f529c09c842d0389105620b8415236d193e04480228c0f07fc5d9458583fe2ff2277c8091ce1133e2a584ce873f100c48690250fb6204214dc2ef10fa21ec45088cb05360e7c19b44c7825604ec011440f8a9613ba1ccc283289105e60bc947d167d0a4e44780eb112e16149e3895882f32cfca148b2d02f22c7a0bfc6d30ed905e659f829310ba50940bf8ac50c0e509456281cd0c520f3c44780eb0a9e22dc0bc8b4302a61c4c589874f16761fcc59a861d0f6e35942b2896912d622fc42084c7264e168a0bfc293167e21741e7817f167e497457c417f90ba22dc58a81790e9e22dc4478b4507322cf20bcccdb07620e942a780eb111e49749bf817f02f217842c2802b0c9e000c76a80fe8733054c7ad8971108e208c1cc840f29a1208e1748823262d217658f942515ae07fc5634293967e21745a08b2d163e49745748af90f9a0f24177827f079e2d1438b88b719b62c541d288730e9e0a4a439c0a90156454c56347c78f8e51b2437c3a91119217659f8b1f15ae07fc9d88ac6860b1bdc18247c79aee1efa395c72b13be1f1c7164859903a2c9242bc18921b520d6304858e90470dd458a481986de2ada18cc31928651eee91284991fe51dc610c87708f13131435f84bc8e9f2d145a08817163d1ca639483cf0e230b0c6a987110586026c3e1820f041608143a78cfd17b22e3c45b8cc7137232646d085bb19f51d3ea8a8729840a0b0c5f647118e220b0c6a947118e521c441618819040a204c67f94eb17d91ca610788228e230b0c1058ba28dfb4ab4647437985ea0de208fd2630aa21ca4318925f023e1b743c445298b6e3422161c63d041e0b0a111c55104450b0e16182050a5218e61e78be0858714a427382c286f30fac1bc45c587aa4d9a273c3fd09cd16fe1ea8821264114a6107852886f30de431c45a980f64b7a294c5291a3a545441a452990b2208c04d85c50e9e1c443dd85bf0b5214c431b86a90e2e25b442186fd1842311429447bb99da343c4dc8ca11b4216ec68347118b7e1c423a7c5c5116e1eea14cc2ed05311c461028bda8b8b2164411820510ae54542df809b0e9e0f5c2e28bc326760c6c1c88bbd0ece1c3c3888bc88b8b14c4354871712da210c37e8bbd0b8a31145f7474f99da2fdc4dc874f1b4216dc5f8485790ba216218dc31b10ad21761eb934890b316fc04d82c304162e4a418c7150b09208e04d88230b7e344201dc40124e207cc2ee803a9047081404d882307ae20a4219945d28ea4a9ca7583b10ffe2fd44188c0117a626e45e7483197862ef447d8bc890470814105809b10525174213838b104654545af8b4b13722d32411d51516ad00ee144803b02ee09d44aa80fd0086078a267c0e7099d026e00b8b2d040a026c00b842917d91f0e40a8d50894f1bdc68c401781364ab4253801715ad1c465fa85b2894f081c00b8b1f01360fe425380171062169c1eb839110ae1c3c5fa8ae916822c1c3e685b385da089c88c44cf81160412253c207002e2c7c253809b1052133a253c09b0b66129ca598da4899f18ac396855128ca1e243c384cf0dba1c42353c3dd01864a2c38483dd0502030c37246778502) (ReplayFast.packedGroup 6 0x2eac5fd8ba5083a54545c8441d814a2dfc5b383cd255a22dc5ba8b8507c30b8419ec36f104506062078181041a545419e43d1990a31041f993f3053a359a19ec0a50b6e0cf43f983d1255a336c5fd88b707c233f46108c61083a332a1e8c0c11dc2327219ec5b717f6344a0c0d515116e4ab435285b719b62fec44783e117262da45c38b7702a60dbc17a87bf119222c42cc834082db05b40e48ffb011e0bf419e40cb983e1b6c66440a5814a18042fe85ff019610b450980cb030218dc380830307a110b63948abd1b422caa0c0c3030302032e5328627014b10b40658729014a2b5c216830303034ab416140cb860610b416180cb0c6e4ab40c0442d86061a9430b9481017a02d409b83db072610b4a9e46f997fe14c45f64617814a032c2fbc7ed17c114fe07680fc868f0d1c6b240cb8606032c1e8c23305850e3e3948ad6819717dc18186a50a920e3c052830328f64fcc532853f01962f045ff8b5d1802240430b827f05c60f441f9829d1b221c5c45489f917da25a40af80950aaa034443d8119293d1a9695680c0807f0e4c01f40a5840e08143528b1f0df2368435282071a121be435280a5040e16dc68846f99d5a1a9618183d307221be42fb83d306060e4435286f9a6760b0a352c20114ca2ea4181947b0b6e032a336c29d1745189e76894fa8bd334440ad8cd08baf2f4c6008d6517f110b6044875d27990e161c2842c82bb0e4c95287c91c961cdc398815d0df2173e9ee87ee886b1b8404a846b086900d63e8803486434ebc19093ac899b47cc801825b23591226211845c850f436c2cf91f481bf0a1c06f84cd01724b22190c6cb0b61095e12b85d71306095a10cc77104320c84244458d8fbe1c1a27ec4fd0205101620293ba8a671a44727403781d210140e9828107b210dc063893f006d0b0e06580c10a6608041618ac70b2e36846ac4217842e07822c4c207163d14ce56b82c3840a20341618549253e1c42161c20f040a18dc0c082c317b1108e330865d0fa90f7e0608ad68567206c58f40cb802e0f7c0608bf9040a08040658b3d1a422eb2065cbf9040a080459e85f71759005e1ef85570182032c15984d527e6005a159c4d5002e0e3c1e984230f6614cc20f83af1332135400b81fb0402135400b8ba90b860aca299c4d5002e0e3c0fd842304022ed426a8017071e07ec21182010f662dbc26a801703f6080442483f1053a2eda211c3d309aa005c1c78423083e0ebc1fe899912020ace15988a88847135400b87b31782108c1f583f312962f52211c5e917fe0a7460042c98c8a1b8a065c3df0aae030447880cb27e60b2220dc0e701c21622164c2010836204c21183fd05923794424441b84021ecc20d8ba3071e07ea20dc213045a3794313820108362d9c2c6863e8837379431382010b1a1514454894b0f3e2edc3e582e30e2e14cc20d86d1176a2e2c29986d30482466a164c7c31aa508b62a288f684231a946af41fb842604dca4080b5017a09d406480890381032e47883df0aae0304065945d040a1ecc2e740cba8ba081404d929f04021ecc56481fb0e2e501c4b6884301962afc11688a90a6605ba065c20501364a7c10087b3159207eca03896f110a25b445683d30c7e026c2a2862b253e07ec102820115921ee4065846b01a2038416481ef0422054c063866d020e1b0c98688ba91e30f7c06088f117da189c2c688a91203170c5f948f7818e041c1cc864f811e193a335c15f0aaa0254335810511e70c1c0e448f187be030404d929f101b203456b482d840e2fb237fc61313fe031437f48158ab6031c33588e88e3b4a9440e87c9085e034c38e86f9004a1b743f5469d903a1a720bfc0d302fe29da1efc3df01822fe41038d108f972e9c2e18b9c8b13023c01143df81820f7c2c482070f961fb61068b5c8f97029404d4589840e08345098b5c87bf03045f083df013608040528b98856718ac1c98213254a11ac2a58589012a1f2c26180e71236036c323802b21fa4f8415947cb88d6152c2c48095097a039c07090fd098e0cb21efc0c117c208041ef40938a3e152c2f780928e9f031c15746a3818e07da2abcc4f0a7f14fc06085568cd7025451145578aae2f1c1008b7d1b2a0294ab2442d85ee0f6c09b9481085a19aa049c09501251a761c9842f14ee034c319c71d0df117de94783af071e0f4c9f6458d812a0e3c0af87b9027603843a74557978e081c632453f95f203042ab418194261c02060c18101825454632452b960a0b0c65640c1aa2a03040c08ca2873f0a7c80492ea81830f3c060417f8f5e0b120b7c2e702fd03be1c387cb073d03060c0816f2a2a0e4c07780c11a2623cc53285b71a1503060608637105e030407783930fda23cc207852b01821a8a295c3f30a5616dc6838cfb053a307a295c3f31a1e33f414e8c208a4b0fcc5cb8b63171e118640a829d85c62402060c393022e03ac3198cdb0aa2223c479840f075e0e9444687a1019e42dc26881b90a4a030434e858d1c9d05be0c0829d2a2a05bc38883df94262e6214ec1810416545458f422d8a7e0a7441641f18e2a1182051c3df01450606478822d041a2e0c0b5c0eb0c66336c44783a502ca05ac13a81810bee07c21fdc52b1b4a169409485e107f5223666d83b1111e3394a24888c91e30f3c11688f711e1240630c87170dee51fa47bc20d045a))) (q (ReplayFast.packedGroup 6 0x2f02018c013017a04e46ca8b6e80270d141008139017a4fcc20e8095072a07240af812d0286004c1a28d95176a10d40188bb6886b0fd4336843516f9050e2aa844b028612f403e823c883b02f49f9841c88631b4c637441d883a08041a2441d817a04e46ca8b9f0272029421880bd027236540528b83176a0e5429485050b7a2eb21a2c41d068910d607284da806302f41fe803102710fae2d481c8868b032c5ff863b014a04e405e8395053a0fac6ca80cb044e00341a288a90aaa1c3c2d986f717d90d161ca85bd17f2141427d4031872a20840184139827230f41a2841da7e602f21a2c139068a170c61980bd072a0f5c99d85b70b0602540af81c9026a310426580c8868b04e47d2834487470e8c99d43458272107214ed1a92012072a09cc0bd27e604e2108c8f30395060604a88f302bd04e60c08d5d019602f409c858303020e5494f83d726760d1421a8d5e830304e405e8395042202541eb933b0b0616dc14e8d710fe61664271818110fe33b41e683111919060605e929f03010a762db8139017a0e54108815f026a04a404a929f0e1e0f5c99d8583014a14c42cc81cf0c3614941fa85d90baa21fc05a929d0bbe177412688cf079a179c338829d05ea33722f3cc790dee535a2ecc139017a4a7c10885b707ae0e5499d81810a4b02f41ca815f026a04a41eb933b0b0614946b44599817a04e494f858307ae0e5499d80cb068914c605e8395019602940318557068a186c298863b1b9114c665d85258baa132e070876a8423032c31f8d5d019602f409c8583253e0f5c1ca933b0c7e0d14108843587ea352414e8c7e827304e4265820117510e8e1d484348273132c2928139017a032c05283950a0a18fc0af83a302d2053c0278201176a14a65c582270a51132e0658bf301962ffc06580bd0a4a04e428285c317d202541ca815f014a132c0b4814f009e13ee5e984fb0a530bb41b8910e8a4b166410088ee868b2fb46008619068914161ca887f02ea1f441d98e7307ee02cc04a808f0c0e3c749724139814a04e41f541f385be07ca265c395039110d607692b48813089c176840887770e5499d434589aa300437c8bff0caa2f1a09cc201170502f605e8139184d07d604a816d8dc2234a09cc16d099604e421680bd1a1204e40fa8435019618fa09cc1f502da02f406580a517c2328c68883cd0b6e342409c841703ca4b3c66883a507524ddc17a83712a02089c68e881d0bee3a5c632831184fe0b7c14441f5817a34640b684cb068a10b405e8d0901961c3c18885c3115214c4253863703e90d16265870f02da0c4405e80a5068a04e49679377094e34642d98ca2868b02f468880bd0a510c4605e84cb19fd0a661e68227062102f610380cb017a2f020fac1f5012718b423594f3012507d641785e683c74ebc97840bd840e032c0528bcf017a02540f181c3039204641b6838d07922f4c27d83e305ea0bac0fa830e83c70294065816d05322f3c0a9817502e605a413a80bd17a60dbc17a83e3079213ec17584191192232c45888af068a0c3c3da81192a0a078a05ec0cb02da132c14c88a9017a00443328900817b1414296829902da032c0528525017a02d41dd80c9038603ec80484fb001914960b680cb294e2402282c4cb019620b2216c13912b64b3c02680b50cca03242824299840e05b42ec81e5074a149479a80cb17fe05b42ec841702724b3c05480a5019610b45e783c905de1bdc5e982991aee175a2fbc81d0e55175e1f18cf0885b132c216452582da032c05282070bb2105c2eb852512e1105e1c684168bb3081c2ccc0cb2ac5149642383c918022f3c1f482eb2a9513ee1138bce86230dc418844cb82da02364fd83a9085604a4a7a80c519e61514a2484cb011a1bfa144c2f506e22b820b3c167051113a62de8bf889c70294661442d81962fb220ec0cb178110063018e8910f90fce1bd84e287df025444543eb819602945e743d1840e2d720b6c16d01962d3c2fb416d8196081c3f6413185ea0dbca6840cb879e49e41e88c1d081e0f441f580cb24f208349568cdd18b20fcc14e8ced27e63342065c0cb02624ab40b68b8a87d70f4437e82b702da33ba1e8c3eb07a2107410680cb02622fec5b443d1881e0fac20086190d4a0fbc065842d039a083495684e90db625a440087b528b60f42274cbfb190910b61f580cb02622fec5d6440187d610045fd8c428803032c1f58401085a1bf427493f31a3910b606583eb041a10060988bfb175d0fae065813107d62dbc1069515184d0fae2168d6512d21fcc065813108020adc06082f507d60f34a7683e1039a13ec9f98b9889f7032c098840107d60adc06082f5085a35944b487f329da07341e683e1081e5454292442d989a032c0988401085a13a49f9820d1a3913a615b80c1079a0bd41f5840f041a545430081cd1a02346c05586f70a6221f443c88a30bb213a2216c131176d10069568c0d255a103c3eb8b7d0dfa3594352820d079a4ab417a896b116a25a443d87b707de103c447951502a631742008345015602541b684fa82db0e340b6441d98823614613433d878e0cf2200c5bd18b5032e0b580ca87a334440c0c3d11a9505b6200816c81970f3c0c0841d041a032ca8a8bfb1a05032e20e820d030210b4a8a81cd014a326c95688b718be33240659062885b5454685441d8302) (q (ReplayFast.packedGroup 6 0x2e8a1a3d27924ba0d1a00fc01f071e07fc620801717f10f0e07d94ce871f0e3c626801f071e005c0ff8c00871f0e3c00f83c301d6153c198844105250f0e9a983c303fe2f3c9df83310bf60f2e5f688170c3a1fcc0e68bc717e63d6c2b2896912de230443d84d924cd0f0e2a7833101da25649688441020a02249e3438f803e50a41c783c3002e312a1e1d4570796005c92e92792852302c3f88c1a871f007ca149540803f007c1c7801716d10e3e93c838f01350eee3058452871f49741a3801716e10d1e5c1881717160d1c5be409ba8522ed200fcbad16ba50a45c1809b07ce2ed45db8817003e2324935854f01da349438a92d0813750a45c18bb5176e2df440b809b1eb50e1638a854f28a10c4624988a8859f03b441842c38056041a14bcbf103fe2e9a00bc54f002d0a2e0038bfc8443001c6b7420f800e311a106c0071846089c64f420b800e15ec26e8d44840f001c45e41f1a7f640f20b2c0071a71050e00391b5210e370c8d74135800e536a05dc135025202ea09cccf70b723422060cd19184e1bdc67f40a5800e32fa050c6f70f8d01de0038076813725c4423816480ef089c60c4037800e345a009c297000f18f4003820d040e083c052807700260fa40508aaf006e232493581f1123100de003820d0142083c0528207155e026c5608429156600dc55a94c105162adc31e8077081a1efc225822105d2235c56240a18c7a01dc503863d00ee27ec1d6842b01360294003820f040e0282009c0a5000e083c009409b8c7a001c107840d0182026a003c007014a04e4a8a80070416029458f413983b204e2010c37112ed001e31e80211732001c2124021804218f40038077140e1ef201bc63d000e00dc0a1428b86fa2062052c63d000d004e5a283cf014a083c009809a81430284569409b8c7a001c04d40a5879e18f400387bd002751cca8a802102724fa4a8a88210025008631e82c2802718f400980a507fa1fd431888ab296e0b3c397828b03a20f5c01083c3185e24ec03b428b8c7a004c09c402187ae14ec145950700420782161d29f00ed061e0378186845b044c11a4205879a0c4209cc1391065080616f824121f107ce03c80fc82db129c61241318aa215ac076872d0a460fbc4af40c1800e04c40608b07006f01dc01b80a482630f3c03b8a072a2a0f7c003840d041a22dc4478153026104e6102880c82632ae45648131156d026e58f820715ad01de1dd800702da01dc2738201071d01de003809b02722cf41dd8139000e07cc1c283d7045a035c16193490fbe0e4418d870f07a22c2457e806300ed0f461b6816d0272001c1e88b2f12ee2c321e8c3bb119e0db40b68139000e0f445a18aeb0f9a10221e8c70f027210d44bb87cd0b662b72116c00702722cb40f98139000e08b45a2816d0272001c1fa8af915d211845a0422d870a001c622822c870b05b410083d083e705b410083bb0272001c414842728ba0db41c5846d070a233c219841d1612155c57e8adb04821edc0f9441d86da1072236cac9156a25dc55b4435827214ac4bb8b12883b10744bb8aef11f62b7220ecafb11f62baa1efc007163d0f46003838e8777001c09c858902d90e3e09c8ac6845b026c6ac416d800e04e456b9515045a4ab41e7800702720f7c09c809b111e22dc0a9816c845b001c1c7422195be0834558416d962a2d1458f81311679001e0038201002605b41ea82210d46508c5f4801302da0f54a118901002605b411080158c1e0f541ca841f075e06a41d880c7055608b426480150a0d08860b6822304410a860e281c90112015a111c395030311040c081f68443001c100801302da0f54a1188a9120205b41ca801307aa057c9e883bb083e0ec406582ad075e06a411080891be2015c2c887ad112e212a110c16d00260f54a1180cb072a0724110817309d105b6003820100261f6c0b68be083530f644cc416d841a001a00bc841017e2232003c013002e001c27b8ce682cf1c14482843482cb0f1c1729460800f004c00b8223000d048e091886d2752038c06e870302ca06a4015864a800f005c9f980130fb615441e88007012a05b41f781f709961b84261846d0a3a1e1415482a11bf2036453081670815001e00b93f31732005c9f980130fb60f440038551159e2e7c5be852d00260b948ef8207083a2d2c1bd91b3071a1fa439a8f45048e1a0220ec8910d16534c5aa43d18aa20a0439680ed294a0ffc9ec40078e0a26bc20e8815018e156c43192dd000e04fcaa9401780260f441ea84e5176a0f4400983d5002e139627b80c303c21654271c0fd02520b1e065885c802f004c1e8815f1716005c00983d107aa508c26084e316ba2edc354896b116a0b1a271c4e316f9005e5c1801307a20e541ea841f075e2664271801711dd138e00985a107a10b1e17a83f106e20904a9182c689b715bc3c043d187a2004c27b85a501860f740f081290026032c01180e701f9132e0fb84cf00550f465cc83d10fb6004a1a3c2e9067904f63db8346827704ec09e4319876e0c6208fc81d023d0ace1598b3e88970f1c2eb442d99e610b221ac55b11d1107646b87ba8733153c4be43859052200a1a2c54b09c90c0e690838485870f5c99d40178b2e005a0afc3d51cc9050e18182c28273064439440cb816e0e6205ec5dd0de500c620585da8027032c00980310402) (ReplayFast.packedGroup 6 0x193c04780c9002a13dc150861500ca00042b7808906160444ab5819d074217e428a87870fba1e12032c0cb0c9e15bc04780c92ad6142c33a83ad077e0f0c1d0404b81f615bc047808929221df41d383c305610006065808f0192193c2b7956b0b5e505400a80cb011e0324150864f0ade55ac0e284f70c2a059c044830b053e000411d85f90246197c28a82d90b86032c327816700ca012c14f41678cfe36da025c0f50196193c2b7808f0192022418584f70fb60054000804b299a41041518167292204b430a956b0bf214540eb81a90232471424888a882330464146875f0ea61244918411982320b9c0b741a983521d9424e816e83af0aec38f82ce835322a424e873482cf0ebc17e841f0b52001c8d791b5062246ca032c0cb0c9e15bc04780c901120c2c27b8015020601940b38001299a048ca48877d29c5048e2b7812282cf032c327856f011e0324044830b09ee0054157843d0d32524435a8123825a044430a91272ad5019611d86c8802b032c06386a302460224047864f002a198433782ff00ca059c064949108e604420b3c4c90196048c32780150ae21fdc06383bd0d46059c0d480650bf2022417f82ab0cde19a4046854508f64d3c05583d51316107a032c64f0ae2198404785dd295e4fac09687a70b1d005635180c70a8a005432d8ed904550056091808f0d4606a4063808d0cba0194a57868d27d6075c00a80aa887b0e9c85c42ab837a164a032c0cb09921514091808f0bbe10f406381a90cba08ec04680ab07aa0aac1ca8064887b11d42da86c3218508ae06383bd0a8a08ac32d80c7087a140a0d4c0c70a8a041c06580950c9e084c2e680cb018e51c4073808f0eba06a22e6c49b0b9a139a2e8c6d302c917362dc81648b9700dc14581ff0a7514e60a8882f0cf110f6444874e83eb10f40fa853902ca10fc27345c381124bb22dec4b7008e4faa2c4c1af0b11001e00388a082f3001c0bc44b3800e12ca2dbc0071979055e00381568b53001ca1d45a3800e53a22d0c0071e6116660038e268b2b001c77c4589800e370a2c2c00719c1160e0038ae68aff001c6044565800e2f1229ac0070a69155e0038d4e8a77001c5d94531800e1732296c0070ba114ae00385ca8a53001c2e94525800e2e22284c0071925141e0038cd489f7001c66644ed800e33a2274c0071a09139e0038d5a89cb001c61f44d9800e34c2253c0071ac1126e0038d6288db001c5e84461800e2f2a22fc00717b9114e0038b1c886b001c60a4433800e2c0a214c007196110960038cb4883b001c64f4409800e3302200c00716710fd60038b1087cf001c56143e1800e2cfa1efc00718310f460038bbe879b001c61143cb800e2e021c7c00716f10e160038c82859f001c6434295800e318a114c007176107be0038d6c83bb001c6454171800e31220b7c0071a6d04e60038d3a8233001c63540ff972e080c5ad40c18502539c9454017800e345c2a780071a2e189432180070182344400b8d170c1204e2060c0071a2e4fc40038d172852001c68b862301fe190c409801719ee516467f80c11a12346429785c7163e207c5fd8d1d17c2188408c8c650e2e36444b6884302dd04660038be11a3a33fc00b8cf71a3214bc21f8d1701da4b444ac871508be1b4c692896b11d60a5408240ff800e08a2060c007277e345a00bc0071a2e005c2af81dd26fd005e688801703de18e200bc00702e2346468b855f1a3a005c5f080ff12de19244098f5b1a4a0e146324017800e005c58f8d170abe18a438985bb1a11005e00381711a32345c2af81190c92177c305860d10262e640f78be124ba31942bf8d11111a005c1e780a9184e236c0608d1d0c3a227a0f7c11903de077468841ef800e345c2af864903de207c68e41ef800e345c2af8649102605c468c811901fe25bca038d25059e31920eec0070bbe345c2af875909da21a49c180d101d6347432481530f6a2f84409878c82e3001c9b88d168233001c9698d1681ff001c68b855f01fe2c7c0fe934d173103fe003838f1a12159468b855f12062114442861d012a0f2c0f780d101fe046466887b70b46117c46f4119815220241c68b990392072c30281710232236c0ee43cb8b2e054c2f4838d03910e3e0038d170abe4e421a3c7f70ff2009219ed1751f9a097c8db4305874a40ea14dc00719110a360038d6a831f18346ea4123818e126a055c03700c7001c00f818f079e018a051c007003e018c5d98d6b0b0a207409180a281431f8488f409b85d6208a031c00700c6073400f809b24f232fc6b18d6f026a33a43f987b7111e1f6c9568153188e1424644409b800e1612031c0071766007ea25801f0136018c050828d198a300493c925d077633bc6478d5306de100405586f71abe1f1c4098d7c851b007c0ff809a814350a46b84063803e026c182881700c607fc65c8bf924f249741dd8ce3190a352c1b780ab0141018e40b83c9285218740ff86250a9e4d4c19887130bf6018c146925d17da2fcc05586f70c060dec14d428d85de205c19e83cb24f2337466f840118b1018e1468bcf068e018c92e80ab113e313a1a3d353195d0c16a148d67079250a40ff93f110262ffc661927924ba33b41f08c8c81372edc5d6830501360d1c5ae4305a7e2204c2a783e928522e0c5da830501da4b4438a88731a490c169a98b7d060a))))) (q (q (q (ReplayFast.packedGroup 6 0x9948f0400990421a8440987150b4e1f8c00491b7225648442db951505da01c421a81b9061a1a1a004c8670da20d1489d91610d1206d42bc8179001226448a292d900150d162db82652a2a47ac10383090ed21022134d1b7241e09a4895433587fe50ba166c2cd014d0ca61468319064300ec1454319840600da0d3c2030515066e0d3819b20d1064e7c881931f350c4686d819921290bfe1bb837d0a110ba61f4822085b32fec01d9515051a15440d680eb111e1f0408142d5aa2a11345fd81ac859f1fcc11040d581aa45f20b7c37b086500ee95682c301d654540ee829b006e1cfc3fd88170e2e20bc8f893a300760b3c5fd9515006e1cfc0ee88170ff620bc14d871723e24d949d180eb00760b3c0d680eb0ae6281c1a284e708aa155c29b816e859f13b43fd849b1e2a1edc8fa403baa2a52fc01d81ac85870f3c11042bba1be068c7eb42ad855a127c24e84871fd903be417863101dd0ab646284a3091a48e20b7c17b02dd0a4e1498b5304122f62151c5df21810a86454852f01ff03fc10481fd17bd0a568fe920b09be405a149c20303fa2e3a141c17926a60f8212bc189266e15bc28f423b9b022c6426142318b320a541f8845e84571604981421d86b2329a105c283016e4b24269875a83e3022404780fb01f2193432741ef851a20ac68c41e985e20bb41e641a983520f34174857e83bb00dc174829a810b0f4c04241ad806e14ec10483e083530b8c1778294833b1f8caa7417b879e05940bd819d077605e20cec1a9033a350440b816502e622dc1f282e9250e06b420c88c919b2236461941ad833a22dc1bb8cd883530594a128b9f04120676a8a8cf682f72fec0b2854f02f505cea8a817324ba06740d483cf03ba320457a8c5f18f606b445b8c50835b205c1f483771aca25c44238209066e06b45ba41dd8c52075e2a78712835b509460341a9833a49742a7938118fd06760b9819d035206b42f58178835b005c92e93b104122df20d4d25d190906760b9925d0b762be20b9c54f17f605cc0bdc293066105ce075844082bf03d4108414f9ed6087c9d641438d2e0ca2096c391002504ae32e8494825304a40db81af1f0904a67ca81ad20cd048e3b38bec82332db44038ba08223208400940f78086010429e40d980c60e5a05dc5a300ab1c3c8ec400180021f6c02a85ca80fb0cec2764015a3f6464c12c91c48003005431583d500ae107c1d880cb044601f40e281c90c8a022410e800080fb032404780bf29ee072a00ad5150516057c276801507aa015c20f83b104460ab49f983fd075e109c99d815f2a2a032c06c80bb00fa07743db838480fb032c00a80572a2a057c1ea933b084e107c1d783fd27e6088c1d882ad01b202ec409807d1b0237c412486c102ca0904036834f05ce0cd407b407d848200541ea8057083e0ec411182ad27e65454065811125d6086c6b981cb03921d34263807d115212642408fb48223088c9f983d500ae107c1d883af084e0054065864f02221f8c6b993c90e990446065864f011e022400a80572a2a057c1ea933b084e107c1d783fd27e6088c1d882ad01b202ec14f811103e208ec07a80fb0cba4d944bf41118482204c0c8812b0222050c8c2917f20fa0b9c0f4411184820cd407b82e720f645cc2c4916c81ef129c1a581ee817702ec14d40d9a926108c3ee92eb053e0224047823b098e196205dc8a9017636046f882490d820d3c036827104e63fe205dc241231645ec1b8827104e60b9c7df91a51986022410e87e3065502061c980aa80cb0a5412084fa80af012c1c98395015601562d284f701860f7427181e0809f1c6438f87530eca495a025cbfb0c5600540658191009605cc0de81bb019205a401584cb020e03f42a8811901da144c02782470462048c3f486e30d7a0e540698723000e05448f791cb23aa47d484a86850af60022027c1bd02d205cc01581bb02ea1dfc15780550e461a6489b92b90e1a0d241ea87c90a71012e025804f020a039c03282c30ade0c2c08380c3002a070cab580d908ea1e2a027c04b0c56005406585510a96070c02784770a16144408c830b00ae131c05d856f0c2a128433a800f1026004c0a8404f8096070c027854b0aa22fec31580150b5a50342b79151022204a415780f7010104a639189c90247086445441118c5616b42b785b106aa0444015853f26ad04462d883550c5616b42ef8da50be617c42f7940d0386039c58594ad07b24a24449943c80ab00ac01182af06b60152027c551009618ac027801b02220a9c41b80fc809f012c315811903865104ab5940d009e053c2ef8da4823311dc288876c8223012c06581110046013c0e1411186160e84032862b002a15bc088812d02521854ab5850b0bf1044602581c280cb012c00a80cb020e041405f80c301ce008c18580650742070c06cc56f025a185428b40658096041408380bf0196039c01184db11862fec0b386b31151012e31580cb012a02243278527042615bca48817b2ad616bc17f832108ea012c032816701b253342d783950f921e540a8825681b30254065864f04260224293817b011e15bc3be862b0b5e52441d382ff2ad611d4025806502ce00541568321075e13dc18c82b10b2203d430a82d50f9e14540eb8119072a1f243ca81512396425410591ee80cb03642c640018196023c06481c50196) (ReplayFast.packedGroup 6 0x1cfc409812d02a2012c97380d3007606440c4815700ae05be0b78763030505be86a874921a1015e39f8813025a0544025817b0fc237d2025c17b0e7e04b402b818b009605ba0c5c8130e7e04b40a8805710ea13b4a5580070f3a1c540bd803b002e0a2c19485950536083c0e782b31d3a09fc1e483931dea029202bc73f102604b40a894b703ba062c096873f02f600ec276839703ca036424d82f10516056c02b80df814a459c10780df044e10ac0dd90b283bb04b439f81dd02f5062e0bd818b0e7e04b40eec39302dd062e0fa818b02f604b41cb873f102607740a8849b29561f243cf85950fd645cc36987610eaa04848b891750aaa11a20fac18b02f604b41cb873f09da077401d859703ca0364145815b03ea1d548688001037610ac2d141f5831613b439f803b03ba0794145815b014a05ec09683970b2e0364000820f044e07d421581bb235242ca0fac0a50e1e037c11690d283cb04b400b41dd8e7e204c0968151255604b40ee41cd8312055c87941858312055c869417b82f6000439f8813025a054400b820f05de06140c5863109da0a6c277801683171cfc409812d296e05420c2c73f102604b4955815082f71cfc096816f86520aca096c73f102604b44098426823f047c0b7845282d70fd41b7843282cb108c74d415989860ab40904153852a404c26e9014827b12fc1dc8120827710fc09041398c42073c38b94070ce20b8c4b688ad07390486454812102f634f209bcdad02f10486a148164823f0e041bf841c822b2f6c0fe8b9281bb037423840e386a601ec9d680e30d9a1b2c36385ec81e718b403d8635049a04540c240e980761c02071c8d116020d4c11f815306da038c07484c301e6047c09084d90a0e04e4a94813c82430d4c03d86f126a1047e58080e90986038c1a9807b0de2329ca4b816481e703cc08f92f50519047e1a9881d022f01ec3788e751806329a079c35300c62c0407484c301c60d4c11f815306da045c324881301e5045e9b78d3281e7209c66b813d1a7d03a6580835300f606f47b5885303121bc41918957086e497425d803b051a1e1427e885a81c72c041a9847d06460ab206ec4810916471206bc0f100c5028e23b809681371494120838e80ef01dc2844063851a018c40e82cf0442204c071803701ae0f8406e809b01462fec2e5409b814a0f1c276837501d20a2c1fd8121041e026c24d40e989da029417a83c706ea25dc24d842d09ce03a443b820f05d6089c22588cb115e0a642be830e81d313b41ba897709360a6c2ca879f05ca45ac0258205041d037601b84ed06ea08841c985c901d2045c06e828a81d303a42e540dd9a4207ec9fe849b05e65402031c0e301ae0f8414680630b9200dc06e8de50aae13b42ca83751bca04dc1c9803f03ea54244d5917e81bb172c074886d01ba04ec14840e981d2000453240e98442074c276803719b62fec207888f0aa20ebc1d283b1076a126c2ab888d043a1edc2ca8375072607d48bf918b0f421222031c0e301ae0a3403183e109361724074853b039a00dc05283c7026a13b41f1829b0002083c13f82e10b2a1e7c8be83430b9610ec11040e9806e029427681210516528c16785c9053600041e3820f04fe0b84144406389da029417a80e3006e04d41f180d707c20a342cb806302d60a2c0ad80e901e609b42cb861f01a20fbc2a8811f24c60da408240f38b2e04c2074c15b039e0bd41e383e304420b3c40289150e2a22cc45c8663107222140b2827d0c3e16e406882bf09ce0a6c0f283a505b5038e06b83e127e60a3206bc22901ae0a2c0c8828d05560ad40d6849b01c636842dd84e681c7126c276803706ee0644052839705ea03a4071886d044216ec0ac84e70e2a31143c183f3041d03a627682b70536108407980e9080a1774437818a856f0adc17292d51ce10ad606b82d905150aae11480d705160b0c40984ed03220b6424d89b90b7602942738da1035908a606b95150515035e146822901ae0c62136c883116a16541a040d7839e13b41f681552716029417a837303fa14ec06b92a7094a0a6c1d882210b2a0d0445986db0ffe083a114c229047b080c00b422990520a320f7c5a3056907261ed81d105ee100ca1387d30ef6029c1b286c7059a3a0208ec11d02f1070604482aa83071d4487a414b921e445a030c0ed00c104760a588f4801304740044177868e17d208ec82b2a3900260bb91ed014a4d241ea820f023a14ec004840d03060d7c1aa80f3084e0a2c0fe83e10fba20a40e481ef012a10c40b24183a6920ea41fc945e82ef4d241ea811d0a7647b4052800922ce46a4804888701d20a2c0bb92eb071207f41f0417786be0d540e083e106fe06c208ed1ed014a00241fc929f07ae169c18d8bf506aa15ac06fc20f051a1c3c2d185b281ab47843a291e280c3153c081404981aa0c4c128806080130e2c1d18427059a0cd41ff85a723da4cec1d383ab075a0f541b1836505a6221c00480df047a09b40248177255a01c41f08183044e0dfca8b906f05da0474114418388c207f41e54177910e1de40bb8105020601040c1800b040e01c411383cb03fa10ca136c3010c0e193c07e423d8ab2040c11e81150c1613241e0400990560b3419a933b07aa135c41485a3024a47b41ff83a706c60b4c4438365001209a6134826d223209cc8ac426d84da)) (q (ReplayFast.packedGroup 6 0x444443381730ab2003208dc2b3001a153c159800d0a1e01cc15d847b0a22260408d91170566003415d850b00e611ec2a881f522421fa488781b502f2059c0f8846f0555046e159800d0a1e446c0d49111023644643a0855105190aee159800d0a1e446c32e86bf222e06a488880470236116488c87410ab60a32159c4451cc602f40a09111132a445a11fc6d1200a165c2a9800b001a08fc356829f05661f7c88f859b222612ac28e9111027e07e2159c1ed113605e2105c8ed25e1020e0c680830566082c2ce90b31cea43e4978825f0fc2443a15bc7e1222d0ad6a0e82288417017c0c88229120e2e3410542b383220ab2158c5791b524a6410c42ad8966447a155c5a3223108465c68210845b23e411641978d621ae488d819721f1034e0a58121222e034c888429986a20c5210fcdf1043e4b52148c54708d612ea144d23b029a489a136c28b081a09b42e5427f8642018a13ec4ed1102088213cc1fd051509b6181820307c107b61ca801e837f0ec4a678304837b4b4c2a38758803f07b40df8393037a007c00b41bd83da06f413686490fbe08aa136c54f03d9095e1ec82b0849f47140a691ce838305fc8e041bf83da06fc3069261074e4ba407d80b5054607020f6c38d072a07b2126c5910ace1c6c43342418d02050405e9193238a094489c4201a2de05348b641ed800202540de8201255a0e4c8048241079a083422f81ed05da17241464241872602940de809504020e4c1209009041e089c17581ed9cc642cc22281ed206e03e4006814102e602f488b9113132a4442120d009255a020c236820707a2118417590b3048217240fa424186da112c89088cd0fbe226413c911e84030e4c6f8900909da083c1008235844e0292100c201053508c623e86d4845b11f429a422988fa14b2112c47d0885087623e852a843311f4294421788fa119a108c47d2621082e23e84628243126409041c98da604820d4c4970241066e24f81208327123c090418d891a04820bfc48b024105ce243812082d71214090415d890604820a6c4810241052e251812082831274090413fa2b6052a097c19b0325044699281108227124c73b40f387b6085a034c34700d103be3b7824e81bf1a4c2de40dd82e600ea069c693117d006e00d889c817b1244090406d90ca01b2049c2ff02d501b6a50862d0f6601b4049800101bd024e39f885900c501b614d806d294607d2036c06d0126063405180bd041e029413f87b301a6252c118806d0b52106446484f90516165427681cf1d3a49ca05ec7b3017a3c8406f40d38076158c14640bd80da1ecc1cb85a929460a3400386d9044a01dc106829b1ce20904a1e82491be23bf48dc812b0e821a82036d4a300d9028e17582e50afd01b6036839310ca1ecc06f40938f6600da036c86501a61ecca5080070f9203bc42f862d10220e9403683af06561f8c3d89393064e0ec43bd94a110ca034c146803b01264a943d980bd024222240898be502f203cc0128e470e1e3e0406e80a30e4903ce3bd84750c8a03cc367411381d20a32077c06d254a1f2416287af0b9d037e19483e081a701b440e80d305ba084476040938f66219401b88650d3a0a343d9806d02ba157400081a91e920a6c73884ec80db01b4049886500da1c74146803b0f923a94952856d058a02f63e487c504ae1c9a036d4a100d901f608982ba80db01f443287b305aa1c040bf813f10ca01f416a854500da04843e481c91aaa02f48a88da5103a219438785a301bd01b6432807d02fe207414687b300da06a438785a301de46da036c7b310ca05fc40e807d05aa1f2496d8701028204bc1ed915102424a9416380c304160c5c011822f08ee0b149cf938d000e01b209fc13f029a4a94162817f00fa219440e87b304320872077c0ef0b410876077943d053d0866146869b01de001c2d091b3236e1d5c8da414d827e01f4432817f103a0a343d9877b000e1684453413f90ca0b5403e817f103a4a9431687c9027e20443bd83af074a1a440a68075059104fe3f1886505aa207495287b30f92259c16286930d1e1a540778007166202f42d084ff0b4646da03ec86502fe20741468121254a1ecc3e4855d000206a409f82190dae08a41628693043a071c03e42298c5a204455d83af074a131c34880e10299086610992a50f921fbc3d7891d058a053420d816e827f2194000813f02fe207409092a50c5a1f242a285a322a21c3c06f87ef0f5e0b1440883b11c8e009423a86450372086206fc865103a0a343d981a90c5a1f243f180df10220ebc1d2853281bf143c06f421d84361244aa8417fa54a05fa108c42f0c6508162e3812083f7207c28d41f580960a320f2c59d0b3643620eed0cf0b3e474a091c47f02f103560918bfe809f013c38f80d50e3e1d2c3ab91e883770c1c47a41b18ace4f942fc418b839623d40bc4129836206940944183836e1c82089c1b7022505ee108810682df1acc262812082b714bc090415189c23b72096c75f1075045e45b88a50731044e0d28f9681bf471c24091d0806b00d44a540578e7e20bc003873b03d1012e096801706421cfc409812d02a2012c97384ed01a6126c0ad805702f600ec10782ef0b96080c159839301be05bc0de8117022608d497840578e7e204c09681510096034c0bd805705660e4c0558da5137617741d8880e80af) (q (ReplayFast.packedGroup 6 0x3faa085d39b00ab005c2a7939126a61834969810b0c1a369419f80551a96056c09d91c305de310202ac73f1876350c17786f702b60152085c8d51acd03c608a820304122d5a071d0eb21de05ac7cc40db8fd205ba069c0d31fde05347f340d38242063491040afa01244c40b2912c815301ac91540a181aa07fc04c409b852a05440a9409982322dbc37b8ba2812717742ef9282810f2fcc0fe8203172100f6883803d020d020e07a81ba80ff22dc2e5403b81e20a3401d85ca80df1c3c2d191ee80d706a40a6923e80cf0a2c0aa84ec80cb0f8429d81fd04fd017e337810f1d9901768e591d502d63f4202dc12307c100a616f802880b306340a68fc48073093c0d481c080670e949ef402f85da00a61138004804f024c27d83730839006617d87a90a65002e213819d251d00160058f9f000a443c00c8277222d00660058f9f003242cc02d81a3004e447c4b084b3222600a411484a9122244444288033010d00a60058f9f003242cc0d18027223e12cc8898005221e066c090800d222223fc78e895f273a15148804027800a443c0058f9f04be43e4013818d282a444a013c00b1f3e006485981a30dc21f643ee911d22420ac40fa91110952444c0418136800b002c7cf80050296445c3f080192166258488f800b1f3e00140a5911702424444349802922261afc0cd800d10d611bc3f387e917ce446c88c911d2242498c35786e70d061e3c3fe8aa7004d001600c90b300163e7c0149113034600bc005802922260064859800504162582002c00b1f3e001483680292226006485981a30452241c43880591269001600580390052444c105800b1f3e00e488b814b0052444c00c90b3034625841148907122221c4428800480b30ccc0f1400580163e7c88b814b00b6068c04392f1000a01fc9d7883d066625840b040398052444c0058f9f088a398c01c819b0242034c00691110d26014427593eb0a1a161a01cc0292226002c7cf80192166068c017c4a922220ac4085402980163e7c00c90b300b6068c0c6859d096608a488f8907171a085c35582b68033002c7cf8019036e00a4887401980163e7c01c9113010600648888121097a15540bc402980163e7c01c911300be00648888121005e445c58090f90d72016410b88e50052026202cc039222600bc88b859b014100e60058f9f0366002c7cf8019222204840179117095a041c0058f9f00324444090802f222e00cc01c806504322424951822509aa002c7cf80330242021c02c805d206e43e41838b01031501960058f9f006604842bd906d060e40dc02c80868073002c7cf8019222204840179117095a213c96282190af641b41838104803300bc88b800b1f3e00e403284a90032444a032c00b1f3e066c0c6800d222615445f34039805e445c0058f9f0072066c0c6800d222613c427a84f313ca2f9a01cc02f222e002c7cf84a9222600e487c825f221e02840058f9f036612ca01cc02f222e12a4889800b1f3e00a473a82ac805f002c7cf86d125e209dc73a8029221e447c46884b3222500a600581b31f3d006604181b302f1002e08d81870052002c25b84ab222e444c355802f00720ccc03280192166038c1ab90f9223e01ac10b88e5258a244c10e84650aea1e3c399911c8033019400c811b001612ac88984b7222e1aac0148187001a36d40cc88e511ce41b4962892901b6087488e85750cfa1e4411886990eae4462032c4d500ca00bc08d800b0956444c25b91170d5600a40c3800d01c643e40358217045a238a01cc01903de00640c8800b008e046c25584451cc600e4032806f109a4adc9b9935f0c5e019c308844f0b0e194c0d8406583e2006201cc01903e200bc00c81910236002c2559113096e445c3558029030e01bc071884d256e043487c806b042e2394962821d0aea1134997402f803206d488740198236002c2559113096e445c355802904520844483400b830e046c2228e6300324014045809501ea002c01c81b5033e06ac88790b320da038c08690f9117609d412a809f118e0a649c092b7080a00bc0328209013500e63dc81788033046c8888039030e003426f82ab20da02a401481030226444c25d8197003242cc6da819f0569026696282288033046c0cb80950086061c00684df007200a4086801901ca026458c90f900d6085c47092a310aa0894057857503b2231a089c0a9030e040c08d9111001a12c488b81130f2e04fa014c187001a046c2cb800b0122025407a9005047e444401c84df055641b401490b30b3a444c25881630a3a445c87c813f0d5a07e2155c57b0356086494c8224847f061c2cb800b01ea401408d8095012212dc25591172226166c2ce911f216600a473a906d21f206ac0ed8179085608fc1f34187830e443c08d80950aaa090e0da817883df06ac83641878236157c08d81ed095e022c2aa856101f203ec0bc828d0076067c0d590b320da04340c392b711760d5c9f2877303dd07c60cf90b28237046c889817f222e0534888886702e600342a1811b222605fc88b81f103ea448412187e9221d090e08d911302fe445c0a691110d2607c40fa91210fba447c0b9800d10ce218487c86b900d60ce4155824301f221ac16090368557046c889817f222e053488881f103ea44843ee911f0b36037c2ba8895258a06d429841f18236444c0bf9117029a) (ReplayFast.packedGroup 6 0x1edc19d81b9210e0c342be8425049a10a2053c3f724d23992051cecb1d92010489880050a7602cc03280a7088e05840fe820680e3016403181f500ae013400f91bf27a20e2c032405980c60a34176820e80af013402b8265008244c40318059012a01c425a811480e301048988063051a168c3af951a80b3018c14680b305da01c202bc041226200141b6801f00c607d4129917d0fc645e418480a507a6553c20f404d803e01048988063253e0f5c2d1870f269201341b684270b4e1f8c3ee954f024a04540029175067201da026c063003e4a7c38785a3008244c40fa804d00ae1fa48d5825122c9015e8958251230d013603181f523de1fa48db401f8082018c0fa80b3026e0164025806d009a015c00f806f02ae06243f490cc803f018c0fa804100b2013402b81372262007c8df87e3296a02b202bc5a10b52023c0449481016a028a026c04100b2012c0368ffd2262018c09b800500ae0db42d085a9012a299406f804c80af018c14680b30082012c0368ffd026e44c40fa802d087200bc05887e90fc61c048de91b1012a015c2cd81c7065a1092058c06303ea0a3405880e880b301048988063026e00140fa828d00b200ec417917d01d2094c058c01f237d01660208059016227fa056c063026e02b2058c613018a018c347812b0e161b8c37584b9096e1402056c041226202b202cc0412262018c09b800503ea168c38791ef22ea1fa412991b680af46f4866833b0b3e0592029c0b30312055c03181f500de1fa40c190cc8093018c146820f05c60a6a020c06303ea0a3405980490d2a014c02c832f03162a6418f80b100820b9c02b8233000240f42b28179018607f429d4041808200040bc40b18092014c0318d730cce36ca02cc0530092018c0fa87e90fce42d426680d700b235cc387866701a60a940f080b10a763e440ed8f7c81af018c1468d8d21fa41040a28391072603a202cc05900c607d43f487e7099a012485a8053051a164406982f105ce02c47ff8fe90b460a6c2bc941309d102c612d80b1232d034e03181f51fa2472c058c1b3056101663f4805300921a5403181f5051a091c37181750d761afc05880d280a7012434a806303ea0a3406b81130dc603e435d86bf00a61fa402c805d01631d1c091405984963632029c0490d2a018c06b86e30d7e044c0fa828d065e01646c6805311124104066903d24f603a2024c06303ea01243f480b1000a03dc47e40b192f209c405841138d1e018c0fa80d70cce1b8c08386bf09e6044c02cc7e904360164093827104b605ac8c04127829a0c7202cc05902423f1a07cc06303ea04c406b80d323de1fa419e40d38262018c0fa80d3024e46aa069c69500c61b8c35f828d0fd2034c6c6805301f104c603181f50cf503de129826b1f5d035e2aa8107018e388a031c0d700961cfc1cd8062817311dc28e810501ee025a014c0a50052083a051c3930eba4ff2037c0b302ae215a025c0b3002e0a2c11082e9039e18840c780a502b6028c03184ed026a1cfc02582f512ee080c24d83e10002083c19b867111920a6c93580ed00de26f469240a3831e029400b81930aa2065c0d88001011a155c05c813101460e3420b84e7036e04ec01e837b235d06de04a880903ed06c61f08017034f02cc0d341978166172a0c9c0b30b96005c059828b04060f84000808d00dd063e059801704da02cc2e580630e7e02cc14580170406284c1f08d2100dd043ea6f919c809b043c1298200808f011c026418da1fa0abc34c827a82eb472c0908fd0812702e40ba854f01264c0a0c3c141017a00520bed1c7017a476205cc87f02fa02e44a583ff132102e6000806d0c560edc17e864f09a20384a2480fb0172148403794651b020eca037c1f5105e04dc037417d87ee21fc0f6841f074e26420b8c19b02e602f47f0404d809a041a0b2c03b00da161209fc13f017a06a48eb413fa38605048e2413d820204f46fc813e81af1cfc06b41639b0216aa0b0c433044e160a0aec15d0fbe052a0aed1b10b3a43320a5c1e503b9045e059814b031e113408b415b878e00da0aacfc51f8e05747e54153a3623f0c0c991b4808306d40204151a58e02ca0a5c0b30c1a26b40be915324c2052407d80f50df6507a0a4c399016707ac45b827e815b001411a820e80d705c41138408808306cc7e1403580d6052c039851d0206010401a81ed012d00d6035814b0ad2054c28e8103008201cc7fe86bb015a05540a488130eea003c0a8865125da0b4404b867f016600d44df86070a810526035814b0ad2054c28e8103008201cc7fe8649084e056c0fa84150dba025c0a48001254a08320add253017a48d20aad20b017a47f20a9d13b017a00320a8c253233a02f48ca414b851202f40b99220822b0964132910480d7153c0358777051a03ec25c86bb25de0abc287820f05da0452035c54b0a1e01aa09fc785009e0a3209bc1e9051903e681e8056815345648f0813701f203ec054906120460abc956828f0afe0ae415e91a32552495a09bd1e122b2099c7fb40a9a2b2478407c80fb20460abc147858307a201c41019485079a071c29e406b80d602a40bf9220824748dc923816b2001046e8288253209504661d292fa822b471c0a691d08227044c0c681212445044e7f8814d1fd1043e8d7814d236104360868fe3031a4872086c121029a)))) (q (q (ReplayFast.packedGroup 6 0x4a7c008853c80030004059801a800f0a6c00e800700160014000806303ea0a34059828b014a0884a03896b116a0d74276806706f1004602f86a6800f001400385bf0039001e00285c5000a1cec03680010322002c01380b30312055c0318007072e4332005c01d072200440318085075e47b4017801f0032004c00283d90002002c117802d00420c143918709049219bc01481fd0a7603cc0f08da5064a177c2ee80330b5a1f543f7403380e607ca016c005018614ec04283af045e47b40098001005a001401791ed017e018c042801f002600040c8800b051a02cc6f892d52a6a3d24267815708b20724071402f872200140318085005e0c1400f83b107b21b9438486eb04f647b40008191016600cc07e8075031500ce000819101664e1c0c487a3271900be00280c30a7647b40098001194e0e44016c1fd00530004031828d01661594412846c8043007c00283d900c60abc21e81430e19007e031801f0652000200fc3910a8a4a7c29d8005018e004c08191ed01a2007c0fe8000803f0004031828d0166159423682e71d1900660658004802708cc02e80058002018c05980050dea168c4ff801a800b004c2a2801901da040c00980c5003200140008191006e00240324013803200741fc80850032002c031828d0e1e007c0278739003a0fe4009800901da00040c880b3004200a43ef8887020a040c7b78f6b013e1e94017802d039a18ac41f896701721482017c0630e1e043c05d402d80020644031828d01661d940c2883f028100a600c933b0039008600c800900663dac082401f803e152c00c80630e1e03b4000819100160a3444385d10151007e00e82330031004e03182610025007600280168033001400b80010166006400dc2790a75006614d801900c64a7c2d181f50e1e0a3410782e323de20841eb934904f900462a48110800b069c000c3e100220234000801b0022002c031828d0b461c3c09b91e10392025401f8fcd04ee09bc13191b7000a45d41c682368037004494f8179072a0f5c99d8063253e00042d18e650039004600883e100fe141426082211cca0f147b8800100120fdc1c6800b00c607d414680b30516083c024829b0272088c7ee80391b1200a2008c01b07c2018c0fa80b30022007c0cb84c1000251ec016802f0516088401080a4805f002c031828d07be14241cf8237005d00b6005804d046e0e7a00fc395032d0046008839501010046000800b00c600742d1801f000e02ac5328595005a4ebc1248df1291a4b54a1e865d027a00442aa823927d605540208152805b002c031828d25d645cc04a81c8803f002c260821f053e02bc975401d8016018c00e824925aa19740958011047209a200ec00b00c6007c146401b8016018c146806d00960f841ca8001003600747a4801f853e4bac04a82f90392468c8f08259241d007600d806300da012c0008395001651ec14e839f04d204ac0a7401b80c601b402583950002168c33580630096000410784ed01660a2c00581f5051a09f417681c9053646d4a3d837101490066059828a801700ec00586c100c6006400f83f700120e2c9768e810b4e00b400d80130d823a04a1a801d00b500b622487dd0705007e00c800b24b20fe42e0808500161b049d6807b0ca200ec03181f500360f84097801d8fd204a200cc01f0076006408f805900161b0403181f5005a014c8df8137035a0f74061804b019a030400e880a80a7018c0fa803b0032047c016801f03ce20ba00fc03b0032047c02c800b0d82018c0fa94351b023a040038fc3219a46fc23c815d00d5006600586c100c6006492c943525da36047408413105e133c02b40198076002c031805d026e00643f1882f00da0f8400f865100a5007e02c82f7003e0f6c299401980c6017409b80590076002c36081f5051a03a477691bf07b6168400c82f707fe1a440bb405d8e76012a02cc03b00161b0403181f50fd241cc02c805d070e1f849d7804b0b621cec09b806e80bb01646f3800a80b3002c36090730fd200ec03181f5072e0d5402e8059286a3604003879b1fa2052c86d806b8346100202ec03b00160e5c1aa86c120e61fa403181f5026e459c00290db050e05840d1804d06223f441b593ee80b3016401d800b00c60a3481f867701d1016601d83970016091418582810d82018c14686df068e06841ee80e880af002c360806303ea001c371869300b901061358004807700ec1c6800b0d8201042e183ea808300ec0048ddd009500ee00586c100760e540a7403b8002002c32886c100c6387c9d793ad026e01ec0cb819100c607d408280fd018a42f42d1870f238e47447e690d323de04243ee81248017002c02080590596015c031808507f20a34173829a8017010402c82cb00ae0e4404283af00160f6421387e306561f748f680010ad202cc035808b256e16c401d406b80ae010402c82cb0722109c3ee806323da002c0008569008a025c977938d08ae00ea02cc06300ae01ac02c87e90025016603580590016015c1ea804100c6450494881bf023203ec07a80c70dd235cc258852280d7015c0428391033a109a02cc00b0b8a015e005800103610136031828d09ca00bc212403b8676052c2c2401f80c600ec417400b808244c403181f5003e013402b802d00b2001403887e90fc620848de91bb0146002c03580a700ee) (q (ReplayFast.packedGroup 6 0x12c4048801f01ea018a00fc6bb055e009c165801f0e79001e006800f009200cc00384b70b161f8c01b4007801a003c35d80ef0066001c25e84510dbe010c3ee87e30fd202ac0c080350f5604cc01286ef050a00b4015800f01ce029a01ac0ab0092019c0a381d50f32009402594c8800f012400684a90b161f8c0034033801e0232016c00f02020abc12b851d208212f2014c00f097a19cc05f818c804f0abc5cd8d9c803f0a1412b4015809e03fa008cbb503fa2ffa005c04b0016003c02b808100790036006800b0032219a006c00b001e041c02f8049005a441a005c00b001a1afc00a400d8026003c01b80270016007c3f4803325de00340088041023500560078037005200540054033801e00dc0148283004e00ec083808300f900a6005800f003a00ec3f4817a804f002c00f8013001e02f40cd805d00b63e0c28e807700d6022c01b80190fd201840bd82828023003c01b801d050600a404580eb007201b2005c01f0026003c0b78027006602f40a0905701ea147401b80970022002c01a8d508067003c0b7801d0506009c03981b5035600cc29380508087003c01b401f81a2003c082800f003a0a0c02e804300ca015403a814d003e01140064075803a0a0c00781ab2145015600e8283001e422c0d78055236501160228569271a429c0cc90ec803f094400f40658086017400e8283001e06ac028404380ba003c0218065038e43a40a690ec80bb02f40b9805d008601940e390e680cb00740cf82828087010c00e8cf480bb050405e801d050601740d590a480bb007414181b5017a007414180550356425a02ac00f0061007e068800f0082015400e828300ba02f40a081732326463c7fe801f011601940d5907e80cb010c1b5930122fe0694863405d801e015400e8283232206a40a6919b23323ff400f808b00ba4204021836b2602460c0d290c880bb06ac141405580aa46440908fb680ab02f40cd8fb28083010401d4051a14606a48554041803a003c59193bc8077003c0824029801e014200fc02900e9000600080f0802347143a9922c80170104007870f00ce00e402e804b0022002c447804b0076007c00e806d050500ee04687dd0b5e0152005c03900761c8c02e804b00221c3c0339569001605e4032806d840a021a032d2ad05ae01da030c2a105250176030805d004d0186023937880bb03bc05440158fd200540da828280b705c408640559ffa101c08240518092016a026c23d01a900a63f1806c804f00a40a08026805300a40b980bd243d00a60149224806700cc8fc4035817a050491584e1203900ce0d492088053053491c402782fe06a490e400b80b601740148027009a00cc005816e806700dc3ee80a3005206e4020805b005a0174013891b1ae500a6014804d001500a602d802d00ba00a4a3b94dd039600c63f480368053072c06d8036804f014488a402183ee0274082401f807a05ba00ec04b0015005600a8173004d00568fc814d2401002e007801f0102025402b803d0042040c28e80350026007400a804f001604fa00ac095011e0224391870f08f636dc163400b8102004c6a8803503da00743f780a5012a007c046802100aa040c01985e500ae00f40058069011e022412087930d3e44b41a680eb006211ec391809b082209cc014801480630f6404780890126084c0728030803b004c04a801f011a008402a8035020614740408057007a01a40f6808908b60da400e809301c2131c12094cd009e3544661809b06f60dc4667405592be01840b140358042040c00f80951ffa0384327801302cd00860468037003e0254047808900aa4f1c01a80c90b5e00843ba867e8043004c0348017012a07b40408057007a007c0448055278e024c9d7813f02be52f404f82f10822354414b81870276008201ac0130102015401b80b709ae007c04a8089278e024c9d781ed02be52f402b803d013e01a40328241006a028400b406580d207b40af801f012a022402a93c701264ebc0408057013e00f4a5e803709ae44c40328d51016202840b640b182fa02c4139825d230d02c691580bd2495019609f82f1002d01560f6815f00c900a6683813b1aa1007e0408095005205cc0bf814d001e015c01e801f244900a600780288003015400040af82160002056c1bd000102ae41a800080c3018400040a9a6a20002053d32b0001029697a8000814708ac000409f8a9a000204bd2c100010236151800081174ec400040858aee0002040d459000101fe1dd800080f74dfc00040779292000203ac641000101c649b800080df2374000406da8060002035d363000101a69f3800080cf50940004065a5a20002031c8df0001017e198800080bb4e04000405ba606000202cd3430001015e389800080a74dc4000404d8c460002025c6250001012630480008083209c000403f8c52000201dc81f000100e64158000806f192400040338c860002017c60d000100b6305800080530004a2c80950e2600a405e81a9003e48e2014c03d243a050400f921e804f02f48fb4021800207b404a8713007a47e200fc0010c92237c9a880ed03f500760e281ed0385006e362806880334d4c0004013a8520002008c1d70001003e2a7800080170004007881303bd00261488000800f0d840004005a5a600060318005001600741ea800707f2002400081d10186) (ReplayFast.packedGroup 4 0x6402b8003000e0024006800102f1005e007804b013e002c037800d003205e402b80030001004600780a50032002c0258057008e117400884ab00c602a407693648023003c02380190016012c02b845d0d260414339851d009e003400c8179001e012c04f800300210056001800f0029000e03f8077001e002c052806f00a6005c2f0800d02f2045c956803f03a6001c00193650292223c45b80eb015a133c29092a9003641349b6801f01ba2dec1048d18803f00340bc81ab001e002c01b8053001a05e401087e5003e008c01282b9210641fc0969080804b40bc815812d2059008e007908f21264234845908920f61adc0ca4021a052008415c81b5210d00860da907c803f424481882b92109007600781050106041a00bc00f00b1000600085bb010d0036034800f003a002c0fb800d020a00dc010801f02b2085403c802301160e4c1c687df002e03640b480a2802f01a400b400d8302002a003c01f02f2001c695800d00de1b8400780370fba1fa4012802f013e054403d804d015e04940da859b0a324812012c00f006e1fa43f1801f02f2003403786e1004a067c0d9802721c23f6c25b809100e206ac9809098804f005c1048098804b090c00fc00d001e00c40c04007801a1b840078007003e4ed4014401f81de00343708085001e))) (q (ReplayFast.packedGroup 2 0xaa405f954f0e85000600580050bca178c007804b013e023401b80a500de003400c817900ae133c0018011000204140838789186a0384076823b0fba1f8c3f4801d023a4ee41b3875d1ca6033c205865680030004007804b013e002c002806f001a00640bc934f09620052000c00f00160044025809f00de) (q (ReplayFast.packedGroup 1 0xe001800b0012005a001c0190096003c000870f0196484c00580050bca178c04f803700ae133c00687e30fd2001c323934f0dda12c4083811d054e) (ReplayFast.packedGroup 0 0x130016003c0258057000a000400180472229)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36703 : (runProg 6 (evenMask 217) (s36703,get4 s36703 0) p36703).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1_H4_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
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
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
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
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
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
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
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
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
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
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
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
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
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
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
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
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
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
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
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
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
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
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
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
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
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
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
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
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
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
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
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
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z1977 := (m.sepC 38 (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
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
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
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
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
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
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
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
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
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
  have Z2842 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2848 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2849 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2851 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2854 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2855 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2857 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2858 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2860 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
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
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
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
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3902 := (m.poolC true [13] [16, 32] 0 1 (by decide))
  have Z3915 := (m.poolC true [21] [16, 32] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4396 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4475 := (m.poolC true [26, 35] [32] 0 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4573 := (m.poolC true [35, 55] [16] 0 0 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4729 := (m.poolC true [61, 62] [16] 0 0 (by decide))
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
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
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
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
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
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6243 := (m.poolC false [10, 18] [60] 0 0 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6353 := (m.poolC false [17, 23] [12] 0 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6355 := (m.poolC false [17, 23] [60] 0 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6377 := (m.poolC false [17, 51] [12] 0 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6379 := (m.poolC false [17, 51] [60] 0 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6393 := (m.poolC false [17, 58] [12] 0 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6395 := (m.poolC false [17, 58] [60] 0 0 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6399 := (m.poolC false [17, 63] [60] 0 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6403 := (m.poolC false [18, 23] [60] 0 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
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
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 58] [12] 1 0 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 58] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 23, 53] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 23, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 27, 53] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 27, 57] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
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
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 54, 58] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  intro h16 h20 h44 h62 h72 h80 h84 h88 h103 h108 h124 h126
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s36703 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3234,Z6880,(R u1 Z3 1)⟩,⟨(R u16 Z781 16),Z4352,Z7697,(R u16 Z781 16)⟩,⟨(R u93 Z1591 93),(R (R Z5312 u62 62) u126 126),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u45 Z2333 45),Z6148,(R u45 Z2333 45),(R u45 Z2333 45)⟩⟩,⟨⟨Z139,Z3462,Z7219,Z139⟩,⟨(R u93 Z1070 93),Z4654,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u44 Z1820 44),Z5571,(R u44 Z1820 44),(R u44 Z1820 44)⟩,⟨(R u49 Z2526 49),Z6382,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R (R u72 Z402 72) u88 88),Z3718,Z7493,(R (R u72 Z402 72) u88 88)⟩,⟨Z1304,Z4984,Z1304,Z1304⟩,⟨Z1972,Z5724,Z1972,Z1972⟩,⟨Z2772,Z6514,Z2772,Z2772⟩⟩,⟨⟨Z557,Z4066,Z7579,Z557⟩,⟨(R u20 Z1430 20),Z5122,(R u20 Z1430 20),(R u20 Z1430 20)⟩,⟨Z2170,Z5978,Z2170,Z2170⟩,⟨Z2887,Z6735,Z2887,Z2887⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u124 Z3297 124),Z7008,(R u65 Z28 65)⟩,⟨(R u113 (R u65 Z875 65) 113),Z4442,Z7736,(R u113 (R u65 Z875 65) 113)⟩,⟨(R Z1654 u88 88),Z5458,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u45 Z2398 45),Z6200,(R u45 Z2398 45),(R u45 Z2398 45)⟩⟩,⟨⟨(R u65 Z227 65),Z3531,Z7248,(R u65 Z227 65)⟩,⟨Z1131,Z4706,Z1131,Z1131⟩,⟨Z1837,Z5604,Z1837,Z1837⟩,⟨(R u113 Z2558 113),Z6406,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z475,Z3793,(R Z7511 u88 88),Z475⟩,⟨Z1348,Z5014,Z1348,Z1348⟩,⟨(R u103 Z2025 103),Z5756,(R u103 Z2025 103),(R u103 Z2025 103)⟩,⟨Z2817,Z6554,Z2817,Z2817⟩⟩,⟨⟨Z573,Z4122,Z7611,Z573⟩,⟨(R u29 Z1477 29),Z5161,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨Z2209,Z6014,Z2209,Z2209⟩,⟨(R (R Z2969 u60 60) u62 62),Z6795,(R (R Z2969 u60 60) u62 62),(R (R Z2969 u60 60) u62 62)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3333,Z7089,(R u65 Z62 65)⟩,⟨(R u20 Z941 20),Z4518,Z7786,(R u20 Z941 20)⟩,⟨Z1733,(R (R Z5497 u62 62) u126 126),Z1733,Z1733⟩,⟨(R Z2482 u108 108),Z6252,(R Z2482 u108 108),(R Z2482 u108 108)⟩⟩,⟨⟨(R u72 Z286 72),Z3594,Z7318,(R u72 Z286 72)⟩,⟨Z1167,Z4915,Z1167,Z1167⟩,⟨(R Z1868 u108 108),Z5646,(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R u113 Z2605 113),Z6442,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z502,Z3825,Z7531,Z502⟩,⟨Z1381,(R (R Z5052 u62 62) u126 126),Z1381,Z1381⟩,⟨(R u103 Z2058 103),(R (R Z5788 u62 62) u126 126),(R u103 Z2058 103),(R u103 Z2058 103)⟩,⟨Z2841,Z6606,Z2841,Z2841⟩⟩,⟨⟨(R Z612 u80 80),Z4166,(R Z7643 u88 88),(R Z612 u80 80)⟩,⟨(R u93 Z1498 93),(R (R Z5220 u62 62) u126 126),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u44 Z2251 44),(R Z6056 u88 88),(R u44 Z2251 44),(R u44 Z2251 44)⟩,⟨(R u124 Z3026 124),Z6817,(R u124 Z3026 124),(R u124 Z3026 124)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3384,Z7158,(R u1 Z99 1)⟩,⟨(R u20 Z998 20),Z4564,(R u20 Z998 20),(R u20 Z998 20)⟩,⟨(R Z1786 u39 39),Z5536,(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨(R u113 Z2508 113),(R Z6353 u88 88),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨(R u103 (R u72 Z330 72) 103),Z3644,Z7348,(R u103 (R u72 Z330 72) 103)⟩,⟨Z1203,Z4956,Z1203,Z1203⟩,⟨Z1940,Z5693,Z1940,Z1940⟩,⟨(R u124 Z2671 124),(R Z6478 u88 88),(R u124 Z2671 124),(R u124 Z2671 124)⟩⟩,⟨⟨Z536,Z3868,Z7558,Z536⟩,⟨Z1407,Z5088,Z1407,Z1407⟩,⟨(R u72 Z2075 72),Z5853,(R u72 Z2075 72),(R u72 Z2075 72)⟩,⟨Z2857,Z6664,Z2857,Z2857⟩⟩,⟨⟨(R Z718 u80 80),Z4228,(R Z7673 u88 88),(R Z718 u80 80)⟩,⟨Z1553,(R (R Z5266 u62 62) u126 126),Z1553,Z1553⟩,⟨(R u109 Z2315 109),Z6098,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R u124 Z3087 124),Z6839,(R u124 Z3087 124),(R u124 Z3087 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3258,Z6953,(R u1 Z11 1)⟩,⟨(R u16 Z789 16),(R (R Z4363 u62 62) u126 126),Z7706,(R u16 Z789 16)⟩,⟨(R u93 Z1595 93),Z5426,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u109 Z2356 109),Z6164,(R u109 Z2356 109),(R u109 Z2356 109)⟩⟩,⟨⟨(R u72 Z172 72),Z3472,(R Z7228 u88 88),(R u72 Z172 72)⟩,⟨(R u93 Z1083 93),(R (R Z4668 u62 62) u126 126),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1825,(R (R Z5579 u62 62) u126 126),Z1825,Z1825⟩,⟨(R u49 Z2530 49),Z6390,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z406,Z3726,Z7498,Z406⟩,⟨Z1322,Z4990,Z1322,Z1322⟩,⟨Z1976,(R (R Z5736 u62 62) u126 126),Z1976,Z1976⟩,⟨(R Z2781 u126 126),Z6526,(R Z2781 u126 126),(R Z2781 u126 126)⟩⟩,⟨⟨Z561,Z4079,Z7585,Z561⟩,⟨Z1445,Z5133,Z1445,Z1445⟩,⟨Z2182,Z5986,Z2182,Z2182⟩,⟨(R Z2891 u88 88),Z6751,(R Z2891 u88 88),(R Z2891 u88 88)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R u124 Z3308 124),Z7042,(R u65 Z34 65)⟩,⟨(R u20 Z895 20),(R (R Z4464 u62 62) u126 126),Z7747,(R u20 Z895 20)⟩,⟨(R (R Z1658 u80 80) u88 88),Z5464,(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,⟨(R u109 Z2412 109),Z6212,(R u109 Z2412 109),(R u109 Z2412 109)⟩⟩,⟨⟨Z247,Z3538,Z7259,Z247⟩,⟨Z1141,(R (R Z4730 u62 62) u126 126),Z1141,Z1141⟩,⟨Z1847,Z5613,Z1847,Z1847⟩,⟨(R u49 Z2577 49),Z6414,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨Z486,Z3799,Z7516,Z486⟩,⟨Z1355,Z5020,Z1355,Z1355⟩,⟨(R u103 Z2029 103),Z5768,(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨(R u103 Z2821 103),Z6564,(R u103 Z2821 103),(R u103 Z2821 103)⟩⟩,⟨⟨(R u16 Z577 16),Z4132,Z7625,(R u16 Z577 16)⟩,⟨(R u93 Z1486 93),(R (R Z5176 u62 62) u126 126),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨Z2235,Z6022,Z2235,Z2235⟩,⟨(R u124 Z2976 124),Z6801,(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3351,(R Z7095 u88 88),(R u65 Z66 65)⟩,⟨(R Z984 u84 84),Z4530,Z7795,(R Z984 u84 84)⟩,⟨Z1737,Z5502,Z1737,Z1737⟩,⟨(R (R Z2486 u80 80) u108 108),Z6260,(R (R Z2486 u80 80) u108 108),(R (R Z2486 u80 80) u108 108)⟩⟩,⟨⟨Z290,Z3614,Z7324,Z290⟩,⟨Z1172,Z4920,Z1172,Z1172⟩,⟨(R u109 (R u103 Z1899 103) 109),Z5656,(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨(R u113 Z2615 113),(R Z6450 u88 88),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z507,Z3843,Z7537,Z507⟩,⟨Z1385,Z5059,Z1385,Z1385⟩,⟨(R u103 Z2062 103),(R (R Z5800 u62 62) u126 126),(R u103 Z2062 103),(R u103 Z2062 103)⟩,⟨Z2845,Z6614,Z2845,Z2845⟩⟩,⟨⟨(R (R Z616 u80 80) u108 108),Z4176,(R Z7649 u88 88),(R (R Z616 u80 80) u108 108)⟩,⟨(R u29 Z1502 29),Z5241,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u44 Z2260 44),Z6066,(R u44 Z2260 44),(R u44 Z2260 44)⟩,⟨(R u124 Z3031 124),(R Z6821 u88 88),(R u124 Z3031 124),(R u124 Z3031 124)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3412,Z7187,(R u1 Z103 1)⟩,⟨(R u20 Z1002 20),Z4572,(R u20 Z1002 20),(R u20 Z1002 20)⟩,⟨(R Z1791 u39 39),Z5544,(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R u113 Z2512 113),Z6358,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R u72 Z334 72),Z3651,Z7354,(R u72 Z334 72)⟩,⟨Z1210,(R (R Z4964 u62 62) u126 126),Z1210,Z1210⟩,⟨Z1948,(R (R Z5700 u62 62) u126 126),Z1948,Z1948⟩,⟨(R u113 Z2708 113),(R Z6486 u88 88),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z542,Z3882,Z7565,Z542⟩,⟨Z1411,Z5096,Z1411,Z1411⟩,⟨(R u109 Z2115 109),(R (R Z5862 u62 62) u126 126),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2862,Z6676,Z2862,Z2862⟩⟩,⟨⟨Z722,(R (R Z4247 u62 62) u126 126),(R Z7678 u88 88),Z722⟩,⟨(R u29 Z1557 29),(R (R Z5275 u62 62) u126 126),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u109 Z2319 109),Z6118,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R u124 Z3096 124),Z6847,(R u124 Z3096 124),(R u124 Z3096 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3263,(R Z6979 u88 88),(R u65 Z19 65)⟩,⟨(R u16 (R Z798 u8 8) 16),Z4382,Z7724,(R u16 (R Z798 u8 8) 16)⟩,⟨(R u16 Z1623 16),Z5436,(R u16 Z1623 16),(R u16 Z1623 16)⟩,⟨(R u109 Z2362 109),Z6182,(R u109 Z2362 109),(R u109 Z2362 109)⟩⟩,⟨⟨(R u72 Z180 72),Z3496,(R Z7235 u88 88),(R u72 Z180 72)⟩,⟨Z1108,(R (R Z4687 u62 62) u126 126),Z1108,Z1108⟩,⟨(R u44 Z1829 44),Z5592,(R u44 Z1829 44),(R u44 Z1829 44)⟩,⟨(R u113 Z2550 113),Z6395,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R u65 Z441 65),Z3732,(R Z7502 u88 88),(R u65 Z441 65)⟩,⟨Z1329,Z4997,Z1329,Z1329⟩,⟨(R u103 Z2010 103),(R (R Z5741 u62 62) u126 126),(R u103 Z2010 103),(R u103 Z2010 103)⟩,⟨(R Z2785 u126 126),Z6534,(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩,⟨⟨Z565,Z4088,Z7589,Z565⟩,⟨(R u124 Z1452 124),Z5141,(R u124 Z1452 124),(R u124 Z1452 124)⟩,⟨(R Z2186 u108 108),Z5994,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨(R u113 Z2927 113),Z6763,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3317,Z7050,(R u1 Z38 1)⟩,⟨Z928,Z4475,Z7759,Z928⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5469,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u109 (R u103 Z2422 103) 109),Z6232,(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩⟩,⟨⟨(R Z270 u8 8),Z3572,Z7307,(R Z270 u8 8)⟩,⟨(R Z1145 u88 88),Z4906,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z1854,Z5633,Z1854,Z1854⟩,⟨(R u49 Z2587 49),Z6426,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z492,Z3814,Z7520,Z492⟩,⟨Z1359,Z5036,Z1359,Z1359⟩,⟨Z2044,Z5774,Z2044,Z2044⟩,⟨Z2828,Z6578,Z2828,Z2828⟩⟩,⟨⟨(R u16 Z582 16),Z4142,(R Z7634 u88 88),(R u16 Z582 16)⟩,⟨(R u93 Z1490 93),Z5183,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R Z2239 u108 108),Z6032,(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨(R u124 Z2988 124),Z6807,(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3359,Z7120,(R u65 Z70 65)⟩,⟨(R u20 Z990 20),Z4536,Z7810,(R u20 Z990 20)⟩,⟨Z1753,Z5525,Z1753,Z1753⟩,⟨(R u49 Z2492 49),Z6272,(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨Z300,Z3620,(R Z7337 u88 88),Z300⟩,⟨Z1192,Z4927,Z1192,Z1192⟩,⟨(R u109 (R u103 Z1912 103) 109),(R (R Z5661 u62 62) u126 126),(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨Z2628,(R Z6458 u88 88),Z2628,Z2628⟩⟩,⟨⟨Z511,Z3850,Z7542,Z511⟩,⟨Z1392,Z5063,Z1392,Z1392⟩,⟨(R u103 (R u72 Z2066 72) 103),(R (R Z5812 u62 62) u126 126),(R u103 (R u72 Z2066 72) 103),(R u103 (R u72 Z2066 72) 103)⟩,⟨Z2849,Z6624,Z2849,Z2849⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z4194,(R Z7655 u88 88),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u29 Z1508 29),Z5253,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R (R u44 Z2267 44) u60 60),Z6078,(R (R u44 Z2267 44) u60 60),(R (R u44 Z2267 44) u60 60)⟩,⟨(R u124 Z3035 124),(R Z6828 u88 88),(R u124 Z3035 124),(R u124 Z3035 124)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3422,Z7206,(R u65 Z117 65)⟩,⟨(R u20 Z1006 20),(R (R Z4584 u62 62) u126 126),(R u20 Z1006 20),(R u20 Z1006 20)⟩,⟨Z1799,Z5550,Z1799,Z1799⟩,⟨(R u113 Z2516 113),Z6366,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R u103 Z344 103),Z3677,Z7371,(R u103 Z344 103)⟩,⟨(R u20 Z1219 20),Z4969,(R u20 Z1219 20),(R u20 Z1219 20)⟩,⟨Z1961,Z5710,Z1961,Z1961⟩,⟨(R u113 Z2720 113),Z6494,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z546,Z3886,(R Z7570 u88 88),Z546⟩,⟨(R u20 Z1415 20),Z5101,(R u20 Z1415 20),(R u20 Z1415 20)⟩,⟨(R u109 Z2128 109),(R (R Z5871 u62 62) u126 126),(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z2868,Z6684,Z2868,Z2868⟩⟩,⟨⟨Z770,Z4318,(R Z7684 u88 88),Z770⟩,⟨(R u29 Z1567 29),Z5294,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u109 Z2323 109),Z6126,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R u124 (R Z3104 u108 108) 124),Z6855,(R u124 (R Z3104 u108 108) 124),(R u124 (R Z3104 u108 108) 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3274,Z6991,(R u65 Z23 65)⟩,⟨(R u49 (R u1 Z840 1) 49),(R (R Z4415 u62 62) u126 126),Z7729,(R u49 (R u1 Z840 1) 49)⟩,⟨Z1628,Z5449,Z1628,Z1628⟩,⟨(R u45 Z2385 45),Z6190,(R u45 Z2385 45),(R u45 Z2385 45)⟩⟩,⟨⟨Z194,Z3512,Z7243,Z194⟩,⟨Z1118,Z4696,Z1118,Z1118⟩,⟨(R u44 Z1833 44),Z5599,(R u44 Z1833 44),(R u44 Z1833 44)⟩,⟨(R u113 Z2554 113),Z6400,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z459,Z3756,(R Z7507 u88 88),Z459⟩,⟨Z1342,Z5005,Z1342,Z1342⟩,⟨(R u103 Z2020 103),(R (R Z5748 u62 62) u126 126),(R u103 Z2020 103),(R u103 Z2020 103)⟩,⟨(R Z2810 u39 39),Z6546,(R Z2810 u39 39),(R Z2810 u39 39)⟩⟩,⟨⟨(R u44 Z569 44),Z4104,Z7597,(R u44 Z569 44)⟩,⟨(R u29 Z1469 29),(R (R Z5146 u62 62) u126 126),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u44 Z2196 44),Z6006,(R u44 Z2196 44),(R u44 Z2196 44)⟩,⟨Z2942,Z6773,Z2942,Z2942⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3323,Z7084,(R u1 Z42 1)⟩,⟨(R Z932 u84 84),(R (R Z4507 u62 62) u126 126),Z7770,(R Z932 u84 84)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5479 u62 62) u126 126),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u44 Z2452 44),Z6243,(R u44 Z2452 44),(R u44 Z2452 44)⟩⟩,⟨⟨(R u72 Z277 72),Z3578,Z7311,(R u72 Z277 72)⟩,⟨Z1154,Z4910,Z1154,Z1154⟩,⟨Z1863,(R (R Z5641 u62 62) u126 126),Z1863,Z1863⟩,⟨(R u49 Z2591 49),Z6434,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z498,Z3820,Z7525,Z498⟩,⟨Z1369,Z5042,Z1369,Z1369⟩,⟨(R (R Z2054 u8 8) u39 39),(R (R Z5781 u62 62) u126 126),(R (R Z2054 u8 8) u39 39),(R (R Z2054 u8 8) u39 39)⟩,⟨(R u103 Z2832 103),Z6588,(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨Z593,Z4150,(R Z7639 u88 88),Z593⟩,⟨(R u93 Z1494 93),Z5208,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u44 Z2244 44),Z6048,(R u44 Z2244 44),(R u44 Z2244 44)⟩,⟨(R Z3020 u60 60),Z6812,(R Z3020 u60 60),(R Z3020 u60 60)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3376,Z7137,(R u1 Z89 1)⟩,⟨(R u20 Z994 20),(R (R Z4548 u62 62) u126 126),Z7835,(R u20 Z994 20)⟩,⟨Z1761,(R (R Z5530 u62 62) u126 126),Z1761,Z1761⟩,⟨(R u49 Z2499 49),Z6284,(R u49 Z2499 49),(R u49 Z2499 49)⟩⟩,⟨⟨(R (R Z324 u8 8) u39 39),Z3637,(R Z7341 u88 88),(R (R Z324 u8 8) u39 39)⟩,⟨(R Z1197 u88 88),Z4952,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z1928,(R (R Z5670 u62 62) u126 126),Z1928,Z1928⟩,⟨Z2660,(R Z6470 u88 88),Z2660,Z2660⟩⟩,⟨⟨Z522,Z3856,Z7552,Z522⟩,⟨Z1400,Z5068,Z1400,Z1400⟩,⟨(R u72 Z2071 72),(R (R Z5841 u62 62) u126 126),(R u72 Z2071 72),(R u72 Z2071 72)⟩,⟨Z2853,Z6656,Z2853,Z2853⟩⟩,⟨⟨Z671,Z4210,(R Z7662 u88 88),Z671⟩,⟨(R u93 Z1531 93),Z5259,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u45 Z2309 45),Z6086,(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨(R u124 Z3080 124),Z6833,(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3451,Z7213,(R u65 Z127 65)⟩,⟨(R u20 Z1010 20),Z4608,(R u20 Z1010 20),(R u20 Z1010 20)⟩,⟨Z1811,(R (R Z5557 u62 62) u126 126),Z1811,Z1811⟩,⟨Z2522,Z6377,Z2522,Z2522⟩⟩,⟨⟨(R u72 Z386 72),Z3691,(R Z7489 u88 88),(R u72 Z386 72)⟩,⟨(R u93 Z1286 93),(R (R Z4977 u62 62) u126 126),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z1967,Z5716,Z1967,Z1967⟩,⟨Z2757,Z6502,Z2757,Z2757⟩⟩,⟨⟨Z551,Z4052,(R Z7575 u88 88),Z551⟩,⟨(R u20 Z1421 20),Z5110,(R u20 Z1421 20),(R u20 Z1421 20)⟩,⟨(R u44 Z2150 44),Z5962,(R u44 Z2150 44),(R u44 Z2150 44)⟩,⟨Z2874,Z6708,Z2874,Z2874⟩⟩,⟨⟨(R Z774 u80 80),Z4334,Z7689,(R Z774 u80 80)⟩,⟨(R u93 Z1581 93),(R (R Z5301 u62 62) u126 126),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u109 Z2328 109),Z6134,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z6872,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3235,Z6882,(R u1 Z4 1)⟩,⟨(R u16 Z783 16),Z4354,Z7699,(R u16 Z783 16)⟩,⟨(R u93 Z1592 93),Z5421,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u45 Z2334 45),Z6150,(R u45 Z2334 45),(R u45 Z2334 45)⟩⟩,⟨⟨Z141,Z3463,Z7222,Z141⟩,⟨(R u93 Z1076 93),Z4656,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1821,Z5572,Z1821,Z1821⟩,⟨(R u49 Z2527 49),Z6384,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨(R (R (R u72 Z403 72) u80 80) u88 88),Z3719,Z7495,(R (R (R u72 Z403 72) u80 80) u88 88)⟩,⟨Z1307,Z4986,Z1307,Z1307⟩,⟨Z1973,Z5732,Z1973,Z1973⟩,⟨Z2773,Z6516,Z2773,Z2773⟩⟩,⟨⟨Z558,Z4070,Z7580,Z558⟩,⟨Z1440,(R (R Z5125 u62 62) u126 126),Z1440,Z1440⟩,⟨Z2171,Z5980,Z2171,Z2171⟩,⟨(R Z2888 u88 88),Z6738,(R Z2888 u88 88),(R Z2888 u88 88)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3299,Z7022,(R u65 Z29 65)⟩,⟨(R u113 (R u65 Z876 65) 113),Z4446,Z7740,(R u113 (R u65 Z876 65) 113)⟩,⟨(R Z1655 u80 80),Z5459,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u109 Z2409 109),Z6202,(R u109 Z2409 109),(R u109 Z2409 109)⟩⟩,⟨⟨(R u65 Z232 65),Z3533,Z7249,(R u65 Z232 65)⟩,⟨Z1138,(R (R Z4714 u62 62) u126 126),Z1138,Z1138⟩,⟨(R u44 Z1838 44),(R (R Z5606 u62 62) u126 126),(R u44 Z1838 44),(R u44 Z1838 44)⟩,⟨Z2574,Z6408,Z2574,Z2574⟩⟩,⟨⟨Z478,Z3794,Z7512,Z478⟩,⟨Z1349,Z5015,Z1349,Z1349⟩,⟨(R u103 Z2026 103),Z5757,(R u103 Z2026 103),(R u103 Z2026 103)⟩,⟨Z2818,Z6556,Z2818,Z2818⟩⟩,⟨⟨(R u44 Z574 44),Z4123,Z7618,(R u44 Z574 44)⟩,⟨(R u29 Z1483 29),(R (R Z5163 u62 62) u126 126),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨Z2215,Z6016,Z2215,Z2215⟩,⟨(R Z2970 u60 60),Z6796,(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3335,Z7091,(R u65 Z63 65)⟩,⟨Z962,Z4520,Z7789,Z962⟩,⟨Z1734,Z5498,Z1734,Z1734⟩,⟨(R (R Z2483 u80 80) u108 108),Z6254,(R (R Z2483 u80 80) u108 108),(R (R Z2483 u80 80) u108 108)⟩⟩,⟨⟨(R u72 Z287 72),Z3595,Z7319,(R u72 Z287 72)⟩,⟨Z1169,Z4916,Z1169,Z1169⟩,⟨(R Z1869 u108 108),(R (R Z5648 u62 62) u126 126),(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨(R u113 Z2612 113),Z6444,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z503,Z3826,Z7533,Z503⟩,⟨Z1382,Z5053,Z1382,Z1382⟩,⟨(R u103 Z2059 103),Z5796,(R u103 Z2059 103),(R u103 Z2059 103)⟩,⟨Z2842,Z6608,Z2842,Z2842⟩⟩,⟨⟨(R (R Z613 u80 80) u108 108),Z4168,(R Z7644 u88 88),(R (R Z613 u80 80) u108 108)⟩,⟨(R u93 Z1499 93),Z5229,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u44 Z2253 44),Z6058,(R u44 Z2253 44),(R u44 Z2253 44)⟩,⟨(R u124 Z3028 124),(R Z6818 u88 88),(R u124 Z3028 124),(R u124 Z3028 124)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3385,Z7165,(R u1 Z100 1)⟩,⟨(R u20 Z999 20),Z4566,(R u20 Z999 20),(R u20 Z999 20)⟩,⟨(R Z1787 u39 39),Z5537,(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u113 Z2509 113),(R Z6354 u88 88),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨(R u72 Z331 72),Z3645,Z7350,(R u72 Z331 72)⟩,⟨Z1205,Z4957,Z1205,Z1205⟩,⟨Z1943,(R (R Z5696 u62 62) u126 126),Z1943,Z1943⟩,⟨(R Z2677 u84 84),(R Z6480 u88 88),(R Z2677 u84 84),(R Z2677 u84 84)⟩⟩,⟨⟨Z537,Z3875,Z7559,Z537⟩,⟨Z1408,Z5091,Z1408,Z1408⟩,⟨(R u72 Z2076 72),(R (R Z5855 u62 62) u126 126),(R u72 Z2076 72),(R u72 Z2076 72)⟩,⟨Z2858,Z6668,Z2858,Z2858⟩⟩,⟨⟨(R Z719 u80 80),Z4234,(R Z7674 u88 88),(R Z719 u80 80)⟩,⟨(R u29 Z1554 29),Z5270,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u109 Z2316 109),Z6106,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R u124 Z3089 124),Z6840,(R u124 Z3089 124),(R u124 Z3089 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3259,(R Z6959 u88 88),(R u1 Z12 1)⟩,⟨(R u16 Z790 16),(R (R Z4364 u62 62) u126 126),Z7707,(R u16 Z790 16)⟩,⟨Z1604,Z5427,Z1604,Z1604⟩,⟨(R u109 Z2357 109),Z6170,(R u109 Z2357 109),(R u109 Z2357 109)⟩⟩,⟨⟨(R u72 Z174 72),Z3491,(R Z7230 u88 88),(R u72 Z174 72)⟩,⟨Z1091,Z4674,Z1091,Z1091⟩,⟨(R u44 Z1826 44),Z5580,(R u44 Z1826 44),(R u44 Z1826 44)⟩,⟨(R u49 Z2531 49),Z6392,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R u1 Z408 1),Z3727,Z7499,(R u1 Z408 1)⟩,⟨Z1323,Z4992,Z1323,Z1323⟩,⟨(R u103 Z2004 103),Z5737,(R u103 Z2004 103),(R u103 Z2004 103)⟩,⟨(R Z2782 u126 126),Z6528,(R Z2782 u126 126),(R Z2782 u126 126)⟩⟩,⟨⟨Z562,Z4080,Z7586,Z562⟩,⟨(R u124 Z1446 124),(R (R Z5136 u62 62) u126 126),(R u124 Z1446 124),(R u124 Z1446 124)⟩,⟨(R Z2183 u108 108),Z5988,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R Z2892 u88 88),(R Z6752 u88 88),(R Z2892 u88 88),(R Z2892 u88 88)⟩⟩⟩,⟨⟨⟨Z35,(R u124 Z3309 124),Z7043,Z35⟩,⟨Z908,Z4470,Z7754,Z908⟩,⟨Z1659,Z5466,Z1659,Z1659⟩,⟨(R u109 (R u103 Z2419 103) 109),Z6214,(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩⟩,⟨⟨Z267,Z3539,Z7266,Z267⟩,⟨(R Z1142 u88 88),(R (R Z4731 u62 62) u126 126),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z1848,(R (R Z5615 u62 62) u126 126),Z1848,Z1848⟩,⟨(R u49 Z2578 49),Z6416,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z488,Z3810,Z7517,Z488⟩,⟨Z1356,Z5022,Z1356,Z1356⟩,⟨Z2030,Z5769,Z2030,Z2030⟩,⟨Z2822,Z6566,Z2822,Z2822⟩⟩,⟨⟨(R u44 (R u16 Z578 16) 44),Z4134,Z7626,(R u44 (R u16 Z578 16) 44)⟩,⟨(R u93 Z1487 93),Z5177,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R Z2236 u108 108),Z6024,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z2982,Z6803,Z2982,Z2982⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3352,Z7099,(R u65 Z67 65)⟩,⟨(R Z985 u84 84),Z4531,Z7803,(R Z985 u84 84)⟩,⟨Z1749,Z5505,Z1749,Z1749⟩,⟨(R (R Z2487 u80 80) u108 108),Z6262,(R (R Z2487 u80 80) u108 108),(R (R Z2487 u80 80) u108 108)⟩⟩,⟨⟨Z291,Z3615,Z7326,Z291⟩,⟨Z1173,Z4922,Z1173,Z1173⟩,⟨(R u109 Z1905 109),Z5657,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u113 Z2616 113),(R Z6452 u88 88),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z508,Z3847,Z7538,Z508⟩,⟨Z1386,Z5060,Z1386,Z1386⟩,⟨(R u103 (R u72 Z2063 72) 103),(R (R Z5805 u62 62) u126 126),(R u103 (R u72 Z2063 72) 103),(R u103 (R u72 Z2063 72) 103)⟩,⟨Z2846,Z6616,Z2846,Z2846⟩⟩,⟨⟨(R (R Z617 u80 80) u108 108),(R (R Z4182 u62 62) u126 126),(R Z7651 u88 88),(R (R Z617 u80 80) u108 108)⟩,⟨(R u29 Z1503 29),Z5242,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R (R u44 Z2263 44) u60 60),Z6068,(R (R u44 Z2263 44) u60 60),(R (R u44 Z2263 44) u60 60)⟩,⟨(R u124 Z3032 124),(R Z6823 u88 88),(R u124 Z3032 124),(R u124 Z3032 124)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3413,Z7202,(R u1 Z104 1)⟩,⟨(R u20 Z1003 20),Z4573,(R u20 Z1003 20),(R u20 Z1003 20)⟩,⟨(R u103 Z1796 103),Z5546,(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R u113 Z2513 113),Z6360,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R u103 (R u72 Z335 72) 103),Z3654,Z7356,(R u103 (R u72 Z335 72) 103)⟩,⟨(R u20 Z1212 20),Z4965,(R u20 Z1212 20),(R u20 Z1212 20)⟩,⟨Z1951,Z5701,Z1951,Z1951⟩,⟨(R u113 Z2713 113),(R Z6488 u88 88),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z543,Z3883,(R Z7567 u88 88),Z543⟩,⟨Z1412,Z5097,Z1412,Z1412⟩,⟨(R u109 Z2116 109),(R (R Z5864 u62 62) u126 126),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2864,Z6678,Z2864,Z2864⟩⟩,⟨⟨Z724,(R (R Z4248 u62 62) u126 126),(R Z7679 u88 88),Z724⟩,⟨(R u29 Z1564 29),Z5280,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u109 Z2320 109),Z6120,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R u124 (R Z3099 u108 108) 124),Z6848,(R u124 (R Z3099 u108 108) 124),(R u124 (R Z3099 u108 108) 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3264,Z6982,(R u65 Z20 65)⟩,⟨(R u16 (R Z799 u8 8) 16),Z4396,Z7725,(R u16 (R Z799 u8 8) 16)⟩,⟨Z1624,Z5437,Z1624,Z1624⟩,⟨(R u109 Z2364 109),Z6184,(R u109 Z2364 109),(R u109 Z2364 109)⟩⟩,⟨⟨Z182,Z3498,(R Z7236 u88 88),Z182⟩,⟨Z1111,(R (R Z4688 u62 62) u126 126),Z1111,Z1111⟩,⟨Z1830,Z5593,Z1830,Z1830⟩,⟨(R u113 Z2551 113),Z6396,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R u65 Z446 65),Z3733,(R Z7503 u88 88),(R u65 Z446 65)⟩,⟨Z1335,Z4998,Z1335,Z1335⟩,⟨(R u103 Z2013 103),Z5742,(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨(R Z2786 u126 126),Z6536,(R Z2786 u126 126),(R Z2786 u126 126)⟩⟩,⟨⟨(R u16 Z566 16),Z4094,Z7591,(R u16 Z566 16)⟩,⟨(R u124 Z1455 124),Z5142,(R u124 Z1455 124),(R u124 Z1455 124)⟩,⟨Z2187,Z5996,Z2187,Z2187⟩,⟨(R u113 Z2928 113),(R Z6767 u88 88),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3318,Z7054,(R u1 Z39 1)⟩,⟨Z929,Z4486,Z7761,Z929⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5471 u62 62) u126 126),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u109 (R u103 Z2423 103) 109),Z6238,(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩⟩,⟨⟨(R Z273 u8 8),Z3574,(R Z7308 u88 88),(R Z273 u8 8)⟩,⟨Z1146,Z4907,Z1146,Z1146⟩,⟨Z1856,(R (R Z5636 u62 62) u126 126),Z1856,Z1856⟩,⟨(R u49 Z2588 49),Z6428,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z495,Z3816,Z7521,Z495⟩,⟨Z1360,Z5037,Z1360,Z1360⟩,⟨Z2047,Z5775,Z2047,Z2047⟩,⟨(R u103 Z2829 103),Z6580,(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨(R u44 (R u16 Z583 16) 44),Z4146,(R Z7635 u88 88),(R u44 (R u16 Z583 16) 44)⟩,⟨(R u93 Z1491 93),(R (R Z5185 u62 62) u126 126),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R Z2240 u108 108),Z6034,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R Z2997 u126 126),Z6808,(R Z2997 u126 126),(R Z2997 u126 126)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3372,Z7127,(R u65 Z71 65)⟩,⟨(R u20 Z991 20),Z4538,Z7811,(R u20 Z991 20)⟩,⟨Z1756,Z5526,Z1756,Z1756⟩,⟨(R u49 Z2495 49),Z6274,(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨(R Z321 u8 8),Z3632,(R Z7338 u88 88),(R Z321 u8 8)⟩,⟨Z1193,Z4931,Z1193,Z1193⟩,⟨(R u109 Z1917 109),Z5666,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R u20 Z2647 20),(R Z6460 u88 88),(R u20 Z2647 20),(R u20 Z2647 20)⟩⟩,⟨⟨Z512,Z3852,Z7543,Z512⟩,⟨Z1394,Z5064,Z1394,Z1394⟩,⟨Z2067,(R (R Z5816 u62 62) u126 126),Z2067,Z2067⟩,⟨Z2850,Z6626,Z2850,Z2850⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4198,(R Z7658 u88 88),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1527 93),(R (R Z5256 u62 62) u126 126),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R (R u44 Z2268 44) u60 60),Z6080,(R (R u44 Z2268 44) u60 60),(R (R u44 Z2268 44) u60 60)⟩,⟨Z3044,Z6829,Z3044,Z3044⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3424,Z7207,(R u65 Z118 65)⟩,⟨(R u20 Z1007 20),Z4587,(R u20 Z1007 20),(R u20 Z1007 20)⟩,⟨Z1800,Z5552,Z1800,Z1800⟩,⟨(R u113 Z2517 113),Z6368,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R u103 Z346 103),Z3679,Z7383,(R u103 Z346 103)⟩,⟨Z1254,Z4970,Z1254,Z1254⟩,⟨Z1962,Z5711,Z1962,Z1962⟩,⟨Z2731,Z6496,Z2731,Z2731⟩⟩,⟨⟨Z547,Z3902,(R Z7572 u88 88),Z547⟩,⟨Z1416,Z5106,Z1416,Z1416⟩,⟨Z2133,Z5954,Z2133,Z2133⟩,⟨Z2869,Z6692,Z2869,Z2869⟩⟩,⟨⟨(R Z771 u80 80),Z4322,(R Z7686 u88 88),(R Z771 u80 80)⟩,⟨(R u29 Z1568 29),(R (R Z5296 u62 62) u126 126),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u109 Z2324 109),Z6128,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R u45 (R u29 Z3121 29) 45),Z6857,(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3284,Z6992,(R u65 Z25 65)⟩,⟨(R u49 (R u1 Z846 1) 49),(R (R Z4416 u62 62) u126 126),Z7731,(R u49 (R u1 Z846 1) 49)⟩,⟨Z1639,Z5450,Z1639,Z1639⟩,⟨(R u45 Z2386 45),Z6192,(R u45 Z2386 45),(R u45 Z2386 45)⟩⟩,⟨⟨(R u1 Z195 1),Z3515,Z7244,(R u1 Z195 1)⟩,⟨Z1119,(R (R Z4702 u62 62) u126 126),Z1119,Z1119⟩,⟨Z1834,Z5601,Z1834,Z1834⟩,⟨(R u113 Z2555 113),(R Z6402 u88 88),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z462,Z3763,(R Z7508 u88 88),Z462⟩,⟨Z1344,Z5006,Z1344,Z1344⟩,⟨(R u103 Z2021 103),Z5749,(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨(R Z2812 u39 39),Z6548,(R Z2812 u39 39),(R Z2812 u39 39)⟩⟩,⟨⟨(R u16 Z570 16),(R (R Z4114 u62 62) u126 126),Z7606,(R u16 Z570 16)⟩,⟨(R u29 Z1470 29),Z5151,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u44 Z2197 44),Z6008,(R u44 Z2197 44),(R u44 Z2197 44)⟩,⟨Z2946,Z6778,Z2946,Z2946⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3324,Z7085,(R u1 Z43 1)⟩,⟨(R Z933 u84 84),(R (R Z4508 u62 62) u126 126),Z7771,(R Z933 u84 84)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5488,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u44 (R u16 Z2453 16) 44),(R Z6246 u88 88),(R u44 (R u16 Z2453 16) 44),(R u44 (R u16 Z2453 16) 44)⟩⟩,⟨⟨Z281,Z3589,Z7312,Z281⟩,⟨Z1155,Z4911,Z1155,Z1155⟩,⟨(R Z1865 u108 108),Z5642,(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨(R u113 Z2602 113),Z6436,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z499,Z3822,Z7526,Z499⟩,⟨Z1370,Z5043,Z1370,Z1370⟩,⟨(R (R Z2055 u8 8) u39 39),Z5782,(R (R Z2055 u8 8) u39 39),(R (R Z2055 u8 8) u39 39)⟩,⟨(R u103 Z2833 103),Z6592,(R u103 Z2833 103),(R u103 Z2833 103)⟩⟩,⟨⟨Z594,Z4156,(R Z7640 u88 88),Z594⟩,⟨(R u93 Z1495 93),Z5211,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u44 Z2246 44),Z6050,(R u44 Z2246 44),(R u44 Z2246 44)⟩,⟨(R Z3022 u60 60),Z6813,(R Z3022 u60 60),(R Z3022 u60 60)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3378,Z7139,(R u1 Z90 1)⟩,⟨(R u20 Z995 20),Z4551,Z7844,(R u20 Z995 20)⟩,⟨Z1762,Z5532,Z1762,Z1762⟩,⟨(R u49 Z2505 49),Z6292,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨(R (R Z325 u8 8) u39 39),Z3639,(R Z7342 u88 88),(R (R Z325 u8 8) u39 39)⟩,⟨(R Z1198 u88 88),Z4953,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z1934,Z5671,Z1934,Z1934⟩,⟨(R u124 Z2662 124),(R Z6472 u88 88),(R u124 Z2662 124),(R u124 Z2662 124)⟩⟩,⟨⟨Z531,Z3857,Z7553,Z531⟩,⟨Z1402,Z5069,Z1402,Z1402⟩,⟨(R u72 Z2072 72),(R (R Z5845 u62 62) u126 126),(R u72 Z2072 72),(R u72 Z2072 72)⟩,⟨Z2854,Z6658,Z2854,Z2854⟩⟩,⟨⟨(R u16 Z682 16),Z4212,(R Z7663 u88 88),(R u16 Z682 16)⟩,⟨(R u93 Z1532 93),Z5262,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u45 Z2312 45),Z6088,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R u124 Z3082 124),Z6834,(R u124 Z3082 124),(R u124 Z3082 124)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3452,(R Z7215 u88 88),(R u65 Z128 65)⟩,⟨(R u20 Z1013 20),(R (R Z4614 u62 62) u126 126),(R u20 Z1013 20),(R u20 Z1013 20)⟩,⟨Z1815,Z5566,Z1815,Z1815⟩,⟨(R u49 Z2523 49),Z6378,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R u72 Z392 72),Z3692,Z7490,(R u72 Z392 72)⟩,⟨(R u93 Z1287 93),Z4978,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z1968,Z5718,Z1968,Z1968⟩,⟨Z2763,Z6504,Z2763,Z2763⟩⟩,⟨⟨Z554,Z4054,(R Z7576 u88 88),Z554⟩,⟨(R u20 Z1424 20),Z5111,(R u20 Z1424 20),(R u20 Z1424 20)⟩,⟨(R u44 Z2151 44),Z5966,(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨Z2877,Z6712,Z2877,Z2877⟩⟩,⟨⟨Z776,Z4336,Z7691,Z776⟩,⟨(R u93 Z1582 93),Z5303,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨Z2329,Z6136,Z2329,Z2329⟩,⟨Z3211,Z6873,Z3211,Z3211⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3237,(R Z6947 u88 88),(R u1 Z5 1)⟩,⟨(R u16 Z784 16),Z4356,Z7700,(R u16 Z784 16)⟩,⟨(R u93 Z1593 93),Z5422,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u45 Z2336 45),Z6156,(R u45 Z2336 45),(R u45 Z2336 45)⟩⟩,⟨⟨(R u20 Z161 20),Z3465,Z7224,(R u20 Z161 20)⟩,⟨(R u93 Z1077 93),(R (R Z4666 u62 62) u126 126),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1822,(R (R Z5575 u62 62) u126 126),Z1822,Z1822⟩,⟨(R u49 Z2528 49),Z6386,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R (R (R u72 Z404 72) u80 80) u88 88),Z3722,Z7496,(R (R (R u72 Z404 72) u80 80) u88 88)⟩,⟨Z1309,Z4987,Z1309,Z1309⟩,⟨Z1974,Z5733,Z1974,Z1974⟩,⟨Z2776,Z6520,Z2776,Z2776⟩⟩,⟨⟨Z559,Z4074,Z7582,Z559⟩,⟨Z1442,Z5131,Z1442,Z1442⟩,⟨Z2179,(R Z5982 u88 88),Z2179,Z2179⟩,⟨(R Z2889 u88 88),Z6748,(R Z2889 u88 88),(R Z2889 u88 88)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3300,Z7029,(R u65 Z31 65)⟩,⟨Z883,Z4450,Z7742,Z883⟩,⟨(R (R Z1656 u80 80) u88 88),Z5460,(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,⟨(R u109 (R u103 Z2410 103) 109),Z6204,(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩⟩,⟨⟨(R u65 Z233 65),Z3534,Z7251,(R u65 Z233 65)⟩,⟨Z1139,(R (R Z4715 u62 62) u126 126),Z1139,Z1139⟩,⟨Z1841,Z5610,Z1841,Z1841⟩,⟨Z2575,Z6410,Z2575,Z2575⟩⟩,⟨⟨Z481,Z3795,Z7513,Z481⟩,⟨Z1353,Z5016,Z1353,Z1353⟩,⟨(R u103 Z2027 103),(R (R Z5759 u62 62) u126 126),(R u103 Z2027 103),(R u103 Z2027 103)⟩,⟨(R u103 Z2819 103),Z6558,(R u103 Z2819 103),(R u103 Z2819 103)⟩⟩,⟨⟨(R u44 Z575 44),Z4124,Z7621,(R u44 Z575 44)⟩,⟨(R u93 Z1484 93),Z5172,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨Z2229,Z6018,Z2229,Z2229⟩,⟨(R (R Z2972 u60 60) u62 62),Z6797,(R (R Z2972 u60 60) u62 62),(R (R Z2972 u60 60) u62 62)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3337,Z7093,(R u65 Z64 65)⟩,⟨Z979,Z4526,Z7790,Z979⟩,⟨Z1735,Z5499,Z1735,Z1735⟩,⟨(R (R Z2484 u80 80) u108 108),Z6256,(R (R Z2484 u80 80) u108 108),(R (R Z2484 u80 80) u108 108)⟩⟩,⟨⟨(R u72 Z288 72),Z3596,(R Z7320 u88 88),(R u72 Z288 72)⟩,⟨Z1170,Z4917,Z1170,Z1170⟩,⟨(R Z1870 u108 108),(R (R Z5652 u62 62) u126 126),(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨(R u113 Z2613 113),Z6446,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z504,Z3829,Z7534,Z504⟩,⟨Z1383,(R (R Z5056 u62 62) u126 126),Z1383,Z1383⟩,⟨(R u103 (R u72 Z2060 72) 103),Z5797,(R u103 (R u72 Z2060 72) 103),(R u103 (R u72 Z2060 72) 103)⟩,⟨Z2843,Z6610,Z2843,Z2843⟩⟩,⟨⟨(R (R Z614 u80 80) u108 108),Z4170,(R Z7646 u88 88),(R (R Z614 u80 80) u108 108)⟩,⟨Z1500,Z5230,Z1500,Z1500⟩,⟨(R u44 Z2255 44),Z6062,(R u44 Z2255 44),(R u44 Z2255 44)⟩,⟨(R u124 Z3029 124),(R Z6819 u88 88),(R u124 Z3029 124),(R u124 Z3029 124)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3386,(R Z7176 u88 88),(R u1 Z101 1)⟩,⟨(R u20 Z1000 20),Z4568,(R u20 Z1000 20),(R u20 Z1000 20)⟩,⟨(R Z1788 u39 39),(R (R Z5540 u62 62) u126 126),(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u113 Z2510 113),(R Z6355 u88 88),(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨(R u72 Z332 72),Z3647,Z7352,(R u72 Z332 72)⟩,⟨(R u20 Z1206 20),Z4960,(R u20 Z1206 20),(R u20 Z1206 20)⟩,⟨Z1945,Z5697,Z1945,Z1945⟩,⟨Z2681,(R Z6482 u88 88),Z2681,Z2681⟩⟩,⟨⟨Z539,Z3880,Z7560,Z539⟩,⟨Z1409,Z5093,Z1409,Z1409⟩,⟨(R u45 Z2084 45),Z5856,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2859,Z6672,Z2859,Z2859⟩⟩,⟨⟨(R Z720 u80 80),Z4236,(R Z7675 u88 88),(R Z720 u80 80)⟩,⟨(R u29 Z1555 29),Z5271,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u109 Z2317 109),Z6114,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R u124 Z3091 124),Z6842,(R u124 Z3091 124),(R u124 Z3091 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3260,(R Z6971 u88 88),(R u1 Z13 1)⟩,⟨(R u16 Z793 16),Z4366,Z7711,(R u16 Z793 16)⟩,⟨Z1606,(R (R Z5429 u62 62) u126 126),Z1606,Z1606⟩,⟨(R u109 Z2359 109),Z6178,(R u109 Z2359 109),(R u109 Z2359 109)⟩⟩,⟨⟨Z176,Z3493,(R Z7232 u88 88),Z176⟩,⟨Z1095,Z4676,Z1095,Z1095⟩,⟨(R u44 Z1827 44),(R (R Z5582 u62 62) u126 126),(R u44 Z1827 44),(R u44 Z1827 44)⟩,⟨(R u49 Z2532 49),Z6393,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R u65 Z434 65),Z3729,Z7500,(R u65 Z434 65)⟩,⟨Z1327,Z4993,Z1327,Z1327⟩,⟨(R u103 Z2008 103),Z5738,(R u103 Z2008 103),(R u103 Z2008 103)⟩,⟨Z2783,Z6530,Z2783,Z2783⟩⟩,⟨⟨Z563,Z4082,Z7587,Z563⟩,⟨(R u124 Z1449 124),Z5138,(R u124 Z1449 124),(R u124 Z1449 124)⟩,⟨(R Z2184 u108 108),Z5990,(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨Z2893,Z6753,Z2893,Z2893⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3310,Z7045,(R u1 Z36 1)⟩,⟨Z926,Z4471,Z7755,Z926⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5467,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u109 Z2420 109),Z6218,(R u109 Z2420 109),(R u109 Z2420 109)⟩⟩,⟨⟨(R Z268 u8 8),Z3540,Z7284,(R Z268 u8 8)⟩,⟨(R Z1143 u88 88),(R (R Z4732 u62 62) u126 126),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z1850,Z5621,Z1850,Z1850⟩,⟨(R u49 Z2579 49),Z6418,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z489,Z3811,Z7518,Z489⟩,⟨Z1357,(R (R Z5027 u62 62) u126 126),Z1357,Z1357⟩,⟨Z2041,Z5770,Z2041,Z2041⟩,⟨(R u103 Z2823 103),Z6568,(R u103 Z2823 103),(R u103 Z2823 103)⟩⟩,⟨⟨(R u44 Z580 44),Z4136,Z7631,(R u44 Z580 44)⟩,⟨(R u93 Z1488 93),(R (R Z5181 u62 62) u126 126),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R Z2237 u108 108),Z6026,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u124 Z2986 124),Z6805,(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3353,(R Z7107 u88 88),(R u65 Z68 65)⟩,⟨(R Z986 u84 84),Z4532,Z7804,(R Z986 u84 84)⟩,⟨Z1751,(R (R Z5508 u62 62) u126 126),Z1751,Z1751⟩,⟨(R u49 Z2490 49),Z6264,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨Z293,Z3617,(R Z7332 u88 88),Z293⟩,⟨Z1187,Z4923,Z1187,Z1187⟩,⟨(R u109 Z1906 109),Z5658,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u113 Z2617 113),(R Z6454 u88 88),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z509,Z3848,Z7540,Z509⟩,⟨Z1388,Z5061,Z1388,Z1388⟩,⟨(R u103 Z2064 103),Z5807,(R u103 Z2064 103),(R u103 Z2064 103)⟩,⟨Z2847,Z6618,Z2847,Z2847⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R (R Z4183 u62 62) u126 126),(R Z7652 u88 88),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u29 Z1505 29),Z5243,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R (R u44 Z2265 44) u60 60),Z6070,(R (R u44 Z2265 44) u60 60),(R (R u44 Z2265 44) u60 60)⟩,⟨(R u124 Z3033 124),(R Z6824 u88 88),(R u124 Z3033 124),(R u124 Z3033 124)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3417,(R Z7203 u88 88),(R u65 Z115 65)⟩,⟨(R u20 Z1004 20),(R (R Z4582 u62 62) u126 126),(R u20 Z1004 20),(R u20 Z1004 20)⟩,⟨(R u103 Z1797 103),Z5547,(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨(R u113 Z2514 113),Z6362,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨(R u103 (R u72 Z336 72) 103),Z3660,Z7362,(R u103 (R u72 Z336 72) 103)⟩,⟨(R u20 Z1214 20),Z4966,(R u20 Z1214 20),(R u20 Z1214 20)⟩,⟨Z1956,(R (R Z5703 u62 62) u126 126),Z1956,Z1956⟩,⟨(R u113 Z2714 113),(R Z6490 u88 88),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z544,Z3884,(R Z7568 u88 88),Z544⟩,⟨Z1413,Z5098,Z1413,Z1413⟩,⟨(R u109 Z2121 109),Z5865,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2865,Z6680,Z2865,Z2865⟩⟩,⟨⟨(R u16 Z729 16),Z4314,(R Z7680 u88 88),(R u16 Z729 16)⟩,⟨(R u29 Z1565 29),(R (R Z5283 u62 62) u126 126),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u109 Z2321 109),(R Z6122 u88 88),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R u124 (R Z3101 u108 108) 124),Z6850,(R u124 (R Z3101 u108 108) 124),(R u124 (R Z3101 u108 108) 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3272,Z6984,(R u65 Z21 65)⟩,⟨(R u16 (R Z802 u8 8) 16),Z4402,Z7726,(R u16 (R Z802 u8 8) 16)⟩,⟨(R u16 Z1625 16),Z5438,(R u16 Z1625 16),(R u16 Z1625 16)⟩,⟨(R Z2381 u126 126),(R Z6186 u88 88),(R Z2381 u126 126),(R Z2381 u126 126)⟩⟩,⟨⟨(R u72 Z185 72),Z3503,(R Z7237 u88 88),(R u72 Z185 72)⟩,⟨Z1114,Z4692,Z1114,Z1114⟩,⟨Z1831,(R (R Z5596 u62 62) u126 126),Z1831,Z1831⟩,⟨(R u113 Z2552 113),Z6398,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R u65 Z447 65),Z3735,(R Z7504 u88 88),(R u65 Z447 65)⟩,⟨Z1336,(R (R Z5000 u62 62) u126 126),Z1336,Z1336⟩,⟨(R u103 Z2015 103),Z5743,(R u103 Z2015 103),(R u103 Z2015 103)⟩,⟨Z2787,Z6538,Z2787,Z2787⟩⟩,⟨⟨Z567,Z4096,Z7592,Z567⟩,⟨(R u124 Z1458 124),Z5143,(R u124 Z1458 124),(R u124 Z1458 124)⟩,⟨(R Z2188 u108 108),Z5998,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨(R u113 Z2933 113),Z6768,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3319,Z7082,(R u1 Z40 1)⟩,⟨(R Z930 u84 84),Z4494,Z7762,(R Z930 u84 84)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5474,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u109 Z2424 109),Z6240,(R u109 Z2424 109),(R u109 Z2424 109)⟩⟩,⟨⟨(R u72 Z275 72),Z3575,Z7309,(R u72 Z275 72)⟩,⟨(R Z1147 u88 88),Z4908,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z1857,Z5638,Z1857,Z1857⟩,⟨(R u49 Z2589 49),Z6430,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z496,Z3817,Z7522,Z496⟩,⟨Z1364,Z5038,Z1364,Z1364⟩,⟨(R (R Z2052 u8 8) u39 39),(R (R Z5777 u62 62) u126 126),(R (R Z2052 u8 8) u39 39),(R (R Z2052 u8 8) u39 39)⟩,⟨(R u103 Z2830 103),Z6582,(R u103 Z2830 103),(R u103 Z2830 103)⟩⟩,⟨⟨(R u44 (R u16 Z584 16) 44),Z4147,(R Z7637 u88 88),(R u44 (R u16 Z584 16) 44)⟩,⟨(R u93 Z1492 93),(R (R Z5188 u62 62) u126 126),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨Z2241,Z6038,Z2241,Z2241⟩,⟨Z2999,Z6809,Z2999,Z2999⟩⟩⟩,⟨⟨⟨Z87,Z3373,Z7128,Z87⟩,⟨(R u20 Z992 20),(R (R Z4546 u62 62) u126 126),Z7816,(R u20 Z992 20)⟩,⟨Z1759,Z5527,Z1759,Z1759⟩,⟨(R u49 Z2496 49),Z6276,(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨(R (R Z322 u8 8) u39 39),Z3633,(R Z7339 u88 88),(R (R Z322 u8 8) u39 39)⟩,⟨(R Z1195 u88 88),Z4932,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z1924,Z5667,Z1924,Z1924⟩,⟨(R Z2649 u60 60),(R Z6462 u88 88),(R Z2649 u60 60),(R Z2649 u60 60)⟩⟩,⟨⟨Z518,Z3854,Z7544,Z518⟩,⟨Z1395,Z5066,Z1395,Z1395⟩,⟨(R u72 Z2069 72),Z5838,(R u72 Z2069 72),(R u72 Z2069 72)⟩,⟨Z2851,Z6628,Z2851,Z2851⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4202,(R Z7659 u88 88),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1528 93),Z5257,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u45 Z2297 45),Z6082,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3051,Z6830,Z3051,Z3051⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3427,Z7209,(R u65 Z125 65)⟩,⟨(R u20 Z1008 20),Z4593,(R u20 Z1008 20),(R u20 Z1008 20)⟩,⟨(R u103 Z1808 103),Z5553,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u113 Z2519 113),Z6370,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R u72 Z380 72),Z3689,Z7384,(R u72 Z380 72)⟩,⟨(R u29 Z1255 29),Z4972,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z1963,Z5712,Z1963,Z1963⟩,⟨Z2734,Z6498,Z2734,Z2734⟩⟩,⟨⟨Z548,Z3915,(R Z7573 u88 88),Z548⟩,⟨(R u20 Z1418 20),Z5108,(R u20 Z1418 20),(R u20 Z1418 20)⟩,⟨Z2136,Z5956,Z2136,Z2136⟩,⟨Z2871,Z6696,Z2871,Z2871⟩⟩,⟨⟨(R Z772 u80 80),Z4326,(R Z7687 u88 88),(R Z772 u80 80)⟩,⟨(R u29 Z1569 29),Z5298,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u109 Z2325 109),Z6130,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R u109 (R u93 Z3147 93) 109),Z6862,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u124 Z3295 124),Z6995,(R u65 Z26 65)⟩,⟨(R u113 (R u65 Z866 65) 113),Z4422,Z7733,(R u113 (R u65 Z866 65) 113)⟩,⟨Z1645,(R (R Z5452 u62 62) u126 126),Z1645,Z1645⟩,⟨(R u45 Z2394 45),Z6194,(R u45 Z2394 45),(R u45 Z2394 45)⟩⟩,⟨⟨(R u65 Z221 65),Z3527,Z7245,(R u65 Z221 65)⟩,⟨Z1121,(R (R Z4703 u62 62) u126 126),Z1121,Z1121⟩,⟨(R u44 Z1835 44),Z5602,(R u44 Z1835 44),(R u44 Z1835 44)⟩,⟨(R u113 Z2556 113),(R Z6403 u88 88),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z471,Z3765,(R Z7509 u88 88),Z471⟩,⟨Z1345,Z5007,Z1345,Z1345⟩,⟨(R u103 Z2022 103),(R (R Z5752 u62 62) u126 126),(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨Z2815,Z6550,Z2815,Z2815⟩⟩,⟨⟨(R u16 Z571 16),(R (R Z4115 u62 62) u126 126),Z7607,(R u16 Z571 16)⟩,⟨(R u29 Z1473 29),Z5153,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u44 Z2198 44),Z6010,(R u44 Z2198 44),(R u44 Z2198 44)⟩,⟨(R (R Z2967 u60 60) u62 62),Z6793,(R (R Z2967 u60 60) u62 62),(R (R Z2967 u60 60) u62 62)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3326,Z7086,(R u1 Z44 1)⟩,⟨Z934,Z4514,Z7775,Z934⟩,⟨Z1712,(R (R Z5492 u62 62) u126 126),Z1712,Z1712⟩,⟨(R u44 (R u16 Z2454 16) 44),(R Z6248 u88 88),(R u44 (R u16 Z2454 16) 44),(R u44 (R u16 Z2454 16) 44)⟩⟩,⟨⟨(R u72 Z284 72),Z3591,Z7314,(R u72 Z284 72)⟩,⟨Z1158,Z4912,Z1158,Z1158⟩,⟨(R Z1866 u108 108),Z5643,(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨(R u113 Z2603 113),Z6438,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z500,Z3823,Z7529,Z500⟩,⟨Z1375,(R (R Z5045 u62 62) u126 126),Z1375,Z1375⟩,⟨(R Z2056 u8 8),(R (R Z5784 u62 62) u126 126),(R Z2056 u8 8),(R Z2056 u8 8)⟩,⟨Z2835,Z6596,Z2835,Z2835⟩⟩,⟨⟨Z599,Z4162,(R Z7641 u88 88),Z599⟩,⟨(R u93 Z1496 93),Z5216,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u44 Z2247 44),Z6052,(R u44 Z2247 44),(R u44 Z2247 44)⟩,⟨(R Z3023 u60 60),Z6815,(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3380,Z7146,(R u1 Z91 1)⟩,⟨(R u20 Z996 20),Z4554,Z7846,(R u20 Z996 20)⟩,⟨Z1763,Z5533,Z1763,Z1763⟩,⟨(R u113 Z2506 113),Z6350,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨(R u72 Z328 72),Z3641,Z7343,(R u72 Z328 72)⟩,⟨(R Z1199 u88 88),Z4954,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z1936,(R (R Z5678 u62 62) u126 126),Z1936,Z1936⟩,⟨(R u124 Z2665 124),(R Z6474 u88 88),(R u124 Z2665 124),(R u124 Z2665 124)⟩⟩,⟨⟨Z533,Z3861,Z7555,Z533⟩,⟨Z1403,(R (R Z5071 u62 62) u126 126),Z1403,Z1403⟩,⟨Z2073,(R (R Z5848 u62 62) u126 126),Z2073,Z2073⟩,⟨Z2855,Z6660,Z2855,Z2855⟩⟩,⟨⟨Z696,Z4215,(R Z7664 u88 88),Z696⟩,⟨(R u93 Z1534 93),Z5263,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u109 Z2313 109),Z6090,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R u124 Z3083 124),Z6836,(R u124 Z3083 124),(R u124 Z3083 124)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3455,Z7216,(R u65 Z129 65)⟩,⟨Z1042,(R (R Z4615 u62 62) u126 126),Z1042,Z1042⟩,⟨Z1818,Z5568,Z1818,Z1818⟩,⟨(R u49 Z2524 49),Z6379,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R (R (R u72 Z400 72) u80 80) u88 88),Z3694,Z7491,(R (R (R u72 Z400 72) u80 80) u88 88)⟩,⟨(R u93 Z1292 93),Z4979,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z1969,Z5719,Z1969,Z1969⟩,⟨Z2764,Z6510,Z2764,Z2764⟩⟩,⟨⟨Z555,Z4056,(R Z7577 u88 88),Z555⟩,⟨Z1425,(R (R Z5113 u62 62) u126 126),Z1425,Z1425⟩,⟨(R u44 Z2152 44),Z5974,(R u44 Z2152 44),(R u44 Z2152 44)⟩,⟨Z2878,Z6730,Z2878,Z2878⟩⟩,⟨⟨(R u16 Z778 16),Z4346,Z7692,(R u16 Z778 16)⟩,⟨(R u93 Z1583 93),(R (R Z5305 u62 62) u126 126),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u45 Z2330 45),Z6140,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3216,Z6876,Z3216,Z3216⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3246,Z6951,(R u1 Z9 1)⟩,⟨(R u16 Z787 16),(R (R Z4362 u62 62) u126 126),Z7704,(R u16 Z787 16)⟩,⟨(R u93 Z1594 93),Z5424,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u45 Z2338 45),Z6160,(R u45 Z2338 45),(R u45 Z2338 45)⟩⟩,⟨⟨(R Z163 u8 8),Z3469,(R Z7227 u88 88),(R Z163 u8 8)⟩,⟨(R u93 Z1082 93),(R (R Z4667 u62 62) u126 126),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u44 Z1823 44),Z5577,(R u44 Z1823 44),(R u44 Z1823 44)⟩,⟨(R u49 Z2529 49),Z6388,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R (R (R u72 Z405 72) u80 80) u88 88),Z3725,Z7497,(R (R (R u72 Z405 72) u80 80) u88 88)⟩,⟨Z1321,(R (R Z4989 u62 62) u126 126),Z1321,Z1321⟩,⟨Z1975,Z5734,Z1975,Z1975⟩,⟨Z2779,Z6524,Z2779,Z2779⟩⟩,⟨⟨Z560,Z4078,Z7583,Z560⟩,⟨(R u124 Z1443 124),Z5132,(R u124 Z1443 124),(R u124 Z1443 124)⟩,⟨Z2180,(R Z5984 u88 88),Z2180,Z2180⟩,⟨(R Z2890 u88 88),Z6750,(R Z2890 u88 88),(R Z2890 u88 88)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u124 Z3307 124),Z7039,(R u65 Z32 65)⟩,⟨(R u20 Z894 20),(R (R Z4462 u62 62) u126 126),Z7743,(R u20 Z894 20)⟩,⟨(R (R Z1657 u80 80) u88 88),(R (R Z5462 u62 62) u126 126),(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,⟨(R u109 Z2411 109),Z6210,(R u109 Z2411 109),(R u109 Z2411 109)⟩⟩,⟨⟨Z244,Z3536,Z7257,Z244⟩,⟨Z1140,(R (R Z4729 u62 62) u126 126),Z1140,Z1140⟩,⟨Z1845,Z5612,Z1845,Z1845⟩,⟨(R u49 Z2576 49),Z6412,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z483,Z3797,Z7514,Z483⟩,⟨Z1354,(R (R Z5019 u62 62) u126 126),Z1354,Z1354⟩,⟨(R u103 Z2028 103),Z5760,(R u103 Z2028 103),(R u103 Z2028 103)⟩,⟨Z2820,Z6560,Z2820,Z2820⟩⟩,⟨⟨(R u16 Z576 16),Z4130,Z7622,(R u16 Z576 16)⟩,⟨(R u93 Z1485 93),Z5174,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨Z2232,Z6020,Z2232,Z2232⟩,⟨(R u124 Z2975 124),Z6798,(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3339,Z7094,(R u65 Z65 65)⟩,⟨(R Z983 u84 84),Z4528,Z7793,(R Z983 u84 84)⟩,⟨Z1736,(R (R Z5501 u62 62) u126 126),Z1736,Z1736⟩,⟨(R Z2485 u80 80),Z6258,(R Z2485 u80 80),(R Z2485 u80 80)⟩⟩,⟨⟨(R u72 Z289 72),Z3613,Z7322,(R u72 Z289 72)⟩,⟨Z1171,(R (R Z4919 u62 62) u126 126),Z1171,Z1171⟩,⟨Z1871,Z5654,Z1871,Z1871⟩,⟨(R u113 Z2614 113),Z6448,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z506,Z3830,Z7535,Z506⟩,⟨Z1384,Z5058,Z1384,Z1384⟩,⟨(R u103 Z2061 103),Z5798,(R u103 Z2061 103),(R u103 Z2061 103)⟩,⟨Z2844,Z6612,Z2844,Z2844⟩⟩,⟨⟨(R Z615 u108 108),Z4172,(R Z7647 u88 88),(R Z615 u108 108)⟩,⟨(R u29 Z1501 29),(R (R Z5233 u62 62) u126 126),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u44 Z2257 44),Z6064,(R u44 Z2257 44),(R u44 Z2257 44)⟩,⟨(R u124 Z3030 124),(R Z6820 u88 88),(R u124 Z3030 124),(R u124 Z3030 124)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3390,Z7177,(R u1 Z102 1)⟩,⟨(R u20 Z1001 20),Z4570,(R u20 Z1001 20),(R u20 Z1001 20)⟩,⟨Z1789,Z5542,Z1789,Z1789⟩,⟨(R u113 Z2511 113),(R Z6356 u88 88),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R u103 (R u72 Z333 72) 103),Z3649,Z7353,(R u103 (R u72 Z333 72) 103)⟩,⟨(R u20 Z1208 20),Z4961,(R u20 Z1208 20),(R u20 Z1208 20)⟩,⟨Z1946,Z5698,Z1946,Z1946⟩,⟨(R u49 Z2682 49),(R Z6484 u88 88),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z541,Z3881,Z7562,Z541⟩,⟨Z1410,Z5095,Z1410,Z1410⟩,⟨(R u109 Z2110 109),(R (R Z5858 u62 62) u126 126),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2860,Z6674,Z2860,Z2860⟩⟩,⟨⟨(R Z721 u80 80),(R (R Z4246 u62 62) u126 126),(R Z7677 u88 88),(R Z721 u80 80)⟩,⟨(R u29 Z1556 29),Z5272,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u109 Z2318 109),Z6116,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨(R u124 Z3093 124),Z6843,(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3261,(R Z6972 u88 88),(R u1 Z18 1)⟩,⟨(R u16 Z796 16),Z4378,Z7718,(R u16 Z796 16)⟩,⟨(R u16 Z1618 16),Z5433,(R u16 Z1618 16),(R u16 Z1618 16)⟩,⟨(R u109 Z2360 109),Z6180,(R u109 Z2360 109),(R u109 Z2360 109)⟩⟩,⟨⟨(R u72 Z178 72),Z3495,(R Z7233 u88 88),(R u72 Z178 72)⟩,⟨Z1107,(R (R Z4686 u62 62) u126 126),Z1107,Z1107⟩,⟨Z1828,(R (R Z5586 u62 62) u126 126),Z1828,Z1828⟩,⟨(R u113 Z2549 113),Z6394,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R u65 Z440 65),Z3730,(R Z7501 u88 88),(R u65 Z440 65)⟩,⟨Z1328,Z4996,Z1328,Z1328⟩,⟨(R u103 Z2009 103),Z5739,(R u103 Z2009 103),(R u103 Z2009 103)⟩,⟨(R Z2784 u126 126),Z6532,(R Z2784 u126 126),(R Z2784 u126 126)⟩⟩,⟨⟨Z564,Z4083,Z7588,Z564⟩,⟨Z1451,Z5139,Z1451,Z1451⟩,⟨(R Z2185 u108 108),Z5992,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨(R u49 Z2895 49),Z6758,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z3314 u126 126),Z7048,(R u1 Z37 1)⟩,⟨Z927,Z4474,Z7758,Z927⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5468,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u109 Z2421 109),Z6224,(R u109 Z2421 109),(R u109 Z2421 109)⟩⟩,⟨⟨(R Z269 u8 8),Z3564,Z7285,(R Z269 u8 8)⟩,⟨(R Z1144 u88 88),Z4904,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z1851,(R (R Z5623 u62 62) u126 126),Z1851,Z1851⟩,⟨(R u49 Z2586 49),Z6420,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨Z491,Z3813,Z7519,Z491⟩,⟨Z1358,Z5028,Z1358,Z1358⟩,⟨Z2042,(R (R Z5772 u62 62) u126 126),Z2042,Z2042⟩,⟨(R u103 Z2827 103),Z6572,(R u103 Z2827 103),(R u103 Z2827 103)⟩⟩,⟨⟨(R u44 Z581 44),Z4138,(R Z7633 u88 88),(R u44 Z581 44)⟩,⟨(R u93 Z1489 93),Z5182,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R Z2238 u108 108),Z6028,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u124 Z2987 124),(R Z6806 u88 88),(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3355,(R Z7110 u88 88),(R u65 Z69 65)⟩,⟨Z988,Z4534,Z7808,Z988⟩,⟨Z1752,(R (R Z5519 u62 62) u126 126),Z1752,Z1752⟩,⟨(R u49 Z2491 49),Z6270,(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨Z298,Z3619,(R Z7334 u88 88),Z298⟩,⟨Z1190,Z4926,Z1190,Z1190⟩,⟨(R u109 (R u103 Z1911 103) 109),Z5659,(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨Z2626,(R Z6456 u88 88),Z2626,Z2626⟩⟩,⟨⟨Z510,Z3849,Z7541,Z510⟩,⟨Z1391,Z5062,Z1391,Z1391⟩,⟨(R u103 (R u72 Z2065 72) 103),(R (R Z5809 u62 62) u126 126),(R u103 (R u72 Z2065 72) 103),(R u103 (R u72 Z2065 72) 103)⟩,⟨Z2848,Z6620,Z2848,Z2848⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4186,(R Z7654 u88 88),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u29 Z1506 29),(R (R Z5245 u62 62) u126 126),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R (R u44 Z2266 44) u60 60),Z6072,(R (R u44 Z2266 44) u60 60),(R (R u44 Z2266 44) u60 60)⟩,⟨(R u124 Z3034 124),(R Z6826 u88 88),(R u124 Z3034 124),(R u124 Z3034 124)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3420,Z7204,(R u65 Z116 65)⟩,⟨(R u20 Z1005 20),(R (R Z4583 u62 62) u126 126),(R u20 Z1005 20),(R u20 Z1005 20)⟩,⟨(R u103 Z1798 103),(R (R Z5549 u62 62) u126 126),(R u103 Z1798 103),(R u103 Z1798 103)⟩,⟨(R u113 Z2515 113),Z6364,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R u103 Z341 103),Z3671,Z7364,(R u103 Z341 103)⟩,⟨Z1216,Z4967,Z1216,Z1216⟩,⟨Z1957,(R (R Z5707 u62 62) u126 126),Z1957,Z1957⟩,⟨(R u113 Z2719 113),(R Z6492 u88 88),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z545,Z3885,(R Z7569 u88 88),Z545⟩,⟨Z1414,(R (R Z5100 u62 62) u126 126),Z1414,Z1414⟩,⟨(R u109 Z2122 109),(R (R Z5868 u62 62) u126 126),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2867,Z6682,Z2867,Z2867⟩⟩,⟨⟨Z750,Z4316,(R Z7681 u88 88),Z750⟩,⟨(R u29 Z1566 29),Z5292,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u109 Z2322 109),(R Z6124 u88 88),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R u124 (R Z3102 u108 108) 124),Z6851,(R u124 (R Z3102 u108 108) 124),(R u124 (R Z3102 u108 108) 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3273,Z6987,(R u65 Z22 65)⟩,⟨Z830,(R (R Z4414 u62 62) u126 126),Z7728,Z830⟩,⟨(R u16 Z1626 16),(R (R Z5441 u62 62) u126 126),(R u16 Z1626 16),(R u16 Z1626 16)⟩,⟨(R u45 Z2383 45),(R Z6188 u88 88),(R u45 Z2383 45),(R u45 Z2383 45)⟩⟩,⟨⟨(R Z191 u84 84),Z3506,Z7238,(R Z191 u84 84)⟩,⟨Z1117,Z4694,Z1117,Z1117⟩,⟨(R u44 Z1832 44),Z5598,(R u44 Z1832 44),(R u44 Z1832 44)⟩,⟨(R u113 Z2553 113),Z6399,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z455,Z3739,(R Z7506 u88 88),Z455⟩,⟨Z1341,Z5002,Z1341,Z1341⟩,⟨(R u103 Z2016 103),(R (R Z5745 u62 62) u126 126),(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨Z2796,Z6540,Z2796,Z2796⟩⟩,⟨⟨Z568,Z4102,Z7596,Z568⟩,⟨(R Z1460 u84 84),Z5144,(R Z1460 u84 84),(R Z1460 u84 84)⟩,⟨Z2189,Z6000,Z2189,Z2189⟩,⟨(R u113 Z2934 113),Z6771,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3320,(R Z7083 u88 88),(R u1 Z41 1)⟩,⟨(R Z931 u84 84),(R (R Z4506 u62 62) u126 126),Z7765,(R Z931 u84 84)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5477,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2435,Z6242,Z2435,Z2435⟩⟩,⟨⟨(R u72 Z276 72),Z3577,Z7310,(R u72 Z276 72)⟩,⟨Z1148,Z4909,Z1148,Z1148⟩,⟨Z1860,Z5639,Z1860,Z1860⟩,⟨(R u49 Z2590 49),Z6432,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z497,Z3818,Z7523,Z497⟩,⟨Z1368,(R (R Z5040 u62 62) u126 126),Z1368,Z1368⟩,⟨(R (R Z2053 u8 8) u39 39),Z5779,(R (R Z2053 u8 8) u39 39),(R (R Z2053 u8 8) u39 39)⟩,⟨Z2831,Z6584,Z2831,Z2831⟩⟩,⟨⟨(R u44 Z585 44),Z4148,(R Z7638 u88 88),(R u44 Z585 44)⟩,⟨(R u93 Z1493 93),(R (R Z5192 u62 62) u126 126),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u44 Z2243 44),Z6046,(R u44 Z2243 44),(R u44 Z2243 44)⟩,⟨Z3018,Z6810,Z3018,Z3018⟩⟩⟩,⟨⟨⟨Z88,Z3375,Z7131,Z88⟩,⟨(R u20 Z993 20),(R (R Z4547 u62 62) u126 126),Z7833,(R u20 Z993 20)⟩,⟨Z1760,Z5528,Z1760,Z1760⟩,⟨(R u49 Z2498 49),Z6278,(R u49 Z2498 49),(R u49 Z2498 49)⟩⟩,⟨⟨(R (R Z323 u8 8) u39 39),Z3635,(R Z7340 u88 88),(R (R Z323 u8 8) u39 39)⟩,⟨(R Z1196 u88 88),(R (R Z4935 u62 62) u126 126),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z1925,Z5668,Z1925,Z1925⟩,⟨(R u124 Z2659 124),(R Z6464 u88 88),(R u124 Z2659 124),(R u124 Z2659 124)⟩⟩,⟨⟨Z519,Z3855,Z7545,Z519⟩,⟨Z1396,Z5067,Z1396,Z1396⟩,⟨Z2070,Z5839,Z2070,Z2070⟩,⟨Z2852,Z6654,Z2852,Z2852⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4206,(R Z7661 u88 88),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1529 93),Z5258,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u45 Z2305 45),Z6084,(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨(R u124 Z3079 124),Z6831,(R u124 Z3079 124),(R u124 Z3079 124)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3430,Z7210,(R u65 Z126 65)⟩,⟨(R u20 Z1009 20),Z4604,(R u20 Z1009 20),(R u20 Z1009 20)⟩,⟨(R u103 Z1809 103),Z5555,(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R u113 Z2521 113),Z6372,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R u72 Z383 72),Z3690,Z7390,(R u72 Z383 72)⟩,⟨(R u93 Z1281 93),Z4974,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z1966,(R (R Z5715 u62 62) u126 126),Z1966,Z1966⟩,⟨Z2750,Z6500,Z2750,Z2750⟩⟩,⟨⟨Z550,Z4050,(R Z7574 u88 88),Z550⟩,⟨Z1419,Z5109,Z1419,Z1419⟩,⟨(R u44 Z2138 44),Z5958,(R u44 Z2138 44),(R u44 Z2138 44)⟩,⟨Z2872,Z6704,Z2872,Z2872⟩⟩,⟨⟨(R Z773 u80 80),Z4330,Z7688,(R Z773 u80 80)⟩,⟨(R u93 Z1580 93),Z5299,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u109 Z2326 109),Z6132,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R u109 (R u93 Z3150 93) 109),Z6869,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R u124 Z3296 124),Z7003,(R u65 Z27 65)⟩,⟨(R u113 (R u65 Z872 65) 113),Z4426,Z7735,(R u113 (R u65 Z872 65) 113)⟩,⟨(R (R Z1653 u80 80) u88 88),Z5457,(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨(R u45 Z2395 45),Z6198,(R u45 Z2395 45),(R u45 Z2395 45)⟩⟩,⟨⟨(R u65 Z226 65),Z3528,Z7247,(R u65 Z226 65)⟩,⟨Z1128,(R (R Z4704 u62 62) u126 126),Z1128,Z1128⟩,⟨(R u44 Z1836 44),Z5603,(R u44 Z1836 44),(R u44 Z1836 44)⟩,⟨(R u113 Z2557 113),(R Z6404 u88 88),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z472,Z3767,(R Z7510 u88 88),Z472⟩,⟨Z1347,(R (R Z5010 u62 62) u126 126),Z1347,Z1347⟩,⟨(R u103 Z2024 103),Z5754,(R u103 Z2024 103),(R u103 Z2024 103)⟩,⟨(R u103 Z2816 103),Z6552,(R u103 Z2816 103),(R u103 Z2816 103)⟩⟩,⟨⟨(R u44 (R u16 Z572 16) 44),(R (R Z4116 u62 62) u126 126),Z7608,(R u44 (R u16 Z572 16) 44)⟩,⟨(R u29 Z1474 29),(R (R Z5155 u62 62) u126 126),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u44 Z2199 44),Z6012,(R u44 Z2199 44),(R u44 Z2199 44)⟩,⟨(R (R Z2968 u60 60) u62 62),(R Z6794 u88 88),(R (R Z2968 u60 60) u62 62),(R (R Z2968 u60 60) u62 62)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3328,Z7087,(R u1 Z45 1)⟩,⟨Z936,Z4516,Z7782,Z936⟩,⟨Z1723,Z5494,Z1723,Z1723⟩,⟨(R u16 Z2455 16),Z6250,(R u16 Z2455 16),(R u16 Z2455 16)⟩⟩,⟨⟨(R u72 Z285 72),Z3593,Z7317,(R u72 Z285 72)⟩,⟨Z1164,Z4914,Z1164,Z1164⟩,⟨Z1867,(R (R Z5645 u62 62) u126 126),Z1867,Z1867⟩,⟨(R u113 Z2604 113),Z6440,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z501,Z3824,Z7530,Z501⟩,⟨Z1380,(R (R Z5049 u62 62) u126 126),Z1380,Z1380⟩,⟨(R u103 Z2057 103),Z5785,(R u103 Z2057 103),(R u103 Z2057 103)⟩,⟨Z2840,Z6600,Z2840,Z2840⟩⟩,⟨⟨Z605,Z4164,(R Z7642 u88 88),Z605⟩,⟨(R u93 Z1497 93),Z5217,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u44 Z2249 44),(R Z6054 u88 88),(R u44 Z2249 44),(R u44 Z2249 44)⟩,⟨(R Z3024 u60 60),Z6816,(R Z3024 u60 60),(R Z3024 u60 60)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3382,Z7148,(R u1 Z92 1)⟩,⟨(R u20 Z997 20),Z4556,(R u20 Z997 20),(R u20 Z997 20)⟩,⟨Z1765,Z5535,Z1765,Z1765⟩,⟨(R u113 Z2507 113),Z6352,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨(R u72 Z329 72),Z3642,Z7345,(R u72 Z329 72)⟩,⟨(R u20 Z1202 20),Z4955,(R u20 Z1202 20),(R u20 Z1202 20)⟩,⟨Z1937,(R (R Z5691 u62 62) u126 126),Z1937,Z1937⟩,⟨(R u124 Z2668 124),(R Z6476 u88 88),(R u124 Z2668 124),(R u124 Z2668 124)⟩⟩,⟨⟨Z534,Z3866,Z7556,Z534⟩,⟨Z1406,Z5072,Z1406,Z1406⟩,⟨(R u72 Z2074 72),(R (R Z5852 u62 62) u126 126),(R u72 Z2074 72),(R u72 Z2074 72)⟩,⟨Z2856,Z6662,Z2856,Z2856⟩⟩,⟨⟨Z714,Z4220,(R Z7666 u88 88),Z714⟩,⟨(R Z1552 u126 126),Z5264,(R Z1552 u126 126),(R Z1552 u126 126)⟩,⟨(R u109 Z2314 109),Z6092,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R u124 Z3085 124),Z6838,(R u124 Z3085 124),(R u124 Z3085 124)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3456,Z7217,(R u65 Z130 65)⟩,⟨(R u29 Z1044 29),Z4652,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1819,(R (R Z5570 u62 62) u126 126),Z1819,Z1819⟩,⟨(R u49 Z2525 49),Z6380,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R (R u72 Z401 72) u80 80),Z3696,Z7492,(R (R u72 Z401 72) u80 80)⟩,⟨(R u93 Z1299 93),Z4981,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z1971,(R (R Z5723 u62 62) u126 126),Z1971,Z1971⟩,⟨Z2770,Z6512,Z2770,Z2770⟩⟩,⟨⟨Z556,Z4062,Z7578,Z556⟩,⟨(R u20 Z1427 20),Z5120,(R u20 Z1427 20),(R u20 Z1427 20)⟩,⟨Z2156,Z5976,Z2156,Z2156⟩,⟨Z2883,Z6734,Z2883,Z2883⟩⟩,⟨⟨(R u16 Z780 16),Z4350,Z7696,(R u16 Z780 16)⟩,⟨(R u93 Z1590 93),(R (R Z5308 u62 62) u126 126),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u45 Z2331 45),Z6146,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3233,Z6877,Z3233,Z3233⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36703 ok36703)
